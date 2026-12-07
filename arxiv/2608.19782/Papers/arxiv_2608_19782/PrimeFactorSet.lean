module

/- Source paper attribution (adapted work):
   Adapted from: Yufei Bai, "The irrationality measure of arctan(1/2) is at most 8.585166",
   arXiv:2608.19782 (v1), https://arxiv.org/abs/2608.19782v1. Copyright (c) 2026 Yufei Bai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import PaperLib.NumberTheory.Divisor.ProgressionLcm.BatemanAsymptotic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Prime-Factor Cancellation Set $\mathcal{P}_n$, Reduced LCM $L_n$, and Digamma Asymptotics

This module formalizes the prime-factor cancellation set $\mathcal{P}_n$, the prime product
$\Phi_n = \prod_{p \in \mathcal{P}_n} p$, the full least common multiple
$\mathrm{lcm}(1, 2, \dots, 4n)$, and the reduced least common multiple
$L_n = \mathrm{lcm}(1, 2, \dots, 4n) / \Phi_n$ used to sharpen denominator bounds in the
irrationality-measure estimate for $\arctan(1/2)$, together with their divisibility and uniqueness
properties, the exact Gauss digamma evaluation at $2/3$ and $1/2$, the logarithmic asymptotics of
$\Phi_n$, $\mathrm{lcm}(1, \dots, 4n)$, and $L_n$, and certified $10$-digit rational enclosures.

## Main declarations

- `Papers.arxiv_2608_19782.primeSet`, `Papers.arxiv_2608_19782.mem_primeSet_iff`,
  `Papers.arxiv_2608_19782.mem_primeSet_iff_nat`: finite prime set $\mathcal{P}_n$ and its
  real-fractional-part and pure natural-number characterizations.
- `Papers.arxiv_2608_19782.phiProd`, `Papers.arxiv_2608_19782.lcmFourN`,
  `Papers.arxiv_2608_19782.reducedLcm`: prime product $\Phi_n$, $\mathrm{lcm}(1, \dots, 4n)$, and
  exact integer quotient $L_n = \mathrm{lcm}(1, \dots, 4n) / \Phi_n$, with positivity, divisibility
  (`Papers.arxiv_2608_19782.phiProd_dvd_lcmFourN`, `Papers.arxiv_2608_19782.phiProd_dvd_iff`,
  `Papers.arxiv_2608_19782.int_phiProd_dvd_iff`), coprimality to $2, 5, 17, 34$, and
  $n = 0, 1, 12$
  evaluations.
- `Papers.arxiv_2608_19782.not_dvd_neg_four_mul`,
  `Papers.arxiv_2608_19782.eq_of_mem_primeSet_of_dvd`,
  `Papers.arxiv_2608_19782.dvd_mul_reducedLcm_of_mem_primeSet`,
  `Papers.arxiv_2608_19782.exists_int_eq_reducedLcm_div_div_of_mem_primeSet`: non-divisibility of
  $-4n$, prime-factor uniqueness for $|j| \le 4n$, and cancellation divisibility $j \mid p L_n$.
- `Papers.arxiv_2608_19782.phiAsympConst`,
  `Papers.arxiv_2608_19782.digamma_two_thirds_sub_one_half`,
  `Papers.arxiv_2608_19782.real_logDeriv_Gamma_two_thirds_sub_one_half`,
  `Papers.arxiv_2608_19782.hasSum_phiAsympConst`: exact digamma and real Gamma logarithmic
  derivative identities and reciprocal series for $\pi / (2\sqrt{3}) - \log(3\sqrt{3}/4)$.
- `Papers.arxiv_2608_19782.tendsto_log_phiProd_div`,
  `Papers.arxiv_2608_19782.tendsto_log_lcmFourN_div`,
  `Papers.arxiv_2608_19782.tendsto_log_reducedLcm_div`,
  `Papers.arxiv_2608_19782.phiAsympConst_bounds`, `Papers.arxiv_2608_19782.log_two_bounds`,
  `Papers.arxiv_2608_19782.log_five_bounds`: logarithmic asymptotics and $10$-digit enclosures.

## Source correspondence

`main.tex` (`arXiv:2608.19782v1`):
- Lemma 2 prime-set definition (lines 178–182): `primeSet`, `mem_primeSet_iff`,
  `mem_primeSet_iff_nat`, `not_dvd_neg_four_mul`.
- Lemma 3 arithmetic part and $(\star\star)$ (Eq. (21), lines 241–248, 253–265):
  `phiProd`, `lcmFourN`, `reducedLcm`, `phiProd_dvd_lcmFourN`, `phiProd_mul_reducedLcm`,
  `lcmFourN_div_phiProd_rat`, `coprime_phiProd_two`, `coprime_phiProd_five`,
  `coprime_phiProd_seventeen`, `coprime_phiProd_thirty_four`, `int_dvd_lcmFourN`,
  `eq_of_mem_primeSet_of_dvd`, `dvd_mul_reducedLcm_of_mem_primeSet`,
  `exists_int_eq_reducedLcm_div_div_of_mem_primeSet`, `phiProd_dvd_iff`, `int_phiProd_dvd_iff`.
- Lemma 3 asymptotic part and Gauss digamma evaluation (lines 250–252, 267–278):
  `phiAsympConst`, `digamma_two_thirds_sub_one_half`,
  `real_logDeriv_Gamma_two_thirds_sub_one_half`, `hasSum_phiAsympConst`,
  `tendsto_log_phiProd_div`, `tendsto_log_lcmFourN_div`, `tendsto_log_reducedLcm_div`,
  `phiAsympConst_bounds`, `log_two_bounds`, `log_five_bounds`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set Topology

namespace Papers.arxiv_2608_19782

/-! ### Prime set $\mathcal{P}_n$, product $\Phi_n$, and reduced LCM $L_n$ -/

/-- The finite set of primes $\mathcal{P}_n$ exceeding $\max(17, \sqrt{10n})$ whose fractional part
$\{n / p\}$ lies in $[1/2, 2/3)$. Since $\{n / p\} \ge 1/2$ forces $p \le 2n$, filtering
`Finset.range (2 * n + 1)` captures every prime satisfying the unrestricted condition. -/
@[expose]
noncomputable def primeSet (n : ℕ) : Finset ℕ :=
  (Finset.range (2 * n + 1)).filter fun p ↦
    p.Prime ∧ max (17 : ℝ) (Real.sqrt (10 * (n : ℝ))) < (p : ℝ) ∧
      (1 / 2 : ℝ) ≤ Int.fract ((n : ℝ) / (p : ℝ)) ∧
      Int.fract ((n : ℝ) / (p : ℝ)) < 2 / 3

/-- Definitional formula for `primeSet`. -/
theorem primeSet_def (n : ℕ) :
    primeSet n =
      (Finset.range (2 * n + 1)).filter fun p : ℕ ↦
        p.Prime ∧ max (17 : ℝ) (Real.sqrt (10 * (n : ℝ))) < (p : ℝ) ∧
          (1 / 2 : ℝ) ≤ Int.fract ((n : ℝ) / (p : ℝ)) ∧
          Int.fract ((n : ℝ) / (p : ℝ)) < 2 / 3 :=
  rfl

/-- Unrestricted membership characterization of `primeSet n`. -/
@[simp, grind =]
theorem mem_primeSet_iff {n p : ℕ} :
    p ∈ primeSet n ↔
      p.Prime ∧ max (17 : ℝ) (Real.sqrt (10 * (n : ℝ))) < (p : ℝ) ∧
        (1 / 2 : ℝ) ≤ Int.fract ((n : ℝ) / (p : ℝ)) ∧
        Int.fract ((n : ℝ) / (p : ℝ)) < 2 / 3 := by
  rw [primeSet_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr h.1.pos
  have hfl_nn : (0 : ℝ) ≤ (⌊(n : ℝ) / (p : ℝ)⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (Nat.cast_nonneg n) hp_pos.le)
  have hhalf_le : (1 / 2 : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
    have := h.2.2.1; rw [Int.fract] at this; linarith
  have hp_le_real : (p : ℝ) ≤ 2 * (n : ℝ) := by rw [le_div_iff₀ hp_pos] at hhalf_le; linarith
  have hp_le : p ≤ 2 * n := by exact_mod_cast hp_le_real
  omega

private lemma fract_natCast_div_eq {n p : ℕ} (hp : 0 < p) :
    Int.fract ((n : ℝ) / (p : ℝ)) = ((n % p : ℕ) : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [Int.fract_eq_iff]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp_pos.le,
    (div_lt_one hp_pos).mpr (Nat.cast_lt.mpr (Nat.mod_lt n hp)), (n / p : ℕ), ?_⟩
  have hmod : (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n p
  rw [Int.cast_natCast]; field_simp [hp_pos.ne']; linarith

/-- Pure natural-number arithmetic characterization of membership in `primeSet n`. -/
theorem mem_primeSet_iff_nat {n p : ℕ} :
    p ∈ primeSet n ↔
      p.Prime ∧ 17 < p ∧ 10 * n < p ^ 2 ∧ p ≤ 2 * (n % p) ∧ 3 * (n % p) < 2 * p := by
  rw [mem_primeSet_iff]
  constructor
  · rintro ⟨hp, hmax, hlo, hhi⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [max_lt_iff] at hmax
    have h10_real : 10 * (n : ℝ) < (p : ℝ) ^ 2 := (Real.sqrt_lt' hp_pos).mp hmax.2
    rw [fract_natCast_div_eq hp.pos, le_div_iff₀ hp_pos] at hlo
    rw [fract_natCast_div_eq hp.pos, div_lt_iff₀ hp_pos] at hhi
    have hmod_lo : (p : ℝ) ≤ 2 * ((n % p : ℕ) : ℝ) := by linarith
    have hmod_hi : 3 * ((n % p : ℕ) : ℝ) < 2 * (p : ℝ) := by linarith
    exact ⟨hp, by exact_mod_cast hmax.1, by exact_mod_cast h10_real,
      by exact_mod_cast hmod_lo, by exact_mod_cast hmod_hi⟩
  · rintro ⟨hp, h17, h10, hlo, hhi⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have h17_real : (17 : ℝ) < (p : ℝ) := by exact_mod_cast h17
    have h10_real : 10 * (n : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast h10
    have hlo_real : (p : ℝ) ≤ 2 * ((n % p : ℕ) : ℝ) := by exact_mod_cast hlo
    have hhi_real : 3 * ((n % p : ℕ) : ℝ) < 2 * (p : ℝ) := by exact_mod_cast hhi
    refine ⟨hp, max_lt h17_real ((Real.sqrt_lt' hp_pos).mpr h10_real), ?_, ?_⟩
    · rw [fract_natCast_div_eq hp.pos, le_div_iff₀ hp_pos]; linarith
    · rw [fract_natCast_div_eq hp.pos, div_lt_iff₀ hp_pos]; linarith

/-- Every prime in `primeSet n` satisfies $p \le 2n$. -/
theorem le_two_mul_of_mem_primeSet {n p : ℕ} (hp : p ∈ primeSet n) : p ≤ 2 * n := by
  rw [primeSet_def, Finset.mem_filter, Finset.mem_range] at hp; omega

/-- For $n < 9$, `primeSet n` is empty because $17 < p \le 2n$ is impossible. -/
theorem primeSet_eq_empty_of_lt_nine {n : ℕ} (hn : n < 9) : primeSet n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hle := le_two_mul_of_mem_primeSet hp
  have h17 := (mem_primeSet_iff_nat.mp hp).2.1
  omega

@[simp]
theorem primeSet_zero : primeSet 0 = ∅ := primeSet_eq_empty_of_lt_nine (by omega)

/-- The set `primeSet 1` is empty. -/
theorem primeSet_one : primeSet 1 = ∅ := primeSet_eq_empty_of_lt_nine (by omega)

/-- At $n = 12$, the primes in `primeSet 12` are precisely $19$ and $23$. -/
theorem primeSet_twelve : primeSet 12 = {19, 23} := by
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    have hle : p ≤ 24 := le_two_mul_of_mem_primeSet hp
    rw [mem_primeSet_iff_nat] at hp
    obtain ⟨hpr, h17, _, _, _⟩ := hp
    interval_cases p <;> first | omega | exfalso; exact absurd hpr (by decide)
  · rintro (rfl | rfl) <;> rw [mem_primeSet_iff_nat] <;> decide

/-- Product $\Phi_n = \prod_{p \in \mathcal{P}_n} p$ of all primes in `primeSet n`. -/
@[expose]
noncomputable def phiProd (n : ℕ) : ℕ := ∏ p ∈ primeSet n, p

/-- Definitional formula for `phiProd`. -/
theorem phiProd_def (n : ℕ) : phiProd n = ∏ p ∈ primeSet n, p := rfl

/-- Least common multiple $\mathrm{lcm}(1, 2, \dots, 4n)$ over `Finset.Icc 1 (4 * n)`. -/
@[expose]
def lcmFourN (n : ℕ) : ℕ := (Finset.Icc 1 (4 * n)).lcm id

/-- Definitional formula for `lcmFourN`. -/
theorem lcmFourN_def (n : ℕ) : lcmFourN n = (Finset.Icc 1 (4 * n)).lcm id := rfl

/-- Reduced least common multiple $L_n = \mathrm{lcm}(1, 2, \dots, 4n) / \Phi_n$. -/
@[expose]
noncomputable def reducedLcm (n : ℕ) : ℕ := lcmFourN n / phiProd n

/-- Definitional formula for `reducedLcm`. -/
theorem reducedLcm_def (n : ℕ) : reducedLcm n = lcmFourN n / phiProd n := rfl

@[simp]
theorem phiProd_zero : phiProd 0 = 1 := by simp [phiProd_def]

/-- Evaluation $\Phi_1 = 1$. -/
theorem phiProd_one : phiProd 1 = 1 := by rw [phiProd_def, primeSet_one, Finset.prod_empty]

/-- Concrete evaluation $\Phi_{12} = 19 \times 23 = 437$. -/
theorem phiProd_twelve : phiProd 12 = 437 := by rw [phiProd_def, primeSet_twelve]; norm_num

/-- Strict positivity of $\Phi_n$ for every $n \in \mathbb{N}$. -/
theorem phiProd_pos (n : ℕ) : 0 < phiProd n :=
  Finset.prod_pos fun _ hp ↦ (mem_primeSet_iff_nat.mp hp).1.pos

/-- Nonvanishing of $\Phi_n$. -/
theorem phiProd_ne_zero (n : ℕ) : phiProd n ≠ 0 := (phiProd_pos n).ne'

/-- Strict positivity of $\mathrm{lcm}(1, 2, \dots, 4n)$ for every $n \in \mathbb{N}$. -/
theorem lcmFourN_pos (n : ℕ) : 0 < lcmFourN n := by
  rw [Nat.pos_iff_ne_zero, lcmFourN_def, Finset.lcm_ne_zero_iff]
  intro k hk; simp only [Finset.mem_Icc, id_eq] at hk ⊢; omega

/-- Universal divisibility characterization of $\Phi_n$ on `ℕ`: since `primeSet n` consists of
distinct primes, $\Phi_n \mid m$ if and only if every $p \in \mathcal{P}_n$ divides $m$. -/
theorem phiProd_dvd_iff {n m : ℕ} :
    phiProd n ∣ m ↔ ∀ p ∈ primeSet n, p ∣ m := by
  rw [phiProd_def]
  refine ⟨fun hdvd p hp ↦ dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd, fun h ↦ ?_⟩
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ ?_)
    (fun p hp ↦ Int.natCast_dvd_natCast.mpr (h p hp))
  exact ((Nat.coprime_primes (mem_primeSet_iff_nat.mp hp).1
    (mem_primeSet_iff_nat.mp hq).1).mpr hpq).isCoprime

/-- Universal divisibility characterization of $\Phi_n$ on `ℤ`. -/
theorem int_phiProd_dvd_iff {n : ℕ} {m : ℤ} :
    (phiProd n : ℤ) ∣ m ↔ ∀ p ∈ primeSet n, (p : ℤ) ∣ m := by
  rw [Int.natCast_dvd, phiProd_dvd_iff]
  exact ⟨fun h p hp ↦ Int.natCast_dvd.mpr (h p hp), fun h p hp ↦ Int.natCast_dvd.mp (h p hp)⟩

/-- Every prime $p \in \mathcal{P}_n$ lies in $\{1, \dots, 4n\}$, so $\Phi_n$ divides
$\mathrm{lcm}(1, 2, \dots, 4n)$. -/
theorem phiProd_dvd_lcmFourN (n : ℕ) : phiProd n ∣ lcmFourN n := by
  rw [phiProd_dvd_iff]
  intro p hp
  have hp1 : 1 ≤ p := (mem_primeSet_iff_nat.mp hp).1.one_le
  have hp4 : p ≤ 4 * n := le_trans (le_two_mul_of_mem_primeSet hp) (by omega)
  rw [lcmFourN_def]
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp1, hp4⟩)

/-- Exact factorization $\Phi_n \cdot L_n = \mathrm{lcm}(1, 2, \dots, 4n)$. -/
theorem phiProd_mul_reducedLcm (n : ℕ) : phiProd n * reducedLcm n = lcmFourN n :=
  Nat.mul_div_cancel' (phiProd_dvd_lcmFourN n)

/-- Strict positivity of the reduced least common multiple $L_n$. -/
theorem reducedLcm_pos (n : ℕ) : 0 < reducedLcm n := by
  have hpos := lcmFourN_pos n
  rw [← phiProd_mul_reducedLcm n] at hpos
  exact pos_of_mul_pos_right hpos (Nat.zero_le _)

/-- Nonvanishing of $L_n$. -/
theorem reducedLcm_ne_zero (n : ℕ) : reducedLcm n ≠ 0 := (reducedLcm_pos n).ne'

/-- Exact rational quotient identity $\mathrm{lcm}(1, \dots, 4n) / \Phi_n = L_n$ in `ℚ`. -/
theorem lcmFourN_div_phiProd_rat (n : ℕ) :
    (lcmFourN n : ℚ) / (phiProd n : ℚ) = (reducedLcm n : ℚ) := by
  have hne : (phiProd n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (phiProd_ne_zero n)
  rw [div_eq_iff hne]
  have hmul : lcmFourN n = reducedLcm n * phiProd n := by
    rw [mul_comm, phiProd_mul_reducedLcm]
  exact_mod_cast hmul

/-! ### Coprimality, prime-divisor uniqueness, and cancellation divisibility -/

/-- Every positive integer $m \le 17$ is coprime to $\Phi_n$, since all primes in $\mathcal{P}_n$
exceed $17$. -/
theorem coprime_phiProd_of_le_seventeen (n : ℕ) {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 17) :
    (phiProd n).Coprime m := by
  rw [phiProd_def]
  refine Nat.Coprime.prod_left fun p hp ↦ ?_
  obtain ⟨hpr, h17, _, _, _⟩ := mem_primeSet_iff_nat.mp hp
  exact hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm0 (lt_of_le_of_lt hm h17))

/-- The prime product $\Phi_n$ is coprime to $2$. -/
theorem coprime_phiProd_two (n : ℕ) : (phiProd n).Coprime 2 :=
  coprime_phiProd_of_le_seventeen n (by omega) (by omega)

/-- The prime product $\Phi_n$ is coprime to $5$. -/
theorem coprime_phiProd_five (n : ℕ) : (phiProd n).Coprime 5 :=
  coprime_phiProd_of_le_seventeen n (by omega) (by omega)

/-- The prime product $\Phi_n$ is coprime to $17$. -/
theorem coprime_phiProd_seventeen (n : ℕ) : (phiProd n).Coprime 17 :=
  coprime_phiProd_of_le_seventeen n (by omega) (by omega)

/-- The prime product $\Phi_n$ is coprime to $34 = 2 \times 17$. -/
theorem coprime_phiProd_thirty_four (n : ℕ) : (phiProd n).Coprime 34 := by
  simpa using (coprime_phiProd_two n).mul_right (coprime_phiProd_seventeen n)

/-- No prime $p \in \mathcal{P}_n$ divides $-4n$ in `ℤ`. -/
theorem not_dvd_neg_four_mul {n p : ℕ} (hp : p ∈ primeSet n) :
    ¬ (p : ℤ) ∣ -(4 * (n : ℤ)) := by
  rw [dvd_neg]
  intro hdvd
  have hdvd_nat : p ∣ 4 * n := by exact_mod_cast hdvd
  obtain ⟨hpr, h17, _, hlo, _⟩ := mem_primeSet_iff_nat.mp hp
  rcases hpr.dvd_mul.mp hdvd_nat with hp4 | hpn
  · have := Nat.le_of_dvd (by omega) hp4; omega
  · rw [Nat.dvd_iff_mod_eq_zero.mp hpn] at hlo; omega

/-- Every nonzero integer $j$ with $|j| \le 4n$ divides $\mathrm{lcm}(1, 2, \dots, 4n)$. -/
theorem int_dvd_lcmFourN {n : ℕ} {j : ℤ} (hj0 : j ≠ 0) (hj : |j| ≤ 4 * (n : ℤ)) :
    j ∣ (lcmFourN n : ℤ) := by
  rw [← Int.natAbs_dvd, Int.natCast_dvd_natCast, lcmFourN_def]
  have hle : j.natAbs ≤ 4 * n := by
    have hcast : (j.natAbs : ℤ) ≤ 4 * (n : ℤ) := by simpa [Int.natCast_natAbs] using hj
    exact_mod_cast hcast
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hj0, hle⟩)

/-- Any nonzero integer $j$ with $|j| \le 4n$ is divisible by at most one prime from
$\mathcal{P}_n$: if $p, q \in \mathcal{P}_n$ both divide $j$, then $p = q$. -/
theorem eq_of_mem_primeSet_of_dvd {n p q : ℕ} {j : ℤ}
    (hp : p ∈ primeSet n) (hq : q ∈ primeSet n) (hj0 : j ≠ 0) (hj : |j| ≤ 4 * (n : ℤ))
    (hpd : (p : ℤ) ∣ j) (hqd : (q : ℤ) ∣ j) : p = q := by
  by_contra hpq
  obtain ⟨hpr_p, _, hp2, _, _⟩ := mem_primeSet_iff_nat.mp hp
  obtain ⟨hpr_q, _, hq2, _, _⟩ := mem_primeSet_iff_nat.mp hq
  have hcop : p.Coprime q := (Nat.coprime_primes hpr_p hpr_q).mpr hpq
  have hpq_dvd : p * q ∣ j.natAbs :=
    hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hpd) (Int.natCast_dvd.mp hqd)
  have habs_le : j.natAbs ≤ 4 * n := by
    have hcast : (j.natAbs : ℤ) ≤ 4 * (n : ℤ) := by simpa [Int.natCast_natAbs] using hj
    exact_mod_cast hcast
  have hpq_le : p * q ≤ 4 * n := (Nat.le_of_dvd (Int.natAbs_pos.mpr hj0) hpq_dvd).trans habs_le
  have hmul_sq : (10 * n + 1) * (10 * n + 1) ≤ (4 * n) ^ 2 :=
    calc
      (10 * n + 1) * (10 * n + 1) ≤ p ^ 2 * q ^ 2 := Nat.mul_le_mul hp2 hq2
      _ = (p * q) ^ 2 := (mul_pow p q 2).symm
      _ ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left hpq_le 2
  nlinarith

/-- If $p \in \mathcal{P}_n$ divides a nonzero integer $j$ with $|j| \le 4n$, then $j$ divides
$p \cdot L_n$ in `ℤ`. -/
theorem dvd_mul_reducedLcm_of_mem_primeSet {n p : ℕ} {j : ℤ}
    (hp : p ∈ primeSet n) (hj0 : j ≠ 0) (hj : |j| ≤ 4 * (n : ℤ)) (hpd : (p : ℤ) ∣ j) :
    j ∣ (p : ℤ) * (reducedLcm n : ℤ) := by
  rw [← Int.natAbs_dvd]
  have hcast : (p : ℤ) * (reducedLcm n : ℤ) = ((p * reducedLcm n : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, Int.natCast_dvd_natCast]
  set Q : ℕ := ∏ q ∈ (primeSet n).erase p, q
  have hphi_eq : p * Q = phiProd n := by
    rw [phiProd_def]; exact Finset.mul_prod_erase (primeSet n) id hp
  have hj_lcm : j.natAbs ∣ Q * (p * reducedLcm n) := by
    have hlcm_eq : Q * (p * reducedLcm n) = lcmFourN n := by
      calc Q * (p * reducedLcm n) = (p * Q) * reducedLcm n := by ring
        _ = lcmFourN n := by rw [hphi_eq, phiProd_mul_reducedLcm]
    rw [hlcm_eq, ← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    exact int_dvd_lcmFourN hj0 hj
  have hcop : j.natAbs.Coprime Q := by
    refine Nat.Coprime.prod_right fun q hq ↦ ?_
    obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
    refine ((mem_primeSet_iff_nat.mp hq_mem).1.coprime_iff_not_dvd.mpr fun hqd_nat ↦ ?_).symm
    exact hq_ne (eq_of_mem_primeSet_of_dvd hp hq_mem hj0 hj hpd (Int.natCast_dvd.mpr hqd_nat)).symm
  exact hcop.dvd_of_dvd_mul_left hj_lcm

/-- Rational quotient form of cancellation divisibility: if $p \in \mathcal{P}_n$ divides a
nonzero integer $j$ with $|j| \le 4n$, then $L_n / (j / p)$ is an integer. -/
theorem exists_int_eq_reducedLcm_div_div_of_mem_primeSet {n p : ℕ} {j : ℤ}
    (hp : p ∈ primeSet n) (hj0 : j ≠ 0) (hj : |j| ≤ 4 * (n : ℤ)) (hpd : (p : ℤ) ∣ j) :
    ∃ m : ℤ, (m : ℚ) = (reducedLcm n : ℚ) / ((j : ℚ) / (p : ℚ)) := by
  obtain ⟨m, hm⟩ := dvd_mul_reducedLcm_of_mem_primeSet hp hj0 hj hpd
  refine ⟨m, ?_⟩
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_primeSet_iff_nat.mp hp).1.ne_zero
  have hj_ne : (j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hj0
  have hm_rat : (p : ℚ) * (reducedLcm n : ℚ) = (j : ℚ) * (m : ℚ) := by exact_mod_cast hm
  field_simp [hp_ne, hj_ne]; linarith

/-! ### Digamma evaluation and series representation of `phiAsympConst` -/

/-- The logarithmic growth constant
$\frac{\pi}{2\sqrt{3}} - \log \frac{3\sqrt{3}}{4}$ of the prime product $\Phi_n$. -/
@[expose]
noncomputable def phiAsympConst : ℝ :=
  Real.pi / (2 * Real.sqrt 3) - Real.log (3 * Real.sqrt 3 / 4)

/-- Definitional formula for `phiAsympConst`. -/
theorem phiAsympConst_def :
    phiAsympConst = Real.pi / (2 * Real.sqrt 3) - Real.log (3 * Real.sqrt 3 / 4) :=
  rfl

private noncomputable def triplingGamma (s : ℝ) : ℝ :=
  Real.Gamma (s / 3) * Real.Gamma (s / 3 + 1 / 3) * Real.Gamma (s / 3 + 2 / 3) *
    (3 : ℝ) ^ (s - 1 / 2) / (2 * Real.pi)

private lemma triplingGamma_add_one {s : ℝ} (hs : s ≠ 0) :
    triplingGamma (s + 1) = s * triplingGamma s := by
  have hs3 : s / 3 ≠ 0 := div_ne_zero hs (by norm_num)
  have h1 : (s + 1) / 3 = s / 3 + 1 / 3 := by ring
  have h2 : (s + 1) / 3 + 1 / 3 = s / 3 + 2 / 3 := by ring
  have h3 : (s + 1) / 3 + 2 / 3 = s / 3 + 1 := by ring
  have h4 : s + 1 - 1 / 2 = (s - 1 / 2) + 1 := by ring
  rw [triplingGamma, triplingGamma, h3, h2, h1, h4, Real.Gamma_add_one hs3,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  ring

private lemma triplingGamma_one : triplingGamma 1 = 1 := by
  rw [triplingGamma, show (1 : ℝ) / 3 + 1 / 3 = 1 - 1 / 3 by ring,
    show (1 : ℝ) / 3 + 2 / 3 = 1 by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    Real.Gamma_mul_Gamma_one_sub (1 / 3), Real.Gamma_one, mul_one,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three,
    ← Real.sqrt_eq_rpow]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hpi, hs3]

private lemma triplingGamma_pos {s : ℝ} (hs : 0 < s) : 0 < triplingGamma s := by
  rw [triplingGamma]
  have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < s / 3)
  have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < s / 3 + 1 / 3)
  have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < s / 3 + 2 / 3)
  have h4 : 0 < (3 : ℝ) ^ (s - 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h5 : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  positivity

private lemma log_triplingGamma_eq :
    Set.EqOn (Real.log ∘ triplingGamma)
      (fun s ↦ Real.log (Real.Gamma (s / 3)) + Real.log (Real.Gamma (s / 3 + 1 / 3)) +
        Real.log (Real.Gamma (s / 3 + 2 / 3)) + (s - 1 / 2) * Real.log 3 -
        Real.log (2 * Real.pi)) (Set.Ioi 0) := by
  intro s hs; rw [Set.mem_Ioi] at hs
  have h1 := (Real.Gamma_pos_of_pos (by linarith : 0 < s / 3)).ne'
  have h2 := (Real.Gamma_pos_of_pos (by linarith : 0 < s / 3 + 1 / 3)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by linarith : 0 < s / 3 + 2 / 3)).ne'
  have h4 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (s - 1 / 2)).ne'
  have h5 := (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  rw [Function.comp_apply, triplingGamma,
    Real.log_div (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5,
    Real.log_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) h4,
    Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2, Real.log_rpow (by norm_num)]

private lemma convexOn_log_Gamma_third_shift {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ioi 0) (fun s ↦ Real.log (Real.Gamma (s / 3 + c))) := by
  have hconv := convexOn_iff_forall_pos.mp Real.convexOn_log_Gamma
  refine convexOn_iff_forall_pos.mpr ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Set.mem_Ioi] at hx hy
  have hlin : (a • x + b • y) / 3 + c = a • (x / 3 + c) + b • (y / 3 + c) := by
    simp only [smul_eq_mul]; linear_combination -c * hab
  simpa only [Function.comp_apply, hlin] using
    hconv.2 (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) ha hb hab

private lemma triplingGamma_eq_Gamma {s : ℝ} (hs : 0 < s) : triplingGamma s = Real.Gamma s := by
  have hconv : ConvexOn ℝ (Set.Ioi 0) (Real.log ∘ triplingGamma) := by
    have h1 := convexOn_log_Gamma_third_shift (c := 0) le_rfl
    have h2 := convexOn_log_Gamma_third_shift (c := 1 / 3) (by norm_num)
    have h3 := convexOn_log_Gamma_third_shift (c := 2 / 3) (by norm_num)
    have h4 : ConvexOn ℝ (Set.Ioi 0) (fun s : ℝ ↦ (s - 1 / 2) * Real.log 3) := by
      rw [show (fun s : ℝ ↦ (s - 1 / 2) * Real.log 3) =
        fun s : ℝ ↦ Real.log 3 • s + (-(1 / 2) * Real.log 3) by ext; simp [smul_eq_mul]; ring]
      exact ((convexOn_id (convex_Ioi (0 : ℝ))).smul (Real.log_nonneg (by norm_num))).add_const _
    refine ((((h1.add h2).add h3).add h4).add_const (-Real.log (2 * Real.pi))).congr fun x hx ↦ ?_
    simp only [Pi.add_apply, add_zero, log_triplingGamma_eq hx, sub_eq_add_neg]
  exact Real.eq_Gamma_of_log_convex hconv (fun {y} hy ↦ triplingGamma_add_one hy.ne')
    (fun {y} hy ↦ triplingGamma_pos hy) triplingGamma_one hs

private lemma real_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := by
  intro m; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith

private lemma hasDerivAt_log_Gamma_third_shift {c : ℝ} (hc : 0 ≤ c) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma (s / 3 + c)))
      (Real.digamma (1 / 3 + c) * (1 / 3)) 1 := by
  have h := (Real.hasDerivAt_log_Gamma
    (real_ne_neg_nat_of_pos (by linarith : (0 : ℝ) < 1 / 3 + c))).comp (1 : ℝ)
    (((hasDerivAt_id (1 : ℝ)).div_const 3).add_const c)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma real_digamma_third_sum :
    Real.digamma (1 / 3) + Real.digamma (2 / 3) =
      -2 * Real.eulerMascheroniConstant - 3 * Real.log 3 := by
  have hd_lhs : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma 1) 1 :=
    Real.hasDerivAt_log_Gamma (real_ne_neg_nat_of_pos one_pos)
  have hd1 := hasDerivAt_log_Gamma_third_shift (c := 0) le_rfl
  have hd2 := hasDerivAt_log_Gamma_third_shift (c := 1 / 3) (by norm_num)
  have hd3 := hasDerivAt_log_Gamma_third_shift (c := 2 / 3) (by norm_num)
  have hd4 : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) * Real.log 3 - Real.log (2 * Real.pi))
      (1 * Real.log 3) 1 :=
    (((hasDerivAt_id (1 : ℝ)).sub_const (1 / 2)).mul_const (Real.log 3)).sub_const
      (Real.log (2 * Real.pi))
  have hd_rhs := ((hd1.add hd2).add hd3).add hd4
  have heq := (hd_rhs.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds one_pos] with s hs
    have hlog := log_triplingGamma_eq hs
    rw [Function.comp_apply, triplingGamma_eq_Gamma hs] at hlog
    simp only [Pi.add_apply, Function.comp_apply, add_zero]
    linarith)).unique hd_lhs
  rw [add_zero, show (1 : ℝ) / 3 + 1 / 3 = 2 / 3 by ring,
    show (1 : ℝ) / 3 + 2 / 3 = 1 by ring, Real.digamma_one] at heq
  linarith

private lemma real_digamma_third_diff :
    Real.digamma (2 / 3) - Real.digamma (1 / 3) = Real.pi / Real.sqrt 3 := by
  have hno_int : ∀ n : ℤ, (1 / 3 : ℂ) ≠ (n : ℂ) := by
    intro n hn
    have hre : (1 : ℝ) / 3 = (n : ℝ) := by simpa using congr_arg Complex.re hn
    have hint : (1 : ℤ) = 3 * n := by
      have hmul : (1 : ℝ) = ((3 * n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hmul
    omega
  have href := Complex.digamma_one_sub (s := (1 / 3 : ℂ)) hno_int
  have h1 : (1 - (1 / 3 : ℂ)) = ((2 / 3 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
  have hcot : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (1 / 3 : ℂ)) =
      ((Real.pi / Real.sqrt 3 : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp [hs3]
  rw [hcot, h1, h2, Complex.digamma_ofReal, Complex.digamma_ofReal, ← Complex.ofReal_add] at href
  have href_real := Complex.ofReal_injective href
  linarith

private lemma real_digamma_one_half :
    Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  rw [Real.digamma_def, logDeriv_apply, Real.hasDerivAt_Gamma_one_half.deriv,
    Real.Gamma_one_half_eq]
  have hs : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hs]; ring

private lemma log_three_mul_sqrt_three_div_four :
    Real.log (3 * Real.sqrt 3 / 4) = (3 / 2 : ℝ) * Real.log 3 - 2 * Real.log 2 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
  rw [Real.log_div (mul_pos (by norm_num) hs3_pos).ne' (by norm_num),
    Real.log_mul (by norm_num) hs3_pos.ne', Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private lemma real_digamma_two_thirds_sub_one_half :
    Real.digamma (2 / 3) - Real.digamma (1 / 2) = phiAsympConst := by
  have hsum := real_digamma_third_sum
  have hdiff := real_digamma_third_diff
  have h23 : Real.digamma (2 / 3) =
      Real.pi / (2 * Real.sqrt 3) - (3 / 2 : ℝ) * Real.log 3 - Real.eulerMascheroniConstant := by
    have : Real.pi / Real.sqrt 3 / 2 = Real.pi / (2 * Real.sqrt 3) := by ring
    linarith
  rw [phiAsympConst_def, log_three_mul_sqrt_three_div_four, h23, real_digamma_one_half]
  ring

/-- Exact evaluation of $\psi(2/3) - \psi(1/2)$ on `ℂ`:
$\psi(2/3) - \psi(1/2) = \frac{\pi}{2\sqrt{3}} - \log \frac{3\sqrt{3}}{4}$. -/
theorem digamma_two_thirds_sub_one_half :
    Complex.digamma (2 / 3) - Complex.digamma (1 / 2) = (phiAsympConst : ℂ) := by
  rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.digamma_ofReal, Complex.digamma_ofReal, ← Complex.ofReal_sub,
    real_digamma_two_thirds_sub_one_half]

/-- Exact evaluation of the difference of real Gamma logarithmic derivatives at $2/3$ and $1/2$:
$\frac{\Gamma'(2/3)}{\Gamma(2/3)} - \frac{\Gamma'(1/2)}{\Gamma(1/2)} =
\frac{\pi}{2\sqrt{3}} - \log \frac{3\sqrt{3}}{4}$. -/
theorem real_logDeriv_Gamma_two_thirds_sub_one_half :
    deriv Real.Gamma (2 / 3) / Real.Gamma (2 / 3) -
      deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) = phiAsympConst := by
  have h := real_digamma_two_thirds_sub_one_half
  rwa [Real.digamma_def, logDeriv_apply, logDeriv_apply] at h

/-- Series representation
$\sum_{k=0}^{\infty} \left( \frac{1}{k + 1/2} - \frac{1}{k + 2/3} \right) =
\frac{\pi}{2\sqrt{3}} - \log \frac{3\sqrt{3}}{4}$. -/
theorem hasSum_phiAsympConst :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 2 / 3)) phiAsympConst := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (by linarith))) phiAsympConst).mpr ?_
  have hmono : MonotoneOn Real.digamma (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    rw [Real.digamma_eq_deriv_log_Gamma (real_ne_neg_nat_of_pos hx),
      Real.digamma_eq_deriv_log_Gamma (real_ne_neg_nat_of_pos hy)]
    exact (Real.convexOn_log_Gamma.monotoneOn_deriv fun t ht ↦
      Real.differentiableAt_log_Gamma (real_ne_neg_nat_of_pos ht)) hx hy hxy
  have hshift_zero : Tendsto (fun N : ℕ ↦
      Real.digamma (2 / 3 + (N : ℝ)) - Real.digamma (1 / 2 + (N : ℝ))) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N _
      exact sub_nonneg.mpr (hmono (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) (by linarith))
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hlo := hmono (Set.mem_Ioi.mpr hN_pos)
        (Set.mem_Ioi.mpr (by positivity)) (by linarith : (N : ℝ) ≤ 1 / 2 + (N : ℝ))
      have hhi := hmono (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) (by linarith : 2 / 3 + (N : ℝ) ≤ (N : ℝ) + 1)
      rw [Real.digamma_apply_add_one (real_ne_neg_nat_of_pos hN_pos)] at hhi; linarith
  refine (show Tendsto (fun N : ℕ ↦ phiAsympConst -
      (Real.digamma (2 / 3 + (N : ℝ)) - Real.digamma (1 / 2 + (N : ℝ))))
      atTop (nhds phiAsympConst) by simpa using tendsto_const_nhds.sub hshift_zero).congr fun N ↦ ?_
  have h12 := Real.digamma_apply_add_nat (real_ne_neg_nat_of_pos (by norm_num : (0 : ℝ) < 1 / 2)) N
  have h23 := Real.digamma_apply_add_nat (real_ne_neg_nat_of_pos (by norm_num : (0 : ℝ) < 2 / 3)) N
  have hsum_eq : (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 2 / 3))) =
      (∑ k ∈ Finset.range N, ((1 / 2 : ℝ) + (k : ℝ))⁻¹) -
        ∑ k ∈ Finset.range N, ((2 / 3 : ℝ) + (k : ℝ))⁻¹ := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← real_digamma_two_thirds_sub_one_half, hsum_eq]; linarith

/-! ### Chebyshev limit of $\log \Phi_n / n$ and reduced-LCM asymptotics -/

private lemma tendsto_theta_div :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (nhds 1) := by
  have h := PaperLib.Chebyshev.tendsto_thetaMod_div zero_lt_one
    (isUnit_of_subsingleton (0 : ZMod 1))
  rw [show (1 : ℝ) / ((1 : ℕ).totient : ℝ) = 1 by simp] at h
  refine h.congr fun x ↦ ?_
  congr 1; rw [Chebyshev.thetaMod_def, Chebyshev.theta]
  refine Finset.sum_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Subsingleton.elim ((p : ℕ) : ZMod 1) 0, and_true]

private lemma tendsto_theta_div_const_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Chebyshev.theta ((n : ℝ) / c) / (n : ℝ)) atTop (nhds (1 / c)) := by
  have hcomp := (tendsto_theta_div.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hc)).mul_const (1 / c)
  rw [one_mul] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnc_ne : (n : ℝ) / c ≠ 0 := (div_pos hn_pos hc).ne'
  dsimp only [Function.comp_apply]; field_simp [hn_pos.ne', hc.ne', hnc_ne]

private noncomputable def primeSlice (n k : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(n : ℝ) / ((k : ℝ) + 2 / 3)⌋₊ ⌊(n : ℝ) / ((k : ℝ) + 1 / 2)⌋₊).filter Nat.Prime

private lemma mem_primeSlice_iff {n k p : ℕ} :
    p ∈ primeSlice n k ↔
      p.Prime ∧ (k : ℝ) + 1 / 2 ≤ (n : ℝ) / (p : ℝ) ∧ (n : ℝ) / (p : ℝ) < (k : ℝ) + 2 / 3 := by
  rw [primeSlice, Finset.mem_filter, Finset.mem_Ioc]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 / 3 := by positivity
  have ha_nn : 0 ≤ (n : ℝ) / ((k : ℝ) + 2 / 3) := div_nonneg (Nat.cast_nonneg n) hk2.le
  have hb_nn : 0 ≤ (n : ℝ) / ((k : ℝ) + 1 / 2) := div_nonneg (Nat.cast_nonneg n) hk1.le
  constructor
  · rintro ⟨⟨hgt, hle⟩, hp⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hgt_r : (n : ℝ) / ((k : ℝ) + 2 / 3) < (p : ℝ) := (Nat.floor_lt ha_nn).mp hgt
    have hle_r : (p : ℝ) ≤ (n : ℝ) / ((k : ℝ) + 1 / 2) := (Nat.le_floor_iff hb_nn).mp hle
    rw [div_lt_iff₀ hk2] at hgt_r; rw [le_div_iff₀ hk1] at hle_r
    exact ⟨hp, (le_div_iff₀ hp_pos).mpr (by linarith), (div_lt_iff₀ hp_pos).mpr (by linarith)⟩
  · rintro ⟨hp, hlo, hhi⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [le_div_iff₀ hp_pos] at hlo; rw [div_lt_iff₀ hp_pos] at hhi
    exact ⟨⟨(Nat.floor_lt ha_nn).mpr ((div_lt_iff₀ hk2).mpr (by linarith)),
      (Nat.le_floor_iff hb_nn).mpr ((le_div_iff₀ hk1).mpr (by linarith))⟩, hp⟩

private lemma floor_eq_of_mem_primeSlice {n k p : ℕ} (hp : p ∈ primeSlice n k) :
    ⌊(n : ℝ) / (p : ℝ)⌋ = (k : ℤ) := by
  obtain ⟨_, hlo, hhi⟩ := mem_primeSlice_iff.mp hp
  rw [Int.floor_eq_iff, Int.cast_natCast]; exact ⟨by linarith, by linarith⟩

private lemma sum_log_primeSlice (n k : ℕ) :
    (∑ p ∈ primeSlice n k, Real.log (p : ℝ)) =
      Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 1 / 2)) -
        Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 2 / 3)) := by
  set a := ⌊(n : ℝ) / ((k : ℝ) + 2 / 3)⌋₊
  set b := ⌊(n : ℝ) / ((k : ℝ) + 1 / 2)⌋₊
  have hab : a ≤ b := Nat.floor_mono
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith))
  have hsub : (Finset.Ioc 0 a).filter Nat.Prime ⊆ (Finset.Ioc 0 b).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hab)
  have hsdiff : ((Finset.Ioc 0 b).filter Nat.Prime) \ ((Finset.Ioc 0 a).filter Nat.Prime) =
      primeSlice n k := by
    ext p; simp only [primeSlice, a, b, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨⟨hp0, hpb⟩, hp⟩, hnot⟩ ↦ ⟨⟨?_, hpb⟩, hp⟩,
      fun ⟨⟨hpa, hpb⟩, hp⟩ ↦ ⟨⟨⟨hp.pos, hpb⟩, hp⟩, fun h ↦ by omega⟩⟩
    by_contra hle; exact hnot ⟨⟨hp0, by omega⟩, hp⟩
  rw [Chebyshev.theta, Chebyshev.theta, ← hsdiff, Finset.sum_sdiff_eq_sub hsub]

private lemma log_phiProd_bounds_of_large {K n : ℕ} (hK : 1 ≤ K) (hn : 18 * (K + 1) ^ 2 ≤ n) :
    (∑ k ∈ Finset.range K, (Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 1 / 2)) -
      Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 2 / 3)))) ≤ Real.log (phiProd n : ℝ) ∧
    Real.log (phiProd n : ℝ) ≤ (∑ k ∈ Finset.range K,
      (Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 1 / 2)) -
        Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 2 / 3)))) + Real.log 4 * ((n : ℝ) / (K : ℝ)) := by
  have hlog_eq : Real.log (phiProd n : ℝ) = ∑ p ∈ primeSet n, Real.log (p : ℝ) := by
    rw [phiProd_def, Nat.cast_prod,
      Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (mem_primeSet_iff_nat.mp hp).1.ne_zero]
  set U : Finset ℕ := (Finset.range K).biUnion (primeSlice n)
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint (primeSlice n) := fun k₁ _ k₂ _ hk ↦
    Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hk <| Int.ofNat.inj <|
      (floor_eq_of_mem_primeSlice hp₁).symm.trans (floor_eq_of_mem_primeSlice hp₂)
  have hsum_U : (∑ p ∈ U, Real.log (p : ℝ)) = ∑ k ∈ Finset.range K,
      (Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 1 / 2)) -
        Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 2 / 3))) := by
    rw [Finset.sum_biUnion hdisj]; exact Finset.sum_congr rfl fun k _ ↦ sum_log_primeSlice n k
  have hthresh : max (17 : ℝ) (Real.sqrt (10 * (n : ℝ))) ≤ (n : ℝ) / ((K : ℝ) + 2 / 3) := by
    have hn_r : 18 * ((K : ℝ) + 1) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hK_pos : (0 : ℝ) < (K : ℝ) + 2 / 3 := by positivity
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    refine max_le ((le_div_iff₀ hK_pos).mpr (by nlinarith)) ?_
    rw [Real.sqrt_le_left (div_nonneg (Nat.cast_nonneg n) hK_pos.le), div_pow,
      le_div_iff₀ (sq_pos_of_pos hK_pos)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK_pos.le
      (by linarith : (K : ℝ) + 2 / 3 ≤ (K : ℝ) + 1) 2) (by positivity : (0 : ℝ) ≤ 10 * (n : ℝ))]
  have hU_sub : U ⊆ primeSet n := fun p hp ↦ by
    obtain ⟨k, hk_mem, hp_slice⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpr, hlo, hhi⟩ := mem_primeSlice_iff.mp hp_slice
    have hfr : Int.fract ((n : ℝ) / (p : ℝ)) = (n : ℝ) / (p : ℝ) - (k : ℝ) := by
      rw [Int.fract, floor_eq_of_mem_primeSlice hp_slice, Int.cast_natCast]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk_mem).le
    have h1 : (n : ℝ) / ((k : ℝ) + 2 / 3) < (p : ℝ) :=
      (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hp_pos).mp hhi |>.trans_eq (mul_comm _ _))
    have h2 : (n : ℝ) / ((K : ℝ) + 2 / 3) ≤ (n : ℝ) / ((k : ℝ) + 2 / 3) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
    exact mem_primeSet_iff.mpr ⟨hpr, (hthresh.trans h2).trans_lt h1, by linarith, by linarith⟩
  have htail_sub : primeSet n \ U ⊆ (Finset.Ioc 0 ⌊(n : ℝ) / (K : ℝ)⌋₊).filter Nat.Prime :=
    fun p hp ↦ by
      obtain ⟨hp_mem, hp_notU⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpr, _, hfr_lo, hfr_hi⟩ := mem_primeSet_iff.mp hp_mem
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      set k : ℕ := ⌊(n : ℝ) / (p : ℝ)⌋.toNat
      have hk_cast : (k : ℝ) = (⌊(n : ℝ) / (p : ℝ)⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg
          (Int.floor_nonneg.mpr (div_nonneg (Nat.cast_nonneg n) hp_pos.le))
      have hfr_eq : Int.fract ((n : ℝ) / (p : ℝ)) = (n : ℝ) / (p : ℝ) - (k : ℝ) := by
        rw [Int.fract, hk_cast]
      have hp_slice : p ∈ primeSlice n k := mem_primeSlice_iff.mpr ⟨hpr, by linarith, by linarith⟩
      have hK_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_of_not_gt fun hlt ↦
        hp_notU (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hlt, hp_slice⟩))
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hp_le_r : (p : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
        have h1 : (K : ℝ) ≤ (n : ℝ) / (p : ℝ) := by linarith
        rw [le_div_iff₀ hp_pos] at h1; rw [le_div_iff₀ hK_pos]; linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨hpr.pos, (Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg n) hK_pos.le)).mpr hp_le_r⟩, hpr⟩
  rw [hlog_eq, ← Finset.sum_sdiff hU_sub, hsum_U]
  have htail_nn : 0 ≤ ∑ p ∈ primeSet n \ U, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p
  have htail_le := (Finset.sum_le_sum_of_subset_of_nonneg htail_sub
    fun p _ _ ↦ Real.log_natCast_nonneg p).trans
    (Chebyshev.theta_le_log4_mul_x (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg K)))
  exact ⟨by linarith, by linarith⟩

/-- Logarithmic asymptotic of $\Phi_n$:
$\lim_{n \to \infty} \frac{\log \Phi_n}{n} =
\frac{\pi}{2\sqrt{3}} - \log \frac{3\sqrt{3}}{4}$. -/
theorem tendsto_log_phiProd_div :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (phiProd n : ℝ) / (n : ℝ))
      Filter.atTop (nhds phiAsympConst) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hpartial := (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (by linarith))) phiAsympConst).mp hasSum_phiAsympConst
  have hevK : ∀ᶠ K : ℕ in atTop, 1 ≤ K ∧
      |(∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 2 / 3))) -
          phiAsympConst| < ε / 3 ∧ Real.log 4 / (K : ℝ) < ε / 3 := by
    have h2 := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hpartial) (ε / 3) (by positivity))
    have h3 := ((tendsto_const_nhds (x := Real.log 4)).div_atTop
      tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))
    filter_upwards [eventually_ge_atTop 1, h2, h3] with K hK1 hK2 hK3
    rw [Real.dist_eq] at hK2; exact ⟨hK1, hK2, hK3⟩
  obtain ⟨K, hK1, hK_sum, hK_tail⟩ := hevK.exists
  set P_K : ℝ := ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 2 / 3))
  have hS_tendsto : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range K,
      (Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 1 / 2)) -
        Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 2 / 3)))) / (n : ℝ)) atTop (nhds P_K) := by
    simpa only [Finset.sum_div] using tendsto_finsetSum (Finset.range K) fun k _ ↦ by
      simpa only [sub_div] using
        (tendsto_theta_div_const_div (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2)).sub
          (tendsto_theta_div_const_div (by positivity : (0 : ℝ) < (k : ℝ) + 2 / 3))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hS_tendsto) (ε / 3) (by positivity)
  refine ⟨max N₁ (18 * (K + 1) ^ 2), fun n hn ↦ ?_⟩
  have hn2 : 18 * (K + 1) ^ 2 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  obtain ⟨hlo, hhi⟩ := log_phiProd_bounds_of_large hK1 hn2
  set S_n : ℝ := (∑ k ∈ Finset.range K, (Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 1 / 2)) -
    Chebyshev.theta ((n : ℝ) / ((k : ℝ) + 2 / 3)))) / (n : ℝ)
  have hlo_div : S_n ≤ Real.log (phiProd n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hlo hn_pos.le
  have hhi_div : Real.log (phiProd n : ℝ) / (n : ℝ) ≤ S_n + Real.log 4 / (K : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hhi hn_pos.le
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [add_div, show Real.log 4 * ((n : ℝ) / (K : ℝ)) / (n : ℝ) = Real.log 4 / (K : ℝ) by
      field_simp [hn_pos.ne', hK_ne]] at h1
  have hSn_close : |S_n - P_K| < ε / 3 := by
    have hdist := hN₁ n ((le_max_left _ _).trans hn); rwa [Real.dist_eq] at hdist
  rw [Real.dist_eq, abs_lt]; rw [abs_lt] at hK_sum hSn_close; exact ⟨by linarith, by linarith⟩

/-- Prime Number Theorem asymptotic for $\mathrm{lcm}(1, 2, \dots, 4n)$:
$\lim_{n \to \infty} \frac{\log \mathrm{lcm}(1, 2, \dots, 4n)}{n} = 4$. -/
theorem tendsto_log_lcmFourN_div :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (lcmFourN n : ℝ) / (n : ℝ)) Filter.atTop (nhds 4) := by
  have hbase := PaperLib.Nat.tendsto_log_progressionLcm_div
    zero_lt_one zero_lt_one (Nat.coprime_one_left 1)
  rw [Nat.cast_one, PaperLib.Nat.coprimeRecipMean_one, mul_one] at hbase
  have hshift : Tendsto (fun n : ℕ ↦ 4 * n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun n hn ↦ by omega⟩
  have hratio : Tendsto (fun n : ℕ ↦ ((4 * n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 4) := by
    refine (show Tendsto (fun n : ℕ ↦ (4 : ℝ) - 1 / (n : ℝ)) atTop (nhds 4) by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * n)]; push_cast; field_simp [hn_ne]
  have hprod := (hbase.comp hshift).mul hratio; rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlcm : PaperLib.Nat.progressionLcm 1 1 (4 * n - 1) = lcmFourN n := by
    rw [PaperLib.Nat.progressionLcm_one_one, show 4 * n - 1 + 1 = 4 * n by omega, lcmFourN_def]
  have hm_ne : ((4 * n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp_apply]; rw [hlcm]; field_simp [hm_ne]

/-- Logarithmic asymptotic of the reduced least common multiple $L_n$:
$\lim_{n \to \infty} \frac{\log L_n}{n} = 4 - \left(\frac{\pi}{2\sqrt{3}} -
\log \frac{3\sqrt{3}}{4}\right)$. -/
theorem tendsto_log_reducedLcm_div :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (reducedLcm n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (4 - phiAsympConst)) := by
  refine (tendsto_log_lcmFourN_div.sub tendsto_log_phiProd_div).congr fun n ↦ ?_
  rw [← phiProd_mul_reducedLcm n, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr (phiProd_ne_zero n))
      (Nat.cast_ne_zero.mpr (reducedLcm_ne_zero n))]
  ring

/-! ### Certified $10$-digit rational enclosures -/

private lemma log_bounds_of_div {u a b c : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (heq : (1 + u) / (1 - u) = c) (n : ℕ)
    (ha : a < 2 * ∑ i ∈ Finset.range n, u ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
    (hb : 2 * ((∑ i ∈ Finset.range n, u ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
        u ^ (2 * n + 1) / (1 - u ^ 2)) < b) : a < Real.log c ∧ Real.log c < b := by
  have hlo := Real.sum_range_le_log_div hu0 hu1 n
  have hhi := Real.log_div_le_sum_range_add hu0 hu1 n
  rw [heq] at hlo hhi; exact ⟨by linarith, by linarith⟩

private lemma log_two_bounds_d12 :
    (693147180559 / 1000000000000 : ℝ) < Real.log 2 ∧
      Real.log 2 < 693147180563 / 1000000000000 := by
  refine log_bounds_of_div (u := 1 / 3) (by norm_num) (by norm_num) (by norm_num) 12 ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]

private lemma log_five_div_four_bounds_d12 :
    (223143551314 / 1000000000000 : ℝ) < Real.log (5 / 4) ∧
      Real.log (5 / 4) < 223143551316 / 1000000000000 := by
  refine log_bounds_of_div (u := 1 / 9) (by norm_num) (by norm_num) (by norm_num) 6 ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]

private lemma log_three_div_two_bounds_d12 :
    (405465108108 / 1000000000000 : ℝ) < Real.log (3 / 2) ∧
      Real.log (3 / 2) < 405465108109 / 1000000000000 := by
  refine log_bounds_of_div (u := 1 / 5) (by norm_num) (by norm_num) (by norm_num) 9 ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]

/-- Certified $10$-digit rational enclosure for $\log 2$:
$0.6931471805 < \log 2 < 0.6931471806$. -/
theorem log_two_bounds :
    (6931471805 / 10000000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6931471806 / 10000000000 := by
  obtain ⟨hlo, hhi⟩ := log_two_bounds_d12; exact ⟨by linarith, by linarith⟩

/-- Certified $10$-digit rational enclosure for $\log 5$:
$1.6094379124 < \log 5 < 1.6094379125$. -/
theorem log_five_bounds :
    (16094379124 / 10000000000 : ℝ) < Real.log 5 ∧ Real.log 5 < 16094379125 / 10000000000 := by
  obtain ⟨h2_lo, h2_hi⟩ := log_two_bounds_d12
  obtain ⟨h54_lo, h54_hi⟩ := log_five_div_four_bounds_d12
  have hsplit : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    calc Real.log 5 = Real.log ((2 * 2) * (5 / 4)) := by norm_num
      _ = Real.log (2 * 2) + Real.log (5 / 4) := Real.log_mul (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 + Real.log (5 / 4) := by
        rw [Real.log_mul (by norm_num) (by norm_num)]; ring
  rw [hsplit]; exact ⟨by linarith, by linarith⟩

/-- Certified $10$-digit rational enclosure for `phiAsympConst`:
$0.6452756102 < \frac{\pi}{2\sqrt{3}} - \log \frac{3\sqrt{3}}{4} < 0.6452756103$. -/
theorem phiAsympConst_bounds :
    (6452756102 / 10000000000 : ℝ) < phiAsympConst ∧
      phiAsympConst < 6452756103 / 10000000000 := by
  obtain ⟨h2_lo, h2_hi⟩ := log_two_bounds_d12
  obtain ⟨h32_lo, h32_hi⟩ := log_three_div_two_bounds_d12
  have hs3_lo : (1732050807568 / 1000000000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < 1732050807569 / 1000000000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  have hdiv_lo : (314159265358979323846 / 100000000000000000000 : ℝ) /
      (2 * (1732050807569 / 1000000000000 : ℝ)) < Real.pi / (2 * Real.sqrt 3) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hdiv_hi : Real.pi / (2 * Real.sqrt 3) <
      (314159265358979323847 / 100000000000000000000 : ℝ) /
        (2 * (1732050807568 / 1000000000000 : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    calc Real.log 3 = Real.log (2 * (3 / 2)) := by norm_num
      _ = Real.log 2 + Real.log (3 / 2) := Real.log_mul (by norm_num) (by norm_num)
  have hlog_eq : Real.log (3 * Real.sqrt 3 / 4) =
      (3 / 2 : ℝ) * Real.log (3 / 2) - (1 / 2 : ℝ) * Real.log 2 := by
    rw [log_three_mul_sqrt_three_div_four, hlog3]; ring
  rw [phiAsympConst_def, hlog_eq]; exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2608_19782
