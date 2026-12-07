module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanPrimePower
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.GaussSum.WeightedGaussSum.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Radical.NatInt
public import Papers.arxiv_2608_07198.DivisorTools
public import Papers.arxiv_2608_07198.FractionalDivisor

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Arithmetic Application Tools and Local Factors

Formalizes Section 2.6, Theorem 1.4 (`thm:local`), and Section 5.2 of Nicolas Robles,
"Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`): radical/smooth
decompositions, Ramanujan sums (`lem:ramanujan`, `lem_ramanujan_kluyver`, `lem_ramanujan_one`,
`lem:cq-mult`, `lem_cq_mult`), twisted Gauss sums and character Fourier expansion (`lem:fourier`),
smooth-number sums (`lem:rad-sums`), local Dirichlet series $\sigma_{p^k}(s)$ and $\Sigma_q(s)$
(`lem:Sigma`), character reduction (`lem:reduction`), and local factors $g_z(q)$
(`lem:gz-primepower`, `thm:local`).
-/

public section

namespace Papers.arxiv_2608_07198

open Finset Filter
open scoped Topology ArithmeticFunction.Moebius

/-! ### Shared finite-product helpers -/

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization, ← Finsupp.prod]; exact Nat.prod_factorization_pow_eq_self hn

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) {s : Finset ι}
    {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (by simpa using h) hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h; rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma map_prod_coprime {M ι : Type*} [CommMonoid M] (g : ℕ → M) (hg1 : g 1 = 1)
    (hgm : ∀ {a b : ℕ}, Nat.Coprime a b → g (a * b) = g a * g b) (S : Finset ι) (f : ι → ℕ)
    (hcop : Set.Pairwise (S : Set ι) fun i j ↦ Nat.Coprime (f i) (f j)) :
    g (∏ i ∈ S, f i) = ∏ i ∈ S, g (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hg1]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      hgm (Nat.Coprime.prod_right fun j hj ↦ hcop (Finset.mem_insert_self i S)
        (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))),
      ih (hcop.mono (Finset.subset_insert i S))]

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private lemma padicValNat_prime_pow_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    padicValNat p (p ^ k) = k := by
  rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow (hp := ⟨hp⟩)]

/-! ### Radical and $q$-part decomposition -/

/-- The radical $\mathrm{rad}(n) = \prod_{p \mid n} p$ of $n \in \mathbb{N}$. -/
noncomputable abbrev rad (n : ℕ) : ℕ := UniqueFactorizationMonoid.radical n

/-- Prime-factor product formula for `rad`. -/
theorem rad_def (n : ℕ) : rad n = ∏ p ∈ n.primeFactors, p := Nat.radical_eq_prod_primeFactors

/-- Value $\mathrm{rad}(0) = 1$. -/
theorem rad_zero : rad 0 = 1 := by simp

/-- Value $\mathrm{rad}(1) = 1$. -/
theorem rad_one : rad 1 = 1 := by simp

/-- Positivity of `rad n`. -/
theorem rad_pos (n : ℕ) : 0 < rad n := Nat.radical_pos n

/-- For $q \ge 1$, $\mathrm{rad}(a) \mid q$ iff every prime factor of $a$ divides $q$. -/
theorem rad_dvd_iff_primeFactors_subset {a q : ℕ} (hq : 1 ≤ q) :
    rad a ∣ q ↔ a.primeFactors ⊆ q.primeFactors := Nat.radical_dvd_iff (by omega)

private lemma rad_dvd_self (n : ℕ) : rad n ∣ n :=
  UniqueFactorizationMonoid.radical_dvd_self

private lemma coprime_of_rad_dvd_of_coprime {a b q : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ q)
    (h1 : rad a ∣ q) (h2 : Nat.Coprime b q) : Nat.Coprime a b := by
  by_contra hnot
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors
    ((rad_dvd_iff_primeFactors_subset hq).mp h1 (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩))
  exact hp.not_dvd_one (h2.gcd_eq_one ▸ Nat.dvd_gcd hpb hpq)

private def qPart (q n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ∈ q.primeFactors), p ^ n.factorization p

private def qCoprimePart (q n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ∉ q.primeFactors), p ^ n.factorization p

private lemma qPart_spec {q n : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    1 ≤ qPart q n ∧ 1 ≤ qCoprimePart q n ∧ rad (qPart q n) ∣ q ∧
      Nat.Coprime (qCoprimePart q n) q ∧ qPart q n * qCoprimePart q n = n := by
  have hpa : 1 ≤ qPart q n := Finset.prod_pos fun _ hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hpb : 1 ≤ qCoprimePart q n := Finset.prod_pos fun _ hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hmul : qPart q n * qCoprimePart q n = n := by
    rw [qPart, qCoprimePart, Finset.prod_filter_mul_prod_filter_not]
    exact prod_primeFactors_pow_factorization (by omega)
  have hrad : rad (qPart q n) ∣ q := by
    rw [rad_dvd_iff_primeFactors_subset hq]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod hpp (Nat.dvd_of_mem_primeFactors hp)
    have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hpp
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp (hpp.dvd_of_dvd_pow hpr)
    exact hpeq ▸ (Finset.mem_filter.mp hr).2
  have hcop : Nat.Coprime (qCoprimePart q n) q := Nat.Coprime.prod_left fun p hp ↦ by
    have hpm := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm.1
    exact Nat.Coprime.pow_left _ (hpp.coprime_iff_not_dvd.mpr fun hd ↦
      hpm.2 (Nat.mem_primeFactors.mpr ⟨hpp, hd, by omega⟩))
  exact ⟨hpa, hpb, hrad, hcop, hmul⟩

/-- Unique $q$-part decomposition $n = ab$ with $\mathrm{rad}(a) \mid q$ and $(b, q) = 1$. -/
theorem exists_unique_qPart_decomp {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ rad p.1 ∣ q ∧ Nat.Coprime p.2 q ∧ p.1 * p.2 = n := by
  refine ⟨(qPart q n, qCoprimePart q n), qPart_spec hn hq, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, hrad, hcop, hmul⟩
  have hs := qPart_spec hn hq
  have ha_eq : a = qPart q n := Nat.eq_of_factorization_eq (by omega) (by omega) fun p ↦ by
    by_cases hp : p.Prime
    · by_cases hpq : p ∈ q.primeFactors
      · have hpd := Nat.dvd_of_mem_primeFactors hpq
        have hb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hpb ↦
          hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb hpd)
        have hqb0 : (qCoprimePart q n).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hpb ↦
            hp.not_dvd_one (hs.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd hpb hpd)
        have h1 := congrArg (fun m ↦ m.factorization p) (hmul.trans hs.2.2.2.2.symm)
        rwa [Nat.factorization_mul (by omega) (by omega),
          Nat.factorization_mul (by omega) (by omega),
          Finsupp.add_apply, Finsupp.add_apply, hb0, hqb0, add_zero, add_zero] at h1
      · have h0 : ∀ x, rad x ∣ q → x.factorization p = 0 := fun x hx ↦ by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact fun h ↦ hpq ((rad_dvd_iff_primeFactors_subset hq).mp hx h)
        rw [h0 a hrad, h0 (qPart q n) hs.2.2.1]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hb_eq : b = qCoprimePart q n := Nat.eq_of_mul_eq_mul_left (by omega : 0 < qPart q n) <|
    calc qPart q n * b = a * b := by rw [← ha_eq]
      _ = n := hmul
      _ = qPart q n * qCoprimePart q n := hs.2.2.2.2.symm
  exact Prod.ext ha_eq hb_eq

/-! ### Ramanujan sums: Lemma `lem:ramanujan` and Lemma `lem:cq-mult` -/

private lemma filter_Icc_coprime_eq_range {q : ℕ} (hq : 2 ≤ q) :
    (Finset.Icc 1 q).filter (fun c ↦ Nat.Coprime c q) =
      (Finset.range q).filter (fun c ↦ Nat.Coprime c q) := by
  ext c; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hcq⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨hcq, hcop⟩ ↦ ⟨⟨?_, by omega⟩, hcop⟩⟩
  · rcases eq_or_lt_of_le hcq with rfl | hlt
    · have : c = 1 := by simpa using hcop.gcd_eq_one
      omega
    · exact hlt
  · by_contra h0; have hc0 : c = 0 := by omega
    subst hc0; have : q = 1 := by simpa using hcop.gcd_eq_one
    omega

/-- Representation of `ZMod.ramanujanSum` over $1 \le c \le q$, $(c, q) = 1$, via `stdExp`. -/
theorem ramanujanSum_eq_sum_stdExp {q : ℕ} [NeZero q] (m : ℤ) :
    ZMod.ramanujanSum q (m : ZMod q) =
      ∑ c ∈ (Finset.Icc 1 q).filter (fun c ↦ Nat.Coprime c q),
        CircleMethod.stdExp ((((c : ℤ) * m : ℤ) : ℝ) / (q : ℝ)) := by
  have hterm : ∀ c : ℕ, CircleMethod.stdExp ((((c : ℤ) * m : ℤ) : ℝ) / (q : ℝ)) =
      ZMod.stdAddChar ((m : ZMod q) * (c : ZMod q)) := fun c ↦ by
    rw [CircleMethod.stdExp_div_eq_stdAddChar]; push_cast; rw [mul_comm]
  simp_rw [hterm]; rw [ZMod.ramanujanSum_eq_sum_coprime]
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · obtain rfl : q = 1 := by have := NeZero.pos q; omega
    simp [Finset.Icc_self]
  · rw [filter_Icc_coprime_eq_range hq2]

/-- Kluyver's formula (`lem:ramanujan`(i)) for `ZMod.ramanujanSum`. -/
theorem lem_ramanujan_kluyver {q : ℕ} [NeZero q] (m : ℤ) :
    ZMod.ramanujanSum q (m : ZMod q) =
      ((∑ d ∈ (Int.gcd m q).divisors, (d : ℤ) * μ (q / d) : ℤ) : ℂ) := by
  rw [ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.intRamanujanSum_def]

/-- Coprime evaluation $c_q(1) = \mu(q)$ (`lem:ramanujan`(i)). -/
theorem lem_ramanujan_one {q : ℕ} [NeZero q] : ZMod.ramanujanSum q 1 = (μ q : ℂ) :=
  ZMod.ramanujanSum_one q

/-- Prime-power evaluation of $c_{p^k}(m)$ by $j = v_p(\gcd(m, p^k))$ (`lem:ramanujan`(ii)). -/
theorem lem_ramanujan_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m : ℤ) :
    let j := padicValNat p (Int.gcd m (p ^ k))
    ZMod.intRamanujanSum (p ^ k) m =
      if j = k then ((p ^ k).totient : ℤ)
      else if j = k - 1 then -(p ^ (k - 1) : ℤ)
      else 0 := by
  intro j
  have hgcd_dvd : Int.gcd m (p ^ k) ∣ p ^ k := by
    simpa [Nat.cast_pow] using Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right m ((p ^ k : ℕ) : ℤ))
  obtain ⟨r, hr_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp hgcd_dvd
  have hj_eq : j = r := by dsimp [j]; rw [hgcd_eq, padicValNat_prime_pow_eq hp]
  have hdvd : ∀ t ≤ k, ((p ^ t : ℕ) : ℤ) ∣ m ↔ t ≤ j := fun t ht ↦ by
    rw [hj_eq]
    constructor
    · intro h
      have h1 := Int.dvd_gcd h (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p ht))
      rw [Nat.cast_pow] at h1
      rwa [hgcd_eq, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h1
    · intro h
      have h1 : p ^ t ∣ Int.gcd m (p ^ k) := by
        rwa [hgcd_eq, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      exact (Int.natCast_dvd_natCast.mpr h1).trans (Int.gcd_dvd_left _ _)
  rw [ZMod.intRamanujanSum_prime_pow_ite_dvd hp hk m]
  have hjk : ((p ^ k : ℤ) ∣ m) ↔ j = k := by
    simpa [Nat.cast_pow] using (hdvd k le_rfl).trans ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hjk1 : ((p ^ (k - 1) : ℤ) ∣ m) ↔ k - 1 ≤ j := by
    simpa [Nat.cast_pow] using hdvd (k - 1) (Nat.sub_le k 1)
  by_cases h1 : j = k
  · rw [ite_eq_left (hjk.mpr h1), ite_eq_left h1]
  · rw [ite_eq_right (mt hjk.mp h1), ite_eq_right h1]
    by_cases h2 : j = k - 1
    · rw [ite_eq_left (hjk1.mpr (by omega)), ite_eq_left h2]
    · rw [ite_eq_right (mt hjk1.mp (by omega)), ite_eq_right h2]

/-- Divisor-product bound $|c_q(m)| \le (q, m)\,\tau((q, m))$ (`lem:ramanujan`(iii)). -/
theorem lem_ramanujan_abs_le (q : ℕ) (m : ℤ) :
    |(ZMod.intRamanujanSum q m : ℝ)| ≤ (Int.gcd m q : ℝ) * (tauFunc 2 (Int.gcd m q) : ℝ) := by
  rw [ZMod.intRamanujanSum_def, Int.cast_sum, tauFunc_two_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ d ∈ (Int.gcd m q).divisors, |(((d : ℤ) * μ (q / d) : ℤ) : ℝ)|
        ≤ ∑ _d ∈ (Int.gcd m q).divisors, (Int.gcd m q : ℝ) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hmu : |(μ (q / d) : ℝ)| ≤ 1 := by
        by_cases hsq : Squarefree (q / d)
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      have hd_le : (d : ℝ) ≤ (Int.gcd m q : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
          (Nat.dvd_of_mem_divisors hd)
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      exact (mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg d)).trans (by linarith)
    _ = (Int.gcd m q : ℝ) * ((Int.gcd m q).divisors.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Modulus multiplicativity $c_{q_1 q_2}(m) = c_{q_1}(m)\,c_{q_2}(m)$ (`lem:cq-mult`). -/
theorem lem_cq_mult {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (m : ℤ) :
    ZMod.intRamanujanSum (q₁ * q₂) m =
      ZMod.intRamanujanSum q₁ m * ZMod.intRamanujanSum q₂ m :=
  ZMod.intRamanujanSum_mul_of_coprime hcop m

/-! ### Twisted Gauss sums and Fourier expansion: Lemma `lem:fourier` -/

/-- Twisted Gauss sum $\tau(\chi, m) = \sum_{1 \le c \le q,\,(c,q)=1} \chi(c)\,e(mc/q)$. -/
noncomputable abbrev twistedGaussSum {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) : ℂ :=
  PaperLib.DirichletCharacter.gaussSumAt χ (m : ℂ)

/-- Filtered-sum formula for `twistedGaussSum`. -/
theorem twistedGaussSum_def {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) :
    twistedGaussSum χ m =
      ∑ c ∈ (Finset.Icc 1 q).filter (fun c ↦ Nat.Coprime c q),
        χ (c : ZMod q) * CircleMethod.stdExp (((m * (c : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [twistedGaussSum, PaperLib.DirichletCharacter.gaussSumAt_def]
    simp
  · have : NeZero q := ⟨hq⟩
    rw [twistedGaussSum, PaperLib.DirichletCharacter.gaussSumAt_def]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun c _ ↦ ?_)
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime c q).mp
        fun h ↦ hnot (Finset.mem_filter.mpr ⟨hc, h⟩)), zero_mul]
    · rw [CircleMethod.stdExp_def]; congr 2; push_cast; ring

/-- At the principal character $\chi_0 = 1$, $\tau(1, m) = c_q(m)$. -/
theorem twistedGaussSum_one {q : ℕ} [NeZero q] (m : ℤ) :
    twistedGaussSum (1 : DirichletCharacter ℂ q) m = ZMod.ramanujanSum q (m : ZMod q) := by
  rw [twistedGaussSum_def, ramanujanSum_eq_sum_stdExp]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr (Finset.mem_filter.mp hc).2
  rw [MulChar.one_apply hu, one_mul, mul_comm (m : ℤ) (c : ℤ)]

private lemma card_Icc_filter_coprime (q : ℕ) :
    ((Finset.Icc 1 q).filter (fun c ↦ Nat.Coprime c q)).card = q.totient := by
  rcases lt_or_ge q 2 with hq2 | hq2
  · interval_cases q <;> decide
  · rw [filter_Icc_coprime_eq_range hq2, Nat.totient_eq_card_coprime]
    congr 1; ext c; simp [Nat.coprime_comm]

/-- Triangle bound $|\tau(\chi, m)| \le \varphi(q)$ (`lem:fourier`). -/
theorem norm_twistedGaussSum_le {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) :
    ‖twistedGaussSum χ m‖ ≤ (q.totient : ℝ) := by
  rw [twistedGaussSum_def]
  refine (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun c _ ↦ ?_).trans_eq
      (by simp [card_Icc_filter_coprime])
  rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; exact χ.norm_le_one _

private lemma isUnit_intCast_of_isCoprime {q : ℕ} {b : ℤ} (hb : IsCoprime b (q : ℤ)) :
    IsUnit (b : ZMod q) := by
  obtain ⟨u, v, huv⟩ := hb
  refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod q), ?_⟩
  have hcast := congrArg (Int.cast (R := ZMod q)) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    add_zero, Int.cast_one] at hcast
  rwa [mul_comm] at hcast

/-- Fourier expansion of $e(mb/q)$ in Dirichlet characters modulo $q$ (`lem:fourier`). -/
theorem lem_fourier {q : ℕ} (hq : 1 ≤ q) (m b : ℤ) (hb : IsCoprime b (q : ℤ)) :
    CircleMethod.stdExp (((m * b : ℤ) : ℝ) / (q : ℝ)) =
      ((q.totient : ℂ)⁻¹) *
        ∑ χ : DirichletCharacter ℂ q, star (χ (b : ZMod q)) * twistedGaussSum χ m := by
  have : NeZero q := ⟨by omega⟩
  have hbu' : IsUnit (b : ZMod q) := isUnit_intCast_of_isCoprime hb
  have hphi_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have ⟨u, hu⟩ := hbu'
  have hinv_u : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = (b : ZMod q)⁻¹ := by
    have hmul : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = (u : ZMod q) * (b : ZMod q)⁻¹ := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, hu, mul_comm]
      exact (((ZMod.inv_mul_eq_one_of_isUnit hbu') _).mpr rfl).symm
    simpa [← mul_assoc, ← Units.val_mul] using
      congrArg (fun x ↦ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x) hmul
  have hstar : ∀ χ : DirichletCharacter ℂ q, star (χ (b : ZMod q)) = χ (b : ZMod q)⁻¹ := fun χ ↦ by
    rw [MulChar.star_apply', ← hu, MulChar.inv_apply, Ring.inverse_unit, hinv_u, hu]
  have hswap : (∑ χ : DirichletCharacter ℂ q, star (χ (b : ZMod q)) * twistedGaussSum χ m) =
      ∑ c ∈ (Finset.Icc 1 q).filter (fun c ↦ Nat.Coprime c q),
        (if (b : ZMod q) = (c : ZMod q) then (q.totient : ℂ) else 0) *
          CircleMethod.stdExp (((m * (c : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
    simp_rw [twistedGaussSum_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu' (c : ZMod q), Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ ↦ by rw [hstar χ, mul_assoc]
  rw [hswap]
  let c₀ : ℕ := if (b : ZMod q).val = 0 then q else (b : ZMod q).val
  have hc₀_eq : (c₀ : ZMod q) = (b : ZMod q) := by
    dsimp [c₀]; split_ifs with h0
    · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero _).mp h0).symm
    · exact ZMod.natCast_zmod_val _
  have hc₀_mem : c₀ ∈ (Finset.Icc 1 q).filter (fun c ↦ Nat.Coprime c q) := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ?_, (ZMod.isUnit_iff_coprime c₀ q).mp (hc₀_eq ▸ hbu')⟩
    dsimp [c₀]; split_ifs with h0
    · exact ⟨hq, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, (ZMod.val_lt _).le⟩
  rw [Finset.sum_eq_single c₀]
  · rw [ite_eq_left hc₀_eq.symm, ← mul_assoc, inv_mul_cancel₀ hphi_ne, one_mul,
      CircleMethod.stdExp_div_eq_stdAddChar, CircleMethod.stdExp_div_eq_stdAddChar]
    push_cast; rw [hc₀_eq]
  · intro c hc hne
    have hneq : (b : ZMod q) ≠ (c : ZMod q) := fun heq ↦ hne <| by
      have hcI := Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
      have hc₀I := Finset.mem_Icc.mp (Finset.mem_filter.mp hc₀_mem).1
      have hmod : c % q = c₀ % q := by
        simpa [ZMod.val_natCast] using congrArg ZMod.val (heq.symm.trans hc₀_eq.symm)
      rcases eq_or_lt_of_le hcI.2 with rfl | hclt <;>
        rcases eq_or_lt_of_le hc₀I.2 with hc₀q | hc₀lt
      · exact hc₀q.symm
      · rw [Nat.mod_self, Nat.mod_eq_of_lt hc₀lt] at hmod; omega
      · rw [hc₀q, Nat.mod_self, Nat.mod_eq_of_lt hclt] at hmod; omega
      · rwa [Nat.mod_eq_of_lt hclt, Nat.mod_eq_of_lt hc₀lt] at hmod
    rw [ite_eq_right hneq, zero_mul]
  · exact fun hnot ↦ absurd hc₀_mem hnot

/-! ### Finite-prime Euler products and Lemma `lem:rad-sums` -/

private lemma hasSum_prod_pi_of_summable_norm {R : Type*} [NormedCommRing R] [CompleteSpace R]
    (S : Finset ℕ) (F : ℕ → ℕ → R) (hF : ∀ p ∈ S, Summable fun j ↦ ‖F p j‖) :
    Summable (fun g : S → ℕ ↦ ‖∏ p : S, F p.1 (g p)‖) ∧
      HasSum (fun g : S → ℕ ↦ ∏ p : S, F p.1 (g p)) (∏ p ∈ S, ∑' j : ℕ, F p j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let g₀ : ↑(∅ : Finset ℕ) → ℕ := fun p ↦ False.elim (Finset.notMem_empty p.1 p.2)
    have huniq : ∀ g : ↑(∅ : Finset ℕ) → ℕ, g = g₀ :=
      fun g ↦ funext fun p ↦ False.elim (Finset.notMem_empty p.1 p.2)
    refine ⟨(hasSum_single g₀ fun g hg ↦ absurd (huniq g) hg).summable, ?_⟩
    rw [Finset.prod_empty]
    exact (hasSum_single (f := fun _ : ↑(∅ : Finset ℕ) → ℕ ↦ (1 : R)) g₀
      fun g hg ↦ absurd (huniq g) hg).congr_fun fun _ ↦ by simp
  | insert p S hp ih =>
    have hpS := hF p (Finset.mem_insert_self p S)
    obtain ⟨hSn, hSs⟩ := ih fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)
    let eOpt : Option S ≃ ↑(insert p S) :=
      { toFun := fun o ↦ match o with
          | none => ⟨p, Finset.mem_insert_self p S⟩
          | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        invFun := fun x ↦ if h : x.1 = p then none
          else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some x =>
            have hne : x.1 ≠ p := fun h ↦ hp (h ▸ x.2)
            simp [hne]
        right_inv := fun x ↦ by
          by_cases hx : x.1 = p
          · apply Subtype.ext; simp [hx]
          · apply Subtype.ext; simp [hx] }
    let e : (ℕ × (S → ℕ)) ≃ (↑(insert p S) → ℕ) :=
      { toFun := fun ⟨j, g⟩ x ↦ match eOpt.symm x with | none => j | some y => g y
        invFun := fun h ↦ (h (eOpt none), fun y ↦ h (eOpt (some y)))
        left_inv := fun ⟨j, g⟩ ↦ by ext <;> simp
        right_inv := fun h ↦ by
          funext x
          have hx := eOpt.apply_symm_apply x
          cases ho : eOpt.symm x with
          | none => rw [ho] at hx; dsimp only; rw [ho]; exact congrArg h hx
          | some y => rw [ho] at hx; dsimp only; rw [ho]; exact congrArg h hx }
    have hprod : ∀ z : ℕ × (S → ℕ),
        (∏ x : ↑(insert p S), F x.1 (e z x)) = F p z.1 * ∏ x : S, F x.1 (z.2 x) := fun ⟨j, g⟩ ↦ by
      rw [← Fintype.prod_equiv eOpt (fun o ↦ F (eOpt o).1 (e (j, g) (eOpt o)))
        (fun x ↦ F x.1 (e (j, g) x)) (fun _ ↦ rfl), Fintype.prod_option]
      simp only [e, eOpt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ↓reduceDIte]
      refine congrArg (F p j * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
      have hne : i.1 ≠ p := fun h ↦ hp (h ▸ i.2)
      simp [hne]
    refine ⟨?_, ?_⟩
    · rw [← Equiv.summable_iff e]
      exact (hpS.mul_norm hSn).congr fun z ↦ by rw [Function.comp_apply, hprod]
    · rw [Finset.prod_insert hp, ← Equiv.hasSum_iff e, ← hSs.tsum_eq,
        tsum_mul_tsum_of_summable_norm hpS hSn]
      exact (summable_mul_of_summable_norm hpS hSn).hasSum.congr_fun fun z ↦ by
        rw [Function.comp_apply, hprod]

private noncomputable def smoothEquiv {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors → ℕ) ≃ {a : ℕ // 1 ≤ a ∧ rad a ∣ q} where
  toFun g :=
    ⟨∏ p : q.primeFactors, p.1 ^ g p,
      Finset.prod_pos fun p _ ↦ pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _,
      by
        rw [rad_dvd_iff_primeFactors_subset hq]
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        obtain ⟨p, _, hdiv⟩ := prime_dvd_finset_prod hrp (Nat.dvd_of_mem_primeFactors hr)
        have heq : r = p.1 := (Nat.prime_dvd_prime_iff_eq hrp
          (Nat.prime_of_mem_primeFactors p.2)).mp (hrp.dvd_of_dvd_pow hdiv)
        exact heq ▸ p.2⟩
  invFun a p := a.1.factorization p.1
  left_inv g := funext fun p ↦ by
    dsimp only
    rw [Nat.factorization_prod fun x _ ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors x.2).ne_zero,
      finsupp_finset_sum_apply, Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors p.2).factorization_pow, Finsupp.single_eq_same]
    · intro x _ hxp
      rw [(Nat.prime_of_mem_primeFactors x.2).factorization_pow,
        Finsupp.single_eq_of_ne (fun h ↦ hxp (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_univ p) h
  right_inv a := Subtype.ext <| by
    dsimp only
    have hsub := (rad_dvd_iff_primeFactors_subset hq).mp a.2.2
    have h1 : (∏ p : q.primeFactors, p.1 ^ a.1.factorization p.1) =
        ∏ p ∈ q.primeFactors, p ^ a.1.factorization p :=
      Finset.prod_coe_sort q.primeFactors (fun p ↦ p ^ a.1.factorization p)
    rw [h1, ← Finset.prod_subset hsub fun p _ hp ↦ by
      have h0 : a.1.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
      simp [h0]]
    exact prod_primeFactors_pow_factorization (Nat.pos_iff_ne_zero.mp a.2.1)

/-- Euler-product identity $\sum_{\mathrm{rad}(a) \mid q} a^{-\sigma} = \prod_{p \mid q}
(1 - p^{-\sigma})^{-1}$ (`lem:rad-sums`(i)). -/
theorem hasSum_rad_rpow_neg {q : ℕ} (hq : 1 ≤ q) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} ↦ ((a.1 : ℝ) ^ (-σ)))
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹) := by
  let F : ℕ → ℕ → ℝ := fun p j ↦ ((p : ℝ) ^ (-σ)) ^ j
  have hgeom : ∀ p ∈ q.primeFactors,
      HasSum (F p) ((1 - (p : ℝ) ^ (-σ))⁻¹) ∧ Summable (fun j ↦ ‖F p j‖) := fun p hp ↦ by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hr0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
    have hgs := hasSum_geometric_of_lt_one hr0
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hσ))
    exact ⟨hgs, by simpa [F, Real.norm_of_nonneg (pow_nonneg hr0 _)] using hgs.summable⟩
  have hprod := (hasSum_prod_pi_of_summable_norm q.primeFactors F (fun p hp ↦ (hgeom p hp).2)).2
  rw [Finset.prod_congr rfl fun p hp ↦ (hgeom p hp).1.tsum_eq] at hprod
  rw [← Equiv.hasSum_iff (smoothEquiv hq)]
  refine hprod.congr_fun fun g ↦ ?_
  change ((∏ p : q.primeFactors, p.1 ^ g p : ℕ) : ℝ) ^ (-σ) =
    ∏ p : q.primeFactors, ((p.1 : ℝ) ^ (-σ)) ^ g p
  rw [Nat.cast_prod, prod_rpow_nonneg _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm]

/-- Summability of $\sum_{\mathrm{rad}(a) \mid q} a^{-\sigma}$ (`lem:rad-sums`(i)). -/
theorem summable_rad_rpow_neg {q : ℕ} (hq : 1 ≤ q) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} ↦ ((a.1 : ℝ) ^ (-σ))) :=
  (hasSum_rad_rpow_neg hq hσ).summable

private lemma prod_one_sub_inv_sqrt_le (q : ℕ) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ≤ (4 : ℝ) ^ q.primeFactors.card := by
  have h43 : (4 / 3 : ℝ) ^ 2 ≤ 2 := by norm_num
  have hfac : ∀ p ∈ q.primeFactors, 0 ≤ (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ∧
      (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hsq : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (h43.trans hp2)
    have hr : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
      exact (inv_anti₀ (by norm_num) hsq).trans (by norm_num)
    exact ⟨inv_nonneg.mpr (by linarith),
      (inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)⟩
  calc
    _ ≤ ∏ _p ∈ q.primeFactors, (4 : ℝ) :=
      Finset.prod_le_prod₀ (fun p hp ↦ (hfac p hp).1) (fun p hp ↦ (hfac p hp).2)
    _ = (4 : ℝ) ^ q.primeFactors.card := Finset.prod_const _

/-- Tail bound $\sum_{a > T,\,\mathrm{rad}(a) \mid q} a^{-1} \le 4^{\omega(q)} / \sqrt{T}$
(`lem:rad-sums`(ii)). -/
theorem tsum_rad_tail_le {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 1 ≤ T) :
    ∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)}, ((a.1 : ℝ)⁻¹) ≤
      (4 : ℝ) ^ q.primeFactors.card / Real.sqrt T := by
  have hsum_half := hasSum_rad_rpow_neg hq (by norm_num : (0 : ℝ) < 1 / 2)
  let g : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} → ℝ := fun a ↦ (a.1 : ℝ) ^ (-(1 / 2 : ℝ))
  let S : Set {a : ℕ // 1 ≤ a ∧ rad a ∣ q} := {a | T < (a.1 : ℝ)}
  let e : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)} ≃ S :=
    ⟨fun a ↦ ⟨⟨a.1, a.2.1, a.2.2.1⟩, a.2.2.2⟩, fun a ↦ ⟨a.1.1, a.1.2.1, a.1.2.2, a.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hg_nonneg : ∀ a, 0 ≤ g a := fun a ↦ Real.rpow_nonneg (Nat.cast_nonneg a.1) _
  have hg_ind_le : ∀ a, S.indicator g a ≤ g a := fun a ↦ by
    by_cases ha : a ∈ S <;> simp [Set.indicator, ha, hg_nonneg a]
  have hg_ind : Summable (S.indicator g) := hsum_half.summable.of_nonneg_of_le
    (fun a ↦ by by_cases ha : a ∈ S <;> simp [Set.indicator, ha, hg_nonneg a]) hg_ind_le
  have hsub_s : Summable (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)} ↦
      (a.1 : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (e.summable_iff (f := fun a : S ↦ g a.1)).mpr (summable_subtype_iff_indicator.mpr hg_ind)
  have hterm : ∀ a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)},
      (a.1 : ℝ)⁻¹ ≤ (Real.sqrt T)⁻¹ * (a.1 : ℝ) ^ (-(1 / 2 : ℝ)) := fun a ↦ by
    have ha_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast a.2.1
    rw [Real.rpow_neg ha_pos.le, ← Real.sqrt_eq_rpow,
      show (a.1 : ℝ)⁻¹ = (Real.sqrt (a.1 : ℝ))⁻¹ * (Real.sqrt (a.1 : ℝ))⁻¹ by
        rw [← mul_inv, Real.mul_self_sqrt ha_pos.le]]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt a.2.2.2.le))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hs1 : Summable (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)} ↦ (a.1 : ℝ)⁻¹) :=
    (hsub_s.mul_left _).of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hterm
  have hle_inj : (∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)}, (a.1 : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      ∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q}, g a := by
    rw [show (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)} ↦ (a.1 : ℝ) ^ (-(1 / 2 : ℝ))) =
        fun a ↦ g (e a).1 from rfl,
      e.tsum_eq (f := fun a : S ↦ g a.1), tsum_subtype S g]
    exact Summable.tsum_le_tsum hg_ind_le hg_ind hsum_half.summable
  calc
    (∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)}, (a.1 : ℝ)⁻¹)
        ≤ (Real.sqrt T)⁻¹ * ∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q ∧ T < (a : ℝ)},
            (a.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hterm hs1 (hsub_s.mul_left _)
    _ ≤ (Real.sqrt T)⁻¹ * (4 : ℝ) ^ q.primeFactors.card :=
      mul_le_mul_of_nonneg_left (hle_inj.trans (hsum_half.tsum_eq ▸ prod_one_sub_inv_sqrt_le q))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (4 : ℝ) ^ q.primeFactors.card / Real.sqrt T := by ring

/-- Subpolynomial bound $C^{\omega(q)} \ll_{C, \varepsilon} q^{\varepsilon}$
(`lem:rad-sums`(iii)). -/
theorem exists_pow_omega_le {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, 1 ≤ q → C ^ q.primeFactors.card ≤ K * (q : ℝ) ^ ε := by
  let M : ℝ := C ^ (1 / ε)
  refine ⟨C ^ ⌊M⌋₊, pow_pos (by linarith) _, fun q hq ↦ ?_⟩
  let S₁ : Finset ℕ := q.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ M)
  let S₂ : Finset ℕ := q.primeFactors.filter (fun p : ℕ ↦ ¬((p : ℝ) ≤ M))
  have hsplit : C ^ q.primeFactors.card = (∏ _p ∈ S₁, C) * (∏ _p ∈ S₂, C) := by
    rw [← Finset.prod_const,
      ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p : ℕ ↦ (p : ℝ) ≤ M)]
  have h1 : (∏ _p ∈ S₁, C) ≤ C ^ ⌊M⌋₊ := by
    rw [Finset.prod_const]
    have hcard : S₁.card ≤ ⌊M⌋₊ :=
      (Finset.card_le_card (t := Finset.Icc 1 ⌊M⌋₊) fun p hp ↦ by
        have hpm := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpm.1).pos, Nat.le_floor hpm.2⟩
      ).trans (by simp [Nat.card_Icc])
    exact pow_le_pow_right₀ hC hcard
  have h2 : (∏ _p ∈ S₂, C) ≤ (q : ℝ) ^ ε := by
    calc
      (∏ _p ∈ S₂, C) ≤ ∏ p ∈ S₂, (p : ℝ) ^ ε :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun p hp ↦ by
          have hgt : M < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
          calc
            C = M ^ ε := by
              dsimp [M]
              rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hε.ne', Real.rpow_one]
            _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hgt.le hε.le
      _ = ((∏ p ∈ S₂, p : ℕ) : ℝ) ^ ε := by
        rw [Nat.cast_prod, prod_rpow_nonneg _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
      _ ≤ (q : ℝ) ^ ε := by
        have hdvd : (∏ p ∈ S₂, p) ∣ q :=
          (Finset.prod_dvd_prod_of_subset S₂ q.primeFactors id (Finset.filter_subset _ _)).trans
            (by simpa [rad_def] using rad_dvd_self q)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_of_dvd hq hdvd) hε.le
  rw [hsplit]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ by linarith) (pow_nonneg (by linarith) _)

/-! ### Local Dirichlet series: Definition `def:local-series` and Lemma `lem:Sigma` -/

/-- Prime-power local Dirichlet series $\sigma_{p^k}(s)$ (`def:local-series`). -/
noncomputable def localPrimeSeries (z : ℝ) (p k : ℕ) (s : ℂ) : ℂ :=
  ∑' j : ℕ, generalizedDivisor (z : ℂ) (p ^ j) *
    (ZMod.intRamanujanSum (p ^ k) (p ^ j : ℤ) : ℂ) * ((p ^ j : ℕ) : ℂ) ^ (-s)

/-- Modulus local Dirichlet series $\Sigma_q(s) = \prod_{p^k \parallel q} \sigma_{p^k}(s)$
(`def:local-series`). -/
noncomputable def localModulusSeries (z : ℝ) (q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, localPrimeSeries z p (q.factorization p) s

private lemma norm_localPrimeTerm_le {z : ℝ} (hz : |z| ≤ 1) {p k : ℕ} (hp : p.Prime) {δ : ℝ}
    {w : ℂ} (hw : δ ≤ w.re) (j : ℕ) :
    ‖generalizedDivisor (z : ℂ) (p ^ j) * (ZMod.intRamanujanSum (p ^ k) (p ^ j : ℤ) : ℂ) *
      ((p ^ j : ℕ) : ℂ) ^ (-w)‖ ≤ (p ^ k : ℝ) * ((p : ℝ) ^ (-δ)) ^ j := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpos : (0 : ℝ) < ((p ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos j)
  rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos (-w), Complex.neg_re,
    Nat.cast_pow, ← Real.rpow_natCast_mul (by linarith), ← Real.rpow_mul_natCast (by linarith)]
  have hd : ‖generalizedDivisor (z : ℂ) (p ^ j)‖ ≤ 1 := norm_generalizedDivisor_le_one hz _
  have hc : ‖(ZMod.intRamanujanSum (p ^ k) (p ^ j : ℤ) : ℂ)‖ ≤ (p ^ k : ℝ) := by
    rw [Complex.norm_intCast]; exact_mod_cast ZMod.abs_intRamanujanSum_le (p ^ k) (p ^ j : ℤ)
  have hpow : (p : ℝ) ^ ((j : ℝ) * -w.re) ≤ (p : ℝ) ^ (-δ * (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
  calc
    ‖generalizedDivisor (z : ℂ) (p ^ j)‖ *
        ‖(ZMod.intRamanujanSum (p ^ k) (p ^ j : ℤ) : ℂ)‖ * (p : ℝ) ^ ((j : ℝ) * -w.re)
        ≤ 1 * (p ^ k : ℝ) * (p : ℝ) ^ (-δ * (j : ℝ)) := by gcongr
    _ = (p ^ k : ℝ) * (p : ℝ) ^ (-δ * (j : ℝ)) := by ring

/-- Absolute convergence of $\sigma_{p^k}(s)$ on $\Re s > 0$ (`lem:Sigma`(i)). -/
theorem summable_localPrimeSeries_norm {z : ℝ} (hz : |z| ≤ 1) {p k : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun j : ℕ ↦ ‖generalizedDivisor (z : ℂ) (p ^ j) *
      (ZMod.intRamanujanSum (p ^ k) (p ^ j : ℤ) : ℂ) * ((p ^ j : ℕ) : ℂ) ^ (-s)‖) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hgeom := (summable_geometric_of_lt_one (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs))).mul_left (p ^ k : ℝ)
  exact hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_localPrimeTerm_le hz hp le_rfl)

/-- Holomorphy of $\sigma_{p^k}(s)$ on $\Re s > 0$ (`lem:Sigma`(i)). -/
theorem differentiableOn_localPrimeSeries {z : ℝ} (hz : |z| ≤ 1) {p k : ℕ} (hp : p.Prime) :
    DifferentiableOn ℂ (localPrimeSeries z p k) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  let δ := s₀.re / 2
  have hδ : 0 < δ := half_pos hs₀
  let U : Set ℂ := {s : ℂ | δ < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hdiffU := Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hδ))).mul_left (p ^ k : ℝ))
    (fun j ↦ ((differentiable_neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (pow_ne_zero j hp.ne_zero)))).const_mul _).differentiableOn)
    hU (fun j w hw ↦ norm_localPrimeTerm_le hz hp (le_of_lt hw) j)
  have hmem : s₀ ∈ U := by change s₀.re / 2 < s₀.re; linarith
  exact (hdiffU.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun w ↦ ∏ i ∈ s, f i w) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Holomorphy of $\Sigma_q(s)$ on $\Re s > 0$ (`lem:Sigma`(i)). -/
theorem differentiableOn_localModulusSeries {z : ℝ} (hz : |z| ≤ 1) (q : ℕ) :
    DifferentiableOn ℂ (localModulusSeries z q) {s : ℂ | 0 < s.re} :=
  differentiableOn_finset_prod q.primeFactors (fun p s ↦ localPrimeSeries z p (q.factorization p) s)
    fun _ hp ↦ differentiableOn_localPrimeSeries hz (Nat.prime_of_mem_primeFactors hp)

private lemma natCast_prod_cpow {ι : Type*} (S : Finset ι) (f : ι → ℕ) (s : ℂ) :
    ((∏ i ∈ S, f i : ℕ) : ℂ) ^ s = ∏ i ∈ S, ((f i : ℕ) : ℂ) ^ s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Nat.cast_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih]

/-- Absolute convergence and Euler-product identity for $\Sigma_q(s)$ (`lem:Sigma`(i)). -/
theorem hasSum_localModulusSeries {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} ↦
        ‖generalizedDivisor (z : ℂ) a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ) *
          (a.1 : ℂ) ^ (-s)‖) ∧
      HasSum (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} ↦
        generalizedDivisor (z : ℂ) a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ) *
          (a.1 : ℂ) ^ (-s)) (localModulusSeries z q s) := by
  let F : ℕ → ℕ → ℂ := fun p j ↦ generalizedDivisor (z : ℂ) (p ^ j) *
    (ZMod.intRamanujanSum (p ^ q.factorization p) (p ^ j : ℤ) : ℂ) * ((p ^ j : ℕ) : ℂ) ^ (-s)
  obtain ⟨hSn, hSs⟩ := hasSum_prod_pi_of_summable_norm q.primeFactors F
    fun p hp ↦ summable_localPrimeSeries_norm hz (Nat.prime_of_mem_primeFactors hp) hs
  have hterm : ∀ g : q.primeFactors → ℕ, (∏ p : q.primeFactors, F p.1 (g p)) =
      generalizedDivisor (z : ℂ) (smoothEquiv hq g).1 *
        (ZMod.intRamanujanSum q ((smoothEquiv hq g).1 : ℤ) : ℂ) *
        ((smoothEquiv hq g).1 : ℂ) ^ (-s) := fun g ↦ by
    set a := (smoothEquiv hq g).1
    have ha_pos := (smoothEquiv hq g).2.1
    have hcop_g : Set.Pairwise ((Finset.univ : Finset q.primeFactors) : Set q.primeFactors)
        fun p r ↦ Nat.Coprime (p.1 ^ g p) (r.1 ^ g r) := fun p _ r _ hpr ↦
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
        (Nat.prime_of_mem_primeFactors r.2)).mpr (fun h ↦ hpr (Subtype.ext h))).pow _ _
    have hcop_q : Set.Pairwise (q.primeFactors : Set ℕ) fun p r ↦
        Nat.Coprime (p ^ q.factorization p) (r ^ q.factorization r) := fun p hp r hr hpr ↦
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hr)).mpr hpr).pow _ _
    have hdz : generalizedDivisor (z : ℂ) a =
        ∏ p : q.primeFactors, generalizedDivisor (z : ℂ) (p.1 ^ g p) := by
      have ha_eq : a = ∏ p : q.primeFactors, p.1 ^ g p := rfl
      rw [ha_eq]
      exact map_prod_coprime (generalizedDivisor (z : ℂ)) (generalizedDivisor_apply_one _)
        (fun h ↦ (generalizedDivisor_isMultiplicative (z : ℂ)).2 h) Finset.univ _ hcop_g
    have hcq : (ZMod.intRamanujanSum q (a : ℤ) : ℂ) = ∏ p : q.primeFactors,
        (ZMod.intRamanujanSum (p.1 ^ q.factorization p.1) (p.1 ^ g p : ℤ) : ℂ) := by
      conv_lhs => rw [← prod_primeFactors_pow_factorization (by omega : q ≠ 0)]
      rw [map_prod_coprime (fun n ↦ ZMod.intRamanujanSum n (a : ℤ))
        (ZMod.intRamanujanSum_one_left _) (fun h ↦ ZMod.intRamanujanSum_mul_of_coprime h _)
        q.primeFactors (fun p ↦ p ^ q.factorization p) hcop_q,
        Int.cast_prod, ← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hpp := Nat.prime_of_mem_primeFactors p.2
      have hpad : padicValNat p.1 a = g p := by
        rw [Nat.padicValNat_def, ← Nat.factorization_def a hpp]
        exact congrFun ((smoothEquiv hq).left_inv g) p
      rw [ZMod.intRamanujanSum_prime_pow_eq_padicValNat hpp (q.factorization p.1) (by omega), hpad]
    rw [hdz, hcq, show (a : ℂ) ^ (-s) = ∏ p : q.primeFactors, ((p.1 ^ g p : ℕ) : ℂ) ^ (-s) from
      natCast_prod_cpow Finset.univ (fun p ↦ p.1 ^ g p) (-s),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine ⟨?_, ?_⟩
  · rw [← Equiv.summable_iff (smoothEquiv hq)]
    exact hSn.congr fun g ↦ by rw [Function.comp_apply, ← hterm]
  · rw [← Equiv.hasSum_iff (smoothEquiv hq)]
    exact hSs.congr_fun fun g ↦ by rw [Function.comp_apply, ← hterm]

/-- Bundled statement of Lemma `lem:Sigma`(i). -/
theorem lem_Sigma_i {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableOn ℂ (localModulusSeries z q) {w : ℂ | 0 < w.re} ∧
      Summable (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} ↦
        ‖generalizedDivisor (z : ℂ) a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ) *
          (a.1 : ℂ) ^ (-s)‖) ∧
      HasSum (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} ↦
        generalizedDivisor (z : ℂ) a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ) *
          (a.1 : ℂ) ^ (-s)) (localModulusSeries z q s) :=
  ⟨differentiableOn_localModulusSeries hz q, hasSum_localModulusSeries hz hq hs⟩

/-- Explicit evaluation of $\sigma_{p^k}(s)$ (`lem:Sigma`(ii), `eq:sigma-eval`). -/
theorem lem_Sigma_ii {z : ℝ} (hz : |z| ≤ 1) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {s : ℂ} (hs : 0 < s.re) :
    localPrimeSeries z p k s =
      ((p ^ k).totient : ℂ) *
        (∑' m : ℕ, generalizedDivisor (z : ℂ) (p ^ (m + k)) * ((p ^ (m + k) : ℕ) : ℂ) ^ (-s)) -
        (p ^ (k - 1) : ℂ) * generalizedDivisor (z : ℂ) (p ^ (k - 1)) *
          ((p ^ (k - 1) : ℕ) : ℂ) ^ (-s) := by
  have hsum := (summable_localPrimeSeries_norm hz (k := k) hp hs).of_norm
  rw [localPrimeSeries, ← hsum.sum_add_tsum_nat_add k]
  have hfin : ∑ j ∈ Finset.range k, generalizedDivisor (z : ℂ) (p ^ j) *
      (ZMod.intRamanujanSum (p ^ k) (p ^ j : ℤ) : ℂ) * ((p ^ j : ℕ) : ℂ) ^ (-s) =
      -((p ^ (k - 1) : ℂ) * generalizedDivisor (z : ℂ) (p ^ (k - 1)) *
        ((p ^ (k - 1) : ℕ) : ℂ) ^ (-s)) := by
    rw [Finset.sum_eq_single (k - 1)]
    · have hcq := ZMod.intRamanujanSum_prime_pow_succ_padicValNat hp (k := k)
        (a := p ^ (k - 1)) (pow_ne_zero _ hp.ne_zero) (by rw [padicValNat_prime_pow_eq hp]; omega)
      rw [padicValNat_prime_pow_eq hp] at hcq
      rw [← Nat.cast_pow, hcq]; push_cast; ring
    · intro j hj hne
      have hj_lt := Finset.mem_range.mp hj
      have hcq := ZMod.intRamanujanSum_prime_pow_of_gt_succ_padicValNat hp (k := k)
        (a := p ^ j) (pow_ne_zero _ hp.ne_zero) (by rw [padicValNat_prime_pow_eq hp]; omega)
      rw [← Nat.cast_pow, hcq, Int.cast_zero, mul_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  have htail : (∑' m : ℕ, generalizedDivisor (z : ℂ) (p ^ (m + k)) *
      (ZMod.intRamanujanSum (p ^ k) (p ^ (m + k) : ℤ) : ℂ) * ((p ^ (m + k) : ℕ) : ℂ) ^ (-s)) =
      ((p ^ k).totient : ℂ) *
        ∑' m : ℕ, generalizedDivisor (z : ℂ) (p ^ (m + k)) * ((p ^ (m + k) : ℕ) : ℂ) ^ (-s) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hcq := ZMod.intRamanujanSum_prime_pow_of_le_padicValNat hp (k := k)
      (a := p ^ (m + k)) (pow_ne_zero _ hp.ne_zero) (by rw [padicValNat_prime_pow_eq hp]; omega)
    rw [← Nat.cast_pow, hcq, Int.cast_natCast]; ring
  rw [hfin, htail]; ring

private lemma two_rpow_neg_three_fourths_le : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
  have h4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) ≤ (2 / 3 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_mul_natCast zero_le_two,
      show -(3 / 4 : ℝ) * (4 : ℕ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
    norm_num
  by_contra hgt; push Not at hgt
  linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)]

/-- Uniform disc bound $|\sigma_{p^k}(s)| \le 4 p^{k\rho}$ (`lem:Sigma`(iii)). -/
theorem norm_localPrimeSeries_le {z : ℝ} (hz : |z| ≤ 1) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) {s : ℂ} (hs : ‖s - 1‖ ≤ ρ) :
    ‖localPrimeSeries z p k s‖ ≤ 4 * (p : ℝ) ^ ((k : ℝ) * ρ) := by
  have hre : 1 - ρ ≤ s.re := by
    have h := (Complex.abs_re_le_norm (s - 1)).trans hs
    rw [Complex.sub_re, Complex.one_re] at h; linarith [(abs_le.mp h).1]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  rw [lem_Sigma_ii hz hp hk (by linarith)]
  have hr0 : 0 ≤ (p : ℝ) ^ (-(1 - ρ)) := Real.rpow_nonneg hp_pos.le _
  have hr1 : (p : ℝ) ^ (-(1 - ρ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_left ((p : ℝ) ^ (-(k : ℝ) * (1 - ρ)))
  have hterm : ∀ m : ℕ, ‖generalizedDivisor (z : ℂ) (p ^ (m + k)) *
      ((p ^ (m + k) : ℕ) : ℂ) ^ (-s)‖ ≤
      (p : ℝ) ^ (-(k : ℝ) * (1 - ρ)) * ((p : ℝ) ^ (-(1 - ρ))) ^ m := fun m ↦ by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos _)) (-s),
      Complex.neg_re, Nat.cast_pow, ← Real.rpow_natCast_mul hp_pos.le]
    have h1 := norm_generalizedDivisor_le_one hz (p ^ (m + k))
    have h2 : (p : ℝ) ^ (((m + k : ℕ) : ℝ) * -s.re) ≤ (p : ℝ) ^ (((m + k : ℕ) : ℝ) * -(1 - ρ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    exact (mul_le_mul h1 h2 (Real.rpow_nonneg hp_pos.le _) zero_le_one).trans_eq (by
      rw [one_mul, ← Real.rpow_mul_natCast hp_pos.le, ← Real.rpow_add hp_pos]
      congr 1; push_cast; ring)
  have hns : Summable fun m : ℕ ↦ ‖generalizedDivisor (z : ℂ) (p ^ (m + k)) *
      ((p ^ (m + k) : ℕ) : ℂ) ^ (-s)‖ := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have htail : ‖∑' m : ℕ, generalizedDivisor (z : ℂ) (p ^ (m + k)) *
      ((p ^ (m + k) : ℕ) : ℂ) ^ (-s)‖ ≤
      (p : ℝ) ^ (-(k : ℝ) * (1 - ρ)) * (1 - (p : ℝ) ^ (-(1 - ρ)))⁻¹ :=
    (norm_tsum_le_tsum_norm hns).trans ((Summable.tsum_le_tsum hterm hns hgeom).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]))
  have hinv_le : (1 - (p : ℝ) ^ (-(1 - ρ)))⁻¹ ≤ 3 := by
    have hle : (p : ℝ) ^ (-(1 - ρ)) ≤ 2 / 3 :=
      ((Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))).trans
        two_rpow_neg_three_fourths_le
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]; linarith
  have hfirst : ‖((p ^ k).totient : ℂ) * (∑' m : ℕ, generalizedDivisor (z : ℂ) (p ^ (m + k)) *
      ((p ^ (m + k) : ℕ) : ℂ) ^ (-s))‖ ≤ 3 * (p : ℝ) ^ ((k : ℝ) * ρ) := by
    rw [norm_mul, Complex.norm_natCast]
    have hphi : ((p ^ k).totient : ℝ) ≤ (p : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.totient_le (p ^ k)
    calc
      ((p ^ k).totient : ℝ) * ‖∑' m, _‖
          ≤ (p : ℝ) ^ (k : ℝ) *
              ((p : ℝ) ^ (-(k : ℝ) * (1 - ρ)) * (1 - (p : ℝ) ^ (-(1 - ρ)))⁻¹) :=
        mul_le_mul hphi htail (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)
      _ = ((p : ℝ) ^ (k : ℝ) * (p : ℝ) ^ (-(k : ℝ) * (1 - ρ))) *
            (1 - (p : ℝ) ^ (-(1 - ρ)))⁻¹ := by ring
      _ = (p : ℝ) ^ ((k : ℝ) * ρ) * (1 - (p : ℝ) ^ (-(1 - ρ)))⁻¹ := by
        rw [← Real.rpow_add hp_pos]; congr 2; ring
      _ ≤ (p : ℝ) ^ ((k : ℝ) * ρ) * 3 :=
        mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hp_pos.le _)
      _ = 3 * (p : ℝ) ^ ((k : ℝ) * ρ) := mul_comm _ _
  have hsecond : ‖(p ^ (k - 1) : ℂ) * generalizedDivisor (z : ℂ) (p ^ (k - 1)) *
      ((p ^ (k - 1) : ℕ) : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ ((k : ℝ) * ρ) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos _)) (-s),
      Complex.neg_re, Nat.cast_pow, ← Real.rpow_natCast_mul hp_pos.le,
      ← Real.rpow_natCast (p : ℝ) (k - 1)]
    have h1 : ‖generalizedDivisor (z : ℂ) (p ^ (k - 1))‖ ≤ 1 := norm_generalizedDivisor_le_one hz _
    have h2 : (p : ℝ) ^ (((k - 1 : ℕ) : ℝ) * -s.re) ≤ (p : ℝ) ^ (((k - 1 : ℕ) : ℝ) * -(1 - ρ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc
      (p : ℝ) ^ ((k - 1 : ℕ) : ℝ) * ‖generalizedDivisor (z : ℂ) (p ^ (k - 1))‖ *
          (p : ℝ) ^ (((k - 1 : ℕ) : ℝ) * -s.re)
          ≤ (p : ℝ) ^ ((k - 1 : ℕ) : ℝ) * 1 * (p : ℝ) ^ (((k - 1 : ℕ) : ℝ) * -(1 - ρ)) := by gcongr
      _ = (p : ℝ) ^ (((k - 1 : ℕ) : ℝ) * ρ) := by
        rw [mul_one, ← Real.rpow_add hp_pos]; congr 1; ring
      _ ≤ (p : ℝ) ^ ((k : ℝ) * ρ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hρ0.le)
  exact (norm_sub_le _ _).trans (by linarith)

/-- Uniform disc bound $|\Sigma_q(s)| \le 4^{\omega(q)} q^{\rho}$ (`lem:Sigma`(iii)). -/
theorem norm_localModulusSeries_le {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) {s : ℂ} (hs : ‖s - 1‖ ≤ ρ) :
    ‖localModulusSeries z q s‖ ≤ (4 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ := by
  unfold localModulusSeries; rw [norm_prod]
  calc
    (∏ p ∈ q.primeFactors, ‖localPrimeSeries z p (q.factorization p) s‖)
        ≤ ∏ p ∈ q.primeFactors, (4 * (p : ℝ) ^ ((q.factorization p : ℝ) * ρ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
        norm_localPrimeSeries_le hz (Nat.prime_of_mem_primeFactors hp)
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp)))
          hρ0 hρ1 hs
    _ = (4 : ℝ) ^ q.primeFactors.card *
          ∏ p ∈ q.primeFactors, ((p ^ q.factorization p : ℕ) : ℝ) ^ ρ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    _ = (4 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ := by
      congr 1
      rw [← prod_rpow_nonneg _ _ (fun _ _ ↦ Nat.cast_nonneg _), ← Nat.cast_prod,
        prod_primeFactors_pow_factorization (by omega)]

/-- Bundled statement of Lemma `lem:Sigma`(iii). -/
theorem lem_Sigma_iii {z : ℝ} (hz : |z| ≤ 1) {p k q : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hq : 1 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) {s : ℂ} (hs : ‖s - 1‖ ≤ ρ) :
    ‖localPrimeSeries z p k s‖ ≤ 4 * (p : ℝ) ^ ((k : ℝ) * ρ) ∧
      ‖localModulusSeries z q s‖ ≤ (4 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ :=
  ⟨norm_localPrimeSeries_le hz hp hk hρ0 hρ1 hs, norm_localModulusSeries_le hz hq hρ0 hρ1 hs⟩

/-- Cauchy estimate for $\Sigma_q^{(i)}(1)$ (`lem:Sigma`(iv)). -/
theorem norm_iteratedDeriv_localModulusSeries_one_le {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q)
    (i : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    ‖iteratedDeriv i (localModulusSeries z q) 1‖ ≤
      (i.factorial : ℝ) * ρ ^ (-(i : ℤ)) * (4 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ := by
  have hsub : Metric.closedBall (1 : ℂ) ρ ⊆ {s : ℂ | 0 < s.re} := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h := (Complex.abs_re_le_norm (w - 1)).trans hw
    rw [Complex.sub_re, Complex.one_re] at h; change 0 < w.re; linarith [(abs_le.mp h).1]
  have hdiff := (differentiableOn_localModulusSeries hz q).mono hsub
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hρ0 i
  set M := (4 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ
  have hint := circleIntegral.norm_integral_le_of_norm_le_const hρ0.le (f := fun w ↦
      (1 / (w - 1) ^ (i + 1)) • localModulusSeries z q w) (C := M / ρ ^ (i + 1)) fun w hw ↦ by
    rw [mem_sphere_iff_norm] at hw
    rw [norm_smul, norm_div, norm_one, norm_pow, hw, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_localModulusSeries_le hz hq hρ0 hρ1 hw.le)
      (pow_nonneg hρ0.le _)
  rw [hcauchy, norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast] at hint
  have h1 : (2 * Real.pi) * (‖iteratedDeriv i (localModulusSeries z q) 1‖ / (i.factorial : ℝ)) ≤
      (2 * Real.pi) * (ρ * (M / ρ ^ (i + 1))) := by
    calc (2 * Real.pi) * (‖iteratedDeriv i (localModulusSeries z q) 1‖ / (i.factorial : ℝ))
        = 2 * Real.pi / (i.factorial : ℝ) * ‖iteratedDeriv i (localModulusSeries z q) 1‖ := by ring
      _ ≤ 2 * Real.pi * ρ * (M / ρ ^ (i + 1)) := hint
      _ = (2 * Real.pi) * (ρ * (M / ρ ^ (i + 1))) := by ring
  have hle := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos i))).mp
    (le_of_mul_le_mul_left h1 (by positivity))
  refine hle.trans_eq ?_
  dsimp [M]; rw [zpow_neg, zpow_natCast, pow_succ]; field_simp [hρ0.ne']

private lemma iterate_logMul_apply (f : ℕ → ℂ) (i n : ℕ) :
    (LSeries.logMul^[i] f) n = (Complex.log n) ^ i * f n := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ', mul_assoc]

/-- Termwise derivative identity for $\Sigma_q^{(i)}(1)$ (`lem:Sigma`(iv)). -/
theorem iteratedDeriv_localModulusSeries_one {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    iteratedDeriv i (localModulusSeries z q) 1 =
      (-1 : ℂ) ^ i *
        ∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q},
          generalizedDivisor (z : ℂ) a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ) *
            ((Real.log (a.1 : ℝ) : ℂ) ^ i) / (a.1 : ℂ) := by
  classical
  let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ rad n ∣ q}
  let F : ℕ → ℂ := fun n ↦
    if n ∈ S then generalizedDivisor (z : ℂ) n * (ZMod.intRamanujanSum q (n : ℤ) : ℂ) else 0
  have hL : ∀ s : ℂ, 0 < s.re → LSeriesSummable F s ∧ LSeries F s = localModulusSeries z q s := by
    intro s hs
    obtain ⟨hSn, hSs⟩ := hasSum_localModulusSeries hz hq hs
    have hteq : ∀ n : ℕ, LSeries.term F s n =
        if n ∈ S then generalizedDivisor (z : ℂ) n * (ZMod.intRamanujanSum q (n : ℤ) : ℂ) *
          (n : ℂ) ^ (-s) else 0 := fun n ↦ by
      by_cases hn : n ∈ S
      · rw [LSeries.term_of_ne_zero (by have := hn.1; omega), ite_eq_left hn, Complex.cpow_neg,
          div_eq_mul_inv]; simp [F, hn]
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp [hn]
        · rw [LSeries.term_of_ne_zero hn0, ite_eq_right hn]; simp [F, hn]
    have hsupp : Function.support (LSeries.term F s) ⊆ S := fun n hn ↦ by
      by_contra hnot; exact hn (by rw [hteq n, ite_eq_right hnot])
    have hhs : HasSum (LSeries.term F s) (localModulusSeries z q s) :=
      (hasSum_subtype_iff_of_support_subset hsupp).mp (hSs.congr_fun fun a ↦ by
        rw [Function.comp_apply, hteq a.1, ite_eq_left (show a.1 ∈ S from a.2)])
    have hns : Summable (fun n : ℕ ↦ ‖LSeries.term F s n‖) := by
      have hsupp' : Function.support (fun n ↦ ‖LSeries.term F s n‖) ⊆ S := fun n hn ↦ by
        by_contra hnot; exact hn (by simp [hteq n, hnot])
      exact ((hasSum_subtype_iff_of_support_subset hsupp').mp (hSn.hasSum.congr_fun fun a ↦ by
        rw [Function.comp_apply, hteq a.1, ite_eq_left (show a.1 ∈ S from a.2)])).summable
    exact ⟨summable_norm_iff.mp hns, hhs.tsum_eq⟩
  have habs : LSeries.abscissaOfAbsConv F < (1 : ℂ).re :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
      (hL (x : ℂ) (by simpa using hx)).1).trans_lt (by norm_num)
  have hev : localModulusSeries z q =ᶠ[𝓝 (1 : ℂ)] LSeries F := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℂ) ∈ {s : ℂ | 0 < s.re})] with s hs
    exact (hL s hs).2.symm
  rw [hev.iteratedDeriv_eq i, LSeries_iteratedDeriv i habs]
  congr 1
  have hsupp : Function.support (LSeries.term (LSeries.logMul^[i] F) 1) ⊆ S := fun n hn ↦ by
    by_contra hnot; refine hn ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, iterate_logMul_apply]; simp [F, hnot]
  rw [LSeries, ← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun a ↦ ?_
  have ha1 : a.1 ≠ 0 := by have := a.2.1; omega
  rw [LSeries.term_of_ne_zero ha1, iterate_logMul_apply, Complex.cpow_one,
    ← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp only [F, ite_eq_left (show a.1 ∈ S from a.2)]; ring

/-- Bundled statement of Lemma `lem:Sigma`(iv). -/
theorem lem_Sigma_iv {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) (i : ℕ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    ‖iteratedDeriv i (localModulusSeries z q) 1‖ ≤
        (i.factorial : ℝ) * ρ ^ (-(i : ℤ)) * (4 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ ∧
      iteratedDeriv i (localModulusSeries z q) 1 =
        (-1 : ℂ) ^ i *
          ∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q},
            generalizedDivisor (z : ℂ) a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ) *
              ((Real.log (a.1 : ℝ) : ℂ) ^ i) / (a.1 : ℂ) :=
  ⟨norm_iteratedDeriv_localModulusSeries_one_le hz hq i hρ0 hρ1,
    iteratedDeriv_localModulusSeries_one hz hq i⟩

/-! ### Reduction to character sums: Lemma `lem:reduction` -/

/-- Character-twisted partial sum $S_\psi(y) = \sum_{1 \le b \le y} d_z(b)\,\psi(b)$. -/
noncomputable def charTwistedSum (z : ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  ∑ b ∈ Finset.Icc 1 ⌊y⌋₊, generalizedDivisor (z : ℂ) b * ψ (b : ZMod q)

/-- Definitional equality for `charTwistedSum`. -/
theorem charTwistedSum_def (z : ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) (y : ℝ) :
    charTwistedSum z ψ y =
      ∑ b ∈ Finset.Icc 1 ⌊y⌋₊, generalizedDivisor (z : ℂ) b * ψ (b : ZMod q) := by rfl

/-- Principal-character $r$-independence $\tau(\chi_0, ra) = c_q(a)$ for $(r, q) = 1$. -/
theorem twistedGaussSum_one_mul_coprime {q : ℕ} [NeZero q] {r : ℤ} (hcop : IsCoprime r (q : ℤ))
    (a : ℕ) :
    twistedGaussSum (1 : DirichletCharacter ℂ q) (r * (a : ℤ)) =
      (ZMod.intRamanujanSum q (a : ℤ) : ℂ) := by
  rw [twistedGaussSum_one, Int.cast_mul, Int.cast_natCast,
    ZMod.ramanujanSum_mul_of_isUnit_left (isUnit_intCast_of_isCoprime hcop),
    ZMod.ramanujanSum_natCast_eq_intRamanujanSum]

/-- Reduction of $\sum_{n \le x} d_z(n)\,e(rn/q)$ to character sums (`lem:reduction`). -/
theorem lem_reduction (z x : ℝ) {q : ℕ} (hq : 1 ≤ q) (r : ℤ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        generalizedDivisor (z : ℂ) n * CircleMethod.stdExp (((r : ℝ) * (n : ℝ)) / (q : ℝ)) =
      ((q.totient : ℂ)⁻¹) *
        ∑ χ : DirichletCharacter ℂ q,
          ∑ a ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ rad a ∣ q),
            generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
              charTwistedSum z (star χ) (x / (a : ℝ)) := by
  have hdecomp :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          generalizedDivisor (z : ℂ) n * CircleMethod.stdExp (((r : ℝ) * (n : ℝ)) / (q : ℝ)) =
        ∑ a ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ rad a ∣ q),
          ∑ b ∈ (Finset.Icc 1 ⌊x / (a : ℝ)⌋₊).filter (fun b ↦ Nat.Coprime b q),
            generalizedDivisor (z : ℂ) a * generalizedDivisor (z : ℂ) b *
              CircleMethod.stdExp ((((r * (a : ℤ)) * (b : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
    have hsig := (Finset.sum_sigma ((Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ rad a ∣ q))
      (fun a ↦ (Finset.Icc 1 ⌊x / (a : ℝ)⌋₊).filter (fun b ↦ Nat.Coprime b q))
      (fun p : Σ _ : ℕ, ℕ ↦ generalizedDivisor (z : ℂ) p.1 * generalizedDivisor (z : ℂ) p.2 *
        CircleMethod.stdExp ((((r * (p.1 : ℤ)) * (p.2 : ℤ) : ℤ) : ℝ) / (q : ℝ)))).symm
    rw [hsig]
    have hfl : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (b ≤ ⌊x / (a : ℝ)⌋₊ ↔ a * b ≤ ⌊x⌋₊) :=
      fun {a b} ha1 hb1 ↦ by
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [Nat.le_floor_iff (div_nonneg hx0 ha_pos.le), le_div_iff₀ ha_pos,
            Nat.le_floor_iff hx0, Nat.cast_mul, mul_comm]
        · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx0.le ha_pos.le),
            Nat.floor_of_nonpos hx0.le]
          have h3 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
          omega
    refine Finset.sum_nbij' (fun n ↦ ⟨qPart q n, qCoprimePart q n⟩) (fun p ↦ p.1 * p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
      have hs := qPart_spec hn1 hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨hs.1, (Nat.le_mul_of_pos_right _ hs.2.1).trans (hs.2.2.2.2.le.trans hnx)⟩,
        hs.2.2.1⟩, ⟨⟨hs.2.1, (hfl hs.1 hs.2.1).mpr (hs.2.2.2.2.le.trans hnx)⟩, hs.2.2.2.1⟩⟩
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨ha1, _⟩, _⟩, ⟨⟨hb1, hbx⟩, _⟩⟩
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1, (hfl ha1 hb1).mp hbx⟩
    · exact fun n hn ↦ (qPart_spec (Finset.mem_Icc.mp hn).1 hq).2.2.2.2
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨ha1, _⟩, hrad⟩, ⟨⟨hb1, _⟩, hbcop⟩⟩
      have h1 : (a, b) = (qPart q (a * b), qCoprimePart q (a * b)) :=
        (exists_unique_qPart_decomp (Nat.mul_pos ha1 hb1) hq).unique
          ⟨ha1, hb1, hrad, hbcop, rfl⟩ (qPart_spec (Nat.mul_pos ha1 hb1) hq)
      exact Sigma.ext (congrArg Prod.fst h1).symm (heq_of_eq (congrArg Prod.snd h1).symm)
    · intro n hn
      have hs := qPart_spec (Finset.mem_Icc.mp hn).1 hq
      conv_lhs => rw [← hs.2.2.2.2]
      rw [(generalizedDivisor_isMultiplicative (z : ℂ)).2
        (coprime_of_rad_dvd_of_coprime hs.1 hq hs.2.2.1 hs.2.2.2.1)]
      congr 2; push_cast; ring
  rw [hdecomp]
  have hstep : ∀ a ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ rad a ∣ q),
      (∑ b ∈ (Finset.Icc 1 ⌊x / (a : ℝ)⌋₊).filter (fun b ↦ Nat.Coprime b q),
        generalizedDivisor (z : ℂ) a * generalizedDivisor (z : ℂ) b *
          CircleMethod.stdExp ((((r * (a : ℤ)) * (b : ℤ) : ℤ) : ℝ) / (q : ℝ))) =
        ((q.totient : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ q,
          generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
            charTwistedSum z (star χ) (x / (a : ℝ)) := fun a _ ↦ by
    have hf : ∀ b ∈ (Finset.Icc 1 ⌊x / (a : ℝ)⌋₊).filter (fun b ↦ Nat.Coprime b q),
        generalizedDivisor (z : ℂ) a * generalizedDivisor (z : ℂ) b *
          CircleMethod.stdExp ((((r * (a : ℤ)) * (b : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          ((q.totient : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ q,
            generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
              (generalizedDivisor (z : ℂ) b * (star χ) (b : ZMod q)) := fun b hb ↦ by
      rw [lem_fourier hq (r * (a : ℤ)) (b : ℤ)
          (Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp hb).2),
        mul_left_comm, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun χ _ ↦ by
        rw [MulChar.star_apply, Int.cast_natCast]; ring)
    rw [Finset.sum_congr rfl hf, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun χ _ ↦ ?_)
    rw [← Finset.mul_sum, charTwistedSum_def]
    refine congrArg _ (Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot ↦ ?_)
    have hnu : ¬IsUnit (b : ZMod q) := mt (ZMod.isUnit_iff_coprime b q).mp
      fun h ↦ hnot (Finset.mem_filter.mpr ⟨hb, h⟩)
    rw [MulChar.map_nonunit _ hnu, mul_zero]
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, Finset.sum_comm]

/-! ### Local factors $g_z(q)$: Lemma `lem:gz-primepower` and Theorem `thm:local` -/

/-- The local factor $g_z(q)$ (`eq:g-def`). -/
noncomputable def localFactor (z : ℝ) (q : ℕ) : ℝ :=
  if q = 0 then 0
  else (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) ^ z) * ((q.totient : ℝ)⁻¹) *
    (∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q},
      realGeneralizedDivisor z a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℝ) / (a.1 : ℝ))

/-- Definitional equality for `localFactor`. -/
theorem localFactor_def (z : ℝ) (q : ℕ) :
    localFactor z q =
      if q = 0 then 0
      else (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) ^ z) * ((q.totient : ℝ)⁻¹) *
        (∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q},
          realGeneralizedDivisor z a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℝ) / (a.1 : ℝ)) := by
  rfl

/-- Absolute convergence of the defining series of $g_z(q)$ (`thm:local`). -/
theorem localFactor_summable {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    Summable (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} ↦
      |realGeneralizedDivisor z a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℝ) / (a.1 : ℝ)|) := by
  refine (hasSum_localModulusSeries hz hq (s := 1) (by norm_num)).1.congr fun a ↦ ?_
  rw [generalizedDivisor_ofReal, Complex.cpow_neg_one, ← div_eq_mul_inv]
  rw [show (realGeneralizedDivisor z a.1 : ℂ) * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ) / (a.1 : ℂ) =
    ((realGeneralizedDivisor z a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℝ) / (a.1 : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]

private lemma localFactor_ofReal_eq {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    (localFactor z q : ℂ) =
      (∏ p ∈ q.primeFactors, (((1 - 1 / (p : ℝ)) ^ z : ℝ) : ℂ)) * ((q.totient : ℂ)⁻¹) *
        localModulusSeries z q 1 := by
  have hsum := (hasSum_localModulusSeries hz hq (s := 1) (by norm_num)).2
  rw [localFactor_def, ite_eq_right (by omega), Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_tsum]
  congr 1; rw [← hsum.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  rw [generalizedDivisor_ofReal, Complex.cpow_neg_one, ← div_eq_mul_inv]; push_cast; rfl

/-- Evaluation $g_z(1) = 1$ (`thm:local`). -/
theorem localFactor_one (z : ℝ) : localFactor z 1 = 1 := by
  rw [localFactor_def, ite_eq_right one_ne_zero]
  have hts : (∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ 1},
      realGeneralizedDivisor z a.1 * (ZMod.intRamanujanSum 1 (a.1 : ℤ) : ℝ) / (a.1 : ℝ)) = 1 := by
    rw [tsum_eq_single (⟨1, le_rfl, by simp⟩ : {a : ℕ // 1 ≤ a ∧ rad a ∣ 1})]
    · simp
    · intro a ha; exfalso; apply ha; apply Subtype.ext
      have hsub := (rad_dvd_iff_primeFactors_subset le_rfl).mp a.2.2
      rw [Nat.primeFactors_one, Finset.subset_empty] at hsub
      by_contra hne
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.notMem_empty p (hsub ▸ Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩)
  rw [hts]; simp

private lemma localFactor_eq_prod_prime_pow {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    localFactor z q = ∏ p ∈ q.primeFactors, localFactor z (p ^ q.factorization p) := by
  apply Complex.ofReal_injective
  rw [localFactor_ofReal_eq hz hq, Complex.ofReal_prod]
  have hcop_q : Set.Pairwise (q.primeFactors : Set ℕ) fun p r ↦
      Nat.Coprime (p ^ q.factorization p) (r ^ q.factorization r) := fun p hp r hr hpr ↦
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr)).mpr hpr).pow _ _
  have htot : (q.totient : ℂ) = ∏ p ∈ q.primeFactors, ((p ^ q.factorization p).totient : ℂ) := by
    conv_lhs => rw [← prod_primeFactors_pow_factorization (by omega : q ≠ 0)]
    rw [map_prod_coprime Nat.totient Nat.totient_one (fun h ↦ Nat.totient_mul h) _ _ hcop_q,
      Nat.cast_prod]
  rw [htot, localModulusSeries, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ q.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp))
  rw [localFactor_ofReal_eq hz (pow_pos hpp.pos _), localModulusSeries,
    Nat.primeFactors_pow p (by omega), hpp.primeFactors, Finset.prod_singleton,
    Finset.prod_singleton, hpp.factorization_pow, Finsupp.single_eq_same]

/-- Multiplicativity of $g_z$ (`thm:local`). -/
theorem localFactor_mul_of_coprime {z : ℝ} (hz : |z| ≤ 1) {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₁ q₂) :
    localFactor z (q₁ * q₂) = localFactor z q₁ * localFactor z q₂ := by
  rw [localFactor_eq_prod_prime_pow hz (Nat.mul_pos hq₁ hq₂),
    localFactor_eq_prod_prime_pow hz hq₁, localFactor_eq_prod_prime_pow hz hq₂,
    Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union hcop.disjoint_primeFactors]
  congr 1 <;> refine Finset.prod_congr rfl fun p hp ↦ ?_
  · have h0 : q₂.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, h0, add_zero]
  · have h0 : q₁.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, h0, zero_add]

/-- Prime-power formula for $g_z(p^k)$ (`lem:gz-primepower`, `eq:gz-primepower`). -/
theorem lem_gz_primepower {z : ℝ} (hz : |z| ≤ 1) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    localFactor z (p ^ k) =
      (1 - 1 / (p : ℝ)) ^ z *
        ((∑' m : ℕ, realGeneralizedDivisor z (p ^ (m + k)) / ((p : ℝ) ^ (m + k))) -
          realGeneralizedDivisor z (p ^ (k - 1)) / ((p : ℝ) ^ (k - 1) * ((p : ℝ) - 1))) := by
  apply Complex.ofReal_injective
  rw [localFactor_ofReal_eq hz (pow_pos hp.pos k), localModulusSeries,
    Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same,
    lem_Sigma_ii hz hp hk (by norm_num)]
  have hphi_eq : ((p ^ k).totient : ℂ) = (p : ℂ) ^ (k - 1) * ((p : ℂ) - 1) := by
    rw [Nat.totient_prime_pow hp hk]; have h1 := hp.one_le; push_cast [h1]; ring
  have hphi_ne : ((p ^ k).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.pos k)).ne'
  have htsum : (∑' m : ℕ, generalizedDivisor (z : ℂ) (p ^ (m + k)) *
      ((p ^ (m + k) : ℕ) : ℂ) ^ (-(1 : ℂ))) =
      ((∑' m : ℕ, realGeneralizedDivisor z (p ^ (m + k)) / ((p : ℝ) ^ (m + k)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun m ↦ by
      rw [generalizedDivisor_ofReal, Complex.cpow_neg_one, ← div_eq_mul_inv]; push_cast; rfl
  rw [htsum, generalizedDivisor_ofReal, Complex.cpow_neg_one]
  push_cast; rw [mul_assoc, mul_assoc]; congr 1
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hphi_ne, one_mul, hphi_eq]
  have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, hp1]

/-- Evaluation at primes $g_z(p) = 1 - (1 - 1/p)^{z - 1}$ (`thm:local`, `eq:gamma-p`). -/
theorem localFactor_prime {z : ℝ} (hz : |z| ≤ 1) {p : ℕ} (hp : p.Prime) :
    localFactor z p = 1 - (1 - 1 / (p : ℝ)) ^ (z - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hbp : 0 < 1 - 1 / (p : ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
  rw [show localFactor z p = localFactor z (p ^ 1) by rw [pow_one], lem_gz_primepower hz hp le_rfl]
  simp only [Nat.sub_self, pow_zero, realGeneralizedDivisor_apply_one, one_mul]
  have ht_norm : ‖((1 / (p : ℝ) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
  have hre : HasSum (fun j : ℕ ↦ ((binomCoeff j z : ℂ) * ((1 / (p : ℝ) : ℝ) : ℂ) ^ j).re)
      (binomSeriesFun z ((1 / (p : ℝ) : ℝ) : ℂ)).re :=
    Complex.reCLM.hasSum (hasSum_binomSeriesFun z ht_norm)
  have hbin_re : HasSum (fun j : ℕ ↦ realGeneralizedDivisor z (p ^ j) / (p : ℝ) ^ j)
      ((1 - 1 / (p : ℝ)) ^ (-z)) := by
    have hval : (binomSeriesFun z ((1 / (p : ℝ) : ℝ) : ℂ)).re = (1 - 1 / (p : ℝ)) ^ (-z) := by
      rw [binomSeriesFun_def, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_log hbp.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, Complex.ofReal_re, Real.rpow_def_of_pos hbp]; ring_nf
    rw [hval] at hre
    exact hre.congr_fun fun j ↦ by
      rw [realGeneralizedDivisor_prime_pow z hp j, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, one_div_pow]; ring
  have htail : (∑' m : ℕ, realGeneralizedDivisor z (p ^ (m + 1)) / (p : ℝ) ^ (m + 1)) =
      (1 - 1 / (p : ℝ)) ^ (-z) - 1 := by
    have hs := hbin_re.summable.sum_add_tsum_nat_add 1
    rw [hbin_re.tsum_eq, Finset.sum_range_one] at hs
    simp only [pow_zero, realGeneralizedDivisor_apply_one, div_one] at hs; linarith
  rw [htail]
  have hfac : (1 : ℝ) + 1 / ((p : ℝ) - 1) = (1 - 1 / (p : ℝ)) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
  calc
    (1 - 1 / (p : ℝ)) ^ z * ((1 - 1 / (p : ℝ)) ^ (-z) - 1 - 1 / ((p : ℝ) - 1))
        = (1 - 1 / (p : ℝ)) ^ z * (1 - 1 / (p : ℝ)) ^ (-z) -
            (1 - 1 / (p : ℝ)) ^ z * (1 + 1 / ((p : ℝ) - 1)) := by ring
    _ = 1 - (1 - 1 / (p : ℝ)) ^ z * (1 - 1 / (p : ℝ)) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hbp, add_neg_cancel, Real.rpow_zero, hfac]
    _ = 1 - (1 - 1 / (p : ℝ)) ^ (z - 1) := by rw [← Real.rpow_add hbp, ← sub_eq_add_neg]

/-- Endpoint evaluation $g_1(p^k) = 0$ (`lem:gz-primepower`). -/
theorem localFactor_one_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    localFactor 1 (p ^ k) = 0 := by
  rw [lem_gz_primepower (by norm_num) hp hk]
  have hd1 : ∀ j : ℕ, realGeneralizedDivisor 1 (p ^ j) = 1 := fun j ↦ by
    simp [ArithmeticFunction.zeta_apply_ne (pow_ne_zero j hp.ne_zero)]
  simp_rw [hd1]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hgeom : (∑' m : ℕ, (1 : ℝ) / (p : ℝ) ^ (m + k)) =
      1 / ((p : ℝ) ^ (k - 1) * ((p : ℝ) - 1)) := by
    rw [show (fun m : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ (m + k)) =
        fun m : ℕ ↦ ((p : ℝ) ^ k)⁻¹ * ((p : ℝ)⁻¹) ^ m from funext fun m ↦ by
      rw [pow_add, one_div, mul_inv, inv_pow, mul_comm],
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)),
      show (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hk]]
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
  rw [hgeom, sub_self, mul_zero]

private lemma realGeneralizedDivisor_neg_one_apply (n : ℕ) :
    realGeneralizedDivisor (-1) n = (μ n : ℝ) := by simp

private lemma realGeneralizedDivisor_neg_one_prime_pow_zero {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    realGeneralizedDivisor (-1) (p ^ m) = 0 := by
  rw [realGeneralizedDivisor_neg_one_apply,
    ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]; simp

/-- Endpoint evaluation $g_{-1}(p) = -(2p - 1)/(p - 1)^2$ (`lem:gz-primepower`). -/
theorem localFactor_neg_one_prime {p : ℕ} (hp : p.Prime) :
    localFactor (-1) p = -(2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rw [localFactor_prime (by norm_num) hp]
  have hbase : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
    field_simp [(by linarith : (p : ℝ) ≠ 0)]
  rw [show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by rw [hbase]; exact div_nonneg (by linarith) (by linarith)),
    Real.rpow_natCast, hbase]
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring

/-- Endpoint evaluation $g_{-1}(p^2) = 1/(p - 1)^2$ (`lem:gz-primepower`). -/
theorem localFactor_neg_one_prime_sq {p : ℕ} (hp : p.Prime) :
    localFactor (-1) (p ^ 2) = 1 / ((p : ℝ) - 1) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h0 : ∀ m : ℕ, realGeneralizedDivisor (-1) (p ^ (m + 2)) / (p : ℝ) ^ (m + 2) = 0 :=
    fun m ↦ by rw [realGeneralizedDivisor_neg_one_prime_pow_zero hp (by omega), zero_div]
  rw [lem_gz_primepower (by norm_num) hp (by norm_num), tsum_congr h0, tsum_zero,
    show 2 - 1 = 1 from rfl, pow_one, pow_one, realGeneralizedDivisor_neg_one_apply,
    ArithmeticFunction.moebius_apply_prime hp, Real.rpow_neg_one]
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; push_cast; ring

/-- Endpoint evaluation $g_{-1}(p^k) = 0$ for $k \ge 3$ (`lem:gz-primepower`). -/
theorem localFactor_neg_one_prime_pow_of_three_le {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    localFactor (-1) (p ^ k) = 0 := by
  have h0 : ∀ m : ℕ, realGeneralizedDivisor (-1) (p ^ (m + k)) / (p : ℝ) ^ (m + k) = 0 :=
    fun m ↦ by rw [realGeneralizedDivisor_neg_one_prime_pow_zero hp (by omega), zero_div]
  rw [lem_gz_primepower (by norm_num) hp (by omega), tsum_congr h0, tsum_zero,
    realGeneralizedDivisor_neg_one_prime_pow_zero hp (by omega), zero_div, sub_self, mul_zero]

private lemma abs_localFactor_prime_pow_le {z : ℝ} (hz : |z| ≤ 1) {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) : |localFactor z (p ^ k)| ≤ 8 / (p : ℝ) ^ k := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
  have hbp_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by rw [one_div (p : ℝ)]; linarith
  have hfac : (1 - 1 / (p : ℝ)) ^ z ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith [one_div_pos.mpr hp_pos])
      (abs_le.mp hz).1).trans (by
        rw [Real.rpow_neg_one]
        exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hbp_ge).trans (by norm_num))
  have hgs := (summable_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p))).mul_left (((p : ℝ) ^ k)⁻¹)
  have hterm : ∀ m : ℕ, ‖realGeneralizedDivisor z (p ^ (m + k)) / (p : ℝ) ^ (m + k)‖ ≤
      ((p : ℝ) ^ k)⁻¹ * ((p : ℝ)⁻¹) ^ m := fun m ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp_pos _), div_eq_mul_inv,
      pow_add (p : ℝ) m k, mul_inv, ← inv_pow]
    have h1 := mul_le_mul_of_nonneg_right (abs_realGeneralizedDivisor_le_one hz (p ^ (m + k)))
      (by positivity : 0 ≤ ((p : ℝ)⁻¹) ^ m * ((p : ℝ) ^ k)⁻¹)
    linarith
  have hns := hgs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have htail : |∑' m : ℕ, realGeneralizedDivisor z (p ^ (m + k)) / (p : ℝ) ^ (m + k)| ≤
      2 / (p : ℝ) ^ k := by
    calc _ ≤ ∑' m : ℕ, ‖realGeneralizedDivisor z (p ^ (m + k)) / (p : ℝ) ^ (m + k)‖ := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
      _ ≤ ∑' m : ℕ, ((p : ℝ) ^ k)⁻¹ * ((p : ℝ)⁻¹) ^ m := Summable.tsum_le_tsum hterm hns hgs
      _ = ((p : ℝ) ^ k)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := by
          rw [tsum_mul_left,
            tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))]
      _ ≤ ((p : ℝ) ^ k)⁻¹ * 2 := mul_le_mul_of_nonneg_left
          ((inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith))
          (by positivity)
      _ = 2 / (p : ℝ) ^ k := by ring
  have hsec : |realGeneralizedDivisor z (p ^ (k - 1)) / ((p : ℝ) ^ (k - 1) * ((p : ℝ) - 1))| ≤
      2 / (p : ℝ) ^ k := by
    have hden_pos : 0 < (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) :=
      mul_pos (pow_pos hp_pos _) (by linarith)
    have hden_ge : (p : ℝ) ^ k / 2 ≤ (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) := by
      rw [show (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hk],
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp_pos.le _)
    rw [abs_div, abs_of_pos hden_pos]
    exact ((div_le_div_of_nonneg_right (abs_realGeneralizedDivisor_le_one hz _) hden_pos.le).trans
      (one_div_le_one_div_of_le (by positivity) hden_ge)).trans_eq (by ring)
  rw [lem_gz_primepower hz hp hk, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
  exact (mul_le_mul hfac ((abs_sub _ _).trans (add_le_add htail hsec)) (abs_nonneg _)
    zero_le_two).trans_eq (by ring)

/-- Uniform bound $|g_z(q)| \le 8^{\omega(q)} / q$ for $|z| \le 1$ and $q \ge 1$. -/
theorem abs_localFactor_le {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    |localFactor z q| ≤ (8 : ℝ) ^ q.primeFactors.card / (q : ℝ) := by
  rw [localFactor_eq_prod_prime_pow hz hq, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p hp ↦
    abs_localFactor_prime_pow_le hz (Nat.prime_of_mem_primeFactors hp)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp)))).trans_eq
    ?_
  rw [Finset.prod_div_distrib, Finset.prod_const]; congr 1
  conv_rhs => rw [← prod_primeFactors_pow_factorization (by omega : q ≠ 0)]
  rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl

/-- Decay bound $g_z(q) \ll_{z, \varepsilon} q^{-1 + \varepsilon}$ (`thm:local`). -/
theorem exists_abs_localFactor_le {z : ℝ} (hz : |z| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → |localFactor z q| ≤ C * (q : ℝ) ^ (-1 + ε) := by
  obtain ⟨K, hK, hpow⟩ := exists_pow_omega_le (C := 8) (by norm_num) hε
  refine ⟨K, hK, fun q hq ↦ ?_⟩
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact (abs_localFactor_le hz hq).trans <|
    (div_le_div_of_nonneg_right (hpow q hq) hqp.le).trans_eq
      (by rw [Real.rpow_add hqp, Real.rpow_neg_one]; ring)

/-- Theorem `thm:local`: absolute convergence, $g_z(1) = 1$, multiplicativity, prime evaluation
$g_z(p) = 1 - (1 - 1/p)^{z-1}$, and $g_z(q) \ll_{z, \varepsilon} q^{-1+\varepsilon}$. -/
theorem thm_local {z : ℝ} (hz : |z| ≤ 1) :
    (∀ q : ℕ, 1 ≤ q → Summable (fun a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q} ↦
      |realGeneralizedDivisor z a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℝ) / (a.1 : ℝ)|)) ∧
    localFactor z 1 = 1 ∧
    (∀ q₁ q₂ : ℕ, 1 ≤ q₁ → 1 ≤ q₂ → Nat.Coprime q₁ q₂ →
      localFactor z (q₁ * q₂) = localFactor z q₁ * localFactor z q₂) ∧
    (∀ p : ℕ, p.Prime → localFactor z p = 1 - (1 - 1 / (p : ℝ)) ^ (z - 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      |localFactor z q| ≤ C * (q : ℝ) ^ (-1 + ε)) :=
  ⟨fun _ hq ↦ localFactor_summable hz hq, localFactor_one z,
    fun _ _ hq₁ hq₂ hcop ↦ localFactor_mul_of_coprime hz hq₁ hq₂ hcop,
    fun _ hp ↦ localFactor_prime hz hp, fun _ hε ↦ exists_abs_localFactor_le hz hε⟩

end Papers.arxiv_2608_07198
