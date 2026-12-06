module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zeng, Hangyang Meng, "Hall complement
   numbers", arXiv:2607.15010 (v1), https://arxiv.org/abs/2607.15010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2607_15010.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Number-Theoretic Lemmas for Hall Complement Numbers

Number-theoretic results for `Papers.arxiv_2607_15010` (*Hall complement numbers*, Yu Zeng and
Hangyang Meng, `arXiv:2607.15010v1`):

- **Dirichlet's theorem on arithmetic progressions (`dirichlet_infinite_primes_modEq`)**: for any
  coprime integers $a, d \in \mathbb{Z}$ with $d \neq 0$, there exist infinitely many primes $p$
  such that $p \equiv a \pmod{d}$.
- **Prime Hall-divisor progression lemma (`infinite_primes_modEq_and_gcd_div_eq_one`)**: for any
  integer $m \ge 2$ and $\xi \in \mathbb{Z}$ with $\gcd(\xi, m) = 1$, there exist infinitely many
  primes $p$ such that $p \equiv \xi \pmod{m}$ and $\gcd(m, (p - \xi) / m) = 1$.
- **Prime $> 11$ Hall divisor of $p - 1$ and $|\mathrm{PSL}_2(p)|$
  (`exists_prime_gt_eleven_isHallDivisor`)**: for any integer $m \ge 2$, there exists an odd prime
  $p > 11$ such that $m$ is a Hall divisor of $p - 1$, and whenever $m$ is odd or $4 \mid m$, $m$
  is also a Hall divisor of $p(p - 1)(p + 1) / 2$.

## Main declarations

- `Papers.arxiv_2607_15010.dirichlet_infinite_primes_modEq`
- `Papers.arxiv_2607_15010.infinite_primes_modEq_and_gcd_div_eq_one`
- `Papers.arxiv_2607_15010.exists_prime_gt_eleven_isHallDivisor`

## Source correspondence

- `Hall_complement_number.tex` (`arXiv:2607.15010v1`):
  - Section 2, Lemma 2.2: `dirichlet_infinite_primes_modEq`.
  - Section 2, Lemma 2.3: `infinite_primes_modEq_and_gcd_div_eq_one`.
  - Section 2, Lemma 2.4: `exists_prime_gt_eleven_isHallDivisor`.

## Formalization notes

- `dirichlet_infinite_primes_modEq` explicitly includes the standard implicit nonzero-modulus
  condition $d \neq 0$.
-/

public section

namespace Papers.arxiv_2607_15010

private lemma int_isCoprime_natAbs_of_gcd_eq_one {a d : ℤ} (hcop : Int.gcd a d = 1) :
    IsCoprime a (d.natAbs : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  rwa [Int.gcd_eq_natAbs] at hcop

private lemma int_modEq_of_modEq_natAbs {x y d : ℤ} (h : x ≡ y [ZMOD (d.natAbs : ℤ)]) :
    x ≡ y [ZMOD d] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  exact Int.natAbs_dvd.mp h

/-- **Dirichlet's Theorem on Arithmetic Progressions**: for any coprime integers $a, d \in
\mathbb{Z}$ with $d \neq 0$, there exist infinitely many prime numbers $p$ such that
$p \equiv a \pmod{d}$. -/
theorem dirichlet_infinite_primes_modEq {a d : ℤ} (hd : d ≠ 0) (hcop : Int.gcd a d = 1) :
    {p : ℕ | p.Prime ∧ (p : ℤ) ≡ a [ZMOD d]}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  obtain ⟨p, hpn, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq n
    (Int.natAbs_ne_zero.mpr hd) (int_isCoprime_natAbs_of_gcd_eq_one hcop)
  exact ⟨p, ⟨hp, int_modEq_of_modEq_natAbs hmod⟩, hpn⟩

/-- For any integer $m \ge 2$ and any integer $\xi$ with $\gcd(\xi, m) = 1$, there exist
infinitely many primes $p$ such that $p \equiv \xi \pmod{m}$ and
$\gcd(m, (p - \xi) / m) = 1$. -/
theorem infinite_primes_modEq_and_gcd_div_eq_one {m : ℕ} (hm : 2 ≤ m) {ξ : ℤ}
    (hcop : Int.gcd ξ m = 1) :
    {p : ℕ | p.Prime ∧ (p : ℤ) ≡ ξ [ZMOD (m : ℤ)] ∧
      Int.gcd (m : ℤ) (((p : ℤ) - ξ) / (m : ℤ)) = 1}.Infinite := by
  have hm0 : m ≠ 0 := by omega
  let R : ℕ := ∏ q ∈ m.primeFactors, q
  have hR_pos : 0 < R := Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
  let M : ℕ := m * R
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hR_pos
  let A : ℤ := ξ + (m : ℤ)
  have hAM_cop : Int.gcd A (M : ℤ) = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
    refine Nat.coprime_of_dvd fun q hq hqA hqM ↦ ?_
    have hqm : q ∣ m := by
      rcases hq.dvd_mul.mp hqM with hqm | hqR
      · exact hqm
      · obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqR
        rw [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hqr]
        exact Nat.dvd_of_mem_primeFactors hr
    have hqA_int : (q : ℤ) ∣ A := Int.natCast_dvd.mpr hqA
    have hqm_int : (q : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hqm
    have hqξ_int : (q : ℤ) ∣ ξ := by
      have hsub : (q : ℤ) ∣ A - (m : ℤ) := dvd_sub hqA_int hqm_int
      simpa [A] using hsub
    have hq_gcd : (q : ℤ) ∣ Int.gcd ξ m := Int.dvd_coe_gcd hqξ_int hqm_int
    have hq_gcd_nat : q ∣ Int.gcd ξ m := Int.ofNat_dvd.mp hq_gcd
    rw [hcop] at hq_gcd_nat
    exact hq.not_dvd_one hq_gcd_nat
  have hdir := dirichlet_infinite_primes_modEq (a := A) (d := (M : ℤ))
    (Int.natCast_ne_zero.mpr hM_pos.ne') hAM_cop
  refine hdir.mono fun p hp_mem ↦ ?_
  obtain ⟨hp, hmodM⟩ := hp_mem
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmodM.symm
  have hm_int0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm0
  have hsub_eq : (p : ℤ) - ξ = (m : ℤ) * ((R : ℤ) * t + 1) := by
    have hM_int : (M : ℤ) = (m : ℤ) * (R : ℤ) := Int.natCast_mul m R
    linear_combination ht + hM_int * t
  have hmod_m : (p : ℤ) ≡ ξ [ZMOD (m : ℤ)] :=
    (Int.modEq_iff_dvd.mpr ⟨(R : ℤ) * t + 1, hsub_eq⟩).symm
  have hdiv_eq : ((p : ℤ) - ξ) / (m : ℤ) = (R : ℤ) * t + 1 := by
    rw [hsub_eq, Int.mul_ediv_cancel_left _ hm_int0]
  refine ⟨hp, hmod_m, ?_⟩
  rw [hdiv_eq, Int.gcd_eq_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
  refine Nat.coprime_of_dvd fun q hq hqm hqdiv ↦ ?_
  have hqR : q ∣ R := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqm, hm0⟩)
  have hqRt : (q : ℤ) ∣ (R : ℤ) * t := dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hqR) t
  have hq1 : (q : ℤ) ∣ 1 := by
    have hsub : (q : ℤ) ∣ ((R : ℤ) * t + 1) - (R : ℤ) * t :=
      dvd_sub (Int.natCast_dvd.mpr hqdiv) hqRt
    simpa using hsub
  exact hq.not_dvd_one (Int.ofNat_dvd.mp hq1)

/-- For any integer $m \ge 2$, there exists an odd prime $p > 11$ such that $m$ is a Hall divisor
of $p - 1$. Furthermore, if $m$ is odd or $4 \mid m$, then $m$ is also a Hall divisor of
$p(p - 1)(p + 1) / 2$. -/
theorem exists_prime_gt_eleven_isHallDivisor {m : ℕ} (hm : 2 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ 11 < p ∧ IsHallDivisor m (p - 1) ∧
      ((Odd m ∨ 4 ∣ m) → IsHallDivisor m (p * (p - 1) * (p + 1) / 2)) := by
  have hinf := infinite_primes_modEq_and_gcd_div_eq_one hm (ξ := 1) (Int.gcd_one_left _)
  obtain ⟨p, ⟨hp, hmod, hgcd⟩, hp11⟩ := hinf.exists_gt 11
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hm_pos : 0 < m := by omega
  have hp1_pos : 0 < p - 1 := by omega
  have hcast_sub : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by omega
  have hm_dvd_p1 : m ∣ p - 1 := by
    have h' := Int.modEq_iff_dvd.mp hmod.symm
    rw [hcast_sub] at h'
    exact Int.ofNat_dvd.mp h'
  have hcop_p1 : Nat.Coprime m ((p - 1) / m) := by
    rw [hcast_sub, ← Int.natCast_ediv, Int.gcd_eq_natAbs, Int.natAbs_natCast,
      Int.natAbs_natCast] at hgcd
    exact Nat.coprime_iff_gcd_eq_one.mpr hgcd
  have hHall_p1 : IsHallDivisor m (p - 1) := ⟨hm_pos, hp1_pos, hm_dvd_p1, hcop_p1⟩
  refine ⟨p, hp, hp_odd, hp11, hHall_p1, fun hm_case ↦ ?_⟩
  have h2_dvd_add : 2 ∣ p + 1 := by
    obtain ⟨k, rfl⟩ := hp_odd
    exact ⟨k + 1, by omega⟩
  have hhalf_pos : 0 < (p + 1) / 2 := by omega
  have hprod_eq : p * (p - 1) * (p + 1) / 2 = (p - 1) * (p * ((p + 1) / 2)) := by
    obtain ⟨k, hk⟩ := h2_dvd_add
    have hk_eq : (p + 1) / 2 = k := by omega
    have hmul2 : p * (p - 1) * (p + 1) = (p - 1) * (p * k) * 2 := by
      rw [hk]
      ring
    rw [hk_eq, hmul2, Nat.mul_div_left _ (by decide)]
  rw [hprod_eq]
  refine hHall_p1.mul_right (Nat.mul_pos hp.pos hhalf_pos) ?_
  refine Nat.Coprime.mul_right ?_ ?_
  · refine (hp.coprime_iff_not_dvd.mpr fun hpm ↦ ?_).symm
    have hm_le : m ≤ p - 1 := hHall_p1.le
    have hp_le : p ≤ m := Nat.le_of_dvd hm_pos hpm
    omega
  · refine Nat.coprime_of_dvd fun q hq hqm hqhalf ↦ ?_
    have hqp1 : q ∣ p - 1 := hqm.trans hm_dvd_p1
    have hqp_add : q ∣ p + 1 := hqhalf.trans (Nat.div_dvd_of_dvd h2_dvd_add)
    have hq2 : q ∣ 2 := by
      have hsub : q ∣ (p + 1) - (p - 1) := Nat.dvd_sub hqp_add hqp1
      simpa [show (p + 1) - (p - 1) = 2 by omega] using hsub
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
    subst hq_eq2
    rcases hm_case with hm_odd | hm_four
    · exact hm_odd.not_two_dvd_nat hqm
    · obtain ⟨t, ht⟩ := hm_four.trans hm_dvd_p1
      have hhalf_eq : (p + 1) / 2 = 2 * t + 1 := by omega
      rw [hhalf_eq] at hqhalf
      omega

end Papers.arxiv_2607_15010
