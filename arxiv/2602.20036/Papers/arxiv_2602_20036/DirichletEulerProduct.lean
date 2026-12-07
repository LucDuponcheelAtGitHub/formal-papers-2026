module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "A unified
   parametric approach to the Erdős–Straus conjecture with explicit solutions for a set of
   integers of natural density one", arXiv:2602.20036v2 (dated 2026-03-22),
   https://arxiv.org/abs/2602.20036v2. Original paper copyright (c) 2026 Philemon Urbain Mballa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2602_20036.ExplicitFamilies

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplicative Structure, Euler Product, and Asymptotics near $s = 1$

This module formalizes Subsections 1–3 of the natural density section of Philemon Urbain Mballa's
preprint (`arXiv:2602.20036v2`, dated 2026-03-22, `main.tex`,
`lines 563–690`) on top of `Papers.arxiv_2602_20036.ExplicitFamilies` and
`PaperLib.Combinatorics.Additive.ProgressionDensity`.

## Main declarations

- `Papers.arxiv_2602_20036.mem_oneModFourAllPrimesOneModFour_iff_forall_prime`,
  `Papers.arxiv_2602_20036.eq_prod_primeFactors_mod_four_eq_one_iff`,
  `Papers.arxiv_2602_20036.mul_mem_oneModFourAllPrimesOneModFour_iff`: prime-factorization and
  multiplicative closure characterizations of $\mathcal{B}$.
- `Papers.arxiv_2602_20036.indB`, `Papers.arxiv_2602_20036.indBSummandHom`,
  `Papers.arxiv_2602_20036.dirichletSeriesB`: completely multiplicative indicator of $\mathcal{B}$
  and its Dirichlet series $D(s) = \sum_{n \in \mathcal{B}} n^{-s}$.
- `Papers.arxiv_2602_20036.dirichletSeriesB_eulerProduct_tprod`,
  `Papers.arxiv_2602_20036.dirichletSeriesB_eulerProduct_subtype_tprod`,
  `Papers.arxiv_2602_20036.riemannZeta_eq_two_mul_oneModFour_mul_threeModFour`,
  `Papers.arxiv_2602_20036.dirichletSeriesB_eq_riemannZeta_mul`: Euler product
  $D(s) = \prod_{p \equiv 1 \pmod 4} (1 - p^{-s})^{-1}$, three-way factorization of $\zeta(s)$,
  and comparison identity $D(s) = \zeta(s)(1 - 2^{-s}) \prod_{p \equiv 3 \pmod 4} (1 - p^{-s})$
  for $\mathrm{Re}(s) > 1$.
- `Papers.arxiv_2602_20036.not_summable_one_div_prime_mod_four_three`,
  `Papers.arxiv_2602_20036.tendsto_tsum_one_div_prime_mod_four_three_nhdsGT_one`,
  `Papers.arxiv_2602_20036.tendsto_prod_three_mod_four_nhdsGT_one`,
  `Papers.arxiv_2602_20036.tendsto_sub_one_mul_dirichletSeriesB_nhdsGT_one`,
  `Papers.arxiv_2602_20036.isLittleO_dirichletSeriesB_one_div_sub_one`: divergence of
  $\sum_{p \equiv 3 \pmod 4} 1/p$, divergence of $\sum_{p \equiv 3 \pmod 4} p^{-s}$ as
  $s \to 1^+$, vanishing of $\prod_{p \equiv 3 \pmod 4} (1 - p^{-s})$ as $s \to 1^+$, and the
  pole-cancellation bound $D(s) = o((s - 1)^{-1})$ as $s \to 1^+$.

## Source correspondence

- `main.tex` (`lines 570–601`): `mem_oneModFourAllPrimesOneModFour_iff_forall_prime`,
  `eq_prod_primeFactors_mod_four_eq_one_iff`, `zero_notMem_oneModFourAllPrimesOneModFour`,
  `one_mem_oneModFourAllPrimesOneModFour`, `one_notMem_oneModFourHasThreeModFourPrime`,
  `mul_mem_oneModFourAllPrimesOneModFour_iff`.
- `main.tex` (`lines 594–642`): `indB`, `indBSummandHom`, `dirichletSeriesB`,
  `dirichletSeriesB_eulerProduct_hasProd`, `dirichletSeriesB_eulerProduct_tprod`,
  `dirichletSeriesB_eulerProduct_subtype_tprod`,
  `riemannZeta_eq_two_mul_oneModFour_mul_threeModFour`, `dirichletSeriesB_eq_riemannZeta_mul`.
- `main.tex` (`lines 646–690`): `not_summable_one_div_prime_mod_four_three`,
  `tendsto_tsum_one_div_prime_mod_four_three_nhdsGT_one`,
  `tendsto_prod_three_mod_four_nhdsGT_one`, `tendsto_sub_one_mul_dirichletSeriesB_nhdsGT_one`,
  `isLittleO_dirichletSeriesB_one_div_sub_one`.
-/

public section

namespace Papers.arxiv_2602_20036

open Asymptotics Complex Filter Topology
open scoped LSeries.notation

/-! ### Subsection 1–2: Multiplicative characterization of $\mathcal{B}$ -/

/-- Any positive integer whose prime divisors are all congruent to $1 \pmod 4$ automatically
satisfies $n \equiv 1 \pmod 4$ (`main.tex`, `lines 594–600`). -/
theorem mem_oneModFourAllPrimesOneModFour_iff_forall_prime {n : ℕ} :
    n ∈ oneModFourAllPrimesOneModFour ↔
      1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hn1, hprime⟩ ↦ ⟨hn1, ?_, hprime⟩⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · decide
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp4 : p % 4 = 1 := hprime p hp hpn
      have hp2 : 2 ≤ p := hp.two_le
      let m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpn
      have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with h0 | hne
        · rw [h0, mul_zero] at hpm; omega
        · exact Nat.pos_of_ne_zero hne
      have hm_lt : m < n := by nlinarith
      have hm_prime : ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1 := fun q hq hqm ↦
        hprime q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hpn))
      have hm4 : m % 4 = 1 := ih m hm_lt ⟨hm1, hm_prime⟩ hm1 hm_prime
      calc n % 4 = (p * m) % 4 := by rw [hpm]
        _ = ((p % 4) * (m % 4)) % 4 := Nat.mul_mod p m 4
        _ = 1 := by rw [hp4, hm4]

/-- Prime-factorization characterization of $\mathcal{B}$ (`main.tex`, `lines 594–600`):
$n \in \mathcal{B}$ if and only if $n \ge 1$ and $n = \prod_{p \mid n,\, p \equiv 1 \pmod 4}
p^{v_p(n)}$. -/
theorem eq_prod_primeFactors_mod_four_eq_one_iff {n : ℕ} :
    n ∈ oneModFourAllPrimesOneModFour ↔
      1 ≤ n ∧ n = ∏ p ∈ n.primeFactors with p % 4 = 1, p ^ (n.factorization p) := by
  rw [mem_oneModFourAllPrimesOneModFour_iff_forall_prime]
  constructor
  · rintro ⟨hn1, hprime⟩
    refine ⟨hn1, ?_⟩
    have hfilt : n.primeFactors.filter (fun p ↦ p % 4 = 1) = n.primeFactors := by
      refine Finset.filter_eq_self.mpr fun p hp ↦ ?_
      exact hprime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    rw [hfilt, ← Nat.support_factorization n]
    exact (Nat.prod_factorization_pow_eq_self (Nat.pos_iff_ne_zero.mp hn1)).symm
  · rintro ⟨hn1, heq⟩
    refine ⟨hn1, fun p hp hpn ↦ ?_⟩
    have hdvd : p ∣ ∏ q ∈ n.primeFactors.filter (fun q ↦ q % 4 = 1), q ^ (n.factorization q) := by
      rwa [← heq]
    have hdvd_mem : ∀ S : Finset ℕ,
        p ∣ ∏ q ∈ S, q ^ (n.factorization q) → ∃ q ∈ S, p ∣ q ^ (n.factorization q) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro h1
        exact absurd (Nat.dvd_one.mp h1) hp.ne_one
      | insert a T ha ih =>
        rw [Finset.prod_insert ha]
        intro hmul
        rcases hp.dvd_mul.mp hmul with hpa | hpT
        · exact ⟨a, Finset.mem_insert_self a T, hpa⟩
        · obtain ⟨q, hqT, hqd⟩ := ih hpT
          exact ⟨q, Finset.mem_insert_of_mem hqT, hqd⟩
    obtain ⟨q, hq_mem, hq_dvd⟩ := hdvd_mem _ hdvd
    rw [Finset.mem_filter] at hq_mem
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hq_dvd)
    simpa [hpq] using hq_mem.2

/-- `0` does not belong to $\mathcal{B}$. -/
lemma zero_notMem_oneModFourAllPrimesOneModFour :
    0 ∉ oneModFourAllPrimesOneModFour := by
  simp

/-- `1` belongs to $\mathcal{B}$. -/
lemma one_mem_oneModFourAllPrimesOneModFour :
    1 ∈ oneModFourAllPrimesOneModFour := by
  rw [mem_oneModFourAllPrimesOneModFour_iff_forall_prime]
  refine ⟨le_rfl, fun p hp h1 ↦ ?_⟩
  exact absurd (Nat.dvd_one.mp h1) hp.ne_one

/-- `1` does not belong to $\mathcal{A}$. -/
lemma one_notMem_oneModFourHasThreeModFourPrime :
    1 ∉ oneModFourHasThreeModFourPrime := by
  rintro ⟨_, _, p, hp, _, h1⟩
  exact absurd (Nat.dvd_one.mp h1) hp.ne_one

/-- Multiplicative closure of $\mathcal{B}$ (`main.tex`, `line 601`): $mn \in \mathcal{B}$ if and
only if $m \in \mathcal{B}$ and $n \in \mathcal{B}$. -/
theorem mul_mem_oneModFourAllPrimesOneModFour_iff {m n : ℕ} :
    m * n ∈ oneModFourAllPrimesOneModFour ↔
      m ∈ oneModFourAllPrimesOneModFour ∧ n ∈ oneModFourAllPrimesOneModFour := by
  simp only [mem_oneModFourAllPrimesOneModFour_iff_forall_prime]
  constructor
  · rintro ⟨hmn, hprime⟩
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hmn
      · exact Nat.pos_of_ne_zero hm0
    have hn1 : 1 ≤ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at hmn
      · exact Nat.pos_of_ne_zero hn0
    exact ⟨⟨hm1, fun p hp hpm ↦ hprime p hp (dvd_mul_of_dvd_left hpm n)⟩,
      ⟨hn1, fun p hp hpn ↦ hprime p hp (dvd_mul_of_dvd_right hpn m)⟩⟩
  · rintro ⟨⟨hm1, hmp⟩, ⟨hn1, hnp⟩⟩
    refine ⟨Nat.mul_pos hm1 hn1, fun p hp hpmn ↦ ?_⟩
    rcases hp.dvd_mul.mp hpmn with hpm | hpn
    · exact hmp p hp hpm
    · exact hnp p hp hpn

/-! ### Subsection 2: Indicator, Dirichlet series, and Euler product -/

/-- The completely multiplicative indicator function $1_{\mathcal{B}} : \mathbb{N} \to_0 \mathbb{C}$
of the set $\mathcal{B}$ (`main.tex`, `lines 594–601`). -/
@[expose] noncomputable def indB : ℕ →*₀ ℂ where
  toFun n := by
    classical
    exact if n ∈ oneModFourAllPrimesOneModFour then 1 else 0
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    classical
    simp only [mul_mem_oneModFourAllPrimesOneModFour_iff]
    by_cases hm : m ∈ oneModFourAllPrimesOneModFour <;>
      by_cases hn : n ∈ oneModFourAllPrimesOneModFour <;>
      simp [hm, hn]

/-- Definitional evaluation of `indB`. -/
lemma indB_apply (n : ℕ) :
    indB n = @ite ℂ (n ∈ oneModFourAllPrimesOneModFour) (Classical.propDecidable _) 1 0 :=
  rfl

private lemma indB_eq_one_of_mem {n : ℕ} (hn : n ∈ oneModFourAllPrimesOneModFour) :
    indB n = 1 := by
  classical
  change (if n ∈ oneModFourAllPrimesOneModFour then (1 : ℂ) else 0) = 1
  exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

private lemma indB_eq_zero_of_notMem {n : ℕ} (hn : n ∉ oneModFourAllPrimesOneModFour) :
    indB n = 0 := by
  classical
  change (if n ∈ oneModFourAllPrimesOneModFour then (1 : ℂ) else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- Value of `indB` at a prime $p$: `1` when $p \equiv 1 \pmod 4$, and `0` otherwise. -/
lemma indB_apply_prime {p : ℕ} (hp : p.Prime) :
    indB p = if p % 4 = 1 then 1 else 0 := by
  have hmem : p ∈ oneModFourAllPrimesOneModFour ↔ p % 4 = 1 := by
    rw [mem_oneModFourAllPrimesOneModFour_iff_forall_prime]
    refine ⟨fun h ↦ h.2 p hp dvd_rfl, fun h4 ↦ ⟨hp.pos, fun q hq hqp ↦ ?_⟩⟩
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]
    exact h4
  by_cases h4 : p % 4 = 1
  · rw [indB_eq_one_of_mem (hmem.mpr h4)]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd h4 h).symm
  · rw [indB_eq_zero_of_notMem (fun h ↦ h4 (hmem.mp h))]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h h4).symm

/-- Norm bound `‖indB n‖ ≤ 1` for all `n : ℕ`. -/
lemma norm_indB_le_one (n : ℕ) : ‖indB n‖ ≤ 1 := by
  by_cases hn : n ∈ oneModFourAllPrimesOneModFour
  · rw [indB_eq_one_of_mem hn, norm_one]
  · rw [indB_eq_zero_of_notMem hn, norm_zero]
    norm_num

/-- The summand $n \mapsto 1_{\mathcal{B}}(n) n^{-s}$ is completely multiplicative
and vanishes at `0`. -/
@[expose] noncomputable def indBSummandHom (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := indB n * (n : ℂ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rw [map_mul, Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg _]
    ring

@[simp]
lemma indBSummandHom_apply (s : ℂ) (n : ℕ) :
    indBSummandHom s n = indB n * (n : ℂ) ^ (-s) :=
  rfl

/-- The Dirichlet series $D(s) = \sum_{n \in \mathcal{B}} \frac{1}{n^s}$
(`main.tex`, `line 606`). -/
@[expose] noncomputable def dirichletSeriesB (s : ℂ) : ℂ :=
  ∑' n : ℕ, indB n * (n : ℂ) ^ (-s)

/-- Definitional unfolding for `dirichletSeriesB`. -/
lemma dirichletSeriesB_def (s : ℂ) :
    dirichletSeriesB s = ∑' n : ℕ, indB n * (n : ℂ) ^ (-s) :=
  rfl

/-- Absolute convergence of $D(s)$ for $\mathrm{Re}(s) > 1$ (`main.tex`, `line 609`). -/
theorem summable_norm_indB_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖indB n * (n : ℂ) ^ (-s)‖) := by
  have hzeta := summable_riemannZetaSummand hs
  refine hzeta.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul]
  simpa [riemannZetaSummandHom] using
    mul_le_of_le_one_left (norm_nonneg _) (norm_indB_le_one n)

/-- Expressing $D(s)$ as a sum over $n \in \mathcal{B}$ (`main.tex`, `line 606`). -/
theorem dirichletSeriesB_eq_tsum_subtype (s : ℂ) :
    dirichletSeriesB s = ∑' n : oneModFourAllPrimesOneModFour, 1 / ((n : ℕ) : ℂ) ^ s := by
  rw [dirichletSeriesB_def, tsum_subtype oneModFourAllPrimesOneModFour
    (fun n : ℕ ↦ 1 / (n : ℂ) ^ s)]
  congr 1 with n
  by_cases hn : n ∈ oneModFourAllPrimesOneModFour
  · rw [indB_eq_one_of_mem hn, Set.indicator_of_mem hn, one_mul, Complex.cpow_neg, one_div]
  · rw [indB_eq_zero_of_notMem hn, Set.indicator_of_notMem hn, zero_mul]

/-- Euler product for $D(s)$ over all primes (`main.tex`, `line 612`):
$D(s) = \prod_{p} (1 - 1_{\mathcal{B}}(p) p^{-s})^{-1}$ for $\mathrm{Re}(s) > 1$. -/
theorem dirichletSeriesB_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - indB p * (p : ℂ) ^ (-s))⁻¹) (dirichletSeriesB s) := by
  have hsum : Summable (fun n : ℕ ↦ ‖indBSummandHom s n‖) := by
    simpa only [indBSummandHom_apply] using summable_norm_indB_mul_cpow hs
  have heq : ∑' n : ℕ, indBSummandHom s n = dirichletSeriesB s := by
    simp only [indBSummandHom_apply, dirichletSeriesB_def]
  rw [← heq]
  simpa only [indBSummandHom_apply] using
    EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum

/-- `tprod` form of the Euler product for $D(s)$ over `Nat.Primes`. -/
theorem dirichletSeriesB_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - indB p * (p : ℂ) ^ (-s))⁻¹ = dirichletSeriesB s :=
  (dirichletSeriesB_eulerProduct_hasProd hs).tprod_eq

/-- Euler product for $D(s)$ restricted to primes $p \equiv 1 \pmod 4$
(`main.tex`, `line 612`). -/
theorem dirichletSeriesB_eulerProduct_subtype_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ =
      dirichletSeriesB s := by
  rw [← dirichletSeriesB_eulerProduct_tprod hs]
  have hsub := tprod_subtype_eq_of_mulSupport_subset
    (f := fun p : Nat.Primes ↦ (1 - indB p * (p : ℂ) ^ (-s))⁻¹)
    (s := {p : Nat.Primes | (p : ℕ) % 4 = 1}) ?_
  · rw [← hsub]
    congr 1 with p
    have hp1 : (p.1 : ℕ) % 4 = 1 := p.2
    simp [indB_apply_prime p.1.prop, hp1]
  · rintro p hp
    simp only [Function.mem_mulSupport, ne_eq, Set.mem_ofPred_eq] at hp ⊢
    by_contra hne
    have hind : indB p = 0 := by
      rw [indB_apply_prime p.prop]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    simp [hind] at hp

private lemma norm_prime_cpow_lt_one {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
  have hp_pos : (0 : ℝ) < (p : ℕ) := by positivity
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

private lemma norm_prime_cpow_lt_half {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
  have hp_pos : (0 : ℝ) < (p : ℕ) := by positivity
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
  calc ((p : ℕ) : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    _ < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

private lemma norm_inv_one_sub_sub_one_le {z : ℂ} (hz : ‖z‖ < 1 / 2) (hne : 1 - z ≠ 0) :
    ‖(1 - z)⁻¹ - 1‖ ≤ 2 * ‖z‖ := by
  have hdiff : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp [hne]; ring
  have hhalf : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
    have htri : (1 : ℝ) ≤ ‖1 - z‖ + ‖z‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖(1 - z) + z‖ := by ring_nf
        _ ≤ ‖1 - z‖ + ‖z‖ := norm_add_le _ _
    linarith
  rw [hdiff, norm_div, div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hhalf (norm_nonneg z)]

private lemma one_sub_prime_cpow_ne_zero {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have heq : ((p : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ = 1 := by rw [heq, norm_one]
  linarith [norm_prime_cpow_lt_one hs p]

private lemma summable_norm_prime_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ ‖((p : ℕ) : ℂ) ^ (-s)‖) :=
  (summable_riemannZetaSummand hs).comp_injective Subtype.val_injective

/-- Three-way Euler product decomposition of $\zeta(s)$ (`main.tex`, `lines 624–626`):
for $\mathrm{Re}(s) > 1$,
$$\zeta(s) = \left(1 - \frac{1}{2^s}\right)^{-1}
  \prod_{p \equiv 1 \pmod 4} \left(1 - \frac{1}{p^s}\right)^{-1}
  \prod_{p \equiv 3 \pmod 4} \left(1 - \frac{1}{p^s}\right)^{-1}.$$ -/
theorem riemannZeta_eq_two_mul_oneModFour_mul_threeModFour {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (1 - (2 : ℂ) ^ (-s))⁻¹ *
        (∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹) *
        (∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹) := by
  classical
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let f₂ : Nat.Primes → ℂ := fun p ↦ if p = p₂ then (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ else 1
  let f₁ : Nat.Primes → ℂ := fun p ↦ if (p : ℕ) % 4 = 1 then (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ else 1
  let f₃ : Nat.Primes → ℂ := fun p ↦ if (p : ℕ) % 4 = 3 then (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ else 1
  have hhas_f₂ : HasProd f₂ (1 - (2 : ℂ) ^ (-s))⁻¹ := by
    have h0 := hasProd_ite_eq p₂ (1 - ((p₂ : ℕ) : ℂ) ^ (-s))⁻¹
    have hfun : (fun b' : Nat.Primes ↦ if b' = p₂ then (1 - ((p₂ : ℕ) : ℂ) ^ (-s))⁻¹ else 1) =
        f₂ := by
      ext p; by_cases hp : p = p₂ <;> simp [f₂, hp]
    rw [hfun] at h0
    simpa [p₂] using h0
  have hm_f₂ : Multipliable f₂ := hhas_f₂.multipliable
  have hm_f₁ : Multipliable f₁ := by
    refine (dirichletSeriesB_eulerProduct_hasProd hs).multipliable.congr fun p ↦ ?_
    dsimp only [f₁]
    rw [indB_apply_prime p.prop]
    split_ifs <;> simp
  have hm_f₃ : Multipliable f₃ := by
    have hsum3 : Summable (fun p : Nat.Primes ↦ ‖f₃ p - 1‖) := by
      refine ((summable_norm_prime_cpow hs).mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun p ↦ ?_
      dsimp only [f₃]
      split_ifs
      · exact norm_inv_one_sub_sub_one_le (norm_prime_cpow_lt_half hs p)
          (one_sub_prime_cpow_ne_zero hs p)
      · simp
    exact (multipliable_one_add_of_summable hsum3).congr fun p ↦ add_sub_cancel _ _
  have hf₂_prod : ∏' p : Nat.Primes, f₂ p = (1 - (2 : ℂ) ^ (-s))⁻¹ := hhas_f₂.tprod_eq
  have hf₁_prod : ∏' p : Nat.Primes, f₁ p =
      ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
    have hsub := tprod_subtype_eq_of_mulSupport_subset (f := f₁)
      (s := {p : Nat.Primes | (p : ℕ) % 4 = 1}) ?_
    · rw [← hsub]; congr 1 with p
      have hp1 : (p.1 : ℕ) % 4 = 1 := p.2
      simp [f₁, hp1]
    · rintro p hp
      simp only [Function.mem_mulSupport, ne_eq, Set.mem_ofPred_eq, f₁] at hp ⊢
      by_contra hne; simp [hne] at hp
  have hf₃_prod : ∏' p : Nat.Primes, f₃ p =
      ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
    have hsub := tprod_subtype_eq_of_mulSupport_subset (f := f₃)
      (s := {p : Nat.Primes | (p : ℕ) % 4 = 3}) ?_
    · rw [← hsub]; congr 1 with p
      have hp3 : (p.1 : ℕ) % 4 = 3 := p.2
      simp [f₃, hp3]
    · rintro p hp
      simp only [Function.mem_mulSupport, ne_eq, Set.mem_ofPred_eq, f₃] at hp ⊢
      by_contra hne; simp [hne] at hp
  have hpoint : ∀ p : Nat.Primes, f₂ p * f₁ p * f₃ p = (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
    intro p
    by_cases hp2 : p = p₂
    · subst hp2
      have h2mod1 : ¬ (p₂ : ℕ) % 4 = 1 := by decide
      have h2mod3 : ¬ (p₂ : ℕ) % 4 = 3 := by decide
      simp [f₂, f₁, f₃, h2mod1, h2mod3]
    · have hp_ne2 : (p : ℕ) ≠ 2 := fun h ↦ hp2 (Subtype.ext h)
      have hp_odd : (p : ℕ) % 2 = 1 := Nat.odd_iff.mp (p.prop.odd_of_ne_two hp_ne2)
      by_cases hp4_1 : (p : ℕ) % 4 = 1
      · simp [f₂, f₁, f₃, hp2, hp4_1]
      · have hp4_3 : (p : ℕ) % 4 = 3 := by omega
        simp [f₂, f₁, f₃, hp2, hp4_3]
  rw [← riemannZeta_eulerProduct_tprod hs, ← hf₂_prod, ← hf₁_prod, ← hf₃_prod,
    ← hm_f₂.tprod_mul hm_f₁, ← (hm_f₂.mul hm_f₁).tprod_mul hm_f₃]
  congr 1 with p
  exact (hpoint p).symm

/-- Comparison identity between $D(s)$ and $\zeta(s)$ (`main.tex`, `lines 640–642`):
for $\mathrm{Re}(s) > 1$,
$$D(s) = \zeta(s) \left(1 - \frac{1}{2^s}\right)
  \prod_{p \equiv 3 \pmod 4} \left(1 - \frac{1}{p^s}\right).$$ -/
theorem dirichletSeriesB_eq_riemannZeta_mul {s : ℂ} (hs : 1 < s.re) :
    dirichletSeriesB s =
      riemannZeta s * (1 - (2 : ℂ) ^ (-s)) *
        ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, (1 - ((p : ℕ) : ℂ) ^ (-s)) := by
  let P₃ := {p : Nat.Primes // (p : ℕ) % 4 = 3}
  let u : P₃ → ℂ := fun p ↦ (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹
  let v : P₃ → ℂ := fun p ↦ 1 - ((p : ℕ) : ℂ) ^ (-s)
  have hsum_P₃ : Summable (fun p : P₃ ↦ ‖((p : ℕ) : ℂ) ^ (-s)‖) :=
    (summable_norm_prime_cpow hs).comp_injective Subtype.val_injective
  have hm_u : Multipliable u := by
    have hsum_u : Summable (fun p : P₃ ↦ ‖u p - 1‖) :=
      (hsum_P₃.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦
        norm_inv_one_sub_sub_one_le (norm_prime_cpow_lt_half hs p.1)
          (one_sub_prime_cpow_ne_zero hs p.1)
    exact (multipliable_one_add_of_summable hsum_u).congr fun p ↦ add_sub_cancel _ _
  have hm_v : Multipliable v := by
    have hsum_v : Summable (fun p : P₃ ↦ ‖-((p : ℕ) : ℂ) ^ (-s)‖) := by
      simpa only [norm_neg] using hsum_P₃
    exact (multipliable_one_add_of_summable hsum_v).congr fun p ↦ by simp [v, sub_eq_add_neg]
  have huv : (∏' p : P₃, u p) * (∏' p : P₃, v p) = 1 := by
    rw [← hm_u.tprod_mul hm_v]
    have hpt : (fun p : P₃ ↦ u p * v p) = fun _ ↦ (1 : ℂ) := by
      ext p; exact inv_mul_cancel₀ (one_sub_prime_cpow_ne_zero hs p.1)
    rw [hpt, tprod_one]
  have h2ne : 1 - (2 : ℂ) ^ (-s) ≠ 0 := one_sub_prime_cpow_ne_zero hs ⟨2, Nat.prime_two⟩
  rw [riemannZeta_eq_two_mul_oneModFour_mul_threeModFour hs,
    dirichletSeriesB_eulerProduct_subtype_tprod hs]
  calc dirichletSeriesB s
      = ((1 - (2 : ℂ) ^ (-s))⁻¹ * (1 - (2 : ℂ) ^ (-s))) * dirichletSeriesB s *
          ((∏' p : P₃, u p) * (∏' p : P₃, v p)) := by
        rw [inv_mul_cancel₀ h2ne, huv, one_mul, mul_one]
    _ = (1 - (2 : ℂ) ^ (-s))⁻¹ * dirichletSeriesB s * (∏' p : P₃, u p) *
          (1 - (2 : ℂ) ^ (-s)) * ∏' p : P₃, v p := by ring

/-! ### Subsection 3: Asymptotic behavior of $D(s)$ as $s \to 1^+$ -/

/-- Divergence of the prime reciprocal series $\sum_{p \equiv 3 \pmod 4} \frac{1}{p} = +\infty$
(`main.tex`, `line 668`), via `ProbabilityTheory.not_summable_one_div_prime_modEq`. -/
theorem not_summable_one_div_prime_mod_four_three :
    ¬ Summable (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 3} ↦ ((p : ℕ) : ℝ)⁻¹) := by
  intro hsum
  have hdiv := ProbabilityTheory.not_summable_one_div_prime_modEq (q := 4) (r := 3)
    (by decide) (by decide)
  let e : {p : Nat.Primes // (p : ℕ) % 4 = 3} ≃ {p : ℕ // p.Prime ∧ p ≡ 3 [MOD 4]} :=
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, by simpa [Nat.ModEq] using p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, by simpa [Nat.ModEq] using p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply hdiv
  simpa [one_div] using (e.summable_iff (f := fun p : {p : ℕ // p.Prime ∧ p ≡ 3 [MOD 4]} ↦
    ((p : ℕ) : ℝ)⁻¹)).mp hsum

private lemma summable_rpow_three_mod_four {s : ℝ} (hs : 1 < s) :
    Summable (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 3} ↦ ((p : ℕ) : ℝ) ^ (-s)) := by
  have hC : Summable (fun p : Nat.Primes ↦ ‖((p : ℕ) : ℂ) ^ (-(s : ℂ))‖) :=
    summable_norm_prime_cpow (by simpa using hs)
  refine (hC.comp_injective Subtype.val_injective).congr fun p ↦ ?_
  dsimp only [Function.comp_def]
  have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.1.prop.pos
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  simp

/-- Divergence of $\sum_{p \equiv 3 \pmod 4} p^{-s} \to +\infty$ as $s \to 1^+$ along the real
axis (`main.tex`, `line 674`). -/
theorem tendsto_tsum_one_div_prime_mod_four_three_nhdsGT_one :
    Tendsto (fun s : ℝ ↦ ∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, ((p : ℕ) : ℝ) ^ (-s))
      (𝓝[>] 1) atTop := by
  classical
  rw [tendsto_atTop]
  intro M
  let P₃ := {p : Nat.Primes // (p : ℕ) % 4 = 3}
  have hunbdd : ∃ F : Finset P₃, M + 1 < ∑ p ∈ F, ((p : ℕ) : ℝ)⁻¹ := by
    by_contra! hle
    exact not_summable_one_div_prime_mod_four_three
      (summable_of_sum_le (fun p ↦ by positivity) hle)
  obtain ⟨F, hF⟩ := hunbdd
  have hcont : Continuous fun s : ℝ ↦ ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-s) := by
    have hcont_all : ∀ S : Finset P₃, Continuous fun s : ℝ ↦ ∑ p ∈ S, ((p : ℕ) : ℝ) ^ (-s) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a T ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_pos : (0 : ℝ) < (a : ℕ) := Nat.cast_pos.mpr a.1.prop.pos
        exact ((Real.continuous_const_rpow ha_pos.ne').comp continuous_neg).add ih
    exact hcont_all F
  have hat1 : M + 1 < ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
    simpa [Real.rpow_neg_one] using hF
  have hev_gt : ∀ᶠ s in 𝓝[>] (1 : ℝ), M < ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-s) :=
    ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev_gt, self_mem_nhdsWithin] with s hs_gt (hs1 : 1 < s)
  have hs_sum : Summable (fun p : P₃ ↦ ((p : ℕ) : ℝ) ^ (-s)) :=
    summable_rpow_three_mod_four hs1
  have hle_tsum : ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-s) ≤ ∑' p : P₃, ((p : ℕ) : ℝ) ^ (-s) :=
    hs_sum.sum_le_tsum F fun p _ ↦ by positivity
  linarith

/-- Vanishing of the Euler product $P(s) = \prod_{p \equiv 3 \pmod 4} (1 - p^{-s})$ as $s \to 1^+$
along the real axis (`main.tex`, `lines 655–681`). -/
theorem tendsto_prod_three_mod_four_nhdsGT_one :
    Tendsto (fun s : ℝ ↦
        ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, (1 - ((p : ℕ) : ℝ) ^ (-s)))
      (𝓝[>] 1) (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let P₃ := {p : Nat.Primes // (p : ℕ) % 4 = 3}
  have hf0 : ∀ p : P₃, 0 ≤ ((p : ℕ) : ℝ)⁻¹ := fun _ ↦ by positivity
  have hf1 : ∀ p : P₃, ((p : ℕ) : ℝ)⁻¹ ≤ 1 := fun p ↦ by
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.1.prop.one_lt.le
    exact inv_le_one_of_one_le₀ hp1
  obtain ⟨F, hF⟩ := ProbabilityTheory.exists_finset_prod_one_sub_lt_of_not_summable hf0 hf1
    not_summable_one_div_prime_mod_four_three (half_pos hε)
  have hcont : Continuous fun s : ℝ ↦ ∏ p ∈ F, (1 - ((p : ℕ) : ℝ) ^ (-s)) := by
    have hcont_all :
        ∀ S : Finset P₃, Continuous fun s : ℝ ↦ ∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-s)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a T ha ih =>
        simp only [Finset.prod_insert ha]
        have ha_pos : (0 : ℝ) < (a : ℕ) := Nat.cast_pos.mpr a.1.prop.pos
        exact (continuous_const.sub
          ((Real.continuous_const_rpow ha_pos.ne').comp continuous_neg)).mul ih
    exact hcont_all F
  have hat1 : (∏ p ∈ F, (1 - ((p : ℕ) : ℝ) ^ (-(1 : ℝ)))) < ε / 2 := by
    simpa [Real.rpow_neg_one] using hF
  obtain ⟨d, hd, hd_ball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε / 2) (half_pos hε)
  refine ⟨d, hd, fun {s} hs_gt hs_dist ↦ ?_⟩
  have hs1 : 1 < s := hs_gt
  have hfin_lt : ∏ p ∈ F, (1 - ((p : ℕ) : ℝ) ^ (-s)) < ε := by
    have hsub := le_abs_self ((∏ p ∈ F, (1 - ((p : ℕ) : ℝ) ^ (-s))) -
      ∏ p ∈ F, (1 - ((p : ℕ) : ℝ) ^ (-(1 : ℝ))))
    have hlt := hd_ball hs_dist
    rw [Real.dist_eq] at hlt
    linarith
  have hfac_bounds : ∀ p : P₃, 0 ≤ 1 - ((p : ℕ) : ℝ) ^ (-s) ∧ 1 - ((p : ℕ) : ℝ) ^ (-s) ≤ 1 := by
    intro p
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.1.prop.one_lt.le
    have hp_pos : (0 : ℝ) < (p : ℕ) := by positivity
    have hrpow_nonneg : 0 ≤ ((p : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg hp_pos.le _
    have hrpow_le : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hmult_s : Multipliable (fun p : P₃ ↦ 1 - ((p : ℕ) : ℝ) ^ (-s)) := by
    have hsum_s : Summable (fun p : P₃ ↦ ‖((p : ℕ) : ℝ) ^ (-s)‖) := by
      refine (summable_rpow_three_mod_four hs1).congr fun p ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.1.prop.pos
      exact (Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)).symm
    exact multipliable_one_sub_of_summable hsum_s
  have htprod_le : ∏' p : P₃, (1 - ((p : ℕ) : ℝ) ^ (-s)) ≤
      ∏ p ∈ F, (1 - ((p : ℕ) : ℝ) ^ (-s)) := by
    refine le_of_tendsto hmult_s.hasProd ?_
    filter_upwards [eventually_ge_atTop F] with S hFS
    rw [← Finset.prod_sdiff hFS]
    have hrest_le : ∏ p ∈ S \ F, (1 - ((p : ℕ) : ℝ) ^ (-s)) ≤ 1 := by
      induction (S \ F) using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 := (hfac_bounds a).2
        have hT0 : 0 ≤ ∏ p ∈ T, (1 - ((p : ℕ) : ℝ) ^ (-s)) :=
          Finset.prod_nonneg fun p _ ↦ (hfac_bounds p).1
        nlinarith
    have hF_nonneg : 0 ≤ ∏ p ∈ F, (1 - ((p : ℕ) : ℝ) ^ (-s)) :=
      Finset.prod_nonneg fun p _ ↦ (hfac_bounds p).1
    nlinarith
  have htprod_nonneg : 0 ≤ ∏' p : P₃, (1 - ((p : ℕ) : ℝ) ^ (-s)) :=
    tprod_nonneg fun p ↦ (hfac_bounds p).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htprod_nonneg]
  exact lt_of_le_of_lt htprod_le hfin_lt

/-- Pole-cancellation asymptotic (`main.tex`, `lines 683–689`):
$(s - 1) D(s) \to 0$ as $s \to 1^+$ along the real axis. -/
theorem tendsto_sub_one_mul_dirichletSeriesB_nhdsGT_one :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * dirichletSeriesB s) (𝓝[>] 1) (𝓝 0) := by
  have hzeta : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * riemannZeta s) (𝓝[>] 1) (𝓝 1) := by
    refine riemannZeta_residue_one.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact_mod_cast hs.ne'
  have htwo : Tendsto (fun s : ℝ ↦ (1 - (2 : ℂ) ^ (-(s : ℂ)))) (𝓝[>] 1)
      (𝓝 (1 - (2 : ℂ) ^ (-(1 : ℂ)))) := by
    have hcont : Continuous fun s : ℝ ↦ (1 - (2 : ℂ) ^ (-(s : ℂ))) := by
      refine continuous_const.sub ?_
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      fun_prop
    exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hprodC : Tendsto (fun s : ℝ ↦
      ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))))
      (𝓝[>] 1) (𝓝 0) := by
    have hreal := Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_prod_three_mod_four_nhdsGT_one
    rw [Complex.ofReal_zero] at hreal
    refine hreal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hsum_s : Summable (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 3} ↦
        ‖((p : ℕ) : ℝ) ^ (-s)‖) := by
      refine (summable_rpow_three_mod_four hs).congr fun p ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.1.prop.pos
      exact (Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)).symm
    have hmult_s : Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 3} ↦
        1 - ((p : ℕ) : ℝ) ^ (-s)) := multipliable_one_sub_of_summable hsum_s
    have hmap := hmult_s.map_tprod (algebraMap ℝ ℂ) Complex.continuous_ofReal
    refine hmap.trans ?_
    congr 1 with p
    have hp_nonneg : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
    have hcpow_eq :
        ((p : ℕ) : ℂ) ^ (-(s : ℂ)) = (algebraMap ℝ ℂ) (((p : ℕ) : ℝ) ^ (-s)) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp_nonneg]
      rfl
    rw [map_sub, map_one, hcpow_eq]
  have hmul : Tendsto (fun s : ℝ ↦
      (((s : ℂ) - 1) * riemannZeta s) * (1 - (2 : ℂ) ^ (-(s : ℂ))) *
        ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))))
      (𝓝[>] 1) (𝓝 (1 * (1 - (2 : ℂ) ^ (-(1 : ℂ))) * 0)) :=
    (hzeta.mul htwo).mul hprodC
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [dirichletSeriesB_eq_riemannZeta_mul (by simpa using hs)]
  ring

/-- Little-$o$ pole-cancellation form (`main.tex`, `line 688`):
$D(s) = o((s - 1)^{-1})$ as $s \to 1^+$ along the real axis. -/
theorem isLittleO_dirichletSeriesB_one_div_sub_one :
    (fun s : ℝ ↦ dirichletSeriesB s) =o[𝓝[>] 1] (fun s : ℝ ↦ ((s : ℂ) - 1)⁻¹) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlim := (Metric.tendsto_nhds.mp tendsto_sub_one_mul_dirichletSeriesB_nhdsGT_one) c hc
  filter_upwards [hlim, self_mem_nhdsWithin] with s hs_norm (hs1 : 1 < s)
  have hne : (s : ℂ) - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hnorm_lt : ‖((s : ℂ) - 1) * dirichletSeriesB s‖ < c := by
    simpa [Real.dist_eq, Complex.dist_eq] using hs_norm
  have hrew : dirichletSeriesB s = ((s : ℂ) - 1)⁻¹ * (((s : ℂ) - 1) * dirichletSeriesB s) := by
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  calc ‖dirichletSeriesB s‖
      = ‖((s : ℂ) - 1)⁻¹ * (((s : ℂ) - 1) * dirichletSeriesB s)‖ := by rw [← hrew]
    _ = ‖((s : ℂ) - 1)⁻¹‖ * ‖((s : ℂ) - 1) * dirichletSeriesB s‖ := norm_mul _ _
    _ ≤ ‖((s : ℂ) - 1)⁻¹‖ * c :=
        mul_le_mul_of_nonneg_left hnorm_lt.le (norm_nonneg _)
    _ = c * ‖((s : ℂ) - 1)⁻¹‖ := mul_comm _ _

end Papers.arxiv_2602_20036
