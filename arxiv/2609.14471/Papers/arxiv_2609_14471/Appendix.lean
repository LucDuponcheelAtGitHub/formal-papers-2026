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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_14471.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Appendix Lemmas and `sum_min` Disproof for `arXiv:2609.14471v4`

This module formalizes Appendix A results (`Propositions A.1–A.2` and `Lemma A.2`) from
`conditional_paper_v4.tex`, together with the counterexample and sharp repaired bound for
`\label{sum over min}`. (`Proposition A.3` and `Lemma A.1` are provided directly by
`Chebyshev.psi_sub_theta_le_mul_sqrt`/`Chebyshev.theta_le_psi` and
`ZMod.ramanujanSum_intCast_eq_intRamanujanSum`/`ZMod.intRamanujanSum_def`; Fejér kernel bounds,
Lemma 5.1's cutoff counterexample, triple geometric tails, and squarefree divisor moments live in
`FejerKernel.lean`, and `\label{lem: character sum}` lives in `CharacterSum.lean`.)

## Main declarations

- `Papers.arxiv_2609_14471.integral_fourierSum_im_eq_zero_of_symm`,
  `Papers.arxiv_2609_14471.intervalIntegral_fourierSum_im_eq_zero_of_one_sub_symm`:
  Reality of Fourier integrals over symmetric sets.
- `Papers.arxiv_2609_14471.exists_rat_approx_of_mem_minorArcs_real`:
  Dirichlet rational approximation on minor arcs.
- `Papers.arxiv_2609_14471.sum_min_counterexample`,
  `Papers.arxiv_2609_14471.sum_min_repaired`:
  Counterexample to the omitted $+ X$ term in `\label{sum over min}` and the repaired bound.

## Source correspondence

- `conditional_paper_v4.tex`, Appendix A (lines 1440–1519).

## Formalization Notes

1. `\label{sum over min}` (lines 1502–1519) omits $+ X$ on the right-hand side
   (`sum_min_counterexample` and `sum_min_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Reality of symmetric Fourier integrals -/

/-- Reality of symmetric Fourier integrals on $[-A, A]$: if $I \subseteq \mathbb{R}$ satisfies
$\alpha \in I \iff -\alpha \in I$ and $F : \mathbb{Z} \to \mathbb{R}$, then
$\mathrm{Im}\int_{-A}^A \mathbf{1}_I(\alpha)\,\widehat{F}_S(\alpha)\,d\alpha = 0$. -/
theorem integral_fourierSum_im_eq_zero_of_symm (F : ℤ → ℝ) (S : Finset ℤ) (A : ℝ)
    {I : Set ℝ} (hI : ∀ α : ℝ, α ∈ I ↔ -α ∈ I) :
    (∫ α in -A..A, I.indicator (CircleMethod.fourierSum (fun n ↦ (F n : ℂ)) S) α).im = 0 := by
  let g : ℝ → ℂ := I.indicator (CircleMethod.fourierSum (fun n ↦ (F n : ℂ)) S)
  have hsymm : ∀ α : ℝ, g (-α) = starRingEnd ℂ (g α) := by
    intro α
    by_cases hα : α ∈ I
    · have hneg : -α ∈ I := (hI α).mp hα
      simp only [g, Set.indicator_of_mem hα, Set.indicator_of_mem hneg,
        fourierSum_neg_of_real, Complex.star_def]
    · have hneg : -α ∉ I := mt (hI α).mpr hα
      simp only [g, Set.indicator_of_notMem hα, Set.indicator_of_notMem hneg, map_zero]
  have hneg_eq : (∫ α in -A..A, g α) = ∫ α in -A..A, g (-α) := by
    rw [intervalIntegral.integral_comp_neg (f := g) (a := -A) (b := A)]
    simp
  have hconj : starRingEnd ℂ (∫ α in -A..A, g α) = ∫ α in -A..A, g α := by
    calc
      starRingEnd ℂ (∫ α in -A..A, g α)
        = ∫ α in -A..A, starRingEnd ℂ (g α) := (intervalIntegral.intervalIntegral_conj).symm
      _ = ∫ α in -A..A, g (-α) := by simp_rw [← hsymm]
      _ = ∫ α in -A..A, g α := hneg_eq.symm
  exact Complex.conj_eq_iff_im.mp hconj

/-- Reality of symmetric Fourier integrals on $[0, 1]$ under $\alpha \mapsto 1 - \alpha$: if
$I \subseteq \mathbb{R}$ satisfies $\alpha \in I \iff 1 - \alpha \in I$ on $[0, 1]$ and
$F : \mathbb{Z} \to \mathbb{R}$, then
$\mathrm{Im}\int_0^1 \mathbf{1}_I(\alpha)\,\widehat{F}_S(\alpha)\,d\alpha = 0$. -/
theorem intervalIntegral_fourierSum_im_eq_zero_of_one_sub_symm (F : ℤ → ℝ) (S : Finset ℤ)
    {I : Set ℝ} (hI : ∀ α ∈ Set.Icc (0 : ℝ) 1, α ∈ I ↔ 1 - α ∈ I) :
    (∫ α in (0 : ℝ)..1,
      I.indicator (CircleMethod.fourierSum (fun n ↦ (F n : ℂ)) S) α).im = 0 := by
  let g : ℝ → ℂ := I.indicator (CircleMethod.fourierSum (fun n ↦ (F n : ℂ)) S)
  have hsymm : ∀ α ∈ Set.Icc (0 : ℝ) 1, g (1 - α) = starRingEnd ℂ (g α) := by
    intro α hα
    by_cases hmem : α ∈ I
    · have h1 : 1 - α ∈ I := (hI α hα).mp hmem
      simp only [g, Set.indicator_of_mem hmem, Set.indicator_of_mem h1,
        fourierSum_one_sub_of_real, Complex.star_def]
    · have h1 : 1 - α ∉ I := mt (hI α hα).mpr hmem
      simp only [g, Set.indicator_of_notMem hmem, Set.indicator_of_notMem h1, map_zero]
  have hsub_eq : (∫ α in (0 : ℝ)..1, g (1 - α)) = ∫ α in (0 : ℝ)..1, g α := by
    rw [intervalIntegral.integral_comp_sub_left (f := g) (a := 0) (b := 1) 1]
    simp
  have hconj : starRingEnd ℂ (∫ α in (0 : ℝ)..1, g α) = ∫ α in (0 : ℝ)..1, g α := by
    have hcongr : (∫ α in (0 : ℝ)..1, starRingEnd ℂ (g α)) = ∫ α in (0 : ℝ)..1, g (1 - α) := by
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hα
      exact (hsymm α hα).symm
    calc
      starRingEnd ℂ (∫ α in (0 : ℝ)..1, g α)
        = ∫ α in (0 : ℝ)..1, starRingEnd ℂ (g α) := (intervalIntegral.intervalIntegral_conj).symm
      _ = ∫ α in (0 : ℝ)..1, g (1 - α) := hcongr
      _ = ∫ α in (0 : ℝ)..1, g α := hsub_eq
  exact Complex.conj_eq_iff_im.mp hconj

/-! ### Dirichlet rational approximation -/

/-- Rational approximation on $\mathfrak{m}(R')$: for $0 < R' \le N$ and
$\alpha \in \mathfrak{m}(R')$, there exist coprime $a \in \mathbb{Z}$, $q \in \mathbb{N}$ with
$R' < q \le N / R'$ and $|\alpha - a/q| \le q^{-2}$. -/
theorem exists_rat_approx_of_mem_minorArcs_real {N R' α : ℝ} (hR : 0 < R') (hRN : R' ≤ N)
    (hα : α ∈ minorArcs N R') :
    ∃ (q : ℕ) (a : ℤ), IsCoprime a (q : ℤ) ∧ R' < (q : ℝ) ∧ (q : ℝ) ≤ N / R' ∧
      |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  have hNR : 1 ≤ N / R' := (one_le_div hR).mpr hRN
  have hn_pos : 0 < ⌊N / R'⌋₊ := Nat.floor_pos.mpr hNR
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn_pos
  set q : ℕ := r.den
  set a : ℤ := r.num
  have hq_pos : 1 ≤ q := r.pos
  have hq_cast_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hcop : IsCoprime a (q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q ▸ r.reduced)
  have hqNR : (q : ℝ) ≤ N / R' := (Nat.cast_le.mpr hr_den).trans (Nat.floor_le (by positivity))
  have hr_eq : (r : ℝ) = (a : ℝ) / q := by exact_mod_cast (Rat.num_div_den r).symm
  have happrox_NR : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (N / R')) := by
    rw [← hr_eq]
    refine hr_approx.trans (one_div_le_one_div_of_le (mul_pos hq_cast_pos (by positivity)) ?_)
    nlinarith [(Nat.lt_floor_add_one (N / R')).le]
  have happrox_sq : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happrox_NR.trans (one_div_le_one_div_of_le (sq_pos_of_pos hq_cast_pos) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hqNR hq_cast_pos.le
  refine ⟨q, a, hcop, ?_, hqNR, happrox_sq⟩
  by_contra! hqR
  rw [mem_minorArcs_iff] at hα
  apply hα.2
  refine ⟨hα.1, q, hq_pos, hqR, a, ?_⟩
  refine (Real.distInt_le_abs_sub_int _ 0).trans ?_
  rw [Int.cast_zero, sub_zero]
  refine happrox_NR.trans ?_
  have h1 : 1 * (N / R') ≤ (q : ℝ) * (N / R') := by gcongr; exact_mod_cast hq_pos
  have hNR_pos : 0 < N / R' := by positivity
  calc
    1 / ((q : ℝ) * (N / R')) ≤ 1 / (1 * (N / R')) :=
      one_div_le_one_div_of_le (by simpa using hNR_pos) h1
    _ = R' / N := by field_simp

/-! ### Erratum 1: Counterexample and repaired bound for `\label{sum over min}` -/

/-- Counterexample demonstrating that the truncated sum
$\sum_{1 \le l \le X} \min(x/l, \|l\alpha\|_{\mathbb{Z}}^{-1})$ cannot be bounded by
$C (x/q + q) \log(2Xq)$ without the $+ X$ term on the right-hand side: for any constant
$C \in \mathbb{R}$, taking $q = k$, $a = 1$, $\alpha = 1/k$, $x = k^2$, $X = k^2$ (for large $k$)
gives LHS $\ge k^2 - k$ (even restricting strictly to terms with $\|l\alpha\|_{\mathbb{Z}} \ne 0$)
while RHS is $O(C k \log(2k^3))$. -/
theorem sum_min_counterexample (C : ℝ) :
    ∃ (q : ℕ) (a : ℤ) (α x X : ℝ),
      IsCoprime a (q : ℤ) ∧ |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 ∧
        1 ≤ (q : ℝ) ∧ 1 ≤ X ∧ 1 < x ∧
        C * (x / q + q) * Real.log (2 * X * q) <
          ∑ l ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun l : ℕ ↦ Real.distInt ((l : ℝ) * α) ≠ 0),
            min (x / (l : ℝ)) (Real.distInt ((l : ℝ) * α))⁻¹ := by
  let K : ℝ := max (|C| + 1) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hex : ∃ k : ℕ, 16 ≤ k ∧ 12 * K * (Real.log (k : ℝ) + 1) < (k : ℝ) := by
    have hpow2 : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        have h1 : (n + 1) * (n + 1) ≤ 2 * (n * n) := by nlinarith
        calc (n + 1) * (n + 1) ≤ 2 * (n * n) := h1
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by ring
    obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (24 * K))
    have hm5 : 5 ≤ m := by
      have : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 4 < m)
    have hm_gt : 24 * K < m := lt_of_le_of_lt (le_max_right _ _) hm
    have hk16 : 16 ≤ 2 ^ m := by
      have h1 : 16 ≤ 2 ^ 5 := by decide
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) hm5)
    have hpow_m : m * m ≤ 2 ^ m := hpow2 m (by omega)
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_k : Real.log ((2 ^ m : ℕ) : ℝ) ≤ m := by
      push_cast
      rw [Real.log_pow]
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hm_sq : 12 * K * ((m : ℝ) + 1) < ((2 ^ m : ℕ) : ℝ) := by
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm1_le : (m : ℝ) + 1 ≤ 2 * m := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      have h1 : 12 * K * ((m : ℝ) + 1) ≤ 24 * K * m := by nlinarith
      have h2 : 24 * K * (m : ℝ) < (m : ℝ) * m := by nlinarith
      have h3 : (m : ℝ) * m ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hpow_m
      linarith
    refine ⟨2 ^ m, hk16, ?_⟩
    nlinarith [hlog_k, hm_sq]
  obtain ⟨k, hk16, hk_big⟩ := hex
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨k, 1, 1 / (k : ℝ), (k : ℝ) ^ 2, (k : ℝ) ^ 2, isCoprime_one_left, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · exact_mod_cast (by omega : 1 ≤ k)
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  · have hfl : ⌊(k : ℝ) ^ 2⌋₊ = k * k := by
      have hsq : (k : ℝ) ^ 2 = ((k * k : ℕ) : ℝ) := by push_cast; ring
      rw [hsq, Nat.floor_natCast]
    have hterm_ge : ∀ l ∈ (Finset.Icc 1 (k * k)).filter
        (fun l : ℕ ↦ Real.distInt ((l : ℝ) * (1 / (k : ℝ))) ≠ 0),
        (1 : ℝ) ≤ min ((k : ℝ) ^ 2 / (l : ℝ)) (Real.distInt ((l : ℝ) * (1 / (k : ℝ))))⁻¹ := by
      intro l hl
      rw [Finset.mem_filter, Finset.mem_Icc] at hl
      have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl.1.1
      have hl_le : (l : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (l : ℝ) ≤ ((k * k : ℕ) : ℝ) := Nat.cast_le.mpr hl.1.2
        simpa [sq] using this
      have h1 : 1 ≤ (k : ℝ) ^ 2 / (l : ℝ) := (one_le_div hl_pos).mpr hl_le
      have hdist_pos : 0 < Real.distInt ((l : ℝ) * (1 / (k : ℝ))) :=
        lt_of_le_of_ne (Real.distInt_nonneg _) (Ne.symm hl.2)
      have hdist_half : Real.distInt ((l : ℝ) * (1 / (k : ℝ))) ≤ 1 / 2 := Real.distInt_le_half _
      have h2 : 2 ≤ (Real.distInt ((l : ℝ) * (1 / (k : ℝ))))⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ hdist_pos).mpr (by linarith)
      exact le_min h1 (by linarith)
    have hcard_ge : (k * k - k : ℕ) ≤ ((Finset.Icc 1 (k * k)).filter
        (fun l : ℕ ↦ Real.distInt ((l : ℝ) * (1 / (k : ℝ))) ≠ 0)).card := by
      have hsub : (Finset.Icc 1 (k * k)).filter (fun l : ℕ ↦ ¬ k ∣ l) ⊆
          (Finset.Icc 1 (k * k)).filter
            (fun l : ℕ ↦ Real.distInt ((l : ℝ) * (1 / (k : ℝ))) ≠ 0) := by
        intro l hl
        rw [Finset.mem_filter] at hl ⊢
        refine ⟨hl.1, fun hzero ↦ hl.2 ?_⟩
        obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp hzero
        have hmul : (l : ℝ) = (m : ℝ) * (k : ℝ) := by
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          calc
            (l : ℝ) = ((l : ℝ) * (1 / (k : ℝ))) * (k : ℝ) := by field_simp
            _ = (m : ℝ) * (k : ℝ) := by rw [hm]
        have hm_int : (l : ℤ) = m * (k : ℤ) := by exact_mod_cast hmul
        exact Int.ofNat_dvd.mp ⟨m, by linarith⟩
      have hmult_sub : (Finset.Icc 1 (k * k)).filter (fun l : ℕ ↦ k ∣ l) =
          (Finset.Icc 1 k).image (fun j ↦ k * j) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hl1, hlkk⟩, ⟨j, rfl⟩⟩
          refine ⟨j, ⟨?_, ?_⟩, rfl⟩
          · nlinarith
          · exact Nat.le_of_mul_le_mul_left hlkk (by omega)
        · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos (by omega) hj1, Nat.mul_le_mul_left k hjk⟩, ⟨j, rfl⟩⟩
      have hmult_card : ((Finset.Icc 1 (k * k)).filter (fun l : ℕ ↦ k ∣ l)).card = k := by
        rw [hmult_sub, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : k ≠ 0)),
          Nat.card_Icc]
        omega
      have hpart :=
        Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (k * k)) (p := (k ∣ ·))
      rw [Nat.card_Icc, hmult_card] at hpart
      have hcard_not : ((Finset.Icc 1 (k * k)).filter (fun l : ℕ ↦ ¬ k ∣ l)).card = k * k - k := by
        omega
      exact hcard_not ▸ Finset.card_le_card hsub
    have hLHS_ge : (k : ℝ) * ((k : ℝ) - 1) ≤
        ∑ l ∈ (Finset.Icc 1 ⌊(k : ℝ) ^ 2⌋₊).filter
          (fun l : ℕ ↦ Real.distInt ((l : ℝ) * (1 / (k : ℝ))) ≠ 0),
          min ((k : ℝ) ^ 2 / (l : ℝ)) (Real.distInt ((l : ℝ) * (1 / (k : ℝ))))⁻¹ := by
      rw [hfl]
      calc
        (k : ℝ) * ((k : ℝ) - 1) = ((k * k - k : ℕ) : ℝ) := by
          have hk_le_kk : k ≤ k * k := Nat.le_mul_self k
          rw [Nat.cast_sub hk_le_kk, Nat.cast_mul]
          ring
        _ ≤ (((Finset.Icc 1 (k * k)).filter
              (fun l : ℕ ↦ Real.distInt ((l : ℝ) * (1 / (k : ℝ))) ≠ 0)).card : ℝ) :=
            by exact_mod_cast hcard_ge
        _ = ∑ _l ∈ (Finset.Icc 1 (k * k)).filter
              (fun l : ℕ ↦ Real.distInt ((l : ℝ) * (1 / (k : ℝ))) ≠ 0), (1 : ℝ) := by
            simp
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    have hRHS_le : C * ((k : ℝ) ^ 2 / (k : ℝ) + (k : ℝ)) *
        Real.log (2 * (k : ℝ) ^ 2 * (k : ℝ)) ≤
        6 * K * (k : ℝ) * (Real.log (k : ℝ) + 1) := by
      have hlog_bd : Real.log (2 * (k : ℝ) ^ 2 * (k : ℝ)) ≤ 3 * (Real.log (k : ℝ) + 1) := by
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hle_k4 : 2 * (k : ℝ) ^ 2 * (k : ℝ) ≤ (k : ℝ) ^ 4 := by
          calc
            2 * (k : ℝ) ^ 2 * (k : ℝ) ≤ (k : ℝ) * (k : ℝ) ^ 2 * (k : ℝ) := by gcongr
            _ = (k : ℝ) ^ 4 := by ring
        have hpow3 : 2 * (k : ℝ) ^ 2 * (k : ℝ) ≤ (2 * (k : ℝ)) ^ 3 := by
          calc
            2 * (k : ℝ) ^ 2 * (k : ℝ) = 2 * (k : ℝ) ^ 3 := by ring
            _ ≤ 8 * (k : ℝ) ^ 3 := by gcongr; norm_num
            _ = (2 * (k : ℝ)) ^ 3 := by ring
        have h2 : Real.log (2 * (k : ℝ) ^ 2 * (k : ℝ)) ≤ 3 * (Real.log 2 + Real.log (k : ℝ)) := by
          calc
            Real.log (2 * (k : ℝ) ^ 2 * (k : ℝ))
              ≤ Real.log ((2 * (k : ℝ)) ^ 3) := Real.log_le_log (by positivity) hpow3
            _ = 3 * Real.log (2 * (k : ℝ)) := by rw [Real.log_pow]; norm_num
            _ = 3 * (Real.log 2 + Real.log (k : ℝ)) := by
              rw [Real.log_mul (by norm_num) hk_pos.ne']
        have hlog2_le_1 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hC_le : C ≤ K := (le_abs_self C).trans (le_trans (by linarith) (le_max_left _ _))
      have hsum_simp : (k : ℝ) ^ 2 / (k : ℝ) + (k : ℝ) = 2 * (k : ℝ) := by
        field_simp [hk_pos.ne']
        ring
      have hlog_nn : 0 ≤ Real.log (2 * (k : ℝ) ^ 2 * (k : ℝ)) := by
        refine Real.log_nonneg ?_
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
      rw [hsum_simp]
      calc
        C * (2 * (k : ℝ)) * Real.log (2 * (k : ℝ) ^ 2 * (k : ℝ))
          ≤ K * (2 * (k : ℝ)) * (3 * (Real.log (k : ℝ) + 1)) := by
            refine mul_le_mul ?_ hlog_bd hlog_nn (by positivity)
            exact mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = 6 * K * (k : ℝ) * (Real.log (k : ℝ) + 1) := by ring
    have hk_half_lt : 6 * K * (Real.log (k : ℝ) + 1) < (k : ℝ) - 1 := by
      have : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      linarith
    have hmul_lt : 6 * K * (k : ℝ) * (Real.log (k : ℝ) + 1) < (k : ℝ) * ((k : ℝ) - 1) := by
      nlinarith
    linarith

private lemma distInt_natMul_ge_of_ratApprox {q : ℕ} {a : ℤ} {α : ℝ} (hq : 2 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {m : ℕ} (hm1 : 1 ≤ m) (hmq : m ≤ q / 2) :
    let r := min (((a * m : ℤ) % q).toNat) (q - ((a * m : ℤ) % q).toNat)
    1 ≤ r ∧ r ≤ q / 2 ∧ (r : ℝ) / (2 * (q : ℝ)) ≤ Real.distInt ((m : ℝ) * α) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  set remZ : ℤ := (a * m : ℤ) % (q : ℤ)
  have hrem_nn : 0 ≤ remZ := Int.emod_nonneg _ hqZ_pos.ne'
  have hrem_lt : remZ < (q : ℤ) := Int.emod_lt_of_pos _ hqZ_pos
  have hrem_ne0 : remZ ≠ 0 := by
    intro h0
    have hdvdZ : (q : ℤ) ∣ a * (m : ℤ) := Int.dvd_of_emod_eq_zero h0
    have hdvd_m : (q : ℤ) ∣ (m : ℤ) := hcop.symm.dvd_of_dvd_mul_left hdvdZ
    have hle : q ≤ m := by exact_mod_cast Int.le_of_dvd (by exact_mod_cast hm1) hdvd_m
    omega
  set rem : ℕ := remZ.toNat
  have hrem_cast : (rem : ℤ) = remZ := Int.toNat_of_nonneg hrem_nn
  have hrem_pos : 1 ≤ rem := by omega
  have hrem_ltN : rem < q := by omega
  set r := min rem (q - rem)
  have hr1 : 1 ≤ r := le_min hrem_pos (by omega)
  have hr2 : r ≤ q / 2 := by omega
  refine ⟨hr1, hr2, ?_⟩
  have hdist_rat : (r : ℝ) / (q : ℝ) ≤ Real.distInt (((m : ℝ) * (a : ℝ)) / q) := by
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (((m : ℝ) * (a : ℝ)) / q)
    rw [hk]
    set t : ℤ := (a * (m : ℤ) - k * (q : ℤ))
    have ht_eq : ((m : ℝ) * (a : ℝ)) / q - k = (t : ℝ) / (q : ℝ) := by
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      dsimp [t]
      field_simp
      push_cast
      ring
    rw [ht_eq, abs_div, abs_of_pos hq_pos]
    refine div_le_div_of_nonneg_right ?_ hq_pos.le
    have ht_mod : t % (q : ℤ) = remZ := by
      dsimp [t, remZ]
      simp [Int.sub_mul_emod_self_right]
    have ht_abs : (r : ℤ) ≤ |t| := by
      have hdiv := Int.mul_ediv_add_emod t (q : ℤ)
      rw [ht_mod] at hdiv
      set s : ℤ := t / (q : ℤ)
      rcases le_or_gt 0 s with hs | hs
      · have : 0 ≤ t := by nlinarith
        rw [abs_of_nonneg this]
        have : (rem : ℤ) ≤ t := by nlinarith
        exact (by exact_mod_cast min_le_left rem (q - rem) : (r : ℤ) ≤ rem).trans this
      · have hs1 : s ≤ -1 := by omega
        have ht_neg : t ≤ remZ - (q : ℤ) := by nlinarith
        have ht_le0 : t ≤ 0 := by omega
        rw [abs_of_nonpos ht_le0]
        have : ((q - rem : ℕ) : ℤ) ≤ -t := by
          rw [Nat.cast_sub hrem_ltN.le, hrem_cast]
          linarith
        exact (by exact_mod_cast min_le_right rem (q - rem) : (r : ℤ) ≤ (q - rem : ℕ)).trans this
    exact_mod_cast ht_abs
  have herr : |(m : ℝ) * (α - (a : ℝ) / q)| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    have hm_le : (m : ℝ) ≤ (q : ℝ) / 2 := by
      have h2m : (2 : ℝ) * m ≤ q := by exact_mod_cast (by omega : 2 * m ≤ q)
      linarith
    calc
      (m : ℝ) * |α - (a : ℝ) / q| ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
        mul_le_mul hm_le hα (abs_nonneg _) (by positivity)
      _ = 1 / (2 * (q : ℝ)) := by field_simp
  have hsplit : ((m : ℝ) * (a : ℝ)) / q = (m : ℝ) * α + (-((m : ℝ) * (α - (a : ℝ) / q))) := by
    field_simp; ring
  have htri : Real.distInt (((m : ℝ) * (a : ℝ)) / q) ≤
      Real.distInt ((m : ℝ) * α) + |(m : ℝ) * (α - (a : ℝ) / q)| := by
    rw [hsplit]
    refine (Real.distInt_add_le _ _).trans ?_
    rw [Real.distInt_neg]
    gcongr
    simpa using Real.distInt_le_abs_sub_int ((m : ℝ) * (α - (a : ℝ) / q)) 0
  have hr_ge1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hsub : (r : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) ≥ (r : ℝ) / (2 * (q : ℝ)) := by
    have : (2 : ℝ) * (r : ℝ) - 1 ≥ (r : ℝ) := by linarith
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    rw [ge_iff_le, show (r : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) =
        (2 * (r : ℝ) - 1) / (2 * (q : ℝ)) by
      field_simp]
    exact div_le_div_of_nonneg_right this (by positivity)
  linarith

private lemma sum_biUnion_le_of_nonneg_aux {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private noncomputable def shiftBucket (q : ℕ) (α : ℝ) (m : ℕ) : ℕ :=
  ⌊Int.fract ((m : ℝ) * α) * (2 * q)⌋₊

private lemma shiftBucket_mem_range {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (m : ℕ) :
    shiftBucket q α m ∈ Finset.range (2 * q) := by
  rw [Finset.mem_range, shiftBucket]
  have hpos : (0 : ℝ) < 2 * q := by positivity
  refine (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hpos.le)).mpr ?_
  calc Int.fract ((m : ℝ) * α) * (2 * q)
      < 1 * (2 * (q : ℝ)) := mul_lt_mul_of_pos_right (Int.fract_lt_one _) hpos
    _ = ((2 * q : ℕ) : ℝ) := by push_cast; ring

private lemma shiftBucket_injOn {q : ℕ} {a : ℤ} {α : ℝ} (hq : 2 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (A : ℕ) :
    Set.InjOn (shiftBucket q α) (Finset.Ico A (A + q / 2)) := by
  intro m₁ hm₁ m₂ hm₂ heq
  by_contra hne
  rw [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
  have h2q : (0 : ℝ) < 2 * q := by positivity
  set r : ℕ := shiftBucket q α m₁
  have hu₁_lo : (r : ℝ) ≤ Int.fract ((m₁ : ℝ) * α) * (2 * q) :=
    Nat.floor_le (mul_nonneg (Int.fract_nonneg _) h2q.le)
  have hu₁_hi : Int.fract ((m₁ : ℝ) * α) * (2 * q) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu₂_lo : (r : ℝ) ≤ Int.fract ((m₂ : ℝ) * α) * (2 * q) := by
    rw [show (r : ℝ) = shiftBucket q α m₂ by exact_mod_cast heq]
    exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) h2q.le)
  have hu₂_hi : Int.fract ((m₂ : ℝ) * α) * (2 * q) < (r : ℝ) + 1 := by
    rw [show (r : ℝ) = shiftBucket q α m₂ by exact_mod_cast heq]
    exact Nat.lt_floor_add_one _
  have hdiff_lt : |Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)| <
      1 / (2 * (q : ℝ)) := by
    rw [lt_div_iff₀ h2q, ← abs_of_pos h2q, ← abs_mul, sub_mul, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdist_le : Real.distInt (((m₁ : ℝ) - m₂) * α) ≤
      |Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)| := by
    have hsplit : ((m₁ : ℝ) - m₂) * α =
        (Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)) +
          ((⌊(m₁ : ℝ) * α⌋ - ⌊(m₂ : ℝ) * α⌋ : ℤ) : ℝ) := by
      have hf₁ := Int.fract_add_floor ((m₁ : ℝ) * α)
      have hf₂ := Int.fract_add_floor ((m₂ : ℝ) * α)
      push_cast; linarith
    rw [hsplit, Real.distInt_add_intCast]
    simpa using Real.distInt_le_abs_sub_int
      (Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)) 0
  have hlb : 1 / (2 * (q : ℝ)) ≤ Real.distInt (((m₁ : ℝ) - m₂) * α) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hinfo := distInt_natMul_ge_of_ratApprox hq hcop hα
        (show 1 ≤ m₂ - m₁ by omega) (show m₂ - m₁ ≤ q / 2 by omega)
      dsimp only at hinfo
      have hpos1 : 1 / (2 * (q : ℝ)) ≤
          ((min (((a * (m₂ - m₁ : ℕ) : ℤ) % (q : ℤ)).toNat)
            (q - ((a * (m₂ - m₁ : ℕ) : ℤ) % (q : ℤ)).toNat) : ℕ) : ℝ) / (2 * (q : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hinfo.1) (by positivity)
      have hcast : ((m₂ - m₁ : ℕ) : ℝ) * α = -(((m₁ : ℝ) - m₂) * α) := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [hcast, Real.distInt_neg] at hinfo
      exact hpos1.trans hinfo.2.2
    · have hinfo := distInt_natMul_ge_of_ratApprox hq hcop hα
        (show 1 ≤ m₁ - m₂ by omega) (show m₁ - m₂ ≤ q / 2 by omega)
      dsimp only at hinfo
      have hpos1 : 1 / (2 * (q : ℝ)) ≤
          ((min (((a * (m₁ - m₂ : ℕ) : ℤ) % (q : ℤ)).toNat)
            (q - ((a * (m₁ - m₂ : ℕ) : ℤ) % (q : ℤ)).toNat) : ℕ) : ℝ) / (2 * (q : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hinfo.1) (by positivity)
      have hcast : ((m₁ - m₂ : ℕ) : ℝ) * α = ((m₁ : ℝ) - m₂) * α := by
        rw [Nat.cast_sub hgt.le]
      rw [hcast] at hinfo
      exact hpos1.trans hinfo.2.2
  linarith

private lemma sum_Ico_block_expSumCap_le_aux {q : ℕ} {a : ℤ} {α Y : ℝ}
    (hq : 1 ≤ q) (hY : 0 ≤ Y) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (A : ℕ) :
    ∑ m ∈ Finset.Ico A (A + max 1 (q / 2)), Real.expSumCap Y (m * α) ≤
      2 * Y + 4 * q * (1 + Real.log q) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hsing : Finset.Ico A (A + max 1 (1 / 2)) = {A} := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hsing, Finset.sum_singleton]
    simp only [Nat.cast_one, Real.log_one, add_zero, mul_one]
    linarith [Real.expSumCap_le_left Y (A * α)]
  · have hq2 : 2 ≤ q := by omega
    have hmax : max 1 (q / 2) = q / 2 := max_eq_right (by omega)
    rw [hmax]
    set S : Finset ℕ := Finset.Ico A (A + q / 2)
    have h2q : (0 : ℝ) < 2 * q := by positivity
    let cb : ℕ → ℝ := fun r ↦
      if r = 0 ∨ r = 2 * q - 1 then Y
      else if r < q then (2 * (q : ℝ)) / r
      else (2 * (q : ℝ)) / ((2 * q - 1 - r : ℕ) : ℝ)
    have hcb_nn : ∀ r, 0 ≤ cb r := fun r ↦ by dsimp [cb]; split_ifs <;> positivity
    have hpt : ∀ m ∈ S, Real.expSumCap Y (m * α) ≤ cb (shiftBucket q α m) := by
      intro m _
      set r := shiftBucket q α m
      have hr_lt : r < 2 * q := Finset.mem_range.mp (shiftBucket_mem_range hq2 α m)
      by_cases hbd : r = 0 ∨ r = 2 * q - 1
      · dsimp only [cb]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hbd))]
        exact Real.expSumCap_le_left Y (m * α)
      · have hr0 : r ≠ 0 := fun h ↦ hbd (Or.inl h)
        have hr1 : r ≠ 2 * q - 1 := fun h ↦ hbd (Or.inr h)
        set u : ℝ := Int.fract ((m : ℝ) * α)
        have hu_lo : (r : ℝ) / (2 * q) ≤ u :=
          (div_le_iff₀ h2q).mpr (Nat.floor_le (mul_nonneg (Int.fract_nonneg _) h2q.le))
        have hu_hi : u < ((r : ℝ) + 1) / (2 * q) :=
          (lt_div_iff₀ h2q).mpr (Nat.lt_floor_add_one (u * (2 * q)))
        by_cases hlt : r < q
        · have hu_half : u < 1 / 2 := by
            have hr_le : (r : ℝ) + 1 ≤ q := by exact_mod_cast hlt
            have hq_div : (q : ℝ) / (2 * q) = 1 / 2 := by
              have hq_ne : (q : ℝ) ≠ 0 := by positivity
              field_simp
            exact hu_hi.trans_le ((div_le_div_of_nonneg_right hr_le h2q.le).trans_eq hq_div)
          have hdist : (r : ℝ) / (2 * q) ≤ Real.distInt ((m : ℝ) * α) := by
            rw [Real.distInt_def, abs_sub_round_eq_min, min_eq_left (by linarith)]
            exact hu_lo
          have hr_pos : (0 : ℝ) < (r : ℝ) / (2 * q) := by
            have : 1 ≤ r := by omega
            positivity
          have hinv : (Real.distInt ((m : ℝ) * α))⁻¹ ≤ (2 * (q : ℝ)) / r := by
            rw [← one_div, ← one_div_div (r : ℝ) (2 * (q : ℝ))]
            exact one_div_le_one_div_of_le hr_pos hdist
          dsimp only [cb]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hbd h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
          exact (Real.expSumCap_le_inv_distInt (hr_pos.trans_le hdist)).trans hinv
        · have hu_half : 1 / 2 ≤ u := by
            have hq_le : (q : ℝ) ≤ r := by exact_mod_cast (by omega : q ≤ r)
            have hq_div : (q : ℝ) / (2 * q) = 1 / 2 := by
              have hq_ne : (q : ℝ) ≠ 0 := by positivity
              field_simp
            exact (hq_div.symm.trans_le (div_le_div_of_nonneg_right hq_le h2q.le)).trans hu_lo
          set s : ℕ := 2 * q - 1 - r
          have hdist : (s : ℝ) / (2 * q) ≤ Real.distInt ((m : ℝ) * α) := by
            rw [Real.distInt_def, abs_sub_round_eq_min, min_eq_right (by linarith)]
            have hcast : 1 - ((r : ℝ) + 1) / (2 * q) = (s : ℝ) / (2 * q) := by
              have hreal : (s : ℝ) + ((r : ℝ) + 1) = 2 * q := by
                exact_mod_cast (show s + (r + 1) = 2 * q by omega)
              field_simp; linarith
            linarith
          have hs_pos : (0 : ℝ) < (s : ℝ) / (2 * q) := by
            have : 1 ≤ s := by omega
            positivity
          have hinv : (Real.distInt ((m : ℝ) * α))⁻¹ ≤ (2 * (q : ℝ)) / s := by
            rw [← one_div, ← one_div_div (s : ℝ) (2 * (q : ℝ))]
            exact one_div_le_one_div_of_le hs_pos hdist
          dsimp only [cb]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hbd h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))]
          exact (Real.expSumCap_le_inv_distInt (hs_pos.trans_le hdist)).trans hinv
    have hrange_bd : ∑ r ∈ Finset.range (2 * q), cb r ≤ 2 * Y + 4 * q * (1 + Real.log q) := by
      have hharm : ∑ r ∈ Finset.Icc 1 (q - 1), (2 * (q : ℝ)) / r ≤ 2 * q * (1 + Real.log q) := by
        have hsub : ∑ r ∈ Finset.Icc 1 (q - 1), (r : ℝ)⁻¹ ≤ Real.log q + 1 := by
          by_cases hqm : 1 ≤ q - 1
          · refine (Nat.sum_Icc_inv_le_log_add_one hqm).trans ?_
            have hle : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
            have hpos : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast hqm
            linarith [Real.log_le_log hpos hle]
          · have hq0 : q - 1 = 0 := by omega
            rw [hq0, Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty]
            exact add_nonneg (Real.log_natCast_nonneg q) zero_le_one
        have hfac : ∑ r ∈ Finset.Icc 1 (q - 1), (2 * (q : ℝ)) / r =
            2 * (q : ℝ) * ∑ r ∈ Finset.Icc 1 (q - 1), (r : ℝ)⁻¹ := by
          simp [div_eq_mul_inv, ← Finset.mul_sum]
        rw [hfac]
        exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)
      rw [Nat.two_mul q, Finset.sum_range_add]
      have hfirst : ∑ r ∈ Finset.range q, cb r =
          Y + ∑ r ∈ Finset.Icc 1 (q - 1), (2 * (q : ℝ)) / r := by
        have hq_split : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have hc0 : cb 0 = Y := by simp [cb]
        rw [hq_split, Finset.sum_insert (by simp), hc0]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        have hbd : ¬(r = 0 ∨ r = 2 * q - 1) := by omega
        have hlt : r < q := by omega
        dsimp only [cb]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hbd h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
      have hsecond : ∑ s ∈ Finset.range q, cb (q + s) =
          Y + ∑ r ∈ Finset.Icc 1 (q - 1), (2 * (q : ℝ)) / r := by
        have hr_eq : Finset.range q = Finset.range ((q - 1) + 1) := by congr 1; omega
        have htop_val : cb (q + (q - 1)) = Y := by
          rw [show q + (q - 1) = 2 * q - 1 by omega]
          dsimp only [cb]; simp
        rw [hr_eq, Finset.sum_range_succ, add_comm, htop_val]
        congr 1
        refine Finset.sum_nbij (fun s ↦ q - 1 - s) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂; dsimp only at heq; omega
        · intro r hr
          rw [Set.mem_image]
          rw [Finset.mem_coe, Finset.mem_Icc] at hr
          exact ⟨q - 1 - r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by omega⟩
        · intro s hs
          rw [Finset.mem_range] at hs
          have hbd : ¬(q + s = 0 ∨ q + s = 2 * q - 1) := by omega
          have hlt : ¬(q + s < q) := by omega
          have hsub : 2 * q - 1 - (q + s) = q - 1 - s := by omega
          dsimp only [cb]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hbd h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)), hsub]
      rw [hfirst, hsecond]
      linarith
    calc ∑ m ∈ S, Real.expSumCap Y (m * α)
        ≤ ∑ m ∈ S, cb (shiftBucket q α m) := Finset.sum_le_sum hpt
      _ = ∑ r ∈ S.image (shiftBucket q α), cb r :=
          (Finset.sum_image (shiftBucket_injOn hq2 hcop hα A)).symm
      _ ≤ ∑ r ∈ Finset.range (2 * q), cb r := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ ↦ hcb_nn r)
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩
          exact shiftBucket_mem_range hq2 α m
      _ ≤ 2 * Y + 4 * q * (1 + Real.log q) := hrange_bd

private lemma sum_Icc_shift_expSumCap_const_le_aux {q K : ℕ} {a : ℤ} {α Y : ℝ}
    (hq : 1 ≤ q) (hK : 1 ≤ K) (hY : 0 ≤ Y) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (m₀ : ℕ) :
    ∑ m ∈ Finset.Icc (m₀ + 1) (m₀ + K), Real.expSumCap Y (m * α) ≤
      (3 * (K : ℝ) / q + 1) * (2 * Y + 4 * q * (1 + Real.log q)) := by
  set L : ℕ := max 1 (q / 2)
  have hL_pos : 1 ≤ L := le_max_left 1 (q / 2)
  have hq3L : q ≤ 3 * L := by dsimp [L]; omega
  set B : ℕ := (K - 1) / L + 1
  have hcov : Finset.Icc (m₀ + 1) (m₀ + K) ⊆
      (Finset.range B).biUnion (fun b ↦ Finset.Ico (m₀ + 1 + b * L) (m₀ + 1 + (b + 1) * L)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_biUnion]
    set b : ℕ := (m - (m₀ + 1)) / L
    refine ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), ?_⟩
    rw [Finset.mem_Ico]
    have hdiv_le : b * L ≤ m - (m₀ + 1) := Nat.div_mul_le_self _ L
    have hlt_succ : m - (m₀ + 1) < (b + 1) * L := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hL_pos
    omega
  have hB_le : (B : ℝ) ≤ 3 * (K : ℝ) / q + 1 := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
    have hdiv_mul : (((K - 1) / L : ℕ) : ℝ) * L ≤ K := by
      exact_mod_cast (Nat.div_mul_le_self (K - 1) L).trans (by omega : K - 1 ≤ K)
    have hdiv_le : (((K - 1) / L : ℕ) : ℝ) ≤ (K : ℝ) / L := (le_div_iff₀ hL_posR).mpr hdiv_mul
    have hL_ge : (K : ℝ) / L ≤ 3 * (K : ℝ) / q := by
      rw [div_le_div_iff₀ hL_posR hq_pos]
      nlinarith [show (q : ℝ) ≤ 3 * L by exact_mod_cast hq3L]
    have hB_cast : (B : ℝ) = (((K - 1) / L : ℕ) : ℝ) + 1 := by dsimp [B]; push_cast; rfl
    linarith
  have hlog_q : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hblock_nn : 0 ≤ 2 * Y + 4 * q * (1 + Real.log q) := by positivity
  calc ∑ m ∈ Finset.Icc (m₀ + 1) (m₀ + K), Real.expSumCap Y (m * α)
      ≤ ∑ m ∈ (Finset.range B).biUnion
          (fun b ↦ Finset.Ico (m₀ + 1 + b * L) (m₀ + 1 + (b + 1) * L)),
          Real.expSumCap Y (m * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov
          (fun m _ _ ↦ Real.expSumCap_nonneg hY (m * α))
    _ ≤ ∑ b ∈ Finset.range B,
          ∑ m ∈ Finset.Ico (m₀ + 1 + b * L) (m₀ + 1 + (b + 1) * L),
            Real.expSumCap Y (m * α) :=
        sum_biUnion_le_of_nonneg_aux _ _ _ (fun m ↦ Real.expSumCap_nonneg hY (m * α))
    _ ≤ ∑ _b ∈ Finset.range B, (2 * Y + 4 * q * (1 + Real.log q)) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [show m₀ + 1 + (b + 1) * L = (m₀ + 1 + b * L) + L by ring]
        exact sum_Ico_block_expSumCap_le_aux hq hY hcop hα (m₀ + 1 + b * L)
    _ = (B : ℝ) * (2 * Y + 4 * q * (1 + Real.log q)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * (K : ℝ) / q + 1) * (2 * Y + 4 * q * (1 + Real.log q)) :=
        mul_le_mul_of_nonneg_right hB_le hblock_nn

private lemma sum_range_two_pow_le_aux (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, show (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J by ring]
    linarith

/-- Sharp repaired bound for the truncated `Real.expSumCap` sum: under $|\alpha - a/q| \le q^{-2}$,
$(a, q) = 1$, and $X, q, x \ge 1$,
$\sum_{1 \le l \le X} \kappa(x/l, l\alpha) \le 128\,(x/q + X + q)\,\log(2Xq)$. -/
theorem sum_min_repaired {q : ℕ} {a : ℤ} {α x X : ℝ}
    (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hX : 1 ≤ X) (hx : 1 ≤ x) :
    ∑ l ∈ Finset.Icc 1 ⌊X⌋₊, Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) ≤
      128 * (x / (q : ℝ) + X + (q : ℝ)) * Real.log (2 * X * (q : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h2Xq_ge2 : (2 : ℝ) ≤ 2 * X * (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≠ 1)
    rw [Real.log_inv] at h
    linarith
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 * X * (q : ℝ)) :=
    hlog2.le.trans (Real.log_le_log (by norm_num) h2Xq_ge2)
  have hlog_pos : 0 < Real.log (2 * X * (q : ℝ)) := by linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hlog_eq : Real.log (2 * X * (q : ℝ)) = Real.log 2 + Real.log X + Real.log (q : ℝ) := by
    rw [Real.log_mul (by positivity) hq_pos.ne', Real.log_mul (by norm_num) (by linarith)]
  have h1log_q : 1 + Real.log (q : ℝ) ≤ 2 * Real.log (2 * X * (q : ℝ)) := by linarith
  have h1log_X : 1 + Real.log X ≤ 2 * Real.log (2 * X * (q : ℝ)) := by linarith
  set M : ℕ := ⌊X⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hX
  have hMX : (M : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hpart1 : ∑ l ∈ Finset.Icc 1 (min M (q / 2)), Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) ≤
      8 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    by_cases hq2 : q < 2
    · have hq0 : q / 2 = 0 := by omega
      rw [hq0, min_zero, Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty]
      positivity
    · push Not at hq2
      set S := Finset.Icc 1 (min M (q / 2))
      let phi : ℕ → ℕ := fun m ↦
        min (((a * m : ℤ) % (q : ℤ)).toNat) (q - ((a * m : ℤ) % (q : ℤ)).toNat)
      have hterm : ∀ m ∈ S, Real.expSumCap (x / (m : ℝ)) ((m : ℝ) * α) ≤
          2 * (q : ℝ) / (phi m : ℝ) := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        have hinfo :=
          distInt_natMul_ge_of_ratApprox hq2 hcop hα hm'.1 (hm'.2.trans (min_le_right _ _))
        dsimp only at hinfo
        have hr_pos : (0 : ℝ) < (phi m : ℝ) := by exact_mod_cast hinfo.1
        have hdist_pos : 0 < Real.distInt ((m : ℝ) * α) :=
          lt_of_lt_of_le (by positivity) hinfo.2.2
        refine (Real.expSumCap_le_inv_distInt hdist_pos).trans ?_
        rw [← one_div]
        have hinv : 1 / Real.distInt ((m : ℝ) * α) ≤ 1 / ((phi m : ℝ) / (2 * (q : ℝ))) :=
          one_div_le_one_div_of_le (by positivity) hinfo.2.2
        simpa [one_div_div] using hinv
      have hfiber : ∀ r ∈ Finset.Icc 1 (q / 2), (S.filter (fun m ↦ phi m = r)).card ≤ 2 := by
        intro r _
        have hcard_le : ∀ z : ℤ, (S.filter (fun m : ℕ ↦ (m : ℤ) ≡ z [ZMOD q])).card ≤ 1 := by
          intro z
          rw [Finset.card_le_one]
          intro m₁ hm₁ m₂ hm₂
          rw [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
          have hm12 : ((m₁ : ℤ) ≡ (m₂ : ℤ) [ZMOD q]) := hm₁.2.trans hm₂.2.symm
          have h12 : (q : ℤ) ∣ (m₁ : ℤ) - m₂ := Int.modEq_iff_dvd.mp hm12.symm
          have hm1_le : m₁ ≤ q / 2 := hm₁.1.2.trans (min_le_right _ _)
          have hm2_le : m₂ ≤ q / 2 := hm₂.1.2.trans (min_le_right _ _)
          have hdvdN : q ∣ ((m₁ : ℤ) - m₂).natAbs := by
            exact_mod_cast Int.natAbs_dvd_natAbs.mpr h12
          have hnat : ((m₁ : ℤ) - m₂).natAbs < q := by omega
          have hzero : ((m₁ : ℤ) - m₂).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN hnat
          omega
        rcases hcop with ⟨u, v, huv⟩
        have hsub : S.filter (fun m ↦ phi m = r) ⊆
            S.filter (fun m : ℕ ↦ (m : ℤ) ≡ u * (r : ℤ) [ZMOD q]) ∪
            S.filter (fun m : ℕ ↦ (m : ℤ) ≡ u * (-(r : ℤ)) [ZMOD q]) := by
          intro m hm
          rw [Finset.mem_filter] at hm
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          have hm' := Finset.mem_Icc.mp hm.1
          have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
          set remZ : ℤ := (a * m : ℤ) % (q : ℤ)
          have hrem_nn : 0 ≤ remZ := Int.emod_nonneg _ hqZ_pos.ne'
          have hrem_lt : remZ < (q : ℤ) := Int.emod_lt_of_pos _ hqZ_pos
          have hmod_rem : (a * (m : ℤ) ≡ remZ [ZMOD q]) := (Int.mod_modEq _ _).symm
          have hcases : remZ = r ∨ (q : ℤ) - remZ = r := by
            have hm_phi : min remZ.toNat (q - remZ.toNat) = r := hm.2
            rcases min_cases remZ.toNat (q - remZ.toNat) with ⟨h1, _⟩ | ⟨h1, _⟩
            · left; omega
            · right; omega
          have hcongr_mul : ∀ rhs : ℤ, (a * (m : ℤ) ≡ rhs [ZMOD q]) →
              ((m : ℤ) ≡ u * rhs [ZMOD q]) := by
            intro rhs hrhs
            have hmul : u * (a * (m : ℤ)) ≡ u * rhs [ZMOD q] := hrhs.mul_left u
            have hmod_ua : u * a ≡ 1 [ZMOD q] := by
              rw [Int.modEq_iff_dvd]
              exact ⟨v, by linarith⟩
            have hm_eq : u * (a * (m : ℤ)) ≡ (m : ℤ) [ZMOD q] := by
              simpa [mul_assoc] using hmod_ua.mul_right (m : ℤ)
            exact hm_eq.symm.trans hmul
          rcases hcases with h1 | h2
          · left; exact ⟨hm.1, hcongr_mul (r : ℤ) (h1 ▸ hmod_rem)⟩
          · right
            refine ⟨hm.1, hcongr_mul (-(r : ℤ)) ?_⟩
            have hsub_mod : (remZ ≡ -(r : ℤ) [ZMOD q]) := by
              rw [Int.modEq_iff_dvd]
              exact ⟨-1, by linarith⟩
            exact hmod_rem.trans hsub_mod
        have hle_u := Finset.card_le_card hsub
        have hunion := Finset.card_union_le
          (S.filter (fun m : ℕ ↦ (m : ℤ) ≡ u * (r : ℤ) [ZMOD q]))
          (S.filter (fun m : ℕ ↦ (m : ℤ) ≡ u * (-(r : ℤ)) [ZMOD q]))
        linarith [hle_u, hunion, hcard_le (u * (r : ℤ)), hcard_le (u * (-(r : ℤ)))]
      have himg_sub : S.image phi ⊆ Finset.Icc 1 (q / 2) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
        have hm' := Finset.mem_Icc.mp hm
        have hinfo :=
          distInt_natMul_ge_of_ratApprox hq2 hcop hα hm'.1 (hm'.2.trans (min_le_right _ _))
        exact Finset.mem_Icc.mpr ⟨hinfo.1, hinfo.2.1⟩
      calc
        ∑ m ∈ S, Real.expSumCap (x / (m : ℝ)) ((m : ℝ) * α)
          ≤ ∑ m ∈ S, 2 * (q : ℝ) / (phi m : ℝ) := Finset.sum_le_sum hterm
        _ = ∑ r ∈ S.image phi,
              ∑ m ∈ S.filter (fun m ↦ phi m = r), 2 * (q : ℝ) / (r : ℝ) := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun m hm ↦ Finset.mem_image_of_mem phi hm)]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
            rw [(Finset.mem_filter.mp hm).2]
        _ ≤ ∑ r ∈ S.image phi, 2 * (2 * (q : ℝ) / (r : ℝ)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast hfiber r (himg_sub hr)) (by positivity)
        _ ≤ ∑ r ∈ Finset.Icc 1 (q / 2), 4 * (q : ℝ) / (r : ℝ) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
              (fun _ _ _ ↦ by positivity)).trans (Finset.sum_le_sum fun r _ ↦ le_of_eq (by ring))
        _ = 4 * (q : ℝ) * ∑ r ∈ Finset.Icc 1 (q / 2), (r : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ 4 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
            gcongr
            by_cases hqh : 1 ≤ q / 2
            · refine (Nat.sum_Icc_inv_le_log_add_one hqh).trans ?_
              have hq_le : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q 2
              have hpos_qh : (0 : ℝ) < (q / 2 : ℕ) := by exact_mod_cast hqh
              linarith [Real.log_le_log hpos_qh hq_le]
            · have hq0 : q / 2 = 0 := by omega
              rw [hq0, Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty]
              exact add_nonneg (Real.log_natCast_nonneg q) zero_le_one
        _ ≤ 8 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
            have : 0 ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by positivity
            linarith
  have hpart2 : ∑ l ∈ Finset.Icc (q / 2 + 1) (min M q),
      Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) ≤
      16 * (x / (q : ℝ)) + 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    by_cases hne : q / 2 + 1 ≤ min M q
    · have hsub : Finset.Icc (q / 2 + 1) (min M q) ⊆ Finset.Icc 1 q :=
        Finset.Icc_subset_Icc (by omega) (min_le_right _ _)
      have hterm : ∀ l ∈ Finset.Icc (q / 2 + 1) (min M q),
          Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) ≤
          Real.expSumCap (2 * x / (q : ℝ)) ((l : ℝ) * α) := by
        intro l hl
        have hl1 := (Finset.mem_Icc.mp hl).1
        have hlq : (q : ℝ) / 2 ≤ (l : ℝ) := by
          have : q ≤ 2 * l := by omega
          have : (q : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast this
          linarith
        have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
        refine Real.expSumCap_mono_left ?_ ((l : ℝ) * α)
        rw [div_le_div_iff₀ hl_pos hq_pos]
        nlinarith
      have hconst := CircleMethod.sum_Icc_expSumCap_const_le hq hq
        (by positivity : 0 ≤ 2 * x / (q : ℝ)) hcop hα
      calc
        ∑ l ∈ Finset.Icc (q / 2 + 1) (min M q), Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α)
          ≤ ∑ l ∈ Finset.Icc (q / 2 + 1) (min M q),
              Real.expSumCap (2 * x / (q : ℝ)) ((l : ℝ) * α) := Finset.sum_le_sum hterm
        _ ≤ ∑ l ∈ Finset.Icc 1 q, Real.expSumCap (2 * x / (q : ℝ)) ((l : ℝ) * α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ ↦ Real.expSumCap_nonneg (by positivity) _)
        _ ≤ (3 * (q : ℝ) / (q : ℝ) + 1) *
              (2 * (2 * x / (q : ℝ)) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := hconst
        _ = 4 * (4 * x / (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
            have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
            field_simp; ring
        _ = 16 * (x / (q : ℝ)) + 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
    · rw [Finset.Icc_eq_empty hne, Finset.sum_empty]
      positivity
  have hpart3 : ∑ l ∈ Finset.Icc (q + 1) M, Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) ≤
      28 * (x / (q : ℝ)) * (1 + Real.log X) + 64 * X * (1 + Real.log (q : ℝ)) := by
    by_cases hqM : q + 1 ≤ M
    · set J : ℕ := Nat.log 2 ((M - 1) / q)
      have hdiv_pos : 0 < (M - 1) / q := Nat.div_pos (by omega) hq
      have hpowJ_le : 2 ^ J * q ≤ M - 1 :=
        (Nat.mul_le_mul_right q (Nat.pow_log_le_self 2 hdiv_pos.ne')).trans
          (Nat.div_mul_le_self (M - 1) q)
      have hcov : Finset.Icc (q + 1) M ⊆
          (Finset.range (J + 1)).biUnion
            (fun j ↦ Finset.Icc (2 ^ j * q + 1) (min M (2 ^ (j + 1) * q))) := by
        intro l hl
        rw [Finset.mem_Icc] at hl
        rw [Finset.mem_biUnion]
        set j : ℕ := Nat.log 2 ((l - 1) / q)
        have hlq_pos : 0 < (l - 1) / q := Nat.div_pos (by omega) hq
        have hj_le : j ≤ J := Nat.log_mono_right (Nat.div_le_div_right (by omega))
        have hlo : 2 ^ j * q ≤ l - 1 :=
          (Nat.mul_le_mul_right q (Nat.pow_log_le_self 2 hlq_pos.ne')).trans
            (Nat.div_mul_le_self (l - 1) q)
        have hhi : l - 1 < 2 ^ (j + 1) * q := by
          by_contra! hge
          exact not_lt_of_ge ((Nat.le_div_iff_mul_le hq).mpr hge)
            (Nat.lt_pow_succ_log_self (by norm_num) ((l - 1) / q))
        refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
        · omega
        · exact le_min hl.2 (by omega)
      have hJ_bd : ((J + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log X) := by
        have hpow_le_X : (2 : ℝ) ^ J ≤ X := by
          have hpowM : 2 ^ J ≤ M := (Nat.le_mul_of_pos_right (2 ^ J) hq).trans (by omega)
          have hpow_R : (2 : ℝ) ^ J ≤ (M : ℝ) := by exact_mod_cast hpowM
          exact hpow_R.trans hMX
        have hlog_pow : (J : ℝ) * Real.log 2 ≤ Real.log X := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hpow_le_X
        have hJ_nn : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        push_cast
        nlinarith
      have hblock_j : ∀ j ∈ Finset.range (J + 1),
          ∑ l ∈ Finset.Icc (2 ^ j * q + 1) (min M (2 ^ (j + 1) * q)),
              Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) ≤
            8 * (x / (q : ℝ)) + 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) * (2 : ℝ) ^ j := by
        intro j hj
        rw [Finset.mem_range] at hj
        set Xj : ℕ := 2 ^ j * q
        have hXj_pos : 1 ≤ Xj := Nat.mul_pos (by positivity) hq
        have hXj_le : Xj ≤ M - 1 :=
          (Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hpowJ_le
        set Kj : ℕ := min M (2 * Xj) - Xj
        have hKj_pos : 1 ≤ Kj := by omega
        have hKj_le : Kj ≤ Xj := by omega
        have hIcc_eq : Finset.Icc (2 ^ j * q + 1) (min M (2 ^ (j + 1) * q)) =
            Finset.Icc (Xj + 1) (Xj + Kj) := by
          have h2 : 2 ^ (j + 1) * q = 2 * Xj := by dsimp [Xj]; ring
          rw [h2]; congr 1; omega
        have hmono : ∑ l ∈ Finset.Icc (2 ^ j * q + 1) (min M (2 ^ (j + 1) * q)),
              Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) ≤
            ∑ l ∈ Finset.Icc (Xj + 1) (Xj + Kj),
              Real.expSumCap (x / (Xj : ℝ)) ((l : ℝ) * α) := by
          rw [hIcc_eq]
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl1 := (Finset.mem_Icc.mp hl).1
          exact Real.expSumCap_mono_left
            (div_le_div_of_nonneg_left hx0 (Nat.cast_pos.mpr hXj_pos)
              (by exact_mod_cast (by omega : Xj ≤ l))) ((l : ℝ) * α)
        have hshift := sum_Icc_shift_expSumCap_const_le_aux hq hKj_pos
          (div_nonneg hx0 (Nat.cast_nonneg Xj)) hcop hα Xj
        have hXj_R : (Xj : ℝ) = (2 : ℝ) ^ j * (q : ℝ) := by dsimp [Xj]; push_cast; rfl
        have hKj_R : (Kj : ℝ) ≤ Xj := by exact_mod_cast hKj_le
        have hfac_le : 3 * (Kj : ℝ) / (q : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ j := by
          have h3 : 3 * (Kj : ℝ) / (q : ℝ) ≤ 3 * (Xj : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hq_pos.le
          have hdiv : 3 * (Xj : ℝ) / (q : ℝ) = 3 * (2 : ℝ) ^ j := by
            rw [hXj_R]; field_simp [hq_pos.ne']
          have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          linarith
        calc ∑ l ∈ Finset.Icc (2 ^ j * q + 1) (min M (2 ^ (j + 1) * q)),
                Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α)
            ≤ (3 * (Kj : ℝ) / (q : ℝ) + 1) *
                (2 * (x / (Xj : ℝ)) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := hmono.trans hshift
          _ ≤ (4 * (2 : ℝ) ^ j) *
                (2 * (x / (Xj : ℝ)) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
              exact mul_le_mul_of_nonneg_right hfac_le (by positivity)
          _ = 8 * (x / (q : ℝ)) + 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) * (2 : ℝ) ^ j := by
              rw [hXj_R]
              have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
              have hpow_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
              field_simp; ring
      have h2Jq_le : (2 : ℝ) ^ J * (q : ℝ) ≤ X := by
        have h2Jq_M : (2 : ℝ) ^ J * (q : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (hpowJ_le.trans (Nat.sub_le M 1))
        exact h2Jq_M.trans hMX
      calc ∑ l ∈ Finset.Icc (q + 1) M, Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α)
          ≤ ∑ l ∈ (Finset.range (J + 1)).biUnion
              (fun j ↦ Finset.Icc (2 ^ j * q + 1) (min M (2 ^ (j + 1) * q))),
              Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov
              (fun l _ _ ↦ Real.expSumCap_nonneg (div_nonneg hx0 (Nat.cast_nonneg l)) _)
        _ ≤ ∑ j ∈ Finset.range (J + 1),
              ∑ l ∈ Finset.Icc (2 ^ j * q + 1) (min M (2 ^ (j + 1) * q)),
                Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) :=
            sum_biUnion_le_of_nonneg_aux _ _ _
              (fun l ↦ Real.expSumCap_nonneg (div_nonneg hx0 (Nat.cast_nonneg l)) _)
        _ ≤ ∑ j ∈ Finset.range (J + 1),
              (8 * (x / (q : ℝ)) + 16 * (q : ℝ) * (1 + Real.log (q : ℝ)) * (2 : ℝ) ^ j) :=
            Finset.sum_le_sum hblock_j
        _ = 8 * (x / (q : ℝ)) * ((J + 1 : ℕ) : ℝ) +
              16 * (q : ℝ) * (1 + Real.log (q : ℝ)) * ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ ≤ 8 * (x / (q : ℝ)) * (2 * (1 + Real.log X)) +
              16 * (q : ℝ) * (1 + Real.log (q : ℝ)) * (2 * (2 : ℝ) ^ J) := by
            gcongr
            exact sum_range_two_pow_le_aux J
        _ = 16 * (x / (q : ℝ)) * (1 + Real.log X) +
              32 * ((2 : ℝ) ^ J * (q : ℝ)) * (1 + Real.log (q : ℝ)) := by ring
        _ ≤ 28 * (x / (q : ℝ)) * (1 + Real.log X) + 64 * X * (1 + Real.log (q : ℝ)) := by
            have h1 : 16 * (x / (q : ℝ)) * (1 + Real.log X) ≤
                28 * (x / (q : ℝ)) * (1 + Real.log X) := by
              have : 0 ≤ (x / (q : ℝ)) * (1 + Real.log X) := by positivity
              linarith
            have h2 : 32 * ((2 : ℝ) ^ J * (q : ℝ)) * (1 + Real.log (q : ℝ)) ≤
                64 * X * (1 + Real.log (q : ℝ)) := by
              have : 32 * ((2 : ℝ) ^ J * (q : ℝ)) ≤ 64 * X := by linarith
              exact mul_le_mul_of_nonneg_right this (by positivity)
            linarith
    · rw [Finset.Icc_eq_empty hqM, Finset.sum_empty]
      positivity
  have hcov_all : Finset.Icc 1 M ⊆
      Finset.Icc 1 (min M (q / 2)) ∪
      (Finset.Icc (q / 2 + 1) (min M q) ∪ Finset.Icc (q + 1) M) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hsum_all : ∑ l ∈ Finset.Icc 1 M, Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) ≤
      8 * (q : ℝ) * (1 + Real.log (q : ℝ)) +
      (16 * (x / (q : ℝ)) + 16 * (q : ℝ) * (1 + Real.log (q : ℝ))) +
      (28 * (x / (q : ℝ)) * (1 + Real.log X) + 64 * X * (1 + Real.log (q : ℝ))) := by
    have hnn : ∀ l : ℕ, 0 ≤ Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α) :=
      fun l ↦ Real.expSumCap_nonneg (div_nonneg hx0 (Nat.cast_nonneg l)) _
    let f : ℕ → ℝ := fun l ↦ Real.expSumCap (x / (l : ℝ)) ((l : ℝ) * α)
    let s₁ := Finset.Icc 1 (min M (q / 2))
    let s₂ := Finset.Icc (q / 2 + 1) (min M q)
    let s₃ := Finset.Icc (q + 1) M
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov_all (fun l _ _ ↦ hnn l)
    have h2u := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂ ∪ s₃) (f := f)
    have h2i : 0 ≤ ∑ l ∈ s₁ ∩ (s₂ ∪ s₃), f l := Finset.sum_nonneg fun l _ ↦ hnn l
    have h3u := Finset.sum_union_inter (s₁ := s₂) (s₂ := s₃) (f := f)
    have h3i : 0 ≤ ∑ l ∈ s₂ ∩ s₃, f l := Finset.sum_nonneg fun l _ ↦ hnn l
    linarith [h1, h2u, h2i, h3u, h3i, hpart1, hpart2, hpart3]
  have hxq_comb : 16 * (x / (q : ℝ)) + 28 * (x / (q : ℝ)) * (1 + Real.log X) ≤
      128 * (x / (q : ℝ)) * Real.log (2 * X * (q : ℝ)) := by
    have h1 : 16 * (x / (q : ℝ)) ≤ 16 * (x / (q : ℝ)) * (1 + Real.log X) := by
      have hxq_nn : 0 ≤ x / (q : ℝ) := by positivity
      nlinarith
    have h2 : 44 * (x / (q : ℝ)) * (1 + Real.log X) ≤
        88 * (x / (q : ℝ)) * Real.log (2 * X * (q : ℝ)) := by
      have hxq_nn : 0 ≤ x / (q : ℝ) := by positivity
      nlinarith
    have h3 : 88 * (x / (q : ℝ)) * Real.log (2 * X * (q : ℝ)) ≤
        128 * (x / (q : ℝ)) * Real.log (2 * X * (q : ℝ)) := by
      have : 0 ≤ (x / (q : ℝ)) * Real.log (2 * X * (q : ℝ)) := by positivity
      linarith
    linarith
  have hX_comb : 64 * X * (1 + Real.log (q : ℝ)) ≤
      128 * X * Real.log (2 * X * (q : ℝ)) := by nlinarith
  have hq_comb : 24 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
      128 * (q : ℝ) * Real.log (2 * X * (q : ℝ)) := by nlinarith
  linarith

end Papers.arxiv_2609_14471

end
