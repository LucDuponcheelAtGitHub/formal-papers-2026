module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor, "Two
   Multi--Draw Coupon Collector models with different retention rules", arXiv:2607.01463,
   https://arxiv.org/abs/2607.01463. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_01463.ProblemIExact

import TauCeti.Analysis.Contour.Residue.PrincipalPart

/-!
# Problem I: Full Asymptotic Expansion, Nonzero Pole Decay, and Variance

Complete formalization of the asymptotic theory for Problem I (keep all newly observed coupons,
hitting time $T_{N,d}$) in Doumas and Spektor (*Two Multi--Draw Coupon Collector models with
different retention rules*, `arXiv:2607.01463`, Sections 2 and 5, and Appendix):

1. **Full asymptotic expansion of $\mathbb{E}[T_{N,d}]$ (`\label{thm:fullI}`, `\label{39}`,
   Appendix `\label{40}`–`\label{48}`)**: power-series inversion expansions of $A_N^{-1}$ and
   $A_N^{-2}$, expansion of $B_N$, combination with
   `Real.isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff`
   to prove `fullI_asymptotic_expansion`, explicit low-order coefficients (`fullILambda_zero`,
   `fullINu_zero`, `fullILambda_one`, `fullINu_one`), $d = 1$ collapse (`\label{cor:d1}`), and the
   $d = 3$ expansion up to $O(\log N / N^2)$ (`\label{rem:d3}`).
2. **Asymptotics of the $s = 0$ residue (`\label{lem:res0}`, `\label{res0lemma}`, `\label{15}`)**:
   four-term expansion of $-\mathrm{Res}_{s=0} G_N(s)$
   (`neg_residue_keepAllIntegrand_zero_asymptotic`).
3. **Exponentially small contribution of nonzero poles (`\label{lem:nonzero}`,
   `\label{16}`–`\label{31}`)**: localization of the $d - 1$ nonzero zeros
   $\omega_{1,N}, \dots, \omega_{d-1,N}$ around $N(1 - e^{2\pi i j / d})$, lower bound
   $|Q_N'(\omega_{j,N})| \ge c_d / N$, Riemann-sum and factorial bounds on $|K_N(\omega_{j,N})|$
   from $\mathcal{I}(a_j) = 1 + \int_0^1 \log |a_j - t|\,dt > 0$, and exponential decay of both
   simple-pole (`sum_residue_keepAllIntegrand_nonzero_isBigO_exp`) and double-pole
   (`sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`) nonzero-pole sums.
4. **Four-term expansion of $\mathbb{E}[T_{N,d}]$ (`\label{result}`, `\label{32}`) and leading-order
   variance (`\label{thm:varI}`, `\label{varI}`)**: combination of residue asymptotics to obtain
   `integral_keepAllTime_asymptotic_four_term` and $\mathrm{Var}[T_{N,d}] \sim \frac{\pi^2}{6}
   \frac{N^2}{d^2}$ (`tendsto_variance_keepAllTime_div`, `variance_keepAllTime_isEquivalent`).

## Main declarations

- **Full expansion and low-order coefficients**:
  `Papers.«arxiv-2607.01463».invHarmCoeff_isBigO`,
  `Papers.«arxiv-2607.01463».sqInvHarmCoeff_isBigO`,
  `Papers.«arxiv-2607.01463».pairHarmCoeff_isBigO`,
  `Papers.«arxiv-2607.01463».fullI_asymptotic_expansion`,
  `Papers.«arxiv-2607.01463».fullILambda_zero`,
  `Papers.«arxiv-2607.01463».fullINu_zero`,
  `Papers.«arxiv-2607.01463».fullILambda_one`,
  `Papers.«arxiv-2607.01463».fullINu_one`,
  `Papers.«arxiv-2607.01463».fullILambda_one_left`,
  `Papers.«arxiv-2607.01463».fullINu_one_left`,
  `Papers.«arxiv-2607.01463».fullI_asymptotic_one`,
  `Papers.«arxiv-2607.01463».fullI_asymptotic_three`.
- **$s = 0$ residue and nonzero-pole exponential decay**:
  `Papers.«arxiv-2607.01463».neg_residue_keepAllIntegrand_zero_asymptotic`,
  `Papers.«arxiv-2607.01463».sum_residue_keepAllIntegrand_nonzero_isBigO_exp`,
  `Papers.«arxiv-2607.01463».sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`.
- **Four-term mean expansion and leading-order variance**:
  `Papers.«arxiv-2607.01463».integral_keepAllTime_asymptotic_four_term`,
  `Papers.«arxiv-2607.01463».tendsto_variance_keepAllTime_div`,
  `Papers.«arxiv-2607.01463».variance_keepAllTime_isEquivalent`.

## Source correspondence

- `d_CCP_03.tex`:
  - `\label{thm:fullI}`, `\label{39}` (lines 749–759) and Appendix `\label{40}`–`\label{48}`
    (lines 1928–2095): `invHarmCoeff_isBigO`, `sqInvHarmCoeff_isBigO`, `pairHarmCoeff_isBigO`,
    `fullI_asymptotic_expansion`.
  - `\label{rem:d3}` and `\label{cor:d1}` (lines 1116–1186): `fullILambda_zero`, `fullINu_zero`,
    `fullILambda_one`, `fullINu_one`, `fullILambda_one_left`, `fullINu_one_left`,
    `fullI_asymptotic_one`, `fullI_asymptotic_three`.
  - `\label{lem:res0}`, `\label{res0lemma}`, `\label{15}` (lines 318–414):
    `neg_residue_keepAllIntegrand_zero_asymptotic`.
  - `\label{lem:nonzero}`, `\label{16}`–`\label{31}` (lines 417–671):
    `sum_residue_keepAllIntegrand_nonzero_isBigO_exp`,
    `sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`.
  - `\label{result}`, `\label{32}` (lines 673–684): `integral_keepAllTime_asymptotic_four_term`.
  - `\label{thm:varI}`, `\label{varI}` (lines 1794–1815): `tendsto_variance_keepAllTime_div`,
    `variance_keepAllTime_isEquivalent`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal Nat Polynomial

namespace Papers.arxiv_2607_01463

/-! ### 1. Full Asymptotic Expansion of $\mathbb{E}[T_{N,d}]$ (`\label{thm:fullI}`) -/

/-- Truncated Cauchy product bound: for any sequences `a b : ℕ → ℝ`, `M : ℕ`, and `x : ℝ` with
`|x| ≤ 1`, the difference between
`(∑ r ∈ range (M + 1), a r * x ^ r) * (∑ s ∈ range (M + 1), b s * x ^ s)` and
`∑ k ∈ range (M + 1), (∑ r ∈ range (k + 1), a r * b (k - r)) * x ^ k` is bounded by
`(∑ p ∈ range (M + 1) ×ˢ range (M + 1), |a p.1| * |b p.2|) * |x| ^ (M + 1)`. -/
private lemma abs_mul_sum_range_sub_cauchy_le (a b : ℕ → ℝ) (M : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(∑ r ∈ Finset.range (M + 1), a r * x ^ r) * (∑ s ∈ Finset.range (M + 1), b s * x ^ s) -
        ∑ k ∈ Finset.range (M + 1), (∑ r ∈ Finset.range (k + 1), a r * b (k - r)) * x ^ k| ≤
      (∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), |a p.1| * |b p.2|) * |x| ^ (M + 1) := by
  let S : Finset (ℕ × ℕ) := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  have hprod : (∑ r ∈ Finset.range (M + 1), a r * x ^ r) *
        (∑ s ∈ Finset.range (M + 1), b s * x ^ s) =
      ∑ p ∈ S, a p.1 * b p.2 * x ^ (p.1 + p.2) := by
    dsimp [S]
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pow_add]
    ring
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 + p.2 ≤ M)]
  have hlow : (∑ p ∈ S.filter (fun p ↦ p.1 + p.2 ≤ M), a p.1 * b p.2 * x ^ (p.1 + p.2)) =
      ∑ k ∈ Finset.range (M + 1), (∑ r ∈ Finset.range (k + 1), a r * b (k - r)) * x ^ k := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, hple⟩ := Finset.mem_filter.mp hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hple, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩
    · intro p₁ _ p₂ _ h
      have h1 : p₁.1 = p₂.1 := congrArg Sigma.snd h
      have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
      ext <;> omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨(q.2, q.1 - q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
      · omega
      · ext <;> simp; omega
    · intro p _
      simp only [Nat.add_sub_cancel_left]
  rw [hlow, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ S.filter (fun p ↦ ¬p.1 + p.2 ≤ M), |a p.1 * b p.2 * x ^ (p.1 + p.2)|
      ≤ ∑ p ∈ S.filter (fun p ↦ ¬p.1 + p.2 ≤ M), |a p.1| * |b p.2| * |x| ^ (M + 1) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hgt : M + 1 ≤ p.1 + p.2 := by
          have := (Finset.mem_filter.mp hp).2
          omega
        rw [abs_mul, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg x) hx hgt) (by positivity)
    _ ≤ ∑ p ∈ S, |a p.1| * |b p.2| * |x| ^ (M + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = (∑ p ∈ S, |a p.1| * |b p.2|) * |x| ^ (M + 1) := (Finset.sum_mul _ _ _).symm

/-- Bound `|∑ k ∈ range K, a k * (N ^ k)⁻¹|` by `∑ k ∈ range K, |a k|` when `1 ≤ N`. -/
private lemma abs_sum_mul_inv_pow_le (a : ℕ → ℝ) (K : ℕ) {N : ℕ} (hN1 : 1 ≤ N) :
    |∑ k ∈ Finset.range K, a k * ((N : ℝ) ^ k)⁻¹| ≤ ∑ k ∈ Finset.range K, |a k| := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [abs_mul, abs_inv, abs_of_nonneg (a := (N : ℝ) ^ k) (pow_nonneg (Nat.cast_nonneg N) k)]
  exact mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hN_ge1))

/-- `sigmaRatio d 0 = 1` for `1 ≤ d`. -/
private lemma sigmaRatio_zero {d : ℕ} (hd : 1 ≤ d) : sigmaRatio d 0 = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sigmaRatio_def, powerSum_def]
  simp [hd0]

/-- Orthogonality $\sum_{m=0}^k \sigma_m(d) c_{k-m}(d) = \delta_{k,0}$ for `1 ≤ d`. -/
private lemma sum_sigmaRatio_mul_invHarmCoeff {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), sigmaRatio d m * invHarmCoeff d (k - m) =
      if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sigmaRatio_zero hd]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [ite_eq_right_iff.mpr (by omega), Finset.sum_range_succ', Nat.sub_zero,
      sigmaRatio_zero hd, one_mul]
    have hIcc : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [invHarmCoeff_succ, hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    simp only [Nat.add_sub_add_right]
    ring

/-- Geometric series identity `(N - k)⁻¹ = ∑_{r=0}^M k^r N^{-r-1} + k^{M+1} (N - k)⁻¹ N^{-M-1}`. -/
private lemma inv_sub_geom_sum_eq {N k : ℝ} (hN0 : N ≠ 0) (hNk0 : N - k ≠ 0) (M : ℕ) :
    (N - k)⁻¹ = (∑ r ∈ Finset.range (M + 1), k ^ r * (N ^ (r + 1))⁻¹) +
      k ^ (M + 1) * (N - k)⁻¹ * (N ^ (M + 1))⁻¹ := by
  have hg : (1 - k / N) * ∑ m ∈ Finset.range (M + 1), (k / N) ^ m = 1 - (k / N) ^ (M + 1) := by
    linarith [geom_sum_mul (k / N) (M + 1)]
  have hsum_eq : ∑ r ∈ Finset.range (M + 1), k ^ r * (N ^ (r + 1))⁻¹ =
      N⁻¹ * ∑ m ∈ Finset.range (M + 1), (k / N) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [div_pow, pow_succ, mul_inv]; ring
  rw [hsum_eq]
  have h1 : (N - k) * (N⁻¹ * ∑ m ∈ Finset.range (M + 1), (k / N) ^ m) = 1 - (k / N) ^ (M + 1) := by
    have : 1 - k / N = (N - k) * N⁻¹ := by field_simp [hN0]
    linarith [show (N - k) * (N⁻¹ * ∑ m ∈ Finset.range (M + 1), (k / N) ^ m) =
      ((N - k) * N⁻¹) * ∑ m ∈ Finset.range (M + 1), (k / N) ^ m by ring,
      show ((N - k) * N⁻¹) * ∑ m ∈ Finset.range (M + 1), (k / N) ^ m =
        (1 - k / N) * ∑ m ∈ Finset.range (M + 1), (k / N) ^ m by rw [← this]]
  have hdiv := congrArg ((N - k)⁻¹ * ·) h1
  rw [← mul_assoc, inv_mul_cancel₀ hNk0, one_mul] at hdiv
  rw [hdiv, div_pow]; field_simp [hNk0, hN0]; ring

/-- Remainder bound `|k^{M+1} (N - k)⁻¹ N^{-M-1}| ≤ 2 d^{M+1} N^{-M-2}` for `k < d` and
`2 d ≤ N`. -/
private lemma abs_inv_sub_geom_rem_le {d N k : ℕ} (hk : k < d) (hN : 2 * d ≤ N) (M : ℕ) :
    |(k : ℝ) ^ (M + 1) * ((N : ℝ) - (k : ℝ))⁻¹ * ((N : ℝ) ^ (M + 1))⁻¹| ≤
      2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < N)
    linarith
  have hinv_le : ((N : ℝ) - (k : ℝ))⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
    rw [inv_le_comm₀ hNk_pos (by positivity),
      show (2 * (N : ℝ)⁻¹)⁻¹ = (N : ℝ) / 2 by field_simp [hN0]]
    have : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ N)
    linarith
  have hNpow : ((N : ℝ) ^ (M + 2))⁻¹ = ((N : ℝ) ^ (M + 1))⁻¹ * (N : ℝ)⁻¹ := by
    rw [show M + 2 = (M + 1) + 1 by omega, pow_succ, mul_inv]
  rw [abs_of_nonneg (by positivity)]
  calc (k : ℝ) ^ (M + 1) * ((N : ℝ) - (k : ℝ))⁻¹ * ((N : ℝ) ^ (M + 1))⁻¹
      ≤ (d : ℝ) ^ (M + 1) * (2 * (N : ℝ)⁻¹) * ((N : ℝ) ^ (M + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk.le) _)
            hinv_le (by positivity) (by positivity)) (by positivity)
    _ = 2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹ := by rw [hNpow]; ring

private lemma keepAllHarmSumA_inv_le {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (keepAllHarmSumA N d)⁻¹ ≤ (N : ℝ) / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_le_comm₀ (keepAllHarmSumA_pos hd hdN) (by positivity),
    show ((N : ℝ) / (d : ℝ))⁻¹ = (d : ℝ) / (N : ℝ) by field_simp [hd0, hN0], keepAllHarmSumA_def]
  calc (d : ℝ) / (N : ℝ) = ∑ _j ∈ Finset.range d, (N : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ))⁻¹ := Finset.sum_le_sum fun j hj ↦ by
        have hjN : (j : ℝ) < (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hdN
        exact inv_anti₀ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])

/-- Expansion of $A_N = \text{keepAllHarmSumA } N\, d$ in powers of $N^{-1}$ (`\label{33a}`). -/
private lemma keepAllHarmSumA_isBigO {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (fun N : ℕ ↦
      keepAllHarmSumA N d -
        ((d : ℝ) / (N : ℝ)) * ∑ m ∈ Finset.range (M + 1), sigmaRatio d m * ((N : ℝ) ^ m)⁻¹)
      =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ (M + 2))⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Asymptotics.isBigO_iff.mpr ⟨2 * (d : ℝ) ^ (M + 2), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * d)] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hmain : ((d : ℝ) / (N : ℝ)) *
        ∑ m ∈ Finset.range (M + 1), sigmaRatio d m * ((N : ℝ) ^ m)⁻¹ =
      ∑ j ∈ Finset.range d,
        ∑ m ∈ Finset.range (M + 1), (j : ℝ) ^ m * ((N : ℝ) ^ (m + 1))⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sigmaRatio_def, powerSum_def, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, mul_inv]; field_simp [hd0, hN0]
  rw [keepAllHarmSumA_def, hmain, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range d,
      |((N : ℝ) - (j : ℝ))⁻¹ -
          ∑ m ∈ Finset.range (M + 1), (j : ℝ) ^ m * ((N : ℝ) ^ (m + 1))⁻¹| ≤
        2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹ := by
    intro j hj
    have hjd : j < d := Finset.mem_range.mp hj
    have hNj0 : (N : ℝ) - (j : ℝ) ≠ 0 := by
      have : (j : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : j < N)
      linarith
    rw [inv_sub_geom_sum_eq hN0 hNj0 M, add_sub_cancel_left]
    exact abs_inv_sub_geom_rem_le hjd hN M
  exact (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq
    (by simp [nsmul_eq_mul, show M + 2 = (M + 1) + 1 by omega, pow_succ]; ring)

/-- Power-series inversion expansion of $A_N^{-1} = (\text{keepAllHarmSumA } N\, d)^{-1}$
(`\label{40}`): for fixed $d \ge 1$ and $M \ge 0$,
$$A_N^{-1} - \frac{N}{d}\sum_{n=0}^M c_n(d) N^{-n} = O(N^{-M}).$$ -/
theorem invHarmCoeff_isBigO {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (fun N : ℕ ↦
      (keepAllHarmSumA N d)⁻¹ -
        ((N : ℝ) / (d : ℝ)) * ∑ n ∈ Finset.range (M + 1), invHarmCoeff d n * ((N : ℝ) ^ n)⁻¹)
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-(M : ℤ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let C_cauchy : ℝ :=
    ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
      |sigmaRatio d p.1| * |invHarmCoeff d p.2|
  let C_Q : ℝ := ∑ n ∈ Finset.range (M + 1), |invHarmCoeff d n|
  obtain ⟨C_A, hA_bound⟩ := Asymptotics.isBigO_iff.mp (keepAllHarmSumA_isBigO hd M)
  have hC_A_nn : 0 ≤ C_A := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hA_bound
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hN₀ (max N₀ 1) (le_max_left _ _)))
      (by rw [Real.norm_of_nonneg (by positivity)]; positivity)
  refine Asymptotics.isBigO_iff.mpr
    ⟨(1 / (d : ℝ)) * (C_cauchy + (C_A / (d : ℝ)) * C_Q), ?_⟩
  filter_upwards [eventually_ge_atTop (max d 1), hA_bound] with N hN hA_N
  have hdN : d ≤ N := (le_max_left d 1).trans hN
  have hN1 : 1 ≤ N := (le_max_right d 1).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hA_pos : 0 < keepAllHarmSumA N d := keepAllHarmSumA_pos hd hdN
  have hA_inv_le : (keepAllHarmSumA N d)⁻¹ ≤ (N : ℝ) / (d : ℝ) := keepAllHarmSumA_inv_le hd hdN
  let P : ℝ := ∑ m ∈ Finset.range (M + 1), sigmaRatio d m * ((N : ℝ) ^ m)⁻¹
  let Q : ℝ := ∑ n ∈ Finset.range (M + 1), invHarmCoeff d n * ((N : ℝ) ^ n)⁻¹
  have hinv_le_one : |(N : ℝ)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN1)
  have hPQ : |P * Q - 1| ≤ C_cauchy * ((N : ℝ) ^ (M + 1))⁻¹ := by
    have h1 : (∑ k ∈ Finset.range (M + 1),
          (∑ r ∈ Finset.range (k + 1), sigmaRatio d r * invHarmCoeff d (k - r)) *
            ((N : ℝ)⁻¹) ^ k) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [sigmaRatio_zero hd]
      · intro k _ hk0
        rw [sum_sigmaRatio_mul_invHarmCoeff hd k,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) h0
    have hP_eq : P = ∑ r ∈ Finset.range (M + 1), sigmaRatio d r * ((N : ℝ)⁻¹) ^ r := by
      simp [P, inv_pow]
    have hQ_eq : Q = ∑ s ∈ Finset.range (M + 1), invHarmCoeff d s * ((N : ℝ)⁻¹) ^ s := by
      simp [Q, inv_pow]
    rw [hP_eq, hQ_eq, ← h1]
    have hc := abs_mul_sum_range_sub_cauchy_le (sigmaRatio d) (invHarmCoeff d) M hinv_le_one
    rwa [abs_inv, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N), inv_pow] at hc
  have hQ_abs : |Q| ≤ C_Q := abs_sum_mul_inv_pow_le (invHarmCoeff d) (M + 1) hN1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hA_N
  have h1_sub : |1 - keepAllHarmSumA N d * (((N : ℝ) / (d : ℝ)) * Q)| ≤
      (C_cauchy + (C_A / (d : ℝ)) * C_Q) * ((N : ℝ) ^ (M + 1))⁻¹ := by
    have hsplit : 1 - keepAllHarmSumA N d * (((N : ℝ) / (d : ℝ)) * Q) =
        (1 - P * Q) -
          (keepAllHarmSumA N d - ((d : ℝ) / (N : ℝ)) * P) * (((N : ℝ) / (d : ℝ)) * Q) := by
      field_simp [hd0, hN0]; ring
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm 1 (P * Q), abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / (d : ℝ))]
    have h2 : |keepAllHarmSumA N d - ((d : ℝ) / (N : ℝ)) * P| * (((N : ℝ) / (d : ℝ)) * |Q|) ≤
        (C_A / (d : ℝ)) * C_Q * ((N : ℝ) ^ (M + 1))⁻¹ := by
      calc |keepAllHarmSumA N d - ((d : ℝ) / (N : ℝ)) * P| * (((N : ℝ) / (d : ℝ)) * |Q|)
          ≤ (C_A * ((N : ℝ) ^ (M + 2))⁻¹) * (((N : ℝ) / (d : ℝ)) * C_Q) :=
            mul_le_mul hA_N (mul_le_mul_of_nonneg_left hQ_abs (by positivity))
              (by positivity) (by positivity)
        _ = (C_A / (d : ℝ)) * C_Q * ((N : ℝ) ^ (M + 1))⁻¹ := by
            rw [show M + 2 = (M + 1) + 1 by omega, pow_succ, mul_inv]; field_simp [hd0, hN0]
    linarith
  have hfactor : (keepAllHarmSumA N d)⁻¹ - ((N : ℝ) / (d : ℝ)) * Q =
      (keepAllHarmSumA N d)⁻¹ * (1 - keepAllHarmSumA N d * (((N : ℝ) / (d : ℝ)) * Q)) := by
    field_simp [hA_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  change |(keepAllHarmSumA N d)⁻¹ - ((N : ℝ) / (d : ℝ)) * Q| ≤ _
  rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr hA_pos)]
  calc (keepAllHarmSumA N d)⁻¹ * |1 - keepAllHarmSumA N d * (((N : ℝ) / (d : ℝ)) * Q)|
      ≤ ((N : ℝ) / (d : ℝ)) *
          ((C_cauchy + (C_A / (d : ℝ)) * C_Q) * ((N : ℝ) ^ (M + 1))⁻¹) :=
        mul_le_mul hA_inv_le h1_sub (abs_nonneg _) (by positivity)
    _ = (1 / (d : ℝ)) * (C_cauchy + (C_A / (d : ℝ)) * C_Q) * (N : ℝ) ^ (-(M : ℤ)) := by
        rw [zpow_neg, zpow_natCast, pow_succ, mul_inv]; field_simp [hd0, hN0]

/-- Power-series squaring expansion of $A_N^{-2} = (\text{keepAllHarmSumA } N\, d)^{-2}$
(`\label{41}`): for fixed $d \ge 1$ and $M \ge 0$,
$$A_N^{-2} - \frac{N^2}{d^2}\sum_{n=0}^M e_n(d) N^{-n} = O(N^{1 - M}).$$ -/
theorem sqInvHarmCoeff_isBigO {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (fun N : ℕ ↦
      ((keepAllHarmSumA N d) ^ 2)⁻¹ -
        ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) *
          ∑ n ∈ Finset.range (M + 1), sqInvHarmCoeff d n * ((N : ℝ) ^ n)⁻¹)
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 - (M : ℤ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let C_sq : ℝ :=
    ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
      |invHarmCoeff d p.1| * |invHarmCoeff d p.2|
  let C_Q : ℝ := ∑ n ∈ Finset.range (M + 1), |invHarmCoeff d n|
  obtain ⟨C₁, h1_bound⟩ := Asymptotics.isBigO_iff.mp (invHarmCoeff_isBigO hd M)
  refine Asymptotics.isBigO_iff.mpr
    ⟨C₁ * (1 / (d : ℝ) + C_Q / (d : ℝ)) + C_sq / (d : ℝ) ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop (max d 1), h1_bound] with N hN h1_N
  have hdN : d ≤ N := (le_max_left d 1).trans hN
  have hN1 : 1 ≤ N := (le_max_right d 1).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hA_pos : 0 < keepAllHarmSumA N d := keepAllHarmSumA_pos hd hdN
  have hA_inv_le : (keepAllHarmSumA N d)⁻¹ ≤ (N : ℝ) / (d : ℝ) := keepAllHarmSumA_inv_le hd hdN
  let Q : ℝ := ∑ n ∈ Finset.range (M + 1), invHarmCoeff d n * ((N : ℝ) ^ n)⁻¹
  let E : ℝ := ∑ n ∈ Finset.range (M + 1), sqInvHarmCoeff d n * ((N : ℝ) ^ n)⁻¹
  have hQ_abs : |Q| ≤ C_Q := abs_sum_mul_inv_pow_le (invHarmCoeff d) (M + 1) hN1
  have hinv_le_one : |(N : ℝ)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN1)
  have hQE : |Q ^ 2 - E| ≤ C_sq * ((N : ℝ) ^ (M + 1))⁻¹ := by
    have hQ_eq : Q = ∑ r ∈ Finset.range (M + 1), invHarmCoeff d r * ((N : ℝ)⁻¹) ^ r := by
      simp [Q, inv_pow]
    have hE_eq : E = ∑ k ∈ Finset.range (M + 1), sqInvHarmCoeff d k * ((N : ℝ)⁻¹) ^ k := by
      simp [E, inv_pow]
    rw [sq, hQ_eq, hE_eq]
    simp only [sqInvHarmCoeff_def]
    have hc := abs_mul_sum_range_sub_cauchy_le (invHarmCoeff d) (invHarmCoeff d) M hinv_le_one
    rwa [abs_inv, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N), inv_pow] at hc
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1_N
  have hsplit : ((keepAllHarmSumA N d) ^ 2)⁻¹ - ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * E =
      ((keepAllHarmSumA N d)⁻¹ - ((N : ℝ) / (d : ℝ)) * Q) *
          ((keepAllHarmSumA N d)⁻¹ + ((N : ℝ) / (d : ℝ)) * Q) +
        ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * (Q ^ 2 - E) := by
    rw [← inv_pow]
    ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  change |((keepAllHarmSumA N d) ^ 2)⁻¹ - ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * E| ≤ _
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul,
    abs_of_nonneg (a := (N : ℝ) ^ 2 / (d : ℝ) ^ 2) (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hsum_bd : |(keepAllHarmSumA N d)⁻¹ + ((N : ℝ) / (d : ℝ)) * Q| ≤
      (1 / (d : ℝ) + C_Q / (d : ℝ)) * (N : ℝ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (inv_pos.mpr hA_pos), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / (d : ℝ))]
    calc (keepAllHarmSumA N d)⁻¹ + ((N : ℝ) / (d : ℝ)) * |Q|
        ≤ (N : ℝ) / (d : ℝ) + ((N : ℝ) / (d : ℝ)) * C_Q :=
          add_le_add hA_inv_le (mul_le_mul_of_nonneg_left hQ_abs
            (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg d)))
      _ = (1 / (d : ℝ) + C_Q / (d : ℝ)) * (N : ℝ) := by ring
  have hpow1 : (N : ℝ) ^ (-(M : ℤ)) * (N : ℝ) = (N : ℝ) ^ (1 - (M : ℤ)) := by
    rw [show (1 : ℤ) - (M : ℤ) = -(M : ℤ) + 1 by omega, zpow_add₀ hN0, zpow_one]
  have hpow2 : ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * ((N : ℝ) ^ (M + 1))⁻¹ =
      (1 / (d : ℝ) ^ 2) * (N : ℝ) ^ (1 - (M : ℤ)) := by
    rw [show (1 : ℤ) - (M : ℤ) = 2 - ((M + 1 : ℕ) : ℤ) by push_cast; omega,
      zpow_sub₀ hN0, zpow_natCast, zpow_ofNat]
    ring
  calc |(keepAllHarmSumA N d)⁻¹ - ((N : ℝ) / (d : ℝ)) * Q| *
          |(keepAllHarmSumA N d)⁻¹ + ((N : ℝ) / (d : ℝ)) * Q| +
        ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * |Q ^ 2 - E|
      ≤ (C₁ * (N : ℝ) ^ (-(M : ℤ))) * ((1 / (d : ℝ) + C_Q / (d : ℝ)) * (N : ℝ)) +
          ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * (C_sq * ((N : ℝ) ^ (M + 1))⁻¹) :=
        add_le_add (mul_le_mul h1_N hsum_bd (abs_nonneg _) ((abs_nonneg _).trans h1_N))
          (mul_le_mul_of_nonneg_left hQE (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = (C₁ * (1 / (d : ℝ) + C_Q / (d : ℝ)) + C_sq / (d : ℝ) ^ 2) *
          (N : ℝ) ^ (1 - (M : ℤ)) := by
        calc (C₁ * (N : ℝ) ^ (-(M : ℤ))) * ((1 / (d : ℝ) + C_Q / (d : ℝ)) * (N : ℝ)) +
              ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * (C_sq * ((N : ℝ) ^ (M + 1))⁻¹)
            = C₁ * (1 / (d : ℝ) + C_Q / (d : ℝ)) * ((N : ℝ) ^ (-(M : ℤ)) * (N : ℝ)) +
                C_sq * (((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * ((N : ℝ) ^ (M + 1))⁻¹) := by ring
          _ = (C₁ * (1 / (d : ℝ) + C_Q / (d : ℝ)) + C_sq / (d : ℝ) ^ 2) *
                (N : ℝ) ^ (1 - (M : ℤ)) := by rw [hpow1, hpow2]; ring

/-- Expansion of $B_N = \text{keepAllHarmSumB } N\, d$ (`\label{42}`): for fixed $d \ge 1$ and
$M \ge 0$,
$$B_N - \sum_{m=0}^M U_m(d) N^{-m-2} = O(N^{-M-3}).$$ -/
theorem pairHarmCoeff_isBigO {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (fun N : ℕ ↦
      keepAllHarmSumB N d -
        ∑ m ∈ Finset.range (M + 1), pairHarmCoeff d m * ((N : ℝ) ^ (m + 2))⁻¹)
      =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ (M + 3))⁻¹ := by
  let C_pair : ℝ := (d : ℝ) ^ 2 *
    (4 * (d : ℝ) ^ (M + 1) * (M + 1 : ℝ) * (d : ℝ) ^ M +
      4 * (d : ℝ) ^ (2 * M + 2) +
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), (d : ℝ) ^ p.1 * (d : ℝ) ^ p.2)
  refine Asymptotics.isBigO_iff.mpr ⟨C_pair, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * d)] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsum_swap : ∑ m ∈ Finset.range (M + 1), pairHarmCoeff d m * ((N : ℝ) ^ (m + 2))⁻¹ =
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d,
        ∑ m ∈ Finset.range (M + 1),
          (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) *
            ((N : ℝ) ^ (m + 2))⁻¹ := by
    simp only [pairHarmCoeff_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), keepAllHarmSumB_def, hsum_swap,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpair_bd : ∀ i ∈ Finset.range d,
      |∑ j ∈ Finset.Ico (i + 1) d, (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹ -
        ∑ j ∈ Finset.Ico (i + 1) d, ∑ m ∈ Finset.range (M + 1),
          (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) *
            ((N : ℝ) ^ (m + 2))⁻¹| ≤
        (d : ℝ) * (4 * (d : ℝ) ^ (M + 1) * (M + 1 : ℝ) * (d : ℝ) ^ M +
          4 * (d : ℝ) ^ (2 * M + 2) +
          ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), (d : ℝ) ^ p.1 * (d : ℝ) ^ p.2) *
          ((N : ℝ) ^ (M + 3))⁻¹ := by
    intro i hi
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hid : i < d := Finset.mem_range.mp hi
    have h1term : ∀ j ∈ Finset.Ico (i + 1) d,
        |(((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹ -
          ∑ m ∈ Finset.range (M + 1),
            (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) *
              ((N : ℝ) ^ (m + 2))⁻¹| ≤
          (4 * (d : ℝ) ^ (M + 1) * (M + 1 : ℝ) * (d : ℝ) ^ M +
            4 * (d : ℝ) ^ (2 * M + 2) +
            ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), (d : ℝ) ^ p.1 * (d : ℝ) ^ p.2) *
            ((N : ℝ) ^ (M + 3))⁻¹ := by
      intro j hj
      have hjd : j < d := (Finset.mem_Ico.mp hj).2
      have hgeom1 : ∀ k < d, ((N : ℝ) - (k : ℝ))⁻¹ =
          (∑ r ∈ Finset.range (M + 1), (k : ℝ) ^ r * ((N : ℝ) ^ (r + 1))⁻¹) +
            (k : ℝ) ^ (M + 1) * ((N : ℝ) - (k : ℝ))⁻¹ * ((N : ℝ) ^ (M + 1))⁻¹ := by
        intro k hk
        have hNk0 : (N : ℝ) - (k : ℝ) ≠ 0 := by
          have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < N)
          linarith
        exact inv_sub_geom_sum_eq hN0 hNk0 M
      have hrem_bd : ∀ k < d,
          |(k : ℝ) ^ (M + 1) * ((N : ℝ) - (k : ℝ))⁻¹ * ((N : ℝ) ^ (M + 1))⁻¹| ≤
            2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹ :=
        fun k hk ↦ abs_inv_sub_geom_rem_le hk hN M
      have hpoly_bd : ∀ k < d,
          |∑ r ∈ Finset.range (M + 1), (k : ℝ) ^ r * ((N : ℝ) ^ (r + 1))⁻¹| ≤
            (M + 1 : ℝ) * (d : ℝ) ^ M * (N : ℝ)⁻¹ := by
        intro k hk
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hk1 : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk.le
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        calc ∑ r ∈ Finset.range (M + 1), |(k : ℝ) ^ r * ((N : ℝ) ^ (r + 1))⁻¹|
            ≤ ∑ _r ∈ Finset.range (M + 1), (d : ℝ) ^ M * (N : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [abs_of_nonneg (by positivity)]
              have hk_pow : (k : ℝ) ^ r ≤ (d : ℝ) ^ M :=
                (pow_le_pow_left₀ (Nat.cast_nonneg k) hk1 r).trans (pow_le_pow_right₀ hd1 hrM)
              have hN_pow : ((N : ℝ) ^ (r + 1))⁻¹ ≤ (N : ℝ)⁻¹ :=
                inv_anti₀ hN_pos (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ N)) (by omega))
              exact mul_le_mul hk_pow hN_pow (by positivity) (by positivity)
          _ = (M + 1 : ℝ) * (d : ℝ) ^ M * (N : ℝ)⁻¹ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      let Pi : ℝ := ∑ r ∈ Finset.range (M + 1), (i : ℝ) ^ r * ((N : ℝ) ^ (r + 1))⁻¹
      let Pj : ℝ := ∑ s ∈ Finset.range (M + 1), (j : ℝ) ^ s * ((N : ℝ) ^ (s + 1))⁻¹
      let Ri : ℝ := (i : ℝ) ^ (M + 1) * ((N : ℝ) - (i : ℝ))⁻¹ * ((N : ℝ) ^ (M + 1))⁻¹
      let Rj : ℝ := (j : ℝ) ^ (M + 1) * ((N : ℝ) - (j : ℝ))⁻¹ * ((N : ℝ) ^ (M + 1))⁻¹
      have hinv_le_one : |(N : ℝ)⁻¹| ≤ 1 := by
        rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
      have hcauchy : |Pi * Pj - ∑ m ∈ Finset.range (M + 1),
            (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) *
              ((N : ℝ) ^ (m + 2))⁻¹| ≤
          (∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), (d : ℝ) ^ p.1 * (d : ℝ) ^ p.2) *
            ((N : ℝ) ^ (M + 3))⁻¹ := by
        have hPi_eq :
            Pi = (N : ℝ)⁻¹ * ∑ r ∈ Finset.range (M + 1), (i : ℝ) ^ r * ((N : ℝ)⁻¹) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [pow_succ, mul_inv, inv_pow]
          ring
        have hPj_eq :
            Pj = (N : ℝ)⁻¹ * ∑ s ∈ Finset.range (M + 1), (j : ℝ) ^ s * ((N : ℝ)⁻¹) ^ s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [pow_succ, mul_inv, inv_pow]
          ring
        have hS_eq : (∑ m ∈ Finset.range (M + 1),
              (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) *
                ((N : ℝ) ^ (m + 2))⁻¹) =
            ((N : ℝ)⁻¹) ^ 2 * ∑ m ∈ Finset.range (M + 1),
              (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) * ((N : ℝ)⁻¹) ^ m := by
          simp only [Finset.mul_sum, sq, inv_pow]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, pow_succ, mul_inv, mul_inv]
          ring
        rw [hPi_eq, hPj_eq, hS_eq]
        have hfac : ((N : ℝ)⁻¹ * ∑ r ∈ Finset.range (M + 1), (i : ℝ) ^ r * ((N : ℝ)⁻¹) ^ r) *
              ((N : ℝ)⁻¹ * ∑ s ∈ Finset.range (M + 1), (j : ℝ) ^ s * ((N : ℝ)⁻¹) ^ s) -
            ((N : ℝ)⁻¹) ^ 2 * ∑ m ∈ Finset.range (M + 1),
              (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) * ((N : ℝ)⁻¹) ^ m =
            ((N : ℝ)⁻¹) ^ 2 *
              ((∑ r ∈ Finset.range (M + 1), (i : ℝ) ^ r * ((N : ℝ)⁻¹) ^ r) *
                (∑ s ∈ Finset.range (M + 1), (j : ℝ) ^ s * ((N : ℝ)⁻¹) ^ s) -
              ∑ m ∈ Finset.range (M + 1),
                (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) *
                  ((N : ℝ)⁻¹) ^ m) := by
          ring
        rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hc := abs_mul_sum_range_sub_cauchy_le (fun r ↦ (i : ℝ) ^ r) (fun s ↦ (j : ℝ) ^ s) M
          hinv_le_one
        rw [abs_inv, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)] at hc
        have hsum_le : (∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
              |(i : ℝ) ^ p.1| * |(j : ℝ) ^ p.2|) ≤
            ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), (d : ℝ) ^ p.1 * (d : ℝ) ^ p.2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul
            (pow_le_pow_left₀ (Nat.cast_nonneg i) (by exact_mod_cast hid.le) _)
            (pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hjd.le) _)
            (by positivity) (by positivity)
        have hNinv_nn : 0 ≤ ((N : ℝ)⁻¹) ^ (M + 1) :=
          pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) _
        calc ((N : ℝ)⁻¹) ^ 2 *
              |(∑ r ∈ Finset.range (M + 1), (i : ℝ) ^ r * ((N : ℝ)⁻¹) ^ r) *
                (∑ s ∈ Finset.range (M + 1), (j : ℝ) ^ s * ((N : ℝ)⁻¹) ^ s) -
              ∑ m ∈ Finset.range (M + 1),
                (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) * ((N : ℝ)⁻¹) ^ m|
            ≤ ((N : ℝ)⁻¹) ^ 2 *
                ((∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
                  (d : ℝ) ^ p.1 * (d : ℝ) ^ p.2) * ((N : ℝ)⁻¹) ^ (M + 1)) :=
              mul_le_mul_of_nonneg_left
                (hc.trans (mul_le_mul_of_nonneg_right hsum_le hNinv_nn)) (sq_nonneg _)
          _ = (∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
                (d : ℝ) ^ p.1 * (d : ℝ) ^ p.2) * ((N : ℝ) ^ (M + 3))⁻¹ := by
              rw [inv_pow, inv_pow, show M + 3 = (M + 1) + 2 by omega, pow_add, mul_inv]
              ring
      have hprod_ij : (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹ - Pi * Pj =
          Ri * Pj + Pi * Rj + Ri * Rj := by
        rw [mul_inv, hgeom1 i hid, hgeom1 j hjd]
        change (Pi + Ri) * (Pj + Rj) - Pi * Pj = _
        ring
      have hsplit : (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹ -
            ∑ m ∈ Finset.range (M + 1),
              (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) *
                ((N : ℝ) ^ (m + 2))⁻¹ =
          (Ri * Pj + Pi * Rj + Ri * Rj) +
            (Pi * Pj - ∑ m ∈ Finset.range (M + 1),
              (∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)) *
                ((N : ℝ) ^ (m + 2))⁻¹) := by
        linear_combination hprod_ij
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have hrem_prod : |Ri * Pj + Pi * Rj + Ri * Rj| ≤
          (4 * (d : ℝ) ^ (M + 1) * (M + 1 : ℝ) * (d : ℝ) ^ M + 4 * (d : ℝ) ^ (2 * M + 2)) *
            ((N : ℝ) ^ (M + 3))⁻¹ := by
        have htri3 : |Ri * Pj + Pi * Rj + Ri * Rj| ≤ |Ri * Pj| + |Pi * Rj| + |Ri * Rj| :=
          (abs_add_le (Ri * Pj + Pi * Rj) (Ri * Rj)).trans
            (add_le_add_left (abs_add_le (Ri * Pj) (Pi * Rj)) _)
        refine htri3.trans ?_
        have h1 := mul_le_mul (hrem_bd i hid) (hpoly_bd j hjd) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul (hpoly_bd i hid) (hrem_bd j hjd) (abs_nonneg _) (by positivity)
        have h3 := mul_le_mul (hrem_bd i hid) (hrem_bd j hjd) (abs_nonneg _) (by positivity)
        rw [← abs_mul] at h1 h2 h3
        have hNpow1 : ((N : ℝ) ^ (M + 3))⁻¹ = ((N : ℝ) ^ (M + 2))⁻¹ * (N : ℝ)⁻¹ := by
          rw [show M + 3 = (M + 2) + 1 by omega, pow_succ, mul_inv]
        have hNpow2 : ((N : ℝ) ^ (M + 2))⁻¹ * ((N : ℝ) ^ (M + 2))⁻¹ =
            ((N : ℝ) ^ (M + 3))⁻¹ * ((N : ℝ) ^ (M + 1))⁻¹ := by
          rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add,
            show (M + 2) + (M + 2) = (M + 3) + (M + 1) by omega]
        have ha : (2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹) *
              ((M + 1 : ℝ) * (d : ℝ) ^ M * (N : ℝ)⁻¹) =
            2 * (d : ℝ) ^ (M + 1) * (M + 1 : ℝ) * (d : ℝ) ^ M * ((N : ℝ) ^ (M + 3))⁻¹ := by
          rw [hNpow1]; ring
        have hb : ((M + 1 : ℝ) * (d : ℝ) ^ M * (N : ℝ)⁻¹) *
              (2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹) =
            2 * (d : ℝ) ^ (M + 1) * (M + 1 : ℝ) * (d : ℝ) ^ M * ((N : ℝ) ^ (M + 3))⁻¹ := by
          rw [hNpow1]; ring
        have hc3 : (2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹) *
              (2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹) ≤
            4 * (d : ℝ) ^ (2 * M + 2) * ((N : ℝ) ^ (M + 3))⁻¹ := by
          have hdpow : (d : ℝ) ^ (2 * M + 2) = (d : ℝ) ^ (M + 1) * (d : ℝ) ^ (M + 1) := by
            rw [show 2 * M + 2 = (M + 1) + (M + 1) by omega, pow_add]
          have heq : (2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹) *
                (2 * (d : ℝ) ^ (M + 1) * ((N : ℝ) ^ (M + 2))⁻¹) =
              4 * (d : ℝ) ^ (2 * M + 2) * (((N : ℝ) ^ (M + 3))⁻¹ * ((N : ℝ) ^ (M + 1))⁻¹) := by
            rw [hdpow]
            linear_combination 4 * (d : ℝ) ^ (M + 1) * (d : ℝ) ^ (M + 1) * hNpow2
          rw [heq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity)
              (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N)))))
            (by positivity)
        linarith
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ h1term).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simp [Nat.card_Ico])) (by positivity))
      (by positivity)
  exact (Finset.sum_le_card_nsmul _ _ _ hpair_bd).trans_eq
    (by simp [C_pair, nsmul_eq_mul]; ring)

private lemma one_le_log_natCast {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h1 : Real.exp 1 ≤ (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  simpa using Real.log_le_log (Real.exp_pos 1) h1

/-- Full asymptotic expansion of $\frac{H_N}{A_N}$ (`\label{45}`): for fixed $d \ge 1$ and
$M \ge 0$,
$$\frac{H_N}{A_N} - \left(\frac{N}{d}\log N + \frac{\gamma}{d}N +
  \sum_{m=0}^M \left(\lambda_m(d)\log N +
    \frac{1}{d}\sum_{r=0}^{m+1} c_{m+1-r}(d) h_r\right) N^{-m}\right)
  = O\left(\frac{\log N}{N^{M+1}}\right).$$ -/
private lemma harmonic_div_keepAllHarmSumA_isBigO {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (fun N : ℕ ↦
      (harmonic N : ℝ) / keepAllHarmSumA N d -
        ((N : ℝ) / (d : ℝ) * Real.log N +
          Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ) +
          ∑ m ∈ Finset.range (M + 1),
            (fullILambda d m * Real.log N +
              (1 / (d : ℝ)) *
                ∑ r ∈ Finset.range (m + 2),
                  invHarmCoeff d (m + 1 - r) * Real.harmonicBernoulliCoeff r) *
              (N : ℝ) ^ (-(m : ℤ))))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) ^ (M + 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let h : ℕ → ℝ := Real.harmonicBernoulliCoeff
  let c : ℕ → ℝ := invHarmCoeff d
  let C_cauchy : ℝ :=
    ∑ p ∈ Finset.range (M + 2) ×ˢ Finset.range (M + 2), |c p.1| * |h p.2|
  let C_H : ℝ := ∑ r ∈ Finset.range (M + 2), |h r|
  let C_Q : ℝ := ∑ n ∈ Finset.range (M + 2), |c n|
  obtain ⟨C_harm, hH_bound⟩ :=
    Asymptotics.isBigO_iff.mp (Real.isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff (M + 1))
  obtain ⟨C_inv, hA_bound⟩ := Asymptotics.isBigO_iff.mp (invHarmCoeff_isBigO hd (M + 1))
  refine Asymptotics.isBigO_iff.mpr
    ⟨C_inv + (1 / (d : ℝ)) * (C_cauchy + C_harm * C_Q + C_inv * (d : ℝ) * (C_H + C_harm)), ?_⟩
  filter_upwards [eventually_ge_atTop (max d 3), hH_bound, hA_bound] with N hN hH_N hA_N
  have hdN : d ≤ N := (le_max_left d 3).trans hN
  have hN3 : 3 ≤ N := (le_max_right d 3).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hlog_ge := one_le_log_natCast hN3
  have hlog_pos : 0 < Real.log N := zero_lt_one.trans_le hlog_ge
  let H_trunc : ℝ := ∑ r ∈ Finset.range (M + 2), h r * ((N : ℝ) ^ r)⁻¹
  let Q_trunc : ℝ := ∑ n ∈ Finset.range (M + 2), c n * ((N : ℝ) ^ n)⁻¹
  let R_H : ℝ := (harmonic N : ℝ) - Real.log N - H_trunc
  let R_A : ℝ := (keepAllHarmSumA N d)⁻¹ - ((N : ℝ) / (d : ℝ)) * Q_trunc
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hH_N hA_N
  have hC_harm_nn : 0 ≤ C_harm :=
    nonneg_of_mul_nonneg_left ((abs_nonneg R_H).trans hH_N) (by positivity)
  have hC_inv_nn : 0 ≤ C_inv :=
    nonneg_of_mul_nonneg_left ((abs_nonneg R_A).trans hA_N) (zpow_pos hN_pos _)
  have hH_trunc_abs : |H_trunc| ≤ C_H := abs_sum_mul_inv_pow_le h (M + 2) hN1
  have hQ_trunc_abs : |Q_trunc| ≤ C_Q := abs_sum_mul_inv_pow_le c (M + 2) hN1
  have hinv_le_one : |(N : ℝ)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN1)
  have hcauchy : |Q_trunc * H_trunc -
        ∑ k ∈ Finset.range (M + 2),
          (∑ r ∈ Finset.range (k + 1), c r * h (k - r)) * ((N : ℝ) ^ k)⁻¹| ≤
      C_cauchy * ((N : ℝ) ^ (M + 2))⁻¹ := by
    have hQ_eq : Q_trunc = ∑ r ∈ Finset.range (M + 2), c r * ((N : ℝ)⁻¹) ^ r := by
      simp [Q_trunc, inv_pow]
    have hH_eq : H_trunc = ∑ s ∈ Finset.range (M + 2), h s * ((N : ℝ)⁻¹) ^ s := by
      simp [H_trunc, inv_pow]
    rw [hQ_eq, hH_eq]
    have hc := abs_mul_sum_range_sub_cauchy_le c h (M + 1) hinv_le_one
    rw [abs_inv, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)] at hc
    simpa only [inv_pow] using hc
  have hQ_split : ((N : ℝ) / (d : ℝ)) * Q_trunc =
      (N : ℝ) / (d : ℝ) + ∑ m ∈ Finset.range (M + 1), fullILambda d m * (N : ℝ) ^ (-(m : ℤ)) := by
    rw [show Q_trunc = ∑ n ∈ Finset.range (M + 2), c n * ((N : ℝ) ^ n)⁻¹ from rfl,
      Finset.sum_range_succ', mul_add]
    simp only [c, pow_zero, inv_one, invHarmCoeff_zero, mul_one, add_comm]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fullILambda_def, zpow_neg, zpow_natCast, pow_succ, mul_inv]; field_simp [hd0, hN0]
  have hQH_split : ((N : ℝ) / (d : ℝ)) *
        (∑ k ∈ Finset.range (M + 2),
          (∑ r ∈ Finset.range (k + 1), c r * h (k - r)) * ((N : ℝ) ^ k)⁻¹) =
      Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ) +
        ∑ m ∈ Finset.range (M + 1),
          ((1 / (d : ℝ)) *
            ∑ r ∈ Finset.range (m + 2),
              invHarmCoeff d (m + 1 - r) * Real.harmonicBernoulliCoeff r) *
            (N : ℝ) ^ (-(m : ℤ)) := by
    rw [Finset.sum_range_succ', mul_add, add_comm]
    congr 1
    · rw [Finset.range_one, Finset.sum_singleton]
      dsimp only [c, h]
      rw [Nat.sub_zero, invHarmCoeff_zero, Real.harmonicBernoulliCoeff_zero,
        pow_zero, inv_one]; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hrev : (∑ r ∈ Finset.range (m + 2), c r * h (m + 1 - r)) =
          ∑ r ∈ Finset.range (m + 2),
            invHarmCoeff d (m + 1 - r) * Real.harmonicBernoulliCoeff r := by
        rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        dsimp only [c, h]; rw [show m + 2 - 1 - r = m + 1 - r by omega, Nat.sub_sub_self hr_le]
      change ((N : ℝ) / (d : ℝ)) *
          ((∑ r ∈ Finset.range (m + 2), c r * h (m + 1 - r)) * ((N : ℝ) ^ (m + 1))⁻¹) = _
      rw [hrev, zpow_neg, zpow_natCast, pow_succ, mul_inv]; field_simp [hd0, hN0]
  have hdecomp : (harmonic N : ℝ) / keepAllHarmSumA N d -
        ((N : ℝ) / (d : ℝ) * Real.log N +
          Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ) +
          ∑ m ∈ Finset.range (M + 1),
            (fullILambda d m * Real.log N +
              (1 / (d : ℝ)) *
                ∑ r ∈ Finset.range (m + 2),
                  invHarmCoeff d (m + 1 - r) * Real.harmonicBernoulliCoeff r) *
              (N : ℝ) ^ (-(m : ℤ))) =
      Real.log N * R_A +
        ((N : ℝ) / (d : ℝ)) *
          (Q_trunc * H_trunc -
            ∑ k ∈ Finset.range (M + 2),
              (∑ r ∈ Finset.range (k + 1), c r * h (k - r)) * ((N : ℝ) ^ k)⁻¹) +
        ((N : ℝ) / (d : ℝ)) * Q_trunc * R_H +
        R_A * (H_trunc + R_H) := by
    have hH_eq : (harmonic N : ℝ) = Real.log N + H_trunc + R_H := by simp [R_H]
    have hA_eq : (keepAllHarmSumA N d)⁻¹ = ((N : ℝ) / (d : ℝ)) * Q_trunc + R_A := by simp [R_A]
    have hsum_add : (∑ m ∈ Finset.range (M + 1),
          (fullILambda d m * Real.log N +
            (1 / (d : ℝ)) *
              ∑ r ∈ Finset.range (m + 2),
                invHarmCoeff d (m + 1 - r) * Real.harmonicBernoulliCoeff r) *
            (N : ℝ) ^ (-(m : ℤ))) =
        (∑ m ∈ Finset.range (M + 1), fullILambda d m * (N : ℝ) ^ (-(m : ℤ))) * Real.log N +
          ∑ m ∈ Finset.range (M + 1),
            ((1 / (d : ℝ)) *
              ∑ r ∈ Finset.range (m + 2),
                invHarmCoeff d (m + 1 - r) * Real.harmonicBernoulliCoeff r) *
              (N : ℝ) ^ (-(m : ℤ)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [div_eq_mul_inv, hH_eq, hA_eq, hsum_add]
    linear_combination Real.log N * hQ_split + hQH_split
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  change |(harmonic N : ℝ) / keepAllHarmSumA N d - _| ≤ _
  rw [hdecomp]
  have h1 : |Real.log N * R_A| ≤ C_inv * (Real.log N / (N : ℝ) ^ (M + 1)) := by
    rw [abs_mul, abs_of_pos hlog_pos]
    calc Real.log N * |R_A|
        ≤ Real.log N * (C_inv * (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_left hA_N hlog_pos.le
      _ = C_inv * (Real.log N / (N : ℝ) ^ (M + 1)) := by
          rw [zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  have hinv_le_log : ((N : ℝ) ^ (M + 1))⁻¹ ≤ Real.log N / (N : ℝ) ^ (M + 1) := by
    rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) hlog_ge
  have h2 : |((N : ℝ) / (d : ℝ)) *
        (Q_trunc * H_trunc -
          ∑ k ∈ Finset.range (M + 2),
            (∑ r ∈ Finset.range (k + 1), c r * h (k - r)) * ((N : ℝ) ^ k)⁻¹)| ≤
      (1 / (d : ℝ)) * C_cauchy * (Real.log N / (N : ℝ) ^ (M + 1)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / (d : ℝ))]
    calc ((N : ℝ) / (d : ℝ)) * |Q_trunc * H_trunc - _|
        ≤ ((N : ℝ) / (d : ℝ)) * (C_cauchy * ((N : ℝ) ^ (M + 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hcauchy (by positivity)
      _ = (1 / (d : ℝ)) * C_cauchy * ((N : ℝ) ^ (M + 1))⁻¹ := by
          rw [show M + 2 = (M + 1) + 1 by omega, pow_succ, mul_inv]; field_simp [hd0, hN0]
      _ ≤ (1 / (d : ℝ)) * C_cauchy * (Real.log N / (N : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left hinv_le_log (by positivity)
  have h3 : |((N : ℝ) / (d : ℝ)) * Q_trunc * R_H| ≤
      (1 / (d : ℝ)) * (C_harm * C_Q) * (Real.log N / (N : ℝ) ^ (M + 1)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / (d : ℝ))]
    calc ((N : ℝ) / (d : ℝ)) * |Q_trunc| * |R_H|
        ≤ ((N : ℝ) / (d : ℝ)) * C_Q * (C_harm * ((N : ℝ) ^ (M + 2))⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ_trunc_abs (by positivity)) hH_N
            (abs_nonneg _) (by positivity)
      _ = (1 / (d : ℝ)) * (C_harm * C_Q) * ((N : ℝ) ^ (M + 1))⁻¹ := by
          rw [show M + 2 = (M + 1) + 1 by omega, pow_succ, mul_inv]; field_simp [hd0, hN0]
      _ ≤ (1 / (d : ℝ)) * (C_harm * C_Q) * (Real.log N / (N : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left hinv_le_log (by positivity)
  have hH_rem_bd : |H_trunc + R_H| ≤ C_H + C_harm :=
    (abs_add_le _ _).trans (add_le_add hH_trunc_abs (hH_N.trans
      (mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN1))))))
  have h4 : |R_A * (H_trunc + R_H)| ≤
      (1 / (d : ℝ)) * (C_inv * (d : ℝ) * (C_H + C_harm)) * (Real.log N / (N : ℝ) ^ (M + 1)) := by
    rw [abs_mul]
    calc |R_A| * |H_trunc + R_H|
        ≤ (C_inv * (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ))) * (C_H + C_harm) :=
          mul_le_mul hA_N hH_rem_bd (abs_nonneg _) (by positivity)
      _ = (1 / (d : ℝ)) * (C_inv * (d : ℝ) * (C_H + C_harm)) * ((N : ℝ) ^ (M + 1))⁻¹ := by
          rw [zpow_neg, zpow_natCast]; field_simp [hd0]
      _ ≤ (1 / (d : ℝ)) * (C_inv * (d : ℝ) * (C_H + C_harm)) * (Real.log N / (N : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left hinv_le_log (by positivity)
  have htri : ∀ a b c w : ℝ, |a + b + c + w| ≤ |a| + |b| + |c| + |w| := fun a b c w ↦ by
    linarith [abs_add_le (a + b + c) w, abs_add_le (a + b) c, abs_add_le a b]
  exact (htri _ _ _ _).trans (by linarith [h1, h2, h3, h4])

/-- Full asymptotic expansion of $\frac{B_N}{A_N^2}$ (`\label{47}`): for fixed $d \ge 1$ and
$M \ge 0$,
$$\frac{B_N}{A_N^2} - \sum_{m=0}^M
  \left(\frac{1}{d^2}\sum_{r=0}^m U_r(d) e_{m-r}(d)\right) N^{-m}
  = O(N^{-(M+1)}).$$ -/
theorem keepAllHarmSumB_div_sq_isBigO {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (fun N : ℕ ↦
      keepAllHarmSumB N d / (keepAllHarmSumA N d) ^ 2 -
        ∑ m ∈ Finset.range (M + 1),
          ((1 / (d : ℝ) ^ 2) *
            ∑ r ∈ Finset.range (m + 1), pairHarmCoeff d r * sqInvHarmCoeff d (m - r)) *
            (N : ℝ) ^ (-(m : ℤ)))
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : ℕ → ℝ := pairHarmCoeff d
  let e : ℕ → ℝ := sqInvHarmCoeff d
  let C_cauchy : ℝ :=
    ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), |u p.1| * |e p.2|
  let C_U : ℝ := ∑ r ∈ Finset.range (M + 1), |u r|
  let C_E : ℝ := ∑ n ∈ Finset.range (M + 1), |e n|
  obtain ⟨C_B, hB_bound⟩ := Asymptotics.isBigO_iff.mp (pairHarmCoeff_isBigO hd M)
  obtain ⟨C_sq, hE_bound⟩ := Asymptotics.isBigO_iff.mp (sqInvHarmCoeff_isBigO hd M)
  refine Asymptotics.isBigO_iff.mpr
    ⟨(1 / (d : ℝ) ^ 2) * C_cauchy + C_U * C_sq +
      (C_B * C_E) / (d : ℝ) ^ 2 + C_B * C_sq, ?_⟩
  filter_upwards [eventually_ge_atTop (max d 1), hB_bound, hE_bound] with N hN hB_N hE_N
  have hN1 : 1 ≤ N := (le_max_right d 1).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  let P_U : ℝ := ∑ r ∈ Finset.range (M + 1), u r * ((N : ℝ) ^ r)⁻¹
  let U_trunc : ℝ := ∑ r ∈ Finset.range (M + 1), u r * ((N : ℝ) ^ (r + 2))⁻¹
  let E_trunc : ℝ := ∑ n ∈ Finset.range (M + 1), e n * ((N : ℝ) ^ n)⁻¹
  let R_B : ℝ := keepAllHarmSumB N d - U_trunc
  let R_E : ℝ := ((keepAllHarmSumA N d) ^ 2)⁻¹ - ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * E_trunc
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hB_N
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg N) _)] at hE_N
  have hCB_nn : 0 ≤ C_B := nonneg_of_mul_nonneg_left ((abs_nonneg R_B).trans hB_N) (by positivity)
  have hCsq_nn : 0 ≤ C_sq :=
    nonneg_of_mul_nonneg_left ((abs_nonneg R_E).trans hE_N) (zpow_pos hN_pos _)
  have hU_eq : U_trunc = ((N : ℝ) ^ 2)⁻¹ * P_U := by
    simp only [U_trunc, P_U, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_add, mul_inv]; ring
  have hPU_abs : |P_U| ≤ C_U := abs_sum_mul_inv_pow_le u (M + 1) hN1
  have hE_abs : |E_trunc| ≤ C_E := abs_sum_mul_inv_pow_le e (M + 1) hN1
  have hinv_le_one : |(N : ℝ)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN1)
  have hcauchy : |(1 / (d : ℝ) ^ 2) * (P_U * E_trunc) -
        ∑ m ∈ Finset.range (M + 1),
          ((1 / (d : ℝ) ^ 2) * ∑ r ∈ Finset.range (m + 1), u r * e (m - r)) *
            (N : ℝ) ^ (-(m : ℤ))| ≤
      (1 / (d : ℝ) ^ 2) * C_cauchy * (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
    have hPU_pow : P_U = ∑ r ∈ Finset.range (M + 1), u r * ((N : ℝ)⁻¹) ^ r := by
      simp [P_U, inv_pow]
    have hE_pow : E_trunc = ∑ s ∈ Finset.range (M + 1), e s * ((N : ℝ)⁻¹) ^ s := by
      simp [E_trunc, inv_pow]
    have hsum_eq : (∑ m ∈ Finset.range (M + 1),
          ((1 / (d : ℝ) ^ 2) * ∑ r ∈ Finset.range (m + 1), u r * e (m - r)) *
            (N : ℝ) ^ (-(m : ℤ))) =
        (1 / (d : ℝ) ^ 2) * ∑ m ∈ Finset.range (M + 1),
          (∑ r ∈ Finset.range (m + 1), u r * e (m - r)) * ((N : ℝ)⁻¹) ^ m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [zpow_neg, zpow_natCast, inv_pow]; ring
    rw [hPU_pow, hE_pow, hsum_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (d : ℝ) ^ 2), mul_assoc]
    have hc := abs_mul_sum_range_sub_cauchy_le u e M hinv_le_one
    rw [abs_inv, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N), inv_pow,
      ← zpow_natCast, ← zpow_neg] at hc
    exact mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1 / (d : ℝ) ^ 2)
  have hdecomp : keepAllHarmSumB N d / (keepAllHarmSumA N d) ^ 2 -
        ∑ m ∈ Finset.range (M + 1),
          ((1 / (d : ℝ) ^ 2) * ∑ r ∈ Finset.range (m + 1), u r * e (m - r)) *
            (N : ℝ) ^ (-(m : ℤ)) =
      ((1 / (d : ℝ) ^ 2) * (P_U * E_trunc) -
        ∑ m ∈ Finset.range (M + 1),
          ((1 / (d : ℝ) ^ 2) * ∑ r ∈ Finset.range (m + 1), u r * e (m - r)) *
            (N : ℝ) ^ (-(m : ℤ))) +
      U_trunc * R_E + R_B * (((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * E_trunc) + R_B * R_E := by
    have hmain : U_trunc * (((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * E_trunc) =
        (1 / (d : ℝ) ^ 2) * (P_U * E_trunc) := by rw [hU_eq]; field_simp [hd0, hN0]
    have hB_eq : keepAllHarmSumB N d = U_trunc + R_B := by simp [R_B]
    have hA2_eq : ((keepAllHarmSumA N d) ^ 2)⁻¹ = ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * E_trunc + R_E := by
      simp [R_E]
    rw [div_eq_mul_inv, hB_eq, hA2_eq]; linear_combination hmain
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg N) _)]
  change |keepAllHarmSumB N d / (keepAllHarmSumA N d) ^ 2 - _| ≤ _
  rw [hdecomp]
  have h1 : |U_trunc * R_E| ≤ C_U * C_sq * (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
    rw [abs_mul, hU_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ) ^ 2)⁻¹)]
    have hpow : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (1 - (M : ℤ)) = (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
      rw [← zpow_ofNat, ← zpow_neg, ← zpow_add₀ hN0]; congr 1; push_cast; omega
    calc ((N : ℝ) ^ 2)⁻¹ * |P_U| * |R_E|
        ≤ ((N : ℝ) ^ 2)⁻¹ * C_U * (C_sq * (N : ℝ) ^ (1 - (M : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPU_abs (by positivity)) hE_N
            (abs_nonneg R_E) (by positivity)
      _ = C_U * C_sq * (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by rw [← hpow]; ring
  have h2 : |R_B * (((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * E_trunc)| ≤
      (C_B * C_E) / (d : ℝ) ^ 2 * (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2)]
    calc |R_B| * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2 * |E_trunc|)
        ≤ (C_B * ((N : ℝ) ^ (M + 3))⁻¹) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2 * C_E) :=
          mul_le_mul hB_N (mul_le_mul_of_nonneg_left hE_abs (by positivity))
            (by positivity) (by positivity)
      _ = (C_B * C_E) / (d : ℝ) ^ 2 * (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_natCast, show M + 3 = (M + 1) + 2 by omega, pow_add, mul_inv]
          field_simp [hd0, hN0]
  have h3 : |R_B * R_E| ≤ C_B * C_sq * (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
    rw [abs_mul]
    have hpow : ((N : ℝ) ^ (M + 3))⁻¹ * (N : ℝ) ^ (1 - (M : ℤ)) ≤
        (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
      have hid : ((N : ℝ) ^ (M + 3))⁻¹ * (N : ℝ) ^ (1 - (M : ℤ)) =
          (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) * ((N : ℝ) ^ (M + 1))⁻¹ := by
        rw [← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hN0,
          ← zpow_add₀ hN0]
        congr 1; push_cast; omega
      rw [hid]
      exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg N) _)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN1)))
    calc |R_B| * |R_E|
        ≤ (C_B * ((N : ℝ) ^ (M + 3))⁻¹) * (C_sq * (N : ℝ) ^ (1 - (M : ℤ))) :=
          mul_le_mul hB_N hE_N (abs_nonneg R_E) (by positivity)
      _ ≤ C_B * C_sq * (N : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
          have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hCB_nn hCsq_nn)
          linarith [show C_B * ((N : ℝ) ^ (M + 3))⁻¹ * (C_sq * (N : ℝ) ^ (1 - (M : ℤ))) =
            C_B * C_sq * (((N : ℝ) ^ (M + 3))⁻¹ * (N : ℝ) ^ (1 - (M : ℤ))) by ring]
  have htri : ∀ a b c w : ℝ, |a + b + c + w| ≤ |a| + |b| + |c| + |w| := fun a b c w ↦ by
    linarith [abs_add_le (a + b + c) w, abs_add_le (a + b) c, abs_add_le a b]
  exact (htri _ _ _ _).trans (by linarith [hcauchy, h1, h2, h3])

/-- Full all-orders asymptotic expansion of the $s = 0$ residue of $G_N(s)$: for fixed $d \ge 1$
and $M \ge 0$,
$$-\mathrm{Res}_{s=0} G_N(s) = \frac{N}{d}\log N + \frac{\gamma}{d} N +
  \sum_{m=0}^M \bigl(\lambda_m(d)\log N + \nu_m(d)\bigr) N^{-m} +
  O\left(\frac{\log N}{N^{M+1}}\right).$$ -/
theorem neg_residue_keepAllIntegrand_zero_full_asymptotic {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    (fun N : ℕ ↦
      (-TauCeti.Contour.residue (keepAllIntegrand N d) 0).re -
        ((N : ℝ) / (d : ℝ) * Real.log N +
          Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ) +
          ∑ m ∈ Finset.range (M + 1),
            (fullILambda d m * Real.log N + fullINu d m) * (N : ℝ) ^ (-(m : ℤ))))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) ^ (M + 1) := by
  have hB_log : (fun N : ℕ ↦
        keepAllHarmSumB N d / (keepAllHarmSumA N d) ^ 2 -
          ∑ m ∈ Finset.range (M + 1),
            ((1 / (d : ℝ) ^ 2) *
              ∑ r ∈ Finset.range (m + 1), pairHarmCoeff d r * sqInvHarmCoeff d (m - r)) *
              (N : ℝ) ^ (-(m : ℤ)))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) ^ (M + 1) := by
    refine (keepAllHarmSumB_div_sq_isBigO hd M).trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [eventually_ge_atTop 3] with N hN3
    have hlog_ge := one_le_log_natCast hN3
    rw [Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg N) _),
      Real.norm_of_nonneg (by positivity), one_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) hlog_ge
  refine ((harmonic_div_keepAllHarmSumA_isBigO hd M).add hB_log).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop d] with N hdN
  have hcast : (harmonic N : ℂ) / (keepAllHarmSumA N d : ℂ) +
      (keepAllHarmSumB N d : ℂ) / (keepAllHarmSumA N d : ℂ) ^ 2 =
      (((harmonic N : ℝ) / keepAllHarmSumA N d +
        keepAllHarmSumB N d / (keepAllHarmSumA N d) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [neg_residue_keepAllIntegrand_zero hd hdN, hcast, Complex.ofReal_re]
  have hsum_combine : (∑ m ∈ Finset.range (M + 1),
        (fullILambda d m * Real.log N +
          (1 / (d : ℝ)) *
            ∑ r ∈ Finset.range (m + 2),
              invHarmCoeff d (m + 1 - r) * Real.harmonicBernoulliCoeff r) *
          (N : ℝ) ^ (-(m : ℤ))) +
      ∑ m ∈ Finset.range (M + 1),
        ((1 / (d : ℝ) ^ 2) *
          ∑ r ∈ Finset.range (m + 1), pairHarmCoeff d r * sqInvHarmCoeff d (m - r)) *
          (N : ℝ) ^ (-(m : ℤ)) =
      ∑ m ∈ Finset.range (M + 1),
        (fullILambda d m * Real.log N + fullINu d m) * (N : ℝ) ^ (-(m : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [fullINu_def]; ring
  linarith [hsum_combine]

/-! ### 2. Low-Order Coefficients and Four-Term Expansion of $-\mathrm{Res}_{s=0} G_N(s)$ -/

private lemma powerSum_one (d : ℕ) : powerSum d 1 = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction d with
  | zero => simp [powerSum_def]
  | succ d ih =>
    rw [powerSum_def, Finset.sum_range_succ, ← powerSum_def, ih]; push_cast; ring

private lemma powerSum_two (d : ℕ) :
    powerSum d 2 = (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) / 6 := by
  induction d with
  | zero => simp [powerSum_def]
  | succ d ih =>
    rw [powerSum_def, Finset.sum_range_succ, ← powerSum_def, ih]; push_cast; ring

private lemma pairHarmCoeff_zero (d : ℕ) :
    pairHarmCoeff d 0 = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction d with
  | zero => simp [pairHarmCoeff_def]
  | succ d ih =>
    rw [pairHarmCoeff_def, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero]
    have hstep : ∀ i ∈ Finset.range d,
        (∑ j ∈ Finset.Ico (i + 1) (d + 1),
          ∑ l ∈ Finset.range 1, (i : ℝ) ^ l * (j : ℝ) ^ (0 - l)) =
        (∑ j ∈ Finset.Ico (i + 1) d,
          ∑ l ∈ Finset.range 1, (i : ℝ) ^ l * (j : ℝ) ^ (0 - l)) + 1 := fun i hi ↦ by
      simp [Finset.sum_Ico_succ_top (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← pairHarmCoeff_def, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; ring

private lemma pairHarmCoeff_one (d : ℕ) :
    pairHarmCoeff d 1 = (d : ℝ) * ((d : ℝ) - 1) ^ 2 / 2 := by
  induction d with
  | zero => simp [pairHarmCoeff_def]
  | succ d ih =>
    rw [pairHarmCoeff_def, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero]
    have hstep : ∀ i ∈ Finset.range d,
        (∑ j ∈ Finset.Ico (i + 1) (d + 1),
          ∑ l ∈ Finset.range 2, (i : ℝ) ^ l * (j : ℝ) ^ (1 - l)) =
        (∑ j ∈ Finset.Ico (i + 1) d,
          ∑ l ∈ Finset.range 2, (i : ℝ) ^ l * (j : ℝ) ^ (1 - l)) +
          ((d : ℝ) + (i : ℝ)) := fun i hi ↦ by
      simp [Finset.sum_Ico_succ_top (Finset.mem_range.mp hi), Finset.sum_range_succ]
    have hsum_i : (∑ i ∈ Finset.range d, ((d : ℝ) + (i : ℝ))) =
        (d : ℝ) * (d : ℝ) + powerSum d 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, powerSum_def]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (pow_one (i : ℝ)).symm
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← pairHarmCoeff_def, ih, hsum_i,
      powerSum_one]
    push_cast; ring

private lemma invHarmCoeff_one_val {d : ℕ} (hd : 1 ≤ d) :
    invHarmCoeff d 1 = -(((d : ℝ) - 1) / 2) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [invHarmCoeff_succ, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, invHarmCoeff_zero,
    sigmaRatio_def, powerSum_one]
  field_simp [hd0]

private lemma invHarmCoeff_two_val {d : ℕ} (hd : 1 ≤ d) :
    invHarmCoeff d 2 = -(((d : ℝ) ^ 2 - 1) / 12) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [invHarmCoeff_succ, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton, invHarmCoeff_one_val hd, invHarmCoeff_zero,
    sigmaRatio_def, sigmaRatio_def, powerSum_one, powerSum_two]
  field_simp [hd0]; ring

/-- Zeroth logarithmic coefficient $\lambda_0(d) = -\frac{d - 1}{2 d}$ (`1 ≤ d`). -/
theorem fullILambda_zero {d : ℕ} (hd : 1 ≤ d) :
    fullILambda d 0 = -((d : ℝ) - 1) / (2 * (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fullILambda_def, invHarmCoeff_one_val hd]; field_simp [hd0]

/-- Zeroth constant-order coefficient $\nu_0(d) = \frac{1}{2} - \frac{d - 1}{2 d}\gamma$
(`1 ≤ d`). -/
theorem fullINu_zero {d : ℕ} (hd : 1 ≤ d) :
    fullINu d 0 = 1 / 2 - ((d : ℝ) - 1) / (2 * (d : ℝ)) * Real.eulerMascheroniConstant := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fullINu_def, Finset.sum_range_succ, Finset.sum_range_one, Finset.range_one,
    Finset.sum_singleton, sqInvHarmCoeff_def, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_self, invHarmCoeff_one_val hd, invHarmCoeff_zero,
    Real.harmonicBernoulliCoeff_zero, Real.harmonicBernoulliCoeff_one, pairHarmCoeff_zero]
  field_simp [hd0]; ring

/-- First logarithmic coefficient $\lambda_1(d) = -\frac{d^2 - 1}{12 d}$ (`1 ≤ d`). -/
theorem fullILambda_one {d : ℕ} (hd : 1 ≤ d) :
    fullILambda d 1 = -((d : ℝ) ^ 2 - 1) / (12 * (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fullILambda_def, invHarmCoeff_two_val hd]; field_simp [hd0]

/-- First constant-order coefficient
$\nu_1(d) = -\frac{d^2 - 1}{12 d}\gamma - \frac{3 d - 2}{12 d}$ (`1 ≤ d`). -/
theorem fullINu_one {d : ℕ} (hd : 1 ≤ d) :
    fullINu d 1 =
      -((d : ℝ) ^ 2 - 1) / (12 * (d : ℝ)) * Real.eulerMascheroniConstant -
        (3 * (d : ℝ) - 2) / (12 * (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fullINu_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one, sqInvHarmCoeff_def,
    Finset.sum_range_succ, Finset.sum_range_one, sqInvHarmCoeff_def,
    Finset.range_one, Finset.sum_singleton, Real.harmonicBernoulliCoeff_two]
  simp only [Nat.sub_self, invHarmCoeff_two_val hd, invHarmCoeff_one_val hd, invHarmCoeff_zero,
    Real.harmonicBernoulliCoeff_zero, Real.harmonicBernoulliCoeff_one,
    pairHarmCoeff_zero, pairHarmCoeff_one]
  field_simp [hd0]; ring

/-- At $d = 1$, every logarithmic coefficient $\lambda_m(1) = 0$ (`\label{cor:d1}`). -/
theorem fullILambda_one_left (m : ℕ) : fullILambda 1 m = 0 := by
  rw [fullILambda_def, invHarmCoeff_succ]
  refine div_eq_zero_iff.mpr (Or.inl (neg_eq_zero.mpr (Finset.sum_eq_zero fun r hr ↦ ?_)))
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hsig : sigmaRatio 1 r = 0 := by
    rw [sigmaRatio_def, powerSum_def, Finset.range_one, Finset.sum_singleton]
    simp [zero_pow (by omega : r ≠ 0)]
  rw [hsig, zero_mul]

/-- At $d = 1$, $\nu_m(1) = h_{m+1}$ (`\label{cor:d1}`). -/
theorem fullINu_one_left (m : ℕ) : fullINu 1 m = Real.harmonicBernoulliCoeff (m + 1) := by
  have hinv : ∀ n : ℕ, invHarmCoeff 1 n = if n = 0 then 1 else 0 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ite_eq_right_iff.mpr (by omega)]
      have h0 := fullILambda_one_left (n - 1)
      rwa [fullILambda_def, show n - 1 + 1 = n by omega, Nat.cast_one, div_one] at h0
  have hsum1 : ∑ r ∈ Finset.range (m + 1),
      invHarmCoeff 1 (m + 1 - r) * Real.harmonicBernoulliCoeff r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      have hrm : r < m + 1 := Finset.mem_range.mp hr
      rw [hinv (m + 1 - r), ite_eq_right_iff.mpr (by omega), zero_mul]
  have hsum2 : ∑ r ∈ Finset.range (m + 1),
      pairHarmCoeff 1 r * sqInvHarmCoeff 1 (m - r) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      simp [pairHarmCoeff_def]
  rw [fullINu_def, Nat.cast_one, div_one, one_pow, div_one, one_mul, one_mul,
    Finset.sum_range_succ, hsum1, hsum2, zero_add, add_zero, Nat.sub_self,
    invHarmCoeff_zero, one_mul]

/-- Four-term asymptotic expansion of the $s = 0$ residue of $G_N(s)$ (`\label{lem:res0}`,
`\label{res0lemma}`, `\label{15}`): for fixed $d \ge 1$,
$$-\mathrm{Res}_{s=0} G_N(s) = \frac{N}{d}\log N + \frac{\gamma N}{d} -
  \frac{d - 1}{2 d}\log N + \left(\frac{1}{2} - \frac{d - 1}{2 d}\gamma\right) +
  O\!\left(\frac{\log N}{N}\right).$$ -/
theorem neg_residue_keepAllIntegrand_zero_asymptotic {d : ℕ} (hd : 1 ≤ d) :
    (fun N : ℕ ↦
      -TauCeti.Contour.residue (keepAllIntegrand N d) 0 -
        (((N : ℝ) / (d : ℝ) * Real.log N +
          Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ) -
          ((d : ℝ) - 1) / (2 * (d : ℝ)) * Real.log N +
          (1 / 2 - ((d : ℝ) - 1) / (2 * (d : ℝ)) * Real.eulerMascheroniConstant) : ℝ) : ℂ))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) := by
  obtain ⟨C, hC⟩ :=
    Asymptotics.isBigO_iff.mp (neg_residue_keepAllIntegrand_zero_full_asymptotic hd 0)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop d, hC] with N hdN hN
  have hcast : (harmonic N : ℂ) / (keepAllHarmSumA N d : ℂ) +
      (keepAllHarmSumB N d : ℂ) / (keepAllHarmSumA N d : ℂ) ^ 2 =
      (((harmonic N : ℝ) / keepAllHarmSumA N d +
        keepAllHarmSumB N d / (keepAllHarmSumA N d) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [neg_residue_keepAllIntegrand_zero hd hdN, hcast, ← Complex.ofReal_sub, Complex.norm_real]
  rw [neg_residue_keepAllIntegrand_zero hd hdN, hcast, Complex.ofReal_re, zero_add,
    Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
    pow_one, fullILambda_zero hd, fullINu_zero hd] at hN
  exact hN.trans_eq' (by congr 2; ring)

/-! ### 3. Leading-Order Asymptotics of the $s = 0$ Double-Pole Residue (`\label{thm:varI}`) -/

private lemma isLittleO_natCast_mul_log_sq :
    (fun N : ℕ ↦ (N : ℝ) * (Real.log N) ^ 2) =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun N : ℕ ↦ 16 * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 16
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN); positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      let t : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
      have ht4 : t ^ 4 = (N : ℝ) := by
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
      have hlog_le : Real.log N ≤ 4 * t := by
        rw [← ht4, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos ht_pos]
      have hsq : (Real.log N) ^ 2 ≤ 16 * Real.sqrt (N : ℝ) := by
        calc (Real.log N) ^ 2 ≤ (4 * t) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN)) hlog_le 2
          _ = 16 * t ^ 2 := by ring
          _ = 16 * Real.sqrt (N : ℝ) := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hsp : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      calc (N : ℝ) * (Real.log N) ^ 2 / (N : ℝ) ^ 2
          = (Real.log N) ^ 2 / (N : ℝ) := by field_simp [hN_pos.ne']
        _ ≤ (16 * Real.sqrt (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hsq hN_pos.le
        _ = 16 * Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [hsqN]
        _ = 16 * (Real.sqrt (N : ℝ))⁻¹ := by field_simp [hsp]
  · filter_upwards [eventually_ge_atTop 1] with N hN h0
    exact absurd h0 (by positivity : (0 : ℝ) < (N : ℝ) ^ 2).ne'

/-- Leading-order asymptotic expansion of the $s = 0$ double-pole residue entering
$\mathbb{E}[T_{N,d}^2]$ (`\label{thm:varI}`): for fixed $d \ge 1$,
$$-\mathrm{Res}_{s=0}\bigl((-1)^{N+1} K_N(s)\phi_N(s)^2\bigr) =
  \frac{1}{2}\left(\frac{N}{d}\log N + \frac{\gamma}{d}N\right)^2 +
  \frac{\pi^2}{12}\frac{N^2}{d^2} + o(N^2).$$ -/
theorem neg_residue_riceKernel_mul_keepAllPhi_sq_zero_asymptotic {d : ℕ} (hd : 1 ≤ d) :
    (fun N : ℕ ↦
      (-TauCeti.Contour.residue
          (fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ 2) 0).re -
        (((N : ℝ) / (d : ℝ) * Real.log N +
            Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ)) ^ 2 +
          Real.pi ^ 2 / 6 * ((N : ℝ) / (d : ℝ)) ^ 2) / 2)
      =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let muN : ℕ → ℝ := fun N ↦
    (N : ℝ) / (d : ℝ) * Real.log N + Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ)
  have hNlog_o : (fun N : ℕ ↦ (N : ℝ) * Real.log N) =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
    refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans_isLittleO isLittleO_natCast_mul_log_sq
    filter_upwards [eventually_ge_atTop 3] with N hN3
    have hlog_ge := one_le_log_natCast hN3
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul, sq]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by linarith) hlog_ge) (Nat.cast_nonneg N)
  have hdiff_A : (fun N : ℕ ↦ (harmonic N : ℝ) / keepAllHarmSumA N d - muN N)
      =O[atTop] fun N : ℕ ↦ Real.log N := by
    have h0 := harmonic_div_keepAllHarmSumA_isBigO hd 0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero,
      zpow_zero, mul_one, pow_one] at h0
    let c0 : ℝ := 1 / (d : ℝ) *
      ∑ r ∈ Finset.range 2, invHarmCoeff d (1 - r) * Real.harmonicBernoulliCoeff r
    have h0_log : (fun N : ℕ ↦ (harmonic N : ℝ) / keepAllHarmSumA N d -
          (muN N + (fullILambda d 0 * Real.log N + c0))) =O[atTop] fun N : ℕ ↦ Real.log N := by
      refine h0.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [eventually_ge_atTop 3] with N hN3
      have hlog_ge := one_le_log_natCast hN3
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith : 0 ≤ Real.log N),
        one_mul]
      exact div_le_self (by linarith) (by exact_mod_cast (by omega : 1 ≤ N))
    have herr : (fun N : ℕ ↦ fullILambda d 0 * Real.log N + c0)
        =O[atTop] fun N : ℕ ↦ Real.log N := by
      refine Asymptotics.isBigO_iff.mpr ⟨|fullILambda d 0| + |c0|, ?_⟩
      filter_upwards [eventually_ge_atTop 3] with N hN3
      have hlog_ge := one_le_log_natCast hN3
      have h1 : |fullILambda d 0 * Real.log N| = |fullILambda d 0| * Real.log N := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.log N)]
      have h2 : |c0| ≤ |c0| * Real.log N := le_mul_of_one_le_right (abs_nonneg c0) hlog_ge
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log N)]
      linarith [abs_add_le (fullILambda d 0 * Real.log N) c0]
    refine ((h0_log.add herr).congr' ?_ EventuallyEq.rfl)
    filter_upwards with N; dsimp [muN, c0]; ring
  have hmu_O : muN =O[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log N := by
    refine Asymptotics.isBigO_iff.mpr ⟨1 / (d : ℝ) + |Real.eulerMascheroniConstant / (d : ℝ)|, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with N hN3
    have hlog_ge := one_le_log_natCast hN3
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; dsimp only [muN]
    have h1 : |(N : ℝ) / (d : ℝ) * Real.log N| = (1 / (d : ℝ)) * ((N : ℝ) * Real.log N) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / (d : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ Real.log N)]; ring
    have h2 : |Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ)| ≤
        |Real.eulerMascheroniConstant / (d : ℝ)| * ((N : ℝ) * Real.log N) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog_ge)
        (abs_nonneg _)
    linarith [abs_add_le ((N : ℝ) / (d : ℝ) * Real.log N)
      (Real.eulerMascheroniConstant / (d : ℝ) * (N : ℝ))]
  have hlead_o : (fun N : ℕ ↦
        ((harmonic N : ℝ) / keepAllHarmSumA N d) ^ 2 / 2 - (muN N) ^ 2 / 2)
      =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
    have hlog_O : (fun N : ℕ ↦ Real.log N) =O[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log N := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity), one_mul]
      exact le_mul_of_one_le_left hlog_nn (by exact_mod_cast hN1)
    have hsum_A : (fun N : ℕ ↦ (harmonic N : ℝ) / keepAllHarmSumA N d + muN N)
        =O[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log N :=
      ((hdiff_A.trans hlog_O).add (hmu_O.const_mul_left 2)).congr'
        (EventuallyEq.of_eq (funext fun N ↦ by ring)) EventuallyEq.rfl
    have hprod := ((hdiff_A.mul hsum_A).congr' EventuallyEq.rfl
      (EventuallyEq.of_eq (funext fun N ↦ by ring))).trans_isLittleO isLittleO_natCast_mul_log_sq
    refine (hprod.const_mul_left (1 / 2)).congr' ?_ EventuallyEq.rfl; filter_upwards with N; ring
  have hbasel_o : (fun N : ℕ ↦
        (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) / (2 * (keepAllHarmSumA N d) ^ 2) -
          (Real.pi ^ 2 / 6 * ((N : ℝ) / (d : ℝ)) ^ 2) / 2)
      =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
    have hA2_o : (fun N : ℕ ↦ ((keepAllHarmSumA N d) ^ 2)⁻¹ - (N : ℝ) ^ 2 / (d : ℝ) ^ 2)
        =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
      have hsq0 := sqInvHarmCoeff_isBigO hd 0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, inv_one,
        sqInvHarmCoeff_def, Nat.sub_self, invHarmCoeff_zero, mul_one, Nat.cast_zero, sub_zero,
        zpow_one] at hsq0
      refine hsq0.trans_isLittleO ((Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans_isLittleO hNlog_o)
      filter_upwards [eventually_ge_atTop 3] with N hN3
      have hlog_ge := one_le_log_natCast hN3
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hlog_ge
    have hS2_o : (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6)
        =o[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_iff_tendsto' (by simp)]; simp only [div_one]
      have hlim := Real.tendsto_sum_Icc_one_div_sq.sub_const (Real.pi ^ 2 / 6)
      rwa [sub_self] at hlim
    have ht1 := (Real.tendsto_sum_Icc_one_div_sq.isBigO_one ℝ).mul_isLittleO hA2_o
    have ht2 := hS2_o.mul_isBigO
      ((Asymptotics.isBigO_refl (fun N : ℕ ↦ (N : ℝ) ^ 2) atTop).const_mul_left (1 / (d : ℝ) ^ 2))
    simp only [one_mul] at ht1 ht2
    refine ((ht1.add ht2).const_mul_left (1 / 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards with N; ring
  have hrem_o : (fun N : ℕ ↦
        2 * (harmonic N : ℝ) * keepAllHarmSumB N d / (keepAllHarmSumA N d) ^ 3 +
          (3 * (keepAllHarmSumB N d) ^ 2 -
            2 * keepAllHarmSumA N d * keepAllHarmSumC N d) / (keepAllHarmSumA N d) ^ 4)
      =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
    have hinv_k : ∀ {N : ℕ}, 2 * d ≤ N → ∀ k < d,
        0 ≤ ((N : ℝ) - (k : ℝ))⁻¹ ∧ ((N : ℝ) - (k : ℝ))⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
      intro N h2d k hk
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNk : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast (by omega : k < N))
      refine ⟨by positivity, ?_⟩
      rw [inv_le_comm₀ hNk (by positivity),
        show (2 * (N : ℝ)⁻¹)⁻¹ = (N : ℝ) / 2 by field_simp [hN0]]
      linarith [show (2 * (k : ℝ) ≤ (N : ℝ)) by exact_mod_cast (by omega : 2 * k ≤ N)]
    have hA_inv_O : (fun N : ℕ ↦ (keepAllHarmSumA N d)⁻¹) =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
      have hi0 := invHarmCoeff_isBigO hd 0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, inv_one,
        invHarmCoeff_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero] at hi0
      have hlin : (fun N : ℕ ↦ (N : ℝ) / (d : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) :=
        ((Asymptotics.isBigO_refl _ _).const_mul_left (1 / (d : ℝ))).congr'
          (EventuallyEq.of_eq (funext fun N ↦ by ring)) EventuallyEq.rfl
      have h1_O : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [eventually_ge_atTop 1] with N hN1
        rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
        exact_mod_cast hN1
      refine ((hi0.trans h1_O).add hlin).congr' ?_ EventuallyEq.rfl; filter_upwards with N; ring
    have hB_O : (fun N : ℕ ↦ keepAllHarmSumB N d) =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ := by
      have hp0 := pairHarmCoeff_isBigO hd 0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton] at hp0
      have hremB : (fun N : ℕ ↦ ((N : ℝ) ^ 3)⁻¹) =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [eventually_ge_atTop 1] with N hN1
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hN1) (by omega))
      refine ((hp0.trans hremB).add ((Asymptotics.isBigO_refl _ _).const_mul_left
        (pairHarmCoeff d 0))).congr' ?_ EventuallyEq.rfl
      filter_upwards with N; ring
    have hA_O : (fun N : ℕ ↦ keepAllHarmSumA N d) =O[atTop] fun N : ℕ ↦ (N : ℝ)⁻¹ := by
      refine Asymptotics.isBigO_iff.mpr ⟨2 * (d : ℝ), ?_⟩
      filter_upwards [eventually_ge_atTop (max (2 * d) 1)] with N hN
      have h2d : 2 * d ≤ N := (le_max_left _ _).trans hN
      have hA_nn : 0 ≤ keepAllHarmSumA N d :=
        Finset.sum_nonneg fun j hj ↦ (hinv_k h2d j (Finset.mem_range.mp hj)).1
      rw [Real.norm_of_nonneg hA_nn, Real.norm_of_nonneg (by positivity), keepAllHarmSumA_def]
      exact (Finset.sum_le_card_nsmul _ _ _ fun j hj ↦
        (hinv_k h2d j (Finset.mem_range.mp hj)).2).trans_eq (by simp [nsmul_eq_mul]; ring)
    have hC_O : (fun N : ℕ ↦ keepAllHarmSumC N d) =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ 3)⁻¹ := by
      refine Asymptotics.isBigO_iff.mpr ⟨8 * (d : ℝ) ^ 3, ?_⟩
      filter_upwards [eventually_ge_atTop (max (2 * d) 1)] with N hN
      have h2d : 2 * d ≤ N := (le_max_left _ _).trans hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hC_nn : 0 ≤ keepAllHarmSumC N d :=
        Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
        Finset.sum_nonneg fun k hk ↦ by
          rw [mul_inv, mul_inv]
          exact mul_nonneg (mul_nonneg (hinv_k h2d i (Finset.mem_range.mp hi)).1
            (hinv_k h2d j (Finset.mem_Ico.mp hj).2).1)
            (hinv_k h2d k (Finset.mem_Ico.mp hk).2).1
      rw [Real.norm_of_nonneg hC_nn, Real.norm_of_nonneg (by positivity), keepAllHarmSumC_def]
      refine (Finset.sum_le_card_nsmul _ _ ((d : ℝ) * ((d : ℝ) * (2 * (N : ℝ)⁻¹) ^ 3))
        fun i hi ↦ ?_).trans_eq (by simp [nsmul_eq_mul]; field_simp [hN0]; ring)
      have hcard_Ico : ∀ a : ℕ, ((Finset.Ico a d).card : ℝ) ≤ (d : ℝ) := fun a ↦
        Nat.cast_le.mpr (by simp [Nat.card_Ico])
      refine (Finset.sum_le_card_nsmul _ _ ((d : ℝ) * (2 * (N : ℝ)⁻¹) ^ 3) fun j hj ↦ ?_).trans
        (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcard_Ico _) (by positivity))
      refine (Finset.sum_le_card_nsmul _ _ ((2 * (N : ℝ)⁻¹) ^ 3) fun k hk ↦ ?_).trans
        (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcard_Ico _) (by positivity))
      rw [mul_inv, mul_inv, show (2 * (N : ℝ)⁻¹) ^ 3 =
            (2 * (N : ℝ)⁻¹) * (2 * (N : ℝ)⁻¹) * (2 * (N : ℝ)⁻¹) by ring]
      exact mul_le_mul (mul_le_mul (hinv_k h2d i (Finset.mem_range.mp hi)).2
        (hinv_k h2d j (Finset.mem_Ico.mp hj).2).2 (hinv_k h2d j (Finset.mem_Ico.mp hj).2).1
        (by positivity)) (hinv_k h2d k (Finset.mem_Ico.mp hk).2).2
        (hinv_k h2d k (Finset.mem_Ico.mp hk).2).1 (by positivity)
    have hH_O : (fun N : ℕ ↦ (harmonic N : ℝ)) =O[atTop] fun N : ℕ ↦ Real.log N := by
      refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
      filter_upwards [eventually_ge_atTop 3] with N hN3
      have hlog_ge := one_le_log_natCast hN3
      have hbd := abs_le.mp (Real.abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le
        (by omega : 1 ≤ N))
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      rw [Real.norm_of_nonneg (by unfold harmonic; positivity), Real.norm_of_nonneg (by linarith)]
      linarith [hbd.2, Real.eulerMascheroniConstant_lt_two_thirds,
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6) (by linarith : (6 : ℝ) ≤ 2 * (N : ℝ)),
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6)
          (by nlinarith : (6 : ℝ) ≤ 6 * (N : ℝ) ^ 2)]
    have ht3_o :
        (fun N : ℕ ↦ 2 * (harmonic N : ℝ) * keepAllHarmSumB N d / (keepAllHarmSumA N d) ^ 3)
        =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
      have hm := ((hH_O.const_mul_left 2).mul hB_O).mul (hA_inv_O.pow 3)
      have h_eq : (fun N : ℕ ↦ Real.log N * ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 3)
          =O[atTop] fun N : ℕ ↦ (N : ℝ) * Real.log N := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [eventually_ge_atTop 3] with N hN3
        have hlog_ge := one_le_log_natCast hN3
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
        exact le_of_eq (by field_simp [hN0])
      exact ((hm.congr' (EventuallyEq.of_eq (funext fun N ↦ by simp [div_eq_mul_inv]))
        EventuallyEq.rfl).trans h_eq).trans_isLittleO hNlog_o
    have h1_oN2 : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 := by
      refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans_isLittleO hNlog_o
      filter_upwards [eventually_ge_atTop 3] with N hN3
      have hlog_ge := one_le_log_natCast hN3
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity), one_mul]
      nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)]
    have ht4a_O : (fun N : ℕ ↦ 3 * (keepAllHarmSumB N d) ^ 2 / (keepAllHarmSumA N d) ^ 4)
        =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      refine ((((hB_O.pow 2).const_mul_left 3).mul (hA_inv_O.pow 4)).congr'
        (EventuallyEq.of_eq (funext fun N ↦ by simp [div_eq_mul_inv])) EventuallyEq.rfl).trans
        (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg zero_le_one, one_mul]
      exact le_of_eq (by field_simp [hN0])
    have ht4b_O : (fun N : ℕ ↦
          2 * keepAllHarmSumA N d * keepAllHarmSumC N d / (keepAllHarmSumA N d) ^ 4)
        =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
      refine ((((hA_O.const_mul_left 2).mul hC_O).mul (hA_inv_O.pow 4)).congr'
        (EventuallyEq.of_eq (funext fun N ↦ by simp [div_eq_mul_inv])) EventuallyEq.rfl).trans
        (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [eventually_ge_atTop 1] with N hN1
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg zero_le_one, one_mul]
      exact le_of_eq (by field_simp [hN0])
    refine (ht3_o.add ((ht4a_O.sub ht4b_O).trans_isLittleO h1_oN2)).congr' ?_ EventuallyEq.rfl
    filter_upwards with N; ring
  refine ((hlead_o.add hbasel_o).add hrem_o).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop d] with N hdN
  have hcast : ((harmonic N : ℂ) ^ 2 + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ 2) /
        (2 * (keepAllHarmSumA N d : ℂ) ^ 2) +
      2 * (harmonic N : ℂ) * (keepAllHarmSumB N d : ℂ) / (keepAllHarmSumA N d : ℂ) ^ 3 +
      (3 * (keepAllHarmSumB N d : ℂ) ^ 2 -
          2 * (keepAllHarmSumA N d : ℂ) * (keepAllHarmSumC N d : ℂ)) /
        (keepAllHarmSumA N d : ℂ) ^ 4 =
      ((((harmonic N : ℝ) ^ 2 + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) /
          (2 * (keepAllHarmSumA N d) ^ 2) +
        2 * (harmonic N : ℝ) * keepAllHarmSumB N d / (keepAllHarmSumA N d) ^ 3 +
        (3 * (keepAllHarmSumB N d) ^ 2 - 2 * keepAllHarmSumA N d * keepAllHarmSumC N d) /
          (keepAllHarmSumA N d) ^ 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [neg_residue_riceKernel_mul_keepAllPhi_sq_zero hd hdN, hcast, Complex.ofReal_re]
  dsimp only [muN]; field_simp [(keepAllHarmSumA_pos hd hdN).ne']; ring

end Papers.arxiv_2607_01463
