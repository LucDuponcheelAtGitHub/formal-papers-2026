module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa and Guillermo Núñez Ponasso,
"The Minimal Absolute Value of Sums of Fifth Roots of Unity", arXiv:2607.00825 (v2),
https://arxiv.org/abs/2607.00825. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_00825.FifthRootCoupling

import Papers.arxiv_2607_00825.Ostrowski

/-!
# Witness Sums, Phase Reduction, and Lucas-Interval Bounds for Fifth Roots of Unity

This module formalizes Section 3 of Akihiro Munemasa and Guillermo Núñez
Ponasso, *The Minimal Absolute Value of Sums of Fifth Roots of Unity* (`arXiv:2607.00825v2`),
covering the upper-bound witnesses, phase reduction to $\Sigma_5^0(n)$, rounding intervals,
Ostrowski uniqueness lemmas, and exact minimal-norm characterizations on the asymptotic Lucas
intervals $[L_m, 2 L_{m + 1})$ ($m \ge 7$) and $[2 L_m, L_{m + 3})$ ($m \ge 6$):

1. **Witness sums and norm formulas**: constructs the explicit Lucas witness sum
   `lucasWitnessSum` ($F_m + F_{m - 1} \zeta^2 + F_{m - 1} \zeta^3$) and twice-Lucas witness sum
   `twoLucasWitnessSum`
   ($F_{m + 1} \zeta + F_{m - 1} \zeta^2 + F_{m - 1} \zeta^3 + F_{m + 1} \zeta^4$),
   proving conjugation invariance, exact norms $1 / \varphi^{m - 1}$ and $1 / \varphi^m$, and
   membership in $\Sigma_5^0(L_m)$ (after multiplying by $\zeta$) and $\Sigma_5^0(2 L_m)$.
2. **Universal upper bound and reduced-sum reduction**: proves
   $\sigma_5(n) \le 1 / \varphi^{\kappa(n)}$ (`minRootSumNorm_five_le`) and reduces
   $\sigma_5(n) = 1 / \varphi^{\kappa(n)}$ to the lower bound
   $\sigma_5^0(n) \ge 1 / \varphi^{\kappa(n)}$
   (`minRootSumNorm_five_eq_of_forall_minReducedFifthNorm`).
3. **First Lucas-interval analysis $[L_m, 2 L_{m + 1})$**: establishes the rounding interval
   $[F_{m - 1}, 2 F_m)$ for $\mathrm{round}(n / \alpha)$, characterizes $b = F_{m - 1}$ under
   $\|b \alpha\| \le 2 / \varphi^{m - 2}$ and $\mathrm{round}(b \alpha) \equiv L_m \pmod{5}$ for
   $m \ge 7$, and proves $|s| \ge 1 / \varphi^{m - 1}$ with equality characterization on
   $\Sigma_5^0(n)$.
4. **Second Lucas-interval analysis $[2 L_m, L_{m + 3})$**: establishes the rounding interval
   $[2 F_{m - 1}, F_{m + 2})$ for $\mathrm{round}(n / \alpha)$, characterizes
   $b = F_m + F_{m - 3}$ under $\|b \alpha\| \le 2 / \varphi^{m - 1}$ and
   $\mathrm{round}(b \alpha) \equiv 2 L_m \pmod{5}$ for $m \ge 6$, and proves
   $|s| \ge 1 / \varphi^m$ with equality characterization on $\Sigma_5^0(n)$.

## Main declarations

- `Papers.arxiv_2607_00825.lucasWitnessSum`,
  `Papers.arxiv_2607_00825.twoLucasWitnessSum`,
  `Papers.arxiv_2607_00825.star_lucasWitnessSum`,
  `Papers.arxiv_2607_00825.star_twoLucasWitnessSum`,
  `Papers.arxiv_2607_00825.norm_lucasWitnessSum`,
  `Papers.arxiv_2607_00825.norm_twoLucasWitnessSum`,
  `Papers.arxiv_2607_00825.zeta5_mul_lucasWitnessSum_mem_reducedFifthSums`,
  `Papers.arxiv_2607_00825.twoLucasWitnessSum_mem_reducedFifthSums`.
- `Papers.arxiv_2607_00825.minRootSumNorm_five_le`,
  `Papers.arxiv_2607_00825.minRootSumNorm_five_eq_of_forall_minReducedFifthNorm`.
- `Papers.arxiv_2607_00825.fib_pred_le_round_div_goldenShift_lt_two_mul_fib`,
  `Papers.arxiv_2607_00825.eq_fib_pred_of_distInt_mul_goldenShift_le`,
  `Papers.arxiv_2607_00825.inv_goldenRatio_pow_le_norm_of_lucas_interval`,
  `Papers.arxiv_2607_00825.norm_eq_inv_goldenRatio_pow_iff_of_lucas_interval`,
  `Papers.arxiv_2607_00825.eq_zeta5_pow_mul_lucasWitnessSum_of_lucas_interval`.
- `Papers.arxiv_2607_00825.two_mul_fib_pred_le_round_div_goldenShift_lt_fib_add_two`,
  `Papers.arxiv_2607_00825.eq_fib_add_fib_sub_three_of_distInt_mul_goldenShift_le`,
  `Papers.arxiv_2607_00825.inv_goldenRatio_pow_le_norm_of_two_mul_lucas_interval`,
  `Papers.arxiv_2607_00825.norm_eq_inv_goldenRatio_pow_iff_of_two_mul_lucas_interval`.

## Source correspondence

- `2605_minsums.tex`, Section 3 (, lines 464–616):
  - : `lucasWitnessSum`, `twoLucasWitnessSum`, `norm_lucasWitnessSum`,
    `norm_twoLucasWitnessSum`, `minRootSumNorm_five_le`.
  - : `minRootSumNorm_five_eq_of_forall_minReducedFifthNorm`.
  - : `fib_pred_le_round_div_goldenShift_lt_two_mul_fib`.
  - : `eq_fib_pred_of_distInt_mul_goldenShift_le`.
  - : `inv_goldenRatio_pow_le_norm_of_lucas_interval`,
    `norm_eq_inv_goldenRatio_pow_iff_of_lucas_interval`,
    `eq_zeta5_pow_mul_lucasWitnessSum_of_lucas_interval`.
  - : `two_mul_fib_pred_le_round_div_goldenShift_lt_fib_add_two`.
  - : `eq_fib_add_fib_sub_three_of_distInt_mul_goldenShift_le`.
  - : `inv_goldenRatio_pow_le_norm_of_two_mul_lucas_interval`,
    `norm_eq_inv_goldenRatio_pow_iff_of_two_mul_lucas_interval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_00825

/-! ### Witness Sums and Exact Norm Formulas -/

/-- The Lucas-weight witness sum `F_m + F_{m - 1} ζ² + F_{m - 1} ζ³` of norm `1 / φ^{m - 1}`. -/
noncomputable def lucasWitnessSum (m : ℕ) : ℂ :=
  (Nat.fib m : ℂ) + Nat.fib (m - 1) * zeta5 ^ 2 + Nat.fib (m - 1) * zeta5 ^ 3

/-- Definitional formula for `rootsOfUnity.lucasWitnessSum`. -/
theorem lucasWitnessSum_def (m : ℕ) :
    lucasWitnessSum m =
      (Nat.fib m : ℂ) + Nat.fib (m - 1) * zeta5 ^ 2 + Nat.fib (m - 1) * zeta5 ^ 3 := rfl

/-- The twice-Lucas-weight witness sum
`F_{m + 1} ζ + F_{m - 1} ζ² + F_{m - 1} ζ³ + F_{m + 1} ζ⁴` of norm `1 / φ^m`. -/
noncomputable def twoLucasWitnessSum (m : ℕ) : ℂ :=
  (Nat.fib (m + 1) : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 2 +
    Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4

/-- Definitional formula for `rootsOfUnity.twoLucasWitnessSum`. -/
theorem twoLucasWitnessSum_def (m : ℕ) :
    twoLucasWitnessSum m =
      (Nat.fib (m + 1) : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 2 +
        Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4 := rfl

private lemma star_zeta5_pow_two : star (zeta5 ^ 2) = zeta5 ^ 3 := by
  rw [star_pow, conj_zeta5, ← pow_mul]
  calc zeta5 ^ (4 * 2) = zeta5 ^ 5 * zeta5 ^ 3 := by ring
    _ = zeta5 ^ 3 := by rw [zeta5_pow_five, one_mul]

private lemma star_zeta5_pow_three : star (zeta5 ^ 3) = zeta5 ^ 2 := by
  rw [star_pow, conj_zeta5, ← pow_mul]
  calc zeta5 ^ (4 * 3) = (zeta5 ^ 5) ^ 2 * zeta5 ^ 2 := by ring
    _ = zeta5 ^ 2 := by rw [zeta5_pow_five, one_pow, one_mul]

private lemma star_zeta5_pow_four : star (zeta5 ^ 4) = zeta5 := by
  rw [star_pow, conj_zeta5, ← pow_mul]
  calc zeta5 ^ (4 * 4) = (zeta5 ^ 5) ^ 3 * zeta5 := by ring
    _ = zeta5 := by rw [zeta5_pow_five, one_pow, one_mul]

private lemma norm_zeta5_eq_one : ‖zeta5‖ = 1 := by
  rw [zeta5_def, norm_stdPrimRoot]

/-- `lucasWitnessSum m` is fixed under complex conjugation. -/
@[simp, grind =]
theorem star_lucasWitnessSum (m : ℕ) : star (lucasWitnessSum m) = lucasWitnessSum m := by
  rw [lucasWitnessSum_def]
  simp only [star_add, star_mul', star_natCast, star_zeta5_pow_two, star_zeta5_pow_three]
  ring

/-- `twoLucasWitnessSum m` is fixed under complex conjugation. -/
@[simp, grind =]
theorem star_twoLucasWitnessSum (m : ℕ) :
    star (twoLucasWitnessSum m) = twoLucasWitnessSum m := by
  rw [twoLucasWitnessSum_def]
  simp only [star_add, star_mul', star_natCast, conj_zeta5, star_zeta5_pow_two,
    star_zeta5_pow_three, star_zeta5_pow_four]
  ring

/-- For `1 ≤ m`, `‖lucasWitnessSum m‖ = 1 / φ^{m - 1}`. -/
theorem norm_lucasWitnessSum {m : ℕ} (hm : 1 ≤ m) :
    ‖lucasWitnessSum m‖ = 1 / Real.goldenRatio ^ (m - 1) := by
  have heq : lucasWitnessSum m =
      (((Nat.fib m : ℝ) - (Nat.fib (m - 1) : ℝ) * Real.goldenRatio : ℝ) : ℂ) := by
    rw [lucasWitnessSum_def,
      show (Nat.fib m : ℂ) + Nat.fib (m - 1) * zeta5 ^ 2 + Nat.fib (m - 1) * zeta5 ^ 3 =
        (Nat.fib m : ℂ) + Nat.fib (m - 1) * (zeta5 ^ 2 + zeta5 ^ 3) by ring,
      zeta5_sq_add_pow_three]
    push_cast; ring
  have hdiff : (Nat.fib m : ℝ) - (Nat.fib (m - 1) : ℝ) * Real.goldenRatio =
      (-1 : ℝ) ^ (m - 1) / Real.goldenRatio ^ (m - 1) := by
    have hlucas : (Nat.lucas m : ℝ) = (Nat.fib m : ℝ) + 2 * (Nat.fib (m - 1) : ℝ) := by
      exact_mod_cast lucas_eq_fib_add_two_mul_fib_pred hm
    have hl := lucas_sub_fib_pred_mul_goldenShift hm
    rw [goldenShift_def, hlucas] at hl
    linarith
  rw [heq, Complex.norm_real, Real.norm_eq_abs, hdiff, abs_div, abs_neg_one_pow,
    abs_of_pos (pow_pos Real.goldenRatio_pos _)]

/-- For `1 ≤ m`, `‖twoLucasWitnessSum m‖ = 1 / φ^m`. -/
theorem norm_twoLucasWitnessSum {m : ℕ} (hm : 1 ≤ m) :
    ‖twoLucasWitnessSum m‖ = 1 / Real.goldenRatio ^ m := by
  have heq : twoLucasWitnessSum m =
      (((Nat.fib (m + 1) : ℝ) * (1 / Real.goldenRatio) -
        (Nat.fib (m - 1) : ℝ) * Real.goldenRatio : ℝ) : ℂ) := by
    rw [twoLucasWitnessSum_def,
      show (Nat.fib (m + 1) : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 2 +
        Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4 =
        Nat.fib (m + 1) * (zeta5 + zeta5 ^ 4) + Nat.fib (m - 1) * (zeta5 ^ 2 + zeta5 ^ 3) by ring,
      zeta5_add_pow_four, zeta5_sq_add_pow_three]
    push_cast; ring
  have hdiff : (Nat.fib (m + 1) : ℝ) * (1 / Real.goldenRatio) -
      (Nat.fib (m - 1) : ℝ) * Real.goldenRatio =
      (-1 : ℝ) ^ (m - 1) / Real.goldenRatio ^ m := by
    have hφ_ne := Real.goldenRatio_ne_zero
    have hsq := Real.goldenRatio_sq
    have hlucas : (Nat.lucas m : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m - 1) : ℝ) := by
      exact_mod_cast lucas_eq_fib_succ_add_pred hm
    have hl := lucas_sub_fib_pred_mul_goldenShift hm
    rw [goldenShift_def] at hl
    have h1 : (Nat.fib (m + 1) : ℝ) * (1 / Real.goldenRatio) -
        (Nat.fib (m - 1) : ℝ) * Real.goldenRatio =
        ((Nat.lucas m : ℝ) - (Nat.fib (m - 1) : ℝ) * (Real.goldenRatio + 2)) /
          Real.goldenRatio := by
      rw [hlucas, eq_div_iff hφ_ne]
      have hmul : (Nat.fib (m + 1) : ℝ) * (1 / Real.goldenRatio) * Real.goldenRatio =
          Nat.fib (m + 1) := by field_simp
      calc ((Nat.fib (m + 1) : ℝ) * (1 / Real.goldenRatio) -
              (Nat.fib (m - 1) : ℝ) * Real.goldenRatio) * Real.goldenRatio
          = (Nat.fib (m + 1) : ℝ) * (1 / Real.goldenRatio) * Real.goldenRatio -
              (Nat.fib (m - 1) : ℝ) * Real.goldenRatio ^ 2 := by ring
        _ = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m - 1) : ℝ) -
              (Nat.fib (m - 1) : ℝ) * (Real.goldenRatio + 2) := by
              rw [hmul, hsq]; ring
    rw [h1, hl, div_div, ← pow_succ, show m - 1 + 1 = m by omega]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, hdiff, abs_div, abs_neg_one_pow,
    abs_of_pos (pow_pos Real.goldenRatio_pos _)]

/-- For `1 ≤ m`, `ζ * lucasWitnessSum m` lies in `reducedFifthSums (Nat.lucas m)`. -/
theorem zeta5_mul_lucasWitnessSum_mem_reducedFifthSums {m : ℕ} (hm : 1 ≤ m) :
    zeta5 * lucasWitnessSum m ∈ reducedFifthSums (Nat.lucas m) := by
  rw [mem_reducedFifthSums_iff]
  refine ⟨Nat.fib m, 0, Nat.fib (m - 1), Nat.fib (m - 1), ?_, ?_⟩
  · have h := lucas_eq_fib_add_two_mul_fib_pred hm; omega
  · rw [lucasWitnessSum_def]; push_cast; ring

/-- For `1 ≤ m`, `twoLucasWitnessSum m` lies in `reducedFifthSums (2 * Nat.lucas m)`. -/
theorem twoLucasWitnessSum_mem_reducedFifthSums {m : ℕ} (hm : 1 ≤ m) :
    twoLucasWitnessSum m ∈ reducedFifthSums (2 * Nat.lucas m) := by
  rw [mem_reducedFifthSums_iff]
  refine ⟨Nat.fib (m + 1), Nat.fib (m - 1), Nat.fib (m - 1), Nat.fib (m + 1), ?_, ?_⟩
  · have h := lucas_eq_fib_succ_add_pred hm; omega
  · rw [twoLucasWitnessSum_def]

/-! ### Universal Upper Bound and Reduction to Reduced Sums -/

/-- For every integer `n ≥ 1` not divisible by `5`, `σ_5(n) ≤ 1 / φ^{κ(n)}`. -/
theorem minRootSumNorm_five_le {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    minRootSumNorm 5 n ≤ 1 / Real.goldenRatio ^ fifthLucasExp n := by
  rcases exists_lucas_interval_of_not_dvd_five hn h5 with
    ⟨m, hm, hmod, hlo, _, hκ⟩ | ⟨m, hm, hmod, hlo, _, hκ⟩
  · have hdvd : 5 ∣ n - Nat.lucas m := by
      rw [Nat.ModEq] at hmod; omega
    rcases hdvd with ⟨f, hf⟩
    have hf5 : 5 * f ≤ n := by omega
    have hsub : n - 5 * f = Nat.lucas m := by omega
    have hmem_red : zeta5 * lucasWitnessSum m ∈ reducedFifthSums (n - 5 * f) :=
      hsub ▸ zeta5_mul_lucasWitnessSum_mem_reducedFifthSums hm
    have hmem_cyc : zeta5 ^ 4 * (zeta5 * lucasWitnessSum m) ∈ cyclotomicWeightSums 5 n :=
      zeta5_pow_mul_mem_cyclotomicWeightSums hf5 hmem_red
    have heq_s : zeta5 ^ 4 * (zeta5 * lucasWitnessSum m) = lucasWitnessSum m := by
      calc zeta5 ^ 4 * (zeta5 * lucasWitnessSum m)
          = zeta5 ^ 5 * lucasWitnessSum m := by ring
        _ = lucasWitnessSum m := by rw [zeta5_pow_five, one_mul]
    rw [heq_s] at hmem_cyc
    have hnorm := norm_lucasWitnessSum hm
    have hpos : 0 < 1 / Real.goldenRatio ^ (m - 1) := by positivity [Real.goldenRatio_pos]
    have hs0 : lucasWitnessSum m ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
    rw [hκ, ← hnorm]
    exact minRootSumNorm_le_of_mem hmem_cyc hs0
  · have hdvd : 5 ∣ n - 2 * Nat.lucas m := by
      rw [Nat.ModEq] at hmod; omega
    rcases hdvd with ⟨f, hf⟩
    have hf5 : 5 * f ≤ n := by omega
    have hsub : n - 5 * f = 2 * Nat.lucas m := by omega
    have hmem_red : twoLucasWitnessSum m ∈ reducedFifthSums (n - 5 * f) :=
      hsub ▸ twoLucasWitnessSum_mem_reducedFifthSums hm
    have hmem_cyc : zeta5 ^ 0 * twoLucasWitnessSum m ∈ cyclotomicWeightSums 5 n :=
      zeta5_pow_mul_mem_cyclotomicWeightSums hf5 hmem_red
    rw [pow_zero, one_mul] at hmem_cyc
    have hnorm := norm_twoLucasWitnessSum hm
    have hpos : 0 < 1 / Real.goldenRatio ^ m := by positivity [Real.goldenRatio_pos]
    have hs0 : twoLucasWitnessSum m ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
    rw [hκ, ← hnorm]
    exact minRootSumNorm_le_of_mem hmem_cyc hs0

/-- If `1 / φ^{κ(n)} ≤ σ_5^0(n)` holds for every `n ≥ 1` not divisible by `5`, then
`σ_5(n) = 1 / φ^{κ(n)}` holds for every `n ≥ 1` not divisible by `5`. -/
theorem minRootSumNorm_five_eq_of_forall_minReducedFifthNorm
    (hred : ∀ {n : ℕ}, 1 ≤ n → ¬ 5 ∣ n → 1 / Real.goldenRatio ^ fifthLucasExp n ≤
      minReducedFifthNorm n)
    {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    minRootSumNorm 5 n = 1 / Real.goldenRatio ^ fifthLucasExp n := by
  refine le_antisymm (minRootSumNorm_five_le hn h5) ((le_minRootSumNorm_iff (by decide) hn).mpr ?_)
  intro s hs _
  obtain ⟨h, _, f, hf5, hrot⟩ := exists_zeta5_pow_mul_mem_reducedFifthSums hs
  have hn'5 : ¬ 5 ∣ n - 5 * f := fun hdvd ↦ h5 (by omega)
  have hn'1 : 1 ≤ n - 5 * f := by omega
  have hmod : n - 5 * f ≡ n [MOD 5] := by rw [Nat.ModEq]; omega
  have hκ_le : fifthLucasExp (n - 5 * f) ≤ fifthLucasExp n :=
    fifthLucasExp_le_of_le_of_modEq hn'1 hn'5 (Nat.sub_le n (5 * f)) hmod
  have hnorm_rot : ‖zeta5 ^ h * s‖ = ‖s‖ := by
    rw [norm_mul, norm_pow, norm_zeta5_eq_one, one_pow, one_mul]
  have hpow_le : 1 / Real.goldenRatio ^ fifthLucasExp n ≤
      1 / Real.goldenRatio ^ fifthLucasExp (n - 5 * f) :=
    one_div_le_one_div_of_le (pow_pos Real.goldenRatio_pos _)
      (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hκ_le)
  exact hpow_le.trans ((hred hn'1 hn'5).trans (hnorm_rot ▸ minReducedFifthNorm_le_of_mem hrot))

/-! ### Rounding Intervals and Ostrowski Uniqueness on `[L_m, 2 L_{m + 1})` -/

private lemma int_le_round_of_gt_sub_half {k : ℤ} {x : ℝ} (h : (k : ℝ) - 1 / 2 < x) :
    k ≤ round x := by
  by_contra hlt
  push Not at hlt
  have hle : (round x : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
  linarith [sub_half_lt_round x]

private lemma round_lt_int_of_lt_sub_half {k : ℤ} {x : ℝ} (h : x < (k : ℝ) - 1 / 2) :
    round x < k := by
  by_contra hge
  push Not at hge
  have hle : (k : ℝ) ≤ (round x : ℝ) := by exact_mod_cast hge
  linarith [round_le_add_half x]

private lemma round_mono_real {x y : ℝ} (h : x ≤ y) : round x ≤ round y := by
  rw [round_eq, round_eq]
  exact Int.floor_mono (by linarith)

private lemma lucas_div_goldenShift {m : ℕ} (hm : 1 ≤ m) :
    (Nat.lucas m : ℝ) / goldenShift =
      (Nat.fib (m - 1) : ℝ) + (-1 : ℝ) ^ (m - 1) / (Real.goldenRatio ^ (m - 1) * goldenShift) := by
  have hα : goldenShift ≠ 0 := by
    rw [goldenShift_def]; linarith [Real.goldenRatio_pos]
  have hl := lucas_sub_fib_pred_mul_goldenShift hm
  rw [div_eq_iff hα]
  calc (Nat.lucas m : ℝ)
      = (Nat.fib (m - 1) : ℝ) * goldenShift + (-1 : ℝ) ^ (m - 1) / Real.goldenRatio ^ (m - 1) := by
          linarith [hl]
    _ = ((Nat.fib (m - 1) : ℝ) +
          (-1 : ℝ) ^ (m - 1) / (Real.goldenRatio ^ (m - 1) * goldenShift)) * goldenShift := by
          field_simp

private lemma abs_neg_one_pow_div_pow_mul_goldenShift_le (k : ℕ) :
    |(-1 : ℝ) ^ k / (Real.goldenRatio ^ k * goldenShift)| ≤ 1 / goldenShift := by
  have hα_pos : 0 < goldenShift := by rw [goldenShift_def]; linarith [Real.goldenRatio_pos]
  have hpow_ge1 : (1 : ℝ) ≤ Real.goldenRatio ^ k :=
    one_le_pow₀ Real.one_lt_goldenRatio.le
  rw [abs_div, abs_neg_one_pow, abs_of_pos (mul_pos (pow_pos Real.goldenRatio_pos _) hα_pos)]
  exact one_div_le_one_div_of_le hα_pos (by nlinarith)

/-- For `1 ≤ m` and `L_m ≤ n` with `n ≤ 2 L_{m + 1} - 5`, the rounded quotient `round (n / α)`
satisfies `F_{m - 1} ≤ round (n / α) < 2 F_m`. -/
theorem fib_pred_le_round_div_goldenShift_lt_two_mul_fib {m n : ℕ} (hm : 1 ≤ m)
    (hlo : Nat.lucas m ≤ n) (hhi : (n : ℤ) ≤ 2 * (Nat.lucas (m + 1) : ℤ) - 5) :
    (Nat.fib (m - 1) : ℤ) ≤ round ((n : ℝ) / goldenShift) ∧
      round ((n : ℝ) / goldenShift) < 2 * (Nat.fib m : ℤ) := by
  have hα_gt3 : 3 < goldenShift := by rw [goldenShift_def]; linarith [Real.one_lt_goldenRatio]
  have hα_lt4 : goldenShift < 4 := by rw [goldenShift_def]; linarith [Real.goldenRatio_lt_two]
  have hα_pos : 0 < goldenShift := by linarith
  constructor
  · refine int_le_round_of_gt_sub_half ?_
    have hn_ge : (Nat.lucas m : ℝ) / goldenShift ≤ (n : ℝ) / goldenShift :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) hα_pos.le
    have herr := abs_neg_one_pow_div_pow_mul_goldenShift_le (m - 1)
    have herr_lo : -(1 / goldenShift) ≤
        (-1 : ℝ) ^ (m - 1) / (Real.goldenRatio ^ (m - 1) * goldenShift) := neg_le_of_abs_le herr
    have hinv_lt : 1 / goldenShift < 1 / 2 :=
      one_div_lt_one_div_of_lt two_pos (by linarith)
    rw [Int.cast_natCast]
    linarith [lucas_div_goldenShift hm]
  · refine round_lt_int_of_lt_sub_half ?_
    have hn_le : (n : ℝ) ≤ 2 * (Nat.lucas (m + 1) : ℝ) - 5 := by exact_mod_cast hhi
    have hn_div : (n : ℝ) / goldenShift ≤
        2 * ((Nat.lucas (m + 1) : ℝ) / goldenShift) - 5 * (1 / goldenShift) := by
      calc (n : ℝ) / goldenShift
          ≤ (2 * (Nat.lucas (m + 1) : ℝ) - 5) / goldenShift :=
              div_le_div_of_nonneg_right hn_le hα_pos.le
        _ = 2 * ((Nat.lucas (m + 1) : ℝ) / goldenShift) - 5 * (1 / goldenShift) := by ring
    have herr := abs_neg_one_pow_div_pow_mul_goldenShift_le m
    have herr_hi : (-1 : ℝ) ^ m / (Real.goldenRatio ^ m * goldenShift) ≤ 1 / goldenShift :=
      le_of_abs_le herr
    have h3_div : 1 / 2 < 3 * (1 / goldenShift) := by
      rw [show 3 * (1 / goldenShift) = 3 / goldenShift by ring,
        div_lt_div_iff₀ two_pos hα_pos]
      linarith
    have hl1 := lucas_div_goldenShift (show 1 ≤ m + 1 by omega)
    rw [Nat.add_sub_cancel] at hl1
    push_cast
    linarith

private lemma sum_Icc_six {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ∑ k ∈ Finset.Icc a (a + 5), f k =
      f a + f (a + 1) + f (a + 2) + f (a + 3) + f (a + 4) + f (a + 5) := by
  rw [show a + 5 = (a + 4) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show a + 4 = (a + 3) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show a + 3 = (a + 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show a + 2 = (a + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]

private lemma sum_Icc_five {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ∑ k ∈ Finset.Icc a (a + 4), f k =
      f a + f (a + 1) + f (a + 2) + f (a + 3) + f (a + 4) := by
  rw [show a + 4 = (a + 3) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show a + 3 = (a + 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show a + 2 = (a + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]

private lemma two_mul_fib_eq_fib_succ_add_sub_two {m : ℕ} (hm : 2 ≤ m) :
    2 * Nat.fib m = Nat.fib (m + 1) + Nat.fib (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  rw [show k + 2 + 1 = k + 3 by omega, show k + 2 - 2 = k by omega]
  omega

private lemma two_mul_fib_sub_one_eq_fib_add_sub_three {m : ℕ} (hm : 3 ≤ m) :
    2 * Nat.fib (m - 1) = Nat.fib m + Nat.fib (m - 3) := by
  have h := two_mul_fib_eq_fib_succ_add_sub_two (show 2 ≤ m - 1 by omega)
  rwa [show m - 1 + 1 = m by omega, show m - 1 - 2 = m - 3 by omega] at h

private lemma inv_pow_lt_of_distInt_le_two_div {b r R k : ℕ} (hb : 0 < b) (hk : 2 ≤ k)
    {c : ℕ → ℕ} (hc : IsFibOstrowskiRep b r R c)
    (hdist : Real.distInt ((b : ℝ) * goldenShift) ≤ 2 / Real.goldenRatio ^ k) :
    k - 2 ≤ r := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hdist_gt : 1 / Real.goldenRatio ^ (r + 1) < Real.distInt ((b : ℝ) * goldenShift) := by
    rw [goldenShift_def]
    exact inv_goldenRatio_pow_lt_distInt_of_isFibOstrowskiRep (Or.inr rfl) hb hc
  have hlt_pow : 1 / Real.goldenRatio ^ (r + 1) < 1 / Real.goldenRatio ^ (k - 2) := by
    have h2_lt_sq : (2 : ℝ) < Real.goldenRatio ^ 2 := by
      nlinarith [Real.goldenRatio_sq, hφ_gt1]
    have hpow_split : Real.goldenRatio ^ k =
        Real.goldenRatio ^ (k - 2) * Real.goldenRatio ^ 2 := by
      rw [← pow_add, show (k - 2) + 2 = k by omega]
    have h2_div : 2 / Real.goldenRatio ^ k < 1 / Real.goldenRatio ^ (k - 2) := by
      rw [hpow_split, div_lt_div_iff₀ (mul_pos (pow_pos hφ_pos _) (pow_pos hφ_pos _))
        (pow_pos hφ_pos _)]
      nlinarith [pow_pos hφ_pos (k - 2)]
    exact hdist_gt.trans (hdist.trans_lt h2_div)
  have hpow_lt : Real.goldenRatio ^ (k - 2) < Real.goldenRatio ^ (r + 1) :=
    (one_div_lt_one_div (pow_pos hφ_pos _) (pow_pos hφ_pos _)).mp hlt_pow
  by_contra hlt_r
  exact hpow_lt.not_ge (pow_le_pow_right₀ hφ_gt1.le (by omega))

private lemma lucas_window6_digits {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ}
    (hb0 : c₀ = 0 ∨ c₀ = 1) (hb1 : c₁ = 0 ∨ c₁ = 1) (hb2 : c₂ = 0 ∨ c₂ = 1)
    (hb3 : c₃ = 0 ∨ c₃ = 1) (hb4 : c₄ = 0 ∨ c₄ = 1) (hb5 : c₅ = 0 ∨ c₅ = 1)
    (ha0 : c₀ * c₁ = 0) (ha1 : c₁ * c₂ = 0) (ha2 : c₂ * c₃ = 0)
    (ha3 : c₃ * c₄ = 0) (ha4 : c₄ * c₅ = 0)
    (hlo : ¬ (c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧ (c₂ = 0 ∨ c₀ = 0)))
    (hhi : ¬ (c₅ = 1 ∧ (c₂ = 1 ∨ c₃ = 1)))
    {r₀ r₁ r₂ r₃ : ℕ}
    (hres : (r₀ = 2 ∧ r₁ = 1 ∧ r₂ = 3 ∧ r₃ = 4) ∨ (r₀ = 1 ∧ r₁ = 3 ∧ r₂ = 4 ∧ r₃ = 2) ∨
      (r₀ = 3 ∧ r₁ = 4 ∧ r₂ = 2 ∧ r₃ = 1) ∨ (r₀ = 4 ∧ r₁ = 2 ∧ r₂ = 1 ∧ r₃ = 3))
    (hmod : (c₀ * r₁ + c₁ * r₂ + c₂ * r₃ + c₃ * r₀ + c₄ * r₁ + c₅ * r₂) % 5 = r₀) :
    (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 1 ∧ c₄ = 0 ∧ c₅ = 0) ∨
      (c₀ = 1 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 1 ∧ c₅ = 0) := by
  rcases hres with ⟨hr0, hr1, hr2, hr3⟩ | ⟨hr0, hr1, hr2, hr3⟩ |
      ⟨hr0, hr1, hr2, hr3⟩ | ⟨hr0, hr1, hr2, hr3⟩ <;>
    · subst hr0 hr1 hr2 hr3
      rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
        rcases hb3 with rfl | rfl <;> rcases hb4 with rfl | rfl <;> rcases hb5 with rfl | rfl <;>
        omega

private lemma two_div_pow_sub_two_lt_inv_pow_add_inv_pow {m : ℕ} (hm : 4 ≤ m) :
    2 / Real.goldenRatio ^ (m - 2) <
      1 / Real.goldenRatio ^ m + 1 / Real.goldenRatio ^ (m - 4) := by
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have h4_gt : 2 * φ ^ 2 < 1 + φ ^ 4 := by
    have h4 : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
    nlinarith [hsq, Real.one_lt_goldenRatio]
  have hpm : φ ^ m = φ ^ (m - 4) * φ ^ 4 := by
    rw [← pow_add, show (m - 4) + 4 = m by omega]
  have hpm2 : φ ^ (m - 2) = φ ^ (m - 4) * φ ^ 2 := by
    rw [← pow_add, show (m - 4) + 2 = m - 2 by omega]
  have hpos_m4 : 0 < φ ^ (m - 4) := pow_pos hφ_pos _
  have hpos_m : 0 < φ ^ m := pow_pos hφ_pos m
  have hlhs : 2 / φ ^ (m - 2) = (2 * φ ^ 2) / φ ^ m := by
    rw [div_eq_div_iff (pow_pos hφ_pos _).ne' hpos_m.ne', hpm, hpm2]; ring
  have hrhs : 1 / φ ^ m + 1 / φ ^ (m - 4) = (1 + φ ^ 4) / φ ^ m := by
    rw [div_add_div _ _ hpos_m.ne' hpos_m4.ne', div_eq_div_iff (mul_pos hpos_m hpos_m4).ne'
      hpos_m.ne', hpm]; ring
  rw [hlhs, hrhs]
  exact div_lt_div_of_pos_right h4_gt hpos_m

private lemma lucas_mod_five_four_cases (m : ℕ) :
    (Nat.lucas m % 5 = 2 ∧ Nat.lucas (m + 1) % 5 = 1 ∧
      Nat.lucas (m + 2) % 5 = 3 ∧ Nat.lucas (m + 3) % 5 = 4) ∨
    (Nat.lucas m % 5 = 1 ∧ Nat.lucas (m + 1) % 5 = 3 ∧
      Nat.lucas (m + 2) % 5 = 4 ∧ Nat.lucas (m + 3) % 5 = 2) ∨
    (Nat.lucas m % 5 = 3 ∧ Nat.lucas (m + 1) % 5 = 4 ∧
      Nat.lucas (m + 2) % 5 = 2 ∧ Nat.lucas (m + 3) % 5 = 1) ∨
    (Nat.lucas m % 5 = 4 ∧ Nat.lucas (m + 1) % 5 = 2 ∧
      Nat.lucas (m + 2) % 5 = 1 ∧ Nat.lucas (m + 3) % 5 = 3) := by
  rw [lucas_mod_five m, lucas_mod_five (m + 1), lucas_mod_five (m + 2),
    lucas_mod_five (m + 3)]
  rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h4 | h4 | h4 | h4 <;>
    · simp only [h4, show (m + 1) % 4 = (m % 4 + 1) % 4 by omega,
        show (m + 2) % 4 = (m % 4 + 2) % 4 by omega,
        show (m + 3) % 4 = (m % 4 + 3) % 4 by omega]
      decide

private lemma distInt_fib_add_sub_four_mul_goldenShift {m b : ℕ} (hm : 5 ≤ m)
    (hb_val : b = Nat.fib m + Nat.fib (m - 4))
    (hr_val : round ((b : ℝ) * goldenShift) = (Nat.lucas (m + 1) : ℤ) + (Nat.lucas (m - 3) : ℤ)) :
    2 / Real.goldenRatio ^ (m - 2) < Real.distInt ((b : ℝ) * goldenShift) := by
  have hd1 : (Nat.fib m : ℝ) * goldenShift - (Nat.lucas (m + 1) : ℝ) =
      (-1 : ℝ) ^ (m - 1) / Real.goldenRatio ^ m := by
    simpa [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] using
      fib_mul_goldenShift_sub_lucas (m - 1)
  have hd2 : (Nat.fib (m - 4) : ℝ) * goldenShift - (Nat.lucas (m - 3) : ℝ) =
      (-1 : ℝ) ^ (m - 5) / Real.goldenRatio ^ (m - 4) := by
    simpa [show m - 5 + 1 = m - 4 by omega, show m - 5 + 2 = m - 3 by omega] using
      fib_mul_goldenShift_sub_lucas (m - 5)
  have hpow_sign : (-1 : ℝ) ^ (m - 1) = (-1 : ℝ) ^ (m - 5) := by
    rw [show m - 1 = (m - 5) + 4 by omega, pow_add]; norm_num
  have hpos_sum : 0 < 1 / Real.goldenRatio ^ m + 1 / Real.goldenRatio ^ (m - 4) := by
    positivity [Real.goldenRatio_pos]
  have hdist_val : Real.distInt ((b : ℝ) * goldenShift) =
      1 / Real.goldenRatio ^ m + 1 / Real.goldenRatio ^ (m - 4) := by
    rw [Real.distInt_def, hr_val, hb_val]
    push_cast
    rw [show ((Nat.fib m : ℝ) + (Nat.fib (m - 4) : ℝ)) * goldenShift -
        ((Nat.lucas (m + 1) : ℝ) + (Nat.lucas (m - 3) : ℝ)) =
        ((Nat.fib m : ℝ) * goldenShift - (Nat.lucas (m + 1) : ℝ)) +
          ((Nat.fib (m - 4) : ℝ) * goldenShift - (Nat.lucas (m - 3) : ℝ)) by ring,
      hd1, hd2, hpow_sign,
      show (-1 : ℝ) ^ (m - 5) / Real.goldenRatio ^ m +
        (-1 : ℝ) ^ (m - 5) / Real.goldenRatio ^ (m - 4) =
        (-1 : ℝ) ^ (m - 5) * (1 / Real.goldenRatio ^ m + 1 / Real.goldenRatio ^ (m - 4)) by ring,
      abs_mul, abs_neg_one_pow, one_mul, abs_of_pos hpos_sum]
  rw [hdist_val]
  exact two_div_pow_sub_two_lt_inv_pow_add_inv_pow (by omega)

/-- For `m ≥ 7` and `F_{m - 1} ≤ b < 2 F_m`, if `round (b * α) ≡ L_m (mod 5)` and
`‖b * α‖ ≤ 2 / φ^{m - 2}`, then `b = F_{m - 1}`. -/
theorem eq_fib_pred_of_distInt_mul_goldenShift_le {m b : ℕ} (hm : 7 ≤ m)
    (hlo : Nat.fib (m - 1) ≤ b) (hhi : b < 2 * Nat.fib m)
    (hmod : round ((b : ℝ) * goldenShift) ≡ (Nat.lucas m : ℤ) [ZMOD 5])
    (hdist : Real.distInt ((b : ℝ) * goldenShift) ≤ 2 / Real.goldenRatio ^ (m - 2)) :
    b = Nat.fib (m - 1) := by
  have hb_pos : 0 < b := (Nat.fib_pos.mpr (by omega)).trans_le hlo
  obtain ⟨p, hc, -⟩ := existsUnique_isFibOstrowskiRep hb_pos
  rcases p with ⟨r, R, c⟩
  dsimp only at hc
  have hr_ge : m - 4 ≤ r :=
    by simpa [show (m - 2) - 2 = m - 4 by omega] using
      inv_pow_lt_of_distInt_le_two_div hb_pos (by omega) hc hdist
  have hR_le : R ≤ m + 1 := by
    have h2fib : 2 * Nat.fib m < Nat.fib (m + 2) := by
      have h1 := two_mul_fib_eq_fib_succ_add_sub_two (show 2 ≤ m by omega)
      have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      have hlt_f : Nat.fib (m - 2) < Nat.fib m := (Nat.fib_lt_fib (by omega)).mpr (by omega)
      omega
    have hfibR : Nat.fib R < Nat.fib (m + 2) := hc.fib_le_right.trans_lt (hhi.trans h2fib)
    by_contra hgt_R
    exact hfibR.not_ge (Nat.fib_mono (by omega))
  have hc_round := round_mul_goldenRatio_add_two_of_isFibOstrowskiRep hc (by omega)
  rw [isFibOstrowskiRep_iff] at hc
  rcases hc with ⟨_, _, hb_sum, hc_bin, _, _, hc_out, hc_adj⟩
  have hsub : Finset.Icc r R ⊆ Finset.Icc (m - 4) ((m - 4) + 5) := by
    intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  have hb_exp : b = c (m - 4) * Nat.fib (m - 4) + c (m - 3) * Nat.fib (m - 3) +
      c (m - 2) * Nat.fib (m - 2) + c (m - 1) * Nat.fib (m - 1) +
      c m * Nat.fib m + c (m + 1) * Nat.fib (m + 1) := by
    have hsum6 : b = ∑ k ∈ Finset.Icc (m - 4) ((m - 4) + 5), c k * Nat.fib k := by
      rw [hb_sum]
      refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      rw [hc_out k (by omega), zero_mul]
    rw [hsum6, sum_Icc_six]
    simp only [show (m - 4) + 1 = m - 3 by omega, show (m - 4) + 2 = m - 2 by omega,
      show (m - 4) + 3 = m - 1 by omega, show (m - 4) + 4 = m by omega,
      show (m - 4) + 5 = m + 1 by omega]
  have hround_exp : round ((b : ℝ) * goldenShift) =
      (c (m - 4) : ℤ) * Nat.lucas (m - 3) + (c (m - 3) : ℤ) * Nat.lucas (m - 2) +
        (c (m - 2) : ℤ) * Nat.lucas (m - 1) + (c (m - 1) : ℤ) * Nat.lucas m +
        (c m : ℤ) * Nat.lucas (m + 1) + (c (m + 1) : ℤ) * Nat.lucas (m + 2) := by
    have hsum6 : round ((b : ℝ) * goldenShift) =
        ∑ k ∈ Finset.Icc (m - 4) ((m - 4) + 5), (c k : ℤ) * (Nat.lucas (k + 1) : ℤ) := by
      rw [goldenShift_def, hc_round]
      refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      rw [hc_out k (by omega), Nat.cast_zero, zero_mul]
    rw [hsum6, sum_Icc_six]
    simp only [show (m - 4) + 1 = m - 3 by omega, show (m - 4) + 2 = m - 2 by omega,
      show (m - 4) + 3 = m - 1 by omega, show (m - 4) + 4 = m by omega,
      show (m - 4) + 5 = m + 1 by omega, show m - 3 + 1 = m - 2 by omega,
      show m - 2 + 1 = m - 1 by omega, show m - 1 + 1 = m by omega,
      show (m + 1) + 1 = m + 2 by omega]
  have hmod_nat : (c (m - 4) * (Nat.lucas (m + 1) % 5) + c (m - 3) * (Nat.lucas (m + 2) % 5) +
      c (m - 2) * (Nat.lucas (m + 3) % 5) + c (m - 1) * (Nat.lucas m % 5) +
      c m * (Nat.lucas (m + 1) % 5) + c (m + 1) * (Nat.lucas (m + 2) % 5)) % 5 =
      Nat.lucas m % 5 := by
    have hm3 : Nat.lucas (m - 3) % 5 = Nat.lucas (m + 1) % 5 := by
      have h := (lucas_add_four_modEq_five (m - 3)).symm
      rwa [show m - 3 + 4 = m + 1 by omega] at h
    have hm2 : Nat.lucas (m - 2) % 5 = Nat.lucas (m + 2) % 5 := by
      have h := (lucas_add_four_modEq_five (m - 2)).symm
      rwa [show m - 2 + 4 = m + 2 by omega] at h
    have hm1 : Nat.lucas (m - 1) % 5 = Nat.lucas (m + 3) % 5 := by
      have h := (lucas_add_four_modEq_five (m - 1)).symm
      rwa [show m - 1 + 4 = m + 3 by omega] at h
    have hz : round ((b : ℝ) * goldenShift) % 5 = (Nat.lucas m : ℤ) % 5 := hmod
    have hcast : ((c (m - 4) * Nat.lucas (m - 3) + c (m - 3) * Nat.lucas (m - 2) +
        c (m - 2) * Nat.lucas (m - 1) + c (m - 1) * Nat.lucas m +
        c m * Nat.lucas (m + 1) + c (m + 1) * Nat.lucas (m + 2) : ℕ) : ℤ) % 5 =
        ((Nat.lucas m : ℕ) : ℤ) % 5 := by
      push_cast; exact hround_exp ▸ hz
    have hnat : (c (m - 4) * Nat.lucas (m - 3) + c (m - 3) * Nat.lucas (m - 2) +
        c (m - 2) * Nat.lucas (m - 1) + c (m - 1) * Nat.lucas m +
        c m * Nat.lucas (m + 1) + c (m + 1) * Nat.lucas (m + 2)) % 5 = Nat.lucas m % 5 := by
      exact_mod_cast hcast
    have hmeq : c (m - 4) * Nat.lucas (m - 3) + c (m - 3) * Nat.lucas (m - 2) +
        c (m - 2) * Nat.lucas (m - 1) + c (m - 1) * Nat.lucas m +
        c m * Nat.lucas (m + 1) + c (m + 1) * Nat.lucas (m + 2) ≡
        c (m - 4) * (Nat.lucas (m - 3) % 5) + c (m - 3) * (Nat.lucas (m - 2) % 5) +
        c (m - 2) * (Nat.lucas (m - 1) % 5) + c (m - 1) * (Nat.lucas m % 5) +
        c m * (Nat.lucas (m + 1) % 5) + c (m + 1) * (Nat.lucas (m + 2) % 5) [MOD 5] := by
      refine (((((Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm).add
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm)).add
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm)).add
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm)).add
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm)).add
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm)
    rw [hm3, hm2, hm1] at hmeq
    exact hmeq.symm.trans hnat
  have hf_rec1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) := by
    simpa [show m - 3 + 2 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega] using
      (Nat.fib_add_two (n := m - 3))
  have hf_rec2 : Nat.fib (m - 2) = Nat.fib (m - 4) + Nat.fib (m - 3) := by
    simpa [show m - 4 + 2 = m - 2 by omega, show m - 4 + 1 = m - 3 by omega] using
      (Nat.fib_add_two (n := m - 4))
  have hf_pos4 : 0 < Nat.fib (m - 4) := Nat.fib_pos.mpr (by omega)
  have hf_lt : Nat.fib (m - 4) < Nat.fib (m - 3) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
  have h2fm := two_mul_fib_eq_fib_succ_add_sub_two (show 2 ≤ m by omega)
  rcases lucas_window6_digits (hc_bin (m - 4)) (hc_bin (m - 3)) (hc_bin (m - 2))
    (hc_bin (m - 1)) (hc_bin m) (hc_bin (m + 1))
    (by simpa [show m - 4 + 1 = m - 3 by omega] using hc_adj (m - 4) (by omega))
    (by simpa [show m - 3 + 1 = m - 2 by omega] using hc_adj (m - 3) (by omega))
    (by simpa [show m - 2 + 1 = m - 1 by omega] using hc_adj (m - 2) (by omega))
    (by simpa [show m - 1 + 1 = m by omega] using hc_adj (m - 1) (by omega))
    (hc_adj m (by omega))
    (by rintro ⟨h3, h4, h5, h2 | h0⟩
        · rcases hc_bin (m - 4) with h0 | h0 <;> rcases hc_bin (m - 3) with h1 | h1 <;>
            · have ha := hc_adj (m - 4) (by omega)
              rw [show m - 4 + 1 = m - 3 by omega, h0, h1] at ha
              rw [h0, h1, h2, h3, h4, h5] at hb_exp; omega
        · rcases hc_bin (m - 3) with h1 | h1 <;> rcases hc_bin (m - 2) with h2 | h2 <;>
            · have ha := hc_adj (m - 3) (by omega)
              rw [show m - 3 + 1 = m - 2 by omega, h1, h2] at ha
              rw [h0, h1, h2, h3, h4, h5] at hb_exp; omega)
    (by rintro ⟨h5, h2 | h3⟩
        · have : Nat.fib (m + 1) + Nat.fib (m - 2) ≤ b := by rw [hb_exp, h5, h2]; omega
          omega
        · have : Nat.fib (m + 1) + Nat.fib (m - 1) ≤ b := by rw [hb_exp, h5, h3]; omega
          omega)
    (lucas_mod_five_four_cases m) hmod_nat with
    ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩
  · rw [hb_exp, h0, h1, h2, h3, h4, h5]; ring
  · exact False.elim ((distInt_fib_add_sub_four_mul_goldenShift (by omega)
      (by rw [hb_exp, h0, h1, h2, h3, h4, h5]; ring)
      (by rw [hround_exp, h0, h1, h2, h3, h4, h5]; ring)).not_ge hdist)

/-! ### Minimal Norms and Witnesses on `[L_m, 2 L_{m + 1})` -/

private lemma round_fib_mul_goldenShift {k : ℕ} (hk : 2 ≤ k) :
    round ((Nat.fib k : ℝ) * goldenShift) = (Nat.lucas (k + 1) : ℤ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have hd := fib_mul_goldenShift_sub_lucas j
  have hlt : |(Nat.fib (j + 1) : ℝ) * goldenShift - (Nat.lucas (j + 2) : ℝ)| < 1 / 2 := by
    rw [hd, abs_div, abs_neg_one_pow, abs_of_pos (pow_pos Real.goldenRatio_pos _)]
    have hpow : (2 : ℝ) < Real.goldenRatio ^ (j + 1) := by
      have hsq : (2 : ℝ) < Real.goldenRatio ^ 2 := by
        nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
      exact hsq.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega))
    exact one_div_lt_one_div_of_lt two_pos hpow
  rw [round_eq_iff, Set.mem_Ico]
  have habs := abs_lt.mp hlt
  exact ⟨by push_cast; linarith [habs.1], by push_cast; linarith [habs.2]⟩

private lemma round_fib_mul_goldenRatio {k : ℕ} (hk : 2 ≤ k) :
    round ((Nat.fib k : ℝ) * Real.goldenRatio) = (Nat.fib (k + 1) : ℤ) := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib k
  have hconj : |Real.goldenConj| = 1 / Real.goldenRatio := by
    rw [show Real.goldenConj = -Real.goldenRatio⁻¹ by linarith [Real.inv_goldenRatio],
      abs_neg, abs_of_pos (inv_pos.mpr Real.goldenRatio_pos), one_div]
  have hlt : |(Nat.fib k : ℝ) * Real.goldenRatio - (Nat.fib (k + 1) : ℝ)| < 1 / 2 := by
    have habs_eq : |(Nat.fib k : ℝ) * Real.goldenRatio - (Nat.fib (k + 1) : ℝ)| =
        1 / Real.goldenRatio ^ k := by
      rw [show (Nat.fib k : ℝ) * Real.goldenRatio - (Nat.fib (k + 1) : ℝ) =
        -(Real.goldenConj ^ k) by linarith [h], abs_neg, abs_pow, hconj, one_div_pow]
    rw [habs_eq]
    have hsq : (2 : ℝ) < Real.goldenRatio ^ 2 := by
      nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
    exact one_div_lt_one_div_of_lt two_pos
      (hsq.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hk))
  rw [round_eq_iff, Set.mem_Ico]
  have habs := abs_lt.mp hlt
  exact ⟨by push_cast; linarith [habs.1], by push_cast; linarith [habs.2]⟩

private lemma round_fib_succ_div_goldenRatio {k : ℕ} (hk : 1 ≤ k) :
    round ((Nat.fib (k + 1) : ℝ) / Real.goldenRatio) = (Nat.fib k : ℤ) := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib k
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hconj : |Real.goldenConj| = 1 / Real.goldenRatio := by
    rw [show Real.goldenConj = -Real.goldenRatio⁻¹ by linarith [Real.inv_goldenRatio],
      abs_neg, abs_of_pos (inv_pos.mpr hφ_pos), one_div]
  have hlt : |(Nat.fib (k + 1) : ℝ) / Real.goldenRatio - (Nat.fib k : ℝ)| < 1 / 2 := by
    have hdiv : (Nat.fib (k + 1) : ℝ) / Real.goldenRatio - (Nat.fib k : ℝ) =
        Real.goldenConj ^ k / Real.goldenRatio := by
      rw [sub_eq_iff_eq_add, div_eq_iff hφ_pos.ne']
      calc (Nat.fib (k + 1) : ℝ)
          = Real.goldenConj ^ k + Real.goldenRatio * (Nat.fib k : ℝ) := by linarith [h]
        _ = (Real.goldenConj ^ k / Real.goldenRatio + (Nat.fib k : ℝ)) * Real.goldenRatio := by
            field_simp
    rw [hdiv, abs_div, abs_pow, hconj, one_div_pow, abs_of_pos hφ_pos, div_div, ← pow_succ]
    have hsq : (2 : ℝ) < Real.goldenRatio ^ 2 := by
      nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
    exact one_div_lt_one_div_of_lt two_pos
      (hsq.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)))
  rw [round_eq_iff, Set.mem_Ico]
  have habs := abs_lt.mp hlt
  exact ⟨by push_cast; linarith [habs.1], by push_cast; linarith [habs.2]⟩

private lemma solve_lucas_coupled_coeffs {m A₁ A₂ A₃ A₄ : ℕ} (hm : 4 ≤ m)
    (hA23 : A₂ + A₃ = Nat.fib (m - 1)) (hA14 : A₁ + A₄ = Nat.fib (m + 1))
    (hXpos : 0 < (A₁ : ℤ) - A₄)
    (hYround : ((A₃ : ℤ) - A₂) = round ((((A₁ : ℤ) - A₄ : ℤ) : ℝ) * Real.goldenRatio))
    (hXround : ((A₁ : ℤ) - A₄) = round ((((A₃ : ℤ) - A₂ : ℤ) : ℝ) / Real.goldenRatio))
    (hXYle : |(((A₁ : ℤ) - A₄ : ℤ) : ℝ) * Real.goldenRatio - (((A₃ : ℤ) - A₂ : ℤ) : ℝ)| ≤
      1 / Real.goldenRatio ^ (m - 2)) :
    A₁ = Nat.fib m ∧ A₂ = 0 ∧ A₃ = Nat.fib (m - 1) ∧ A₄ = Nat.fib (m - 1) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  set X : ℕ := A₁ - A₄
  have hX_cast : (X : ℝ) = (((A₁ : ℤ) - A₄ : ℤ) : ℝ) := by
    have : (X : ℤ) = (A₁ : ℤ) - A₄ := by omega
    exact_mod_cast this
  have hX_pos_nat : 0 < X := by omega
  have hdist_X : Real.distInt ((X : ℝ) * Real.goldenRatio) ≤ 1 / Real.goldenRatio ^ (m - 2) := by
    rw [Real.distInt_def, hX_cast, ← hYround]
    exact hXYle
  obtain ⟨px, hcx, -⟩ := existsUnique_isFibOstrowskiRep hX_pos_nat
  rcases px with ⟨rx, Rx, cx⟩
  dsimp only at hcx
  have hgt_X := inv_goldenRatio_pow_lt_distInt_of_isFibOstrowskiRep
    (t := Real.goldenRatio) (Or.inl rfl) hX_pos_nat hcx
  have hrx_ge : m - 2 ≤ rx := by
    have hlt_p : 1 / Real.goldenRatio ^ (rx + 1) < 1 / Real.goldenRatio ^ (m - 2) :=
      hgt_X.trans_le hdist_X
    have hp : Real.goldenRatio ^ (m - 2) < Real.goldenRatio ^ (rx + 1) :=
      (one_div_lt_one_div (pow_pos hφ_pos _) (pow_pos hφ_pos _)).mp hlt_p
    by_contra hlt_rx
    exact hp.not_ge (pow_le_pow_right₀ hφ_gt1.le (by omega))
  have hX_ge : Nat.fib (m - 2) ≤ X := (Nat.fib_mono hrx_ge).trans hcx.fib_le_left
  have hY_ge : (Nat.fib (m - 1) : ℤ) ≤ (A₃ : ℤ) - A₂ := by
    have hmono : round ((Nat.fib (m - 2) : ℝ) * Real.goldenRatio) ≤
        round ((X : ℝ) * Real.goldenRatio) :=
      round_mono_real (mul_le_mul_of_nonneg_right (by exact_mod_cast hX_ge) hφ_pos.le)
    have hrf := round_fib_mul_goldenRatio (show 2 ≤ m - 2 by omega)
    rw [show m - 2 + 1 = m - 1 by omega] at hrf
    rw [hYround, ← hX_cast]; exact hrf ▸ hmono
  have hA2_zero : A₂ = 0 := by omega
  have hA3_eq : A₃ = Nat.fib (m - 1) := by omega
  have hY_eq : ((A₃ : ℤ) - A₂ : ℤ) = (Nat.fib (m - 1) : ℤ) := by omega
  have hX_eq_z : (A₁ : ℤ) - A₄ = (Nat.fib (m - 2) : ℤ) := by
    have hrf := round_fib_succ_div_goldenRatio (show 1 ≤ m - 2 by omega)
    rw [show m - 2 + 1 = m - 1 by omega] at hrf
    rw [hXround, hY_eq, Int.cast_natCast, hrf]
  have hf1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
    simpa [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] using
      (Nat.fib_add_two (n := m - 1))
  have hf2 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
    simpa [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] using
      (Nat.fib_add_two (n := m - 2))
  exact ⟨by omega, hA2_zero, hA3_eq, by omega⟩

private lemma abs_sub_goldenRatio_le_of_re_and_norm {m : ℕ} {z : ℂ} {x y : ℤ} (hm : 2 ≤ m)
    (hnorm : ‖z‖ ≤ 1 / Real.goldenRatio ^ (m - 1))
    (hre_val : |z.re| = 1 / (2 * Real.goldenRatio ^ m))
    (him_eq : |z.im| ^ 2 =
      ((4 - Real.goldenRatio ^ 2) / 4) * |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ^ 2) :
    |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ≤ 1 / Real.goldenRatio ^ (m - 2) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hnorm_sq : z.re ^ 2 + z.im ^ 2 ≤ (1 / Real.goldenRatio ^ (m - 1)) ^ 2 := by
    have hsq := sq_le_sq' (by linarith [norm_nonneg z, hnorm]) hnorm
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
  have hre_sq : z.re ^ 2 = 1 / (4 * Real.goldenRatio ^ (2 * m)) := by
    have := congrArg (· ^ 2) hre_val
    rw [sq_abs] at this
    rw [this]; field_simp; ring
  have him_sq_le : |z.im| ^ 2 ≤
      (4 * Real.goldenRatio ^ 2 - 1) / (4 * Real.goldenRatio ^ (2 * m)) := by
    have hpow_2m : Real.goldenRatio ^ (2 * m) =
        Real.goldenRatio ^ (2 * (m - 1)) * Real.goldenRatio ^ 2 := by
      rw [← pow_add, show 2 * (m - 1) + 2 = 2 * m by omega]
    have hrhs_eq : (1 / Real.goldenRatio ^ (m - 1)) ^ 2 - 1 / (4 * Real.goldenRatio ^ (2 * m)) =
        (4 * Real.goldenRatio ^ 2 - 1) / (4 * Real.goldenRatio ^ (2 * m)) := by
      rw [one_div_pow, ← pow_mul, mul_comm (m - 1) 2, hpow_2m]
      field_simp
    rw [sq_abs]
    linarith [hnorm_sq, hre_sq, hrhs_eq]
  have hid := four_sub_goldenRatio_sq_mul_pow_four
  have h4_pos : 0 < (4 - Real.goldenRatio ^ 2) / 4 := by
    nlinarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]
  have hquot : (4 * Real.goldenRatio ^ 2 - 1) / (4 * Real.goldenRatio ^ (2 * m)) =
      ((4 - Real.goldenRatio ^ 2) / 4) * (1 / Real.goldenRatio ^ (m - 2)) ^ 2 := by
    rw [← hid, one_div_pow, ← pow_mul]
    have h2m : Real.goldenRatio ^ (2 * m) =
        Real.goldenRatio ^ ((m - 2) * 2) * Real.goldenRatio ^ 4 := by
      rw [← pow_add, show (m - 2) * 2 + 4 = 2 * m by omega]
    rw [h2m]; field_simp
  rw [him_eq, hquot] at him_sq_le
  have hsq_le : |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ^ 2 ≤
      (1 / Real.goldenRatio ^ (m - 2)) ^ 2 := le_of_mul_le_mul_left him_sq_le h4_pos
  nlinarith [abs_nonneg ((x : ℝ) * Real.goldenRatio - (y : ℝ)),
    (show 0 ≤ 1 / Real.goldenRatio ^ (m - 2) by positivity)]

private lemma lucas_interval_le_characterization {m n : ℕ} {s : ℂ} (hm : 7 ≤ m)
    (hlo : Nat.lucas m ≤ n) (hhi : n < 2 * Nat.lucas (m + 1))
    (hmod : n ≡ Nat.lucas m [MOD 5]) (hs : s ∈ reducedFifthSums n)
    (hnorm : ‖s‖ ≤ 1 / Real.goldenRatio ^ (m - 1)) :
    n = Nat.lucas m ∧
      (s = (Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m - 1) * zeta5 ^ 4 ∨
        star s =
          (Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m - 1) * zeta5 ^ 4) := by
  rw [mem_reducedFifthSums_iff] at hs
  rcases hs with ⟨a₁, a₂, a₃, a₄, hsum, rfl⟩
  set z : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hnorm4 : ‖z‖ ≤ 1 / Real.goldenRatio ^ 4 :=
    hnorm.trans (one_div_le_one_div_of_le (pow_pos hφ_pos 4)
      (pow_le_pow_right₀ hφ_gt1.le (by omega)))
  have hnorm3 : ‖z‖ ≤ 1 / Real.goldenRatio ^ 3 :=
    hnorm.trans (one_div_le_one_div_of_le (pow_pos hφ_pos 3)
      (pow_le_pow_right₀ hφ_gt1.le (by omega)))
  obtain ⟨hn_round, hb_round⟩ := round_eq_of_norm_le_inv_goldenRatio_pow_four hsum hnorm4
  obtain ⟨hy_round, hx_round⟩ := round_eq_of_norm_le_inv_goldenRatio_pow_three a₁ a₂ a₃ a₄ hnorm3
  set b : ℕ := a₂ + a₃
  have hn_hi5 : (n : ℤ) ≤ 2 * (Nat.lucas (m + 1) : ℤ) - 5 := by
    have h2l : n ≡ 2 * Nat.lucas (m + 1) [MOD 5] :=
      hmod.trans (lucas_modEq_two_mul_lucas_succ m)
    rw [Nat.ModEq] at h2l; omega
  obtain ⟨hblo_z, hbhi_z⟩ :=
    fib_pred_le_round_div_goldenShift_lt_two_mul_fib (by omega) hlo hn_hi5
  rw [← hb_round] at hblo_z hbhi_z
  have hblo : Nat.fib (m - 1) ≤ b := by exact_mod_cast hblo_z
  have hbhi : b < 2 * Nat.fib m := by exact_mod_cast hbhi_z
  have hb_mod : round ((b : ℝ) * goldenShift) ≡ (Nat.lucas m : ℤ) [ZMOD 5] := by
    rw [← hn_round]; exact Int.natCast_modEq_iff.mpr hmod
  have hre_eq := abs_re_reducedFifthSum hsum
  have hdist_b : Real.distInt ((b : ℝ) * goldenShift) ≤ 2 / Real.goldenRatio ^ (m - 2) := by
    have hre_le : |z.re| ≤ 1 / Real.goldenRatio ^ (m - 1) :=
      (Complex.abs_re_le_norm z).trans hnorm
    rw [hre_eq] at hre_le
    have hdist_eq : Real.distInt ((b : ℝ) * goldenShift) = |(n : ℝ) - (b : ℝ) * goldenShift| := by
      rw [Real.distInt_def, ← hn_round, Int.cast_natCast, abs_sub_comm]
    rw [hdist_eq]
    calc |(n : ℝ) - (b : ℝ) * goldenShift|
        = (2 * Real.goldenRatio) * ((1 / (2 * Real.goldenRatio)) *
            |(n : ℝ) - (b : ℝ) * goldenShift|) := by field_simp
      _ ≤ (2 * Real.goldenRatio) * (1 / Real.goldenRatio ^ (m - 1)) := by gcongr
      _ = 2 / Real.goldenRatio ^ (m - 2) := by
          have hm1 : Real.goldenRatio ^ (m - 1) =
              Real.goldenRatio ^ (m - 2) * Real.goldenRatio := by
            rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
          rw [hm1]; field_simp
  have hb_eq : b = Nat.fib (m - 1) :=
    eq_fib_pred_of_distInt_mul_goldenShift_le hm hblo hbhi hb_mod hdist_b
  have hn_eq : n = Nat.lucas m := by
    have hr := round_fib_mul_goldenShift (show 2 ≤ m - 1 by omega)
    rw [show m - 1 + 1 = m by omega, ← hb_eq, ← hn_round] at hr
    exact_mod_cast hr
  refine ⟨hn_eq, ?_⟩
  have ha14 : a₁ + a₄ = Nat.fib (m + 1) := by
    have hl := lucas_eq_fib_succ_add_pred (show 1 ≤ m by omega)
    have : a₂ + a₃ = Nat.fib (m - 1) := hb_eq
    omega
  have hre_val : |z.re| = 1 / (2 * Real.goldenRatio ^ m) := by
    rw [hre_eq, hn_eq]
    change (1 / (2 * Real.goldenRatio)) * |(Nat.lucas m : ℝ) - (b : ℝ) * goldenShift| = _
    rw [hb_eq, lucas_sub_fib_pred_mul_goldenShift (by omega), abs_div, abs_neg_one_pow,
      abs_of_pos (pow_pos hφ_pos _)]
    have hne : Real.goldenRatio ≠ 0 := hφ_pos.ne'
    rw [show Real.goldenRatio ^ m = Real.goldenRatio * Real.goldenRatio ^ (m - 1) by
      rw [mul_comm, ← pow_succ, show m - 1 + 1 = m by omega]]
    field_simp
  set x : ℤ := (a₁ : ℤ) - a₄
  set y : ℤ := (a₃ : ℤ) - a₂
  have hxy_le : |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ≤ 1 / Real.goldenRatio ^ (m - 2) :=
    abs_sub_goldenRatio_le_of_re_and_norm (by omega) hnorm hre_val
      (im_sq_reducedFifthSum a₁ a₂ a₃ a₄)
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hy0 : y = 0 := by rw [hy_round, hx0, Int.cast_zero, zero_mul, round_zero]
    have heven1 : 2 * a₂ = Nat.fib (m - 1) := by omega
    have heven2 : 2 * a₁ = Nat.fib (m + 1) := by omega
    have heven_m : Nat.fib m = 2 * (a₁ - a₂) := by
      have hf : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
        simpa [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] using
          (Nat.fib_add_two (n := m - 1))
      omega
    have hcop : Nat.Coprime (Nat.fib (m - 1)) (Nat.fib m) := by
      simpa [show m - 1 + 1 = m by omega] using Nat.fib_coprime_fib_succ (m - 1)
    have hdvd2 : 2 ∣ Nat.gcd (Nat.fib (m - 1)) (Nat.fib m) :=
      Nat.dvd_gcd ⟨a₂, heven1.symm⟩ ⟨a₁ - a₂, heven_m⟩
    rw [hcop.gcd_eq_one] at hdvd2
    omega
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · right
    have hx_pos' : 0 < (a₄ : ℤ) - a₁ := by omega
    have hstar : star z =
        (a₄ : ℂ) * zeta5 + a₃ * zeta5 ^ 2 + a₂ * zeta5 ^ 3 + a₁ * zeta5 ^ 4 := by
      simp only [z, star_add, star_mul', star_natCast, conj_zeta5, star_zeta5_pow_two,
        star_zeta5_pow_three, star_zeta5_pow_four]
      ring
    have hnorm3' : ‖(a₄ : ℂ) * zeta5 + a₃ * zeta5 ^ 2 + a₂ * zeta5 ^ 3 + a₁ * zeta5 ^ 4‖ ≤
        1 / Real.goldenRatio ^ 3 := by
      rw [← hstar, norm_star]; exact hnorm3
    obtain ⟨hy_round', hx_round'⟩ :=
      round_eq_of_norm_le_inv_goldenRatio_pow_three a₄ a₃ a₂ a₁ hnorm3'
    have hxy_le' : |(((a₄ : ℤ) - a₁ : ℤ) : ℝ) * Real.goldenRatio - (((a₂ : ℤ) - a₃ : ℤ) : ℝ)| ≤
        1 / Real.goldenRatio ^ (m - 2) := by
      have heq_abs : |(((a₄ : ℤ) - a₁ : ℤ) : ℝ) * Real.goldenRatio - (((a₂ : ℤ) - a₃ : ℤ) : ℝ)| =
          |(x : ℝ) * Real.goldenRatio - (y : ℝ)| := by
        rw [← abs_neg]
        congr 1; push_cast [x, y]; ring
      exact heq_abs ▸ hxy_le
    obtain ⟨ha4_eq, ha3_eq, ha2_eq, ha1_eq⟩ :=
      solve_lucas_coupled_coeffs (by omega)
        (by omega : a₃ + a₂ = Nat.fib (m - 1)) (by omega : a₄ + a₁ = Nat.fib (m + 1))
        hx_pos' hy_round' hx_round' hxy_le'
    rw [hstar, ha4_eq, ha3_eq, ha2_eq, ha1_eq]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  · left
    obtain ⟨ha1_eq, ha2_eq, ha3_eq, ha4_eq⟩ :=
      solve_lucas_coupled_coeffs (by omega) hb_eq ha14 hx_pos hy_round hx_round hxy_le
    dsimp [z]
    rw [ha1_eq, ha2_eq, ha3_eq, ha4_eq]
    simp only [Nat.cast_zero, zero_mul, add_zero]

/-- For `m ≥ 7` and `L_m ≤ n < 2 L_{m + 1}` with `n ≡ L_m (mod 5)`, every sum
`s ∈ reducedFifthSums n` satisfies `1 / φ^{m - 1} ≤ ‖s‖`. -/
theorem inv_goldenRatio_pow_le_norm_of_lucas_interval {m n : ℕ} {s : ℂ} (hm : 7 ≤ m)
    (hlo : Nat.lucas m ≤ n) (hhi : n < 2 * Nat.lucas (m + 1))
    (hmod : n ≡ Nat.lucas m [MOD 5]) (hs : s ∈ reducedFifthSums n) :
    1 / Real.goldenRatio ^ (m - 1) ≤ ‖s‖ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, hs_eq | hs_star⟩ :=
    lucas_interval_le_characterization hm hlo hhi hmod hs hlt.le
  · have hw : (Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m - 1) * zeta5 ^ 4 =
        zeta5 * lucasWitnessSum m := by rw [lucasWitnessSum_def]; ring
    rw [hs_eq, hw, norm_mul, norm_zeta5_eq_one, one_mul, norm_lucasWitnessSum (by omega)] at hlt
    exact lt_irrefl _ hlt
  · have hw : (Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m - 1) * zeta5 ^ 4 =
        zeta5 * lucasWitnessSum m := by rw [lucasWitnessSum_def]; ring
    have hnorm_s : ‖s‖ = 1 / Real.goldenRatio ^ (m - 1) := by
      rw [← norm_star, hs_star, hw, norm_mul, norm_zeta5_eq_one, one_mul,
        norm_lucasWitnessSum (by omega)]
    linarith

/-- Equality characterization on `[L_m, 2 L_{m + 1})` (`m ≥ 7`, `n ≡ L_m (mod 5)`): for
`s ∈ reducedFifthSums n`, `‖s‖ = 1 / φ^{m - 1}` if and only if `n = L_m` and `s` or `star s`
equals `F_m ζ + F_{m - 1} ζ³ + F_{m - 1} ζ⁴`. -/
theorem norm_eq_inv_goldenRatio_pow_iff_of_lucas_interval {m n : ℕ} {s : ℂ} (hm : 7 ≤ m)
    (hlo : Nat.lucas m ≤ n) (hhi : n < 2 * Nat.lucas (m + 1))
    (hmod : n ≡ Nat.lucas m [MOD 5]) (hs : s ∈ reducedFifthSums n) :
    ‖s‖ = 1 / Real.goldenRatio ^ (m - 1) ↔
      n = Nat.lucas m ∧
        (s = (Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 3 +
            Nat.fib (m - 1) * zeta5 ^ 4 ∨
          star s = (Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 3 +
            Nat.fib (m - 1) * zeta5 ^ 4) := by
  have hw : (Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m - 1) * zeta5 ^ 4 =
      zeta5 * lucasWitnessSum m := by rw [lucasWitnessSum_def]; ring
  constructor
  · intro heq
    exact lucas_interval_le_characterization hm hlo hhi hmod hs heq.le
  · rintro ⟨_, hs_eq | hs_star⟩
    · rw [hs_eq, hw, norm_mul, norm_zeta5_eq_one, one_mul, norm_lucasWitnessSum (by omega)]
    · rw [← norm_star, hs_star, hw, norm_mul, norm_zeta5_eq_one, one_mul,
        norm_lucasWitnessSum (by omega)]

/-- Phase-orbit characterization of minimal sums on `[L_m, 2 L_{m + 1})` (`m ≥ 7`): if
`s ∈ reducedFifthSums n` has `‖s‖ ≤ 1 / φ^{m - 1}`, then `n = L_m` and `s = ζ^h * lucasWitnessSum m`
for some `h < 5`. -/
theorem eq_zeta5_pow_mul_lucasWitnessSum_of_lucas_interval {m n : ℕ} {s : ℂ} (hm : 7 ≤ m)
    (hlo : Nat.lucas m ≤ n) (hhi : n < 2 * Nat.lucas (m + 1))
    (hmod : n ≡ Nat.lucas m [MOD 5]) (hs : s ∈ reducedFifthSums n)
    (hnorm : ‖s‖ ≤ 1 / Real.goldenRatio ^ (m - 1)) :
    n = Nat.lucas m ∧ ∃ h < 5, s = zeta5 ^ h * lucasWitnessSum m := by
  obtain ⟨hn_eq, hs_eq | hs_star⟩ :=
    lucas_interval_le_characterization hm hlo hhi hmod hs hnorm
  · refine ⟨hn_eq, 1, by decide, ?_⟩
    rw [hs_eq, pow_one, lucasWitnessSum_def]; ring
  · refine ⟨hn_eq, 4, by decide, ?_⟩
    have hs_val : s = star ((Nat.fib m : ℂ) * zeta5 +
        Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m - 1) * zeta5 ^ 4) := by
      rw [← hs_star, star_star]
    rw [hs_val]
    simp only [star_add, star_mul', star_natCast, conj_zeta5, star_zeta5_pow_three,
      star_zeta5_pow_four]
    rw [lucasWitnessSum_def]
    calc (Nat.fib m : ℂ) * zeta5 ^ 4 + (Nat.fib (m - 1) : ℂ) * zeta5 ^ 2 +
          (Nat.fib (m - 1) : ℂ) * zeta5
        = (Nat.fib m : ℂ) * zeta5 ^ 4 +
            (Nat.fib (m - 1) : ℂ) * (zeta5 ^ 5 * zeta5 ^ 2) +
            (Nat.fib (m - 1) : ℂ) * (zeta5 ^ 5 * zeta5) := by
            rw [zeta5_pow_five, one_mul, one_mul]
      _ = zeta5 ^ 4 * ((Nat.fib m : ℂ) + (Nat.fib (m - 1) : ℂ) * zeta5 ^ 2 +
            (Nat.fib (m - 1) : ℂ) * zeta5 ^ 3) := by ring

/-! ### Rounding Intervals, Ostrowski Uniqueness, and Minimal Sums on `[2 L_m, L_{m + 3})` -/

/-- For `1 ≤ m` and `2 L_m ≤ n` with `n ≤ L_{m + 3} - 5`, the rounded quotient `round (n / α)`
satisfies `2 F_{m - 1} ≤ round (n / α) < F_{m + 2}`. -/
theorem two_mul_fib_pred_le_round_div_goldenShift_lt_fib_add_two {m n : ℕ} (hm : 1 ≤ m)
    (hlo : 2 * Nat.lucas m ≤ n) (hhi : (n : ℤ) ≤ (Nat.lucas (m + 3) : ℤ) - 5) :
    2 * (Nat.fib (m - 1) : ℤ) ≤ round ((n : ℝ) / goldenShift) ∧
      round ((n : ℝ) / goldenShift) < (Nat.fib (m + 2) : ℤ) := by
  have hα_gt3 : 3 < goldenShift := by rw [goldenShift_def]; linarith [Real.one_lt_goldenRatio]
  have hα_lt4 : goldenShift < 4 := by rw [goldenShift_def]; linarith [Real.goldenRatio_lt_two]
  have hα_pos : 0 < goldenShift := by linarith
  constructor
  · refine int_le_round_of_gt_sub_half ?_
    have hn_ge : 2 * ((Nat.lucas m : ℝ) / goldenShift) ≤ (n : ℝ) / goldenShift := by
      have h2l : 2 * (Nat.lucas m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
      calc 2 * ((Nat.lucas m : ℝ) / goldenShift)
          = (2 * (Nat.lucas m : ℝ)) / goldenShift := by ring
        _ ≤ (n : ℝ) / goldenShift := div_le_div_of_nonneg_right h2l hα_pos.le
    have hlm := lucas_div_goldenShift hm
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [Nat.sub_self, pow_zero, pow_zero, one_mul, Nat.fib_zero] at hlm
      rw [Nat.sub_self, Nat.fib_zero]
      push_cast at hlm ⊢
      have hpos_inv : 0 < 1 / goldenShift := by positivity
      linarith
    · have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
      have hpow_ge : Real.goldenRatio ≤ Real.goldenRatio ^ (m - 1) := by
        simpa using pow_le_pow_right₀ Real.one_lt_goldenRatio.le (show 1 ≤ m - 1 by omega)
      have hprod_gt4 : (4 : ℝ) < Real.goldenRatio ^ (m - 1) * goldenShift := by
        have h4 : (4 : ℝ) < Real.goldenRatio * goldenShift := by
          rw [goldenShift_def]; nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
        exact h4.trans_le (mul_le_mul_of_nonneg_right hpow_ge hα_pos.le)
      have herr_abs :
          |(-1 : ℝ) ^ (m - 1) / (Real.goldenRatio ^ (m - 1) * goldenShift)| < 1 / 4 := by
        rw [abs_div, abs_neg_one_pow, abs_of_pos (mul_pos (pow_pos hφ_pos _) hα_pos)]
        exact one_div_lt_one_div_of_lt (by norm_num) hprod_gt4
      have herr_lo : -(1 / 4) < (-1 : ℝ) ^ (m - 1) / (Real.goldenRatio ^ (m - 1) * goldenShift) :=
        neg_lt_of_abs_lt herr_abs
      push_cast
      linarith
  · refine round_lt_int_of_lt_sub_half ?_
    have hn_le : (n : ℝ) ≤ (Nat.lucas (m + 3) : ℝ) - 5 := by exact_mod_cast hhi
    have hn_div : (n : ℝ) / goldenShift ≤
        (Nat.lucas (m + 3) : ℝ) / goldenShift - 5 * (1 / goldenShift) := by
      calc (n : ℝ) / goldenShift
          ≤ ((Nat.lucas (m + 3) : ℝ) - 5) / goldenShift :=
              div_le_div_of_nonneg_right hn_le hα_pos.le
        _ = (Nat.lucas (m + 3) : ℝ) / goldenShift - 5 * (1 / goldenShift) := by ring
    have herr := abs_neg_one_pow_div_pow_mul_goldenShift_le (m + 2)
    have herr_hi : (-1 : ℝ) ^ (m + 2) / (Real.goldenRatio ^ (m + 2) * goldenShift) ≤
        1 / goldenShift := le_of_abs_le herr
    have h4_div : 1 / 2 < 4 * (1 / goldenShift) := by
      rw [show 4 * (1 / goldenShift) = 4 / goldenShift by ring,
        div_lt_div_iff₀ two_pos hα_pos]
      linarith
    have hl3 := lucas_div_goldenShift (show 1 ≤ m + 3 by omega)
    rw [show m + 3 - 1 = m + 2 by omega] at hl3
    push_cast
    linarith

private lemma lucas_window5_digits {d₀ d₁ d₂ d₃ d₄ : ℕ}
    (hb0 : d₀ = 0 ∨ d₀ = 1) (hb1 : d₁ = 0 ∨ d₁ = 1) (hb2 : d₂ = 0 ∨ d₂ = 1)
    (hb3 : d₃ = 0 ∨ d₃ = 1) (hb4 : d₄ = 0 ∨ d₄ = 1)
    (ha0 : d₀ * d₁ = 0) (ha1 : d₁ * d₂ = 0) (ha2 : d₂ * d₃ = 0) (ha3 : d₃ * d₄ = 0)
    (hlo : ¬ (d₄ = 0 ∧ (d₃ = 0 ∨ (d₀ = 0 ∧ d₁ = 0))))
    {r₀ r₁ r₂ r₃ : ℕ}
    (hres : (r₀ = 2 ∧ r₁ = 1 ∧ r₂ = 3 ∧ r₃ = 4) ∨ (r₀ = 1 ∧ r₁ = 3 ∧ r₂ = 4 ∧ r₃ = 2) ∨
      (r₀ = 3 ∧ r₁ = 4 ∧ r₂ = 2 ∧ r₃ = 1) ∨ (r₀ = 4 ∧ r₁ = 2 ∧ r₂ = 1 ∧ r₃ = 3))
    (hmod : (d₀ * r₂ + d₁ * r₃ + d₂ * r₀ + d₃ * r₁ + d₄ * r₂) % 5 = (2 * r₀) % 5) :
    d₀ = 1 ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 1 ∧ d₄ = 0 := by
  rcases hres with ⟨hr0, hr1, hr2, hr3⟩ | ⟨hr0, hr1, hr2, hr3⟩ |
      ⟨hr0, hr1, hr2, hr3⟩ | ⟨hr0, hr1, hr2, hr3⟩ <;>
    · subst hr0 hr1 hr2 hr3
      rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
        rcases hb3 with rfl | rfl <;> rcases hb4 with rfl | rfl <;>
        omega

/-- For `m ≥ 6` and `2 F_{m - 1} ≤ b < F_{m + 2}`, if `round (b * α) ≡ 2 L_m (mod 5)` and
`‖b * α‖ ≤ 2 / φ^{m - 1}`, then `b = F_m + F_{m - 3}`. -/
theorem eq_fib_add_fib_sub_three_of_distInt_mul_goldenShift_le {m b : ℕ} (hm : 6 ≤ m)
    (hlo : 2 * Nat.fib (m - 1) ≤ b) (hhi : b < Nat.fib (m + 2))
    (hmod : round ((b : ℝ) * goldenShift) ≡ 2 * (Nat.lucas m : ℤ) [ZMOD 5])
    (hdist : Real.distInt ((b : ℝ) * goldenShift) ≤ 2 / Real.goldenRatio ^ (m - 1)) :
    b = Nat.fib m + Nat.fib (m - 3) := by
  have hb_pos : 0 < b := by
    have : 0 < Nat.fib (m - 1) := Nat.fib_pos.mpr (by omega)
    omega
  obtain ⟨p, hc, -⟩ := existsUnique_isFibOstrowskiRep hb_pos
  rcases p with ⟨r, R, c⟩
  dsimp only at hc
  have hr_ge : m - 3 ≤ r :=
    by simpa [show (m - 1) - 2 = m - 3 by omega] using
      inv_pow_lt_of_distInt_le_two_div hb_pos (by omega) hc hdist
  have hR_le : R ≤ m + 1 := by
    have hfibR : Nat.fib R < Nat.fib (m + 2) := hc.fib_le_right.trans_lt hhi
    by_contra hgt_R
    exact hfibR.not_ge (Nat.fib_mono (by omega))
  have hc_round := round_mul_goldenRatio_add_two_of_isFibOstrowskiRep hc (by omega)
  rw [isFibOstrowskiRep_iff] at hc
  rcases hc with ⟨_, _, hb_sum, hc_bin, _, _, hc_out, hc_adj⟩
  have hsub : Finset.Icc r R ⊆ Finset.Icc (m - 3) ((m - 3) + 4) := by
    intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  have hb_exp : b = c (m - 3) * Nat.fib (m - 3) + c (m - 2) * Nat.fib (m - 2) +
      c (m - 1) * Nat.fib (m - 1) + c m * Nat.fib m + c (m + 1) * Nat.fib (m + 1) := by
    have hsum5 : b = ∑ k ∈ Finset.Icc (m - 3) ((m - 3) + 4), c k * Nat.fib k := by
      rw [hb_sum]
      refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      rw [hc_out k (by omega), zero_mul]
    rw [hsum5, sum_Icc_five]
    simp only [show (m - 3) + 1 = m - 2 by omega, show (m - 3) + 2 = m - 1 by omega,
      show (m - 3) + 3 = m by omega, show (m - 3) + 4 = m + 1 by omega]
  have hround_exp : round ((b : ℝ) * goldenShift) =
      (c (m - 3) : ℤ) * Nat.lucas (m - 2) + (c (m - 2) : ℤ) * Nat.lucas (m - 1) +
        (c (m - 1) : ℤ) * Nat.lucas m + (c m : ℤ) * Nat.lucas (m + 1) +
        (c (m + 1) : ℤ) * Nat.lucas (m + 2) := by
    have hsum5 : round ((b : ℝ) * goldenShift) =
        ∑ k ∈ Finset.Icc (m - 3) ((m - 3) + 4), (c k : ℤ) * (Nat.lucas (k + 1) : ℤ) := by
      rw [goldenShift_def, hc_round]
      refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      rw [hc_out k (by omega), Nat.cast_zero, zero_mul]
    rw [hsum5, sum_Icc_five]
    simp only [show (m - 3) + 1 = m - 2 by omega, show (m - 3) + 2 = m - 1 by omega,
      show (m - 3) + 3 = m by omega, show (m - 3) + 4 = m + 1 by omega,
      show m - 2 + 1 = m - 1 by omega, show m - 1 + 1 = m by omega,
      show (m + 1) + 1 = m + 2 by omega]
  have hmod_nat : (c (m - 3) * (Nat.lucas (m + 2) % 5) + c (m - 2) * (Nat.lucas (m + 3) % 5) +
      c (m - 1) * (Nat.lucas m % 5) + c m * (Nat.lucas (m + 1) % 5) +
      c (m + 1) * (Nat.lucas (m + 2) % 5)) % 5 = (2 * (Nat.lucas m % 5)) % 5 := by
    have hm2 : Nat.lucas (m - 2) % 5 = Nat.lucas (m + 2) % 5 := by
      have h := (lucas_add_four_modEq_five (m - 2)).symm
      rwa [show m - 2 + 4 = m + 2 by omega] at h
    have hm1 : Nat.lucas (m - 1) % 5 = Nat.lucas (m + 3) % 5 := by
      have h := (lucas_add_four_modEq_five (m - 1)).symm
      rwa [show m - 1 + 4 = m + 3 by omega] at h
    have hz : round ((b : ℝ) * goldenShift) % 5 = (2 * (Nat.lucas m : ℤ)) % 5 := hmod
    have hcast : ((c (m - 3) * Nat.lucas (m - 2) + c (m - 2) * Nat.lucas (m - 1) +
        c (m - 1) * Nat.lucas m + c m * Nat.lucas (m + 1) +
        c (m + 1) * Nat.lucas (m + 2) : ℕ) : ℤ) % 5 =
        ((2 * Nat.lucas m : ℕ) : ℤ) % 5 := by
      push_cast; exact hround_exp ▸ hz
    have hnat : (c (m - 3) * Nat.lucas (m - 2) + c (m - 2) * Nat.lucas (m - 1) +
        c (m - 1) * Nat.lucas m + c m * Nat.lucas (m + 1) + c (m + 1) * Nat.lucas (m + 2)) % 5 =
        (2 * Nat.lucas m) % 5 := by
      exact_mod_cast hcast
    have hmeq : c (m - 3) * Nat.lucas (m - 2) + c (m - 2) * Nat.lucas (m - 1) +
        c (m - 1) * Nat.lucas m + c m * Nat.lucas (m + 1) + c (m + 1) * Nat.lucas (m + 2) ≡
        c (m - 3) * (Nat.lucas (m - 2) % 5) + c (m - 2) * (Nat.lucas (m - 1) % 5) +
        c (m - 1) * (Nat.lucas m % 5) + c m * (Nat.lucas (m + 1) % 5) +
        c (m + 1) * (Nat.lucas (m + 2) % 5) [MOD 5] := by
      refine ((((Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm).add
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm)).add
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm)).add
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm)).add
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ 5).symm)
    have h2meq : 2 * Nat.lucas m ≡ 2 * (Nat.lucas m % 5) [MOD 5] :=
      Nat.ModEq.mul_left 2 (Nat.mod_modEq _ 5).symm
    rw [hm2, hm1] at hmeq
    exact (hmeq.symm.trans hnat).trans h2meq
  have hf_rec : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) := by
    simpa [show m - 3 + 2 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega] using
      (Nat.fib_add_two (n := m - 3))
  have hf_pos3 : 0 < Nat.fib (m - 3) := Nat.fib_pos.mpr (by omega)
  have hf_pos2 : 0 < Nat.fib (m - 2) := Nat.fib_pos.mpr (by omega)
  have h2fm1 := two_mul_fib_sub_one_eq_fib_add_sub_three (show 3 ≤ m by omega)
  obtain ⟨h0, h1, h2, h3, h4⟩ := lucas_window5_digits (hc_bin (m - 3)) (hc_bin (m - 2))
    (hc_bin (m - 1)) (hc_bin m) (hc_bin (m + 1))
    (by simpa [show m - 3 + 1 = m - 2 by omega] using hc_adj (m - 3) (by omega))
    (by simpa [show m - 2 + 1 = m - 1 by omega] using hc_adj (m - 2) (by omega))
    (by simpa [show m - 1 + 1 = m by omega] using hc_adj (m - 1) (by omega))
    (hc_adj m (by omega))
    (by rintro ⟨h4, h3 | ⟨h0, h1⟩⟩
        · rcases hc_bin (m - 3) with h0 | h0 <;> rcases hc_bin (m - 2) with h1 | h1 <;>
            rcases hc_bin (m - 1) with h2 | h2 <;>
            · have ha0 := hc_adj (m - 3) (by omega)
              have ha1 := hc_adj (m - 2) (by omega)
              rw [show m - 3 + 1 = m - 2 by omega, h0, h1] at ha0
              rw [show m - 2 + 1 = m - 1 by omega, h1, h2] at ha1
              rw [h0, h1, h2, h3, h4] at hb_exp; omega
        · rcases hc_bin (m - 1) with h2 | h2 <;> rcases hc_bin m with h3 | h3 <;>
            · have ha2 := hc_adj (m - 1) (by omega)
              rw [show m - 1 + 1 = m by omega, h2, h3] at ha2
              rw [h0, h1, h2, h3, h4] at hb_exp; omega)
    (lucas_mod_five_four_cases m) hmod_nat
  rw [hb_exp, h0, h1, h2, h3, h4]; ring

private lemma two_mul_lucas_interval_le_characterization {m n : ℕ} {s : ℂ} (hm : 6 ≤ m)
    (hlo : 2 * Nat.lucas m ≤ n) (hhi : n < Nat.lucas (m + 3))
    (hmod : n ≡ 2 * Nat.lucas m [MOD 5]) (hs : s ∈ reducedFifthSums n)
    (hnorm : ‖s‖ ≤ 1 / Real.goldenRatio ^ m) :
    n = 2 * Nat.lucas m ∧
      s = (Nat.fib (m + 1) : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 2 +
        Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4 := by
  rw [mem_reducedFifthSums_iff] at hs
  rcases hs with ⟨a₁, a₂, a₃, a₄, hsum, rfl⟩
  set z : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hnorm4 : ‖z‖ ≤ 1 / Real.goldenRatio ^ 4 :=
    hnorm.trans (one_div_le_one_div_of_le (pow_pos hφ_pos 4)
      (pow_le_pow_right₀ hφ_gt1.le (by omega)))
  obtain ⟨hn_round, hb_round⟩ := round_eq_of_norm_le_inv_goldenRatio_pow_four hsum hnorm4
  set b : ℕ := a₂ + a₃
  have hn_hi5 : (n : ℤ) ≤ (Nat.lucas (m + 3) : ℤ) - 5 := by
    have hm3 : n ≡ Nat.lucas (m + 3) [MOD 5] := by
      have hstep : 2 * Nat.lucas m ≡ Nat.lucas (m + 3) [MOD 5] :=
        (Nat.ModEq.mul_left 2 (lucas_add_four_modEq_five m).symm).trans
          (lucas_modEq_two_mul_lucas_succ (m + 3)).symm
      exact hmod.trans hstep
    rw [Nat.ModEq] at hm3; omega
  obtain ⟨hblo_z, hbhi_z⟩ :=
    two_mul_fib_pred_le_round_div_goldenShift_lt_fib_add_two (by omega) hlo hn_hi5
  rw [← hb_round] at hblo_z hbhi_z
  have hblo : 2 * Nat.fib (m - 1) ≤ b := by exact_mod_cast hblo_z
  have hbhi : b < Nat.fib (m + 2) := by exact_mod_cast hbhi_z
  have hb_mod : round ((b : ℝ) * goldenShift) ≡ 2 * (Nat.lucas m : ℤ) [ZMOD 5] := by
    rw [← hn_round]
    exact_mod_cast Int.natCast_modEq_iff.mpr hmod
  have hre_eq := abs_re_reducedFifthSum hsum
  have hdist_b : Real.distInt ((b : ℝ) * goldenShift) ≤ 2 / Real.goldenRatio ^ (m - 1) := by
    have hre_le : |z.re| ≤ 1 / Real.goldenRatio ^ m :=
      (Complex.abs_re_le_norm z).trans hnorm
    rw [hre_eq] at hre_le
    have hdist_eq : Real.distInt ((b : ℝ) * goldenShift) = |(n : ℝ) - (b : ℝ) * goldenShift| := by
      rw [Real.distInt_def, ← hn_round, Int.cast_natCast, abs_sub_comm]
    rw [hdist_eq]
    calc |(n : ℝ) - (b : ℝ) * goldenShift|
        = (2 * Real.goldenRatio) * ((1 / (2 * Real.goldenRatio)) *
            |(n : ℝ) - (b : ℝ) * goldenShift|) := by field_simp
      _ ≤ (2 * Real.goldenRatio) * (1 / Real.goldenRatio ^ m) := by gcongr
      _ = 2 / Real.goldenRatio ^ (m - 1) := by
          have hm1 : Real.goldenRatio ^ m =
              Real.goldenRatio ^ (m - 1) * Real.goldenRatio := by
            rw [← pow_succ, show m - 1 + 1 = m by omega]
          rw [hm1]; field_simp
  have hb_eq_sum : b = Nat.fib m + Nat.fib (m - 3) :=
    eq_fib_add_fib_sub_three_of_distInt_mul_goldenShift_le hm hblo hbhi hb_mod hdist_b
  have hb_eq : b = 2 * Nat.fib (m - 1) :=
    hb_eq_sum.trans (two_mul_fib_sub_one_eq_fib_add_sub_three (by omega)).symm
  have hn_eq : n = 2 * Nat.lucas m := by
    have hd := lucas_sub_fib_pred_mul_goldenShift (show 1 ≤ m by omega)
    have hlt_half : |(2 * (Nat.fib (m - 1) : ℝ)) * goldenShift - (2 * (Nat.lucas m : ℝ))| <
        1 / 2 := by
      rw [show (2 * (Nat.fib (m - 1) : ℝ)) * goldenShift - 2 * (Nat.lucas m : ℝ) =
        -2 * ((Nat.lucas m : ℝ) - (Nat.fib (m - 1) : ℝ) * goldenShift) by ring,
        hd, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_div, abs_neg_one_pow,
        abs_of_pos (pow_pos hφ_pos _), mul_one_div]
      have hpow4 : (4 : ℝ) < Real.goldenRatio ^ (m - 1) := by
        have h3 : (4 : ℝ) < Real.goldenRatio ^ 3 := by
          have hsq := Real.goldenRatio_sq
          have hsqrt : (11 / 5 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          have hφ_gt : (8 / 5 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
          calc (4 : ℝ) < 2 * (8 / 5) + 1 := by norm_num
            _ < 2 * Real.goldenRatio + 1 := by linarith
            _ = Real.goldenRatio ^ 3 := by nlinarith [hsq]
        exact h3.trans_le (pow_le_pow_right₀ hφ_gt1.le (by omega))
      rw [div_lt_div_iff₀ (pow_pos hφ_pos _) two_pos]
      linarith
    have hround_2f : round (((2 * Nat.fib (m - 1) : ℕ) : ℝ) * goldenShift) =
        ((2 * Nat.lucas m : ℕ) : ℤ) := by
      rw [round_eq_iff, Set.mem_Ico]
      push_cast
      have habs := abs_lt.mp hlt_half
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    rw [← hb_eq, ← hn_round] at hround_2f
    exact_mod_cast hround_2f
  refine ⟨hn_eq, ?_⟩
  have hre_val : |z.re| = 1 / Real.goldenRatio ^ m := by
    rw [hre_eq, hn_eq]
    change (1 / (2 * Real.goldenRatio)) *
      |((2 * Nat.lucas m : ℕ) : ℝ) - (b : ℝ) * goldenShift| = _
    rw [hb_eq]
    push_cast
    rw [show 2 * (Nat.lucas m : ℝ) - 2 * (Nat.fib (m - 1) : ℝ) * goldenShift =
        2 * ((Nat.lucas m : ℝ) - (Nat.fib (m - 1) : ℝ) * goldenShift) by ring,
      lucas_sub_fib_pred_mul_goldenShift (by omega), abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      abs_div, abs_neg_one_pow, abs_of_pos (pow_pos hφ_pos _)]
    have hne : Real.goldenRatio ≠ 0 := hφ_pos.ne'
    rw [show Real.goldenRatio ^ m = Real.goldenRatio * Real.goldenRatio ^ (m - 1) by
      rw [mul_comm, ← pow_succ, show m - 1 + 1 = m by omega]]
    field_simp
  have him_zero : z.im = 0 := by
    have hnorm_sq : z.re ^ 2 + z.im ^ 2 ≤ (1 / Real.goldenRatio ^ m) ^ 2 := by
      have hsq := sq_le_sq' (by linarith [norm_nonneg z, hnorm]) hnorm
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    have hre_sq : z.re ^ 2 = (1 / Real.goldenRatio ^ m) ^ 2 := by
      rw [← sq_abs, hre_val]
    have him_sq_le : z.im ^ 2 ≤ 0 := by linarith
    nlinarith [sq_nonneg z.im]
  set x : ℤ := (a₁ : ℤ) - a₄
  set y : ℤ := (a₃ : ℤ) - a₂
  have him_eq : |z.im| ^ 2 =
      ((4 - Real.goldenRatio ^ 2) / 4) * |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ^ 2 :=
    im_sq_reducedFifthSum a₁ a₂ a₃ a₄
  rw [him_zero, abs_zero, zero_pow (by decide)] at him_eq
  have h4_pos : (4 - Real.goldenRatio ^ 2) / 4 ≠ 0 := by
    have : 0 < (4 - Real.goldenRatio ^ 2) / 4 := by
      nlinarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]
    exact this.ne'
  have hxy_zero : (x : ℝ) * Real.goldenRatio - (y : ℝ) = 0 := by
    have hsq0 : |(x : ℝ) * Real.goldenRatio - (y : ℝ)| ^ 2 = 0 :=
      (mul_eq_zero.mp him_eq.symm).resolve_left h4_pos
    exact abs_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hx_zero : x = 0 := by
    by_contra hx_ne
    have hrat : Real.goldenRatio = ((y : ℚ) / (x : ℚ) : ℚ) := by
      have hx_r : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx_ne
      push_cast
      rw [eq_div_iff hx_r]
      linarith
    exact Real.goldenRatio_irrational ⟨(y : ℚ) / (x : ℚ), hrat.symm⟩
  have hy_zero : y = 0 := by
    rw [hx_zero, Int.cast_zero, zero_mul, zero_sub, neg_eq_zero, Int.cast_eq_zero] at hxy_zero
    exact hxy_zero
  have ha23_eq : a₂ = Nat.fib (m - 1) ∧ a₃ = Nat.fib (m - 1) := by
    have : a₂ + a₃ = 2 * Nat.fib (m - 1) := hb_eq
    omega
  have ha14_eq : a₁ = Nat.fib (m + 1) ∧ a₄ = Nat.fib (m + 1) := by
    have hl := lucas_eq_fib_succ_add_pred (show 1 ≤ m by omega)
    have : a₂ + a₃ = 2 * Nat.fib (m - 1) := hb_eq
    omega
  dsimp [z]
  rw [ha14_eq.1, ha23_eq.1, ha23_eq.2, ha14_eq.2]

/-- For `m ≥ 6` and `2 L_m ≤ n < L_{m + 3}` with `n ≡ 2 L_m (mod 5)`, every sum
`s ∈ reducedFifthSums n` satisfies `1 / φ^m ≤ ‖s‖`. -/
theorem inv_goldenRatio_pow_le_norm_of_two_mul_lucas_interval {m n : ℕ} {s : ℂ} (hm : 6 ≤ m)
    (hlo : 2 * Nat.lucas m ≤ n) (hhi : n < Nat.lucas (m + 3))
    (hmod : n ≡ 2 * Nat.lucas m [MOD 5]) (hs : s ∈ reducedFifthSums n) :
    1 / Real.goldenRatio ^ m ≤ ‖s‖ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, hs_eq⟩ :=
    two_mul_lucas_interval_le_characterization hm hlo hhi hmod hs hlt.le
  rw [hs_eq, ← twoLucasWitnessSum_def, norm_twoLucasWitnessSum (by omega)] at hlt
  exact lt_irrefl _ hlt

/-- Equality characterization on `[2 L_m, L_{m + 3})` (`m ≥ 6`, `n ≡ 2 L_m (mod 5)`): for
`s ∈ reducedFifthSums n`, `‖s‖ = 1 / φ^m` if and only if `n = 2 L_m` and
`s = F_{m + 1} ζ + F_{m - 1} ζ² + F_{m - 1} ζ³ + F_{m + 1} ζ⁴`. -/
theorem norm_eq_inv_goldenRatio_pow_iff_of_two_mul_lucas_interval {m n : ℕ} {s : ℂ} (hm : 6 ≤ m)
    (hlo : 2 * Nat.lucas m ≤ n) (hhi : n < Nat.lucas (m + 3))
    (hmod : n ≡ 2 * Nat.lucas m [MOD 5]) (hs : s ∈ reducedFifthSums n) :
    ‖s‖ = 1 / Real.goldenRatio ^ m ↔
      n = 2 * Nat.lucas m ∧
        s = (Nat.fib (m + 1) : ℂ) * zeta5 + Nat.fib (m - 1) * zeta5 ^ 2 +
          Nat.fib (m - 1) * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4 := by
  constructor
  · intro heq
    exact two_mul_lucas_interval_le_characterization hm hlo hhi hmod hs heq.le
  · rintro ⟨_, rfl⟩
    rw [← twoLucasWitnessSum_def, norm_twoLucasWitnessSum (by omega)]

end Papers.arxiv_2607_00825
