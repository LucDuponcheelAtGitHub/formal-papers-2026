module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa and Guillermo Núñez Ponasso,
"The Minimal Absolute Value of Sums of Fifth Roots of Unity", arXiv:2607.00825 (v2),
https://arxiv.org/abs/2607.00825. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_00825.LucasIntervals
public import Papers.arxiv_2607_00825.MultiplesOfFive

import Papers.arxiv_2607_00825.SmallWeights

/-!
# Main Theorems and Minimal-Sum Orbit Characterizations for Fifth Roots of Unity

Assembles the main results of Akihiro Munemasa and Guillermo Núñez Ponasso, *The Minimal Absolute
Value of Sums of Fifth Roots of Unity* (`arXiv:2607.00825v2`): structural cyclotomic weight-sum
properties, exact formulas for `σ_5(n)` when `¬ 5 ∣ n` and `5 ∣ n`, minimal-sum orbits `𝓜`, `𝓜'`,
`𝓜''` and full characterizations, congruence-class monotonicity, jump characterization, and concrete
benchmarks.

## Main declarations

* `Papers.arxiv_2607_00825.cyclotomicWeightSums_five_subset_add_mul_five`,
  `Papers.arxiv_2607_00825.zero_mem_cyclotomicWeightSums_five_iff`.
* `Papers.arxiv_2607_00825.minReducedFifthNorm_ge_of_not_dvd`,
  `Papers.arxiv_2607_00825.minRootSumNorm_five_of_not_dvd`,
  `Papers.arxiv_2607_00825.minReducedFifthNorm_mul_five_sq_ge`,
  `Papers.arxiv_2607_00825.minRootSumNorm_five_mul_five_sq`,
  `Papers.arxiv_2607_00825.minRootSumNorm_five_sq_of_dvd`.
* `Papers.arxiv_2607_00825.lucasMinimalOrbit`, `Papers.arxiv_2607_00825.twoLucasMinimalOrbit`,
  `Papers.arxiv_2607_00825.fibFiveMinimalOrbit`,
  `Papers.arxiv_2607_00825.card_lucasMinimalOrbit`,
  `Papers.arxiv_2607_00825.card_twoLucasMinimalOrbit`,
  `Papers.arxiv_2607_00825.card_fibFiveMinimalOrbit`,
  `Papers.arxiv_2607_00825.mem_cyclotomicWeightSums_and_norm_eq_iff_mem_lucasMinimalOrbit`,
  `Papers.arxiv_2607_00825.mem_cyclotomicWeightSums_and_norm_eq_iff_mem_twoLucasMinimalOrbit`,
  `Papers.arxiv_2607_00825.mem_cyclotomicWeightSums_mul_five_and_norm_eq_iff`.
* `Papers.arxiv_2607_00825.minRootSumNorm_five_le_of_le_of_modEq`,
  `Papers.arxiv_2607_00825.minRootSumNorm_five_add_five_lt_iff`,
  `Papers.arxiv_2607_00825.minRootSumNorm_five_table_benchmarks`.

## Source correspondence

* `2605_minsums.tex`:
  * Abstract (lines 124–125): `minRootSumNorm_five_le_of_le_of_modEq`,
    `minRootSumNorm_five_add_five_lt_iff`.
  * Section 1 (lines 139, 419): `zero_mem_cyclotomicWeightSums_five_iff`,
    `cyclotomicWeightSums_five_subset_add_mul_five`.
  * ,  (lines 190–194, 618–621):
    `minReducedFifthNorm_ge_of_not_dvd`, `minRootSumNorm_five_of_not_dvd`.
  * ,  (lines 195–199, 875–886):
    `minReducedFifthNorm_mul_five_sq_ge`, `minRootSumNorm_five_mul_five_sq`,
    `minRootSumNorm_five_sq_of_dvd`.
  * Table 1 (, lines 202–217): `minRootSumNorm_five_table_benchmarks`.
  * Sections 3–4 (lines 622–640, 888–890): minimal-sum orbits `𝓜`, `𝓜'`, `𝓜''`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_00825

/-! ### Structural cyclotomic weight-sum properties -/

private lemma sum_zeta5_pow_fin_five : ∑ i : Fin 5, zeta5 ^ (i : ℕ) = 0 := by
  rw [Fin.sum_univ_five]
  simpa [add_assoc] using one_add_zeta5_geom

/-- Adding `5 * f` to the weight preserves all weight-`n` sums of fifth roots of unity via
`f` copies of `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`. -/
theorem cyclotomicWeightSums_five_subset_add_mul_five (n f : ℕ) :
    cyclotomicWeightSums 5 n ⊆ cyclotomicWeightSums 5 (n + 5 * f) := by
  intro s hs; rw [mem_cyclotomicWeightSums_iff] at hs ⊢; rcases hs with ⟨a, hsum, rfl⟩
  refine ⟨fun i ↦ a i + f, by simp [Finset.sum_add_distrib, hsum, mul_comm], ?_⟩
  simp_rw [← zeta5_def, Nat.cast_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_zeta5_pow_fin_five, mul_zero, add_zero]

/-- Zero occurs as a weight-`n` sum of fifth roots of unity if and only if `5 ∣ n`. -/
theorem zero_mem_cyclotomicWeightSums_five_iff {n : ℕ} :
    (0 : ℂ) ∈ cyclotomicWeightSums 5 n ↔ 5 ∣ n := by
  constructor
  · intro h0
    obtain ⟨h, -, f, hf5, hrot⟩ := exists_zeta5_pow_mul_mem_reducedFifthSums h0
    rw [mul_zero] at hrot
    exact ⟨f, by by_contra hne; exact zero_notMem_reducedFifthSums (by omega) hrot⟩
  · rintro ⟨f, rfl⟩; rw [mem_cyclotomicWeightSums_iff]
    refine ⟨fun _ ↦ f, by simp [mul_comm], ?_⟩
    simp_rw [← zeta5_def, ← Finset.mul_sum, sum_zeta5_pow_fin_five, mul_zero]

/-! ### Exact formulas for `σ_5(n)` -/

/-- For every `n ≥ 1` not divisible by `5`, the reduced minimal norm `σ_5^0(n)` is at least
`1 / φ^{κ(n)}`. -/
theorem minReducedFifthNorm_ge_of_not_dvd {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    1 / Real.goldenRatio ^ fifthLucasExp n ≤ minReducedFifthNorm n := by
  by_cases hlt : n < 58
  · exact minReducedFifthNorm_ge_of_lt_fifty_eight hn hlt h5
  · refine (le_minReducedFifthNorm_iff n).mpr fun s hs ↦ ?_
    rcases exists_lucas_asymptotic_interval_of_fifty_eight_le (not_lt.mp hlt) h5 with
      ⟨m, hm7, hmod, hlo, hhi, hexp⟩ | ⟨m, hm6, hmod, hlo, hhi, hexp⟩
    · exact hexp ▸ inv_goldenRatio_pow_le_norm_of_lucas_interval hm7 hlo hhi hmod hs
    · exact hexp ▸ inv_goldenRatio_pow_le_norm_of_two_mul_lucas_interval hm6 hlo hhi hmod hs

/-- For every `n ≥ 1` not divisible by `5`, `σ_5(n) = 1 / φ^{κ(n)}`. -/
theorem minRootSumNorm_five_of_not_dvd {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    minRootSumNorm 5 n = 1 / Real.goldenRatio ^ fifthLucasExp n :=
  minRootSumNorm_five_eq_of_forall_minReducedFifthNorm @minReducedFifthNorm_ge_of_not_dvd hn h5

private lemma greatestFib_eq_of_bounds {k m : ℕ} (hlo : Nat.fib m ≤ k)
    (hhi : k < Nat.fib (m + 1)) : Nat.greatestFib k = m := by
  refine le_antisymm ?_ (Nat.le_greatestFib.mpr hlo)
  by_contra hgt
  have := Nat.fib_mono (by omega : m + 1 ≤ Nat.greatestFib k)
  have := Nat.fib_greatestFib_le k
  omega

private lemma lt_fib_greatestFib_succ (k : ℕ) : k < Nat.fib (Nat.greatestFib k + 1) := by
  by_contra hge
  have hle := Nat.le_greatestFib.mpr (not_lt.mp hge)
  omega

/-- For every `k ≥ 1`, `√5 / φ^{2 ν(k) - 1} ≤ σ_5^0(5 k)²`, where `ν(k) = Nat.greatestFib k`. -/
theorem minReducedFifthNorm_mul_five_sq_ge {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib k - 1) ≤
      minReducedFifthNorm (5 * k) ^ 2 := by
  by_cases hlt : k < 13
  · exact minReducedFifthNorm_mul_five_sq_ge_of_lt_thirteen hk hlt
  · have hm7 : 7 ≤ Nat.greatestFib k :=
      Nat.le_greatestFib.mpr ((by decide : Nat.fib 7 = 13) ▸ not_lt.mp hlt)
    obtain ⟨s, hs, hnorm⟩ := exists_mem_reducedFifthSums_norm_eq (5 * k)
    exact hnorm ▸ sqrt_five_div_pow_le_norm_sq_of_fib_interval hm7 (Nat.fib_greatestFib_le k)
      (lt_fib_greatestFib_succ k) hs

/-- For every `k ≥ 1`, `σ_5(5 k)² = √5 / φ^{2 ν(k) - 1}`, where `ν(k) = Nat.greatestFib k`. -/
theorem minRootSumNorm_five_mul_five_sq {k : ℕ} (hk : 1 ≤ k) :
    minRootSumNorm 5 (5 * k) ^ 2 =
      Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib k - 1) :=
  minRootSumNorm_five_mul_five_sq_eq_of_forall_minReducedFifthNorm
    @minReducedFifthNorm_mul_five_sq_ge hk

/-- For every `k ≥ 1` and `n = 5 * k`, `σ_5(n)² = √5 / φ^{2 ν(k) - 1}`, where
`ν(k) = Nat.greatestFib k`. -/
theorem minRootSumNorm_five_sq_of_dvd {k n : ℕ} (hk : 1 ≤ k) (hn : n = 5 * k) :
    minRootSumNorm 5 n ^ 2 =
      Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib k - 1) :=
  hn ▸ minRootSumNorm_five_mul_five_sq hk

/-! ### Minimal-sum orbit sets and full characterizations -/

/-- The `5`-element phase orbit `𝓜 := {ζ^h (F_m + F_{m - 1} ζ² + F_{m - 1} ζ³) | 0 ≤ h < 5}`
of minimal-norm sums on `[L_m, 2 L_{m + 1})`. -/
noncomputable def lucasMinimalOrbit (m : ℕ) : Finset ℂ :=
  (Finset.range 5).image fun h ↦ zeta5 ^ h * lucasWitnessSum m

/-- Definitional formula for `rootsOfUnity.lucasMinimalOrbit`. -/
theorem lucasMinimalOrbit_def (m : ℕ) :
    lucasMinimalOrbit m = (Finset.range 5).image fun h ↦ zeta5 ^ h * lucasWitnessSum m := rfl

/-- Membership characterization for `rootsOfUnity.lucasMinimalOrbit`. -/
@[simp]
theorem mem_lucasMinimalOrbit_iff {m : ℕ} {s : ℂ} :
    s ∈ lucasMinimalOrbit m ↔ ∃ h < 5, zeta5 ^ h * lucasWitnessSum m = s := by
  rw [lucasMinimalOrbit_def]; simp only [Finset.mem_image, Finset.mem_range]

/-- The `5`-element phase orbit
`𝓜' := {ζ^h (F_{m + 1} ζ + F_{m - 1} ζ² + F_{m - 1} ζ³ + F_{m + 1} ζ⁴) | 0 ≤ h < 5}` of
minimal-norm sums on `[2 L_m, L_{m + 3})`. -/
noncomputable def twoLucasMinimalOrbit (m : ℕ) : Finset ℂ :=
  (Finset.range 5).image fun h ↦ zeta5 ^ h * twoLucasWitnessSum m

/-- Definitional formula for `rootsOfUnity.twoLucasMinimalOrbit`. -/
theorem twoLucasMinimalOrbit_def (m : ℕ) :
    twoLucasMinimalOrbit m = (Finset.range 5).image fun h ↦ zeta5 ^ h * twoLucasWitnessSum m := rfl

/-- Membership characterization for `rootsOfUnity.twoLucasMinimalOrbit`. -/
@[simp]
theorem mem_twoLucasMinimalOrbit_iff {m : ℕ} {s : ℂ} :
    s ∈ twoLucasMinimalOrbit m ↔ ∃ h < 5, zeta5 ^ h * twoLucasWitnessSum m = s := by
  rw [twoLucasMinimalOrbit_def]; simp only [Finset.mem_image, Finset.mem_range]

/-- The `5`-element phase orbit
`𝓜'' := {ζ^h (2 F_m ζ + F_{m - 2} ζ² + F_m ζ³ + F_{m + 1} ζ⁴) | 0 ≤ h < 5}` of minimal-norm
sums on `[5 F_m, 5 F_{m + 1})`. -/
noncomputable def fibFiveMinimalOrbit (m : ℕ) : Finset ℂ :=
  (Finset.range 5).image fun h ↦ zeta5 ^ h * fibFiveWitnessSum m

/-- Definitional formula for `rootsOfUnity.fibFiveMinimalOrbit`. -/
theorem fibFiveMinimalOrbit_def (m : ℕ) :
    fibFiveMinimalOrbit m = (Finset.range 5).image fun h ↦ zeta5 ^ h * fibFiveWitnessSum m := rfl

/-- Membership characterization for `rootsOfUnity.fibFiveMinimalOrbit`. -/
@[simp]
theorem mem_fibFiveMinimalOrbit_iff {m : ℕ} {s : ℂ} :
    s ∈ fibFiveMinimalOrbit m ↔ ∃ h < 5, zeta5 ^ h * fibFiveWitnessSum m = s := by
  rw [fibFiveMinimalOrbit_def]; simp only [Finset.mem_image, Finset.mem_range]

private lemma card_image_zeta5_pow_mul {w : ℂ} (hw : w ≠ 0) :
    ((Finset.range 5).image fun h ↦ zeta5 ^ h * w).card = 5 := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  exact isPrimitiveRoot_zeta5.pow_inj ha hb (mul_right_cancel₀ hw hab)

/-- For every `m ≥ 1`, `lucasMinimalOrbit m` has cardinality `5`. -/
theorem card_lucasMinimalOrbit {m : ℕ} (hm : 1 ≤ m) : (lucasMinimalOrbit m).card = 5 :=
  lucasMinimalOrbit_def m ▸ card_image_zeta5_pow_mul fun h0 ↦ by
    have hnorm := norm_lucasWitnessSum hm; rw [h0, norm_zero] at hnorm
    linarith [show (0 : ℝ) < 1 / Real.goldenRatio ^ (m - 1) by positivity [Real.goldenRatio_pos]]

/-- For every `m ≥ 1`, `twoLucasMinimalOrbit m` has cardinality `5`. -/
theorem card_twoLucasMinimalOrbit {m : ℕ} (hm : 1 ≤ m) : (twoLucasMinimalOrbit m).card = 5 :=
  twoLucasMinimalOrbit_def m ▸ card_image_zeta5_pow_mul fun h0 ↦ by
    have hnorm := norm_twoLucasWitnessSum hm; rw [h0, norm_zero] at hnorm
    linarith [show (0 : ℝ) < 1 / Real.goldenRatio ^ m by positivity [Real.goldenRatio_pos]]

/-- For every `m ≥ 2`, `fibFiveMinimalOrbit m` has cardinality `5`. -/
theorem card_fibFiveMinimalOrbit {m : ℕ} (hm : 2 ≤ m) : (fibFiveMinimalOrbit m).card = 5 :=
  fibFiveMinimalOrbit_def m ▸ card_image_zeta5_pow_mul fun h0 ↦ by
    have hnorm := norm_sq_fibFiveWitnessSum hm; rw [h0, norm_zero, zero_pow (by decide)] at hnorm
    linarith [show (0 : ℝ) < Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) by
      positivity [Real.goldenRatio_pos]]

private lemma norm_zeta5_pow_mul (j : ℕ) (s : ℂ) : ‖zeta5 ^ j * s‖ = ‖s‖ := by
  rw [norm_mul, norm_pow, zeta5_def, norm_stdPrimRoot, one_pow, one_mul]
private lemma lucas_three_eq : Nat.lucas 3 = 4 := by
  rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
private lemma lucas_four_eq : Nat.lucas 4 = 7 := by
  rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, lucas_three_eq]
private lemma lucas_five_eq : Nat.lucas 5 = 11 := by
  rw [show 5 = 3 + 2 from rfl, Nat.lucas_add_two, lucas_three_eq, lucas_four_eq]
private lemma not_dvd_five_of_modEq_lucas {m n : ℕ} (hmod : n ≡ Nat.lucas m [MOD 5]) :
    ¬ 5 ∣ n := fun hdvd ↦ by
  rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp hdvd] at hmod
  exact lucas_mod_five_ne_zero m hmod.symm
private lemma not_dvd_five_of_modEq_two_mul_lucas {m n : ℕ}
    (hmod : n ≡ 2 * Nat.lucas m [MOD 5]) : ¬ 5 ∣ n := fun hdvd ↦ by
  rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.mul_mod] at hmod
  have := lucas_mod_five_ne_zero m; have := Nat.mod_lt (Nat.lucas m) (by decide : 0 < 5); omega
private lemma two_mul_lucas_pred_mod_five_ne {m : ℕ} (hm : 1 ≤ m) :
    (2 * Nat.lucas (m - 1)) % 5 ≠ Nat.lucas m % 5 := by
  rw [Nat.mul_mod, lucas_mod_five (m - 1), lucas_mod_five m]
  have hsub : (m - 1) % 4 = (m % 4 + 3) % 4 := by omega
  rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h | h | h | h <;>
    simp [h, hsub]
private lemma lucas_succ_mod_five_ne_two_mul (m : ℕ) :
    Nat.lucas (m + 1) % 5 ≠ (2 * Nat.lucas m) % 5 := by
  rw [Nat.mul_mod, lucas_mod_five (m + 1), lucas_mod_five m]
  have hadd : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
  rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h | h | h | h <;>
    simp [h, hadd]

private lemma exists_pow_lt_five_eq_of_pow_mul_eq {j h : ℕ} {s w : ℂ} (hj : j < 5)
    (heq : zeta5 ^ j * s = zeta5 ^ h * w) : ∃ k < 5, zeta5 ^ k * w = s := by
  refine ⟨(h + (5 - j)) % 5, Nat.mod_lt _ (by decide), ?_⟩
  have h1 : zeta5 ^ ((h + (5 - j)) % 5) = zeta5 ^ (5 - j) * zeta5 ^ h := by
    rw [← pow_add]
    exact pow_eq_pow_of_modEq (by rw [Nat.ModEq]; omega) zeta5_pow_five
  rw [h1, mul_assoc, ← heq, ← mul_assoc, ← pow_add, show 5 - j + j = 5 by omega,
    zeta5_pow_five, one_mul]

private lemma exists_pow_lt_five_eq_star_of_pow_mul_eq {j h : ℕ} {s w : ℂ}
    (heq : star (zeta5 ^ j * s) = zeta5 ^ h * w) : ∃ k < 5, zeta5 ^ k * w = star s := by
  refine ⟨(j + h) % 5, Nat.mod_lt _ (by decide), ?_⟩
  have h1 : zeta5 ^ ((j + h) % 5) = zeta5 ^ j * zeta5 ^ h := by
    rw [← pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq (j + h) 5) zeta5_pow_five
  have hinv : zeta5 ^ j * star (zeta5 ^ j) = 1 := by
    rw [star_pow, conj_zeta5, ← pow_mul, ← pow_add, show j + 4 * j = 5 * j by ring,
      pow_mul, zeta5_pow_five, one_pow]
  rw [h1, mul_assoc, ← heq, star_mul']
  linear_combination (star s) * hinv

private lemma star_mem_cyclotomicWeightSums_five {n : ℕ} {s : ℂ}
    (hs : s ∈ cyclotomicWeightSums 5 n) : star s ∈ cyclotomicWeightSums 5 n := by
  rw [mem_cyclotomicWeightSums_iff] at hs ⊢
  rcases hs with ⟨a, hsum, rfl⟩
  refine ⟨![a 0, a 4, a 3, a 2, a 1], ?_, ?_⟩
  · rw [Fin.sum_univ_five] at hsum ⊢; change a 0 + a 4 + a 3 + a 2 + a 1 = n; omega
  · have hz2 : star (zeta5 ^ 2) = zeta5 ^ 3 := by
      rw [star_pow, conj_zeta5, ← pow_mul, show 4 * 2 = 5 + 3 from rfl, pow_add,
        zeta5_pow_five, one_mul]
    have hz3 : star (zeta5 ^ 3) = zeta5 ^ 2 := by rw [← hz2, star_star]
    have hz4 : star (zeta5 ^ 4) = zeta5 := by rw [← conj_zeta5, star_star]
    simp_rw [← zeta5_def]
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    change (a 0 : ℂ) * zeta5 ^ 0 + a 4 * zeta5 ^ 1 + a 3 * zeta5 ^ 2 + a 2 * zeta5 ^ 3 +
        a 1 * zeta5 ^ 4 =
      star ((a 0 : ℂ) * zeta5 ^ 0 + a 1 * zeta5 ^ 1 + a 2 * zeta5 ^ 2 + a 3 * zeta5 ^ 3 +
        a 4 * zeta5 ^ 4)
    simp only [pow_zero, mul_one, pow_one, star_add, star_mul', star_natCast, conj_zeta5, hz2,
      hz3, hz4]
    ring

private lemma reduced_exp_eq_of_mem_cyclotomicWeightSums_five {n : ℕ} {s : ℂ}
    (h5 : ¬ 5 ∣ n) (hs : s ∈ cyclotomicWeightSums 5 n)
    (hnorm : ‖s‖ = 1 / Real.goldenRatio ^ fifthLucasExp n) :
    ∃ j < 5, ∃ f : ℕ, 5 * f ≤ n ∧ ¬ 5 ∣ (n - 5 * f) ∧ 1 ≤ n - 5 * f ∧
      (n - 5 * f) ≡ n [MOD 5] ∧ fifthLucasExp (n - 5 * f) = fifthLucasExp n ∧
      zeta5 ^ j * s ∈ reducedFifthSums (n - 5 * f) ∧
      ‖zeta5 ^ j * s‖ = 1 / Real.goldenRatio ^ fifthLucasExp n := by
  obtain ⟨j, hj5, f, hf5, hrot⟩ := exists_zeta5_pow_mul_mem_reducedFifthSums hs
  have hn'5 : ¬ 5 ∣ n - 5 * f := fun hdvd ↦ h5 (by omega)
  have hn'1 : 1 ≤ n - 5 * f := Nat.pos_of_ne_zero fun h0 ↦ hn'5 (h0 ▸ dvd_zero 5)
  have hmod : n - 5 * f ≡ n [MOD 5] := by rw [Nat.ModEq]; omega
  have hκ_le : fifthLucasExp (n - 5 * f) ≤ fifthLucasExp n :=
    fifthLucasExp_le_of_le_of_modEq hn'1 hn'5 (Nat.sub_le n (5 * f)) hmod
  have hnorm' : ‖zeta5 ^ j * s‖ = 1 / Real.goldenRatio ^ fifthLucasExp n := by
    rw [norm_zeta5_pow_mul, hnorm]
  have hκ_ge : fifthLucasExp n ≤ fifthLucasExp (n - 5 * f) := by
    have hpow : Real.goldenRatio ^ fifthLucasExp n ≤
        Real.goldenRatio ^ fifthLucasExp (n - 5 * f) :=
      (one_div_le_one_div (pow_pos Real.goldenRatio_pos _)
        (pow_pos Real.goldenRatio_pos _)).mp
        (hnorm' ▸ (minReducedFifthNorm_ge_of_not_dvd hn'1 hn'5).trans
          (minReducedFifthNorm_le_of_mem hrot))
    by_contra hlt
    exact hpow.not_gt (pow_lt_pow_right₀ Real.one_lt_goldenRatio (not_le.mp hlt))
  exact ⟨j, hj5, f, hf5, hn'5, hn'1, hmod, le_antisymm hκ_le hκ_ge, hrot, hnorm'⟩

private lemma lucas_interval_of_reduced_exp {m n f : ℕ} (hm : 1 ≤ m) (hn'1 : 1 ≤ n - 5 * f)
    (hn'5 : ¬ 5 ∣ n - 5 * f) (hmod' : n - 5 * f ≡ Nat.lucas m [MOD 5])
    (hκ : fifthLucasExp (n - 5 * f) = m - 1) :
    Nat.lucas m ≤ n - 5 * f ∧ n - 5 * f < 2 * Nat.lucas (m + 1) := by
  rcases (fifthLucasExp_eq_iff hn'1 hn'5).mp hκ with ⟨_, h1, h2⟩ | ⟨hmod2, h1, h2⟩
  · exact ⟨by rwa [show m - 1 + 1 = m by omega] at h1,
      by rwa [show m - 1 + 2 = m + 1 by omega] at h2⟩
  · exfalso
    rcases eq_or_lt_of_le hm with rfl | _
    · rw [Nat.sub_self, Nat.lucas_zero] at h1; rw [Nat.zero_add, lucas_three_eq] at h2; omega
    · exact two_mul_lucas_pred_mod_five_ne hm (hmod2.symm.trans hmod')

/-- Full minimal-sum characterization on `[L_m, 2 L_{m + 1})` (`m ≥ 1`, `n ≡ L_m (mod 5)`):
`s ∈ Σ_5(n)` attains `σ_5(n)` if and only if `s ∈ lucasMinimalOrbit m`. -/
theorem mem_cyclotomicWeightSums_and_norm_eq_iff_mem_lucasMinimalOrbit {m n : ℕ} {s : ℂ}
    (hm : 1 ≤ m) (hmod : n ≡ Nat.lucas m [MOD 5]) (hlo : Nat.lucas m ≤ n)
    (hhi : n < 2 * Nat.lucas (m + 1)) :
    s ∈ cyclotomicWeightSums 5 n ∧ ‖s‖ = minRootSumNorm 5 n ↔ s ∈ lucasMinimalOrbit m := by
  have hn1 : 1 ≤ n := (Nat.one_le_lucas m).trans hlo
  have h5 : ¬ 5 ∣ n := not_dvd_five_of_modEq_lucas hmod
  have hexp : fifthLucasExp n = m - 1 := (fifthLucasExp_eq_iff hn1 h5).mpr (Or.inl ⟨by
    rwa [show m - 1 + 1 = m by omega], by rwa [show m - 1 + 1 = m by omega],
    by rwa [show m - 1 + 2 = m + 1 by omega]⟩)
  have hmin_eq : minRootSumNorm 5 n = 1 / Real.goldenRatio ^ (m - 1) := by
    rw [minRootSumNorm_five_of_not_dvd hn1 h5, hexp]
  constructor
  · rintro ⟨hs, hnorm⟩
    rw [minRootSumNorm_five_of_not_dvd hn1 h5] at hnorm
    obtain ⟨j, hj5, f, -, hn'5, hn'1, hmod_n', hκ_n', hrot, hnorm_s'⟩ :=
      reduced_exp_eq_of_mem_cyclotomicWeightSums_five h5 hs hnorm
    rw [hexp] at hκ_n' hnorm_s'
    have hmod' : n - 5 * f ≡ Nat.lucas m [MOD 5] := hmod_n'.trans hmod
    have ⟨hlo', hhi'⟩ := lucas_interval_of_reduced_exp hm hn'1 hn'5 hmod' hκ_n'
    have hred_eq : ∃ h < 5, zeta5 ^ j * s = zeta5 ^ h * lucasWitnessSum m := by
      by_cases hm7 : m < 7
      · obtain ⟨-, h, hh, hsw⟩ := eq_zeta5_pow_mul_of_lucas_interval_lt_seven hm hm7 hmod' hlo' hhi'
          hrot hnorm_s'.le
        exact ⟨h, hh, hsw.trans (by rw [← lucasWitnessSum_def])⟩
      · obtain ⟨-, h, hh, hsw⟩ := eq_zeta5_pow_mul_lucasWitnessSum_of_lucas_interval (not_lt.mp hm7)
          hlo' hhi' hmod' hrot hnorm_s'.le
        exact ⟨h, hh, hsw⟩
    rcases hred_eq with ⟨h, -, heq⟩
    exact mem_lucasMinimalOrbit_iff.mpr (exists_pow_lt_five_eq_of_pow_mul_eq hj5 heq)
  · intro hs
    rcases mem_lucasMinimalOrbit_iff.mp hs with ⟨h, -, rfl⟩
    refine ⟨?_, by rw [hmin_eq, norm_zeta5_pow_mul, norm_lucasWitnessSum hm]⟩
    obtain ⟨f, hf⟩ : 5 ∣ n - Nat.lucas m := by rw [Nat.ModEq] at hmod; omega
    have hmem := zeta5_pow_mul_mem_cyclotomicWeightSums (h := h + 4) (by omega : 5 * f ≤ n)
      ((by omega : n - 5 * f = Nat.lucas m).symm ▸
        zeta5_mul_lucasWitnessSum_mem_reducedFifthSums hm)
    have heq : zeta5 ^ (h + 4) * (zeta5 * lucasWitnessSum m) =
        zeta5 ^ h * lucasWitnessSum m := by
      calc zeta5 ^ (h + 4) * (zeta5 * lucasWitnessSum m)
          = zeta5 ^ h * zeta5 ^ 5 * lucasWitnessSum m := by ring
        _ = zeta5 ^ h * lucasWitnessSum m := by rw [zeta5_pow_five, mul_one]
    exact heq ▸ hmem

/-- Full minimal-sum characterization on `[2 L_m, L_{m + 3})` (`m ≥ 1`, `n ≡ 2 L_m (mod 5)`):
`s ∈ Σ_5(n)` attains `σ_5(n)` if and only if `s ∈ twoLucasMinimalOrbit m`. -/
theorem mem_cyclotomicWeightSums_and_norm_eq_iff_mem_twoLucasMinimalOrbit {m n : ℕ} {s : ℂ}
    (hm : 1 ≤ m) (hmod : n ≡ 2 * Nat.lucas m [MOD 5]) (hlo : 2 * Nat.lucas m ≤ n)
    (hhi : n < Nat.lucas (m + 3)) :
    s ∈ cyclotomicWeightSums 5 n ∧ ‖s‖ = minRootSumNorm 5 n ↔ s ∈ twoLucasMinimalOrbit m := by
  have hn1 : 1 ≤ n := (Nat.one_le_lucas m).trans (by omega)
  have h5 : ¬ 5 ∣ n := not_dvd_five_of_modEq_two_mul_lucas hmod
  have hexp : fifthLucasExp n = m := (fifthLucasExp_eq_iff hn1 h5).mpr (Or.inr ⟨hmod, hlo, hhi⟩)
  have hmin_eq : minRootSumNorm 5 n = 1 / Real.goldenRatio ^ m := by
    rw [minRootSumNorm_five_of_not_dvd hn1 h5, hexp]
  constructor
  · rintro ⟨hs, hnorm⟩
    rw [minRootSumNorm_five_of_not_dvd hn1 h5] at hnorm
    obtain ⟨j, hj5, f, -, hn'5, hn'1, hmod_n', hκ_n', hrot, hnorm_s'⟩ :=
      reduced_exp_eq_of_mem_cyclotomicWeightSums_five h5 hs hnorm
    rw [hexp] at hκ_n' hnorm_s'
    have hmod' : n - 5 * f ≡ 2 * Nat.lucas m [MOD 5] := hmod_n'.trans hmod
    have ⟨hlo', hhi'⟩ : 2 * Nat.lucas m ≤ n - 5 * f ∧ n - 5 * f < Nat.lucas (m + 3) := by
      rcases (fifthLucasExp_eq_iff hn'1 hn'5).mp hκ_n' with ⟨hmod1, _, _⟩ | ⟨_, h1, h2⟩
      · exact False.elim (lucas_succ_mod_five_ne_two_mul m (hmod1.symm.trans hmod'))
      · exact ⟨h1, h2⟩
    have hred_eq : ∃ h < 5, zeta5 ^ j * s = zeta5 ^ h * twoLucasWitnessSum m := by
      by_cases hm6 : m < 6
      · obtain ⟨-, h, hh, hsw⟩ := eq_zeta5_pow_mul_of_two_mul_lucas_interval_lt_six hm hm6 hmod'
          hlo' hhi' hrot hnorm_s'.le
        exact ⟨h, hh, hsw.trans (by rw [← twoLucasWitnessSum_def])⟩
      · obtain ⟨-, hsw⟩ := (norm_eq_inv_goldenRatio_pow_iff_of_two_mul_lucas_interval
          (not_lt.mp hm6) hlo' hhi' hmod' hrot).mp hnorm_s'
        exact ⟨0, by decide, hsw.trans (by rw [← twoLucasWitnessSum_def, pow_zero, one_mul])⟩
    rcases hred_eq with ⟨h, -, heq⟩
    exact mem_twoLucasMinimalOrbit_iff.mpr (exists_pow_lt_five_eq_of_pow_mul_eq hj5 heq)
  · intro hs
    rcases mem_twoLucasMinimalOrbit_iff.mp hs with ⟨h, -, rfl⟩
    refine ⟨?_, by rw [hmin_eq, norm_zeta5_pow_mul, norm_twoLucasWitnessSum hm]⟩
    obtain ⟨f, hf⟩ : 5 ∣ n - 2 * Nat.lucas m := by rw [Nat.ModEq] at hmod; omega
    exact zeta5_pow_mul_mem_cyclotomicWeightSums (h := h) (by omega : 5 * f ≤ n)
      ((by omega : n - 5 * f = 2 * Nat.lucas m).symm ▸ twoLucasWitnessSum_mem_reducedFifthSums hm)

/-- Full minimal-sum characterization for multiples of `5` (`m ≥ 2`, `F_m ≤ k < F_{m + 1}`):
a non-vanishing `s ∈ Σ_5(5 k)` attains `σ_5(5 k)` if and only if `s ∈ fibFiveMinimalOrbit m`
or `star s ∈ fibFiveMinimalOrbit m`. -/
theorem mem_cyclotomicWeightSums_mul_five_and_norm_eq_iff {m k : ℕ} {s : ℂ} (hm : 2 ≤ m)
    (hlo : Nat.fib m ≤ k) (hhi : k < Nat.fib (m + 1)) :
    s ∈ cyclotomicWeightSums 5 (5 * k) ∧ s ≠ 0 ∧ ‖s‖ = minRootSumNorm 5 (5 * k) ↔
      s ∈ fibFiveMinimalOrbit m ∨ star s ∈ fibFiveMinimalOrbit m := by
  have hk1 : 1 ≤ k := Nat.lt_of_lt_of_le (Nat.fib_pos.mpr (by omega)) hlo
  have hnu : Nat.greatestFib k = m := greatestFib_eq_of_bounds hlo hhi
  have hmin_nn : 0 ≤ minRootSumNorm 5 (5 * k) :=
    (le_minRootSumNorm_iff (by decide) (by omega)).mpr fun t _ _ ↦ norm_nonneg t
  have hmin_sq : minRootSumNorm 5 (5 * k) ^ 2 =
      Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) := by
    rw [minRootSumNorm_five_mul_five_sq hk1, hnu]
  constructor
  · rintro ⟨hs, hs0, hnorm⟩
    obtain ⟨j, hj5, f, hf5, hrot⟩ := exists_zeta5_pow_mul_mem_reducedFifthSums hs
    rw [show 5 * k - 5 * f = 5 * (k - f) by omega] at hrot
    have hs'_nz : zeta5 ^ j * s ≠ 0 := fun h0 ↦ hs0 <| by
      have hns : ‖zeta5 ^ j * s‖ = 0 := by rw [h0, norm_zero]
      rw [norm_zeta5_pow_mul, norm_eq_zero] at hns; exact hns
    have hk'1 : 1 ≤ k - f := by
      by_contra h0
      rw [show k - f = 0 by omega, mul_zero, mem_reducedFifthSums_iff] at hrot
      rcases hrot with ⟨a₁, a₂, a₃, a₄, hsum, heq⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by omega
      simp only [CharP.cast_eq_zero, zero_mul, add_zero] at heq; exact hs'_nz heq.symm
    have hnorm_sq : ‖zeta5 ^ j * s‖ ^ 2 = Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) := by
      rw [norm_zeta5_pow_mul, hnorm, hmin_sq]
    have hnu' : Nat.greatestFib (k - f) = m := by
      refine le_antisymm (hnu ▸ (isGreatest_greatestFib k).2
        ((isGreatest_greatestFib (k - f)).1.trans (Nat.sub_le k f))) ?_
      have hlb : Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib (k - f) - 1) ≤
          Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) :=
        hnorm_sq ▸ (minReducedFifthNorm_mul_five_sq_ge hk'1).trans
          (pow_le_pow_left₀ ((le_minReducedFifthNorm_iff _).mpr fun t _ ↦ norm_nonneg t)
            (minReducedFifthNorm_le_of_mem hrot) 2)
      rw [div_le_div_iff₀ (pow_pos Real.goldenRatio_pos _) (pow_pos Real.goldenRatio_pos _),
        mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num))] at hlb
      by_contra hlt
      exact (pow_lt_pow_right₀ Real.one_lt_goldenRatio (by omega :
        2 * Nat.greatestFib (k - f) - 1 < 2 * m - 1)).not_ge hlb
    have hlo' : Nat.fib m ≤ k - f := hnu' ▸ Nat.fib_greatestFib_le (k - f)
    have hhi' : k - f < Nat.fib (m + 1) := hnu' ▸ lt_fib_greatestFib_succ (k - f)
    have hcases : (∃ h < 5, zeta5 ^ j * s = zeta5 ^ h * fibFiveWitnessSum m) ∨
        (∃ h < 5, star (zeta5 ^ j * s) = zeta5 ^ h * fibFiveWitnessSum m) := by
      by_cases hm7 : m < 7
      · obtain ⟨-, h, hh, hs_eq | hs_star⟩ :=
          eq_zeta5_pow_mul_or_conj_of_fib_interval_lt_seven hm hm7 hlo' hhi' hrot hnorm_sq.le
        · exact Or.inl ⟨h, hh, hs_eq.trans (by rw [← fibFiveWitnessSum_def])⟩
        · exact Or.inr ⟨h, hh, (congrArg star hs_star).trans
            (by rw [star_star, ← fibFiveWitnessSum_def])⟩
      · obtain ⟨-, hs_eq | hs_star⟩ := (norm_sq_eq_sqrt_five_div_pow_iff_of_fib_interval
          (not_lt.mp hm7) hlo' hhi' hrot).mp hnorm_sq
        · exact Or.inl ⟨0, by decide, hs_eq.trans (by rw [pow_zero, one_mul])⟩
        · exact Or.inr ⟨0, by decide, hs_star.trans (by rw [pow_zero, one_mul])⟩
    rcases hcases with ⟨h, -, heq⟩ | ⟨h, -, heq⟩
    · exact Or.inl (mem_fibFiveMinimalOrbit_iff.mpr (exists_pow_lt_five_eq_of_pow_mul_eq hj5 heq))
    · exact Or.inr (mem_fibFiveMinimalOrbit_iff.mpr (exists_pow_lt_five_eq_star_of_pow_mul_eq heq))
  · have hmem_orb : ∀ {t : ℂ}, t ∈ fibFiveMinimalOrbit m →
        t ∈ cyclotomicWeightSums 5 (5 * k) ∧ t ≠ 0 ∧ ‖t‖ = minRootSumNorm 5 (5 * k) := by
      intro t ht
      rcases mem_fibFiveMinimalOrbit_iff.mp ht with ⟨h, -, rfl⟩
      have hmem := zeta5_pow_mul_mem_cyclotomicWeightSums (h := h)
        (by omega : 5 * (k - Nat.fib m) ≤ 5 * k)
        ((by omega : 5 * k - 5 * (k - Nat.fib m) = 5 * Nat.fib m).symm ▸
          fibFiveWitnessSum_mem_reducedFifthSums hm)
      have hnorm_sq : ‖zeta5 ^ h * fibFiveWitnessSum m‖ ^ 2 = minRootSumNorm 5 (5 * k) ^ 2 := by
        rw [norm_zeta5_pow_mul, norm_sq_fibFiveWitnessSum hm, hmin_sq]
      refine ⟨hmem, fun h0 ↦ ?_,
        by nlinarith [norm_nonneg (zeta5 ^ h * fibFiveWitnessSum m), hmin_nn]⟩
      rw [h0, norm_zero, zero_pow (by decide)] at hnorm_sq
      linarith [show (0 : ℝ) < Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) by
        positivity [Real.goldenRatio_pos]]
    exact fun h ↦ h.elim hmem_orb fun hs ↦
      let ⟨hmem, hne, hnorm⟩ := hmem_orb hs
      ⟨by simpa only [star_star] using star_mem_cyclotomicWeightSums_five hmem,
        fun h0 ↦ hne (by rw [h0, star_zero]), by rwa [← norm_star s]⟩

/-! ### Congruence-class monotonicity, jump characterization, and benchmarks -/

/-- The minimal nonzero norm `σ_5(n)` is monotone non-increasing along each congruence class
modulo `5`. -/
theorem minRootSumNorm_five_le_of_le_of_modEq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hmod : m ≡ n [MOD 5]) : minRootSumNorm 5 n ≤ minRootSumNorm 5 m := by
  obtain ⟨s, hs, hs0, hnorm⟩ := exists_mem_cyclotomicWeightSums_norm_eq (by decide : 1 ≤ 5) hm
  obtain ⟨f, hf⟩ : 5 ∣ n - m := by rw [Nat.ModEq] at hmod; omega
  rw [← hnorm, show n = m + 5 * f by omega]
  exact minRootSumNorm_le_of_mem (cyclotomicWeightSums_five_subset_add_mul_five m f hs) hs0

private lemma fifthLucasExp_lt_add_five_iff {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    fifthLucasExp n < fifthLucasExp (n + 5) ↔
      (∃ m, n + 5 = 5 * Nat.fib m) ∨ (∃ m, n + 5 = Nat.lucas m) ∨
        (∃ m, n + 5 = 2 * Nat.lucas m) := by
  have h5' : ¬ 5 ∣ n + 5 := fun ⟨q, hq⟩ ↦ h5 ⟨q - 1, by omega⟩
  have hn5 : 1 ≤ n + 5 := by omega
  have hmod_n : n ≡ n + 5 [MOD 5] := by rw [Nat.ModEq]; omega
  have hexp_le := fifthLucasExp_le_of_le_of_modEq hn h5 (Nat.le_add_right n 5) hmod_n
  constructor
  · intro hlt
    rcases exists_lucas_interval_of_not_dvd_five hn5 h5' with
      ⟨m, _, hmod, hlo, _, hexp⟩ | ⟨m, _, hmod, hlo, _, hexp⟩
    · refine Or.inr (Or.inl ⟨m, ?_⟩); by_contra hne
      have hlo_n : Nat.lucas m ≤ n := by by_contra hlt_n; rw [Nat.ModEq] at hmod; omega
      have hexp_n : fifthLucasExp n = m - 1 := (fifthLucasExp_eq_iff hn h5).mpr
        (Or.inl ⟨by rw [show m - 1 + 1 = m by omega]; exact hmod_n.trans hmod,
          by rwa [show m - 1 + 1 = m by omega], by rw [show m - 1 + 2 = m + 1 by omega]; omega⟩)
      omega
    · refine Or.inr (Or.inr ⟨m, ?_⟩); by_contra hne
      have hlo_n : 2 * Nat.lucas m ≤ n := by by_contra hlt_n; rw [Nat.ModEq] at hmod; omega
      have hexp_n : fifthLucasExp n = m :=
        (fifthLucasExp_eq_iff hn h5).mpr (Or.inr ⟨hmod_n.trans hmod, hlo_n, by omega⟩)
      omega
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩)
    · exact False.elim (h5' ⟨Nat.fib j, hj⟩)
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.lucas_zero] at hj; omega
      have hlt_luc : Nat.lucas j < 2 * Nat.lucas (j + 1) := by
        have := Nat.lucas_strictMonoOn hj1 (by simp : (j + 1) ∈ Set.Ici 1) (by omega); omega
      have hexp5 : fifthLucasExp (n + 5) = j - 1 := (fifthLucasExp_eq_iff hn5 h5').mpr
        (Or.inl ⟨by rw [show j - 1 + 1 = j by omega, hj],
          by rw [show j - 1 + 1 = j by omega, hj],
          by rw [show j - 1 + 2 = j + 1 by omega, hj]; exact hlt_luc⟩)
      have hne_exp : fifthLucasExp n ≠ j - 1 := fun heq ↦ by
        rcases (fifthLucasExp_eq_iff hn h5).mp heq with ⟨_, h1, _⟩ | ⟨hmod2, _, _⟩
        · rw [show j - 1 + 1 = j by omega] at h1; omega
        · rcases eq_or_lt_of_le hj1 with rfl | _
          · rw [Nat.lucas_one] at hj; omega
          · exact two_mul_lucas_pred_mod_five_ne hj1
              (hmod2.symm.trans (hmod_n.trans (hj ▸ Nat.ModEq.rfl)))
      omega
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.lucas_zero] at hj; omega
      have hlt_luc : 2 * Nat.lucas j < Nat.lucas (j + 3) := by
        have h1 := Nat.lucas_add_two (j + 1)
        rw [show j + 1 + 2 = j + 3 by rfl, show j + 1 + 1 = j + 2 by rfl] at h1
        have h2 := Nat.lucas_add_two j
        have h3 := Nat.lucas_strictMonoOn hj1 (by simp : (j + 1) ∈ Set.Ici 1) (by omega); omega
      have hexp5 : fifthLucasExp (n + 5) = j := (fifthLucasExp_eq_iff hn5 h5').mpr
        (Or.inr ⟨hj ▸ Nat.ModEq.rfl, hj ▸ le_rfl, hj ▸ hlt_luc⟩)
      have hne_exp : fifthLucasExp n ≠ j := fun heq ↦ by
        rcases (fifthLucasExp_eq_iff hn h5).mp heq with ⟨hmod1, _, _⟩ | ⟨_, h1, _⟩
        · exact lucas_succ_mod_five_ne_two_mul j
            (hmod1.symm.trans (hmod_n.trans (hj ▸ Nat.ModEq.rfl)))
        · omega
      omega

/-- Strict decrease (`σ_5(n + 5) < σ_5(n)`) occurs along each congruence class modulo `5` if and
only if `n + 5` equals `5 * F_m`, `L_m`, or `2 * L_m` for some `m : ℕ`. -/
theorem minRootSumNorm_five_add_five_lt_iff {n : ℕ} (hn : 1 ≤ n) :
    minRootSumNorm 5 (n + 5) < minRootSumNorm 5 n ↔
      (∃ m, n + 5 = 5 * Nat.fib m) ∨ (∃ m, n + 5 = Nat.lucas m) ∨
        (∃ m, n + 5 = 2 * Nat.lucas m) := by
  by_cases h5 : 5 ∣ n
  · rcases h5 with ⟨k, rfl⟩; have hk : 1 ≤ k := by omega
    have hnn1 : 0 ≤ minRootSumNorm 5 (5 * (k + 1)) :=
      (le_minRootSumNorm_iff (by decide) (by omega)).mpr fun s _ _ ↦ norm_nonneg s
    have hnn2 : 0 ≤ minRootSumNorm 5 (5 * k) :=
      (le_minRootSumNorm_iff (by decide) (by omega)).mpr fun s _ _ ↦ norm_nonneg s
    have hsq_iff : minRootSumNorm 5 (5 * k + 5) < minRootSumNorm 5 (5 * k) ↔
        Nat.greatestFib k < Nat.greatestFib (k + 1) := by
      have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have h2k := two_le_greatestFib hk
      have h2k1 := two_le_greatestFib (show 1 ≤ k + 1 by omega)
      rw [show 5 * k + 5 = 5 * (k + 1) by omega]
      have hlt_pow : Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib (k + 1) - 1) <
          Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib k - 1) ↔
          Nat.greatestFib k < Nat.greatestFib (k + 1) := by
        rw [div_lt_div_iff₀ (pow_pos Real.goldenRatio_pos _) (pow_pos Real.goldenRatio_pos _),
          mul_lt_mul_iff_right₀ hs5, pow_lt_pow_iff_right₀ Real.one_lt_goldenRatio]; omega
      rw [← hlt_pow, ← minRootSumNorm_five_mul_five_sq (by omega : 1 ≤ k + 1),
        ← minRootSumNorm_five_mul_five_sq hk]
      exact ⟨fun h ↦ pow_lt_pow_left₀ h hnn1 (by decide), fun h ↦ lt_of_pow_lt_pow_left₀ 2 hnn2 h⟩
    refine hsq_iff.trans ⟨fun hlt ↦ Or.inl ⟨Nat.greatestFib (k + 1), ?_⟩, ?_⟩
    · have := Nat.fib_greatestFib_le (k + 1)
      have hnot : ¬ Nat.fib (Nat.greatestFib (k + 1)) ≤ k :=
        fun hle' ↦ (Nat.le_greatestFib.mpr hle').not_gt hlt
      omega
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩)
      · have := Nat.le_greatestFib.mpr (by omega : Nat.fib m ≤ k + 1); by_contra hge
        have := Nat.fib_mono (by omega : m ≤ Nat.greatestFib k)
        have := Nat.fib_greatestFib_le k; omega
      · exact False.elim
          (lucas_mod_five_ne_zero m (Nat.dvd_iff_mod_eq_zero.mp ⟨k + 1, by omega⟩))
      · have h0 : (2 * Nat.lucas m) % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨k + 1, by omega⟩
        rw [Nat.mul_mod] at h0; have := lucas_mod_five_ne_zero m
        have := Nat.mod_lt (Nat.lucas m) (by decide : 0 < 5); omega
  · have h5' : ¬ 5 ∣ n + 5 := fun ⟨q, hq⟩ ↦ h5 ⟨q - 1, by omega⟩
    rw [minRootSumNorm_five_of_not_dvd (by omega) h5', minRootSumNorm_five_of_not_dvd hn h5,
      one_div_lt_one_div (pow_pos Real.goldenRatio_pos _) (pow_pos Real.goldenRatio_pos _),
      pow_lt_pow_iff_right₀ Real.one_lt_goldenRatio]
    exact fifthLucasExp_lt_add_five_iff hn h5

/-- Concrete evaluations of `σ_5(n)` across all congruence classes modulo `5`
(`n ∈ {1, 2, 3, 4, 5, 6, 7, 10}`). -/
theorem minRootSumNorm_five_table_benchmarks :
    minRootSumNorm 5 1 = 1 ∧ minRootSumNorm 5 2 = 1 / Real.goldenRatio ∧
      minRootSumNorm 5 3 = 1 / Real.goldenRatio ∧
      minRootSumNorm 5 4 = 1 / Real.goldenRatio ^ 2 ∧
      minRootSumNorm 5 5 ^ 2 = Real.sqrt 5 / Real.goldenRatio ^ 3 ∧
      minRootSumNorm 5 6 = 1 / Real.goldenRatio ^ 2 ∧
      minRootSumNorm 5 7 = 1 / Real.goldenRatio ^ 3 ∧
      minRootSumNorm 5 10 ^ 2 = Real.sqrt 5 / Real.goldenRatio ^ 5 := by
  have hL : ∀ {n e}, 1 ≤ n → ¬ 5 ∣ n → (fifthLucasExp n = e ↔
      (n ≡ Nat.lucas (e + 1) [MOD 5] ∧ Nat.lucas (e + 1) ≤ n ∧ n < 2 * Nat.lucas (e + 2)) ∨
        (n ≡ 2 * Nat.lucas e [MOD 5] ∧ 2 * Nat.lucas e ≤ n ∧ n < Nat.lucas (e + 3))) :=
    fun hn h5 ↦ fifthLucasExp_eq_iff hn h5
  have h1 : fifthLucasExp 1 = 0 := (hL (by decide) (by decide)).mpr
    (Or.inl ⟨by rw [Nat.lucas_one], by rw [Nat.lucas_one], by rw [Nat.lucas_two]; decide⟩)
  have h2 : fifthLucasExp 2 = 1 := (hL (by decide) (by decide)).mpr
    (Or.inr ⟨by rw [Nat.lucas_one], by rw [Nat.lucas_one], by rw [lucas_four_eq]; decide⟩)
  have h3 : fifthLucasExp 3 = 1 := (hL (by decide) (by decide)).mpr
    (Or.inl ⟨by rw [Nat.lucas_two], by rw [Nat.lucas_two], by rw [lucas_three_eq]; decide⟩)
  have h4 : fifthLucasExp 4 = 2 := (hL (by decide) (by decide)).mpr
    (Or.inl ⟨by rw [lucas_three_eq], by rw [lucas_three_eq], by rw [lucas_four_eq]; decide⟩)
  have h6 : fifthLucasExp 6 = 2 := (hL (by decide) (by decide)).mpr
    (Or.inr ⟨by rw [Nat.lucas_two], by rw [Nat.lucas_two], by rw [lucas_five_eq]; decide⟩)
  have h7 : fifthLucasExp 7 = 3 := (hL (by decide) (by decide)).mpr
    (Or.inl ⟨by rw [lucas_four_eq], by rw [lucas_four_eq], by rw [lucas_five_eq]; decide⟩)
  rw [minRootSumNorm_five_of_not_dvd (by decide) (by decide), h1, pow_zero, div_one,
    minRootSumNorm_five_of_not_dvd (by decide) (by decide), h2, pow_one,
    minRootSumNorm_five_of_not_dvd (by decide) (by decide), h3, pow_one,
    minRootSumNorm_five_of_not_dvd (by decide) (by decide), h4,
    minRootSumNorm_five_sq_of_dvd (k := 1) (by decide) (by decide),
    greatestFib_eq_of_bounds (m := 2) (by decide) (by decide),
    minRootSumNorm_five_of_not_dvd (by decide) (by decide), h6,
    minRootSumNorm_five_of_not_dvd (by decide) (by decide), h7,
    minRootSumNorm_five_sq_of_dvd (k := 2) (by decide) (by decide),
    greatestFib_eq_of_bounds (m := 3) (by decide) (by decide)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Papers.arxiv_2607_00825
