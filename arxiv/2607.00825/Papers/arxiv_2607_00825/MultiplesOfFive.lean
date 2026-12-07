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
# Minimal Sums of Fifth Roots of Unity at Multiples of Five

This module formalizes the analytic and Diophantine arguments from Section 4 of Akihiro Munemasa
and Guillermo Núñez Ponasso, *The Minimal Absolute Value of Sums of Fifth Roots of Unity*
(`arXiv:2607.00825v2`), establishing the upper bound, reduction to reduced fifth-root sums, and
asymptotic lower bound and extremal characterization for weights `n = 5 * k`:

1. **Fibonacci witness sums and general upper bound**: defines `fibFiveWitnessSum`
   (`2 F_m ζ + F_{m - 2} ζ² + F_m ζ³ + F_{m + 1} ζ⁴`), proves its membership in
   `reducedFifthSums (5 * F_m)` and exact squared norm `√5 / φ^{2m - 1}`, and deduces
   `σ_5(5k)² ≤ √5 / φ^{2 ν(k) - 1}` together with the reduction from `σ_5(5k)` to `σ_5^0(5k)`.
2. **Rounding intervals and Ostrowski elimination for `α = φ + 2`**: proves that `5 F_m ≤ n ≤
   5 F_{m + 1} - 5` places `round (n / α)` in `[L_{m - 1}, L_m)`, and uses Fibonacci Ostrowski
   representations to show that for `7 ≤ m`, `b = L_{m - 1}` is the unique integer in
   `[L_{m - 1}, L_m)` with `round (b * α) ≡ 0 (mod 5)` and `‖b α‖² ≤ 4 √5 / φ^{2m - 3}`.
3. **Extremal norm bound at `b = L_{m - 1}` and asymptotic interval theorem**: proves that for
   `5 ≤ m`, reduced sums of weight `5 F_m` with `a₂ + a₃ = L_{m - 1}` satisfy
   `√5 / φ^{2m - 1} ≤ ‖s‖²` with equality solely at `fibFiveWitnessSum m` and its conjugate, and
   combines all ingredients for `7 ≤ m` and `F_m ≤ k < F_{m + 1}` (`n = 5k ≥ 65`).

## Main declarations

* `Papers.arxiv_2607_00825.fibFiveWitnessSum`,
  `Papers.arxiv_2607_00825.fibFiveWitnessSum_def`,
  `Papers.arxiv_2607_00825.fibFiveWitnessSum_mem_reducedFifthSums`,
  `Papers.arxiv_2607_00825.norm_sq_fibFiveWitnessSum`: the reduced witness sum at weight `5 F_m`
  and its squared norm `√5 / φ^{2m - 1}`.
* `Papers.arxiv_2607_00825.minRootSumNorm_five_mul_five_sq_le`: general upper bound
  `minRootSumNorm 5 (5 * k) ^ 2 ≤ √5 / φ^{2 ν(k) - 1}` for `1 ≤ k`.
* `Papers.arxiv_2607_00825.minRootSumNorm_five_mul_five_sq_eq_of_forall_minReducedFifthNorm`:
  reduction of the exact formula for `minRootSumNorm 5 (5 * k) ^ 2` to lower bounds on
  `minReducedFifthNorm (5 * k)`.
* `Papers.arxiv_2607_00825.lucas_pred_le_round_div_goldenShift_lt_lucas`: Lucas-interval bounds on
  `round (n / α)` for `5 F_m ≤ n ≤ 5 F_{m + 1} - 5`.
* `Papers.arxiv_2607_00825.eq_lucas_pred_of_distInt_mul_goldenShift_sq_le`: Ostrowski uniqueness
  forcing `b = L_{m - 1}` on `[L_{m - 1}, L_m)` for `7 ≤ m`.
* `Papers.arxiv_2607_00825.sqrt_five_div_pow_le_norm_sq_of_add_eq_lucas_pred`,
  `Papers.arxiv_2607_00825.norm_sq_eq_sqrt_five_div_pow_iff_of_add_eq_lucas_pred`: sharp lower
  bound and equality characterization when `a₁ + a₂ + a₃ + a₄ = 5 F_m` and `a₂ + a₃ = L_{m - 1}`
  (`5 ≤ m`).
* `Papers.arxiv_2607_00825.sqrt_five_div_pow_le_norm_sq_of_fib_interval`,
  `Papers.arxiv_2607_00825.norm_sq_eq_sqrt_five_div_pow_iff_of_fib_interval`: asymptotic lower
  bound and equality characterization for `s ∈ reducedFifthSums (5 * k)` with `7 ≤ m` and
  `F_m ≤ k < F_{m+1}`.

## Source correspondence

* `arXiv:2607.00825v2`, Section 4 (, lines 642–886):
  *  (lines 647–680): `fibFiveWitnessSum`, `fibFiveWitnessSum_def`,
    `fibFiveWitnessSum_mem_reducedFifthSums`, `norm_sq_fibFiveWitnessSum`,
    `minRootSumNorm_five_mul_five_sq_le`.
  *  (lines 682–689):
    `minRootSumNorm_five_mul_five_sq_eq_of_forall_minReducedFifthNorm`.
  *  (lines 775–786): `lucas_pred_le_round_div_goldenShift_lt_lucas`.
  *  (lines 799–809): `eq_lucas_pred_of_distInt_mul_goldenShift_sq_le`.
  *  (lines 819–873): `sqrt_five_div_pow_le_norm_sq_of_add_eq_lucas_pred`,
    `norm_sq_eq_sqrt_five_div_pow_iff_of_add_eq_lucas_pred`.
  * Proof of  for `7 ≤ m` (lines 880–886):
    `sqrt_five_div_pow_le_norm_sq_of_fib_interval`,
    `norm_sq_eq_sqrt_five_div_pow_iff_of_fib_interval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_00825

/-! ### Golden-Ratio and Fibonacci–Lucas Auxiliary Identities -/

private lemma two_mul_goldenRatio_sub_one_eq_sqrt_five :
    2 * Real.goldenRatio - 1 = Real.sqrt 5 := by
  have hpos : 0 ≤ 2 * Real.goldenRatio - 1 := by linarith [Real.one_lt_goldenRatio]
  have hsq : (2 * Real.goldenRatio - 1) ^ 2 = 5 := by nlinarith [Real.goldenRatio_sq]
  exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) hpos).mpr hsq.symm).symm

private lemma goldenRatio_add_two_eq_sqrt_five_mul :
    Real.goldenRatio + 2 = Real.sqrt 5 * Real.goldenRatio := by
  rw [← two_mul_goldenRatio_sub_one_eq_sqrt_five]; nlinarith [Real.goldenRatio_sq]

private lemma sqrt_five_lt_goldenRatio_sq : Real.sqrt 5 < Real.goldenRatio ^ 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : 5 < (Real.goldenRatio ^ 2) ^ 2 := by
    nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]
  nlinarith [Real.sqrt_nonneg 5, sq_nonneg Real.goldenRatio]

private lemma four_mul_sqrt_five_lt_goldenRatio_pow_five :
    4 * Real.sqrt 5 < Real.goldenRatio ^ 5 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h5 : Real.goldenRatio ^ 5 = 5 * Real.goldenRatio + 3 := by
    calc Real.goldenRatio ^ 5 = (Real.goldenRatio ^ 2) ^ 2 * Real.goldenRatio := by ring
      _ = (Real.goldenRatio + 1) ^ 2 * Real.goldenRatio := by rw [hsq]
      _ = 5 * Real.goldenRatio + 3 := by nlinarith [hsq]
  have hsq45 : (3 * Real.sqrt 5) ^ 2 = 45 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3sqrt : 3 * Real.sqrt 5 < 11 := by nlinarith [Real.sqrt_nonneg 5]
  linarith [two_mul_goldenRatio_sub_one_eq_sqrt_five]

private lemma norm_le_inv_goldenRatio_pow {z : ℂ} {m d : ℕ} (hd : 2 * d + 3 ≤ 2 * m)
    (hle : ‖z‖ ^ 2 ≤ Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1)) :
    ‖z‖ ≤ 1 / Real.goldenRatio ^ d := by
  have hsq_lt : ‖z‖ ^ 2 < (1 / Real.goldenRatio ^ d) ^ 2 := by
    calc ‖z‖ ^ 2
        ≤ Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) := hle
      _ < Real.goldenRatio ^ 2 / Real.goldenRatio ^ (2 * m - 1) :=
          div_lt_div_of_pos_right sqrt_five_lt_goldenRatio_sq (pow_pos Real.goldenRatio_pos _)
      _ = 1 / Real.goldenRatio ^ (2 * m - 3) := by
          have hφ_ne := Real.goldenRatio_ne_zero
          rw [show 2 * m - 1 = (2 * m - 3) + 2 by omega, pow_add]; field_simp
      _ ≤ 1 / Real.goldenRatio ^ (2 * d) :=
          one_div_le_one_div_of_le (pow_pos Real.goldenRatio_pos _)
            (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega))
      _ = (1 / Real.goldenRatio ^ d) ^ 2 := by
          rw [mul_comm 2 d, pow_mul, one_div_pow]
  have hnnd : 0 ≤ 1 / Real.goldenRatio ^ d := by positivity [Real.goldenRatio_pos]
  nlinarith [norm_nonneg z]

private lemma norm_sq_split_identity {m : ℕ} (hm : 2 ≤ m) :
    5 / (4 * Real.goldenRatio ^ (2 * m)) +
      ((4 - Real.goldenRatio ^ 2) / 4) * (1 / Real.goldenRatio ^ (2 * m - 4)) =
      Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) := by
  have hφ_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hpow4 : Real.goldenRatio ^ (2 * m) =
      Real.goldenRatio ^ (2 * m - 4) * Real.goldenRatio ^ 4 := by
    rw [← pow_add, show 2 * m - 4 + 4 = 2 * m by omega]
  have hpow1 : Real.goldenRatio ^ (2 * m) =
      Real.goldenRatio ^ (2 * m - 1) * Real.goldenRatio := by
    rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
  have him_part : ((4 - Real.goldenRatio ^ 2) / 4) * (1 / Real.goldenRatio ^ (2 * m - 4)) =
      (4 * Real.goldenRatio ^ 2 - 1) / (4 * Real.goldenRatio ^ (2 * m)) := by
    rw [hpow4, ← four_sub_goldenRatio_sq_mul_pow_four]; field_simp
  have hnum : 5 + (4 * Real.goldenRatio ^ 2 - 1) = 4 * (Real.sqrt 5 * Real.goldenRatio) := by
    linarith [goldenRatio_add_two_eq_sqrt_five_mul, Real.goldenRatio_sq]
  rw [him_part, ← add_div, hnum, hpow1]; field_simp

private lemma not_two_dvd_fib_and_succ (k : ℕ) : ¬ (2 ∣ Nat.fib k ∧ 2 ∣ Nat.fib (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro ⟨h1, h2⟩
    exact ih ⟨(Nat.dvd_add_iff_left h1).mpr (Nat.fib_add_two ▸ h2), h1⟩

private lemma not_two_dvd_lucas_and_succ (k : ℕ) :
    ¬ (2 ∣ Nat.lucas k ∧ 2 ∣ Nat.lucas (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro ⟨h1, h2⟩
    exact ih ⟨(Nat.dvd_add_iff_left h1).mpr (Nat.lucas_add_two k ▸ h2), h1⟩

private lemma re_sq_of_sum_eq_five_fib_of_add_eq_lucas_pred {m a₁ a₂ a₃ a₄ : ℕ} (hm : 2 ≤ m)
    (hsum : a₁ + a₂ + a₃ + a₄ = 5 * Nat.fib m) (hb : a₂ + a₃ = Nat.lucas (m - 1)) :
    ((a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4).re ^ 2 =
      5 / (4 * Real.goldenRatio ^ (2 * m)) := by
  have hre := abs_re_reducedFifthSum hsum
  dsimp only at hre; rw [hb] at hre
  have hdiff : ((5 * Nat.fib m : ℕ) : ℝ) - (Nat.lucas (m - 1) : ℝ) * goldenShift =
      (Nat.lucas m : ℝ) - Real.goldenRatio * (Nat.lucas (m - 1) : ℝ) := by
    have h5fm : (5 * Nat.fib m : ℝ) = (Nat.lucas (m + 1) : ℝ) + (Nat.lucas (m - 1) : ℝ) := by
      exact_mod_cast (lucas_succ_add_lucas_pred (by omega : 1 ≤ m)).symm
    have hlrec : (Nat.lucas (m + 1) : ℝ) = (Nat.lucas (m - 1) : ℝ) + (Nat.lucas m : ℝ) := by
      have h := Nat.lucas_add_two (m - 1)
      rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h; exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_ofNat, h5fm, hlrec, goldenShift_def]; ring
  have hluc := lucas_succ_sub_goldenRatio_mul_lucas (m - 1)
  rw [show m - 1 + 1 = m by omega] at hluc
  have habs_diff : |((5 * Nat.fib m : ℕ) : ℝ) - (Nat.lucas (m - 1) : ℝ) * goldenShift| =
      Real.sqrt 5 / Real.goldenRatio ^ (m - 1) := by
    rw [hdiff, hluc, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg 5) (pow_nonneg Real.goldenRatio_pos.le _))]
  have hden : Real.goldenRatio ^ (m - 1) * (2 * Real.goldenRatio) = 2 * Real.goldenRatio ^ m := by
    rw [mul_left_comm, ← pow_succ, show m - 1 + 1 = m by omega]
  rw [← sq_abs, hre, habs_diff, one_div_mul_eq_div, div_div, hden, div_pow,
    Real.sq_sqrt (by norm_num), mul_pow, ← pow_mul, mul_comm m 2]; norm_num

/-! ### Witness Sum, General Upper Bound, and Reduction to `Σ_5^0(5k)` -/

/-- The reduced fifth-root witness sum `2 F_m ζ + F_{m - 2} ζ² + F_m ζ³ + F_{m + 1} ζ⁴` of weight
`5 F_m`. -/
noncomputable def fibFiveWitnessSum (m : ℕ) : ℂ :=
  (2 * Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 2) * zeta5 ^ 2 +
    Nat.fib m * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4

/-- Definitional expansion of `fibFiveWitnessSum`. -/
theorem fibFiveWitnessSum_def (m : ℕ) :
    fibFiveWitnessSum m =
      (2 * Nat.fib m : ℂ) * zeta5 + Nat.fib (m - 2) * zeta5 ^ 2 +
        Nat.fib m * zeta5 ^ 3 + Nat.fib (m + 1) * zeta5 ^ 4 := by rfl

/-- For `2 ≤ m`, `fibFiveWitnessSum m` belongs to `reducedFifthSums (5 * Nat.fib m)`. -/
theorem fibFiveWitnessSum_mem_reducedFifthSums {m : ℕ} (hm : 2 ≤ m) :
    fibFiveWitnessSum m ∈ reducedFifthSums (5 * Nat.fib m) := by
  rw [mem_reducedFifthSums_iff]
  refine ⟨2 * Nat.fib m, Nat.fib (m - 2), Nat.fib m, Nat.fib (m + 1), ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    rw [show k + 2 - 2 = k by omega, show k + 2 + 1 = k + 3 by omega]; omega
  · rw [fibFiveWitnessSum_def]; push_cast; ring

/-- For `2 ≤ m`, the squared norm of `fibFiveWitnessSum m` equals `√5 / φ^{2m - 1}`. -/
theorem norm_sq_fibFiveWitnessSum {m : ℕ} (hm : 2 ≤ m) :
    ‖fibFiveWitnessSum m‖ ^ 2 = Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have hsum : 2 * Nat.fib (k + 2) + Nat.fib k + Nat.fib (k + 2) + Nat.fib (k + 3) =
      5 * Nat.fib (k + 2) := by omega
  have hb : Nat.fib k + Nat.fib (k + 2) = Nat.lucas (k + 1) := by
    rw [lucas_eq_fib_succ_add_pred (by omega : 1 ≤ k + 1),
      show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega, add_comm]
  let s : ℂ := ((2 * Nat.fib (k + 2) : ℕ) : ℂ) * zeta5 + (Nat.fib k : ℂ) * zeta5 ^ 2 +
    (Nat.fib (k + 2) : ℂ) * zeta5 ^ 3 + (Nat.fib (k + 3) : ℂ) * zeta5 ^ 4
  have hs_eq : fibFiveWitnessSum (k + 2) = s := by
    rw [fibFiveWitnessSum_def, show k + 2 - 2 = k by omega, show k + 2 + 1 = k + 3 by omega]
    push_cast [s]; ring
  have hre_sq : s.re ^ 2 = 5 / (4 * Real.goldenRatio ^ (2 * (k + 2))) :=
    re_sq_of_sum_eq_five_fib_of_add_eq_lucas_pred (by omega : 2 ≤ k + 2) hsum
      (by simpa [show k + 2 - 1 = k + 1 by omega] using hb)
  have him_sq := im_sq_reducedFifthSum (2 * Nat.fib (k + 2)) (Nat.fib k)
    (Nat.fib (k + 2)) (Nat.fib (k + 3))
  dsimp only at him_sq
  have hfib_diff : |(Nat.fib k : ℝ) * Real.goldenRatio - (Nat.fib (k + 1) : ℝ)| ^ 2 =
      1 / Real.goldenRatio ^ (2 * (k + 2) - 4) := by
    have hconj := Real.fib_succ_sub_goldenRatio_mul_fib k
    have hgc : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
    have heq : (Nat.fib k : ℝ) * Real.goldenRatio - (Nat.fib (k + 1) : ℝ) =
        -((-Real.goldenRatio⁻¹) ^ k) := by rw [← hgc]; linarith
    rw [heq, abs_neg, abs_pow, abs_neg, abs_inv, abs_of_pos Real.goldenRatio_pos, inv_pow,
      ← one_div, div_pow, one_pow, ← pow_mul, show 2 * (k + 2) - 4 = k * 2 by omega]
  rw [sq_abs, show ((2 * Nat.fib (k + 2) : ℕ) : ℤ) - Nat.fib (k + 3) = Nat.fib k by
    push_cast; omega, show (Nat.fib (k + 2) : ℤ) - Nat.fib k = Nat.fib (k + 1) by omega,
    Int.cast_natCast, Int.cast_natCast, hfib_diff] at him_sq
  rw [hs_eq, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre_sq, him_sq]
  exact norm_sq_split_identity (by omega : 2 ≤ k + 2)

/-- For every `1 ≤ k`, the minimal nonzero fifth-root sum norm at weight `5 * k` satisfies
`minRootSumNorm 5 (5 * k) ^ 2 ≤ √5 / φ^{2 ν(k) - 1}`. -/
theorem minRootSumNorm_five_mul_five_sq_le {k : ℕ} (hk : 1 ≤ k) :
    minRootSumNorm 5 (5 * k) ^ 2 ≤
      Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib k - 1) := by
  let m := Nat.greatestFib k
  have hm : 2 ≤ m := two_le_greatestFib hk
  have hfm : Nat.fib m ≤ k := (isGreatest_greatestFib k).1
  let f := k - Nat.fib m
  have hf_sub : 5 * k - 5 * f = 5 * Nat.fib m := by omega
  have hmem_red : fibFiveWitnessSum m ∈ reducedFifthSums (5 * k - 5 * f) :=
    hf_sub.symm ▸ fibFiveWitnessSum_mem_reducedFifthSums hm
  have hmem_cyc : fibFiveWitnessSum m ∈ cyclotomicWeightSums 5 (5 * k) := by
    simpa using zeta5_pow_mul_mem_cyclotomicWeightSums (h := 0) (by omega : 5 * f ≤ 5 * k) hmem_red
  have hfm_pos : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
  have hne : fibFiveWitnessSum m ≠ 0 := fun h0 ↦
    zero_notMem_reducedFifthSums (by omega : 1 ≤ 5 * Nat.fib m)
      (h0 ▸ fibFiveWitnessSum_mem_reducedFifthSums hm)
  have hnn : 0 ≤ minRootSumNorm 5 (5 * k) :=
    (le_minRootSumNorm_iff (by decide) (by omega)).mpr fun s _ _ ↦ norm_nonneg s
  calc minRootSumNorm 5 (5 * k) ^ 2
      ≤ ‖fibFiveWitnessSum m‖ ^ 2 := pow_le_pow_left₀ hnn (minRootSumNorm_le_of_mem hmem_cyc hne) 2
    _ = Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) := norm_sq_fibFiveWitnessSum hm

/-- If `√5 / φ^{2 ν(k) - 1} ≤ minReducedFifthNorm (5 * k) ^ 2` holds for all `1 ≤ k`, then
`minRootSumNorm 5 (5 * k) ^ 2 = √5 / φ^{2 ν(k) - 1}` for every `1 ≤ k`. -/
theorem minRootSumNorm_five_mul_five_sq_eq_of_forall_minReducedFifthNorm
    (hred : ∀ {k : ℕ}, 1 ≤ k →
      Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib k - 1) ≤
        minReducedFifthNorm (5 * k) ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    minRootSumNorm 5 (5 * k) ^ 2 =
      Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib k - 1) := by
  refine le_antisymm (minRootSumNorm_five_mul_five_sq_le hk) ?_
  obtain ⟨s, hs, hs0, hnorm⟩ :=
    exists_mem_cyclotomicWeightSums_norm_eq (by decide : 1 ≤ 5) (by omega : 1 ≤ 5 * k)
  rw [← hnorm]
  obtain ⟨h, -, f, hf5, hrot⟩ := exists_zeta5_pow_mul_mem_reducedFifthSums hs
  rw [show 5 * k - 5 * f = 5 * (k - f) by omega] at hrot
  have hnorm_zeta : ‖zeta5 ^ h * s‖ = ‖s‖ := by
    rw [norm_mul, norm_pow, zeta5_def, norm_stdPrimRoot, one_pow, one_mul]
  have hkf : 1 ≤ k - f := by
    by_contra h0; rw [show k - f = 0 by omega, mul_zero, mem_reducedFifthSums_iff] at hrot
    rcases hrot with ⟨a₁, a₂, a₃, a₄, hsum, heq⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by omega
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at heq
    exact hs0 (norm_eq_zero.mp (by rw [← hnorm_zeta, ← heq, norm_zero]))
  have hnu_mono : Nat.greatestFib (k - f) ≤ Nat.greatestFib k :=
    (isGreatest_greatestFib k).2
      ((isGreatest_greatestFib (k - f)).1.trans (Nat.sub_le k f))
  have hpow_le := pow_le_pow_right₀ Real.one_lt_goldenRatio.le
    (by omega : 2 * Nat.greatestFib (k - f) - 1 ≤ 2 * Nat.greatestFib k - 1)
  have hmin_nn : 0 ≤ minReducedFifthNorm (5 * (k - f)) :=
    (le_minReducedFifthNorm_iff _).mpr fun t _ ↦ norm_nonneg t
  calc Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib k - 1)
      ≤ Real.sqrt 5 / Real.goldenRatio ^ (2 * Nat.greatestFib (k - f) - 1) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg 5) (pow_pos Real.goldenRatio_pos _) hpow_le
    _ ≤ minReducedFifthNorm (5 * (k - f)) ^ 2 := hred hkf
    _ ≤ ‖s‖ ^ 2 := pow_le_pow_left₀ hmin_nn (hnorm_zeta ▸ minReducedFifthNorm_le_of_mem hrot) 2

/-! ### Lucas Rounding Interval and Ostrowski Elimination for `α = φ + 2` -/

private lemma five_mul_fib_div_goldenShift {m : ℕ} (hm : 2 ≤ m) :
    5 * (Nat.fib m : ℝ) / goldenShift =
      (Nat.lucas (m - 1) : ℝ) + (-1 : ℝ) ^ m / Real.goldenRatio ^ m := by
  have hα_pos : 0 < goldenShift := by rw [goldenShift_def]; linarith [Real.goldenRatio_pos]
  have h5fm : 5 * (Nat.fib m : ℝ) = (Nat.lucas (m + 1) : ℝ) + (Nat.lucas (m - 1) : ℝ) := by
    exact_mod_cast (lucas_succ_add_lucas_pred (by omega : 1 ≤ m)).symm
  have hl1 := lucas_sub_fib_pred_mul_goldenShift (by omega : 1 ≤ m + 1)
  have hl2 := lucas_sub_fib_pred_mul_goldenShift (by omega : 1 ≤ m - 1)
  rw [show m + 1 - 1 = m by omega] at hl1; rw [show m - 1 - 1 = m - 2 by omega] at hl2
  have hfib_sum : (Nat.fib m : ℝ) + (Nat.fib (m - 2) : ℝ) = (Nat.lucas (m - 1) : ℝ) := by
    have h := lucas_eq_fib_succ_add_pred (by omega : 1 ≤ m - 1)
    rw [show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega] at h; exact_mod_cast h.symm
  have herr_sum :
      (-1 : ℝ) ^ m / Real.goldenRatio ^ m + (-1 : ℝ) ^ (m - 2) / Real.goldenRatio ^ (m - 2) =
        ((-1 : ℝ) ^ m / Real.goldenRatio ^ m) * goldenShift := by
    have hpow_neg : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 2) := by
      conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]; norm_num
    have hpow_φ : Real.goldenRatio ^ m = Real.goldenRatio ^ (m - 2) * Real.goldenRatio ^ 2 := by
      rw [← pow_add, show m - 2 + 2 = m by omega]
    have hφ_ne := Real.goldenRatio_ne_zero
    have hα_eq : 1 + Real.goldenRatio ^ 2 = goldenShift := by
      rw [goldenShift_def, Real.goldenRatio_sq]; ring
    rw [← hα_eq, hpow_neg, hpow_φ]; field_simp
  rw [div_eq_iff hα_pos.ne']
  linarith [congrArg (· * goldenShift) hfib_sum]

/-- For `2 ≤ m` and `5 F_m ≤ n ≤ 5 F_{m + 1} - 5`, the nearest integer `round (n / α)` lies in the
half-open Lucas interval `[L_{m - 1}, L_m)`. -/
theorem lucas_pred_le_round_div_goldenShift_lt_lucas {m n : ℕ} (hm : 2 ≤ m)
    (hlo : 5 * Nat.fib m ≤ n) (hhi : (n : ℤ) ≤ 5 * (Nat.fib (m + 1) : ℤ) - 5) :
    (Nat.lucas (m - 1) : ℤ) ≤ round ((n : ℝ) / goldenShift) ∧
      round ((n : ℝ) / goldenShift) < (Nat.lucas m : ℤ) := by
  have hα_pos : 0 < goldenShift := by rw [goldenShift_def]; linarith [Real.goldenRatio_pos]
  have hα_lt4 : goldenShift < 4 := by rw [goldenShift_def]; linarith [Real.goldenRatio_lt_two]
  have hφ2_gt2 : 2 < Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq]; linarith [Real.one_lt_goldenRatio]
  have herr_abs : ∀ j ≥ 2, |(-1 : ℝ) ^ j / Real.goldenRatio ^ j| < 1 / 2 := fun j hj ↦ by
    rw [abs_div, abs_neg_one_pow, abs_of_pos (by positivity [Real.goldenRatio_pos])]
    exact one_div_lt_one_div_of_lt two_pos
      (lt_of_lt_of_le hφ2_gt2 (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hj))
  have hround_bounds : (n : ℝ) / goldenShift ∈
      Set.Ico ((round ((n : ℝ) / goldenShift) : ℝ) - 1 / 2)
        ((round ((n : ℝ) / goldenShift) : ℝ) + 1 / 2) := round_eq_iff.mp rfl
  rw [Set.mem_Ico] at hround_bounds
  constructor
  · have hdiv_ge : (Nat.lucas (m - 1) : ℝ) + (-1 : ℝ) ^ m / Real.goldenRatio ^ m ≤
        (n : ℝ) / goldenShift :=
      five_mul_fib_div_goldenShift hm ▸
        div_le_div_of_nonneg_right (by exact_mod_cast hlo) hα_pos.le
    have herr_gt : -1 / 2 < (-1 : ℝ) ^ m / Real.goldenRatio ^ m := by
      linarith [(abs_lt.mp (herr_abs m hm)).1]
    have hlt_int : ((Nat.lucas (m - 1) : ℤ) : ℝ) < (round ((n : ℝ) / goldenShift) : ℝ) + 1 := by
      push_cast; linarith [hround_bounds.2]
    have hlt_z : (Nat.lucas (m - 1) : ℤ) < round ((n : ℝ) / goldenShift) + 1 := by
      exact_mod_cast hlt_int
    omega
  · have hdiv_le : (n : ℝ) / goldenShift ≤
        (Nat.lucas m : ℝ) + (-1 : ℝ) ^ (m + 1) / Real.goldenRatio ^ (m + 1) - 5 / goldenShift := by
      have hid := five_mul_fib_div_goldenShift (by omega : 2 ≤ m + 1)
      have hle' := div_le_div_of_nonneg_right (by exact_mod_cast hhi :
        (n : ℝ) ≤ 5 * (Nat.fib (m + 1) : ℝ) - 5) hα_pos.le
      rw [Nat.add_sub_cancel] at hid; rwa [sub_div, hid] at hle'
    have herr_lt := (abs_lt.mp (herr_abs (m + 1) (by omega))).2
    have h5_div : 5 / 4 < 5 / goldenShift := div_lt_div_of_pos_left (by norm_num) hα_pos hα_lt4
    have hlt_int : (round ((n : ℝ) / goldenShift) : ℝ) < ((Nat.lucas m : ℤ) : ℝ) := by
      push_cast; linarith [hround_bounds.1]
    exact_mod_cast hlt_int

private lemma sum_Icc_six_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ j ∈ Finset.Icc k (k + 5), f j =
      f k + f (k + 1) + f (k + 2) + f (k + 3) + f (k + 4) + f (k + 5) := by
  rw [show k + 5 = (k + 4) + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
    show k + 4 = (k + 3) + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
    show k + 3 = (k + 2) + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
    show k + 2 = (k + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]

private lemma not_five_dvd_lucas_int (j : ℕ) : ¬ (5 : ℤ) ∣ (Nat.lucas j : ℤ) := by
  rw [← intLucas_natCast]; exact five_not_dvd_intLucas j

private lemma ostrowski_window_six_lucas_unique {k : ℕ} {c : ℕ → ℕ}
    (hbin : ∀ j, c j = 0 ∨ c j = 1) (hadj : ∀ j ≥ 2, c j * c (j + 1) = 0) (hk3 : 3 ≤ k)
    (hlo : Nat.lucas (k + 3) ≤ ∑ j ∈ Finset.Icc k (k + 5), c j * Nat.fib j)
    (hhi : ∑ j ∈ Finset.Icc k (k + 5), c j * Nat.fib j < Nat.lucas (k + 4))
    (hdvd5 : (5 : ℤ) ∣ ∑ j ∈ Finset.Icc k (k + 5), (c j : ℤ) * (Nat.lucas (j + 1) : ℤ)) :
    ∑ j ∈ Finset.Icc k (k + 5), c j * Nat.fib j = Nat.lucas (k + 3) := by
  let a := Nat.fib k; let u := Nat.fib (k + 1)
  have ha_pos : 2 ≤ a := (by decide : Nat.fib 3 = 2) ▸ Nat.fib_mono hk3
  have ha_lt_u : a < u := by
    have hrec := Nat.fib_add_two (n := k - 1)
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hrec
    have hpos : 0 < Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
    dsimp only [a, u]; omega
  have hf2 : Nat.fib (k + 2) = a + u := Nat.fib_add_two
  have hf3 : Nat.fib (k + 3) = a + 2 * u := by
    have h : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two; omega
  have hf4 : Nat.fib (k + 4) = 2 * a + 3 * u := by
    have h : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two; omega
  have hf5 : Nat.fib (k + 5) = 3 * a + 5 * u := by
    have h : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two; omega
  have hL3 : Nat.lucas (k + 3) = 3 * a + 4 * u := by
    have h := lucas_eq_fib_succ_add_pred (m := k + 3) (by omega)
    rw [show k + 3 + 1 = k + 4 by omega, show k + 3 - 1 = k + 2 by omega] at h; omega
  have hL4 : Nat.lucas (k + 4) = 4 * a + 7 * u := by
    have h := lucas_eq_fib_succ_add_pred (m := k + 4) (by omega)
    rw [show k + 4 + 1 = k + 5 by omega, show k + 4 - 1 = k + 3 by omega] at h; omega
  rw [sum_Icc_six_eq, show Nat.fib k = a from rfl, show Nat.fib (k + 1) = u from rfl,
    hf2, hf3, hf4, hf5, hL3] at hlo ⊢
  rw [sum_Icc_six_eq, show Nat.fib k = a from rfl, show Nat.fib (k + 1) = u from rfl,
    hf2, hf3, hf4, hf5, hL4] at hhi
  rw [sum_Icc_six_eq, show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl,
    show k + 3 + 1 = k + 4 from rfl, show k + 4 + 1 = k + 5 from rfl,
    show k + 5 + 1 = k + 6 from rfl] at hdvd5
  have hadj0 := hadj k (by omega); have hadj1 := hadj (k + 1) (by omega)
  have hadj2 := hadj (k + 2) (by omega); have hadj3 := hadj (k + 3) (by omega)
  have hadj4 := hadj (k + 4) (by omega)
  have h01_le : c k * a + c (k + 1) * u ≤ u := by
    rcases hbin k with h0 | h0 <;> rcases hbin (k + 1) with h1 | h1 <;> rw [h0, h1] at hadj0 ⊢ <;>
      omega
  have h23_le : c (k + 2) * (a + u) + c (k + 3) * (a + 2 * u) ≤ a + 2 * u := by
    rcases hbin (k + 2) with h2 | h2 <;> rcases hbin (k + 3) with h3 | h3 <;>
      rw [h2, h3] at hadj2 ⊢ <;> omega
  have hL6_mod : (Nat.lucas (k + 6) : ℤ) ≡ (Nat.lucas (k + 2) : ℤ) [ZMOD 5] := by
    simpa [show (k + 2) + 4 = k + 6 by omega] using
      Int.natCast_modEq_iff.mpr (lucas_add_four_modEq_five (k + 2))
  have hdvd_mod {x y : ℤ} (hm : x ≡ y [ZMOD 5]) (hd : (5 : ℤ) ∣ x) : (5 : ℤ) ∣ y :=
    Int.modEq_zero_iff_dvd.mp (hm.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
  rcases hbin (k + 4) with hc4_0 | hc4_1
  · rcases hbin (k + 5) with hc5_0 | hc5_1
    · exfalso; rw [hc4_0, hc5_0] at hlo; omega
    · exfalso
      have hc3_0 : c (k + 3) = 0 := by
        rcases hbin (k + 3) with h3 | h3; · exact h3
        exfalso; rw [h3, hc4_0, hc5_1] at hhi; omega
      rw [hc3_0, hc4_0, hc5_1] at hdvd5
      rcases hbin (k + 2) with hc2_0 | hc2_1
      · rcases hbin (k + 1) with hc1_0 | hc1_1
        · rcases hbin k with hc0_0 | hc0_1
          · rw [hc0_0, hc1_0, hc2_0] at hdvd5
            exact not_five_dvd_lucas_int (k + 6) (by simpa using hdvd5)
          · rw [hc0_1, hc1_0, hc2_0] at hdvd5
            have hrec : (Nat.lucas (k + 3) : ℤ) = (Nat.lucas (k + 1) : ℤ) + Nat.lucas (k + 2) := by
              exact_mod_cast Nat.lucas_add_two (k + 1)
            exact not_five_dvd_lucas_int (k + 3) (hdvd_mod
              (hrec ▸ hL6_mod.add_left (Nat.lucas (k + 1) : ℤ)) (by simpa using hdvd5))
        · have hc0_0 : c k = 0 := by rw [hc1_1, mul_one] at hadj0; exact hadj0
          rw [hc0_0, hc1_1, hc2_0] at hdvd5
          have hmod2 : (Nat.lucas (k + 2) : ℤ) + Nat.lucas (k + 6) ≡
              2 * intLucas ((k + 2 : ℕ) : ℤ) [ZMOD 5] := by
            rw [intLucas_natCast, two_mul]; exact hL6_mod.add_left (Nat.lucas (k + 2) : ℤ)
          exact five_not_dvd_two_mul_intLucas ((k + 2 : ℕ) : ℤ)
            (hdvd_mod hmod2 (by simpa using hdvd5))
      · have hc1_0 : c (k + 1) = 0 := by rw [hc2_1, mul_one] at hadj1; exact hadj1
        rcases hbin k with hc0_0 | hc0_1
        · rw [hc0_0, hc1_0, hc2_1] at hdvd5
          have hrec : (Nat.lucas (k + 4) : ℤ) = (Nat.lucas (k + 3) : ℤ) + Nat.lucas (k + 2) := by
            exact_mod_cast add_comm (Nat.lucas (k + 2)) (Nat.lucas (k + 3)) ▸ Nat.lucas_add_two _
          exact not_five_dvd_lucas_int (k + 4) (hdvd_mod
            (hrec ▸ hL6_mod.add_left (Nat.lucas (k + 3) : ℤ)) (by simpa using hdvd5))
        · rw [hc0_1, hc1_0, hc2_1] at hdvd5
          have h5sum : (Nat.lucas (k + 3) : ℤ) + Nat.lucas (k + 1) = 5 * Nat.fib (k + 2) := by
            exact_mod_cast lucas_succ_add_lucas_pred (by omega : 1 ≤ k + 2)
          rcases hdvd5 with ⟨q, hq⟩
          exact not_five_dvd_lucas_int (k + 6) ⟨q - Nat.fib (k + 2), by push_cast at hq; linarith⟩
  · have hc5_0 : c (k + 5) = 0 := by rw [hc4_1, one_mul] at hadj4; exact hadj4
    have hc3_0 : c (k + 3) = 0 := by rw [hc4_1, mul_one] at hadj3; exact hadj3
    have hc2_1 : c (k + 2) = 1 := by
      rcases hbin (k + 2) with hc2_0 | hc2_1
      · exfalso; rw [hc2_0, hc3_0, hc4_1, hc5_0] at hlo; omega
      · exact hc2_1
    have hc1_0 : c (k + 1) = 0 := by rw [hc2_1, mul_one] at hadj1; exact hadj1
    rcases hbin k with hc0_0 | hc0_1
    · rw [hc0_0, hc1_0, hc2_1, hc3_0, hc4_1, hc5_0]; ring
    · exfalso; rw [hc0_1, hc1_0, hc2_1, hc3_0, hc4_1, hc5_0] at hdvd5
      have h5sum : (Nat.lucas (k + 5) : ℤ) + Nat.lucas (k + 3) = 5 * Nat.fib (k + 4) := by
        exact_mod_cast lucas_succ_add_lucas_pred (by omega : 1 ≤ k + 4)
      rcases hdvd5 with ⟨q, hq⟩
      exact not_five_dvd_lucas_int (k + 1) ⟨q - Nat.fib (k + 4), by push_cast at hq; linarith⟩

/-- For `7 ≤ m`, the only integer `b ∈ [L_{m - 1}, L_m)` satisfying `round (b * α) ≡ 0 (mod 5)`
and `Real.distInt (b * α) ^ 2 ≤ 4 √5 / φ^{2m - 3}` is `b = L_{m - 1}`. -/
theorem eq_lucas_pred_of_distInt_mul_goldenShift_sq_le {m b : ℕ} (hm : 7 ≤ m)
    (hlo : Nat.lucas (m - 1) ≤ b) (hhi : b < Nat.lucas m)
    (hmod : round ((b : ℝ) * goldenShift) ≡ 0 [ZMOD 5])
    (hdist : Real.distInt ((b : ℝ) * goldenShift) ^ 2 ≤
      4 * Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 3)) :
    b = Nat.lucas (m - 1) := by
  have hb_pos : 0 < b := (Nat.lucas_pos (m - 1)).trans_le hlo
  obtain ⟨⟨r, R, c⟩, hp⟩ := (existsUnique_isFibOstrowskiRep hb_pos).exists
  change IsFibOstrowskiRep b r R c at hp
  obtain ⟨_, _, hb_sum, hc_bin, _, _, hc_out, hc_adj⟩ := isFibOstrowskiRep_iff.mp hp
  have hdist_gt :=
    inv_goldenRatio_pow_lt_distInt_of_isFibOstrowskiRep (Or.inr rfl) hb_pos hp
  rw [← goldenShift_def] at hdist_gt
  have hr_ge : m - 4 ≤ r := by
    have h1 : (1 / Real.goldenRatio ^ (r + 1)) ^ 2 = 1 / Real.goldenRatio ^ (2 * r + 2) := by
      rw [div_pow, one_pow, ← pow_mul, show (r + 1) * 2 = 2 * r + 2 by omega]
    have hsq_gt := pow_lt_pow_left₀ hdist_gt (by positivity [Real.goldenRatio_pos])
      (by decide : 2 ≠ 0)
    have hlt_pow5 : 1 / Real.goldenRatio ^ (2 * r + 2) <
        Real.goldenRatio ^ 5 / Real.goldenRatio ^ (2 * m - 3) := by
      calc 1 / Real.goldenRatio ^ (2 * r + 2)
          < 4 * Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 3) := (h1 ▸ hsq_gt).trans_le hdist
        _ < Real.goldenRatio ^ 5 / Real.goldenRatio ^ (2 * m - 3) :=
            div_lt_div_of_pos_right four_mul_sqrt_five_lt_goldenRatio_pow_five
              (pow_pos Real.goldenRatio_pos _)
    by_contra hlt_r
    have hpow_le : Real.goldenRatio ^ (2 * r + 7) ≤ Real.goldenRatio ^ (2 * m - 3) :=
      pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
    rw [div_lt_div_iff₀ (pow_pos Real.goldenRatio_pos _) (pow_pos Real.goldenRatio_pos _),
      one_mul, ← pow_add, show 5 + (2 * r + 2) = 2 * r + 7 by omega] at hlt_pow5
    linarith
  have hR_le : R ≤ m + 1 := by
    by_contra hgt
    have hge : Nat.fib (m + 2) ≤ Nat.fib R := Nat.fib_mono (by omega)
    have hfibR : Nat.fib R ≤ b := hp.fib_le_right
    have hrec1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have hrec2 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
      simpa [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] using
        Nat.fib_add_two (n := m - 2)
    have hpos : 0 < Nat.fib (m - 2) := Nat.fib_pos.mpr (by omega)
    have hluc := lucas_eq_fib_succ_add_pred (by omega : 1 ≤ m)
    omega
  have hb_six : b = ∑ j ∈ Finset.Icc (m - 4) ((m - 4) + 5), c j * Nat.fib j := by
    rw [hb_sum]; refine Finset.sum_subset (Finset.Icc_subset_Icc hr_ge (by omega)) fun j hj h ↦ ?_
    rw [Finset.mem_Icc] at hj h; rw [hc_out j (by omega), zero_mul]
  have hround_six : round ((b : ℝ) * goldenShift) =
      ∑ j ∈ Finset.Icc (m - 4) ((m - 4) + 5), (c j : ℤ) * (Nat.lucas (j + 1) : ℤ) := by
    rw [goldenShift_def,
      round_mul_goldenRatio_add_two_of_isFibOstrowskiRep hp (by omega : 3 ≤ r)]
    refine Finset.sum_subset (Finset.Icc_subset_Icc hr_ge (by omega)) fun j hj h ↦ ?_
    rw [Finset.mem_Icc] at hj h; rw [hc_out j (by omega), Int.ofNat_zero, zero_mul]
  have hdvd5 : (5 : ℤ) ∣ round ((b : ℝ) * goldenShift) := Int.modEq_zero_iff_dvd.mp hmod
  rw [hround_six] at hdvd5; rw [hb_six, show m - 1 = (m - 4) + 3 by omega]
  exact ostrowski_window_six_lucas_unique hc_bin hc_adj (by omega)
    (by rwa [← hb_six, show (m - 4) + 3 = m - 1 by omega])
    (by rwa [← hb_six, show (m - 4) + 4 = m by omega]) hdvd5

/-! ### Extremal Norm Lower Bound and Characterization at `a₂ + a₃ = L_{m - 1}` -/

private lemma star_zeta5_linear_comb (a₁ a₂ a₃ a₄ : ℕ) :
    star ((a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4) =
      (a₄ : ℂ) * zeta5 + a₃ * zeta5 ^ 2 + a₂ * zeta5 ^ 3 + a₁ * zeta5 ^ 4 := by
  have h1 : star zeta5 = zeta5 ^ 4 := conj_zeta5
  have h2 : star (zeta5 ^ 2) = zeta5 ^ 3 := by
    rw [star_pow, h1, ← pow_mul, show 4 * 2 = 5 + 3 from rfl, pow_add, zeta5_pow_five, one_mul]
  have h3 : star (zeta5 ^ 3) = zeta5 ^ 2 := by rw [← h2, star_star]
  have h4 : star (zeta5 ^ 4) = zeta5 := by rw [← h1, star_star]
  simp only [star_add, star_mul', star_natCast, h1, h2, h3, h4]; ring

private lemma eq_fibFiveWitnessSum_of_norm_sq_le_of_le {m a₁ a₂ a₃ a₄ : ℕ} (hm : 5 ≤ m)
    (hsum : a₁ + a₂ + a₃ + a₄ = 5 * Nat.fib m) (hb : a₂ + a₃ = Nat.lucas (m - 1))
    (ha41 : a₄ ≤ a₁)
    (hle : ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ^ 2 ≤
      Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1)) :
    (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4 =
      fibFiveWitnessSum m := by
  let s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  have ha14 : a₁ + a₄ = Nat.lucas (m + 1) := by
    have h5fm := lucas_succ_add_lucas_pred (by omega : 1 ≤ m); omega
  have hnorm_le_3 : ‖s‖ ≤ 1 / Real.goldenRatio ^ 3 :=
    norm_le_inv_goldenRatio_pow (d := 3) (by omega) hle
  obtain ⟨hy_round, -⟩ := round_eq_of_norm_le_inv_goldenRatio_pow_three a₁ a₂ a₃ a₄ hnorm_le_3
  let x : ℕ := a₁ - a₄; let y : ℤ := (a₃ : ℤ) - a₂
  have hx_cast : ((a₁ : ℤ) - a₄ : ℤ) = (x : ℤ) := by omega
  change y = round ((((a₁ : ℤ) - a₄ : ℤ) : ℝ) * Real.goldenRatio) at hy_round
  rw [hx_cast, Int.cast_natCast] at hy_round
  have hx_pos : 0 < x := by
    by_contra hx0; have hx_eq0 : x = 0 := by omega
    have hy0 : y = 0 := by rw [hy_round, hx_eq0, Nat.cast_zero, zero_mul, round_zero]
    have hdvd_pred : 2 ∣ Nat.lucas (m - 1) := ⟨a₂, by omega⟩
    have hlrec : Nat.lucas (m + 1) = Nat.lucas (m - 1) + Nat.lucas m := by
      simpa [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] using
        Nat.lucas_add_two (m - 1)
    exact not_two_dvd_lucas_and_succ (m - 1) ⟨hdvd_pred, by
      rw [show m - 1 + 1 = m by omega]
      exact (Nat.dvd_add_iff_right hdvd_pred).mpr (hlrec ▸ ⟨a₁, by omega⟩)⟩
  have hre_sq : s.re ^ 2 = 5 / (4 * Real.goldenRatio ^ (2 * m)) :=
    re_sq_of_sum_eq_five_fib_of_add_eq_lucas_pred (by omega) hsum hb
  have him_sq : s.im ^ 2 =
      ((4 - Real.goldenRatio ^ 2) / 4) * Real.distInt ((x : ℝ) * Real.goldenRatio) ^ 2 := by
    have h := im_sq_reducedFifthSum a₁ a₂ a₃ a₄
    change |s.im| ^ 2 = ((4 - Real.goldenRatio ^ 2) / 4) *
      |(((a₁ : ℤ) - a₄ : ℤ) : ℝ) * Real.goldenRatio - (y : ℝ)| ^ 2 at h
    rwa [sq_abs, hx_cast, Int.cast_natCast, hy_round, ← Real.distInt_def] at h
  have hdist_le : Real.distInt ((x : ℝ) * Real.goldenRatio) ^ 2 ≤
      1 / Real.goldenRatio ^ (2 * m - 4) := by
    have hnsq : s.re ^ 2 + s.im ^ 2 ≤ Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) := by
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hle
    rw [hre_sq, him_sq, ← norm_sq_split_identity (by omega : 2 ≤ m)] at hnsq
    have hc_pos : 0 < (4 - Real.goldenRatio ^ 2) / 4 := by
      nlinarith [Real.goldenRatio_lt_two, Real.goldenRatio_pos]
    nlinarith
  obtain ⟨⟨r, R, c⟩, hp⟩ := (existsUnique_isFibOstrowskiRep hx_pos).exists
  change IsFibOstrowskiRep x r R c at hp
  obtain ⟨_, hrR, hx_sum, _, hcr, hcR, _, hc_adj⟩ := isFibOstrowskiRep_iff.mp hp
  have hr_ge : m - 2 ≤ r := by
    have hgt := inv_goldenRatio_pow_lt_distInt_of_isFibOstrowskiRep (Or.inl rfl) hx_pos hp
    have h1 : (1 / Real.goldenRatio ^ (r + 1)) ^ 2 = 1 / Real.goldenRatio ^ (2 * r + 2) := by
      rw [div_pow, one_pow, ← pow_mul, show (r + 1) * 2 = 2 * r + 2 by omega]
    have hlt_pow := (h1 ▸ pow_lt_pow_left₀ hgt (by positivity [Real.goldenRatio_pos])
      (by decide : 2 ≠ 0)).trans_le hdist_le
    by_contra hlt_r
    have hdiv_ge := one_div_le_one_div_of_le (pow_pos Real.goldenRatio_pos _)
      (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega : 2 * r + 2 ≤ 2 * m - 4))
    linarith
  have hy_sum := round_mul_goldenRatio_of_isFibOstrowskiRep hp (by omega : 3 ≤ r)
  have hLm1 : Nat.lucas (m - 1) = Nat.fib m + Nat.fib (m - 2) := by
    have h := lucas_eq_fib_succ_add_pred (by omega : 1 ≤ m - 1)
    rwa [show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega] at h
  have hfp1_rec : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
    have h := Nat.fib_add_two (n := m - 1)
    rwa [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h
  have hfm_rec : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
    have h := Nat.fib_add_two (n := m - 2)
    rwa [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at h
  have hR_le : R ≤ m - 1 := by
    have hfibR_le : (Nat.fib (R + 1) : ℤ) ≤ y := by
      rw [hy_round, hy_sum]
      simpa [hcR] using Finset.single_le_sum (f := fun k ↦ (c k : ℤ) * (Nat.fib (k + 1) : ℤ))
        (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hrR, le_rfl⟩)
    have hrec2 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) := by
      have h := Nat.fib_add_two (n := m - 3)
      rwa [show m - 3 + 2 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega] at h
    have hpos : 0 < Nat.fib (m - 3) := Nat.fib_pos.mpr (by omega)
    by_contra hgt
    have hge : Nat.fib (m + 1) ≤ Nat.fib (R + 1) := Nat.fib_mono (by omega)
    omega
  have hr_eq_R : r = R := by
    by_contra hne
    have hadj := hc_adj r (by omega)
    rw [show r + 1 = R by omega, hcr, hcR] at hadj; omega
  subst hr_eq_R
  rw [Finset.Icc_self, Finset.sum_singleton, hcr, one_mul] at hx_sum
  rw [Finset.Icc_self, Finset.sum_singleton, hcr, Int.ofNat_one, one_mul, ← hy_round] at hy_sum
  have hLp1 : Nat.lucas (m + 1) = 3 * Nat.fib m + Nat.fib (m - 1) := by
    have hl := lucas_eq_fib_succ_add_pred (by omega : 1 ≤ m + 1)
    have hf1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two; omega
  rcases (show r = m - 1 ∨ r = m - 2 by omega) with rfl | rfl
  · exfalso
    rw [show m - 1 + 1 = m by omega] at hy_sum
    have hdvd_m2 : 2 ∣ Nat.fib (m - 2) := ⟨a₂, by omega⟩
    have hdvd_m : 2 ∣ Nat.fib m :=
      (by decide : Nat.Coprime 2 3).dvd_of_dvd_mul_left ⟨a₄, by omega⟩
    exact not_two_dvd_fib_and_succ (m - 2) ⟨hdvd_m2, by
      rw [show m - 2 + 1 = m - 1 by omega]
      exact (Nat.dvd_add_iff_right hdvd_m2).mpr (hfm_rec ▸ hdvd_m)⟩
  · rw [show m - 2 + 1 = m - 1 by omega] at hy_sum
    change s = fibFiveWitnessSum m; dsimp only [s]
    rw [show a₁ = 2 * Nat.fib m by omega, show a₂ = Nat.fib (m - 2) by omega,
      show a₃ = Nat.fib m by omega, show a₄ = Nat.fib (m + 1) by omega, fibFiveWitnessSum_def]
    push_cast; ring

private lemma eq_or_star_eq_fibFiveWitnessSum_of_norm_sq_le {m a₁ a₂ a₃ a₄ : ℕ} (hm : 5 ≤ m)
    (hsum : a₁ + a₂ + a₃ + a₄ = 5 * Nat.fib m) (hb : a₂ + a₃ = Nat.lucas (m - 1))
    (hle : ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ^ 2 ≤
      Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1)) :
    let s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
    s = fibFiveWitnessSum m ∨ star s = fibFiveWitnessSum m := by
  intro s
  rcases le_total a₄ a₁ with ha41 | ha14
  · exact Or.inl (eq_fibFiveWitnessSum_of_norm_sq_le_of_le hm hsum hb ha41 hle)
  · right; rw [star_zeta5_linear_comb]
    refine eq_fibFiveWitnessSum_of_norm_sq_le_of_le hm (by omega) (by omega) ha14 ?_
    rwa [← star_zeta5_linear_comb, norm_star]

/-- For `5 ≤ m`, any non-negative integer tuple `(a₁, a₂, a₃, a₄)` with
`a₁ + a₂ + a₃ + a₄ = 5 * Nat.fib m` and `a₂ + a₃ = Nat.lucas (m - 1)` satisfies
`√5 / φ^{2m - 1} ≤ ‖a₁ ζ + a₂ ζ² + a₃ ζ³ + a₄ ζ⁴‖²`. -/
theorem sqrt_five_div_pow_le_norm_sq_of_add_eq_lucas_pred {m a₁ a₂ a₃ a₄ : ℕ} (hm : 5 ≤ m)
    (hsum : a₁ + a₂ + a₃ + a₄ = 5 * Nat.fib m) (hb : a₂ + a₃ = Nat.lucas (m - 1)) :
    Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) ≤
      ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ^ 2 := by
  rcases le_total (Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1))
      (‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ^ 2) with hge | hle
  · exact hge
  · rcases eq_or_star_eq_fibFiveWitnessSum_of_norm_sq_le hm hsum hb hle with hs_eq | hstar_eq
    · rw [hs_eq, norm_sq_fibFiveWitnessSum (by omega)]
    · rw [← norm_star ((a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4),
        hstar_eq, norm_sq_fibFiveWitnessSum (by omega)]

/-- For `5 ≤ m`, `a₁ + a₂ + a₃ + a₄ = 5 * Nat.fib m`, and `a₂ + a₃ = Nat.lucas (m - 1)`,
`‖a₁ ζ + a₂ ζ² + a₃ ζ³ + a₄ ζ⁴‖² = √5 / φ^{2m - 1}` holds if and only if the sum or its complex
conjugate equals `fibFiveWitnessSum m`. -/
theorem norm_sq_eq_sqrt_five_div_pow_iff_of_add_eq_lucas_pred {m a₁ a₂ a₃ a₄ : ℕ} (hm : 5 ≤ m)
    (hsum : a₁ + a₂ + a₃ + a₄ = 5 * Nat.fib m) (hb : a₂ + a₃ = Nat.lucas (m - 1)) :
    ‖(a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4‖ ^ 2 =
        Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) ↔
      (let s : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4;
      s = fibFiveWitnessSum m ∨ star s = fibFiveWitnessSum m) := by
  refine ⟨fun heq ↦ eq_or_star_eq_fibFiveWitnessSum_of_norm_sq_le hm hsum hb heq.le, ?_⟩
  rintro (hs_eq | hstar_eq)
  · rw [hs_eq, norm_sq_fibFiveWitnessSum (by omega)]
  · rw [← norm_star, hstar_eq, norm_sq_fibFiveWitnessSum (by omega)]

/-! ### Asymptotic Lower Bound and Extremal Characterization on `[5 F_m, 5 F_{m + 1})` -/

private lemma round_lucas_pred_mul_goldenShift {m : ℕ} (hm : 5 ≤ m) :
    round ((Nat.lucas (m - 1) : ℝ) * goldenShift) = (5 * Nat.fib m : ℤ) := by
  have h5_eq := five_mul_fib_div_goldenShift (by omega : 2 ≤ m)
  have hα_pos : 0 < goldenShift := by rw [goldenShift_def]; linarith [Real.goldenRatio_pos]
  have hα_lt4 : goldenShift < 4 := by rw [goldenShift_def]; linarith [Real.goldenRatio_lt_two]
  have hm_eq := (div_eq_iff hα_pos.ne').mp h5_eq
  have hdiff : (Nat.lucas (m - 1) : ℝ) * goldenShift - ((5 * Nat.fib m : ℤ) : ℝ) =
      -((-1 : ℝ) ^ m / Real.goldenRatio ^ m * goldenShift) := by push_cast; linarith
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ5_gt8 : 8 < Real.goldenRatio ^ 5 := by
    linarith [four_mul_sqrt_five_lt_goldenRatio_pow_five]
  have herr : |(-1 : ℝ) ^ m / Real.goldenRatio ^ m| < 1 / 8 := by
    rw [abs_div, abs_neg_one_pow, abs_of_pos (by positivity [Real.goldenRatio_pos])]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (lt_of_lt_of_le hφ5_gt8 (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hm))
  have habs : |(Nat.lucas (m - 1) : ℝ) * goldenShift - ((5 * Nat.fib m : ℤ) : ℝ)| < 1 / 2 := by
    rw [hdiff, abs_neg, abs_mul, abs_of_pos hα_pos]
    nlinarith [abs_nonneg ((-1 : ℝ) ^ m / Real.goldenRatio ^ m)]
  rw [round_eq_iff, Set.mem_Ico]
  exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩

private lemma eq_fib_and_witness_of_norm_sq_le_of_fib_interval {m k : ℕ} {s : ℂ} (hm : 7 ≤ m)
    (hlo : Nat.fib m ≤ k) (hhi : k < Nat.fib (m + 1)) (hs : s ∈ reducedFifthSums (5 * k))
    (hle : ‖s‖ ^ 2 ≤ Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1)) :
    k = Nat.fib m ∧ (s = fibFiveWitnessSum m ∨ star s = fibFiveWitnessSum m) := by
  obtain ⟨a₁, a₂, a₃, a₄, hsum, rfl⟩ := mem_reducedFifthSums_iff.mp hs
  let z : ℂ := (a₁ : ℂ) * zeta5 + a₂ * zeta5 ^ 2 + a₃ * zeta5 ^ 3 + a₄ * zeta5 ^ 4
  let b := a₂ + a₃
  obtain ⟨hn_round, hb_round⟩ := round_eq_of_norm_le_inv_goldenRatio_pow_four hsum
    (norm_le_inv_goldenRatio_pow (d := 4) (by omega) hle)
  change ((5 * k : ℕ) : ℤ) = round ((b : ℝ) * goldenShift) at hn_round
  change (b : ℤ) = round (((5 * k : ℕ) : ℝ) / goldenShift) at hb_round
  have hb_int := lucas_pred_le_round_div_goldenShift_lt_lucas (n := 5 * k) (by omega : 2 ≤ m)
    (by omega) (by omega)
  rw [← hb_round] at hb_int
  have hb_mod : round ((b : ℝ) * goldenShift) ≡ 0 [ZMOD 5] := by
    rw [← hn_round, Nat.cast_mul, Nat.cast_ofNat]; exact Int.modEq_zero_iff_dvd.mpr ⟨k, rfl⟩
  have hb_dist : Real.distInt ((b : ℝ) * goldenShift) ^ 2 ≤
      4 * Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 3) := by
    have hre : |z.re| =
        (1 / (2 * Real.goldenRatio)) * |((5 * k : ℕ) : ℝ) - (b : ℝ) * goldenShift| :=
      abs_re_reducedFifthSum hsum
    rw [show ((5 * k : ℕ) : ℝ) = ((round ((b : ℝ) * goldenShift) : ℤ) : ℝ) by
      exact_mod_cast hn_round, abs_sub_comm, ← Real.distInt_def] at hre
    have h1 : |z.re| ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [sq_abs, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]; linarith [sq_nonneg z.im]
    rw [hre, mul_pow, div_pow, one_pow, mul_pow] at h1
    have hre_sq : (1 / (4 * Real.goldenRatio ^ 2)) * Real.distInt ((b : ℝ) * goldenShift) ^ 2 ≤
        Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) := (show _ ≤ ‖z‖ ^ 2 by linarith).trans hle
    have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have hpow_split : Real.goldenRatio ^ (2 * m - 1) =
        Real.goldenRatio ^ (2 * m - 3) * Real.goldenRatio ^ 2 := by
      rw [← pow_add, show 2 * m - 3 + 2 = 2 * m - 1 by omega]
    have hmul := mul_le_mul_of_nonneg_left hre_sq (show 0 ≤ 4 * Real.goldenRatio ^ 2 by positivity)
    rw [hpow_split] at hmul; field_simp at hmul ⊢; exact hmul
  have hb_eq : b = Nat.lucas (m - 1) :=
    eq_lucas_pred_of_distInt_mul_goldenShift_sq_le hm (by exact_mod_cast hb_int.1)
      (by exact_mod_cast hb_int.2) hb_mod hb_dist
  have hr_eq := round_lucas_pred_mul_goldenShift (by omega : 5 ≤ m)
  rw [← hb_eq, ← hn_round] at hr_eq
  have h5k : 5 * k = 5 * Nat.fib m := by exact_mod_cast hr_eq
  obtain rfl : k = Nat.fib m := by omega
  exact ⟨rfl, eq_or_star_eq_fibFiveWitnessSum_of_norm_sq_le (by omega : 5 ≤ m) hsum hb_eq hle⟩

/-- For `7 ≤ m` and `Nat.fib m ≤ k < Nat.fib (m + 1)`, every reduced fifth-root sum
`s ∈ reducedFifthSums (5 * k)` satisfies `√5 / φ^{2m - 1} ≤ ‖s‖²`. -/
theorem sqrt_five_div_pow_le_norm_sq_of_fib_interval {m k : ℕ} {s : ℂ} (hm : 7 ≤ m)
    (hlo : Nat.fib m ≤ k) (hhi : k < Nat.fib (m + 1)) (hs : s ∈ reducedFifthSums (5 * k)) :
    Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) ≤ ‖s‖ ^ 2 := by
  rcases le_total (Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1)) (‖s‖ ^ 2) with hge | hle
  · exact hge
  · obtain ⟨-, hs_eq | hstar_eq⟩ :=
      eq_fib_and_witness_of_norm_sq_le_of_fib_interval hm hlo hhi hs hle
    · rw [hs_eq, norm_sq_fibFiveWitnessSum (by omega)]
    · rw [← norm_star s, hstar_eq, norm_sq_fibFiveWitnessSum (by omega)]

/-- For `7 ≤ m`, `Nat.fib m ≤ k < Nat.fib (m + 1)`, and `s ∈ reducedFifthSums (5 * k)`,
`‖s‖² = √5 / φ^{2m - 1}` holds if and only if `k = Nat.fib m` and `s` or `star s` equals
`fibFiveWitnessSum m`. -/
theorem norm_sq_eq_sqrt_five_div_pow_iff_of_fib_interval {m k : ℕ} {s : ℂ} (hm : 7 ≤ m)
    (hlo : Nat.fib m ≤ k) (hhi : k < Nat.fib (m + 1)) (hs : s ∈ reducedFifthSums (5 * k)) :
    ‖s‖ ^ 2 = Real.sqrt 5 / Real.goldenRatio ^ (2 * m - 1) ↔
      k = Nat.fib m ∧ (s = fibFiveWitnessSum m ∨ star s = fibFiveWitnessSum m) := by
  refine ⟨fun heq ↦ eq_fib_and_witness_of_norm_sq_le_of_fib_interval hm hlo hhi hs heq.le, ?_⟩
  rintro ⟨-, hs_eq | hstar_eq⟩
  · rw [hs_eq, norm_sq_fibFiveWitnessSum (by omega)]
  · rw [← norm_star s, hstar_eq, norm_sq_fibFiveWitnessSum (by omega)]

end Papers.arxiv_2607_00825
