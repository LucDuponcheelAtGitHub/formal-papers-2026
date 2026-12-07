module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Le Lan, "Series for $1/\pi$ arising
   from Cauchy product", arXiv:2604.03327, https://arxiv.org/abs/2604.03327. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03327.TableOne

/-!
# Quantitative Disproofs and Repaired Identities for Discrepant Entries in Section 5 / Table 1

Formalizes rigorous disproofs, quantitative rational enclosures, and repaired hypergeometric
identities for the three discrepant series entries in Section 5 (the unnumbered display following
Eq. (5.1), and Table 1) of Roman Le Lan, *Series for $1/\pi$ arising from Cauchy product*
(`arXiv:2604.03327v2`):

1. **Section 5, p. 4 (unnumbered display following Eq. (5.1)) & Table 1, Col 2, Row 2
   (`a = 16854, b = 985, q = -1/250000`)**:
   - `erratum_row7_disproof`: disproves the printed constant in the unnumbered display following
     Eq. (5.1) (Section 5, p. 4) and Table 1, Col 2, Row 2,
     $\frac{750000\sqrt{267}}{7921\pi} < 540$, which is missing a factor of $2$ relative to
     Sun's Eq. (5.1) value $\frac{4500000}{89\sqrt{267}\pi} = \frac{1500000\sqrt{267}}{7921\pi}$.
   - `erratum_row7_enclosure`: proves $98495 / 100 < \text{sum} < 98496 / 100$ (consistent with
     the true value $\frac{1500000\sqrt{267}}{7921\pi} \approx 984.95639$).
   - `erratum_row7_repaired_iff`: proves the exact repaired equivalence
     $$\sum_{n=0}^\infty \text{generalSeriesTerm}\ 16854\ 985\ (-1/250000)\ n =
       \frac{1500000\sqrt{267}}{7921\pi} \iff
       \sum_{k=0}^\infty \text{pochhammerSeriesTerm}\ 14151\ 827\ (-1/250000)\ k =
       \frac{1500\sqrt{3}}{\pi}.$$
2. **Section 5, Table 1, Col 1, Row 3 (`a = 17, b = 1, q = -1/16`)**:
   - `erratum_row3_disproof`: disproves the printed value
     $\frac{16\sqrt{51}}{17\pi} > \frac{28}{17} > 1$.
   - `erratum_row3_enclosure`: proves $35 / 100 < \text{sum} < 39 / 100$ (consistent with the
     numerical value $\approx 0.372917$).
   - `erratum_row3_reduction`: proves the exact reduction to
     $\frac{34}{17\sqrt{17}} \sum_{k=0}^\infty \text{pochhammerSeriesTerm}\ 34\ 1\ (-1/16)\ k$.
3. **Section 5, Table 1, Col 2, Row 4 (`a = 363, b = 38, q = 4/125`)**:
   - `erratum_row9_disproof`: disproves the printed value $\frac{17\sqrt{15}}{2\pi} < 12$.
   - `erratum_row9_enclosure`: proves $462 / 10 < \text{sum} < 47$ (consistent with the
     true value $\frac{75\sqrt{15}}{2\pi} \approx 46.23033$).
   - `erratum_row9_repaired_iff`: proves the exact repaired equivalence
     $$\sum_{n=0}^\infty \text{generalSeriesTerm}\ 363\ 38\ (4/125)\ n =
       \frac{75\sqrt{15}}{2\pi} \iff
       \sum_{k=0}^\infty \text{pochhammerSeriesTerm}\ 33\ 4\ (4/125)\ k =
       \frac{15\sqrt{3}}{2\pi}.$$

## Main declarations

* `Papers.arxiv_2604_03327.erratum_row7_disproof`
* `Papers.arxiv_2604_03327.erratum_row7_enclosure`
* `Papers.arxiv_2604_03327.erratum_row7_repaired_iff`
* `Papers.arxiv_2604_03327.erratum_row3_disproof`
* `Papers.arxiv_2604_03327.erratum_row3_enclosure`
* `Papers.arxiv_2604_03327.erratum_row3_reduction`
* `Papers.arxiv_2604_03327.erratum_row9_disproof`
* `Papers.arxiv_2604_03327.erratum_row9_enclosure`
* `Papers.arxiv_2604_03327.erratum_row9_repaired_iff`

## Source correspondence

* `arXiv:2604.03327v2`, Section 5 (Eq. (5.1) and the unnumbered display following Eq. (5.1))
  and Table 1 (Col 1 Row 3, Col 2 Row 2, Col 2 Row 4). See also `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2604_03327

open Filter Finset
open scoped Nat

noncomputable section

private lemma innerBinomCoeff_three : innerBinomCoeff 3 = 42409 / 104976 := by
  simp only [innerBinomCoeff_def, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
    Nat.sub_self, zero_add]
  have hc2 : ∀ r : ℚ, Ring.choose r 2 = r * (r - 1) / 2 := rat_choose_two
  have hc3 : ∀ r : ℚ, Ring.choose r 3 = r * (r - 1) * (r - 2) / 6 := by
    intro r
    rw [rat_choose_succ r 2, hc2]
    ring
  simp only [Ring.choose_zero_right, Ring.choose_one_right, hc2, hc3]
  norm_num

private lemma rpow_neg_three_halves_of_sq_err {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hsq : x * y ^ 2 = 1) :
    x ^ (-(3 / 2 : ℝ)) = y ^ 3 := by
  have hr12 : x ^ (-(1 / 2 : ℝ)) = y := by
    have hpos : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
    have hprod : (x ^ (-(1 / 2 : ℝ))) ^ 2 = y ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
      have hx_ne : x ≠ 0 := hx.ne'
      field_simp [hx_ne] at hsq ⊢
      linarith
    nlinarith
  have hexp : -(3 / 2 : ℝ) = (-(1 / 2 : ℝ)) * (3 : ℕ) := by norm_num
  rw [hexp, Real.rpow_mul hx.le, hr12, Real.rpow_natCast]

private lemma tail_bound_from_two {f : ℕ → ℝ} (hf : Summable f) {r B : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ n : ℕ, 2 ≤ n → |f n| ≤ B * r ^ n) :
    f 0 + f 1 - B * r ^ 2 / (1 - r) ≤ ∑' n : ℕ, f n ∧
      ∑' n : ℕ, f n ≤ f 0 + f 1 + B * r ^ 2 / (1 - r) := by
  have hgeom : HasSum (fun k : ℕ ↦ B * r ^ (k + 2)) (B * r ^ 2 / (1 - r)) := by
    have hg : HasSum (fun k : ℕ ↦ B * r ^ 2 * r ^ k) (B * r ^ 2 * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0 hr1).mul_left (B * r ^ 2)
    convert hg using 1
    · ext k; rw [pow_add]; ring
    · ring
  have hsum1 : Summable (fun k : ℕ ↦ f (k + 1)) := (summable_nat_add_iff 1).mpr hf
  have hsum2 : Summable (fun k : ℕ ↦ f (k + 2)) := (summable_nat_add_iff 2).mpr hf
  have hsplit : ∑' n : ℕ, f n = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
    rw [hf.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    ring
  have htail_abs : |∑' k : ℕ, f (k + 2)| ≤ B * r ^ 2 / (1 - r) := by
    have hnorm2 : Summable (fun k : ℕ ↦ ‖f (k + 2)‖) := by
      simpa only [Real.norm_eq_abs] using Summable.abs hsum2
    calc
      |∑' k : ℕ, f (k + 2)| = ‖∑' k : ℕ, f (k + 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f (k + 2)‖ := norm_tsum_le_tsum_norm hnorm2
      _ = ∑' k : ℕ, |f (k + 2)| := by simp only [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, B * r ^ (k + 2) :=
          (Summable.abs hsum2).tsum_le_tsum (fun k ↦ hbound (k + 2) (by omega)) hgeom.summable
      _ = B * r ^ 2 / (1 - r) := hgeom.tsum_eq
  exact ⟨by linarith [(abs_le.mp htail_abs).1], by linarith [(abs_le.mp htail_abs).2]⟩

private lemma tail_bound_from_three {f : ℕ → ℝ} (hf : Summable f) {r B : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ n : ℕ, 3 ≤ n → |f n| ≤ B * r ^ n) :
    ∑' n : ℕ, f n ≤ f 0 + f 1 + f 2 + B * r ^ 3 / (1 - r) := by
  have hgeom : HasSum (fun k : ℕ ↦ B * r ^ (k + 3)) (B * r ^ 3 / (1 - r)) := by
    have hg : HasSum (fun k : ℕ ↦ B * r ^ 3 * r ^ k) (B * r ^ 3 * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0 hr1).mul_left (B * r ^ 3)
    convert hg using 1
    · ext k; rw [pow_add]; ring
    · ring
  have hsum1 : Summable (fun k : ℕ ↦ f (k + 1)) := (summable_nat_add_iff 1).mpr hf
  have hsum2 : Summable (fun k : ℕ ↦ f (k + 2)) := (summable_nat_add_iff 2).mpr hf
  have hsum3 : Summable (fun k : ℕ ↦ f (k + 3)) := (summable_nat_add_iff 3).mpr hf
  have hsplit : ∑' n : ℕ, f n = f 0 + f 1 + f 2 + ∑' k : ℕ, f (k + 3) := by
    rw [hf.tsum_eq_zero_add, hsum1.tsum_eq_zero_add, hsum2.tsum_eq_zero_add]
    ring
  have htail_abs : |∑' k : ℕ, f (k + 3)| ≤ B * r ^ 3 / (1 - r) := by
    have hnorm3 : Summable (fun k : ℕ ↦ ‖f (k + 3)‖) := by
      simpa only [Real.norm_eq_abs] using Summable.abs hsum3
    calc
      |∑' k : ℕ, f (k + 3)| = ‖∑' k : ℕ, f (k + 3)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f (k + 3)‖ := norm_tsum_le_tsum_norm hnorm3
      _ = ∑' k : ℕ, |f (k + 3)| := by simp only [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, B * r ^ (k + 3) :=
          (Summable.abs hsum3).tsum_le_tsum (fun k ↦ hbound (k + 3) (by omega)) hgeom.summable
      _ = B * r ^ 3 / (1 - r) := hgeom.tsum_eq
  linarith [(abs_le.mp htail_abs).2]

private lemma tail_bound_from_four {f : ℕ → ℝ} (hf : Summable f) {r B : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ n : ℕ, 4 ≤ n → |f n| ≤ B * r ^ n) :
    f 0 + f 1 + f 2 + f 3 - B * r ^ 4 / (1 - r) ≤ ∑' n : ℕ, f n ∧
      ∑' n : ℕ, f n ≤ f 0 + f 1 + f 2 + f 3 + B * r ^ 4 / (1 - r) := by
  have hgeom : HasSum (fun k : ℕ ↦ B * r ^ (k + 4)) (B * r ^ 4 / (1 - r)) := by
    have hg : HasSum (fun k : ℕ ↦ B * r ^ 4 * r ^ k) (B * r ^ 4 * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0 hr1).mul_left (B * r ^ 4)
    convert hg using 1
    · ext k; rw [pow_add]; ring
    · ring
  have hsum1 : Summable (fun k : ℕ ↦ f (k + 1)) := (summable_nat_add_iff 1).mpr hf
  have hsum2 : Summable (fun k : ℕ ↦ f (k + 2)) := (summable_nat_add_iff 2).mpr hf
  have hsum3 : Summable (fun k : ℕ ↦ f (k + 3)) := (summable_nat_add_iff 3).mpr hf
  have hsum4 : Summable (fun k : ℕ ↦ f (k + 4)) := (summable_nat_add_iff 4).mpr hf
  have hsplit : ∑' n : ℕ, f n = f 0 + f 1 + f 2 + f 3 + ∑' k : ℕ, f (k + 4) := by
    rw [hf.tsum_eq_zero_add, hsum1.tsum_eq_zero_add, hsum2.tsum_eq_zero_add, hsum3.tsum_eq_zero_add]
    ring
  have htail_abs : |∑' k : ℕ, f (k + 4)| ≤ B * r ^ 4 / (1 - r) := by
    have hnorm4 : Summable (fun k : ℕ ↦ ‖f (k + 4)‖) := by
      simpa only [Real.norm_eq_abs] using Summable.abs hsum4
    calc
      |∑' k : ℕ, f (k + 4)| = ‖∑' k : ℕ, f (k + 4)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f (k + 4)‖ := norm_tsum_le_tsum_norm hnorm4
      _ = ∑' k : ℕ, |f (k + 4)| := by simp only [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, B * r ^ (k + 4) :=
          (Summable.abs hsum4).tsum_le_tsum (fun k ↦ hbound (k + 4) (by omega)) hgeom.summable
      _ = B * r ^ 4 / (1 - r) := hgeom.tsum_eq
  exact ⟨by linarith [(abs_le.mp htail_abs).1], by linarith [(abs_le.mp htail_abs).2]⟩

/-! ### Table 1, Col 2, Row 2 / Section 5 display following Eq. (5.1) (`a = 16854, b = 985, q =
-1/250000`) -/

/-- **Sharp quantitative enclosure for Section 5 / Table 1, Col 2, Row 2** (`a = 16854, b = 985,
q = -1 / 250000`): the true series sum lies strictly between `98495 / 100` (`984.95`) and
`98496 / 100` (`984.96`), matching $\frac{1500000\sqrt{267}}{7921\pi} \approx 984.95639$. -/
theorem erratum_row7_enclosure :
    (98495 / 100 : ℝ) < ∑' n : ℕ, generalSeriesTerm 16854 985 (-1 / 250000) n ∧
      ∑' n : ℕ, generalSeriesTerm 16854 985 (-1 / 250000) n < (98496 / 100 : ℝ) := by
  have hsum := summable_generalSeriesTerm 16854 985 (q := -1 / 250000) (by norm_num)
  have h0 : generalSeriesTerm 16854 985 (-1 / 250000) 0 = 985 := by
    simp [generalSeriesTerm_def, innerBinomCoeff_zero]
  have h1 : generalSeriesTerm 16854 985 (-1 / 250000) 1 = -196229 / 4500000 := by
    simp only [generalSeriesTerm_def, innerBinomCoeff_one, Nat.cast_one, pow_one]
    norm_num
  have hbound : ∀ n : ℕ, 2 ≤ n →
      |generalSeriesTerm 16854 985 (-1 / 250000) n| ≤ (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n hn
    rw [generalSeriesTerm_def, abs_mul, abs_mul, abs_pow]
    obtain ⟨hc0, hc1⟩ := innerBinomCoeff_real_bounds n
    rw [abs_of_nonneg hc0]
    have hq : |((-1 / 250000 : ℚ) : ℝ)| = 1 / 250000 := by norm_num
    rw [hq]
    have hpoly : |(16854 : ℝ) * (n : ℝ) + 985| ≤ 18000 * ((n : ℝ) + 1) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hpow : 18000000 * ((n : ℝ) + 1) ^ 2 ≤ (125000 : ℝ) ^ n := by
      clear hc0 hc1 hpoly
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hstep : 18000000 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            125000 * (18000000 * ((k : ℝ) + 1) ^ 2) := by
          push_cast
          nlinarith
        calc
          18000000 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2
              ≤ 125000 * (18000000 * ((k : ℝ) + 1) ^ 2) := hstep
          _ ≤ 125000 * (125000 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (125000 : ℝ) ^ (k + 1) := by rw [pow_succ']
    calc
      |((16854 : ℤ) : ℝ) * (n : ℝ) + (985 : ℤ)| * (1 / 250000 : ℝ) ^ n * (innerBinomCoeff n : ℝ)
          ≤ (18000 * ((n : ℝ) + 1)) * (1 / 250000 : ℝ) ^ n * ((n : ℝ) + 1) := by
            push_cast
            gcongr
      _ = (1 / 1000 : ℝ) * ((18000000 * ((n : ℝ) + 1) ^ 2) / (125000 : ℝ) ^ n) *
            (1 / 2 : ℝ) ^ n := by
            have h250 : (1 / 250000 : ℝ) ^ n = (1 / 125000 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
              rw [← mul_pow]; norm_num
            rw [h250, one_div_pow, div_eq_mul_inv]
            ring
      _ ≤ (1 / 1000 : ℝ) * 1 * (1 / 2 : ℝ) ^ n := by
            gcongr
            exact (div_le_one (by positivity)).mpr hpow
      _ = (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
  obtain ⟨hlo, hhi⟩ := tail_bound_from_two hsum (r := 1 / 2) (B := 1 / 1000)
    (by norm_num) (by norm_num) hbound
  rw [h0, h1] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- **Disproof of Section 5 (unnumbered display following Eq. (5.1)) / Table 1, Col 2, Row 2**
(`a = 16854, b = 985, q = -1 / 250000`): the series sum exceeds `984.95`, whereas the author's
misprinted right-hand side `750000 * √267 / (7921 * π) < 540` drops a factor of `2` (Sun's
Eq. (5.1) writes `4500000 / (89 * √267 * π) = 1500000 * √267 / (7921 * π)`, while the unnumbered
display following Eq. (5.1) on p. 4 and Table 1, Col 2, Row 2 misprint `750000` in place of
`1500000`). -/
theorem erratum_row7_disproof :
    ∑' n : ℕ, generalSeriesTerm 16854 985 (-1 / 250000) n ≠
      750000 * Real.sqrt 267 / (7921 * Real.pi) := by
  have hlower : (98495 / 100 : ℝ) < ∑' n : ℕ, generalSeriesTerm 16854 985 (-1 / 250000) n :=
    erratum_row7_enclosure.1
  have hupper : 750000 * Real.sqrt 267 / (7921 * Real.pi) < 540 := by
    have hsqrt : Real.sqrt 267 < 17 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : (0 : ℝ) < 7921 * Real.pi := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith
  linarith

/-- **Repaired identity equivalence for Section 5 / Table 1, Col 2, Row 2** (`a = 16854, b = 985,
q = -1 / 250000, α_repaired = 1500000√267 / 7921`): proves unconditionally that the repaired
Table 1 identity holds if and only if Guillera's Table 3 identity
$\sum_{k=0}^\infty (14151k+827)(-1/250000)^k \frac{(1/2)_k(1/3)_k(2/3)_k}{k!^3} =
\frac{1500\sqrt{3}}{\pi}$ holds. -/
theorem erratum_row7_repaired_iff :
    ∑' n : ℕ, generalSeriesTerm 16854 985 (-1 / 250000) n =
        1500000 * Real.sqrt 267 / (7921 * Real.pi) ↔
      ∑' k : ℕ, pochhammerSeriesTerm 14151 827 (-1 / 250000) k =
        1500 * Real.sqrt 3 / Real.pi := by
  rw [generalSeriesTerm_tsum_eq_pochhammer 16854 985 (by norm_num)]
  have hr : (1 - ((-1 / 250000 : ℚ) : ℝ)) ^ (-(3 / 2 : ℝ)) =
      (500 / (53 * Real.sqrt 89) : ℝ) ^ 3 := by
    apply rpow_neg_three_halves_of_sq_err
    · norm_num
    · positivity
    · push_cast
      have hsq : Real.sqrt 89 ^ 2 = 89 := Real.sq_sqrt (by norm_num)
      calc
        (1 - (-1 / 250000 : ℝ)) * (500 / (53 * Real.sqrt 89)) ^ 2
          = (250001 / 250000) * (250000 / (2809 * Real.sqrt 89 ^ 2)) := by ring
        _ = (250001 / 250000) * (250000 / (2809 * 89)) := by rw [hsq]
        _ = 1 := by norm_num
  rw [hr]
  have hterm :
      (fun k : ℕ ↦
        pochhammerSeriesTerm
          ((16854 : ℤ) * (1 - ((-1 / 250000 : ℚ) : ℝ)))
          ((985 : ℤ) * (1 - ((-1 / 250000 : ℚ) : ℝ)) +
            (16854 : ℤ) * ((-1 / 250000 : ℚ) : ℝ) / 2)
          (-1 / 250000) k) =
      fun k : ℕ ↦ (148877 / 125000 : ℝ) * pochhammerSeriesTerm 14151 827 (-1 / 250000) k := by
    ext k
    simp only [pochhammerSeriesTerm_def]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  have hsq : Real.sqrt 89 ^ 2 = 89 := Real.sq_sqrt (by norm_num)
  have hsqrt267 : Real.sqrt 267 = Real.sqrt 89 * Real.sqrt 3 := by
    rw [show (267 : ℝ) = 89 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hs89_ne : Real.sqrt 89 ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hred :
      (500 / (53 * Real.sqrt 89)) ^ 3 *
        (148877 / 125000 * ∑' k : ℕ, pochhammerSeriesTerm 14151 827 (-1 / 250000) k) =
      1000 / (89 * Real.sqrt 89) *
        ∑' k : ℕ, pochhammerSeriesTerm 14151 827 (-1 / 250000) k := by
    calc
      (500 / (53 * Real.sqrt 89)) ^ 3 *
          (148877 / 125000 * ∑' k : ℕ, pochhammerSeriesTerm 14151 827 (-1 / 250000) k)
        = (1000 / (Real.sqrt 89 ^ 2 * Real.sqrt 89)) *
            ∑' k : ℕ, pochhammerSeriesTerm 14151 827 (-1 / 250000) k := by
            field_simp [hs89_ne]
            ring
      _ = 1000 / (89 * Real.sqrt 89) *
            ∑' k : ℕ, pochhammerSeriesTerm 14151 827 (-1 / 250000) k := by rw [hsq]
  rw [hred]
  have hfac_ne : (1000 / (89 * Real.sqrt 89) : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    apply mul_left_cancel₀ hfac_ne
    rw [h, hsqrt267]
    field_simp [hs89_ne, hpi_ne]
    nlinarith [hsq]
  · intro h
    rw [h, hsqrt267]
    field_simp [hs89_ne, hpi_ne]
    nlinarith [hsq]

/-! ### Table 1, Col 1, Row 3 (`a = 17, b = 1, q = -1/16`) -/

/-- **Sharp quantitative enclosure for Section 5 / Table 1, Col 1, Row 3** (`a = 17, b = 1, q =
-1 / 16`):
the true series sum lies strictly between `35 / 100` and `39 / 100` (its numerical value is
approximately `0.372917`). -/
theorem erratum_row3_enclosure :
    (35 / 100 : ℝ) < ∑' n : ℕ, generalSeriesTerm 17 1 (-1 / 16) n ∧
      ∑' n : ℕ, generalSeriesTerm 17 1 (-1 / 16) n < (39 / 100 : ℝ) := by
  have hsum := summable_generalSeriesTerm 17 1 (q := -1 / 16) (by norm_num)
  have h0 : generalSeriesTerm 17 1 (-1 / 16) 0 = 1 := by
    simp [generalSeriesTerm_def, innerBinomCoeff_zero]
  have h1 : generalSeriesTerm 17 1 (-1 / 16) 1 = -11 / 16 := by
    simp only [generalSeriesTerm_def, innerBinomCoeff_one, Nat.cast_one, pow_one]
    norm_num
  have h2 : generalSeriesTerm 17 1 (-1 / 16) 2 = 3605 / 55296 := by
    simp only [generalSeriesTerm_def, innerBinomCoeff_two]
    push_cast
    norm_num
  have h3 : generalSeriesTerm 17 1 (-1 / 16) 3 = -551317 / 107495424 := by
    simp only [generalSeriesTerm_def, innerBinomCoeff_three]
    push_cast
    norm_num
  have hbound : ∀ n : ℕ, 4 ≤ n →
      |generalSeriesTerm 17 1 (-1 / 16) n| ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n hn
    rw [generalSeriesTerm_def, abs_mul, abs_mul, abs_pow]
    obtain ⟨hc0, hc1⟩ := innerBinomCoeff_real_bounds n
    rw [abs_of_nonneg hc0]
    have hq : |((-1 / 16 : ℚ) : ℝ)| = 1 / 16 := by norm_num
    rw [hq]
    have hpoly : |(17 : ℝ) * (n : ℝ) + 1| ≤ 18 * ((n : ℝ) + 1) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hpow : 144 * ((n : ℝ) + 1) ^ 2 ≤ (8 : ℝ) ^ n := by
      clear hc0 hc1 hpoly
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
        have hstep : 144 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            8 * (144 * ((k : ℝ) + 1) ^ 2) := by
          push_cast
          nlinarith
        calc
          144 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2
              ≤ 8 * (144 * ((k : ℝ) + 1) ^ 2) := hstep
          _ ≤ 8 * (8 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (8 : ℝ) ^ (k + 1) := by rw [pow_succ']
    calc
      |((17 : ℤ) : ℝ) * (n : ℝ) + (1 : ℤ)| * (1 / 16 : ℝ) ^ n * (innerBinomCoeff n : ℝ)
          ≤ (18 * ((n : ℝ) + 1)) * (1 / 16 : ℝ) ^ n * ((n : ℝ) + 1) := by
            push_cast
            gcongr
      _ = (1 / 8 : ℝ) * ((144 * ((n : ℝ) + 1) ^ 2) / (8 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by
            have h16 : (1 / 16 : ℝ) ^ n = (1 / 8 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
              rw [← mul_pow]; norm_num
            rw [h16, one_div_pow, div_eq_mul_inv]
            ring
      _ ≤ (1 / 8 : ℝ) * 1 * (1 / 2 : ℝ) ^ n := by
            gcongr
            exact (div_le_one (by positivity)).mpr hpow
      _ = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
  obtain ⟨hlo, hhi⟩ := tail_bound_from_four hsum (r := 1 / 2) (B := 1 / 8)
    (by norm_num) (by norm_num) hbound
  rw [h0, h1, h2, h3] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- **Disproof of Section 5, Table 1, Col 1, Row 3** (`a = 17, b = 1, q = -1 / 16`):
the series sum is strictly less than `39 / 100 < 1`, whereas `16 * √51 / (17 * π) > 1`. -/
theorem erratum_row3_disproof :
    ∑' n : ℕ, generalSeriesTerm 17 1 (-1 / 16) n ≠
      16 * Real.sqrt 51 / (17 * Real.pi) := by
  have hupper : ∑' n : ℕ, generalSeriesTerm 17 1 (-1 / 16) n < 1 := by
    linarith [erratum_row3_enclosure.2]
  have hlower : (1 : ℝ) < 16 * Real.sqrt 51 / (17 * Real.pi) := by
    have hsqrt : (7 : ℝ) < Real.sqrt 51 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hden : (0 : ℝ) < 17 * Real.pi := by positivity
    rw [one_lt_div hden]
    nlinarith
  linarith

/-- **Hypergeometric reduction for Section 5 / Table 1, Col 1, Row 3** (`a = 17, b = 1, q = -1 /
16`):
reduces the series to `(34 / (17 * √17)) * ∑' k, pochhammerSeriesTerm 34 1 (-1 / 16) k` (showing
that `(a, b) = (17, 1)` produces numerator `34 k + 1` rather than Guillera's `51 k + 7` singular
ratio). -/
theorem erratum_row3_reduction :
    ∑' n : ℕ, generalSeriesTerm 17 1 (-1 / 16) n =
      34 / (17 * Real.sqrt 17) * ∑' k : ℕ, pochhammerSeriesTerm 34 1 (-1 / 16) k := by
  rw [generalSeriesTerm_tsum_eq_pochhammer 17 1 (by norm_num)]
  have hr : (1 - ((-1 / 16 : ℚ) : ℝ)) ^ (-(3 / 2 : ℝ)) = (4 / Real.sqrt 17 : ℝ) ^ 3 := by
    apply rpow_neg_three_halves_of_sq_err
    · norm_num
    · positivity
    · push_cast
      have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      calc
        (1 - (-1 / 16 : ℝ)) * (4 / Real.sqrt 17) ^ 2
          = (17 / 16) * (16 / Real.sqrt 17 ^ 2) := by ring
        _ = (17 / 16) * (16 / 17) := by rw [hsq]
        _ = 1 := by norm_num
  rw [hr]
  have hterm :
      (fun k : ℕ ↦
        pochhammerSeriesTerm
          ((17 : ℤ) * (1 - ((-1 / 16 : ℚ) : ℝ)))
          ((1 : ℤ) * (1 - ((-1 / 16 : ℚ) : ℝ)) + (17 : ℤ) * ((-1 / 16 : ℚ) : ℝ) / 2)
          (-1 / 16) k) =
      fun k : ℕ ↦ (17 / 32 : ℝ) * pochhammerSeriesTerm 34 1 (-1 / 16) k := by
    ext k
    simp only [pochhammerSeriesTerm_def]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs17_ne : Real.sqrt 17 ≠ 0 := by positivity
  calc
    (4 / Real.sqrt 17) ^ 3 * (17 / 32 * ∑' k : ℕ, pochhammerSeriesTerm 34 1 (-1 / 16) k)
      = (34 / (Real.sqrt 17 ^ 2 * Real.sqrt 17)) *
          ∑' k : ℕ, pochhammerSeriesTerm 34 1 (-1 / 16) k := by
          field_simp [hs17_ne]
          ring
    _ = 34 / (17 * Real.sqrt 17) *
          ∑' k : ℕ, pochhammerSeriesTerm 34 1 (-1 / 16) k := by
          rw [hsq]

/-! ### Table 1, Col 2, Row 4 (`a = 363, b = 38, q = 4/125`) -/

/-- **Sharp quantitative enclosure for Section 5 / Table 1, Col 2, Row 4** (`a = 363, b = 38,
q = 4 / 125`): the true series sum lies strictly between `462 / 10` (`46.2`) and `47`, matching
$\frac{75\sqrt{15}}{2\pi} \approx 46.23033$. -/
theorem erratum_row9_enclosure :
    (462 / 10 : ℝ) < ∑' n : ℕ, generalSeriesTerm 363 38 (4 / 125) n ∧
      ∑' n : ℕ, generalSeriesTerm 363 38 (4 / 125) n < 47 := by
  have hsum := summable_generalSeriesTerm 363 38 (q := 4 / 125) (by norm_num)
  have hnonneg : ∀ n : ℕ, 0 ≤ generalSeriesTerm 363 38 (4 / 125) n := by
    intro n
    rw [generalSeriesTerm_def]
    obtain ⟨hc0, _⟩ := innerBinomCoeff_real_bounds n
    have hlin : (0 : ℝ) ≤ (363 : ℝ) * (n : ℝ) + 38 := by positivity
    have hq : (0 : ℝ) ≤ ((4 / 125 : ℚ) : ℝ) ^ n := by positivity
    exact mul_nonneg (mul_nonneg hlin hq) hc0
  have h0 : generalSeriesTerm 363 38 (4 / 125) 0 = 38 := by
    simp [generalSeriesTerm_def, innerBinomCoeff_zero]
  have h1 : generalSeriesTerm 363 38 (4 / 125) 1 = 8822 / 1125 := by
    simp only [generalSeriesTerm_def, innerBinomCoeff_one, Nat.cast_one, pow_one]
    norm_num
  have h2 : generalSeriesTerm 363 38 (4 / 125) 2 = 157384 / 421875 := by
    simp only [generalSeriesTerm_def, innerBinomCoeff_two]
    push_cast
    norm_num
  have hlower : (462 / 10 : ℝ) < ∑' n : ℕ, generalSeriesTerm 363 38 (4 / 125) n := by
    have hfin : (∑ i ∈ Finset.range 3, generalSeriesTerm 363 38 (4 / 125) i) ≤
        ∑' n : ℕ, generalSeriesTerm 363 38 (4 / 125) n :=
      hsum.sum_le_tsum (Finset.range 3) fun k _ ↦ hnonneg k
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2] at hfin
    linarith
  have hbound : ∀ n : ℕ, 3 ≤ n →
      |generalSeriesTerm 363 38 (4 / 125) n| ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n hn
    rw [abs_of_nonneg (hnonneg n), generalSeriesTerm_def]
    obtain ⟨hc0, hc1⟩ := innerBinomCoeff_real_bounds n
    have hlin : (363 : ℝ) * (n : ℝ) + 38 ≤ 363 * ((n : ℝ) + 1) := by linarith
    have hpow : 363 * ((n : ℝ) + 1) ^ 2 ≤ 2 * (125 / 8 : ℝ) ^ n := by
      clear hc0 hc1 hlin
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have hstep : 363 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            (125 / 8 : ℝ) * (363 * ((k : ℝ) + 1) ^ 2) := by
          push_cast
          nlinarith
        calc
          363 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2
              ≤ (125 / 8 : ℝ) * (363 * ((k : ℝ) + 1) ^ 2) := hstep
          _ ≤ (125 / 8 : ℝ) * (2 * (125 / 8 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 2 * (125 / 8 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
    calc
      (((363 : ℤ) : ℝ) * (n : ℝ) + (38 : ℤ)) * ((4 / 125 : ℚ) : ℝ) ^ n *
          (innerBinomCoeff n : ℝ)
          ≤ (363 * ((n : ℝ) + 1)) * (4 / 125 : ℝ) ^ n * ((n : ℝ) + 1) := by
            push_cast
            gcongr
      _ = (363 * ((n : ℝ) + 1) ^ 2) / (125 / 8 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
            have h4125 : (4 / 125 : ℝ) ^ n = (8 / 125 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
              rw [← mul_pow]; norm_num
            rw [h4125, div_pow, div_pow, div_pow]
            field_simp
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
            gcongr
            exact (div_le_iff₀ (by positivity)).mpr hpow
  have hupper_tail := tail_bound_from_three hsum (r := 1 / 2) (B := 2) (by norm_num) (by norm_num)
    hbound
  rw [h0, h1, h2] at hupper_tail
  exact ⟨hlower, by linarith⟩

/-- **Disproof of Section 5, Table 1, Col 2, Row 4** (`a = 363, b = 38, q = 4 / 125`):
the series sum exceeds `46.2`, whereas `17 * √15 / (2 * π) < 12`. -/
theorem erratum_row9_disproof :
    ∑' n : ℕ, generalSeriesTerm 363 38 (4 / 125) n ≠
      17 * Real.sqrt 15 / (2 * Real.pi) := by
  have hlower : (462 / 10 : ℝ) < ∑' n : ℕ, generalSeriesTerm 363 38 (4 / 125) n :=
    erratum_row9_enclosure.1
  have hupper : 17 * Real.sqrt 15 / (2 * Real.pi) < 12 := by
    have hsqrt : Real.sqrt 15 < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith
  linarith

/-- **Repaired identity equivalence for Section 5 / Table 1, Col 2, Row 4** (`a = 363, b = 38,
q = 4 / 125, α_repaired = 75√15 / 2`): proves unconditionally that the repaired Table 1
identity holds if and only if Guillera's Table 3 identity
$\sum_{k=0}^\infty (33k+4)(4/125)^k \frac{(1/2)_k(1/3)_k(2/3)_k}{k!^3} =
\frac{15\sqrt{3}}{2\pi}$ holds. -/
theorem erratum_row9_repaired_iff :
    ∑' n : ℕ, generalSeriesTerm 363 38 (4 / 125) n = 75 * Real.sqrt 15 / (2 * Real.pi) ↔
      ∑' k : ℕ, pochhammerSeriesTerm 33 4 (4 / 125) k = 15 * Real.sqrt 3 / (2 * Real.pi) := by
  rw [generalSeriesTerm_tsum_eq_pochhammer 363 38 (by norm_num)]
  have hr : (1 - ((4 / 125 : ℚ) : ℝ)) ^ (-(3 / 2 : ℝ)) = (5 * Real.sqrt 5 / 11 : ℝ) ^ 3 := by
    apply rpow_neg_three_halves_of_sq_err
    · norm_num
    · positivity
    · push_cast
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      calc
        (1 - (4 / 125 : ℝ)) * (5 * Real.sqrt 5 / 11) ^ 2
          = (121 / 125) * (25 * Real.sqrt 5 ^ 2 / 121) := by ring
        _ = (121 / 125) * (25 * 5 / 121) := by rw [hsq]
        _ = 1 := by norm_num
  rw [hr]
  have hterm :
      (fun k : ℕ ↦
        pochhammerSeriesTerm
          ((363 : ℤ) * (1 - ((4 / 125 : ℚ) : ℝ)))
          ((38 : ℤ) * (1 - ((4 / 125 : ℚ) : ℝ)) + (363 : ℤ) * ((4 / 125 : ℚ) : ℝ) / 2)
          (4 / 125) k) =
      fun k : ℕ ↦ (1331 / 125 : ℝ) * pochhammerSeriesTerm 33 4 (4 / 125) k := by
    ext k
    simp only [pochhammerSeriesTerm_def]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hred :
      (5 * Real.sqrt 5 / 11) ^ 3 *
        (1331 / 125 * ∑' k : ℕ, pochhammerSeriesTerm 33 4 (4 / 125) k) =
      5 * Real.sqrt 5 * ∑' k : ℕ, pochhammerSeriesTerm 33 4 (4 / 125) k := by
    calc
      (5 * Real.sqrt 5 / 11) ^ 3 *
          (1331 / 125 * ∑' k : ℕ, pochhammerSeriesTerm 33 4 (4 / 125) k)
        = (125 * Real.sqrt 5 ^ 2 * Real.sqrt 5 / 1331) *
            (1331 / 125 * ∑' k : ℕ, pochhammerSeriesTerm 33 4 (4 / 125) k) := by ring
      _ = (125 * 5 * Real.sqrt 5 / 1331) *
            (1331 / 125 * ∑' k : ℕ, pochhammerSeriesTerm 33 4 (4 / 125) k) := by rw [hsq]
      _ = 5 * Real.sqrt 5 * ∑' k : ℕ, pochhammerSeriesTerm 33 4 (4 / 125) k := by ring
  rw [hred]
  have hsqrt15 : Real.sqrt 5 * Real.sqrt 3 = Real.sqrt 15 := by
    rw [show (15 : ℝ) = 5 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hfac_ne : (5 * Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    apply mul_left_cancel₀ hfac_ne
    rw [h, show 5 * Real.sqrt 5 * (15 * Real.sqrt 3 / (2 * Real.pi)) =
      75 * (Real.sqrt 5 * Real.sqrt 3) / (2 * Real.pi) by ring, hsqrt15]
  · intro h
    rw [h, show 5 * Real.sqrt 5 * (15 * Real.sqrt 3 / (2 * Real.pi)) =
      75 * (Real.sqrt 5 * Real.sqrt 3) / (2 * Real.pi) by ring, hsqrt15]

end

end Papers.arxiv_2604_03327
