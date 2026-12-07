module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2603_19212.LowerBarrierVolume
import Papers.arxiv_2603_19212.LowerBoundBarrier
import Papers.arxiv_2603_19212.LowerBoundReduction
import Papers.arxiv_2603_19212.Propinquity

/-!
# Lower Bound Assembly (Lower Bound of Proposition 1.4)

Formalization under standard Lean axioms of the lower bound of Proposition 1.4
of Jeremy Schlitt, *Multiplication tables for integers with restricted prime factors*
(`arXiv:2603.19212v2`).

## Main declarations

- `Papers.arxiv_2603_19212.exists_divisorCountIn_lower_poisson`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Section 3, eq., lower bound of Proposition 1.4:
  `exists_divisorCountIn_lower_poisson`

## Formalization Notes

None. (Combines Lemma 3.1 from `LowerBoundReduction.lean`, Lemma 3.6 from
`LowerBoundBarrier.lean`, and the `M`-dependent form of Lemma 3.7 from `LowerBarrierVolume.lean`,
absorbing the `M(c, κ)` dependence into the `c, κ` constant.)
-/

public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Finset

/-! ### Elementary Helpers -/

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h2 : (Real.exp (2 * t))⁻¹ ≤ (1 + 2 * t)⁻¹ := inv_anti₀ (by linarith) h1
  rw [show (-2 * t : ℝ) = -(2 * t) by ring, Real.exp_neg]
  refine h2.trans ?_
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  nlinarith

private lemma thresholdIdx_ge_of_exp_exp {N : ℕ} {y : ℝ}
    (hy : Real.exp (Real.exp ((N : ℝ) * Real.log 2)) < y) : N ≤ thresholdIdx y := by
  rw [thresholdIdx_def]
  apply Nat.le_floor
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.exp ((N : ℝ) * Real.log 2) < Real.log y := by
    rw [← Real.log_exp (Real.exp ((N : ℝ) * Real.log 2))]
    exact Real.log_lt_log (Real.exp_pos _) hy
  have hlog2_lt : (N : ℝ) * Real.log 2 < Real.log (Real.log y) := by
    rw [← Real.log_exp ((N : ℝ) * Real.log 2)]
    exact Real.log_lt_log (Real.exp_pos _) hlog1
  exact (le_div_iff₀ hlog2).mpr hlog2_lt.le

private lemma factorial_mul_pow_le_factorial_add (n j : ℕ) :
    n.factorial * n ^ j ≤ (n + j).factorial := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (n + m + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-! ### Lower Bound of Proposition 1.4 -/

private lemma poissonWeightedSum_le_middle {M v : ℕ} {lam : ℝ}
    (hM : 2 ≤ M) (hv : 4 * M + 2 ≤ v) (hlam1 : 1 ≤ lam)
    (hlam_lo : 4 * (M : ℝ) * ((M + 1).factorial : ℝ) ≤ lam)
    (hlam_hi : lam ≤ 4 * ((v - 2 * M : ℕ) : ℝ)) :
    let vTilde := v - 2 * M
    poissonWeightedSum lam v ≤
      (2 + (2 * (M : ℝ)) * (4 : ℝ) ^ (2 * M)) *
        ∑ k ∈ Finset.Icc (M + 1) vTilde,
          (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) := by
  set vTilde := v - 2 * M
  let a : ℕ → ℝ := fun k ↦
    (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ))
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by dsimp only [a]; positivity
  have hM1_le_vT : M + 1 ≤ vTilde := by omega
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hvT_pos : (0 : ℝ) < (vTilde : ℝ) := by exact_mod_cast (show 0 < vTilde by omega)
  have hsplit1 : Finset.Icc 1 v = Finset.Icc 1 M ∪ Finset.Icc (M + 1) v := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) v) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hsplit2 : Finset.Icc (M + 1) v = Finset.Icc (M + 1) vTilde ∪ Finset.Icc (vTilde + 1) v := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj2 : Disjoint (Finset.Icc (M + 1) vTilde) (Finset.Icc (vTilde + 1) v) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_split : poissonWeightedSum lam v =
      (∑ k ∈ Finset.Icc 1 M, a k) + (∑ k ∈ Finset.Icc (M + 1) vTilde, a k) +
        (∑ k ∈ Finset.Icc (vTilde + 1) v, a k) := by
    rw [poissonWeightedSum_def, hsplit1, Finset.sum_union hdisj1, hsplit2,
      Finset.sum_union hdisj2]
    ring
  have hlow : ∑ k ∈ Finset.Icc 1 M, a k ≤ ∑ k ∈ Finset.Icc (M + 1) vTilde, a k := by
    have hlow_each : ∀ k ∈ Finset.Icc 1 M, a k ≤ lam ^ M := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hpow : lam ^ k ≤ lam ^ M := pow_le_pow_right₀ hlam1 hk'.2
      have hrat : (((v - k + 1 : ℕ) : ℝ)) / (v : ℝ) ≤ 1 := by
        rw [div_le_one hv_pos]
        exact_mod_cast (show v - k + 1 ≤ v by omega)
      calc a k = (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) := rfl
        _ ≤ (lam ^ k / 1) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac1) hrat
              (by positivity) (by positivity)
        _ = lam ^ k := by ring
        _ ≤ lam ^ M := hpow
    have hlow_sum : ∑ k ∈ Finset.Icc 1 M, a k ≤ (M : ℝ) * lam ^ M := by
      calc ∑ k ∈ Finset.Icc 1 M, a k
          ≤ ∑ _k ∈ Finset.Icc 1 M, lam ^ M := Finset.sum_le_sum hlow_each
        _ = ((Finset.Icc 1 M).card : ℝ) * lam ^ M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (M : ℝ) * lam ^ M := by rw [Nat.card_Icc]; simp
    have haM1 : (M : ℝ) * lam ^ M ≤ a (M + 1) := by
      have hrat_ge : (1 / 2 : ℝ) ≤ (((v - (M + 1) + 1 : ℕ) : ℝ)) / (v : ℝ) := by
        rw [div_le_div_iff₀ two_pos hv_pos]
        have : v ≤ 2 * (v - (M + 1) + 1) := by omega
        have : (v : ℝ) ≤ 2 * ((v - (M + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hstep : (M : ℝ) * lam ^ M ≤
          (lam ^ (M + 1) / ((M + 1).factorial : ℝ)) * (1 / 2 : ℝ) := by
        rw [pow_succ, mul_one_div, div_div,
          le_div_iff₀ (by positivity : (0 : ℝ) < ((M + 1).factorial : ℝ) * 2)]
        have hnn : 0 ≤ lam ^ M := by positivity
        calc (M : ℝ) * lam ^ M * (((M + 1).factorial : ℝ) * 2)
            = lam ^ M * (2 * (M : ℝ) * ((M + 1).factorial : ℝ)) := by ring
          _ ≤ lam ^ M * lam := mul_le_mul_of_nonneg_left (by linarith) hnn
      exact hstep.trans (mul_le_mul_of_nonneg_left hrat_ge (by positivity))
    exact (hlow_sum.trans haM1).trans (Finset.single_le_sum (fun k _ ↦ ha_nn k)
      (Finset.mem_Icc.mpr ⟨le_rfl, hM1_le_vT⟩))
  have hhigh : ∑ k ∈ Finset.Icc (vTilde + 1) v, a k ≤
      (2 * (M : ℝ)) * (4 : ℝ) ^ (2 * M) * ∑ k ∈ Finset.Icc (M + 1) vTilde, a k := by
    have hhigh_each : ∀ k ∈ Finset.Icc (vTilde + 1) v, a k ≤ (4 : ℝ) ^ (2 * M) * a vTilde := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      set j := k - vTilde
      have hk_eq : k = vTilde + j := by omega
      have hj_le : j ≤ 2 * M := by omega
      have hrat : (((v - k + 1 : ℕ) : ℝ)) / (v : ℝ) ≤
          (((v - vTilde + 1 : ℕ) : ℝ)) / (v : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hv_pos.le
        exact_mod_cast (show v - k + 1 ≤ v - vTilde + 1 by omega)
      have hfac_ge : (vTilde.factorial : ℝ) * (vTilde : ℝ) ^ j ≤ ((vTilde + j).factorial : ℝ) := by
        exact_mod_cast factorial_mul_pow_le_factorial_add vTilde j
      have hfac_pos : (0 : ℝ) < (vTilde.factorial : ℝ) * (vTilde : ℝ) ^ j := by positivity
      have hmain : lam ^ k / (k.factorial : ℝ) ≤
          (4 : ℝ) ^ (2 * M) * (lam ^ vTilde / (vTilde.factorial : ℝ)) := by
        have hdiv : lam ^ k / (k.factorial : ℝ) ≤
            lam ^ (vTilde + j) / ((vTilde.factorial : ℝ) * (vTilde : ℝ) ^ j) := by
          rw [hk_eq]
          exact div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_ge
        have hrew : lam ^ (vTilde + j) / ((vTilde.factorial : ℝ) * (vTilde : ℝ) ^ j) =
            (lam / (vTilde : ℝ)) ^ j * (lam ^ vTilde / (vTilde.factorial : ℝ)) := by
          rw [pow_add, div_pow]
          field_simp [hvT_pos.ne', (show (vTilde.factorial : ℝ) ≠ 0 by positivity)]
        have hlam_div : lam / (vTilde : ℝ) ≤ 4 := (div_le_iff₀ hvT_pos).mpr hlam_hi
        have hpow_le : (lam / (vTilde : ℝ)) ^ j ≤ (4 : ℝ) ^ (2 * M) :=
          (pow_le_pow_left₀ (by positivity) hlam_div j).trans
            (pow_le_pow_right₀ (by norm_num) hj_le)
        exact hdiv.trans (by
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hpow_le (by positivity))
      calc a k = (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) := rfl
        _ ≤ ((4 : ℝ) ^ (2 * M) * (lam ^ vTilde / (vTilde.factorial : ℝ))) *
              ((((v - vTilde + 1 : ℕ) : ℝ)) / (v : ℝ)) :=
            mul_le_mul hmain hrat (by positivity) (by positivity)
        _ = (4 : ℝ) ^ (2 * M) * a vTilde := by dsimp only [a]; ring
    have hhigh_sum : ∑ k ∈ Finset.Icc (vTilde + 1) v, a k ≤
        (2 * (M : ℝ)) * ((4 : ℝ) ^ (2 * M) * a vTilde) := by
      calc ∑ k ∈ Finset.Icc (vTilde + 1) v, a k
          ≤ ∑ _k ∈ Finset.Icc (vTilde + 1) v, (4 : ℝ) ^ (2 * M) * a vTilde :=
            Finset.sum_le_sum hhigh_each
        _ = ((Finset.Icc (vTilde + 1) v).card : ℝ) * ((4 : ℝ) ^ (2 * M) * a vTilde) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * (M : ℝ)) * ((4 : ℝ) ^ (2 * M) * a vTilde) := by
            rw [Nat.card_Icc]
            have hcard : v + 1 - (vTilde + 1) = 2 * M := by omega
            rw [hcard]; push_cast; ring
    have havT : a vTilde ≤ ∑ k ∈ Finset.Icc (M + 1) vTilde, a k :=
      Finset.single_le_sum (fun k _ ↦ ha_nn k) (Finset.mem_Icc.mpr ⟨hM1_le_vT, le_rfl⟩)
    calc ∑ k ∈ Finset.Icc (vTilde + 1) v, a k
        ≤ (2 * (M : ℝ)) * (4 : ℝ) ^ (2 * M) * a vTilde := by linarith
      _ ≤ (2 * (M : ℝ)) * (4 : ℝ) ^ (2 * M) * ∑ k ∈ Finset.Icc (M + 1) vTilde, a k :=
          mul_le_mul_of_nonneg_left havT (by positivity)
  rw [hsum_split]
  linarith

/-- **Lower Bound of Proposition 1.4**: for `0 < c ≤ 1/10` and `κ ≥ 2`, there
exist `y₀ > exp(exp 1)` and `C > 0` such that for any prime set `Q` with `HasPrimeDensity Q δ κ`,
`c ≤ δ`, and `y₀ < y ≤ √x`,
`divisorCountIn Q x y (2 * y) ≥ C * (x / ((log x)^(1-δ) * (log y)^(1+δ))) * poissonWeightedSum λ v`,
where `λ = 2 δ log log y` and `v = ⌊(log log y) / log 2⌋₊`. -/
theorem exists_divisorCountIn_lower_poisson {c κ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {x y : ℝ}, y₀ < y → y ≤ Real.sqrt x →
          C * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
              poissonWeightedSum (poissonParam δ y) (thresholdIdx y) ≤
            (divisorCountIn Q x y (2 * y) : ℝ) := by
  classical
  obtain ⟨y₁, C_red, hy₁, hC_red, h31⟩ := exists_divisorCountIn_lower_propinquity hc0 hc1 hκ
  obtain ⟨M₃₆, hM₃₆2, h36⟩ :=
    exists_restricted_propinquity_ge_volume_lowerBarrierRegion hc0 hc1 hκ
  obtain ⟨C₀, hC₀_10, M₃₇, _, h37⟩ := exists_volume_lowerBarrierRegion_ge_thresholdIdx
  let M : ℕ := max M₃₆ M₃₇
  have hM2 : 2 ≤ M := le_trans hM₃₆2 (le_max_left _ _)
  let C_bar : ℝ := C₀ + 1
  have hC_bar_gt2 : 2 < C_bar := by dsimp only [C_bar]; linarith
  obtain ⟨y₂, C₁, hy₂, hC₁, h36M⟩ := h36 (le_max_left M₃₆ M₃₇)
  obtain ⟨y₃, c₁, hc₁, h37M⟩ :=
    h37 (C := C_bar) (by dsimp only [C_bar]; linarith) (le_max_right M₃₆ M₃₇)
  let L₀ : ℝ := max (2 * Real.log 2) ((2 * (M : ℝ) * ((M + 1).factorial : ℝ) + 1) / c)
  let y₄ : ℝ := max (Real.exp (Real.exp (((4 * M + 2 : ℕ) : ℝ) * Real.log 2)))
    (Real.exp (Real.exp L₀))
  let y₀ : ℝ := max (max y₁ y₂) (max y₃ y₄)
  have hy₀_gt : Real.exp (Real.exp 1) < y₀ :=
    lt_of_lt_of_le (lt_of_lt_of_le hy₁ (le_max_left _ _)) (le_max_left _ _)
  let K_tail : ℝ := 2 + (2 * (M : ℝ)) * (4 : ℝ) ^ (2 * M)
  let C_fin : ℝ := C_red * C₁ * c₁ * Real.exp (-2) / ((2 : ℝ) ^ C_bar * K_tail)
  have hK_pos : 0 < K_tail := by dsimp only [K_tail]; positivity
  have hC_fin_pos : 0 < C_fin := by dsimp only [C_fin]; positivity
  refine ⟨y₀, C_fin, hy₀_gt, hC_fin_pos, fun {Q δ} hQ hcδ {x y} hy hyx ↦ ?_⟩
  have hy₁_lt : y₁ < y :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hy₂_lt : y₂ < y :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy₃_lt : y₃ < y :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy₄_lt : y₄ < y :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy_ee : Real.exp (Real.exp 1) < y := lt_trans hy₁ hy₁_lt
  have hv_ge : 4 * M + 2 ≤ thresholdIdx y :=
    thresholdIdx_ge_of_exp_exp (lt_of_le_of_lt (le_max_left _ _) hy₄_lt)
  set v : ℕ := thresholdIdx y
  set vTilde : ℕ := v - 2 * M
  set lam : ℝ := poissonParam δ y
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hδ_pos : 0 < δ := hQ.2.1
  have hδ_le1 : δ ≤ 1 := hQ.2.2.1
  have hL_gt : L₀ < Real.log (Real.log y) := by
    have h1 : Real.exp (Real.exp L₀) < y := lt_of_le_of_lt (le_max_right _ _) hy₄_lt
    have h2 : Real.exp L₀ < Real.log y := by
      rw [← Real.log_exp (Real.exp L₀)]
      exact Real.log_lt_log (Real.exp_pos _) h1
    rw [← Real.log_exp L₀]
    exact Real.log_lt_log (Real.exp_pos _) h2
  have hL_ge2log2 : 2 * Real.log 2 ≤ Real.log (Real.log y) :=
    (le_max_left _ _).trans hL_gt.le
  have hL_pos : 0 < Real.log (Real.log y) := by linarith
  have hlam_lo : 4 * (M : ℝ) * ((M + 1).factorial : ℝ) ≤ lam := by
    have hL_c : (2 * (M : ℝ) * ((M + 1).factorial : ℝ) + 1) / c ≤ Real.log (Real.log y) :=
      (le_max_right _ _).trans hL_gt.le
    have hmul : 2 * (M : ℝ) * ((M + 1).factorial : ℝ) + 1 ≤ c * Real.log (Real.log y) :=
      (div_le_iff₀' hc0).mp hL_c
    rw [show lam = 2 * δ * Real.log (Real.log y) from poissonParam_def δ y]
    nlinarith
  have hlam1 : 1 ≤ lam := by
    have h1 : (1 : ℝ) ≤ 4 * (M : ℝ) * ((M + 1).factorial : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hf1 : (1 : ℝ) ≤ ((M + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (M + 1)
      nlinarith
    exact h1.trans hlam_lo
  have hlam_hi : lam ≤ 4 * (vTilde : ℝ) := by
    have hL_lt : Real.log (Real.log y) < ((v : ℝ) + 1) * Real.log 2 := by
      have hfl : Real.log (Real.log y) / Real.log 2 < (v : ℝ) + 1 := by
        dsimp only [v]; rw [thresholdIdx_def]; exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hlog2).mp hfl
    have hv_le : (v : ℝ) + 1 ≤ 2 * (vTilde : ℝ) := by
      have hnat : v + 1 ≤ 2 * vTilde := by omega
      exact_mod_cast hnat
    rw [show lam = 2 * δ * Real.log (Real.log y) from poissonParam_def δ y]
    nlinarith
  have hpow_lam : ∀ {k : ℕ}, k ≤ v →
      Real.exp (-2) * lam ^ k ≤ (2 * (v : ℝ) * δ * Real.log 2) ^ k := by
    intro k hk
    set L := Real.log (Real.log y)
    set t : ℝ := Real.log 2 / L
    have ht0 : 0 ≤ t := by positivity
    have ht12 : t ≤ 1 / 2 := by
      dsimp only [t]; rw [div_le_iff₀ hL_pos]; linarith
    have hv_gt : L - Real.log 2 < (v : ℝ) * Real.log 2 := by
      have hfl : L / Real.log 2 < (v : ℝ) + 1 := by
        dsimp only [v]; rw [thresholdIdx_def]; exact Nat.lt_floor_add_one _
      have := (div_lt_iff₀ hlog2).mp hfl
      linarith
    have hv_le : (v : ℝ) * Real.log 2 ≤ L := by
      have hfl : (v : ℝ) ≤ L / Real.log 2 := by
        dsimp only [v]; rw [thresholdIdx_def]; exact Nat.floor_le (div_nonneg hL_pos.le hlog2.le)
      exact (le_div_iff₀ hlog2).mp hfl
    have hbase : lam * Real.exp (-2 * t) ≤ 2 * (v : ℝ) * δ * Real.log 2 := by
      have h1 : lam * (1 - t) = 2 * δ * (L - Real.log 2) := by
        rw [show lam = 2 * δ * L from poissonParam_def δ y]
        dsimp only [t]
        field_simp [hL_pos.ne']
      calc lam * Real.exp (-2 * t)
          ≤ lam * (1 - t) :=
            mul_le_mul_of_nonneg_left (exp_neg_two_mul_le_one_sub ht0 ht12) (by linarith)
        _ = 2 * δ * (L - Real.log 2) := h1
        _ ≤ 2 * δ * ((v : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hv_gt.le (by positivity)
        _ = 2 * (v : ℝ) * δ * Real.log 2 := by ring
    have hpow := pow_le_pow_left₀ (by positivity) hbase k
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have hkt : (k : ℝ) * t ≤ 1 := by
      dsimp only [t]
      rw [mul_div_assoc', div_le_iff₀ hL_pos]
      have hkv_r : (k : ℝ) ≤ (v : ℝ) := by exact_mod_cast hk
      nlinarith
    have hexp : Real.exp (-2) ≤ Real.exp ((k : ℝ) * (-2 * t)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-2) * lam ^ k
        ≤ Real.exp ((k : ℝ) * (-2 * t)) * lam ^ k :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = lam ^ k * Real.exp ((k : ℝ) * (-2 * t)) := mul_comm _ _
      _ ≤ (2 * (v : ℝ) * δ * Real.log 2) ^ k := hpow
  -- Choose disjoint `A k` from Lemma 3.6 and apply Lemma 3.7 for each `k ∈ [M+1, vTilde]`
  have h36_spec {k : ℕ} := (h36M hQ hcδ hy₂_lt hC_bar_gt2).2 (k := k)
  have h37_spec {k : ℕ} := (h37M hy₃_lt).2 (k := k)
  let A_of : ℕ → Finset ℕ := fun k ↦
    if hk : M + 1 ≤ k ∧ k ≤ v then (h36_spec hk.1 hk.2).choose else ∅
  have hA_prop : ∀ k ∈ Finset.Icc (M + 1) vTilde,
      (∀ a ∈ A_of k, a ∈ restrictedInts Q ∧ Squarefree a ∧
        (a : ℝ) ≤ y ^ ((1 : ℝ) / 8) ∧ a.primeFactors.card = k) ∧
      C₁ * (2 * (v : ℝ) * δ * Real.log 2) ^ k *
          ((volume (lowerBarrierRegion k M (vTilde : ℝ) C_bar)).toReal / (2 : ℝ) ^ C_bar) ≤
        ∑ a ∈ A_of k, divisorPropinquity a / (a : ℝ) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hcond : M + 1 ≤ k ∧ k ≤ v := ⟨hk'.1, by omega⟩
    have hspec := (h36_spec hcond.1 hcond.2).choose_spec
    simp only [A_of, hcond]
    exact hspec
  let A_fin : Finset ℕ :=
    (Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 8)⌋₊).filter fun a ↦ a ∈ restrictedInts Q ∧ Squarefree a
  have hA_sub : (Finset.Icc (M + 1) vTilde).biUnion A_of ⊆ A_fin := by
    intro a ha
    obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hQ_a, hsq_a, ha_le, _⟩ := (hA_prop k hk).1 a hak
    simp only [A_fin, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hQ_a.1, Nat.le_floor ha_le⟩, hQ_a, hsq_a⟩
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.Icc (M + 1) vTilde) : Set ℕ) A_of := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    have h1 := ((hA_prop k₁ hk₁).1 a ha₁).2.2.2
    have h2 := ((hA_prop k₂ hk₂).1 a ha₂).2.2.2
    exact hne (h1.symm.trans h2)
  have hsum_L :
      (C₁ * c₁ * Real.exp (-2) / (2 : ℝ) ^ C_bar) *
        ∑ k ∈ Finset.Icc (M + 1) vTilde,
          (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) ≤
        ∑ a ∈ A_fin, divisorPropinquity a / (a : ℝ) := by
    have hstep1 :
        ∑ k ∈ Finset.Icc (M + 1) vTilde,
            (C₁ * c₁ * Real.exp (-2) / (2 : ℝ) ^ C_bar) *
              ((lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ))) ≤
          ∑ k ∈ Finset.Icc (M + 1) vTilde, ∑ a ∈ A_of k, divisorPropinquity a / (a : ℝ) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      have h36_k := (hA_prop k hk).2
      have h37_k := h37_spec (by omega) hk'.2
      have hpow_k := hpow_lam (show k ≤ v by omega)
      have hsub_cast : (((v - k + 1 : ℕ) : ℝ)) = (v : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      have hvk_nn : 0 ≤ (v : ℝ) - (k : ℝ) + 1 := by
        rw [← hsub_cast]; exact Nat.cast_nonneg _
      have hvol_div : c₁ * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ))) /
            (2 : ℝ) ^ C_bar ≤
          (volume (lowerBarrierRegion k M (vTilde : ℝ) C_bar)).toReal / (2 : ℝ) ^ C_bar :=
        div_le_div_of_nonneg_right h37_k (by positivity)
      have hcomb := mul_le_mul (mul_le_mul_of_nonneg_left hpow_k hC₁.le) hvol_div
        (div_nonneg (mul_nonneg hc₁.le (div_nonneg hvk_nn (by positivity))) (by positivity))
        (by positivity)
      refine (le_of_eq ?_).trans (hcomb.trans h36_k)
      rw [hsub_cast]
      ring
    calc (C₁ * c₁ * Real.exp (-2) / (2 : ℝ) ^ C_bar) *
            ∑ k ∈ Finset.Icc (M + 1) vTilde,
              (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ))
        = ∑ k ∈ Finset.Icc (M + 1) vTilde,
            (C₁ * c₁ * Real.exp (-2) / (2 : ℝ) ^ C_bar) *
              ((lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ))) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc (M + 1) vTilde, ∑ a ∈ A_of k, divisorPropinquity a / (a : ℝ) :=
          hstep1
      _ = ∑ a ∈ (Finset.Icc (M + 1) vTilde).biUnion A_of, divisorPropinquity a / (a : ℝ) :=
          (Finset.sum_biUnion hA_disj).symm
      _ ≤ ∑ a ∈ A_fin, divisorPropinquity a / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun a _ _ ↦
            div_nonneg (divisorPropinquity_nonneg a) (Nat.cast_nonneg a)
  have htail := poissonWeightedSum_le_middle hM2 hv_ge hlam1 hlam_lo hlam_hi
  have hsum_L_full :
      (C₁ * c₁ * Real.exp (-2) / ((2 : ℝ) ^ C_bar * K_tail)) * poissonWeightedSum lam v ≤
        ∑ a ∈ A_fin, divisorPropinquity a / (a : ℝ) := by
    have hdiv : poissonWeightedSum lam v / K_tail ≤
        ∑ k ∈ Finset.Icc (M + 1) vTilde,
          (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) :=
      (div_le_iff₀' hK_pos).mpr htail
    have hmul := mul_le_mul_of_nonneg_left hdiv
      (show 0 ≤ C₁ * c₁ * Real.exp (-2) / (2 : ℝ) ^ C_bar by positivity)
    refine (le_of_eq ?_).trans (hmul.trans hsum_L)
    rw [div_mul_eq_div_div]; ring
  have h31_app := h31 hQ hcδ hy₁_lt hyx
  have hsum_A_eq :
      ∑ a ∈ A_fin, divisorPropinquity a / (a : ℝ) =
        ∑ a ∈ @Finset.filter ℕ (fun a ↦ a ∈ restrictedInts Q ∧ Squarefree a) (Classical.decPred _)
            (Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 8)⌋₊),
          divisorPropinquity a / (a : ℝ) := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a; simp only [A_fin, Finset.mem_filter]
  have hpref_nn : 0 ≤ C_red * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) := by
    have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy_ee
    have hx_ge : y ^ 2 ≤ x := by
      have := pow_le_pow_left₀ hy_pos.le hyx 2
      rwa [Real.sq_sqrt (by
        by_contra hx0
        push Not at hx0
        have := Real.sqrt_eq_zero_of_nonpos hx0.le
        linarith)] at this
    have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos hy_pos 2) hx_ge
    have hlogy_pos : 0 < Real.log y :=
      (Real.exp_pos 1).trans (by
        rw [← Real.log_exp (Real.exp 1)]
        exact Real.log_lt_log (Real.exp_pos _) hy_ee)
    have hlogx_pos : 0 < Real.log x := by
      have : Real.log (y ^ 2) ≤ Real.log x := Real.log_le_log (pow_pos hy_pos 2) hx_ge
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    positivity
  have hfinal := mul_le_mul_of_nonneg_left (hsum_L_full.trans_eq hsum_A_eq) hpref_nn
  refine (le_of_eq ?_).trans (hfinal.trans h31_app)
  dsimp only [C_fin]
  ring

end Papers.arxiv_2603_19212
