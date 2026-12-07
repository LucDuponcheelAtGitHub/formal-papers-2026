module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.MainAlgorithm

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sample Complexity and Work Bounds for Algorithm 1 (`thm:main`)

Formalization of the end-to-end sample complexity bound
`N ≤ poly(d, R, k, 1/ζ, log(1/δ))^poly(σ, β, 1/ρ, 1/α)` and the realized arithmetic/DGT19
work bound `algMainWork ≤ 10^15 * N^7` (`thm:main`, `main.tex` L366--385) for
*Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), proved
under standard Lean axioms:

1. `mainSampleSize_le_poly_pow`: explicit $\mathrm{poly}^ {\mathrm{poly}}$ sample-complexity
   upper bound on `mainSampleSize`.
2. `mainWorkCap_le_poly_sampleSize`: explicit $\le 10^{15} N^7$ upper bound on the work bound
   expressed directly in terms of `mainSampleSize` and `psgdStepCap`.
3. `algMainWork_le_poly`: explicit $\le 10^{15} N^7$ bound on `algMainWork` on the good DGT19 step
   event.

## Main declarations

- `Papers.«arxiv-2602.12534».mainSampleSize_le_poly_pow`
- `Papers.«arxiv-2602.12534».mainWorkCap_le_poly_sampleSize`
- `Papers.«arxiv-2602.12534».algMainWork_le_poly`

## Source correspondence

- `thm:main` (`main.tex` L366--385): `mainSampleSize_le_poly_pow`, `algMainWork_le_poly`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

section ComplexityBounds

private lemma exp_le_rpow_two_mul {X B : ℝ} (hX : 0 ≤ X) (hB : 2 ≤ B) :
    Real.exp X ≤ B ^ (2 * X) := by
  have hB0 : 0 < B := by linarith only [hB]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogB : 1 ≤ 2 * Real.log B := by linarith only [hlog2, Real.log_le_log zero_lt_two hB]
  rw [Real.rpow_def_of_pos hB0]
  refine Real.exp_le_exp.mpr ?_
  calc X = 1 * X := by ring
    _ ≤ (2 * Real.log B) * X := mul_le_mul_of_nonneg_right hlogB hX
    _ = Real.log B * (2 * X) := by ring

private lemma two_pow_le_exp_of_le {k : ℕ} {c : ℝ} (hc : c ≤ (2 : ℝ) ^ k) (hc0 : 0 ≤ c) :
    c ≤ Real.exp (k : ℝ) := by
  have _ := hc0
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  calc c ≤ (2 : ℝ) ^ k := hc
    _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ zero_le_two he1 k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma rpow_base_le_exp_mul {U : ℝ} (hU : 1 ≤ U) (k : ℕ) :
    U ^ k ≤ Real.exp ((k : ℝ) * U) := by
  have hex : U ≤ Real.exp U := by linarith only [Real.add_one_le_exp U]
  calc U ^ k ≤ (Real.exp U) ^ k := pow_le_pow_left₀ (zero_le_one.trans hU) hex k
    _ = Real.exp ((k : ℝ) * U) := by rw [← Real.exp_nat_mul]

private lemma mainSetError_inv_le_aux (d : ℕ) {α β R σ ρ ζ D1 W ζ1 S_sm ρ' U_sm low : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hS1 : 1 ≤ S_sm)
    (hD1 : 1 ≤ D1) (hW1 : 1 ≤ W) (hζ1_pos : 0 < ζ1) (hζ1_le1 : ζ1 ≤ 1)
    (hS_eq : S_sm = σ + β) (hU_eq : U_sm = S_sm / (ρ' * α))
    (hlow_eq : low = (1 / (10 ^ 9 : ℝ)) ^ 24 *
      Real.exp (-(96 + 34560 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3))) *
      (α ^ 144 * ρ' ^ 240 / ((2 * S_sm) ^ 216 * (3 * S_sm) ^ 4)) *
      (ζ1 ^ 24 / (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16)))
    (hlow_bound : low ≤ reductionEpsReq d α (2 * S_sm) (3 * S_sm) ρ σ β R 1 ζ) :
    16 / mainSetError d α β R σ ρ ζ ≤
      Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * (D1 ^ 12 * W ^ 16 / ζ1 ^ 24) := by
  have hS0 : S_sm ≠ 0 := (zero_lt_one.trans_le hS1).ne'
  have hU1 : 1 ≤ U_sm := by
    rw [hU_eq]
    exact (one_le_div (by positivity)).mpr
      (((mul_le_of_le_one_left hα0.le hρ'1).trans hα1).trans hS1)
  have hU_S : S_sm ≤ U_sm := by
    rw [hU_eq]
    exact le_div_self (by positivity) (by positivity)
      ((mul_le_of_le_one_left hα0.le hρ'1).trans hα1)
  have hU_α : 1 / α ≤ U_sm := by
    rw [one_div, hU_eq]; refine (le_div_iff₀ (by positivity)).mpr ?_
    calc α⁻¹ * (ρ' * α) = ρ' := by field_simp [hα0.ne']
      _ ≤ S_sm := hρ'1.trans hS1
  have hU_ρ : 1 / ρ' ≤ U_sm := by
    rw [one_div, hU_eq]; refine (le_div_iff₀ (by positivity)).mpr ?_
    calc ρ'⁻¹ * (ρ' * α) = α := by field_simp [hρ'0.ne']
      _ ≤ S_sm := hα1.trans hS1
  have hU16 : U_sm ≤ U_sm ^ 6 := le_self_pow₀ hU1 (by norm_num)
  have hU6_1 : 1 ≤ U_sm ^ 6 := one_le_pow₀ hU1
  have hlow_pos : 0 < low := by rw [hlow_eq]; positivity
  have hlow_le_quarter : low ≤ 1 / 4 := by
    have h1 : (1 / (10 ^ 9 : ℝ)) ^ 24 ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num : 1 ≤ 24)).trans
        (by rw [pow_one]; norm_num)
    have h2 : Real.exp (-(96 + 34560 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 /
        (ρ' ^ 6 * α ^ 3))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h3 : α ^ 144 * ρ' ^ 240 / ((2 * S_sm) ^ 216 * (3 * S_sm) ^ 4) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have hn : α ^ 144 * ρ' ^ 240 ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg hρ'0.le 240) (pow_le_one₀ hα0.le hα1)).trans
          (pow_le_one₀ hρ'0.le hρ'1)
      have hd : 1 ≤ (2 * S_sm) ^ 216 * (3 * S_sm) ^ 4 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hS1]))
          (one_le_pow₀ (by linarith only [hS1]))
      exact hn.trans hd
    have h4 : ζ1 ^ 24 / (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have hn : ζ1 ^ 24 ≤ 1 := pow_le_one₀ hζ1_pos.le hζ1_le1
      have hd : 1 ≤ D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16 := by
        calc (1 : ℝ) = 1 ^ 12 * 1 ^ 16 * 1 ^ 16 * 1 ^ 16 := by norm_num
          _ ≤ _ := by gcongr; norm_num
      exact hn.trans hd
    rw [hlow_eq]
    calc (1 / (10 ^ 9 : ℝ)) ^ 24 *
          Real.exp (-(96 + 34560 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3))) *
          (α ^ 144 * ρ' ^ 240 / ((2 * S_sm) ^ 216 * (3 * S_sm) ^ 4)) *
          (ζ1 ^ 24 / (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16))
        ≤ (1 / 4) * 1 * 1 * 1 := by gcongr
      _ = 1 / 4 := by ring
  have hlow_le_eps : low ≤ mainSetError d α β R σ ρ ζ := by
    rw [mainSetError_def, ← hS_eq]; exact le_min hlow_bound hlow_le_quarter
  have h16_le : 16 / mainSetError d α β R σ ρ ζ ≤ 16 / low :=
    div_le_div_of_nonneg_left (by norm_num) hlow_pos hlow_le_eps
  have hconst_exp : 16 * (10 ^ 9 : ℝ) ^ 24 * 2 ^ 232 * 3 ^ 4 * Real.exp 96 ≤
      Real.exp (1300 : ℝ) := by
    have h10 : (10 : ℝ) ^ 216 ≤ Real.exp 864 := by
      have h1 : (10 : ℝ) ≤ Real.exp 4 := two_pow_le_exp_of_le (k := 4) (by norm_num) (by norm_num)
      calc (10 : ℝ) ^ 216 ≤ (Real.exp 4) ^ 216 := pow_le_pow_left₀ (by norm_num) h1 216
        _ = Real.exp 864 := by rw [← Real.exp_nat_mul]; norm_num
    have h16 : (16 : ℝ) ≤ Real.exp 4 := two_pow_le_exp_of_le (k := 4) (by norm_num) (by norm_num)
    have h232 : (2 : ℝ) ^ 232 ≤ Real.exp 232 :=
      two_pow_le_exp_of_le (k := 232) le_rfl (by norm_num)
    have h34 : (3 : ℝ) ^ 4 ≤ Real.exp 7 :=
      two_pow_le_exp_of_le (k := 7) (by norm_num) (by norm_num)
    calc 16 * (10 ^ 9 : ℝ) ^ 24 * 2 ^ 232 * 3 ^ 4 * Real.exp 96
        = 16 * (10 : ℝ) ^ 216 * 2 ^ 232 * 3 ^ 4 * Real.exp 96 := by ring
      _ ≤ Real.exp 4 * Real.exp 864 * Real.exp 232 * Real.exp 7 * Real.exp 96 := by gcongr
      _ = Real.exp (4 + 864 + 232 + 7 + 96) := by simp only [← Real.exp_add]
      _ ≤ Real.exp 1300 := Real.exp_le_exp.mpr (by norm_num)
  have hexp_mid : Real.exp (34560 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3)) ≤
      Real.exp (11197440 * U_sm ^ 6) := by
    refine Real.exp_le_exp.mpr ?_
    have hnum : 34560 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3) =
        11197440 * U_sm ^ 6 * α ^ 3 := by
      rw [hU_eq]; field_simp [hρ'0.ne', hα0.ne']; ring
    rw [hnum]
    have hα3 : α ^ 3 ≤ 1 := pow_le_one₀ hα0.le hα1
    calc 11197440 * U_sm ^ 6 * α ^ 3 ≤ 11197440 * U_sm ^ 6 * 1 := by gcongr
      _ = 11197440 * U_sm ^ 6 := by ring
  have hS_pow : S_sm ^ 236 / (α ^ 144 * ρ' ^ 240) ≤ Real.exp (620 * U_sm ^ 6) := by
    have h1 : S_sm ^ 236 / (α ^ 144 * ρ' ^ 240) =
        S_sm ^ 236 * (1 / α) ^ 144 * (1 / ρ') ^ 240 := by ring
    have h2 : S_sm ^ 236 * (1 / α) ^ 144 * (1 / ρ') ^ 240 ≤ U_sm ^ 620 := by
      calc _ ≤ U_sm ^ 236 * U_sm ^ 144 * U_sm ^ 240 := by gcongr
        _ = U_sm ^ 620 := by rw [← pow_add, ← pow_add]
    have h3 : U_sm ^ 620 ≤ Real.exp (620 * U_sm) := rpow_base_le_exp_mul hU1 620
    exact (h1.symm ▸ h2).trans (h3.trans (Real.exp_le_exp.mpr (by gcongr)))
  have hlow_eq' : 16 / low =
      (16 * (10 ^ 9 : ℝ) ^ 24 * 2 ^ 232 * 3 ^ 4 * Real.exp 96) *
        Real.exp (34560 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3)) *
        (S_sm ^ 236 / (α ^ 144 * ρ' ^ 240)) * (D1 ^ 12 * W ^ 16 / ζ1 ^ 24) := by
    rw [hlow_eq]
    have hex1 : Real.exp (-(96 + 34560 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3))) =
        (Real.exp 96 * Real.exp (34560 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 /
          (ρ' ^ 6 * α ^ 3)))⁻¹ := by
      rw [Real.exp_neg, Real.exp_add, mul_inv]
    rw [hex1]
    field_simp [hα0.ne', hρ'0.ne', hS0, hζ1_pos.ne']
    ring
  have h16_bound : 16 / low ≤
      Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * (D1 ^ 12 * W ^ 16 / ζ1 ^ 24) := by
    rw [hlow_eq']
    calc _ ≤ Real.exp 1300 * Real.exp (11197440 * U_sm ^ 6) * Real.exp (620 * U_sm ^ 6) *
          (D1 ^ 12 * W ^ 16 / ζ1 ^ 24) := by gcongr
      _ = Real.exp (1300 + 11197440 * U_sm ^ 6 + 620 * U_sm ^ 6) *
            (D1 ^ 12 * W ^ 16 / ζ1 ^ 24) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * (D1 ^ 12 * W ^ 16 / ζ1 ^ 24) := by
            gcongr; linarith only [hU6_1]
  exact h16_le.trans h16_bound

private lemma mainSetError_inv_le_core (d : ℕ) {α β R σ ρ ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R)
    (hζ : 0 < ζ) :
    let ρ' := min ρ 1
    let S_sm := σ + β
    let D1 := (d : ℝ) + 1
    let W := 1 + R
    let ζ1 := min ζ 1
    let U_sm := S_sm / (ρ' * α)
    16 / mainSetError d α β R σ ρ ζ ≤
      Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * (D1 ^ 12 * W ^ 16 / ζ1 ^ 24) := by
  intro ρ' S_sm D1 W ζ1 U_sm
  have hΛ_eq : max (2 * S_sm) 1 = 2 * S_sm := max_eq_left (by linarith only [hσ1, hβ0])
  have hM_eq : max (3 * S_sm) 1 = 3 * S_sm := max_eq_left (by linarith only [hσ1, hβ0])
  have hred := reductionEpsReq_ge_exp_poly d (α := α) (Λ := 2 * S_sm) (M := 3 * S_sm)
    (ρ := ρ) (σ := σ) (μ_bd := β) (W_bd := R) (C_R := 1) (ζ := ζ)
    hα0 hα1 hρ0 hσ1 hβ0 hR0 zero_le_one hζ
  dsimp only at hred
  rw [hΛ_eq, hM_eq] at hred
  exact mainSetError_inv_le_aux d hα0 hα1 (lt_min hρ0 zero_lt_one) (min_le_right ρ 1)
    (by linarith only [hσ1, hβ0]) (by linarith only [Nat.cast_nonneg (α := ℝ) d])
    (by linarith only [hR0]) (lt_min hζ zero_lt_one) (min_le_right ζ 1) rfl rfl rfl hred

private lemma main_part1_le (d : ℕ)
    {α β R σ ρ ζ δ ρ' S_sm D1 W K1 ζ1 Lδ B_base U_sm : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R)
    (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hρ'_eq : ρ' = min ρ 1) (hS_eq : S_sm = σ + β) (hD1_eq : D1 = (d : ℝ) + 1)
    (hW_eq : W = 1 + R) (hζ1_eq : ζ1 = min ζ 1) (hLδ_eq : Lδ = 1 + Real.log (2 / δ))
    (hB_eq : B_base = D1 * W * K1 * (1 / ζ1) * Lδ) (hU_eq : U_sm = S_sm / (ρ' * α))
    (hD1 : 1 ≤ D1) (hW1 : 1 ≤ W) (hK1 : 2 ≤ K1) (hLδ1 : 1 ≤ Lδ)
    (hBbase_ge2 : 2 ≤ B_base) :
    (reductionSampleSize d α (2 * S_sm) (3 * S_sm) ρ σ β R ζ (2 * δ / 3) : ℝ) ≤
      B_base ^ (10 ^ 7 * U_sm ^ 12) := by
  have hρ'0 : 0 < ρ' := hρ'_eq ▸ lt_min hρ0 zero_lt_one
  have hρ'1 : ρ' ≤ 1 := hρ'_eq ▸ min_le_right ρ 1
  have hS1 : 1 ≤ S_sm := hS_eq ▸ by linarith only [hσ1, hβ0]
  have hζ1_pos : 0 < ζ1 := hζ1_eq ▸ lt_min hζ zero_lt_one
  have hζ1_le1 : ζ1 ≤ 1 := hζ1_eq ▸ min_le_right ζ 1
  have h2δ_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith only [hδ1]))
  have hBbase_pos : 0 < B_base := by linarith only [hBbase_ge2]
  have hU1 : 1 ≤ U_sm := by
    rw [hU_eq]
    exact (one_le_div (by positivity)).mpr
      (((mul_le_of_le_one_left hα0.le hρ'1).trans hα1).trans hS1)
  have hU_S : S_sm ≤ U_sm := by
    rw [hU_eq]; exact le_div_self (by positivity) (by positivity)
      ((mul_le_of_le_one_left hα0.le hρ'1).trans hα1)
  have hU_α : 1 / α ≤ U_sm := by
    rw [one_div, hU_eq]; refine (le_div_iff₀ (by positivity)).mpr ?_
    calc α⁻¹ * (ρ' * α) = ρ' := by field_simp [hα0.ne']
      _ ≤ S_sm := hρ'1.trans hS1
  have hU_ρ : 1 / ρ' ≤ U_sm := by
    rw [one_div, hU_eq]; refine (le_div_iff₀ (by positivity)).mpr ?_
    calc ρ'⁻¹ * (ρ' * α) = α := by field_simp [hρ'0.ne']
      _ ≤ S_sm := hα1.trans hS1
  have hU6_1 : 1 ≤ U_sm ^ 6 := one_le_pow₀ hU1
  have hU12_1 : 1 ≤ U_sm ^ 12 := one_le_pow₀ hU1
  have hU6_12 : U_sm ^ 6 ≤ U_sm ^ 12 := pow_le_pow_right₀ hU1 (by norm_num)
  have hδ'_pos : 0 < 2 * δ / 3 := by positivity
  have hδ'_lt : 2 * δ / 3 < 1 := by linarith only [hδ1]
  have hsched := (reduction_parameter_estimation_schedule d 0 (α := α) (Λ := 2 * S_sm)
    (M := 3 * S_sm) (ρ := ρ) (σ := σ) (μ_bd := β) (W_bd := R) (C_R := 1) (ε := 1)
    (ζ := ζ) (δ := 2 * δ / 3) hα0 hα1 hρ0 hσ1 hβ0 hR0 zero_le_one hζ hδ'_pos hδ'_lt
    zero_lt_one le_rfl).1
  have hΛ_eq : max (2 * S_sm) 1 = 2 * S_sm := max_eq_left (by linarith only [hS1])
  have hM_eq : max (3 * S_sm) 1 = 3 * S_sm := max_eq_left (by linarith only [hS1])
  rw [hΛ_eq, hM_eq, ← hρ'_eq, ← hS_eq, ← hD1_eq, ← hW_eq, ← hζ1_eq] at hsched
  have hLlog_le : 1 + Real.log (D1 * W * S_sm * (2 * S_sm) * (3 * S_sm) / (ρ' * α * ζ1)) ≤
      7 * B_base * U_sm ^ 3 := by
    have hpos_arg : 0 < D1 * W * S_sm * (2 * S_sm) * (3 * S_sm) / (ρ' * α * ζ1) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos_arg
    have hprod_le : D1 * W * S_sm * (2 * S_sm) * (3 * S_sm) / (ρ' * α * ζ1) ≤
        6 * B_base * U_sm ^ 3 := by
      calc D1 * W * S_sm * (2 * S_sm) * (3 * S_sm) / (ρ' * α * ζ1)
          = 6 * (D1 * W * 1 * (1 / ζ1) * 1) * (S_sm ^ 2 * (S_sm / (ρ' * α))) := by ring
        _ ≤ 6 * (D1 * W * K1 * (1 / ζ1) * Lδ) * (U_sm ^ 2 * U_sm) := by
            rw [← hU_eq]; gcongr; linarith only [hK1]
        _ = 6 * B_base * U_sm ^ 3 := by rw [← hB_eq]; ring
    have hBU1 : 1 ≤ B_base * U_sm ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hBbase_ge2]) (one_le_pow₀ hU1)
    linarith only [h1, hprod_le, hBU1]
  have hLδ'_le : 1 + Real.log (2 / (2 * δ / 3)) ≤ 2 * Lδ := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    rw [show 2 / (2 * δ / 3) = (3 / 2) * (2 / δ) by ring,
      Real.log_mul (by norm_num) (div_pos two_pos hδ0).ne']
    have h32 : Real.log (3 / 2) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    rw [hLδ_eq]; linarith only [hlog2, h32, h2δ_nn]
  have hexp_le : Real.exp (3000 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3)) ≤
      Real.exp (10 ^ 6 * U_sm ^ 6) := by
    refine Real.exp_le_exp.mpr ?_
    calc 3000 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3)
        = 972000 * (S_sm / (ρ' * α)) ^ 6 * α ^ 3 := by field_simp [hρ'0.ne', hα0.ne']; ring
      _ = 972000 * U_sm ^ 6 * α ^ 3 := by rw [hU_eq]
      _ ≤ 972000 * U_sm ^ 6 * 1 := by gcongr; exact pow_le_one₀ hα0.le hα1
      _ ≤ 10 ^ 6 * U_sm ^ 6 := by nlinarith only [hU6_1]
  have hpoly_U : ((2 * S_sm) ^ 20 * (3 * S_sm) ^ 4 / (ρ' ^ 24 * α ^ 16)) * S_sm ^ 4 *
      U_sm ^ 3 ≤ 2 ^ 20 * 3 ^ 4 * Real.exp (71 * U_sm ^ 6) := by
    have h1 : S_sm ^ 28 / (ρ' ^ 24 * α ^ 16) * U_sm ^ 3 ≤ U_sm ^ 71 := by
      calc S_sm ^ 28 / (ρ' ^ 24 * α ^ 16) * U_sm ^ 3
          = S_sm ^ 28 * (1 / ρ') ^ 24 * (1 / α) ^ 16 * U_sm ^ 3 := by ring
        _ ≤ U_sm ^ 28 * U_sm ^ 24 * U_sm ^ 16 * U_sm ^ 3 := by gcongr
        _ = U_sm ^ 71 := by rw [← pow_add, ← pow_add, ← pow_add]
    have h2 : U_sm ^ 71 ≤ Real.exp (71 * U_sm ^ 6) :=
      (rpow_base_le_exp_mul hU1 71).trans (Real.exp_le_exp.mpr (by
        have : U_sm ≤ U_sm ^ 6 := le_self_pow₀ hU1 (by norm_num)
        push_cast; gcongr))
    calc ((2 * S_sm) ^ 20 * (3 * S_sm) ^ 4 / (ρ' ^ 24 * α ^ 16)) * S_sm ^ 4 * U_sm ^ 3
        = 2 ^ 20 * 3 ^ 4 * (S_sm ^ 28 / (ρ' ^ 24 * α ^ 16) * U_sm ^ 3) := by ring
      _ ≤ 2 ^ 20 * 3 ^ 4 * U_sm ^ 71 := by gcongr
      _ ≤ 2 ^ 20 * 3 ^ 4 * Real.exp (71 * U_sm ^ 6) := by gcongr
  have hpoly_B : (D1 * W ^ 2 / ζ1 ^ 2) * B_base * Lδ ≤ B_base ^ 4 := by
    have hD1W : D1 * W ^ 2 / ζ1 ^ 2 * Lδ ≤ B_base ^ 2 := by
      calc D1 * W ^ 2 / ζ1 ^ 2 * Lδ
          = (D1 * W * 1 * (1 / ζ1) * Lδ) * (1 * W * 1 * (1 / ζ1) * 1) := by ring
        _ ≤ (D1 * W * K1 * (1 / ζ1) * Lδ) * (D1 * W * K1 * (1 / ζ1) * Lδ) := by
            gcongr <;> linarith only [hK1]
        _ = B_base ^ 2 := by rw [← hB_eq]; ring
    calc (D1 * W ^ 2 / ζ1 ^ 2) * B_base * Lδ
        = (D1 * W ^ 2 / ζ1 ^ 2 * Lδ) * B_base * 1 := by ring
      _ ≤ B_base ^ 2 * B_base * B_base := by gcongr; linarith only [hBbase_ge2]
      _ = B_base ^ 4 := by ring
  have hC_B : (10 ^ 24 : ℝ) * (2 ^ 20 * 3 ^ 4) * 14 ≤ B_base ^ 112 := by
    have hc : (10 ^ 24 : ℝ) * (2 ^ 20 * 3 ^ 4) * 14 ≤ (2 : ℝ) ^ 112 := by norm_num
    exact hc.trans (pow_le_pow_left₀ zero_le_two hBbase_ge2 112)
  have hLlog_nn : 0 ≤ 1 + Real.log
      (D1 * W * S_sm * (2 * S_sm) * (3 * S_sm) / (ρ' * α * ζ1)) := by
    have h1log : 1 ≤ D1 * W * S_sm * (2 * S_sm) * (3 * S_sm) / (ρ' * α * ζ1) := by
      refine (one_le_div (by positivity)).mpr ?_
      have hden : ρ' * α * ζ1 ≤ 1 :=
        (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hα0.le hρ'1).trans hα1)
          hζ1_pos.le).trans (by linarith only [hζ1_le1])
      have hnum : 1 ≤ D1 * W * S_sm * (2 * S_sm) * (3 * S_sm) := by
        calc (1 : ℝ) ≤ 1 * 1 * 1 * (2 * 1) * (3 * 1) := by norm_num
          _ ≤ _ := by gcongr
      exact hden.trans hnum
    linarith only [Real.log_nonneg h1log]
  have hLδ'_nn : 0 ≤ 1 + Real.log (2 / (2 * δ / 3)) := by
    have h1 : 1 ≤ 2 / (2 * δ / 3) := (one_le_div hδ'_pos).mpr (by linarith only [hδ'_lt])
    have := Real.log_nonneg h1
    linarith only [this]
  have hcomb1 : (reductionSampleSize d α (2 * S_sm) (3 * S_sm) ρ σ β R ζ (2 * δ / 3) : ℝ) ≤
      B_base ^ 116 * Real.exp (2 * 10 ^ 6 * U_sm ^ 6) := by
    calc _ ≤ 10 ^ 24 * Real.exp (10 ^ 6 * U_sm ^ 6) *
          ((2 * S_sm) ^ 20 * (3 * S_sm) ^ 4 / (ρ' ^ 24 * α ^ 16)) *
          (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * (7 * B_base * U_sm ^ 3) * (2 * Lδ) :=
        hsched.trans (by gcongr)
      _ = (10 ^ 24 * (((2 * S_sm) ^ 20 * (3 * S_sm) ^ 4 / (ρ' ^ 24 * α ^ 16)) * S_sm ^ 4 *
            U_sm ^ 3)) * (14 * ((D1 * W ^ 2 / ζ1 ^ 2) * B_base * Lδ)) *
            Real.exp (10 ^ 6 * U_sm ^ 6) := by ring
      _ ≤ (10 ^ 24 * (2 ^ 20 * 3 ^ 4 * Real.exp (71 * U_sm ^ 6))) * (14 * B_base ^ 4) *
            Real.exp (10 ^ 6 * U_sm ^ 6) := by gcongr
      _ = ((10 ^ 24 : ℝ) * (2 ^ 20 * 3 ^ 4) * 14 * B_base ^ 4) *
            (Real.exp (71 * U_sm ^ 6) * Real.exp (10 ^ 6 * U_sm ^ 6)) := by ring
      _ ≤ (B_base ^ 112 * B_base ^ 4) * Real.exp (2 * 10 ^ 6 * U_sm ^ 6) := by
            rw [← Real.exp_add]; gcongr; linarith only [hU6_1]
      _ = B_base ^ 116 * Real.exp (2 * 10 ^ 6 * U_sm ^ 6) := by rw [← pow_add]
  have hexp_B : Real.exp (2 * 10 ^ 6 * U_sm ^ 6) ≤ B_base ^ (4 * 10 ^ 6 * U_sm ^ 12) :=
    (exp_le_rpow_two_mul (by positivity) hBbase_ge2).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hBbase_ge2]) (by
        calc 2 * (2 * 10 ^ 6 * U_sm ^ 6) = 4 * 10 ^ 6 * U_sm ^ 6 := by ring
          _ ≤ 4 * 10 ^ 6 * U_sm ^ 12 := by gcongr))
  calc _ ≤ B_base ^ 116 * B_base ^ (4 * 10 ^ 6 * U_sm ^ 12) := hcomb1.trans (by gcongr)
    _ = B_base ^ ((116 : ℝ)) * B_base ^ (4 * 10 ^ 6 * U_sm ^ 12) := by norm_cast
    _ = B_base ^ (116 + 4 * 10 ^ 6 * U_sm ^ 12) := (Real.rpow_add hBbase_pos _ _).symm
    _ ≤ B_base ^ (10 ^ 7 * U_sm ^ 12) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hBbase_ge2])
            (by linarith only [hU12_1])

private lemma main_part2_q_le {α β σ ρ' S_sm U_sm q : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ1 : 1 ≤ σ) (hβ0 : 0 ≤ β) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hS1 : 1 ≤ S_sm) (hU_eq : U_sm = S_sm / (ρ' * α)) (hS_eq : S_sm = σ + β)
    (hq_eq : q = responseSmoothnessExponent (6 * (2 * S_sm) / (ρ' ^ 2 * α)) σ α β) :
    2 * q ≤ 4000 * U_sm ^ 6 := by
  have hσ0 : 0 ≤ σ := zero_le_one.trans hσ1
  have hU1 : 1 ≤ U_sm := by
    rw [hU_eq]
    exact (one_le_div (by positivity)).mpr
      (((mul_le_of_le_one_left hα0.le hρ'1).trans hα1).trans hS1)
  have hU6_1 : 1 ≤ U_sm ^ 6 := one_le_pow₀ hU1
  have hU_ρ : 1 / ρ' ≤ U_sm := by
    rw [one_div, hU_eq]; refine (le_div_iff₀ (by positivity)).mpr ?_
    calc ρ'⁻¹ * (ρ' * α) = α := by field_simp [hρ'0.ne']
      _ ≤ S_sm := hα1.trans hS1
  have h1 : σ * Real.sqrt (1 + Real.log (1 / α)) + β ≤ 2 * U_sm := by
    have h1α : 1 + Real.log (1 / α) ≤ 2 / α := by
      linarith only [Real.log_le_sub_one_of_pos (one_div_pos.mpr hα0),
        div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hα0.le]
    have h2α_1 : 1 ≤ 2 / α := (one_le_div hα0).mpr (by linarith only [hα1])
    have hrt : Real.sqrt (1 + Real.log (1 / α)) ≤ 2 / α :=
      (Real.sqrt_le_sqrt h1α).trans
        (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h2α_1]⟩)
    have h2a : σ * (2 / α) + β ≤ 2 * S_sm / α := by
      have hβ_le : β ≤ 2 * β / α := by
        calc β = β * 1 := by ring
          _ ≤ β * (2 / α) := mul_le_mul_of_nonneg_left h2α_1 hβ0
          _ = 2 * β / α := by ring
      rw [hS_eq]
      linarith only [hβ_le, show σ * (2 / α) + 2 * β / α = 2 * (σ + β) / α by ring]
    have hinv_le : 1 / α ≤ 1 / (ρ' * α) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_of_le_one_left hα0.le hρ'1)
    calc σ * Real.sqrt (1 + Real.log (1 / α)) + β ≤ σ * (2 / α) + β := by gcongr
      _ ≤ 2 * S_sm / α := h2a
      _ = 2 * (S_sm * (1 / α)) := by ring
      _ ≤ 2 * (S_sm * (1 / (ρ' * α))) := by gcongr
      _ = 2 * U_sm := by rw [hU_eq]; ring
  have h2 : 6 * (2 * S_sm) / (ρ' ^ 2 * α) ≤ 12 * U_sm ^ 2 := by
    calc 6 * (2 * S_sm) / (ρ' ^ 2 * α) = 12 * (S_sm / (ρ' * α)) * (1 / ρ') := by ring
      _ = 12 * U_sm * (1 / ρ') := by rw [← hU_eq]
      _ ≤ 12 * U_sm * U_sm := by gcongr
      _ = 12 * U_sm ^ 2 := by ring
  rw [hq_eq, responseSmoothnessExponent_def]
  have hq_sub : 2 + (25 / 8) * (6 * (2 * S_sm) / (ρ' ^ 2 * α)) ^ 2 *
      (σ * Real.sqrt (1 + Real.log (1 / α)) + β) ^ 2 ≤ 2 + 1800 * U_sm ^ 6 := by
    have hnn : 0 ≤ σ * Real.sqrt (1 + Real.log (1 / α)) + β := by positivity
    calc 2 + (25 / 8) * (6 * (2 * S_sm) / (ρ' ^ 2 * α)) ^ 2 *
          (σ * Real.sqrt (1 + Real.log (1 / α)) + β) ^ 2
        ≤ 2 + (25 / 8) * (12 * U_sm ^ 2) ^ 2 * (2 * U_sm) ^ 2 := by gcongr
      _ = 2 + 1800 * U_sm ^ 6 := by ring
  linarith only [hq_sub, hU6_1]

private lemma main_part2_L2_le {D1 W K1 ζ1 Lδ B_base U_sm ε q L : ℝ}
    (hD1 : 1 ≤ D1) (hW1 : 1 ≤ W) (hK1 : 2 ≤ K1) (h1_ζ1 : 1 ≤ 1 / ζ1) (hLδ1 : 1 ≤ Lδ)
    (hB_eq : B_base = D1 * W * K1 * (1 / ζ1) * Lδ) (hBbase_ge2 : 2 ≤ B_base) (hU1 : 1 ≤ U_sm)
    (hε0 : 0 < ε) (hεq : ε ≤ 1 / 4) (hq_nn : 0 ≤ 2 * q) (hq_le : 2 * q ≤ 4000 * U_sm ^ 6)
    (h16_inv : 16 / ε ≤ Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * (D1 ^ 12 * W ^ 16 / ζ1 ^ 24))
    (hL_eq : L = (2 / ((ε / 2) * responseSmoothnessScale)) ^ q) :
    L ^ 2 ≤ B_base ^ (2 * 10 ^ 11 * U_sm ^ 12) ∧ 1 ≤ L ^ 2 := by
  have hBbase_pos : 0 < B_base := by linarith only [hBbase_ge2]
  have hU12_1 : 1 ≤ U_sm ^ 12 := one_le_pow₀ hU1
  have hU6_12 : U_sm ^ 6 ≤ U_sm ^ 12 := pow_le_pow_right₀ hU1 (by norm_num)
  have hD1Wζ : D1 ^ 12 * W ^ 16 / ζ1 ^ 24 ≤ B_base ^ 24 := by
    have hDWζ : D1 * W * (1 / ζ1) ≤ B_base := by
      rw [hB_eq]
      calc D1 * W * (1 / ζ1) = D1 * W * 1 * (1 / ζ1) * 1 := by ring
        _ ≤ D1 * W * K1 * (1 / ζ1) * Lδ := by gcongr; linarith only [hK1]
    have hWζ : W * (1 / ζ1) ≤ B_base := by
      rw [hB_eq]
      calc W * (1 / ζ1) = 1 * W * 1 * (1 / ζ1) * 1 := by ring
        _ ≤ D1 * W * K1 * (1 / ζ1) * Lδ := by gcongr; linarith only [hK1]
    have hζB : 1 / ζ1 ≤ B_base := by
      rw [hB_eq]
      calc 1 / ζ1 = 1 * 1 * 1 * (1 / ζ1) * 1 := by ring
        _ ≤ D1 * W * K1 * (1 / ζ1) * Lδ := by gcongr; linarith only [hK1]
    calc D1 ^ 12 * W ^ 16 / ζ1 ^ 24
        = (D1 * W * (1 / ζ1)) ^ 12 * (W * (1 / ζ1)) ^ 4 * (1 / ζ1) ^ 8 := by ring
      _ ≤ B_base ^ 12 * B_base ^ 4 * B_base ^ 8 := by gcongr
      _ = B_base ^ 24 := by rw [← pow_add, ← pow_add]
  have h16_B : 16 / ε ≤ Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * B_base ^ 24 :=
    h16_inv.trans (by gcongr)
  have h16_ge1 : 1 ≤ 16 / ε := (one_le_div hε0).mpr (by linarith only [hεq])
  have hL2_eq : L ^ 2 = (16 / ε) ^ (2 * q) := by
    rw [hL_eq, responseSmoothnessScale_def, show 2 / ((ε / 2) * (1 / 4 : ℝ)) = 16 / ε by ring,
      ← Real.rpow_natCast (_ ^ q), ← Real.rpow_mul (by positivity), mul_comm q, Nat.cast_ofNat]
  have h1 : (16 / ε) ^ (2 * q) ≤ (Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * B_base ^ 24) ^ (2 * q) :=
    Real.rpow_le_rpow (by positivity) h16_B hq_nn
  have h2 : (Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * B_base ^ 24) ^ (2 * q) ≤
      (Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * B_base ^ 24) ^ (4000 * U_sm ^ 6) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by positivity)) (one_le_pow₀ (by linarith only [hBbase_ge2]))) hq_le
  have hsplit : (Real.exp (2 * 10 ^ 7 * U_sm ^ 6) * B_base ^ 24) ^ (4000 * U_sm ^ 6) =
      Real.exp (8 * 10 ^ 10 * U_sm ^ 12) * B_base ^ (96000 * U_sm ^ 6) := by
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
      ← Real.rpow_natCast B_base 24, ← Real.rpow_mul hBbase_pos.le]
    congr 1
    · congr 1; ring
    · congr 1; norm_cast; ring
  have hexp_B : Real.exp (8 * 10 ^ 10 * U_sm ^ 12) ≤ B_base ^ (16 * 10 ^ 10 * U_sm ^ 12) := by
    refine (exp_le_rpow_two_mul (by positivity) hBbase_ge2).trans_eq ?_
    congr 1; ring
  have hB_exp : B_base ^ (96000 * U_sm ^ 6) ≤ B_base ^ (96000 * U_sm ^ 12) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hBbase_ge2]) (by gcongr)
  refine ⟨?_, by rw [hL2_eq]; exact Real.one_le_rpow h16_ge1 hq_nn⟩
  rw [hL2_eq]
  calc (16 / ε) ^ (2 * q)
      ≤ Real.exp (8 * 10 ^ 10 * U_sm ^ 12) * B_base ^ (96000 * U_sm ^ 6) :=
        (h1.trans h2).trans_eq hsplit
    _ ≤ B_base ^ (16 * 10 ^ 10 * U_sm ^ 12) * B_base ^ (96000 * U_sm ^ 12) := by gcongr
    _ = B_base ^ (16 * 10 ^ 10 * U_sm ^ 12 + 96000 * U_sm ^ 12) :=
        (Real.rpow_add hBbase_pos _ _).symm
    _ ≤ B_base ^ (2 * 10 ^ 11 * U_sm ^ 12) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hBbase_ge2]) (by linarith only [hU12_1])

private lemma main_part2_le {k n_set : ℕ} {D1 W K1 ζ1 Lδ B_base U_sm L q ε δ : ℝ}
    (hD1 : 1 ≤ D1) (hW1 : 1 ≤ W) (hK1 : 2 ≤ K1) (hK1_eq : K1 = (k : ℝ) + 1)
    (h1_ζ1 : 1 ≤ 1 / ζ1) (hLδ_eq : Lδ = 1 + Real.log (2 / δ)) (hLδ1 : 1 ≤ Lδ)
    (hB_eq : B_base = D1 * W * K1 * (1 / ζ1) * Lδ) (hBbase_ge2 : 2 ≤ B_base) (hU1 : 1 ≤ U_sm)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hL_eq : L = (2 / ((ε / 2) * responseSmoothnessScale)) ^ q)
    (hn_eq : n_set = setLearningSampleSize k responseSmoothnessScale q (ε / 2) (δ / 3))
    (hL2_le : L ^ 2 ≤ B_base ^ (2 * 10 ^ 11 * U_sm ^ 12)) (hL2_ge1 : 1 ≤ L ^ 2) :
    (2 * n_set : ℝ) ≤ B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) := by
  have hBbase_pos : 0 < B_base := by linarith only [hBbase_ge2]
  have hU12_1 : 1 ≤ U_sm ^ 12 := one_le_pow₀ hU1
  have h2δ_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith only [hδ1]))
  have hbase_nn : 0 ≤ 2 / ((ε / 2) * responseSmoothnessScale) := by
    rw [responseSmoothnessScale_def]; positivity
  have heq2 : (2 / ((ε / 2) * responseSmoothnessScale)) ^ (2 * q) = L ^ 2 := by
    rw [hL_eq, ← Real.rpow_natCast (_ ^ q), ← Real.rpow_mul hbase_nn, mul_comm q, Nat.cast_ofNat]
  have hn_set_raw : (n_set : ℝ) ≤ 256 * L ^ 2 * (3072 * K1 ^ 2 * L ^ 2 + 3 * Lδ) + 1 := by
    rw [hn_eq, setLearningSampleSize_def]
    set M_sz : ℝ := 256 * (2 / ((ε / 2) * responseSmoothnessScale)) ^ (2 * q) *
      (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) *
        (2 / ((ε / 2) * responseSmoothnessScale)) ^ (2 * q) + 1) +
        Real.log (4 / (δ / 3)) + 1)
    have hM_nn : 0 ≤ M_sz := by
      have h1 : 0 ≤ Real.log (1536 * (k : ℝ) * (2 / ((ε / 2) * responseSmoothnessScale)) ^
          (2 * q) + 1) :=
        Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 1536 * (k : ℝ) *
          (2 / ((ε / 2) * responseSmoothnessScale)) ^ (2 * q) by positivity])
      have h2 : 0 ≤ Real.log (4 / (δ / 3)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith only [hδ1]))
      dsimp [M_sz]; positivity
    have hceil : (Nat.ceil M_sz : ℝ) < M_sz + 1 := Nat.ceil_lt_add_one hM_nn
    dsimp only [M_sz] at hceil ⊢
    rw [heq2] at hceil ⊢
    have hlog_poly : Real.log (1536 * (k : ℝ) * L ^ 2 + 1) ≤ 1536 * (k : ℝ) * L ^ 2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hlog_nn : 0 ≤ Real.log (1536 * (k : ℝ) * L ^ 2 + 1) :=
      Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 1536 * (k : ℝ) * L ^ 2 by positivity])
    have hk_le_K1 : (k : ℝ) ≤ K1 := by rw [hK1_eq]; linarith only
    have hterm1 : 2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1) ≤
        3072 * K1 ^ 2 * L ^ 2 := by
      calc 2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1)
          ≤ 2 * K1 * (1536 * K1 * L ^ 2) := by
            gcongr; exact hlog_poly.trans (by gcongr)
        _ = 3072 * K1 ^ 2 * L ^ 2 := by ring
    have hterm2 : Real.log (4 / (δ / 3)) + 1 ≤ 3 * Lδ := by
      have hlog6 : Real.log 6 ≤ 2 := by
        have : (6 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          calc (6 : ℝ) ≤ 2.71 ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log 6 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
          _ = 2 := Real.log_exp 2
      rw [show 4 / (δ / 3) = 6 * (2 / δ) by ring,
        Real.log_mul (by norm_num) (div_pos two_pos hδ0).ne', hLδ_eq]
      linarith only [hlog6, h2δ_nn]
    have hsum : 2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1) +
        Real.log (4 / (δ / 3)) + 1 ≤ 3072 * K1 ^ 2 * L ^ 2 + 3 * Lδ := by
      linarith only [hterm1, hterm2]
    have hmul : 256 * L ^ 2 * (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1) +
        Real.log (4 / (δ / 3)) + 1) ≤ 256 * L ^ 2 * (3072 * K1 ^ 2 * L ^ 2 + 3 * Lδ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith only [hceil, hmul]
  have hn_set_clean : (2 * n_set : ℝ) ≤ 2 ^ 21 * (K1 ^ 2 * Lδ) * (L ^ 2) ^ 2 := by
    have hK1_1 : 1 ≤ K1 ^ 2 := by nlinarith only [hK1]
    have h1_KL : 1 ≤ K1 ^ 2 * Lδ * (L ^ 2) ^ 2 := by
      have hL4 : 1 ≤ (L ^ 2) ^ 2 := one_le_pow₀ hL2_ge1
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ K1 ^ 2 * Lδ * (L ^ 2) ^ 2 := by gcongr
    have hsub1 : 256 * L ^ 2 * (3072 * K1 ^ 2 * L ^ 2 + 3 * Lδ) + 1 ≤
        2 ^ 20 * (K1 ^ 2 * Lδ) * (L ^ 2) ^ 2 := by
      have h1 : 256 * L ^ 2 * (3072 * K1 ^ 2 * L ^ 2) ≤
          256 * 3072 * (K1 ^ 2 * Lδ) * (L ^ 2) ^ 2 := by
        calc 256 * L ^ 2 * (3072 * K1 ^ 2 * L ^ 2)
            = 256 * 3072 * (K1 ^ 2 * 1) * (L ^ 2) ^ 2 := by ring
          _ ≤ 256 * 3072 * (K1 ^ 2 * Lδ) * (L ^ 2) ^ 2 := by gcongr
      have h2 : 256 * L ^ 2 * (3 * Lδ) ≤ 256 * 3 * (K1 ^ 2 * Lδ) * (L ^ 2) ^ 2 := by
        calc 256 * L ^ 2 * (3 * Lδ) = 256 * 3 * (1 * Lδ) * (L ^ 2 * 1) := by ring
          _ ≤ 256 * 3 * (K1 ^ 2 * Lδ) * (L ^ 2 * L ^ 2) := by gcongr
          _ = 256 * 3 * (K1 ^ 2 * Lδ) * (L ^ 2) ^ 2 := by ring
      linarith only [h1, h2, h1_KL]
    linarith only [hn_set_raw, hsub1]
  have hKδ_B : K1 ^ 2 * Lδ ≤ B_base ^ 3 := by
    have h1 : K1 ≤ B_base := by
      rw [hB_eq]; calc K1 = 1 * 1 * K1 * 1 * 1 := by ring
        _ ≤ D1 * W * K1 * (1 / ζ1) * Lδ := by gcongr
    have h2 : Lδ ≤ B_base := by
      rw [hB_eq]; calc Lδ = 1 * 1 * 1 * 1 * Lδ := by ring
        _ ≤ D1 * W * K1 * (1 / ζ1) * Lδ := by gcongr; linarith only [hK1]
    calc K1 ^ 2 * Lδ ≤ B_base ^ 2 * B_base := by gcongr
      _ = B_base ^ 3 := by ring
  have hL4 : (L ^ 2) ^ 2 ≤ B_base ^ (4 * 10 ^ 11 * U_sm ^ 12) := by
    have h1 := pow_le_pow_left₀ (sq_nonneg L) hL2_le 2
    rw [← Real.rpow_natCast (B_base ^ _), ← Real.rpow_mul hBbase_pos.le] at h1
    refine h1.trans_eq ?_; congr 1; push_cast; ring
  have h21 : (2 : ℝ) ^ 21 ≤ B_base ^ 21 := pow_le_pow_left₀ zero_le_two hBbase_ge2 21
  calc (2 * n_set : ℝ)
      ≤ 2 ^ 21 * (K1 ^ 2 * Lδ) * (L ^ 2) ^ 2 := hn_set_clean
    _ ≤ B_base ^ 21 * B_base ^ 3 * B_base ^ (4 * 10 ^ 11 * U_sm ^ 12) := by gcongr
    _ = B_base ^ ((24 : ℕ) : ℝ) * B_base ^ (4 * 10 ^ 11 * U_sm ^ 12) := by
          rw [Real.rpow_natCast]; congr 1; ring
    _ = B_base ^ ((24 : ℝ) + 4 * 10 ^ 11 * U_sm ^ 12) := (Real.rpow_add hBbase_pos _ _).symm
    _ ≤ B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hBbase_ge2])
            (by linarith only [hU12_1])

/-- Explicit `poly(d, R, k, 1/ζ, log(1/δ))^poly(σ, β, 1/ρ, 1/α)` upper bound on
`mainSampleSize` (`thm:main`, `main.tex` L369--383). -/
theorem mainSampleSize_le_poly_pow (d k : ℕ) {α β R σ ρ ζ δ : ℝ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ)
    (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R) (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let B := ((d : ℝ) + 1) * (1 + R) * ((k : ℝ) + 1) * (1 / ζ + 1) * (2 + Real.log (1 / δ))
    let P := 6 * 10 ^ 11 * ((σ + β) * (1 / ρ + 1) * (1 / α)) ^ 12
    (mainSampleSize d k α β R σ ρ ζ δ : ℝ) ≤ B ^ P := by
  intro B P
  set ρ' := min ρ 1; set S_sm := σ + β; set D1 := (d : ℝ) + 1; set W := 1 + R
  set K1 := (k : ℝ) + 1; set ζ1 := min ζ 1; set Lδ := 1 + Real.log (2 / δ)
  set B_base := D1 * W * K1 * (1 / ζ1) * Lδ; set U_sm := S_sm / (ρ' * α)
  have hρ'0 : 0 < ρ' := lt_min hρ0 zero_lt_one; have hρ'1 : ρ' ≤ 1 := min_le_right ρ 1
  have hS1 : 1 ≤ S_sm := by linarith only [hσ1, hβ0]
  have hD1 : 1 ≤ D1 := by linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hW1 : 1 ≤ W := by linarith only [hR0]
  have hK1 : 2 ≤ K1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [K1]; linarith only [this]
  have hζ1_pos : 0 < ζ1 := lt_min hζ zero_lt_one; have hζ1_le1 : ζ1 ≤ 1 := min_le_right ζ 1
  have h1_ζ1 : 1 ≤ 1 / ζ1 := (one_le_div hζ1_pos).mpr hζ1_le1
  have h2δ_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith only [hδ1]))
  have hLδ1 : 1 ≤ Lδ := by dsimp [Lδ]; linarith only [h2δ_nn]
  have hBbase_ge2 : 2 ≤ B_base := by
    calc (2 : ℝ) = 1 * 1 * 2 * 1 * 1 := by norm_num
      _ ≤ D1 * W * K1 * (1 / ζ1) * Lδ := by gcongr
  have hBbase_pos : 0 < B_base := by linarith only [hBbase_ge2]
  have hBbase_le : B_base ≤ B := by
    have hζ_le : 1 / ζ1 ≤ 1 / ζ + 1 := by
      rcases le_total ζ 1 with h | h
      · rw [show ζ1 = ζ from min_eq_left h]; linarith only
      · rw [show ζ1 = 1 from min_eq_right h]; linarith only [one_div_pos.mpr hζ]
    have hLδ_le : Lδ ≤ 2 + Real.log (1 / δ) := by
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      dsimp [Lδ]
      rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring,
        Real.log_mul two_ne_zero (one_div_pos.mpr hδ0).ne']
      linarith only [hlog2]
    dsimp [B_base, B, D1, W, K1]; gcongr
  have hU1 : 1 ≤ U_sm := (one_le_div (by positivity)).mpr
    (((mul_le_of_le_one_left hα0.le hρ'1).trans hα1).trans hS1)
  have hU_le : U_sm ≤ (σ + β) * (1 / ρ + 1) * (1 / α) := by
    have hρ_inv : 1 / ρ' ≤ 1 / ρ + 1 := by
      rcases le_total ρ 1 with h | h
      · rw [show ρ' = ρ from min_eq_left h]; linarith only
      · rw [show ρ' = 1 from min_eq_right h]; linarith only [one_div_pos.mpr hρ0]
    calc U_sm = S_sm * (1 / ρ') * (1 / α) := by dsimp [U_sm]; ring
      _ ≤ (σ + β) * (1 / ρ + 1) * (1 / α) := by gcongr
  have hU12_1 : 1 ≤ U_sm ^ 12 := one_le_pow₀ hU1
  have hpart1 : (mainWarmStartSampleSize d α β R σ ρ δ +
      2 * mainBoosterReps δ * mainHorizon d α β R σ ρ ζ : ℝ) ≤
      B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) := by
    have hred_eq : (mainWarmStartSampleSize d α β R σ ρ δ +
        2 * mainBoosterReps δ * mainHorizon d α β R σ ρ ζ : ℝ) =
        (reductionSampleSize d α (2 * S_sm) (3 * S_sm) ρ σ β R ζ (2 * δ / 3) : ℝ) := by
      exact_mod_cast (by rw [reductionSampleSize_def, mainWarmStartSampleSize_def,
        mainBoosterReps_def, mainHorizon_def, show (2 * δ / 3) / 2 = δ / 3 by ring])
    have hp1 := main_part1_le d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ hδ0 hδ1
      rfl rfl rfl rfl rfl rfl rfl rfl hD1 hW1 hK1 hLδ1 hBbase_ge2
    exact (hred_eq ▸ hp1).trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hBbase_ge2])
      (by linarith only [hU12_1]))
  have hq_le := main_part2_q_le hα0 hα1 hσ1 hβ0 hρ'0 hρ'1 hS1 rfl rfl rfl
  have ⟨hε0, hεq, _, _⟩ := mainSetError_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  have hq_nn : 0 ≤ 2 * responseSmoothnessExponent
      (6 * (2 * S_sm) / (ρ' ^ 2 * α)) σ α β := by
    have := one_le_responseSmoothnessExponent (6 * (2 * S_sm) / (ρ' ^ 2 * α)) σ α β
    linarith only [this]
  have h16_inv := mainSetError_inv_le_core d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  dsimp only at h16_inv
  obtain ⟨hL2_le, hL2_ge1⟩ := main_part2_L2_le hD1 hW1 hK1 h1_ζ1 hLδ1 rfl hBbase_ge2 hU1 hε0 hεq
    hq_nn hq_le h16_inv rfl
  have hpart2 : (2 * mainSetSampleSize d k α β R σ ρ ζ δ : ℝ) ≤
      B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) :=
    main_part2_le hD1 hW1 hK1 rfl h1_ζ1 rfl hLδ1 rfl hBbase_ge2 hU1 hε0 hδ0 hδ1 rfl
      (mainSetSampleSize_def _ _ _ _ _ _ _ _ _) hL2_le hL2_ge1
  have hsum_B : (mainSampleSize d k α β R σ ρ ζ δ : ℝ) ≤ B_base ^ (6 * 10 ^ 11 * U_sm ^ 12) := by
    have h_eq : (mainSampleSize d k α β R σ ρ ζ δ : ℝ) =
        (mainWarmStartSampleSize d α β R σ ρ δ +
          2 * mainBoosterReps δ * mainHorizon d α β R σ ρ ζ : ℝ) +
          (2 * mainSetSampleSize d k α β R σ ρ ζ δ : ℝ) := by
      rw [mainSampleSize_def]; push_cast; ring
    have h2B : (2 : ℝ) * B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) ≤
        B_base ^ (1 : ℝ) * B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) := by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hBbase_ge2 (Real.rpow_nonneg hBbase_pos.le _)
    calc (mainSampleSize d k α β R σ ρ ζ δ : ℝ)
        ≤ B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) + B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) := by
            rw [h_eq]; exact add_le_add hpart1 hpart2
      _ = 2 * B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) := by ring
      _ ≤ B_base ^ (1 : ℝ) * B_base ^ (5 * 10 ^ 11 * U_sm ^ 12) := h2B
      _ = B_base ^ (1 + 5 * 10 ^ 11 * U_sm ^ 12) := (Real.rpow_add hBbase_pos _ _).symm
      _ ≤ B_base ^ (6 * 10 ^ 11 * U_sm ^ 12) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hBbase_ge2])
              (by linarith only [hU12_1])
  have hP_le : 6 * 10 ^ 11 * U_sm ^ 12 ≤ P := by dsimp [P]; gcongr
  calc (mainSampleSize d k α β R σ ρ ζ δ : ℝ)
      ≤ B_base ^ (6 * 10 ^ 11 * U_sm ^ 12) := hsum_B
    _ ≤ B ^ (6 * 10 ^ 11 * U_sm ^ 12) :=
          Real.rpow_le_rpow hBbase_pos.le hBbase_le (by positivity)
    _ ≤ B ^ P := Real.rpow_le_rpow_of_exponent_le (by linarith only [hBbase_ge2, hBbase_le]) hP_le

private lemma main_d_le_n_ols (d : ℕ) {α β R σ ρ δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hR0 : 0 ≤ R)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (d : ℝ) ≤ (mainWarmStartSampleSize d α β R σ ρ δ : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [Nat.cast_zero]; exact Nat.cast_nonneg _
  · rw [mainWarmStartSampleSize_def, olsWarmStartSampleSize_def]
    set ρ' := min ρ 1
    set K := 48 * (1 + R) * (σ ^ 2 * (1 + Real.log (1 / α)) + β ^ 2)
    have hρ'0 : 0 < ρ' := lt_min hρ0 zero_lt_one
    have hρ'1 : ρ' ≤ 1 := min_le_right ρ 1
    have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
    have hK48 : 48 ≤ K := by
      have h1 : 1 ≤ σ ^ 2 * (1 + Real.log (1 / α)) + β ^ 2 := by nlinarith only [hσ1, h1α]
      dsimp [K]; nlinarith only [hR0, h1]
    have h48K : 1 ≤ (48 * K) ^ 2 := by nlinarith only [hK48]
    have hρ4 : (ρ' ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg ρ') (pow_le_one₀ hρ'0.le hρ'1)
    have hfrac : (d : ℝ) ≤ (48 * K) ^ 2 * (d : ℝ) / (ρ' ^ 2) ^ 2 := by
      refine (le_div_iff₀ (by positivity)).mpr ?_
      calc (d : ℝ) * (ρ' ^ 2) ^ 2 ≤ (d : ℝ) * 1 := by gcongr
        _ = 1 * (d : ℝ) := by ring
        _ ≤ (48 * K) ^ 2 * (d : ℝ) := by gcongr
    have h2 : 0 ≤ 48 * K * Real.sqrt d / ρ' ^ 2 := by positivity
    have hlog : 1 ≤ Real.log (2 * max (d : ℝ) 1 / ((δ / 3) / 2)) := by
      have hex3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have hmax1 : (1 : ℝ) ≤ max (d : ℝ) 1 := le_max_right _ 1
      have harg : (3 : ℝ) ≤ 2 * max (d : ℝ) 1 / ((δ / 3) / 2) := by
        refine (le_div_iff₀ (by positivity)).mpr ?_; linarith only [hmax1, hδ1]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) hex3
        _ ≤ Real.log (2 * max (d : ℝ) 1 / ((δ / 3) / 2)) := Real.log_le_log (by norm_num) harg
    have hd_nVec : (d : ℝ) ≤
        ((48 * K) ^ 2 * (d : ℝ) / (ρ' ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ' ^ 2) *
          Real.log (2 * max (d : ℝ) 1 / ((δ / 3) / 2)) := by
      calc (d : ℝ) = (d : ℝ) * 1 := by ring
        _ ≤ ((48 * K) ^ 2 * (d : ℝ) / (ρ' ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ' ^ 2) *
            Real.log (2 * max (d : ℝ) 1 / ((δ / 3) / 2)) := by gcongr; linarith only [hfrac, h2]
    exact (hd_nVec.trans (le_max_left _ _)).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1))

private lemma main_inv_eps_le_n_set (d k : ℕ) {α β R σ ρ ζ δ : ℝ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ)
    (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R) (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (1 / mainSetError d α β R σ ρ ζ : ℝ) ≤ (mainSetSampleSize d k α β R σ ρ ζ δ : ℝ) := by
  have ⟨hε0, hεq, _, _⟩ := mainSetError_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  set ε := mainSetError d α β R σ ρ ζ
  set q := responseSmoothnessExponent (6 * (2 * (σ + β)) / ((min ρ 1) ^ 2 * α)) σ α β
  have hq1 : 1 ≤ q := one_le_responseSmoothnessExponent _ _ _ _
  have hbase_eq : 2 / ((ε / 2) * responseSmoothnessScale) = 16 / ε := by
    rw [responseSmoothnessScale_def]; ring
  have h16_ge : (64 : ℝ) ≤ 16 / ε := (le_div_iff₀ hε0).mpr (by linarith only [hεq])
  have hpow : (16 / ε) ^ 2 ≤ (16 / ε) ^ (2 * q) := by
    calc (16 / ε) ^ 2 = (16 / ε) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ (16 / ε) ^ (2 * q) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [h16_ge])
            (by push_cast; linarith only [hq1])
  have h1536 : 0 ≤ 1536 * (k : ℝ) * (16 / ε) ^ (2 * q) := by positivity
  have hlog1 : 0 ≤ Real.log (1536 * (k : ℝ) * (16 / ε) ^ (2 * q) + 1) :=
    Real.log_nonneg (by linarith only [h1536])
  have hlog2 : 0 ≤ Real.log (4 / (δ / 3)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith only [hδ1]))
  have hinner : 1 ≤ 2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * (16 / ε) ^ (2 * q) + 1) +
      Real.log (4 / (δ / 3)) + 1 := by
    have : 0 ≤ 2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * (16 / ε) ^ (2 * q) + 1) := by positivity
    linarith only [this, hlog2]
  have h1_ε : 1 / ε ≤ (mainSetSampleSize d k α β R σ ρ ζ δ : ℝ) := by
    have h16_inv : 1 / ε ≤ (16 / ε) ^ 2 := by
      have : 1 / ε ≤ 16 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
      have : 16 / ε ≤ (16 / ε) ^ 2 := by nlinarith only [h16_ge]
      linarith only [‹1 / ε ≤ 16 / ε›, ‹16 / ε ≤ (16 / ε) ^ 2›]
    have h256 : (16 / ε) ^ 2 ≤ 256 * (16 / ε) ^ (2 * q) *
        (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * (16 / ε) ^ (2 * q) + 1) +
          Real.log (4 / (δ / 3)) + 1) := by
      calc (16 / ε) ^ 2 = 1 * (16 / ε) ^ 2 * 1 := by ring
        _ ≤ 256 * (16 / ε) ^ (2 * q) *
            (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * (16 / ε) ^ (2 * q) + 1) +
              Real.log (4 / (δ / 3)) + 1) := by gcongr; norm_num
    rw [mainSetSampleSize_def, setLearningSampleSize_def, hbase_eq]
    exact (h16_inv.trans h256).trans (Nat.le_ceil _)
  exact h1_ε

private lemma main_params_le_inv_eps (d : ℕ) {α β R σ ρ ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R)
    (hζ : 0 < ζ) :
    let ε := mainSetError d α β R σ ρ ζ
    let ρ' := min ρ 1
    let S_sm := σ + β
    S_sm ^ 4 / (ρ' ^ 4 * α ^ 5) ≤ 1 / ε ∧
      S_sm ^ 2 / (ρ' ^ 4 * α ^ 2) ≤ 1 / ε ∧
      S_sm ^ 2 / α ^ 2 ≤ 1 / ε ∧
      1 / α ≤ 1 / ε ∧
      R ^ 2 ≤ 1 / ε := by
  intro ε ρ' S_sm
  have ⟨hε0, _, _, hε_red⟩ := mainSetError_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  have hρ'0 : 0 < ρ' := lt_min hρ0 zero_lt_one
  have hρ'1 : ρ' ≤ 1 := min_le_right ρ 1
  have hS1 : 1 ≤ S_sm := by linarith only [hσ1, hβ0]
  have hΛ_eq : max (2 * S_sm) 1 = 2 * S_sm := max_eq_left (by linarith only [hS1])
  have hM_eq : max (3 * S_sm) 1 = 3 * S_sm := max_eq_left (by linarith only [hS1])
  have hred_base : ε ≤ psgdBaseEpsReq d α (2 * S_sm) (3 * S_sm) ρ σ β R ζ :=
    hε_red.trans (by rw [reductionEpsReq_def]; exact min_le_left _ _)
  rw [psgdBaseEpsReq_def, hΛ_eq, hM_eq] at hred_base
  have hε_sc : ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ' ^ 30 / ((2 * S_sm) ^ 26 * (3 * S_sm) ^ 4)) *
      Real.exp (-(4320 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3))) :=
    hred_base.trans (min_le_left _ _)
  have hε_sc' : ε ≤ α ^ 17 * ρ' ^ 30 / S_sm ^ 30 := by
    have h1 : (1 / 3456 : ℝ) ≤ 1 := by norm_num
    have hex : Real.exp (-(4320 * (3 * S_sm) ^ 4 * (2 * S_sm) ^ 2 / (ρ' ^ 6 * α ^ 3))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hden : S_sm ^ 30 ≤ (2 * S_sm) ^ 26 * (3 * S_sm) ^ 4 := by
      calc S_sm ^ 30 = 1 * S_sm ^ 30 := (one_mul _).symm
        _ ≤ (2 ^ 26 * 3 ^ 4) * S_sm ^ 30 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 * S_sm) ^ 26 * (3 * S_sm) ^ 4 := by ring
    calc ε ≤ 1 * (α ^ 17 * ρ' ^ 30 / S_sm ^ 30) * 1 := hε_sc.trans (by gcongr)
      _ = α ^ 17 * ρ' ^ 30 / S_sm ^ 30 := by ring
  have hS30_le : S_sm ^ 30 / (α ^ 17 * ρ' ^ 30) ≤ 1 / ε := by
    refine (le_div_iff₀ hε0).mpr ?_
    calc (S_sm ^ 30 / (α ^ 17 * ρ' ^ 30)) * ε
        ≤ (S_sm ^ 30 / (α ^ 17 * ρ' ^ 30)) * (α ^ 17 * ρ' ^ 30 / S_sm ^ 30) :=
          mul_le_mul_of_nonneg_left hε_sc' (by positivity)
      _ = 1 := by field_simp [hα0.ne', hρ'0.ne', (zero_lt_one.trans_le hS1).ne']
  have hε_rs : ε ≤ reductionEpsReq d α (2 * S_sm) (3 * S_sm) ρ σ β R 1 ζ := hε_red
  rw [reductionEpsReq_def, hΛ_eq] at hε_rs
  set A := 64 * (1 : ℝ) ^ 2 * (1 + Real.log (1 / α)) * (1 + R) ^ 2 *
    (β + σ + 2 * S_sm / α) ^ 2
  have hε_rs' : ε ≤ 1 / (9 * max A 1) ^ 8 :=
    hε_rs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
  have hA_ge : (1 + R) ^ 2 ≤ A := by
    have h1 : 1 ≤ 1 + Real.log (1 / α) := by linarith only [h1α]
    have h2Sα : 0 ≤ 2 * S_sm / α := by positivity
    have h2 : 1 ≤ (β + σ + 2 * S_sm / α) ^ 2 := one_le_pow₀ (by linarith only [hσ1, hβ0, h2Sα])
    calc (1 + R) ^ 2 = 1 * 1 * 1 * (1 + R) ^ 2 * 1 := by ring
      _ ≤ 64 * (1 : ℝ) ^ 2 * (1 + Real.log (1 / α)) * (1 + R) ^ 2 *
          (β + σ + 2 * S_sm / α) ^ 2 := by gcongr <;> norm_num
  have hR2_le : R ^ 2 ≤ 1 / ε := by
    have h1 : (1 + R) ^ 2 ≤ (9 * max A 1) ^ 8 := by
      have hA_nn : 0 ≤ A := by dsimp [A]; positivity
      have h9A : (1 + R) ^ 2 ≤ 9 * max A 1 :=
        hA_ge.trans (by linarith only [le_max_left A 1, hA_nn])
      calc (1 + R) ^ 2 ≤ 9 * max A 1 := h9A
        _ ≤ (9 * max A 1) ^ 8 := le_self_pow₀
            (by linarith only [le_max_right A 1]) (by norm_num)
    have h2 : (9 * max A 1) ^ 8 ≤ 1 / ε := by
      rw [le_div_iff₀ hε0, mul_comm]
      exact (mul_le_mul_of_nonneg_right hε_rs' (by positivity)).trans_eq
        (one_div_mul_cancel (by positivity))
    exact (pow_le_pow_left₀ hR0 (by linarith only) 2).trans (h1.trans h2)
  have hS_mono : ∀ (a b c : ℕ), a ≤ 30 → b ≤ 17 → c ≤ 30 →
      S_sm ^ a / (ρ' ^ c * α ^ b) ≤ S_sm ^ 30 / (α ^ 17 * ρ' ^ 30) := fun a b c ha hb hc ↦ by
    have hSa : S_sm ^ a ≤ S_sm ^ 30 := pow_le_pow_right₀ hS1 ha
    have hαb : α ^ 17 ≤ α ^ b := pow_le_pow_of_le_one hα0.le hα1 hb
    have hρc : ρ' ^ 30 ≤ ρ' ^ c := pow_le_pow_of_le_one hρ'0.le hρ'1 hc
    rw [show ρ' ^ c * α ^ b = α ^ b * ρ' ^ c by ring]
    exact div_le_div₀ (by positivity) hSa (by positivity) (mul_le_mul hαb hρc (by positivity)
      (by positivity))
  refine ⟨(hS_mono 4 5 4 (by norm_num) (by norm_num) (by norm_num)).trans hS30_le,
    (hS_mono 2 2 4 (by norm_num) (by norm_num) (by norm_num)).trans hS30_le,
    ?_, ?_, hR2_le⟩
  · have h := (hS_mono 2 2 0 (by norm_num) (by norm_num) (by norm_num)).trans hS30_le
    simpa only [pow_zero, one_mul] using h
  · have h := (hS_mono 0 1 0 (by norm_num) (by norm_num) (by norm_num)).trans hS30_le
    simpa only [pow_zero, pow_one, one_mul] using h

private lemma main_workCap_le_poly_aux {N_r d_r n_ols n_set r_r K_r T_r
    α ρ' S_sm R ε η stepCap : ℝ}
    (hN1 : 1 ≤ N_r) (hd_nn : 0 ≤ d_r) (hd_N : d_r ≤ N_r) (hnols_N : n_ols ≤ N_r)
    (hnset_nn : 0 ≤ n_set) (hnset_N : n_set ≤ N_r) (hr_nn : 0 ≤ r_r) (hr_N : r_r ≤ N_r)
    (hK_nn : 0 ≤ K_r) (hK_N : K_r ≤ N_r) (hKT_N : K_r * T_r ≤ N_r)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ'0 : 0 < ρ')
    (hσ1 : 1 ≤ S_sm) (hR2 : R ^ 2 ≤ N_r)
    (hS4 : S_sm ^ 4 / (ρ' ^ 4 * α ^ 5) ≤ N_r) (hS2ρ : S_sm ^ 2 / (ρ' ^ 4 * α ^ 2) ≤ N_r)
    (hS2α : S_sm ^ 2 / α ^ 2 ≤ N_r) (h1α : 1 / α ≤ N_r)
    (hε0 : 0 < ε) (hε_le1 : ε ≤ 1 / 4) (h1ε_N : 1 / ε ≤ N_r)
    (hη0 : 0 < η) (hη4 : η ≤ 4) (hlog4η : Real.log (4 / η) ≤ 13 * N_r)
    (hstep_eq : stepCap = 80 * ((r_r + 1) ^ 2 + 1) *
      (1 + (4 + 2 * (2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
        32 * (R ^ 2 + 144 * (2 * S_sm) ^ 2 / (ρ' ^ 4 * α ^ 2)) *
          ((5 / 4 : ℝ) * (S_sm * Real.sqrt (1 + Real.log (1 / α)) + 2 * S_sm / α)) ^ 2 *
          (2 * d_r + (2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
            Real.log (4 / η))) + max 0 (Real.log (1 / Real.sqrt ε)))) :
    n_ols * (d_r ^ 2 + d_r + 1) + (d_r ^ 3 + 1) + n_set * (d_r + 1 + Real.log (n_set + 2)) +
      (r_r + 1) + (K_r * T_r) * (d_r + (r_r + 2) * stepCap) + K_r ^ 2 * (d_r + 1) ≤
      10 ^ 15 * N_r ^ 7 := by
  have h1α_log : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
  have h2α_nn : 0 ≤ Real.log (2 / α) :=
    Real.log_nonneg ((one_le_div hα0).mpr (by linarith only [hα1]))
  have h4η_nn : 0 ≤ Real.log (4 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη4)
  have h2α_log : Real.log (2 / α) ≤ 2 * N_r := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos two_pos hα0)
    have h2 : 2 / α ≤ 2 * N_r := by rw [div_eq_mul_one_div]; gcongr
    linarith only [h1, h2]
  have hsqrt1α : Real.sqrt (1 + Real.log (1 / α)) ≤ 2 / α := by
    have h1 : 1 + Real.log (1 / α) ≤ 2 / α := by
      linarith only [Real.log_le_sub_one_of_pos (one_div_pos.mpr hα0),
        div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hα0.le]
    have h2 : 1 ≤ 2 / α := (one_le_div hα0).mpr (by linarith only [hα1])
    exact (Real.sqrt_le_sqrt h1).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h2]⟩)
  have hq_le : 2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5) ≤
      10 ^ 4 * N_r := by
    have h576 : 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5) ≤ 9216 * N_r := by
      calc 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5) = 9216 * (S_sm ^ 4 / (ρ' ^ 4 * α ^ 5)) := by
            ring
        _ ≤ 9216 * N_r := by gcongr
    linarith only [h2α_log, h576, hN1]
  have hKsg2_le : ((5 / 4 : ℝ) * (S_sm * Real.sqrt (1 + Real.log (1 / α)) + 2 * S_sm / α)) ^ 2 ≤
      25 * N_r := by
    have hKsg : (5 / 4 : ℝ) * (S_sm * Real.sqrt (1 + Real.log (1 / α)) + 2 * S_sm / α) ≤
        5 * (S_sm / α) := by
      have h1 : S_sm * Real.sqrt (1 + Real.log (1 / α)) ≤ S_sm * (2 / α) := by gcongr
      linarith only [h1, show (5 / 4 : ℝ) * (S_sm * (2 / α) + 2 * S_sm / α) = 5 * (S_sm / α) by
        ring]
    calc _ ≤ (5 * (S_sm / α)) ^ 2 := by gcongr
      _ = 25 * (S_sm ^ 2 / α ^ 2) := by ring
      _ ≤ 25 * N_r := by gcongr
  have hR_Λ_le : R ^ 2 + 144 * (2 * S_sm) ^ 2 / (ρ' ^ 4 * α ^ 2) ≤ 577 * N_r := by
    have h144 : 144 * (2 * S_sm) ^ 2 / (ρ' ^ 4 * α ^ 2) = 576 * (S_sm ^ 2 / (ρ' ^ 4 * α ^ 2)) := by
      ring
    linarith only [hR2, h144, hS2ρ]
  have htail_le : 2 * d_r + (2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
      Real.log (4 / η) ≤ 10020 * N_r := by
    linarith only [hd_N, hq_le, hlog4η, hN1]
  have hN12 : N_r ≤ N_r ^ 2 := le_self_pow₀ hN1 (by norm_num)
  have hN13 : N_r ≤ N_r ^ 3 := le_self_pow₀ hN1 (by norm_num)
  have hN2_ge1 : 1 ≤ N_r ^ 2 := one_le_pow₀ hN1
  have hN3_ge1 : 1 ≤ N_r ^ 3 := one_le_pow₀ hN1
  have hN23 : N_r ^ 2 ≤ N_r ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN27 : N_r ^ 2 ≤ N_r ^ 7 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN37 : N_r ^ 3 ≤ N_r ^ 7 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN17 : N_r ≤ N_r ^ 7 := le_self_pow₀ hN1 (by norm_num)
  have hlogε_le : max 0 (Real.log (1 / Real.sqrt ε)) ≤ N_r := by
    have h1 : Real.log (1 / Real.sqrt ε) ≤ N_r := by
      have hpos : 0 < 1 / Real.sqrt ε := by positivity
      have hsq : 1 / Real.sqrt ε ≤ 1 / ε := by
        have hge : (4 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith only [hε_le1])
        calc 1 / Real.sqrt ε = Real.sqrt (1 / ε) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
          _ ≤ 1 / ε := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hge]⟩
      have hlog := Real.log_le_sub_one_of_pos hpos
      linarith only [hlog, hsq, h1ε_N]
    exact max_le (by linarith only [hN1]) h1
  have hq_nn : 0 ≤ 2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5) := by
    positivity
  have htail_nn : 0 ≤ 2 * d_r +
      (2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) + Real.log (4 / η) := by
    positivity
  have hE_le : 4 + 2 * (2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
      32 * (R ^ 2 + 144 * (2 * S_sm) ^ 2 / (ρ' ^ 4 * α ^ 2)) *
        ((5 / 4 : ℝ) * (S_sm * Real.sqrt (1 + Real.log (1 / α)) + 2 * S_sm / α)) ^ 2 *
        (2 * d_r + (2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
          Real.log (4 / η)) ≤ 5 * 10 ^ 9 * N_r ^ 3 := by
    have hR_Λ_nn : 0 ≤ R ^ 2 + 144 * (2 * S_sm) ^ 2 / (ρ' ^ 4 * α ^ 2) := by positivity
    have hprod_le : 32 * (R ^ 2 + 144 * (2 * S_sm) ^ 2 / (ρ' ^ 4 * α ^ 2)) *
        ((5 / 4 : ℝ) * (S_sm * Real.sqrt (1 + Real.log (1 / α)) + 2 * S_sm / α)) ^ 2 *
        (2 * d_r + (2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
          Real.log (4 / η)) ≤ 32 * (577 * N_r) * (25 * N_r) * (10020 * N_r) := by
      gcongr
    linarith only [hprod_le, hq_le, hN1, hN13, hN3_ge1,
      show 32 * (577 * N_r) * (25 * N_r) * (10020 * N_r) = 4625232000 * N_r ^ 3 by ring]
  have hstep_le : stepCap ≤ 3 * 10 ^ 12 * N_r ^ 5 := by
    have hr2 : (r_r + 1) ^ 2 + 1 ≤ 5 * N_r ^ 2 := by
      calc (r_r + 1) ^ 2 + 1 ≤ (N_r + N_r) ^ 2 + N_r ^ 2 := by gcongr
        _ = 5 * N_r ^ 2 := by ring
    have hmid : 1 + (4 + 2 * (2 + 2 * Real.log (2 / α) +
          576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
          32 * (R ^ 2 + 144 * (2 * S_sm) ^ 2 / (ρ' ^ 4 * α ^ 2)) *
            ((5 / 4 : ℝ) * (S_sm * Real.sqrt (1 + Real.log (1 / α)) + 2 * S_sm / α)) ^ 2 *
            (2 * d_r + (2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
              Real.log (4 / η))) + max 0 (Real.log (1 / Real.sqrt ε)) ≤ 6 * 10 ^ 9 * N_r ^ 3 := by
      linarith only [hE_le, hlogε_le, hN13, hN3_ge1]
    have hinner_nn : 0 ≤ 1 + (4 + 2 * (2 + 2 * Real.log (2 / α) +
          576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
          32 * (R ^ 2 + 144 * (2 * S_sm) ^ 2 / (ρ' ^ 4 * α ^ 2)) *
            ((5 / 4 : ℝ) * (S_sm * Real.sqrt (1 + Real.log (1 / α)) + 2 * S_sm / α)) ^ 2 *
            (2 * d_r + (2 + 2 * Real.log (2 / α) + 576 * (2 * S_sm) ^ 4 / (ρ' ^ 4 * α ^ 5)) +
              Real.log (4 / η))) + max 0 (Real.log (1 / Real.sqrt ε)) := by
      have := le_max_left (0 : ℝ) (Real.log (1 / Real.sqrt ε))
      positivity
    rw [hstep_eq]
    calc 80 * ((r_r + 1) ^ 2 + 1) * _ ≤ 80 * (5 * N_r ^ 2) * (6 * 10 ^ 9 * N_r ^ 3) := by gcongr
      _ = 24 * 10 ^ 11 * N_r ^ 5 := by ring
      _ ≤ 3 * 10 ^ 12 * N_r ^ 5 := by linarith only [show (0 : ℝ) ≤ N_r ^ 5 by positivity]
  have hd_N2 : d_r ≤ N_r ^ 2 := hd_N.trans hN12
  have h1 : n_ols * (d_r ^ 2 + d_r + 1) ≤ 3 * N_r ^ 7 := by
    calc n_ols * (d_r ^ 2 + d_r + 1) ≤ N_r * (N_r ^ 2 + N_r ^ 2 + N_r ^ 2) := by gcongr
      _ = 3 * N_r ^ 3 := by ring
      _ ≤ 3 * N_r ^ 7 := by gcongr
  have h2 : d_r ^ 3 + 1 ≤ 2 * N_r ^ 7 := by
    calc d_r ^ 3 + 1 ≤ N_r ^ 3 + N_r ^ 3 := by gcongr
      _ = 2 * N_r ^ 3 := by ring
      _ ≤ 2 * N_r ^ 7 := by gcongr
  have h3 : n_set * (d_r + 1 + Real.log (n_set + 2)) ≤ 4 * N_r ^ 7 := by
    have hlog_n : Real.log (n_set + 2) ≤ 2 * N_r := by
      have h := Real.log_le_sub_one_of_pos (by linarith only [hnset_nn] : 0 < n_set + 2)
      linarith only [h, hnset_N, hN1]
    have hsum_nn : 0 ≤ d_r + 1 + Real.log (n_set + 2) := by
      have := Real.log_nonneg (by linarith only [hnset_nn] : 1 ≤ n_set + 2)
      positivity
    calc n_set * (d_r + 1 + Real.log (n_set + 2)) ≤ N_r * (N_r + N_r + 2 * N_r) := by gcongr
      _ = 4 * N_r ^ 2 := by ring
      _ ≤ 4 * N_r ^ 7 := by gcongr
  have h4 : r_r + 1 ≤ 2 * N_r ^ 7 := by linarith only [hr_N, hN1, hN17]
  have h5 : (K_r * T_r) * (d_r + (r_r + 2) * stepCap) ≤ 10 ^ 13 * N_r ^ 7 := by
    have hr2' : r_r + 2 ≤ 3 * N_r := by linarith only [hr_N, hN1]
    have hN7_nn : 0 ≤ N_r ^ 7 := by positivity
    have hstep_nn : 0 ≤ stepCap := by
      have h3 : 0 ≤ max 0 (Real.log (1 / Real.sqrt ε)) := le_max_left _ _
      rw [hstep_eq]; positivity
    calc (K_r * T_r) * (d_r + (r_r + 2) * stepCap)
        ≤ N_r * (N_r + (3 * N_r) * (3 * 10 ^ 12 * N_r ^ 5)) := by gcongr
      _ = N_r ^ 2 + 9 * 10 ^ 12 * N_r ^ 7 := by ring
      _ ≤ 10 ^ 13 * N_r ^ 7 := by linarith only [hN27, hN7_nn]
  have h6 : K_r ^ 2 * (d_r + 1) ≤ 2 * N_r ^ 7 := by
    calc K_r ^ 2 * (d_r + 1) ≤ N_r ^ 2 * (N_r + N_r) := by gcongr
      _ = 2 * N_r ^ 3 := by ring
      _ ≤ 2 * N_r ^ 7 := by gcongr
  linarith only [h1, h2, h3, h4, h5, h6, show 0 ≤ N_r ^ 7 by positivity]

/-- Explicit `≤ 10^15 * N^7` upper bound on the Algorithm 1 work formula whenever each DGT19
rejection-sampling call takes at most `psgdStepCap` steps (`thm:main`, `main.tex` L384). -/
theorem mainWorkCap_le_poly_sampleSize (d k : ℕ) {α β R σ ρ ζ δ : ℝ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ)
    (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R) (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let n_ols := mainWarmStartSampleSize d α β R σ ρ δ
    let n_set := mainSetSampleSize d k α β R σ ρ ζ δ
    let r := mainSetNumRemoved d k α β R σ ρ ζ
    let K := mainBoosterReps δ
    let T := mainHorizon d α β R σ ρ ζ
    let N := mainSampleSize d k α β R σ ρ ζ δ
    let ε := mainSetError d α β R σ ρ ζ
    let η := (δ / 6) / ((K : ℝ) * (T : ℝ))
    let stepCap := psgdStepCap d (r + 1) α (2 * (σ + β)) ρ σ R ε (Real.sqrt ε) η
    (n_ols : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
      (n_set : ℝ) * ((d : ℝ) + 1 + Real.log ((n_set : ℝ) + 2)) + ((r : ℝ) + 1) +
      (K : ℝ) * (T : ℝ) * ((d : ℝ) + (((r + 1 : ℕ) : ℝ) + 1) * stepCap) +
      (K : ℝ) ^ 2 * ((d : ℝ) + 1) ≤ 10 ^ 15 * (N : ℝ) ^ 7 := by
  intro n_ols n_set r K T N ε η stepCap
  have hN_eq : (N : ℝ) = (n_ols : ℝ) + 2 * (n_set : ℝ) + 2 * (K : ℝ) * (T : ℝ) := by
    exact_mod_cast mainSampleSize_def d k α β R σ ρ ζ δ
  have hnols_1 : 1 ≤ n_ols := by
    rw [show n_ols = mainWarmStartSampleSize d α β R σ ρ δ from rfl, mainWarmStartSampleSize_def]
    exact olsWarmStartSampleSize_pos _ _ _ _ _ _ _ _
  have hK1 : 1 ≤ K := by
    rw [show K = mainBoosterReps δ from rfl, mainBoosterReps_def]
    exact psgdBoosterReps_pos _
  have hT1 : 1 ≤ T := by
    rw [show T = mainHorizon d α β R σ ρ ζ from rfl, mainHorizon_def]
    exact psgdHorizon_pos _ _ _ _ _ _ _ _ _
  have hnols_N : (n_ols : ℝ) ≤ (N : ℝ) := by
    linarith only [hN_eq, show (0 : ℝ) ≤ (n_set : ℝ) by positivity,
      show (0 : ℝ) ≤ (K : ℝ) * (T : ℝ) by positivity]
  have hnset_N : (n_set : ℝ) ≤ (N : ℝ) := by
    linarith only [hN_eq, show (0 : ℝ) ≤ (n_ols : ℝ) by positivity,
      show (0 : ℝ) ≤ (n_set : ℝ) by positivity, show (0 : ℝ) ≤ (K : ℝ) * (T : ℝ) by positivity]
  have hKT_N : (K : ℝ) * (T : ℝ) ≤ (N : ℝ) := by
    linarith only [hN_eq, show (0 : ℝ) ≤ (n_ols : ℝ) by positivity,
      show (0 : ℝ) ≤ (n_set : ℝ) by positivity, show (0 : ℝ) ≤ (K : ℝ) * (T : ℝ) by positivity]
  have hK_N : (K : ℝ) ≤ (N : ℝ) := by
    have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    have h1 : (K : ℝ) ≤ (K : ℝ) * (T : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hT1'
    exact h1.trans hKT_N
  have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
    (show (1 : ℝ) ≤ (n_ols : ℝ) from by exact_mod_cast hnols_1).trans hnols_N
  have hr_N : (r : ℝ) ≤ (N : ℝ) :=
    (show (r : ℝ) ≤ (n_set : ℝ) by
      exact_mod_cast mainSetNumRemoved_le_sampleSize d k hk hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ hδ0
        (by linarith only [hδ1])).trans hnset_N
  have hd_N : (d : ℝ) ≤ (N : ℝ) :=
    (main_d_le_n_ols d hα0 hα1 hρ0 hσ1 hR0 hδ0 hδ1).trans hnols_N
  have h1ε_nset : 1 / ε ≤ (n_set : ℝ) :=
    main_inv_eps_le_n_set d k hk hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ hδ0 hδ1
  have h1ε_N : 1 / ε ≤ (N : ℝ) := h1ε_nset.trans hnset_N
  have ⟨hS4, hS2ρ, hS2α, h1α_eps, hR2_eps⟩ :=
    main_params_le_inv_eps d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  have ⟨hε0, hεq, _, _⟩ := mainSetError_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  have hS1 : 1 ≤ σ + β := by linarith only [hσ1, hβ0]
  have hlog4η : Real.log (4 / η) ≤ 13 * (N : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    have h4η_eq : 4 / η = 12 * ((K : ℝ) * (T : ℝ)) * (2 / δ) := by
      dsimp [η]; field_simp [hδ0.ne', hK_pos.ne', hT_pos.ne']; ring
    have hlog2δ : Real.log (2 / δ) ≤ (K : ℝ) := by
      have h2δ_le : 2 / δ ≤ 2 / (δ / 3) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith only [hδ0])
      have hlog_le : Real.log (2 / δ) ≤ Real.log (2 / (δ / 3)) :=
        Real.log_le_log (div_pos two_pos hδ0) h2δ_le
      have hK_ge : Real.log (2 / (δ / 3)) ≤ (K : ℝ) := by
        have h1 : 0 ≤ Real.log (2 / (δ / 3)) :=
          Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith only [hδ1]))
        have h2 : 300 * Real.log (2 / (δ / 3)) ≤ (psgdBoosterReps (δ / 3) : ℝ) := by
          rw [psgdBoosterReps_def, Nat.cast_add, Nat.cast_one]
          linarith only [Nat.le_ceil (300 * Real.log (2 / (δ / 3)))]
        dsimp [K]; rw [mainBoosterReps_def]; linarith only [h1, h2]
      exact hlog_le.trans hK_ge
    have hlogKT : Real.log ((K : ℝ) * (T : ℝ)) ≤ (N : ℝ) := by
      have hKT_ge1 : (1 : ℝ) ≤ (K : ℝ) * (T : ℝ) := by
        exact_mod_cast Nat.mul_pos hK1 hT1
      have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hKT_ge1)
      linarith only [h, hKT_N]
    have hlog12 : Real.log 12 ≤ 11 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num :
      (0 : ℝ) < 12)]
    rw [h4η_eq, Real.log_mul (by positivity) (div_pos two_pos hδ0).ne',
      Real.log_mul (by norm_num) (by positivity)]
    linarith only [hlog12, hlogKT, hlog2δ, hK_N, hN1]
  have hΛ_eq : max (2 * (σ + β)) 1 = 2 * (σ + β) := max_eq_left (by linarith only [hS1])
  have hstep_eq : stepCap = 80 * (((r : ℝ) + 1) ^ 2 + 1) *
      (1 + (4 + 2 * (2 + 2 * Real.log (2 / α) +
        576 * (2 * (σ + β)) ^ 4 / (min ρ 1 ^ 4 * α ^ 5)) +
        32 * (R ^ 2 + 144 * (2 * (σ + β)) ^ 2 / (min ρ 1 ^ 4 * α ^ 2)) *
          ((5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) +
            2 * (σ + β) / α)) ^ 2 *
          (2 * (d : ℝ) + (2 + 2 * Real.log (2 / α) +
            576 * (2 * (σ + β)) ^ 4 / (min ρ 1 ^ 4 * α ^ 5)) + Real.log (4 / η))) +
        max 0 (Real.log (1 / Real.sqrt ε))) := by
    dsimp [stepCap]; rw [psgdStepCap_def, hΛ_eq]; push_cast; rfl
  have hη4 : η ≤ 4 := by
    have hKT_ge1 : (1 : ℝ) ≤ (K : ℝ) * (T : ℝ) := by exact_mod_cast Nat.mul_pos hK1 hT1
    dsimp [η]; rw [div_le_iff₀ (by positivity)]
    calc δ / 6 ≤ 1 := by linarith only [hδ1]
      _ ≤ 4 * ((K : ℝ) * (T : ℝ)) := by nlinarith only [hKT_ge1]
  set stepBound : ℝ := 80 * (((r : ℝ) + 1) ^ 2 + 1) *
      (1 + (4 + 2 * (2 + 2 * Real.log (2 / α) +
        576 * (2 * (σ + β)) ^ 4 / (min ρ 1 ^ 4 * α ^ 5)) +
        32 * (R ^ 2 + 144 * (2 * (σ + β)) ^ 2 / (min ρ 1 ^ 4 * α ^ 2)) *
          ((5 / 4 : ℝ) * ((σ + β) * Real.sqrt (1 + Real.log (1 / α)) +
            2 * (σ + β) / α)) ^ 2 *
          (2 * (d : ℝ) + (2 + 2 * Real.log (2 / α) +
            576 * (2 * (σ + β)) ^ 4 / (min ρ 1 ^ 4 * α ^ 5)) + Real.log (4 / η))) +
        max 0 (Real.log (1 / Real.sqrt ε)))
  have hstep_le : stepCap ≤ stepBound := by
    rw [hstep_eq]
    have h1α_log : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
    have h2α_log : 0 ≤ Real.log (2 / α) :=
      Real.log_nonneg ((one_le_div hα0).mpr (by linarith only [hα1]))
    have hlog4η_nn : 0 ≤ Real.log (4 / η) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr hη4)
    have hq_nn : 0 ≤ 2 + 2 * Real.log (2 / α) +
        576 * (2 * (σ + β)) ^ 4 / (min ρ 1 ^ 4 * α ^ 5) := by
      have := lt_min hρ0 zero_lt_one; positivity
    dsimp [stepBound]
    gcongr; linarith only [hβ0]
  have haux := main_workCap_le_poly_aux (N_r := (N : ℝ)) (d_r := (d : ℝ)) (n_ols := (n_ols : ℝ))
    (n_set := (n_set : ℝ)) (r_r := (r : ℝ)) (K_r := (K : ℝ)) (T_r := (T : ℝ))
    (α := α) (ρ' := min ρ 1) (S_sm := σ + β) (R := R) (ε := ε) (η := η) (stepCap := stepBound)
    hN1 (Nat.cast_nonneg d) hd_N hnols_N (Nat.cast_nonneg n_set) hnset_N (Nat.cast_nonneg r) hr_N
    (Nat.cast_nonneg K) hK_N hKT_N hα0 hα1 (lt_min hρ0 zero_lt_one)
    hS1 (hR2_eps.trans h1ε_N) (hS4.trans h1ε_N) (hS2ρ.trans h1ε_N) (hS2α.trans h1ε_N)
    (h1α_eps.trans h1ε_N) hε0 hεq h1ε_N (by positivity) hη4 hlog4η rfl
  have hr1 : (((r + 1 : ℕ) : ℝ) + 1) = (r : ℝ) + 2 := by push_cast; ring
  rw [hr1]
  have hmono : (n_ols : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
      (n_set : ℝ) * ((d : ℝ) + 1 + Real.log ((n_set : ℝ) + 2)) + ((r : ℝ) + 1) +
      (K : ℝ) * (T : ℝ) * ((d : ℝ) + ((r : ℝ) + 2) * stepCap) +
      (K : ℝ) ^ 2 * ((d : ℝ) + 1) ≤
      (n_ols : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
      (n_set : ℝ) * ((d : ℝ) + 1 + Real.log ((n_set : ℝ) + 2)) + ((r : ℝ) + 1) +
      (K : ℝ) * (T : ℝ) * ((d : ℝ) + ((r : ℝ) + 2) * stepBound) +
      (K : ℝ) ^ 2 * ((d : ℝ) + 1) := by
    gcongr
  exact hmono.trans haux

/-- Explicit `≤ 10^15 * N^7` upper bound on `algMainWork` on any sample realization where each DGT19
rejection-sampling call satisfies the `psgdStepCap` bound (`thm:main`, `main.tex` L384). -/
theorem algMainWork_le_poly (d k : ℕ) {α β R σ ρ ζ δ : ℝ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ)
    (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R) (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (xy : Fin (mainSampleSize d k α β R σ ρ ζ δ) → EuclideanSpace ℝ (Fin d) × ℝ)
    (ξ : Fin (mainSetSampleSize d k α β R σ ρ ζ δ) → ℝ)
    (u : Fin (mainBoosterReps δ) → Fin (mainHorizon d α β R σ ρ ζ) → Set.Ioo (0 : ℝ) 1)
    (hsteps :
      let n_ols := mainWarmStartSampleSize d α β R σ ρ δ
      let n_set := mainSetSampleSize d k α β R σ ρ ζ δ
      let K := mainBoosterReps δ
      let T := mainHorizon d α β R σ ρ ζ
      let hN := mainSampleSize_def d k α β R σ ρ ζ δ
      let wHat := olsEstimator
        (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
          ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).1)
        (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
          ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).2)
      let ε := mainSetError d α β R σ ρ ζ
      let R_S := mainClipRadius α β R σ ε
      let r := mainSetNumRemoved d k α β R σ ρ ζ
      let y_pos : Fin n_set → ℝ := fun i ↦
        (xy ⟨n_ols + i.1, hN ▸ Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ two_pos)) n_ols)
          (Nat.le_add_right _ _)⟩).2
      let x_unl : Fin n_set → EuclideanSpace ℝ (Fin d) := fun i ↦
        (xy ⟨n_ols + n_set + i.1, hN ▸ Nat.lt_of_lt_of_le
          (Nat.add_assoc n_ols n_set i.1 ▸ Nat.add_lt_add_left
            (two_mul n_set ▸ Nat.add_lt_add_left i.2 n_set) n_ols)
          (Nat.le_add_right _ _)⟩).1
      let l := clippedTruncationSetLeft r wHat y_pos x_unl ξ R_S
      let r_end := clippedTruncationSetRight r wHat y_pos x_unl ξ R_S
      let seeds : Fin K → Fin T → GradientSamplerSeed d := fun k_run t ↦
        let idx1 : ℕ := n_ols + 2 * n_set + 2 * (k_run.1 * T + t.1)
        have hkt : k_run.1 * T + t.1 < K * T :=
          (Nat.add_lt_add_left t.2 _).trans_le
            ((Nat.succ_mul k_run.1 T).symm ▸ Nat.mul_le_mul_right T k_run.2)
        have h1 : idx1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
          rw [Nat.mul_assoc]
          exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hkt two_pos) _)
        have h2 : idx1 + 1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
          have hlt : 2 * (k_run.1 * T + t.1) + 1 < 2 * (K * T) := by omega
          rw [Nat.mul_assoc]; exact Nat.add_lt_add_left hlt _)
        (xy ⟨idx1, h1⟩, ((xy ⟨idx1 + 1, h2⟩).1, u k_run t))
      let Λ := 2 * (σ + β)
      let M := 3 * (σ + β)
      let ρ' := min ρ 1
      let P_set := projectionBall wHat Λ ρ' α
      let κ := psgdLocalSCModulus α Λ M ρ'
      let η := (δ / 6) / ((K : ℝ) * (T : ℝ))
      let stepCap := psgdStepCap d (r + 1) α Λ ρ σ R ε (Real.sqrt ε) η
      ∀ (k_run : Fin K) (t : Fin T),
        let w := psgdOracleIterates P_set κ wHat
          (gradientSamplerVec l r_end (Real.sqrt ε)) (seeds k_run) t.1
        (dgtSamplerSteps (r + 1) (survivalProb (seeds k_run t).2.1 w
          (⋃ i : Fin (r + 1), Set.Icc (l i) (r_end i))) (Real.sqrt ε) : ℝ) ≤ stepCap) :
    algMainWork α β R σ ρ ζ δ xy ξ u ≤ 10 ^ 15 * (mainSampleSize d k α β R σ ρ ζ δ : ℝ) ^ 7 := by
  have hcap := mainWorkCap_le_poly_sampleSize d k hk hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ hδ0 hδ1
  dsimp only at hcap hsteps
  rw [algMainWork_def]
  dsimp only
  refine le_trans ?_ hcap
  gcongr
  calc _ ≤ ∑ _k_run : Fin (mainBoosterReps δ), ∑ _t : Fin (mainHorizon d α β R σ ρ ζ),
        ((d : ℝ) + (((mainSetNumRemoved d k α β R σ ρ ζ + 1 : ℕ) : ℝ) + 1) *
          psgdStepCap d (mainSetNumRemoved d k α β R σ ρ ζ + 1) α (2 * (σ + β)) ρ σ R
            (mainSetError d α β R σ ρ ζ) (Real.sqrt (mainSetError d α β R σ ρ ζ))
            ((δ / 6) / ((mainBoosterReps δ : ℝ) * (mainHorizon d α β R σ ρ ζ : ℝ)))) := by
        refine Finset.sum_le_sum fun k_run _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
        have hkt := hsteps k_run t
        gcongr
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ComplexityBounds

end Papers.arxiv_2602_12534

end
