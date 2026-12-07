module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17232.EarlyStopping
public import Papers.arxiv_2605_17232.StepComplexityLemmas

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Step Complexity for Uniformization (`Corollary 3.4`)

Formalization of `Corollary 3.4` (`main.tex:476-495`) for
`arXiv:2605.17232v5` under standard Lean axioms. Combines the early-stopping IPM convergence
bounds (`Corollary 3.3`) with the uniformization expected step-count bounds for both masked and
uniform rate matrices, together with geometric time-grid construction and concrete multi-token
joint non-vacuity witnesses.

## Main results

* `exists_geometric_timeGrid`: construction of a strictly increasing geometric time discretization
  `δ = t_0 < t_1 < ⋯ < t_{N_B} = T` with bounded step ratio `t_{k+1} / t_k ≤ R`.
* Case 1 (masked rate): `ipmDist_early_stopped_masked_lt_of_params`,
  `ipmDist_early_stopped_masked_of_osc_lt_of_params`, `cor_stepComplexity_masked`,
  `cor_stepComplexity_masked_bigO`.
* Case 2 (uniform rate): `ipmDist_early_stopped_uniform_se_lt_of_params`,
  `ipmDist_early_stopped_uniform_se_of_osc_lt_of_params`, `cor_stepComplexity_uniform`,
  `cor_stepComplexity_uniform_bigO`.
* Joint intended-domain non-vacuity on `Fin 2 → Fin 3`:
  `joint_nonvacuity_cor_stepComplexity_masked`, `joint_nonvacuity_cor_stepComplexity_uniform`.

## References

* `main.tex` (`arXiv:2605.17232v5`):
  `Corollary 3.4` (`main.tex:476-495`),
  `Eq. (113)` (`main.tex:2279-2283`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

/-! ### 1. Geometric time grid and shared three-term error helper -/

section GeometricGridAndError

/-- Existence of a strictly increasing geometric time grid from `δ` to `T` whose consecutive
step ratios are bounded by `R > 1`. -/
theorem exists_geometric_timeGrid {δ T R : ℝ} (hδ : 0 < δ) (hδT : δ < T) (hR : 1 < R) :
    ∃ (N_B : ℕ) (t : Fin (N_B + 1) → ℝ),
      t 0 = δ ∧ t (Fin.last N_B) = T ∧ StrictMono t ∧
        ∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R := by
  have hT_pos : 0 < T := hδ.trans hδT
  have hratio_gt : 1 < T / δ := (one_lt_div hδ).mpr hδT
  have hlog_ratio : 0 < Real.log (T / δ) := Real.log_pos hratio_gt
  have hlogR : 0 < Real.log R := Real.log_pos hR
  let N_B : ℕ := ⌈Real.log (T / δ) / Real.log R⌉₊ + 1
  have hN_pos : (0 : ℝ) < (N_B : ℝ) := by positivity
  let t : Fin (N_B + 1) → ℝ := fun k ↦
    δ * Real.exp ((k.val : ℝ) / (N_B : ℝ) * Real.log (T / δ))
  refine ⟨N_B, t, ?_, ?_, ?_, ?_⟩
  · simp [t]
  · simp only [t, Fin.val_last, div_self hN_pos.ne', one_mul,
      Real.exp_log (div_pos hT_pos hδ)]
    exact mul_div_cancel₀ T hδ.ne'
  · intro i j hij
    dsimp only [t]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hδ
    have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hij' hN_pos) hlog_ratio
  · intro k
    dsimp only [t]
    rw [mul_div_mul_left _ _ hδ.ne', ← Real.exp_sub]
    have hexp_eq :
        ((k.succ.val : ℝ) / (N_B : ℝ) * Real.log (T / δ) -
          (k.castSucc.val : ℝ) / (N_B : ℝ) * Real.log (T / δ)) =
          Real.log (T / δ) / (N_B : ℝ) := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hexp_eq, ← Real.exp_log (zero_lt_one.trans hR)]
    refine Real.exp_le_exp.mpr ?_
    have hceil : Real.log (T / δ) / Real.log R ≤ (N_B : ℝ) := by
      have h1 : Real.log (T / δ) / Real.log R ≤ (⌈Real.log (T / δ) / Real.log R⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈Real.log (T / δ) / Real.log R⌉₊ : ℝ) ≤ (N_B : ℝ) := by
        dsimp only [N_B]; push_cast; linarith
      exact h1.trans h2
    exact (div_le_iff₀ hN_pos).mpr ((div_le_iff₀ hlogR).mp hceil |>.trans_eq (mul_comm _ _))

private lemma two_mul_C_Psi_three_terms_lt {d : ℕ} {β : ℝ → ℝ}
    {δ T ε C_Psi β_min β_max A L : ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) (hC : 0 < C_Psi) (hd : 0 < d)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T)
    (hδ_hi : δ < ε / (6 * C_Psi * (d : ℝ) * β_max))
    (hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (d : ℝ) / ε) < T)
    (hloss_lt : 72 * (d : ℝ) * C_Psi ^ 2 * A * L < ε ^ 2) :
    2 * C_Psi * ((d : ℝ) * (∫ t in (0 : ℝ)..δ, β t) +
      (d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t) +
      Real.sqrt (2 * d) * Real.sqrt A * Real.sqrt L) < ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT : 0 ≤ T := hδ.le.trans hδT
  have hβmax_pos : 0 < β_max :=
    lt_of_lt_of_le hβmin ((hβ_bdd 0 ⟨le_rfl, hT⟩).1.trans (hβ_bdd 0 ⟨le_rfl, hT⟩).2)
  have hterm1 : 2 * C_Psi * ((d : ℝ) * (∫ t in (0 : ℝ)..δ, β t)) < ε / 3 := by
    have hint_δ : ∫ t in (0 : ℝ)..δ, β t ≤ δ * β_max := by
      have hsub : IntervalIntegrable β volume 0 δ :=
        hint_β.mono_set (by rw [uIcc_of_le hδ.le, uIcc_of_le hT]; exact Icc_subset_Icc_right hδT)
      have hmi := intervalIntegral.integral_mono_on hδ.le hsub intervalIntegrable_const
        fun t ht ↦ (hβ_bdd t ⟨ht.1, ht.2.trans hδT⟩).2
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmi
    have hδ_mul : δ * (6 * C_Psi * (d : ℝ) * β_max) < ε :=
      (lt_div_iff₀ (by positivity)).mp hδ_hi
    have hle : 2 * C_Psi * ((d : ℝ) * (∫ t in (0 : ℝ)..δ, β t)) ≤
        2 * C_Psi * ((d : ℝ) * (δ * β_max)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_δ hd_pos.le) (by positivity)
    linarith
  have hterm2 : 2 * C_Psi * ((d : ℝ) * Real.exp (-∫ t in (0 : ℝ)..T, β t)) < ε / 3 := by
    have hint_T : T * β_min ≤ ∫ t in (0 : ℝ)..T, β t := by
      have hmi := intervalIntegral.integral_mono_on hT intervalIntegrable_const hint_β
        fun t ht ↦ (hβ_bdd t ht).1
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmi
    have hlog_lt : Real.log (6 * C_Psi * (d : ℝ) / ε) < ∫ t in (0 : ℝ)..T, β t := by
      have h1 : Real.log (6 * C_Psi * (d : ℝ) / ε) < T * β_min := by
        have hmul := mul_lt_mul_of_pos_left hT_lo hβmin
        rwa [← mul_assoc, one_div, mul_inv_cancel₀ hβmin.ne', one_mul, mul_comm β_min T] at hmul
      exact h1.trans_le hint_T
    have hexp_lt : Real.exp (-∫ t in (0 : ℝ)..T, β t) < ε / (6 * C_Psi * (d : ℝ)) := by
      have h1 : Real.exp (-∫ t in (0 : ℝ)..T, β t) <
          Real.exp (-Real.log (6 * C_Psi * (d : ℝ) / ε)) :=
        Real.exp_lt_exp.mpr (neg_lt_neg hlog_lt)
      rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at h1
      exact h1
    have hmul := mul_lt_mul_of_pos_left hexp_lt (show 0 < 2 * C_Psi * (d : ℝ) by positivity)
    have hrhs : 2 * C_Psi * (d : ℝ) * (ε / (6 * C_Psi * (d : ℝ))) = ε / 3 := by
      field_simp [hC.ne', hd_pos.ne']; ring
    linarith
  have hterm3 : 2 * C_Psi * (Real.sqrt (2 * d) * Real.sqrt A * Real.sqrt L) < ε / 3 := by
    by_cases hA : 0 ≤ A
    · by_cases hL : 0 ≤ L
      · set X : ℝ := 2 * C_Psi * (Real.sqrt (2 * d) * Real.sqrt A * Real.sqrt L)
        have hX_nn : 0 ≤ X := by positivity
        have hX_sq : X ^ 2 = 8 * (d : ℝ) * C_Psi ^ 2 * A * L := by
          dsimp only [X]
          simp_rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * d by positivity),
            Real.sq_sqrt hA, Real.sq_sqrt hL]
          ring
        have hsq_lt : X ^ 2 < (ε / 3) ^ 2 := by rw [hX_sq]; linarith
        nlinarith [sq_nonneg (X - ε / 3)]
      · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hL), mul_zero, mul_zero]; positivity
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hA), mul_zero, zero_mul, mul_zero]; positivity
  linarith

end GeometricGridAndError

/-! ### 2. Case 1 — Masked rate (Corollary 3.4) -/

section MaskedStepComplexity

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Parameter-based `< ε` early-stopping IPM convergence guarantee for masked diffusion
(sup-norm bounded test class). -/
theorem ipmDist_early_stopped_masked_lt_of_params (m : S) (d : ℕ) {β : ℝ → ℝ}
    {δ T ε C_Psi β_min β_max : ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) (hC : 0 < C_Psi) (hd : 0 < d)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi)
    (hδ_hi : δ < ε / (6 * C_Psi * (d : ℝ) * β_max))
    (hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (d : ℝ) / ε) < T)
    (hloss_lt : 72 * (d : ℝ) * C_Psi ^ 2 *
      (∫ u in (0 : ℝ)..T, β u *
        (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ u (allMaskSeq m d))) *
      (seLossIcc (maskedRateMatrix m d β)
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u))
          sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossIcc m d β
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u))
          sTil δ T) < ε ^ 2) :
    ipmDist Psi p₀
      (approxReverseMarginalIcc (maskedRateMatrix m d β) sTil δ T (maskedBaseDist m d) δ) < ε :=
  (ipmDist_early_stopped_masked_le m d hδ.le hδT
    (fun t ht ↦ hβmin.le.trans (hβ_bdd t ht).1) hint_β hp₀
    hsTil_meas hsTil_nn hint_rev_Icc hsTil_bdd hC.le hPsi).trans_lt
    (two_mul_C_Psi_three_terms_lt hδ hδT hε hC hd hβmin hβ_bdd hint_β hδ_hi hT_lo hloss_lt)

/-- Parameter-based `< ε` early-stopping IPM convergence guarantee for masked diffusion
(oscillation-bounded test class). -/
theorem ipmDist_early_stopped_masked_of_osc_lt_of_params (m : S) (d : ℕ) {β : ℝ → ℝ}
    {δ T ε C_Psi β_min β_max : ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) (hC : 0 < C_Psi) (hd : 0 < d)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)}
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi)
    (hδ_hi : δ < ε / (6 * C_Psi * (d : ℝ) * β_max))
    (hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (d : ℝ) / ε) < T)
    (hloss_lt : 72 * (d : ℝ) * C_Psi ^ 2 *
      (∫ u in (0 : ℝ)..T, β u *
        (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ u (allMaskSeq m d))) *
      (seLossIcc (maskedRateMatrix m d β)
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u))
          sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossIcc m d β
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u))
          sTil δ T) < ε ^ 2) :
    ipmDist Psi p₀
      (approxReverseMarginalIcc (maskedRateMatrix m d β) sTil δ T (maskedBaseDist m d) δ) < ε :=
  (ipmDist_early_stopped_masked_of_osc_le m d hδ.le hδT
    (fun t ht ↦ hβmin.le.trans (hβ_bdd t ht).1) hint_β hp₀
    hsTil_meas hsTil_nn hint_rev_Icc hsTil_bdd hC.le hPsi).trans_lt
    (two_mul_C_Psi_three_terms_lt hδ hδT hε hC hd hβmin hβ_bdd hint_β hδ_hi hT_lo hloss_lt)

private lemma integrableOn_approxRevGen_masked_of_upper (m : S) (d : ℕ) {β : ℝ → ℝ}
    {δ T β_min β_max c_s : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y) (hcs : 0 ≤ c_s)
    (hsTil_upper : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < maskedRateMatrix m d β u y x →
      sTil u x y ≤ c_s * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u) x y) :
    ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc δ T) := by
  have hT : 0 ≤ T := hδ.le.trans hδT
  have hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u := fun u hu ↦ hβmin.le.trans (hβ_bdd u hu).1
  have hβmax_nn : 0 ≤ β_max := hβmin.le.trans
    ((hβ_bdd 0 ⟨le_rfl, hT⟩).1.trans (hβ_bdd 0 ⟨le_rfl, hT⟩).2)
  have hint_β_Icc : IntegrableOn β (Icc δ T) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint_β).mono_set
      (Icc_subset_Icc_left hδ.le)
  let M : ℝ := c_s * ((d : ℝ) * β_max / (δ * β_min))
  have hM_nn : 0 ≤ M := by positivity
  have hprod := isMarkovGenerator_productTokGenerator (isMarkovGenerator_maskedTokGenerator m) d
  intro x y hxy
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  have hmeas : AEStronglyMeasurable
      (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (volume.restrict (Ioc δ T)) :=
    (((hsTil_meas x y).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).mul
      ((hint_β_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.mul_const
        (productTokGenerator (maskedTokGenerator S m) d y x))).congr
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply]; rw [approxRevGen_of_ne _ _ t hxy, maskedRateMatrix_apply])
  refine ((integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).norm).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu_Icc : u ∈ Icc δ T := Ioc_subset_Icc_self hu
  have hu0 : 0 ≤ u := hδ.le.trans hu.1.le
  have hu_0T : u ∈ Icc 0 T := ⟨hu0, hu.2⟩
  have hQ_nn : 0 ≤ maskedRateMatrix m d β u y x := by
    rw [maskedRateMatrix_apply]; exact mul_nonneg (hnn u hu_0T) (hprod.offDiag hxy.symm)
  rw [approxRevGen_of_ne _ _ u hxy, Real.norm_of_nonneg
    (mul_nonneg (hsTil_nn u hu_Icc x y hxy) hQ_nn)]
  rw [Real.norm_of_nonneg hM_nn]
  by_cases hQ : 0 < maskedRateMatrix m d β u y x
  · have hint_u : IntervalIntegrable β volume 0 u := hint_β.mono_set (by
      rw [uIcc_of_le hu0, uIcc_of_le hT]; exact Icc_subset_Icc_right hu.2)
    have hint_ge : δ * β_min ≤ ∫ τ in (0 : ℝ)..u, β τ := by
      have hmi := intervalIntegral.integral_mono_on hu0 intervalIntegrable_const hint_u
        fun τ hτ ↦ (hβ_bdd τ ⟨hτ.1, hτ.2.trans hu.2⟩).1
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmi
      exact (mul_le_mul_of_nonneg_right hu.1.le hβmin.le).trans hmi
    have hpos_int : 0 < ∫ τ in (0 : ℝ)..u, β τ := lt_of_lt_of_le (mul_pos hδ hβmin) hint_ge
    have hp_prob := isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT
      hint_β hp₀ hu0
    have hterm_nn (z : Fin d → S) (hz : z ∈ Finset.univ.erase x) :
        0 ≤ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u) x z *
          maskedRateMatrix m d β u z x := by
      refine mul_nonneg ?_ ?_
      · rw [discreteScore_apply]; exact div_nonneg (hp_prob.nonneg z) (hp_prob.nonneg x)
      · rw [maskedRateMatrix_apply]
        exact mul_nonneg (hnn u hu_0T) (hprod.offDiag (Finset.ne_of_mem_erase hz))
    have hle_sum : discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u) x y *
        maskedRateMatrix m d β u y x ≤
        ∑ z ∈ Finset.univ.erase x,
          discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u) x z *
            maskedRateMatrix m d β u z x :=
      Finset.single_le_sum hterm_nn (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
    have hsum_bd := sum_discreteScore_mul_maskedRateMatrix_le_div_integral m d hu0 hu.2 hnn hint_β
      hpos_int hp₀ x
    have hdiv_bd : (d : ℝ) * β u / ∫ τ in (0 : ℝ)..u, β τ ≤ (d : ℝ) * β_max / (δ * β_min) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ_bdd u hu_0T).2
        (Nat.cast_nonneg d)) hpos_int.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) hβmax_nn) (mul_pos hδ hβmin)
          hint_ge)
    calc sTil u x y * maskedRateMatrix m d β u y x
        ≤ (c_s * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u) x y) *
            maskedRateMatrix m d β u y x :=
          mul_le_mul_of_nonneg_right (hsTil_upper u hu x y hxy hQ) hQ_nn
      _ = c_s * (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u) x y *
            maskedRateMatrix m d β u y x) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left (hle_sum.trans (hsum_bd.trans hdiv_bd)) hcs
  · have hQ0 : maskedRateMatrix m d β u y x = 0 := le_antisymm (not_lt.mp hQ) hQ_nn
    rw [hQ0, mul_zero]; exact hM_nn

/-- `Corollary 3.4` (`main.tex:476-495`), Case 1 (masked rate): joint `< ε` IPM approximation
guarantee and explicit expected uniformization step-complexity bound. -/
theorem cor_stepComplexity_masked (m : S) (d : ℕ) {β : ℝ → ℝ}
    {δ T ε C_Psi β_min β_max c_δ c_T a_T R C c_s : ℝ}
    {N_B : ℕ} {t : Fin (N_B + 1) → ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) (hC_Psi : 0 < C_Psi) (hd : 0 < d)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi)
    (hδ_hi : δ < ε / (6 * C_Psi * (d : ℝ) * β_max))
    (hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (d : ℝ) / ε) < T)
    (hloss_lt : 72 * (d : ℝ) * C_Psi ^ 2 *
      (∫ u in (0 : ℝ)..T, β u *
        (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ u (allMaskSeq m d))) *
      (seLossIcc (maskedRateMatrix m d β)
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u))
          sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossIcc m d β
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u))
          sTil δ T) < ε ^ 2)
    (hc_δ : 0 < c_δ) (hc_T : 0 < c_T) (ha_T : 1 ≤ a_T)
    (ha_T_prod : 1 < a_T * ((d : ℝ) * C_Psi / ε))
    (hδ_lo : c_δ * (ε / ((d : ℝ) * C_Psi * β_max)) ≤ δ)
    (hT_hi : T ≤ (c_T / β_min) * Real.log (a_T * ((d : ℝ) * C_Psi / ε)))
    (ht0 : t 0 = δ) (htlast : t (Fin.last N_B) = T) (hmono : StrictMono t)
    (hR : 1 < R) (hratio : ∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R)
    (hC : 1 ≤ C) (hcs : 0 ≤ c_s)
    (hsTil_upper : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < maskedRateMatrix m d β u y x →
      sTil u x y ≤ c_s * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u) x y) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (maskedRateMatrix m d β) sTil δ T (maskedBaseDist m d) δ) < ε ∧
      expectedUniformizationSteps (maskedRateMatrix m d β) sTil C t ≤
        C * c_s * ((R - 1) / Real.log R) * (d : ℝ) * (β_max / β_min) *
          (Real.log (c_T * a_T / c_δ) +
            2 * Real.log ((β_max / β_min) * ((d : ℝ) * C_Psi / ε))) := by
  have hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (maskedRateMatrix m d β) sTil t x y) (Icc δ T) :=
    integrableOn_approxRevGen_masked_of_upper m d hδ hδT hβmin hβ_bdd hint_β hp₀ hsTil_meas
      hsTil_nn hcs hsTil_upper
  refine ⟨ipmDist_early_stopped_masked_lt_of_params m d hδ hδT hε hC_Psi hd hβmin hβ_bdd hint_β
    hp₀ hsTil_meas hsTil_nn hint_rev_Icc hsTil_bdd hPsi hδ_hi hT_lo hloss_lt, ?_⟩
  have hstep := expectedUniformizationSteps_masked_le m d hδ hδT ht0 htlast hmono hR hratio hβmin
    hβ_bdd hint_β hp₀ hC hcs
    (fun u hu x y hxy hQ ↦ ⟨hsTil_nn u ⟨hu.1.le, hu.2⟩ x y hxy, hsTil_upper u hu x y hxy hQ⟩)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos : 0 < T := hδ.trans_le hδT
  have hβmin_le_max : β_min ≤ β_max :=
    (hβ_bdd 0 ⟨le_rfl, hT_pos.le⟩).1.trans (hβ_bdd 0 ⟨le_rfl, hT_pos.le⟩).2
  have hβmax_pos : 0 < β_max := hβmin.trans_le hβmin_le_max
  have ha_T_pos : 0 < a_T := zero_lt_one.trans_le ha_T
  set X : ℝ := (d : ℝ) * C_Psi / ε
  have hX_pos : 0 < X := by positivity
  have hκ_ge1 : 1 ≤ β_max / β_min := (one_le_div hβmin).mpr hβmin_le_max
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR
  have hpref_nn : 0 ≤ C * c_s * ((R - 1) / Real.log R) * (d : ℝ) * (β_max / β_min) := by
    have hR1 : 0 ≤ R - 1 := sub_nonneg.mpr hR.le
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    positivity
  have hlog_bound : Real.log T + Real.log δ⁻¹ ≤
      Real.log (c_T * a_T / c_δ) + 2 * Real.log ((β_max / β_min) * X) := by
    have hlog_pos : 0 < Real.log (a_T * X) := Real.log_pos ha_T_prod
    have hlog_T_le : Real.log T ≤ Real.log (c_T / β_min) + Real.log (a_T * X) := by
      have h1 : Real.log T ≤ Real.log ((c_T / β_min) * Real.log (a_T * X)) :=
        Real.log_le_log hT_pos hT_hi
      rw [Real.log_mul (by positivity) hlog_pos.ne'] at h1
      have h2 : Real.log (Real.log (a_T * X)) ≤ Real.log (a_T * X) :=
        (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
      linarith
    have hδ_inv_le : δ⁻¹ ≤ (1 / c_δ) * β_max * X := by
      have h1 := inv_anti₀ (show 0 < c_δ * (ε / ((d : ℝ) * C_Psi * β_max)) by positivity) hδ_lo
      refine h1.trans_eq ?_
      dsimp only [X]; field_simp [hc_δ.ne', hε.ne', hd_pos.ne', hC_Psi.ne', hβmax_pos.ne']
    have hlog_δ_le : Real.log δ⁻¹ ≤ Real.log ((1 / c_δ) * β_max * X) :=
      Real.log_le_log (inv_pos.mpr hδ) hδ_inv_le
    have hsum_log : Real.log (c_T / β_min) + Real.log (a_T * X) +
        Real.log ((1 / c_δ) * β_max * X) =
        Real.log ((c_T * a_T / c_δ) * (β_max / β_min) * X ^ 2) := by
      rw [← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [hβmin.ne', hc_δ.ne']
    have hκ_sq : β_max / β_min ≤ (β_max / β_min) ^ 2 := by nlinarith
    have hlog_κ : Real.log ((c_T * a_T / c_δ) * (β_max / β_min) * X ^ 2) ≤
        Real.log ((c_T * a_T / c_δ) * ((β_max / β_min) * X) ^ 2) := by
      refine Real.log_le_log (by positivity) ?_
      calc (c_T * a_T / c_δ) * (β_max / β_min) * X ^ 2
          ≤ (c_T * a_T / c_δ) * (β_max / β_min) ^ 2 * X ^ 2 := by gcongr
        _ = (c_T * a_T / c_δ) * ((β_max / β_min) * X) ^ 2 := by ring
    have hrhs_eq : Real.log ((c_T * a_T / c_δ) * ((β_max / β_min) * X) ^ 2) =
        Real.log (c_T * a_T / c_δ) + 2 * Real.log ((β_max / β_min) * X) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_left hlog_bound hpref_nn)

/-- Single-constant asymptotic form of `Corollary 3.4` (`main.tex:476-495`), Case 1 (masked rate),
absorbing the additive log constant when `e ≤ (β_max / β_min) * (d * C_Psi / ε)`. -/
theorem cor_stepComplexity_masked_bigO (m : S) (d : ℕ) {β : ℝ → ℝ}
    {δ T ε C_Psi β_min β_max c_δ c_T a_T R C c_s : ℝ}
    {N_B : ℕ} {t : Fin (N_B + 1) → ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) (hC_Psi : 0 < C_Psi) (hd : 0 < d)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (maskedTokGenerator S m) d β T p₀ t x * maskedRateMatrix m d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi)
    (hδ_hi : δ < ε / (6 * C_Psi * (d : ℝ) * β_max))
    (hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (d : ℝ) / ε) < T)
    (hloss_lt : 72 * (d : ℝ) * C_Psi ^ 2 *
      (∫ u in (0 : ℝ)..T, β u *
        (1 - forwardMarginal (maskedTokGenerator S m) d β T p₀ u (allMaskSeq m d))) *
      (seLossIcc (maskedRateMatrix m d β)
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u))
          sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossIcc m d β
          (forwardMarginal (maskedTokGenerator S m) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u))
          sTil δ T) < ε ^ 2)
    (hc_δ : 0 < c_δ) (hc_T : 0 < c_T) (ha_T : 1 ≤ a_T)
    (ha_T_prod : 1 < a_T * ((d : ℝ) * C_Psi / ε))
    (hδ_lo : c_δ * (ε / ((d : ℝ) * C_Psi * β_max)) ≤ δ)
    (hT_hi : T ≤ (c_T / β_min) * Real.log (a_T * ((d : ℝ) * C_Psi / ε)))
    (ht0 : t 0 = δ) (htlast : t (Fin.last N_B) = T) (hmono : StrictMono t)
    (hR : 1 < R) (hratio : ∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R)
    (hC : 1 ≤ C) (hcs : 0 ≤ c_s)
    (hsTil_upper : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < maskedRateMatrix m d β u y x →
      sTil u x y ≤ c_s * discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ u) x y)
    (hbig : Real.exp 1 ≤ (β_max / β_min) * ((d : ℝ) * C_Psi / ε)) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (maskedRateMatrix m d β) sTil δ T (maskedBaseDist m d) δ) < ε ∧
      expectedUniformizationSteps (maskedRateMatrix m d β) sTil C t ≤
        (max (Real.log (c_T * a_T / c_δ)) 0 + 2) *
          (C * c_s * ((R - 1) / Real.log R) * (d : ℝ) * (β_max / β_min) *
            Real.log ((β_max / β_min) * ((d : ℝ) * C_Psi / ε))) := by
  obtain ⟨hipm, hsteps⟩ := cor_stepComplexity_masked m d hδ hδT hε hC_Psi hd hβmin hβ_bdd hint_β
    hp₀ hsTil_meas hsTil_nn hsTil_bdd hPsi hδ_hi hT_lo hloss_lt hc_δ hc_T ha_T
    ha_T_prod hδ_lo hT_hi ht0 htlast hmono hR hratio hC hcs hsTil_upper
  refine ⟨hipm, ?_⟩
  have hL_ge1 : 1 ≤ Real.log ((β_max / β_min) * ((d : ℝ) * C_Psi / ε)) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hbig
    rwa [Real.log_exp] at h1
  have hM_le : Real.log (c_T * a_T / c_δ) +
      2 * Real.log ((β_max / β_min) * ((d : ℝ) * C_Psi / ε)) ≤
      (max (Real.log (c_T * a_T / c_δ)) 0 + 2) *
        Real.log ((β_max / β_min) * ((d : ℝ) * C_Psi / ε)) := by
    have h1 : Real.log (c_T * a_T / c_δ) ≤
        max (Real.log (c_T * a_T / c_δ)) 0 *
          Real.log ((β_max / β_min) * ((d : ℝ) * C_Psi / ε)) :=
      (le_max_left _ _).trans
        (le_mul_of_one_le_right (le_max_right _ _) hL_ge1)
    linarith
  have hβmax_pos : 0 < β_max :=
    hβmin.trans_le ((hβ_bdd 0 ⟨le_rfl, hδ.le.trans hδT⟩).1.trans
      (hβ_bdd 0 ⟨le_rfl, hδ.le.trans hδT⟩).2)
  have hpref_nn : 0 ≤ C * c_s * ((R - 1) / Real.log R) * (d : ℝ) * (β_max / β_min) := by
    have hR1 : 0 ≤ R - 1 := sub_nonneg.mpr hR.le
    have hlogR : 0 < Real.log R := Real.log_pos hR
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    positivity
  exact hsteps.trans ((mul_le_mul_of_nonneg_left hM_le hpref_nn).trans_eq (by ring))

end MaskedStepComplexity

/-! ### 3. Case 2 — Uniform rate (Corollary 3.4) -/

section UniformStepComplexity

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Parameter-based `< ε` early-stopping score-entropy IPM convergence guarantee for uniform
diffusion (sup-norm bounded test class). -/
theorem ipmDist_early_stopped_uniform_se_lt_of_params (d : ℕ) {β : ℝ → ℝ}
    {δ T ε C_Psi β_min β_max : ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) (hC : 0 < C_Psi) (hd : 0 < d)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi)
    (hδ_hi : δ < ε / (6 * C_Psi * (d : ℝ) * β_max))
    (hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (d : ℝ) / ε) < T)
    (hloss_lt : 72 * (d : ℝ) * C_Psi ^ 2 * (∫ u in (0 : ℝ)..T, β u) *
      (seLossIcc (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u))
          sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossUniformIcc S d β
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u))
          sTil δ T) < ε ^ 2) :
    ipmDist Psi p₀
      (approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ) < ε :=
  (ipmDist_early_stopped_uniform_se_le d hδ.le hδT
    (fun t ht ↦ hβmin.le.trans (hβ_bdd t ht).1) hint_β hp₀
    hsTil_meas hsTil_nn hint_rev_Icc hsTil_bdd hC.le hPsi).trans_lt
    (two_mul_C_Psi_three_terms_lt hδ hδT hε hC hd hβmin hβ_bdd hint_β hδ_hi hT_lo hloss_lt)

/-- Parameter-based `< ε` early-stopping score-entropy IPM convergence guarantee for uniform
diffusion (oscillation-bounded test class). -/
theorem ipmDist_early_stopped_uniform_se_of_osc_lt_of_params (d : ℕ) {β : ℝ → ℝ}
    {δ T ε C_Psi β_min β_max : ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) (hC : 0 < C_Psi) (hd : 0 < d)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T))
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)}
    (hPsi : ∀ ψ ∈ Psi, ∃ a b : ℝ, a ≤ b ∧ (∀ x, a ≤ ψ x ∧ ψ x ≤ b) ∧ b - a ≤ 2 * C_Psi)
    (hδ_hi : δ < ε / (6 * C_Psi * (d : ℝ) * β_max))
    (hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (d : ℝ) / ε) < T)
    (hloss_lt : 72 * (d : ℝ) * C_Psi ^ 2 * (∫ u in (0 : ℝ)..T, β u) *
      (seLossIcc (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u))
          sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossUniformIcc S d β
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u))
          sTil δ T) < ε ^ 2) :
    ipmDist Psi p₀
      (approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ) < ε :=
  (ipmDist_early_stopped_uniform_se_of_osc_le d hδ.le hδT
    (fun t ht ↦ hβmin.le.trans (hβ_bdd t ht).1) hint_β hp₀
    hsTil_meas hsTil_nn hint_rev_Icc hsTil_bdd hC.le hPsi).trans_lt
    (two_mul_C_Psi_three_terms_lt hδ hδT hε hC hd hβmin hβ_bdd hint_β hδ_hi hT_lo hloss_lt)

private lemma integrableOn_approxRevGen_uniform_of_upper (d : ℕ) {β : ℝ → ℝ}
    {δ T β_min β_max c_s c_score : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hcs : 0 ≤ c_s) (hcscore : 0 ≤ c_score)
    (hsTil_upper : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < uniformRateMatrix S d β u y x →
      sTil u x y ≤ c_s * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u) x y)
    (hscore : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y → 0 < uniformRateMatrix S d β u y x →
      discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u) x y ≤
        c_score * max 1 u⁻¹) :
    ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T) := by
  have hT : 0 ≤ T := hδ.le.trans hδT
  have hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u := fun u hu ↦ hβmin.le.trans (hβ_bdd u hu).1
  have hβmax_nn : 0 ≤ β_max := hβmin.le.trans
    ((hβ_bdd 0 ⟨le_rfl, hT⟩).1.trans (hβ_bdd 0 ⟨le_rfl, hT⟩).2)
  have hint_β_Icc : IntegrableOn β (Icc δ T) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint_β).mono_set
      (Icc_subset_Icc_left hδ.le)
  have hprod := isMarkovGenerator_productTokGenerator
    (isMarkovGenerator_uniformTokGenerator (S := S)) d
  intro x y hxy
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  have hmeas : AEStronglyMeasurable
      (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (volume.restrict (Ioc δ T)) :=
    (((hsTil_meas x y).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).mul
      ((hint_β_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.mul_const
        (productTokGenerator (uniformTokGenerator S) d y x))).congr
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply]
        rw [approxRevGen_of_ne _ _ t hxy, uniformRateMatrix_apply])
  let P_yx : ℝ := productTokGenerator (uniformTokGenerator S) d y x
  have hP_nn : 0 ≤ P_yx := hprod.offDiag hxy.symm
  let M : ℝ := c_s * (c_score * max 1 δ⁻¹) * (β_max * P_yx)
  have hM_nn : 0 ≤ M := by positivity
  refine ((integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).norm).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu_Icc : u ∈ Icc δ T := Ioc_subset_Icc_self hu
  have hu0 : 0 ≤ u := hδ.le.trans hu.1.le
  have hu_0T : u ∈ Icc 0 T := ⟨hu0, hu.2⟩
  have hQ_nn : 0 ≤ uniformRateMatrix S d β u y x := by
    rw [uniformRateMatrix_apply]; exact mul_nonneg (hnn u hu_0T) hP_nn
  rw [approxRevGen_of_ne _ _ u hxy, Real.norm_of_nonneg
    (mul_nonneg (hsTil_nn u hu_Icc x y hxy) hQ_nn), Real.norm_of_nonneg hM_nn]
  by_cases hQ : 0 < uniformRateMatrix S d β u y x
  · have hs_le : sTil u x y ≤ c_s * (c_score * max 1 δ⁻¹) := by
      have h1 := hsTil_upper u hu x y hxy hQ
      have h2 := hscore u hu x y hxy hQ
      have hmax : max (1 : ℝ) u⁻¹ ≤ max 1 δ⁻¹ := max_le_max_left 1 (inv_anti₀ hδ hu.1.le)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left hmax hcscore)) hcs)
    have hQ_le : uniformRateMatrix S d β u y x ≤ β_max * P_yx := by
      rw [uniformRateMatrix_apply]; exact mul_le_mul_of_nonneg_right (hβ_bdd u hu_0T).2 hP_nn
    exact mul_le_mul hs_le hQ_le hQ_nn (by positivity)
  · have hQ0 : uniformRateMatrix S d β u y x = 0 := le_antisymm (not_lt.mp hQ) hQ_nn
    rw [hQ0, mul_zero]; exact hM_nn

/-- `Corollary 3.4` (`main.tex:476-495`), Case 2 (uniform rate): joint `< ε` IPM approximation
guarantee and explicit expected uniformization step-complexity bound. -/
theorem cor_stepComplexity_uniform (d : ℕ) {β : ℝ → ℝ}
    {δ T ε C_Psi β_min β_max c_δ c_T a_T R C c_s c_score : ℝ}
    {N_B : ℕ} {t : Fin (N_B + 1) → ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) (hC_Psi : 0 < C_Psi) (hd : 0 < d)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi)
    (hδ_hi : δ < ε / (6 * C_Psi * (d : ℝ) * β_max))
    (hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (d : ℝ) / ε) < T)
    (hloss_lt : 72 * (d : ℝ) * C_Psi ^ 2 * (∫ u in (0 : ℝ)..T, β u) *
      (seLossIcc (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u))
          sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossUniformIcc S d β
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u))
          sTil δ T) < ε ^ 2)
    (hc_δ : 0 < c_δ)
    (hδ_lo : c_δ * (ε / ((d : ℝ) * C_Psi * β_max)) ≤ δ)
    (hT_hi : T ≤ (c_T / β_min) * Real.log (a_T * ((d : ℝ) * C_Psi / ε)))
    (ht0 : t 0 = δ) (htlast : t (Fin.last N_B) = T) (hmono : StrictMono t)
    (hR : 1 < R) (hratio : ∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R)
    (hC : 1 ≤ C) (hcs : 0 ≤ c_s) (hcscore : 0 ≤ c_score)
    (hsTil_upper : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < uniformRateMatrix S d β u y x →
      sTil u x y ≤ c_s * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u) x y)
    (hscore : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y → 0 < uniformRateMatrix S d β u y x →
      discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u) x y ≤
        c_score * max 1 u⁻¹) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ) < ε ∧
      expectedUniformizationSteps (uniformRateMatrix S d β) sTil C t ≤
        C * c_s * c_score * β_max * (d : ℝ) *
          (((R - 1) / Real.log R) * Real.log (1 / c_δ) +
            ((R - 1) / Real.log R) * Real.log β_max +
            ((1 + (R - 1) / Real.log R) * c_T / β_min) *
              Real.log (a_T * ((d : ℝ) * C_Psi / ε)) +
            ((R - 1) / Real.log R) * Real.log ((d : ℝ) * C_Psi / ε)) := by
  have hint_rev_Icc : ∀ x y, x ≠ y →
      IntegrableOn (fun t ↦ approxRevGen (uniformRateMatrix S d β) sTil t x y) (Icc δ T) :=
    integrableOn_approxRevGen_uniform_of_upper d hδ hδT hβmin hβ_bdd hint_β hsTil_meas
      hsTil_nn hcs hcscore hsTil_upper hscore
  refine ⟨ipmDist_early_stopped_uniform_se_lt_of_params d hδ hδT hε hC_Psi hd hβmin hβ_bdd hint_β
    hp₀ hsTil_meas hsTil_nn hint_rev_Icc hsTil_bdd hPsi hδ_hi hT_lo hloss_lt, ?_⟩
  have hstep := expectedUniformizationSteps_uniform_le d hδ hδT ht0 htlast hmono hR hratio
    (fun u hu ↦ ⟨hβmin.le.trans (hβ_bdd u hu).1, (hβ_bdd u hu).2⟩) hC hcs hcscore
    (fun u hu x y hxy hQ ↦ ⟨hsTil_nn u ⟨hu.1.le, hu.2⟩ x y hxy, hsTil_upper u hu x y hxy hQ⟩)
    hscore
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos : 0 < T := hδ.trans_le hδT
  have hβmax_pos : 0 < β_max :=
    hβmin.trans_le ((hβ_bdd 0 ⟨le_rfl, hT_pos.le⟩).1.trans (hβ_bdd 0 ⟨le_rfl, hT_pos.le⟩).2)
  set K : ℝ := (R - 1) / Real.log R
  set X : ℝ := (d : ℝ) * C_Psi / ε
  have hK_pos : 0 < K := div_pos (sub_pos.mpr hR) (Real.log_pos hR)
  have hX_pos : 0 < X := by positivity
  have hpref_nn : 0 ≤ C * c_s * c_score * β_max * (d : ℝ) := by
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    positivity
  have hlogT_le : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
  have hlogδ_le : Real.log δ⁻¹ ≤ Real.log (1 / c_δ) + Real.log β_max + Real.log X := by
    have hδ_inv_le : δ⁻¹ ≤ (1 / c_δ) * β_max * X := by
      have h1 := inv_anti₀ (show 0 < c_δ * (ε / ((d : ℝ) * C_Psi * β_max)) by positivity) hδ_lo
      refine h1.trans_eq ?_
      dsimp only [X]; field_simp [hc_δ.ne', hε.ne', hd_pos.ne', hC_Psi.ne', hβmax_pos.ne']
    have hlog1 := Real.log_le_log (inv_pos.mpr hδ) hδ_inv_le
    rw [Real.log_mul (by positivity) hX_pos.ne',
      Real.log_mul (by positivity) hβmax_pos.ne'] at hlog1
    exact hlog1
  have hbracket : T + K * (Real.log T + Real.log δ⁻¹) ≤
      K * Real.log (1 / c_δ) + K * Real.log β_max +
        ((1 + K) * c_T / β_min) * Real.log (a_T * X) + K * Real.log X := by
    have h1 : T + K * (Real.log T + Real.log δ⁻¹) ≤ (1 + K) * T + K * Real.log δ⁻¹ := by
      nlinarith
    have h2 : (1 + K) * T ≤ ((1 + K) * c_T / β_min) * Real.log (a_T * X) := by
      have hmul := mul_le_mul_of_nonneg_left hT_hi (by linarith : 0 ≤ 1 + K)
      exact hmul.trans_eq (by ring)
    have h3 : K * Real.log δ⁻¹ ≤ K * (Real.log (1 / c_δ) + Real.log β_max + Real.log X) :=
      mul_le_mul_of_nonneg_left hlogδ_le hK_pos.le
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_left hbracket hpref_nn)

/-- Single-constant asymptotic form of `Corollary 3.4` (`main.tex:476-495`), Case 2 (uniform rate),
matching `O(β_max * d * (log β_max + (1 / β_min) * log (d * C_Psi / ε)))`. -/
theorem cor_stepComplexity_uniform_bigO (d : ℕ) {β : ℝ → ℝ}
    {δ T ε C_Psi β_min β_max B_0 c_δ c_T a_T R C c_s c_score : ℝ}
    {N_B : ℕ} {t : Fin (N_B + 1) → ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) (hC_Psi : 0 < C_Psi) (hd : 0 < d)
    (hβmin : 0 < β_min) (hβ_bdd : ∀ u ∈ Icc 0 T, β_min ≤ β u ∧ β u ≤ β_max)
    (hint_β : IntervalIntegrable β volume 0 T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {sTil : ℝ → (Fin d → S) → (Fin d → S) → ℝ}
    (hsTil_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc δ T)))
    (hsTil_nn : ∀ t ∈ Icc δ T, ∀ x y, x ≠ y → 0 ≤ sTil t x y)
    (hsTil_bdd : ∀ t ∈ Icc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < forwardMarginal (uniformTokGenerator S) d β T p₀ t x * uniformRateMatrix S d β t y x →
      sTil t x y ∈ Icc (discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2)
        (3 * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y / 2))
    {Psi : Set ((Fin d → S) → ℝ)} (hPsi : ∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi)
    (hδ_hi : δ < ε / (6 * C_Psi * (d : ℝ) * β_max))
    (hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (d : ℝ) / ε) < T)
    (hloss_lt : 72 * (d : ℝ) * C_Psi ^ 2 * (∫ u in (0 : ℝ)..T, β u) *
      (seLossIcc (uniformRateMatrix S d β)
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u))
          sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossUniformIcc S d β
          (forwardMarginal (uniformTokGenerator S) d β T p₀)
          (fun u ↦ discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u))
          sTil δ T) < ε ^ 2)
    (hc_δ : 0 < c_δ) (hc_T : 0 ≤ c_T) (ha_T : 1 ≤ a_T)
    (hδ_lo : c_δ * (ε / ((d : ℝ) * C_Psi * β_max)) ≤ δ)
    (hT_hi : T ≤ (c_T / β_min) * Real.log (a_T * ((d : ℝ) * C_Psi / ε)))
    (ht0 : t 0 = δ) (htlast : t (Fin.last N_B) = T) (hmono : StrictMono t)
    (hR : 1 < R) (hratio : ∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R)
    (hC : 1 ≤ C) (hcs : 0 ≤ c_s) (hcscore : 0 ≤ c_score)
    (hsTil_upper : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y →
      0 < uniformRateMatrix S d β u y x →
      sTil u x y ≤ c_s * discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u) x y)
    (hscore : ∀ u ∈ Ioc δ T, ∀ x y : Fin d → S, x ≠ y → 0 < uniformRateMatrix S d β u y x →
      discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ u) x y ≤
        c_score * max 1 u⁻¹)
    (hβmax : 1 ≤ β_max) (hβmin_le : β_min ≤ B_0)
    (hbig : Real.exp 1 ≤ (d : ℝ) * C_Psi / ε) :
    ipmDist Psi p₀
        (approxReverseMarginalIcc (uniformRateMatrix S d β) sTil δ T (uniformBaseDist S d) δ) < ε ∧
      expectedUniformizationSteps (uniformRateMatrix S d β) sTil C t ≤
        C * c_s * c_score *
          (max ((R - 1) / Real.log R)
            ((1 + (R - 1) / Real.log R) * c_T * (1 + Real.log a_T) +
              ((R - 1) / Real.log R) * B_0 * (1 + max (Real.log (1 / c_δ)) 0))) *
          β_max * (d : ℝ) *
          (Real.log β_max + (1 / β_min) * Real.log ((d : ℝ) * C_Psi / ε)) := by
  obtain ⟨hipm, hsteps⟩ := cor_stepComplexity_uniform d hδ hδT hε hC_Psi hd hβmin hβ_bdd hint_β
    hp₀ hsTil_meas hsTil_nn hsTil_bdd hPsi hδ_hi hT_lo hloss_lt hc_δ hδ_lo hT_hi
    ht0 htlast hmono hR hratio hC hcs hcscore hsTil_upper hscore
  refine ⟨hipm, ?_⟩
  set K : ℝ := (R - 1) / Real.log R
  set X : ℝ := (d : ℝ) * C_Psi / ε
  set M_u : ℝ := max K ((1 + K) * c_T * (1 + Real.log a_T) +
    K * B_0 * (1 + max (Real.log (1 / c_δ)) 0))
  have hK_pos : 0 < K := div_pos (sub_pos.mpr hR) (Real.log_pos hR)
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hbig
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hbig
    rwa [Real.log_exp] at h1
  have hlogβ_nn : 0 ≤ Real.log β_max := Real.log_nonneg hβmax
  have hloga_nn : 0 ≤ Real.log a_T := Real.log_nonneg ha_T
  have ha_T_pos : 0 < a_T := zero_lt_one.trans_le ha_T
  have hterm_β : K * Real.log β_max ≤ M_u * Real.log β_max :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlogβ_nn
  have hterm_T : ((1 + K) * c_T / β_min) * Real.log (a_T * X) ≤
      ((1 + K) * c_T * (1 + Real.log a_T)) * ((1 / β_min) * Real.log X) := by
    rw [Real.log_mul ha_T_pos.ne' hX_pos.ne']
    have h1 : Real.log a_T + Real.log X ≤ (1 + Real.log a_T) * Real.log X := by nlinarith
    have h2 : 0 ≤ (1 + K) * c_T / β_min := by positivity
    exact (mul_le_mul_of_nonneg_left h1 h2).trans_eq (by ring)
  have hterm_δ : K * Real.log (1 / c_δ) + K * Real.log X ≤
      (K * B_0 * (1 + max (Real.log (1 / c_δ)) 0)) * ((1 / β_min) * Real.log X) := by
    have h1 : Real.log (1 / c_δ) ≤ max (Real.log (1 / c_δ)) 0 * Real.log X :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hlogX_ge1)
    have h2 : K * Real.log (1 / c_δ) + K * Real.log X ≤
        K * (1 + max (Real.log (1 / c_δ)) 0) * Real.log X := by nlinarith
    have h3 : 1 ≤ B_0 * (1 / β_min) := by
      rw [one_div, ← div_eq_mul_inv]; exact (one_le_div hβmin).mpr hβmin_le
    have h4 : 0 ≤ K * (1 + max (Real.log (1 / c_δ)) 0) * Real.log X := by
      have hmax0 : 0 ≤ max (Real.log (1 / c_δ)) 0 := le_max_right _ _
      positivity
    exact h2.trans ((le_mul_of_one_le_right h4 h3).trans_eq (by ring))
  have hterm_X : ((1 + K) * c_T / β_min) * Real.log (a_T * X) +
      (K * Real.log (1 / c_δ) + K * Real.log X) ≤
      M_u * ((1 / β_min) * Real.log X) := by
    have hsum := add_le_add hterm_T hterm_δ
    rw [← add_mul] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hbracket : K * Real.log (1 / c_δ) + K * Real.log β_max +
      ((1 + K) * c_T / β_min) * Real.log (a_T * X) + K * Real.log X ≤
      M_u * (Real.log β_max + (1 / β_min) * Real.log X) := by linarith
  have hpref_nn : 0 ≤ C * c_s * c_score * β_max * (d : ℝ) := by
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    have hβ0 : 0 ≤ β_max := zero_le_one.trans hβmax
    positivity
  exact hsteps.trans ((mul_le_mul_of_nonneg_left hbracket hpref_nn).trans_eq (by ring))

end UniformStepComplexity

/-! ### 4. Concrete multi-token joint intended-domain non-vacuity witnesses -/

section NonVacuity

private lemma sum_swap_erase {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (g : Ω → Ω → ℝ) :
    ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, g x y =
      ∑ y : Ω, ∑ x ∈ Finset.univ.erase y, g x y := by
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_sub_distrib]

private lemma integral_scaled_flux_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : ℝ → Matrix Ω Ω ℝ} {p : ℝ → Ω → ℝ} {δ T c M : ℝ}
    (hδT : δ ≤ T) (hc : 0 ≤ c)
    (hp_pos : ∀ t ∈ Icc δ T, ∀ x, 0 < p t x)
    (hp_sum : ∀ t ∈ Icc δ T, ∑ x, p t x = 1)
    (hp_cont : ∀ x, ContinuousOn (fun t ↦ p t x) (Icc δ T))
    (hQ_cont : ∀ x y, ContinuousOn (fun t ↦ Q t x y) (Icc δ T))
    (hQ_row : ∀ t ∈ Icc δ T, ∀ y, ∑ x ∈ Finset.univ.erase y, Q t y x ≤ M) :
    ∫ t in δ..T, ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (c * discreteScore (p t) x y) ≤ c * M * (T - δ) := by
  have hint : IntervalIntegrable (fun t ↦ ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * (c * discreteScore (p t) x y)) volume δ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hδT]
    refine integrable_finsetSum _ fun x _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine integrable_finsetSum _ fun y _ ↦ ?_
    have hs_cont : ContinuousOn (fun t ↦ discreteScore (p t) x y) (Icc δ T) := by
      simp_rw [discreteScore_apply]
      exact (hp_cont y).div (hp_cont x) fun t ht ↦ (hp_pos t ht x).ne'
    exact ((hp_cont x).mul ((hQ_cont y x).mul (continuousOn_const.mul hs_cont))).integrableOn_Icc
  have hpt : ∀ t ∈ Icc δ T, ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * (c * discreteScore (p t) x y) ≤ c * M := fun t ht ↦ by
    have hrew : ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (c * discreteScore (p t) x y) =
        c * ∑ y : Ω, p t y * ∑ x ∈ Finset.univ.erase y, Q t y x := by
      have h1 : ∀ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
          Q t y x * (c * discreteScore (p t) x y) =
          ∑ y ∈ Finset.univ.erase x, c * (p t y * Q t y x) := fun x ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [discreteScore_apply]
        have hpx : p t x ≠ 0 := (hp_pos t ht x).ne'
        field_simp [hpx]
      simp_rw [h1]
      rw [sum_swap_erase (fun x y ↦ c * (p t y * Q t y x))]
      simp_rw [← Finset.mul_sum]
    rw [hrew]
    have hsum_le : ∑ y : Ω, p t y * ∑ x ∈ Finset.univ.erase y, Q t y x ≤ M := by
      calc ∑ y : Ω, p t y * ∑ x ∈ Finset.univ.erase y, Q t y x
          ≤ ∑ y : Ω, p t y * M := Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hQ_row t ht y) (hp_pos t ht y).le
        _ = (∑ y : Ω, p t y) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [hp_sum t ht, one_mul]
    exact mul_le_mul_of_nonneg_left hsum_le hc
  have hmono := intervalIntegral.integral_mono_on hδT hint intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

private lemma seLossIcc_scaled_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : ℝ → Matrix Ω Ω ℝ} {p : ℝ → Ω → ℝ} {δ T η M : ℝ}
    (hδT : δ ≤ T) (hη : 0 < η) (hM : 0 ≤ M)
    (hp_pos : ∀ t ∈ Icc δ T, ∀ x, 0 < p t x)
    (hp_sum : ∀ t ∈ Icc δ T, ∑ x, p t x = 1)
    (hp_cont : ∀ x, ContinuousOn (fun t ↦ p t x) (Icc δ T))
    (hQ_cont : ∀ x y, ContinuousOn (fun t ↦ Q t x y) (Icc δ T))
    (hQ_row : ∀ t ∈ Icc δ T, ∀ y, ∑ x ∈ Finset.univ.erase y, Q t y x ≤ M) :
    seLossIcc Q p (fun t ↦ discreteScore (p t))
        (fun t x y ↦ (1 + η) * discreteScore (p t) x y) δ T ≤ η * M * (T - δ) := by
  rw [seLossIcc_def]
  have hcongr : (∫ t in δ..T, ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * bregmanDiv (discreteScore (p t) x y) ((1 + η) * discreteScore (p t) x y)) =
      ∫ t in δ..T, ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * ((Real.log (1 + η)⁻¹ + η) * discreteScore (p t) x y) := by
    refine intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun x _ ↦
      congrArg (p t x * ·) (Finset.sum_congr rfl fun y _ ↦ congrArg (Q t y x * ·) ?_)
    have ht' : t ∈ Icc δ T := uIcc_of_le hδT ▸ ht
    have hs_pos : 0 < discreteScore (p t) x y := by
      rw [discreteScore_apply]; exact div_pos (hp_pos t ht' y) (hp_pos t ht' x)
    rw [bregmanDiv_def,
      show discreteScore (p t) x y / ((1 + η) * discreteScore (p t) x y) = (1 + η)⁻¹ by
        field_simp [hs_pos.ne', (show (1 : ℝ) + η ≠ 0 by linarith)]]
    ring
  rw [hcongr]
  have hc_nn : 0 ≤ Real.log (1 + η)⁻¹ + η := by
    rw [Real.log_inv]
    have hlog : Real.log (1 + η) ≤ η := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + η by linarith)
      linarith
    linarith
  have hc_le : Real.log (1 + η)⁻¹ + η ≤ η := by
    rw [Real.log_inv]
    have hlog_nn : 0 ≤ Real.log (1 + η) := Real.log_nonneg (by linarith)
    linarith
  refine (integral_scaled_flux_le hδT hc_nn hp_pos hp_sum hp_cont hQ_cont hQ_row).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hM) (sub_nonneg.mpr hδT)

private lemma cubicRemainderLossGeneralIcc_scaled_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : ℝ → Matrix Ω Ω ℝ} {p : ℝ → Ω → ℝ} {δ T η M : ℝ}
    (hδT : δ ≤ T) (hη : 0 < η)
    (hp_pos : ∀ t ∈ Icc δ T, ∀ x, 0 < p t x)
    (hp_sum : ∀ t ∈ Icc δ T, ∑ x, p t x = 1)
    (hp_cont : ∀ x, ContinuousOn (fun t ↦ p t x) (Icc δ T))
    (hQ_cont : ∀ x y, ContinuousOn (fun t ↦ Q t x y) (Icc δ T))
    (hQ_row : ∀ t ∈ Icc δ T, ∀ y, ∑ x ∈ Finset.univ.erase y, Q t y x ≤ M) :
    cubicRemainderLossGeneralIcc Q p (fun t ↦ discreteScore (p t))
        (fun t x y ↦ (1 + η) * discreteScore (p t) x y) δ T ≤ η ^ 3 * M * (T - δ) := by
  rw [cubicRemainderLossGeneralIcc_def]
  have hcongr : (∫ t in δ..T, ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
      Q t y x * (|discreteScore (p t) x y - (1 + η) * discreteScore (p t) x y| ^ 3 /
        (discreteScore (p t) x y) ^ 2)) =
      ∫ t in δ..T, ∑ x : Ω, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (η ^ 3 * discreteScore (p t) x y) := by
    refine intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun x _ ↦
      congrArg (p t x * ·) (Finset.sum_congr rfl fun y _ ↦ congrArg (Q t y x * ·) ?_)
    have ht' : t ∈ Icc δ T := uIcc_of_le hδT ▸ ht
    have hs_pos : 0 < discreteScore (p t) x y := by
      rw [discreteScore_apply]; exact div_pos (hp_pos t ht' y) (hp_pos t ht' x)
    have habs : |discreteScore (p t) x y - (1 + η) * discreteScore (p t) x y| =
        η * discreteScore (p t) x y := by
      rw [show discreteScore (p t) x y - (1 + η) * discreteScore (p t) x y =
        -(η * discreteScore (p t) x y) by ring, abs_neg, abs_of_pos (mul_pos hη hs_pos)]
    rw [habs]; field_simp [hs_pos.ne']
  rw [hcongr]
  exact integral_scaled_flux_le hδT (by positivity) hp_pos hp_sum hp_cont hQ_cont hQ_row

private lemma forwardMarginal_masked_const_one_pos {S : Type*} [Fintype S] [DecidableEq S]
    (m : S) (d : ℕ) {T : ℝ} (hT : 0 ≤ T) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (hp₀_pos : ∀ x, 0 < p₀ x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Fin d → S) :
    0 < forwardMarginal (maskedTokGenerator S m) d (fun _ ↦ 1) T p₀ t x := by
  rw [forwardMarginal_eq_sum_prod (isMarkovGenerator_maskedTokGenerator m)
    (maskedTokGenerator_mul_self m) d hT (fun _ _ ↦ zero_le_one) intervalIntegrable_const ht.1 ht.2]
  let c : ℝ := 1 - Real.exp (-∫ u in (0 : ℝ)..t, (1 : ℝ))
  have hint_t : ∫ u in (0 : ℝ)..t, (1 : ℝ) = t := by simp
  have hc0 : 0 ≤ c := by
    dsimp only [c]; rw [hint_t]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  have hc1 : 0 < 1 - c := by
    dsimp only [c]; rw [hint_t, sub_sub_cancel]; exact Real.exp_pos _
  have hentry_nn (u v : S) : 0 ≤ (1 + c • maskedTokGenerator S m) u v := by
    rw [one_add_smul_maskedTokGenerator_apply]; split_ifs <;> linarith
  have hdiag_pos (i : Fin d) : 0 < (1 + c • maskedTokGenerator S m) (x i) (x i) := by
    rw [one_add_smul_maskedTokGenerator_apply]; simp only [↓reduceIte]; split_ifs <;> linarith
  exact lt_of_lt_of_le (mul_pos (hp₀_pos x) (Finset.prod_pos fun i _ ↦ hdiag_pos i))
    (Finset.single_le_sum (f := fun x₀ ↦ p₀ x₀ *
        ∏ i : Fin d, (1 + c • maskedTokGenerator S m) (x₀ i) (x i))
      (fun x₀ _ ↦ mul_nonneg (hp₀.nonneg x₀) (Finset.prod_nonneg fun _ _ ↦ hentry_nn _ _))
      (Finset.mem_univ x))

/-- Joint intended-domain non-vacuity of Corollary 3.4 (Case 1, masked rate) on
`Fin 2 → Fin 3` with `δ = 1 / 20`, `T = 12`, `β ≡ 1`, `C = 1`, `R = 2`, `C_Psi = 1`, `ε = 1`,
geometric time grid, and non-exact score estimator `sTil = (1 + 1 / 100000) • s`. -/
theorem joint_nonvacuity_cor_stepComplexity_masked :
    let δ : ℝ := 1 / 20
    let T : ℝ := 12
    let ε : ℝ := 1
    let C_Psi : ℝ := 1
    let β_min : ℝ := 1
    let β_max : ℝ := 1
    let c_δ : ℝ := 1 / 10
    let c_T : ℝ := 24
    let a_T : ℝ := 1
    let R : ℝ := 2
    let C : ℝ := 1
    let c_s : ℝ := 1 + 1 / 100000
    let p₀ : (Fin 2 → Fin 3) → ℝ := uniformBaseDist (Fin 3) 2
    let β : ℝ → ℝ := fun _ ↦ 1
    let Q := maskedRateMatrix (0 : Fin 3) 2 β
    let p := forwardMarginal (maskedTokGenerator (Fin 3) 0) 2 β T p₀
    let s := fun t ↦ discreteScore (p t)
    let sTil := fun t x y ↦ c_s * s t x y
    ∃ (N_B : ℕ) (t : Fin (N_B + 1) → ℝ),
      0 < δ ∧ δ < T ∧ t 0 = δ ∧ t (Fin.last N_B) = T ∧ StrictMono t ∧
        (∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R) ∧
        ProbabilityTheory.IsProbDist p₀ ∧
        sTil δ (fun _ ↦ 0) (fun _ ↦ 1) ≠ s δ (fun _ ↦ 0) (fun _ ↦ 1) ∧
        ∀ (Psi : Set ((Fin 2 → Fin 3) → ℝ)), (∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) →
          ipmDist Psi p₀ (approxReverseMarginalIcc Q sTil δ T (maskedBaseDist 0 2) δ) < ε ∧
            expectedUniformizationSteps Q sTil C t ≤
              C * c_s * ((R - 1) / Real.log R) * (2 : ℝ) * (β_max / β_min) *
                (Real.log (c_T * a_T / c_δ) +
                  2 * Real.log ((β_max / β_min) * ((2 : ℝ) * C_Psi / ε))) := by
  intro δ T ε C_Psi β_min β_max c_δ c_T a_T R C c_s p₀ β Q p s sTil
  have hδ : 0 < δ := by norm_num [δ]
  have hδT_lt : δ < T := by norm_num [δ, T]
  have hδT : δ ≤ T := hδT_lt.le
  have hT : 0 ≤ T := by norm_num [T]
  have hR : 1 < R := by norm_num [R]
  obtain ⟨N_B, t, ht0, htlast, hmono, hratio⟩ := exists_geometric_timeGrid hδ hδT_lt hR
  have hint_β : IntervalIntegrable β volume 0 T := intervalIntegrable_const
  have hp₀ : ProbabilityTheory.IsProbDist p₀ := isProbDist_uniformBaseDist (Fin 3) 2
  have hp_prob (u : ℝ) (hu : u ∈ Icc 0 T) : ProbabilityTheory.IsProbDist (p u) :=
    isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator 0) 2 hT hint_β hp₀ hu.1
  have hp_pos (u : ℝ) (hu : u ∈ Icc δ T) (x : Fin 2 → Fin 3) : 0 < p u x :=
    forwardMarginal_masked_const_one_pos 0 2 hT hp₀ (fun _ ↦ by simp [p₀]) ⟨hδ.le.trans hu.1,
      hu.2⟩ x
  have hp_cont (z : Fin 2 → Fin 3) : ContinuousOn (fun u ↦ p u z) (Icc δ T) :=
    (continuousOn_forwardMarginal (isMarkovGenerator_maskedTokGenerator 0) 2 hT hint_β p₀ z).mono
      (Icc_subset_Icc_left hδ.le)
  have hQ_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun u ↦ Q u x y) (Icc δ T) := by
    dsimp only [Q]; simp_rw [maskedRateMatrix_apply, β, one_mul]; exact continuousOn_const
  have hsTil_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun u ↦ sTil u x y) (Icc δ T) := by
    simp_rw [sTil, s, discreteScore_apply]
    exact continuousOn_const.mul ((hp_cont y).div (hp_cont x) fun u hu ↦ (hp_pos u hu x).ne')
  have hsTil_meas (x y : Fin 2 → Fin 3) :
      AEStronglyMeasurable (fun u ↦ sTil u x y) (volume.restrict (Icc δ T)) :=
    (hsTil_cont x y).aestronglyMeasurable measurableSet_Icc
  have hs_pos (u : ℝ) (hu : u ∈ Icc δ T) (x y : Fin 2 → Fin 3) : 0 < s u x y := by
    dsimp only [s]; rw [discreteScore_apply]; exact div_pos (hp_pos u hu y) (hp_pos u hu x)
  have hsTil_nn : ∀ u ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 ≤ sTil u x y :=
    fun u hu x y _ ↦ mul_nonneg (by norm_num [c_s]) (hs_pos u hu x y).le
  have hsTil_bdd : ∀ u ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p u x * Q u y x →
      sTil u x y ∈ Icc (s u x y / 2) (3 * s u x y / 2) := fun u hu x y _ _ ↦ by
    have hsp := (hs_pos u hu x y).le; dsimp only [sTil, c_s]; exact ⟨by linarith, by linarith⟩
  have hQ_row : ∀ u ∈ Icc δ T, ∀ y : Fin 2 → Fin 3, ∑ x ∈ Finset.univ.erase y, Q u y x ≤ 2 := by
    intro u _ y
    have hgen := isMarkovGenerator_productTokGenerator
      (isMarkovGenerator_maskedTokGenerator (0 : Fin 3)) 2
    have hdiag : ∑ x ∈ Finset.univ.erase y, Q u y x = -Q u y y := by
      simpa only [exitRate_def, Q, maskedRateMatrix_def, scaledProdGen_def] using
        exitRate_eq_neg_diag (hgen.smul zero_le_one) y
    rw [hdiag]; dsimp only [Q]; rw [maskedRateMatrix_apply]
    simp only [β, one_mul, productTokGenerator_def, ProbabilityTheory.productGenerator_apply_diag,
      ← Finset.sum_neg_distrib]
    calc ∑ i : Fin 2, -maskedTokGenerator (Fin 3) 0 (y i) (y i)
        ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [maskedTokGenerator_apply]; split_ifs <;> norm_num
      _ = 2 := by norm_num
  have hse_le : seLossIcc Q p s sTil δ T ≤ (1 / 100000 : ℝ) * 2 * (T - δ) :=
    seLossIcc_scaled_le hδT (by norm_num) zero_le_two hp_pos
      (fun u hu ↦ (hp_prob u ⟨hδ.le.trans hu.1, hu.2⟩).sum_eq_one) hp_cont hQ_cont hQ_row
  have hL3_le : cubicRemainderLossIcc (0 : Fin 3) 2 β p s sTil δ T ≤
      (1 / 100000 : ℝ) ^ 3 * 2 * (T - δ) := by
    rw [← cubicRemainderLossGeneralIcc_masked_eq (0 : Fin 3) 2 β sTil hδT
      (fun u hu ↦ hp_prob u ⟨hδ.le.trans hu.1, hu.2⟩)]
    exact cubicRemainderLossGeneralIcc_scaled_le hδT (by norm_num) hp_pos
      (fun u hu ↦ (hp_prob u ⟨hδ.le.trans hu.1, hu.2⟩).sum_eq_one) hp_cont hQ_cont hQ_row
  have hflux_le : ∫ u in (0 : ℝ)..T, β u * (1 - p u (allMaskSeq 0 2)) ≤ T := by
    have hcont : ContinuousOn (fun u ↦ β u * (1 - p u (allMaskSeq 0 2))) (Icc 0 T) :=
      continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_forwardMarginal (isMarkovGenerator_maskedTokGenerator 0) 2 hT hint_β p₀ _))
    have hmi : (∫ u in (0 : ℝ)..T, β u * (1 - p u (allMaskSeq 0 2))) ≤
        ∫ _u in (0 : ℝ)..T, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hT
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hcont.integrableOn_Icc)
        intervalIntegrable_const fun u hu ↦ by
          simp only [β, one_mul]
          linarith [(hp_prob u hu).nonneg (allMaskSeq 0 2)]
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hmi
  have hflux_nn : 0 ≤ ∫ u in (0 : ℝ)..T, β u * (1 - p u (allMaskSeq 0 2)) :=
    intervalIntegral.integral_nonneg hT fun u hu ↦ by
      simp only [β, one_mul]
      linarith [(hp_prob u hu).le_one (allMaskSeq 0 2)]
  have hloss_lt : 72 * (2 : ℝ) * C_Psi ^ 2 *
      (∫ u in (0 : ℝ)..T, β u * (1 - p u (allMaskSeq 0 2))) *
      (seLossIcc Q p s sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossIcc 0 2 β p s sTil δ T) < ε ^ 2 := by
    have hsum_le : seLossIcc Q p s sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossIcc 0 2 β p s sTil δ T ≤ 1 / 2000 := by
      dsimp only [T, δ] at hse_le hL3_le; linarith
    have hprod : (∫ u in (0 : ℝ)..T, β u * (1 - p u (allMaskSeq 0 2))) *
        (seLossIcc Q p s sTil δ T + (2 / 3 : ℝ) * cubicRemainderLossIcc 0 2 β p s sTil δ T) ≤
        T * (1 / 2000) := by
      by_cases hnn' : 0 ≤ seLossIcc Q p s sTil δ T +
          (2 / 3 : ℝ) * cubicRemainderLossIcc 0 2 β p s sTil δ T
      · exact mul_le_mul hflux_le hsum_le hnn' hT
      · exact (mul_nonpos_of_nonneg_of_nonpos hflux_nn (le_of_not_ge hnn')).trans (by norm_num [T])
    have h1 : 72 * (2 : ℝ) * C_Psi ^ 2 *
        ((∫ u in (0 : ℝ)..T, β u * (1 - p u (allMaskSeq 0 2))) *
          (seLossIcc Q p s sTil δ T + (2 / 3 : ℝ) * cubicRemainderLossIcc 0 2 β p s sTil δ T)) ≤
        72 * (2 : ℝ) * C_Psi ^ 2 * (T * (1 / 2000)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    dsimp only [C_Psi, T, ε] at h1 ⊢; linarith
  have hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (2 : ℝ) / ε) < T := by
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)
    dsimp only [β_min, C_Psi, ε, T]; norm_num at hlog ⊢; linarith
  have hT_hi : T ≤ (c_T / β_min) * Real.log (a_T * ((2 : ℝ) * C_Psi / ε)) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
      rw [Real.log_inv] at h1; linarith
    dsimp only [T, c_T, β_min, a_T, C_Psi, ε]; norm_num; linarith
  have hne_δ : sTil δ (fun _ ↦ 0) (fun _ ↦ 1) ≠ s δ (fun _ ↦ 0) (fun _ ↦ 1) := by
    have hpos := hs_pos δ ⟨le_rfl, hδT⟩ (fun _ ↦ 0) (fun _ ↦ 1)
    dsimp only [sTil, c_s]; linarith
  refine ⟨N_B, t, hδ, hδT_lt, ht0, htlast, hmono, hratio, hp₀, hne_δ, fun Psi hPsi ↦ ?_⟩
  exact cor_stepComplexity_masked (0 : Fin 3) 2 hδ hδT (by norm_num [ε]) (by norm_num [C_Psi])
    (by norm_num) (by norm_num [β_min]) (fun _ _ ↦ by norm_num [β, β_min, β_max]) hint_β hp₀
    hsTil_meas hsTil_nn hsTil_bdd hPsi (by norm_num [δ, ε, C_Psi, β_max]) hT_lo
    hloss_lt (by norm_num [c_δ]) (by norm_num [c_T]) (by norm_num [a_T])
    (by norm_num [a_T, C_Psi, ε]) (by norm_num [c_δ, ε, C_Psi, β_max, δ]) hT_hi ht0 htlast hmono
    hR hratio (by norm_num [C]) (by norm_num [c_s]) (fun _ _ _ _ _ _ ↦ le_rfl)

/-- Joint intended-domain non-vacuity of Corollary 3.4 (Case 2, uniform rate) on
`Fin 2 → Fin 3` with non-stationary initial law `p₀`, `δ = 1 / 20`, `T = 12`, `β ≡ 1`, `C = 1`,
`R = 2`, `C_Psi = 1`, `ε = 1`, `c_score = 2`, geometric time grid, and non-exact score estimator
`sTil = (1 + 1 / 100000) • s`. -/
theorem joint_nonvacuity_cor_stepComplexity_uniform :
    let δ : ℝ := 1 / 20
    let T : ℝ := 12
    let ε : ℝ := 1
    let C_Psi : ℝ := 1
    let β_min : ℝ := 1
    let β_max : ℝ := 1
    let c_δ : ℝ := 1 / 10
    let c_T : ℝ := 24
    let a_T : ℝ := 1
    let R : ℝ := 2
    let C : ℝ := 1
    let c_s : ℝ := 1 + 1 / 100000
    let c_score : ℝ := 2
    let p₀ : (Fin 2 → Fin 3) → ℝ := fun x ↦ if x = (fun _ ↦ 0) then 1 / 5 else 1 / 10
    let β : ℝ → ℝ := fun _ ↦ 1
    let Q := uniformRateMatrix (Fin 3) 2 β
    let p := forwardMarginal (uniformTokGenerator (Fin 3)) 2 β T p₀
    let s := fun t ↦ discreteScore (p t)
    let sTil := fun t x y ↦ c_s * s t x y
    ∃ (N_B : ℕ) (t : Fin (N_B + 1) → ℝ),
      0 < δ ∧ δ < T ∧ t 0 = δ ∧ t (Fin.last N_B) = T ∧ StrictMono t ∧
        (∀ k : Fin N_B, t k.succ / t k.castSucc ≤ R) ∧
        ProbabilityTheory.IsProbDist p₀ ∧ p₀ ≠ uniformBaseDist (Fin 3) 2 ∧
        sTil δ (fun _ ↦ 0) (fun _ ↦ 1) ≠ s δ (fun _ ↦ 0) (fun _ ↦ 1) ∧
        ∀ (Psi : Set ((Fin 2 → Fin 3) → ℝ)), (∀ ψ ∈ Psi, ‖ψ‖ ≤ C_Psi) →
          ipmDist Psi p₀ (approxReverseMarginalIcc Q sTil δ T (uniformBaseDist (Fin 3) 2) δ) < ε ∧
            expectedUniformizationSteps Q sTil C t ≤
              C * c_s * c_score * β_max * (2 : ℝ) *
                (((R - 1) / Real.log R) * Real.log (1 / c_δ) +
                  ((R - 1) / Real.log R) * Real.log β_max +
                  ((1 + (R - 1) / Real.log R) * c_T / β_min) *
                    Real.log (a_T * ((2 : ℝ) * C_Psi / ε)) +
                  ((R - 1) / Real.log R) * Real.log ((2 : ℝ) * C_Psi / ε)) := by
  intro δ T ε C_Psi β_min β_max c_δ c_T a_T R C c_s c_score p₀ β Q p s sTil
  have hδ : 0 < δ := by norm_num [δ]
  have hδT_lt : δ < T := by norm_num [δ, T]
  have hδT : δ ≤ T := hδT_lt.le
  have hT : 0 ≤ T := by norm_num [T]
  have hR : 1 < R := by norm_num [R]
  obtain ⟨N_B, t, ht0, htlast, hmono, hratio⟩ := exists_geometric_timeGrid hδ hδT_lt hR
  have hint_β : IntervalIntegrable β volume 0 T := intervalIntegrable_const
  let z₀ : Fin 2 → Fin 3 := fun _ ↦ 0
  have hp₀_bounds (x : Fin 2 → Fin 3) : (1 / 10 : ℝ) ≤ p₀ x ∧ p₀ x ≤ 1 / 5 := by
    dsimp only [p₀]; split_ifs <;> norm_num
  have hp₀ : ProbabilityTheory.IsProbDist p₀ := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ by linarith [(hp₀_bounds x).1], ?_⟩
    rw [← Finset.sum_erase_add Finset.univ p₀ (Finset.mem_univ z₀)]
    have herase : (∑ x ∈ Finset.univ.erase z₀, p₀ x) =
        ∑ _x ∈ Finset.univ.erase z₀, (1 / 10 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hx) h).elim
    have hcard : (Finset.univ : Finset (Fin 2 → Fin 3)).card = 9 := by decide
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z₀), hcard]
    simp [p₀, z₀]; norm_num
  have hp₀_ne : p₀ ≠ uniformBaseDist (Fin 3) 2 := fun heq ↦ by
    have hval := congrFun heq z₀; simp [p₀, z₀] at hval; norm_num at hval
  have hp_prob (u : ℝ) (hu : u ∈ Icc 0 T) : ProbabilityTheory.IsProbDist (p u) :=
    isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator 2 hT hint_β hp₀ hu.1
  have hp_bounds (u : ℝ) (hu : u ∈ Icc 0 T) (x : Fin 2 → Fin 3) :
      (1 / 10 : ℝ) ≤ p u x ∧ p u x ≤ 1 / 5 := by
    have hmarg := congrFun (forwardMarginal_uniform_eq_prodKernelMarginal 2 hT
      (fun _ _ ↦ zero_le_one) hint_β hu.1 hu.2 p₀) x
    dsimp only [p]; rw [hmarg, prodKernelMarginal_apply]
    have hα_nn : 0 ≤ singleTokenMaskProb β u := by
      rw [singleTokenMaskProb_apply]
      have hint_u : ∫ τ in (0 : ℝ)..u, β τ = u := by simp [β]
      rw [hint_u]; exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1))
    have hα_le1 : singleTokenMaskProb β u ≤ 1 := by
      rw [singleTokenMaskProb_apply]; linarith [Real.exp_pos (-∫ τ in (0 : ℝ)..u, β τ)]
    have hK_nn (a b : Fin 3) : 0 ≤ uniformTokKernel (Fin 3) β u a b := by
      rw [uniformTokKernel_apply]; split_ifs <;> norm_num <;> linarith
    have hK_col (b : Fin 3) : ∑ a : Fin 3, uniformTokKernel (Fin 3) β u a b = 1 := by
      simp_rw [uniformTokKernel_apply]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b]
      simp; ring
    have hsum_prod : ∑ x₀ : Fin 2 →
      Fin 3, ∏ i : Fin 2, uniformTokKernel (Fin 3) β u (x₀ i) (x i) = 1 := by
      rw [← Fintype.prod_sum (fun i a ↦ uniformTokKernel (Fin 3) β u a (x i))]
      simp [hK_col]
    constructor
    · calc (1 / 10 : ℝ) = ∑ x₀ : Fin 2 → Fin 3, (1 / 10 : ℝ) *
              ∏ i : Fin 2, uniformTokKernel (Fin 3) β u (x₀ i) (x i) := by
            rw [← Finset.mul_sum, hsum_prod, mul_one]
        _ ≤ ∑ x₀ : Fin 2 → Fin 3, p₀ x₀ *
              ∏ i : Fin 2, uniformTokKernel (Fin 3) β u (x₀ i) (x i) :=
            Finset.sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_right (hp₀_bounds x₀).1
              (Finset.prod_nonneg fun i _ ↦ hK_nn _ _)
    · calc ∑ x₀ : Fin 2 → Fin 3, p₀ x₀ *
              ∏ i : Fin 2, uniformTokKernel (Fin 3) β u (x₀ i) (x i)
          ≤ ∑ x₀ : Fin 2 → Fin 3, (1 / 5 : ℝ) *
              ∏ i : Fin 2, uniformTokKernel (Fin 3) β u (x₀ i) (x i) :=
            Finset.sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_right (hp₀_bounds x₀).2
              (Finset.prod_nonneg fun i _ ↦ hK_nn _ _)
        _ = 1 / 5 := by rw [← Finset.mul_sum, hsum_prod, mul_one]
  have hp_pos (u : ℝ) (hu : u ∈ Icc δ T) (x : Fin 2 → Fin 3) : 0 < p u x :=
    lt_of_lt_of_le (by norm_num) (hp_bounds u ⟨hδ.le.trans hu.1, hu.2⟩ x).1
  have hp_cont (z : Fin 2 → Fin 3) : ContinuousOn (fun u ↦ p u z) (Icc δ T) :=
    (continuousOn_forwardMarginal isMarkovGenerator_uniformTokGenerator 2 hT hint_β p₀ z).mono
      (Icc_subset_Icc_left hδ.le)
  have hQ_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun u ↦ Q u x y) (Icc δ T) := by
    dsimp only [Q]; simp_rw [uniformRateMatrix_apply, β, one_mul]; exact continuousOn_const
  have hsTil_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun u ↦ sTil u x y) (Icc δ T) := by
    simp_rw [sTil, s, discreteScore_apply]
    exact continuousOn_const.mul ((hp_cont y).div (hp_cont x) fun u hu ↦ (hp_pos u hu x).ne')
  have hsTil_meas (x y : Fin 2 → Fin 3) :
      AEStronglyMeasurable (fun u ↦ sTil u x y) (volume.restrict (Icc δ T)) :=
    (hsTil_cont x y).aestronglyMeasurable measurableSet_Icc
  have hs_pos (u : ℝ) (hu : u ∈ Icc δ T) (x y : Fin 2 → Fin 3) : 0 < s u x y := by
    dsimp only [s]; rw [discreteScore_apply]; exact div_pos (hp_pos u hu y) (hp_pos u hu x)
  have hsTil_nn : ∀ u ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 ≤ sTil u x y :=
    fun u hu x y _ ↦ mul_nonneg (by norm_num [c_s]) (hs_pos u hu x y).le
  have hsTil_bdd : ∀ u ∈ Icc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p u x * Q u y x →
      sTil u x y ∈ Icc (s u x y / 2) (3 * s u x y / 2) := fun u hu x y _ _ ↦ by
    have hsp := (hs_pos u hu x y).le; dsimp only [sTil, c_s]; exact ⟨by linarith, by linarith⟩
  have hQ_row : ∀ u ∈ Icc δ T, ∀ y : Fin 2 → Fin 3, ∑ x ∈ Finset.univ.erase y, Q u y x ≤ 2 := by
    intro u _ y
    have hgen := isMarkovGenerator_productTokGenerator
      (isMarkovGenerator_uniformTokGenerator (S := Fin 3)) 2
    have hdiag : ∑ x ∈ Finset.univ.erase y, Q u y x = -Q u y y := by
      simpa only [exitRate_def, Q, uniformRateMatrix_def, scaledProdGen_def] using
        exitRate_eq_neg_diag (hgen.smul zero_le_one) y
    rw [hdiag]; dsimp only [Q]; rw [uniformRateMatrix_apply]
    simp only [β, one_mul, productTokGenerator_def, ProbabilityTheory.productGenerator_apply_diag,
      ← Finset.sum_neg_distrib]
    calc ∑ i : Fin 2, -uniformTokGenerator (Fin 3) (y i) (y i)
        ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [uniformTokGenerator_apply]; simp
      _ = 2 := by norm_num
  have hse_le : seLossIcc Q p s sTil δ T ≤ (1 / 100000 : ℝ) * 2 * (T - δ) :=
    seLossIcc_scaled_le hδT (by norm_num) zero_le_two hp_pos
      (fun u hu ↦ (hp_prob u ⟨hδ.le.trans hu.1, hu.2⟩).sum_eq_one) hp_cont hQ_cont hQ_row
  have hL3_le : cubicRemainderLossUniformIcc (Fin 3) 2 β p s sTil δ T ≤
      (1 / 100000 : ℝ) ^ 3 * 2 * (T - δ) := by
    rw [← cubicRemainderLossGeneralIcc_uniform_eq 2 β p sTil δ T]
    exact cubicRemainderLossGeneralIcc_scaled_le hδT (by norm_num) hp_pos
      (fun u hu ↦ (hp_prob u ⟨hδ.le.trans hu.1, hu.2⟩).sum_eq_one) hp_cont hQ_cont hQ_row
  have hloss_lt : 72 * (2 : ℝ) * C_Psi ^ 2 * (∫ u in (0 : ℝ)..T, β u) *
      (seLossIcc Q p s sTil δ T +
        (2 / 3 : ℝ) * cubicRemainderLossUniformIcc (Fin 3) 2 β p s sTil δ T) < ε ^ 2 := by
    have hint_T : ∫ u in (0 : ℝ)..T, β u = T := by simp [β]
    rw [hint_T]
    dsimp only [C_Psi, T, δ, ε] at hse_le hL3_le ⊢
    linarith
  have hscore : ∀ u ∈ Ioc δ T, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < Q u y x →
      s u x y ≤ c_score * max 1 u⁻¹ := fun u hu x y _ _ ↦ by
    have hu0 : u ∈ Icc 0 T := ⟨hδ.le.trans hu.1.le, hu.2⟩
    have hs_le2 : s u x y ≤ 2 := by
      dsimp only [s]; rw [discreteScore_apply, div_le_iff₀ (hp_pos u ⟨hu.1.le, hu.2⟩ x)]
      linarith [(hp_bounds u hu0 y).2, (hp_bounds u hu0 x).1]
    have hmax : (1 : ℝ) ≤ max 1 u⁻¹ := le_max_left _ _
    dsimp only [c_score]; linarith
  have hT_lo : (1 / β_min) * Real.log (6 * C_Psi * (2 : ℝ) / ε) < T := by
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)
    dsimp only [β_min, C_Psi, ε, T]; norm_num at hlog ⊢; linarith
  have hT_hi : T ≤ (c_T / β_min) * Real.log (a_T * ((2 : ℝ) * C_Psi / ε)) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
      rw [Real.log_inv] at h1; linarith
    dsimp only [T, c_T, β_min, a_T, C_Psi, ε]; norm_num; linarith
  have hne_δ : sTil δ (fun _ ↦ 0) (fun _ ↦ 1) ≠ s δ (fun _ ↦ 0) (fun _ ↦ 1) := by
    have hpos := hs_pos δ ⟨le_rfl, hδT⟩ (fun _ ↦ 0) (fun _ ↦ 1)
    dsimp only [sTil, c_s]; linarith
  refine ⟨N_B, t, hδ, hδT_lt, ht0, htlast, hmono, hratio, hp₀, hp₀_ne, hne_δ, fun Psi hPsi ↦ ?_⟩
  exact cor_stepComplexity_uniform 2 hδ hδT (by norm_num [ε]) (by norm_num [C_Psi])
    (by norm_num) (by norm_num [β_min]) (fun _ _ ↦ by norm_num [β, β_min, β_max]) hint_β hp₀
    hsTil_meas hsTil_nn hsTil_bdd hPsi (by norm_num [δ, ε, C_Psi, β_max]) hT_lo
    hloss_lt (by norm_num [c_δ]) (by norm_num [c_δ, ε, C_Psi, β_max, δ]) hT_hi ht0 htlast hmono
    hR hratio (by norm_num [C]) (by norm_num [c_s]) (by norm_num [c_score])
    (fun _ _ _ _ _ _ ↦ le_rfl) hscore

end NonVacuity

end Papers.arxiv_2605_17232
