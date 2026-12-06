module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04047.LogChiSqMoments

/-!
# Ultra-High Temperature Non-Gaussian REM Regime

This module establishes exact exponential-moment, mean, and variance identities for the Boltzmann
summands of the non-Gaussian random energy model (REM) and proves concentration of the REM
log-partition function `remLogPartition` around `remBarE` in the ultra-high temperature regime
$\beta = o(1)$, formalized in Lean under standard Lean axioms.

## Main declarations

* **REM partition-summand moments**: `integrable_exp_neg_mul_remBeta_mul_remEnergy`,
  `integral_exp_neg_mul_remBeta_mul_remEnergy`,
  `abs_log_integral_exp_neg_mul_remBeta_mul_remEnergy_sub_le`,
  `integral_exp_neg_remBeta_mul_remEnergy`, `variance_exp_neg_remBeta_mul_remEnergy`,
  `variance_exp_neg_remBeta_mul_remEnergy_le`.
* **Ultra-high temperature concentration**: `prop_ultrahot_nonasymptotic`, `prop_ultrahot`,
  `measureReal_abs_remLogPartition_sub_gt_of_remBeta_le_half`.

## Source correspondence

* Ultra-high temperature REM concentration statement: `3_REM_results.tex`.
* REM partition-summand mean and variance computations and Chebyshev concentration proof:
  `4_REM_ultrahigh_proof.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2607_04047

/-! ### 1. REM Partition-Summand Moments and Ultra-High Temperature Concentration -/

section UltrahighTemperatureREM

private lemma exp_neg_mul_remBeta_mul_remEnergy_eq {m n N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hN : 2 ≤ N) {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (i : Fin m) (ν : ℝ) (ω : Ω) :
    Real.exp (-ν * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω) =
      Real.exp (ν * ((N - 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp (2 * ν * ∑ j : Fin (N - 1), Y i j ω) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel := neg_remBeta_mul_sqrt_log_mul_remEnergy_add hm hn hN Y i ω
  rw [← Real.exp_add]
  congr 1
  have hmu : 2 * ((N - 1 : ℕ) : ℝ) * remMu n = -(((N - 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [remMu_def]; field_simp [hn_ne]
  rw [hmu] at hrel
  linear_combination ν * hrel

/-- Integrability of $\omega \mapsto e^{-\nu \beta \sqrt{\log m}\, E_i(\omega)}$ under
`IsIIDLogChiSq n P Y` for $2 \le m$, $2 \le N$, and $-\frac{n}{2} < \nu$. -/
theorem integrable_exp_neg_mul_remBeta_mul_remEnergy {m n N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i : Fin m) {ν : ℝ} (hν : -(n : ℝ) / 2 < ν) :
    Integrable
      (fun ω ↦ Real.exp (-ν * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω))
      P := by
  have heq : (fun ω ↦ Real.exp
      (-ν * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)) =
      fun ω ↦ Real.exp (ν * ((N - 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp (2 * ν * ∑ j : Fin (N - 1), Y i j ω) :=
    funext (exp_neg_mul_remBeta_mul_remEnergy_eq hm h.one_le_n hN Y i ν)
  rw [heq]
  exact (integrable_exp_mul_sum_isIIDLogChiSq h i hν).const_mul _

/-- Exact general-$\nu$ exponential moment of the standardized REM energy $E_i$ for $2 \le m$,
$2 \le N$, `IsIIDLogChiSq n P Y`, and $-\frac{n}{2} < \nu$. -/
theorem integral_exp_neg_mul_remBeta_mul_remEnergy {m n N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i : Fin m) {ν : ℝ} (hν : -(n : ℝ) / 2 < ν) :
    ∫ ω, Real.exp (-ν * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω) ∂P =
      Real.exp (ν * ((N - 1 : ℕ) : ℝ) / (n : ℝ)) *
        ((2 / (n : ℝ)) ^ ν * Real.Gamma ((n : ℝ) / 2 + ν) /
          Real.Gamma ((n : ℝ) / 2)) ^ (N - 1) := by
  have heq : (fun ω ↦ Real.exp
      (-ν * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)) =
      fun ω ↦ Real.exp (ν * ((N - 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.exp (2 * ν * ∑ j : Fin (N - 1), Y i j ω) :=
    funext (exp_neg_mul_remBeta_mul_remEnergy_eq hm h.one_le_n hN Y i ν)
  rw [heq, integral_const_mul, integral_exp_mul_sum_isIIDLogChiSq h i hν]

/-- Quantitative general-$\nu$ log-MGF expansion of the REM Boltzmann weight
$e^{-\nu \beta \sqrt{\log m}\, E_i}$ for $2 \le m$, $2 \le N$, `IsIIDLogChiSq n P Y`, and
$|\nu| \le \frac{n}{4}$:
$\big|\log \mathbb{E}[e^{-\nu \beta \sqrt{\log m}\, E_i}] - \frac{\nu^2 \beta^2 \log m}{2}\big|
\le \frac{4 \beta^2 (1 + |\nu|^3) \log m}{n}$. -/
theorem abs_log_integral_exp_neg_mul_remBeta_mul_remEnergy_sub_le {m n N : ℕ} (hm : 2 ≤ m)
    (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (h : IsIIDLogChiSq n P Y) (i : Fin m) {ν : ℝ}
    (hν : |ν| ≤ (n : ℝ) / 4) :
    |Real.log (∫ ω, Real.exp (-ν * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
          remEnergy n N Y i ω) ∂P) -
        ν ^ 2 * remBeta m n N ^ 2 * Real.log (m : ℝ) / 2| ≤
      4 * remBeta m n N ^ 2 * (1 + |ν| ^ 3) * Real.log (m : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le_n
  have hν_dom : -(n : ℝ) / 2 < ν := by linarith [abs_le.mp hν |>.1]
  have heq : (∫ ω, Real.exp (-ν * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
      remEnergy n N Y i ω) ∂P) =
      Real.exp (ν * ((N - 1 : ℕ) : ℝ) / (n : ℝ)) *
        ∫ ω, Real.exp (2 * ν * ∑ j : Fin (N - 1), Y i j ω) ∂P := by
    simp_rw [exp_neg_mul_remBeta_mul_remEnergy_eq hm h.one_le_n hN Y i ν, integral_const_mul]
  have hsum_pos : 0 < ∫ ω, Real.exp (2 * ν * ∑ j : Fin (N - 1), Y i j ω) ∂P := by
    rw [integral_exp_mul_sum_isIIDLogChiSq h i hν_dom]
    exact pow_pos (div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) ν)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (half_pos hn_pos))) _
  have hβ2 := remBeta_sq hm h.one_le_n N
  have hrew : Real.log (∫ ω, Real.exp (-ν * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
        remEnergy n N Y i ω) ∂P) -
      ν ^ 2 * remBeta m n N ^ 2 * Real.log (m : ℝ) / 2 =
      Real.log (∫ ω, Real.exp (2 * ν * ∑ j : Fin (N - 1), Y i j ω) ∂P) -
        (ν ^ 2 - ν) * ((N - 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [heq, Real.log_mul (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp]
    have h1 : ν ^ 2 * (remBeta m n N ^ 2 * Real.log (m : ℝ)) / 2 =
        ν ^ 2 * ((N - 1 : ℕ) : ℝ) / (n : ℝ) := by rw [hβ2]; ring
    linarith [show ν ^ 2 * remBeta m n N ^ 2 * Real.log (m : ℝ) / 2 =
      ν ^ 2 * (remBeta m n N ^ 2 * Real.log (m : ℝ)) / 2 by ring,
      show ν * ((N - 1 : ℕ) : ℝ) / (n : ℝ) - ν ^ 2 * ((N - 1 : ℕ) : ℝ) / (n : ℝ) =
        -((ν ^ 2 - ν) * ((N - 1 : ℕ) : ℝ) / (n : ℝ)) by ring]
  rw [hrew]
  calc
    |Real.log (∫ ω, Real.exp (2 * ν * ∑ j : Fin (N - 1), Y i j ω) ∂P) -
        (ν ^ 2 - ν) * ((N - 1 : ℕ) : ℝ) / (n : ℝ)|
      ≤ 8 * ((N - 1 : ℕ) : ℝ) * (1 + |ν| ^ 3) / (n : ℝ) ^ 2 :=
        abs_log_integral_exp_sum_isIIDLogChiSq_sub_le h i hν
    _ = 4 * (2 * ((N - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 + |ν| ^ 3) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
    _ = 4 * remBeta m n N ^ 2 * (1 + |ν| ^ 3) * Real.log (m : ℝ) / (n : ℝ) := by
        rw [← hβ2]; ring

/-- Exact first moment of the REM Boltzmann weight $e^{-\beta \sqrt{\log m}\, E_i}$ for $2 \le m$,
$2 \le N$, and `IsIIDLogChiSq n P Y`:
$\mathbb{E}[e^{-\beta \sqrt{\log m}\, E_i}] = e^{\beta^2 \log m / 2}$. -/
theorem integral_exp_neg_remBeta_mul_remEnergy {m n N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i : Fin m) :
    ∫ ω, Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω) ∂P =
      Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le_n
  have hhalf_pos : 0 < (n : ℝ) / 2 := half_pos hn_pos
  have h1 := integral_exp_neg_mul_remBeta_mul_remEnergy hm hN h i
    (ν := 1) (by linarith : -(n : ℝ) / 2 < 1)
  simp only [neg_one_mul, one_mul, Real.rpow_one] at h1
  rw [h1, Real.Gamma_add_one hhalf_pos.ne', ← mul_assoc,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hhalf_pos).ne',
    show (2 / (n : ℝ)) * ((n : ℝ) / 2) = 1 by field_simp [hn_pos.ne'], one_pow, mul_one,
    show ((N - 1 : ℕ) : ℝ) / (n : ℝ) = remBeta m n N ^ 2 * Real.log (m : ℝ) / 2 by
      rw [remBeta_sq hm h.one_le_n N]; ring]

private lemma memLp_two_exp_neg_remBeta_mul_remEnergy {m n N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i : Fin m) :
    MemLp (fun ω ↦ Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
      remEnergy n N Y i ω)) 2 P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le_n
  have hae : AEStronglyMeasurable
      (fun ω ↦ Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
        remEnergy n N Y i ω)) P :=
    (Real.measurable_exp.comp_aemeasurable
      ((h.aemeasurable_remEnergy i).const_mul _)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hae]
  have hsq : (fun ω ↦ Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
      remEnergy n N Y i ω) ^ 2) =
      fun ω ↦ Real.exp (-2 * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
        remEnergy n N Y i ω) := by
    funext ω; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq]
  exact integrable_exp_neg_mul_remBeta_mul_remEnergy hm hN h i (by linarith : -(n : ℝ) / 2 < 2)

/-- Exact variance of the REM Boltzmann weight $e^{-\beta \sqrt{\log m}\, E_i}$ for $2 \le m$,
$2 \le N$, and `IsIIDLogChiSq n P Y`:
$\mathrm{Var}(e^{-\beta \sqrt{\log m}\, E_i}) = e^{\beta^2 \log m}\big((1 + \frac{2}{n})^{N-1} - 1
\big)$. -/
theorem variance_exp_neg_remBeta_mul_remEnergy {m n N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i : Fin m) :
    ProbabilityTheory.variance
        (fun ω ↦ Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
          remEnergy n N Y i ω)) P =
      Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) * ((1 + 2 / (n : ℝ)) ^ (N - 1) - 1) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le_n
  have hhalf_pos : 0 < (n : ℝ) / 2 := half_pos hn_pos
  have hhalf1_pos : 0 < (n : ℝ) / 2 + 1 := by linarith
  rw [ProbabilityTheory.variance_eq_sub (memLp_two_exp_neg_remBeta_mul_remEnergy hm hN h i),
    integral_exp_neg_remBeta_mul_remEnergy hm hN h i]
  have hsq_int : ∫ ω,
      ((fun ω' ↦ Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
        remEnergy n N Y i ω')) ^ 2) ω ∂P =
      ∫ ω, Real.exp (-2 * remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
        remEnergy n N Y i ω) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.pow_apply, sq, ← Real.exp_add]
    congr 1; ring
  rw [hsq_int, integral_exp_neg_mul_remBeta_mul_remEnergy hm hN h i
    (ν := 2) (by linarith : -(n : ℝ) / 2 < 2)]
  have hgam2 : Real.Gamma ((n : ℝ) / 2 + 2) / Real.Gamma ((n : ℝ) / 2) =
      ((n : ℝ) / 2 + 1) * ((n : ℝ) / 2) := by
    rw [show (n : ℝ) / 2 + 2 = ((n : ℝ) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one hhalf1_pos.ne', Real.Gamma_add_one hhalf_pos.ne']
    field_simp [(Real.Gamma_pos_of_pos hhalf_pos).ne']
  have hbase : (2 / (n : ℝ)) ^ (2 : ℝ) * Real.Gamma ((n : ℝ) / 2 + 2) /
      Real.Gamma ((n : ℝ) / 2) = 1 + 2 / (n : ℝ) := by
    rw [mul_div_assoc, hgam2, Real.rpow_two]
    field_simp [hn_pos.ne']
  have hexp2 : Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ) / 2) ^ 2 =
      Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_2n : Real.exp (2 * ((N - 1 : ℕ) : ℝ) / (n : ℝ)) =
      Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) := by
    rw [remBeta_sq hm h.one_le_n N]
  rw [hbase, hexp2, hexp_2n]
  ring

/-- Upper bound $\mathrm{Var}(e^{-\beta \sqrt{\log m}\, E_i}) \le e^{\beta^2 \log m}
(e^{\beta^2 \log m} - 1)$ for $2 \le m$, $2 \le N$, and `IsIIDLogChiSq n P Y`. -/
theorem variance_exp_neg_remBeta_mul_remEnergy_le {m n N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i : Fin m) :
    ProbabilityTheory.variance
        (fun ω ↦ Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
          remEnergy n N Y i ω)) P ≤
      Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) *
        (Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le_n
  rw [variance_exp_neg_remBeta_mul_remEnergy hm hN h i]
  have h1 : 1 + 2 / (n : ℝ) ≤ Real.exp (2 / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (2 / (n : ℝ))]
  have hpow : (1 + 2 / (n : ℝ)) ^ (N - 1) ≤ Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) := by
    calc
      (1 + 2 / (n : ℝ)) ^ (N - 1) ≤ Real.exp (2 / (n : ℝ)) ^ (N - 1) :=
        pow_le_pow_left₀ (by positivity) h1 (N - 1)
      _ = Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) := by
        rw [← Real.exp_nat_mul, remBeta_sq hm h.one_le_n N]
        congr 1; ring
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hpow 1) (Real.exp_nonneg _)

private lemma measureReal_abs_exp_remLogPartition_sub_one_ge_le {m n N : ℕ} (hm : 2 ≤ m)
    (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (h : IsIIDLogChiSq n P Y) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |Real.exp (remLogPartition Y ω) - 1|} ≤
      δ ^ (-2 : ℝ) * Real.exp ((remBeta m n N ^ 2 - 1) * Real.log (m : ℝ)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le_n
  let Z : Fin m → Ω → ℝ := fun i ω ↦
    Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)
  let S : Ω → ℝ := fun ω ↦ (1 / (m : ℝ)) * (∑ i ∈ Finset.univ, Z i) ω
  let M : ℝ := Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ) / 2)
  have hM_pos : 0 < M := Real.exp_pos _
  have hLp (i : Fin m) : MemLp (Z i) 2 P :=
    memLp_two_exp_neg_remBeta_mul_remEnergy hm hN h i
  have hS_Lp : MemLp S 2 P := (memLp_finsetSum' Finset.univ fun i _ ↦ hLp i).const_mul (1 / (m : ℝ))
  have hS_mean : ∫ ω, S ω ∂P = M := by
    dsimp [S]
    rw [integral_const_mul]
    have hsum_int : (∫ ω, (∑ i ∈ Finset.univ, Z i) ω ∂P) =
        ∑ i : Fin m, ∫ ω, Z i ω ∂P := by
      simpa [Finset.sum_apply] using
        MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hLp i).integrable one_le_two
    rw [hsum_int]
    simp_rw [Z, integral_exp_neg_remBeta_mul_remEnergy hm hN h]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [M]; field_simp [hm_pos.ne']
  have hindepZ : ProbabilityTheory.iIndepFun Z P :=
    h.iIndepFun_remEnergy.comp
      (fun _ x ↦ Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * x))
      (fun _ ↦ by fun_prop)
  have hS_var : ProbabilityTheory.variance S P ≤
      (1 / (m : ℝ)) * M ^ 2 * (Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) - 1) := by
    dsimp [S]
    rw [ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hLp i)
        (fun i _ j _ hij ↦ hindepZ.indepFun hij)]
    have hM2 : M ^ 2 = Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) := by
      rw [sq]; dsimp [M]; rw [← Real.exp_add]; congr 1; ring
    have hsum_le : ∑ i ∈ (Finset.univ : Finset (Fin m)), ProbabilityTheory.variance (Z i) P ≤
        (m : ℝ) * (M ^ 2 * (Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) - 1)) := by
      calc
        ∑ i ∈ (Finset.univ : Finset (Fin m)), ProbabilityTheory.variance (Z i) P
          ≤ ∑ _ ∈ (Finset.univ : Finset (Fin m)),
              Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) *
                (Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) - 1) :=
            Finset.sum_le_sum fun i _ ↦ variance_exp_neg_remBeta_mul_remEnergy_le hm hN h i
        _ = (m : ℝ) * (M ^ 2 * (Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM2]
    calc
      (1 / (m : ℝ)) ^ 2 * ∑ i ∈ Finset.univ, ProbabilityTheory.variance (Z i) P
        ≤ (1 / (m : ℝ)) ^ 2 *
            ((m : ℝ) * (M ^ 2 * (Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) - 1))) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (1 / (m : ℝ)) * M ^ 2 * (Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) - 1) := by
          field_simp [hm_pos.ne']
  have hS_eq (ω : Ω) : S ω = Real.exp (remLogPartition Y ω) * M := by
    have hexp_sub := exp_remLogPartition_sub hm h.one_le_n hN Y ω
    have hmu : -2 * ((N - 1 : ℕ) : ℝ) * remMu n = remBeta m n N ^ 2 * Real.log (m : ℝ) / 2 := by
      rw [remMu_def, remBeta_sq hm h.one_le_n N]; field_simp [hn_pos.ne']
    have hlhs : Real.exp (remLogPartition Y ω - 2 * ((N - 1 : ℕ) : ℝ) * remMu n) =
        Real.exp (remLogPartition Y ω) * M := by
      dsimp [M]; rw [← Real.exp_add]; congr 1; linarith
    rw [hlhs] at hexp_sub
    dsimp [S, Z]
    rw [Finset.sum_apply, ← hexp_sub]
  have hset_eq : {ω | δ ≤ |Real.exp (remLogPartition Y ω) - 1|} =
      {ω | δ * M ≤ |S ω - ∫ ω', S ω' ∂P|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hS_mean, hS_eq ω,
      show Real.exp (remLogPartition Y ω) * M - M = (Real.exp (remLogPartition Y ω) - 1) * M by
        ring,
      abs_mul, abs_of_pos hM_pos]
    exact ⟨fun hle ↦ mul_le_mul_of_nonneg_right hle hM_pos.le,
      fun hle ↦ le_of_mul_le_mul_right hle hM_pos⟩
  rw [hset_eq]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS_Lp (mul_pos hδ hM_pos)
  have hreal_le : P.real {ω | δ * M ≤ |S ω - ∫ ω', S ω' ∂P|} ≤
      ProbabilityTheory.variance S P / (δ * M) ^ 2 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg S P) (sq_nonneg _)))
  refine hreal_le.trans ?_
  have hsub_le : Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) - 1 ≤
      Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) := by linarith
  calc
    ProbabilityTheory.variance S P / (δ * M) ^ 2
      ≤ ((1 / (m : ℝ)) * M ^ 2 * (Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) - 1)) /
          (δ * M) ^ 2 := div_le_div_of_nonneg_right hS_var (sq_nonneg _)
    _ ≤ ((1 / (m : ℝ)) * M ^ 2 * Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ))) /
          (δ * M) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsub_le (by positivity)) (sq_nonneg _)
    _ = δ ^ (-2 : ℝ) * (Real.exp (remBeta m n N ^ 2 * Real.log (m : ℝ)) / (m : ℝ)) := by
        rw [show δ ^ (-2 : ℝ) = 1 / δ ^ 2 by
          rw [Real.rpow_neg hδ.le, Real.rpow_two, one_div]]
        field_simp [hδ.ne', hM_pos.ne', hm_pos.ne']
    _ = δ ^ (-2 : ℝ) * Real.exp ((remBeta m n N ^ 2 - 1) * Real.log (m : ℝ)) := by
        congr 1
        rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log hm_pos]

private lemma abs_log_lt_div_one_sub_of_abs_sub_one_lt {x ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hx : |x - 1| < ε) :
    |Real.log x| < ε / (1 - ε) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
  have hx_pos : 0 < x := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    have hlog_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    have hlt_div : ε < ε / (1 - ε) := by rw [lt_div_iff₀ h1mε_pos]; nlinarith
    linarith
  · rw [abs_of_neg (Real.log_neg hx_pos hx1), ← Real.log_inv]
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have hlog_le : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    have hinv_sub : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx_pos.ne']
    have hfrac_lt : (1 - x) / x < ε / (1 - ε) := by
      rw [div_lt_div_iff₀ hx_pos h1mε_pos]
      nlinarith
    linarith

/-- Non-asymptotic ultra-high temperature concentration inequality for `remLogPartition` when
$2 \le m$, $2 \le N$, $\beta \le 1 / \sqrt{2}$, `IsIIDLogChiSq n P Y`, and $\varepsilon \in (0, 1)$.
-/
theorem prop_ultrahot_nonasymptotic {m n N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hβ : remBeta m n N ≤ 1 / Real.sqrt 2) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (h : IsIIDLogChiSq n P Y) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | |remLogPartition Y ω - remBarE m n N| ≥
        ε / (1 - ε) + remBeta m n N ^ 2 * Real.log (m : ℝ) / (n : ℝ)} ≤
      ε ^ (-2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.log (m : ℝ)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨hε0, hε1⟩ := hε
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := (Real.log_pos (by exact_mod_cast hm)).le
  have hβ_le_sqrt2 : remBeta m n N ≤ Real.sqrt 2 := by
    have h2 : 1 / Real.sqrt 2 ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos), Real.mul_self_sqrt (by norm_num)]
      norm_num
    exact hβ.trans h2
  have hbar : remBarE m n N = 0 := remBarE_of_le hβ_le_sqrt2
  have hextra_nn : 0 ≤ remBeta m n N ^ 2 * Real.log (m : ℝ) / (n : ℝ) := by positivity
  have hsub : {ω | |remLogPartition Y ω - remBarE m n N| ≥
      ε / (1 - ε) + remBeta m n N ^ 2 * Real.log (m : ℝ) / (n : ℝ)} ⊆
      {ω | ε ≤ |Real.exp (remLogPartition Y ω) - 1|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hbar, sub_zero] at hω ⊢
    by_contra hlt
    push Not at hlt
    have hlog_lt := abs_log_lt_div_one_sub_of_abs_sub_one_lt hε0 hε1 hlt
    rw [Real.log_exp] at hlog_lt
    linarith
  have hmono : P.real {ω | |remLogPartition Y ω - remBarE m n N| ≥
      ε / (1 - ε) + remBeta m n N ^ 2 * Real.log (m : ℝ) / (n : ℝ)} ≤
      P.real {ω | ε ≤ |Real.exp (remLogPartition Y ω) - 1|} := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
  have hβ_sq : remBeta m n N ^ 2 ≤ 1 / 2 := by
    have hsq : remBeta m n N ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (remBeta_nonneg m n N) hβ 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hexp_le : Real.exp ((remBeta m n N ^ 2 - 1) * Real.log (m : ℝ)) ≤
      Real.exp (-(1 / 2 : ℝ) * Real.log (m : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hlog_nn)
  exact hmono.trans ((measureReal_abs_exp_remLogPartition_sub_one_ge_le hm hN h hε0).trans
    (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hε0.le _)))

/-- Ultra-high temperature REM concentration in the joint scaling limit $m, n, N \to \infty$ with
$\beta = o(1)$. -/
theorem prop_ultrahot :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Filter.Tendsto m l Filter.atTop →
        Filter.Tendsto n l Filter.atTop →
        Filter.Tendsto N l Filter.atTop →
        (fun k ↦ remBeta (m k) (n k) (N k)) =o[l] (fun _ ↦ (1 : ℝ)) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {Y : Fin (m k) → Fin (N k - 1) → Ω → ℝ},
            IsIIDLogChiSq (n k) P Y →
            ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
              P.real {ω | |remLogPartition Y ω - remBarE (m k) (n k) (N k)| ≥
                C * (ε / (1 - ε) +
                  remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))} ≤
                ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) := by
  refine ⟨1, 1 / 2, zero_lt_one, by norm_num, ?_⟩
  intro ι l m n N hm hn hN hβ
  have hc_pos : 0 < 1 / Real.sqrt 2 := by positivity
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop 2), hβ.bound hc_pos] with k hmk hnk hNk hβk
  intro Ω _ P Y hY ε hε
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  have hβ_le : remBeta (m k) (n k) (N k) ≤ 1 / Real.sqrt 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (remBeta_nonneg _ _ _), Real.norm_eq_abs, abs_one,
      mul_one] at hβk
    exact hβk
  have h1mul : 1 * (ε / (1 - ε) +
      remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ)) =
      ε / (1 - ε) + remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ) := by
    field_simp [hn_pos.ne']
  rw [h1mul]
  exact prop_ultrahot_nonasymptotic hmk hNk hβ_le hY hε

private lemma abs_log_le_two_mul_of_abs_sub_one_lt {x δ : ℝ} (hδ0 : 0 < δ)
    (hδ_hi : δ ≤ 1 / Real.sqrt 2) (hx : |x - 1| < δ) :
    |Real.log x| ≤ 2 * δ := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
  have hδ_lt_one : δ < 1 := by
    have hsq2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact hδ_hi.trans_lt ((div_lt_one (by positivity)).mpr hsq2)
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  · rw [abs_of_neg (Real.log_neg hx_pos hx1)]
    let u : ℝ := 1 - x
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_le_δ : u ≤ δ := by dsimp [u]; linarith
    have hu_sq : u ^ 2 ≤ 1 / 2 := by
      have h1 : u ≤ 1 / Real.sqrt 2 := hu_le_δ.trans hδ_hi
      have h2 := pow_le_pow_left₀ hu_pos.le h1 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have hu_hi : u ≤ 3 / 4 := by
      have hsq : u ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by linarith
      exact le_of_sq_le_sq hsq (by norm_num)
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * u) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at hsum
    have hpoly : 1 ≤ (1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6) * (1 - u) := by
      have hid : (1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6) * (1 - u) =
          1 + u * (1 - (2 / 3 : ℝ) * u ^ 2 - (4 / 3 : ℝ) * (u ^ 2 * u)) := by ring
      have hprod_u : u ^ 2 * u ≤ (1 / 2 : ℝ) * (3 / 4) :=
        mul_le_mul hu_sq hu_hi hu_pos.le (by norm_num)
      rw [hid]
      nlinarith
    have hexp_mul : 1 ≤ x * Real.exp (2 * u) := by
      have h1mu : 1 - u = x := by dsimp [u]; ring
      rw [h1mu] at hpoly
      exact (hpoly.trans (mul_le_mul_of_nonneg_right hsum hx_pos.le)).trans_eq (mul_comm _ _)
    have hexp_neg : Real.exp (-2 * u) ≤ x := by
      rw [neg_mul, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr hexp_mul
    have hlog_ge : -2 * u ≤ Real.log x := by
      simpa using Real.log_le_log (Real.exp_pos _) hexp_neg
    linarith

/-- Non-asymptotic concentration bound for `remLogPartition` when $16 \le m$, $2 \le N$,
$\beta \le \frac{1}{2}$, and `IsIIDLogChiSq n P Y`:
$P(|\mathcal{E} - \bar{\mathcal{E}}| > 2 m^{-1/8}) \le m^{-1/2}$. -/
theorem measureReal_abs_remLogPartition_sub_gt_of_remBeta_le_half {m n N : ℕ} (hm : 16 ≤ m)
    (hN : 2 ≤ N) (hβ : remBeta m n N ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ} (h : IsIIDLogChiSq n P Y) :
    P.real {ω | |remLogPartition Y ω - remBarE m n N| > 2 * (m : ℝ) ^ (-(1 : ℝ) / 8)} ≤
      (m : ℝ) ^ (-(1 : ℝ) / 2) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hm2 : 2 ≤ m := by omega
  have hm_real : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  let δ : ℝ := (m : ℝ) ^ (-(1 : ℝ) / 8)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hm_pos _
  have hδ_hi : δ ≤ 1 / Real.sqrt 2 := by
    have h16 : (16 : ℝ) ^ (-(1 : ℝ) / 8) = 1 / Real.sqrt 2 := by
      have hsq : ((16 : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16),
          div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [h16_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact (sq_eq_sq₀ (Real.rpow_nonneg (by norm_num) _) (by positivity)).mp hsq
    dsimp only [δ]
    rw [← h16, show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring,
      Real.rpow_neg hm_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hm_real (by norm_num))
  have hβ_le_sqrt2 : remBeta m n N ≤ Real.sqrt 2 := by
    have : (1 / 2 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact hβ.trans (le_of_sq_le_sq this (Real.sqrt_nonneg 2))
  have hbar : remBarE m n N = 0 := remBarE_of_le hβ_le_sqrt2
  have hsub : {ω | |remLogPartition Y ω - remBarE m n N| > 2 * δ} ⊆
      {ω | δ ≤ |Real.exp (remLogPartition Y ω) - 1|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hbar, sub_zero] at hω ⊢
    by_contra hlt
    push Not at hlt
    have hle := abs_log_le_two_mul_of_abs_sub_one_lt hδ_pos hδ_hi hlt
    rw [Real.log_exp] at hle
    linarith
  have hmono : P.real {ω | |remLogPartition Y ω - remBarE m n N| > 2 * δ} ≤
      P.real {ω | δ ≤ |Real.exp (remLogPartition Y ω) - 1|} := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
  have hβ_sq : remBeta m n N ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (remBeta_nonneg m n N) hβ 2
    linarith
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := (Real.log_pos (by exact_mod_cast hm2)).le
  calc
    P.real {ω | |remLogPartition Y ω - remBarE m n N| > 2 * δ}
      ≤ δ ^ (-2 : ℝ) * Real.exp ((remBeta m n N ^ 2 - 1) * Real.log (m : ℝ)) :=
        hmono.trans (measureReal_abs_exp_remLogPartition_sub_one_ge_le hm2 hN h hδ_pos)
    _ ≤ δ ^ (-2 : ℝ) * Real.exp (-(3 / 4 : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hlog_nn))
          (Real.rpow_nonneg hδ_pos.le _)
    _ = (m : ℝ) ^ (-(1 : ℝ) / 2) := by
        dsimp [δ]
        rw [← Real.rpow_mul hm_pos.le,
          show -(3 / 4 : ℝ) * Real.log (m : ℝ) = Real.log (m : ℝ) * (-(3 / 4 : ℝ)) by ring,
          ← Real.rpow_def_of_pos hm_pos, ← Real.rpow_add hm_pos]
        congr 1; ring

end UltrahighTemperatureREM

end Papers.arxiv_2607_04047
