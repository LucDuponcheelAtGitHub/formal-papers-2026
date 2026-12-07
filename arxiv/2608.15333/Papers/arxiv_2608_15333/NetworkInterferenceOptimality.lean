module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinglong Zhao, "Optimal Control Variates
   for Survey Sampling and Causal Inference", arXiv:2608.15333 (v2),
   https://arxiv.org/abs/2608.15333v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15333.NetworkInterferenceEstimators

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.IdentDistrib

/-!
# Optimal Control Variates and Hajek Connections under Network Interference

Formalizes infeasible known-outcome zero-variance bases, superpopulation optimal control variates
under i.i.d. potential-outcome pairs, the zero-covariance surrogate target matrix, exact
attainability of the Ky Fan bound under SUTVA, inverse-probability-weighted bases for noiseless
potential outcomes, and first-order Taylor equivalence with the network Hajek estimator from
Sections 3.4–3.5 of Jinglong Zhao, *"Optimal Control Variates for Survey Sampling and Causal
Inference"* (`arXiv:2608.15333v2`), under standard Lean axioms.

## Main declarations

- Section 3.4 infeasible remark & superpopulation optimality:
  `netBlockBasis_knownOutcome_mulVec_ones`, `variance_netCV_knownOutcome_eq_zero`,
  `sq_covariance_le_variance_mul_variance`, `isSymm_netM`, `posSemidef_netOutcomeSecondMoment`,
  `posSemidef_netM`, `expected_variance_reduction_eq_netTraceObj`,
  `expected_variance_min_iff_netTraceObj_max`, `netTraceObj_le_sum_sortedEigenvalue`,
  `expected_variance_reduction_le_sum_sortedEigenvalue`, `netSurrogateM`, `netSurrogateM_def`,
  `isSymm_netSurrogateM`, `posSemidef_netSurrogateM`.
- Section 3.4 SUTVA corollary & general eigenvector trace attainment: `sutvaBlockify`,
  `sutvaBlockify_def`, `isNetBlockDiag_sutvaBlockify`,
  `netOmega_sutvaExposure_mul_sub_sutvaBlockify`,
  `psdSqrt_netOmega_sutvaExposure_mul_sutvaBlockify`, `netTraceObj_sutvaExposure_sutvaBlockify`,
  `trace_psdPinv_congr_diag_two`, `netTraceObj_psdInvSqrt_sortedEigenvector_two_eq`,
  `netTraceObj_psdInvSqrt_sortedEigenvector_mul_eq`, `sutva_special_case_optimality`.
- Section 3.5 IPW basis & Hajek connections: `netIPWBasis₁`, `netIPWBasis₁_def`, `netIPWBasis₀`,
  `netIPWBasis₀_def`, `variance_netCV_netIPWBasis_const_eq_zero`,
  `noiseless_outcomes_netIPWBasis_optimal`, `netHatOne₁`, `netHatOne₁_def`, `netHatOne₀`,
  `netHatOne₀_def`, `netHT₁`, `netHT₁_def`, `netHT₀`, `netHT₀_def`, `netHT_eq_netHT₁_sub_netHT₀`,
  `netHajek`, `netHajek_def`, `netHajekFirstOrder`, `netHajekFirstOrder_def`,
  `netHajekFirstOrder_eq_netCV_netIPWBasis`, `netHajek_sub_netHajekFirstOrder`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
- Section 3.4 (`main.tex:1128–1218`): infeasible
  known-outcome remark (`main.tex:1132–1138`), Assumption `3†` (`main.tex:1145`),
  Theorem 4 (`main.tex:1160–1181`; proof `main.tex:3517–3619`),
  surrogate matrix `\widetilde{M}` (`main.tex:1199–1205`), and Corollary 2
  (`main.tex:1212–1217`; proof `main.tex:3622–3721`).
- Section 3.5 (`main.tex:1221–1266`): IPW basis and Corollary 3
  (`main.tex:1231–1237`; proof `main.tex:3724–3736`), Hajek estimator
  and first-order Taylor control variate representation (`main.tex:1245–1259`).
-/

public section

namespace Papers.arxiv_2608_15333

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Infeasible Known-Outcome Zero-Variance Remark (Section 3.4, lines 1132–1138) -/

section KnownOutcomes

private lemma variance_const_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) : variance (fun _ ↦ c) P = 0 := by
  have h : (fun _ : Ω ↦ c) = fun ω ↦ (0 : Ω → ℝ) ω + c := funext fun _ ↦ (zero_add c).symm
  rw [h, variance_add_const aestronglyMeasurable_zero, variance_zero]

/-- When `Y₁, Y₀` are known, setting `a₁ i = Y₁ i / netProb₁ i` and `a₀ i = -Y₀ i / netProb₀ i`
places `PiMat⁻¹ *ᵥ netYVec Y₁ Y₀` in the column space of `netBlockBasis a₁ a₀` via `![1, 1]`. -/
theorem netBlockBasis_knownOutcome_mulVec_ones {Ω : Type*} {n : ℕ} {Δ : Fin n → Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : Fin n → Ω → Bool}
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    (Y₁ Y₀ : Fin n → ℝ) :
    (netBlockBasis (fun i ↦ Y₁ i / netProb₁ P W f d₁ i)
      (fun i ↦ -Y₀ i / netProb₀ P W f d₀ i)).mulVec ![1, 1] =
      (netPiMatrix P W f d₁ d₀)⁻¹.mulVec (netYVec Y₁ Y₀) := by
  have hinv := inv_netPiMatrix (fun i ↦ (h₁ i).ne') (fun i ↦ (h₀ i).ne')
  ext k
  rw [hinv, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [div_eq_inv_mul]

/-- Infeasible known-outcome zero-variance property: choosing `a₁ i = Y₁ i / netProb₁ i` and
`a₀ i = -Y₀ i / netProb₀ i` reduces `variance (netCV ... (netOptGamma ...)) P` to `0`
unconditionally. -/
theorem variance_netCV_knownOutcome_eq_zero {Ω : Type*} {n : ℕ} {Δ : Fin n → Type*}
    [MeasurableSpace Ω] [∀ i, DecidableEq (Δ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    {Yfull : Fin n → (Fin n → Bool) → ℝ} {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {d₁ d₀ : ∀ i, Δ i} {Y₁ Y₀ : Fin n → ℝ} (hout : HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀)
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i) :
    let a₁ : Fin n → ℝ := fun i ↦ Y₁ i / netProb₁ P W f d₁ i
    let a₀ : Fin n → ℝ := fun i ↦ -Y₀ i / netProb₀ P W f d₀ i
    variance (netCV P W Yfull f d₁ d₀ a₁ a₀
      (netOptGamma P W f d₁ d₀ Y₁ Y₀ a₁ a₀)) P = 0 := by
  intro a₁ a₀
  have hconst : netCV P W Yfull f d₁ d₀ a₁ a₀ ![1, 1] = fun _ ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, a₁ i * netProb₁ P W f d₁ i +
        (1 / (n : ℝ)) * ∑ i : Fin n, a₀ i * netProb₀ P W f d₀ i := by
    ext ω
    rw [hasExposureOutcomes_iff] at hout
    rw [netCV_apply, netHT_apply, netBasisCV₁_apply, netBasisCV₀_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      netObs_mul_boolIndicator_netExpBool hout.1, netObs_mul_boolIndicator_netExpBool hout.2,
      a₁, a₀]
    have hsum : ∑ i : Fin n,
        (Y₁ i * boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i -
          Y₀ i * boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i) =
      (∑ i : Fin n, Y₁ i / netProb₁ P W f d₁ i * boolIndicator (netExpBool W f d₁) i ω) +
        ∑ i : Fin n, -Y₀ i / netProb₀ P W f d₀ i * boolIndicator (netExpBool W f d₀) i ω := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  have hle := variance_netCV_netOptGamma_le hW hout h₁ h₀ a₁ a₀ ![1, 1]
  rw [hconst, variance_const_eq_zero] at hle
  exact le_antisymm hle (variance_nonneg _ P)

end KnownOutcomes

/-! ### 2. Superpopulation Optimal Control Variates (Section 3.4, Assumption 3†, Theorem 4) -/

section OptimalControlVariates

/-- Cauchy–Schwarz inequality for covariance and variance of square-integrable real random
variables: `(covariance Z₁ Z₀ PY) ^ 2 ≤ variance Z₁ PY * variance Z₀ PY`. -/
theorem sq_covariance_le_variance_mul_variance {ΩY : Type*} [MeasurableSpace ΩY]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {Z₁ Z₀ : ΩY → ℝ}
    (hZ₁ : MemLp Z₁ 2 PY) (hZ₀ : MemLp Z₀ 2 PY) :
    (covariance Z₁ Z₀ PY) ^ 2 ≤ variance Z₁ PY * variance Z₀ PY := by
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * variance Z₁ PY - 2 * t * covariance Z₁ Z₀ PY + variance Z₀ PY := fun t ↦ by
    have hnn : 0 ≤ variance ((fun ω ↦ t * Z₁ ω) - Z₀) PY := variance_nonneg _ PY
    have hexp := variance_sub (hZ₁.const_mul t) hZ₀
    rw [variance_const_mul, covariance_const_mul_left] at hexp
    linarith
  by_cases hv : variance Z₁ PY = 0
  · by_cases hc : covariance Z₁ Z₀ PY = 0
    · simp [hv, hc]
    · have ht := hquad ((variance Z₀ PY + 1) / (2 * covariance Z₁ Z₀ PY))
      rw [hv, mul_zero, zero_sub] at ht
      have hmul : 2 * ((variance Z₀ PY + 1) / (2 * covariance Z₁ Z₀ PY)) * covariance Z₁ Z₀ PY =
          variance Z₀ PY + 1 := by field_simp [hc]
      linarith
  · have hv_pos : 0 < variance Z₁ PY := lt_of_le_of_ne (variance_nonneg Z₁ PY) (Ne.symm hv)
    have hmul := mul_nonneg hv_pos.le (hquad (covariance Z₁ Z₀ PY / variance Z₁ PY))
    have hident : variance Z₁ PY *
        ((covariance Z₁ Z₀ PY / variance Z₁ PY) ^ 2 * variance Z₁ PY -
          2 * (covariance Z₁ Z₀ PY / variance Z₁ PY) * covariance Z₁ Z₀ PY + variance Z₀ PY) =
        variance Z₁ PY * variance Z₀ PY - (covariance Z₁ Z₀ PY) ^ 2 := by
      field_simp [hv]; ring
    linarith

/-- `netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀` is symmetric whenever `PiMat⁻¹` is symmetric. -/
theorem isSymm_netM {n : ℕ} (Ωmat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {PiMat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hPi : (PiMat⁻¹).IsSymm)
    (μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ) :
    (netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).IsSymm := by
  rw [netM_def, Matrix.IsSymm]
  simp only [Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq, hPi.eq,
    (isSymm_netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).eq, Matrix.mul_assoc]

/-- `netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀` is positive semidefinite whenever
`0 ≤ σ₁_sq`, `0 ≤ σ₀_sq`, and `σ₁₀ ^ 2 ≤ σ₁_sq * σ₀_sq`. -/
theorem posSemidef_netOutcomeSecondMoment {n : ℕ} {μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ}
    (h₁ : 0 ≤ σ₁_sq) (h₀ : 0 ≤ σ₀_sq) (h₁₀ : σ₁₀ ^ 2 ≤ σ₁_sq * σ₀_sq) :
    (netOutcomeSecondMoment (n := n) μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).PosSemidef := by
  let E₀ := netOutcomeSecondMoment (n := n) μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  have hH : E₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).eq
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_fin_two_mul]
  let u : Fin n → ℝ := fun i ↦ v (netFirstIdx i)
  let w : Fin n → ℝ := fun i ↦ v (netSecondIdx i)
  let su : ℝ := ∑ j : Fin n, u j
  let sw : ℝ := ∑ j : Fin n, w j
  have hm1 : ∀ i : Fin n, (E₀.mulVec v) (netFirstIdx i) =
      (μ₁ ^ 2 * su - μ₁ * μ₀ * sw) + (σ₁_sq * u i - σ₁₀ * w i) := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, sum_fin_two_mul]
    simp only [E₀, netOutcomeSecondMoment_first_first, netOutcomeSecondMoment_first_second,
      u, w, su, sw, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    ring
  have hm2 : ∀ i : Fin n, (E₀.mulVec v) (netSecondIdx i) =
      (-μ₁ * μ₀ * su + μ₀ ^ 2 * sw) + (-σ₁₀ * u i + σ₀_sq * w i) := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, sum_fin_two_mul]
    simp only [E₀, netOutcomeSecondMoment_second_first, netOutcomeSecondMoment_second_second,
      u, w, su, sw, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    ring
  have hexp : dotProduct (fun i ↦ v (netFirstIdx i)) (fun i ↦ (E₀.mulVec v) (netFirstIdx i)) +
        dotProduct (fun i ↦ v (netSecondIdx i)) (fun i ↦ (E₀.mulVec v) (netSecondIdx i)) =
      (μ₁ * su - μ₀ * sw) ^ 2 +
        ∑ i : Fin n, (σ₁_sq * (u i) ^ 2 - 2 * σ₁₀ * u i * w i + σ₀_sq * (w i) ^ 2) := by
    simp only [dotProduct, hm1, hm2]
    change (∑ i : Fin n, u i * ((μ₁ ^ 2 * su - μ₁ * μ₀ * sw) + (σ₁_sq * u i - σ₁₀ * w i))) +
      ∑ i : Fin n, w i * ((-μ₁ * μ₀ * su + μ₀ ^ 2 * sw) + (-σ₁₀ * u i + σ₀_sq * w i)) = _
    have hlhs :
        (∑ i : Fin n, u i * ((μ₁ ^ 2 * su - μ₁ * μ₀ * sw) + (σ₁_sq * u i - σ₁₀ * w i))) +
          ∑ i : Fin n, w i * ((-μ₁ * μ₀ * su + μ₀ ^ 2 * sw) + (-σ₁₀ * u i + σ₀_sq * w i)) =
        su * (μ₁ ^ 2 * su - μ₁ * μ₀ * sw) + sw * (-μ₁ * μ₀ * su + μ₀ ^ 2 * sw) +
          ((∑ i : Fin n, u i * (σ₁_sq * u i - σ₁₀ * w i)) +
            ∑ i : Fin n, w i * (-σ₁₀ * u i + σ₀_sq * w i)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, su, sw]; ring
    have hmean : su * (μ₁ ^ 2 * su - μ₁ * μ₀ * sw) + sw * (-μ₁ * μ₀ * su + μ₀ ^ 2 * sw) =
        (μ₁ * su - μ₀ * sw) ^ 2 := by ring
    have hvar : (∑ i : Fin n, u i * (σ₁_sq * u i - σ₁₀ * w i)) +
          ∑ i : Fin n, w i * (-σ₁₀ * u i + σ₀_sq * w i) =
        ∑ i : Fin n, (σ₁_sq * (u i) ^ 2 - 2 * σ₁₀ * u i * w i + σ₀_sq * (w i) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hmean, hvar]
  rw [hexp]
  refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases h10 : σ₁_sq = 0
  · have hc0 : σ₁₀ = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
    rw [h10, hc0]; nlinarith [sq_nonneg (w i)]
  · have h1pos : 0 < σ₁_sq := lt_of_le_of_ne h₁ (Ne.symm h10)
    have hdisc : 0 ≤ (σ₁_sq * u i - σ₁₀ * w i) ^ 2 + (σ₁_sq * σ₀_sq - σ₁₀ ^ 2) * (w i) ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h₁₀) (sq_nonneg _))
    nlinarith

/-- `netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀` is positive semidefinite whenever `PiMat⁻¹` is
symmetric, `0 ≤ σ₁_sq`, `0 ≤ σ₀_sq`, and `σ₁₀ ^ 2 ≤ σ₁_sq * σ₀_sq`. -/
theorem posSemidef_netM {n : ℕ} (Ωmat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {PiMat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hPi : (PiMat⁻¹).IsSymm)
    {μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ : ℝ} (h₁ : 0 ≤ σ₁_sq) (h₀ : 0 ≤ σ₀_sq)
    (h₁₀ : σ₁₀ ^ 2 ≤ σ₁_sq * σ₀_sq) :
    (netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).PosSemidef := by
  have hE₀ := posSemidef_netOutcomeSecondMoment (n := n) (μ₁ := μ₁) (μ₀ := μ₀) h₁ h₀ h₁₀
  have hform : netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ =
      (psdSqrt Ωmat * PiMat⁻¹) * netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ *
        (psdSqrt Ωmat * PiMat⁻¹)ᴴ := by
    rw [netM_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      (isSymm_psdSqrt Ωmat).eq, hPi.eq]
    simp only [Matrix.mul_assoc]
  rw [hform]
  exact hE₀.mul_mul_conjTranspose_same (psdSqrt Ωmat * PiMat⁻¹)

private lemma memLp_netYVec_of_iid {ΩY : Type*} {n : ℕ} [MeasurableSpace ΩY] {PY : Measure ΩY}
    {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY) (k : Fin (2 * n)) :
    MemLp (fun ωY ↦ netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) k) 2 PY := by
  rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [netYVec_netFirstIdx]
    exact ((hident i).comp measurable_fst).memLp_iff.mpr hmem1
  · simp only [netYVec_netSecondIdx]
    exact (((hident i).comp measurable_snd).memLp_iff.mpr hmem2).neg

private lemma integrable_quadForm_netYVec_of_iid {ΩY : Type*} {n : ℕ} [MeasurableSpace ΩY]
    {PY : Measure ΩY} {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY)
    (Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    Integrable (fun ωY ↦
      let y := netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
      dotProduct y (Q.mulVec y)) PY := by
  let yv : Fin (2 * n) → ΩY → ℝ := fun k ωY ↦ netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) k
  have hint : ∀ k l : Fin (2 * n), Integrable (fun ωY ↦ Q k l * (yv k ωY * yv l ωY)) PY :=
    fun k l ↦ ((memLp_netYVec_of_iid hn hident hmem1 hmem2 k).integrable_mul
      (memLp_netYVec_of_iid hn hident hmem1 hmem2 l)).const_mul (Q k l)
  have heq : (fun ωY ↦
        let y := netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
        dotProduct y (Q.mulVec y)) =
      fun ωY ↦ ∑ k : Fin (2 * n), ∑ l : Fin (2 * n), Q k l * (yv k ωY * yv l ωY) := by
    ext ωY; simp only [yv, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint k l

private lemma integral_quadForm_netYVec_of_iid {ΩY : Type*} {n : ℕ} [MeasurableSpace ΩY]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y PY)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY)
    (Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (∫ ωY,
      let y := netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
      dotProduct y (Q.mulVec y) ∂PY) =
      (Q * netOutcomeSecondMoment (n := n) (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY)
        (∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY) (variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY)
        (variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY)
        (covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY)).trace := by
  let μ₁ := ∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY; let μ₀ := ∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY
  let σ₁_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY
  let σ₀_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
  let σ₁₀ := covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
  let yv : Fin (2 * n) → ΩY → ℝ := fun k ωY ↦ netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) k
  have hentry : ∀ k l : Fin (2 * n),
      ∫ ωY, yv k ωY * yv l ωY ∂PY = netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ k l := fun k l ↦ by
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases fin_two_mul_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [yv, netYVec_netFirstIdx, netOutcomeSecondMoment_first_first]
      rw [(integral_mul_iid_pair_eq hn hmeas hindep hident hmem1 hmem2 i j).1]; ring
    · simp only [yv, netYVec_netFirstIdx, netYVec_netSecondIdx, mul_neg, integral_neg,
        netOutcomeSecondMoment_first_second]
      rw [(integral_mul_iid_pair_eq hn hmeas hindep hident hmem1 hmem2 i j).2.2]; ring
    · simp only [yv, netYVec_netSecondIdx, netYVec_netFirstIdx, neg_mul, integral_neg,
        netOutcomeSecondMoment_second_first]
      have hji := (integral_mul_iid_pair_eq hn hmeas hindep hident hmem1 hmem2 j i).2.2
      have hmul : (fun ωY ↦ (Y i ωY).2 * (Y j ωY).1) = fun ωY ↦ (Y j ωY).1 * (Y i ωY).2 :=
        funext fun _ ↦ mul_comm _ _
      rw [hmul, hji]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij, Ne.symm hij]; ring
    · simp only [yv, netYVec_netSecondIdx, neg_mul_neg, netOutcomeSecondMoment_second_second]
      rw [(integral_mul_iid_pair_eq hn hmeas hindep hident hmem1 hmem2 i j).2.1]; ring
  have hint : ∀ k l : Fin (2 * n), Integrable (fun ωY ↦ Q k l * (yv k ωY * yv l ωY)) PY :=
    fun k l ↦ ((memLp_netYVec_of_iid hn hident hmem1 hmem2 k).integrable_mul
      (memLp_netYVec_of_iid hn hident hmem1 hmem2 l)).const_mul (Q k l)
  have heq : (fun ωY ↦
        let y := netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
        dotProduct y (Q.mulVec y)) =
      fun ωY ↦ ∑ k : Fin (2 * n), ∑ l : Fin (2 * n), Q k l * (yv k ωY * yv l ωY) := by
    ext ωY; simp only [yv, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint k l]
  have hrow : ∀ k : Fin (2 * n),
      (∫ ωY, ∑ l : Fin (2 * n), Q k l * (yv k ωY * yv l ωY) ∂PY) =
        (Q * netOutcomeSecondMoment (n := n) μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀) k k := fun k ↦ by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint k l, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, hentry k l]
    exact congrArg (Q k l * ·)
      (congrArg (fun A ↦ A l k) (isSymm_netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).eq)
  rw [Matrix.trace]
  exact Finset.sum_congr rfl fun k _ ↦ hrow k

/-- Exact trace representation of the expected variance reduction achieved by `netCV` with
`netOptGamma` under i.i.d. square-integrable potential-outcome pairs. -/
theorem expected_variance_reduction_eq_netTraceObj {Ω ΩY : Type*} {n : ℕ} {Δ : Fin n → Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩY] [∀ i, DecidableEq (Δ i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    {Y : Fin n → ΩY → ℝ × ℝ} (hmeasY : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y PY)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY)
    {Yfull : ΩY → Fin n → (Fin n → Bool) → ℝ}
    (hout : ∀ ωY, HasExposureOutcomes f (Yfull ωY) d₁ d₀
      (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2))
    (a₁ a₀ : Fin n → ℝ) :
    let μ₁ := ∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY; let μ₀ := ∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY
    let σ₁_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY
    let σ₀_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
    let σ₁₀ := covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
    let Ωmat := netOmega P W f d₁ d₀; let PiMat := netPiMatrix P W f d₁ d₀
    let M := netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
    ∫ ωY, (variance (netHT P W (Yfull ωY) f d₁ d₀) P -
        variance (netCV P W (Yfull ωY) f d₁ d₀ a₁ a₀
          (netOptGamma P W f d₁ d₀ (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P) ∂PY =
      (1 / (n : ℝ) ^ 2) * netTraceObj Ωmat M (netBlockBasis a₁ a₀) := by
  intro μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Ωmat PiMat M
  let B := netBlockBasis a₁ a₀
  let Q := PiMat⁻¹ * Ωmat * B * psdPinv (Bᵀ * Ωmat * B) * Bᵀ * Ωmat * PiMat⁻¹
  have hdiff : (fun ωY ↦ variance (netHT P W (Yfull ωY) f d₁ d₀) P -
        variance (netCV P W (Yfull ωY) f d₁ d₀ a₁ a₀
          (netOptGamma P W f d₁ d₀ (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P) =
      fun ωY ↦ (1 / (n : ℝ) ^ 2) *
        let y := netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
        dotProduct y (Q.mulVec y) := by
    ext ωY
    rw [variance_netHT_eq hW (hout ωY) h₁ h₀,
      variance_netCV_netOptGamma_eq hW (hout ωY) h₁ h₀ a₁ a₀]
    dsimp only [B, Q, Ωmat, PiMat]; ring
  rw [hdiff, integral_const_mul,
    integral_quadForm_netYVec_of_iid hn hmeasY hindepY hidentY hmem1 hmem2 Q]
  congr 1
  let E₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
  have hΩ : Ωmat.PosSemidef := posSemidef_netOmega (P := P) hW f d₁ d₀
  have hassoc : Q * E₀ =
      (PiMat⁻¹ * Ωmat * B) * (psdPinv (Bᵀ * Ωmat * B) * (Bᵀ * Ωmat * PiMat⁻¹ * E₀)) := by
    simp only [Q, E₀, μ₁, μ₀, σ₁_sq, σ₀_sq, σ₁₀, Matrix.mul_assoc]
  change (Q * E₀).trace = netTraceObj Ωmat M B
  rw [hassoc, Matrix.trace_mul_comm (PiMat⁻¹ * Ωmat * B),
    Matrix.mul_assoc (psdPinv (Bᵀ * Ωmat * B)), netTraceObj_def]
  congr 2
  calc Bᵀ * Ωmat * PiMat⁻¹ * E₀ * (PiMat⁻¹ * Ωmat * B)
    _ = Bᵀ * (psdSqrt Ωmat * psdSqrt Ωmat) * PiMat⁻¹ * E₀ * PiMat⁻¹ *
          (psdSqrt Ωmat * psdSqrt Ωmat) * B := by
      rw [psdSqrt_mul_self hΩ]; simp only [Matrix.mul_assoc]
    _ = Bᵀ * psdSqrt Ωmat *
          (psdSqrt Ωmat * PiMat⁻¹ * E₀ * PiMat⁻¹ * psdSqrt Ωmat) * psdSqrt Ωmat * B := by
      simp only [Matrix.mul_assoc]
    _ = Bᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * B := by
      dsimp only [M, E₀]; rw [← netM_def]

/-- Equivalence between minimizing expected control variate variance over `(a₁, a₀)` and
maximizing `netTraceObj Ωmat M B` over block-diagonal basis matrices `{B | IsNetBlockDiag B}`. -/
theorem expected_variance_min_iff_netTraceObj_max {Ω ΩY : Type*} {n : ℕ} {Δ : Fin n → Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩY] [∀ i, DecidableEq (Δ i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    {Y : Fin n → ΩY → ℝ × ℝ} (hmeasY : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y PY)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY)
    {Yfull : ΩY → Fin n → (Fin n → Bool) → ℝ}
    (hout : ∀ ωY, HasExposureOutcomes f (Yfull ωY) d₁ d₀
      (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2))
    (a₁_star a₀_star : Fin n → ℝ) :
    let Ωmat := netOmega P W f d₁ d₀
    let PiMat := netPiMatrix P W f d₁ d₀
    let M := netM Ωmat PiMat (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY) (∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY)
      (variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY) (variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY)
      (covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY)
    (∀ a₁ a₀ : Fin n → ℝ,
      ∫ ωY, variance (netCV P W (Yfull ωY) f d₁ d₀ a₁_star a₀_star
          (netOptGamma P W f d₁ d₀ (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
            a₁_star a₀_star)) P ∂PY ≤
        ∫ ωY, variance (netCV P W (Yfull ωY) f d₁ d₀ a₁ a₀
          (netOptGamma P W f d₁ d₀ (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
            a₁ a₀)) P ∂PY) ↔
      ∀ B : Matrix (Fin (2 * n)) (Fin 2) ℝ, IsNetBlockDiag B →
        netTraceObj Ωmat M B ≤ netTraceObj Ωmat M (netBlockBasis a₁_star a₀_star) := by
  intro Ωmat PiMat M
  have hint_ht : Integrable (fun ωY ↦ variance (netHT P W (Yfull ωY) f d₁ d₀) P) PY := by
    have heq : (fun ωY ↦ variance (netHT P W (Yfull ωY) f d₁ d₀) P) = fun ωY ↦
        (1 / (n : ℝ) ^ 2) *
          let y := netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
          dotProduct y ((PiMat⁻¹ * Ωmat * PiMat⁻¹).mulVec y) :=
      funext fun ωY ↦ variance_netHT_eq hW (hout ωY) h₁ h₀
    rw [heq]
    exact (integrable_quadForm_netYVec_of_iid hn hidentY hmem1 hmem2 _).const_mul _
  have hint_cv : ∀ a₁ a₀ : Fin n → ℝ, Integrable (fun ωY ↦
      variance (netCV P W (Yfull ωY) f d₁ d₀ a₁ a₀
        (netOptGamma P W f d₁ d₀ (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P) PY :=
    fun a₁ a₀ ↦ by
      let B := netBlockBasis a₁ a₀
      let Q := PiMat⁻¹ * Ωmat * PiMat⁻¹ -
        PiMat⁻¹ * Ωmat * B * psdPinv (Bᵀ * Ωmat * B) * Bᵀ * Ωmat * PiMat⁻¹
      have heq : (fun ωY ↦ variance (netCV P W (Yfull ωY) f d₁ d₀ a₁ a₀
            (netOptGamma P W f d₁ d₀ (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P) =
          fun ωY ↦ (1 / (n : ℝ) ^ 2) *
            let y := netYVec (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2)
            dotProduct y (Q.mulVec y) := by
        ext ωY; rw [variance_netCV_netOptGamma_eq hW (hout ωY) h₁ h₀ a₁ a₀]
        dsimp only [Q, B, Ωmat, PiMat]; rw [Matrix.sub_mulVec, dotProduct_sub]
      rw [heq]
      exact (integrable_quadForm_netYVec_of_iid hn hidentY hmem1 hmem2 Q).const_mul _
  have hexp_cv : ∀ a₁ a₀ : Fin n → ℝ,
      ∫ ωY, variance (netCV P W (Yfull ωY) f d₁ d₀ a₁ a₀
          (netOptGamma P W f d₁ d₀ (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P ∂PY =
        (∫ ωY, variance (netHT P W (Yfull ωY) f d₁ d₀) P ∂PY) -
          (1 / (n : ℝ) ^ 2) * netTraceObj Ωmat M (netBlockBasis a₁ a₀) := fun a₁ a₀ ↦ by
    have hred := expected_variance_reduction_eq_netTraceObj hn hW h₁ h₀ hmeasY hindepY hidentY
      hmem1 hmem2 hout a₁ a₀
    rw [integral_sub hint_ht (hint_cv a₁ a₀)] at hred; linarith
  have hc_pos : 0 < (1 / (n : ℝ) ^ 2) := one_div_pos.mpr (pow_pos (Nat.cast_pos.mpr hn) 2)
  constructor
  · intro hmin B hB
    rw [isNetBlockDiag_iff] at hB
    have hBeq : B = netBlockBasis (fun i ↦ B (netFirstIdx i) 0) (fun i ↦ B (netSecondIdx i) 1) := by
      ext k r; rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases r <;>
        simp [hB.1, hB.2]
    have hle := hmin (fun i ↦ B (netFirstIdx i) 0) (fun i ↦ B (netSecondIdx i) 1)
    rw [hexp_cv, hexp_cv, ← hBeq] at hle
    exact le_of_mul_le_mul_left (by linarith) hc_pos
  · intro hmax a₁ a₀
    have hmul := mul_le_mul_of_nonneg_left
      (hmax (netBlockBasis a₁ a₀) (isNetBlockDiag_netBlockBasis a₁ a₀)) hc_pos.le
    rw [hexp_cv, hexp_cv]; linarith

/-- Unconstrained Ky Fan upper bound on `netTraceObj Ωmat M B` for any positive-semidefinite
`Ωmat, M` (`0 < n`) and any `2n × 2` matrix `B`. -/
theorem netTraceObj_le_sum_sortedEigenvalue {n : ℕ} (hn : 0 < n)
    {Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΩ : Ωmat.PosSemidef) (hM : M.PosSemidef)
    (B : Matrix (Fin (2 * n)) (Fin 2) ℝ) :
    netTraceObj Ωmat M B ≤
      sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩ := by
  have hle := trace_psdPinv_quadratic_le_sum_sortedEigenvalue (by omega : 2 ≤ 2 * n) hΩ hM B
  rw [Fin.sum_univ_two] at hle
  exact (netTraceObj_def Ωmat M B).trans_le hle

/-- Spectral upper bound `(λ₁(M) + λ₂(M)) / n^2` on the expected variance reduction of any
network-interference control variate basis `(a₁, a₀)` under i.i.d. potential outcomes. -/
theorem expected_variance_reduction_le_sum_sortedEigenvalue {Ω ΩY : Type*} {n : ℕ}
    {Δ : Fin n → Type*} [MeasurableSpace Ω] [MeasurableSpace ΩY] [∀ i, DecidableEq (Δ i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    {Y : Fin n → ΩY → ℝ × ℝ} (hmeasY : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y PY)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY)
    {Yfull : ΩY → Fin n → (Fin n → Bool) → ℝ}
    (hout : ∀ ωY, HasExposureOutcomes f (Yfull ωY) d₁ d₀
      (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2))
    (a₁ a₀ : Fin n → ℝ) :
    let μ₁ := ∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY; let μ₀ := ∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY
    let σ₁_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY
    let σ₀_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
    let σ₁₀ := covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
    let Ωmat := netOmega P W f d₁ d₀; let PiMat := netPiMatrix P W f d₁ d₀
    let M := netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
    ∫ ωY, (variance (netHT P W (Yfull ωY) f d₁ d₀) P -
        variance (netCV P W (Yfull ωY) f d₁ d₀ a₁ a₀
          (netOptGamma P W f d₁ d₀ (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁ a₀)) P) ∂PY ≤
      (sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩) / (n : ℝ) ^ 2 := by
  intro μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Ωmat PiMat M
  rw [expected_variance_reduction_eq_netTraceObj hn hW h₁ h₀ hmeasY hindepY hidentY
    hmem1 hmem2 hout a₁ a₀]
  have hPi : (PiMat⁻¹).IsSymm := by
    rw [Matrix.IsSymm, show PiMat = netPiMatrix P W f d₁ d₀ from rfl,
      inv_netPiMatrix (fun i ↦ (h₁ i).ne') (fun i ↦ (h₀ i).ne'), Matrix.diagonal_transpose]
  have hM : M.PosSemidef := posSemidef_netM Ωmat hPi (variance_nonneg _ PY) (variance_nonneg _ PY)
    (sq_covariance_le_variance_mul_variance hmem1 hmem2)
  have htr := netTraceObj_le_sum_sortedEigenvalue hn (posSemidef_netOmega (P := P) hW f d₁ d₀) hM
    (netBlockBasis a₁ a₀)
  exact (mul_le_mul_of_nonneg_left htr (one_div_nonneg.mpr (sq_nonneg _))).trans_eq
    (one_div_mul_eq_div _ _)

/-- Zero-covariance surrogate target matrix $\widetilde{M}$ obtained by setting $\sigma_{10} = 0$
in `netM`. -/
noncomputable def netSurrogateM {n : ℕ} (Ωmat PiMat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (μ₁ μ₀ σ₁_sq σ₀_sq : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq 0

/-- Definitional unfolding of `netSurrogateM`. -/
theorem netSurrogateM_def {n : ℕ} (Ωmat PiMat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (μ₁ μ₀ σ₁_sq σ₀_sq : ℝ) :
    netSurrogateM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq = netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq 0 := by rfl

/-- `netSurrogateM` is symmetric whenever `PiMat⁻¹` is symmetric. -/
theorem isSymm_netSurrogateM {n : ℕ} (Ωmat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {PiMat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hPi : (PiMat⁻¹).IsSymm)
    (μ₁ μ₀ σ₁_sq σ₀_sq : ℝ) :
    (netSurrogateM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq).IsSymm := by
  exact isSymm_netM Ωmat hPi μ₁ μ₀ σ₁_sq σ₀_sq 0

/-- `netSurrogateM` is positive semidefinite whenever `PiMat⁻¹` is symmetric and
`0 ≤ σ₁_sq`, `0 ≤ σ₀_sq`. -/
theorem posSemidef_netSurrogateM {n : ℕ} (Ωmat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {PiMat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hPi : (PiMat⁻¹).IsSymm)
    {μ₁ μ₀ σ₁_sq σ₀_sq : ℝ} (h₁ : 0 ≤ σ₁_sq) (h₀ : 0 ≤ σ₀_sq) :
    (netSurrogateM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq).PosSemidef := by
  exact posSemidef_netM Ωmat hPi h₁ h₀ (by nlinarith)

end OptimalControlVariates

/-! ### 3. SUTVA Closed-Form Attainment (Section 3.4, Corollary 2) -/

section SUTVASpecialCase

/-- Block-diagonal projection `B ↦ [[u₁ - v₁, 0], [0, v₂ - u₂]]` mapping an arbitrary `2n × 2`
basis matrix to a block-diagonal basis matrix with identical `sutvaExposure` image. -/
def sutvaBlockify {n : ℕ} (B : Matrix (Fin (2 * n)) (Fin 2) ℝ) :
    Matrix (Fin (2 * n)) (Fin 2) ℝ :=
  netBlockBasis (fun i ↦ B (netFirstIdx i) 0 - B (netSecondIdx i) 0)
    (fun i ↦ B (netSecondIdx i) 1 - B (netFirstIdx i) 1)

/-- Definitional unfolding of `sutvaBlockify`. -/
theorem sutvaBlockify_def {n : ℕ} (B : Matrix (Fin (2 * n)) (Fin 2) ℝ) :
    sutvaBlockify B =
      netBlockBasis (fun i ↦ B (netFirstIdx i) 0 - B (netSecondIdx i) 0)
        (fun i ↦ B (netSecondIdx i) 1 - B (netFirstIdx i) 1) := by rfl

/-- `sutvaBlockify B` always satisfies `IsNetBlockDiag`. -/
theorem isNetBlockDiag_sutvaBlockify {n : ℕ} (B : Matrix (Fin (2 * n)) (Fin 2) ℝ) :
    IsNetBlockDiag (sutvaBlockify B) := by
  exact isNetBlockDiag_netBlockBasis _ _

/-- Under `sutvaExposure`, every column of `B - sutvaBlockify B` lies in the null space of
`netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)`. -/
theorem netOmega_sutvaExposure_mul_sub_sutvaBlockify {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    (B : Matrix (Fin (2 * n)) (Fin 2) ℝ) :
    netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false) * (B - sutvaBlockify B) = 0 := by
  have hcol : ∀ (j : Fin n) (r : Fin 2),
      (B - sutvaBlockify B) (netFirstIdx j) r = (B - sutvaBlockify B) (netSecondIdx j) r := by
    intro j r; fin_cases r <;> simp [sutvaBlockify_def]
  ext k r
  rw [Matrix.mul_apply, Matrix.zero_apply, sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hcol j r]
  rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases netOmega_sutvaExposure_blocks (P := P) hW i j with ⟨h11, h12, _, _⟩
    rw [h11, h12]; ring
  · rcases netOmega_sutvaExposure_blocks (P := P) hW i j with ⟨_, _, h21, h22⟩
    rw [h21, h22]; ring

/-- Under `sutvaExposure`, `psdSqrt Ωmat * sutvaBlockify B = psdSqrt Ωmat * B`. -/
theorem psdSqrt_netOmega_sutvaExposure_mul_sutvaBlockify {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    (B : Matrix (Fin (2 * n)) (Fin 2) ℝ) :
    let Ωmat := netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    psdSqrt Ωmat * sutvaBlockify B = psdSqrt Ωmat * B := by
  intro Ωmat
  have hΩ : Ωmat.PosSemidef :=
    posSemidef_netOmega (P := P) hW sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
  have hsqrt_eq : psdSqrt Ωmat = psdInvSqrt Ωmat * Ωmat := by
    calc psdSqrt Ωmat
      _ = psdRangeProj Ωmat * psdSqrt Ωmat := (psdRangeProj_mul_psdSqrt hΩ).symm
      _ = (psdInvSqrt Ωmat * psdSqrt Ωmat) * psdSqrt Ωmat := by
        rw [psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hΩ]
      _ = psdInvSqrt Ωmat * Ωmat := by rw [Matrix.mul_assoc, psdSqrt_mul_self hΩ]
  have hsub : psdSqrt Ωmat * (B - sutvaBlockify B) = 0 := by
    rw [hsqrt_eq, Matrix.mul_assoc, netOmega_sutvaExposure_mul_sub_sutvaBlockify hW B,
      Matrix.mul_zero]
  rw [Matrix.mul_sub] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- Nonbinding block-diagonal constraint under `sutvaExposure`: `sutvaBlockify B` attains the
exact same `netTraceObj` value as `B` for every `B : Matrix (Fin (2 * n)) (Fin 2) ℝ`. -/
theorem netTraceObj_sutvaExposure_sutvaBlockify {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (B : Matrix (Fin (2 * n)) (Fin 2) ℝ) :
    let Ωmat := netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    netTraceObj Ωmat M (sutvaBlockify B) = netTraceObj Ωmat M B := by
  intro Ωmat
  have hΩ : Ωmat.PosSemidef :=
    posSemidef_netOmega (P := P) hW sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
  have hX : psdSqrt Ωmat * sutvaBlockify B = psdSqrt Ωmat * B :=
    psdSqrt_netOmega_sutvaExposure_mul_sutvaBlockify hW B
  have hXt : (sutvaBlockify B)ᵀ * psdSqrt Ωmat = Bᵀ * psdSqrt Ωmat := by
    simpa only [Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq] using congrArg Matrix.transpose hX
  have hgram : (sutvaBlockify B)ᵀ * Ωmat * sutvaBlockify B = Bᵀ * Ωmat * B := by
    calc (sutvaBlockify B)ᵀ * Ωmat * sutvaBlockify B
      _ = (sutvaBlockify B)ᵀ * (psdSqrt Ωmat * psdSqrt Ωmat) * sutvaBlockify B := by
        rw [psdSqrt_mul_self hΩ]
      _ = ((sutvaBlockify B)ᵀ * psdSqrt Ωmat) * (psdSqrt Ωmat * sutvaBlockify B) := by
        simp only [Matrix.mul_assoc]
      _ = Bᵀ * (psdSqrt Ωmat * psdSqrt Ωmat) * B := by rw [hXt, hX]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * Ωmat * B := by rw [psdSqrt_mul_self hΩ]
  have hnum : (sutvaBlockify B)ᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * sutvaBlockify B =
      Bᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * B := by
    calc (sutvaBlockify B)ᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * sutvaBlockify B
      _ = ((sutvaBlockify B)ᵀ * psdSqrt Ωmat) * M * (psdSqrt Ωmat * sutvaBlockify B) := by
        simp only [Matrix.mul_assoc]
      _ = Bᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * B := by rw [hXt, hX]; simp only [Matrix.mul_assoc]
  rw [netTraceObj_def, netTraceObj_def, hgram, hnum]

private lemma trace_psdPinv_mul_self_rankOne_two {r : Fin 2 → ℝ} (hr : r ≠ 0) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ r i * r j
    (psdPinv G * G).trace = 1 := by
  intro G
  let β : ℝ := r 0 ^ 2 + r 1 ^ 2
  have hβ_pos : 0 < β := by
    have hne : r 0 ≠ 0 ∨ r 1 ≠ 0 := by
      by_contra h; push Not at h; exact hr (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have hGG : G * G = β • G := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [G, β, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hGsymm : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [G, Matrix.transpose_apply, Matrix.of_apply]; ring
  have hMP : Matrix.IsMoorePenroseInverse G ((β ^ 2)⁻¹ • G) := by
    rw [Matrix.isMoorePenroseInverse_iff]
    have hGP : G * ((β ^ 2)⁻¹ • G) = β⁻¹ • G := by
      rw [Matrix.mul_smul, hGG, smul_smul]; congr 1; field_simp [hβ_pos.ne']
    have hPG : ((β ^ 2)⁻¹ • G) * G = β⁻¹ • G := by
      rw [Matrix.smul_mul, hGG, smul_smul]; congr 1; field_simp [hβ_pos.ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hGP, Matrix.smul_mul, hGG, smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
    · rw [hPG, Matrix.mul_smul, Matrix.smul_mul, hGG, smul_smul, smul_smul]
      congr 1; field_simp [hβ_pos.ne']
    · rw [hGP, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hGsymm.eq]
    · rw [hPG, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hGsymm.eq]
  have hpinv : psdPinv G = (β ^ 2)⁻¹ • G := by
    rw [psdPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse]; exact hMP
  rw [hpinv, Matrix.smul_mul, hGG, smul_smul, Matrix.trace_smul, Matrix.trace, Fin.sum_univ_two]
  simp only [G, Matrix.diag_apply, Matrix.of_apply, smul_eq_mul, ← sq]
  change (β ^ 2)⁻¹ * β * β = 1
  field_simp [hβ_pos.ne']

/-- Congruence invariance of `(psdPinv (Cᵀ * diag(a₀, a₁) * C) * (Cᵀ * N₀ * C)).trace` under any
invertible `2 × 2` matrix `C` across all rank regimes of `diag(a₀, a₁)`. -/
theorem trace_psdPinv_congr_diag_two {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    {N₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hz₀ : a₀ = 0 → ∀ j, N₀ 0 j = 0 ∧ N₀ j 0 = 0)
    (hz₁ : a₁ = 0 → ∀ j, N₀ 1 j = 0 ∧ N₀ j 1 = 0)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : IsUnit C) :
    (psdPinv (Cᵀ * Matrix.diagonal ![a₀, a₁] * C) * (Cᵀ * N₀ * C)).trace =
      (if a₀ = 0 then 0 else N₀ 0 0 / a₀) + (if a₁ = 0 then 0 else N₀ 1 1 / a₁) := by
  have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC_det
  have hCinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_det
  have hCtCinv : Cᵀ * (Cᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Cᵀ (by simpa using hC_det)
  have hCinvCt : (Cᵀ)⁻¹ * Cᵀ = 1 := Matrix.nonsing_inv_mul Cᵀ (by simpa using hC_det)
  by_cases h0 : a₀ = 0 <;> by_cases h1 : a₁ = 0
  · have hN0 : N₀ = 0 := by
      ext r s; fin_cases r <;> fin_cases s
      · exact (hz₀ h0 0).1
      · exact (hz₀ h0 1).1
      · exact (hz₁ h1 0).1
      · exact (hz₁ h1 1).1
    rw [hN0]; simp [h0, h1]
  · have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm h1)
    let r : Fin 2 → ℝ := fun j ↦ Real.sqrt a₁ * C 1 j
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ r i * r j
    have hgram : Cᵀ * Matrix.diagonal ![a₀, a₁] * C = G := by
      rw [h0]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, zero_add,
        G, Matrix.of_apply, r]
      calc C 1 i * a₁ * C 1 j
        _ = C 1 i * (Real.sqrt a₁ * Real.sqrt a₁) * C 1 j := by rw [Real.mul_self_sqrt ha₁]
        _ = Real.sqrt a₁ * C 1 i * (Real.sqrt a₁ * C 1 j) := by ring
    have hN_eq : N₀ = (N₀ 1 1 / a₁) • Matrix.diagonal ![a₀, a₁] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [(hz₀ h0 0).1, h0]
      · simp [(hz₀ h0 1).1]
      · simp [(hz₀ h0 1).2]
      · simp [div_mul_cancel₀ _ h1]
    have hnum : Cᵀ * N₀ * C = (N₀ 1 1 / a₁) • G := by
      conv_lhs => rw [hN_eq]
      rw [Matrix.mul_smul, Matrix.smul_mul, hgram]
    have hr_ne : r ≠ 0 := fun hr0 ↦ by
      have hs_ne : Real.sqrt a₁ ≠ 0 := (Real.sqrt_pos.mpr ha₁_pos).ne'
      have hc0 : C 1 0 = 0 := (mul_eq_zero.mp (congrFun hr0 0)).resolve_left hs_ne
      have hc1 : C 1 1 = 0 := (mul_eq_zero.mp (congrFun hr0 1)).resolve_left hs_ne
      have h11 : (C * C⁻¹) 1 1 = 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [hc0, hc1]
      simp [hCCinv] at h11
    rw [hgram, hnum, Matrix.mul_smul, Matrix.trace_smul,
      trace_psdPinv_mul_self_rankOne_two hr_ne]
    simp [h0, h1]
  · have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm h0)
    let r : Fin 2 → ℝ := fun j ↦ Real.sqrt a₀ * C 0 j
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ r i * r j
    have hgram : Cᵀ * Matrix.diagonal ![a₀, a₁] * C = G := by
      rw [h1]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero,
        G, Matrix.of_apply, r]
      calc C 0 i * a₀ * C 0 j
        _ = C 0 i * (Real.sqrt a₀ * Real.sqrt a₀) * C 0 j := by rw [Real.mul_self_sqrt ha₀]
        _ = Real.sqrt a₀ * C 0 i * (Real.sqrt a₀ * C 0 j) := by ring
    have hN_eq : N₀ = (N₀ 0 0 / a₀) • Matrix.diagonal ![a₀, a₁] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [div_mul_cancel₀ _ h0]
      · simp [(hz₁ h1 0).2]
      · simp [(hz₁ h1 0).1]
      · simp [(hz₁ h1 1).1, h1]
    have hnum : Cᵀ * N₀ * C = (N₀ 0 0 / a₀) • G := by
      conv_lhs => rw [hN_eq]
      rw [Matrix.mul_smul, Matrix.smul_mul, hgram]
    have hr_ne : r ≠ 0 := fun hr0 ↦ by
      have hs_ne : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha₀_pos).ne'
      have hc0 : C 0 0 = 0 := (mul_eq_zero.mp (congrFun hr0 0)).resolve_left hs_ne
      have hc1 : C 0 1 = 0 := (mul_eq_zero.mp (congrFun hr0 1)).resolve_left hs_ne
      have h00 : (C * C⁻¹) 0 0 = 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [hc0, hc1]
      simp [hCCinv] at h00
    rw [hgram, hnum, Matrix.mul_smul, Matrix.trace_smul,
      trace_psdPinv_mul_self_rankOne_two hr_ne]
    simp [h0, h1]
  · let D := Matrix.diagonal ![a₀, a₁]
    let Dinv := Matrix.diagonal ![a₀⁻¹, a₁⁻¹]
    have hDD : D * Dinv = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [D, Dinv, mul_inv_cancel₀ h0, mul_inv_cancel₀ h1]
    have hDinvD : Dinv * D = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [D, Dinv, inv_mul_cancel₀ h0, inv_mul_cancel₀ h1]
    let G := Cᵀ * D * C
    let Ginv := C⁻¹ * Dinv * (Cᵀ)⁻¹
    have hGGinv : G * Ginv = 1 := by
      calc (Cᵀ * D * C) * (C⁻¹ * Dinv * (Cᵀ)⁻¹)
        _ = Cᵀ * (D * (C * C⁻¹) * Dinv) * (Cᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hCCinv, Matrix.mul_one, hDD, Matrix.mul_one, hCtCinv]
    have hGinvG : Ginv * G = 1 := by
      calc (C⁻¹ * Dinv * (Cᵀ)⁻¹) * (Cᵀ * D * C)
        _ = C⁻¹ * (Dinv * ((Cᵀ)⁻¹ * Cᵀ) * D) * C := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hCinvCt, Matrix.mul_one, hDinvD, Matrix.mul_one, hCinvC]
    have hunitG : IsUnit G := ⟨⟨G, Ginv, hGGinv, hGinvG⟩, rfl⟩
    have hpinv : psdPinv G = Ginv := by
      rw [psdPinv_def, Matrix.IsUnit.pinv_eq_inv hunitG]
      exact Matrix.inv_eq_right_inv hGGinv
    change (psdPinv G * (Cᵀ * N₀ * C)).trace = _
    rw [hpinv]
    calc (C⁻¹ * Dinv * (Cᵀ)⁻¹ * (Cᵀ * N₀ * C)).trace
      _ = (C⁻¹ * (Dinv * ((Cᵀ)⁻¹ * Cᵀ) * N₀ * C)).trace := by simp only [Matrix.mul_assoc]
      _ = (Dinv * N₀ * (C * C⁻¹)).trace := by
        rw [hCinvCt, Matrix.mul_one, Matrix.trace_mul_comm C⁻¹, Matrix.mul_assoc]
      _ = (if a₀ = 0 then 0 else N₀ 0 0 / a₀) + (if a₁ = 0 then 0 else N₀ 1 1 / a₁) := by
        rw [hCCinv, Matrix.mul_one, Matrix.trace, Fin.sum_univ_two]
        simp [Dinv, h0, h1, div_eq_inv_mul]

/-- Unconditional attainment of `λ₁(M) + λ₂(M)` on `Fin N` (`2 ≤ N`) by the two-column
eigenvector basis `psdInvSqrt Ωmat * [u₁(M), u₂(M)] * C` for any invertible `2 × 2` matrix `C`,
valid across all eigenvalue multiplicity and rank-deficiency regimes of `M` and `Ωmat`. -/
theorem netTraceObj_psdInvSqrt_sortedEigenvector_two_eq {N : ℕ} (hN : 2 ≤ N)
    {Ωmat E M : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ωmat.PosSemidef) (hE : E.IsSymm)
    (hM_eq : M = psdSqrt Ωmat * E * psdSqrt Ωmat) (hM : M.PosSemidef)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : IsUnit C) :
    let U₂ : Matrix (Fin N) (Fin 2) ℝ :=
      Matrix.of fun k r ↦ sortedEigenvector M ⟨r.1, by omega⟩ k
    netTraceObj Ωmat M (psdInvSqrt Ωmat * U₂ * C) =
      sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩ := by
  intro U₂
  let idx0 : Fin N := ⟨0, by omega⟩
  let idx1 : Fin N := ⟨1, by omega⟩
  let lam0 := sortedEigenvalue M idx0
  let lam1 := sortedEigenvalue M idx1
  have hMsymm : M.IsSymm := hM_eq ▸ isSymm_psdSqrt_mul_mul_psdSqrt Ωmat hE
  have hΩsymm : Ωmat.IsSymm := by
    rw [Matrix.IsSymm]; simpa [Matrix.IsHermitian] using hΩ.isHermitian
  let B₀ := psdInvSqrt Ωmat * U₂ * C
  let W₂ := psdRangeProj Ωmat * U₂
  have hX_eq : psdSqrt Ωmat * B₀ = W₂ * C := by
    calc psdSqrt Ωmat * (psdInvSqrt Ωmat * U₂ * C)
      _ = (psdSqrt Ωmat * psdInvSqrt Ωmat * U₂) * C := by simp only [Matrix.mul_assoc]
      _ = W₂ * C := by rw [← psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hΩ]
  have hgram : B₀ᵀ * Ωmat * B₀ = Cᵀ * (W₂ᵀ * W₂) * C := by
    calc B₀ᵀ * Ωmat * B₀
      _ = B₀ᵀ * (psdSqrt Ωmat * psdSqrt Ωmat) * B₀ := by rw [psdSqrt_mul_self hΩ]
      _ = (psdSqrt Ωmat * B₀)ᵀ * (psdSqrt Ωmat * B₀) := by
        simp only [Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq, Matrix.mul_assoc]
      _ = Cᵀ * (W₂ᵀ * W₂) * C := by rw [hX_eq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hPM : (psdRangeProj Ωmat)ᵀ * M * psdRangeProj Ωmat = M := by
    rw [(isSymm_psdRangeProj hΩsymm).eq, hM_eq]
    calc psdRangeProj Ωmat * (psdSqrt Ωmat * E * psdSqrt Ωmat) * psdRangeProj Ωmat
      _ = (psdRangeProj Ωmat * psdSqrt Ωmat) * E * (psdSqrt Ωmat * psdRangeProj Ωmat) := by
        simp only [Matrix.mul_assoc]
      _ = psdSqrt Ωmat * E * psdSqrt Ωmat := by
        rw [psdRangeProj_mul_psdSqrt hΩ, psdSqrt_mul_psdRangeProj hΩ]
  have hU₂M : U₂ᵀ * M * U₂ = Matrix.diagonal ![lam0, lam1] := by
    ext r s
    have hcol : (U₂ᵀ * M * U₂) r s =
        dotProduct (sortedEigenvector M ⟨r.1, by omega⟩)
          (M.mulVec (sortedEigenvector M ⟨s.1, by omega⟩)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
        Matrix.mulVec, U₂, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcol, mulVec_sortedEigenvector hMsymm, dotProduct_smul, smul_eq_mul,
      dotProduct_sortedEigenvector hMsymm]
    fin_cases r <;> fin_cases s <;> simp [lam0, lam1, idx0, idx1]
  have hnum : B₀ᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * B₀ =
      Cᵀ * Matrix.diagonal ![lam0, lam1] * C := by
    calc B₀ᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * B₀
      _ = (psdSqrt Ωmat * B₀)ᵀ * M * (psdSqrt Ωmat * B₀) := by
        simp only [Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq, Matrix.mul_assoc]
      _ = Cᵀ * (U₂ᵀ * ((psdRangeProj Ωmat)ᵀ * M * psdRangeProj Ωmat) * U₂) * C := by
        rw [hX_eq]; simp only [W₂, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Cᵀ * Matrix.diagonal ![lam0, lam1] * C := by rw [hPM, hU₂M]
  rw [netTraceObj_def, hgram, hnum]
  by_cases h0 : 0 < lam0
  · have hpos0 : 0 < sortedEigenvalue (psdSqrt Ωmat * E * psdSqrt Ωmat) idx0 := by rwa [← hM_eq]
    have hw0 : ∀ k, W₂ k 0 = sortedEigenvector M idx0 k := fun k ↦ by
      have hfix := psdRangeProj_mulVec_sortedEigenvector_of_pos hΩ hE hpos0
      simpa only [W₂, U₂, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, idx0,
        Fin.val_zero, ← hM_eq] using congrFun hfix k
    let w₁ : Fin N → ℝ := fun k ↦ W₂ k 1
    let a₁ : ℝ := dotProduct w₁ w₁
    have ha₁_nn : 0 ≤ a₁ := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (w₁ k)
    have horth : dotProduct (sortedEigenvector M idx0) w₁ = 0 := by
      have hw₁_eq : w₁ = (psdRangeProj Ωmat).mulVec (sortedEigenvector M idx1) := funext fun k ↦
        by simp [w₁, W₂, U₂, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, idx1]
      have hfix0 := psdRangeProj_mulVec_sortedEigenvector_of_pos hΩ hE hpos0
      simp only [← hM_eq] at hfix0
      rw [hw₁_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (isSymm_psdRangeProj hΩsymm).eq, hfix0]
      exact dotProduct_sortedEigenvector_of_ne hMsymm (by simp [idx0, idx1])
    have hWtW : W₂ᵀ * W₂ = Matrix.diagonal ![1, a₁] := by
      ext r s
      have hent : (W₂ᵀ * W₂) r s = dotProduct (fun k ↦ W₂ k r) (fun k ↦ W₂ k s) := rfl
      rw [hent]
      fin_cases r <;> fin_cases s
      · simp only [Fin.zero_eta, hw0]; exact dotProduct_sortedEigenvector_self hMsymm idx0
      · simp only [Fin.zero_eta, Fin.mk_one, hw0]; exact horth
      · simp only [Fin.mk_one, Fin.zero_eta, hw0, dotProduct_comm]; exact horth
      · rfl
    have hz₁ : a₁ = 0 → ∀ j, (Matrix.diagonal ![lam0, lam1]) 1 j = 0 ∧
        (Matrix.diagonal ![lam0, lam1]) j 1 = 0 := fun ha₁0 j ↦ by
      have hlam1_le : lam1 ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hpos1 : 0 < sortedEigenvalue (psdSqrt Ωmat * E * psdSqrt Ωmat) idx1 := by
          rwa [← hM_eq]
        have hw1 : ∀ k, w₁ k = sortedEigenvector M idx1 k := fun k ↦ by
          have hfix := psdRangeProj_mulVec_sortedEigenvector_of_pos hΩ hE hpos1
          simpa only [w₁, W₂, U₂, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
            idx1, Fin.val_one, ← hM_eq] using congrFun hfix k
        have h1 : a₁ = 1 := by
          simp only [a₁, show w₁ = sortedEigenvector M idx1 from funext hw1]
          exact dotProduct_sortedEigenvector_self hMsymm idx1
        linarith
      have hlam1_0 : lam1 = 0 :=
        le_antisymm hlam1_le (sortedEigenvalue_nonneg_of_posSemidef hM idx1)
      fin_cases j <;> simp [hlam1_0]
    rw [hWtW, trace_psdPinv_congr_diag_two zero_le_one ha₁_nn
      (fun h10 ↦ (one_ne_zero h10).elim) hz₁ hC]
    by_cases ha₁0 : a₁ = 0
    · have hlam1_0 : lam1 = 0 := by simpa using (hz₁ ha₁0 1).1
      simp [ha₁0, hlam1_0, lam0, lam1, idx0, idx1]
    · have hw1_pos : 0 < lam1 → a₁ = 1 := fun hpos ↦ by
        have hpos1 : 0 < sortedEigenvalue (psdSqrt Ωmat * E * psdSqrt Ωmat) idx1 := by
          rwa [← hM_eq]
        have hw1 : w₁ = sortedEigenvector M idx1 := funext fun k ↦ by
          have hfix := psdRangeProj_mulVec_sortedEigenvector_of_pos hΩ hE hpos1
          simpa only [w₁, W₂, U₂, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
            idx1, Fin.val_one, ← hM_eq] using congrFun hfix k
        rw [show a₁ = dotProduct w₁ w₁ from rfl, hw1]
        exact dotProduct_sortedEigenvector_self hMsymm idx1
      by_cases h1pos : 0 < lam1
      · simp [hw1_pos h1pos, lam0, lam1, idx0, idx1]
      · have hlam1_0 : lam1 = 0 :=
          le_antisymm (not_lt.mp h1pos) (sortedEigenvalue_nonneg_of_posSemidef hM idx1)
        simp [ha₁0, hlam1_0, lam0, lam1, idx0, idx1]
  · have hlam0_0 : lam0 = 0 :=
      le_antisymm (not_lt.mp h0) (sortedEigenvalue_nonneg_of_posSemidef hM idx0)
    have hlam1_0 : lam1 = 0 := le_antisymm
      ((sortedEigenvalue_antitone hMsymm (Fin.mk_le_mk.mpr (by omega))).trans_eq hlam0_0)
      (sortedEigenvalue_nonneg_of_posSemidef hM idx1)
    have hdiag0 : Matrix.diagonal ![lam0, lam1] = 0 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [hlam0_0, hlam1_0]
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
    simp only [lam0, lam1, idx0, idx1] at hlam0_0 hlam1_0
    rw [hlam0_0, hlam1_0, add_zero]

/-- Unconditional attainment of `λ₁(M) + λ₂(M)` by the unconstrained `2n × 2` eigenvector matrix
`B° = psdInvSqrt Ωmat * [u₁(M), u₂(M)] * C` (`0 < n`, `IsUnit C`). -/
theorem netTraceObj_psdInvSqrt_sortedEigenvector_mul_eq {n : ℕ} (hn : 0 < n)
    {Ωmat E M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΩ : Ωmat.PosSemidef) (hE : E.IsSymm)
    (hM_eq : M = psdSqrt Ωmat * E * psdSqrt Ωmat) (hM : M.PosSemidef)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : IsUnit C) :
    let U₂ : Matrix (Fin (2 * n)) (Fin 2) ℝ :=
      Matrix.of fun k r ↦ sortedEigenvector M ⟨r.1, by omega⟩ k
    netTraceObj Ωmat M (psdInvSqrt Ωmat * U₂ * C) =
      sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩ := by
  exact netTraceObj_psdInvSqrt_sortedEigenvector_two_eq (by omega) hΩ hE hM_eq hM hC

/-- Under SUTVA (`sutvaExposure`, `d₁ = true`, `d₀ = false`) and i.i.d. potential outcomes, the
closed-form blockified basis `B* = sutvaBlockify (psdInvSqrt Ωmat * [u₁(M), u₂(M)] * C)` (for any
invertible `2 × 2` matrix `C`) satisfies `IsNetBlockDiag B*`, solves the constrained Ky Fan
problem with `netTraceObj Ωmat M B* = λ₁(M) + λ₂(M)`, and achieves expected variance reduction
`(λ₁(M) + λ₂(M)) / n^2`. -/
theorem sutva_special_case_optimality {Ω ΩY : Type*} {n : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace ΩY]
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    {W : Fin n → Ω → Bool} (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (h₁ : ∀ i, 0 < netProb₁ P W sutvaExposure (fun _ ↦ true) i)
    (h₀ : ∀ i, 0 < netProb₀ P W sutvaExposure (fun _ ↦ false) i)
    {Y : Fin n → ΩY → ℝ × ℝ} (hmeasY : ∀ i, Measurable (Y i)) (hindepY : iIndepFun Y PY)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) 2 PY)
    (hmem2 : MemLp (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) 2 PY)
    {Yfull : ΩY → Fin n → (Fin n → Bool) → ℝ}
    (hout : ∀ ωY, HasExposureOutcomes sutvaExposure (Yfull ωY) (fun _ ↦ true) (fun _ ↦ false)
      (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2))
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : IsUnit C) :
    let μ₁ := ∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY
    let μ₀ := ∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY
    let σ₁_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) PY
    let σ₀_sq := variance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
    let σ₁₀ := covariance (fun ωY ↦ (Y ⟨0, hn⟩ ωY).1) (fun ωY ↦ (Y ⟨0, hn⟩ ωY).2) PY
    let Ωmat := netOmega P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    let PiMat := netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
    let M := netM Ωmat PiMat μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀
    let U₂ : Matrix (Fin (2 * n)) (Fin 2) ℝ :=
      Matrix.of fun k r ↦ sortedEigenvector M ⟨r.1, by omega⟩ k
    let B_circ := psdInvSqrt Ωmat * U₂ * C
    let a₁_star : Fin n → ℝ := fun i ↦ B_circ (netFirstIdx i) 0 - B_circ (netSecondIdx i) 0
    let a₀_star : Fin n → ℝ := fun i ↦ B_circ (netSecondIdx i) 1 - B_circ (netFirstIdx i) 1
    let B_star := sutvaBlockify B_circ
    IsNetBlockDiag B_star ∧
      netTraceObj Ωmat M B_star =
        sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩ ∧
      ∫ ωY, (variance (netHT P W (Yfull ωY) sutvaExposure (fun _ ↦ true) (fun _ ↦ false)) P -
          variance (netCV P W (Yfull ωY) sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
            a₁_star a₀_star (netOptGamma P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
              (fun i ↦ (Y i ωY).1) (fun i ↦ (Y i ωY).2) a₁_star a₀_star)) P) ∂PY =
        (sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩) / (n : ℝ) ^ 2 := by
  intro μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ Ωmat PiMat M U₂ B_circ a₁_star a₀_star B_star
  have hΩ : Ωmat.PosSemidef :=
    posSemidef_netOmega (P := P) hW sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
  have hPi : (PiMat⁻¹).IsSymm := by
    rw [Matrix.IsSymm, show PiMat = netPiMatrix P W sutvaExposure (fun _ ↦ true) (fun _ ↦ false)
      from rfl, inv_netPiMatrix (fun i ↦ (h₁ i).ne') (fun i ↦ (h₀ i).ne'),
      Matrix.diagonal_transpose]
  let E := PiMat⁻¹ * netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀ * PiMat⁻¹
  have hE : E.IsSymm := by
    rw [Matrix.IsSymm]
    simp only [E, Matrix.transpose_mul, hPi.eq,
      (isSymm_netOutcomeSecondMoment μ₁ μ₀ σ₁_sq σ₀_sq σ₁₀).eq, Matrix.mul_assoc]
  have hM_eq : M = psdSqrt Ωmat * E * psdSqrt Ωmat := by
    dsimp only [M, E]; rw [netM_def]; simp only [Matrix.mul_assoc]
  have hM : M.PosSemidef := posSemidef_netM Ωmat hPi (variance_nonneg _ PY) (variance_nonneg _ PY)
    (sq_covariance_le_variance_mul_variance hmem1 hmem2)
  have htr_star : netTraceObj Ωmat M B_star =
      sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩ := by
    dsimp only [B_star, B_circ]
    rw [netTraceObj_sutvaExposure_sutvaBlockify hW M B_circ]
    exact netTraceObj_psdInvSqrt_sortedEigenvector_mul_eq hn hΩ hE hM_eq hM hC
  refine ⟨isNetBlockDiag_sutvaBlockify B_circ, htr_star, ?_⟩
  rw [expected_variance_reduction_eq_netTraceObj hn hW h₁ h₀ hmeasY hindepY hidentY
    hmem1 hmem2 hout a₁_star a₀_star]
  change (1 / (n : ℝ) ^ 2) * netTraceObj Ωmat M B_star = _
  rw [htr_star, one_div_mul_eq_div]

end SUTVASpecialCase

/-! ### 4. IPW Basis and Connections to the Hajek Estimator (Section 3.5, Corollary 3) -/

section HajekConnections

variable {Ω : Type*} {n : ℕ} {Δ : Fin n → Type*} [MeasurableSpace Ω]

/-- Inverse-probability-weighted control variate basis $a_i(1) = 1 / \Pr_P(\mathcal{E}_i(1))$. -/
noncomputable def netIPWBasis₁ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ : ∀ i, Δ i) (i : Fin n) : ℝ :=
  1 / netProb₁ P W f d₁ i
/-- Definitional unfolding of `netIPWBasis₁`. -/
theorem netIPWBasis₁_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ : ∀ i, Δ i) :
    netIPWBasis₁ P W f d₁ = fun i ↦ 1 / netProb₁ P W f d₁ i := by rfl
@[simp, grind =] theorem netIPWBasis₁_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ : ∀ i, Δ i) (i : Fin n) :
    netIPWBasis₁ P W f d₁ i = 1 / netProb₁ P W f d₁ i := by rfl

/-- Inverse-probability-weighted control variate basis $a_i(0) = -1 / \Pr_P(\mathcal{E}_i(0))$. -/
noncomputable def netIPWBasis₀ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₀ : ∀ i, Δ i) (i : Fin n) : ℝ :=
  -1 / netProb₀ P W f d₀ i
/-- Definitional unfolding of `netIPWBasis₀`. -/
theorem netIPWBasis₀_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₀ : ∀ i, Δ i) :
    netIPWBasis₀ P W f d₀ = fun i ↦ -1 / netProb₀ P W f d₀ i := by rfl
@[simp, grind =] theorem netIPWBasis₀_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₀ : ∀ i, Δ i) (i : Fin n) :
    netIPWBasis₀ P W f d₀ i = -1 / netProb₀ P W f d₀ i := by rfl

section DecidableExposure
variable [∀ i, DecidableEq (Δ i)]

/-- Under constant potential outcomes `Y₁ = fun _ ↦ y₁` and `Y₀ = fun _ ↦ y₀`, the IPW basis
`(netIPWBasis₁, netIPWBasis₀)` reduces `variance (netCV ... (netOptGamma ...)) P` to `0`. -/
theorem variance_netCV_netIPWBasis_const_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    {Yfull : Fin n → (Fin n → Bool) → ℝ} {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {d₁ d₀ : ∀ i, Δ i} {y₁ y₀ : ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ (fun _ ↦ y₁) (fun _ ↦ y₀))
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i) :
    variance (netCV P W Yfull f d₁ d₀ (netIPWBasis₁ P W f d₁) (netIPWBasis₀ P W f d₀)
      (netOptGamma P W f d₁ d₀ (fun _ ↦ y₁) (fun _ ↦ y₀)
        (netIPWBasis₁ P W f d₁) (netIPWBasis₀ P W f d₀))) P = 0 := by
  have hconst : netCV P W Yfull f d₁ d₀ (netIPWBasis₁ P W f d₁) (netIPWBasis₀ P W f d₀)
      ![y₁, y₀] = fun _ ↦
        y₁ * ((1 / (n : ℝ)) * ∑ i : Fin n, netIPWBasis₁ P W f d₁ i * netProb₁ P W f d₁ i) +
          y₀ * ((1 / (n : ℝ)) * ∑ i : Fin n, netIPWBasis₀ P W f d₀ i * netProb₀ P W f d₀ i) := by
    ext ω
    rw [hasExposureOutcomes_iff] at hout
    rw [netCV_apply, netHT_apply, netBasisCV₁_apply, netBasisCV₀_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      netObs_mul_boolIndicator_netExpBool hout.1, netObs_mul_boolIndicator_netExpBool hout.2,
      netIPWBasis₁_apply, netIPWBasis₀_apply]
    have hsum : ∑ i : Fin n,
        (y₁ * boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i -
          y₀ * boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i) =
      y₁ * (∑ i : Fin n, 1 / netProb₁ P W f d₁ i * boolIndicator (netExpBool W f d₁) i ω) +
        y₀ * ∑ i : Fin n, -1 / netProb₀ P W f d₀ i * boolIndicator (netExpBool W f d₀) i ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  have hle := variance_netCV_netOptGamma_le hW hout h₁ h₀
    (netIPWBasis₁ P W f d₁) (netIPWBasis₀ P W f d₀) ![y₁, y₀]
  rw [hconst, variance_const_eq_zero] at hle
  exact le_antisymm hle (variance_nonneg _ P)

/-- Global variance optimality of `(netIPWBasis₁, netIPWBasis₀)` for noiseless constant potential
outcomes `Y₁ = fun _ ↦ y₁` and `Y₀ = fun _ ↦ y₀`. -/
theorem noiseless_outcomes_netIPWBasis_optimal {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    {Yfull : Fin n → (Fin n → Bool) → ℝ} {f : (i : Fin n) → (Fin n → Bool) → Δ i}
    {d₁ d₀ : ∀ i, Δ i} {y₁ y₀ : ℝ}
    (hout : HasExposureOutcomes f Yfull d₁ d₀ (fun _ ↦ y₁) (fun _ ↦ y₀))
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i)
    (a₁ a₀ : Fin n → ℝ) :
    variance (netCV P W Yfull f d₁ d₀ (netIPWBasis₁ P W f d₁) (netIPWBasis₀ P W f d₀)
      (netOptGamma P W f d₁ d₀ (fun _ ↦ y₁) (fun _ ↦ y₀)
        (netIPWBasis₁ P W f d₁) (netIPWBasis₀ P W f d₀))) P ≤
      variance (netCV P W Yfull f d₁ d₀ a₁ a₀
        (netOptGamma P W f d₁ d₀ (fun _ ↦ y₁) (fun _ ↦ y₀) a₁ a₀)) P := by
  rw [variance_netCV_netIPWBasis_const_eq_zero hW hout h₁ h₀]
  exact variance_nonneg _ P

/-- Inverse-probability-weighted sample-size normalizer
$\widehat{1}(\delta_1) = \frac{1}{n} \sum_i \mathbb{I}\{\mathcal{E}_i(1)\} /
\Pr_P(\mathcal{E}_i(1))$ for exposure `d₁`. -/
noncomputable def netHatOne₁ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ : ∀ i, Δ i) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i
/-- Definitional unfolding of `netHatOne₁`. -/
theorem netHatOne₁_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ : ∀ i, Δ i) :
    netHatOne₁ P W f d₁ = fun ω ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i := by
  rfl
@[simp, grind =] theorem netHatOne₁_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₁ : ∀ i, Δ i) (ω : Ω) :
    netHatOne₁ P W f d₁ ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i := by
  rfl

/-- Inverse-probability-weighted sample-size normalizer
$\widehat{1}(\delta_0) = \frac{1}{n} \sum_i \mathbb{I}\{\mathcal{E}_i(0)\} /
\Pr_P(\mathcal{E}_i(0))$ for exposure `d₀`. -/
noncomputable def netHatOne₀ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₀ : ∀ i, Δ i) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i
/-- Definitional unfolding of `netHatOne₀`. -/
theorem netHatOne₀_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₀ : ∀ i, Δ i) :
    netHatOne₀ P W f d₀ = fun ω ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i := by
  rfl
@[simp, grind =] theorem netHatOne₀_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (f : (i : Fin n) → (Fin n → Bool) → Δ i) (d₀ : ∀ i, Δ i) (ω : Ω) :
    netHatOne₀ P W f d₀ ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i := by
  rfl

/-- Horvitz–Thompson mean estimator $\widehat{\mu}^{\mathrm{HT}}(\delta_1)$ under exposure `d₁`. -/
noncomputable def netHT₁ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ : ∀ i, Δ i) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    netObs W Yfull i ω * boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i
/-- Definitional unfolding of `netHT₁`. -/
theorem netHT₁_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ : ∀ i, Δ i) :
    netHT₁ P W Yfull f d₁ = fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
      netObs W Yfull i ω * boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i := by rfl
@[simp, grind =] theorem netHT₁_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ : ∀ i, Δ i) (ω : Ω) :
    netHT₁ P W Yfull f d₁ ω = (1 / (n : ℝ)) * ∑ i : Fin n,
      netObs W Yfull i ω * boolIndicator (netExpBool W f d₁) i ω / netProb₁ P W f d₁ i := by rfl

/-- Horvitz–Thompson mean estimator $\widehat{\mu}^{\mathrm{HT}}(\delta_0)$ under exposure `d₀`. -/
noncomputable def netHT₀ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₀ : ∀ i, Δ i) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    netObs W Yfull i ω * boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i
/-- Definitional unfolding of `netHT₀`. -/
theorem netHT₀_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₀ : ∀ i, Δ i) :
    netHT₀ P W Yfull f d₀ = fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
      netObs W Yfull i ω * boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i := by rfl
@[simp, grind =] theorem netHT₀_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₀ : ∀ i, Δ i) (ω : Ω) :
    netHT₀ P W Yfull f d₀ ω = (1 / (n : ℝ)) * ∑ i : Fin n,
      netObs W Yfull i ω * boolIndicator (netExpBool W f d₀) i ω / netProb₀ P W f d₀ i := by rfl

/-- Decomposition `netHT = netHT₁ - netHT₀`. -/
theorem netHT_eq_netHT₁_sub_netHT₀ (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (ω : Ω) :
    netHT P W Yfull f d₁ d₀ ω = netHT₁ P W Yfull f d₁ ω - netHT₀ P W Yfull f d₀ ω := by
  rw [netHT_apply, netHT₁_apply, netHT₀_apply, Finset.sum_sub_distrib, mul_sub]

/-- Network-interference Hajek estimator
$\widehat{\tau}^{\mathrm{Hajek}} = \widehat{\mu}^{\mathrm{HT}}(\delta_1) / \widehat{1}(\delta_1) -
\widehat{\mu}^{\mathrm{HT}}(\delta_0) / \widehat{1}(\delta_0)$. -/
noncomputable def netHajek (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (ω : Ω) : ℝ :=
  netHT₁ P W Yfull f d₁ ω / netHatOne₁ P W f d₁ ω -
    netHT₀ P W Yfull f d₀ ω / netHatOne₀ P W f d₀ ω
/-- Definitional unfolding of `netHajek`. -/
theorem netHajek_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) :
    netHajek P W Yfull f d₁ d₀ = fun ω ↦
      netHT₁ P W Yfull f d₁ ω / netHatOne₁ P W f d₁ ω -
        netHT₀ P W Yfull f d₀ ω / netHatOne₀ P W f d₀ ω := by rfl
@[simp, grind =] theorem netHajek_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (ω : Ω) :
    netHajek P W Yfull f d₁ d₀ ω =
      netHT₁ P W Yfull f d₁ ω / netHatOne₁ P W f d₁ ω -
        netHT₀ P W Yfull f d₀ ω / netHatOne₀ P W f d₀ ω := by rfl

/-- First-order Taylor approximation of `netHajek` around `netHatOne₁ ≈ 1` and `netHatOne₀ ≈ 1`. -/
noncomputable def netHajekFirstOrder (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (ω : Ω) : ℝ :=
  netHT P W Yfull f d₁ d₀ ω -
    netHT₁ P W Yfull f d₁ ω * (netHatOne₁ P W f d₁ ω - 1) +
    netHT₀ P W Yfull f d₀ ω * (netHatOne₀ P W f d₀ ω - 1)
/-- Definitional unfolding of `netHajekFirstOrder`. -/
theorem netHajekFirstOrder_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) :
    netHajekFirstOrder P W Yfull f d₁ d₀ = fun ω ↦
      netHT P W Yfull f d₁ d₀ ω -
        netHT₁ P W Yfull f d₁ ω * (netHatOne₁ P W f d₁ ω - 1) +
        netHT₀ P W Yfull f d₀ ω * (netHatOne₀ P W f d₀ ω - 1) := by rfl
@[simp, grind =] theorem netHajekFirstOrder_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (ω : Ω) :
    netHajekFirstOrder P W Yfull f d₁ d₀ ω =
      netHT P W Yfull f d₁ d₀ ω -
        netHT₁ P W Yfull f d₁ ω * (netHatOne₁ P W f d₁ ω - 1) +
        netHT₀ P W Yfull f d₀ ω * (netHatOne₀ P W f d₀ ω - 1) := by rfl

/-- Exact algebraic identity identifying `netHajekFirstOrder` with the control variate estimator
`netCV` using the IPW basis `(netIPWBasis₁, netIPWBasis₀)` and coefficients `![netHT₁, netHT₀]`. -/
theorem netHajekFirstOrder_eq_netCV_netIPWBasis {P : Measure Ω} {W : Fin n → Ω → Bool}
    (hn : 0 < n) (Yfull : Fin n → (Fin n → Bool) → ℝ)
    {f : (i : Fin n) → (Fin n → Bool) → Δ i} {d₁ d₀ : ∀ i, Δ i}
    (h₁ : ∀ i, 0 < netProb₁ P W f d₁ i) (h₀ : ∀ i, 0 < netProb₀ P W f d₀ i) (ω : Ω) :
    netHajekFirstOrder P W Yfull f d₁ d₀ ω =
      netCV P W Yfull f d₁ d₀ (netIPWBasis₁ P W f d₁) (netIPWBasis₀ P W f d₀)
        ![netHT₁ P W Yfull f d₁ ω, netHT₀ P W Yfull f d₀ ω] ω := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs₁ : (1 / (n : ℝ)) * ∑ i : Fin n, netIPWBasis₁ P W f d₁ i * netProb₁ P W f d₁ i = 1 := by
    have hterm : ∀ i : Fin n, netIPWBasis₁ P W f d₁ i * netProb₁ P W f d₁ i = 1 := fun i ↦ by
      rw [netIPWBasis₁_apply, one_div_mul_cancel (h₁ i).ne']
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_div_mul_cancel hn_ne]
  have hs₀ : (1 / (n : ℝ)) * ∑ i : Fin n, netIPWBasis₀ P W f d₀ i * netProb₀ P W f d₀ i = -1 := by
    have hterm : ∀ i : Fin n, netIPWBasis₀ P W f d₀ i * netProb₀ P W f d₀ i = -1 := fun i ↦ by
      rw [netIPWBasis₀_apply, div_mul_cancel₀ _ (h₀ i).ne']
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_ne]
  have hcv₁ : netBasisCV₁ W f d₁ (netIPWBasis₁ P W f d₁) ω = netHatOne₁ P W f d₁ ω := by
    rw [netBasisCV₁_apply, netHatOne₁_apply]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [netIPWBasis₁_apply]; ring)
  have hcv₀ : netBasisCV₀ W f d₀ (netIPWBasis₀ P W f d₀) ω = -netHatOne₀ P W f d₀ ω := by
    rw [netBasisCV₀_apply, netHatOne₀_apply, ← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [netIPWBasis₀_apply]; ring)
  rw [netCV_apply, hs₁, hs₀, hcv₁, hcv₀, netHajekFirstOrder_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Exact second-order remainder between `netHajek` and `netHajekFirstOrder` whenever
`netHatOne₁ ω ≠ 0` and `netHatOne₀ ω ≠ 0`. -/
theorem netHajek_sub_netHajekFirstOrder (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) {ω : Ω} (h1 : netHatOne₁ P W f d₁ ω ≠ 0) (h0 : netHatOne₀ P W f d₀ ω ≠ 0) :
    netHajek P W Yfull f d₁ d₀ ω - netHajekFirstOrder P W Yfull f d₁ d₀ ω =
      netHT₁ P W Yfull f d₁ ω * (netHatOne₁ P W f d₁ ω - 1) ^ 2 / netHatOne₁ P W f d₁ ω -
        netHT₀ P W Yfull f d₀ ω * (netHatOne₀ P W f d₀ ω - 1) ^ 2 / netHatOne₀ P W f d₀ ω := by
  rw [netHajek_apply, netHajekFirstOrder_apply, netHT_eq_netHT₁_sub_netHT₀]
  field_simp [h1, h0]; ring

end DecidableExposure
end HajekConnections

end Papers.arxiv_2608_15333
