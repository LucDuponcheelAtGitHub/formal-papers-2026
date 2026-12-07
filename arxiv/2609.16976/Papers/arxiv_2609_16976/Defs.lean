module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afrah Al-Harby, Ezzedine Mliki, "Exact
   finite-sample inference for multi-mixed fractional Brownian motion with drift",
   arXiv:2609.16976v1, https://arxiv.org/abs/2609.16976v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Model Specification, Observation Grid, Covariance Matrices, and Estimators

Standing model specification, equidistant grid and difference matrices, covariance matrices,
closed-form estimators, information scalars, and Gaussian log-likelihood objectives for the
drifted multi-mixed fractional Brownian motion `Z(t) = θ t + α ∑ r, B^{H_r}(t)`
(`arXiv:2609.16976`).

## Main declarations

* `Papers.arxiv_2609_16976.obsTime`, `obsTimeNN`, `obsTimeVec`, `obsTimeLp`, `obsUnitVec`,
  `designMatrix`, `cumSumMatrix`, `firstDiffMatrix`: equidistant observation grid and difference
  operators (`A` and `A⁻¹`).
* `Papers.arxiv_2609_16976.IsValidHurstVector`, `IsLongMemoryHurstVector`, `maxHurst`,
  `minHurst`: Hurst parameter regimes (`(0, 1)` and `(1/2, 1)`).
* `Papers.arxiv_2609_16976.IsMultiMixedFbmFamily`, `mmfbmProcess`, `driftedMmfbmProcess`,
  `gridSample`, `gridSampleLp`, `gridIncr`: multi-mixed fBm superposition and sampled vectors.
* `Papers.arxiv_2609_16976.mmfbmCovKernel`, `singleFbmCovMatrix`, `mmfbmCovMatrix`,
  `incrCovCoeff`, `incrCovMatrix`, `modelLaw`: covariance kernel, covariance matrices `Γ_{H_r}`,
  `Γ_H`, Toeplitz increment covariance `C_N`, and parametric multivariate Gaussian law.
* `Papers.arxiv_2609_16976.infoScalar`, `thetaVariance`, `thetaHat`, `alphaSqHat`,
  `alphaSqTilde`, `biasFactor`, `quadResidual`, `logLik`, `profileLogLik`: closed-form
  estimators, information scalars, and log-likelihood objectives.

## Source correspondence

* Assumption 2.1 (`manuscript.tex:254`): `IsLongMemoryHurstVector`,
  `IsMultiMixedFbmFamily`, `obsTime`, `driftedMmfbmProcess`.
* Remark 2.2 (`manuscript.tex:261`): `IsValidHurstVector` (`H_r ∈ (0, 1)`).
* Equations (2.1), (1.4), (1.3), (1.5), (2.2), (2.4), (2.5), (3.1), (3.2), (3.8)
  (`manuscript.tex:171–609`).

## Formalization notes

See `Papers/arxiv_2609_16976/README.md` (`## Formalization Notes`). Note that Theorem 3.1
(`manuscript.tex:394`) requires `2 ≤ N`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

/-! ### Equidistant grid, cumulative sum, and first-difference operators -/

section GridAndMatrices

/-- Equidistant observation time `t_k = k * h` as a real number (`t_0 = 0`). -/
noncomputable def obsTime (h : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * h

lemma obsTime_def (h : ℝ) (k : ℕ) : obsTime h k = (k : ℝ) * h := by rfl

@[simp]
lemma obsTime_apply (h : ℝ) (k : ℕ) : obsTime h k = (k : ℝ) * h := by rfl

/-- Equidistant observation time `t_k` coerced into `ℝ≥0` (using `max h 0`). -/
noncomputable def obsTimeNN (h : ℝ) (k : ℕ) : ℝ≥0 :=
  ⟨(k : ℝ) * max h 0, mul_nonneg (Nat.cast_nonneg k) (le_max_right h 0)⟩

lemma obsTimeNN_def (h : ℝ) (k : ℕ) :
    obsTimeNN h k = ⟨(k : ℝ) * max h 0, mul_nonneg (Nat.cast_nonneg k) (le_max_right h 0)⟩ := by
  rfl

@[simp]
lemma coe_obsTimeNN {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    (obsTimeNN h k : ℝ) = obsTime h k := by
  rw [obsTimeNN_def, obsTime_def]
  change (k : ℝ) * max h 0 = (k : ℝ) * h
  rw [max_eq_left hh]

@[simp]
lemma obsTimeNN_zero (h : ℝ) : obsTimeNN h 0 = 0 := by
  ext
  rw [obsTimeNN_def]
  change ((0 : ℕ) : ℝ) * max h 0 = 0
  simp

/-- Observation time vector `T = (t_1, ..., t_N)^T ∈ ℝ^N`. -/
noncomputable def obsTimeVec (h : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun i ↦ obsTime h (i.1 + 1)

lemma obsTimeVec_def (h : ℝ) (N : ℕ) :
    obsTimeVec h N = fun i ↦ obsTime h (i.1 + 1) := by rfl

@[simp]
lemma obsTimeVec_apply (h : ℝ) (N : ℕ) (i : Fin N) :
    obsTimeVec h N i = ((i.1 : ℝ) + 1) * h := by
  simp [obsTimeVec_def, obsTime_apply]

/-- Observation time vector `T` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def obsTimeLp (h : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (obsTimeVec h N)

lemma obsTimeLp_def (h : ℝ) (N : ℕ) :
    obsTimeLp h N = WithLp.toLp 2 (obsTimeVec h N) := by rfl

@[simp]
lemma obsTimeLp_apply (h : ℝ) (N : ℕ) (i : Fin N) :
    obsTimeLp h N i = obsTimeVec h N i := by rfl

/-- The all-ones vector `1 ∈ ℝ^N`. -/
def obsUnitVec (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ 1

lemma obsUnitVec_def (N : ℕ) : obsUnitVec N = fun _ ↦ 1 := by rfl

@[simp]
lemma obsUnitVec_apply (N : ℕ) (i : Fin N) : obsUnitVec N i = 1 := by rfl

/-- Single-column GLS design matrix `F ∈ ℝ^{N × 1}` whose single column is `T`. -/
noncomputable def designMatrix (h : ℝ) (N : ℕ) : Matrix (Fin N) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ obsTimeVec h N i

lemma designMatrix_def (h : ℝ) (N : ℕ) :
    designMatrix h N = Matrix.of fun i _ ↦ obsTimeVec h N i := by rfl

@[simp]
lemma designMatrix_apply (h : ℝ) (N : ℕ) (i : Fin N) (j : Fin 1) :
    designMatrix h N i j = obsTimeVec h N i := by rfl

/-- Lower-triangular cumulative sum matrix `A = (1_{j ≤ i})_{i,j=1}^N`. -/
def cumSumMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

lemma cumSumMatrix_def (N : ℕ) :
    cumSumMatrix N = Matrix.of fun i j ↦ if j ≤ i then 1 else 0 := by rfl

@[simp]
lemma cumSumMatrix_apply (N : ℕ) (i j : Fin N) :
    cumSumMatrix N i j = if j ≤ i then 1 else 0 := by rfl

/-- First-difference matrix `A⁻¹` with `1` on diagonal and `-1` on subdiagonal. -/
def firstDiffMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0

lemma firstDiffMatrix_def (N : ℕ) :
    firstDiffMatrix N =
      Matrix.of fun i j ↦ if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0 := by rfl

@[simp]
lemma firstDiffMatrix_apply (N : ℕ) (i j : Fin N) :
    firstDiffMatrix N i j = if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0 := by rfl

/-- `firstDiffMatrix N * cumSumMatrix N = 1`. -/
theorem firstDiffMatrix_mul_cumSumMatrix (N : ℕ) :
    firstDiffMatrix N * cumSumMatrix N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (k : Fin N) :
      firstDiffMatrix N i k * cumSumMatrix N k j =
        (if i = k then (if j ≤ i then (1 : ℝ) else 0) else 0) +
          (if i.1 = k.1 + 1 then (if j ≤ k then (-1 : ℝ) else 0) else 0) := by
    simp only [firstDiffMatrix_apply, cumSumMatrix_apply]
    by_cases hik : i = k
    · subst hik; simp
    · by_cases hpred : i.1 = k.1 + 1
      · simp [hik, hpred]
      · simp [hik, hpred]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin N, if i = k then (if j ≤ i then (1 : ℝ) else 0) else 0) =
      if j ≤ i then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · simp
  by_cases hi0 : i.1 = 0
  · have h2 : (∑ k : Fin N, if i.1 = k.1 + 1 then (if j ≤ k then (-1 : ℝ) else 0) else 0) =
        0 := Finset.sum_eq_zero fun k _ ↦ by simp [hi0]
    rw [h1, h2, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hnot : ¬ j ≤ i := fun hle ↦ hij (Fin.ext (by omega))
      simp [hij, hnot]
  · obtain ⟨p, hp⟩ : ∃ p : Fin N, i.1 = p.1 + 1 :=
      ⟨⟨i.1 - 1, by omega⟩, by simp; omega⟩
    have h2 : (∑ k : Fin N, if i.1 = k.1 + 1 then (if j ≤ k then (-1 : ℝ) else 0) else 0) =
        if j ≤ p then -1 else 0 := by
      rw [Finset.sum_eq_single p]
      · simp [hp]
      · intro k _ hkp
        have hne : i.1 ≠ k.1 + 1 := fun h ↦ hkp (Fin.ext (by omega))
        simp [hne]
      · simp
    rw [h1, h2]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ i ≤ p := by
        intro hle
        rw [Fin.le_def] at hle
        omega
      simp [hnot]
    · have hiff : j ≤ i ↔ j ≤ p := by
        simp only [Fin.le_def, Fin.ext_iff] at hij ⊢; omega
      by_cases hjp : j ≤ p
      · simp [hij, hiff.mpr hjp, hjp]
      · simp [hij, hiff.not.mpr hjp, hjp]

/-- `cumSumMatrix N * firstDiffMatrix N = 1`. -/
theorem cumSumMatrix_mul_firstDiffMatrix (N : ℕ) :
    cumSumMatrix N * firstDiffMatrix N = 1 :=
  mul_eq_one_comm.mp (firstDiffMatrix_mul_cumSumMatrix N)

/-- `(cumSumMatrix N)⁻¹ = firstDiffMatrix N`. -/
theorem inv_cumSumMatrix (N : ℕ) :
    (cumSumMatrix N)⁻¹ = firstDiffMatrix N :=
  Matrix.inv_eq_right_inv (cumSumMatrix_mul_firstDiffMatrix N)

/-- `IsUnit (cumSumMatrix N)`. -/
theorem isUnit_cumSumMatrix (N : ℕ) : IsUnit (cumSumMatrix N) :=
  ⟨⟨cumSumMatrix N, firstDiffMatrix N, cumSumMatrix_mul_firstDiffMatrix N,
    firstDiffMatrix_mul_cumSumMatrix N⟩, rfl⟩

/-- `A *ᵥ (h • 1) = T`. -/
theorem cumSumMatrix_mulVec_smul_unit (h : ℝ) (N : ℕ) :
    cumSumMatrix N *ᵥ (h • obsUnitVec N) = obsTimeVec h N := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [cumSumMatrix_apply, Pi.smul_apply, obsUnitVec_apply, smul_eq_mul, mul_one,
    ite_mul, one_mul, zero_mul, obsTimeVec_apply]
  have hsplit : (∑ j : Fin N, if j ≤ i then h else 0) =
      (Finset.univ.filter (fun j : Fin N ↦ j ≤ i)).card • h := by
    rw [← Finset.sum_filter, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun j : Fin N ↦ j ≤ i)).card = i.1 + 1 := by
    have heq : Finset.univ.filter (fun j : Fin N ↦ j ≤ i) = Finset.Iic i := by
      ext j; simp
    rw [heq, Fin.card_Iic]
  rw [hsplit, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- `A⁻¹ *ᵥ T = h • 1`. -/
theorem firstDiffMatrix_mulVec_obsTimeVec (h : ℝ) (N : ℕ) :
    firstDiffMatrix N *ᵥ obsTimeVec h N = h • obsUnitVec N := by
  rw [← cumSumMatrix_mulVec_smul_unit h N, Matrix.mulVec_mulVec,
    firstDiffMatrix_mul_cumSumMatrix, Matrix.one_mulVec]

/-- When `h ≠ 0` and `1 ≤ N`, `obsTimeVec h N ≠ 0`. -/
theorem obsTimeVec_ne_zero {h : ℝ} (hh : h ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    obsTimeVec h N ≠ 0 := by
  intro heq
  have h0 := congrFun heq ⟨0, hN⟩
  simp [obsTimeVec_apply, hh] at h0

/-- When `h ≠ 0` and `1 ≤ N`, `(designMatrix h N).mulVec` is injective. -/
theorem injective_designMatrix_mulVec {h : ℝ} (hh : h ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (designMatrix h N).mulVec := by
  intro u v huv
  ext j
  fin_cases j
  have h0 := congrFun huv ⟨0, hN⟩
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, designMatrix_apply, obsTimeVec_apply, Nat.cast_zero, zero_add,
    one_mul] at h0
  exact mul_right_cancel₀ hh (by simpa using h0)

end GridAndMatrices

/-! ### Hurst parameter regimes, multi-mixed fBm process, and covariance matrices -/

section ModelDefinitions

/-- Valid Hurst vector `H : Fin m → ℝ` with every `H_r ∈ (0, 1)` (Remark 2.2). -/
def IsValidHurstVector {m : ℕ} (H : Fin m → ℝ) : Prop :=
  ∀ r : Fin m, H r ∈ Set.Ioo (0 : ℝ) 1

lemma isValidHurstVector_def {m : ℕ} (H : Fin m → ℝ) :
    IsValidHurstVector H = ∀ r : Fin m, H r ∈ Set.Ioo (0 : ℝ) 1 := by rfl

@[simp]
lemma isValidHurstVector_iff {m : ℕ} {H : Fin m → ℝ} :
    IsValidHurstVector H ↔ ∀ r : Fin m, H r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [isValidHurstVector_def]

/-- Long-memory Hurst vector `H : Fin m → ℝ` with every `H_r ∈ (1/2, 1)` (Assumption 2.1). -/
def IsLongMemoryHurstVector {m : ℕ} (H : Fin m → ℝ) : Prop :=
  ∀ r : Fin m, H r ∈ Set.Ioo (1 / 2 : ℝ) 1

lemma isLongMemoryHurstVector_def {m : ℕ} (H : Fin m → ℝ) :
    IsLongMemoryHurstVector H = ∀ r : Fin m, H r ∈ Set.Ioo (1 / 2 : ℝ) 1 := by rfl

@[simp]
lemma isLongMemoryHurstVector_iff {m : ℕ} {H : Fin m → ℝ} :
    IsLongMemoryHurstVector H ↔ ∀ r : Fin m, H r ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  rw [isLongMemoryHurstVector_def]

lemma IsLongMemoryHurstVector.isValidHurstVector {m : ℕ} {H : Fin m → ℝ}
    (hH : IsLongMemoryHurstVector H) : IsValidHurstVector H := by
  rw [isLongMemoryHurstVector_iff] at hH
  rw [isValidHurstVector_iff]
  exact fun r ↦ ⟨by linarith [(hH r).1], (hH r).2⟩

/-- Largest Hurst parameter `H_max = max_r H_r` (returning `0` if `m = 0`). -/
noncomputable def maxHurst {m : ℕ} (H : Fin m → ℝ) : ℝ :=
  if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ H else 0

lemma maxHurst_def {m : ℕ} (H : Fin m → ℝ) :
    maxHurst H = if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ H else 0 := by
  rfl

/-- Smallest Hurst parameter `H_min = min_r H_r` (returning `0` if `m = 0`). -/
noncomputable def minHurst {m : ℕ} (H : Fin m → ℝ) : ℝ :=
  if hm : 0 < m then Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ H else 0

lemma minHurst_def {m : ℕ} (H : Fin m → ℝ) :
    minHurst H = if hm : 0 < m then Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ H else 0 := by
  rfl

lemma le_maxHurst {m : ℕ} (hm : 0 < m) (H : Fin m → ℝ) (r : Fin m) :
    H r ≤ maxHurst H := by
  rw [maxHurst_def, dite_eq_left_of_eq_true (eq_true hm)]
  exact Finset.le_sup' H (Finset.mem_univ r)

lemma exists_eq_maxHurst {m : ℕ} (hm : 0 < m) (H : Fin m → ℝ) :
    ∃ r : Fin m, H r = maxHurst H := by
  rw [maxHurst_def, dite_eq_left_of_eq_true (eq_true hm)]
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin m)))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩ H
  exact ⟨r, hr.symm⟩

lemma minHurst_le {m : ℕ} (hm : 0 < m) (H : Fin m → ℝ) (r : Fin m) :
    minHurst H ≤ H r := by
  rw [minHurst_def, dite_eq_left_of_eq_true (eq_true hm)]
  exact Finset.inf'_le H (Finset.mem_univ r)

lemma exists_eq_minHurst {m : ℕ} (hm : 0 < m) (H : Fin m → ℝ) :
    ∃ r : Fin m, H r = minHurst H := by
  rw [minHurst_def, dite_eq_left_of_eq_true (eq_true hm)]
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin m)))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩ H
  exact ⟨r, hr.symm⟩

lemma maxHurst_mem_Ioo {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) :
    maxHurst H ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨r, hr⟩ := exists_eq_maxHurst hm H
  rw [← hr]; exact hH r

lemma minHurst_mem_Ioo {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) :
    minHurst H ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨r, hr⟩ := exists_eq_minHurst hm H
  rw [← hr]; exact hH r

/-- Independent family of fractional Brownian motions `B^{H_1}, ..., B^{H_m}` on `(Ω, P)` with
coordinate-measurable components (`manuscript.tex:250`). -/
structure IsMultiMixedFbmFamily {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (H : Fin m → ℝ) (B : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ r t, Measurable (B r t)
  isFbm : ∀ r, IsFractionalBrownianMotion (H r) (B r) P
  indep : iIndepFun (fun r ω (t : ℝ≥0) ↦ B r t ω) P

lemma IsMultiMixedFbmFamily.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) : IsProbabilityMeasure P :=
  (hB.isFbm ⟨0, hm⟩).isProbabilityMeasure

/-- Multi-mixed fractional Brownian motion superposition `U(t) = ∑ r, B^{H_r}(t)` (Eq. (2.1)). -/
def mmfbmProcess {Ω : Type*} {m : ℕ} (B : Fin m → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ r : Fin m, B r t ω

lemma mmfbmProcess_def {Ω : Type*} {m : ℕ} (B : Fin m → ℝ≥0 → Ω → ℝ) :
    mmfbmProcess B = fun t ω ↦ ∑ r : Fin m, B r t ω := by rfl

@[simp]
lemma mmfbmProcess_apply {Ω : Type*} {m : ℕ} (B : Fin m → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    mmfbmProcess B t ω = ∑ r : Fin m, B r t ω := by rfl

/-- Drifted multi-mixed fractional Brownian motion `Z(t) = θ t + α U(t)` (Eq. (1.4)). -/
def driftedMmfbmProcess {Ω : Type*} {m : ℕ} (θ α : ℝ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  θ * (t : ℝ) + α * mmfbmProcess B t ω

lemma driftedMmfbmProcess_def {Ω : Type*} {m : ℕ} (θ α : ℝ) (B : Fin m → ℝ≥0 → Ω → ℝ) :
    driftedMmfbmProcess θ α B = fun (t : ℝ≥0) ω ↦ θ * (t : ℝ) + α * mmfbmProcess B t ω := by rfl

@[simp]
lemma driftedMmfbmProcess_apply {Ω : Type*} {m : ℕ} (θ α : ℝ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    driftedMmfbmProcess θ α B t ω = θ * (t : ℝ) + α * mmfbmProcess B t ω := by rfl

/-- Sample vector `(X(t_1), ..., X(t_N))^T ∈ ℝ^N` of a process `X : ℝ≥0 → Ω → ℝ`. -/
noncomputable def gridSample {Ω : Type*} (h : ℝ) (N : ℕ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : Fin N → ℝ :=
  fun i ↦ X (obsTimeNN h (i.1 + 1)) ω

lemma gridSample_def {Ω : Type*} (h : ℝ) (N : ℕ) (X : ℝ≥0 → Ω → ℝ) :
    gridSample h N X = fun ω i ↦ X (obsTimeNN h (i.1 + 1)) ω := by rfl

@[simp]
lemma gridSample_apply {Ω : Type*} (h : ℝ) (N : ℕ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (i : Fin N) :
    gridSample h N X ω i = X (obsTimeNN h (i.1 + 1)) ω := by rfl

/-- Sample vector viewed in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def gridSampleLp {Ω : Type*} (h : ℝ) (N : ℕ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (gridSample h N X ω)

lemma gridSampleLp_def {Ω : Type*} (h : ℝ) (N : ℕ) (X : ℝ≥0 → Ω → ℝ) :
    gridSampleLp h N X = fun ω ↦ WithLp.toLp 2 (gridSample h N X ω) := by rfl

@[simp]
lemma gridSampleLp_apply {Ω : Type*} (h : ℝ) (N : ℕ) (X : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (i : Fin N) :
    gridSampleLp h N X ω i = X (obsTimeNN h (i.1 + 1)) ω := by rfl

/-- Increment vector `(X(t_1) - X(t_0), ..., X(t_N) - X(t_{N-1}))^T ∈ ℝ^N`. -/
noncomputable def gridIncr {Ω : Type*} (h : ℝ) (N : ℕ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : Fin N → ℝ :=
  fun i ↦ X (obsTimeNN h (i.1 + 1)) ω - X (obsTimeNN h i.1) ω

lemma gridIncr_def {Ω : Type*} (h : ℝ) (N : ℕ) (X : ℝ≥0 → Ω → ℝ) :
    gridIncr h N X = fun ω i ↦ X (obsTimeNN h (i.1 + 1)) ω - X (obsTimeNN h i.1) ω := by rfl

@[simp]
lemma gridIncr_apply {Ω : Type*} (h : ℝ) (N : ℕ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (i : Fin N) :
    gridIncr h N X ω i = X (obsTimeNN h (i.1 + 1)) ω - X (obsTimeNN h i.1) ω := by rfl

/-- For any process `X` with `X 0 ω = 0`, `A *ᵥ gridIncr h N X ω = gridSample h N X ω`. -/
theorem cumSumMatrix_mulVec_gridIncr {Ω : Type*} (h : ℝ) (N : ℕ) {X : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (h0 : X 0 ω = 0) :
    cumSumMatrix N *ᵥ gridIncr h N X ω = gridSample h N X ω := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [cumSumMatrix_apply, gridIncr_apply, gridSample_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hIic : Finset.univ.filter (fun j : Fin N ↦ j ≤ i) = Finset.Iic i := by ext; simp
  rw [hIic]
  have htel : ∀ n (hn : n < N),
      (∑ j : Fin N with j ≤ ⟨n, hn⟩,
        (X (obsTimeNN h (j.1 + 1)) ω - X (obsTimeNN h j.1) ω)) =
        X (obsTimeNN h (n + 1)) ω := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hset : (Finset.univ.filter (fun j : Fin N ↦ j ≤ ⟨0, hn⟩)) = {⟨0, hn⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_singleton]
      simp [h0]
    | succ n ih =>
      intro hn
      have hn' : n < N := Nat.lt_of_succ_lt hn
      have hsub : (Finset.univ.filter (fun j : Fin N ↦ j ≤ ⟨n + 1, hn⟩)) =
          insert ⟨n + 1, hn⟩ (Finset.univ.filter (fun j : Fin N ↦ j ≤ ⟨n, hn'⟩)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]
        omega
      have hnot : (⟨n + 1, hn⟩ : Fin N) ∉
          Finset.univ.filter (fun j : Fin N ↦ j ≤ ⟨n, hn'⟩) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rw [hsub, Finset.sum_insert hnot, ih hn']
      ring
  have hfin := htel i.1 i.2
  convert hfin using 2
  ext j; simp

/-- Covariance kernel of the multi-mixed fBm superposition `∑ r, fbmCov (H r)`. -/
noncomputable def mmfbmCovKernel {m : ℕ} (H : Fin m → ℝ) (s t : ℝ≥0) : ℝ :=
  ∑ r : Fin m, fbmCov (H r) s t

lemma mmfbmCovKernel_def {m : ℕ} (H : Fin m → ℝ) (s t : ℝ≥0) :
    mmfbmCovKernel H s t = ∑ r : Fin m, fbmCov (H r) s t := by rfl

lemma isCovarianceKernel_mmfbmCovKernel {m : ℕ} {H : Fin m → ℝ}
    (hH : IsValidHurstVector H) : IsCovarianceKernel (mmfbmCovKernel H) := by
  intro I
  have heq : (Matrix.of fun i j : I ↦ mmfbmCovKernel H i j) =
      ∑ r : Fin m, Matrix.of fun i j : I ↦ fbmCov (H r) i j := by
    ext i j
    rw [Matrix.of_apply, Matrix.sum_apply, mmfbmCovKernel_def]
    simp
  rw [heq]
  exact Finset.sum_induction _ (fun (M : Matrix I I ℝ) ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun r _ ↦
      isCovarianceKernel_fbmCov (hH r).1 (hH r).2.le I

/-- Single-component fBm covariance matrix `Γ_{H_r}` at `t_1, ..., t_N` (Eq. (1.5)). -/
noncomputable def singleFbmCovMatrix (h H_r : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) *
      (obsTime h (i.1 + 1) ^ (2 * H_r) + obsTime h (j.1 + 1) ^ (2 * H_r) -
        |obsTime h (j.1 + 1) - obsTime h (i.1 + 1)| ^ (2 * H_r))

lemma singleFbmCovMatrix_def (h H_r : ℝ) (N : ℕ) :
    singleFbmCovMatrix h H_r N = Matrix.of fun i j ↦
      (1 / 2 : ℝ) *
        (obsTime h (i.1 + 1) ^ (2 * H_r) + obsTime h (j.1 + 1) ^ (2 * H_r) -
          |obsTime h (j.1 + 1) - obsTime h (i.1 + 1)| ^ (2 * H_r)) := by rfl

@[simp]
lemma singleFbmCovMatrix_apply (h H_r : ℝ) (N : ℕ) (i j : Fin N) :
    singleFbmCovMatrix h H_r N i j =
      (1 / 2 : ℝ) *
        (obsTime h (i.1 + 1) ^ (2 * H_r) + obsTime h (j.1 + 1) ^ (2 * H_r) -
          |obsTime h (j.1 + 1) - obsTime h (i.1 + 1)| ^ (2 * H_r)) := by rfl

lemma singleFbmCovMatrix_eq_fbmCov {h : ℝ} (hh : 0 ≤ h) (H_r : ℝ) (N : ℕ) (i j : Fin N) :
    singleFbmCovMatrix h H_r N i j =
      fbmCov H_r (obsTimeNN h (i.1 + 1)) (obsTimeNN h (j.1 + 1)) := by
  simp [singleFbmCovMatrix_apply, fbmCov_apply, coe_obsTimeNN hh]

lemma isSymm_singleFbmCovMatrix (h H_r : ℝ) (N : ℕ) :
    (singleFbmCovMatrix h H_r N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, singleFbmCovMatrix_apply, abs_sub_comm]
  ring

/-- Multi-mixed covariance matrix `Γ_H = ∑ r, Γ_{H_r}` (Eq. (2.2)). -/
noncomputable def mmfbmCovMatrix (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ r : Fin m, singleFbmCovMatrix h (H r) N

lemma mmfbmCovMatrix_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    mmfbmCovMatrix h H N = ∑ r : Fin m, singleFbmCovMatrix h (H r) N := by rfl

@[simp]
lemma mmfbmCovMatrix_apply (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (i j : Fin N) :
    mmfbmCovMatrix h H N i j = ∑ r : Fin m, singleFbmCovMatrix h (H r) N i j := by
  rw [mmfbmCovMatrix_def, Matrix.sum_apply]

lemma isSymm_mmfbmCovMatrix (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    (mmfbmCovMatrix h H N).IsSymm := by
  rw [mmfbmCovMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun r _ ↦ (isSymm_singleFbmCovMatrix h (H r) N).eq

/-- Stationary increment lag-`k` covariance `c(k)` (Eq. (2.4)). -/
noncomputable def incrCovCoeff (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin m,
    h ^ (2 * H r) *
      (((k : ℝ) + 1) ^ (2 * H r) + |((k : ℝ) - 1)| ^ (2 * H r) -
        2 * (k : ℝ) ^ (2 * H r))

lemma incrCovCoeff_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (k : ℕ) :
    incrCovCoeff h H k =
      (1 / 2 : ℝ) * ∑ r : Fin m,
        h ^ (2 * H r) *
          (((k : ℝ) + 1) ^ (2 * H r) + |((k : ℝ) - 1)| ^ (2 * H r) -
            2 * (k : ℝ) ^ (2 * H r)) := by rfl

/-- Symmetric Toeplitz covariance matrix `C_N = (c(|i - j|))_{i,j=1}^N` of increments
(Eq. (2.4)). -/
noncomputable def incrCovMatrix (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ incrCovCoeff h H (Int.natAbs ((i : ℤ) - (j : ℤ)))

lemma incrCovMatrix_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    incrCovMatrix h H N =
      Matrix.of fun (i j : Fin N) ↦ incrCovCoeff h H (Int.natAbs ((i : ℤ) - (j : ℤ))) := by rfl

@[simp]
lemma incrCovMatrix_apply (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (i j : Fin N) :
    incrCovMatrix h H N i j = incrCovCoeff h H (Int.natAbs ((i : ℤ) - (j : ℤ))) := by rfl

lemma isSymm_incrCovMatrix (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    (incrCovMatrix h H N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, incrCovMatrix_apply]
  congr 1
  rw [← Int.natAbs_neg]
  congr 1
  ring

/-- Canonical statistical model `N(θ T, α² Γ_H)` on `EuclideanSpace ℝ (Fin N)` (Eq. (2.2)). -/
noncomputable def modelLaw (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  multivariateGaussian (θ • obsTimeLp h N) (α ^ 2 • mmfbmCovMatrix h H N)

lemma modelLaw_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ α : ℝ) :
    modelLaw h H N θ α =
      multivariateGaussian (θ • obsTimeLp h N) (α ^ 2 • mmfbmCovMatrix h H N) := by rfl

/-- Information scalar `d_N = Tᵀ Γ_H⁻¹ T` (Eq. (3.2)). -/
noncomputable def infoScalar (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) : ℝ :=
  obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ obsTimeVec h N)

lemma infoScalar_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    infoScalar h H N = obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ obsTimeVec h N) := by rfl

/-- Exact finite-sample variance `v_N = α² / d_N` of `θ̂^{(N)}` (Section 4). -/
noncomputable def thetaVariance (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  α ^ 2 / infoScalar h H N

lemma thetaVariance_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (α : ℝ) :
    thetaVariance h H N α = α ^ 2 / infoScalar h H N := by rfl

/-- Maximum likelihood / GLS drift estimator `θ̂ = (Tᵀ Γ_H⁻¹ Z) / (Tᵀ Γ_H⁻¹ T)` (Eq. (3.1)). -/
noncomputable def thetaHat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (z : Fin N → ℝ) : ℝ :=
  (obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z)) / infoScalar h H N

lemma thetaHat_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (z : Fin N → ℝ) :
    thetaHat h H N z =
      (obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z)) / infoScalar h H N := by rfl

/-- Maximum likelihood scale estimator `α̂² = N⁻¹ (Zᵀ Γ_H⁻¹ Z - (Tᵀ Γ_H⁻¹ Z)² / d_N)`
(Eq. (3.1)). -/
noncomputable def alphaSqHat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (z : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * (z ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z) -
    (obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z)) ^ 2 / infoScalar h H N)

lemma alphaSqHat_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (z : Fin N → ℝ) :
    alphaSqHat h H N z = (N : ℝ)⁻¹ * (z ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z) -
      (obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z)) ^ 2 / infoScalar h H N) := by rfl

/-- Unbiased scale estimator `α̃² = (N / (N - 1)) α̂²` (Corollary 3.8). -/
noncomputable def alphaSqTilde (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (z : Fin N → ℝ) : ℝ :=
  ((N : ℝ) / ((N : ℝ) - 1)) * alphaSqHat h H N z

lemma alphaSqTilde_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (z : Fin N → ℝ) :
    alphaSqTilde h H N z = ((N : ℝ) / ((N : ℝ) - 1)) * alphaSqHat h H N z := by rfl

/-- Square-root bias factor `b_N = √(2/N) Γ(N/2) / Γ((N-1)/2)` (Eq. (3.8)). -/
noncomputable def biasFactor (N : ℕ) : ℝ :=
  Real.sqrt (2 / (N : ℝ)) * (Real.Gamma ((N : ℝ) / 2) / Real.Gamma (((N : ℝ) - 1) / 2))

lemma biasFactor_def (N : ℕ) :
    biasFactor N =
      Real.sqrt (2 / (N : ℝ)) *
        (Real.Gamma ((N : ℝ) / 2) / Real.Gamma (((N : ℝ) - 1) / 2)) := by rfl

/-- Mahalanobis residual quadratic form `Q(θ) = (Z - θ T)ᵀ Γ_H⁻¹ (Z - θ T)` (Theorem 3.1). -/
noncomputable def quadResidual (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (z : Fin N → ℝ) (θ : ℝ) : ℝ :=
  (z - θ • obsTimeVec h N) ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z - θ • obsTimeVec h N))

lemma quadResidual_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (z : Fin N → ℝ) (θ : ℝ) :
    quadResidual h H N z θ =
      (z - θ • obsTimeVec h N) ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z - θ • obsTimeVec h N)) := by
  rfl

/-- Exact log-likelihood `ℓ(θ, s; Z)` with `s = α² > 0` (Eq. (2.5)). -/
noncomputable def logLik (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (z : Fin N → ℝ) (θ s : ℝ) : ℝ :=
  -((N : ℝ) / 2) * Real.log (2 * Real.pi) - ((N : ℝ) / 2) * Real.log s -
    (1 / 2) * Real.log (mmfbmCovMatrix h H N).det -
    (1 / (2 * s)) * quadResidual h H N z θ

lemma logLik_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (z : Fin N → ℝ) (θ s : ℝ) :
    logLik h H N z θ s =
      -((N : ℝ) / 2) * Real.log (2 * Real.pi) - ((N : ℝ) / 2) * Real.log s -
        (1 / 2) * Real.log (mmfbmCovMatrix h H N).det -
        (1 / (2 * s)) * quadResidual h H N z θ := by rfl

/-- Profile log-likelihood `ℓ_p(s) = ℓ(θ̂, s; Z)` (Theorem 3.1). -/
noncomputable def profileLogLik (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (z : Fin N → ℝ) (s : ℝ) : ℝ :=
  logLik h H N z (thetaHat h H N z) s

lemma profileLogLik_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (z : Fin N → ℝ) (s : ℝ) :
    profileLogLik h H N z s = logLik h H N z (thetaHat h H N z) s := by rfl

end ModelDefinitions

end Papers.arxiv_2609_16976
