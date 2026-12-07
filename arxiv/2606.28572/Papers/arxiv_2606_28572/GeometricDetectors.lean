module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rodrigo Mendoza-Smith, "Geometric Measurements of the Axiom of Choice in Neural Proof
Embeddings", arXiv:2606.28572 (v1), https://arxiv.org/abs/2606.28572v1. Original paper copyright
(c) 2026 Rodrigo Mendoza-Smith, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_28572.MixtureLaw
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Geometric One-Class Detectors, Gaussian KDE, and Superlevel Calibration

Formalizes the constructive one-class geometric detectors and quantile-calibrated density
superlevel sets from Section 2, Section 2.2,
Figure 1 (`fig:hero`), and Appendix G of Rodrigo Mendoza-Smith,
*Geometric Measurements of the Axiom of Choice in Neural Proof Embeddings* (`arXiv:2606.28572v1`).

## Main declarations

- `Papers.arxiv_2606_28572.knnAnomalyScore`,
  `Papers.arxiv_2606_28572.knnAnomalyScore_nonneg`,
  `Papers.arxiv_2606_28572.knnAnomalyScore_comp_perm`,
  `Papers.arxiv_2606_28572.abs_knnAnomalyScore_sub_le`,
  `Papers.arxiv_2606_28572.dist_sq_eq_two_sub_two_inner_of_mem_sphere`: mean $k$-NN Euclidean
  anomaly score via `TauCeti.orderStatistic` (`1`-Lipschitz stability, permutation invariance, and
  unit-sphere cosine-distance equivalence).
- `Papers.arxiv_2606_28572.gaussianKernelEval`,
  `Papers.arxiv_2606_28572.multivariateGaussianKDE`,
  `Papers.arxiv_2606_28572.integral_multivariateGaussianKDE`,
  `Papers.arxiv_2606_28572.isProbabilityMeasure_withDensity_multivariateGaussianKDE`,
  `Papers.arxiv_2606_28572.kdeLogDensity`: isotropic multivariate Gaussian kernel density
  estimator on `EuclideanSpace ℝ (Fin d)` with exact unit total mass and induced probability
  measure.
- `Papers.arxiv_2606_28572.superlevelSet`, `Papers.arxiv_2606_28572.calibratedThreshold`,
  `Papers.arxiv_2606_28572.calibratedContainment_ge`,
  `Papers.arxiv_2606_28572.calibratedContainment_eq_of_continuous_cdf`,
  `Papers.arxiv_2606_28572.empiricalThreshold`,
  `Papers.arxiv_2606_28572.outsideRate_calibrated_depthMixture`: quantile-calibrated
  superlevel regions `S_q`, baseline containment bounds via `MeasureTheory.Measure.quantile`,
  empirical order-statistic threshold, and mixture outside-`S_q` law.
- `Papers.arxiv_2606_28572.exists_knn_and_kde_superlevel_witness`: joint concrete witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- Section 2 and Appendix G:
  `knnAnomalyScore`, `abs_knnAnomalyScore_sub_le`, `dist_sq_eq_two_sub_two_inner_of_mem_sphere`,
  `gaussianKernelEval`, `multivariateGaussianKDE`, `integral_multivariateGaussianKDE`.
- Section 2.2:
  `kdeLogDensity`, `superlevelSet`, `calibratedThreshold`, `calibratedContainment_ge`,
  `calibratedContainment_eq_of_continuous_cdf`, `empiricalThreshold`,
  `outsideRate_calibrated_depthMixture`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

namespace Papers.arxiv_2606_28572

/-! ### $k$-Nearest-Neighbor Euclidean Anomaly Score and Sphere Metric -/

section KnnDetector

/-- Pairwise Euclidean distances from query embedding `x` to the training split `train`. -/
noncomputable def pairwiseDists {M d : ℕ} (train : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  fun i ↦ dist x (train i)

/-- Unfolding lemma for `pairwiseDists`. -/
lemma pairwiseDists_def {M d : ℕ} (train : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : pairwiseDists train x = fun i ↦ dist x (train i) := by rfl

@[simp, grind =]
theorem pairwiseDists_apply {M d : ℕ} (train : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    pairwiseDists train x i = dist x (train i) := by rfl

private lemma tuple_sort_mono_index {M : ℕ} (u v : Fin M → ℝ) (k : Fin M) :
    TauCeti.orderStatistic k u - TauCeti.orderStatistic k v ≤
      Finset.univ.sup' ⟨⟨0, Fin.pos k⟩, Finset.mem_univ _⟩ (fun i ↦ |u i - v i|) := by
  have hn : Nonempty (Fin M) := ⟨k⟩
  let δ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i - v i|)
  have hδ : ∀ i : Fin M, u i ≤ v i + δ := fun i ↦ by
    have hi : |u i - v i| ≤ δ := Finset.le_sup' (fun j ↦ |u j - v j|) (Finset.mem_univ i)
    linarith [abs_sub_le_iff.mp hi]
  refine sub_le_iff_le_add.mpr ?_
  rw [TauCeti.orderStatistic_le_iff]
  have hcard : (k : ℕ) <
      (Finset.univ.filter fun i : Fin M ↦ v i ≤ TauCeti.orderStatistic k v).card :=
    (TauCeti.orderStatistic_le_iff k v (TauCeti.orderStatistic k v)).mp le_rfl
  refine hcard.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  linarith [hδ i]

/-- Mean Euclidean distance from query point `x` to its `k` nearest neighbors in the training
sample `train` (`k = 5` in the paper). Defined using `TauCeti.orderStatistic` on pairwise
distances, averaged over ranks `j < k` (requires `0 < k` and `k ≤ M` for non-degenerate averages).
-/
noncomputable def knnAnomalyScore {M d : ℕ} (k : ℕ) (train : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin (min k M),
    TauCeti.orderStatistic (Fin.castLE (Nat.min_le_right k M) j) (pairwiseDists train x)) /
      ((min k M : ℕ) : ℝ)

/-- Unfolding lemma for `knnAnomalyScore`. -/
lemma knnAnomalyScore_def {M d : ℕ} (k : ℕ) (train : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    knnAnomalyScore k train x =
      (∑ j : Fin (min k M),
        TauCeti.orderStatistic (Fin.castLE (Nat.min_le_right k M) j) (pairwiseDists train x)) /
          ((min k M : ℕ) : ℝ) := by rfl

/-- Nonnegativity of `knnAnomalyScore`. -/
theorem knnAnomalyScore_nonneg {M d : ℕ} (k : ℕ) (train : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ knnAnomalyScore k train x := by
  rw [knnAnomalyScore_def]
  refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Nat.cast_nonneg _)
  rw [TauCeti.orderStatistic_def]
  exact dist_nonneg

/-- `knnAnomalyScore` is invariant under any permutation `σ` of the training sample `train`. -/
theorem knnAnomalyScore_comp_perm {M d : ℕ} (k : ℕ)
    (train : Fin M → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) :
    knnAnomalyScore k (train ∘ σ) x = knnAnomalyScore k train x := by
  simp only [knnAnomalyScore_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : pairwiseDists (train ∘ σ) x = pairwiseDists train x ∘ σ := rfl
  rw [hcomp, TauCeti.orderStatistic_comp_perm]

/-- If at least `k` training points coincide with `x` (with `0 < k ≤ M`), `knnAnomalyScore` equals
`0`. -/
theorem knnAnomalyScore_eq_zero_of_card_eq {M d : ℕ} {k : ℕ} (_hk : 0 < k) (_hM : k ≤ M)
    (train : Fin M → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (hcard : k ≤ (Finset.univ.filter fun i ↦ train i = x).card) :
    knnAnomalyScore k train x = 0 := by
  rw [knnAnomalyScore_def]
  have hsum0 : ∑ j : Fin (min k M),
      TauCeti.orderStatistic (Fin.castLE (Nat.min_le_right k M) j) (pairwiseDists train x) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    refine le_antisymm ?_ (by rw [TauCeti.orderStatistic_def]; exact dist_nonneg)
    rw [TauCeti.orderStatistic_le_iff]
    have hjlt : (j : ℕ) < k := Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left k M)
    refine (hjlt.trans_le hcard).trans_le (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    change dist x (train i) ≤ 0
    rw [hi, dist_self]
  rw [hsum0, zero_div]

/-- Exact vanishing characterization: for `0 < k ≤ M`, `knnAnomalyScore k train x = 0` if and only
if at least `k` training embeddings coincide with `x`. -/
theorem knnAnomalyScore_eq_zero_iff {M d : ℕ} {k : ℕ} (hk : 0 < k) (hM : k ≤ M)
    (train : Fin M → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    knnAnomalyScore k train x = 0 ↔ k ≤ (Finset.univ.filter fun i ↦ train i = x).card := by
  constructor
  · intro hz
    have hkmin : min k M = k := Nat.min_eq_left hM
    have hpos : (0 : ℝ) < ((min k M : ℕ) : ℝ) := Nat.cast_pos.mpr (hkmin.symm ▸ hk)
    rw [knnAnomalyScore_def, div_eq_zero_iff, or_iff_left hpos.ne'] at hz
    have hall : ∀ j : Fin (min k M),
        TauCeti.orderStatistic (Fin.castLE (Nat.min_le_right k M) j)
          (pairwiseDists train x) = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        rw [TauCeti.orderStatistic_def]; exact dist_nonneg] at hz
      exact fun j ↦ hz j (Finset.mem_univ j)
    let jmax : Fin (min k M) := ⟨k - 1, by omega⟩
    have hj : TauCeti.orderStatistic (Fin.castLE (Nat.min_le_right k M) jmax)
        (pairwiseDists train x) ≤ 0 := (hall jmax).le
    rw [TauCeti.orderStatistic_le_iff] at hj
    have hsub : (Finset.univ.filter fun i ↦ pairwiseDists train x i ≤ 0) =
        Finset.univ.filter fun i ↦ train i = x := by
      ext i
      simp [pairwiseDists_apply, dist_le_zero, eq_comm]
    rw [hsub] at hj
    simp only [Fin.val_castLE, jmax] at hj
    omega
  · exact knnAnomalyScore_eq_zero_of_card_eq hk hM train x

/-- **`1`-Lipschitz stability of `knnAnomalyScore`**: changing the query embedding from `x` to `y`
shifts the mean `k`-NN distance by at most `dist x y`. -/
theorem abs_knnAnomalyScore_sub_le {M d : ℕ} (k : ℕ)
    (train : Fin M → EuclideanSpace ℝ (Fin d)) (x y : EuclideanSpace ℝ (Fin d)) :
    |knnAnomalyScore k train x - knnAnomalyScore k train y| ≤ dist x y := by
  rcases Nat.eq_zero_or_pos (min k M) with h0 | hpos
  · simp [knnAnomalyScore_def, h0, dist_nonneg]
  · have hposR : (0 : ℝ) < ((min k M : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
    have hbound : ∀ u v : EuclideanSpace ℝ (Fin d),
        knnAnomalyScore k train u - knnAnomalyScore k train v ≤ dist u v := by
      intro u v
      have hn : Nonempty (Fin M) := ⟨⟨0, lt_of_lt_of_le hpos (Nat.min_le_right k M)⟩⟩
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ |pairwiseDists train u i - pairwiseDists train v i|) ≤ dist u v := by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        simpa only [pairwiseDists_apply] using abs_dist_sub_le u v (train i)
      have hterm : ∀ j : Fin (min k M),
          TauCeti.orderStatistic (Fin.castLE (Nat.min_le_right k M) j) (pairwiseDists train u) -
            TauCeti.orderStatistic (Fin.castLE (Nat.min_le_right k M) j) (pairwiseDists train v) ≤
            dist u v := fun j ↦
        (tuple_sort_mono_index _ _ _).trans (by convert hsup)
      rw [knnAnomalyScore_def, knnAnomalyScore_def, ← sub_div, div_le_iff₀ hposR,
        ← Finset.sum_sub_distrib]
      calc
        ∑ j : Fin (min k M),
            (TauCeti.orderStatistic (Fin.castLE (Nat.min_le_right k M) j) (pairwiseDists train u) -
              TauCeti.orderStatistic (Fin.castLE (Nat.min_le_right k M) j)
                (pairwiseDists train v))
            ≤ ∑ _j : Fin (min k M), dist u v := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = dist u v * ((min k M : ℕ) : ℝ) := by simp [mul_comm]
    exact abs_sub_le_iff.mpr ⟨hbound x y, (hbound y x).trans_eq (dist_comm y x)⟩

/-- **Sphere Euclidean–cosine identity (`app:models`)**: on the $L^2$-normalized unit sphere
`Metric.sphere 0 1`, squared Euclidean distance satisfies `‖u - v‖² = 2 - 2 ⟨u, v⟩`. -/
theorem dist_sq_eq_two_sub_two_inner_of_mem_sphere {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    dist u v ^ 2 = 2 - 2 * ⟪u, v⟫_ℝ := by
  rw [mem_sphere_zero_iff_norm] at hu hv
  rw [dist_eq_norm, norm_sub_sq_real, hu, hv]
  ring

end KnnDetector

/-! ### Multivariate Isotropic Gaussian KDE and Log-Density Score -/

section GaussianKDE

/-- Normalized isotropic Gaussian kernel in dimension `d` with bandwidth `h`:
`(2π h²)^{-d/2} exp(-‖u‖² / (2 h²))`. -/
noncomputable def gaussianKernelEval (d : ℕ) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * h ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * h ^ 2))

/-- Unfolding lemma for `gaussianKernelEval`. -/
lemma gaussianKernelEval_def (d : ℕ) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    gaussianKernelEval d h u =
      (2 * Real.pi * h ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * h ^ 2)) := by rfl

/-- Strict positivity of `gaussianKernelEval` for `h > 0`. -/
theorem gaussianKernelEval_pos {d : ℕ} {h : ℝ} (hh : 0 < h) (u : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianKernelEval d h u := by
  rw [gaussianKernelEval_def]
  have hbase : 0 < 2 * Real.pi * h ^ 2 := by positivity
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- Continuity of `gaussianKernelEval d h`. -/
theorem continuous_gaussianKernelEval (d : ℕ) (h : ℝ) :
    Continuous (gaussianKernelEval d h) := by
  unfold gaussianKernelEval
  fun_prop

/-- Integrability of `gaussianKernelEval d h` on `EuclideanSpace ℝ (Fin d)` for `h > 0`. -/
theorem integrable_gaussianKernelEval {d : ℕ} {h : ℝ} (hh : 0 < h) :
    Integrable (gaussianKernelEval d h) volume := by
  let b : ℝ := (2 * h ^ 2)⁻¹
  have hb : 0 < b := by positivity
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) (b := b) (by simpa using hb) 0 0
  have hre : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖u‖ ^ 2)) volume := by
    refine (Complex.reCLM.integrable_comp hc).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  have heq : gaussianKernelEval d h =
      fun u ↦ (2 * Real.pi * h ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-b * ‖u‖ ^ 2) := by
    ext u
    rw [gaussianKernelEval_def]
    congr 2
    simp [b, div_eq_inv_mul, mul_comm]
  rw [heq]
  exact hre.const_mul _

/-- Total Lebesgue integral of `gaussianKernelEval d h` equals `1` for every `h > 0`. -/
theorem integral_gaussianKernelEval {d : ℕ} {h : ℝ} (hh : 0 < h) :
    ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernelEval d h u = 1 := by
  let b : ℝ := (2 * h ^ 2)⁻¹
  have hb : 0 < b := by positivity
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernelEval d h u) =
      fun u ↦ (2 * Real.pi * h ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-b * ‖u‖ ^ 2) := by
    ext u
    rw [gaussianKernelEval_def]
    congr 2
    simp [b, div_eq_inv_mul, mul_comm]
  rw [heq, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by
    simp
  have hpi_b : Real.pi / b = 2 * Real.pi * h ^ 2 := by
    simp only [b, div_inv_eq_mul]
    ring
  rw [hfinrank, hpi_b, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]

/-- Empirical isotropic Gaussian kernel density estimator
`\widehat{p}_{\mathrm{con}}(x) = N⁻¹ ∑_{i=1}^N K_h(x - eᵢ)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def multivariateGaussianKDE {N d : ℕ} (h : ℝ)
    (train : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin N, gaussianKernelEval d h (x - train i)) / (N : ℝ)

/-- Unfolding lemma for `multivariateGaussianKDE`. -/
lemma multivariateGaussianKDE_def {N d : ℕ} (h : ℝ) (train : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianKDE h train x =
      (∑ i : Fin N, gaussianKernelEval d h (x - train i)) / (N : ℝ) := by rfl

/-- Nonnegativity of `multivariateGaussianKDE` for `h > 0`. -/
theorem multivariateGaussianKDE_nonneg {N d : ℕ} {h : ℝ} (hh : 0 < h)
    (train : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ multivariateGaussianKDE h train x :=
  div_nonneg (Finset.sum_nonneg fun _i _ ↦ (gaussianKernelEval_pos hh _).le) (Nat.cast_nonneg _)

/-- Strict positivity of `multivariateGaussianKDE` whenever `0 < N` and `0 < h`. -/
theorem multivariateGaussianKDE_pos {N d : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    (train : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateGaussianKDE h train x := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [multivariateGaussianKDE_def]
  exact div_pos (Finset.sum_pos (fun i _ ↦ gaussianKernelEval_pos hh _) Finset.univ_nonempty)
    (Nat.cast_pos.mpr hN)

/-- Continuity (hence Borel measurability) of `multivariateGaussianKDE h train`. -/
theorem continuous_multivariateGaussianKDE {N d : ℕ} (h : ℝ)
    (train : Fin N → EuclideanSpace ℝ (Fin d)) :
    Continuous (multivariateGaussianKDE h train) := by
  unfold multivariateGaussianKDE
  refine Continuous.div_const ?_ _
  have hterm : ∀ i : Fin N, Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      gaussianKernelEval d h (x - train i) := fun i ↦
    (continuous_gaussianKernelEval d h).comp (continuous_id.sub continuous_const)
  fun_prop

/-- Measurability of `multivariateGaussianKDE h train`. -/
theorem measurable_multivariateGaussianKDE {N d : ℕ} (h : ℝ)
    (train : Fin N → EuclideanSpace ℝ (Fin d)) :
    Measurable (multivariateGaussianKDE h train) :=
  (continuous_multivariateGaussianKDE h train).measurable

private lemma integrable_gaussianKernelEval_sub {d : ℕ} {h : ℝ} (hh : 0 < h)
    (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ gaussianKernelEval d h (x - c)) volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ gaussianKernelEval d h (x - c)) =
      (gaussianKernelEval d h) ∘ (fun x ↦ x + (-c)) := by
    ext x
    simp [sub_eq_add_neg]
  rw [heq]
  exact ((measurePreserving_add_right volume (-c)).integrable_comp_emb
    (Homeomorph.addRight (-c)).measurableEmbedding).mpr (integrable_gaussianKernelEval hh)

private lemma integral_gaussianKernelEval_sub {d : ℕ} {h : ℝ} (hh : 0 < h)
    (c : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), gaussianKernelEval d h (x - c) = 1 := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x + (-c)) volume volume :=
    measurePreserving_add_right volume (-c)
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ x + (-c)) :=
    (Homeomorph.addRight (-c)).measurableEmbedding
  have hsub : (fun x : EuclideanSpace ℝ (Fin d) ↦ gaussianKernelEval d h (x - c)) =
      fun x ↦ gaussianKernelEval d h (x + (-c)) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub]
  exact (hmp.integral_comp hemb (gaussianKernelEval d h)).trans (integral_gaussianKernelEval hh)

/-- Integrability of `multivariateGaussianKDE h train` on `EuclideanSpace ℝ (Fin d)` for `h > 0`.
-/
theorem integrable_multivariateGaussianKDE {N d : ℕ} {h : ℝ} (hh : 0 < h)
    (train : Fin N → EuclideanSpace ℝ (Fin d)) :
    Integrable (multivariateGaussianKDE h train) volume := by
  have hfun : multivariateGaussianKDE h train =
      fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, gaussianKernelEval d h (x - train i) := by
    ext x
    rw [multivariateGaussianKDE_def, div_eq_inv_mul]
  rw [hfun]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_gaussianKernelEval_sub hh (train i)).const_mul _

/-- **Total probability mass `1`** of the isotropic multivariate Gaussian KDE on
`EuclideanSpace ℝ (Fin d)` whenever `0 < N` and `0 < h`. -/
theorem integral_multivariateGaussianKDE {N d : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    (train : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), multivariateGaussianKDE h train x = 1 := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ multivariateGaussianKDE h train x) =
      fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, gaussianKernelEval d h (x - train i) := by
    ext x
    rw [multivariateGaussianKDE_def, div_eq_inv_mul]
  rw [hfun, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_gaussianKernelEval_sub hh (train i)]
  simp only [integral_gaussianKernelEval_sub hh, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_pos.mpr hN).ne'

/-- Weighting Lebesgue measure on `EuclideanSpace ℝ (Fin d)` by `multivariateGaussianKDE h train`
produces a Borel probability measure whenever `0 < N` and `0 < h`. -/
theorem isProbabilityMeasure_withDensity_multivariateGaussianKDE {N d : ℕ} (hN : 0 < N)
    {h : ℝ} (hh : 0 < h) (train : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        fun x ↦ ENNReal.ofReal (multivariateGaussianKDE h train x)) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_multivariateGaussianKDE hh train)
        (ae_of_all _ (multivariateGaussianKDE_nonneg hh train)),
      integral_multivariateGaussianKDE hN hh train, ENNReal.ofReal_one]

/-- Log-density score `x ↦ log \widehat{p}_{\mathrm{con}}(x)` plotted in Figure 1(c) (`fig:hero`)
and used as the KDE anomaly/density functional. -/
noncomputable def kdeLogDensity {N d : ℕ} (h : ℝ)
    (train : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (multivariateGaussianKDE h train x)

/-- Unfolding lemma for `kdeLogDensity`. -/
lemma kdeLogDensity_def {N d : ℕ} (h : ℝ) (train : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    kdeLogDensity h train x = Real.log (multivariateGaussianKDE h train x) := by rfl

end GaussianKDE

/-! ### Quantile-Calibrated Density Superlevel Sets (`S_q`) -/

section SuperlevelCalibration

/-- Density-superlevel set `S(p, t) = {x : p(x) ≥ t}` for any scalar density or score `p : X → ℝ`.
-/
def superlevelSet {X : Type*} (p : X → ℝ) (t : ℝ) : Set X :=
  {x : X | t ≤ p x}

/-- Membership characterization for `superlevelSet`. -/
@[simp, grind =]
theorem mem_superlevelSet_iff {X : Type*} {p : X → ℝ} {t : ℝ} {x : X} :
    x ∈ superlevelSet p t ↔ t ≤ p x := Iff.rfl

/-- Measurability of `superlevelSet p t` when `p` is measurable. -/
theorem measurableSet_superlevelSet {X : Type*} [MeasurableSpace X] {p : X → ℝ}
    (hp : Measurable p) (t : ℝ) : MeasurableSet (superlevelSet p t) :=
  hp measurableSet_Ici

/-- Antitonicity of `superlevelSet p t` in the threshold `t`: raising `t` shrinks `S`. -/
theorem superlevelSet_antitone {X : Type*} (p : X → ℝ) : Antitone (superlevelSet p) :=
  fun _ _ h _ hx ↦ h.trans hx

/-- Monotonicity of superlevel containment `Q.real (superlevelSet p t)` with respect to `t`. -/
theorem measureReal_superlevelSet_antitone {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [IsFiniteMeasure Q] (p : X → ℝ) :
    Antitone fun t ↦ Q.real (superlevelSet p t) := fun _ _ h ↦
  measureReal_mono (superlevelSet_antitone p h)

/-- Lower quantile threshold `t_q = (P.map p).quantile (1 - q)` calibrated on held-out constructive
distribution `P` so that at least fraction `q` of `P` lies in `{x | t_q ≤ p(x)}` (`q = 0.9` for
`S_{90}`). -/
noncomputable def calibratedThreshold {X : Type*} [MeasurableSpace X] (P : Measure X) (p : X → ℝ)
    (q : ℝ) : ℝ :=
  (P.map p).quantile (1 - q)

/-- Unfolding lemma for `calibratedThreshold`. -/
lemma calibratedThreshold_def {X : Type*} [MeasurableSpace X] (P : Measure X) (p : X → ℝ)
    (q : ℝ) : calibratedThreshold P p q = (P.map p).quantile (1 - q) := by rfl

/-- **Constructive baseline containment lower bound**: for any probability measure `P`, measurable
density `p : X → ℝ`, and target fraction `q < 1`, the calibrated superlevel set `superlevelSet p
(calibratedThreshold P p q)` contains at least `q` mass under `P`, and the outside rate is at most
`1 - q`. -/
theorem calibratedContainment_ge {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {p : X → ℝ} (hp : Measurable p) {q : ℝ} (hq : q < 1) :
    q ≤ P.real (superlevelSet p (calibratedThreshold P p q)) := by
  have h0 : 0 < 1 - q := sub_pos.mpr hq
  have : IsProbabilityMeasure (P.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have hio := Measure.measureReal_Iio_quantile_le (μ := P.map p) h0
  rw [measureReal_def, Measure.map_apply hp measurableSet_Iio] at hio
  have hcompl : (p ⁻¹' Set.Iio ((P.map p).quantile (1 - q)))ᶜ =
      superlevelSet p (calibratedThreshold P p q) := by
    ext x
    simp [superlevelSet, calibratedThreshold_def, not_lt]
  have hmeas : MeasurableSet (p ⁻¹' Set.Iio ((P.map p).quantile (1 - q))) :=
    hp measurableSet_Iio
  have hreal := measureReal_compl (μ := P) hmeas
  have huniv : P.real Set.univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [huniv, hcompl] at hreal
  have hio' : P.real (p ⁻¹' Set.Iio ((P.map p).quantile (1 - q))) ≤ 1 - q := hio
  linarith

/-- **Exact constructive baseline calibration (`10%` outside `S_{90}`)**: whenever the pushforward
law `P.map p` has continuous cumulative distribution function (`Continuous (cdf (P.map p))`, or
equivalently no atoms at `t_q`) and `q ∈ (0, 1)`, the calibrated superlevel set captures **exact**
mass `q` under `P` and outside rate `1 - q`. -/
theorem calibratedContainment_eq_of_continuous_cdf {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {p : X → ℝ} (hp : Measurable p) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcdf : Continuous (cdf (P.map p))) :
    P.real (superlevelSet p (calibratedThreshold P p q)) = q ∧
      P.real (superlevelSet p (calibratedThreshold P p q))ᶜ = 1 - q := by
  have : IsProbabilityMeasure (P.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have hq0' : 0 < 1 - q := sub_pos.mpr hq1
  have hq1' : 1 - q < 1 := by linarith
  have hcdf_eq := Measure.cdf_quantile (P.map p) hcdf hq0' hq1'
  have hsing : (P.map p) {((P.map p).quantile (1 - q))} = 0 :=
    (Measure.continuousAt_cdf_iff (P.map p) _).mp hcdf.continuousAt
  have hio_map : (P.map p).real (Set.Iio ((P.map p).quantile (1 - q))) = 1 - q := by
    rw [measureReal_congr (Iio_ae_eq_Iic' hsing), ← cdf_eq_real]
    exact hcdf_eq
  have hle_out : P.real (superlevelSet p (calibratedThreshold P p q))ᶜ = 1 - q := by
    have heq_set : (superlevelSet p (calibratedThreshold P p q))ᶜ =
        p ⁻¹' Set.Iio ((P.map p).quantile (1 - q)) := by
      ext x
      simp [superlevelSet, calibratedThreshold_def, not_le]
    rw [heq_set, measureReal_def, ← Measure.map_apply hp measurableSet_Iio, ← measureReal_def]
    exact hio_map
  have hsum := probReal_compl_eq_one_sub (μ := P)
    (measurableSet_superlevelSet hp (calibratedThreshold P p q))
  have hin_eq : P.real (superlevelSet p (calibratedThreshold P p q)) = q := by linarith
  exact ⟨hin_eq, hle_out⟩

/-- Finite-sample quantile threshold: `j`-th order statistic of the held-out scores `p (eval i)`
(`j = ⌊(1 - q) n⌋`), using `TauCeti.orderStatistic`. -/
noncomputable def empiricalThreshold {X : Type*} {M : ℕ} (j : Fin M) (eval : Fin M → X)
    (p : X → ℝ) : ℝ :=
  TauCeti.orderStatistic j fun i ↦ p (eval i)

/-- Unfolding lemma for `empiricalThreshold`. -/
lemma empiricalThreshold_def {X : Type*} {M : ℕ} (j : Fin M) (eval : Fin M → X) (p : X → ℝ) :
    empiricalThreshold j eval p = TauCeti.orderStatistic j fun i ↦ p (eval i) := by rfl

/-- On any finite held-out constructive set `eval : Fin M → X`, at least `M - j` samples fall in
the superlevel set `superlevelSet p (empiricalThreshold j eval p)` and at most `j` fall outside. -/
theorem card_outside_empiricalThreshold_le {X : Type*} {M : ℕ} (j : Fin M) (eval : Fin M → X)
    (p : X → ℝ)
    [DecidablePred fun i : Fin M ↦ eval i ∉ superlevelSet p (empiricalThreshold j eval p)] :
    (Finset.univ.filter fun i ↦ eval i ∉ superlevelSet p (empiricalThreshold j eval p)).card ≤
      (j : ℕ) := by
  classical
  have hsub : (Finset.univ.filter fun i ↦
      eval i ∉ superlevelSet p (empiricalThreshold j eval p)).card =
      (Finset.univ.filter fun i ↦
        p (eval i) < TauCeti.orderStatistic j fun k ↦ p (eval k)).card := by
    refine congr_arg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    rw [mem_superlevelSet_iff, empiricalThreshold_def, not_le]
  rw [hsub]
  by_contra hgt
  have hlt := (TauCeti.orderStatistic_lt_iff j (fun k ↦ p (eval k))
    (TauCeti.orderStatistic j fun k ↦ p (eval k))).mpr (Nat.lt_of_not_ge hgt)
  exact lt_irrefl _ hlt

/-- **Depth mixture formula for the outside-`S_q` rate**: under `Q_d = depthMixture \lambda P R`
and continuous constructive score CDF, the outside-`S_q` fraction interpolates linearly from
`1 - q` (`0.10` for `S_{90}`) to `R.real (S_q)ᶜ`. -/
theorem outsideRate_calibrated_depthMixture {X : Type*} [MeasurableSpace X]
    {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {p : X → ℝ} (hp : Measurable p) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcdf : Continuous (cdf (P.map p))) :
    (depthMixture lambda P R).real (superlevelSet p (calibratedThreshold P p q))ᶜ =
      (1 - q) + lambda * (R.real (superlevelSet p (calibratedThreshold P p q))ᶜ - (1 - q)) := by
  let S : Set X := superlevelSet p (calibratedThreshold P p q)
  have hS : MeasurableSet S := measurableSet_superlevelSet hp _
  obtain ⟨hPS, _⟩ := calibratedContainment_eq_of_continuous_cdf hp hq0 hq1 hcdf
  rw [outsideRate_depthMixture h0 h1 hS, hPS]
  have hRS : 1 - R.real S = R.real Sᶜ := by
    have huniv : R.real Set.univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [measureReal_compl hS, huniv]
  rw [hRS]

end SuperlevelCalibration

/-! ### Joint Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` combining:
1. two orthogonal unit vectors on `Metric.sphere 0 1` whose squared distance equals `2`,
2. exact `k = 1` nearest-neighbor anomaly score `0` at training point `x₀`,
3. strictly positive isotropic Gaussian KDE density at `x₁` with bandwidth `h = 1`, and
4. exact unit total integral `1` for the isotropic Gaussian KDE at bandwidth `h = 1`. -/
theorem exists_knn_and_kde_superlevel_witness :
    ∃ (train : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x₀ x₁ : EuclideanSpace ℝ (Fin 2)),
      x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      x₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      dist x₀ x₁ ^ 2 = 2 ∧
      knnAnomalyScore 1 train x₀ = 0 ∧
      0 < multivariateGaussianKDE 1 train x₁ ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), multivariateGaussianKDE 1 train x = 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let train : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₀]
  have h0_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, Fin.sum_univ_two]
  have h1_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₁, Fin.sum_univ_two]
  have h0_mem : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rwa [mem_sphere_zero_iff_norm]
  have h1_mem : e₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rwa [mem_sphere_zero_iff_norm]
  have hinner : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, e₀, e₁, Fin.sum_univ_two]
  have hdist2 : dist e₀ e₁ ^ 2 = 2 := by
    rw [dist_sq_eq_two_sub_two_inner_of_mem_sphere h0_mem h1_mem, hinner, mul_zero, sub_zero]
  have hknn : knnAnomalyScore 1 train e₀ = 0 := by
    refine knnAnomalyScore_eq_zero_of_card_eq one_pos (by decide) train e₀ ?_
    have heq : (Finset.univ.filter fun i : Fin 2 ↦ train i = e₀) = Finset.univ := by
      ext i
      fin_cases i <;> simp [train]
    rw [heq, Finset.card_univ, Fintype.card_fin]
    decide
  exact ⟨train, e₀, e₁, h0_mem, h1_mem, hdist2, hknn,
    multivariateGaussianKDE_pos (by decide) one_pos train e₁,
    integral_multivariateGaussianKDE (by decide) one_pos train⟩

end Witness

end Papers.arxiv_2606_28572
