module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
   "AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning Theory",
   arXiv:2602.02285 (v1), https://arxiv.org/abs/2602.02285. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02285.CoveringNumbers
public import Papers.arxiv_2602_02285.GaussianAnalysis
public import Papers.arxiv_2602_02285.LeastSquares

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Applications to Linear and High-Dimensional $\ell_1$-Constrained Regression

This module formalizes the nonparametric least-squares regression applications from Sections 4.1
and 4.2 of `arXiv:2602.02285v2` under standard Lean axioms:

1. **Linear predictor class, design matrix operator, and rank**: `linearPredictorClass`,
   `designMatrixMap`, `designMatrixRank`, translation invariance under `shiftedClass`, and
   `isStarShaped_linearPredictorClass`.
2. **Euclidean covering number, metric entropy, and Dudley entropy integral reduction**: isometric
   embedding of the localized empirical linear predictor ball into the `r`-dimensional Euclidean
   ball `euclideanBall δ ⊆ EuclideanSpace ℝ (Fin (designMatrixRank x))`, yielding
   `coveringNumber_localizedBall_linearPredictorClass_le`,
   `metricEntropy_localizedBall_linearPredictorClass_le`, and
   `entropyIntegral_localizedBall_linearPredictorClass_le`.
3. **Minimax rate theorem for linear regression**: `linear_minimax_rate_rank_explicit`,
   `linear_minimax_rate_rank_universal`, and `linear_minimax_rate_rank`, derived via the Dudley
   localized Gaussian complexity bound (`local_gaussian_complexity_bound`) and Wainwright's master
   error bound (`master_error_bound`), establishing with explicit universal constants
   `C₁ = 16 * 192^2 * 2`, `C₂ = 192^2` that every least-squares estimator over
   `linearPredictorClass d` achieves squared empirical error at most `C₁ * σ² * r / n` with
   probability at least `1 - exp (-C₂ * r)` under `stdGaussianPi n`.
4. **High-Dimensional $\ell_1$-Constrained Regression**: `l1PredictorClass`, star-shapedness for
   `R ≥ 0`, exact identification `empiricalMetricImage_l1PredictorClass_eq_l1BallImage`, and the
   Maurey covering number and metric entropy bounds `coveringNumber_l1PredictorClass_le`,
   `metricEntropy_l1PredictorClass_le`, and `metricEntropy_localizedBall_l1PredictorClass_le`.
5. **Non-vacuity witnesses**: overdetermined non-degenerate linear regression model (`n = 3`,
   `d = 2`, `r = 2`, `σ = 2`) jointly instantiating `linear_minimax_rate_rank_explicit` and
   `master_error_bound`.

## Main declarations

* `Papers.arxiv_2602_02285.linearPredictorClass`,
  `Papers.arxiv_2602_02285.designMatrixMap`,
  `Papers.arxiv_2602_02285.designMatrixRank`,
  `Papers.arxiv_2602_02285.shiftedClass_linearPredictorClass_eq`,
  `Papers.arxiv_2602_02285.isStarShaped_linearPredictorClass`
* `Papers.arxiv_2602_02285.coveringNumber_localizedBall_linearPredictorClass_le`,
  `Papers.arxiv_2602_02285.metricEntropy_localizedBall_linearPredictorClass_le`,
  `Papers.arxiv_2602_02285.entropyIntegral_localizedBall_linearPredictorClass_le`
* `Papers.arxiv_2602_02285.linear_minimax_rate_rank_explicit`,
  `Papers.arxiv_2602_02285.linear_minimax_rate_rank_universal`,
  `Papers.arxiv_2602_02285.linear_minimax_rate_rank`
* `Papers.arxiv_2602_02285.l1PredictorClass`,
  `Papers.arxiv_2602_02285.empiricalMetricImage_l1PredictorClass_eq_l1BallImage`,
  `Papers.arxiv_2602_02285.coveringNumber_l1PredictorClass_le`,
  `Papers.arxiv_2602_02285.metricEntropy_l1PredictorClass_le`,
  `Papers.arxiv_2602_02285.metricEntropy_localizedBall_l1PredictorClass_le`

## Source correspondence

* `main/pathway.tex`: Section 4.1 and Section 4.2.
* `app/docs.tex`: Table 1 (`\label{tab:list}`,
  `linear_minimax_rate_rank`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_02285

/-! ### 1. Linear Predictor Class, Design Matrix Map, and Rank -/

/-- The linear predictor class
$\mathcal{F} = \{x \mapsto \langle \theta, x \rangle : \theta \in \mathbb{R}^d\}$ on
`EuclideanSpace ℝ (Fin d)`. -/
def linearPredictorClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ θ : EuclideanSpace ℝ (Fin d), f = fun x ↦ @inner ℝ _ _ θ x}

/-- Definitional unfolding of `linearPredictorClass`. -/
@[grind =]
theorem linearPredictorClass_def (d : ℕ) :
    linearPredictorClass d =
      {f | ∃ θ : EuclideanSpace ℝ (Fin d), f = fun x ↦ @inner ℝ _ _ θ x} := by rfl

/-- Membership characterization for `linearPredictorClass`. -/
@[simp, grind =]
theorem mem_linearPredictorClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ linearPredictorClass d ↔
      ∃ θ : EuclideanSpace ℝ (Fin d), f = fun x ↦ @inner ℝ _ _ θ x := Iff.rfl

/-- The design matrix linear map $X : \mathbb{R}^d \to \mathbb{R}^n$ sending a parameter vector
$\theta \in \mathbb{R}^d$ to the sample evaluation vector
$(\langle \theta, x_i \rangle)_{i \in \mathrm{Fin}\ n}$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def designMatrixMap {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun θ := WithLp.toLp 2 (fun i ↦ @inner ℝ _ _ θ (x i))
  map_add' θ₁ θ₂ := by
    ext i
    simp [inner_add_left]
  map_smul' c θ := by
    ext i
    simp [inner_smul_left]

/-- Function-level unfolding of `designMatrixMap`. -/
theorem designMatrixMap_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMap x θ = WithLp.toLp 2 (fun i ↦ @inner ℝ _ _ θ (x i)) := by rfl

/-- Coordinate evaluation of `designMatrixMap`. -/
@[simp, grind =]
theorem designMatrixMap_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    designMatrixMap x θ i = @inner ℝ _ _ θ (x i) := by rfl

/-- The rank $r = \mathrm{rank}(X)$ of the design matrix $x : \mathrm{Fin}\ n \to \mathbb{R}^d$,
defined as the dimension of the range of `designMatrixMap x` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def designMatrixRank {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℕ :=
  Module.finrank ℝ (LinearMap.range (designMatrixMap x))

/-- Definitional unfolding of `designMatrixRank`. -/
@[simp, grind =]
theorem designMatrixRank_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    designMatrixRank x = Module.finrank ℝ (LinearMap.range (designMatrixMap x)) := by rfl

/-- The rank of the design matrix is at most the sample size $n$. -/
theorem designMatrixRank_le_n {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    designMatrixRank x ≤ n := by
  rw [designMatrixRank_def]
  exact (Submodule.finrank_le (LinearMap.range (designMatrixMap x))).trans_eq
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))

/-- The rank of the design matrix is at most the ambient feature dimension $d$. -/
theorem designMatrixRank_le_d {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    designMatrixRank x ≤ d := by
  rw [designMatrixRank_def]
  exact (LinearMap.finrank_range_le (designMatrixMap x)).trans_eq
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))

/-- The zero function belongs to `linearPredictorClass d`. -/
theorem zero_mem_linearPredictorClass (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ linearPredictorClass d :=
  ⟨0, by ext x; simp⟩

/-- `linearPredictorClass d` is closed under pointwise addition. -/
theorem add_mem_linearPredictorClass {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ linearPredictorClass d) (hg : g ∈ linearPredictorClass d) :
    (fun x ↦ f x + g x) ∈ linearPredictorClass d := by
  rcases hf with ⟨θ₁, rfl⟩
  rcases hg with ⟨θ₂, rfl⟩
  exact ⟨θ₁ + θ₂, by ext x; simp [inner_add_left]⟩

/-- `linearPredictorClass d` is closed under pointwise subtraction. -/
theorem sub_mem_linearPredictorClass {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ linearPredictorClass d) (hg : g ∈ linearPredictorClass d) :
    (fun x ↦ f x - g x) ∈ linearPredictorClass d := by
  rcases hf with ⟨θ₁, rfl⟩
  rcases hg with ⟨θ₂, rfl⟩
  exact ⟨θ₁ - θ₂, by ext x; simp [inner_sub_left]⟩

/-- `linearPredictorClass d` is closed under scalar multiplication. -/
theorem smul_mem_linearPredictorClass {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ linearPredictorClass d) (α : ℝ) :
    (fun x ↦ α * f x) ∈ linearPredictorClass d := by
  rcases hf with ⟨θ, rfl⟩
  exact ⟨α • θ, by ext x; simp [inner_smul_left]⟩

/-- Shifting `linearPredictorClass d` by any ground-truth function
`f_star ∈ linearPredictorClass d` leaves the class invariant. -/
@[simp]
theorem shiftedClass_linearPredictorClass_eq {d : ℕ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    shiftedClass (linearPredictorClass d) f_star = linearPredictorClass d := by
  ext h
  rw [mem_shiftedClass_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact sub_mem_linearPredictorClass hf hf_star
  · intro hh
    refine ⟨fun x ↦ h x + f_star x, add_mem_linearPredictorClass hh hf_star, ?_⟩
    ext x
    ring

/-- `linearPredictorClass d` is star-shaped around `0`. -/
theorem isStarShaped_linearPredictorClass (d : ℕ) :
    IsStarShaped (linearPredictorClass d) :=
  ⟨zero_mem_linearPredictorClass d, fun _ hh α _ _ ↦ smul_mem_linearPredictorClass hh α⟩

/-! ### 2. Euclidean Covering Reduction for Linear Regression -/

private lemma norm_empiricalToEuclidean_empiricalMetricImage {n : ℕ} {X : Type*}
    (hn : 0 < n) (x : Fin n → X) (g : X → ℝ) :
    ‖empiricalToEuclidean n (empiricalMetricImage n x g)‖ =
      empiricalNorm n (fun i ↦ g (x i)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [EuclideanSpace.norm_eq, empiricalNorm_def]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [empiricalToEuclidean_apply, empiricalMetricImage_apply, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le, one_div]

/-- **Euclidean covering number reduction for localized linear predictors**: for any design
`x : Fin n → EuclideanSpace ℝ (Fin d)` (`0 < n`), radius `δ`, and scale `eps`, the covering number
of the empirical metric image of `localizedBall (linearPredictorClass d) δ x` is at most the
covering number of the Euclidean ball of radius `δ` in
`EuclideanSpace ℝ (Fin (designMatrixRank x))`. -/
theorem coveringNumber_localizedBall_linearPredictorClass_le {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ eps : ℝ} :
    coveringNumber eps
        (empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x) ≤
      coveringNumber eps
        (euclideanBall δ : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (designMatrixMap x)
  let b : OrthonormalBasis (Fin (designMatrixRank x)) ℝ W := stdOrthonormalBasis ℝ W
  let Φ : EuclideanSpace ℝ (Fin (designMatrixRank x)) → EmpiricalSpace n :=
    fun u i ↦ (W.subtype (b.repr.symm u)) i
  have hΦ_toEuc (u : EuclideanSpace ℝ (Fin (designMatrixRank x))) :
      empiricalToEuclidean n (Φ u) = W.subtypeₗᵢ (b.repr.symm u) := by
    ext i
    rfl
  have hΦ_dist (u₁ u₂ : EuclideanSpace ℝ (Fin (designMatrixRank x))) :
      dist (Φ u₁) (Φ u₂) ≤ dist u₁ u₂ := by
    change dist (empiricalToEuclidean n (Φ u₁)) (empiricalToEuclidean n (Φ u₂)) ≤ dist u₁ u₂
    rw [hΦ_toEuc, hΦ_toEuc, W.subtypeₗᵢ.dist_map, b.repr.symm.dist_map]
  have hsub :
      empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x ⊆
        Φ '' (euclideanBall δ : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) := by
    rintro _ ⟨g, ⟨⟨θ, rfl⟩, hgnorm⟩, rfl⟩
    have hmemW :
        empiricalToEuclidean n (empiricalMetricImage n x fun z ↦ @inner ℝ _ _ θ z) ∈ W := by
      refine ⟨(1 / Real.sqrt n) • θ, ?_⟩
      ext i
      simp
    let w : W :=
      ⟨empiricalToEuclidean n (empiricalMetricImage n x fun z ↦ @inner ℝ _ _ θ z), hmemW⟩
    refine ⟨b.repr w, ?_, ?_⟩
    · rw [mem_euclideanBall_iff, LinearIsometryEquiv.norm_map]
      change ‖empiricalToEuclidean n (empiricalMetricImage n x fun z ↦ @inner ℝ _ _ θ z)‖ ≤ δ
      rwa [norm_empiricalToEuclidean_empiricalMetricImage hn x (fun z ↦ @inner ℝ _ _ θ z)]
    · ext i
      change (W.subtype (b.repr.symm (b.repr w))) i = _
      rw [LinearIsometryEquiv.symm_apply_apply]
      rfl
  calc coveringNumber eps
        (empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x)
      ≤ coveringNumber eps
          (Φ '' (euclideanBall δ : Set (EuclideanSpace ℝ (Fin (designMatrixRank x))))) :=
        coveringNumber_subset eps hsub
    _ ≤ coveringNumber eps
          (euclideanBall δ : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) :=
        coveringNumber_image_le_of_dist_le hΦ_dist eps _

/-- **Metric entropy bound for the localized linear predictor ball**: for any design
`x : Fin n → EuclideanSpace ℝ (Fin d)` (`0 < n`), radius `0 ≤ δ`, and scale `0 < eps`,
`metricEntropy eps (empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x)`
is bounded above by `(designMatrixRank x : ℝ) * Real.log (1 + 2 * δ / eps)`. -/
theorem metricEntropy_localizedBall_linearPredictorClass_le {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ eps : ℝ} (hδ : 0 ≤ δ) (heps : 0 < eps) :
    metricEntropy eps
        (empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x) ≤
      (designMatrixRank x : ℝ) * Real.log (1 + 2 * δ / eps) := by
  let S := empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x
  let B : Set (EuclideanSpace ℝ (Fin (designMatrixRank x))) := euclideanBall δ
  have hcov_le : coveringNumber eps S ≤ coveringNumber eps B :=
    coveringNumber_localizedBall_linearPredictorClass_le hn x
  have hB_fin : coveringNumber eps B < ⊤ :=
    coveringNumber_lt_top_of_totallyBounded heps (euclideanBall_totallyBounded δ)
  have hS_fin : coveringNumber eps S < ⊤ := hcov_le.trans_lt hB_fin
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hS_fin.ne
  rw [metricEntropy_eq_log_of_coe hm.symm]
  have h1_le_base : 1 ≤ 1 + 2 * δ / eps := by
    have hdiv : 0 ≤ 2 * δ / eps := div_nonneg (by positivity) heps.le
    linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1_le_base)
  · have hm_le_untop : m ≤ (coveringNumber eps B).untop hB_fin.ne := by
      rw [WithTop.le_untop_iff, hm]
      exact hcov_le
    have hm_real_le : (m : ℝ) ≤ (1 + 2 * δ / eps) ^ (designMatrixRank x) := by
      have hcast : (m : ℝ) ≤ (((coveringNumber eps B).untop hB_fin.ne : ℕ) : ℝ) := by
        exact_mod_cast hm_le_untop
      have hvol := coveringNumber_euclideanBall_le
        (ι := Fin (designMatrixRank x)) hδ heps
      rw [Fintype.card_fin] at hvol
      exact hcast.trans hvol
    calc Real.log (m : ℝ)
        ≤ Real.log ((1 + 2 * δ / eps) ^ (designMatrixRank x)) :=
          Real.log_le_log (by exact_mod_cast hm_pos) hm_real_le
      _ = (designMatrixRank x : ℝ) * Real.log (1 + 2 * δ / eps) :=
          Real.log_pow _ _

/-- **Dudley entropy integral bound for the localized linear predictor ball**: for any design
`x : Fin n → EuclideanSpace ℝ (Fin d)` (`0 < n`) and radius `0 < δ`,
`entropyIntegral (empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x) (2 * δ)`
is bounded above by `4 * δ * Real.sqrt (designMatrixRank x)`. -/
theorem entropyIntegral_localizedBall_linearPredictorClass_le {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    entropyIntegral
        (empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x) (2 * δ) ≤
      4 * δ * Real.sqrt (designMatrixRank x) := by
  let S := empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x
  let r : ℕ := designMatrixRank x
  let C : ℝ := Real.sqrt (2 * δ * r)
  let g : ℝ → ℝ := fun eps ↦ C * eps ^ (-(1 / 2 : ℝ))
  have hpt : ∀ eps ∈ Set.Ioc 0 (2 * δ),
      ENNReal.ofReal (sqrtEntropy eps S) ≤ ENNReal.ofReal (g eps) := by
    intro eps heps
    have heps_pos : 0 < eps := heps.1
    have hlog : Real.log (1 + 2 * δ / eps) ≤ 2 * δ / eps := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * δ / eps)
      linarith
    have hent : metricEntropy eps S ≤ (r : ℝ) * (2 * δ / eps) :=
      (metricEntropy_localizedBall_linearPredictorClass_le hn x hδ.le heps_pos).trans
        (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r))
    have hsqrt : sqrtEntropy eps S ≤ g eps := by
      rw [sqrtEntropy_def]
      calc Real.sqrt (metricEntropy eps S)
          ≤ Real.sqrt ((r : ℝ) * (2 * δ / eps)) := Real.sqrt_le_sqrt hent
        _ = Real.sqrt ((2 * δ * r) * eps⁻¹) := by congr 1; ring
        _ = C * Real.sqrt eps⁻¹ := Real.sqrt_mul (by positivity) _
        _ = g eps := by
            dsimp only [g]
            congr 1
            rw [Real.sqrt_eq_rpow, Real.inv_rpow heps_pos.le, Real.rpow_neg heps_pos.le]
    exact ENNReal.ofReal_le_ofReal hsqrt
  have hint_rpow : IntervalIntegrable (fun eps : ℝ ↦ eps ^ (-(1 / 2 : ℝ))) volume 0 (2 * δ) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_g : IntegrableOn g (Set.Ioc 0 (2 * δ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp (hint_rpow.const_mul C)
  have hg_nonneg : ∀ᵐ eps ∂(volume.restrict (Set.Ioc 0 (2 * δ))), 0 ≤ g eps := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with eps heps
    have heps_pos : 0 < eps := heps.1
    dsimp only [g, C]
    positivity
  have hint_eval : ∫ eps in Set.Ioc 0 (2 * δ), g eps = 4 * δ * Real.sqrt r := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * δ)]
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have hexp : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
    rw [hexp, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero,
      ← Real.sqrt_eq_rpow]
    have hC : C = Real.sqrt (2 * δ) * Real.sqrt r := Real.sqrt_mul (by positivity) _
    rw [hC]
    calc Real.sqrt (2 * δ) * Real.sqrt r * (Real.sqrt (2 * δ) / (1 / 2))
        = 2 * (Real.sqrt (2 * δ) * Real.sqrt (2 * δ)) * Real.sqrt r := by ring
      _ = 2 * (2 * δ) * Real.sqrt r := by rw [Real.mul_self_sqrt (by positivity)]
      _ = 4 * δ * Real.sqrt r := by ring
  have hle_enn : entropyIntegralENNReal S (2 * δ) ≤ ENNReal.ofReal (4 * δ * Real.sqrt r) := by
    rw [entropyIntegralENNReal_def]
    calc ∫⁻ eps in Set.Ioc 0 (2 * δ), ENNReal.ofReal (sqrtEntropy eps S)
        ≤ ∫⁻ eps in Set.Ioc 0 (2 * δ), ENNReal.ofReal (g eps) := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with eps heps
          exact hpt eps heps
      _ = ENNReal.ofReal (∫ eps in Set.Ioc 0 (2 * δ), g eps) :=
          (ofReal_integral_eq_lintegral_ofReal hint_g hg_nonneg).symm
      _ = ENNReal.ofReal (4 * δ * Real.sqrt r) := by rw [hint_eval]
  rw [entropyIntegral_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-! ### 3. Minimax Rate Theorem for Linear Regression -/

private lemma localGaussianComplexity_linearPredictorClass_le {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    LocalGaussianComplexity n (linearPredictorClass d) δ x ≤
      (96 * Real.sqrt 2) * δ * Real.sqrt (designMatrixRank x) / Real.sqrt n := by
  have hdudley := local_gaussian_complexity_bound n hn (linearPredictorClass d) δ hδ x
    (isStarShaped_linearPredictorClass d)
  have hent := entropyIntegral_localizedBall_linearPredictorClass_le hn x hδ
  calc LocalGaussianComplexity n (linearPredictorClass d) δ x
      ≤ (24 * Real.sqrt 2) / Real.sqrt n *
          entropyIntegral
            (empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x) (2 * δ) :=
        hdudley
    _ ≤ (24 * Real.sqrt 2) / Real.sqrt n * (4 * δ * Real.sqrt (designMatrixRank x)) :=
        mul_le_mul_of_nonneg_left hent (by positivity)
    _ = (96 * Real.sqrt 2) * δ * Real.sqrt (designMatrixRank x) / Real.sqrt n := by ring

/-- **Minimax Rate Theorem for Linear Regression (explicit universal constants)**: for any sample
size `0 < n`, any linear regression model `M : RegressionModel n (EuclideanSpace ℝ (Fin d))` whose
ground-truth function `M.f_star` belongs to `linearPredictorClass d` with positive design rank
`r = designMatrixRank M.x > 0`, and any least-squares estimator `f_hat`, with probability at least
`1 - exp (-192^2 * r)` under `stdGaussianPi n`,
`‖f_hat w - M.f_star‖_n² ≤ (16 * 192^2 * 2) * M.σ² * r / n`. -/
theorem linear_minimax_rate_rank_explicit {n d : ℕ} (hn : 0 < n)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hr : 0 < designMatrixRank M.x)
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    (stdGaussianPi n {w |
      (empiricalNorm n (fun i ↦ f_hat w (M.x i) - M.f_star (M.x i))) ^ 2 ≤
        (16 * 192 ^ 2 * 2) * M.σ ^ 2 * (designMatrixRank M.x) / n}).toReal ≥
      1 - Real.exp (-(192 ^ 2 : ℝ) * (designMatrixRank M.x)) := by
  let r : ℕ := designMatrixRank M.x
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hσ_pos : 0 < M.σ := M.hσ_pos
  let δ_star : ℝ := 192 * Real.sqrt 2 * M.σ * Real.sqrt ((r : ℝ) / n)
  have hδ_star : 0 < δ_star := by positivity
  have hshift :
      shiftedClass (linearPredictorClass d) M.f_star = linearPredictorClass d :=
    shiftedClass_linearPredictorClass_eq hf_star
  have hH_star : IsStarShaped (shiftedClass (linearPredictorClass d) M.f_star) := by
    rw [hshift]
    exact isStarShaped_linearPredictorClass d
  have hCI :
      satisfiesCriticalInequality n M.σ δ_star
        (shiftedClass (linearPredictorClass d) M.f_star) M.x := by
    rw [satisfiesCriticalInequality_def, hshift]
    have hgc := localGaussianComplexity_linearPredictorClass_le hn M.x hδ_star
    have hdiv :
        LocalGaussianComplexity n (linearPredictorClass d) δ_star M.x / δ_star ≤
          ((96 * Real.sqrt 2) * δ_star * Real.sqrt r / Real.sqrt n) / δ_star :=
      div_le_div_of_nonneg_right hgc hδ_star.le
    refine hdiv.trans_eq ?_
    have hsqrt_div : Real.sqrt ((r : ℝ) / n) = Real.sqrt r / Real.sqrt n :=
      Real.sqrt_div hr_pos.le n
    dsimp only [δ_star]
    rw [hsqrt_div]
    have hσ_ne : M.σ ≠ 0 := hσ_pos.ne'
    have hsqrt_n_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsqrt_r_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hsqrt_2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hσ_ne, hsqrt_n_ne, hsqrt_r_ne, hsqrt_2_ne]
    ring
  have hmeb := master_error_bound hn M (linearPredictorClass d) hf_star δ_star hδ_star hCI
    hH_star δ_star le_rfl f_hat hf_hat
  have hδ_sq : δ_star * δ_star = 192 ^ 2 * 2 * M.σ ^ 2 * ((r : ℝ) / n) := by
    dsimp only [δ_star]
    calc (192 * Real.sqrt 2 * M.σ * Real.sqrt ((r : ℝ) / n)) *
            (192 * Real.sqrt 2 * M.σ * Real.sqrt ((r : ℝ) / n))
        = 192 ^ 2 * (Real.sqrt 2 * Real.sqrt 2) * M.σ ^ 2 *
            (Real.sqrt ((r : ℝ) / n) * Real.sqrt ((r : ℝ) / n)) := by ring
      _ = 192 ^ 2 * 2 * M.σ ^ 2 * ((r : ℝ) / n) := by
            rw [Real.mul_self_sqrt zero_le_two, Real.mul_self_sqrt (by positivity)]
  have hbound_eq :
      16 * δ_star * δ_star = (16 * 192 ^ 2 * 2) * M.σ ^ 2 * (r : ℝ) / n := by
    rw [mul_assoc, hδ_sq]
    ring
  have hexp_eq :
      -(n : ℝ) * δ_star * δ_star / (2 * M.σ ^ 2) = -(192 ^ 2 : ℝ) * (r : ℝ) := by
    rw [mul_assoc, hδ_sq]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hσ_ne : M.σ ≠ 0 := hσ_pos.ne'
    field_simp [hn_ne, hσ_ne]
  rw [hbound_eq, hexp_eq] at hmeb
  exact hmeb

/-- **Minimax Rate Theorem for Linear Regression (universal constants)**: there exist universal
positive constants `C₁, C₂ > 0`, independent of sample size `n`, dimension `d`, design `M.x`,
noise level `M.σ`, ground truth `M.f_star`, and estimator `f_hat`, such that for every linear
regression model with `0 < n` and `0 < designMatrixRank M.x` and every least-squares estimator
`f_hat`, `ℙ(‖f_hat w - M.f_star‖_n² ≤ C₁ * M.σ² * r / n) ≥ 1 - exp (-C₂ * r)`. -/
theorem linear_minimax_rate_rank_universal :
    ∃ C₁ C₂ : ℝ, C₁ > 0 ∧ C₂ > 0 ∧
      ∀ {n d : ℕ}, 0 < n →
        ∀ (M : RegressionModel n (EuclideanSpace ℝ (Fin d))),
        M.f_star ∈ linearPredictorClass d →
        0 < designMatrixRank M.x →
        ∀ (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)),
        (∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) →
        (stdGaussianPi n {w |
          (empiricalNorm n (fun i ↦ f_hat w (M.x i) - M.f_star (M.x i))) ^ 2 ≤
            C₁ * M.σ ^ 2 * (designMatrixRank M.x) / n}).toReal ≥
          1 - Real.exp (-C₂ * (designMatrixRank M.x)) :=
  ⟨16 * 192 ^ 2 * 2, 192 ^ 2, by norm_num, by norm_num,
    fun hn M hf_star hr f_hat hf_hat ↦
      linear_minimax_rate_rank_explicit hn M hf_star hr f_hat hf_hat⟩

/-- **Minimax Rate Theorem for Linear Regression** (source listing signature from
`main/pathway.tex:366–372` and Table 1): immediate specialization of
`linear_minimax_rate_rank_universal`. -/
theorem linear_minimax_rate_rank {n d : ℕ} (hn : 0 < n)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hr : 0 < designMatrixRank M.x)
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    ∃ C₁ C₂ : ℝ, C₁ > 0 ∧ C₂ > 0 ∧
      (stdGaussianPi n {w |
        (empiricalNorm n (fun i ↦ f_hat w (M.x i) - M.f_star (M.x i))) ^ 2 ≤
          C₁ * M.σ ^ 2 * (designMatrixRank M.x) / n}).toReal ≥
        1 - Real.exp (-C₂ * (designMatrixRank M.x)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, huniv⟩ := linear_minimax_rate_rank_universal
  exact ⟨C₁, C₂, hC₁, hC₂, huniv hn M hf_star hr f_hat hf_hat⟩

/-! ### 4. High-Dimensional $\ell_1$-Constrained Regression -/

/-- The $\ell_1$-constrained linear predictor class
$\mathcal{F}_R = \{x \mapsto \langle \theta, x \rangle : \|\theta\|_1 \le R\}$ on
`EuclideanSpace ℝ (Fin d)`. -/
def l1PredictorClass (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ θ ∈ l1Ball d R, f = fun x ↦ @inner ℝ _ _ θ x}

/-- Definitional unfolding of `l1PredictorClass`. -/
@[grind =]
theorem l1PredictorClass_def (d : ℕ) (R : ℝ) :
    l1PredictorClass d R =
      {f | ∃ θ ∈ l1Ball d R, f = fun x ↦ @inner ℝ _ _ θ x} := by rfl

/-- Membership characterization for `l1PredictorClass`. -/
@[simp, grind =]
theorem mem_l1PredictorClass_iff {d : ℕ} {R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ l1PredictorClass d R ↔
      ∃ θ ∈ l1Ball d R, f = fun x ↦ @inner ℝ _ _ θ x := Iff.rfl

/-- `l1PredictorClass d R` is a subset of `linearPredictorClass d`. -/
theorem l1PredictorClass_subset_linearPredictorClass (d : ℕ) (R : ℝ) :
    l1PredictorClass d R ⊆ linearPredictorClass d := by
  rintro f ⟨θ, _, rfl⟩
  exact ⟨θ, rfl⟩

/-- For `0 ≤ R`, `l1PredictorClass d R` is star-shaped around `0`. -/
theorem isStarShaped_l1PredictorClass {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    IsStarShaped (l1PredictorClass d R) := by
  refine ⟨⟨0, by simp [hR], by ext x; simp⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩ α hα0 hα1
  refine ⟨α • θ, ?_, by ext x; simp [inner_smul_left]⟩
  rw [mem_l1Ball_iff, l1norm_def] at hθ ⊢
  calc ∑ i : Fin d, |(α • θ) i|
      = α * ∑ i : Fin d, |θ i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [abs_mul, abs_of_nonneg hα0]
    _ ≤ 1 * R := mul_le_mul hα1 hθ (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) zero_le_one
    _ = R := one_mul R

/-- The empirical metric image of `l1PredictorClass d R` under a design
`x : Fin n → EuclideanSpace ℝ (Fin d)` coincides with the normalized $\ell_1$-convex hull image
`l1BallImage x R`. -/
@[simp]
theorem empiricalMetricImage_l1PredictorClass_eq_l1BallImage {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    empiricalMetricImage n x '' l1PredictorClass d R = l1BallImage x R := by
  ext v
  simp only [Set.mem_image, mem_l1PredictorClass_iff, mem_l1Ball_iff, l1BallImage_def]
  constructor
  · rintro ⟨f, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨θ, hθ, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨fun z ↦ @inner ℝ _ _ θ z, ⟨θ, hθ, rfl⟩, rfl⟩

/-- **Empirical covering number bound for the $\ell_1$-constrained predictor class**: under
column-wise normalization `columnNormBound x` (`0 < n`, `0 ≤ R`, `0 < ε`),
`coveringNumber ε (empiricalMetricImage n x '' l1PredictorClass d R)`
is at most `(2 * d + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊`. -/
theorem coveringNumber_l1PredictorClass_le {n d : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hcol : columnNormBound x) (hn : 0 < n) :
    coveringNumber ε (empiricalMetricImage n x '' l1PredictorClass d R) ≤
      (2 * d + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊ := by
  rw [empiricalMetricImage_l1PredictorClass_eq_l1BallImage]
  exact l1BallImage_coveringNumber_le hR hε x hcol hn

/-- **Empirical metric entropy bound for the $\ell_1$-constrained predictor class**: under
column-wise normalization `columnNormBound x` (`0 < n`, `0 ≤ R`, `0 < ε`),
`metricEntropy ε (empiricalMetricImage n x '' l1PredictorClass d R)`
is at most `⌈R ^ 2 / ε ^ 2⌉₊ * Real.log (2 * d + 1)`. -/
theorem metricEntropy_l1PredictorClass_le {n d : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hcol : columnNormBound x) (hn : 0 < n) :
    metricEntropy ε (empiricalMetricImage n x '' l1PredictorClass d R) ≤
      (⌈R ^ 2 / ε ^ 2⌉₊ : ℝ) * Real.log (2 * d + 1) := by
  let S := empiricalMetricImage n x '' l1PredictorClass d R
  let k : ℕ := ⌈R ^ 2 / ε ^ 2⌉₊
  have hcov : coveringNumber ε S ≤ ((2 * d + 1) ^ k : ℕ) := by
    push_cast
    exact coveringNumber_l1PredictorClass_le hR hε x hcol hn
  have hfin : coveringNumber ε S < ⊤ :=
    hcov.trans_lt (WithTop.coe_lt_top ((2 * d + 1) ^ k))
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  rw [metricEntropy_eq_log_of_coe hm.symm]
  have hbase_ge_one : (1 : ℝ) ≤ 2 * (d : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) d]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hbase_ge_one)
  · rw [← hm] at hcov
    have hm_le : m ≤ (2 * d + 1) ^ k := WithTop.coe_le_coe.mp hcov
    have hm_real_le : (m : ℝ) ≤ (2 * (d : ℝ) + 1) ^ k := by
      exact_mod_cast hm_le
    calc Real.log (m : ℝ)
        ≤ Real.log ((2 * (d : ℝ) + 1) ^ k) :=
          Real.log_le_log (by exact_mod_cast hm_pos) hm_real_le
      _ = (k : ℝ) * Real.log (2 * (d : ℝ) + 1) := Real.log_pow _ _

/-- **Empirical metric entropy bound for the localized $\ell_1$-constrained predictor ball**: under
column-wise normalization `columnNormBound x` (`0 < n`, `0 ≤ R`, `0 < ε`), for any localization
radius `δ`, `metricEntropy ε (empiricalMetricImage n x '' localizedBall (l1PredictorClass d R) δ x)`
is at most `⌈R ^ 2 / ε ^ 2⌉₊ * Real.log (2 * d + 1)`. -/
theorem metricEntropy_localizedBall_l1PredictorClass_le {n d : ℕ} {R δ ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hcol : columnNormBound x) (hn : 0 < n) :
    metricEntropy ε
        (empiricalMetricImage n x '' localizedBall (l1PredictorClass d R) δ x) ≤
      (⌈R ^ 2 / ε ^ 2⌉₊ : ℝ) * Real.log (2 * d + 1) := by
  let S := empiricalMetricImage n x '' localizedBall (l1PredictorClass d R) δ x
  let T := empiricalMetricImage n x '' l1PredictorClass d R
  let k : ℕ := ⌈R ^ 2 / ε ^ 2⌉₊
  have hsub : S ⊆ T := Set.image_mono fun _ hg ↦ hg.1
  have hcov_T : coveringNumber ε T ≤ ((2 * d + 1) ^ k : ℕ) := by
    push_cast
    exact coveringNumber_l1PredictorClass_le hR hε x hcol hn
  have hcov : coveringNumber ε S ≤ ((2 * d + 1) ^ k : ℕ) :=
    (coveringNumber_subset ε hsub).trans hcov_T
  have hfin : coveringNumber ε S < ⊤ :=
    hcov.trans_lt (WithTop.coe_lt_top ((2 * d + 1) ^ k))
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  rw [metricEntropy_eq_log_of_coe hm.symm]
  have hbase_ge_one : (1 : ℝ) ≤ 2 * (d : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) d]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hbase_ge_one)
  · rw [← hm] at hcov
    have hm_le : m ≤ (2 * d + 1) ^ k := WithTop.coe_le_coe.mp hcov
    have hm_real_le : (m : ℝ) ≤ (2 * (d : ℝ) + 1) ^ k := by
      exact_mod_cast hm_le
    calc Real.log (m : ℝ)
        ≤ Real.log ((2 * (d : ℝ) + 1) ^ k) :=
          Real.log_le_log (by exact_mod_cast hm_pos) hm_real_le
      _ = (k : ℝ) * Real.log (2 * (d : ℝ) + 1) := Real.log_pow _ _

/-! ### 5. Joint Non-Vacuity Witnesses on Concrete Linear Regression Models -/

/-- Overdetermined non-degenerate linear regression model (`n = 3`, `d = 2`, `r = 2`, `σ = 2`) with
design points `x 0 = (1, 0)`, `x 1 = (0, 1)`, `x 2 = (1, 0)` (orthogonal columns `(1, 0, 1)` and
`(0, 1, 0)` of rank `2 < 3`) and ground-truth linear predictor `f_star z = ⟨(1, 2), z⟩`. -/
noncomputable def nonDegenerateLinearRegressionModel :
    RegressionModel 3 (EuclideanSpace ℝ (Fin 2)) where
  x := ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), 0]]
  f_star := fun z ↦ @inner ℝ _ _ (WithLp.toLp 2 ![(1 : ℝ), 2]) z
  σ := 2
  hσ_pos := zero_lt_two

/-- First design point of `nonDegenerateLinearRegressionModel`. -/
@[simp]
theorem nonDegenerateLinearRegressionModel_x_zero :
    nonDegenerateLinearRegressionModel.x 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := by rfl

/-- Second design point of `nonDegenerateLinearRegressionModel`. -/
@[simp]
theorem nonDegenerateLinearRegressionModel_x_one :
    nonDegenerateLinearRegressionModel.x 1 = WithLp.toLp 2 ![(0 : ℝ), 1] := by rfl

/-- Third design point of `nonDegenerateLinearRegressionModel`. -/
@[simp]
theorem nonDegenerateLinearRegressionModel_x_two :
    nonDegenerateLinearRegressionModel.x 2 = WithLp.toLp 2 ![(1 : ℝ), 0] := by rfl

/-- Ground-truth predictor of `nonDegenerateLinearRegressionModel`. -/
@[simp]
theorem nonDegenerateLinearRegressionModel_f_star (z : EuclideanSpace ℝ (Fin 2)) :
    nonDegenerateLinearRegressionModel.f_star z =
      @inner ℝ _ _ (WithLp.toLp 2 ![(1 : ℝ), 2]) z := by rfl

/-- Noise level of `nonDegenerateLinearRegressionModel`. -/
@[simp]
theorem nonDegenerateLinearRegressionModel_σ :
    nonDegenerateLinearRegressionModel.σ = 2 := by rfl

/-- The ground-truth function of `nonDegenerateLinearRegressionModel` belongs to
`linearPredictorClass 2`. -/
theorem nonDegenerateLinearRegressionModel_f_star_mem :
    nonDegenerateLinearRegressionModel.f_star ∈ linearPredictorClass 2 :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 2], rfl⟩

/-- The design matrix of `nonDegenerateLinearRegressionModel` has rank `2`. -/
theorem designMatrixRank_nonDegenerateLinearRegressionModel :
    designMatrixRank nonDegenerateLinearRegressionModel.x = 2 := by
  have hinj : Function.Injective (designMatrixMap nonDegenerateLinearRegressionModel.x) := by
    intro θ₁ θ₂ hθ
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hθ
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hθ
    simp only [designMatrixMap_apply, nonDegenerateLinearRegressionModel_x_zero,
      nonDegenerateLinearRegressionModel_x_one, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
    ext j
    fin_cases j
    · exact h0
    · exact h1
  rw [designMatrixRank_def, LinearMap.finrank_range_of_inj hinj,
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)]

/-- Exact ordinary least-squares estimator for `nonDegenerateLinearRegressionModel`, mapping noise
`w : Fin 3 → ℝ` with response `y = nonDegenerateLinearRegressionModel.response w` to the linear
predictor with parameter `((y 0 + y 2) / 2, y 1)`. -/
noncomputable def nonDegenerateLinearLeastSquaresEstimator (w : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  let y := nonDegenerateLinearRegressionModel.response w
  fun z ↦ @inner ℝ _ _ (WithLp.toLp 2 ![(y 0 + y 2) / 2, y 1]) z

/-- Definitional unfolding of `nonDegenerateLinearLeastSquaresEstimator`. -/
@[simp]
theorem nonDegenerateLinearLeastSquaresEstimator_apply (w : Fin 3 → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    nonDegenerateLinearLeastSquaresEstimator w z =
      @inner ℝ _ _
        (WithLp.toLp 2
          ![(nonDegenerateLinearRegressionModel.response w 0 +
              nonDegenerateLinearRegressionModel.response w 2) / 2,
            nonDegenerateLinearRegressionModel.response w 1]) z := by rfl

/-- `nonDegenerateLinearLeastSquaresEstimator w` is a valid least-squares estimator over
`linearPredictorClass 2` for every noise realization `w : Fin 3 → ℝ`. -/
theorem isLeastSquaresEstimator_nonDegenerateLinearLeastSquaresEstimator (w : Fin 3 → ℝ) :
    isLeastSquaresEstimator (nonDegenerateLinearRegressionModel.response w)
      (linearPredictorClass 2) nonDegenerateLinearRegressionModel.x
      (nonDegenerateLinearLeastSquaresEstimator w) := by
  let y := nonDegenerateLinearRegressionModel.response w
  rw [isLeastSquaresEstimator_def]
  refine ⟨⟨WithLp.toLp 2 ![(y 0 + y 2) / 2, y 1], rfl⟩, ?_⟩
  rintro f ⟨θ, rfl⟩
  simp only [Fin.sum_univ_three, Fin.isValue, nonDegenerateLinearLeastSquaresEstimator_apply,
    nonDegenerateLinearRegressionModel_x_zero, nonDegenerateLinearRegressionModel_x_one,
    nonDegenerateLinearRegressionModel_x_two, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, zero_mul, add_zero, zero_add]
  nlinarith [sq_nonneg (θ 0 - (y 0 + y 2) / 2), sq_nonneg (θ 1 - y 1)]

/-- **Joint non-vacuity of `linear_minimax_rate_rank_explicit`**: all hypotheses of
`linear_minimax_rate_rank_explicit` (and hence `linear_minimax_rate_rank_universal` and
`linear_minimax_rate_rank`) are jointly satisfied on the overdetermined model
`nonDegenerateLinearRegressionModel` (`n = 3`, `d = 2`, `r = 2`, `σ = 2`) with
`nonDegenerateLinearLeastSquaresEstimator`, yielding the explicit-constant probability bound. -/
theorem linear_minimax_rate_rank_nonvacuous :
    (stdGaussianPi 3 {w |
      (empiricalNorm 3 (fun i ↦
        nonDegenerateLinearLeastSquaresEstimator w (nonDegenerateLinearRegressionModel.x i) -
          nonDegenerateLinearRegressionModel.f_star
            (nonDegenerateLinearRegressionModel.x i))) ^ 2 ≤
        (16 * 192 ^ 2 * 2) * nonDegenerateLinearRegressionModel.σ ^ 2 *
          (designMatrixRank nonDegenerateLinearRegressionModel.x) / (3 : ℕ)}).toReal ≥
      1 - Real.exp (-(192 ^ 2 : ℝ) * (designMatrixRank nonDegenerateLinearRegressionModel.x)) :=
  linear_minimax_rate_rank_explicit (by decide) nonDegenerateLinearRegressionModel
    nonDegenerateLinearRegressionModel_f_star_mem
    (by rw [designMatrixRank_nonDegenerateLinearRegressionModel]; decide)
    nonDegenerateLinearLeastSquaresEstimator
    isLeastSquaresEstimator_nonDegenerateLinearLeastSquaresEstimator

/-- **Joint non-vacuity of `master_error_bound`**: all hypotheses of `master_error_bound`
(including `satisfiesCriticalInequality` verified via `local_gaussian_complexity_bound` and
`entropyIntegral_localizedBall_linearPredictorClass_le`, and `IsStarShaped`) are jointly satisfied
on `nonDegenerateLinearRegressionModel` (`n = 3`, `d = 2`, `r = 2`, `σ = 2`) with
`F = linearPredictorClass 2` and `δ_star = t = 500`. -/
theorem master_error_bound_nonvacuous :
    (stdGaussianPi 3
      {w | (empiricalNorm 3 (fun i ↦
        nonDegenerateLinearLeastSquaresEstimator w (nonDegenerateLinearRegressionModel.x i) -
          nonDegenerateLinearRegressionModel.f_star
            (nonDegenerateLinearRegressionModel.x i))) ^ 2 ≤
        16 * 500 * 500}).toReal ≥
      1 - Real.exp (-(3 : ℕ) * 500 * 500 / (2 * nonDegenerateLinearRegressionModel.σ ^ 2)) := by
  have hshift :
      shiftedClass (linearPredictorClass 2) nonDegenerateLinearRegressionModel.f_star =
        linearPredictorClass 2 :=
    shiftedClass_linearPredictorClass_eq nonDegenerateLinearRegressionModel_f_star_mem
  have hCI :
      satisfiesCriticalInequality 3 nonDegenerateLinearRegressionModel.σ 500
        (shiftedClass (linearPredictorClass 2) nonDegenerateLinearRegressionModel.f_star)
        nonDegenerateLinearRegressionModel.x := by
    rw [satisfiesCriticalInequality_def, hshift, nonDegenerateLinearRegressionModel_σ]
    have hgc := localGaussianComplexity_linearPredictorClass_le (by decide)
      nonDegenerateLinearRegressionModel.x (by norm_num : (0 : ℝ) < 500)
    rw [designMatrixRank_nonDegenerateLinearRegressionModel] at hgc
    have hdiv :
        LocalGaussianComplexity 3 (linearPredictorClass 2) 500
            nonDegenerateLinearRegressionModel.x / 500 ≤
          ((96 * Real.sqrt 2) * 500 * Real.sqrt (2 : ℕ) / Real.sqrt (3 : ℕ)) / 500 :=
      div_le_div_of_nonneg_right hgc (by norm_num)
    refine hdiv.trans ?_
    have hsimp :
        ((96 * Real.sqrt 2) * 500 * Real.sqrt (2 : ℕ) / Real.sqrt (3 : ℕ)) / 500 =
          192 / Real.sqrt 3 := by
      push_cast
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
      field_simp [hsqrt3_ne]
      nlinarith [hsq2]
    rw [hsimp, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
    have hsq : (192 : ℝ) ^ 2 ≤ (500 / (2 * 2) * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  exact master_error_bound (by decide) nonDegenerateLinearRegressionModel (linearPredictorClass 2)
    nonDegenerateLinearRegressionModel_f_star_mem 500 (by norm_num) hCI
    (hshift.symm ▸ isStarShaped_linearPredictorClass 2) 500 le_rfl
    nonDegenerateLinearLeastSquaresEstimator
    isLeastSquaresEstimator_nonDegenerateLinearLeastSquaresEstimator

end Papers.arxiv_2602_02285
