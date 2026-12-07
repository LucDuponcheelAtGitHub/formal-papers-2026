module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.CovarianceApproxError
public import Papers.arxiv_2604_23436.CovarianceRemainderAndMean
public import Papers.arxiv_2604_23436.CovarianceStationaryLimit
public import Papers.arxiv_2604_23436.KaczmarzRegressionModel

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Online Covariance Estimation, Confidence Interval Coverage, and Concrete Instantiation

This module completes the formalization of Section 4.2 and Appendix B.10–B.14 of Wang–Du–Na
(`arXiv:2604.23436v2`), proved under standard Lean axioms:

1. **Weighted sample covariance estimator** $\hat{\Sigma}_t$ (`\eqref{exp:Xihat}`,
   `main.tex:507–510`), online update expansion, centered decomposition (`\eqref{appen:A5:equ1}`),
   and pointwise positive semidefiniteness.
2. **Lemma B.8 (`\label{appen:A4:lem2}`, `appendix.tex:1531–1536, 1620–1658`)**:
   $\mathbb{E}[\|\frac{1}{t}\sum_{i=1}^t \mathcal{L}_{1,i}\mathcal{L}_{1,i}^\top - \Sigma^\star\|]
   \lesssim (t \varphi_t)^{-1/2}$.
3. **Lemma B.9 (`\label{appen:A5:lem1}`, `appendix.tex:1541–1550, 1865–1909`)**:
   rate of $\frac{1}{t}\sum_{i=1}^t \varphi_{i-1}^{-1}(x_i - x^\star)(x_i - x^\star)^\top$ to
   $\Sigma^\star$ (`\eqref{appen:A5:equ10}`) and bounded weighted second moment
   `\eqref{appen:A5:equ19}`.
4. **Theorem 4.6 (`\label{sec4:thm1}`, `main.tex:528–533`, `appendix.tex:1561–1573`)**:
   $\mathbb{E}[\|\hat{\Sigma}_t - \Sigma^\star\|] \lesssim (t \varphi_t)^{-1/2}$.
5. **Online Confidence Interval Coverage (`main.tex:538`)**: asymptotically exact coverage for
   arbitrary $z > 0$ and for nominal significance level $q \in (0, 1)$.
6. **Concrete `d = 2` Kaczmarz Non-Vacuity Instantiation**: unconditional verification of
   Theorem 4.3, Theorem 4.6, and Confidence Interval Coverage on the streaming linear regression
   model with randomized Kaczmarz sketching (`C_φ = 1`, `φ = 501 / 1000`, `x₀ = ![1, -1]`).

## Source correspondence

- Section 4.2 (`main.tex`, lines 507–510): `weightedSampleCovEstimator`,
  `weightedSampleCovEstimator_def`, `weightedSampleCovEstimator_eq_online_decomp`,
  `posSemidef_weightedSampleCovEstimator`.
- Appendix B.10 (`appendix.tex`, lines 1511–1514): `weightedSampleCovEstimator_eq_centered_decomp`.
- Lemma B.8 (`\label{appen:A4:lem2}`, `appendix.tex`, lines 1531–1536, 1620–1658):
  `lemma_cov_martingale_limit`.
- Lemma B.9 (`\label{appen:A5:lem1}`, `appendix.tex`, lines 1541–1550, 1865–1909):
  `lemma_cov_sample_centered_bound`.
- Theorem 4.6 (`\label{sec4:thm1}`, `main.tex:528–533`, `appendix.tex:1561–1573`):
  `theorem_cov_estimator_rate`.
- Section 4.2 (`main.tex`, line 538): `confidence_interval_coverage`,
  `confidence_interval_coverage_quantile`.
- Appendix C (`appendix.tex`, lines 1986–2002): `kaczmarzRegressionModel_main_theorems`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Weighted Sample Covariance Estimator and Algebraic Decompositions -/

section EstimatorDefinitions

variable {Ω : Type*} {d : ℕ}

/-- **Weighted sample covariance estimator**
$\hat{\Sigma}_t = \frac{1}{t}\sum_{i=1}^t \frac{1}{\varphi_{i-1}}
(x_i - \bar{x}_t)(x_i - \bar{x}_t)^\top$ (`\eqref{exp:Xihat}`, `main.tex:507–508`). -/
noncomputable def weightedSampleCovEstimator (C_φ φ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
    (1 / stepSize C_φ φ (i - 1)) •
      Matrix.vecMulVec (x i ω - iterateMean x t ω).ofLp (x i ω - iterateMean x t ω).ofLp

/-- Definitional expansion of `weightedSampleCovEstimator`. -/
theorem weightedSampleCovEstimator_def (C_φ φ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    weightedSampleCovEstimator C_φ φ x t ω =
      (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (x i ω - iterateMean x t ω).ofLp
            (x i ω - iterateMean x t ω).ofLp := by rfl

/-- **Online-update expansion** of $\hat{\Sigma}_t$ (`main.tex:509–510`):
$\hat{\Sigma}_t = \frac{1}{t}\sum_{i=1}^t \varphi_{i-1}^{-1} x_i x_i^\top
- \frac{1}{t}\sum_{i=1}^t \varphi_{i-1}^{-1} (x_i \bar{x}_t^\top + \bar{x}_t x_i^\top)
+ \frac{1}{t}\sum_{i=1}^t \varphi_{i-1}^{-1} \bar{x}_t \bar{x}_t^\top$. -/
theorem weightedSampleCovEstimator_eq_online_decomp (C_φ φ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    weightedSampleCovEstimator C_φ φ x t ω =
      (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp -
      (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
          (Matrix.vecMulVec (x i ω).ofLp (iterateMean x t ω).ofLp +
            Matrix.vecMulVec (iterateMean x t ω).ofLp (x i ω).ofLp) +
      (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (iterateMean x t ω).ofLp (iterateMean x t ω).ofLp := by
  rw [weightedSampleCovEstimator_def]; ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, PiLp.sub_apply, smul_eq_mul]
  rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Centered decomposition** of $\hat{\Sigma}_t$ around any vector $x^\star$
(`\eqref{appen:A5:equ1}`, `appendix.tex:1511–1514`). -/
theorem weightedSampleCovEstimator_eq_centered_decomp (C_φ φ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    weightedSampleCovEstimator C_φ φ x t ω =
      (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (x i ω - xStar).ofLp (x i ω - xStar).ofLp +
      (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (iterateMean x t ω - xStar).ofLp (iterateMean x t ω - xStar).ofLp -
      (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (x i ω - xStar).ofLp (iterateMean x t ω - xStar).ofLp -
      (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (iterateMean x t ω - xStar).ofLp (x i ω - xStar).ofLp := by
  rw [weightedSampleCovEstimator_def]; ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, PiLp.sub_apply, smul_eq_mul]
  rw [← mul_add, ← mul_sub, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise positive semidefiniteness of $\hat{\Sigma}_t$ whenever $C_\varphi \ge 0$. -/
theorem posSemidef_weightedSampleCovEstimator {C_φ φ : ℝ} (hCφ : 0 ≤ C_φ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    (weightedSampleCovEstimator C_φ φ x t ω).PosSemidef := by
  rw [weightedSampleCovEstimator_def]
  have hsymm : ((1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
      Matrix.vecMulVec (x i ω - iterateMean x t ω).ofLp
        (x i ω - iterateMean x t ω).ofLp).IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_nonneg (by positivity) ?_
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_nonneg (one_div_nonneg.mpr (stepSize_nonneg hCφ (i - 1))) ?_
  set u := (x i ω - iterateMean x t ω).ofLp
  have hquad : v ⬝ᵥ (Matrix.vecMulVec u u *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; exact sq_nonneg _

end EstimatorDefinitions

/-! ### 2. Private Cross-Term Cauchy–Schwarz, Rate Domination, and Measurability Helpers -/

section PrivateHelpers

private lemma norm_vecMulVec_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ ≤ ‖u‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun w ↦ ?_
  have hm : (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
    apply WithLp.ofLp_injective 2; ext i
    change (Matrix.vecMulVec u.ofLp v.ofLp *ᵥ w.ofLp) i = (⟪v, w⟫_ℝ • u).ofLp i
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change ‖(Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w‖ ≤ ‖u‖ * ‖v‖ * ‖w‖
  rw [hm, norm_smul, Real.norm_eq_abs]
  calc |⟪v, w⟫_ℝ| * ‖u‖ ≤ (‖v‖ * ‖w‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v w) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖w‖ := by ring

private lemma continuous_vecMulVec_pair {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Matrix.vecMulVec p.1.ofLp p.2.ofLp) :=
  continuous_pi fun r ↦ continuous_pi fun c ↦
    ((continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).mul
      ((continuous_apply c).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) P) (hg : Integrable (fun ω ↦ g ω ^ 2) P)
    (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  set A : ℝ := ∫ ω, f ω ^ 2 ∂P; set B : ℝ := ∫ ω, g ω ^ 2 ∂P; set C : ℝ := ∫ ω, f ω * g ω ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : (0 : ℝ) ≤ ∫ ω, (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2) ∂P :=
      integral_nonneg fun ω ↦ by
        change (0 : ℝ) ≤ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2
        nlinarith [sq_nonneg (t * f ω - g ω)]
    have hsub : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) P :=
      (hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [integral_add hsub hg,
      integral_sub (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  by_cases hC0 : C ≤ 0
  · exact hC0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · push Not at hC0
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hbad := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub] at hbad
      have : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC0.ne']
      linarith
    · have hdisc := hquad (C / A)
      have hCA : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hCA] at hdisc
      have hsq : C ^ 2 ≤ A * B := by
        have h1 : C ^ 2 / A ≤ B := by linarith
        rwa [div_le_iff₀ hApos, mul_comm] at h1
      exact (Real.sqrt_sq hC0.le).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul hA B))

private lemma integral_norm_avg_cross_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {t : ℕ} (ht : 1 ≤ t) {u v : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu_sm : ∀ i ∈ Finset.Icc 1 t, AEStronglyMeasurable (u i) P)
    (hv_sm : ∀ i ∈ Finset.Icc 1 t, AEStronglyMeasurable (v i) P)
    (hu_int : ∀ i ∈ Finset.Icc 1 t, Integrable (fun ω ↦ ‖u i ω‖ ^ 2) P)
    (hv_int : ∀ i ∈ Finset.Icc 1 t, Integrable (fun ω ↦ ‖v i ω‖ ^ 2) P) :
    Integrable (fun ω ↦ (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (u i ω).ofLp (v i ω).ofLp) P ∧
      ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (u i ω).ofLp (v i ω).ofLp‖ ∂P ≤
        Real.sqrt ((1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖u i ω‖ ^ 2 ∂P) *
          Real.sqrt ((1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖v i ω‖ ^ 2 ∂P) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hprod_int : ∀ i ∈ Finset.Icc 1 t, Integrable (fun ω ↦ ‖u i ω‖ * ‖v i ω‖) P := fun i hi ↦
    (((hu_int i hi).add (hv_int i hi)).div_const 2).mono' ((hu_sm i hi).norm.mul (hv_sm i hi).norm)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖u i ω‖ - ‖v i ω‖)])
  have havg_int : Integrable (fun ω ↦ (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
      Matrix.vecMulVec (u i ω).ofLp (v i ω).ofLp) P :=
    (integrable_finsetSum (Finset.Icc 1 t) fun i hi ↦ (hprod_int i hi).mono'
      (continuous_vecMulVec_pair.comp_aestronglyMeasurable ((hu_sm i hi).prodMk (hv_sm i hi)))
      (Eventually.of_forall fun ω ↦ norm_vecMulVec_le (u i ω) (v i ω))).smul (1 / (t : ℝ))
  refine ⟨havg_int, ?_⟩
  have hstep1 : ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (u i ω).ofLp (v i ω).ofLp‖ ∂P ≤
      (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
        Real.sqrt (∫ ω, ‖u i ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖v i ω‖ ^ 2 ∂P) := by
    calc _ ≤ ∫ ω, ((1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ‖u i ω‖ * ‖v i ω‖) ∂P :=
          integral_mono havg_int.norm ((integrable_finsetSum _ hprod_int).const_mul _) fun ω ↦ by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun i _ ↦ norm_vecMulVec_le (u i ω) (v i ω))) (by positivity)
      _ = (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖u i ω‖ * ‖v i ω‖ ∂P := by
          rw [integral_const_mul, integral_finsetSum _ hprod_int]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
            integral_mul_le_sqrt_mul_sqrt (hu_int i hi) (hv_int i hi) (hprod_int i hi))
            (by positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 t)
    (fun i ↦ Real.sqrt (∫ ω, ‖u i ω‖ ^ 2 ∂P)) (fun i ↦ Real.sqrt (∫ ω, ‖v i ω‖ ^ 2 ∂P))
  simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs
  have hsum_le : ∑ i ∈ Finset.Icc 1 t,
        Real.sqrt (∫ ω, ‖u i ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖v i ω‖ ^ 2 ∂P) ≤
      Real.sqrt (∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖u i ω‖ ^ 2 ∂P) *
        Real.sqrt (∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖v i ω‖ ^ 2 ∂P) :=
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))).symm.trans_le ((Real.sqrt_le_sqrt hcs).trans_eq
        (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) _))
  refine hstep1.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrt_t : Real.sqrt (1 / (t : ℝ)) * Real.sqrt (1 / (t : ℝ)) = 1 / (t : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  calc (1 / (t : ℝ)) * (Real.sqrt (∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖u i ω‖ ^ 2 ∂P) *
          Real.sqrt (∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖v i ω‖ ^ 2 ∂P))
      = (Real.sqrt (1 / (t : ℝ)) * Real.sqrt (1 / (t : ℝ))) * _ := by rw [hsqrt_t]
    _ = _ := by ring

private lemma integral_norm_avg_outer_add_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {t : ℕ} (ht : 1 ≤ t)
    {u v : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (M : Matrix (Fin d) (Fin d) ℝ)
    (hu_sm : ∀ i ∈ Finset.Icc 1 t, AEStronglyMeasurable (u i) P)
    (hv_sm : ∀ i ∈ Finset.Icc 1 t, AEStronglyMeasurable (v i) P)
    (hu_int : ∀ i ∈ Finset.Icc 1 t, Integrable (fun ω ↦ ‖u i ω‖ ^ 2) P)
    (hv_int : ∀ i ∈ Finset.Icc 1 t, Integrable (fun ω ↦ ‖v i ω‖ ^ 2) P)
    {bA bB mU mV : ℝ}
    (hA : ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
      Matrix.vecMulVec (u i ω).ofLp (u i ω).ofLp - M‖ ∂P ≤ bA)
    (hB : ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
      Matrix.vecMulVec (v i ω).ofLp (v i ω).ofLp‖ ∂P ≤ bB)
    (hU : (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖u i ω‖ ^ 2 ∂P ≤ mU)
    (hV : (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖v i ω‖ ^ 2 ∂P ≤ mV) :
    ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
      Matrix.vecMulVec (u i ω + v i ω).ofLp (u i ω + v i ω).ofLp - M‖ ∂P ≤
      bA + bB + 2 * (Real.sqrt mU * Real.sqrt mV) := by
  let A : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
    Matrix.vecMulVec (u i ω).ofLp (u i ω).ofLp - M
  let B : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
    Matrix.vecMulVec (v i ω).ofLp (v i ω).ofLp
  let C1 : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
    Matrix.vecMulVec (u i ω).ofLp (v i ω).ofLp
  let C2 : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
    Matrix.vecMulVec (v i ω).ofLp (u i ω).ofLp
  obtain ⟨hU_int, _⟩ := integral_norm_avg_cross_le ht hu_sm hu_sm hu_int hu_int
  obtain ⟨hV_int, _⟩ := integral_norm_avg_cross_le ht hv_sm hv_sm hv_int hv_int
  obtain ⟨hC1_int, hC1_le⟩ := integral_norm_avg_cross_le ht hu_sm hv_sm hu_int hv_int
  obtain ⟨hC2_int, hC2_le⟩ := integral_norm_avg_cross_le ht hv_sm hu_sm hv_int hu_int
  have hA_n : Integrable (fun ω ↦ ‖A ω‖) P := (hU_int.sub (integrable_const M)).norm
  have hB_n : Integrable (fun ω ↦ ‖B ω‖) P := hV_int.norm
  have hC1_n : Integrable (fun ω ↦ ‖C1 ω‖) P := hC1_int.norm
  have hC2_n : Integrable (fun ω ↦ ‖C2 ω‖) P := hC2_int.norm
  have hdecomp : ∀ ω, (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (u i ω + v i ω).ofLp (u i ω + v i ω).ofLp - M =
      A ω + B ω + C1 ω + C2 ω := fun ω ↦ by
    ext p q
    simp only [A, B, C1, C2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.add_apply, smul_eq_mul]
    have hsum : ∑ i ∈ Finset.Icc 1 t,
          ((u i ω).ofLp p + (v i ω).ofLp p) * ((u i ω).ofLp q + (v i ω).ofLp q) =
        ∑ i ∈ Finset.Icc 1 t, (u i ω).ofLp p * (u i ω).ofLp q +
        ∑ i ∈ Finset.Icc 1 t, (v i ω).ofLp p * (v i ω).ofLp q +
        ∑ i ∈ Finset.Icc 1 t, (u i ω).ofLp p * (v i ω).ofLp q +
        ∑ i ∈ Finset.Icc 1 t, (v i ω).ofLp p * (u i ω).ofLp q := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  have hlhs_int : Integrable (fun ω ↦ ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
      Matrix.vecMulVec (u i ω + v i ω).ofLp (u i ω + v i ω).ofLp - M‖) P := by
    simp_rw [hdecomp]
    exact ((((hU_int.sub (integrable_const M)).add hV_int).add hC1_int).add hC2_int).norm
  have htri : ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (u i ω + v i ω).ofLp (u i ω + v i ω).ofLp - M‖ ∂P ≤
      (∫ ω, ‖A ω‖ ∂P) + (∫ ω, ‖B ω‖ ∂P) + (∫ ω, ‖C1 ω‖ ∂P) + (∫ ω, ‖C2 ω‖ ∂P) := by
    calc _ ≤ ∫ ω, (((‖A ω‖ + ‖B ω‖) + ‖C1 ω‖) + ‖C2 ω‖) ∂P :=
          integral_mono hlhs_int (((hA_n.add hB_n).add hC1_n).add hC2_n) fun ω ↦ by
            rw [hdecomp ω]
            exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ = _ := by
          have h12 : Integrable (fun ω ↦ ‖A ω‖ + ‖B ω‖) P := hA_n.add hB_n
          have h123 : Integrable (fun ω ↦ ‖A ω‖ + ‖B ω‖ + ‖C1 ω‖) P := h12.add hC1_n
          rw [integral_add h123 hC2_n, integral_add h12 hC1_n, integral_add hA_n hB_n]
  have hcross : Real.sqrt ((1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖u i ω‖ ^ 2 ∂P) *
      Real.sqrt ((1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖v i ω‖ ^ 2 ∂P) ≤
      Real.sqrt mU * Real.sqrt mV :=
    mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hV)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hC1_bd : ∫ ω, ‖C1 ω‖ ∂P ≤ Real.sqrt mU * Real.sqrt mV := hC1_le.trans hcross
  have hC2_bd : ∫ ω, ‖C2 ω‖ ∂P ≤ Real.sqrt mU * Real.sqrt mV := by
    rw [mul_comm] at hC2_le; exact hC2_le.trans hcross
  linarith [htri, hA, hB, hC1_bd, hC2_bd]

private lemma sqrt_stepSize_le_div_sqrt_mul {C_φ φ : ℝ} (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ)
    {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt (stepSize C_φ φ t) ≤ C_φ / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hφt_pos : 0 < stepSize C_φ φ t := stepSize_pos hCφ t
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos ht_pos hφt_pos)), ← Real.sqrt_mul hφt_pos.le]
  have hden : (t : ℝ) ≤ ((t : ℝ) + 1) ^ (2 * φ) :=
    calc (t : ℝ) ≤ (t : ℝ) + 1 := by linarith
      _ = ((t : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((t : ℝ) + 1) ^ (2 * φ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsq : stepSize C_φ φ t * ((t : ℝ) * stepSize C_φ φ t) ≤ C_φ ^ 2 := by
    have hpow : (((t : ℝ) + 1) ^ φ) ^ 2 = ((t : ℝ) + 1) ^ (2 * φ) := by
      rw [← Real.rpow_natCast (((t : ℝ) + 1) ^ φ) 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [show stepSize C_φ φ t * ((t : ℝ) * stepSize C_φ φ t) = (t : ℝ) * (stepSize C_φ φ t) ^ 2 by
        ring, stepSize_def, div_pow, hpow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hden (sq_nonneg C_φ)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hCφ.le)

private lemma stepSize_le_div_sqrt_mul {C_φ φ : ℝ} (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ)
    {t : ℕ} (ht : 1 ≤ t) :
    stepSize C_φ φ t ≤ (C_φ * Real.sqrt C_φ) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
  have hle : stepSize C_φ φ t ≤ C_φ :=
    (stepSize_antitone hCφ.le (by linarith) (Nat.zero_le t)).trans_eq (by simp [stepSize_def])
  calc stepSize C_φ φ t
      = Real.sqrt (stepSize C_φ φ t) * Real.sqrt (stepSize C_φ φ t) :=
        (Real.mul_self_sqrt (stepSize_nonneg hCφ.le t)).symm
    _ ≤ (C_φ / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) * Real.sqrt C_φ :=
        mul_le_mul (sqrt_stepSize_le_div_sqrt_mul hCφ hφ1 ht) (Real.sqrt_le_sqrt hle)
          (Real.sqrt_nonneg _) (by positivity)
    _ = (C_φ * Real.sqrt C_φ) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by ring

private lemma inv_mul_stepSize_le_div_sqrt_mul {C_φ φ : ℝ} (hCφ : 0 < C_φ) (hφ2 : φ < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    1 / ((t : ℝ) * stepSize C_φ φ t) ≤
      (1 / Real.sqrt (C_φ / 2)) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlo : C_φ / 2 ≤ (t : ℝ) * stepSize C_φ φ t := by
    have hpow : ((t : ℝ) + 1) ^ φ ≤ (t : ℝ) + 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hφ2.le).trans_eq (Real.rpow_one _)
    rw [stepSize_def, ← mul_div_assoc, div_le_div_iff₀ zero_lt_two (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpow hCφ.le]
  have hpos : 0 < Real.sqrt ((t : ℝ) * stepSize C_φ φ t) :=
    Real.sqrt_pos.mpr (mul_pos ht_pos (stepSize_pos (φ := φ) hCφ t))
  calc 1 / ((t : ℝ) * stepSize C_φ φ t)
      = (1 / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) /
          Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
        rw [div_div, Real.mul_self_sqrt (mul_pos ht_pos (stepSize_pos (φ := φ) hCφ t)).le]
    _ ≤ (1 / Real.sqrt (C_φ / 2)) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) :=
        div_le_div_of_nonneg_right
          (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hlo))
          hpos.le

private lemma tendsto_inv_sqrt_mul_stepSize_zero {C_φ φ : ℝ} (hCφ : 0 < C_φ) (hφ2 : φ < 1) :
    Tendsto (fun t : ℕ ↦ 1 / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℕ ↦ (1 / Real.sqrt (C_φ / 2)) *
      ((t : ℝ) + 1) ^ (-(1 - φ) / 2)) atTop (𝓝 0) := by
    have hadd : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hr := (tendsto_rpow_neg_atTop (show 0 < (1 - φ) / 2 by linarith)).comp hadd
    simpa only [Function.comp_def, neg_div, mul_zero] using hr.const_mul (1 / Real.sqrt (C_φ / 2))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlo : (C_φ / 2) * ((t : ℝ) + 1) ^ (1 - φ) ≤ (t : ℝ) * stepSize C_φ φ t := by
    rw [stepSize_def, Real.rpow_sub (by positivity), Real.rpow_one,
      ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hsqrt_lo : Real.sqrt (C_φ / 2) * ((t : ℝ) + 1) ^ ((1 - φ) / 2) ≤
      Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
    have hpow : Real.sqrt (((t : ℝ) + 1) ^ (1 - φ)) = ((t : ℝ) + 1) ^ ((1 - φ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [← hpow, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hlo
  calc 1 / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)
      ≤ 1 / (Real.sqrt (C_φ / 2) * ((t : ℝ) + 1) ^ ((1 - φ) / 2)) :=
        one_div_le_one_div_of_le (by positivity) hsqrt_lo
    _ = (1 / Real.sqrt (C_φ / 2)) * ((t : ℝ) + 1) ^ (-(1 - φ) / 2) := by
        rw [neg_div, Real.rpow_neg (by positivity), one_div, _root_.mul_inv_rev, mul_comm, one_div]

private lemma covTerms_aestronglyMeasurable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {d s τ : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    (∀ t, Measurable[ℱ t] (x t)) ∧
      (∀ i, AEStronglyMeasurable (covTermL1 μ_S τ f H xStar C_φ φ x g B S i) P) ∧
      (∀ i, AEStronglyMeasurable (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i) P) ∧
      (∀ i, AEStronglyMeasurable (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i) P) ∧
      (∀ i, AEStronglyMeasurable (covTermL2 μ_S τ f H xStar C_φ φ x B i) P) ∧
      (∀ t, AEStronglyMeasurable (fun ω ↦ iterateMean x t ω - xStar) P) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  obtain ⟨hB₀s, _, hZstar_lo, _⟩ := lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess
    hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t) := fun t ↦ (hHess.2.2.2 t).2.1.measurable
  have hx_meas : ∀ t, Measurable[ℱ t] (x t) := fun t ↦
    htraj.measurable_iterate (fun j ↦ (hGrad.2.2.2 j).2.1.measurable) hH_meas
      (fun j r ↦ (hSketch.2.2.2.2.2.2 j).2.2.1 r) t
  have hB_meas : ∀ t, Measurable[ℱ t] (B t) := fun t ↦ htraj.measurable_hessianAvg hH_meas t
  have hMD_new := isMartingaleDifference_newtonNoise hf hGrad hSketch hx_meas hB_meas hH_meas
    (fun k ↦ Eventually.of_forall fun ω ↦ by
      rw [htraj.2.1 k ω]
      exact (hessianAvg_bounds hf.1 hf.2.1.le hB₀s hB₀
        (fun j ↦ hModel.hessianEst_bounds j ω) k).1)
    (fun k ↦ Eventually.of_forall fun ω ↦ by
      rw [htraj.2.1 k ω]
      exact (hessianAvg_bounds hf.1 hf.2.1.le hB₀s hB₀
        (fun j ↦ hModel.hessianEst_bounds j ω) k).2.1)
  have hMD_st := (isMartingaleDifference_stationaryNewtonNoise hModel hSketch hxStar hZstar_lo).1
  have hL1_sm : ∀ i, AEStronglyMeasurable (covTermL1 μ_S τ f H xStar C_φ φ x g B S i) P :=
    fun i ↦ by
      rw [show covTermL1 μ_S τ f H xStar C_φ φ x g B S i = _ from
        funext fun ω ↦ covTermL1_def μ_S τ f H xStar C_φ φ x g B S i ω]
      exact (Finset.aestronglyMeasurable_fun_sum (Finset.range i) fun k _ ↦
        ((stepTransProd (stepSize C_φ φ) (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i
          (k + 1)).toEuclideanLin.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
          ((hMD_new.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable).const_smul
          (stepSize C_φ φ k : ℝ)).const_smul (1 / Real.sqrt (stepSize C_φ φ (i - 1)) : ℝ)
  have hL1T_sm : ∀ i, AEStronglyMeasurable (covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i) P :=
    fun i ↦ by
      rw [show covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i = _ from
        funext fun ω ↦ covTermL1Tilde_def μ_S τ H F xStar C_φ φ ξ S i ω]
      exact (Finset.aestronglyMeasurable_fun_sum (Finset.range i) fun k _ ↦
        ((stepTransProd (stepSize C_φ φ) (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) i
          (k + 1)).toEuclideanLin.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
          ((hMD_st.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable).const_smul
          (stepSize C_φ φ k : ℝ)).const_smul (1 / Real.sqrt (stepSize C_φ φ (i - 1)) : ℝ)
  have hL1H_sm : ∀ i, AEStronglyMeasurable (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i) P :=
    fun i ↦ by
      have heq : covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i = fun ω ↦
          covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω -
            covTermL1Tilde μ_S τ H F xStar C_φ φ ξ S i ω :=
        funext fun ω ↦
          eq_sub_of_add_eq' (covTermL1_eq_add μ_S τ f H F xStar C_φ φ ξ x g B S i ω).symm
      rw [heq]; exact (hL1_sm i).sub (hL1T_sm i)
  have hBstar : IsUnit (H xStar) := (posDef_of_smul_one_le hf.1 (hf.2.2.2.2.1 xStar).1).isUnit
  have hL2_sm : ∀ i, AEStronglyMeasurable (covTermL2 μ_S τ f H xStar C_φ φ x B i) P := fun i ↦ by
    have heq : covTermL2 μ_S τ f H xStar C_φ φ x B i = fun ω ↦
        (1 / Real.sqrt (stepSize C_φ φ (i - 1))) • (x i ω - xStar) -
          covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω :=
      funext fun ω ↦ eq_sub_of_add_eq'
        (scaled_iterate_error_eq_L1_add_L2 (f := f) hBstar htraj i ω).symm
    rw [heq]
    exact ((((hx_meas i).mono (ℱ.le i) le_rfl).sub measurable_const).aestronglyMeasurable.const_smul
      (1 / Real.sqrt (stepSize C_φ φ (i - 1)) : ℝ)).sub (hL1_sm i)
  have hmean_sm : ∀ t, AEStronglyMeasurable (fun ω ↦ iterateMean x t ω - xStar) P := fun t ↦ by
    have heq : (fun ω ↦ iterateMean x t ω - xStar) =
        fun ω ↦ (1 / (t : ℝ)) • (∑ i ∈ Finset.Icc 1 t, x i ω) - xStar :=
      funext fun ω ↦ by rw [iterateMean_def]
    rw [heq]
    exact ((Finset.aestronglyMeasurable_fun_sum (Finset.Icc 1 t) fun i _ ↦
      ((hx_meas i).mono (ℱ.le i) le_rfl).aestronglyMeasurable).const_smul (1 / (t : ℝ))).sub
      aestronglyMeasurable_const
  exact ⟨hx_meas, hL1_sm, hL1T_sm, hL1H_sm, hL2_sm, hmean_sm⟩

private lemma hessNoiseMomentBound_two_of_four {Ω Ξ : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {d s τ : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L C_H1 C_H2 : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2) :
    HessNoiseMomentBound P ℱ H xStar x H_est 2 1 ((2 * Υ_H) ^ 2 + 1) := by
  have hf := hModel.2.1.1
  refine ⟨one_le_two, one_pos, by positivity, fun t ↦ ?_⟩
  obtain ⟨hH_int, hH_sm, hdiff4_int, hH_ce, _⟩ := hHess.2.2.2 t
  have hpt : ∀ ω, ‖H_est t ω - H (x t ω)‖ ^ (2 : ℝ) ≤ (2 * Υ_H) ^ 2 := fun ω ↦ by
    have h1 := norm_le_of_smul_bounds hf.1 hf.2.1.le (hModel.hessianEst_bounds t ω).2.1
      (hModel.hessianEst_bounds t ω).2.2
    have h2 := norm_le_of_smul_bounds hf.1 hf.2.1.le (hf.2.2.2.2.1 (x t ω)).1
      (hf.2.2.2.2.1 (x t ω)).2
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  have hdiff2_int : Integrable (fun ω ↦ ‖H_est t ω - H (x t ω)‖ ^ (2 : ℝ)) P := by
    have heq : (fun ω ↦ ‖H_est t ω - H (x t ω)‖ ^ (2 : ℝ)) =
        fun ω ↦ Real.sqrt (‖H_est t ω - H (x t ω)‖ ^ (4 : ℝ)) := by
      ext ω; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    refine (integrable_const ((2 * Υ_H) ^ 2)).mono'
      (heq ▸ Real.continuous_sqrt.comp_aestronglyMeasurable hdiff4_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt ω)
  refine ⟨hH_int, hH_sm, hdiff2_int, hH_ce, ?_⟩
  have hmono := condExp_mono (m := ℱ t) hdiff2_int (integrable_const ((2 * Υ_H) ^ 2))
    (Eventually.of_forall hpt)
  rw [condExp_const (ℱ.le t)] at hmono
  filter_upwards [hmono] with ω hω
  exact hω.trans (by linarith [Real.rpow_nonneg (norm_nonneg (x t ω - xStar)) (2 : ℝ)])

end PrivateHelpers

/-! ### 3. Lemma B.8, Lemma B.9, and Theorem 4.6 -/

section MainCovarianceBounds

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}
  {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
  {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
  {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

/-- **Lemma B.8 (`\label{appen:A4:lem2}`, `appendix.tex:1531–1536, 1620–1658`)**:
under the Theorem 4.6 hypotheses, the martingale-noise outer-product average converges to
$\Sigma^\star$ in `L¹` at rate $O((t \varphi_t)^{-1/2})$. -/
theorem lemma_cov_martingale_limit
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      ∫ ω, ‖(1 / (t : ℝ)) •
        ∑ i ∈ Finset.Icc 1 t,
          Matrix.vecMulVec (covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω).ofLp
            (covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω).ofLp -
        newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ‖ ∂P ≤
      C / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
  obtain ⟨_, _, hL1T_sm, hL1H_sm, _, _⟩ := covTerms_aestronglyMeasurable hModel hxStar hGrad
    hHess hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨hL1T_int, C_T2, hCT2, hL1T_bd⟩ := covTermL1Tilde_sq_bound hModel hxStar hGrad hHess
    hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨C_st, hCst, hst_bd⟩ := lemma_cov_stationary_limit hModel hxStar hGrad hHess hSketch
    htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨C_ap, hCap, hL1H_int, hap_bd⟩ := lemma_cov_approx_error_bound hModel hxStar hGrad hHess
    hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  set C_tot : ℝ := C_st + C_ap * (C_φ * Real.sqrt C_φ) + 2 * Real.sqrt (C_T2 * C_ap) * C_φ
  refine ⟨C_tot, by positivity, fun t ht ↦ ?_⟩
  have hmain := integral_norm_avg_outer_add_sub_le ht
    (newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ)
    (fun i _ ↦ hL1T_sm i) (fun i _ ↦ hL1H_sm i)
    (fun i hi ↦ hL1T_int i (Finset.mem_Icc.mp hi).1)
    (fun i hi ↦ hL1H_int i (Finset.mem_Icc.mp hi).1)
    (hst_bd t ht) ((hap_bd t ht).1.trans (hap_bd t ht).2)
    (hL1T_bd t ht) (hap_bd t ht).2
  simp_rw [← covTermL1_eq_add μ_S τ f H F xStar C_φ φ ξ x g B S] at hmain
  have h1 : C_ap * stepSize C_φ φ t ≤
      (C_ap * (C_φ * Real.sqrt C_φ)) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) :=
    (mul_le_mul_of_nonneg_left (stepSize_le_div_sqrt_mul hCφ hφ1 ht) hCap.le).trans_eq (by ring)
  have h2 : Real.sqrt C_T2 * Real.sqrt (C_ap * stepSize C_φ φ t) ≤
      (Real.sqrt (C_T2 * C_ap) * C_φ) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
    calc Real.sqrt C_T2 * Real.sqrt (C_ap * stepSize C_φ φ t)
        = Real.sqrt (C_T2 * C_ap) * Real.sqrt (stepSize C_φ φ t) := by
          rw [Real.sqrt_mul hCap.le, Real.sqrt_mul hCT2.le]; ring
      _ ≤ Real.sqrt (C_T2 * C_ap) * (C_φ / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) :=
          mul_le_mul_of_nonneg_left (sqrt_stepSize_le_div_sqrt_mul hCφ hφ1 ht)
            (Real.sqrt_nonneg _)
      _ = _ := by ring
  calc _ ≤ C_st / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) +
          (C_ap * (C_φ * Real.sqrt C_φ)) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) +
          2 * ((Real.sqrt (C_T2 * C_ap) * C_φ) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) := by
        linarith [hmain, h1, h2]
    _ = C_tot / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by dsimp [C_tot]; ring

/-- **Lemma B.9 (`\label{appen:A5:lem1}`, `appendix.tex:1541–1550, 1865–1909`)**:
under the Theorem 4.6 hypotheses, the centered weighted sample covariance matrix converges to
$\Sigma^\star$ at rate $O((t \varphi_t)^{-1/2})$ (`\eqref{appen:A5:equ10}`), and the weighted
average second moment $\frac{1}{t}\sum_{i=1}^t \varphi_{i-1}^{-1}\mathbb{E}[\|x_i - x^\star\|^2]$
is uniformly bounded (`\eqref{appen:A5:equ19}`). -/
theorem lemma_cov_sample_centered_bound
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      ∫ ω, ‖(1 / (t : ℝ)) •
        ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (x i ω - xStar).ofLp (x i ω - xStar).ofLp -
        newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ‖ ∂P ≤
        C / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) ∧
      (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
        (1 / stepSize C_φ φ (i - 1)) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂P ≤ C := by
  have hf := hModel.2.1.1
  have hBstar : IsUnit (H xStar) := (posDef_of_smul_one_le hf.1 (hf.2.2.2.2.1 xStar).1).isUnit
  obtain ⟨hx_meas, hL1_sm, _, _, hL2_sm, _⟩ := covTerms_aestronglyMeasurable hModel hxStar hGrad
    hHess hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨C_8, hC8, hB8⟩ := lemma_cov_martingale_limit hModel hxStar hGrad hHess hSketch htraj
    hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨C_1, hC1, hL1_int, hL1_bd⟩ := covTermL1_sq_avg_bound hModel hxStar hGrad hHess hSketch
    htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨C_2, hC2, hL2_int, hL2_bd⟩ := lemma_cov_remainder_bound hModel hxStar hGrad hHess hSketch
    htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  set C_rate : ℝ := C_8 + C_2 * (C_φ * Real.sqrt C_φ) + 2 * Real.sqrt (C_1 * C_2) * C_φ
  set C_sq : ℝ := 2 * C_1 + 2 * C_2 * C_φ
  refine ⟨max C_rate C_sq, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht ↦ ?_⟩
  constructor
  · have hmain := integral_norm_avg_outer_add_sub_le ht
      (newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ)
      (fun i _ ↦ hL1_sm i) (fun i _ ↦ hL2_sm i)
      (fun i hi ↦ hL1_int i (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hL2_int i (Finset.mem_Icc.mp hi).1)
      (hB8 t ht) ((hL2_bd t ht).1.trans (hL2_bd t ht).2)
      (hL1_bd t ht) (hL2_bd t ht).2
    have hscaled : ∀ i ω,
        Matrix.vecMulVec
          (covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω +
            covTermL2 μ_S τ f H xStar C_φ φ x B i ω).ofLp
          (covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω +
            covTermL2 μ_S τ f H xStar C_φ φ x B i ω).ofLp =
        (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (x i ω - xStar).ofLp (x i ω - xStar).ofLp := fun i ω ↦ by
      rw [← scaled_iterate_error_eq_L1_add_L2 (f := f) hBstar htraj i ω]
      ext p q
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : (1 / Real.sqrt (stepSize C_φ φ (i - 1))) *
          (1 / Real.sqrt (stepSize C_φ φ (i - 1))) = 1 / stepSize C_φ φ (i - 1) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (stepSize_nonneg hCφ.le (i - 1))]
      calc _ = ((1 / Real.sqrt (stepSize C_φ φ (i - 1))) *
              (1 / Real.sqrt (stepSize C_φ φ (i - 1)))) *
              ((x i ω - xStar).ofLp p * (x i ω - xStar).ofLp q) := by ring
        _ = _ := by rw [hsq]
    simp_rw [hscaled] at hmain
    have h1 : C_2 * stepSize C_φ φ t ≤
        (C_2 * (C_φ * Real.sqrt C_φ)) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) :=
      (mul_le_mul_of_nonneg_left (stepSize_le_div_sqrt_mul hCφ hφ1 ht) hC2.le).trans_eq (by ring)
    have h2 : Real.sqrt C_1 * Real.sqrt (C_2 * stepSize C_φ φ t) ≤
        (Real.sqrt (C_1 * C_2) * C_φ) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
      calc Real.sqrt C_1 * Real.sqrt (C_2 * stepSize C_φ φ t)
          = Real.sqrt (C_1 * C_2) * Real.sqrt (stepSize C_φ φ t) := by
            rw [Real.sqrt_mul hC2.le, Real.sqrt_mul hC1.le]; ring
        _ ≤ Real.sqrt (C_1 * C_2) * (C_φ / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) :=
            mul_le_mul_of_nonneg_left (sqrt_stepSize_le_div_sqrt_mul hCφ hφ1 ht)
              (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hle : ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t, (1 / stepSize C_φ φ (i - 1)) •
          Matrix.vecMulVec (x i ω - xStar).ofLp (x i ω - xStar).ofLp -
          newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ‖ ∂P ≤
        C_rate / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
      calc _ ≤ C_8 / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) +
              (C_2 * (C_φ * Real.sqrt C_φ)) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) +
              2 * ((Real.sqrt (C_1 * C_2) * C_φ) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) := by
            linarith [hmain, h1, h2]
        _ = C_rate / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by dsimp [C_rate]; ring
    exact hle.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · have hterm_le : ∀ i ∈ Finset.Icc 1 t,
        (1 / stepSize C_φ φ (i - 1)) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂P ≤
          2 * ∫ ω, ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2 ∂P +
          2 * ∫ ω, ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2 ∂P := fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hpt : ∀ ω, (1 / stepSize C_φ φ (i - 1)) * ‖x i ω - xStar‖ ^ 2 ≤
          2 * ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2 +
          2 * ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2 := fun ω ↦ by
        have hnorm : (1 / stepSize C_φ φ (i - 1)) * ‖x i ω - xStar‖ ^ 2 =
            ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω +
              covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2 := by
          rw [← scaled_iterate_error_eq_L1_add_L2 (f := f) hBstar htraj i ω, norm_smul,
            Real.norm_of_nonneg (by positivity), mul_pow, _root_.one_div_pow,
            Real.sq_sqrt (stepSize_nonneg hCφ.le (i - 1))]
        rw [hnorm]
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω)
            (covTermL2 μ_S τ f H xStar C_φ φ x B i ω)) 2
        nlinarith [sq_nonneg (‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ -
          ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖)]
      have hdom := ((hL1_int i hi1).const_mul 2).add ((hL2_int i hi1).const_mul 2)
      have hx2_int : Integrable (fun ω ↦ (1 / stepSize C_φ φ (i - 1)) * ‖x i ω - xStar‖ ^ 2) P :=
        hdom.mono' (((((hx_meas i).mono (ℱ.le i) le_rfl).sub
          measurable_const).aestronglyMeasurable.norm.pow 2).const_mul _)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg
              (one_div_nonneg.mpr (stepSize_nonneg hCφ.le (i - 1))) (sq_nonneg _))]
            exact hpt ω)
      rw [← integral_const_mul]
      calc _ ≤ ∫ ω, (2 * ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2 +
              2 * ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2) ∂P :=
            integral_mono hx2_int hdom hpt
        _ = _ := by
            rw [integral_add ((hL1_int i hi1).const_mul 2) ((hL2_int i hi1).const_mul 2),
              integral_const_mul, integral_const_mul]
    have hφt_le : stepSize C_φ φ t ≤ C_φ :=
      (stepSize_antitone hCφ.le (by linarith) (Nat.zero_le t)).trans_eq (by simp [stepSize_def])
    have hle_sq : (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
          (1 / stepSize C_φ φ (i - 1)) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂P ≤ C_sq := by
      calc _ ≤ (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
              (2 * ∫ ω, ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2 ∂P +
                2 * ∫ ω, ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
        _ = 2 * ((1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
                ∫ ω, ‖covTermL1 μ_S τ f H xStar C_φ φ x g B S i ω‖ ^ 2 ∂P) +
            2 * ((1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
                ∫ ω, ‖covTermL2 μ_S τ f H xStar C_φ φ x B i ω‖ ^ 2 ∂P) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ 2 * C_1 + 2 * (C_2 * stepSize C_φ φ t) := by linarith [hL1_bd t ht, (hL2_bd t ht).2]
        _ ≤ C_sq := by dsimp [C_sq]; nlinarith [hC2]
    exact hle_sq.trans (le_max_right _ _)

/-- **Theorem 4.6 (`\label{sec4:thm1}`, `main.tex:528–533`, `appendix.tex:1561–1573`)**:
under the conditions of Lemma 4.5, the online weighted sample covariance estimator $\hat{\Sigma}_t$
satisfies $\mathbb{E}[\|\hat{\Sigma}_t - \Sigma^\star\|] \le C / \sqrt{t \varphi_t}$
for all $t \ge 1$. -/
theorem theorem_cov_estimator_rate
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      ∫ ω, ‖weightedSampleCovEstimator C_φ φ x t ω -
        newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ‖ ∂P ≤
      C / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
  obtain ⟨hB₀s, hSketch1, _⟩ := lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch
    htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hx0_rpow : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ (4 : ℝ)) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx0
  obtain ⟨hx_meas, _, _, _, _, _, hx_2, _, _⟩ :=
    trajectory_properties hModel hxStar hGrad (by norm_num) hSketch1 htraj hB₀s hB₀ hx0_rpow
  obtain ⟨_, _, _, _, _, hmean_sm⟩ := covTerms_aestronglyMeasurable hModel hxStar hGrad hHess
    hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨C_9, hC9, hB9⟩ := lemma_cov_sample_centered_bound hModel hxStar hGrad hHess hSketch htraj
    hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨C_10, hC10, hmean_int, hB10⟩ := lemma_cov_mean_error_bound hModel hxStar hGrad hHess
    hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  set C_tot : ℝ := C_9 + C_10 / Real.sqrt (C_φ / 2) + 2 * Real.sqrt (C_9 * C_10)
  refine ⟨C_tot, by positivity, fun t ht ↦ ?_⟩
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun i ω ↦ (1 / Real.sqrt (stepSize C_φ φ (i - 1))) • (x i ω - xStar)
  let v : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun i ω ↦ (1 / Real.sqrt (stepSize C_φ φ (i - 1))) • (-(iterateMean x t ω - xStar))
  have hvv_scale : ∀ (i : ℕ) (a b : EuclideanSpace ℝ (Fin d)),
      Matrix.vecMulVec ((1 / Real.sqrt (stepSize C_φ φ (i - 1))) • a).ofLp
        ((1 / Real.sqrt (stepSize C_φ φ (i - 1))) • b).ofLp =
      (1 / stepSize C_φ φ (i - 1)) • Matrix.vecMulVec a.ofLp b.ofLp := fun i a b ↦ by
    ext p q
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq : (1 / Real.sqrt (stepSize C_φ φ (i - 1))) *
        (1 / Real.sqrt (stepSize C_φ φ (i - 1))) = 1 / stepSize C_φ φ (i - 1) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (stepSize_nonneg hCφ.le (i - 1))]
    calc _ = ((1 / Real.sqrt (stepSize C_φ φ (i - 1))) *
            (1 / Real.sqrt (stepSize C_φ φ (i - 1)))) * (a.ofLp p * b.ofLp q) := by ring
      _ = _ := by rw [hsq]
  have hu_sq : ∀ i ω, ‖u i ω‖ ^ 2 = (1 / stepSize C_φ φ (i - 1)) * ‖x i ω - xStar‖ ^ 2 :=
    fun i ω ↦ by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, _root_.one_div_pow,
        Real.sq_sqrt (stepSize_nonneg hCφ.le (i - 1))]
  have hv_sq : ∀ i ω, ‖v i ω‖ ^ 2 =
      (1 / stepSize C_φ φ (i - 1)) * ‖iterateMean x t ω - xStar‖ ^ 2 :=
    fun i ω ↦ by
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_neg, mul_pow,
        _root_.one_div_pow, Real.sq_sqrt (stepSize_nonneg hCφ.le (i - 1))]
  have hA_bd : ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (u i ω).ofLp (u i ω).ofLp -
        newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ‖ ∂P ≤
      C_9 / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
    have hvv_u : ∀ i ω, Matrix.vecMulVec (u i ω).ofLp (u i ω).ofLp =
        (1 / stepSize C_φ φ (i - 1)) • Matrix.vecMulVec (x i ω - xStar).ofLp
          (x i ω - xStar).ofLp := fun i ω ↦ hvv_scale i (x i ω - xStar) (x i ω - xStar)
    simp_rw [hvv_u]; exact (hB9 t ht).1
  have hB_bd : ∫ ω, ‖(1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (v i ω).ofLp (v i ω).ofLp‖ ∂P ≤
      C_10 / ((t : ℝ) * stepSize C_φ φ t) := by
    have hvv_neg : ∀ i ω, Matrix.vecMulVec (v i ω).ofLp (v i ω).ofLp =
        (1 / stepSize C_φ φ (i - 1)) • Matrix.vecMulVec (iterateMean x t ω - xStar).ofLp
          (iterateMean x t ω - xStar).ofLp := fun i ω ↦ by
      rw [show Matrix.vecMulVec (v i ω).ofLp (v i ω).ofLp =
          (1 / stepSize C_φ φ (i - 1)) • Matrix.vecMulVec (-(iterateMean x t ω - xStar)).ofLp
            (-(iterateMean x t ω - xStar)).ofLp from
        hvv_scale i (-(iterateMean x t ω - xStar)) (-(iterateMean x t ω - xStar))]
      ext p q
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.neg_apply, smul_eq_mul]; ring
    simp_rw [hvv_neg]; exact (hB10 t ht).1.trans (hB10 t ht).2
  have hU_bd : (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖u i ω‖ ^ 2 ∂P ≤ C_9 := by
    simp_rw [hu_sq, integral_const_mul]; exact (hB9 t ht).2
  have hV_bd : (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, ∫ ω, ‖v i ω‖ ^ 2 ∂P ≤
      C_10 / ((t : ℝ) * stepSize C_φ φ t) := by
    simp_rw [hv_sq, integral_const_mul]; exact (hB10 t ht).2
  have hmain := integral_norm_avg_outer_add_sub_le (u := u) (v := v) ht
    (newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ)
    (fun i _ ↦ (((hx_meas i).mono (ℱ.le i) le_rfl).sub
      measurable_const).aestronglyMeasurable.const_smul
      (1 / Real.sqrt (stepSize C_φ φ (i - 1)) : ℝ))
    (fun i _ ↦ (hmean_sm t).neg.const_smul (1 / Real.sqrt (stepSize C_φ φ (i - 1)) : ℝ))
    (fun i _ ↦ by simp_rw [hu_sq]; exact (hx_2 i).const_mul _)
    (fun i _ ↦ by simp_rw [hv_sq]; exact (hmean_int t ht).const_mul _)
    hA_bd hB_bd hU_bd hV_bd
  have hsum_eq : ∀ ω, (1 / (t : ℝ)) • ∑ i ∈ Finset.Icc 1 t,
        Matrix.vecMulVec (u i ω + v i ω).ofLp (u i ω + v i ω).ofLp =
      weightedSampleCovEstimator C_φ φ x t ω := fun ω ↦ by
    rw [weightedSampleCovEstimator_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd : u i ω + v i ω = (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
        (x i ω - iterateMean x t ω) := by
      dsimp [u, v]; rw [← smul_add]; congr 1; abel
    rw [hadd, hvv_scale]
  simp_rw [hsum_eq] at hmain
  have hB_rate : C_10 / ((t : ℝ) * stepSize C_φ φ t) ≤
      (C_10 / Real.sqrt (C_φ / 2)) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
    rw [show C_10 / ((t : ℝ) * stepSize C_φ φ t) = C_10 * (1 / ((t : ℝ) * stepSize C_φ φ t)) by
      ring]
    exact (mul_le_mul_of_nonneg_left (inv_mul_stepSize_le_div_sqrt_mul hCφ hφ2 ht)
      hC10.le).trans_eq (by ring)
  have hcross_eq : Real.sqrt C_9 * Real.sqrt (C_10 / ((t : ℝ) * stepSize C_φ φ t)) =
      Real.sqrt (C_9 * C_10) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by
    rw [Real.sqrt_div hC10.le, ← mul_div_assoc, ← Real.sqrt_mul hC9.le]
  calc _ ≤ C_9 / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) +
          (C_10 / Real.sqrt (C_φ / 2)) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) +
          2 * (Real.sqrt (C_9 * C_10) / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) := by
        linarith [hmain, hB_rate, hcross_eq]
    _ = C_tot / Real.sqrt ((t : ℝ) * stepSize C_φ φ t) := by dsimp [C_tot]; ring

end MainCovarianceBounds

/-! ### 4. Online Confidence Interval Coverage (`main.tex:538`) -/

section ConfidenceIntervals

private lemma exists_stdNormal_ci_critical_value {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ z > 0, (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - q := by
  let μ := ProbabilityTheory.gaussianReal 0 1
  have hno : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  let g : ℝ → ℝ := fun z ↦ ProbabilityTheory.cdf μ z - ProbabilityTheory.cdf μ (-z)
  have hg_cont : Continuous g :=
    (Measure.continuous_cdf_of_noAtoms μ).sub
      ((Measure.continuous_cdf_of_noAtoms μ).comp continuous_neg)
  have hg_eq : ∀ z : ℝ, 0 ≤ z → μ.real (Set.Icc (-z) z) = g z := fun z hz ↦ by
    have hIcc : μ (Set.Icc (-z) z) = μ (Set.Ioc (-z) z) := by
      have hu : Set.Icc (-z) z = {-z} ∪ Set.Ioc (-z) z := by
        ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · intro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨le_rfl, by linarith⟩
          · exact ⟨h1.le, h2⟩
      exact le_antisymm
        ((hu ▸ measure_union_le {-z} (Set.Ioc (-z) z)).trans (by simp [measure_singleton]))
        (measure_mono Set.Ioc_subset_Icc_self)
    have hIic : μ.real (Set.Iic z) = μ.real (Set.Iic (-z)) + μ.real (Set.Ioc (-z) z) := by
      have hu : Set.Iic z = Set.Iic (-z) ∪ Set.Ioc (-z) z :=
        (Set.Iic_union_Ioc_eq_Iic (by linarith : -z ≤ z)).symm
      rw [hu, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
    rw [Measure.real, hIcc, ← Measure.real_def]
    dsimp [g]; rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]; linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hg_top : Tendsto g atTop (𝓝 1) := by
    have h1 := ProbabilityTheory.tendsto_cdf_atTop μ
    have h2 := (ProbabilityTheory.tendsto_cdf_atBot μ).comp tendsto_neg_atTop_atBot
    simpa only [Function.comp_def, sub_zero] using h1.sub h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg_top.eventually
    (lt_mem_nhds (by linarith [hq.1] : 1 - q < 1)))
  have hM : 0 ≤ max N 0 ∧ 1 - q < g (max N 0) := ⟨le_max_right _ _, hN _ (le_max_left _ _)⟩
  obtain ⟨z, hz_mem, hgz⟩ := intermediate_value_Icc hM.1 hg_cont.continuousOn
    ⟨by rw [hg0]; linarith [hq.2], hM.2.le⟩
  have hz_pos : 0 < z := lt_of_le_of_ne hz_mem.1 fun h0 ↦ by
    rw [← h0, hg0] at hgz; linarith [hq.2]
  exact ⟨z, hz_pos, (hg_eq z hz_mem.1).trans hgz⟩

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}
  {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
  {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
  {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

/-- **Asymptotically valid online confidence interval coverage (`main.tex:538`)**:
under the Theorem 4.6 hypotheses, for any direction `w` with strictly positive limiting variance
`0 < ⟪w, Σ⋆ w⟫_ℝ` and any half-width `z > 0`, the online confidence interval
`[wᵀ x_t ± z √(φ_t wᵀ \hat{\Sigma}_t w)]` covers `wᵀ x★` with asymptotic probability
`(gaussianReal 0 1).real [-z, z]`. -/
theorem confidence_interval_coverage
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H))
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : 0 < ⟪w, (newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ).toEuclideanLin w⟫_ℝ)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t ↦ P.real {ω | |⟪w, x t ω - xStar⟫_ℝ| ≤
        z * Real.sqrt (stepSize C_φ φ t *
          ⟪w, (weightedSampleCovEstimator C_φ φ x t ω).toEuclideanLin w⟫_ℝ)})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  set SigmaStar := newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ
  set σ : ℝ := Real.sqrt ⟪w, SigmaStar.toEuclideanLin w⟫_ℝ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hw
  have hσ_sq : σ ^ 2 = ⟪w, SigmaStar.toEuclideanLin w⟫_ℝ := Real.sq_sqrt hw.le
  have hw_norm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_left] at hw; exact lt_irrefl 0 hw)
  obtain ⟨hB₀s, hSketch1, _, _⟩ := lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess
    hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨hx_meas, _, _, _, _, hmean_sm⟩ := covTerms_aestronglyMeasurable hModel hxStar hGrad hHess
    hSketch htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hx0_rpow : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ (4 : ℝ)) P := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx0
  have hAN := asymptotic_normality_onlineNewton hModel hxStar hGrad (by norm_num)
    (hessNoiseMomentBound_two_of_four hModel hHess) hSketch1 htraj hB₀s hB₀ hCφ hφ1
    hφ2.le (fun h ↦ absurd h hφ2.ne) hx0_rpow hτ hτ_cond
  let X : ℕ → Ω → ℝ := fun t ω ↦ (1 / Real.sqrt (stepSize C_φ φ t)) * ⟪w, x t ω - xStar⟫_ℝ
  let s : ℕ → Ω → ℝ := fun t ω ↦
    Real.sqrt ⟪w, (weightedSampleCovEstimator C_φ φ x t ω).toEuclideanLin w⟫_ℝ
  have hX_clt : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
    have hdir := (tendstoInDistribution_centeredGaussian_iff_forall_inner hAN.2.1.1
      hAN.1.forall_aemeasurable).mp hAN.1 w
    have hvar : Real.toNNReal (w.ofLp ⬝ᵥ SigmaStar *ᵥ w.ofLp) =
        NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
      apply NNReal.eq
      have hdot : w.ofLp ⬝ᵥ SigmaStar *ᵥ w.ofLp = ⟪w, SigmaStar.toEuclideanLin w⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
      rw [hdot, Real.coe_toNNReal _ hw.le, NNReal.coe_mk, hσ_sq]
    rw [hvar] at hdir
    exact hdir.congr (fun t ↦ Eventually.of_forall fun ω ↦ by
      dsimp [X]; rw [inner_smul_left, real_inner_comm]; simp) EventuallyEq.rfl
  have hquad_nn : ∀ t ω, 0 ≤ ⟪w, (weightedSampleCovEstimator C_φ φ x t ω).toEuclideanLin w⟫_ℝ :=
    fun t ω ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      change 0 ≤ star w.ofLp ⬝ᵥ (weightedSampleCovEstimator C_φ φ x t ω *ᵥ w.ofLp)
      exact (posSemidef_weightedSampleCovEstimator hCφ.le x t ω).dotProduct_mulVec_nonneg w.ofLp
  have hhat_sm : ∀ t, AEStronglyMeasurable (weightedSampleCovEstimator C_φ φ x t) P := fun t ↦ by
    rw [show weightedSampleCovEstimator C_φ φ x t = _ from
      funext fun ω ↦ weightedSampleCovEstimator_def C_φ φ x t ω]
    have hdiff_sm : ∀ i, AEStronglyMeasurable (fun ω ↦ x i ω - iterateMean x t ω) P := fun i ↦ by
      have heq : (fun ω ↦ x i ω - iterateMean x t ω) =
          fun ω ↦ (x i ω - xStar) - (iterateMean x t ω - xStar) := funext fun _ ↦ by abel
      rw [heq]
      exact (((hx_meas i).mono (ℱ.le i) le_rfl).sub measurable_const).aestronglyMeasurable.sub
        (hmean_sm t)
    exact (Finset.aestronglyMeasurable_fun_sum (Finset.Icc 1 t) fun i _ ↦
      (continuous_vecMulVec_pair.comp_aestronglyMeasurable
        ((hdiff_sm i).prodMk (hdiff_sm i))).const_smul
        (1 / stepSize C_φ φ (i - 1) : ℝ)).const_smul (1 / (t : ℝ))
  have hquad_cont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ⟪w, M.toEuclideanLin w⟫_ℝ) :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ ⟪w, M.toEuclideanLin w⟫_ℝ
         map_add' := fun M N ↦ by simp [map_add, inner_add_right]
         map_smul' := fun r M ↦ by simp [map_smul, inner_smul_right] } :
        Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
  have hs_aem : ∀ t, AEMeasurable (s t) P := fun t ↦
    ((Real.continuous_sqrt.comp hquad_cont).comp_aestronglyMeasurable (hhat_sm t)).aemeasurable
  obtain ⟨C_est, hCest, hest_bd⟩ := theorem_cov_estimator_rate hModel hxStar hGrad hHess hSketch
    htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  obtain ⟨_, _, _, _, _, _, hx_2, _, _⟩ :=
    trajectory_properties hModel hxStar hGrad (by norm_num) hSketch1 htraj hB₀s hB₀ hx0_rpow
  obtain ⟨_, _, hmean_int, _⟩ := lemma_cov_mean_error_bound hModel hxStar hGrad hHess hSketch
    htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hhat_int : ∀ t : ℕ, 1 ≤ t →
      Integrable (fun ω ↦ ‖weightedSampleCovEstimator C_φ φ x t ω - SigmaStar‖) P := fun t ht ↦ by
    have hterm_int : ∀ i ∈ Finset.Icc 1 t, Integrable (fun ω ↦
        (1 / stepSize C_φ φ (i - 1)) • Matrix.vecMulVec (x i ω - iterateMean x t ω).ofLp
          (x i ω - iterateMean x t ω).ofLp) P := fun i _ ↦ by
      have hdiff_sm : AEStronglyMeasurable (fun ω ↦ x i ω - iterateMean x t ω) P := by
        have heq : (fun ω ↦ x i ω - iterateMean x t ω) =
            fun ω ↦ (x i ω - xStar) - (iterateMean x t ω - xStar) := funext fun _ ↦ by abel
        rw [heq]
        exact (((hx_meas i).mono (ℱ.le i) le_rfl).sub measurable_const).aestronglyMeasurable.sub
          (hmean_sm t)
      have hsc_nn : 0 ≤ 1 / stepSize C_φ φ (i - 1) :=
        one_div_nonneg.mpr (stepSize_nonneg hCφ.le (i - 1))
      refine ((((hx_2 i).const_mul 2).add ((hmean_int t ht).const_mul 2)).const_mul
          (1 / stepSize C_φ φ (i - 1))).mono'
        ((continuous_vecMulVec_pair.comp_aestronglyMeasurable
          (hdiff_sm.prodMk hdiff_sm)).const_smul (1 / stepSize C_φ φ (i - 1) : ℝ))
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg hsc_nn]
      refine mul_le_mul_of_nonneg_left ((norm_vecMulVec_le _ _).trans ?_) hsc_nn
      rw [show x i ω - iterateMean x t ω = (x i ω - xStar) - (iterateMean x t ω - xStar) by abel,
        ← sq]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (x i ω - xStar) (iterateMean x t ω - xStar)) 2
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖x i ω - xStar‖ - ‖iterateMean x t ω - xStar‖)]
    have hmat_int : Integrable (weightedSampleCovEstimator C_φ φ x t) P := by
      rw [show weightedSampleCovEstimator C_φ φ x t = _ from
        funext fun ω ↦ weightedSampleCovEstimator_def C_φ φ x t ω]
      exact (integrable_finsetSum (Finset.Icc 1 t) hterm_int).smul (1 / (t : ℝ))
    exact (hmat_int.sub (integrable_const SigmaStar)).norm
  have hs_prob : ∀ ε > 0, Tendsto (fun t ↦ P.real {ω | ε ≤ |s t ω - σ|}) atTop (𝓝 0) :=
    fun ε hε ↦ by
      have hlim : Tendsto (fun t : ℕ ↦ (‖w‖ ^ 2 * C_est / (ε * σ)) *
          (1 / Real.sqrt ((t : ℝ) * stepSize C_φ φ t))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_inv_sqrt_mul_stepSize_zero hCφ hφ2).const_mul (‖w‖ ^ 2 * C_est / (ε * σ))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      let δ : ℝ := ε * σ / ‖w‖ ^ 2
      have hδ_pos : 0 < δ := by positivity
      have hsub : {ω | ε ≤ |s t ω - σ|} ⊆
          {ω | δ ≤ ‖weightedSampleCovEstimator C_φ φ x t ω - SigmaStar‖} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hsqrt_diff : |s t ω - σ| * (s t ω + σ) =
            |⟪w, (weightedSampleCovEstimator C_φ φ x t ω - SigmaStar).toEuclideanLin w⟫_ℝ| := by
          rw [← abs_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hσ_pos), ← abs_mul]
          congr 1
          have hmul : (s t ω - σ) * (s t ω + σ) = (s t ω) ^ 2 - σ ^ 2 := by ring
          rw [hmul, Real.sq_sqrt (hquad_nn t ω), hσ_sq, map_sub, LinearMap.sub_apply,
            inner_sub_right]
        have hquad_le :
            |⟪w, (weightedSampleCovEstimator C_φ φ x t ω - SigmaStar).toEuclideanLin w⟫_ℝ| ≤
            ‖w‖ ^ 2 * ‖weightedSampleCovEstimator C_φ φ x t ω - SigmaStar‖ := by
          refine (abs_real_inner_le_norm w _).trans ?_
          calc ‖w‖ * ‖(weightedSampleCovEstimator C_φ φ x t ω - SigmaStar).toEuclideanLin w‖
              ≤ ‖w‖ * (‖weightedSampleCovEstimator C_φ φ x t ω - SigmaStar‖ * ‖w‖) :=
                mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec _ w) (norm_nonneg w)
            _ = _ := by ring
        have h1 : ε * σ ≤ ‖w‖ ^ 2 * ‖weightedSampleCovEstimator C_φ φ x t ω - SigmaStar‖ :=
          (mul_le_mul hω (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hσ_pos.le
            (abs_nonneg _)).trans (hsqrt_diff.trans_le hquad_le)
        exact (div_le_iff₀ hw_norm_pos).mpr (by linarith)
      have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hhat_int t ht) δ
      calc P.real {ω | ε ≤ |s t ω - σ|}
          ≤ P.real {ω | δ ≤ ‖weightedSampleCovEstimator C_φ φ x t ω - SigmaStar‖} :=
            measureReal_mono (μ := P) hsub
        _ ≤ (∫ ω, ‖weightedSampleCovEstimator C_φ φ x t ω - SigmaStar‖ ∂P) / δ :=
            (le_div_iff₀' hδ_pos).mpr hmk
        _ ≤ (C_est / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) / δ :=
            div_le_div_of_nonneg_right (hest_bd t ht) hδ_pos.le
        _ = (‖w‖ ^ 2 * C_est / (ε * σ)) * (1 / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) := by
            dsimp [δ]; field_simp [hε.ne', hσ_pos.ne', hw_norm_pos.ne']
  have hT_clt : TendstoInDistribution (fun t ω ↦ X t ω / s t ω) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std hσ_pos hX_clt HasLaw.id HasLaw.id
      hs_aem hs_prob
  have hfr_zero : (ProbabilityTheory.gaussianReal 0 1) (frontier (Set.Icc (-z) z)) = 0 := by
    have hno : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    rw [frontier_Icc (by linarith : -z ≤ z)]
    exact measure_union_null (measure_singleton (-z)) (measure_singleton z)
  have hport : Tendsto (fun t ↦ P.real {ω | X t ω / s t ω ∈ Set.Icc (-z) z}) atTop
      (𝓝 ((ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-z) z))) := by
    have hpm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hT_clt.tendsto
      (E := Set.Icc (-z) z) (by
        apply NNReal.eq
        change (((ProbabilityTheory.gaussianReal 0 1).map id (frontier (Set.Icc (-z) z))).toNNReal :
          ℝ) = 0
        rw [Measure.map_id, hfr_zero]; simp)
    have hreal := (NNReal.continuous_coe.tendsto _).comp hpm
    let μ_lim : ProbabilityMeasure ℝ := ⟨(ProbabilityTheory.gaussianReal 0 1).map id,
      (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩
    let μ_t : ℕ → ProbabilityMeasure ℝ := fun t ↦ ⟨P.map (fun ω ↦ X t ω / s t ω),
      (Measure.isProbabilityMeasure_map_iff (hT_clt.forall_aemeasurable t)).mpr inferInstance⟩
    change Tendsto (fun t ↦ ((μ_t t (Set.Icc (-z) z) : ℝ≥0) : ℝ)) atTop
      (𝓝 ((μ_lim (Set.Icc (-z) z) : ℝ≥0) : ℝ)) at hreal
    have hlim_eq : ((μ_lim (Set.Icc (-z) z) : ℝ≥0) : ℝ) =
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-z) z) := by
      dsimp [μ_lim]
      rw [Measure.map_id, Measure.real_def, ENNReal.toReal]
    rw [hlim_eq] at hreal
    refine hreal.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp [μ_t]
    rw [Measure.map_apply_of_aemeasurable (hT_clt.forall_aemeasurable t) measurableSet_Icc,
      Measure.real_def, ENNReal.toReal]
    rfl
  let E_CI : ℕ → Set Ω := fun t ↦ {ω | |⟪w, x t ω - xStar⟫_ℝ| ≤
    z * Real.sqrt (stepSize C_φ φ t *
      ⟪w, (weightedSampleCovEstimator C_φ φ x t ω).toEuclideanLin w⟫_ℝ)}
  let E_T : ℕ → Set Ω := fun t ↦ {ω | X t ω / s t ω ∈ Set.Icc (-z) z}
  let B_bad : ℕ → Set Ω := fun t ↦ {ω | σ / 2 ≤ |s t ω - σ|}
  have hiff_good : ∀ t ω, 0 < s t ω → (ω ∈ E_CI t ↔ ω ∈ E_T t) := fun t ω hs_pos ↦ by
    have hφ_pos : 0 < Real.sqrt (stepSize C_φ φ t) := Real.sqrt_pos.mpr (stepSize_pos hCφ t)
    have hsqrt_mul : Real.sqrt (stepSize C_φ φ t *
        ⟪w, (weightedSampleCovEstimator C_φ φ x t ω).toEuclideanLin w⟫_ℝ) =
        Real.sqrt (stepSize C_φ φ t) * s t ω := Real.sqrt_mul (stepSize_nonneg hCφ.le t) _
    simp only [E_CI, E_T, Set.mem_ofPred_eq, Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hs_pos,
      div_le_iff₀ hs_pos, hsqrt_mul]
    dsimp [X]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hφ_pos), one_div_mul_eq_div, div_le_iff₀ hφ_pos]
    constructor <;> intro h <;> linarith
  have hdiff_le : ∀ t, |P.real (E_CI t) - P.real (E_T t)| ≤ P.real (B_bad t) := fun t ↦ by
    have h1 : E_CI t ⊆ E_T t ∪ B_bad t := fun ω hω ↦ by
      by_cases hb : ω ∈ B_bad t
      · exact Or.inr hb
      · simp only [B_bad, Set.mem_ofPred_eq, not_le] at hb
        exact Or.inl ((hiff_good t ω (by linarith [(abs_lt.mp hb).1])).mp hω)
    have h2 : E_T t ⊆ E_CI t ∪ B_bad t := fun ω hω ↦ by
      by_cases hb : ω ∈ B_bad t
      · exact Or.inr hb
      · simp only [B_bad, Set.mem_ofPred_eq, not_le] at hb
        exact Or.inl ((hiff_good t ω (by linarith [(abs_lt.mp hb).1])).mpr hω)
    have hm1 := (measureReal_mono (μ := P) h1).trans (measureReal_union_le (E_T t) (B_bad t))
    have hm2 := (measureReal_mono (μ := P) h2).trans (measureReal_union_le (E_CI t) (B_bad t))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_zero : Tendsto (fun t ↦ P.real (E_CI t) - P.real (E_T t)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by
        rw [Real.norm_eq_abs]; exact hdiff_le t) (hs_prob (σ / 2) (half_pos hσ_pos))
  have hsum := hport.add hdiff_zero
  rw [add_zero] at hsum
  exact hsum.congr fun t ↦ by dsimp only [E_CI, E_T]; ring

/-- **Online confidence interval coverage with explicit significance level `q ∈ (0, 1)`**
(`main.tex:538`): when `z = z_{1 - q/2}` satisfies `(gaussianReal 0 1).real [-z, z] = 1 - q`,
the online confidence interval covers `wᵀ x★` with asymptotic probability `1 - q`. -/
theorem confidence_interval_coverage_quantile
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H))
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : 0 < ⟪w, (newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ).toEuclideanLin w⟫_ℝ)
    {q z : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hz_q : (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - q) :
    Tendsto (fun t ↦ P.real {ω | |⟪w, x t ω - xStar⟫_ℝ| ≤
        z * Real.sqrt (stepSize C_φ φ t *
          ⟪w, (weightedSampleCovEstimator C_φ φ x t ω).toEuclideanLin w⟫_ℝ)})
      atTop (𝓝 (1 - q)) := by
  have hz : 0 < z := by
    by_contra hle; push Not at hle
    have hzero : (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-z) z) = 0 := by
      rcases lt_or_eq_of_le hle with hlt | rfl
      · rw [Set.Icc_eq_empty (by linarith), measureReal_empty]
      · have hno : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
          nullSingletonClass_gaussianReal one_ne_zero
        simp [Measure.real, measure_singleton]
    linarith [hq.2]
  rw [← hz_q]
  exact confidence_interval_coverage hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2 hx0
    hτ hτ_cond hw hz

end ConfidenceIntervals

/-! ### 5. Concrete `d = 2` Kaczmarz Non-Vacuity Instantiation -/

section ConcreteInstantiation

/-- **Unconditional instantiation of Theorems 4.3, 4.6, and online confidence-interval coverage**
on the concrete `d = 2, s = 1` streaming linear regression model with randomized Kaczmarz
sketching (`C_φ = 1`, `φ = 501 / 1000`, `x₀ = WithLp.toLp 2 ![1, -1]`, `appendix.tex:1986–2002`):
with zero external hypotheses, $\Sigma^\star \succ 0$, $\varphi_t^{-1/2}(x_t - 0) \xrightarrow{d}
\mathcal{N}(0, \Sigma^\star)$, $\mathbb{E}[\|\hat{\Sigma}_t - \Sigma^\star\|] \le
C / \sqrt{t \varphi_t}$, and for every nonzero direction $w$ and nominal significance level
$q \in (0, 1)$, there exists a critical value $z > 0$ with standard normal central mass $1 - q$
whose online confidence interval attains asymptotic coverage $1 - q$. -/
theorem kaczmarzRegressionModel_main_theorems :
    let C_φ : ℝ := 1
    let φ : ℝ := 501 / 1000
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let P := kaczmarzProbMeasure kaczmarzInnerSteps
    let x := kaczmarzIterates C_φ φ x₀
    let SigmaStar := newtonAsymptoticCov kaczmarzSampleLaw kaczmarzLaw kaczmarzInnerSteps
      kaczmarzPopHess kaczmarzSampleObj 0 C_φ φ
    SigmaStar.PosDef ∧
      TendstoInDistribution
        (fun t ω ↦ (1 / Real.sqrt (stepSize C_φ φ t)) • (x t ω - 0)) atTop
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 SigmaStar) ∧
      (∃ C > 0, ∀ t : ℕ, 1 ≤ t →
        ∫ ω, ‖weightedSampleCovEstimator C_φ φ x t ω - SigmaStar‖ ∂P ≤
          C / Real.sqrt ((t : ℝ) * stepSize C_φ φ t)) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 →
        ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ z > 0,
          (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - q ∧
          Tendsto (fun t ↦ P.real {ω | |⟪w, x t ω - 0⟫_ℝ| ≤
            z * Real.sqrt (stepSize C_φ φ t *
              ⟪w, (weightedSampleCovEstimator C_φ φ x t ω).toEuclideanLin w⟫_ℝ)})
            atTop (𝓝 (1 - q))) := by
  intro C_φ φ x₀ P x SigmaStar
  have hmodel := isSampleRealizationModel_kaczmarz C_φ φ x₀
  have htraj := isOnlineNewtonTrajectory_kaczmarz C_φ φ x₀
  have hGrad4 := gradNoiseMomentBound_kaczmarz C_φ φ x₀ (q_g := 4) (by norm_num)
  have hHess4 := hessNoiseMomentBound_kaczmarz C_φ φ x₀ (q_H := 4) (by norm_num)
  have hHess2 := hessNoiseMomentBound_kaczmarz C_φ φ x₀ (q_H := 2) (by norm_num)
  have hSketch2 := sketchAssumption_kaczmarz C_φ φ x₀ (q_S := 2) zero_le_two
  have hSketch1 := sketchAssumption_kaczmarz C_φ φ x₀ (q_S := 1) zero_le_one
  have hpd : SigmaStar.PosDef :=
    posDef_newtonAsymptoticCov_kaczmarz one_pos (fun h ↦ by norm_num at h)
  have hAN := (asymptotic_normality_onlineNewton hmodel gradient_kaczmarzPopObj_zero hGrad4
    (by norm_num) hHess2 hSketch1 htraj isSymm_kaczmarzDesignMat kaczmarzDesignMat_loewner_bounds
    one_pos (by norm_num) (by norm_num) (fun h ↦ by norm_num at h)
    (integrable_kaczmarzIterates_zero_rpow C_φ φ x₀ 4) two_le_kaczmarzInnerSteps
    kaczmarz_tau_cond_ae).1
  have hrate := theorem_cov_estimator_rate hmodel gradient_kaczmarzPopObj_zero hGrad4 hHess4
    hSketch2 htraj kaczmarzDesignMat_loewner_bounds one_pos (by norm_num) (by norm_num)
    (integrable_kaczmarzIterates_zero_pow C_φ φ x₀ 4) two_le_kaczmarzInnerSteps
    kaczmarz_tau_cond_ae
  refine ⟨hpd, hAN, hrate, fun w hw q hq ↦ ?_⟩
  obtain ⟨z, hz_pos, hz_q⟩ := exists_stdNormal_ci_critical_value hq
  have hw_pos : 0 < ⟪w, SigmaStar.toEuclideanLin w⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact dotProduct_newtonAsymptoticCov_kaczmarz_pos one_pos (fun h ↦ by norm_num at h) hw
  exact ⟨z, hz_pos, hz_q, confidence_interval_coverage_quantile hmodel gradient_kaczmarzPopObj_zero
    hGrad4 hHess4 hSketch2 htraj kaczmarzDesignMat_loewner_bounds one_pos (by norm_num)
    (by norm_num) (integrable_kaczmarzIterates_zero_pow C_φ φ x₀ 4) two_le_kaczmarzInnerSteps
    kaczmarz_tau_cond_ae hw_pos hq hz_q⟩

end ConcreteInstantiation

end Papers.arxiv_2604_23436
