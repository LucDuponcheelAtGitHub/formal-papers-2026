module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.CenteredSampleCovariance
public import Papers.arxiv_2605_09471.OracleRate

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Statistics.HighDimensional.MetricAssouad
import Papers.arxiv_2605_09471.MEstimation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Data-Driven Sub-Gaussian Scale Proxies and Isotropic Gaussian Raw-Sample Minimax Rate

Formalizes two complementary pieces of the parametric multi-source transfer learning theory in
`arXiv:2605.09471v1` under standard Lean axioms:

1. **Data-driven proxies for the sub-Gaussian scale**:
   - Normal mean estimation: empirical covariance `normalMeanSampleCov`, Hermitian and positive
     semidefinite structure, spectral-norm / largest-eigenvalue equivalence, and the multi-domain
     scale proxy `normalMeanTauSqProxy`.
   - Linear regression: scaled Gram matrix `linearRegressionGramMatrix`, residual variance
     estimator `linearRegressionResidualVar`, minimum-eigenvalue operator `minEigenvalue` with
     exact inverse-operator-norm identity `‖A⁻¹‖ = (minEigenvalue hd hA.isHermitian)⁻¹` for
     positive definite matrices, population scale `linearRegressionTauSq`, data-driven proxy
     `linearRegressionTauSqProxy`, and the bridge placing multi-source OLS estimators in
     `transferClass d m h n (√(linearRegressionTauSq hd X σ)) (1 / 2)`.
   - M-estimation: empirical Hessian `mEstimationEmpHessian`, empirical score covariance
     `mEstimationEmpScoreCov`, sandwich covariance `mEstimationSandwichMatrix`, and multi-domain
     sandwich scale proxy `mEstimationTauSqProxy`.
2. **Isotropic Gaussian raw-sample minimax rate (Remark 4, part 3)**:
   - Raw i.i.d. isotropic Gaussian multi-source law `isotropicGaussianRawLaw` and raw-sample
     minimax risk `isotropicGaussianRawMinimaxRisk` over `uniformBiasBall d m h (A : Set (Fin m))`.
   - Matching upper and lower bounds proving two-sided equivalence up to universal constants with
     Eq. (2.4) and `oracleRate` (recovering the isotropic specialization
     of Blanchard et al., 2024).

## Main declarations

- **Normal mean scale proxy**:
  `normalMeanSampleCov`, `isHermitian_normalMeanSampleCov`, `posSemidef_normalMeanSampleCov`,
  `posSemidef_l2_opNorm_eq_sup'_eigenvalues`, `normalMeanTauSqProxy`,
  `normalMeanTauSqProxy_eq_sup'_eigenvalues`, `normalMeanTauSqProxy_nonneg`,
  `measurable_normalMeanTauSqProxy`.
- **Linear regression scale proxy and `transferClass` bridge**:
  `linearRegressionGramMatrix`, `linearRegressionGramMatrix_eq_sum_vecMulVec`,
  `isHermitian_linearRegressionGramMatrix`, `posSemidef_linearRegressionGramMatrix`,
  `linearRegressionResidualVar`, `linearRegressionResidualVar_nonneg`,
  `minEigenvalue`, `minEigenvalue_pos_of_posDef`, `l2_opNorm_inv_eq_inv_minEigenvalue`,
  `linearRegressionTauSq`, `linearRegressionTauSqProxy`,
  `linearRegressionOLS_mem_transferClass_of_tauSq`.
- **M-estimation sandwich scale proxy**:
  `mEstimationEmpHessian`, `mEstimationEmpScoreCov`, `isHermitian_mEstimationEmpScoreCov`,
  `posSemidef_mEstimationEmpScoreCov`, `mEstimationSandwichMatrix`,
  `isHermitian_mEstimationSandwichMatrix`, `posSemidef_mEstimationSandwichMatrix`,
  `mEstimationTauSqProxy`, `mEstimationTauSqProxy_eq_sup'_eigenvalues`,
  `mEstimationTauSqProxy_nonneg`.
- **Isotropic Gaussian raw-sample minimax comparison**:
  `isotropicGaussianRawLaw`, `isotropicGaussianRawSqRisk`, `isotropicGaussianRawMinimaxRisk`,
  `isotropicGaussianRawMinimaxRisk_le_upper`, `isotropicGaussianRawMinimaxRisk_ge_lower`,
  `isotropicGaussianRawMinimaxRisk_two_sided`,
  `isotropicGaussianRawMinimaxRisk_equiv_oracleRate`.

## Source correspondence

- `JMLR-supp/supp-sec-4.tex`:
  - Appendix C.1: `normalMeanSampleCov`, `normalMeanTauSqProxy`,
    `linearRegressionGramMatrix`, `linearRegressionResidualVar`, `linearRegressionTauSq`,
    `linearRegressionTauSqProxy`, `mEstimationEmpHessian`, `mEstimationEmpScoreCov`,
    `mEstimationSandwichMatrix`, `mEstimationTauSqProxy`.
- `JMLR-sections/setup_v3.tex`:
  - Remark 4 (part 3) and Eq. (2.4):
    `isotropicGaussianRawLaw`, `isotropicGaussianRawMinimaxRisk`,
    `isotropicGaussianRawMinimaxRisk_le_upper`, `isotropicGaussianRawMinimaxRisk_ge_lower`,
    `isotropicGaussianRawMinimaxRisk_two_sided`,
    `isotropicGaussianRawMinimaxRisk_equiv_oracleRate`.

## Formalization notes

None.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Spectral Helpers for Positive Semidefinite and Positive Definite Matrices -/

section SpectralHelpers

/-- On `Fin d` with `1 ≤ d`, the Euclidean operator norm of a positive semidefinite real matrix
equals the maximum of its eigenvalues. -/
theorem posSemidef_l2_opNorm_eq_sup'_eigenvalues {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) :
    ‖B‖ = (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      hB.isHermitian.eigenvalues := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [hB.l2_opNorm_eq_eigenvalues₀_zero]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let k₀ : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
  have he (i : Fin (Fintype.card (Fin d))) :
      hB.isHermitian.eigenvalues (e i) = hB.isHermitian.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  apply le_antisymm
  · rw [← he k₀]
    exact Finset.le_sup' hB.isHermitian.eigenvalues (Finset.mem_univ (e k₀))
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hj : hB.isHermitian.eigenvalues j = hB.isHermitian.eigenvalues₀ (e.symm j) := by
      have h1 := he (e.symm j)
      simpa only [Equiv.apply_symm_apply] using h1
    rw [hj]
    exact hB.isHermitian.eigenvalues₀_antitone (Fin.zero_le (e.symm j))

/-- Minimum eigenvalue $\lambda_{\min}(A)$ of a real Hermitian matrix $A$ on `Fin d` (`1 ≤ d`). -/
def minEigenvalue {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) : ℝ :=
  (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.eigenvalues

theorem minEigenvalue_def {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    minEigenvalue hd hA =
      (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.eigenvalues := by rfl

/-- Every eigenvalue of `A` is bounded below by `minEigenvalue hd hA`. -/
theorem minEigenvalue_le {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i : Fin d) :
    minEigenvalue hd hA ≤ hA.eigenvalues i :=
  Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)

/-- If `A` is positive semidefinite, `minEigenvalue hd hA.isHermitian` is nonnegative. -/
theorem minEigenvalue_nonneg_of_posSemidef {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    0 ≤ minEigenvalue hd hA.isHermitian :=
  Finset.le_inf' _ _ fun i _ ↦ hA.eigenvalues_nonneg i

/-- If `A` is positive definite (`1 ≤ d`), `minEigenvalue hd hA.isHermitian` is strictly
positive. -/
theorem minEigenvalue_pos_of_posDef {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    0 < minEigenvalue hd hA.isHermitian :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hA.eigenvalues_pos i

/-- For a positive definite real matrix `A` on `Fin d` (`1 ≤ d`), the Euclidean operator norm of
`A⁻¹` equals `(minEigenvalue hd hA.isHermitian)⁻¹`. -/
theorem l2_opNorm_inv_eq_inv_minEigenvalue {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    ‖A⁻¹‖ = (minEigenvalue hd hA.isHermitian)⁻¹ := by
  let hH := hA.isHermitian
  let U := hH.eigenvectorUnitary
  let lam : Fin d → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ hA.eigenvalues_pos i
  have hspec : A = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal lam *
      star (U : Matrix (Fin d) (Fin d) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, U, lam] using hH.spectral_theorem
  have hinv_eq : A⁻¹ = (U : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal (fun i ↦ (lam i)⁻¹) * star (U : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => lhs; rw [hspec]
    have hUU : star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    have hUUs : (U : Matrix (Fin d) (Fin d) ℝ) * star (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      Unitary.coe_mul_star_self U
    have hDD : Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin d) (α := ℝ) with i
      exact mul_inv_cancel₀ (hlam_pos i).ne'
    calc ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal lam *
          star (U : Matrix (Fin d) (Fin d) ℝ)) *
          ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (lam i)⁻¹) *
            star (U : Matrix (Fin d) (Fin d) ℝ))
        = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal lam *
            (star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)) *
            Matrix.diagonal (fun i ↦ (lam i)⁻¹) * star (U : Matrix (Fin d) (Fin d) ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℝ) *
            (Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) *
            star (U : Matrix (Fin d) (Fin d) ℝ) := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDD, Matrix.mul_one, hUUs]
  rw [hinv_eq, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  have hmin_pos : 0 < minEigenvalue hd hH := minEigenvalue_pos_of_posDef hd hA
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hmin_pos.le)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hlam_pos i).le)]
    exact inv_anti₀ hmin_pos (minEigenvalue_le hd hH i)
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ lam
    have hval : minEigenvalue hd hH = lam i₀ := hi₀
    rw [hval, ← Real.norm_of_nonneg (inv_nonneg.mpr (hlam_pos i₀).le)]
    exact norm_le_pi_norm (fun i : Fin d ↦ (lam i)⁻¹) i₀

end SpectralHelpers

/-! ### 2. Data-Driven Sub-Gaussian Scale Proxies -/

section ScaleProxies

private lemma measurable_finset_sup'_real {X ι : Type*} [MeasurableSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hfun : (fun x ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) fun i ↦ f i x) =
        fun x ↦ f a x ⊔ t.sup' hne fun i ↦ f i x :=
      funext fun x ↦ Finset.sup'_cons hne _
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Empirical covariance matrix $\widehat{\Sigma}_k := n^{-1} \sum_{i=0}^{n-1}
(Z_i - \widetilde{\theta})(Z_i - \widetilde{\theta})^\top$ around an estimate
$\widetilde{\theta}$. -/
def normalMeanSampleCov {n d : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin d))
    (θtilde : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (Z i - θtilde).ofLp (Z i - θtilde).ofLp

theorem normalMeanSampleCov_def {n d : ℕ} :
    normalMeanSampleCov (n := n) (d := d) =
      fun Z θtilde ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
        Matrix.vecMulVec (Z i - θtilde).ofLp (Z i - θtilde).ofLp := by rfl

@[simp, grind =]
theorem normalMeanSampleCov_apply {n d : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin d))
    (θtilde : EuclideanSpace ℝ (Fin d)) (r s : Fin d) :
    normalMeanSampleCov Z θtilde r s =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i - θtilde).ofLp r * (Z i - θtilde).ofLp s := by
  simp [normalMeanSampleCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Identification of `normalMeanSampleCov` with `TauCeti.sampleSecondMoment` of the centered
observations. -/
theorem normalMeanSampleCov_eq_sampleSecondMoment {n d : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (θtilde : EuclideanSpace ℝ (Fin d)) :
    normalMeanSampleCov Z θtilde =
      TauCeti.sampleSecondMoment (fun i ↦ (Z i - θtilde).ofLp) := by
  ext r s; simp [TauCeti.finiteMean_eq_inv_smul_sum]

/-- `normalMeanSampleCov Z θtilde` is always Hermitian. -/
theorem isHermitian_normalMeanSampleCov {n d : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (θtilde : EuclideanSpace ℝ (Fin d)) :
    (normalMeanSampleCov Z θtilde).IsHermitian := by
  rw [normalMeanSampleCov_eq_sampleSecondMoment]
  exact TauCeti.isHermitian_sampleSecondMoment _

/-- `normalMeanSampleCov Z θtilde` is always positive semidefinite. -/
theorem posSemidef_normalMeanSampleCov {n d : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (θtilde : EuclideanSpace ℝ (Fin d)) :
    (normalMeanSampleCov Z θtilde).PosSemidef := by
  rw [normalMeanSampleCov_eq_sampleSecondMoment]
  exact TauCeti.posSemidef_sampleSecondMoment _

/-- Joint continuity of `normalMeanSampleCov` in `(Z, θtilde)`. -/
@[fun_prop]
theorem continuous_normalMeanSampleCov {n d : ℕ} :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      normalMeanSampleCov p.1 p.2) := by
  refine continuous_matrix fun r s ↦ ?_
  simp only [normalMeanSampleCov_apply]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  have hdiff : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ (p.1 i - p.2).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp (((continuous_apply i).comp continuous_fst).sub continuous_snd)
  exact ((continuous_apply r).comp hdiff).mul ((continuous_apply s).comp hdiff)

/-- Joint measurability of `normalMeanSampleCov` in `(Z, θtilde)`. -/
@[fun_prop]
theorem measurable_normalMeanSampleCov {n d : ℕ} :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      normalMeanSampleCov p.1 p.2) :=
  continuous_normalMeanSampleCov.measurable

/-- Multi-domain normal-mean sub-Gaussian scale proxy
$\widehat{\tau}^2 := \max_{k=0,\dots,m} \|\widehat{\Sigma}_k\|_2$. -/
def normalMeanTauSqProxy {d m : ℕ} {n : Fin (m + 1) → ℕ}
    (Z : (k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d))
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
    (fun k ↦ ‖normalMeanSampleCov (Z k) (θtilde k)‖)

theorem normalMeanTauSqProxy_def {d m : ℕ} {n : Fin (m + 1) → ℕ} :
    normalMeanTauSqProxy (d := d) (m := m) (n := n) =
      fun Z θtilde ↦ (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
        (fun k ↦ ‖normalMeanSampleCov (Z k) (θtilde k)‖) := by rfl

/-- When `1 ≤ d`, `normalMeanTauSqProxy` coincides with $\max_k \lambda_{\max}(\widehat{\Sigma}_k)$.
-/
theorem normalMeanTauSqProxy_eq_sup'_eigenvalues {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (Z : (k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d))
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    normalMeanTauSqProxy Z θtilde =
      (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
        (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
          (isHermitian_normalMeanSampleCov (Z k) (θtilde k)).eigenvalues := by
  rw [normalMeanTauSqProxy]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
  exact posSemidef_l2_opNorm_eq_sup'_eigenvalues hd
    (posSemidef_normalMeanSampleCov (Z k) (θtilde k))

/-- `normalMeanTauSqProxy` is always nonnegative. -/
theorem normalMeanTauSqProxy_nonneg {d m : ℕ} {n : Fin (m + 1) → ℕ}
    (Z : (k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d))
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ normalMeanTauSqProxy Z θtilde :=
  (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖normalMeanSampleCov (Z k) (θtilde k)‖)
    (Finset.mem_univ 0))

/-- Joint continuity of `x ↦ normalMeanSampleCov (f x) (g x)` for continuous `f` and `g`. -/
theorem continuous_normalMeanSampleCov_of_continuous {X : Type*} [TopologicalSpace X] {n d : ℕ}
    {f : X → Fin n → EuclideanSpace ℝ (Fin d)} {g : X → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ normalMeanSampleCov (f x) (g x)) := by
  refine continuous_matrix fun r s ↦ ?_
  simp only [normalMeanSampleCov_apply]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  have hdiff : Continuous (fun x ↦ (f x i - g x).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp (((continuous_apply i).comp hf).sub hg)
  exact ((continuous_apply r).comp hdiff).mul ((continuous_apply s).comp hdiff)

/-- Joint continuity of `x ↦ ‖normalMeanSampleCov (f x) (g x)‖` for continuous `f` and `g`. -/
theorem continuous_norm_normalMeanSampleCov_of_continuous {X : Type*} [TopologicalSpace X]
    {n d : ℕ} {f : X → Fin n → EuclideanSpace ℝ (Fin d)} {g : X → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ ‖normalMeanSampleCov (f x) (g x)‖) := by
  by_cases hd : 1 ≤ d
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let k₀ : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
    have heq : (fun x ↦ ‖normalMeanSampleCov (f x) (g x)‖) =
        fun x ↦ (isHermitian_normalMeanSampleCov (f x) (g x)).eigenvalues₀ k₀ := by
      funext x
      exact (posSemidef_normalMeanSampleCov (f x) (g x)).l2_opNorm_eq_eigenvalues₀_zero
    rw [heq]
    exact (continuous_apply k₀).comp (Matrix.continuous_eigenvalues₀.comp
      ((continuous_normalMeanSampleCov_of_continuous hf hg).subtype_mk fun x ↦
        isHermitian_normalMeanSampleCov (f x) (g x)))
  · have hd0 : d = 0 := by omega
    subst hd0
    have hconst : (fun x ↦ ‖normalMeanSampleCov (f x) (g x)‖) = fun _ ↦ (0 : ℝ) := by
      funext x
      rw [Subsingleton.elim (normalMeanSampleCov (f x) (g x)) 0, norm_zero]
    rw [hconst]
    exact continuous_const

/-- Joint continuity of `normalMeanTauSqProxy` in `(Z, θtilde)`. -/
theorem continuous_normalMeanTauSqProxy {d m : ℕ} {n : Fin (m + 1) → ℕ} :
    Continuous (fun p : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦
      normalMeanTauSqProxy p.1 p.2) := by
  have hsup : ∀ s : Finset (Fin (m + 1)), ∀ hs : s.Nonempty,
      Continuous (fun p : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) ×
          (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦
        s.sup' hs fun k ↦ ‖normalMeanSampleCov (p.1 k) (p.2 k)‖) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton k =>
      simp only [Finset.sup'_singleton]
      exact continuous_norm_normalMeanSampleCov_of_continuous
        ((continuous_apply k).comp continuous_fst)
        ((continuous_apply k).comp continuous_snd)
    | cons k t hkt hne ih =>
      have hfun : (fun p : ((j : Fin (m + 1)) → Fin (n j) → EuclideanSpace ℝ (Fin d)) ×
            (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦
          (t.cons k hkt).sup' (Finset.cons_nonempty hkt)
            fun j ↦ ‖normalMeanSampleCov (p.1 j) (p.2 j)‖) =
          fun p ↦ ‖normalMeanSampleCov (p.1 k) (p.2 k)‖ ⊔
            t.sup' hne fun j ↦ ‖normalMeanSampleCov (p.1 j) (p.2 j)‖ :=
        funext fun _ ↦ Finset.sup'_cons hne _
      rw [hfun]
      exact (continuous_norm_normalMeanSampleCov_of_continuous
        ((continuous_apply k).comp continuous_fst)
        ((continuous_apply k).comp continuous_snd)).max ih
  exact hsup Finset.univ Finset.univ_nonempty

/-- Joint measurability of `normalMeanTauSqProxy` in `(Z, θtilde)`. -/
theorem measurable_normalMeanTauSqProxy {d m : ℕ} {n : Fin (m + 1) → ℕ} :
    Measurable (fun p : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦
      normalMeanTauSqProxy p.1 p.2) :=
  continuous_normalMeanTauSqProxy.measurable

/-- Scaled Gram matrix $\widehat{\Sigma} := n^{-1} X^\top X$ in fixed-design linear regression. -/
def linearRegressionGramMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • (Xᵀ * X)

theorem linearRegressionGramMatrix_def {n d : ℕ} :
    linearRegressionGramMatrix (n := n) (d := d) = fun X ↦ (n : ℝ)⁻¹ • (Xᵀ * X) := by rfl

@[simp]
theorem linearRegressionGramMatrix_apply_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    linearRegressionGramMatrix X = (n : ℝ)⁻¹ • (Xᵀ * X) := by rfl

/-- Row-outer-product representation $\widehat{\Sigma} = n^{-1} \sum_{i=0}^{n-1} X_i X_i^\top$
matching the display in Appendix C.1. -/
theorem linearRegressionGramMatrix_eq_sum_vecMulVec {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    linearRegressionGramMatrix X = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (X i) := by
  ext r s
  simp [linearRegressionGramMatrix, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `linearRegressionGramMatrix X` is Hermitian. -/
theorem isHermitian_linearRegressionGramMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (linearRegressionGramMatrix X).IsHermitian := by
  have h : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  rw [linearRegressionGramMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (h.smul (inv_nonneg.mpr (Nat.cast_nonneg n))).isHermitian

/-- `linearRegressionGramMatrix X` is positive semidefinite. -/
theorem posSemidef_linearRegressionGramMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (linearRegressionGramMatrix X).PosSemidef := by
  rw [linearRegressionGramMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self X).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Residual variance estimator $\widehat{\sigma}^2 := (n - d)^{-1} \sum_{i=0}^{n-1}
(Y_i - (X \widetilde{\theta})_i)^2$ in linear regression. -/
def linearRegressionResidualVar {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (θtilde : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((n : ℝ) - (d : ℝ))⁻¹ * ∑ i : Fin n, (Y.ofLp i - (X.mulVec θtilde.ofLp) i) ^ 2

theorem linearRegressionResidualVar_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    linearRegressionResidualVar X = fun Y θtilde ↦
      ((n : ℝ) - (d : ℝ))⁻¹ * ∑ i : Fin n, (Y.ofLp i - (X.mulVec θtilde.ofLp) i) ^ 2 := by rfl

/-- When `d ≤ n`, `linearRegressionResidualVar X Y θtilde` is nonnegative. -/
theorem linearRegressionResidualVar_nonneg {n d : ℕ} (hdn : d ≤ n) (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (θtilde : EuclideanSpace ℝ (Fin d)) :
    0 ≤ linearRegressionResidualVar X Y θtilde := by
  rw [linearRegressionResidualVar]
  have hsub : 0 ≤ (n : ℝ) - (d : ℝ) := sub_nonneg.mpr (by exact_mod_cast hdn)
  exact mul_nonneg (inv_nonneg.mpr hsub) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Joint measurability of `linearRegressionResidualVar X` in `(Y, θtilde)`. -/
@[fun_prop]
theorem measurable_linearRegressionResidualVar {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
      linearRegressionResidualVar X p.1 p.2) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
      linearRegressionResidualVar X p.1 p.2) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    have hy : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
        p.1.ofLp i) := (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    have hx : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
        (X.mulVec p.2.ofLp) i) := by
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    exact (hy.sub hx).pow 2
  exact hcont.measurable

/-- Population sub-Gaussian scale squared $\tau^2 := \max_{k=0,\dots,m} \sigma_k^2 /
\lambda_{\min}(\widehat{\Sigma}_k)$ in multi-source linear regression. -/
def linearRegressionTauSq {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (X : (k : Fin (m + 1)) → Matrix (Fin (n k)) (Fin d) ℝ) (σ : Fin (m + 1) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
    σ k ^ 2 / minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X k))

theorem linearRegressionTauSq_def {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (X : (k : Fin (m + 1)) → Matrix (Fin (n k)) (Fin d) ℝ) (σ : Fin (m + 1) → ℝ) :
    linearRegressionTauSq hd X σ =
      (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
        σ k ^ 2 / minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X k)) := by rfl

/-- When each scaled Gram matrix is positive definite and `0 < σ 0`, `linearRegressionTauSq` is
strictly positive. -/
theorem linearRegressionTauSq_pos {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (X : (k : Fin (m + 1)) → Matrix (Fin (n k)) (Fin d) ℝ)
    (hgram : ∀ k, (linearRegressionGramMatrix (X k)).PosDef)
    {σ : Fin (m + 1) → ℝ} (hσ : 0 < σ 0) :
    0 < linearRegressionTauSq hd X σ := by
  have h0 : 0 < σ 0 ^ 2 / minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X 0)) :=
    div_pos (sq_pos_of_pos hσ) (minEigenvalue_pos_of_posDef hd (hgram 0))
  exact h0.trans_le (Finset.le_sup'
    (fun k ↦ σ k ^ 2 / minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X k)))
    (Finset.mem_univ 0))

/-- Data-driven sub-Gaussian scale proxy $\widehat{\tau}^2 := \max_{k=0,\dots,m}
\widehat{\sigma}_k^2 / \lambda_{\min}(\widehat{\Sigma}_k)$ in multi-source linear regression. -/
def linearRegressionTauSqProxy {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (X : (k : Fin (m + 1)) → Matrix (Fin (n k)) (Fin d) ℝ)
    (Y : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin (n k)))
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
    linearRegressionResidualVar (X k) (Y k) (θtilde k) /
      minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X k))

theorem linearRegressionTauSqProxy_def {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (X : (k : Fin (m + 1)) → Matrix (Fin (n k)) (Fin d) ℝ) :
    linearRegressionTauSqProxy hd X = fun Y θtilde ↦
      (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
        linearRegressionResidualVar (X k) (Y k) (θtilde k) /
          minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X k)) := by rfl

/-- When `d ≤ n k` for all `k`, `linearRegressionTauSqProxy` is nonnegative. -/
theorem linearRegressionTauSqProxy_nonneg {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (hdn : ∀ k, d ≤ n k) (X : (k : Fin (m + 1)) → Matrix (Fin (n k)) (Fin d) ℝ)
    (Y : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin (n k)))
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ linearRegressionTauSqProxy hd X Y θtilde := by
  have h0 : 0 ≤ linearRegressionResidualVar (X 0) (Y 0) (θtilde 0) /
      minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X 0)) :=
    div_nonneg (linearRegressionResidualVar_nonneg (hdn 0) (X 0) (Y 0) (θtilde 0))
      (minEigenvalue_nonneg_of_posSemidef hd (posSemidef_linearRegressionGramMatrix (X 0)))
  exact h0.trans (Finset.le_sup'
    (fun k ↦ linearRegressionResidualVar (X k) (Y k) (θtilde k) /
      minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X k))) (Finset.mem_univ 0))

/-- Joint measurability of `linearRegressionTauSqProxy hd X` in `(Y, θtilde)`. -/
theorem measurable_linearRegressionTauSqProxy {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (X : (k : Fin (m + 1)) → Matrix (Fin (n k)) (Fin d) ℝ) :
    Measurable (fun p : ((k : Fin (m + 1)) → EuclideanSpace ℝ (Fin (n k))) ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦
      linearRegressionTauSqProxy hd X p.1 p.2) := by
  refine measurable_finset_sup'_real Finset.univ_nonempty fun k _ ↦ ?_
  have h1 : Measurable (fun p : ((j : Fin (m + 1)) → EuclideanSpace ℝ (Fin (n j))) ×
      (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have h2 : Measurable (fun p : ((j : Fin (m + 1)) → EuclideanSpace ℝ (Fin (n j))) ×
      (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact ((measurable_linearRegressionResidualVar (X k)).comp (h1.prodMk h2)).div_const _

private lemma gaussianReal_tail_half_le {m v c : ℝ} (hv : 0 ≤ v) (hvc : v ≤ c)
    {t : ℝ} (ht : 0 < t) :
    (gaussianReal m ⟨v, hv⟩).real (Set.Ioi (m + t)) ≤
      (1 / 2 : ℝ) * Real.exp (-t ^ 2 / (2 * c)) := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · have h0 : (⟨0, hv⟩ : ℝ≥0) = (0 : ℝ≥0) := rfl
    rw [h0, gaussianReal_zero_var]
    have hnot : m ∉ Set.Ioi (m + t) := by simp only [Set.mem_Ioi, not_lt]; linarith
    rw [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem hnot]
    simp only [ENNReal.toReal_zero]; positivity
  · have hmap : gaussianReal m ⟨v, hv⟩ = (gaussianReal 0 1).map (fun x ↦ m + Real.sqrt v * x) := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · ring
      · ext; simp [Real.sq_sqrt hv]; rfl
    have hpre : (fun x : ℝ ↦ m + Real.sqrt v * x) ⁻¹' Set.Ioi (m + t) =
        Set.Ioi (t / Real.sqrt v) := by
      ext x
      have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hsqrt_pos]
      constructor <;> intro hx <;> nlinarith
    rw [hmap, map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre,
      ← gaussianQ_eq_measureReal_Ioi]
    have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_pos ht (Real.sqrt_pos.mpr hv_pos)).le
    refine hq.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [neg_div, neg_div, neg_le_neg_iff, div_pow, Real.sq_sqrt hv]
    have hdiv : t ^ 2 / (2 * c) ≤ t ^ 2 / (2 * v) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    have hrew : t ^ 2 / v / 2 = t ^ 2 / (2 * v) := by field_simp [hv_pos.ne']
    linarith

/-- **Bridge from `linearRegressionTauSq` to `transferClass`** (Appendix C.1 and
Example 2): when `1 ≤ d`, each scaled Gram matrix is positive definite,
and `0 < σ 0`, the joint OLS distribution with scale `τ = √(linearRegressionTauSq hd X σ)` belongs
to `transferClass d m h n τ (1 / 2)` (and hence to `transferClass d m h n τ Cτ` for all
`1 / 2 ≤ Cτ`). -/
theorem linearRegressionOLS_mem_transferClass_of_tauSq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d m : ℕ} (hd : 1 ≤ d) {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ}
    {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ biasBall d m h)
    (X : (k : Fin (m + 1)) → Matrix (Fin (n k)) (Fin d) ℝ)
    (hgram : ∀ k, (linearRegressionGramMatrix (X k)).PosDef)
    {σ : Fin (m + 1) → ℝ} (hσ0 : 0 < σ 0) (hn : ∀ k, 1 ≤ n k)
    {ε : (k : Fin (m + 1)) → Ω → EuclideanSpace ℝ (Fin (n k))}
    (hε_meas : ∀ k, Measurable (ε k)) (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) (multivariateGaussian 0 ((σ k) ^ 2 • 1)) P) :
    P.map (fun ω k ↦ linearRegressionOLS (X k) ((X k).toEuclideanLin (θ k) + ε k ω)) ∈
      transferClass d m h n (Real.sqrt (linearRegressionTauSq hd X σ)) (1 / 2) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let τSq : ℝ := linearRegressionTauSq hd X σ
  have hτSq_pos : 0 < τSq := linearRegressionTauSq_pos hd X hgram hσ0
  let τ : ℝ := Real.sqrt τSq
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hτSq_pos
  have hτ_sq : τ ^ 2 = τSq := Real.sq_sqrt hτSq_pos.le
  let g : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin (n k)) → EuclideanSpace ℝ (Fin d) :=
    fun k z ↦ linearRegressionOLS (X k) ((X k).toEuclideanLin (θ k) + z)
  have hg : ∀ k, Measurable (g k) := fun k ↦ by dsimp [g]; fun_prop
  have hpi : P.map (fun ω k ↦ g k (ε k ω)) =
      Measure.pi fun k ↦ P.map (fun ω ↦ g k (ε k ω)) :=
    (hindep.comp g hg).map_fun_eq_pi_map fun k ↦ ((hg k).comp (hε_meas k)).aemeasurable
  let S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ (σ k ^ 2 / (n k : ℝ)) • (linearRegressionGramMatrix (X k))⁻¹
  have hmarg : ∀ k, P.map (fun ω ↦ g k (ε k ω)) = multivariateGaussian (θ k) (S k) := fun k ↦
    (linearRegressionOLS_law (X k) (hgram k) (θ k) (σ k) (hε k)).map_eq
  have hS_psd : ∀ k, (S k).PosSemidef := fun k ↦
    (hgram k).inv.posSemidef.smul (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hS_norm : ∀ k, ‖S k‖ ≤ τ ^ 2 / (n k : ℝ) := fun k ↦ by
    have hinv_norm := l2_opNorm_inv_eq_inv_minEigenvalue hd (hgram k)
    have hcoef_nn : 0 ≤ σ k ^ 2 / (n k : ℝ) := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hle_sup : σ k ^ 2 / minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X k)) ≤
        τ ^ 2 := by
      rw [hτ_sq]
      exact Finset.le_sup'
        (fun j ↦ σ j ^ 2 / minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X j)))
        (Finset.mem_univ k)
    calc ‖S k‖
        = (σ k ^ 2 / (n k : ℝ)) * (minEigenvalue hd (hgram k).isHermitian)⁻¹ := by
          dsimp only [S]; rw [norm_smul, Real.norm_of_nonneg hcoef_nn, hinv_norm]
      _ = (σ k ^ 2 / minEigenvalue hd (isHermitian_linearRegressionGramMatrix (X k))) /
            (n k : ℝ) := by ring
      _ ≤ τ ^ 2 / (n k : ℝ) := div_le_div_of_nonneg_right hle_sup (Nat.cast_nonneg _)
  change P.map (fun ω k ↦ g k (ε k ω)) ∈ transferClass d m h n τ (1 / 2)
  rw [hpi]; simp_rw [hmarg]
  refine ⟨inferInstance, hτ_pos, by norm_num, hn,
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id, θ, hθ, fun k ↦ ?_,
    fun k a ha t ht ↦ ?_⟩
  · have hmp := measurePreserving_eval (fun j ↦ multivariateGaussian (θ j) (S j)) k
    have heq : (∫ ω, ω k ∂Measure.pi fun j ↦ multivariateGaussian (θ j) (S j)) =
        ∫ x, x ∂(Measure.pi fun j ↦ multivariateGaussian (θ j) (S j)).map (Function.eval k) :=
      (integral_map (μ := Measure.pi fun j ↦ multivariateGaussian (θ j) (S j))
        (φ := Function.eval k) (f := id)
        (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id).symm
    rw [heq, hmp.map_eq]; exact integral_id_multivariateGaussian
  · have hmp := measurePreserving_eval (fun j ↦ multivariateGaussian (θ j) (S j)) k
    have hm_sub : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | t < ⟪a, x - θ k⟫_ℝ} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [show {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | t < ⟪a, ω k - θ k⟫_ℝ} =
        Function.eval k ⁻¹' {x | t < ⟪a, x - θ k⟫_ℝ} from rfl,
      hmp.measureReal_preimage hm_sub.nullMeasurableSet]
    have hmap_inner := TauCeti.Probability.map_inner_multivariateGaussian (θ k) a (hS_psd k)
    have hset_inner : {x : EuclideanSpace ℝ (Fin d) | t < ⟪a, x - θ k⟫_ℝ} =
        (fun x ↦ ⟪a, x⟫_ℝ) ⁻¹' Set.Ioi (⟪a, θ k⟫_ℝ + t) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, inner_sub_right]
      constructor <;> intro hlt <;> linarith
    rw [hset_inner, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi, hmap_inner]
    set v : ℝ := ⟪a, (S k).toEuclideanLin a⟫_ℝ
    have hv_nn : 0 ≤ v := by
      simpa [v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
        Matrix.toLin'_apply, dotProduct_comm] using (hS_psd k).dotProduct_mulVec_nonneg a.ofLp
    have hv_le : v ≤ τ ^ 2 / (n k : ℝ) := by
      calc v ≤ ‖a‖ * ‖(S k).toEuclideanLin a‖ := real_inner_le_norm _ _
        _ ≤ ‖a‖ * (‖S k‖ * ‖a‖) := by
          gcongr; simpa [Matrix.toLpLin_apply] using (S k).l2_opNorm_mulVec a
        _ = ‖S k‖ := by rw [ha]; ring
        _ ≤ τ ^ 2 / (n k : ℝ) := hS_norm k
    have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hn k
    have hNN : (⟨v, hv_nn⟩ : ℝ≥0) = v.toNNReal := by ext; simp [Real.coe_toNNReal v hv_nn]
    rw [← hNN]
    refine (gaussianReal_tail_half_le (m := ⟪a, θ k⟫_ℝ) hv_nn hv_le ht).trans_eq ?_
    congr 2; field_simp [hnk_pos.ne', hτ_pos.ne']

/-- Empirical Hessian matrix $\widehat{H} := n^{-1} \sum_{i=0}^{n-1} \nabla_\theta^2 \ell(Z_i,
\widetilde{\theta})$ in M-estimation. -/
def mEstimationEmpHessian {n d : ℕ} {𝒵 : Type*}
    (hessMat : EuclideanSpace ℝ (Fin d) → 𝒵 → Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin n → 𝒵) (θtilde : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, hessMat θtilde (Z i)

theorem mEstimationEmpHessian_def {n d : ℕ} {𝒵 : Type*}
    (hessMat : EuclideanSpace ℝ (Fin d) → 𝒵 → Matrix (Fin d) (Fin d) ℝ) :
    mEstimationEmpHessian (n := n) hessMat =
      fun Z θtilde ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, hessMat θtilde (Z i) := by rfl

/-- If each pointwise Hessian matrix is Hermitian, `mEstimationEmpHessian` is Hermitian. -/
theorem isHermitian_mEstimationEmpHessian {n d : ℕ} {𝒵 : Type*}
    {hessMat : EuclideanSpace ℝ (Fin d) → 𝒵 → Matrix (Fin d) (Fin d) ℝ}
    (hHerm : ∀ θ z, (hessMat θ z).IsHermitian) (Z : Fin n → 𝒵)
    (θtilde : EuclideanSpace ℝ (Fin d)) :
    (mEstimationEmpHessian hessMat Z θtilde).IsHermitian := by
  ext r s
  simp only [mEstimationEmpHessian, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
    congrFun (congrFun (hHerm θtilde (Z i)).eq r) s

/-- Empirical score outer-product matrix $\widehat{V} := n^{-1} \sum_{i=0}^{n-1}
\nabla_\theta \ell(Z_i, \widetilde{\theta}) \nabla_\theta \ell(Z_i, \widetilde{\theta})^\top$. -/
def mEstimationEmpScoreCov {n d : ℕ} {𝒵 : Type*}
    (gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → 𝒵) (θtilde : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (gradLoss θtilde (Z i)).ofLp
    (gradLoss θtilde (Z i)).ofLp

theorem mEstimationEmpScoreCov_def {n d : ℕ} {𝒵 : Type*}
    (gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) :
    mEstimationEmpScoreCov (n := n) gradLoss = fun Z θtilde ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (gradLoss θtilde (Z i)).ofLp
        (gradLoss θtilde (Z i)).ofLp := by rfl

/-- `mEstimationEmpScoreCov` is always Hermitian. -/
theorem isHermitian_mEstimationEmpScoreCov {n d : ℕ} {𝒵 : Type*}
    (gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → 𝒵) (θtilde : EuclideanSpace ℝ (Fin d)) :
    (mEstimationEmpScoreCov gradLoss Z θtilde).IsHermitian := by
  have heq : mEstimationEmpScoreCov gradLoss Z θtilde =
      TauCeti.sampleSecondMoment (fun i ↦ (gradLoss θtilde (Z i)).ofLp) := by
    ext r s
    simp [mEstimationEmpScoreCov, TauCeti.finiteMean_eq_inv_smul_sum, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
  rw [heq]; exact TauCeti.isHermitian_sampleSecondMoment _

/-- `mEstimationEmpScoreCov` is always positive semidefinite. -/
theorem posSemidef_mEstimationEmpScoreCov {n d : ℕ} {𝒵 : Type*}
    (gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → 𝒵) (θtilde : EuclideanSpace ℝ (Fin d)) :
    (mEstimationEmpScoreCov gradLoss Z θtilde).PosSemidef := by
  have heq : mEstimationEmpScoreCov gradLoss Z θtilde =
      TauCeti.sampleSecondMoment (fun i ↦ (gradLoss θtilde (Z i)).ofLp) := by
    ext r s
    simp [mEstimationEmpScoreCov, TauCeti.finiteMean_eq_inv_smul_sum, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
  rw [heq]; exact TauCeti.posSemidef_sampleSecondMoment _

/-- Sandwich covariance matrix $\widehat{H}^{-1} \widehat{V} \widehat{H}^{-1}$ in M-estimation. -/
def mEstimationSandwichMatrix {d : ℕ} (H V : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  H⁻¹ * V * H⁻¹

theorem mEstimationSandwichMatrix_def {d : ℕ} :
    mEstimationSandwichMatrix (d := d) = fun H V ↦ H⁻¹ * V * H⁻¹ := by rfl

@[simp]
theorem mEstimationSandwichMatrix_apply_eq {d : ℕ} (H V : Matrix (Fin d) (Fin d) ℝ) :
    mEstimationSandwichMatrix H V = H⁻¹ * V * H⁻¹ := by rfl

/-- When `H` is Hermitian and `V` is positive semidefinite, `mEstimationSandwichMatrix H V` is
positive semidefinite. -/
theorem posSemidef_mEstimationSandwichMatrix {d : ℕ} {H V : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (hV : V.PosSemidef) :
    (mEstimationSandwichMatrix H V).PosSemidef := by
  have hHT : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  have hinv_conj : (H⁻¹)ᴴ = H⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hHT]
  have hrew : H⁻¹ * V * H⁻¹ = (H⁻¹)ᴴ * V * H⁻¹ := by rw [hinv_conj]
  rw [mEstimationSandwichMatrix, hrew]
  exact hV.conjTranspose_mul_mul_same H⁻¹

/-- When `H` is Hermitian and `V` is positive semidefinite, `mEstimationSandwichMatrix H V` is
Hermitian. -/
theorem isHermitian_mEstimationSandwichMatrix {d : ℕ} {H V : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (hV : V.PosSemidef) :
    (mEstimationSandwichMatrix H V).IsHermitian :=
  (posSemidef_mEstimationSandwichMatrix hH hV).isHermitian

/-- Multi-domain M-estimation sandwich scale proxy
$\widehat{\tau}^2 := \max_{k=0,\dots,m} \|\widehat{H}_k^{-1} \widehat{V}_k
\widehat{H}_k^{-1}\|_2$. -/
def mEstimationTauSqProxy {d m : ℕ} {𝒵 : Type*} {n : Fin (m + 1) → ℕ}
    (hessMat : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin d) → 𝒵 → Matrix (Fin d) (Fin d) ℝ)
    (gradLoss : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (Z : (k : Fin (m + 1)) → Fin (n k) → 𝒵)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
    ‖mEstimationSandwichMatrix (mEstimationEmpHessian (hessMat k) (Z k) (θtilde k))
      (mEstimationEmpScoreCov (gradLoss k) (Z k) (θtilde k))‖

theorem mEstimationTauSqProxy_def {d m : ℕ} {𝒵 : Type*} {n : Fin (m + 1) → ℕ}
    (hessMat : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin d) → 𝒵 → Matrix (Fin d) (Fin d) ℝ)
    (gradLoss : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) :
    mEstimationTauSqProxy (n := n) hessMat gradLoss = fun Z θtilde ↦
      (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
        ‖mEstimationSandwichMatrix (mEstimationEmpHessian (hessMat k) (Z k) (θtilde k))
          (mEstimationEmpScoreCov (gradLoss k) (Z k) (θtilde k))‖ := by rfl

/-- `mEstimationTauSqProxy` is always nonnegative. -/
theorem mEstimationTauSqProxy_nonneg {d m : ℕ} {𝒵 : Type*} {n : Fin (m + 1) → ℕ}
    (hessMat : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin d) → 𝒵 → Matrix (Fin d) (Fin d) ℝ)
    (gradLoss : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (Z : (k : Fin (m + 1)) → Fin (n k) → 𝒵)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ mEstimationTauSqProxy hessMat gradLoss Z θtilde :=
  (norm_nonneg _).trans (Finset.le_sup'
    (fun k ↦ ‖mEstimationSandwichMatrix (mEstimationEmpHessian (hessMat k) (Z k) (θtilde k))
      (mEstimationEmpScoreCov (gradLoss k) (Z k) (θtilde k))‖) (Finset.mem_univ 0))

/-- When `1 ≤ d` and every pointwise Hessian matrix is Hermitian, `mEstimationTauSqProxy` equals
$\max_k \lambda_{\max}(\widehat{H}_k^{-1} \widehat{V}_k \widehat{H}_k^{-1})$. -/
theorem mEstimationTauSqProxy_eq_sup'_eigenvalues {d m : ℕ} (hd : 1 ≤ d) {𝒵 : Type*}
    {n : Fin (m + 1) → ℕ}
    {hessMat : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin d) → 𝒵 → Matrix (Fin d) (Fin d) ℝ}
    (hHerm : ∀ k θ z, (hessMat k θ z).IsHermitian)
    (gradLoss : (k : Fin (m + 1)) → EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (Z : (k : Fin (m + 1)) → Fin (n k) → 𝒵)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    mEstimationTauSqProxy hessMat gradLoss Z θtilde =
      (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun k ↦
        (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
          (isHermitian_mEstimationSandwichMatrix
            (isHermitian_mEstimationEmpHessian (hHerm k) (Z k) (θtilde k))
            (posSemidef_mEstimationEmpScoreCov (gradLoss k) (Z k) (θtilde k))).eigenvalues := by
  rw [mEstimationTauSqProxy]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
  exact posSemidef_l2_opNorm_eq_sup'_eigenvalues hd
    (posSemidef_mEstimationSandwichMatrix
      (isHermitian_mEstimationEmpHessian (hHerm k) (Z k) (θtilde k))
      (posSemidef_mEstimationEmpScoreCov (gradLoss k) (Z k) (θtilde k)))

end ScaleProxies

/-! ### 3. Blanchard et al. (2024) Isotropic Gaussian Raw-Sample Minimax Rate Comparison -/

section BlanchardComparison

/-- Product distribution of raw i.i.d. isotropic Gaussian observations
$Z_{k,i} \sim \mathcal{N}(\theta_k, \tau^2 I_d)$ ($k = 0, \dots, m$, $i = 0, \dots, n_k - 1$)
(Remark 4, part 3). -/
def isotropicGaussianRawLaw {d m : ℕ} (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Measure ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun k ↦ Measure.pi fun _ : Fin (n k) ↦
    multivariateGaussian (θ k) (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem isotropicGaussianRawLaw_def {d m : ℕ} (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianRawLaw n τ θ =
      Measure.pi fun k ↦ Measure.pi fun _ : Fin (n k) ↦
        multivariateGaussian (θ k) (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

instance instIsProbabilityMeasureIsotropicGaussianRawLaw {d m : ℕ} (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (isotropicGaussianRawLaw n τ θ) := by
  rw [isotropicGaussianRawLaw]; infer_instance

/-- Extended-real mean squared error of a raw-sample estimator `est` at parameter tuple `θ` under
`isotropicGaussianRawLaw n τ θ`. -/
def isotropicGaussianRawSqRisk {d m : ℕ} (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (est : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ Z, ENNReal.ofReal (‖est Z - θ 0‖ ^ 2) ∂(isotropicGaussianRawLaw n τ θ)

theorem isotropicGaussianRawSqRisk_def {d m : ℕ} (n : Fin (m + 1) → ℕ) (τ : ℝ)
    (est : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianRawSqRisk n τ est θ =
      ∫⁻ Z, ENNReal.ofReal (‖est Z - θ 0‖ ^ 2) ∂(isotropicGaussianRawLaw n τ θ) := by rfl

/-- Raw-sample minimax squared-error risk over all measurable raw-data estimators and all parameter
tuples $\theta \in \Theta_0(h, A, \|\cdot\|_2)$ (Remark 4, part 3).
-/
def isotropicGaussianRawMinimaxRisk (d m : ℕ) (h : ℝ) (A : Finset (Fin m))
    (n : Fin (m + 1) → ℕ) (τ : ℝ) : ℝ≥0∞ :=
  ⨅ est : {f : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) // Measurable f},
    ⨆ θ : uniformBiasBall d m h (A : Set (Fin m)),
      isotropicGaussianRawSqRisk n τ est.1 θ.1

theorem isotropicGaussianRawMinimaxRisk_def (d m : ℕ) (h : ℝ) (A : Finset (Fin m))
    (n : Fin (m + 1) → ℕ) (τ : ℝ) :
    isotropicGaussianRawMinimaxRisk d m h A n τ =
      ⨅ est : {f : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) →
          EuclideanSpace ℝ (Fin d) // Measurable f},
        ⨆ θ : uniformBiasBall d m h (A : Set (Fin m)),
          isotropicGaussianRawSqRisk n τ est.1 θ.1 := by rfl

/-- Upper bound on `isotropicGaussianRawMinimaxRisk` from any measurable raw-data estimator. -/
theorem isotropicGaussianRawMinimaxRisk_le {d m : ℕ} {h : ℝ} {A : Finset (Fin m)}
    {n : Fin (m + 1) → ℕ} {τ : ℝ}
    {est : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    (hest : Measurable est) :
    isotropicGaussianRawMinimaxRisk d m h A n τ ≤
      ⨆ θ : uniformBiasBall d m h (A : Set (Fin m)),
        isotropicGaussianRawSqRisk n τ est θ.1 := by
  let g : {f : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) // Measurable f} → ℝ≥0∞ :=
    fun f ↦ ⨆ θ : uniformBiasBall d m h (A : Set (Fin m)),
      isotropicGaussianRawSqRisk n τ f.1 θ.1
  exact iInf_le g ⟨est, hest⟩

/-- Lower bound on `isotropicGaussianRawMinimaxRisk` from a uniform lower bound across all
measurable raw-data estimators. -/
theorem le_isotropicGaussianRawMinimaxRisk {d m : ℕ} {h : ℝ} {A : Finset (Fin m)}
    {n : Fin (m + 1) → ℕ} {τ : ℝ} {r : ℝ≥0∞}
    (hr : ∀ est : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d),
      Measurable est →
      r ≤ ⨆ θ : uniformBiasBall d m h (A : Set (Fin m)),
        isotropicGaussianRawSqRisk n τ est θ.1) :
    r ≤ isotropicGaussianRawMinimaxRisk d m h A n τ :=
  le_iInf fun est ↦ hr est.1 est.2

private lemma sum_insert_zero_image_succ {m : ℕ} (A : Finset (Fin m)) (n : Fin (m + 1) → ℕ) :
    ∑ k ∈ insert (0 : Fin (m + 1)) (A.image Fin.succ), (n k : ℝ) =
      (n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ) := by
  have h0 : (0 : Fin (m + 1)) ∉ A.image Fin.succ := by
    simp [Fin.succ_ne_zero]
  rw [Finset.sum_insert h0, Finset.sum_image fun _ _ _ _ h ↦ Fin.succ_injective _ h]

private lemma map_sampleMean_isotropicGaussianRawLaw {d m : ℕ} {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) (τ : ℝ) (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    (isotropicGaussianRawLaw n τ θ).map
        (fun Z k ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), Z k i) =
      Measure.pi fun k ↦ multivariateGaussian (θ k)
        ((τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let g : (k : Fin (m + 1)) → (Fin (n k) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) :=
    fun k f ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), f i
  have hg : ∀ k, Measurable (g k) := fun k ↦ by dsimp [g]; fun_prop
  change (isotropicGaussianRawLaw n τ θ).map (fun Z k ↦ g k (Z k)) = _
  rw [isotropicGaussianRawLaw, Measure.pi_map_pi fun k ↦ (hg k).aemeasurable]
  refine congrArg Measure.pi (funext fun k ↦ ?_)
  let Pk := Measure.pi fun _ : Fin (n k) ↦
    multivariateGaussian (θ k) (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hind : iIndepFun (fun i (f : Fin (n k) → EuclideanSpace ℝ (Fin d)) ↦ f i) Pk :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin (n k), HasLaw (fun f : Fin (n k) → EuclideanSpace ℝ (Fin d) ↦ f i)
      (multivariateGaussian (θ k) (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) Pk := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := (measurePreserving_eval _ i).map_eq }
  have hS : (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg τ)
  have hmean := (normalMeanEstimator_law (hn k) hS hind hlaw).map_eq
  exact hmean.trans (by rw [smul_smul, inv_mul_eq_div])

private lemma isotropicGaussianRawSqRisk_subset_le {d m : ℕ} {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) (S : Finset (Fin (m + 1)))
    (hS : S ∈ sourceSubsets m) (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    {b : ℝ} (hb_nn : 0 ≤ b) (hb : ∀ k ∈ S, ‖θ k - θ 0‖ ≤ b) :
    isotropicGaussianRawSqRisk n τ
        (fun Z ↦ oracleSubsetWeightedEstimator n S
          (fun k ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), Z k i)) θ ≤
      ENNReal.ofReal (2 * ((d : ℝ) * τ ^ 2 / (∑ k ∈ S, (n k : ℝ)) + b ^ 2)) := by
  let hθ : Fin m → ℝ := fun k ↦ ‖θ k.succ - θ 0‖
  have hball : θ ∈ biasBall d m hθ := fun k ↦ le_rfl
  let smean : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) →
      (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
    fun Z k ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), Z k i
  have hsmean : Measurable smean := by dsimp [smean]; fun_prop
  let Q : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun k ↦ multivariateGaussian (θ k)
      ((τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hQ_mem : Q ∈ transferClass d m hθ n τ (1 / 2) :=
    multivariateGaussian_pi_mem_transferClass hball hτ le_rfl hn
  have hQ_mean : targetMean Q = θ 0 := by
    have hmp := measurePreserving_eval (fun k ↦ multivariateGaussian (θ k)
      ((τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) 0
    have heq : (∫ ω, ω 0 ∂Q) = ∫ x, x ∂Q.map (Function.eval 0) :=
      (integral_map (μ := Q) (φ := Function.eval 0) (f := id)
        (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
    rw [targetMean_def, heq, hmp.map_eq]; exact integral_id_multivariateGaussian
  have hmap_eq : (isotropicGaussianRawLaw n τ θ).map smean = Q :=
    map_sampleMean_isotropicGaussianRawLaw hn τ θ
  have hrisk_eq : isotropicGaussianRawSqRisk n τ
      (fun Z ↦ oracleSubsetWeightedEstimator n S (smean Z)) θ =
      transferSqRisk (oracleSubsetWeightedEstimator n S) (targetMean Q) Q := by
    rw [isotropicGaussianRawSqRisk, transferSqRisk_def, hQ_mean, ← hmap_eq]
    have hf_meas : Measurable (fun ω ↦ ENNReal.ofReal
        (‖oracleSubsetWeightedEstimator n S ω - θ 0‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_oracleSubsetWeightedEstimator n S).sub measurable_const).norm.pow_const 2)
    exact (lintegral_map hf_meas hsmean).symm
  rw [hrisk_eq]
  refine (oracleSubsetWeightedEstimator_transferSqRisk_le hQ_mem hS).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hmax : max (4 * (1 / 2 : ℝ)) 1 = 2 := by norm_num
  rw [hmax, oracleRateTerm_def]
  have hsup_le : (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias hθ) ≤ b := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rcases Finset.mem_insert.mp hk with rfl | hkS
    · rw [padBias_zero]; exact hb_nn
    · cases k using Fin.cases with
      | zero => rw [padBias_zero]; exact hb_nn
      | succ j => rw [padBias_succ]; exact hb j.succ hkS
  have hsup_nn : 0 ≤ (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias hθ) := by
    have h0 := Finset.le_sup' (padBias hθ) (Finset.mem_insert_self 0 S)
    rwa [padBias_zero] at h0
  have hsq : ((insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias hθ)) ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ hsup_nn hsup_le 2
  linarith

/-- **Isotropic Gaussian raw-sample minimax upper bound** (Remark 4,
part 3): choosing between the target-only sample mean and the `{0} ∪ A` pooled sample mean achieves
`isotropicGaussianRawMinimaxRisk d m h A n τ ≤ ENNReal.ofReal (2 * (d * τ ^ 2 / (n 0 + ∑ k ∈ A,
n k.succ) + min (d * τ ^ 2 / n 0) (h ^ 2)))`. -/
theorem isotropicGaussianRawMinimaxRisk_le_upper {d m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (A : Finset (Fin m)) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) :
    isotropicGaussianRawMinimaxRisk d m h A n τ ≤
      ENNReal.ofReal (2 * ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ)) +
        min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2))) := by
  let smean : ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) →
      (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
    fun Z k ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), Z k i
  have hsmean : Measurable smean := by dsimp [smean]; fun_prop
  let SA : Finset (Fin (m + 1)) := insert 0 (A.image Fin.succ)
  have hSA_mem : SA ∈ sourceSubsets m := by simp [SA]
  have hNSA : ∑ k ∈ SA, (n k : ℝ) = (n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ) :=
    sum_insert_zero_image_succ A n
  have hterm_nn : 0 ≤ (d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ)) := by positivity
  by_cases hcmp : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ h ^ 2
  · refine (isotropicGaussianRawMinimaxRisk_le
      ((measurable_oracleSubsetWeightedEstimator n {0}).comp hsmean)).trans (iSup_le fun θ ↦ ?_)
    have h0 := isotropicGaussianRawSqRisk_subset_le hn hτ {0}
      (singleton_zero_mem_sourceSubsets m) θ.1 le_rfl fun k hk ↦ by
        rw [Finset.mem_singleton.mp hk]; simp
    refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.sum_singleton, min_eq_left hcmp]
    linarith
  · push Not at hcmp
    refine (isotropicGaussianRawMinimaxRisk_le
      ((measurable_oracleSubsetWeightedEstimator n SA).comp hsmean)).trans (iSup_le fun θ ↦ ?_)
    have hSA := isotropicGaussianRawSqRisk_subset_le hn hτ SA hSA_mem θ.1 hh fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hkA
      · simp [hh]
      · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hkA
        exact θ.2 j (Finset.mem_coe.mpr hjA)
    refine hSA.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hNSA, min_eq_right hcmp.le]

private lemma posDef_tau_sq_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hdiag : τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal fun _ : Fin d ↦ τ ^ 2 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos hτ

private lemma inv_tau_sq_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (τ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
    inv_mul_cancel₀ (sq_pos_of_pos hτ).ne', one_smul]

private def rawHypercubeVec {d : ℕ} (η : ℝ) (u : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if u j then η else 0

private lemma rawHypercubeVec_dist_sq {d : ℕ} (η : ℝ) (u v : Fin d → Bool) :
    dist (rawHypercubeVec η u) (rawHypercubeVec η v) ^ 2 = η ^ 2 * (hammingDist u v : ℝ) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j : Fin d,
      ‖(rawHypercubeVec η u - rawHypercubeVec η v) j‖ ^ 2 =
        if u j ≠ v j then η ^ 2 else 0 := fun j ↦ by
    simp only [PiLp.sub_apply, rawHypercubeVec, Real.norm_eq_abs, sq_abs]
    cases u j <;> cases v j <;> simp
  simp_rw [hterm]
  rw [hammingDist, Finset.card_filter]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : u j = v j <;> simp [hij]

private lemma rawHypercube_subset_klDiv_le {d m : ℕ} (S : Finset (Fin (m + 1)))
    (n : Fin (m + 1) → ℕ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ}
    (hcap : η ^ 2 * (∑ k ∈ S, (n k : ℝ)) / τ ^ 2 ≤ 1)
    (u : Fin d → Bool) (j : Fin d) :
    let θFn : (Fin d → Bool) → Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
      fun w k ↦ if k ∈ S then rawHypercubeVec η w else 0
    klDiv (isotropicGaussianRawLaw n τ (θFn u))
        (isotropicGaussianRawLaw n τ (θFn (hypercubeFlip u j))) ≤
      ENNReal.ofReal (1 / 2) := by
  intro θFn
  let v := hypercubeFlip u j
  let Cmat : Matrix (Fin d) (Fin d) ℝ := τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hC_pos : Cmat.PosDef := posDef_tau_sq_one hτ
  rw [isotropicGaussianRawLaw, isotropicGaussianRawLaw, klDiv_pi_eq_sum]
  have hterm : ∀ k : Fin (m + 1),
      klDiv (Measure.pi fun _ : Fin (n k) ↦ multivariateGaussian (θFn u k) Cmat)
          (Measure.pi fun _ : Fin (n k) ↦ multivariateGaussian (θFn v k) Cmat) =
        ENNReal.ofReal (if k ∈ S then (1 / 2 : ℝ) * (n k : ℝ) * η ^ 2 / τ ^ 2 else 0) := fun k ↦ by
    rw [klDiv_pi_fin_const]
    by_cases hkS : k ∈ S
    · simp only [θFn, hkS, ↓reduceIte]
      rw [klDiv_multivariateGaussian_same_cov _ _ hC_pos]
      have hquad : ⟪rawHypercubeVec η v - rawHypercubeVec η u,
          Cmat⁻¹.toEuclideanLin (rawHypercubeVec η v - rawHypercubeVec η u)⟫_ℝ =
          (τ ^ 2)⁻¹ * η ^ 2 := by
        have hinv : Cmat⁻¹ = (τ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := inv_tau_sq_one hτ
        rw [hinv, map_smul, LinearMap.smul_apply,
          show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id from
            Matrix.toLpLin_one 2,
          LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
          ← dist_eq_norm, rawHypercubeVec_dist_sq, hammingDist_hypercubeFlip_left]
        simp
      rw [hquad, ← ENNReal.ofReal_natCast (n k),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg (n k))]
      congr 1; field_simp [hτ.ne']
    · simp [θFn, hkS]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hsum : ∑ k ∈ S, (1 / 2 : ℝ) * (n k : ℝ) * η ^ 2 / τ ^ 2 =
      (1 / 2 : ℝ) * (η ^ 2 * (∑ k ∈ S, (n k : ℝ)) / τ ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; linarith

private lemma rawAssouad_subset_lower {d m : ℕ} (hd : 1 ≤ d) {h : ℝ} {A : Finset (Fin m)}
    {n : Fin (m + 1) → ℕ} {τ : ℝ} (hτ : 0 < τ) (S : Finset (Fin (m + 1))) (h0S : 0 ∈ S)
    {η : ℝ} (hη : 0 ≤ η)
    (hball : ∀ u : Fin d → Bool,
      (fun k ↦ if k ∈ S then rawHypercubeVec η u else 0) ∈
        uniformBiasBall d m h (A : Set (Fin m)))
    (hcap : η ^ 2 * (∑ k ∈ S, (n k : ℝ)) / τ ^ 2 ≤ 1) :
    ENNReal.ofReal ((1 / 16 : ℝ) * (d : ℝ) * η ^ 2) ≤
      isotropicGaussianRawMinimaxRisk d m h A n τ := by
  rcases hη.eq_or_lt with rfl | hη_pos
  · simp
  · let θFn : (Fin d → Bool) → Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
      fun u k ↦ if k ∈ S then rawHypercubeVec η u else 0
    let ψ : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) := fun u ↦ rawHypercubeVec η u
    let P : (Fin d → Bool) → Measure ((k : Fin (m + 1)) → Fin (n k) → EuclideanSpace ℝ (Fin d)) :=
      fun u ↦ isotropicGaussianRawLaw n τ (θFn u)
    have hsep : η ^ 2 ≤ assouadMinSepRatio hd ψ 2 := by
      rw [assouadMinSepRatio_def]
      refine Finset.le_inf' _ _ fun p hp ↦ ?_
      have hham_pos : (0 : ℝ) < (hammingDist p.1 p.2 : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hp).2
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        rawHypercubeVec_dist_sq η p.1 p.2, mul_div_cancel_right₀ _ hham_pos.ne']
    refine le_isotropicGaussianRawMinimaxRisk fun est hest ↦ ?_
    have hass := assouad_pseudoMetric_erisk_lower_bound_of_klDiv_le hd ψ P zero_lt_two
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun j u _ ↦ rawHypercube_subset_klDiv_le S n hτ hcap u j) est
      fun u ↦ (continuous_id.dist continuous_const).measurable.comp hest
    have hsqrt : (1 : ℝ) - √((1 / 2 : ℝ) / 2) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hconst : (1 / 16 : ℝ) * (d : ℝ) * η ^ 2 ≤
        (d : ℝ) / (2 : ℝ) ^ ((2 : ℝ) + 1) * assouadMinSepRatio hd ψ 2 *
          max (1 - √((1 / 2 : ℝ) / 2)) 0 := by
      rw [hsqrt, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show (2 : ℝ) ^ ((2 : ℝ) + 1) = (2 : ℝ) ^ (3 : ℕ) by norm_cast]
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith [hsep]
    refine (ENNReal.ofReal_le_ofReal hconst).trans (hass.trans (iSup_le fun u ↦ ?_))
    have hrisk : ∫⁻ Z, ENNReal.ofReal (dist (est Z) (ψ u) ^ (2 : ℝ)) ∂(P u) =
        isotropicGaussianRawSqRisk n τ est (θFn u) := by
      rw [isotropicGaussianRawSqRisk]
      refine lintegral_congr fun Z ↦ ?_
      simp only [θFn, h0S, ↓reduceIte, ψ, dist_eq_norm]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrisk]
    exact le_iSup
      (fun θ : uniformBiasBall d m h (A : Set (Fin m)) ↦ isotropicGaussianRawSqRisk n τ est θ.1)
      ⟨θFn u, hball u⟩

/-- **Isotropic Gaussian raw-sample minimax lower bound** (Remark 4,
part 3): Assouad hypercube constructions on `{0} ∪ A` (zero source bias) and on `{0}` (fixing
sources at `0`) establish
`ENNReal.ofReal ((1 / 32) * (d * τ ^ 2 / (n 0 + ∑ k ∈ A, n k.succ) + min (d * τ ^ 2 / n 0)
(h ^ 2))) ≤ isotropicGaussianRawMinimaxRisk d m h A n τ`. -/
theorem isotropicGaussianRawMinimaxRisk_ge_lower {d m : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh : 0 ≤ h)
    (A : Finset (Fin m)) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal ((1 / 32 : ℝ) *
        ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ)) +
          min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2))) ≤
      isotropicGaussianRawMinimaxRisk d m h A n τ := by
  let SA : Finset (Fin (m + 1)) := insert 0 (A.image Fin.succ)
  have h0SA : (0 : Fin (m + 1)) ∈ SA := Finset.mem_insert_self 0 _
  have hNSA_eq : ∑ k ∈ SA, (n k : ℝ) = (n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ) :=
    sum_insert_zero_image_succ A n
  have hn0_pos : (0 : ℝ) < n 0 := by exact_mod_cast hn 0
  have hNSA_pos : 0 < ∑ k ∈ SA, (n k : ℝ) := by
    rw [hNSA_eq]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ A) ↦ Nat.cast_nonneg (α := ℝ) (n k.succ)]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let η₁ : ℝ := τ / Real.sqrt (∑ k ∈ SA, (n k : ℝ))
  have hlow₁ : ENNReal.ofReal ((1 / 16 : ℝ) * ((d : ℝ) * τ ^ 2 /
      ((n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ)))) ≤
      isotropicGaussianRawMinimaxRisk d m h A n τ := by
    have h1 := rawAssouad_subset_lower (A := A) (η := η₁) hd hτ SA h0SA
      (div_nonneg hτ.le (Real.sqrt_nonneg _))
      (fun u k hkA ↦ by
        have hkSA : k.succ ∈ SA :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ (Finset.mem_coe.mp hkA))
        simp only [hkSA, h0SA, ↓reduceIte, sub_self, norm_zero]
        exact hh)
      (by
        dsimp only [η₁]; rw [div_pow, Real.sq_sqrt hNSA_pos.le]
        field_simp [hNSA_pos.ne', hτ.ne']; rfl)
    refine (ENNReal.ofReal_le_ofReal ?_).trans h1
    dsimp only [η₁]; rw [div_pow, Real.sq_sqrt hNSA_pos.le, hNSA_eq]; ring_nf; rfl
  let η₂ : ℝ := min (τ / Real.sqrt (n 0 : ℝ)) (h / Real.sqrt (d : ℝ))
  have hη₂_nn : 0 ≤ η₂ := le_min (div_nonneg hτ.le (Real.sqrt_nonneg _))
    (div_nonneg hh (Real.sqrt_nonneg _))
  have hlow₂ : ENNReal.ofReal ((1 / 16 : ℝ) * min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2)) ≤
      isotropicGaussianRawMinimaxRisk d m h A n τ := by
    have h2 := rawAssouad_subset_lower (A := A) (η := η₂) hd hτ {0} (Finset.mem_singleton_self 0)
      hη₂_nn
      (fun u k _ ↦ by
        simp only [Finset.mem_singleton, Fin.succ_ne_zero, ↓reduceIte, zero_sub, norm_neg]
        have hsq : ‖rawHypercubeVec η₂ u‖ ^ 2 ≤ h ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hle_j : ∀ j : Fin d, ‖rawHypercubeVec η₂ u j‖ ^ 2 ≤ η₂ ^ 2 := fun j ↦ by
            simp only [rawHypercubeVec, Real.norm_eq_abs, sq_abs]
            cases u j <;> simp [sq_nonneg η₂]
          calc ∑ j : Fin d, ‖rawHypercubeVec η₂ u j‖ ^ 2
              ≤ ∑ _j : Fin d, η₂ ^ 2 := Finset.sum_le_sum fun j _ ↦ hle_j j
            _ = (d : ℝ) * η₂ ^ 2 := by simp
            _ ≤ (d : ℝ) * (h / Real.sqrt (d : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη₂_nn (min_le_right _ _) 2) hd_pos.le
            _ = h ^ 2 := by rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
        exact (abs_le_of_sq_le_sq' hsq hh).2)
      (by
        rw [Finset.sum_singleton]
        have hle1 : η₂ ^ 2 ≤ (τ / Real.sqrt (n 0 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hη₂_nn (min_le_left _ _) 2
        rw [div_pow, Real.sq_sqrt hn0_pos.le] at hle1
        have hmul : η₂ ^ 2 * (n 0 : ℝ) ≤ τ ^ 2 := (le_div_iff₀ hn0_pos).mp hle1
        exact (div_le_one (sq_pos_of_pos hτ)).mpr hmul)
    refine (ENNReal.ofReal_le_ofReal ?_).trans h2
    have hmin_sq : (d : ℝ) * η₂ ^ 2 = min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2) := by
      rcases le_total (τ / Real.sqrt (n 0 : ℝ)) (h / Real.sqrt (d : ℝ)) with hle | hle
      · have hη_eq : η₂ = τ / Real.sqrt (n 0 : ℝ) := min_eq_left hle
        have hsq := pow_le_pow_left₀ (by positivity) hle 2
        rw [div_pow, div_pow, Real.sq_sqrt hn0_pos.le, Real.sq_sqrt hd_pos.le] at hsq
        have hcmp : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ h ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hsq hd_pos.le
          rw [mul_div_cancel₀ _ hd_pos.ne'] at hmul
          linarith [show (d : ℝ) * (τ ^ 2 / (n 0 : ℝ)) = (d : ℝ) * τ ^ 2 / (n 0 : ℝ) by ring]
        rw [hη_eq, min_eq_left hcmp, div_pow, Real.sq_sqrt hn0_pos.le, mul_div_assoc]
      · have hη_eq : η₂ = h / Real.sqrt (d : ℝ) := min_eq_right hle
        have hsq := pow_le_pow_left₀ (by positivity) hle 2
        rw [div_pow, div_pow, Real.sq_sqrt hn0_pos.le, Real.sq_sqrt hd_pos.le] at hsq
        have hcmp : h ^ 2 ≤ (d : ℝ) * τ ^ 2 / (n 0 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hsq hd_pos.le
          rw [mul_div_cancel₀ _ hd_pos.ne'] at hmul
          linarith [show (d : ℝ) * (τ ^ 2 / (n 0 : ℝ)) = (d : ℝ) * τ ^ 2 / (n 0 : ℝ) by ring]
        rw [hη_eq, min_eq_right hcmp, div_pow, Real.sq_sqrt hd_pos.le,
          mul_div_cancel₀ _ hd_pos.ne']
    linarith [hmin_sq]
  let T₁ : ℝ := (d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ))
  let T₂ : ℝ := min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2)
  rcases le_total T₁ T₂ with h12 | h21
  · exact (ENNReal.ofReal_le_ofReal (show (1 / 32 : ℝ) * (T₁ + T₂) ≤ (1 / 16 : ℝ) * T₂ by
      linarith)).trans hlow₂
  · exact (ENNReal.ofReal_le_ofReal (show (1 / 32 : ℝ) * (T₁ + T₂) ≤ (1 / 16 : ℝ) * T₁ by
      linarith)).trans hlow₁

/-- **Two-sided isotropic Gaussian raw-sample minimax rate**
(Remark 4, part 3): `isotropicGaussianRawMinimaxRisk d m h A n τ`
matches Eq. (2.4) within universal constants `1 / 32` and `2`. -/
theorem isotropicGaussianRawMinimaxRisk_two_sided {d m : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh : 0 ≤ h)
    (A : Finset (Fin m)) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal ((1 / 32 : ℝ) *
        ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ)) +
          min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2))) ≤
      isotropicGaussianRawMinimaxRisk d m h A n τ ∧
      isotropicGaussianRawMinimaxRisk d m h A n τ ≤
        ENNReal.ofReal (2 * ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + ∑ k ∈ A, (n k.succ : ℝ)) +
          min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2))) :=
  ⟨isotropicGaussianRawMinimaxRisk_ge_lower hd hh A hn hτ,
    isotropicGaussianRawMinimaxRisk_le_upper hh A hn hτ⟩

/-- **Equivalence with `oracleRate` on the uniform-bias embedding**
(Remark 4, parts 2 and 3): when `d * τ ^ 2 / n 0 ≤ 1`,
`isotropicGaussianRawMinimaxRisk d m h A n τ` matches
`oracleRate d m (fun k ↦ if k ∈ A then h else 1) n τ` up to universal constants `1 / 32` and `4`.
-/
theorem isotropicGaussianRawMinimaxRisk_equiv_oracleRate {d m : ℕ} (hd : 1 ≤ d) {h : ℝ}
    (hh : 0 ≤ h) (A : Finset (Fin m)) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ}
    (hτ : 0 < τ) (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1) :
    ENNReal.ofReal ((1 / 32 : ℝ) * oracleRate d m (fun k ↦ if k ∈ A then h else 1) n τ) ≤
      isotropicGaussianRawMinimaxRisk d m h A n τ ∧
      isotropicGaussianRawMinimaxRisk d m h A n τ ≤
        ENNReal.ofReal (4 * oracleRate d m (fun k ↦ if k ∈ A then h else 1) n τ) := by
  obtain ⟨hR_low, hR_up⟩ := oracleRate_uniformBiasBall_two_sided hh A hn hqual
  rw [sum_insert_zero_image_succ] at hR_low hR_up
  obtain ⟨hM_low, hM_up⟩ := isotropicGaussianRawMinimaxRisk_two_sided hd hh A hn hτ
  exact ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans hM_low,
    hM_up.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

end BlanchardComparison

end Papers.arxiv_2605_09471

end
