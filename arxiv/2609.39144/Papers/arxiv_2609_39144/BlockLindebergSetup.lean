module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_39144.BlockLinearization
public import Papers.arxiv_2609_39144.GaussianSmoothingBounds
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup
public import Papers.arxiv_2609_39144.UniformErgodicity

import PaperLib.Analysis.Matrix.MetricEquivalence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Process.MarkovChain

/-!
# Gaussian Smoothing Covariance and Lindeberg Hybrids (`arxiv-2609.39144`)

Setup module for Section 4 Step 3 (`main.tex` L301--318) and Appendices D.3--D.4
(`main.tex` L905--951) of Junghoon Seo, *Sharp Stationary Gaussian Approximation for
Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- **Gaussian smoothing covariance & uniform lower bound (`main.tex` L913--933)**:
  `blockSmoothCov`, `blockSmoothLower`, `blockSmoothLower_smul_one_le_blockSmoothCov`,
  and `posDef_blockSmoothCov`.
- **Joint space, weighted sums, hybrids, and Gaussian identification (`main.tex` L907--912,
  L934--947)**: `lindebergGaussLaw`, `blockJointLaw`, `weightedMartSum`, `weightedGaussSum`,
  `lindebergHybrid`, `lindeberg_telescoping`, `map_weightedGaussSum_eq_multivariateGaussian`,
  `map_add_weightedGaussSum_eq_multivariateGaussian`, and
  `integral_blockJointLaw_eq_gaussianSmoothTarget`.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_39144

/-! ### 1. Gaussian Smoothing Covariance and Uniform Lower Bound -/

section SmoothCov

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Covariance matrix `S_n := A^n Σ (A^n)ᵀ` of the propagated Gaussian initial condition
`A^n Y_0`. -/
def blockSmoothCov (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  linearStepMatrix f α ^ n * targetSigma f P π ξ * (linearStepMatrix f α ^ n)ᵀ

theorem blockSmoothCov_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n : ℕ) :
    blockSmoothCov f P π ξ α n =
      linearStepMatrix f α ^ n * targetSigma f P π ξ * (linearStepMatrix f α ^ n)ᵀ := by rfl

theorem isSymm_blockSmoothCov {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] (ξ : Z → EuclideanSpace ℝ (Fin d)) {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ) (n : ℕ) :
    (blockSmoothCov f P π ξ α n).IsSymm := by
  have hSig := isSymm_targetSigma hf P π ξ hnoise (summable_GammaLag hnoise)
  rw [blockSmoothCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hSig.eq, Matrix.mul_assoc]

theorem posSemidef_blockSmoothCov {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) (α : ℝ) (n : ℕ) :
    (blockSmoothCov f P π ξ α n).PosSemidef := by
  rw [blockSmoothCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_targetSigma hf P π ξ hpos).posSemidef.mul_mul_conjTranspose_same _

/-- Uniform Loewner lower bound `c_T := λ_min(Σ_M) / (2 L) * exp(-4 L (T + 1))` for
`A^n Σ (A^n)ᵀ` on nonempty dimensions. -/
def blockSmoothLower [NeZero d] (L T : ℝ) (σM : Matrix (Fin d) (Fin d) ℝ) : ℝ := by
  classical
  exact if hσ : σM.IsHermitian then
    hσ.minEigenvalue / (2 * L) * Real.exp (-(4 * L * (T + 1)))
  else 0

theorem blockSmoothLower_def [NeZero d] (L T : ℝ) (σM : Matrix (Fin d) (Fin d) ℝ) :
    blockSmoothLower L T σM = by
      classical
      exact if hσ : σM.IsHermitian then
        hσ.minEigenvalue / (2 * L) * Real.exp (-(4 * L * (T + 1)))
      else 0 := by rfl

theorem blockSmoothLower_eq_of_isHermitian [NeZero d] (L T : ℝ)
    {σM : Matrix (Fin d) (Fin d) ℝ} (hσ : σM.IsHermitian) :
    blockSmoothLower L T σM = hσ.minEigenvalue / (2 * L) * Real.exp (-(4 * L * (T + 1))) := by
  classical
  rw [blockSmoothLower_def]
  simp only [hσ, ↓reduceDIte]

theorem blockSmoothLower_pos [NeZero d] {L : ℝ} (hL : 0 < L) (T : ℝ)
    {σM : Matrix (Fin d) (Fin d) ℝ} (hpos : σM.PosDef) :
    0 < blockSmoothLower L T σM := by
  rw [blockSmoothLower_eq_of_isHermitian L T hpos.isHermitian]
  have hmin := hpos.minEigenvalue_pos
  positivity

theorem blockSmoothLower_nonneg [NeZero d] {L : ℝ} (hL : 0 < L) (T : ℝ)
    {σM : Matrix (Fin d) (Fin d) ℝ} (hσ : σM.PosSemidef) :
    0 ≤ blockSmoothLower L T σM := by
  rw [blockSmoothLower_eq_of_isHermitian L T hσ.isHermitian]
  have hmin : 0 ≤ hσ.isHermitian.minEigenvalue :=
    hσ.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hσ
  positivity

private lemma isHermitian_smul_one_local (c : ℝ) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]

/-- Uniform smoothing lower bound `c_T I_d ⪯ A^n Σ (A^n)ᵀ` whenever `0 ≤ α ≤ (2 * L)⁻¹` and
`α * n ≤ T + 1`. -/
theorem blockSmoothLower_smul_one_le_blockSmoothCov [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (hpos : (sigmaM P π ξ).PosDef) {α T : ℝ} (hα0 : 0 ≤ α) (hα2L : α ≤ (2 * L)⁻¹)
    {n : ℕ} (hαn : α * (n : ℝ) ≤ T + 1) :
    blockSmoothLower L T (sigmaM P π ξ) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      blockSmoothCov f P π ξ α n := by
  have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  have hS_psd := posSemidef_blockSmoothCov hf P π ξ hpos α n
  have hSig_pd := posDef_targetSigma hf P π ξ hpos
  have hSig_herm := hSig_pd.isHermitian
  have hAn_symm : (linearStepMatrix f α ^ n).IsSymm := (isSymm_linearStepMatrix hf α).pow n
  have hAn_herm : (linearStepMatrix f α ^ n).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr hAn_symm
  rw [blockSmoothLower_eq_of_isHermitian L T hpos.isHermitian]
  refine (Matrix.le_iff_forall_inner_toEuclideanLin_le
    (isHermitian_smul_one_local _) hS_psd.isHermitian).mpr fun v ↦ ?_
  have hlhs : ⟪v, ((hpos.isHermitian.minEigenvalue / (2 * L) * Real.exp (-(4 * L * (T + 1)))) •
      (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ =
      (hpos.isHermitian.minEigenvalue / (2 * L) * Real.exp (-(4 * L * (T + 1)))) * ‖v‖ ^ 2 := by
    rw [map_smul, LinearMap.smul_apply, inner_smul_right,
      show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
      real_inner_self_eq_norm_sq]
  let w : EuclideanSpace ℝ (Fin d) := (linearStepMatrix f α ^ n).toEuclideanLin v
  have hrhs : ⟪v, (blockSmoothCov f P π ξ α n).toEuclideanLin v⟫_ℝ =
      ⟪w, (targetSigma f P π ξ).toEuclideanLin w⟫_ℝ := by
    rw [blockSmoothCov_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply]
    change ⟪v, (linearStepMatrix f α ^ n).toEuclideanLin
      ((targetSigma f P π ξ).toEuclideanLin ((linearStepMatrix f α ^ n)ᵀ.toEuclideanLin v))⟫_ℝ = _
    rw [hAn_symm.eq, ← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_left,
      Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hAn_symm.eq,
      Matrix.toEuclideanCLM_apply]
  let μ : ℝ := Real.exp (-2 * L * (α * (n : ℝ)))
  have hμ0 : 0 ≤ μ := (Real.exp_pos _).le
  have hAn_lo := exp_neg_smul_one_le_linearStepMatrix_pow hf hα0 hα2L n
  have hvw_lo : μ * ‖v‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by
    have h1 := (Matrix.le_iff_forall_inner_toEuclideanLin_le
      (isHermitian_smul_one_local μ) hAn_herm).mp hAn_lo v
    rwa [map_smul, LinearMap.smul_apply, inner_smul_right,
      show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
      real_inner_self_eq_norm_sq] at h1
  have hμ_norm : μ * ‖v‖ ≤ ‖w‖ := by
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hcs : ⟪v, w⟫_ℝ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
      have hsq_le : μ * ‖v‖ * ‖v‖ ≤ ‖w‖ * ‖v‖ := by nlinarith
      exact le_of_mul_le_mul_right hsq_le hv_pos
  have hw_sq : μ ^ 2 * ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hμ0 (norm_nonneg v)) hμ_norm 2
  have hexp_sq : Real.exp (-(4 * L * (T + 1))) ≤ μ ^ 2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hmul : 2 * L * (α * (n : ℝ)) ≤ 2 * L * (T + 1) :=
      mul_le_mul_of_nonneg_left hαn (by positivity)
    push_cast
    linarith
  have hSig_min : hpos.isHermitian.minEigenvalue / (2 * L) ≤ hSig_herm.minEigenvalue :=
    minEigenvalue_targetSigma_ge hf P π ξ hpos
  have hSig_quad : hSig_herm.minEigenvalue * ‖w‖ ^ 2 ≤
      ⟪w, (targetSigma f P π ξ).toEuclideanLin w⟫_ℝ :=
    hSig_herm.minEigenvalue_mul_norm_sq_le_re_inner w
  have hc_pos : 0 < hpos.isHermitian.minEigenvalue / (2 * L) :=
    div_pos hpos.minEigenvalue_pos (by positivity)
  rw [hlhs, hrhs]
  calc hpos.isHermitian.minEigenvalue / (2 * L) * Real.exp (-(4 * L * (T + 1))) * ‖v‖ ^ 2
      = (hpos.isHermitian.minEigenvalue / (2 * L)) * (Real.exp (-(4 * L * (T + 1))) * ‖v‖ ^ 2) :=
        by ring
    _ ≤ (hpos.isHermitian.minEigenvalue / (2 * L)) * (μ ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg ‖v‖)) hc_pos.le
    _ ≤ (hpos.isHermitian.minEigenvalue / (2 * L)) * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hw_sq hc_pos.le
    _ ≤ hSig_herm.minEigenvalue * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hSig_min (sq_nonneg ‖w‖)
    _ ≤ ⟪w, (targetSigma f P π ξ).toEuclideanLin w⟫_ℝ := hSig_quad

/-- Specialization of `blockSmoothLower_smul_one_le_blockSmoothCov` to `n = Nat.ceil (T / α)`. -/
theorem blockSmoothLower_smul_one_le_blockSmoothCov_of_ceil [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (hpos : (sigmaM P π ξ).PosDef) {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 < α)
    (hα2L : α ≤ (2 * L)⁻¹) (hα1 : α ≤ 1) {n : ℕ} (hn : n = Nat.ceil (T / α)) :
    blockSmoothLower L T (sigmaM P π ξ) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      blockSmoothCov f P π ξ α n :=
  blockSmoothLower_smul_one_le_blockSmoothCov hf P π ξ hpos hα0.le hα2L
    (hn ▸ mul_ceil_div_le hT hα0 hα1)

/-- Positive definiteness of `blockSmoothCov` for `0 ≤ α ≤ (2 * L)⁻¹` and every `n : ℕ`. -/
theorem posDef_blockSmoothCov {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) {α : ℝ} (hα0 : 0 ≤ α)
    (hα2L : α ≤ (2 * L)⁻¹) (n : ℕ) :
    (blockSmoothCov f P π ξ α n).PosDef := by
  have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  by_cases hd : d = 0
  · subst hd
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨(posSemidef_blockSmoothCov hf P π ξ hpos α n).isHermitian,
      fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  · have : NeZero d := ⟨hd⟩
    have hlo := blockSmoothLower_smul_one_le_blockSmoothCov hf P π ξ hpos hα0 hα2L
      (T := α * (n : ℝ)) (le_add_of_nonneg_right zero_le_one)
    have hc := blockSmoothLower_pos hL (α * (n : ℝ)) hpos
    have hsub : (blockSmoothCov f P π ξ α n -
        blockSmoothLower L (α * (n : ℝ)) (sigmaM P π ξ) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.le_iff.mp hlo
    have hc1 : (blockSmoothLower L (α * (n : ℝ)) (sigmaM P π ξ) •
        (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hc
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_blockSmoothCov hf P π ξ hpos α n).isHermitian, fun x hx ↦ ?_⟩
    have h1 := hsub.dotProduct_mulVec_nonneg x
    have h2 := hc1.dotProduct_mulVec_pos hx
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1 h2 ⊢
    linarith

end SmoothCov

/-! ### 2. Joint Probability Space, Weighted Sums, Hybrids, and Gaussian Law -/

section LindebergHybrids

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Infinite product law of independent `𝒩(0, Σ_M)` increments `(N_r)_{r ∈ ℕ}`. -/
def lindebergGaussLaw (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) : Measure (ℕ → EuclideanSpace ℝ (Fin d)) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)

theorem lindebergGaussLaw_def (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    lindebergGaussLaw P π ξ =
      Measure.infinitePi fun _ ↦ ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ) := by rfl

instance isProbabilityMeasure_lindebergGaussLaw (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (lindebergGaussLaw P π ξ) := by
  rw [lindebergGaussLaw_def]
  infer_instance

/-- Joint probability measure of `(Y_0, (Z_k)_{k ≥ 0}, (N_r)_{r ≥ 0})`. -/
def blockJointLaw (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    Measure ((EuclideanSpace ℝ (Fin d) × (ℕ → Z)) × (ℕ → EuclideanSpace ℝ (Fin d))) :=
  ((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)).prod
    (lindebergGaussLaw P π ξ)

theorem blockJointLaw_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    blockJointLaw f P π ξ =
      ((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)).prod
        (lindebergGaussLaw P π ξ) := by rfl

instance isProbabilityMeasure_blockJointLaw (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (blockJointLaw f P π ξ) := by
  have : IsProbabilityMeasure (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; infer_instance
  rw [blockJointLaw_def]
  infer_instance

/-- Weighted martingale-difference sum `∑_{r=1}^n B_r D_r`. -/
def weightedMartSum (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n : ℕ) (ω : ℕ → Z) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ r ∈ Finset.Icc 1 n, (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω (r - 1))

theorem weightedMartSum_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n : ℕ) (ω : ℕ → Z) :
    weightedMartSum f P ξ α n ω =
      ∑ r ∈ Finset.Icc 1 n, (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω (r - 1)) :=
  by rfl

private lemma measurable_toEuclideanLin_local (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin x :=
  (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).measurable

@[fun_prop]
theorem measurable_weightedMartSum (f : EuclideanSpace ℝ (Fin d) → ℝ) {P : Kernel Z Z}
    [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ) (n : ℕ) :
    Measurable (weightedMartSum f P ξ α n) := by
  change Measurable fun ω ↦ weightedMartSum f P ξ α n ω
  simp_rw [weightedMartSum_def]
  exact Finset.measurable_sum _ fun r _ ↦
    (measurable_toEuclideanLin_local _).comp (measurable_martingaleDiff hnoise (r - 1))

/-- Weighted independent Gaussian sum `∑_{r=1}^n B_r N_r`. -/
def weightedGaussSum (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (n : ℕ)
    (ν : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ r ∈ Finset.Icc 1 n, (blockWeight f α n r).toEuclideanLin (ν r)

theorem weightedGaussSum_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (n : ℕ)
    (ν : ℕ → EuclideanSpace ℝ (Fin d)) :
    weightedGaussSum f α n ν =
      ∑ r ∈ Finset.Icc 1 n, (blockWeight f α n r).toEuclideanLin (ν r) := by rfl

@[fun_prop]
theorem measurable_weightedGaussSum (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (n : ℕ) :
    Measurable (weightedGaussSum f α n) := by
  change Measurable fun ν ↦ weightedGaussSum f α n ν
  simp_rw [weightedGaussSum_def]
  exact Finset.measurable_sum _ fun r _ ↦
    (measurable_toEuclideanLin_local _).comp (measurable_pi_apply r)

/-- Lindeberg hybrid `U_r = ∑_{1 ≤ i < r} B_i D_i + ∑_{r < i ≤ n} B_i N_i`. -/
def lindebergHybrid (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n r : ℕ) (ω : ℕ → Z)
    (ν : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∑ i ∈ Finset.Ico 1 r, (blockWeight f α n i).toEuclideanLin (martingaleDiff P ξ ω (i - 1))) +
    (∑ i ∈ Finset.Ioo r (n + 1), (blockWeight f α n i).toEuclideanLin (ν i))

theorem lindebergHybrid_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n r : ℕ) (ω : ℕ → Z)
    (ν : ℕ → EuclideanSpace ℝ (Fin d)) :
    lindebergHybrid f P ξ α n r ω ν =
      (∑ i ∈ Finset.Ico 1 r,
        (blockWeight f α n i).toEuclideanLin (martingaleDiff P ξ ω (i - 1))) +
      (∑ i ∈ Finset.Ioo r (n + 1), (blockWeight f α n i).toEuclideanLin (ν i)) := by rfl

@[fun_prop]
theorem measurable_lindebergHybrid (f : EuclideanSpace ℝ (Fin d) → ℝ) {P : Kernel Z Z}
    [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (α : ℝ) (n r : ℕ) :
    Measurable (fun p : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      lindebergHybrid f P ξ α n r p.1 p.2) := by
  simp_rw [lindebergHybrid_def]
  refine (Finset.measurable_sum _ fun i _ ↦
    (measurable_toEuclideanLin_local _).comp
      ((measurable_martingaleDiff hnoise (i - 1)).comp measurable_fst)).add ?_
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_toEuclideanLin_local _).comp ((measurable_pi_apply i).comp measurable_snd)

theorem lindebergHybrid_one_add (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → Z)
    (ν : ℕ → EuclideanSpace ℝ (Fin d)) :
    lindebergHybrid f P ξ α n 1 ω ν + (blockWeight f α n 1).toEuclideanLin (ν 1) =
      weightedGaussSum f α n ν := by
  rw [lindebergHybrid_def, weightedGaussSum_def, Finset.Ico_self, Finset.sum_empty, zero_add]
  have hset : Finset.Icc 1 n = insert 1 (Finset.Ioo 1 (n + 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

theorem lindebergHybrid_self_add (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → Z)
    (ν : ℕ → EuclideanSpace ℝ (Fin d)) :
    lindebergHybrid f P ξ α n n ω ν +
        (blockWeight f α n n).toEuclideanLin (martingaleDiff P ξ ω (n - 1)) =
      weightedMartSum f P ξ α n ω := by
  rw [lindebergHybrid_def, weightedMartSum_def,
    show Finset.Ioo n (n + 1) = ∅ by ext i; simp, Finset.sum_empty, add_zero]
  have hset : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

theorem lindebergHybrid_add_eq_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) {n r : ℕ} (hr : r ∈ Finset.Ico 1 n)
    (ω : ℕ → Z) (ν : ℕ → EuclideanSpace ℝ (Fin d)) :
    lindebergHybrid f P ξ α n r ω ν +
        (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω (r - 1)) =
      lindebergHybrid f P ξ α n (r + 1) ω ν +
        (blockWeight f α n (r + 1)).toEuclideanLin (ν (r + 1)) := by
  rw [Finset.mem_Ico] at hr
  rw [lindebergHybrid_def, lindebergHybrid_def]
  have hIco : Finset.Ico 1 (r + 1) = insert r (Finset.Ico 1 r) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hIoo : Finset.Ioo r (n + 1) = insert (r + 1) (Finset.Ioo (r + 1) (n + 1)) := by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp), hIoo, Finset.sum_insert (by simp)]
  abel

/-- Exact Lindeberg telescoping identity. -/
theorem lindeberg_telescoping (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (ω : ℕ → Z) (ν : ℕ → EuclideanSpace ℝ (Fin d)) :
    ψ (weightedMartSum f P ξ α n ω) - ψ (weightedGaussSum f α n ν) =
      ∑ r ∈ Finset.Icc 1 n,
        (ψ (lindebergHybrid f P ξ α n r ω ν +
            (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω (r - 1))) -
          ψ (lindebergHybrid f P ξ α n r ω ν + (blockWeight f α n r).toEuclideanLin (ν r))) := by
  let F : ℕ → ℝ := fun r ↦
    if r ≤ n then ψ (lindebergHybrid f P ξ α n r ω ν + (blockWeight f α n r).toEuclideanLin (ν r))
    else ψ (lindebergHybrid f P ξ α n n ω ν +
      (blockWeight f α n n).toEuclideanLin (martingaleDiff P ξ ω (n - 1)))
  have hterm : ∀ r ∈ Finset.Icc 1 n,
      ψ (lindebergHybrid f P ξ α n r ω ν +
          (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω (r - 1))) -
        ψ (lindebergHybrid f P ξ α n r ω ν + (blockWeight f α n r).toEuclideanLin (ν r)) =
      F (r + 1) - F r := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    have hFr : F r = ψ (lindebergHybrid f P ξ α n r ω ν +
        (blockWeight f α n r).toEuclideanLin (ν r)) := by
      dsimp only [F]
      split_ifs with h
      · rfl
      · exact absurd hr.2 h
    rw [hFr]
    rcases lt_or_eq_of_le hr.2 with hrn | hr_eq
    · have hFr1 : F (r + 1) = ψ (lindebergHybrid f P ξ α n (r + 1) ω ν +
          (blockWeight f α n (r + 1)).toEuclideanLin (ν (r + 1))) := by
        dsimp only [F]
        split_ifs with h
        · rfl
        · omega
      rw [hFr1, lindebergHybrid_add_eq_succ f P ξ α (Finset.mem_Ico.mpr ⟨hr.1, hrn⟩) ω ν]
    · have hFr1 : F (r + 1) = ψ (lindebergHybrid f P ξ α n r ω ν +
          (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω (r - 1))) := by
        dsimp only [F]
        split_ifs with h
        · omega
        · rw [hr_eq]
      rw [hFr1]
  rw [Finset.sum_congr rfl hterm]
  have hre : ∑ r ∈ Finset.Icc 1 n, (F (r + 1) - F r) =
      ∑ i ∈ Finset.range n, (F (i + 1 + 1) - F (i + 1)) := by
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have h1 := (Finset.mem_Icc.mp hr₁).1; have h2 := (Finset.mem_Icc.mp hr₂).1; omega)
      (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hi⟩, by omega⟩)
      (fun r hr ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hr).1])
  rw [hre, Finset.sum_range_sub (fun i ↦ F (i + 1)) n]
  have hFn1 : F (n + 1) = ψ (weightedMartSum f P ξ α n ω) := by
    dsimp only [F]
    split_ifs with h
    · omega
    · rw [lindebergHybrid_self_add f P ξ α hn ω ν]
  have hF1 : F (0 + 1) = ψ (weightedGaussSum f α n ν) := by
    dsimp only [F]
    split_ifs with h
    · rw [Nat.zero_add, lindebergHybrid_one_add f P ξ α hn ω ν]
    · omega
  rw [hFn1, hF1]

/-- Law of the weighted independent Gaussian sum `∑_{r=1}^n B_r N_r`:
`𝒩(0, ∑_{r=1}^n B_r Σ_M B_rᵀ)`. -/
theorem map_weightedGaussSum_eq_multivariateGaussian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (hpos : (sigmaM P π ξ).PosDef) (α : ℝ) (n : ℕ) :
    (lindebergGaussLaw P π ξ).map (weightedGaussSum f α n) =
      ProbabilityTheory.multivariateGaussian 0
        (∑ r ∈ Finset.Icc 1 n,
          blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ) := by
  let S_G := ∑ r ∈ Finset.Icc 1 n, blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ
  have hS_G : S_G.PosSemidef := by
    refine Finset.sum_induction _ (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun r _ ↦ ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hpos.posSemidef.mul_mul_conjTranspose_same _
  have : IsFiniteMeasure ((lindebergGaussLaw P π ξ).map (weightedGaussSum f α n)) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, integral_map (measurable_weightedGaussSum f α n).aemeasurable (by fun_prop),
    charFun_multivariateGaussian hS_G]
  let g (r : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
    Complex.exp (↑⟪(blockWeight f α n r).toEuclideanLin x, t⟫_ℝ * Complex.I)
  let F (y : (Finset.Icc 1 n) → EuclideanSpace ℝ (Fin d)) : ℂ :=
    ∏ r : Finset.Icc 1 n, g r.1 (y r)
  have hexp_prod : (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑⟪weightedGaussSum f α n ν, t⟫_ℝ * Complex.I)) =
      fun ν ↦ F ((Finset.Icc 1 n).restrict ν) := by
    ext ν
    simp only [weightedGaussSum_def, sum_inner, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum, F, g]
    rw [← Finset.prod_coe_sort (Finset.Icc 1 n)]
    rfl
  have hpi := MeasureTheory.integral_restrict_infinitePi
    (μ := fun _ : ℕ ↦ ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))
    (s := Finset.Icc 1 n) (f := F) (by fun_prop)
  rw [hexp_prod, lindebergGaussLaw_def, hpi, MeasureTheory.integral_fintype_prod_eq_prod]
  have hterm (r : ℕ) : ∫ x : EuclideanSpace ℝ (Fin d), g r x
        ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) =
      Complex.exp (-(↑(t.ofLp ⬝ᵥ (blockWeight f α n r * sigmaM P π ξ *
        (blockWeight f α n r)ᵀ) *ᵥ t.ofLp) / 2)) := by
    let Bt : EuclideanSpace ℝ (Fin d) := (blockWeight f α n r)ᵀ.toEuclideanLin t
    have hin (x : EuclideanSpace ℝ (Fin d)) :
        ⟪(blockWeight f α n r).toEuclideanLin x, t⟫_ℝ = ⟪x, Bt⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_right,
        Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanCLM_apply]
    have hcf : ∫ x, g r x ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) =
        charFun (ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) Bt := by
      rw [charFun_apply]; exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [g, hin x])
    rw [hcf, charFun_multivariateGaussian hpos.posSemidef]
    have hquad : Bt.ofLp ⬝ᵥ sigmaM P π ξ *ᵥ Bt.ofLp =
        t.ofLp ⬝ᵥ (blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ) *ᵥ t.ofLp := by
      have hBt : Bt.ofLp = (blockWeight f α n r)ᵀ *ᵥ t.ofLp := by simp [Bt, Matrix.toLpLin_apply]
      calc Bt.ofLp ⬝ᵥ sigmaM P π ξ *ᵥ Bt.ofLp
          = (t.ofLp ᵥ* blockWeight f α n r) ⬝ᵥ
              (sigmaM P π ξ *ᵥ ((blockWeight f α n r)ᵀ *ᵥ t.ofLp)) := by
            rw [hBt]; conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
        _ = t.ofLp ⬝ᵥ (blockWeight f α n r *ᵥ
              (sigmaM P π ξ *ᵥ ((blockWeight f α n r)ᵀ *ᵥ t.ofLp))) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = t.ofLp ⬝ᵥ (blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ) *ᵥ
              t.ofLp := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad]
  let k (r : ℕ) : ℂ := Complex.exp (-(↑(t.ofLp ⬝ᵥ
    (blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ) *ᵥ t.ofLp) / 2))
  rw [show (∏ r : Finset.Icc 1 n,
        ∫ x : EuclideanSpace ℝ (Fin d), g r.1 x
          ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))) =
      ∏ r : Finset.Icc 1 n, k r.1 from Fintype.prod_congr _ _ fun r ↦ hterm r.1,
    Finset.prod_coe_sort (Finset.Icc 1 n) k, ← Complex.exp_sum]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, S_G,
    Matrix.sum_mulVec, dotProduct_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
    Complex.ofReal_sum]

/-- Joint Gaussian law of `A^n Y_0 + ∑_{r=1}^n B_r N_r`:
`𝒩(0, A^n Σ (A^n)ᵀ + ∑_{r=1}^n B_r Σ_M B_rᵀ)`. -/
theorem map_add_weightedGaussSum_eq_multivariateGaussian
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) (α : ℝ) (n : ℕ) :
    (blockJointLaw f P π ξ).map (fun p ↦
        (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedGaussSum f α n p.2) =
      ProbabilityTheory.multivariateGaussian 0
        (blockSmoothCov f P π ξ α n +
          ∑ r ∈ Finset.Icc 1 n,
            blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ) := by
  let S_n := blockSmoothCov f P π ξ α n
  let S_G := ∑ r ∈ Finset.Icc 1 n, blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ
  have hS_n : S_n.PosSemidef := posSemidef_blockSmoothCov hf P π ξ hpos α n
  have hS_G : S_G.PosSemidef := by
    refine Finset.sum_induction _ (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun r _ ↦ ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hpos.posSemidef.mul_mul_conjTranspose_same _
  have : IsProbabilityMeasure (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; infer_instance
  have hmeas_sum : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
      (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedGaussSum f α n p.2) :=
    ((measurable_toEuclideanLin_local _).comp (measurable_fst.comp measurable_fst)).add
      ((measurable_weightedGaussSum f α n).comp measurable_snd)
  have : IsFiniteMeasure ((blockJointLaw f P π ξ).map (fun p ↦
      (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedGaussSum f α n p.2)) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, integral_map hmeas_sum.aemeasurable (by fun_prop),
    charFun_multivariateGaussian (hS_n.add hS_G)]
  have hsplit : (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      Complex.exp (↑⟪(linearStepMatrix f α ^ n).toEuclideanLin p.1.1 +
        weightedGaussSum f α n p.2, t⟫_ℝ * Complex.I)) =
      fun p ↦ Complex.exp (↑⟪(linearStepMatrix f α ^ n).toEuclideanLin p.1.1, t⟫_ℝ * Complex.I) *
        Complex.exp (↑⟪weightedGaussSum f α n p.2, t⟫_ℝ * Complex.I) := by
    ext p; rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hsplit, blockJointLaw_def,
    MeasureTheory.integral_prod_mul (L := ℂ)
      (fun yω : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
        Complex.exp (↑⟪(linearStepMatrix f α ^ n).toEuclideanLin yω.1, t⟫_ℝ * Complex.I))
      (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (↑⟪weightedGaussSum f α n ν, t⟫_ℝ * Complex.I))]
  have hfst : ∫ yω : EuclideanSpace ℝ (Fin d) × (ℕ → Z),
        Complex.exp (↑⟪(linearStepMatrix f α ^ n).toEuclideanLin yω.1, t⟫_ℝ * Complex.I)
        ∂((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) =
      charFun (ProbabilityTheory.multivariateGaussian 0 S_n) t := by
    have hfst_eq : ∫ yω : EuclideanSpace ℝ (Fin d) × (ℕ → Z),
          Complex.exp (↑⟪(linearStepMatrix f α ^ n).toEuclideanLin yω.1, t⟫_ℝ * Complex.I)
          ∂((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)) =
        ∫ y₀ : EuclideanSpace ℝ (Fin d),
          Complex.exp (↑⟪(linearStepMatrix f α ^ n).toEuclideanLin y₀ + 0, t⟫_ℝ * Complex.I)
          ∂(targetGaussian f P π ξ) := by
      simpa only [probReal_univ, one_smul, add_zero] using
        MeasureTheory.integral_fun_fst (μ := targetGaussian f P π ξ)
          (ν := TauCeti.Probability.markovChainLaw π P)
          (fun y₀ : EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (↑⟪(linearStepMatrix f α ^ n).toEuclideanLin y₀, t⟫_ℝ * Complex.I))
    have haff : (targetGaussian f P π ξ).map
        (fun y₀ ↦ (linearStepMatrix f α ^ n).toEuclideanLin y₀ + 0) =
        ProbabilityTheory.multivariateGaussian 0 S_n := by
      rw [targetGaussian_def]
      simpa [S_n, blockSmoothCov_def] using TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) (posDef_targetSigma hf P π ξ hpos).posSemidef
        (linearStepMatrix f α ^ n) 0
    have him := integral_map (μ := targetGaussian f P π ξ)
      (φ := fun y₀ ↦ (linearStepMatrix f α ^ n).toEuclideanLin y₀ + 0)
      (f := fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (↑⟪x, t⟫_ℝ * Complex.I))
      ((measurable_toEuclideanLin_local _).add_const 0).aemeasurable (by fun_prop)
    rw [hfst_eq, ← him, haff, ← charFun_apply]
  have hsnd : ∫ ν : ℕ → EuclideanSpace ℝ (Fin d),
        Complex.exp (↑⟪weightedGaussSum f α n ν, t⟫_ℝ * Complex.I) ∂(lindebergGaussLaw P π ξ) =
      charFun (ProbabilityTheory.multivariateGaussian 0 S_G) t := by
    rw [← map_weightedGaussSum_eq_multivariateGaussian f P π ξ hpos α n, charFun_apply,
      integral_map (measurable_weightedGaussSum f α n).aemeasurable (by fun_prop)]
  rw [hfst, hsnd, charFun_multivariateGaussian hS_n, charFun_multivariateGaussian hS_G,
    ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.add_mulVec,
    dotProduct_add, Complex.ofReal_add]
  ring

/-- Smoothing integration identity `𝔼[h(A^n Y_0 + U)] = 𝔼[ψ(U)]` where
`ψ = gaussianSmoothTarget (blockSmoothCov ...) h`. -/
theorem integral_blockJointLaw_eq_gaussianSmoothTarget
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) (α : ℝ) (n : ℕ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    {U : (ℕ → Z) → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hU_meas : Measurable fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦ U q.1 q.2)
    (hU_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦ ‖U q.1 q.2‖)
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ))) :
    ∫ p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) × (ℕ → EuclideanSpace ℝ (Fin d)),
        h ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2)
        ∂(blockJointLaw f P π ξ) =
      ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        gaussianSmoothTarget (blockSmoothCov f P π ξ α n) h (U q.1 q.2)
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  let μγ := targetGaussian f P π ξ
  let μZ := TauCeti.Probability.markovChainLaw π P
  let μN := lindebergGaussLaw P π ξ
  have hprobγ : IsProbabilityMeasure μγ := by
    dsimp only [μγ]; rw [targetGaussian_def]; infer_instance
  have hgaussγ : IsGaussian μγ := by
    dsimp only [μγ]; rw [targetGaussian_def]
    exact ProbabilityTheory.isGaussian_multivariateGaussian
  let S_n := blockSmoothCov f P π ξ α n
  have haff : μγ.map (fun y₀ ↦ (linearStepMatrix f α ^ n).toEuclideanLin y₀ + 0) =
      ProbabilityTheory.multivariateGaussian 0 S_n := by
    simpa [μγ, targetGaussian_def, S_n, blockSmoothCov_def] using
      TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) (posDef_targetSigma hf P π ξ hpos).posSemidef
        (linearStepMatrix f α ^ n) 0
  have hy_int : Integrable (fun y₀ : EuclideanSpace ℝ (Fin d) ↦
      ‖(linearStepMatrix f α ^ n).toEuclideanLin y₀‖) μγ := by
    refine ((ProbabilityTheory.IsGaussian.integrable_id (μ := μγ)).norm.const_mul
      ‖linearStepMatrix f α ^ n‖).mono'
      ((measurable_toEuclideanLin_local _).norm.aestronglyMeasurable) (ae_of_all _ fun y₀ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact Matrix.l2_opNorm_mulVec _ y₀
  have hfull_int : Integrable (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
      (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      h ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2))
      ((μγ.prod μZ).prod μN) := by
    have hdom : Integrable (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
        (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        |h 0| + ‖(linearStepMatrix f α ^ n).toEuclideanLin p.1.1‖ + ‖U p.1.2 p.2‖)
        ((μγ.prod μZ).prod μN) := by
      have h1 : Integrable (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
          (ℕ → EuclideanSpace ℝ (Fin d)) ↦
          ‖(linearStepMatrix f α ^ n).toEuclideanLin p.1.1‖) ((μγ.prod μZ).prod μN) :=
        (hy_int.comp_fst μZ).comp_fst μN
      have h2 : Integrable (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
          (ℕ → EuclideanSpace ℝ (Fin d)) ↦ ‖U p.1.2 p.2‖) ((μγ.prod μZ).prod μN) := by
        have hcomp : (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
            (ℕ → EuclideanSpace ℝ (Fin d)) ↦ ‖U p.1.2 p.2‖) =
            (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦ ‖U q.1 q.2‖) ∘
              Prod.map Prod.snd id := rfl
        have hmp : MeasurePreserving (Prod.map Prod.snd (id : (ℕ → EuclideanSpace ℝ (Fin d)) → _))
            ((μγ.prod μZ).prod μN) (μZ.prod μN) :=
          (MeasureTheory.measurePreserving_snd (μ := μγ) (ν := μZ)).prod
            (MeasurePreserving.id μN)
        rw [hcomp]
        exact hmp.integrable_comp_of_integrable hU_int
      exact ((integrable_const |h 0|).add h1).add h2
    have hm : AEStronglyMeasurable (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
        (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        h ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2))
        ((μγ.prod μZ).prod μN) :=
      (hh.continuous.measurable.comp (((measurable_toEuclideanLin_local _).comp
        (measurable_fst.comp measurable_fst)).add (hU_meas.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).aestronglyMeasurable
    refine hdom.mono' hm (ae_of_all _ fun p ↦ ?_)
    have h0 : |h ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2) - h 0| ≤
        ‖(linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using
        hh.dist_le_mul ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2) 0
    have h1 : |h ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2)| ≤
        |h 0| + |h ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2) - h 0| := by
      have : h ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2) =
          h 0 + (h ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + U p.1.2 p.2) - h 0) := by
        ring
      exact (congrArg abs this).le.trans (abs_add_le _ _)
    rw [Real.norm_eq_abs]
    linarith [norm_add_le ((linearStepMatrix f α ^ n).toEuclideanLin p.1.1) (U p.1.2 p.2)]
  have hinner_eq (u : EuclideanSpace ℝ (Fin d)) :
      ∫ y₀ : EuclideanSpace ℝ (Fin d), h ((linearStepMatrix f α ^ n).toEuclideanLin y₀ + u) ∂μγ =
        gaussianSmoothTarget S_n h u := by
    have him := integral_map (μ := μγ)
      (φ := fun y₀ ↦ (linearStepMatrix f α ^ n).toEuclideanLin y₀ + 0) (f := fun g ↦ h (u + g))
      ((measurable_toEuclideanLin_local _).add_const 0).aemeasurable
      (hh.continuous.comp (continuous_const_add u)).aestronglyMeasurable
    rw [gaussianSmoothTarget_def, ← haff, him]
    refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
    dsimp only
    rw [add_zero, add_comm]
  rw [blockJointLaw_def, MeasureTheory.integral_prod_symm _ hfull_int]
  have hinner_int : ∀ᵐ ν ∂μN, Integrable (fun yω : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      h ((linearStepMatrix f α ^ n).toEuclideanLin yω.1 + U yω.2 ν)) (μγ.prod μZ) :=
    (integrable_prod_iff' hfull_int.aestronglyMeasurable).mp hfull_int |>.1
  have hswapped : ∫ ν, (∫ yω, h ((linearStepMatrix f α ^ n).toEuclideanLin yω.1 + U yω.2 ν)
        ∂(μγ.prod μZ)) ∂μN =
      ∫ ν, (∫ ω, gaussianSmoothTarget S_n h (U ω ν) ∂μZ) ∂μN := by
    refine integral_congr_ae ?_
    filter_upwards [hinner_int] with ν hν
    rw [MeasureTheory.integral_prod_symm _ hν]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ hinner_eq (U ω ν))
  rw [hswapped]
  have hψ_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      gaussianSmoothTarget S_n h (U q.1 q.2)) (μZ.prod μN) := by
    let ψ := gaussianSmoothTarget S_n h
    have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_gaussianSmoothTarget S_n hh
    refine ((integrable_const |ψ 0|).add hU_int).mono'
      (hψ_lip.continuous.measurable.comp hU_meas).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have h0 : |ψ (U q.1 q.2) - ψ 0| ≤ ‖U q.1 q.2‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hψ_lip.dist_le_mul (U q.1 q.2) 0
    have h1 : |ψ (U q.1 q.2)| ≤ |ψ 0| + |ψ (U q.1 q.2) - ψ 0| := by
      have : ψ (U q.1 q.2) = ψ 0 + (ψ (U q.1 q.2) - ψ 0) := by ring
      exact (congrArg abs this).le.trans (abs_add_le _ _)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    linarith
  exact (MeasureTheory.integral_prod_symm _ hψ_int).symm

end LindebergHybrids

end Papers.arxiv_2609_39144
