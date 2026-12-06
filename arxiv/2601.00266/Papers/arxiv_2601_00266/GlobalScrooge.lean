module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00266.ScroogeApprox
public import Papers.arxiv_2601_00266.UniformPhaseDesign
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Global Scrooge `k`-Designs from Chaotic Dynamics and Canonical Thermal Pure Quantum States

Formalization of global Scrooge `k`-design emergence in `arXiv:2601.00266v3`:
1. Unitary equivariance and positive semidefiniteness of `scroogeMoment`, additive Scrooge
   `k`-design bounds for random-phase ensembles in computational and arbitrary energy eigenbases,
   and late-time convergence of chaotic Hamiltonian temporal ensembles under the `k`-th
   no-resonance condition.
2. Canonical thermal pure quantum (cTPQ) ensembles under `properComplexGaussianMeasure`,
   exact pushforward of normalized proper complex Gaussians to `uniformSphereMeasure`,
   weighted Haar moment factorization, and relative-error Scrooge `k`-design bounds for general
   density matrices and thermal Gibbs states `Matrix.gibbsDensity`.
3. A concrete joint non-degenerate witness instantiating both the chaotic late-time temporal
   Scrooge `2`-design and the thermal Gibbs cTPQ relative Scrooge `2`-design.

## Main declarations
* `posSemidef_scroogeMoment`, `scroogeMoment_conj_unitary`: positive semidefiniteness and unitary
  conjugation equivariance of exact Scrooge `k`-th moments.
* `traceNorm_randomPhaseMoment_sub_scroogeMoment_le`, `randomPhase_isAdditiveScroogeDesign`,
  `traceNorm_unitary_randomPhase_sub_scroogeMoment_le`,
  `unitary_randomPhase_isAdditiveScroogeDesign`: random-phase additive Scrooge `k`-design bounds.
* `unitaryTemporalMoment`, `tendsto_traceDist_unitary_temporalMoment_scroogeMoment`,
  `limsup_traceDist_unitary_temporalMoment_scroogeMoment_le`,
  `eventually_unitary_temporal_isAdditiveScroogeDesign`,
  `eventually_temporal_isAdditiveScroogeDesign`: late-time chaotic Hamiltonian Scrooge `k`-design
  emergence under the `k`-th no-resonance condition.
* `ctpqState`, `ctpqMoment`, `ctpqGibbsState`, `ctpqGibbsMoment`,
  `ctpqGibbsState_eq_ctpqState_gibbsDensity`, `ctpqGibbsMoment_eq_ctpqMoment_gibbsDensity`:
  canonical thermal pure quantum states and moment operators.
* `map_sphereDirection_properComplexGaussianMeasure`, `ctpqMoment_eq_ensembleMoment_sphere`,
  `ctpqMoment_eq_integral_haar`, `ctpqMoment_eq_conj_weightedHaarMoment`: Gaussian-to-Haar sphere
  pushforward and exact weighted Haar moment representations of cTPQ moments.
* `isRelativeOperatorApprox_ctpqMoment_unnormalized`, `ctpq_isRelativeScroogeDesign`,
  `ctpq_isRelativeScroogeDesign_linear`, `ctpq_gibbs_isRelativeScroogeDesign`,
  `ctpq_gibbs_isRelativeScroogeDesign_linear`, `globalScrooge_witness`: relative Scrooge `k`-design
  bounds for cTPQ and Gibbs cTPQ ensembles and intended-domain joint witness.

## Source correspondence
Corresponds to `main_v8.tex` (`arXiv:2601.00266v3`):
Sec. III.A (Theorem 1 / Eq. (16), lines 441–454),
Sec. III.B.3 (lines 526–540), App. C.1 (lines 1417–1505), and App. C.2 (Eq. (80), lines 1507–1575).

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory TauCeti.Probability Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### 1. Unitary equivariance, random-phase designs, and late-time chaotic dynamics -/

section GlobalDynamicsNoDec
variable {d : Type*} [Fintype d]

private lemma pureStateProjector_mulVec (A : Matrix d d ℂ) (φ : d → ℂ) :
    pureStateProjector (A.mulVec φ) = A * pureStateProjector φ * Aᴴ := by
  ext i j
  simp only [pureStateProjector_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tensorPower_pureStateProjector_mulVec (A : Matrix d d ℂ) (φ : d → ℂ) (k : ℕ)
    (I J : Fin k → d) :
    (tensorPower k (pureStateProjector (A.mulVec φ))) I J = ∑ K : Fin k → d, ∑ L : Fin k → d,
      (tensorPower k A) I K *
        ((tensorPower k (pureStateProjector φ)) K L * (tensorPower k A)ᴴ L J) := by
  rw [pureStateProjector_mulVec, ← tensorPower_mul, ← tensorPower_mul, ← tensorPower_conjTranspose]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_scroogeOverlap (σ : Matrix d d ℂ) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeOverlap σ φ.val.ofLp) := by
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeOverlap σ φ.val.ofLp) =
      fun φ ↦ (∑ i : d, star (φ.val i) * ∑ j : d, σ i j * φ.val j).re from
    funext fun φ ↦ by simp [scroogeOverlap_def, dotProduct, Matrix.mulVec]]
  exact Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
    (continuous_star.comp ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)).mul
      (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val))

private lemma continuous_scroogeWeight (σ : Matrix d d ℂ) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp) := by
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp) =
      fun φ ↦ (Fintype.card d : ℝ) * scroogeOverlap σ φ.val.ofLp from
    funext fun _ ↦ scroogeWeight_def _ _]
  exact continuous_const.mul (continuous_scroogeOverlap σ)

private lemma posSemidef_of_re_dotProduct_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hre : ∀ x : n → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM, fun x ↦ Complex.nonneg_iff.mpr ⟨hre x, ?_⟩⟩
  have hst : star (dotProduct (star x) (M.mulVec x)) = dotProduct (star x) (M.mulVec x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    have hij : star (M J I) = M I J := by
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq I) J
    rw [hij]; ring
  have him := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- Finite-time temporal `k`-th moment operator `T⁻¹ ∫₀^T (|U ψ(t)⟩⟨U ψ(t)|)^{⊗ k} dt`
for Hamiltonian spectrum `E` in unitary energy eigenbasis `U` with eigenbasis amplitudes `ψ₀`. -/
def unitaryTemporalMoment [DecidableEq d] (U : Matrix.unitaryGroup d ℂ) (E : d → ℝ) (ψ₀ : d → ℂ)
    (k : ℕ) (T : ℝ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.of fun I J ↦ ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
    (tensorPower k (pureStateProjector (U.1.mulVec (timeEvolvedVec E ψ₀ t)))) I J

end GlobalDynamicsNoDec

section GlobalDynamics
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma measurable_tensorPower_scroogeState (σ : Matrix d d ℂ) (k : ℕ) (I J : Fin k → d) :
    Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) I J) := by
  have hmeas_dist (i : d) : Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      scroogeDistortVec σ φ.val.ofLp i) := by
    have hcont : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        ∑ j : d, sqrtDensity σ i j * φ.val j) :=
      continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)
    simpa only [scroogeDistortVec_apply, Matrix.mulVec, dotProduct] using hcont.measurable
  have hmeas_sc (i : d) : Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      scroogeState σ φ.val.ofLp i) := by
    simp only [scroogeState_apply]
    exact ((Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (continuous_scroogeOverlap σ).measurable)).inv).mul
      (hmeas_dist i)
  simp_rw [tensorPower_apply, pureStateProjector_apply]
  exact Finset.measurable_prod _ fun r _ ↦
    (hmeas_sc (I r)).mul (continuous_star.measurable.comp (hmeas_sc (J r)))

private lemma sum_norm_sq_scroogeState_eq_one {σ : Matrix d d ℂ} (hσ : σ.PosSemidef)
    {φ : d → ℂ} (hφ : scroogeOverlap σ φ ≠ 0) : ∑ i : d, ‖scroogeState σ φ i‖ ^ 2 = 1 := by
  have hpos : 0 < scroogeOverlap σ φ := lt_of_le_of_ne (scroogeOverlap_nonneg hσ φ) hφ.symm
  simp only [scroogeState_apply, norm_mul, mul_pow, ← Finset.mul_sum,
    ← scroogeOverlap_eq_norm_sq_scroogeDistortVec hσ φ, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hφ]

private lemma norm_tensorPower_scroogeState_le_one {σ : Matrix d d ℂ} (hσ : σ.PosSemidef)
    (k : ℕ) (φ : d → ℂ) (I J : Fin k → d) :
    ‖(tensorPower k (pureStateProjector (scroogeState σ φ))) I J‖ ≤ 1 := by
  rw [tensorPower_apply, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_).trans_eq
    Finset.prod_const_one
  rw [pureStateProjector_apply, norm_mul, norm_star]
  by_cases hφ : scroogeOverlap σ φ = 0
  · simp [scroogeState_apply, hφ]
  · have hunit := sum_norm_sq_scroogeState_eq_one hσ hφ
    have hle1 (i : d) : ‖scroogeState σ φ i‖ ≤ 1 := by
      have hsq : ‖scroogeState σ φ i‖ ^ 2 ≤ ∑ j : d, ‖scroogeState σ φ j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ‖scroogeState σ φ j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [hunit] at hsq; nlinarith [norm_nonneg (scroogeState σ φ i)]
    nlinarith [hle1 (I r), hle1 (J r), norm_nonneg (scroogeState σ φ (J r))]

private lemma integrable_scroogeMoment_entry {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (k : ℕ)
    (I J : Fin k → d) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (scroogeWeight σ φ.val.ofLp : ℂ) *
        (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) I J)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  refine ((continuous_scroogeWeight σ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mono'
    (((Complex.continuous_ofReal.measurable.comp (continuous_scroogeWeight σ).measurable).mul
      (measurable_tensorPower_scroogeState σ k I J)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun φ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scroogeWeight_nonneg hσ _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (norm_tensorPower_scroogeState_le_one hσ k φ.val.ofLp I J) (scroogeWeight_nonneg hσ _)

/-- The canonical Scrooge `k`-th moment operator `scroogeMoment σ k` is positive semidefinite
for every positive semidefinite matrix `σ`. -/
theorem posSemidef_scroogeMoment {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (k : ℕ) :
    (scroogeMoment σ k).PosSemidef := by
  let μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  refine posSemidef_of_re_dotProduct_nonneg (isHermitian_scroogeMoment σ k) fun x ↦ ?_
  have hint (I J : Fin k → d) :=
    ((integrable_scroogeMoment_entry hσ k I J).mul_const (x J)).const_mul (star (x I))
  have hpt (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
      (scroogeWeight σ φ.val.ofLp : ℂ) * dotProduct (star x)
        ((tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))).mulVec x) =
      ∑ I : Fin k → d, ∑ J : Fin k → d, star (x I) * (((scroogeWeight σ φ.val.ofLp : ℂ) *
        (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) I J) * x J) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad : dotProduct (star x) ((scroogeMoment σ k).mulVec x) =
      ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, (scroogeWeight σ φ.val.ofLp : ℂ) *
        dotProduct (star x)
          ((tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))).mulVec x) ∂μS := by
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦ hint I J]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun J _ ↦ hint I J]
    exact Finset.sum_congr rfl fun J _ ↦ by
      rw [integral_const_mul, integral_mul_const, scroogeMoment_apply]
  have hre : (dotProduct (star x) ((scroogeMoment σ k).mulVec x)).re =
      ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, scroogeWeight σ φ.val.ofLp *
        (dotProduct (star x)
          ((tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))).mulVec x)).re ∂μS := by
    have hint_tot : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        (scroogeWeight σ φ.val.ofLp : ℂ) * dotProduct (star x)
          ((tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))).mulVec x)) μS :=
      (integrable_finsetSum Finset.univ fun I _ ↦
        integrable_finsetSum Finset.univ fun J _ ↦ hint I J).congr
        (Eventually.of_forall fun φ ↦ (hpt φ).symm)
    rw [hquad, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_tot]
    exact integral_congr_ae (Eventually.of_forall fun φ ↦ by
      dsimp only; rw [Complex.reCLM_apply, Complex.re_ofReal_mul])
  rw [hre]
  refine integral_nonneg fun φ ↦ mul_nonneg (scroogeWeight_nonneg hσ _) ?_
  exact (Complex.nonneg_iff.mp ((posSemidef_tensorPower k
    (posSemidef_pureStateProjector _)).dotProduct_mulVec_nonneg x)).1

private lemma scroogeOverlap_conj_unitary (U : Matrix.unitaryGroup d ℂ) (σ : Matrix d d ℂ)
    (ψ : d → ℂ) :
    scroogeOverlap (U.1 * σ * U.1ᴴ) ψ = scroogeOverlap σ (U.1ᴴ.mulVec ψ) := by
  rw [scroogeOverlap_eq_re_trace_mul, scroogeOverlap_eq_re_trace_mul, pureStateProjector_mulVec,
    Matrix.conjTranspose_conjTranspose]
  congr 1
  rw [show U.1 * σ * U.1ᴴ * pureStateProjector ψ = U.1 * (σ * (U.1ᴴ * pureStateProjector ψ)) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma scroogeState_conj_unitary (U : Matrix.unitaryGroup d ℂ) {σ : Matrix d d ℂ}
    (hσ : σ.PosSemidef) (ψ : d → ℂ) :
    scroogeState (U.1 * σ * U.1ᴴ) ψ = U.1.mulVec (scroogeState σ (U.1ᴴ.mulVec ψ)) := by
  rw [scroogeState_def, scroogeState_def, scroogeOverlap_conj_unitary, scroogeDistortVec_def,
    scroogeDistortVec_def, sqrtDensity_conj_unitary U hσ, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Unitary conjugation equivariance of `scroogeMoment`: conjugating a positive semidefinite
matrix `σ` by `U` conjugates `scroogeMoment σ k` by `tensorPower k U.1`. -/
theorem scroogeMoment_conj_unitary (U : Matrix.unitaryGroup d ℂ) {σ : Matrix d d ℂ}
    (hσ : σ.PosSemidef) (k : ℕ) :
    scroogeMoment (U.1 * σ * U.1ᴴ) k =
      tensorPower k U.1 * scroogeMoment σ k * (tensorPower k U.1)ᴴ := by
  let fU := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  let eU : EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℂ d :=
    { toLinearEquiv := fU.toLinearEquiv.restrictScalars ℝ, norm_map' := fU.norm_map }
  let g : sphere (0 : EuclideanSpace ℂ d) 1 → sphere (0 : EuclideanSpace ℂ d) 1 :=
    Subtype.map eU fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g :=
    (eU.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have hg_map : (uniformSphereMeasure (EuclideanSpace ℂ d)).map g =
      uniformSphereMeasure (EuclideanSpace ℂ d) := eU.map_uniformSphereMeasure
  have hg_ofLp (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
      U.1ᴴ.mulVec (g φ).val.ofLp = φ.val.ofLp := by
    have hval : (g φ).val = fU φ.val := rfl
    rw [hval, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2,
      Matrix.one_mulVec]
  ext I J
  have hmeas_tgt : AEStronglyMeasurable (fun ψ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (scroogeWeight (U.1 * σ * U.1ᴴ) ψ.val.ofLp : ℂ) *
        (tensorPower k (pureStateProjector (scroogeState (U.1 * σ * U.1ᴴ) ψ.val.ofLp))) I J)
      ((uniformSphereMeasure (EuclideanSpace ℂ d)).map g) := by
    rw [hg_map]
    exact ((Complex.continuous_ofReal.measurable.comp
      (continuous_scroogeWeight _).measurable).mul
      (measurable_tensorPower_scroogeState _ k I J)).aestronglyMeasurable
  rw [scroogeMoment_apply]
  conv_lhs => rw [← hg_map]
  rw [integral_map hg_meas.aemeasurable hmeas_tgt]
  have hpt (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
      (scroogeWeight (U.1 * σ * U.1ᴴ) (g φ).val.ofLp : ℂ) *
        (tensorPower k (pureStateProjector (scroogeState (U.1 * σ * U.1ᴴ) (g φ).val.ofLp))) I J =
      ∑ K : Fin k → d, ∑ L : Fin k → d, (tensorPower k U.1) I K *
        (((scroogeWeight σ φ.val.ofLp : ℂ) *
          (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) K L) *
          (tensorPower k U.1)ᴴ L J) := by
    rw [scroogeWeight_def, scroogeOverlap_conj_unitary, scroogeState_conj_unitary U hσ,
      hg_ofLp, ← scroogeWeight_def, tensorPower_pureStateProjector_mulVec U.1 _ k I J,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ ↦ by ring
  simp_rw [hpt]
  have hint (K L : Fin k → d) :=
    ((integrable_scroogeMoment_entry hσ k K L).mul_const ((tensorPower k U.1)ᴴ L J)).const_mul
      ((tensorPower k U.1) I K)
  rw [integral_finsetSum Finset.univ fun K _ ↦
    integrable_finsetSum Finset.univ fun L _ ↦ hint K L]
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun L _ ↦ hint K L]
  exact Finset.sum_congr rfl fun L _ ↦ by
    rw [integral_const_mul, integral_mul_const, scroogeMoment_apply]; ring

private lemma isDensityMatrix_diagonalEnsemble {ψ₀ : d → ℂ} (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) :
    (diagonalEnsemble ψ₀).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_diagonalEnsemble ψ₀, by
    rw [trace_diagonalEnsemble]
    exact (Matrix.isDensityMatrix_iff.mp (isDensityMatrix_pureStateProjector hψ₀)).2⟩

private lemma isDensityMatrix_conj_unitary (U : Matrix.unitaryGroup d ℂ) {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) : (U.1 * σ * U.1ᴴ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨hσ.posSemidef.mul_mul_conjTranspose_same U.1, by
    rw [Matrix.trace_mul_cycle, show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2,
      Matrix.one_mul, hσ.trace]⟩

private lemma nine_eighths_sq_mul_sq_le_half_mul {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hsmall : 4 * (k : ℝ) ^ 2 * r ≤ 1) :
    (9 / 8 : ℝ) * (k : ℝ) ^ 2 * r ^ 2 ≤ (1 / 2 : ℝ) * (k : ℝ) * r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc (9 / 8 : ℝ) * (k : ℝ) ^ 2 * r ^ 2
        = (9 / 32 : ℝ) * (4 * (k : ℝ) ^ 2 * r) * r := by ring
      _ ≤ (9 / 32 : ℝ) * 1 * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num)) hr
      _ ≤ (1 / 2 : ℝ) * (k : ℝ) * r := by nlinarith

/-- Sharp `O(k ‖σ_diag‖₂)` trace-norm bound (`≤ (5 / 2) k ‖σ_diag‖₂`) between the random-phase
`k`-th moment operator and the exact Scrooge `k`-th moment operator of `diagonalEnsemble ψ₀` in
the low-purity regime `4 k² ‖σ_diag‖₂ ≤ 1`. -/
theorem traceNorm_randomPhaseMoment_sub_scroogeMoment_le {ψ₀ : d → ℂ}
    (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) {k : ℕ}
    (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm (diagonalEnsemble ψ₀) ≤ 1) :
    traceNorm (randomPhaseMoment ψ₀ k - scroogeMoment (diagonalEnsemble ψ₀) k) ≤
      (5 / 2 : ℝ) * (k : ℝ) * hsNorm (diagonalEnsemble ψ₀) := by
  have hσ := isDensityMatrix_diagonalEnsemble hψ₀
  have h1 : traceNorm (randomPhaseMoment ψ₀ k -
      unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k) ≤
      (1 / 2 : ℝ) * (k : ℝ) * hsNorm (diagonalEnsemble ψ₀) :=
    (traceNorm_randomPhaseMoment_sub_unnormalizedScroogeMoment_le_hsNorm hψ₀ hsmall).trans
      (nine_eighths_sq_mul_sq_le_half_mul (hsNorm_nonneg _) hsmall)
  have h2 : traceNorm (unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k -
      scroogeMoment (diagonalEnsemble ψ₀) k) ≤
      2 * (k : ℝ) * hsNorm (diagonalEnsemble ψ₀) := by
    rw [traceNorm_sub_comm]
    exact traceNorm_scroogeMoment_sub_unnormalized_le hσ hsmall
  have htri := traceNorm_sub_le (randomPhaseMoment ψ₀ k)
    (unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k) (scroogeMoment (diagonalEnsemble ψ₀) k)
  linarith

/-- The random-phase ensemble generated by unit vector `ψ₀` forms an additive Scrooge `k`-design
with respect to `diagonalEnsemble ψ₀` with error `(5 / 4) k ‖σ_diag‖₂` when
`4 k² ‖σ_diag‖₂ ≤ 1`. -/
theorem randomPhase_isAdditiveScroogeDesign {ψ₀ : d → ℂ}
    (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) {k : ℕ}
    (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm (diagonalEnsemble ψ₀) ≤ 1) :
    IsAdditiveScroogeDesign (randomPhaseMoment ψ₀ k) (scroogeMoment (diagonalEnsemble ψ₀) k)
      ((5 / 4 : ℝ) * (k : ℝ) * hsNorm (diagonalEnsemble ψ₀)) := by
  rw [isAdditiveScroogeDesign_def, traceDist_def]
  have h := traceNorm_randomPhaseMoment_sub_scroogeMoment_le hψ₀ hsmall
  linarith

/-- Sharp `O(k ‖σ_diag‖₂)` trace-norm bound (`≤ (5 / 2) k ‖U σ_diag Uᴴ‖₂`) between the
random-phase `k`-th moment operator in an arbitrary unitary energy eigenbasis `U` and
`scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k` when `4 k² ‖U σ_diag Uᴴ‖₂ ≤ 1`. -/
theorem traceNorm_unitary_randomPhase_sub_scroogeMoment_le (U : Matrix.unitaryGroup d ℂ)
    {ψ₀ : d → ℂ} (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) {k : ℕ}
    (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) ≤ 1) :
    traceNorm (ensembleMoment (phaseTorusMeasure d)
        (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k -
      scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) ≤
      (5 / 2 : ℝ) * (k : ℝ) * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) := by
  have hσ := isDensityMatrix_conj_unitary U (isDensityMatrix_diagonalEnsemble hψ₀)
  have h1 : traceNorm (ensembleMoment (phaseTorusMeasure d)
        (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k -
      unnormalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) ≤
      (1 / 2 : ℝ) * (k : ℝ) * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) :=
    (traceNorm_unitary_randomPhase_sub_unnormalizedScroogeMoment_le_hsNorm U hψ₀ hsmall).trans
      (nine_eighths_sq_mul_sq_le_half_mul (hsNorm_nonneg _) hsmall)
  have h2 : traceNorm (unnormalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k -
      scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) ≤
      2 * (k : ℝ) * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) := by
    rw [traceNorm_sub_comm]
    exact traceNorm_scroogeMoment_sub_unnormalized_le hσ hsmall
  have htri := traceNorm_sub_le
    (ensembleMoment (phaseTorusMeasure d) (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k)
    (unnormalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)
    (scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)
  linarith

/-- The random-phase ensemble in an arbitrary unitary energy eigenbasis `U` forms an additive
Scrooge `k`-design with respect to `U.1 * diagonalEnsemble ψ₀ * U.1ᴴ` with error
`(5 / 4) k ‖U σ_diag Uᴴ‖₂` when `4 k² ‖U σ_diag Uᴴ‖₂ ≤ 1`. -/
theorem unitary_randomPhase_isAdditiveScroogeDesign (U : Matrix.unitaryGroup d ℂ)
    {ψ₀ : d → ℂ} (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) {k : ℕ}
    (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) ≤ 1) :
    IsAdditiveScroogeDesign
      (ensembleMoment (phaseTorusMeasure d) (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k)
      (scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)
      ((5 / 4 : ℝ) * (k : ℝ) * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ)) := by
  rw [isAdditiveScroogeDesign_def, traceDist_def]
  have h := traceNorm_unitary_randomPhase_sub_scroogeMoment_le U hψ₀ hsmall
  linarith

theorem unitaryTemporalMoment_def (U : Matrix.unitaryGroup d ℂ) (E : d → ℝ) (ψ₀ : d → ℂ)
    (k : ℕ) (T : ℝ) :
    unitaryTemporalMoment U E ψ₀ k T = Matrix.of fun I J ↦ ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
      (tensorPower k (pureStateProjector (U.1.mulVec (timeEvolvedVec E ψ₀ t)))) I J := by rfl

@[simp, grind =] theorem unitaryTemporalMoment_apply (U : Matrix.unitaryGroup d ℂ) (E : d → ℝ)
    (ψ₀ : d → ℂ) (k : ℕ) (T : ℝ) (I J : Fin k → d) :
    unitaryTemporalMoment U E ψ₀ k T I J = ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
      (tensorPower k (pureStateProjector (U.1.mulVec (timeEvolvedVec E ψ₀ t)))) I J := by rfl

@[simp] theorem unitaryTemporalMoment_one (E : d → ℝ) (ψ₀ : d → ℂ) (k : ℕ) (T : ℝ) :
    unitaryTemporalMoment (1 : Matrix.unitaryGroup d ℂ) E ψ₀ k T = temporalMoment E ψ₀ k T := by
  ext I J; simp [unitaryTemporalMoment_apply, temporalMoment_apply]

/-- The finite-time unitary temporal `k`-th moment operator is Hermitian. -/
theorem isHermitian_unitaryTemporalMoment (U : Matrix.unitaryGroup d ℂ) (E : d → ℝ) (ψ₀ : d → ℂ)
    (k : ℕ) (T : ℝ) : (unitaryTemporalMoment U E ψ₀ k T).IsHermitian := by
  ext I J
  change (starRingEnd ℂ) (((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
    (tensorPower k (pureStateProjector (U.1.mulVec (timeEvolvedVec E ψ₀ t)))) J I) = _
  rw [map_mul, map_inv₀, Complex.conj_ofReal]; congr 1
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
    intervalIntegral.intervalIntegral_eq_integral_uIoc, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, ← integral_conj]; congr 2; funext t
  exact congrFun (congrFun (isHermitian_tensorPower k (isHermitian_pureStateProjector _)).eq I) J

/-- Under the `k`-th no-resonance condition, the trace distance from
`unitaryTemporalMoment U E ψ₀ k T` to `scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k`
converges as `T → ∞` to the corresponding random-phase Scrooge trace distance. -/
theorem tendsto_traceDist_unitary_temporalMoment_scroogeMoment (U : Matrix.unitaryGroup d ℂ)
    {E : d → ℝ} {k : ℕ} (hNR : HasNoResonanceCondition E k) (ψ₀ : d → ℂ) :
    Tendsto (fun T : ℝ ↦ traceDist (unitaryTemporalMoment U E ψ₀ k T)
        (scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k))
      atTop
      (𝓝 (traceDist
        (ensembleMoment (phaseTorusMeasure d) (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k)
        (scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k))) := by
  set ρRP := ensembleMoment (phaseTorusMeasure d) (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k
  set ρS := scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k
  have h0 : Tendsto (fun T : ℝ ↦ traceDist (unitaryTemporalMoment U E ψ₀ k T) ρRP) atTop (𝓝 0) := by
    simp_rw [traceDist_def, unitaryTemporalMoment_def]
    simpa using (tendsto_traceNorm_unitary_temporalMoment_sub_randomPhaseMoment U hNR ψ₀).const_mul
      (1 / 2 : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun T ↦ ?_) h0
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨by linarith [traceDist_triangle (unitaryTemporalMoment U E ψ₀ k T) ρRP ρS],
    by linarith [traceDist_triangle ρRP (unitaryTemporalMoment U E ψ₀ k T) ρS,
      traceDist_comm ρRP (unitaryTemporalMoment U E ψ₀ k T)]⟩

/-- Computational-basis specialization of `tendsto_traceDist_unitary_temporalMoment_scroogeMoment`.
-/
theorem tendsto_traceDist_temporalMoment_scroogeMoment {E : d → ℝ} {k : ℕ}
    (hNR : HasNoResonanceCondition E k) (ψ₀ : d → ℂ) :
    Tendsto (fun T : ℝ ↦ traceDist (temporalMoment E ψ₀ k T)
        (scroogeMoment (diagonalEnsemble ψ₀) k))
      atTop (𝓝 (traceDist (randomPhaseMoment ψ₀ k) (scroogeMoment (diagonalEnsemble ψ₀) k))) := by
  have h := tendsto_traceDist_unitary_temporalMoment_scroogeMoment
    (1 : Matrix.unitaryGroup d ℂ) hNR ψ₀
  have hRP : ensembleMoment (phaseTorusMeasure d)
      (fun z ↦ (1 : Matrix d d ℂ).mulVec (randomPhaseVec ψ₀ z)) k = randomPhaseMoment ψ₀ k := by
    rw [randomPhaseMoment_def]; congr 1; funext z; exact Matrix.one_mulVec _
  have hdiag : (1 : Matrix d d ℂ) * diagonalEnsemble ψ₀ * (1 : Matrix d d ℂ)ᴴ =
      diagonalEnsemble ψ₀ := by simp
  simpa only [unitaryTemporalMoment_one, Submonoid.coe_one, hRP, hdiag] using h

/-- Asymptotic `limsup` bound `(5 / 4) k ‖U σ_diag Uᴴ‖₂` on the late-time temporal Scrooge
`k`-design trace distance under the `k`-th no-resonance condition and
`4 k² ‖U σ_diag Uᴴ‖₂ ≤ 1`. -/
theorem limsup_traceDist_unitary_temporalMoment_scroogeMoment_le (U : Matrix.unitaryGroup d ℂ)
    {E : d → ℝ} {ψ₀ : d → ℂ} (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) {k : ℕ}
    (hNR : HasNoResonanceCondition E k)
    (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) ≤ 1) :
    Filter.limsup (fun T : ℝ ↦ traceDist (unitaryTemporalMoment U E ψ₀ k T)
        (scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)) atTop ≤
      (5 / 4 : ℝ) * (k : ℝ) * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) := by
  rw [(tendsto_traceDist_unitary_temporalMoment_scroogeMoment U hNR ψ₀).limsup_eq]
  exact (isAdditiveScroogeDesign_def ..).mp
    (unitary_randomPhase_isAdditiveScroogeDesign U hψ₀ hsmall)

/-- Late-time chaotic Hamiltonian dynamics obeying the `k`-th no-resonance condition forms an
additive Scrooge `k`-design with respect to `U.1 * diagonalEnsemble ψ₀ * U.1ᴴ` with error
`(5 / 4) k ‖U σ_diag Uᴴ‖₂ + δ` for any slack `δ > 0` at all sufficiently large times `T`. -/
theorem eventually_unitary_temporal_isAdditiveScroogeDesign (U : Matrix.unitaryGroup d ℂ)
    {E : d → ℝ} {ψ₀ : d → ℂ} (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) {k : ℕ}
    (hNR : HasNoResonanceCondition E k)
    (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop,
      IsAdditiveScroogeDesign (unitaryTemporalMoment U E ψ₀ k T)
        (scroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k)
        ((5 / 4 : ℝ) * (k : ℝ) * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) + δ) := by
  have hlim := tendsto_traceDist_unitary_temporalMoment_scroogeMoment U hNR ψ₀
  have hRP := unitary_randomPhase_isAdditiveScroogeDesign U hψ₀ hsmall
  rw [isAdditiveScroogeDesign_def] at hRP
  filter_upwards [(tendsto_order.mp hlim).2 _ (lt_add_of_pos_right _ hδ)] with T hT
  rw [isAdditiveScroogeDesign_def]
  linarith

/-- Computational-basis specialization of `eventually_unitary_temporal_isAdditiveScroogeDesign`:
late-time Hamiltonian dynamics in the energy eigenbasis forms an additive Scrooge `k`-design with
respect to `diagonalEnsemble ψ₀` with error `(5 / 4) k ‖σ_diag‖₂ + δ`. -/
theorem eventually_temporal_isAdditiveScroogeDesign {E : d → ℝ} {ψ₀ : d → ℂ}
    (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) {k : ℕ} (hNR : HasNoResonanceCondition E k)
    (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm (diagonalEnsemble ψ₀) ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop,
      IsAdditiveScroogeDesign (temporalMoment E ψ₀ k T) (scroogeMoment (diagonalEnsemble ψ₀) k)
        ((5 / 4 : ℝ) * (k : ℝ) * hsNorm (diagonalEnsemble ψ₀) + δ) := by
  have h := eventually_unitary_temporal_isAdditiveScroogeDesign (1 : Matrix.unitaryGroup d ℂ)
    hψ₀ hNR (by simpa using hsmall) hδ
  simpa [unitaryTemporalMoment_one] using h

end GlobalDynamics

/-! ### 2. Canonical thermal pure quantum (cTPQ) states and relative Scrooge `k`-designs -/

section CTPQNoDec

private def complexEuclideanToRealEquiv (d : Type*) [Fintype d] :
    EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (d ⊕ d) :=
  { toLinearEquiv :=
      (WithLp.linearEquiv 2 ℝ (d → ℂ)).trans (TauCeti.complexToRealEuclidean d).toLinearEquiv
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      change ‖TauCeti.complexToRealEuclidean d x.ofLp‖ ^ 2 = ‖x‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean,
        EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] }

private lemma sphereDirection_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ : sphere (0 : E) 1) {c : ℝ} (hc : 0 < c) (x : E) :
    TauCeti.sphereDirection e₀ (c • x) = TauCeti.sphereDirection e₀ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · conv_lhs => rw [← TauCeti.norm_smul_sphereDirection (e := e₀) x, smul_smul]
    exact TauCeti.sphereDirection_smul_of_pos e₀ (mul_pos hc (norm_pos_iff.mpr hx))
      (TauCeti.sphereDirection e₀ x)

private lemma sphereDirection_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F ≃ₗᵢ[ℝ] E)
    (e₀ : sphere (0 : E) 1) (y : F) :
    TauCeti.sphereDirection e₀ (f y) =
      Subtype.map f (fun z hz ↦ by simpa [mem_sphere_zero_iff_norm] using hz)
        (TauCeti.sphereDirection
          (Subtype.map f.symm (fun z hz ↦ by simpa [mem_sphere_zero_iff_norm] using hz) e₀) y) := by
  set e₁ : sphere (0 : F) 1 :=
    Subtype.map f.symm (fun z hz ↦ by simpa [mem_sphere_zero_iff_norm] using hz) e₀
  let sF : sphere (0 : F) 1 → sphere (0 : E) 1 :=
    Subtype.map f fun z hz ↦ by simpa [mem_sphere_zero_iff_norm] using hz
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [map_zero, TauCeti.sphereDirection_zero]
    exact Subtype.ext (f.apply_symm_apply e₀.1).symm
  · have hsm : f y = ‖y‖ • (sF (TauCeti.sphereDirection e₁ y)).1 := by
      conv_lhs => rw [← TauCeti.norm_smul_sphereDirection (e := e₁) y]
      exact map_smul f ‖y‖ (TauCeti.sphereDirection e₁ y).1
    rw [hsm]
    exact TauCeti.sphereDirection_smul_of_pos e₀ (norm_pos_iff.mpr hy)
      (sF (TauCeti.sphereDirection e₁ y))

variable {d : Type*} [Fintype d]

/-- Normalized Hamiltonian exponential state `e^{-β H / 2} |g⟩ / ‖e^{-β H / 2} |g⟩‖` defining the
canonical thermal pure quantum (cTPQ) ensemble for Hamiltonian `H` at inverse temperature `β`. -/
def ctpqGibbsState [DecidableEq d] (H : Matrix d d ℂ) (β : ℝ) (g : d → ℂ) : d → ℂ :=
  ((Real.sqrt (∑ i : d, ‖(NormedSpace.exp (-(((β / 2 : ℝ) : ℂ) • H))).mulVec g i‖ ^ 2))⁻¹ : ℂ) •
    (NormedSpace.exp (-(((β / 2 : ℝ) : ℂ) • H))).mulVec g

end CTPQNoDec

section CTPQ
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Canonical thermal pure quantum (cTPQ) state `√σ |g⟩ / √⟨g|σ|g⟩` generated from a complex
Gaussian vector `g : d → ℂ` and reference state `σ`. -/
def ctpqState (σ : Matrix d d ℂ) (g : d → ℂ) : d → ℂ := scroogeState σ g

theorem ctpqState_def (σ : Matrix d d ℂ) (g : d → ℂ) : ctpqState σ g = scroogeState σ g := by rfl

@[simp, grind =] theorem ctpqState_apply (σ : Matrix d d ℂ) (g : d → ℂ) (i : d) :
    ctpqState σ g i = ((Real.sqrt (scroogeOverlap σ g))⁻¹ : ℂ) * scroogeDistortVec σ g i := by
  rw [ctpqState_def, scroogeState_apply]

/-- The `k`-th moment operator of the cTPQ ensemble under the standard proper complex Gaussian
measure `properComplexGaussianMeasure 0 1` on `d → ℂ`. -/
def ctpqMoment (σ : Matrix d d ℂ) (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ensembleMoment (properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ)) (ctpqState σ) k

theorem ctpqMoment_def (σ : Matrix d d ℂ) (k : ℕ) :
    ctpqMoment σ k = ensembleMoment
      (properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ)) (ctpqState σ) k := by rfl

@[simp, grind =] theorem ctpqMoment_apply (σ : Matrix d d ℂ) (k : ℕ) (I J : Fin k → d) :
    ctpqMoment σ k I J = ∫ g : d → ℂ,
      (tensorPower k (pureStateProjector (ctpqState σ g))) I J
      ∂properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ) := by
  rw [ctpqMoment_def, ensembleMoment_apply]

/-- The cTPQ `k`-th moment operator is Hermitian. -/
theorem isHermitian_ctpqMoment (σ : Matrix d d ℂ) (k : ℕ) : (ctpqMoment σ k).IsHermitian :=
  isHermitian_ensembleMoment _ _ k

theorem ctpqGibbsState_def (H : Matrix d d ℂ) (β : ℝ) (g : d → ℂ) :
    ctpqGibbsState H β g =
      ((Real.sqrt (∑ i : d,
        ‖(NormedSpace.exp (-(((β / 2 : ℝ) : ℂ) • H))).mulVec g i‖ ^ 2))⁻¹ : ℂ) •
        (NormedSpace.exp (-(((β / 2 : ℝ) : ℂ) • H))).mulVec g := by rfl

@[simp, grind =] theorem ctpqGibbsState_apply (H : Matrix d d ℂ) (β : ℝ) (g : d → ℂ) (j : d) :
    ctpqGibbsState H β g j =
      ((Real.sqrt (∑ i : d,
        ‖(NormedSpace.exp (-(((β / 2 : ℝ) : ℂ) • H))).mulVec g i‖ ^ 2))⁻¹ : ℂ) *
        (NormedSpace.exp (-(((β / 2 : ℝ) : ℂ) • H))).mulVec g j := by rfl

/-- The `k`-th moment operator of the Hamiltonian cTPQ ensemble `ctpqGibbsState H β` under
`properComplexGaussianMeasure 0 1`. -/
def ctpqGibbsMoment (H : Matrix d d ℂ) (β : ℝ) (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ensembleMoment (properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ))
    (ctpqGibbsState H β) k

theorem ctpqGibbsMoment_def (H : Matrix d d ℂ) (β : ℝ) (k : ℕ) :
    ctpqGibbsMoment H β k = ensembleMoment
      (properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ)) (ctpqGibbsState H β) k := by rfl

@[simp, grind =] theorem ctpqGibbsMoment_apply (H : Matrix d d ℂ) (β : ℝ) (k : ℕ)
    (I J : Fin k → d) :
    ctpqGibbsMoment H β k I J = ∫ g : d → ℂ,
      (tensorPower k (pureStateProjector (ctpqGibbsState H β g))) I J
      ∂properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ) := by
  rw [ctpqGibbsMoment_def, ensembleMoment_apply]

/-- Positive real rescaling of the input vector leaves `scroogeState σ` invariant. -/
theorem scroogeState_smul_pos (σ : Matrix d d ℂ) {r : ℝ} (hr : 0 < r) (ψ : d → ℂ) :
    scroogeState σ ((r : ℂ) • ψ) = scroogeState σ ψ := by
  have hov : scroogeOverlap σ ((r : ℂ) • ψ) = r ^ 2 * scroogeOverlap σ ψ := by
    rw [scroogeOverlap_eq_re_trace_mul, pureStateProjector_smul, Matrix.mul_smul, Matrix.trace_smul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, smul_eq_mul, Complex.re_ofReal_mul,
      ← scroogeOverlap_eq_re_trace_mul]
  ext i
  simp only [scroogeState_apply, hov, scroogeDistortVec_def, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  push_cast
  rw [mul_inv, mul_right_comm ((r : ℂ)⁻¹), ← mul_assoc ((r : ℂ)⁻¹),
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul, mul_comm]

/-- For any Hermitian Hamiltonian `H` and inverse temperature `β : ℝ`, `ctpqGibbsState H β` agrees
identically with `ctpqState (Matrix.gibbsDensity H β⁻¹)`. -/
theorem ctpqGibbsState_eq_ctpqState_gibbsDensity {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (g : d → ℂ) :
    ctpqGibbsState H β g = ctpqState (Matrix.gibbsDensity H β⁻¹) g := by
  by_cases hne : Nonempty d
  · have : Nonempty d := hne
    let X : Matrix d d ℂ := -(((β / 2 : ℝ) : ℂ) • H)
    have hX : X.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, hH.eq,
        Complex.star_def, Complex.conj_ofReal]
    let A : Matrix d d ℂ := NormedSpace.exp X
    have hAA : A * A = NormedSpace.exp (-(β • H)) := by
      dsimp only [A]
      rw [← Matrix.exp_add_of_commute X X (Commute.refl X)]
      congr 1; ext i j; simp [X, Complex.real_smul]; ring
    have hY : (-(β • H)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, hH.eq,
        star_trivial]
    set Z : ℝ := RCLike.re (NormedSpace.exp (-(β • H))).trace
    have hZ : 0 < Z := hY.re_trace_exp_pos
    have hσ_eq : Matrix.gibbsDensity H β⁻¹ = Z⁻¹ • (A * A) := by
      rw [Matrix.gibbsDensity_def, inv_inv, hAA]
    have hsqrt : sqrtDensity (Matrix.gibbsDensity H β⁻¹) = (Real.sqrt Z⁻¹) • A := by
      rw [hσ_eq, sqrtDensity_def, CFC.sqrt_eq_iff _ _
        (by rw [hAA]; exact (hY.posDef_exp.posSemidef.smul (inv_nonneg.mpr hZ.le)).nonneg)
        ((hX.posDef_exp.posSemidef.smul (Real.sqrt_nonneg _)).nonneg),
        smul_mul_smul_comm, Real.mul_self_sqrt (inv_nonneg.mpr hZ.le)]
    have hdist : scroogeDistortVec (Matrix.gibbsDensity H β⁻¹) g =
        (Real.sqrt Z⁻¹ : ℂ) • A.mulVec g := by
      ext i; simp [scroogeDistortVec_apply, hsqrt, Matrix.smul_mulVec, Complex.real_smul]
    have hov : scroogeOverlap (Matrix.gibbsDensity H β⁻¹) g =
        Z⁻¹ * ∑ i : d, ‖A.mulVec g i‖ ^ 2 := by
      rw [scroogeOverlap_eq_norm_sq_scroogeDistortVec
        (hH.isDensityMatrix_gibbsDensity β⁻¹).posSemidef, hdist]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (inv_nonneg.mpr hZ.le)]
    have hsZ : (Real.sqrt Z⁻¹ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (inv_pos.mpr hZ)).ne'
    ext j
    rw [ctpqGibbsState_apply, ctpqState_apply]
    change ((Real.sqrt (∑ i : d, ‖A.mulVec g i‖ ^ 2))⁻¹ : ℂ) * A.mulVec g j = _
    rw [hov, hdist, Pi.smul_apply, smul_eq_mul, Real.sqrt_mul (inv_nonneg.mpr hZ.le),
      Complex.ofReal_mul, mul_inv, ← mul_assoc,
      mul_right_comm ((Real.sqrt Z⁻¹ : ℂ)⁻¹) _ (Real.sqrt Z⁻¹ : ℂ),
      inv_mul_cancel₀ hsZ, one_mul]
  · let _ : IsEmpty d := not_nonempty_iff.mp hne
    ext i; exact IsEmpty.elim ‹IsEmpty d› i

/-- For any Hermitian Hamiltonian `H` and inverse temperature `β : ℝ`, `ctpqGibbsMoment H β k`
equals `ctpqMoment (Matrix.gibbsDensity H β⁻¹) k`. -/
theorem ctpqGibbsMoment_eq_ctpqMoment_gibbsDensity {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (k : ℕ) :
    ctpqGibbsMoment H β k = ctpqMoment (Matrix.gibbsDensity H β⁻¹) k := by
  rw [ctpqGibbsMoment_def, ctpqMoment_def]
  congr 1; funext g; exact ctpqGibbsState_eq_ctpqState_gibbsDensity hH β g

private lemma properComplexGaussianMeasure_std_eq_map :
    properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ) =
      (stdGaussian (EuclideanSpace ℝ (d ⊕ d))).map
        (fun y ↦ (TauCeti.complexToRealEuclidean d).symm ((Real.sqrt 2⁻¹ : ℝ) • y)) := by
  have hsqrt : CFC.sqrt ((2⁻¹ : ℝ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ)) =
      (Real.sqrt 2⁻¹ : ℝ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) := by
    rw [CFC.sqrt_eq_iff _ _ (Matrix.PosSemidef.one.smul (by positivity)).nonneg
      (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg, smul_mul_smul_comm,
      Real.mul_self_sqrt (by positivity), mul_one]
  have hclm : (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (CFC.sqrt ((2⁻¹ : ℝ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ))) :
        EuclideanSpace ℝ (d ⊕ d) → EuclideanSpace ℝ (d ⊕ d)) =
      fun y ↦ (Real.sqrt 2⁻¹ : ℝ) • y := by
    rw [hsqrt]; funext y
    ext i; simp [Matrix.toEuclideanCLM]
  rw [properComplexGaussianMeasure_def, map_zero, complexGaussianRealCovariance_def,
    Matrix.realify_one, multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    Measure.map_map (TauCeti.complexToRealEuclidean d).symm.continuous.measurable
      (ContinuousLinearMap.continuous _).measurable]
  congr 1; funext y; simp [hclm]

/-- Normalizing a standard proper complex Gaussian vector `properComplexGaussianMeasure 0 1` onto
the complex unit sphere pushes forward to the Haar measure `uniformSphereMeasure`. -/
theorem map_sphereDirection_properComplexGaussianMeasure
    (e₀ : sphere (0 : EuclideanSpace ℂ d) 1) :
    (properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ)).map
      (fun g : d → ℂ ↦ TauCeti.sphereDirection e₀ (WithLp.toLp 2 g)) =
      uniformSphereMeasure (EuclideanSpace ℂ d) := by
  let eℂℝ := complexEuclideanToRealEquiv d
  let e₁ : sphere (0 : EuclideanSpace ℝ (d ⊕ d)) 1 :=
    Subtype.map eℂℝ (fun z hz ↦ by simpa [mem_sphere_zero_iff_norm] using hz) e₀
  let sMap : sphere (0 : EuclideanSpace ℝ (d ⊕ d)) 1 → sphere (0 : EuclideanSpace ℂ d) 1 :=
    Subtype.map eℂℝ.symm (fun z hz ↦ by simpa [mem_sphere_zero_iff_norm] using hz)
  have hsMap_meas : Measurable sMap := eℂℝ.symm.continuous.measurable.subtype_map _
  have hmeas_dir : Measurable (fun g : d → ℂ ↦ TauCeti.sphereDirection e₀ (WithLp.toLp 2 g)) :=
    (TauCeti.measurable_sphereDirection e₀).comp (PiLp.continuous_toLp 2 (fun _ : d ↦ ℂ)).measurable
  have hmeas_in : Measurable
      (fun y : EuclideanSpace ℝ (d ⊕ d) ↦
        (TauCeti.complexToRealEuclidean d).symm ((Real.sqrt 2⁻¹ : ℝ) • y)) :=
    ((TauCeti.complexToRealEuclidean d).symm.continuous.comp
      (continuous_id.const_smul (Real.sqrt 2⁻¹ : ℝ))).measurable
  rw [properComplexGaussianMeasure_std_eq_map, Measure.map_map hmeas_dir hmeas_in]
  have hcomp : (fun g : d → ℂ ↦ TauCeti.sphereDirection e₀ (WithLp.toLp 2 g)) ∘
      (fun y : EuclideanSpace ℝ (d ⊕ d) ↦
        (TauCeti.complexToRealEuclidean d).symm ((Real.sqrt 2⁻¹ : ℝ) • y)) =
      sMap ∘ TauCeti.sphereDirection e₁ := by
    funext y
    have hlin : WithLp.toLp 2 ((TauCeti.complexToRealEuclidean d).symm
        ((Real.sqrt 2⁻¹ : ℝ) • y)) = (Real.sqrt 2⁻¹ : ℝ) • eℂℝ.symm y := by
      rw [map_smul]; rfl
    simp only [Function.comp_def, hlin]
    rw [sphereDirection_smul_pos e₀ (by positivity), sphereDirection_linearIsometryEquiv eℂℝ.symm]
    rfl
  rw [hcomp, ← Measure.map_map hsMap_meas (TauCeti.measurable_sphereDirection e₁),
    stdGaussian_map_sphereDirection e₁]
  exact eℂℝ.symm.map_uniformSphereMeasure

private lemma ae_ne_zero_properComplexGaussianMeasure [Nonempty d] :
    ∀ᵐ g ∂properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ), g ≠ 0 := by
  have : Nonempty (d ⊕ d) := Sum.inl ‹Nonempty d›.some |> Nonempty.intro
  have : Nontrivial (EuclideanSpace ℝ (d ⊕ d)) := inferInstance
  let F : EuclideanSpace ℝ (d ⊕ d) → (d → ℂ) :=
    fun y ↦ (TauCeti.complexToRealEuclidean d).symm ((Real.sqrt 2⁻¹ : ℝ) • y)
  have hF_meas : Measurable F :=
    ((TauCeti.complexToRealEuclidean d).symm.continuous.comp
      (continuous_id.const_smul (Real.sqrt 2⁻¹ : ℝ))).measurable
  have hpre : F ⁻¹' {(0 : d → ℂ)} = {(0 : EuclideanSpace ℝ (d ⊕ d))} := by
    ext y; simp only [F, Set.mem_preimage, Set.mem_singleton_iff]
    rw [(TauCeti.complexToRealEuclidean d).symm.map_eq_zero_iff, smul_eq_zero]
    simp
  have hzero : (stdGaussian (EuclideanSpace ℝ (d ⊕ d))) {(0 : EuclideanSpace ℝ (d ⊕ d))} = 0 := by
    rw [stdGaussian_eq_withDensity]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  rw [ae_iff, show {g : d → ℂ | ¬ g ≠ 0} = {(0 : d → ℂ)} by ext g; simp,
    properComplexGaussianMeasure_std_eq_map,
    Measure.map_apply hF_meas (measurableSet_singleton 0), hpre, hzero]

/-- On any nonempty finite Hilbert space, `ctpqMoment σ k` equals the `k`-th ensemble moment of
`scroogeState σ` over `uniformSphereMeasure`. -/
theorem ctpqMoment_eq_ensembleMoment_sphere [Nonempty d] (σ : Matrix d d ℂ) (k : ℕ) :
    ctpqMoment σ k =
      ensembleMoment (uniformSphereMeasure (EuclideanSpace ℂ d))
        (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeState σ φ.val.ofLp) k := by
  let i₀ : d := Classical.arbitrary d
  let e₀ : sphere (0 : EuclideanSpace ℂ d) 1 :=
    ⟨EuclideanSpace.single i₀ 1, by simp⟩
  let dir : (d → ℂ) → sphere (0 : EuclideanSpace ℂ d) 1 :=
    fun g ↦ TauCeti.sphereDirection e₀ (WithLp.toLp 2 g)
  have hdir_meas : Measurable dir :=
    (TauCeti.measurable_sphereDirection e₀).comp (PiLp.continuous_toLp 2 (fun _ : d ↦ ℂ)).measurable
  have hmap := map_sphereDirection_properComplexGaussianMeasure e₀
  ext I J
  rw [ctpqMoment_apply, ensembleMoment_apply, ← hmap]
  rw [integral_map hdir_meas.aemeasurable (by
    rw [hmap]; exact (measurable_tensorPower_scroogeState σ k I J).aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_properComplexGaussianMeasure] with g hg
  have hx : (WithLp.toLp 2 g : EuclideanSpace ℂ d) ≠ 0 := fun h0 ↦
    hg (congrArg WithLp.ofLp h0)
  have hnorm : 0 < ‖(WithLp.toLp 2 g : EuclideanSpace ℂ d)‖ := norm_pos_iff.mpr hx
  have hg_eq : g = (‖(WithLp.toLp 2 g : EuclideanSpace ℂ d)‖ : ℂ) • (dir g).val.ofLp := by
    have hsm := congrArg WithLp.ofLp
      (TauCeti.norm_smul_sphereDirection (e := e₀) (WithLp.toLp 2 g))
    ext i
    simp only [dir, Pi.smul_apply, smul_eq_mul, ← Complex.real_smul]
    exact (congrFun hsm i).symm
  have hst : ctpqState σ g = scroogeState σ (dir g).val.ofLp := by
    rw [ctpqState_def]
    conv_lhs => rw [hg_eq, scroogeState_smul_pos σ hnorm]
  exact congrFun (congrFun (congrArg (fun v ↦ tensorPower k (pureStateProjector v)) hst) I) J

/-- Exact Haar integral representation of the cTPQ `k`-th moment operator:
`E_{φ ~ Haar}[⟨φ|σ|φ⟩^{-k} (√σ |φ⟩⟨φ| √σ)^{⊗ k}]`. -/
theorem ctpqMoment_eq_integral_haar [Nonempty d] {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (k : ℕ) :
    ctpqMoment σ k = Matrix.of fun I J ↦
      ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
        (((scroogeOverlap σ φ.val.ofLp) ^ k)⁻¹ : ℂ) *
          (tensorPower k (sqrtDensity σ * pureStateProjector φ.val.ofLp * sqrtDensity σ)) I J
        ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by
  rw [ctpqMoment_eq_ensembleMoment_sphere σ k]
  ext I J
  simp only [ensembleMoment_apply, Matrix.of_apply]
  congr 1; funext φ
  rw [pureStateProjector_scroogeState hσ φ.val.ofLp, tensorPower_smul, Matrix.smul_apply,
    smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Complex.ofReal_inv,
    Complex.ofReal_pow]

/-- Exact factorization of `ctpqMoment σ k` through `weightedHaarMoment σ k k` when
`k < ⌊‖σ‖⁻¹⌋`. -/
theorem ctpqMoment_eq_conj_weightedHaarMoment {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    {k : ℕ} (hkm : k < Nat.floor ‖σ‖⁻¹) :
    ctpqMoment σ k =
      ((Fintype.card d : ℂ) ^ k) •
        (tensorPower k (sqrtDensity σ) * weightedHaarMoment σ k k *
          tensorPower k (sqrtDensity σ)) := by
  have : Nonempty d := hσ.nonempty
  let μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  let S := tensorPower k (sqrtDensity σ)
  rw [ctpqMoment_eq_integral_haar hσ.posSemidef k]
  ext I J
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hint (K L : Fin k → d) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      S I K * ((((scroogeWeight σ φ.val.ofLp) ^ (-(k : ℤ)) : ℝ) •
        (tensorPower k (pureStateProjector φ.val.ofLp)) K L) * S L J)) μS :=
    ((integrable_weightedHaarMoment_entry hσ hkm K L).mul_const (S L J)).const_mul (S I K)
  rw [show (∑ K : Fin k → d, ∑ L : Fin k → d,
        S I K * weightedHaarMoment σ k k K L * S L J) =
      ∫ φ, ∑ K : Fin k → d, ∑ L : Fin k → d,
        S I K * ((((scroogeWeight σ φ.val.ofLp) ^ (-(k : ℤ)) : ℝ) •
          (tensorPower k (pureStateProjector φ.val.ofLp)) K L) * S L J) ∂μS by
    rw [integral_finsetSum Finset.univ fun K _ ↦
      integrable_finsetSum Finset.univ fun L _ ↦ hint K L]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun L _ ↦ hint K L]
    exact Finset.sum_congr rfl fun L _ ↦ by
      rw [weightedHaarMoment_apply, integral_const_mul, integral_mul_const, mul_assoc],
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
  dsimp only
  have hDne : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hscalar : (((scroogeOverlap σ φ.val.ofLp) ^ k)⁻¹ : ℂ) =
      (Fintype.card d : ℂ) ^ k * ((scroogeWeight σ φ.val.ofLp ^ (-(k : ℤ)) : ℝ) : ℂ) := by
    rw [zpow_neg, zpow_natCast, scroogeWeight_def, mul_pow, mul_inv, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero k hDne), one_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  have hmat : (∑ K : Fin k → d, ∑ L : Fin k → d,
      S I K * ((((scroogeWeight σ φ.val.ofLp) ^ (-(k : ℤ)) : ℝ) •
        (tensorPower k (pureStateProjector φ.val.ofLp)) K L) * S L J)) =
      ((scroogeWeight σ φ.val.ofLp ^ (-(k : ℤ)) : ℝ) : ℂ) *
        (tensorPower k (sqrtDensity σ * pureStateProjector φ.val.ofLp * sqrtDensity σ)) I J := by
    rw [← tensorPower_mul, ← tensorPower_mul]
    simp only [S, Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmat, ← mul_assoc, ← hscalar]

private lemma floor_inv_norm_gt_of_hsNorm_bound {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    {k : ℕ} (hsmall : 20 * (k : ℝ) ^ 2 * hsNorm σ ≤ 1) : k < Nat.floor ‖σ‖⁻¹ := by
  have hpos : 0 < ‖σ‖ := norm_pos_iff.mpr fun h0 ↦ by
    have ht := hσ.trace; rw [h0, Matrix.trace_zero] at ht; exact zero_ne_one ht
  have hop : ‖σ‖ ≤ hsNorm σ := by rw [← opNorm_def]; exact opNorm_le_hsNorm σ
  have hhs1 : hsNorm σ ≤ 1 := (hsNorm_le_traceNorm σ).trans_eq <| by
    rw [traceNorm_of_posSemidef hσ.posSemidef, hσ.trace, Complex.one_re]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.le_floor (by rw [← one_div, le_div_iff₀ hpos]; push_cast; linarith)
  · have h20 : (20 * k ^ 2 : ℝ) * ‖σ‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hop (by positivity)).trans hsmall
    have hfl : 20 * k ^ 2 ≤ Nat.floor ‖σ‖⁻¹ := Nat.le_floor (by
      rw [← one_div, le_div_iff₀ hpos]; push_cast at h20 ⊢; linarith)
    nlinarith

/-- Relative operator approximation between `ctpqMoment σ k` and `unnormalizedScroogeMoment σ k`
to relative error `3 · 4^k · k · ‖σ‖₂` whenever `20 k² ‖σ‖₂ ≤ 1`. -/
theorem isRelativeOperatorApprox_ctpqMoment_unnormalized {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {k : ℕ} (hsmall : 20 * (k : ℝ) ^ 2 * hsNorm σ ≤ 1) :
    IsRelativeOperatorApprox (ctpqMoment σ k) (unnormalizedScroogeMoment σ k)
      (3 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm σ) := by
  have hkm := floor_inv_norm_gt_of_hsNorm_bound hσ hsmall
  have hrel := isRelativeOperatorApprox_weightedHaarMoment hσ k k hsmall
  let C : Matrix (Fin k → d) (Fin k → d) ℂ :=
    ((Real.sqrt (Fintype.card d) : ℂ) ^ k) • tensorPower k (sqrtDensity σ)
  have hC_conj (X : Matrix (Fin k → d) (Fin k → d) ℂ) :
      C * X * Cᴴ = ((Fintype.card d : ℂ) ^ k) •
        (tensorPower k (sqrtDensity σ) * X * tensorPower k (sqrtDensity σ)) := by
    have hCh : Cᴴ = C := by
      simp only [C, Matrix.conjTranspose_smul,
        (isHermitian_tensorPower k (isHermitian_sqrtDensity σ)).eq, star_pow, Complex.star_def,
        Complex.conj_ofReal]
    rw [hCh]
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simpa only [hC_conj, ← ctpqMoment_eq_conj_weightedHaarMoment hσ hkm,
    ← unnormalizedScroogeMoment_def] using hrel.conj C

private lemma twenty_mul_sq_le_six_mul_four_pow_mul (k : ℕ) :
    20 * k ^ 2 ≤ 6 * 4 ^ k * k := by
  have hpow : ∀ n : ℕ, 1 ≤ n → 20 * n ≤ 6 * 4 ^ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · calc 20 * k ^ 2 = (20 * k) * k := by ring
      _ ≤ (6 * 4 ^ k) * k := Nat.mul_le_mul_right k (hpow k hk)

private lemma isRelativeOperatorApprox_mono {m : Type*} {A B : Matrix m m ℂ} {ε₁ ε₂ : ℝ}
    (h : IsRelativeOperatorApprox A B ε₁) (hB : B.PosSemidef) (hε : ε₁ ≤ ε₂) :
    IsRelativeOperatorApprox A B ε₂ := by
  rw [isRelativeOperatorApprox_iff_posSemidef] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [show A - ((1 - ε₂ : ℝ) : ℂ) • B =
        (A - ((1 - ε₁ : ℝ) : ℂ) • B) + ((ε₂ - ε₁ : ℝ) : ℂ) • B by ext; simp; ring]
    exact h.1.add (hB.smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩))
  · rw [show ((1 + ε₂ : ℝ) : ℂ) • B - A =
        (((1 + ε₁ : ℝ) : ℂ) • B - A) + ((ε₂ - ε₁ : ℝ) : ℂ) • B by ext; simp; ring]
    exact h.2.add (hB.smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩))

/-- The cTPQ ensemble `ctpqMoment σ k` forms a relative Scrooge `k`-design with relative error
`(1 + 3 · 4^k · k · ‖σ‖₂)(1 + 6 · 4^k · (k - 1) · ‖σ‖₂) - 1` whenever `6 · 4^k · k · ‖σ‖₂ ≤ 1`. -/
theorem ctpq_isRelativeScroogeDesign {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) {k : ℕ}
    (hsmall : 6 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm σ ≤ 1) :
    IsRelativeScroogeDesign (ctpqMoment σ k) (scroogeMoment σ k)
      ((1 + 3 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm σ) *
        (1 + 6 * (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) * hsNorm σ) - 1) := by
  have : Nonempty d := hσ.nonempty
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hctpq0 : ctpqMoment σ 0 = 1 := by
      ext I J
      rw [ctpqMoment_apply, Subsingleton.elim I J, Matrix.one_apply_eq]
      simp [tensorPower_apply]
    have hsc0 : scroogeMoment σ 0 = 1 := by
      ext I J
      rw [scroogeMoment_apply, Subsingleton.elim I J, Matrix.one_apply_eq]
      simp only [tensorPower_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [integral_scroogeWeight_eq_trace hσ.posSemidef, hσ.trace]
    rw [hctpq0, hsc0]
    simpa [isRelativeScroogeDesign_def] using
      isRelativeOperatorApprox_self (Matrix.PosSemidef.one) le_rfl
  · have h20 : 20 * (k : ℝ) ^ 2 * hsNorm σ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast twenty_mul_sq_le_six_mul_four_pow_mul k)
        (hsNorm_nonneg σ)).trans hsmall
    have h6 : 6 * (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) * hsNorm σ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.sub_le k 1)) (by positivity)) (hsNorm_nonneg σ)).trans hsmall
    have h1 := isRelativeOperatorApprox_ctpqMoment_unnormalized hσ h20
    have h2 := (isRelativeScroogeDesign_def ..).mp
      (isRelativeScroogeDesign_unnormalizedScroogeMoment hσ hk h6)
    have htr := h1.trans h2 (posSemidef_scroogeMoment hσ.posSemidef k)
      (mul_nonneg (by positivity) (hsNorm_nonneg σ))
      (mul_nonneg (by positivity) (hsNorm_nonneg σ))
    rw [isRelativeScroogeDesign_def]
    convert htr using 1; ring

/-- Linearized `O(4^k k ‖σ‖₂)` relative Scrooge `k`-design bound for `ctpqMoment σ k` under
`6 · 4^k · k · ‖σ‖₂ ≤ 1`. -/
theorem ctpq_isRelativeScroogeDesign_linear {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) {k : ℕ}
    (hsmall : 6 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm σ ≤ 1) :
    IsRelativeScroogeDesign (ctpqMoment σ k) (scroogeMoment σ k)
      (12 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm σ) := by
  set s : ℝ := (4 : ℝ) ^ k * (k : ℝ) * hsNorm σ
  set s' : ℝ := (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) * hsNorm σ
  have hs_nn : 0 ≤ s := mul_nonneg (by positivity) (hsNorm_nonneg σ)
  have hs'_nn : 0 ≤ s' := mul_nonneg (by positivity) (hsNorm_nonneg σ)
  have hs'_le : s' ≤ s := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le k 1)) (by positivity))
    (hsNorm_nonneg σ)
  have hs_ub : 6 * s ≤ 1 := by simpa [s, mul_assoc] using hsmall
  rw [isRelativeScroogeDesign_def]
  exact isRelativeOperatorApprox_mono
    ((isRelativeScroogeDesign_def ..).mp (ctpq_isRelativeScroogeDesign hσ hsmall))
    (posSemidef_scroogeMoment hσ.posSemidef k)
    (calc (1 + 3 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm σ) *
          (1 + 6 * (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) * hsNorm σ) - 1
        = (1 + 3 * s) * (1 + 6 * s') - 1 := by simp only [s, s']; ring
      _ ≤ 12 * s := by nlinarith
      _ = 12 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm σ := by simp only [s]; ring)

/-- For any Hermitian Hamiltonian `H` on a nonempty finite Hilbert space and inverse temperature
`β : ℝ`, the Hamiltonian cTPQ ensemble `ctpqGibbsMoment H β k` forms a relative Scrooge `k`-design
with respect to `Matrix.gibbsDensity H β⁻¹` when `6 · 4^k · k · ‖σ_β‖₂ ≤ 1`. -/
theorem ctpq_gibbs_isRelativeScroogeDesign [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) {k : ℕ}
    (hsmall : 6 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm (Matrix.gibbsDensity H β⁻¹) ≤ 1) :
    IsRelativeScroogeDesign (ctpqGibbsMoment H β k)
      (scroogeMoment (Matrix.gibbsDensity H β⁻¹) k)
      ((1 + 3 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm (Matrix.gibbsDensity H β⁻¹)) *
        (1 + 6 * (4 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) * hsNorm (Matrix.gibbsDensity H β⁻¹)) - 1) := by
  rw [ctpqGibbsMoment_eq_ctpqMoment_gibbsDensity hH β k]
  exact ctpq_isRelativeScroogeDesign (hH.isDensityMatrix_gibbsDensity β⁻¹) hsmall

/-- Linearized `O(4^k k ‖σ_β‖₂)` relative Scrooge `k`-design bound for `ctpqGibbsMoment H β k`. -/
theorem ctpq_gibbs_isRelativeScroogeDesign_linear [Nonempty d] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (β : ℝ) {k : ℕ}
    (hsmall : 6 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm (Matrix.gibbsDensity H β⁻¹) ≤ 1) :
    IsRelativeScroogeDesign (ctpqGibbsMoment H β k)
      (scroogeMoment (Matrix.gibbsDensity H β⁻¹) k)
      (12 * (4 : ℝ) ^ k * (k : ℝ) * hsNorm (Matrix.gibbsDensity H β⁻¹)) := by
  rw [ctpqGibbsMoment_eq_ctpqMoment_gibbsDensity hH β k]
  exact ctpq_isRelativeScroogeDesign_linear (hH.isDensityMatrix_gibbsDensity β⁻¹) hsmall

end CTPQ

/-! ### 3. Concrete joint non-degenerate witness -/

section Witness

private lemma pow_two_add_inj :
    ∀ {x y z w : ℕ}, x ≤ y → z ≤ w → 2 ^ x + 2 ^ y = 2 ^ z + 2 ^ w → x = z ∧ y = w := by
  intro x
  induction x with
  | zero =>
    intro y z w _ hzw h
    rcases z with _ | z
    · exact ⟨rfl, Nat.pow_right_injective (a := 2) (by decide) (by dsimp; omega)⟩
    · exfalso
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have := @Nat.one_le_two_pow z; have := @Nat.one_le_two_pow w'
      rcases y with _ | y <;> { simp only [pow_zero, pow_succ] at h; omega }
  | succ x ih =>
    intro y z w hxy hzw h
    rcases z with _ | z
    · exfalso
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have := @Nat.one_le_two_pow x; have := @Nat.one_le_two_pow y'
      rcases w with _ | w <;> { simp only [pow_zero, pow_succ] at h; omega }
    · obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have h' : 2 ^ x + 2 ^ y' = 2 ^ z + 2 ^ w' := by simp only [pow_succ] at h; omega
      obtain ⟨rfl, rfl⟩ := ih (by omega) (by omega) h'
      exact ⟨rfl, rfl⟩

private lemma hasNoResonanceCondition_two_quarter_inv_pow {d : Type*} {idx : d → ℕ}
    (hidx : Function.Injective idx) :
    HasNoResonanceCondition (fun p : d ↦ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ idx p) 2 := by
  rw [hasNoResonanceCondition_def]
  intro I J
  refine ⟨fun hsum ↦ ?_, fun ⟨π, hπ⟩ ↦ ?_⟩
  · simp only [Fin.sum_univ_two] at hsum
    set a := idx (I 0); set b := idx (I 1); set c := idx (J 0); set e := idx (J 1)
    let M := a + b + c + e
    have hmul (n : ℕ) (hn : n ≤ M) : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ M = ((2 ^ (M - n) : ℕ) : ℝ) := by
      have hsplit : M = n + (M - n) := (Nat.add_sub_of_le hn).symm
      conv_lhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    have hreal : (2 : ℝ)⁻¹ ^ a * (2 : ℝ) ^ M + (2 : ℝ)⁻¹ ^ b * (2 : ℝ) ^ M =
        (2 : ℝ)⁻¹ ^ c * (2 : ℝ) ^ M + (2 : ℝ)⁻¹ ^ e * (2 : ℝ) ^ M :=
      calc (2 : ℝ)⁻¹ ^ a * (2 : ℝ) ^ M + (2 : ℝ)⁻¹ ^ b * (2 : ℝ) ^ M
          = (1 / 4 * (2 : ℝ)⁻¹ ^ a + 1 / 4 * (2 : ℝ)⁻¹ ^ b) * (4 * (2 : ℝ) ^ M) := by ring
        _ = (1 / 4 * (2 : ℝ)⁻¹ ^ c + 1 / 4 * (2 : ℝ)⁻¹ ^ e) * (4 * (2 : ℝ) ^ M) := by rw [hsum]
        _ = (2 : ℝ)⁻¹ ^ c * (2 : ℝ) ^ M + (2 : ℝ)⁻¹ ^ e * (2 : ℝ) ^ M := by ring
    rw [hmul a (by omega), hmul b (by omega), hmul c (by omega), hmul e (by omega)] at hreal
    have hnat : 2 ^ (M - a) + 2 ^ (M - b) = 2 ^ (M - c) + 2 ^ (M - e) := by exact_mod_cast hreal
    have hcases : (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
      rcases le_total (M - a) (M - b) with hab | hab <;>
        rcases le_total (M - c) (M - e) with hce | hce
      · have := pow_two_add_inj hab hce hnat; omega
      · rw [add_comm (2 ^ (M - c))] at hnat; have := pow_two_add_inj hab hce hnat; omega
      · rw [add_comm (2 ^ (M - a))] at hnat; have := pow_two_add_inj hab hce hnat; omega
      · rw [add_comm (2 ^ (M - a)), add_comm (2 ^ (M - c))] at hnat
        have := pow_two_add_inj hab hce hnat; omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨1, funext fun r ↦ ?_⟩
      fin_cases r <;> simp [hidx h1, hidx h2]
    · refine ⟨Equiv.swap 0 1, funext fun r ↦ ?_⟩
      fin_cases r <;> simp [hidx h1, hidx h2]
  · rw [← hπ]; exact (Equiv.sum_comp π (fun r ↦ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ idx (I r))).symm

private lemma gibbsDensity_diagonal_one_inv {m : Type*} [Fintype m] [DecidableEq m] (E : m → ℝ) :
    Matrix.gibbsDensity (Matrix.diagonal fun p : m ↦ (E p : ℂ)) (1 : ℝ)⁻¹ =
      Matrix.diagonal fun p : m ↦ ((Real.exp (-E p) / ∑ q : m, Real.exp (-E q) : ℝ) : ℂ) := by
  have hexp : NormedSpace.exp (-Matrix.diagonal fun p : m ↦ (E p : ℂ)) =
      Matrix.diagonal fun p : m ↦ (Real.exp (-E p) : ℂ) := by
    rw [show (-Matrix.diagonal fun p : m ↦ (E p : ℂ)) =
        Matrix.diagonal fun p : m ↦ ((-E p : ℝ) : ℂ) by
      ext p q; by_cases h : p = q <;> simp [h],
      Matrix.exp_diagonal, Pi.exp_def]
    congr 1; funext p; rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [Matrix.gibbsDensity_def, inv_inv, one_smul, hexp, Matrix.trace_diagonal]
  have htr : RCLike.re (∑ p : m, (Real.exp (-E p) : ℂ)) = ∑ q : m, Real.exp (-E q) := by
    simp only [RCLike.re_eq_complex_re, Complex.re_sum, Complex.ofReal_re]
  rw [htr]; ext p q
  by_cases hpq : p = q
  · subst hpq; simp [Complex.real_smul, div_eq_inv_mul]
  · simp [Matrix.diagonal_apply_ne _ hpq]

/-- Concrete joint non-degenerate witness on `d = Fin 2 × Fin 500000` at `k = 2` simultaneously
instantiating both chaotic late-time Scrooge `2`-design emergence (with
`HasNoResonanceCondition`, non-uniform `diagonalEnsemble ψ₀ ≠ I / D`, and error `≤ 3 / 1000`) and
thermal Gibbs cTPQ relative Scrooge `2`-design emergence (with `β = 1`, `σ_β ≠ I / D`, and
relative error `< 1`). -/
theorem globalScrooge_witness :
    let d := Fin 2 × Fin 500000
    let E : d → ℝ := fun p ↦ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (finProdFinEquiv p : ℕ)
    let H : Matrix d d ℂ := Matrix.diagonal fun p ↦ (E p : ℂ)
    let ψ₀ : d → ℂ := fun p ↦
      if p.1 = 0 then (Real.sqrt (3 / 5000000) : ℂ) else (Real.sqrt (7 / 5000000) : ℂ)
    let σ_diag := diagonalEnsemble ψ₀
    let σ_β := Matrix.gibbsDensity H (1 : ℝ)⁻¹
    H.IsHermitian ∧
    HasNoResonanceCondition E 2 ∧
    ∑ p : d, ‖ψ₀ p‖ ^ 2 = 1 ∧
    σ_diag ≠ ((Fintype.card d : ℂ)⁻¹) • (1 : Matrix d d ℂ) ∧
    4 * (2 : ℝ) ^ 2 * hsNorm σ_diag < 1 ∧
    IsAdditiveScroogeDesign (randomPhaseMoment ψ₀ 2) (scroogeMoment σ_diag 2) (3 / 1000) ∧
    (∀ᶠ T : ℝ in atTop,
      IsAdditiveScroogeDesign (temporalMoment E ψ₀ 2 T) (scroogeMoment σ_diag 2) (4 / 1000)) ∧
    σ_β ≠ ((Fintype.card d : ℂ)⁻¹) • (1 : Matrix d d ℂ) ∧
    6 * (4 : ℝ) ^ 2 * (2 : ℝ) * hsNorm σ_β < 1 ∧
    IsRelativeScroogeDesign (ctpqGibbsMoment H 1 2) (scroogeMoment σ_β 2)
      (12 * (4 : ℝ) ^ 2 * (2 : ℝ) * hsNorm σ_β) ∧
    12 * (4 : ℝ) ^ 2 * (2 : ℝ) * hsNorm σ_β < 1 := by
  let d := Fin 2 × Fin 500000
  let E : d → ℝ := fun p ↦ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (finProdFinEquiv p : ℕ)
  let H : Matrix d d ℂ := Matrix.diagonal fun p ↦ (E p : ℂ)
  let ψ₀ : d → ℂ := fun p ↦
    if p.1 = 0 then (Real.sqrt (3 / 5000000) : ℂ) else (Real.sqrt (7 / 5000000) : ℂ)
  let σ_diag := diagonalEnsemble ψ₀
  let σ_β := Matrix.gibbsDensity H (1 : ℝ)⁻¹
  have hH : H.IsHermitian := by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [H]
    · simp [H, Matrix.diagonal_apply_ne _ hpq, Matrix.diagonal_apply_ne _ (Ne.symm hpq)]
  have hNR : HasNoResonanceCondition E 2 :=
    hasNoResonanceCondition_two_quarter_inv_pow (Fin.val_injective.comp finProdFinEquiv.injective)
  have hnorm_sq (p : d) :
      ‖ψ₀ p‖ ^ 2 = if p.1 = 0 then (3 / 5000000 : ℝ) else (7 / 5000000 : ℝ) := by
    dsimp only [ψ₀]; split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have hψ₀ : ∑ p : d, ‖ψ₀ p‖ ^ 2 = 1 := by
    simp_rw [hnorm_sq]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hdiag_ne : σ_diag ≠ ((Fintype.card d : ℂ)⁻¹) • (1 : Matrix d d ℂ) := by
    intro heq
    have h0 := congrArg Complex.re (congrFun (congrFun heq (0, 0)) (0, 0))
    simp only [σ_diag, diagonalEnsemble_def, Matrix.diagonal_apply_eq, ← Complex.ofReal_pow,
      hnorm_sq, ↓reduceIte, Complex.ofReal_re, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, d, Fintype.card_prod, Fintype.card_fin] at h0
    norm_num at h0
  have hhs_diag : hsNorm σ_diag < 11 / 10000 := by
    have hsq : hsNorm σ_diag ^ 2 < (11 / 10000 : ℝ) ^ 2 := by
      rw [hsNorm_sq_of_isHermitian (isHermitian_diagonalEnsemble ψ₀), diagonalEnsemble_def,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_sum,
        Complex.ofReal_re, hnorm_sq]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    nlinarith [hsNorm_nonneg σ_diag]
  have hsmall_diag : 4 * (2 : ℝ) ^ 2 * hsNorm σ_diag < 1 := by linarith
  have herr_diag : (5 / 4 : ℝ) * (2 : ℝ) * hsNorm σ_diag ≤ 3 / 1000 := by linarith
  have hRP_des : IsAdditiveScroogeDesign (randomPhaseMoment ψ₀ 2) (scroogeMoment σ_diag 2)
      (3 / 1000) :=
    (randomPhase_isAdditiveScroogeDesign hψ₀ hsmall_diag.le).mono herr_diag
  have htemp_des : ∀ᶠ T : ℝ in atTop,
      IsAdditiveScroogeDesign (temporalMoment E ψ₀ 2 T) (scroogeMoment σ_diag 2) (4 / 1000) := by
    filter_upwards [eventually_temporal_isAdditiveScroogeDesign hψ₀ hNR hsmall_diag.le
      (δ := 1 / 1000) (by norm_num)] with T hT
    exact hT.mono (by linarith)
  set Z : ℝ := ∑ p : d, Real.exp (-E p)
  have hσβ_eq : σ_β = Matrix.diagonal fun p : d ↦ ((Real.exp (-E p) / Z : ℝ) : ℂ) :=
    gibbsDensity_diagonal_one_inv E
  have hE_bounds (p : d) : 0 < E p ∧ E p ≤ 1 / 4 := by
    refine ⟨by positivity, ?_⟩
    have hpow : (2 : ℝ)⁻¹ ^ (finProdFinEquiv p : ℕ) ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    dsimp only [E]; linarith
  have hexp_bounds (p : d) : 3 / 4 ≤ Real.exp (-E p) ∧ Real.exp (-E p) ≤ 1 := by
    have hEb := hE_bounds p
    refine ⟨by linarith [Real.add_one_le_exp (-E p)], Real.exp_le_one_iff.mpr (by linarith)⟩
  have hZ_ge : 750000 ≤ Z := by
    have hsum : ∑ _p : d, (3 / 4 : ℝ) ≤ Z := Finset.sum_le_sum fun p _ ↦ (hexp_bounds p).1
    simp only [Finset.sum_const, Finset.card_univ, d, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    linarith
  have hZ_pos : 0 < Z := by linarith
  have hσβ_ne : σ_β ≠ ((Fintype.card d : ℂ)⁻¹) • (1 : Matrix d d ℂ) := by
    intro heq
    have h0 := congrArg Complex.re (congrFun (congrFun heq (0, 0)) (0, 0))
    have h1 := congrArg Complex.re (congrFun (congrFun heq (0, 1)) (0, 1))
    simp only [hσβ_eq, Matrix.diagonal_apply_eq, Complex.ofReal_re, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0 h1
    have hexp_eq : Real.exp (-E (0, 0)) = Real.exp (-E (0, 1)) :=
      (div_left_inj₀ hZ_pos.ne').mp (h0.trans h1.symm)
    have hE_eq := neg_inj.mp (Real.exp_injective hexp_eq)
    have hpow_eq : (2 : ℝ)⁻¹ ^ (finProdFinEquiv ((0 : Fin 2), (0 : Fin 500000)) : ℕ) =
        (2 : ℝ)⁻¹ ^ (finProdFinEquiv ((0 : Fin 2), (1 : Fin 500000)) : ℕ) := by
      dsimp only [E] at hE_eq; linarith
    have hidx_eq := pow_right_injective₀ (by norm_num) (by norm_num) hpow_eq
    have hp_eq := finProdFinEquiv.injective (Fin.ext hidx_eq)
    exact absurd (congrArg Prod.snd hp_eq) (by decide)
  have hhs_β : hsNorm σ_β < 1 / 500 := by
    have hsq : hsNorm σ_β ^ 2 < (1 / 500 : ℝ) ^ 2 := by
      have hHerm : σ_β.IsHermitian := (hH.isDensityMatrix_gibbsDensity _).isHermitian
      rw [hsNorm_sq_of_isHermitian hHerm, hσβ_eq, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal]
      simp only [← sq, ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
      have hterm (p : d) : (Real.exp (-E p) / Z) ^ 2 ≤ (1 / 750000 : ℝ) ^ 2 := by
        have hw : Real.exp (-E p) / Z ≤ 1 / 750000 :=
          (div_le_div_of_nonneg_right (hexp_bounds p).2 hZ_pos.le).trans
            (div_le_div_of_nonneg_left zero_le_one (by norm_num) hZ_ge)
        exact sq_le_sq' (by linarith [div_nonneg (Real.exp_nonneg (-E p)) hZ_pos.le]) hw
      have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hterm p
      simp only [Finset.sum_const, Finset.card_univ, d, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      norm_num at hsum
      linarith
    nlinarith [hsNorm_nonneg σ_β]
  have hsmall_β : 6 * (4 : ℝ) ^ 2 * (2 : ℝ) * hsNorm σ_β < 1 := by linarith
  have hsmall_β12 : 12 * (4 : ℝ) ^ 2 * (2 : ℝ) * hsNorm σ_β < 1 := by linarith
  exact ⟨hH, hNR, hψ₀, hdiag_ne, hsmall_diag, hRP_des, htemp_des, hσβ_ne, hsmall_β,
    ctpq_gibbs_isRelativeScroogeDesign_linear hH 1 hsmall_β.le, hsmall_β12⟩

end Witness

end Papers.arxiv_2601_00266
