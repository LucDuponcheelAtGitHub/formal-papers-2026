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

public import PaperLib.Analysis.Bochner.CramerWold
public import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2604_23436.StepBoundsAndLyapunov

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Multivariate Hall–Heyde Martingale CLT, Slutsky Perturbations, and Matrix Transition Damping

This module formalizes the multivariate martingale array central limit theorem, multivariate
Slutsky and localized-Markov perturbation tools, and deterministic matrix transition product
damping estimates used in Section 4.1 and Appendix B.6 of Wang–Du–Na (`arXiv:2604.23436v2`),
proved under standard Lean axioms:

1. **Centered multivariate Gaussian marginals and Cramér–Wold characterization**:
   directional marginals of `ProbabilityTheory.multivariateGaussian 0 V` (`V.PosSemidef`) on
   `EuclideanSpace ℝ (Fin d)` (`directionalMarginal_centeredMultivariateGaussian`,
   `map_inner_centeredMultivariateGaussian`) and Cramér–Wold equivalences for weak convergence
   and `MeasureTheory.TendstoInDistribution`
   (`tendsto_probabilityMeasure_euclidean_iff_forall_directionalMarginal`,
   `tendstoInDistribution_euclidean_iff_forall_inner`,
   `tendstoInDistribution_centeredGaussian_iff_forall_inner`,
   `tendstoInDistribution_centeredGaussian_hasLaw_iff_forall_inner`).
2. **Lemma B.5 (`\label{lemma:hall}`, Multivariate Hall–Heyde Martingale Array CLT)**:
   conditional-Lindeberg martingale array central limit theorem on `EuclideanSpace ℝ (Fin d)`
   with convergence in probability (`multivariate_hall_heyde_clt`) and its almost-sure
   specialization (`multivariate_hall_heyde_clt_of_ae`), reducing each projection
   `u ↦ ⟪W t i, u⟫_ℝ` to `IsMartingaleDiffArray.tendstoInDistribution_sum_of_condLindeberg`.
3. **Multivariate Slutsky, scaling, and localized-$L^1$ convergence helpers**:
   additive Slutsky perturbation (`tendstoInDistribution_add_of_tendsto_measureReal_norm_ge_zero`),
   deterministic scalar-ratio scaling (`tendstoInDistribution_smul_of_tendsto_one`), almost-sure to
   in-probability transfer (`tendsto_measureReal_norm_ge_zero_of_ae`), and localized Markov
   localization (`measureReal_norm_ge_le_localized_L1`,
   `tendsto_measureReal_norm_ge_zero_of_localized_L1`).
4. **Matrix transition product $\Pi_{n,m}$ and damping exponent $d_t \to -\infty$**:
   ordered matrix product `stepTransProd`, algebraic splitting, commutativity, symmetry, and
   spectral diagonalization (`conj_stepTransProd_eq_diagonal`), operator norm and exponential
   damping bounds (`norm_one_sub_smul_le`, `norm_stepTransProd_le_scalarStepProd`,
   `norm_stepTransProd_le_exp`), unconditional split bound (`exists_stepTransProd_split_bound`),
   divergence $d_t = -\lambda_m \Phi_t - \frac{1}{2} \log \varphi_{t-1} \to -\infty$
   (`tendsto_dampingExponent_atBot`), and the three Appendix B.6 damping corollaries
   (`tendsto_norm_stepTransProd_div_sqrt_stepSize_zero`,
   `exists_bound_inv_stepSize_mul_sum_stepSize_sq_mul_norm_stepTransProd_sq`,
   `tendsto_sum_stepSize_div_sqrt_mul_norm_stepTransProd_rpow_zero`).

## Source correspondence

- Appendix B.6 (`appendix.tex`, lines 982–1032): `directionalMarginal_centeredMultivariateGaussian`,
  `tendstoInDistribution_centeredGaussian_iff_forall_inner`, `multivariate_hall_heyde_clt`,
  `multivariate_hall_heyde_clt_of_ae`,
  `tendstoInDistribution_add_of_tendsto_measureReal_norm_ge_zero`,
  `tendstoInDistribution_smul_of_tendsto_one`, `stepTransProd`, `tendsto_dampingExponent_atBot`,
  `tendsto_norm_stepTransProd_div_sqrt_stepSize_zero`.
- Appendix B.6 (`appendix.tex`, lines 1054–1081, 1144–1182):
  `exists_stepTransProd_split_bound`,
  `exists_bound_inv_stepSize_mul_sum_stepSize_sq_mul_norm_stepTransProd_sq`,
  `tendsto_sum_stepSize_div_sqrt_mul_norm_stepTransProd_rpow_zero`,
  `measureReal_norm_ge_le_localized_L1`, `tendsto_measureReal_norm_ge_zero_of_localized_L1`.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Centered Multivariate Gaussian Marginals and Cramér–Wold Characterization -/

section GaussianCramerWold

variable {d : ℕ}

private lemma toNNReal_dotProduct_mulVec_eq {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    (u : EuclideanSpace ℝ (Fin d)) :
    Real.toNNReal (u.ofLp ⬝ᵥ V *ᵥ u.ofLp) =
      NNReal.mk (u.ofLp ⬝ᵥ V *ᵥ u.ofLp) (hV.dotProduct_mulVec_nonneg u.ofLp) :=
  NNReal.coe_injective (Real.coe_toNNReal _ (hV.dotProduct_mulVec_nonneg u.ofLp))

/-- The directional marginal of `ProbabilityTheory.multivariateGaussian 0 V` (`V.PosSemidef`) along
`u : EuclideanSpace ℝ (Fin d)` is the centered one-dimensional Gaussian law with variance
`uᵀ V u`. -/
theorem directionalMarginal_centeredMultivariateGaussian {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosSemidef) (u : EuclideanSpace ℝ (Fin d)) :
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) V).directionalMarginal u
      = ProbabilityTheory.gaussianReal 0 (Real.toNNReal (u.ofLp ⬝ᵥ V *ᵥ u.ofLp)) := by
  rw [Measure.directionalMarginal_def,
    ProbabilityTheory.map_inner_right_multivariateGaussian 0 u hV, inner_zero_left,
    toNNReal_dotProduct_mulVec_eq hV u]
  rfl

/-- Pushforward form of `directionalMarginal_centeredMultivariateGaussian`: pushing
`ProbabilityTheory.multivariateGaussian 0 V` forward along `x ↦ ⟪x, u⟫_ℝ` yields
`ProbabilityTheory.gaussianReal 0 (Real.toNNReal (u.ofLp ⬝ᵥ V *ᵥ u.ofLp))`. -/
theorem map_inner_centeredMultivariateGaussian {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    (u : EuclideanSpace ℝ (Fin d)) :
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) V).map
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫_ℝ) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (u.ofLp ⬝ᵥ V *ᵥ u.ofLp)) := by
  rw [← Measure.directionalMarginal_def]
  exact directionalMarginal_centeredMultivariateGaussian hV u

/-- **Cramér–Wold weak convergence on `EuclideanSpace ℝ (Fin d)` (`ProbabilityMeasure` form)**:
a sequence of Borel probability measures on `EuclideanSpace ℝ (Fin d)` converges weakly to `μ₀` if
and only if all one-dimensional directional marginals converge weakly on `ℝ`. -/
theorem tendsto_probabilityMeasure_euclidean_iff_forall_directionalMarginal
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ u : EuclideanSpace ℝ (Fin d),
        Tendsto (fun t ↦ (μ t).directionalMarginal u) atTop (𝓝 (μ₀.directionalMarginal u)) :=
  ProbabilityMeasure.tendsto_iff_forall_directionalMarginal_tendsto

/-- **Cramér–Wold device for `TendstoInDistribution` on `EuclideanSpace ℝ (Fin d)`**:
random vectors `X t : Ω → EuclideanSpace ℝ (Fin d)` converge in distribution to `Z` if and only if
every scalar inner-product projection `ω ↦ ⟪X t ω, u⟫_ℝ` converges in distribution to
`ω' ↦ ⟪Z ω', u⟫_ℝ`. -/
theorem tendstoInDistribution_euclidean_iff_forall_inner {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ t, AEMeasurable (X t) P) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P' ↔
      ∀ u : EuclideanSpace ℝ (Fin d),
        TendstoInDistribution (fun t ω ↦ ⟪X t ω, u⟫_ℝ) atTop (fun ω' ↦ ⟪Z ω', u⟫_ℝ)
          (fun _ ↦ P) P' :=
  MeasureTheory.tendstoInDistribution_iff_forall_inner hX hZ

/-- **Centered multivariate Gaussian Cramér–Wold characterization (`HasLaw` form)**:
`X t → Z` in distribution where `HasLaw Z (multivariateGaussian 0 V) P'` (`V.PosSemidef`) if and
only if for every direction `u`, `⟪X t ·, u⟫_ℝ` converges in distribution to
`gaussianReal 0 (Real.toNNReal (u.ofLp ⬝ᵥ V *ᵥ u.ofLp))`. -/
theorem tendstoInDistribution_centeredGaussian_hasLaw_iff_forall_inner {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ t, AEMeasurable (X t) P)
    (hZ : HasLaw Z (ProbabilityTheory.multivariateGaussian 0 V) P') :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P' ↔
      ∀ u : EuclideanSpace ℝ (Fin d),
        TendstoInDistribution (fun t ω ↦ ⟪X t ω, u⟫_ℝ) atTop (id : ℝ → ℝ) (fun _ ↦ P)
          (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (u.ofLp ⬝ᵥ V *ᵥ u.ofLp))) := by
  rw [ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff hV hX hZ]
  refine forall_congr' fun u ↦ ?_
  rw [inner_zero_left, toNNReal_dotProduct_mulVec_eq hV u]

/-- **Centered multivariate Gaussian Cramér–Wold characterization (canonical target measure form)**:
`X t` converges in distribution to `ProbabilityTheory.multivariateGaussian 0 V` (`V.PosSemidef`) if
and only if every projection `⟪X t ·, u⟫_ℝ` converges in distribution to
`ProbabilityTheory.gaussianReal 0 (Real.toNNReal (u.ofLp ⬝ᵥ V *ᵥ u.ofLp))`. -/
theorem tendstoInDistribution_centeredGaussian_iff_forall_inner {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, AEMeasurable (X t) P) :
    TendstoInDistribution X atTop (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 V) ↔
      ∀ u : EuclideanSpace ℝ (Fin d),
        TendstoInDistribution (fun t ω ↦ ⟪X t ω, u⟫_ℝ) atTop (id : ℝ → ℝ) (fun _ ↦ P)
          (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (u.ofLp ⬝ᵥ V *ᵥ u.ofLp))) :=
  tendstoInDistribution_centeredGaussian_hasLaw_iff_forall_inner hV hX HasLaw.id

end GaussianCramerWold

/-! ### 2. Lemma B.5: Multivariate Hall–Heyde Martingale Array CLT -/

section MultivariateHallHeyde

variable {d : ℕ}

private lemma l2_opNorm_vecMulVec_le (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ ≤ ‖v‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖v‖) fun w ↦ ?_
  have happly : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).trans
      LinearMap.toContinuousLinearMap) (Matrix.vecMulVec v.ofLp v.ofLp) w = ⟪w, v⟫_ℝ • v := by
    ext i
    change ((Matrix.vecMulVec v.ofLp v.ofLp) *ᵥ w.ofLp) i = ⟪w, v⟫_ℝ * v.ofLp i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [happly, norm_smul, Real.norm_eq_abs]
  calc |⟪w, v⟫_ℝ| * ‖v‖
      ≤ (‖w‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w v) (norm_nonneg v)
    _ = ‖v‖ ^ 2 * ‖w‖ := by ring

private lemma abs_dotProduct_mulVec_le_l2_opNorm (M : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    |u.ofLp ⬝ᵥ M *ᵥ u.ofLp| ≤ ‖M‖ * ‖u‖ ^ 2 := by
  have hinner :
      u.ofLp ⬝ᵥ M *ᵥ u.ofLp = ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (M *ᵥ u.ofLp), u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
  rw [hinner]
  calc |⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (M *ᵥ u.ofLp), u⟫_ℝ|
      ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (M *ᵥ u.ofLp)‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖M‖ * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mulVec M u) (norm_nonneg u)
    _ = ‖M‖ * ‖u‖ ^ 2 := by ring

private lemma dotProduct_vecMulVec_eq_inner_sq (v u : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ (Matrix.vecMulVec v.ofLp v.ofLp) *ᵥ u.ofLp = ⟪v, u⟫_ℝ ^ 2 := by
  have hinner : ⟪v, u⟫_ℝ = ∑ i : Fin d, u.ofLp i * v.ofLp i := by simp [PiLp.inner_apply]
  rw [hinner, sq]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_vecMulVec_of_memLp_two {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure[m0] Ω} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ Matrix.vecMulVec (X ω).ofLp (X ω).ofLp) P := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ Matrix.vecMulVec v.ofLp v.ofLp) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  exact ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX).mono'
    (hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ l2_opNorm_vecMulVec_le (X ω))

private lemma condExp_inner_sq_ae_eq_quadForm_condExp_vecMulVec {Ω : Type*}
    {m m0 : MeasurableSpace Ω} {P : Measure[m0] Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (u : EuclideanSpace ℝ (Fin d)) :
    P[fun ω ↦ ⟪X ω, u⟫_ℝ ^ 2 | m] =ᵐ[P]
      fun ω ↦ u.ofLp ⬝ᵥ
        (P[fun ω' ↦ Matrix.vecMulVec (X ω').ofLp (X ω').ofLp | m] ω) *ᵥ u.ofLp := by
  let Q : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ u.ofLp ⬝ᵥ M *ᵥ u.ofLp
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r A ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  have hcomm := Q.comp_condExp_comm (m := m) (integrable_vecMulVec_of_memLp_two hX)
  have hcomp :
      Q ∘ (fun ω ↦ Matrix.vecMulVec (X ω).ofLp (X ω).ofLp) = fun ω ↦ ⟪X ω, u⟫_ℝ ^ 2 := by
    ext ω; exact dotProduct_vecMulVec_eq_inner_sq (X ω) u
  rw [hcomp] at hcomm
  exact hcomm.symm

/-- **Lemma B.5 (`\label{lemma:hall}`, `appendix.tex:1024–1032`, Multivariate Hall–Heyde Martingale
Array CLT)**: let `W : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)` be a square-integrable martingale
difference triangular array with respect to filtration `ℱ` (`W t i` is `ℱ (i + 1)`-measurable and
`P[W t i | ℱ i] =ᵐ[P] 0`). If `∑_{i < t} P[W t i (W t i)ᵀ | ℱ i] → VStar` in probability with
`VStar.PosSemidef` and the vector conditional Lindeberg condition holds in probability, then
`∑_{i < t} W t i` converges in distribution to `ProbabilityTheory.multivariateGaussian 0 VStar`. -/
theorem multivariate_hall_heyde_clt {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {W : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {VStar : Matrix (Fin d) (Fin d) ℝ} (hVStar : VStar.PosSemidef)
    (hW_meas : ∀ t i, i < t → StronglyMeasurable[ℱ (i + 1)] (W t i))
    (hW_memLp : ∀ t i, i < t → MemLp (W t i) 2 P)
    (hW_cond : ∀ t i, i < t → P[W t i | ℱ i] =ᵐ[P] 0)
    (hCov_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun t ↦ P.real {ω | ε ≤
        ‖(∑ i ∈ Finset.range t,
          P[fun ω' ↦ Matrix.vecMulVec (W t i ω').ofLp (W t i ω').ofLp | ℱ i] ω) - VStar‖})
        atTop (𝓝 0))
    (hLind_prob : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun t ↦ P.real {ω | δ ≤
        ∑ i ∈ Finset.range t,
          P[fun ω' ↦ if ε < ‖W t i ω'‖ then ‖W t i ω'‖ ^ 2 else 0 | ℱ i] ω})
        atTop (𝓝 0)) :
    TendstoInDistribution (fun t ω ↦ ∑ i ∈ Finset.range t, W t i ω) atTop
      (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 VStar) := by
  have hmda_vec : ProbabilityTheory.IsMartingaleDiffArray W (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    ProbabilityTheory.isMartingaleDiffArray_iff.mpr fun t i hi ↦
      ⟨hW_meas t i hi, hW_memLp t i hi, (hW_memLp t i hi).integrable one_le_two, hW_cond t i hi⟩
  have hsum_aem : ∀ t, AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range t, W t i ω) P := fun t ↦
    (Finset.stronglyMeasurable_fun_sum (Finset.range t) fun i hi ↦
      (hW_meas t i (Finset.mem_range.mp hi)).mono (ℱ.le (i + 1))).aemeasurable
  rw [tendstoInDistribution_centeredGaussian_iff_forall_inner hVStar hsum_aem]
  intro u
  have hproj_eq : (fun t ω ↦ ⟪∑ i ∈ Finset.range t, W t i ω, u⟫_ℝ) =
      fun t ω ↦ ∑ i ∈ Finset.range t, ⟪W t i ω, u⟫_ℝ := by ext t ω; rw [sum_inner]
  rw [hproj_eq]
  by_cases hu : u = 0
  · subst hu
    have hvar0 : Real.toNNReal ((0 : EuclideanSpace ℝ (Fin d)).ofLp ⬝ᵥ VStar *ᵥ
        (0 : EuclideanSpace ℝ (Fin d)).ofLp) = 0 := by simp
    have hzero_fn : (fun (t : ℕ) (ω : Ω) ↦
        ∑ i ∈ Finset.range t, ⟪W t i ω, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ) =
        fun _ _ ↦ (0 : ℝ) := by ext t ω; simp
    rw [hzero_fn]
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
    have hmap : (fun _ : ℕ ↦
        (⟨P.map (fun _ : Ω ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun _ ↦ ⟨(ProbabilityTheory.gaussianReal 0 (Real.toNNReal
          ((0 : EuclideanSpace ℝ (Fin d)).ofLp ⬝ᵥ VStar *ᵥ
            (0 : EuclideanSpace ℝ (Fin d)).ofLp))).map id, inferInstance⟩ :=
      funext fun _ ↦ ProbabilityMeasure.toMeasure_injective (by rw [hvar0]; simp)
    exact hmap ▸ tendsto_const_nhds
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
    let Y : ℕ → ℕ → Ω → ℝ := fun t i ω ↦ ⟪W t i ω, u⟫_ℝ
    have hY_mda : ProbabilityTheory.IsMartingaleDiffArray Y (fun _ ↦ ℱ) id (fun _ ↦ P) :=
      hmda_vec.inner_right u
    let vu : ℝ≥0 := Real.toNNReal (u.ofLp ⬝ᵥ VStar *ᵥ u.ofLp)
    have hvu_coe : (vu : ℝ) = u.ofLp ⬝ᵥ VStar *ᵥ u.ofLp :=
      Real.coe_toNNReal _ (hVStar.dotProduct_mulVec_nonneg u.ofLp)
    have hV_prob : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun t ↦ P.real {ω | ε ≤
          |ProbabilityTheory.rowPredictableQuadVar Y (fun _ ↦ ℱ) id (fun _ ↦ P) t ω - (vu : ℝ)|})
          atTop (𝓝 0) := by
      intro ε hε
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_)
        (hCov_prob (ε / ‖u‖ ^ 2) (div_pos hε hu_sq_pos))
      have hall : ∀ i : Fin t, ∀ᵐ ω ∂P,
          P[fun ω' ↦ Y t i.1 ω' ^ 2 | ℱ i.1] ω =
            u.ofLp ⬝ᵥ (P[fun ω' ↦
              Matrix.vecMulVec (W t i.1 ω').ofLp (W t i.1 ω').ofLp | ℱ i.1] ω) *ᵥ u.ofLp :=
        fun i ↦ condExp_inner_sq_ae_eq_quadForm_condExp_vecMulVec (hW_memLp t i.1 i.2) u
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [eventually_all.mpr hall] with ω hω hle
      have hquad : ProbabilityTheory.rowPredictableQuadVar Y (fun _ ↦ ℱ) id (fun _ ↦ P) t ω -
          (vu : ℝ) =
          u.ofLp ⬝ᵥ ((∑ i ∈ Finset.range t,
            P[fun ω' ↦ Matrix.vecMulVec (W t i ω').ofLp (W t i ω').ofLp | ℱ i] ω) - VStar)
            *ᵥ u.ofLp := by
        rw [ProbabilityTheory.rowPredictableQuadVar_def, hvu_coe]
        simp only [id_eq, Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ hω ⟨i, Finset.mem_range.mp hi⟩
      change ε ≤ _ at hle
      change ε / ‖u‖ ^ 2 ≤ _
      rw [hquad] at hle
      rw [div_le_iff₀ hu_sq_pos]
      exact hle.trans (abs_dotProduct_mulVec_le_l2_opNorm _ u)
    have hL_cond : ProbabilityTheory.IsCondLindebergArray Y (fun _ ↦ ℱ) id (fun _ ↦ P) := by
      rw [ProbabilityTheory.isCondLindebergArray_iff]
      intro ε hε δ hδ
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_)
        (hLind_prob (ε / ‖u‖) (div_pos hε hu_pos) (δ / ‖u‖ ^ 2) (div_pos hδ hu_sq_pos))
      have hall : ∀ i : Fin t, ∀ᵐ ω ∂P,
          P[fun ω' ↦ (Y t i.1 ω') ^ 2 * Set.indicator {ω'' | ε < |Y t i.1 ω''|} 1 ω' | ℱ i.1] ω ≤
            ‖u‖ ^ 2 * P[fun ω' ↦ if ε / ‖u‖ < ‖W t i.1 ω'‖ then ‖W t i.1 ω'‖ ^ 2 else 0 |
              ℱ i.1] ω := by
        intro i
        have hW_sm : StronglyMeasurable (W t i.1) := (hW_meas t i.1 i.2).mono (ℱ.le (i.1 + 1))
        have hY_sm : StronglyMeasurable (Y t i.1) := hY_mda.stronglyMeasurable_ambient t i.2
        have hW_sq_int : Integrable (fun ω' ↦ ‖W t i.1 ω'‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm (hW_memLp t i.1 i.2).aestronglyMeasurable).mp
            (hW_memLp t i.1 i.2)
        have hlhs_int : Integrable
            (fun ω' ↦ (Y t i.1 ω') ^ 2 * Set.indicator {ω'' | ε < |Y t i.1 ω''|} 1 ω') P := by
          have hs : MeasurableSet {ω'' | ε < |Y t i.1 ω''|} :=
            stronglyMeasurable_const.measurableSet_lt hY_sm.norm
          refine Integrable.mono' (hY_mda.integrable_sq t i.2)
            ((hY_sm.pow 2).mul (stronglyMeasurable_const.indicator hs)).aestronglyMeasurable
            (ae_of_all _ fun ω' ↦ ?_)
          rw [Real.norm_eq_abs, Set.indicator_apply]
          split_ifs
          · simp [abs_of_nonneg (sq_nonneg (Y t i.1 ω'))]
          · simp [sq_nonneg (Y t i.1 ω')]
        have hrhs_int : Integrable
            (fun ω' ↦ if ε / ‖u‖ < ‖W t i.1 ω'‖ then ‖W t i.1 ω'‖ ^ 2 else 0) P := by
          have hs : MeasurableSet {ω'' | ε / ‖u‖ < ‖W t i.1 ω''‖} :=
            stronglyMeasurable_const.measurableSet_lt hW_sm.norm
          have heq : (fun ω' ↦ if ε / ‖u‖ < ‖W t i.1 ω'‖ then ‖W t i.1 ω'‖ ^ 2 else 0) =
              {ω'' | ε / ‖u‖ < ‖W t i.1 ω''‖}.indicator (fun ω' ↦ ‖W t i.1 ω'‖ ^ 2) := by
            ext ω'; by_cases hω' : ε / ‖u‖ < ‖W t i.1 ω'‖ <;> simp [hω']
          rw [heq]; exact hW_sq_int.indicator hs
        have hpt : ∀ ω',
            (Y t i.1 ω') ^ 2 * Set.indicator {ω'' | ε < |Y t i.1 ω''|} 1 ω' ≤
              ‖u‖ ^ 2 * (if ε / ‖u‖ < ‖W t i.1 ω'‖ then ‖W t i.1 ω'‖ ^ 2 else 0) := fun ω' ↦ by
          rw [Set.indicator_apply]
          split_ifs with h1 h2
          · simp only [Pi.one_apply, mul_one]
            have hsq : |Y t i.1 ω'| ^ 2 ≤ (‖W t i.1 ω'‖ * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (W t i.1 ω') u) 2
            rw [sq_abs, mul_pow] at hsq; linarith
          · exfalso; apply h2
            simp only [Set.mem_ofPred_eq] at h1
            rw [div_lt_iff₀ hu_pos]
            exact h1.trans_le (abs_real_inner_le_norm (W t i.1 ω') u)
          · rw [mul_zero]; positivity
          · rw [mul_zero, mul_zero]
        have hmono := condExp_mono (m := ℱ i.1) hlhs_int (hrhs_int.const_mul (‖u‖ ^ 2))
          (ae_of_all _ hpt)
        filter_upwards [hmono, condExp_smul (μ := P) (‖u‖ ^ 2)
          (fun ω' ↦ if ε / ‖u‖ < ‖W t i.1 ω'‖ then ‖W t i.1 ω'‖ ^ 2 else 0)
          (ℱ i.1)] with ω hm hsm
        simpa only [Pi.smul_apply, smul_eq_mul] using hm.trans_eq hsm
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [eventually_all.mpr hall] with ω hω hle
      change δ ≤ _ at hle
      simp only [id_eq] at hle
      rw [div_le_iff₀ hu_sq_pos]
      calc δ ≤ ∑ i ∈ Finset.range t,
            P[fun ω' ↦ (Y t i ω') ^ 2 * Set.indicator {ω'' | ε < |Y t i ω''|} 1 ω' | ℱ i] ω := hle
        _ ≤ ∑ i ∈ Finset.range t,
            ‖u‖ ^ 2 * P[fun ω' ↦ if ε / ‖u‖ < ‖W t i ω'‖ then ‖W t i ω'‖ ^ 2 else 0 | ℱ i] ω :=
          Finset.sum_le_sum fun i hi ↦ hω ⟨i, Finset.mem_range.mp hi⟩
        _ = (∑ i ∈ Finset.range t,
            P[fun ω' ↦ if ε / ‖u‖ < ‖W t i ω'‖ then ‖W t i ω'‖ ^ 2 else 0 | ℱ i] ω) * ‖u‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]
    exact hY_mda.tendstoInDistribution_sum_of_condLindeberg hV_prob hL_cond HasLaw.id

private lemma tendsto_measureReal_dist_ge_of_tendsto_ae {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} {c : E}
    (hX : ∀ n, AEMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist (X n ω) c}) atTop (𝓝 0) := by
  have htm : TendstoInMeasure P X atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hX n).aestronglyMeasurable) hae
  have hlim_enn : Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ edist (X n ω) c}) atTop (𝓝 0) :=
    htm (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have hlim_real :
      Tendsto (fun n ↦ P.real {ω | ENNReal.ofReal ε ≤ edist (X n ω) c}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
  refine hlim_real.congr fun n ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, edist_dist]
  exact ENNReal.ofReal_le_ofReal_iff (dist_nonneg (x := X n ω) (y := c))

/-- **Almost-sure specialization of Lemma B.5 (`\label{lemma:hall}`, `appendix.tex:1024–1032`)**:
if the predictable covariance sum converges to `VStar` almost surely and the conditional Lindeberg
sum converges to `0` almost surely for every `ε > 0`, then `∑_{i < t} W t i` converges in
distribution to `ProbabilityTheory.multivariateGaussian 0 VStar`. -/
theorem multivariate_hall_heyde_clt_of_ae {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {W : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {VStar : Matrix (Fin d) (Fin d) ℝ} (hVStar : VStar.PosSemidef)
    (hW_meas : ∀ t i, i < t → StronglyMeasurable[ℱ (i + 1)] (W t i))
    (hW_memLp : ∀ t i, i < t → MemLp (W t i) 2 P)
    (hW_cond : ∀ t i, i < t → P[W t i | ℱ i] =ᵐ[P] 0)
    (hCov_ae : ∀ᵐ ω ∂P,
      Tendsto (fun t ↦ ∑ i ∈ Finset.range t,
        P[fun ω' ↦ Matrix.vecMulVec (W t i ω').ofLp (W t i ω').ofLp | ℱ i] ω)
        atTop (𝓝 VStar))
    (hLind_ae : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P,
      Tendsto (fun t ↦ ∑ i ∈ Finset.range t,
        P[fun ω' ↦ if ε < ‖W t i ω'‖ then ‖W t i ω'‖ ^ 2 else 0 | ℱ i] ω)
        atTop (𝓝 0)) :
    TendstoInDistribution (fun t ω ↦ ∑ i ∈ Finset.range t, W t i ω) atTop
      (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 VStar) := by
  refine multivariate_hall_heyde_clt hVStar hW_meas hW_memLp hW_cond ?_ ?_
  · intro ε hε
    have hcov_aem : ∀ t, AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range t,
        P[fun ω' ↦ Matrix.vecMulVec (W t i ω').ofLp (W t i ω').ofLp | ℱ i] ω) P := fun t ↦
      (Finset.stronglyMeasurable_fun_sum (Finset.range t) fun i _ ↦
        stronglyMeasurable_condExp.mono (ℱ.le i)).aemeasurable
    simpa only [dist_eq_norm] using
      tendsto_measureReal_dist_ge_of_tendsto_ae hcov_aem hCov_ae hε
  · intro ε hε δ hδ
    have hlind_aem : ∀ t, AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range t,
        P[fun ω' ↦ if ε < ‖W t i ω'‖ then ‖W t i ω'‖ ^ 2 else 0 | ℱ i] ω) P := fun t ↦
      (Finset.stronglyMeasurable_fun_sum (Finset.range t) fun i _ ↦
        stronglyMeasurable_condExp.mono (ℱ.le i)).aemeasurable
    have hdist :=
      tendsto_measureReal_dist_ge_of_tendsto_ae hlind_aem (hLind_ae ε hε) hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ measureReal_mono fun ω hω ↦ ?_) hdist
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
    exact hω.trans (le_abs_self _)

end MultivariateHallHeyde

/-! ### 3. Multivariate Slutsky, Scaling, and Localized-$L^1$ Perturbation Helpers -/

section SlutskyAndLocalization

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Multivariate additive Slutsky perturbation (`appendix.tex:994`)**: if `X t → Z` in
distribution and `Y t → 0` in `P`-probability (`P.real {ω | ε ≤ ‖Y t ω‖} → 0` for all `ε > 0`),
then `X t + Y t → Z` in distribution. -/
theorem tendstoInDistribution_add_of_tendsto_measureReal_norm_ge_zero [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hY : ∀ t, AEMeasurable (Y t) P)
    (hY0 : ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ P.real {ω | ε ≤ ‖Y t ω‖}) atTop (𝓝 0)) :
    TendstoInDistribution (fun t ω ↦ X t ω + Y t ω) atTop Z (fun _ ↦ P) P' :=
  hXZ.add_of_tendstoInMeasure_zero hY hY0

/-- **Deterministic scalar-scaling Slutsky helper (`appendix.tex:994`)**: if `X t → Z` in
distribution and deterministic real scalars satisfy `c t → 1`, then `c t • X t → Z` in
distribution. -/
theorem tendstoInDistribution_smul_of_tendsto_one [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {Z : Ω' → E} {c : ℕ → ℝ}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hc : Tendsto c atTop (𝓝 1)) :
    TendstoInDistribution (fun t ω ↦ c t • X t ω) atTop Z (fun _ ↦ P) P' := by
  have hc_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun t ↦ P.real {ω : Ω | ε ≤ dist (c t) 1}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp hc) ε hε] with t ht
    have hemp : {ω : Ω | ε ≤ dist (c t) 1} = ∅ := by ext ω; simp [not_le.mpr ht]
    simp [hemp]
  have hcomp := hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun t (_ : Ω) ↦ c t) (c := (1 : ℝ)) (g := fun p : E × ℝ ↦ p.2 • p.1)
    (continuous_snd.smul continuous_fst) (fun _ ↦ aemeasurable_const) hc_prob
  simpa only [one_smul] using hcomp

/-- **Almost-sure convergence to `0` implies convergence to `0` in `P.real`-probability**. -/
theorem tendsto_measureReal_norm_ge_zero_of_ae [IsFiniteMeasure P]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℕ → Ω → E} (hY : ∀ t, AEMeasurable (Y t) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Y t ω) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ P.real {ω | ε ≤ ‖Y t ω‖}) atTop (𝓝 0) := fun ε hε ↦ by
  simpa only [dist_zero_right] using
    tendsto_measureReal_dist_ge_of_tendsto_ae hY hae hε

/-- **Localized Markov inequality**: for any `P`-a.e. measurable `Y : Ω → E`, set `E_set : Set Ω` on
which `‖Y ·‖` is integrable, and threshold `δ > 0`,
`P.real {ω | δ ≤ ‖Y ω‖} ≤ (∫ ω in E_set, ‖Y ω‖ ∂P) / δ + P.real E_setᶜ`. -/
theorem measureReal_norm_ge_le_localized_L1 [IsFiniteMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Y : Ω → E} {E_set : Set Ω} {δ : ℝ} (hδ : 0 < δ)
    (hY : AEMeasurable Y P) (hInt : IntegrableOn (fun ω ↦ ‖Y ω‖) E_set P) :
    P.real {ω | δ ≤ ‖Y ω‖} ≤ (∫ ω in E_set, ‖Y ω‖ ∂P) / δ + P.real E_setᶜ := by
  let A : Set Ω := {ω | δ ≤ ‖Y ω‖}
  have hsub : A ⊆ (A ∩ E_set) ∪ E_setᶜ := fun ω hω ↦ by
    by_cases hE : ω ∈ E_set
    · exact Or.inl ⟨hω, hE⟩
    · exact Or.inr hE
  have hA_nm : NullMeasurableSet A P :=
    nullMeasurableSet_le aemeasurable_const (continuous_norm.measurable.comp_aemeasurable hY)
  have hsplit : P.real A ≤ P.real (A ∩ E_set) + P.real E_setᶜ :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  let μ : Measure Ω := P.restrict E_set
  have hA_nm_μ : NullMeasurableSet A μ :=
    hA_nm.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hμA_eq : μ.real A = P.real (A ∩ E_set) := by
    obtain ⟨B, hB_meas, hAB⟩ := hA_nm
    have hAB_μ : A =ᵐ[μ] B :=
      hAB.filter_mono (ae_mono (Measure.restrict_le_self (μ := P) (s := E_set)))
    have hinter_ae : (A ∩ E_set : Set Ω) =ᵐ[P] (B ∩ E_set : Set Ω) := by
      filter_upwards [hAB] with ω hω
      exact and_congr_left' hω
    rw [measureReal_congr hAB_μ, measureReal_congr hinter_ae]
    simp [μ, Measure.real, Measure.restrict_apply hB_meas]
  have hmarkov : P.real (A ∩ E_set) ≤ (∫ ω in E_set, ‖Y ω‖ ∂P) / δ := by
    rw [← hμA_eq, le_div_iff₀ hδ, mul_comm]
    calc δ * μ.real A
        = ∫ _ in A, δ ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A, ‖Y ω‖ ∂μ :=
          setIntegral_mono_on₀ (integrable_const δ) hInt.integrableOn hA_nm_μ fun _ hω ↦ hω
      _ ≤ ∫ ω, ‖Y ω‖ ∂μ := setIntegral_le_integral hInt (.of_forall fun _ ↦ norm_nonneg _)
  linarith

/-- **Localized-$L^1$ convergence in probability (`appendix.tex:1178–1182`)**: if `Y t` are `P`-a.e.
measurable and for every tolerance `η > 0` there exists an event sequence `E_seq : ℕ → Set Ω` with
`P.real (E_seq t)ᶜ ≤ η` eventually, `IntegrableOn (fun ω ↦ ‖Y t ω‖) (E_seq t) P` eventually, and
`∫ ω in E_seq t, ‖Y t ω‖ ∂P → 0`, then `Y t → 0` in `P.real`-probability. -/
theorem tendsto_measureReal_norm_ge_zero_of_localized_L1 [IsFiniteMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℕ → Ω → E} (hY : ∀ t, AEMeasurable (Y t) P)
    (hloc : ∀ η : ℝ, 0 < η →
      ∃ E_seq : ℕ → Set Ω,
        (∀ᶠ t in atTop, IntegrableOn (fun ω ↦ ‖Y t ω‖) (E_seq t) P) ∧
        (∀ᶠ t in atTop, P.real (E_seq t)ᶜ ≤ η) ∧
        Tendsto (fun t ↦ ∫ ω in E_seq t, ‖Y t ω‖ ∂P) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun t ↦ P.real {ω | δ ≤ ‖Y t ω‖}) atTop (𝓝 0) := by
  intro δ hδ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨E_seq, hInt, hComp, hLim⟩ := hloc (ε / 2) (half_pos hε)
  have hLim_div : Tendsto (fun t ↦ (∫ ω in E_seq t, ‖Y t ω‖ ∂P) / δ) atTop (𝓝 0) := by
    simpa only [zero_div] using hLim.div_const δ
  filter_upwards [hInt, hComp, hLim_div.eventually (gt_mem_nhds (half_pos hε))]
    with t htInt htComp htLim
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [measureReal_norm_ge_le_localized_L1 hδ (hY t) htInt]

end SlutskyAndLocalization

/-! ### 4. Matrix Transition Product $\Pi_{n,m}$ and Damping Exponent $d_t \to -\infty$ -/

section MatrixTransitionProduct

variable {d : ℕ}

/-- **Ordered matrix transition product $\Pi_{n, m} = \prod_{i=m}^{n-1} (I - \varphi_i R)$**
(`appendix.tex:986`), equal to `1` whenever `n ≤ m`. Defined by recursion on `n` so that
`stepTransProd φ_seq R (n + 1) m = (1 - φ_seq n • R) * stepTransProd φ_seq R n m` for `m ≤ n`. -/
def stepTransProd (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | n + 1, m => if m ≤ n then (1 - φ_seq n • R) * stepTransProd φ_seq R n m else 1

/-- Base case `stepTransProd φ_seq R 0 m = 1`. -/
@[simp, grind =]
theorem stepTransProd_zero (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    stepTransProd φ_seq R 0 m = 1 := rfl

/-- Successor expansion of `stepTransProd`. -/
theorem stepTransProd_succ (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (n m : ℕ) :
    stepTransProd φ_seq R (n + 1) m =
      if m ≤ n then (1 - φ_seq n • R) * stepTransProd φ_seq R n m else 1 := rfl

/-- Whenever `n ≤ m`, the transition product is empty and equals `1`. -/
theorem stepTransProd_of_le (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) {n m : ℕ}
    (hnm : n ≤ m) :
    stepTransProd φ_seq R n m = 1 := by
  cases n with
  | zero => rfl
  | succ k => rw [stepTransProd_succ, ite_eq_right (by omega)]

/-- Diagonal identity `stepTransProd φ_seq R n n = 1`. -/
@[simp, grind =]
theorem stepTransProd_self (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    stepTransProd φ_seq R n n = 1 :=
  stepTransProd_of_le φ_seq R le_rfl

/-- One-step left multiplication recurrence when `m ≤ n`. -/
theorem stepTransProd_succ_of_le (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) {n m : ℕ}
    (hmn : m ≤ n) :
    stepTransProd φ_seq R (n + 1) m = (1 - φ_seq n • R) * stepTransProd φ_seq R n m := by
  rw [stepTransProd_succ, ite_eq_left hmn]

/-- Multiplicative splitting of `stepTransProd` at an intermediate index `m ≤ k ≤ n`. -/
theorem stepTransProd_mul_split (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) {n k m : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) :
    stepTransProd φ_seq R n k * stepTransProd φ_seq R k m = stepTransProd φ_seq R n m := by
  induction n, hkn using Nat.le_induction with
  | base => rw [stepTransProd_self, Matrix.one_mul]
  | succ r hkr ih =>
    rw [stepTransProd_succ_of_le φ_seq R hkr, stepTransProd_succ_of_le φ_seq R (hmk.trans hkr),
      Matrix.mul_assoc, ih]

/-- Single-factor identity `stepTransProd φ_seq R (m + 1) m = 1 - φ_seq m • R`. -/
@[simp, grind =]
theorem stepTransProd_succ_self (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    stepTransProd φ_seq R (m + 1) m = 1 - φ_seq m • R := by
  rw [stepTransProd_succ_of_le φ_seq R le_rfl, stepTransProd_self, Matrix.mul_one]

/-- Right-endpoint peeling identity for `m < n`:
`stepTransProd φ_seq R n m = stepTransProd φ_seq R n (m + 1) * (1 - φ_seq m • R)`. -/
theorem stepTransProd_succ_left (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) {n m : ℕ}
    (hmn : m < n) :
    stepTransProd φ_seq R n m = stepTransProd φ_seq R n (m + 1) * (1 - φ_seq m • R) := by
  rw [← stepTransProd_succ_self φ_seq R m,
    stepTransProd_mul_split φ_seq R (Nat.le_succ m) (Nat.succ_le_of_lt hmn)]

/-- Linear factors `1 - a • R` and `1 - b • R` commute for all `a, b : ℝ`. -/
theorem commute_one_sub_smul (R : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) :
    Commute (1 - a • R) (1 - b • R) := by
  change (1 - a • R) * (1 - b • R) = (1 - b • R) * (1 - a • R)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  rw [mul_comm b a]
  abel

/-- `stepTransProd φ_seq R n m` commutes with any linear factor `1 - a • R`. -/
theorem commute_stepTransProd_one_sub_smul (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (n m : ℕ) (a : ℝ) :
    Commute (stepTransProd φ_seq R n m) (1 - a • R) := by
  induction n with
  | zero => simp [Commute, SemiconjBy]
  | succ k ih =>
    rw [stepTransProd_succ]
    split_ifs
    · exact (commute_one_sub_smul R (φ_seq k) a).mul_left ih
    · simp [Commute, SemiconjBy]

/-- Any two transition products associated with the same matrix `R` commute. -/
theorem commute_stepTransProd (φ_seq : ℕ → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (n₁ m₁ n₂ m₂ : ℕ) :
    Commute (stepTransProd φ_seq R n₁ m₁) (stepTransProd φ_seq R n₂ m₂) := by
  induction n₁ with
  | zero => simp [Commute, SemiconjBy]
  | succ k ih =>
    rw [stepTransProd_succ]
    split_ifs
    · exact (commute_stepTransProd_one_sub_smul φ_seq R n₂ m₂ (φ_seq k)).symm.mul_left ih
    · simp [Commute, SemiconjBy]

/-- Symmetry preservation: if `R` is symmetric, then `stepTransProd φ_seq R n m` is symmetric. -/
theorem isSymm_stepTransProd (φ_seq : ℕ → ℝ) {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (n m : ℕ) :
    (stepTransProd φ_seq R n m).IsSymm := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [stepTransProd_succ]
    split_ifs
    · have hfac : (1 - φ_seq k • R)ᵀ = 1 - φ_seq k • R := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hR.eq]
      rw [Matrix.IsSymm, Matrix.transpose_mul, ih.eq, hfac]
      exact commute_stepTransProd_one_sub_smul φ_seq R k m (φ_seq k)
    · simp

/-- **Spectral diagonalization of `stepTransProd`**: if `U` is orthogonal (`U * Uᵀ = 1`,
`Uᵀ * U = 1`) and `Uᵀ * R * U = Matrix.diagonal eig`, then
`Uᵀ * stepTransProd φ_seq R n m * U = Matrix.diagonal (fun i ↦ scalarStepProd φ_seq (eig i) m n)`.
-/
theorem conj_stepTransProd_eq_diagonal (φ_seq : ℕ → ℝ) {R U : Matrix (Fin d) (Fin d) ℝ}
    {eig : Fin d → ℝ} (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hdiag : Uᵀ * R * U = Matrix.diagonal eig) (n m : ℕ) :
    Uᵀ * stepTransProd φ_seq R n m * U =
      Matrix.diagonal (fun i ↦ scalarStepProd φ_seq (eig i) m n) := by
  induction n with
  | zero =>
    rw [stepTransProd_zero, Matrix.mul_one, hU2]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [scalarStepProd_of_ge _ _ (Nat.zero_le m)]
    · simp [hij]
  | succ k ih =>
    rw [stepTransProd_succ]
    split_ifs with hmk
    · have hfac : Uᵀ * (1 - φ_seq k • R) * U =
          Matrix.diagonal (fun i ↦ 1 - φ_seq k * eig i) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2, Matrix.mul_smul, Matrix.smul_mul,
          hdiag]
        ext i j; by_cases hij : i = j <;> simp [hij]
      calc Uᵀ * ((1 - φ_seq k • R) * stepTransProd φ_seq R k m) * U
          = (Uᵀ * (1 - φ_seq k • R) * U) * (Uᵀ * stepTransProd φ_seq R k m * U) := by
            calc Uᵀ * ((1 - φ_seq k • R) * stepTransProd φ_seq R k m) * U
                = Uᵀ * (1 - φ_seq k • R) * (U * Uᵀ) * stepTransProd φ_seq R k m * U := by
                  rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (1 - φ_seq k * eig i) * scalarStepProd φ_seq (eig i) m k) :=
            by rw [hfac, ih, Matrix.diagonal_mul_diagonal]
        _ = Matrix.diagonal (fun i ↦ scalarStepProd φ_seq (eig i) m (k + 1)) := by
            congr 1; ext i; rw [scalarStepProd_succ_right _ _ hmk, mul_comm]
    · rw [Matrix.mul_one, hU2]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [scalarStepProd_of_ge _ _ (by omega : k + 1 ≤ m)]
      · simp [hij]

/-- **One-step contraction operator norm bound (`appendix.tex:999, 1189`)**: if `R` is symmetric
with `lam_m • 1 ≤ R ≤ lam_M • 1` (`lam_m ≤ lam_M`), `0 ≤ a`, and `a * lam_M ≤ 1`, then
`‖1 - a • R‖ ≤ 1 - a * lam_m`. -/
theorem norm_one_sub_smul_le {R : Matrix (Fin d) (Fin d) ℝ} {lam_m lam_M a : ℝ}
    (hR : R.IsSymm) (hlo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hhi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) (hlam : lam_m ≤ lam_M)
    (ha0 : 0 ≤ a) (ha1 : a * lam_M ≤ 1) :
    ‖1 - a • R‖ ≤ 1 - a * lam_m := by
  have hM_herm : (1 - a • R).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_smul, hR.eq]
  rw [hM_herm.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (by nlinarith)).mpr fun i ↦ ?_
  set v : EuclideanSpace ℝ (Fin d) := hM_herm.eigenvectorBasis i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h1 : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    rw [← h1, hM_herm.eigenvectorBasis.norm_eq_one i, one_pow]
  have heig_eq : hM_herm.eigenvalues i = 1 - a * (v.ofLp ⬝ᵥ R *ᵥ v.ofLp) := by
    have hmul : (1 - a • R) *ᵥ v.ofLp = hM_herm.eigenvalues i • v.ofLp :=
      hM_herm.mulVec_eigenvectorBasis i
    have hdot := congrArg (fun w ↦ v.ofLp ⬝ᵥ w) hmul
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hv_dot, mul_one] at hdot
    exact hdot.symm
  have hR_lo : lam_m ≤ v.ofLp ⬝ᵥ R *ᵥ v.ofLp := by
    simpa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, hv_dot, sub_nonneg] using
      (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v.ofLp
  have hR_hi : v.ofLp ⬝ᵥ R *ᵥ v.ofLp ≤ lam_M := by
    simpa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, hv_dot, sub_nonneg] using
      (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg v.ofLp
  rw [Real.norm_eq_abs, heig_eq, abs_of_nonneg (by nlinarith)]
  nlinarith

/-- **Operator norm bound for `stepTransProd` (`appendix.tex:1000`)**: if `R` is symmetric with
`lam_m • 1 ≤ R ≤ lam_M • 1` (`lam_m ≤ lam_M`) and `0 ≤ φ_seq i`, `φ_seq i * lam_M ≤ 1` for all
`i ∈ Finset.Ico m n`, then `‖stepTransProd φ_seq R n m‖ ≤ scalarStepProd φ_seq lam_m m n`. -/
theorem norm_stepTransProd_le_scalarStepProd {φ_seq : ℕ → ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    {lam_m lam_M : ℝ} (hR : R.IsSymm) (hlo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hhi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) (hlam : lam_m ≤ lam_M) {m n : ℕ}
    (hφ : ∀ i ∈ Finset.Ico m n, 0 ≤ φ_seq i ∧ φ_seq i * lam_M ≤ 1) :
    ‖stepTransProd φ_seq R n m‖ ≤ scalarStepProd φ_seq lam_m m n := by
  induction n with
  | zero =>
    rw [stepTransProd_zero, scalarStepProd_of_ge _ _ (Nat.zero_le m)]
    exact Matrix.l2_opNorm_one_le
  | succ k ih =>
    by_cases hmk : m ≤ k
    · have hφ_k := hφ k (Finset.mem_Ico.mpr ⟨hmk, Nat.lt_succ_self k⟩)
      have hstep := norm_one_sub_smul_le hR hlo hhi hlam hφ_k.1 hφ_k.2
      rw [stepTransProd_succ_of_le φ_seq R hmk, scalarStepProd_succ_right φ_seq lam_m hmk, mul_comm]
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hstep (ih fun i hi ↦ hφ i (Finset.Ico_subset_Ico_right (Nat.le_succ k) hi))
          (norm_nonneg _) (by nlinarith [hφ_k.1, hφ_k.2]))
    · have hge : k + 1 ≤ m := by omega
      rw [stepTransProd_of_le φ_seq R hge, scalarStepProd_of_ge φ_seq lam_m hge]
      exact Matrix.l2_opNorm_one_le

/-- **Exponential operator norm bound for `stepTransProd` (`appendix.tex:1001`)**: under the
hypotheses of `norm_stepTransProd_le_scalarStepProd` with `m ≤ n`,
`‖stepTransProd φ_seq R n m‖ ≤ Real.exp (-lam_m * ∑ i ∈ Finset.Ico m n, φ_seq i)`. -/
theorem norm_stepTransProd_le_exp {φ_seq : ℕ → ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    {lam_m lam_M : ℝ} (hR : R.IsSymm) (hlo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hhi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) (hlam : lam_m ≤ lam_M) {m n : ℕ}
    (hmn : m ≤ n) (hφ : ∀ i ∈ Finset.Ico m n, 0 ≤ φ_seq i ∧ φ_seq i * lam_M ≤ 1) :
    ‖stepTransProd φ_seq R n m‖ ≤ Real.exp (-lam_m * ∑ i ∈ Finset.Ico m n, φ_seq i) := by
  have h1 := norm_stepTransProd_le_scalarStepProd hR hlo hhi hlam hφ
  have h2 := scalarStepProd_le_exp (φ_seq := φ_seq) (lam := lam_m) hmn fun i hi ↦ by
    have hφi := hφ i hi; nlinarith
  rw [ProbabilityTheory.stepClock_sub_of_le hmn] at h2
  exact h1.trans h2

/-- **Unconditional split operator norm bound for `stepTransProd` (`appendix.tex:1000, 1056`)**:
for `stepSize C_φ φ` (`C_φ > 0`, `φ > 0`) and symmetric `R` with `lam_m • 1 ≤ R ≤ lam_M • 1`
(`lam_m ≤ lam_M`), there exist `j₀ : ℕ` and `C_P > 0` such that `stepSize C_φ φ i * lam_M ≤ 1`
for all `i ≥ j₀`, and for all `m ≤ n`,
`‖stepTransProd (stepSize C_φ φ) R n m‖ ≤
  C_P * ∏ i ∈ Finset.Ico (max m j₀) n, (1 - stepSize C_φ φ i * lam_m)`. -/
theorem exists_stepTransProd_split_bound {C_φ φ lam_m lam_M : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (hlo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hhi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) (hlam : lam_m ≤ lam_M) :
    ∃ (j₀ : ℕ) (C_P : ℝ), 0 < C_P ∧
      (∀ i ≥ j₀, stepSize C_φ φ i * lam_M ≤ 1) ∧
      ∀ m n, m ≤ n →
        ‖stepTransProd (stepSize C_φ φ) R n m‖ ≤
          C_P * ∏ i ∈ Finset.Ico (max m j₀) n, (1 - stepSize C_φ φ i * lam_m) := by
  have hlim : Tendsto (fun i : ℕ ↦ stepSize C_φ φ i * lam_M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (stepSize_tendsto_zero (C_φ := C_φ) hφ0).mul_const lam_M
  obtain ⟨j₀, hj₀⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  have hj₀_le : ∀ i ≥ j₀, stepSize C_φ φ i * lam_M ≤ 1 := fun i hi ↦ (hj₀ i hi).le
  let C_P : ℝ := 1 + ∑ p ∈ Finset.range (j₀ + 1), ∑ q ∈ Finset.range (j₀ + 1),
    ‖stepTransProd (stepSize C_φ φ) R q p‖
  have hC_ge1 : 1 ≤ C_P := by
    have hnn : 0 ≤ ∑ p ∈ Finset.range (j₀ + 1), ∑ q ∈ Finset.range (j₀ + 1),
        ‖stepTransProd (stepSize C_φ φ) R q p‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [C_P]; linarith
  have hC_bound : ∀ p ≤ j₀, ∀ q ≤ j₀, ‖stepTransProd (stepSize C_φ φ) R q p‖ ≤ C_P := by
    intro p hp q hq
    have h1 := Finset.single_le_sum (f := fun q' ↦ ‖stepTransProd (stepSize C_φ φ) R q' p‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
    have h2 := Finset.single_le_sum
      (f := fun p' ↦ ∑ q' ∈ Finset.range (j₀ + 1), ‖stepTransProd (stepSize C_φ φ) R q' p'‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
    dsimp [C_P]; linarith
  refine ⟨j₀, C_P, by linarith, hj₀_le, fun m n hmn ↦ ?_⟩
  have hprod_nn : ∀ {k}, j₀ ≤ k →
      0 ≤ ∏ i ∈ Finset.Ico k n, (1 - stepSize C_φ φ i * lam_m) := fun {k} hk ↦
    Finset.prod_nonneg fun i hi ↦ by
      have h1 := hj₀_le i (hk.trans (Finset.mem_Ico.mp hi).1)
      have h2 := stepSize_nonneg (φ := φ) hC.le i; nlinarith
  by_cases hmj : j₀ ≤ m
  · rw [max_eq_left hmj]
    have hnorm := norm_stepTransProd_le_scalarStepProd hR hlo hhi hlam (m := m) (n := n)
      fun i hi ↦ ⟨stepSize_nonneg hC.le i, hj₀_le i (hmj.trans (Finset.mem_Ico.mp hi).1)⟩
    rw [scalarStepProd_def] at hnorm
    exact hnorm.trans (le_mul_of_one_le_left (hprod_nn hmj) hC_ge1)
  · have hm_lt : m < j₀ := Nat.lt_of_not_le hmj
    rw [max_eq_right hm_lt.le]
    by_cases hnj : n ≤ j₀
    · rw [Finset.Ico_eq_empty_of_le hnj, Finset.prod_empty, mul_one]
      exact hC_bound m hm_lt.le n hnj
    · have hj_le_n : j₀ ≤ n := Nat.le_of_not_le hnj
      rw [← stepTransProd_mul_split (stepSize C_φ φ) R hm_lt.le hj_le_n]
      have htail := norm_stepTransProd_le_scalarStepProd hR hlo hhi hlam (m := j₀) (n := n)
        fun i hi ↦ ⟨stepSize_nonneg hC.le i, hj₀_le i (Finset.mem_Ico.mp hi).1⟩
      rw [scalarStepProd_def] at htail
      exact ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul htail (hC_bound m hm_lt.le j₀ le_rfl)
          (norm_nonneg _) (hprod_nn le_rfl))).trans_eq (mul_comm _ _)

private lemma tendsto_neg_mul_sub_const_atBot {f : ℕ → ℝ} {c b : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop atTop) :
    Tendsto (fun t ↦ -c * f t - b) atTop atBot := by
  have h1 : Tendsto (fun t ↦ -(c * f t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hc hf)
  simpa only [neg_mul, sub_eq_add_neg] using tendsto_atBot_add_const_right atTop (-b) h1

/-- **Damping exponent divergence (`\eqref{def:d_t}`, `appendix.tex:1005–1017`)**:
for `C_φ > 0`, `φ ∈ (1/2, 1]`, `lam_m > 0`, and `C_φ > 1 / (2 * lam_m)` when `φ = 1`,
`d_t = -lam_m * Φ_t - (1 / 2) * log(φ_{t-1}) → -∞` as `t → ∞`. -/
theorem tendsto_dampingExponent_atBot {C_φ φ lam_m : ℝ} (hC : 0 < C_φ)
    (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1) (hlam : 0 < lam_m)
    (hC_harm : φ = 1 → 1 / (2 * lam_m) < C_φ) :
    Tendsto (fun t : ℕ ↦
      -lam_m * ProbabilityTheory.stepClock (stepSize C_φ φ) t -
        (1 / 2) * Real.log (stepSize C_φ φ (t - 1))) atTop atBot := by
  have hlog_pred : ∀ t : ℕ, 1 ≤ t →
      Real.log (stepSize C_φ φ (t - 1)) = Real.log C_φ - φ * Real.log (t : ℝ) := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hpred : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by simpa using Nat.cast_sub ht
      linarith
    rw [stepSize_def, hpred, Real.log_div hC.ne' (Real.rpow_pos_of_pos ht_pos φ).ne',
      Real.log_rpow ht_pos]
  rcases eq_or_lt_of_le hφ2 with rfl | hφ_lt
  · have hcoeff : 0 < lam_m * C_φ - 1 / 2 := by
      have h1 := hC_harm rfl
      rw [div_lt_iff₀ (by positivity : 0 < 2 * lam_m)] at h1; linarith
    have hPhi_ge : ∀ t : ℕ, 1 ≤ t →
        C_φ * Real.log (t : ℝ) ≤ ProbabilityTheory.stepClock (stepSize C_φ 1) t := fun t ht ↦ by
      have htel : Real.log ((t : ℝ) + 1) ≤ ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) := by
        calc Real.log ((t : ℝ) + 1)
            = Real.log ((t : ℝ) + 1) - Real.log (((0 : ℕ) : ℝ) + 1) := by simp
          _ = ∑ i ∈ Finset.range t, (Real.log (((i + 1 : ℕ) : ℝ) + 1) - Real.log ((i : ℝ) + 1)) :=
              (Finset.sum_range_sub (fun i : ℕ ↦ Real.log ((i : ℝ) + 1)) t).symm
          _ ≤ ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) := Finset.sum_le_sum fun i _ ↦ by
              have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
              have hdiv : (((i + 1 : ℕ) : ℝ) + 1) / ((i : ℝ) + 1) = 1 + 1 / ((i : ℝ) + 1) := by
                push_cast; field_simp [hi.ne']
              rw [← Real.log_div (by positivity) hi.ne', hdiv]
              linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((i : ℝ) + 1))]
      rw [ProbabilityTheory.stepClock_def]
      calc C_φ * Real.log (t : ℝ)
          ≤ C_φ * ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left
              ((Real.log_le_log (by exact_mod_cast ht) (by linarith)).trans htel) hC.le
        _ = ∑ i ∈ Finset.range t, stepSize C_φ 1 i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [stepSize_def, Real.rpow_one, mul_one_div]
    refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_mul_sub_const_atBot hcoeff
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (b := (1 / 2) * Real.log C_φ))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    dsimp only [Function.comp_def]
    rw [hlog_pred t ht, one_mul]; nlinarith [hPhi_ge t ht]
  · have h1φ : 0 < 1 - φ := sub_pos.mpr hφ_lt
    have hPhi_ge : ∀ t : ℕ, 1 ≤ t →
        C_φ * (t : ℝ) ^ (1 - φ) ≤ ProbabilityTheory.stepClock (stepSize C_φ φ) t := fun t ht ↦ by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      rw [ProbabilityTheory.stepClock_def]
      calc C_φ * (t : ℝ) ^ (1 - φ)
          = ∑ _i ∈ Finset.range t, C_φ / (t : ℝ) ^ φ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_sub ht_pos,
              Real.rpow_one]; ring
        _ ≤ ∑ i ∈ Finset.range t, stepSize C_φ φ i := Finset.sum_le_sum fun i hi ↦ by
            rw [stepSize_def]
            exact div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos (by positivity) φ)
              (Real.rpow_le_rpow (by positivity)
                (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)) (by linarith))
    have hratio : Tendsto (fun t : ℕ ↦ (φ / 2) * (Real.log (t : ℝ) / (t : ℝ) ^ (1 - φ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((isLittleO_log_rpow_atTop h1φ).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).const_mul (φ / 2)
    refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_mul_sub_const_atBot
      (by positivity : 0 < lam_m * C_φ / 2)
      ((tendsto_rpow_atTop h1φ).comp tendsto_natCast_atTop_atTop) (b := (1 / 2) * Real.log C_φ))
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hratio.eventually (gt_mem_nhds (by positivity : 0 < lam_m * C_φ / 2))] with t ht hlt
    have hpow_pos : 0 < (t : ℝ) ^ (1 - φ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast ht) (1 - φ)
    have hsm : (φ / 2) * Real.log (t : ℝ) ≤ (lam_m * C_φ / 2) * (t : ℝ) ^ (1 - φ) := by
      have hm := mul_le_mul_of_nonneg_right hlt.le hpow_pos.le
      have hl : (φ / 2) * (Real.log (t : ℝ) / (t : ℝ) ^ (1 - φ)) * (t : ℝ) ^ (1 - φ) =
          (φ / 2) * Real.log (t : ℝ) := by field_simp [hpow_pos.ne']
      linarith
    dsimp only [Function.comp_def]
    rw [hlog_pred t ht]; nlinarith [hPhi_ge t ht]

private lemma exp_neg_half_log_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    Real.exp (-(1 / 2) * Real.log x) = (Real.sqrt x)⁻¹ := by
  have hsqrt_eq : Real.sqrt x = Real.exp ((1 / 2) * Real.log x) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm]
  rw [hsqrt_eq, neg_mul, Real.exp_neg]

/-- **Appendix B.6 Corollary 1 (`appendix.tex:1016, 1245`)**: for any fixed initial index `m : ℕ`,
`‖stepTransProd (stepSize C_φ φ) R t m‖ / √(stepSize C_φ φ (t - 1)) → 0` as `t → ∞`. -/
theorem tendsto_norm_stepTransProd_div_sqrt_stepSize_zero {C_φ φ lam_m lam_M : ℝ} (hC : 0 < C_φ)
    (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1) (hlam_pos : 0 < lam_m) (hlam : lam_m ≤ lam_M)
    (hC_harm : φ = 1 → 1 / (2 * lam_m) < C_φ) {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (hlo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hhi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) (m : ℕ) :
    Tendsto (fun t : ℕ ↦
      ‖stepTransProd (stepSize C_φ φ) R t m‖ / Real.sqrt (stepSize C_φ φ (t - 1)))
      atTop (𝓝 0) := by
  obtain ⟨j₀, C_P, hCP, hj₀, hsplit⟩ :=
    exists_stepTransProd_split_bound (φ := φ) hC (by linarith) hR hlo hhi hlam
  let k₀ : ℕ := max m j₀
  let K : ℝ := C_P * Real.exp (lam_m * ProbabilityTheory.stepClock (stepSize C_φ φ) k₀)
  have hexp_lim : Tendsto (fun t : ℕ ↦ K * Real.exp
      (-lam_m * ProbabilityTheory.stepClock (stepSize C_φ φ) t -
        (1 / 2) * Real.log (stepSize C_φ φ (t - 1)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_dampingExponent_atBot hC hφ1 hφ2 hlam_pos hC_harm)).const_mul K
  refine squeeze_zero'
    (Eventually.of_forall fun t ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ hexp_lim
  filter_upwards [eventually_ge_atTop k₀] with t ht
  have hexp_prod : ∏ i ∈ Finset.Ico k₀ t, (1 - stepSize C_φ φ i * lam_m) ≤
      Real.exp (-lam_m * (ProbabilityTheory.stepClock (stepSize C_φ φ) t -
        ProbabilityTheory.stepClock (stepSize C_φ φ) k₀)) := by
    simpa only [scalarStepProd_def] using
      scalarStepProd_le_exp (φ_seq := stepSize C_φ φ) (lam := lam_m) ht fun i hi ↦ by
        have h1 := hj₀ i ((le_max_right m j₀).trans (Finset.mem_Ico.mp hi).1)
        have h2 := stepSize_nonneg (φ := φ) hC.le i; nlinarith
  have hsqrt_pos : 0 < Real.sqrt (stepSize C_φ φ (t - 1)) :=
    Real.sqrt_pos.mpr (stepSize_pos hC (t - 1))
  calc ‖stepTransProd (stepSize C_φ φ) R t m‖ / Real.sqrt (stepSize C_φ φ (t - 1))
      ≤ (C_P * ∏ i ∈ Finset.Ico k₀ t, (1 - stepSize C_φ φ i * lam_m)) /
          Real.sqrt (stepSize C_φ φ (t - 1)) :=
        div_le_div_of_nonneg_right (hsplit m t ((le_max_left m j₀).trans ht)) hsqrt_pos.le
    _ ≤ (C_P * Real.exp (-lam_m * (ProbabilityTheory.stepClock (stepSize C_φ φ) t -
            ProbabilityTheory.stepClock (stepSize C_φ φ) k₀))) /
          Real.sqrt (stepSize C_φ φ (t - 1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_prod hCP.le) hsqrt_pos.le
    _ = K * Real.exp (-lam_m * ProbabilityTheory.stepClock (stepSize C_φ φ) t -
          (1 / 2) * Real.log (stepSize C_φ φ (t - 1))) := by
        rw [div_eq_mul_inv, ← exp_neg_half_log_eq_inv_sqrt (stepSize_pos hC (t - 1)), mul_assoc,
          ← Real.exp_add]
        dsimp [K]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma range_eq_union_Ico {j₀ t : ℕ} (hj : j₀ ≤ t) :
    Finset.range t = Finset.range j₀ ∪ Finset.Ico j₀ t := by
  ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega

private lemma disjoint_range_Ico (j₀ t : ℕ) :
    Disjoint (Finset.range j₀) (Finset.Ico j₀ t) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega

private lemma tail_rpow_sum_rec {a : ℕ → ℝ} {lam_m r : ℝ} {j₀ : ℕ}
    (hfac : ∀ k ≥ j₀, a k * lam_m ≤ 1) {t : ℕ} (ht : j₀ ≤ t) :
    (∑ i ∈ Finset.Ico j₀ (t + 1), (a i) ^ r * (scalarStepProd a lam_m (i + 1) (t + 1)) ^ r) =
      (1 - a t * lam_m) ^ r *
        (∑ i ∈ Finset.Ico j₀ t, (a i) ^ r * (scalarStepProd a lam_m (i + 1) t) ^ r) +
      (a t) ^ r := by
  rw [Finset.sum_Ico_succ_top ht
      (fun i ↦ (a i) ^ r * (scalarStepProd a lam_m (i + 1) (t + 1)) ^ r),
    scalarStepProd_self, Real.one_rpow, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hprod_nn : 0 ≤ scalarStepProd a lam_m (i + 1) t := scalarStepProd_nonneg fun k hk ↦
    hfac k ((Finset.mem_Ico.mp hi).1.trans ((Nat.le_succ i).trans (Finset.mem_Ico.mp hk).1))
  rw [scalarStepProd_succ_right a lam_m (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2),
    Real.mul_rpow hprod_nn (sub_nonneg.mpr (hfac t ht))]
  ring

private lemma eventually_exp_neg_mul_le_one_sub {a : ℕ → ℝ} {α c : ℝ}
    (ha_pos : ∀ t, 0 < a t) (ha_zero : Tendsto a atTop (𝓝 0)) (hc_lt : c < α) :
    ∀ᶠ t in atTop, Real.exp (-α * a t) ≤ 1 - c * a t := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (-α) 0 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-α)
    simpa [mul_zero, Real.exp_zero] using hlin.exp
  have ha_nhds : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_zero, Eventually.of_forall ha_pos⟩
  have hslope : Tendsto (fun t ↦ (Real.exp (-α * a t) - 1) / a t) atTop (𝓝 (-α)) :=
    (hderiv.tendsto_slope_zero_right.comp ha_nhds).congr fun t ↦ by
      simp [smul_eq_mul, div_eq_inv_mul]
  filter_upwards [hslope.eventually (gt_mem_nhds (by linarith : -α < -c))] with t ht
  linarith [(div_lt_iff₀ (ha_pos t)).mp ht]

/-- **Appendix B.6 Corollary 2 (`appendix.tex:1056–1081`)**: there exists `M > 0` such that for all
`t ≥ 1`, `(1 / φ_{t-1}) * ∑_{i < t} φ_i^2 * ‖Π_{t, i+1}‖^2 ≤ M`. -/
theorem exists_bound_inv_stepSize_mul_sum_stepSize_sq_mul_norm_stepTransProd_sq
    {C_φ φ lam_m lam_M : ℝ} (hC : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hlam_pos : 0 < lam_m) (hlam : lam_m ≤ lam_M) (hC_harm : φ = 1 → 1 / (2 * lam_m) < C_φ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (hlo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hhi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ∃ M > 0, ∀ t : ℕ, 1 ≤ t →
      (1 / stepSize C_φ φ (t - 1)) *
        ∑ i ∈ Finset.range t,
          (stepSize C_φ φ i) ^ 2 * ‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖ ^ 2 ≤ M := by
  let a : ℕ → ℝ := stepSize C_φ φ
  obtain ⟨j₀, C_P, hCP, hj₀, hsplit⟩ :=
    exists_stepTransProd_split_bound (φ := φ) hC (by linarith) hR hlo hhi hlam
  have hfac_m : ∀ k ≥ j₀, a k * lam_m ≤ 1 := fun k hk ↦ by
    have h1 := hj₀ k hk; have h2 := stepSize_nonneg (φ := φ) hC.le k; nlinarith
  let v : ℕ → ℝ := fun t ↦ ∑ i ∈ Finset.Ico j₀ t, (a i) ^ 2 * (scalarStepProd a lam_m (i + 1) t) ^ 2
  have hv_nn : ∀ t, 0 ≤ v t := fun t ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv_rec : ∀ t ≥ j₀, v (t + 1) = (1 - a t * lam_m) ^ 2 * v t + (a t) ^ 2 := fun t ht ↦ by
    simpa only [v, Real.rpow_two] using tail_rpow_sum_rec (r := 2) hfac_m ht
  have hv_bound : ∃ M_v ≥ 0, ∀ t, v t ≤ M_v * a t := by
    rcases eq_or_lt_of_le hφ2 with rfl | hφ_lt
    · have h1 := hC_harm rfl
      rw [div_lt_iff₀ (by positivity : 0 < 2 * lam_m)] at h1
      let c : ℝ := (2 * lam_m + 1 / C_φ) / 2
      have hc_lt : c < 2 * lam_m := by
        dsimp [c]; linarith [(div_lt_iff₀ hC).mpr (by linarith : 1 < 2 * lam_m * C_φ)]
      have hcC : 1 < c * C_φ := by dsimp [c]; field_simp [hC.ne']; linarith
      have ha_zero : Tendsto (fun t ↦ lam_m ^ 2 * a t) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (stepSize_tendsto_zero (C_φ := C_φ) zero_lt_one).const_mul (lam_m ^ 2)
      obtain ⟨N, hN⟩ :=
        (ha_zero.eventually (gt_mem_nhds (sub_pos.mpr hc_lt))).exists_forall_of_atTop
      refine exists_bound_stepSize_of_rec hv_nn hC zero_le_one (Or.inr ⟨rfl, hcC⟩)
        (t₀ := max j₀ N) fun t ht ↦ ?_
      rw [hv_rec t ((le_max_left j₀ N).trans ht), one_mul]
      have hfac : (1 - a t * lam_m) ^ 2 ≤ 1 - c * a t := by
        have ha_nn : 0 ≤ a t := stepSize_nonneg (φ := 1) hC.le t
        nlinarith [hN t ((le_max_right j₀ N).trans ht), ha_nn]
      linarith [mul_le_mul_of_nonneg_right hfac (hv_nn t)]
    · have hlam_a : Tendsto (fun t ↦ lam_m * a t) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (stepSize_tendsto_zero (C_φ := C_φ) (φ := φ) (by linarith)).const_mul lam_m
      obtain ⟨N, hN⟩ := (hlam_a.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
      refine exists_bound_stepSize_of_rec hv_nn hC zero_le_one (Or.inl ⟨⟨hφ1, hφ_lt⟩, hlam_pos⟩)
        (t₀ := max j₀ N) fun t ht ↦ ?_
      rw [hv_rec t ((le_max_left j₀ N).trans ht), one_mul]
      have hfac : (1 - a t * lam_m) ^ 2 ≤ 1 - lam_m * a t := by
        have hlt : lam_m * a t < 1 := hN t ((le_max_right j₀ N).trans ht)
        have ha_nn : 0 ≤ a t := stepSize_nonneg (φ := φ) hC.le t
        nlinarith [mul_nonneg hlam_pos.le ha_nn]
      linarith [mul_le_mul_of_nonneg_right hfac (hv_nn t)]
  obtain ⟨M_v, hMv0, hMv⟩ := hv_bound
  have hhead_lim : Tendsto (fun t : ℕ ↦
      (1 / a (t - 1)) * ∑ i ∈ Finset.range j₀,
        (a i) ^ 2 * ‖stepTransProd a R t (i + 1)‖ ^ 2) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun t : ℕ ↦ ∑ i ∈ Finset.range j₀,
        (a i) ^ 2 * (‖stepTransProd a R t (i + 1)‖ / Real.sqrt (a (t - 1))) ^ 2) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range j₀)]
      exact tendsto_finsetSum (Finset.range j₀) fun i _ ↦ by
        have h1 := tendsto_norm_stepTransProd_div_sqrt_stepSize_zero hC hφ1 hφ2 hlam_pos hlam
          hC_harm hR hlo hhi (i + 1)
        simpa only [← sq, zero_pow two_ne_zero, mul_zero] using (h1.mul h1).const_mul ((a i) ^ 2)
    refine hsum_lim.congr fun t ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [div_pow, Real.sq_sqrt (stepSize_nonneg hC.le (t - 1))]; ring
  obtain ⟨N₀, hN₀⟩ := (hhead_lim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let S_fn : ℕ → ℝ := fun t ↦ (1 / a (t - 1)) *
    ∑ i ∈ Finset.range t, (a i) ^ 2 * ‖stepTransProd a R t (i + 1)‖ ^ 2
  have hS_nn : ∀ t, 0 ≤ S_fn t := fun t ↦
    mul_nonneg (one_div_nonneg.mpr (stepSize_nonneg hC.le (t - 1)))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let N₁ : ℕ := max j₀ N₀
  let M : ℝ := 1 + C_P ^ 2 * M_v + ∑ k ∈ Finset.range (N₁ + 1), S_fn k
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N₁ + 1), S_fn k := Finset.sum_nonneg fun k _ ↦ hS_nn k
  refine ⟨M, by dsimp [M]; nlinarith [sq_nonneg C_P], fun t _ ↦ ?_⟩
  by_cases htN : t ≤ N₁
  · have hle := Finset.single_le_sum (fun k _ ↦ hS_nn k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le htN))
    change S_fn t ≤ M; dsimp [M]; nlinarith [sq_nonneg C_P]
  · have ht_gt : N₁ < t := Nat.lt_of_not_le htN
    have hhead_le := (hN₀ t ((le_max_right j₀ N₀).trans ht_gt.le)).le
    have hsum_le : ∑ i ∈ Finset.Ico j₀ t, (a i) ^ 2 * ‖stepTransProd a R t (i + 1)‖ ^ 2 ≤
        C_P ^ 2 * v t := by
      dsimp [v]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hnb := hsplit (i + 1) t (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2)
      rw [max_eq_left ((Finset.mem_Ico.mp hi).1.trans (Nat.le_succ i)), ← scalarStepProd_def] at hnb
      have hsq : ‖stepTransProd a R t (i + 1)‖ ^ 2 ≤
          C_P ^ 2 * (scalarStepProd a lam_m (i + 1) t) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnb 2
      nlinarith [sq_nonneg (a i)]
    have hvt : v t ≤ M_v * a (t - 1) :=
      (hMv t).trans (mul_le_mul_of_nonneg_left
        (stepSize_antitone hC.le (by linarith) (Nat.sub_le t 1)) hMv0)
    have ha_pos : 0 < a (t - 1) := stepSize_pos hC (t - 1)
    have htail_le : (1 / a (t - 1)) * ∑ i ∈ Finset.Ico j₀ t,
        (a i) ^ 2 * ‖stepTransProd a R t (i + 1)‖ ^ 2 ≤ C_P ^ 2 * M_v := by
      calc (1 / a (t - 1)) * ∑ i ∈ Finset.Ico j₀ t, (a i) ^ 2 * ‖stepTransProd a R t (i + 1)‖ ^ 2
          ≤ (1 / a (t - 1)) * (C_P ^ 2 * (M_v * a (t - 1))) :=
            mul_le_mul_of_nonneg_left
              (hsum_le.trans (mul_le_mul_of_nonneg_left hvt (sq_nonneg C_P)))
              (one_div_nonneg.mpr ha_pos.le)
        _ = C_P ^ 2 * M_v := by field_simp [ha_pos.ne']
    change S_fn t ≤ M
    dsimp [S_fn, M]
    rw [range_eq_union_Ico ((le_max_left j₀ N₀).trans ht_gt.le),
      Finset.sum_union (disjoint_range_Ico j₀ t), mul_add]
    linarith

/-- **Appendix B.6 Corollary 3 (`appendix.tex:1144–1172`)**: for any `δ > 0`,
`∑_{i < t} ((φ_i / √(φ_{t-1})) * ‖Π_{t, i+1}‖)^(2 + δ) → 0` as `t → ∞`. -/
theorem tendsto_sum_stepSize_div_sqrt_mul_norm_stepTransProd_rpow_zero
    {C_φ φ lam_m lam_M δ : ℝ} (hC : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hlam_pos : 0 < lam_m) (hlam : lam_m ≤ lam_M) (hδ : 0 < δ)
    (hC_harm : φ = 1 → 1 / (2 * lam_m) < C_φ) {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (hlo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hhi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    Tendsto (fun t : ℕ ↦
      ∑ i ∈ Finset.range t,
        (stepSize C_φ φ i / Real.sqrt (stepSize C_φ φ (t - 1)) *
          ‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖) ^ (2 + δ))
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := stepSize C_φ φ
  have h2δ : 0 < 2 + δ := by linarith
  obtain ⟨j₀, C_P, hCP, hj₀, hsplit⟩ :=
    exists_stepTransProd_split_bound (φ := φ) hC (by linarith) hR hlo hhi hlam
  have hfac_m : ∀ k ≥ j₀, a k * lam_m ≤ 1 := fun k hk ↦ by
    have h1 := hj₀ k hk; have h2 := stepSize_nonneg (φ := φ) hC.le k; nlinarith
  have hhead_lim : Tendsto (fun t : ℕ ↦
      ∑ i ∈ Finset.range j₀,
        (a i / Real.sqrt (a (t - 1)) * ‖stepTransProd a R t (i + 1)‖) ^ (2 + δ))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i ∈ Finset.range j₀, (0 : ℝ) from Finset.sum_const_zero.symm]
    exact tendsto_finsetSum (Finset.range j₀) fun i _ ↦ by
      have h1 := tendsto_norm_stepTransProd_div_sqrt_stepSize_zero hC hφ1 hφ2 hlam_pos hlam
        hC_harm hR hlo hhi (i + 1)
      have hmul' : Tendsto (fun t : ℕ ↦
          a i * (‖stepTransProd a R t (i + 1)‖ / Real.sqrt (a (t - 1)))) atTop (𝓝 0) := by
        simpa only [mul_zero] using h1.const_mul (a i)
      have hmul : Tendsto (fun t : ℕ ↦
          a i / Real.sqrt (a (t - 1)) * ‖stepTransProd a R t (i + 1)‖) atTop (𝓝 0) :=
        hmul'.congr fun t ↦ by ring
      have hrpow := (Real.continuous_rpow_const h2δ.le).tendsto 0
      rw [Real.zero_rpow h2δ.ne'] at hrpow
      simpa only [Function.comp_def] using hrpow.comp hmul
  let w : ℕ → ℝ := fun t ↦
    ∑ i ∈ Finset.Ico j₀ t, (a i) ^ (2 + δ) * (scalarStepProd a lam_m (i + 1) t) ^ (2 + δ)
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ Finset.sum_nonneg fun i hi ↦
    mul_nonneg (Real.rpow_nonneg (stepSize_nonneg hC.le i) _)
      (Real.rpow_nonneg (scalarStepProd_nonneg fun k hk ↦
        hfac_m k ((Finset.mem_Ico.mp hi).1.trans ((Nat.le_succ i).trans (Finset.mem_Ico.mp hk).1)))
        _)
  have hw_rate : ∃ η > 0, ∃ M_w ≥ 0, ∀ t, w t ≤ M_w * (a t) ^ (1 + δ / 2 + η) := by
    rcases eq_or_lt_of_le hφ2 with rfl | hφ_lt
    · have h2lamC : 1 < 2 * lam_m * C_φ := by
        have h1 := hC_harm rfl; rw [div_lt_iff₀ (by positivity : 0 < 2 * lam_m)] at h1; linarith
      let gap : ℝ := (2 + δ) * lam_m * C_φ - (1 + δ / 2)
      have hgap : 0 < gap := by dsimp [gap]; nlinarith [show 0 < 1 + δ / 2 by linarith]
      let η : ℝ := min (δ / 2) (gap / 3)
      have hη_pos : 0 < η := lt_min (half_pos hδ) (by positivity)
      let q : ℝ := 1 + δ / 2 + η
      let c : ℝ := (2 + δ) * lam_m - gap / (3 * C_φ)
      have hc_lt : c < (2 + δ) * lam_m := by
        dsimp [c]; linarith [div_pos hgap (by positivity : 0 < 3 * C_φ)]
      have hq_lt : q < c * C_φ := by
        have hcC : c * C_φ = (2 + δ) * lam_m * C_φ - gap / 3 := by dsimp [c]; field_simp [hC.ne']
        have hη_le : η ≤ gap / 3 := min_le_right _ _
        dsimp [q]; rw [hcC]; dsimp [gap] at hgap hη_le ⊢; linarith
      have ha_zero : Tendsto a atTop (𝓝 0) := stepSize_tendsto_zero (C_φ := C_φ) zero_lt_one
      have hev_a1 : ∀ᶠ t in atTop, a t ≤ 1 := by
        filter_upwards [ha_zero.eventually (gt_mem_nhds zero_lt_one)] with t ht using ht.le
      obtain ⟨t₀, ht₀⟩ := (eventually_ge_atTop j₀ |>.and (hev_a1.and
        (eventually_exp_neg_mul_le_one_sub (stepSize_pos hC) ha_zero hc_lt))).exists_forall_of_atTop
      obtain ⟨M_w, hMw0, hMw⟩ := exists_bound_stepSize_one_pow_of_rec hw_nn hC
        (by dsimp [q]; linarith) hq_lt zero_le_one (t₀ := t₀) fun t ht ↦ by
          obtain ⟨htj, ha1, hexp⟩ := ht₀ t ht
          dsimp only [w]
          rw [tail_rpow_sum_rec (r := 2 + δ) hfac_m htj, one_mul]
          have hcontr : (1 - a t * lam_m) ^ (2 + δ) ≤ 1 - c * a t := by
            calc (1 - a t * lam_m) ^ (2 + δ)
                ≤ (Real.exp (-(a t * lam_m))) ^ (2 + δ) :=
                  Real.rpow_le_rpow (sub_nonneg.mpr (hfac_m t htj))
                    (Real.one_sub_le_exp_neg _) h2δ.le
              _ = Real.exp (-((2 + δ) * lam_m) * a t) := by rw [← Real.exp_mul]; congr 1; ring
              _ ≤ 1 - c * a t := hexp
          have hpow_le : (a t) ^ (2 + δ) ≤ (a t) ^ (q + 1) :=
            Real.rpow_le_rpow_of_exponent_ge (stepSize_pos hC t) ha1
              (by dsimp [q]; linarith [min_le_left (δ / 2) (gap / 3)])
          linarith [mul_le_mul_of_nonneg_right hcontr (hw_nn t)]
      exact ⟨η, hη_pos, M_w, hMw0, hMw⟩
    · obtain ⟨M_w, hMw0, hMw⟩ := exists_bound_stepSize_pow_of_rec hw_nn hC (by linarith) hφ_lt
        hlam_pos zero_le_one (p := 1 + δ) (t₀ := j₀) fun t ht ↦ by
          dsimp only [w]
          rw [tail_rpow_sum_rec (r := 2 + δ) hfac_m ht, one_mul,
            show (1 + δ) + 1 = 2 + δ by ring]
          have hcontr : (1 - a t * lam_m) ^ (2 + δ) ≤ 1 - lam_m * a t := by
            have h1 := Real.rpow_le_rpow_of_exponent_ge' (y := 2 + δ) (z := 1)
              (sub_nonneg.mpr (hfac_m t ht))
              (sub_le_self 1 (mul_nonneg (stepSize_nonneg (φ := φ) hC.le t) hlam_pos.le))
              zero_le_one (by linarith)
            rw [Real.rpow_one] at h1; linarith
          linarith [mul_le_mul_of_nonneg_right hcontr (hw_nn t)]
      exact ⟨δ / 2, half_pos hδ, M_w, hMw0, fun t ↦ by
        simpa only [show 1 + δ / 2 + δ / 2 = 1 + δ by ring] using hMw t⟩
  obtain ⟨η, hη_pos, M_w, hMw0, hMw⟩ := hw_rate
  have htail_lim : Tendsto (fun t : ℕ ↦ (C_P ^ (2 + δ) * M_w) * (a t) ^ η) atTop (𝓝 0) := by
    have hr := (Real.continuous_rpow_const hη_pos.le).tendsto 0
    rw [Real.zero_rpow hη_pos.ne'] at hr
    simpa only [Function.comp_def, mul_zero] using
      (hr.comp (stepSize_tendsto_zero (C_φ := C_φ) (φ := φ) (by linarith))).const_mul
        (C_P ^ (2 + δ) * M_w)
  refine squeeze_zero'
    (Eventually.of_forall fun t ↦ Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (mul_nonneg (div_nonneg (stepSize_nonneg hC.le i) (Real.sqrt_nonneg _))
        (norm_nonneg _)) _) ?_ (by simpa only [add_zero] using hhead_lim.add htail_lim)
  filter_upwards [eventually_ge_atTop (max j₀ 1)] with t ht
  rw [range_eq_union_Ico ((le_max_left j₀ 1).trans ht), Finset.sum_union (disjoint_range_Ico j₀ t)]
  refine add_le_add le_rfl ?_
  have hat_pos : 0 < a t := stepSize_pos hC t
  have hapred_pos : 0 < a (t - 1) := stepSize_pos hC (t - 1)
  have hsqrt_pow : (Real.sqrt (a (t - 1))) ^ (2 + δ) = (a (t - 1)) ^ (1 + δ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hapred_pos.le]; congr 1; ring
  have htail_sum_le :
      ∑ i ∈ Finset.Ico j₀ t,
        (a i / Real.sqrt (a (t - 1)) * ‖stepTransProd a R t (i + 1)‖) ^ (2 + δ) ≤
      C_P ^ (2 + δ) * w t / (a (t - 1)) ^ (1 + δ / 2) := by
    dsimp only [w]
    rw [← hsqrt_pow, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hnb := hsplit (i + 1) t (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2)
    rw [max_eq_left ((Finset.mem_Ico.mp hi).1.trans (Nat.le_succ i)), ← scalarStepProd_def] at hnb
    have hprod_nn : 0 ≤ scalarStepProd a lam_m (i + 1) t := scalarStepProd_nonneg fun k hk ↦
      hfac_m k ((Finset.mem_Ico.mp hi).1.trans ((Nat.le_succ i).trans (Finset.mem_Ico.mp hk).1))
    rw [Real.mul_rpow (div_nonneg (stepSize_nonneg hC.le i) (Real.sqrt_nonneg _)) (norm_nonneg _),
      Real.div_rpow (stepSize_nonneg hC.le i) (Real.sqrt_nonneg _), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hapred_pos) _).le
    have hrpow_le : ‖stepTransProd a R t (i + 1)‖ ^ (2 + δ) ≤
        C_P ^ (2 + δ) * (scalarStepProd a lam_m (i + 1) t) ^ (2 + δ) := by
      rw [← Real.mul_rpow hCP.le hprod_nn]; exact Real.rpow_le_rpow (norm_nonneg _) hnb h2δ.le
    calc (a i) ^ (2 + δ) * ‖stepTransProd a R t (i + 1)‖ ^ (2 + δ)
        ≤ (a i) ^ (2 + δ) * (C_P ^ (2 + δ) * (scalarStepProd a lam_m (i + 1) t) ^ (2 + δ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (stepSize_nonneg hC.le i) _)
      _ = C_P ^ (2 + δ) * ((a i) ^ (2 + δ) * (scalarStepProd a lam_m (i + 1) t) ^ (2 + δ)) := by
          ring
  have hanti_pow : (a t) ^ (1 + δ / 2) ≤ (a (t - 1)) ^ (1 + δ / 2) :=
    Real.rpow_le_rpow hat_pos.le
      (stepSize_antitone hC.le (by linarith) (Nat.sub_le t 1)) (by linarith)
  calc ∑ i ∈ Finset.Ico j₀ t,
          (a i / Real.sqrt (a (t - 1)) * ‖stepTransProd a R t (i + 1)‖) ^ (2 + δ)
      ≤ C_P ^ (2 + δ) * w t / (a (t - 1)) ^ (1 + δ / 2) := htail_sum_le
    _ ≤ C_P ^ (2 + δ) * (M_w * (a t) ^ (1 + δ / 2 + η)) / (a t) ^ (1 + δ / 2) :=
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hMw t) (Real.rpow_nonneg hCP.le _))
          (Real.rpow_pos_of_pos hapred_pos _).le).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hat_pos _) hanti_pow)
    _ = (C_P ^ (2 + δ) * M_w) * (a t) ^ η := by
        rw [Real.rpow_add hat_pos]
        have hpos : (a t) ^ (1 + δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hat_pos _).ne'
        field_simp [hpos]

end MatrixTransitionProduct

end Papers.arxiv_2604_23436
