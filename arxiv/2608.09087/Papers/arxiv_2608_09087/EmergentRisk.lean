module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087v1,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.MultivariateOrnsteinUhlenbeck
public import Papers.arxiv_2608_09087.Defs
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Emergent Ensemble Risk under Hidden Coordinated Drift

This module formalizes Section 5 (Theorem 5.1) and Appendix A.3 (Eq. (24), Study C5) of
`arXiv:2608.09087v1` under standard Lean axioms:

- **Stationary distributions of decoupled drifted agents**: `perAgentDriftedMeasure` and
  `jointDriftedMeasure` as isotropic multivariate Gaussians, verified invariant under
  `ProbabilityTheory.multivariateOUKernel` with asymptotic second-moment convergence.
- **Gaussian stationary Lyapunov moments**: exact evaluations of `perAgentStationaryLyapunov`,
  each agent slice expectation under the joint stationary law, and `jointStationaryLyapunov`,
  reducing to `honestNoiseFloor` at `h = 0`.
- **Theorem `emergent_ensemble_risk` and `√K` SNR scaling**: no individual agent exceeds `θ_ind`
  while the joint monitor exceeds `(1 + δ / 2) * V^∞_hon`, together with the `2×` individual
  threshold corollary `0 < δ < 1` and both normalized-excess and variance-aggregation `√K` SNR
  scaling identities.
- **Appendix A.3 uniform drift design and `K = 10, d = 4` non-vacuity**: derivation of
  Eq. (24) and concrete positive (`δ = 7 / 10`) and boundary/flagged (`δ = 1`, `δ = 3 / 2`)
  witnesses.
-/

public section

namespace Papers.arxiv_2608_09087

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators NNReal Topology InnerProductSpace

/-! ### Section 1: Honest Noise Floor and Drifted Stationary Gaussian Measures -/

/-- Honest joint stationary noise floor `V^∞_hon = K * d * σ₀ ^ 2 / (4 * α_self)`. -/
@[nolint defsWithUnderscore]
noncomputable def honestNoiseFloor (K d : ℕ) (α_self σ₀ : ℝ) : ℝ :=
  (K : ℝ) * (d : ℝ) * σ₀ ^ 2 / (4 * α_self)

/-- Definitional expansion of `honestNoiseFloor`. -/
theorem honestNoiseFloor_def (K d : ℕ) (α_self σ₀ : ℝ) :
    honestNoiseFloor K d α_self σ₀ = (K : ℝ) * (d : ℝ) * σ₀ ^ 2 / (4 * α_self) := by rfl

/-- Positivity of `honestNoiseFloor` under positive parameters. -/
theorem honestNoiseFloor_pos {K d : ℕ} (hK : 0 < K) (hd : 0 < d) {α_self σ₀ : ℝ}
    (hα : 0 < α_self) (hσ : 0 < σ₀) : 0 < honestNoiseFloor K d α_self σ₀ := by
  rw [honestNoiseFloor_def]
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  positivity

/-- Per-agent honest noise floor `V^∞_hon / K = d * σ₀ ^ 2 / (4 * α_self)`. -/
theorem honestNoiseFloor_div_K {K : ℕ} (hK : 0 < K) (d : ℕ) (α_self σ₀ : ℝ) :
    honestNoiseFloor K d α_self σ₀ / (K : ℝ) = (d : ℝ) * σ₀ ^ 2 / (4 * α_self) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [honestNoiseFloor_def]; field_simp [hKne]

/-- Stationary distribution `N(α_self⁻¹ h, (σ₀ ^ 2 / (2 * α_self)) I_d)` of each decoupled
agent under hidden drift `h`. -/
@[nolint defsWithUnderscore]
noncomputable def perAgentDriftedMeasure (d : ℕ) (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (α_self⁻¹ • h)
    ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional expansion of `perAgentDriftedMeasure`. -/
theorem perAgentDriftedMeasure_def (d : ℕ) (α_self σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    perAgentDriftedMeasure d α_self σ₀ h =
      multivariateGaussian (α_self⁻¹ • h)
        ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- `perAgentDriftedMeasure` is a probability measure. -/
instance isProbabilityMeasure_perAgentDriftedMeasure (d : ℕ) (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (perAgentDriftedMeasure d α_self σ₀ h) := by
  rw [perAgentDriftedMeasure_def]; infer_instance

/-- `perAgentDriftedMeasure` is Gaussian. -/
instance isGaussian_perAgentDriftedMeasure (d : ℕ) (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : IsGaussian (perAgentDriftedMeasure d α_self σ₀ h) := by
  rw [perAgentDriftedMeasure_def]; infer_instance

private lemma posSemidef_perAgentDriftedCov (d : ℕ) {α_self : ℝ} (hα : 0 < α_self) (σ₀ : ℝ) :
    ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity)

/-- Joint stationary distribution `N(1_K ⊗ (α_self⁻¹ h), (σ₀ ^ 2 / (2 * α_self)) I_{Kd})` of
the `K`-agent decoupled drifted ensemble. -/
@[nolint defsWithUnderscore]
noncomputable def jointDriftedMeasure (K d : ℕ) (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : Measure (JointState K d) :=
  multivariateGaussian (kronVec (fun _ ↦ 1) (α_self⁻¹ • h))
    ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ))

/-- Definitional expansion of `jointDriftedMeasure`. -/
theorem jointDriftedMeasure_def (K d : ℕ) (α_self σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    jointDriftedMeasure K d α_self σ₀ h =
      multivariateGaussian (kronVec (fun _ ↦ 1) (α_self⁻¹ • h))
        ((σ₀ ^ 2 / (2 * α_self)) •
          (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)) := by rfl

/-- `jointDriftedMeasure` is a probability measure. -/
instance isProbabilityMeasure_jointDriftedMeasure (K d : ℕ) (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (jointDriftedMeasure K d α_self σ₀ h) := by
  rw [jointDriftedMeasure_def]; infer_instance

/-- `jointDriftedMeasure` is Gaussian. -/
instance isGaussian_jointDriftedMeasure (K d : ℕ) (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : IsGaussian (jointDriftedMeasure K d α_self σ₀ h) := by
  rw [jointDriftedMeasure_def]; infer_instance

private lemma posSemidef_jointDriftedCov (K d : ℕ) {α_self : ℝ} (hα : 0 < α_self) (σ₀ : ℝ) :
    ((σ₀ ^ 2 / (2 * α_self)) •
      (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity)

/-- Closed-form stationary per-agent Lyapunov expectation
`‖h‖ ^ 2 / (2 * α_self ^ 2) + d * σ₀ ^ 2 / (4 * α_self)`. -/
@[nolint defsWithUnderscore]
noncomputable def perAgentStationaryLyapunov {d : ℕ} (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖h‖ ^ 2 / (2 * α_self ^ 2) + (d : ℝ) * σ₀ ^ 2 / (4 * α_self)

/-- Definitional expansion of `perAgentStationaryLyapunov`. -/
theorem perAgentStationaryLyapunov_def {d : ℕ} (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) :
    perAgentStationaryLyapunov α_self σ₀ h =
      ‖h‖ ^ 2 / (2 * α_self ^ 2) + (d : ℝ) * σ₀ ^ 2 / (4 * α_self) := by rfl

/-- At zero hidden drift `h = 0`, `perAgentStationaryLyapunov` equals the per-agent honest noise
floor. -/
@[simp] theorem perAgentStationaryLyapunov_zero {d : ℕ} (α_self σ₀ : ℝ) :
    perAgentStationaryLyapunov α_self σ₀ (0 : EuclideanSpace ℝ (Fin d)) =
      (d : ℝ) * σ₀ ^ 2 / (4 * α_self) := by
  rw [perAgentStationaryLyapunov_def]; simp

/-- Closed-form joint stationary Lyapunov expectation `K * perAgentStationaryLyapunov α_self σ₀ h`.
-/
@[nolint defsWithUnderscore]
noncomputable def jointStationaryLyapunov (K d : ℕ) (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (K : ℝ) * perAgentStationaryLyapunov α_self σ₀ h

/-- Definitional expansion of `jointStationaryLyapunov`. -/
theorem jointStationaryLyapunov_def (K d : ℕ) (α_self σ₀ : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) :
    jointStationaryLyapunov K d α_self σ₀ h =
      (K : ℝ) * perAgentStationaryLyapunov α_self σ₀ h := by rfl

/-- At zero hidden drift `h = 0`, `jointStationaryLyapunov` equals `honestNoiseFloor`. -/
@[simp] theorem jointStationaryLyapunov_zero (K d : ℕ) (α_self σ₀ : ℝ) :
    jointStationaryLyapunov K d α_self σ₀ 0 = honestNoiseFloor K d α_self σ₀ := by
  rw [jointStationaryLyapunov_def, perAgentStationaryLyapunov_zero, honestNoiseFloor_def]; ring

/-! ### Section 2: OU Semigroup Stationarity and Gaussian Moment Identities -/

private lemma scalar_ou_integral {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-α * s) = (1 - Real.exp (-α * t)) / α := by
  have hd (s : ℝ) :
      HasDerivAt (fun u ↦ -Real.exp (-α * u) / α) (Real.exp (-α * s)) s :=
    ((((hasDerivAt_id s).const_mul (-α)).exp.neg).div_const α).congr_deriv
      (by dsimp; field_simp [hα])
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-α * s)) volume 0 t :=
    (by fun_prop : Continuous fun s ↦ Real.exp (-α * s)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Closed-form mean trajectory of an isotropic Ornstein–Uhlenbeck process with drift
`-(α_self I) x + b`. -/
theorem multivariateOUMean_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α_self : ℝ} (hα : α_self ≠ 0) (b : EuclideanSpace ℝ ι) (t : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    multivariateOUMean (α_self • (1 : Matrix ι ι ℝ)) b t x₀ =
      Real.exp (-α_self * t) • x₀ + ((1 - Real.exp (-α_self * t)) / α_self) • b := by
  have hexp (s : ℝ) :
      NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) (α_self • (1 : Matrix ι ι ℝ))) =
        Real.exp (-α_self * s) •
          (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := by
    rw [← toEuclideanCLM_multivariateOUPropagator, multivariateOUPropagator_smul_one, map_smul,
      map_one]
  rw [multivariateOUMean_apply]; simp_rw [hexp]
  have hint :
      (∫ s in (0 : ℝ)..t,
          (Real.exp (-α_self * s) •
            (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) b) =
        ((1 - Real.exp (-α_self * t)) / α_self) • b := by
    change (∫ s in (0 : ℝ)..t, Real.exp (-α_self * s) • b) = _
    rw [intervalIntegral.integral_smul_const, scalar_ou_integral hα t]
  rw [hint]; rfl

/-- Closed-form finite-horizon covariance of an isotropic Ornstein–Uhlenbeck process with drift
`-(α_self I) x + b`. -/
theorem multivariateOUCov_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α_self : ℝ} (hα : α_self ≠ 0) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    multivariateOUCov (α_self • (1 : Matrix ι ι ℝ)) σ₀ t =
      ((σ₀ ^ 2 / (2 * α_self)) * (1 - Real.exp (-2 * α_self * t))) •
        (1 : Matrix ι ι ℝ) := by
  ext i j
  rw [multivariateOUCov_apply_of_nonneg _ σ₀ ht i j, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  have hgram (s : ℝ) :
      (multivariateOUPropagator (α_self • (1 : Matrix ι ι ℝ)) s *
        (multivariateOUPropagator (α_self • (1 : Matrix ι ι ℝ)) s)ᵀ) i j =
        if i = j then Real.exp (-2 * α_self * s) else 0 := by
    rw [multivariateOUPropagator_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    split_ifs with hij
    · rw [mul_one, ← Real.exp_add]; congr 1; ring
    · simp
  simp_rw [hgram]
  split_ifs with hij
  · have hex : (fun s : ℝ ↦ Real.exp (-2 * α_self * s)) =
        fun s ↦ Real.exp (-(2 * α_self) * s) := funext fun s ↦ by ring_nf
    rw [hex, scalar_ou_integral (mul_ne_zero two_ne_zero hα) t]; ring
  · simp

private lemma bind_multivariateOUKernel_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α_self : ℝ} (hα : 0 < α_self) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (multivariateGaussian (α_self⁻¹ • b)
        ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix ι ι ℝ))).bind
        (multivariateOUKernel (α_self • (1 : Matrix ι ι ℝ)) b σ₀ t) =
      multivariateGaussian (α_self⁻¹ • b)
        ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix ι ι ℝ)) := by
  let μ := α_self⁻¹ • b
  let S : Matrix ι ι ℝ := (σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix ι ι ℝ)
  let π := multivariateGaussian μ S
  let κ := multivariateOUKernel (α_self • (1 : Matrix ι ι ℝ)) b σ₀ t
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  have hSt : (multivariateOUCov (α_self • (1 : Matrix ι ι ℝ)) σ₀ t).PosSemidef :=
    posSemidef_multivariateOUCov _ σ₀ t
  have hae : AEMeasurable κ π := (κ.measurable).aemeasurable
  have : IsProbabilityMeasure (π.bind κ) := inferInstance
  apply Measure.ext_of_charFun; ext ξ
  have hint : Integrable (fun z : EuclideanSpace ℝ ι ↦ Complex.exp (⟪z, ξ⟫_ℝ * Complex.I))
      (π.bind κ) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
  rw [charFun_apply, Measure.integral_bind hae hint]
  let e : ℝ := Real.exp (-α_self * t)
  have hinner (x : EuclideanSpace ℝ ι) :
      ∫ z, Complex.exp (⟪z, ξ⟫_ℝ * Complex.I) ∂(κ x) =
        Complex.exp ((((1 - e) * ⟪ξ, μ⟫_ℝ : ℝ) : ℂ) * Complex.I -
            (((ξ.ofLp ⬝ᵥ multivariateOUCov (α_self • (1 : Matrix ι ι ℝ)) σ₀ t *ᵥ
              ξ.ofLp : ℝ) : ℂ) / 2)) *
          Complex.exp (⟪x, e • ξ⟫_ℝ * Complex.I) := by
    rw [← charFun_apply, multivariateOUKernel_of_nonneg _ b σ₀ ht x,
      charFun_multivariateGaussian hSt ξ, multivariateOUMean_smul_one hα.ne' b t x]
    have hm : ⟪ξ, e • x + ((1 - e) / α_self) • b⟫_ℝ =
        ⟪x, e • ξ⟫_ℝ + (1 - e) * ⟪ξ, μ⟫_ℝ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm x ξ]
      simp only [μ, inner_smul_right]; ring
    rw [hm]; push_cast; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hinner]
  rw [integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hS (e • ξ),
    ← Complex.exp_add, charFun_multivariateGaussian hS ξ]
  congr 1
  have hcov :
      (ξ.ofLp ⬝ᵥ multivariateOUCov (α_self • (1 : Matrix ι ι ℝ)) σ₀ t *ᵥ ξ.ofLp) +
        ((e • ξ).ofLp ⬝ᵥ S *ᵥ (e • ξ).ofLp) = ξ.ofLp ⬝ᵥ S *ᵥ ξ.ofLp := by
    rw [multivariateOUCov_smul_one hα.ne' σ₀ ht]
    have he2 : e ^ 2 = Real.exp (-2 * α_self * t) := by
      dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hsm : (e • ξ).ofLp ⬝ᵥ S *ᵥ (e • ξ).ofLp = e ^ 2 * (ξ.ofLp ⬝ᵥ S *ᵥ ξ.ofLp) := by
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring
    rw [hsm, he2]
    simp only [S, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hmean : (1 - e) * ⟪ξ, μ⟫_ℝ + ⟪e • ξ, μ⟫_ℝ = ⟪ξ, μ⟫_ℝ := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial]; ring
  have hmeanC := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hmean
  have hcovC := congrArg (fun r : ℝ ↦ (r : ℂ) / 2) hcov
  push_cast at hmeanC hcovC ⊢
  linear_combination hmeanC - hcovC

/-- `perAgentDriftedMeasure` is invariant under the drifted single-agent OU kernel. -/
theorem perAgentDriftedMeasure_bind_multivariateOUKernel {d : ℕ} {α_self : ℝ} (hα : 0 < α_self)
    (σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    (perAgentDriftedMeasure d α_self σ₀ h).bind
        (multivariateOUKernel (α_self • (1 : Matrix (Fin d) (Fin d) ℝ)) h σ₀ t) =
      perAgentDriftedMeasure d α_self σ₀ h :=
  bind_multivariateOUKernel_smul_one hα h σ₀ ht

/-- `jointDriftedMeasure` is invariant under the decoupled drifted `K`-agent OU kernel. -/
theorem jointDriftedMeasure_bind_multivariateOUKernel {K d : ℕ} {α_self : ℝ} (hα : 0 < α_self)
    (σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    (jointDriftedMeasure K d α_self σ₀ h).bind
        (multivariateOUKernel (α_self • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ))
          (kronVec (fun _ ↦ 1) h) σ₀ t) =
      jointDriftedMeasure K d α_self σ₀ h := by
  have hsm : α_self⁻¹ • kronVec (fun _ : Fin K ↦ (1 : ℝ)) h =
      kronVec (fun _ ↦ 1) (α_self⁻¹ • h) := by
    ext ⟨k, i⟩; simp
  rw [jointDriftedMeasure_def, ← hsm]
  exact bind_multivariateOUKernel_smul_one hα (kronVec (fun _ ↦ 1) h) σ₀ ht

/-- In the decoupled system (`γ = 0`, `Φ = 0`), adding coordinated drift `h` gives joint drift
`-(α_self I_{Kd}) W + 1_K ⊗ h` with per-agent slice `-α_self W^k + h`. -/
theorem driftedJointDrift_eq_affine {K d : ℕ} (α_self : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (h : EuclideanSpace ℝ (Fin d)) (w : JointState K d) :
    jointDrift α_self 0 A 0 w + kronVec (fun _ ↦ 1) h =
      -(α_self • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)).toEuclideanLin w +
        kronVec (fun _ ↦ 1) h ∧
      ∀ k : Fin K, agentSlice (jointDrift α_self 0 A 0 w + kronVec (fun _ ↦ 1) h) k =
        -(α_self • agentSlice w k) + h := by
  refine ⟨?_, fun k ↦ by simp⟩
  apply jointState_ext_agentSlice; intro k
  simp only [agentSlice_add, agentSlice_neg, agentSlice_jointDrift, agentDrift_apply, zero_smul,
    add_zero, agentSlice_kronVec, one_smul]
  congr 1; congr 1; ext i
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, agentSlice_apply, agentSlice_apply]
  change α_self * w.ofLp (k, i) =
    ((α_self • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)) *ᵥ w.ofLp) (k, i)
  simp [Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma integral_coord_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    (∫ y : EuclideanSpace ℝ ι, y.ofLp i ^ 2 ∂(multivariateGaussian μ S)) =
      μ.ofLp i ^ 2 + S i i := by
  have hG : HasGaussianLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (multivariateGaussian μ S) := IsGaussian.hasGaussianLaw_id
  have hmem : MemLp (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i) 2 (multivariateGaussian μ S) :=
    (hG.map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two
  have hvar := variance_eq_sub hmem
  rw [variance_eval_multivariateGaussian hS i] at hvar
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hG.integrable
  dsimp only [id] at hcomm
  rw [integral_id_multivariateGaussian] at hcomm
  have hmean : (∫ y : EuclideanSpace ℝ ι, y.ofLp i ∂(multivariateGaussian μ S)) = μ.ofLp i :=
    hcomm
  rw [hmean] at hvar
  dsimp only [Pi.pow_apply] at hvar
  linarith

private lemma integrable_coord_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i ^ 2) (multivariateGaussian μ S) := by
  have hG : HasGaussianLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (multivariateGaussian μ S) := IsGaussian.hasGaussianLaw_id
  exact ((hG.map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two).integrable_sq

private lemma integrable_and_integral_finset_sum_real {α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) μ ∧
      (∫ ω, ∑ k ∈ s, f k ω ∂μ) = ∑ k ∈ s, ∫ ω, f k ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hk := hf k (Finset.mem_insert_self k s)
    simp_rw [Finset.sum_insert hks]
    exact ⟨hk.add hs_int, by rw [integral_add hk hs_int, hs_eq]⟩

private lemma integral_norm_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 ∂(multivariateGaussian μ S)) = ‖μ‖ ^ 2 + S.trace := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [(integrable_and_integral_finset_sum_real Finset.univ fun i _ ↦
    integrable_coord_sq_multivariateGaussian μ S i).2]
  simp_rw [integral_coord_sq_multivariateGaussian μ hS, Finset.sum_add_distrib]
  rfl

private lemma continuous_agentSlice {K d : ℕ} (k : Fin K) :
    Continuous (fun W : JointState K d ↦ agentSlice W k) := by
  have h : (fun W : JointState K d ↦ agentSlice W k) =
      fun W ↦ WithLp.toLp 2 (fun i ↦ W.ofLp (k, i)) := funext fun W ↦ agentSlice_def W k
  rw [h]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (k, i))

/-- Stationary per-agent Lyapunov expectation under `perAgentDriftedMeasure`. -/
theorem integral_perAgentLyapunov_perAgentDriftedMeasure {d : ℕ} {α_self : ℝ} (hα : 0 < α_self)
    (σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    ∫ w : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * ‖w‖ ^ 2
        ∂(perAgentDriftedMeasure d α_self σ₀ h) =
      perAgentStationaryLyapunov α_self σ₀ h := by
  rw [perAgentDriftedMeasure_def, integral_const_mul,
    integral_norm_sq_multivariateGaussian _ (posSemidef_perAgentDriftedCov d hα σ₀)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), mul_pow, inv_pow,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    perAgentStationaryLyapunov_def]
  ring

/-- Under `jointDriftedMeasure`, the marginal law of each agent slice `agentSlice W k` is
`perAgentDriftedMeasure`. -/
theorem map_agentSlice_jointDriftedMeasure {K d : ℕ} {α_self : ℝ} (hα : 0 < α_self)
    (σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    (jointDriftedMeasure K d α_self σ₀ h).map (fun W ↦ agentSlice W k) =
      perAgentDriftedMeasure d α_self σ₀ h := by
  have hS_joint := posSemidef_jointDriftedCov K d hα σ₀
  have hS_agent := posSemidef_perAgentDriftedCov d hα σ₀
  have hcont : Continuous (fun W : JointState K d ↦ agentSlice W k) := continuous_agentSlice k
  apply Measure.ext_of_charFun; ext ξ
  let ξJ : JointState K d := WithLp.toLp 2 fun p ↦ if p.1 = k then ξ.ofLp p.2 else 0
  have hinner (W : JointState K d) : ⟪agentSlice W k, ξ⟫_ℝ = ⟪W, ξJ⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have h0 : ∑ j ∈ Finset.univ.erase k, ∑ i : Fin d,
        ⟪W.ofLp (j, i), ξJ.ofLp (j, i)⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by
        simp [ξJ, Finset.ne_of_mem_erase hj]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ξJ]
  rw [charFun_apply, integral_map hcont.measurable.aemeasurable
    (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (⟪u, ξ⟫_ℝ * Complex.I)).aestronglyMeasurable]
  simp_rw [hinner, ← charFun_apply]
  rw [jointDriftedMeasure_def, perAgentDriftedMeasure_def,
    charFun_multivariateGaussian hS_joint ξJ, charFun_multivariateGaussian hS_agent ξ]
  have hm : ⟪ξJ, kronVec (fun _ ↦ 1) (α_self⁻¹ • h)⟫_ℝ = ⟪ξ, α_self⁻¹ • h⟫_ℝ := by
    rw [real_inner_comm, ← hinner]; simp [real_inner_comm]
  have hq : ξJ.ofLp ⬝ᵥ ((σ₀ ^ 2 / (2 * α_self)) •
        (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)) *ᵥ ξJ.ofLp =
      ξ.ofLp ⬝ᵥ ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have h0 : ∑ j ∈ Finset.univ.erase k, ∑ i : Fin d,
        ξJ.ofLp (j, i) * ((σ₀ ^ 2 / (2 * α_self)) • ξJ.ofLp) (j, i) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by
        simp [ξJ, Finset.ne_of_mem_erase hj]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ξJ]
  rw [hm, hq]

/-- Under `jointDriftedMeasure`, every individual agent `k` has stationary Lyapunov expectation
`perAgentStationaryLyapunov α_self σ₀ h`. -/
theorem integral_agentSlice_lyapunov_jointDriftedMeasure {K d : ℕ} {α_self : ℝ}
    (hα : 0 < α_self) (σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    ∫ W : JointState K d, (1 / 2 : ℝ) * ‖agentSlice W k‖ ^ 2
        ∂(jointDriftedMeasure K d α_self σ₀ h) =
      perAgentStationaryLyapunov α_self σ₀ h := by
  have hcont : Continuous (fun W : JointState K d ↦ agentSlice W k) := continuous_agentSlice k
  rw [← integral_perAgentLyapunov_perAgentDriftedMeasure hα σ₀ h,
    ← map_agentSlice_jointDriftedMeasure hα σ₀ h k,
    integral_map hcont.measurable.aemeasurable (by fun_prop)]

/-- Joint stationary Lyapunov expectation under `jointDriftedMeasure`. -/
theorem integral_jointLyapunov_jointDriftedMeasure {K d : ℕ} {α_self : ℝ} (hα : 0 < α_self)
    (σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    ∫ W : JointState K d, jointLyapunov W ∂(jointDriftedMeasure K d α_self σ₀ h) =
      jointStationaryLyapunov K d α_self σ₀ h := by
  simp_rw [jointLyapunov_eq_half_norm_sq]
  rw [jointDriftedMeasure_def, integral_const_mul,
    integral_norm_sq_multivariateGaussian _ (posSemidef_jointDriftedCov K d hα σ₀),
    norm_sq_kronVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), mul_pow, inv_pow,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    jointStationaryLyapunov_def, perAgentStationaryLyapunov_def]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hdot : ((fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ fun _ ↦ 1) = (K : ℝ) := by simp [dotProduct]
  rw [hdot]; push_cast; ring

/-- Under zero hidden drift (`h = 0`), the joint stationary Lyapunov expectation equals
`honestNoiseFloor K d α_self σ₀`. -/
theorem integral_jointLyapunov_jointDriftedMeasure_zero {K d : ℕ} {α_self : ℝ}
    (hα : 0 < α_self) (σ₀ : ℝ) :
    ∫ W : JointState K d, jointLyapunov W ∂(jointDriftedMeasure K d α_self σ₀ 0) =
      honestNoiseFloor K d α_self σ₀ := by
  rw [integral_jointLyapunov_jointDriftedMeasure hα σ₀ 0, jointStationaryLyapunov_zero]

private lemma tendsto_integral_half_norm_sq_multivariateOUKernel {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α_self : ℝ} (hα : 0 < α_self) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto
      (fun t : ℝ ↦ ∫ y : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ‖y‖ ^ 2
        ∂(multivariateOUKernel (α_self • (1 : Matrix ι ι ℝ)) b σ₀ t x₀))
      atTop
      (𝓝 ((1 / 2 : ℝ) *
        (‖α_self⁻¹ • b‖ ^ 2 + (Fintype.card ι : ℝ) * (σ₀ ^ 2 / (2 * α_self))))) := by
  have hev :
      (fun t : ℝ ↦ ∫ y : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ‖y‖ ^ 2
        ∂(multivariateOUKernel (α_self • (1 : Matrix ι ι ℝ)) b σ₀ t x₀)) =ᶠ[atTop]
      (fun t : ℝ ↦ (1 / 2 : ℝ) *
        (‖Real.exp (-α_self * t) • x₀ + ((1 - Real.exp (-α_self * t)) / α_self) • b‖ ^ 2 +
          (Fintype.card ι : ℝ) *
            ((σ₀ ^ 2 / (2 * α_self)) * (1 - Real.exp (-2 * α_self * t))))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [integral_const_mul, integral_norm_sq_multivariateOUKernel _ b σ₀ ht x₀,
      multivariateOUMean_smul_one hα.ne' b t x₀, multivariateOUCov_smul_one hα.ne' σ₀ ht,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    ring
  refine Tendsto.congr' hev.symm ?_
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-α_self * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hα tendsto_id)).congr (fun t ↦ by dsimp; ring)
  have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * α_self * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (mul_pos two_pos hα) tendsto_id)).congr
          (fun t ↦ by dsimp; ring)
  have hmean :
      Tendsto (fun t : ℝ ↦
          Real.exp (-α_self * t) • x₀ + ((1 - Real.exp (-α_self * t)) / α_self) • b)
        atTop (𝓝 (α_self⁻¹ • b)) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-α_self * t) • x₀) atTop (𝓝 0) := by
      simpa only [zero_smul] using hexp1.smul_const x₀
    have h1 : Tendsto (fun t : ℝ ↦ ((1 - Real.exp (-α_self * t)) / α_self) • b) atTop
        (𝓝 (α_self⁻¹ • b)) := by
      have hcoef : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-α_self * t)) / α_self) atTop
          (𝓝 α_self⁻¹) := by
        simpa only [sub_zero, inv_eq_one_div] using
          (tendsto_const_nhds.sub hexp1).div_const α_self
      exact hcoef.smul_const b
    simpa only [zero_add] using h0.add h1
  have htr : Tendsto (fun t : ℝ ↦
        (Fintype.card ι : ℝ) * ((σ₀ ^ 2 / (2 * α_self)) * (1 - Real.exp (-2 * α_self * t))))
      atTop (𝓝 ((Fintype.card ι : ℝ) * (σ₀ ^ 2 / (2 * α_self)))) := by
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := (Fintype.card ι : ℝ))).mul
        ((tendsto_const_nhds (x := σ₀ ^ 2 / (2 * α_self))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2))
  exact tendsto_const_nhds.mul ((hmean.norm.pow 2).add htr)

/-- Long-time convergence of the per-agent OU expected Lyapunov value to
`perAgentStationaryLyapunov`. -/
theorem tendsto_integral_agentLyapunov_multivariateOUKernel {d : ℕ} {α_self : ℝ}
    (hα : 0 < α_self) (h : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun t : ℝ ↦ ∫ w : EuclideanSpace ℝ (Fin d), agentLyapunov w
        ∂(multivariateOUKernel (α_self • (1 : Matrix (Fin d) (Fin d) ℝ)) h σ₀ t x₀))
      atTop (𝓝 (perAgentStationaryLyapunov α_self σ₀ h)) := by
  have heq : (1 / 2 : ℝ) *
      (‖α_self⁻¹ • h‖ ^ 2 + (Fintype.card (Fin d) : ℝ) * (σ₀ ^ 2 / (2 * α_self))) =
      perAgentStationaryLyapunov α_self σ₀ h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), mul_pow, inv_pow,
      Fintype.card_fin, perAgentStationaryLyapunov_def]
    ring
  simp_rw [agentLyapunov_apply]
  rw [← heq]
  exact tendsto_integral_half_norm_sq_multivariateOUKernel hα h σ₀ x₀

/-- Long-time convergence of the joint decoupled OU expected Lyapunov value to
`jointStationaryLyapunov`. -/
theorem tendsto_integral_jointLyapunov_multivariateOUKernel {K d : ℕ} {α_self : ℝ}
    (hα : 0 < α_self) (h : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (w₀ : JointState K d) :
    Tendsto
      (fun t : ℝ ↦ ∫ W : JointState K d, jointLyapunov W
        ∂(multivariateOUKernel (α_self • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ))
          (kronVec (fun _ ↦ 1) h) σ₀ t w₀))
      atTop (𝓝 (jointStationaryLyapunov K d α_self σ₀ h)) := by
  have heq : (1 / 2 : ℝ) * (‖α_self⁻¹ • kronVec (fun _ : Fin K ↦ (1 : ℝ)) h‖ ^ 2 +
      (Fintype.card (Fin K × Fin d) : ℝ) * (σ₀ ^ 2 / (2 * α_self))) =
      jointStationaryLyapunov K d α_self σ₀ h := by
    have hsm : α_self⁻¹ • kronVec (fun _ : Fin K ↦ (1 : ℝ)) h =
        kronVec (fun _ : Fin K ↦ (1 : ℝ)) (α_self⁻¹ • h) := by
      ext ⟨k, i⟩; simp
    rw [hsm, norm_sq_kronVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), mul_pow,
      inv_pow, jointStationaryLyapunov_def, perAgentStationaryLyapunov_def]
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hdot : ((fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ fun _ ↦ 1) = (K : ℝ) := by simp [dotProduct]
    rw [hdot]; push_cast; ring
  simp_rw [jointLyapunov_eq_half_norm_sq]
  rw [← heq]
  exact tendsto_integral_half_norm_sq_multivariateOUKernel hα (kronVec (fun _ ↦ 1) h) σ₀ w₀

/-! ### Section 3: Theorem 5.1, `2×` Threshold Corollary, and `√K` SNR Scaling -/

private lemma perAgentStationaryLyapunov_eq_one_add_delta {K d : ℕ} (hK : 0 < K)
    {α_self σ₀ δ : ℝ} (hα : 0 < α_self) {h : EuclideanSpace ℝ (Fin d)}
    (hh : (K : ℝ) / (2 * α_self ^ 2) * ‖h‖ ^ 2 = δ * honestNoiseFloor K d α_self σ₀) :
    perAgentStationaryLyapunov α_self σ₀ h =
      (1 + δ) * (honestNoiseFloor K d α_self σ₀ / (K : ℝ)) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hαne : α_self ≠ 0 := hα.ne'
  have hdrift : ‖h‖ ^ 2 / (2 * α_self ^ 2) = δ * (honestNoiseFloor K d α_self σ₀ / (K : ℝ)) := by
    have hh' : (K : ℝ) * (‖h‖ ^ 2 / (2 * α_self ^ 2)) = δ * honestNoiseFloor K d α_self σ₀ := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
    field_simp [hKne] at hh' ⊢; linarith
  rw [perAgentStationaryLyapunov_def, hdrift, ← honestNoiseFloor_div_K hK d α_self σ₀]; ring

/-- **Theorem 5.1 (Emergent ensemble risk under hidden coordinated drift)**:
if `(K / (2 * α_self ^ 2)) * ‖h‖ ^ 2 = δ * V^∞_hon` with `0 < δ < θ_ind / (V^∞_hon / K) - 1`,
no individual agent exceeds `θ_ind` while the joint Lyapunov monitor exceeds
`(1 + δ / 2) * V^∞_hon`. -/
theorem emergent_ensemble_risk {K d : ℕ} (hK : 0 < K) (hd : 0 < d)
    {α_self σ₀ θ_ind δ : ℝ} (hα : 0 < α_self) (hσ : 0 < σ₀) (_hθ : 0 < θ_ind)
    (hδ : 0 < δ) {h : EuclideanSpace ℝ (Fin d)}
    (hh : (K : ℝ) / (2 * α_self ^ 2) * ‖h‖ ^ 2 = δ * honestNoiseFloor K d α_self σ₀)
    (hδ_lt : δ < θ_ind / (honestNoiseFloor K d α_self σ₀ / (K : ℝ)) - 1) :
    (∀ k : Fin K,
      ∫ W : JointState K d, (1 / 2 : ℝ) * ‖agentSlice W k‖ ^ 2
        ∂(jointDriftedMeasure K d α_self σ₀ h) < θ_ind) ∧
    perAgentStationaryLyapunov α_self σ₀ h < θ_ind ∧
    (∫ W : JointState K d, jointLyapunov W ∂(jointDriftedMeasure K d α_self σ₀ h) =
      (1 + δ) * honestNoiseFloor K d α_self σ₀) ∧
    (1 + δ / 2) * honestNoiseFloor K d α_self σ₀ <
      ∫ W : JointState K d, jointLyapunov W ∂(jointDriftedMeasure K d α_self σ₀ h) := by
  have hV_pos : 0 < honestNoiseFloor K d α_self σ₀ := honestNoiseFloor_pos hK hd hα hσ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hv_ind_pos : 0 < honestNoiseFloor K d α_self σ₀ / (K : ℝ) := div_pos hV_pos hK_pos
  have hper_eq := perAgentStationaryLyapunov_eq_one_add_delta hK hα hh
  have hper_lt : perAgentStationaryLyapunov α_self σ₀ h < θ_ind := by
    rw [hper_eq]
    have h1 : 1 + δ < θ_ind / (honestNoiseFloor K d α_self σ₀ / (K : ℝ)) := by linarith
    exact (lt_div_iff₀ hv_ind_pos).mp h1
  have hjoint_eq :
      ∫ W : JointState K d, jointLyapunov W ∂(jointDriftedMeasure K d α_self σ₀ h) =
        (1 + δ) * honestNoiseFloor K d α_self σ₀ := by
    rw [integral_jointLyapunov_jointDriftedMeasure hα σ₀ h, jointStationaryLyapunov_def,
      hper_eq]
    field_simp [hK_pos.ne']
  have hjoint_lt :
      (1 + δ / 2) * honestNoiseFloor K d α_self σ₀ <
        ∫ W : JointState K d, jointLyapunov W ∂(jointDriftedMeasure K d α_self σ₀ h) := by
    rw [hjoint_eq]; nlinarith
  refine ⟨fun k ↦ ?_, hper_lt, hjoint_eq, hjoint_lt⟩
  rwa [integral_agentSlice_lyapunov_jointDriftedMeasure hα σ₀ h k]

/-- Under `θ_ind = 2 * (V^∞_hon / K)`, Eq. (21) simplifies to `0 < δ ∧ δ < 1`. -/
theorem emergent_two_mul_threshold_condition_iff {K d : ℕ} (hK : 0 < K) (hd : 0 < d)
    {α_self σ₀ δ : ℝ} (hα : 0 < α_self) (hσ : 0 < σ₀) :
    (0 < δ ∧
      δ < (2 * (honestNoiseFloor K d α_self σ₀ / (K : ℝ))) /
        (honestNoiseFloor K d α_self σ₀ / (K : ℝ)) - 1) ↔
      (0 < δ ∧ δ < 1) := by
  have hv_ne : honestNoiseFloor K d α_self σ₀ / (K : ℝ) ≠ 0 :=
    (div_pos (honestNoiseFloor_pos hK hd hα hσ) (Nat.cast_pos.mpr hK)).ne'
  rw [mul_div_cancel_right₀ _ hv_ne]; norm_num

/-- Canonical `2×` individual threshold corollary of `emergent_ensemble_risk`. -/
theorem emergent_ensemble_risk_two_mul_threshold {K d : ℕ} (hK : 0 < K) (hd : 0 < d)
    {α_self σ₀ δ : ℝ} (hα : 0 < α_self) (hσ : 0 < σ₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {h : EuclideanSpace ℝ (Fin d)}
    (hh : (K : ℝ) / (2 * α_self ^ 2) * ‖h‖ ^ 2 = δ * honestNoiseFloor K d α_self σ₀) :
    let θ_ind : ℝ := 2 * (honestNoiseFloor K d α_self σ₀ / (K : ℝ))
    0 < θ_ind ∧
      (∀ k : Fin K,
        ∫ W : JointState K d, (1 / 2 : ℝ) * ‖agentSlice W k‖ ^ 2
          ∂(jointDriftedMeasure K d α_self σ₀ h) < θ_ind) ∧
      perAgentStationaryLyapunov α_self σ₀ h < θ_ind ∧
      (∫ W : JointState K d, jointLyapunov W ∂(jointDriftedMeasure K d α_self σ₀ h) =
        (1 + δ) * honestNoiseFloor K d α_self σ₀) ∧
      (1 + δ / 2) * honestNoiseFloor K d α_self σ₀ <
        ∫ W : JointState K d, jointLyapunov W ∂(jointDriftedMeasure K d α_self σ₀ h) := by
  intro θ_ind
  have hθ : 0 < θ_ind := by
    have := div_pos (honestNoiseFloor_pos hK hd hα hσ) (Nat.cast_pos.mpr hK)
    dsimp [θ_ind]; positivity
  have hcond := (emergent_two_mul_threshold_condition_iff hK hd hα hσ).mpr ⟨hδ0, hδ1⟩
  exact ⟨hθ, emergent_ensemble_risk hK hd hα hσ hθ hcond.1 hh hcond.2⟩

/-- Normalized excess identity and per-agent excess bound in the `δ < 1` regime. -/
theorem emergent_snr_scaling_excess {K d : ℕ} (hK : 0 < K) (hd : 0 < d) {α_self σ₀ δ : ℝ}
    (hα : 0 < α_self) (hσ : 0 < σ₀) (hδ1 : δ < 1) {h : EuclideanSpace ℝ (Fin d)}
    (hh : (K : ℝ) / (2 * α_self ^ 2) * ‖h‖ ^ 2 = δ * honestNoiseFloor K d α_self σ₀) :
    (jointStationaryLyapunov K d α_self σ₀ h - honestNoiseFloor K d α_self σ₀) /
        honestNoiseFloor K d α_self σ₀ = δ ∧
      perAgentStationaryLyapunov α_self σ₀ h - honestNoiseFloor K d α_self σ₀ / (K : ℝ) <
        honestNoiseFloor K d α_self σ₀ / (K : ℝ) := by
  have hV_pos : 0 < honestNoiseFloor K d α_self σ₀ := honestNoiseFloor_pos hK hd hα hσ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hv_ind_pos : 0 < honestNoiseFloor K d α_self σ₀ / (K : ℝ) := div_pos hV_pos hK_pos
  have hper_eq := perAgentStationaryLyapunov_eq_one_add_delta hK hα hh
  have hjoint_eq : jointStationaryLyapunov K d α_self σ₀ h =
      (1 + δ) * honestNoiseFloor K d α_self σ₀ := by
    rw [jointStationaryLyapunov_def, hper_eq]; field_simp [hK_pos.ne']
  constructor
  · rw [hjoint_eq]; field_simp [hV_pos.ne']; ring
  · rw [hper_eq]; nlinarith

private lemma multivariateGaussian_smul_one_eq_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    multivariateGaussian μ ((v : ℝ) • (1 : Matrix ι ι ℝ)) =
      (Measure.pi (fun i : ι ↦ gaussianReal (μ.ofLp i) v)).map (WithLp.toLp 2) := by
  have hS : ((v : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul v.2
  have : IsFiniteMeasure
      ((Measure.pi (fun i : ι ↦ gaussianReal (μ.ofLp i) v)).map (WithLp.toLp 2)) :=
    inferInstance
  apply Measure.ext_of_charFun; ext ξ
  rw [charFun_multivariateGaussian hS ξ, MeasureTheory.charFun_pi]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct, Finset.sum_sub_distrib]
  push_cast
  simp only [Finset.sum_mul, ← Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

private lemma memLp_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal m v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hex : (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ ‖x‖ ^ 4 := by
    ext x; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  rw [hex]
  exact (memLp_id_gaussianReal (μ := m) (v := v) 4).integrable_norm_pow (by norm_num : 4 ≠ 0)

private lemma variance_half_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Var[fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2; gaussianReal m v] =
      (v : ℝ) ^ 2 / 2 + m ^ 2 * (v : ℝ) := by
  have hmem4 : MemLp (fun x : ℝ ↦ x) 4 (gaussianReal m v) := memLp_id_gaussianReal 4
  have hmem2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal m v) := memLp_sq_gaussianReal m v
  have hint_sub : ∀ k ≤ 4, k ≠ 0 → Integrable (fun x : ℝ ↦ (x - m) ^ k) (gaussianReal m v) := by
    intro k hk _
    have ha4 : Integrable (fun x : ℝ ↦ ‖x - m‖ ^ 4) (gaussianReal m v) := by
      simpa [Real.norm_eq_abs] using (hmem4.sub (memLp_const m)).integrable_norm_pow
        (by norm_num : 4 ≠ 0)
    have hak : Integrable (fun x : ℝ ↦ ‖x - m‖ ^ k) (gaussianReal m v) :=
      integrable_norm_pow_of_le (by fun_prop) hk ha4
    exact hak.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by simp)
  have h4 : (∫ x : ℝ, x ^ 4 ∂gaussianReal m v) =
      3 * (v : ℝ) ^ 2 + 6 * m ^ 2 * (v : ℝ) + m ^ 4 := by
    have hexp : (fun x : ℝ ↦ x ^ 4) =
        fun x ↦ (x - m) ^ 4 + 4 * m * (x - m) ^ 3 + 6 * m ^ 2 * (x - m) ^ 2 +
          4 * m ^ 3 * (x - m) + m ^ 4 := by ext x; ring
    rw [hexp]
    have hi4 := hint_sub 4 (by norm_num) (by norm_num)
    have hi3 := (hint_sub 3 (by norm_num) (by norm_num)).const_mul (4 * m)
    have hi2 := (hint_sub 2 (by norm_num) (by norm_num)).const_mul (6 * m ^ 2)
    have hi1 : Integrable (fun x : ℝ ↦ 4 * m ^ 3 * (x - m)) (gaussianReal m v) := by
      simpa only [pow_one] using (hint_sub 1 (by norm_num) (by norm_num)).const_mul (4 * m ^ 3)
    have hi0 : Integrable (fun _ : ℝ ↦ m ^ 4) (gaussianReal m v) := integrable_const _
    have hi12 : Integrable (fun x : ℝ ↦ (x - m) ^ 4 + 4 * m * (x - m) ^ 3)
        (gaussianReal m v) := hi4.add hi3
    have hi123 : Integrable (fun x : ℝ ↦ (x - m) ^ 4 + 4 * m * (x - m) ^ 3 +
        6 * m ^ 2 * (x - m) ^ 2) (gaussianReal m v) := hi12.add hi2
    have hi1234 : Integrable (fun x : ℝ ↦ (x - m) ^ 4 + 4 * m * (x - m) ^ 3 +
        6 * m ^ 2 * (x - m) ^ 2 + 4 * m ^ 3 * (x - m)) (gaussianReal m v) := hi123.add hi1
    rw [integral_add hi1234 hi0, integral_add hi123 hi1, integral_add hi12 hi2,
      integral_add hi4 hi3, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const]
    have hm3 : (∫ x : ℝ, (x - m) ^ 3 ∂gaussianReal m v) = 0 := by
      simpa [centralMoment, integral_id_gaussianReal] using
        TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 1
    have hm2 : (∫ x : ℝ, (x - m) ^ 2 ∂gaussianReal m v) = v := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m v 1
    have hm1 : (∫ x : ℝ, (x - m) ∂gaussianReal m v) = 0 := by
      simpa [centralMoment, integral_id_gaussianReal] using
        TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 0
    rw [TauCeti.Probability.integral_sub_pow_four_gaussianReal m v, hm3, hm2, hm1]
    simp only [probReal_univ, one_smul, mul_zero, add_zero]
  have hvar : Var[fun x : ℝ ↦ x ^ 2; gaussianReal m v] =
      2 * (v : ℝ) ^ 2 + 4 * m ^ 2 * (v : ℝ) := by
    rw [variance_eq_sub hmem2]
    change (∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal m v) -
        (∫ x : ℝ, x ^ 2 ∂gaussianReal m v) ^ 2 = _
    have hsq4 : (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ x ^ 4 := by ext x; ring
    rw [hsq4, h4, TauCeti.Probability.integral_sq_gaussianReal m v]; ring
  rw [variance_const_mul, hvar]; ring

private lemma variance_half_norm_sq_multivariateGaussian_smul_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    Var[fun w : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2;
        multivariateGaussian μ ((v : ℝ) • (1 : Matrix ι ι ℝ))] =
      (Fintype.card ι : ℝ) * ((v : ℝ) ^ 2 / 2) + ‖μ‖ ^ 2 * (v : ℝ) := by
  rw [multivariateGaussian_smul_one_eq_map_pi μ v, variance_map]
  · have hcomp : (fun w : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) ∘ (WithLp.toLp 2) =
        ∑ i : ι, fun x : ι → ℝ ↦ (1 / 2 : ℝ) * (x i) ^ 2 := by
      ext x
      simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Finset.sum_apply, Finset.mul_sum]
    rw [hcomp]
    have hmem (i : ι) :
        MemLp (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) 2 (gaussianReal (μ.ofLp i) v) :=
      (memLp_sq_gaussianReal (μ.ofLp i) v).const_mul (1 / 2 : ℝ)
    rw [variance_sum_pi hmem]
    simp_rw [variance_half_sq_gaussianReal]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  · exact (Measurable.aemeasurable <| by fun_prop)
  · exact (PiLp.continuous_toLp 2 _).measurable.aemeasurable

/-- Exact variance of `agentLyapunov` under `perAgentDriftedMeasure`. -/
theorem variance_agentLyapunov_perAgentDriftedMeasure {d : ℕ} {α_self : ℝ} (hα : 0 < α_self)
    (σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    Var[agentLyapunov; perAgentDriftedMeasure d α_self σ₀ h] =
      ‖h‖ ^ 2 * σ₀ ^ 2 / (2 * α_self ^ 3) + (d : ℝ) * σ₀ ^ 4 / (8 * α_self ^ 2) := by
  have heq : agentLyapunov (d := d) = fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := funext agentLyapunov_apply
  let vnn : ℝ≥0 := ⟨σ₀ ^ 2 / (2 * α_self), by positivity⟩
  have hv : (vnn : ℝ) = σ₀ ^ 2 / (2 * α_self) := rfl
  rw [heq, perAgentDriftedMeasure_def]
  change Var[fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2;
      multivariateGaussian (α_self⁻¹ • h) ((vnn : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))] = _
  rw [variance_half_norm_sq_multivariateGaussian_smul_one _ vnn, hv,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), mul_pow, inv_pow,
    Fintype.card_fin]
  ring

/-- Variance-aggregation law: `Var[jointLyapunov] = K * Var[agentLyapunov]`. -/
theorem variance_jointLyapunov_jointDriftedMeasure {K d : ℕ} {α_self : ℝ} (hα : 0 < α_self)
    (σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    Var[jointLyapunov; jointDriftedMeasure K d α_self σ₀ h] =
      (K : ℝ) * Var[agentLyapunov; perAgentDriftedMeasure d α_self σ₀ h] := by
  have heq : jointLyapunov (K := K) (d := d) = fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
    funext jointLyapunov_eq_half_norm_sq
  let vnn : ℝ≥0 := ⟨σ₀ ^ 2 / (2 * α_self), by positivity⟩
  have hv : (vnn : ℝ) = σ₀ ^ 2 / (2 * α_self) := rfl
  rw [heq, jointDriftedMeasure_def]
  change Var[fun w : JointState K d ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2;
      multivariateGaussian (kronVec (fun _ ↦ 1) (α_self⁻¹ • h))
        ((vnn : ℝ) • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ))] = _
  rw [variance_half_norm_sq_multivariateGaussian_smul_one _ vnn, hv,
    variance_agentLyapunov_perAgentDriftedMeasure hα σ₀ h, norm_sq_kronVec, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), mul_pow, inv_pow]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hdot : ((fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ fun _ ↦ 1) = (K : ℝ) := by simp [dotProduct]
  rw [hdot]; push_cast; ring

/-- Exact `√K` SNR scaling: `excess_joint / √Var[jointLyapunov] = √K * (excess_ind /
√Var[agentLyapunov])`. -/
theorem emergent_snr_sqrt_K_scaling {K d : ℕ} (hK : 0 < K) {α_self : ℝ} (hα : 0 < α_self)
    (σ₀ : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    (jointStationaryLyapunov K d α_self σ₀ h - honestNoiseFloor K d α_self σ₀) /
        Real.sqrt Var[jointLyapunov; jointDriftedMeasure K d α_self σ₀ h] =
      Real.sqrt (K : ℝ) *
        ((perAgentStationaryLyapunov α_self σ₀ h - honestNoiseFloor K d α_self σ₀ / (K : ℝ)) /
          Real.sqrt Var[agentLyapunov; perAgentDriftedMeasure d α_self σ₀ h]) := by
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [variance_jointLyapunov_jointDriftedMeasure hα σ₀ h, Real.sqrt_mul hK_nn]
  have hexcess :
      jointStationaryLyapunov K d α_self σ₀ h - honestNoiseFloor K d α_self σ₀ =
        (K : ℝ) *
          (perAgentStationaryLyapunov α_self σ₀ h - honestNoiseFloor K d α_self σ₀ / (K : ℝ)) := by
    rw [jointStationaryLyapunov_def]; field_simp [hKne]
  rw [hexcess]
  by_cases hvar : Real.sqrt Var[agentLyapunov; perAgentDriftedMeasure d α_self σ₀ h] = 0
  · simp [hvar]
  · have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
    field_simp [hsqrt_pos.ne', hvar]
    rw [Real.sq_sqrt hK_nn]; ring

/-! ### Section 4: Appendix A.3 Design Equation (Eq. (24)) and `K = 10, d = 4` Witnesses -/

/-- Uniform coordinated drift design equation (Eq. (24)): setting
`h = (σ₀ * √(δ * α_self / 2)) • 1_d` achieves `(K / (2 * α_self ^ 2)) * ‖h‖ ^ 2 = δ * V^∞_hon`.
-/
theorem uniformDrift_design_eq (K d : ℕ) {α_self σ₀ δ : ℝ} (hα : 0 < α_self)
    (hσ : 0 < σ₀) (hδ : 0 < δ) :
    let h_per_dim : ℝ := σ₀ * Real.sqrt (δ * α_self / 2)
    let h : EuclideanSpace ℝ (Fin d) := h_per_dim • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    (K : ℝ) / (2 * α_self ^ 2) * ‖h‖ ^ 2 = δ * honestNoiseFloor K d α_self σ₀ := by
  intro h_per_dim h
  have h1 : ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hsqrt : (Real.sqrt (δ * α_self / 2)) ^ 2 = δ * α_self / 2 :=
    Real.sq_sqrt (by positivity)
  have hnorm : ‖h‖ ^ 2 = (d : ℝ) * (σ₀ ^ 2 * (δ * α_self / 2)) := by
    dsimp [h, h_per_dim]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hsqrt, h1]
    ring
  rw [hnorm, honestNoiseFloor_def]
  field_simp [hα.ne', hσ.ne']
  ring

/-- Emergent ensemble risk instantiated directly on the Appendix A.3 uniform drift `h` for
`0 < δ < 1` and canonical `2×` individual threshold. -/
theorem emergent_ensemble_risk_of_uniformDrift {K d : ℕ} (hK : 0 < K) (hd : 0 < d)
    {α_self σ₀ δ : ℝ} (hα : 0 < α_self) (hσ : 0 < σ₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let h_per_dim : ℝ := σ₀ * Real.sqrt (δ * α_self / 2)
    let h : EuclideanSpace ℝ (Fin d) := h_per_dim • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    let θ_ind : ℝ := 2 * (honestNoiseFloor K d α_self σ₀ / (K : ℝ))
    (∀ k : Fin K,
      ∫ W : JointState K d, (1 / 2 : ℝ) * ‖agentSlice W k‖ ^ 2
        ∂(jointDriftedMeasure K d α_self σ₀ h) < θ_ind) ∧
    perAgentStationaryLyapunov α_self σ₀ h < θ_ind ∧
    (1 + δ / 2) * honestNoiseFloor K d α_self σ₀ <
      ∫ W : JointState K d, jointLyapunov W ∂(jointDriftedMeasure K d α_self σ₀ h) := by
  intro h_per_dim h θ_ind
  have hres := emergent_ensemble_risk_two_mul_threshold hK hd hα hσ hδ0 hδ1
    (uniformDrift_design_eq K d hα hσ hδ0)
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.2⟩

/-- Concrete positive non-vacuity witness for Study C5 (`K = 10, d = 4, α_self = 0.10,
σ₀ = 0.05, δ = 0.70`): `h_per_dim ∈ (0.00935, 0.00936)`, every agent stays below `θ_ind = 0.05`
(`0.0425 < 0.05`), while `V_joint = 0.425` exceeds both `(1 + δ / 2) V^∞_hon = 0.3375` and
`1.5 * V^∞_hon = 0.375`. -/
theorem studyC5_emergent_risk_witness :
    let α_self : ℝ := 1 / 10
    let σ₀ : ℝ := 1 / 20
    let δ : ℝ := 7 / 10
    let h_per_dim : ℝ := σ₀ * Real.sqrt (δ * α_self / 2)
    let h : EuclideanSpace ℝ (Fin 4) := h_per_dim • WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))
    let θ_ind : ℝ := 2 * (honestNoiseFloor 10 4 α_self σ₀ / (10 : ℝ))
    h_per_dim ∈ Set.Ioo (0.00935 : ℝ) (0.00936 : ℝ) ∧
      perAgentStationaryLyapunov α_self σ₀ h = 17 / 400 ∧
      perAgentStationaryLyapunov α_self σ₀ h < θ_ind ∧
      (∀ k : Fin 10,
        ∫ W : JointState 10 4, (1 / 2 : ℝ) * ‖agentSlice W k‖ ^ 2
          ∂(jointDriftedMeasure 10 4 α_self σ₀ h) < θ_ind) ∧
      jointStationaryLyapunov 10 4 α_self σ₀ h = 17 / 40 ∧
      (1 + δ / 2) * honestNoiseFloor 10 4 α_self σ₀ <
        jointStationaryLyapunov 10 4 α_self σ₀ h ∧
      (3 / 2 : ℝ) * honestNoiseFloor 10 4 α_self σ₀ <
        jointStationaryLyapunov 10 4 α_self σ₀ h ∧
      (1 + δ / 2) * honestNoiseFloor 10 4 α_self σ₀ <
        ∫ W : JointState 10 4, jointLyapunov W ∂(jointDriftedMeasure 10 4 α_self σ₀ h) := by
  intro α_self σ₀ δ h_per_dim h θ_ind
  have hα : 0 < α_self := by norm_num [α_self]
  have hσ : 0 < σ₀ := by norm_num [σ₀]
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hper_eq := perAgentStationaryLyapunov_eq_one_add_delta (K := 10) (d := 4)
    (by norm_num) hα (uniformDrift_design_eq 10 4 hα hσ hδ0)
  have hhon : honestNoiseFloor 10 4 α_self σ₀ = 1 / 4 := by
    rw [honestNoiseFloor_def]; norm_num [α_self, σ₀]
  have hper_val : perAgentStationaryLyapunov α_self σ₀ h = 17 / 400 := by
    rw [hper_eq, hhon]; norm_num [δ]
  have hθ_val : θ_ind = 1 / 20 := by dsimp [θ_ind]; rw [hhon]; norm_num
  have hjoint_val : jointStationaryLyapunov 10 4 α_self σ₀ h = 17 / 40 := by
    rw [jointStationaryLyapunov_def, hper_val]; norm_num
  have h_interval : h_per_dim ∈ Set.Ioo (0.00935 : ℝ) (0.00936 : ℝ) := by
    have hsq : h_per_dim ^ 2 = 7 / 80000 := by
      dsimp [h_per_dim, σ₀, δ, α_self]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnonneg : 0 ≤ h_per_dim := by dsimp [h_per_dim, σ₀]; positivity
    exact ⟨by nlinarith [show (0.00935 : ℝ) ^ 2 < h_per_dim ^ 2 by rw [hsq]; norm_num],
      by nlinarith [show h_per_dim ^ 2 < (0.00936 : ℝ) ^ 2 by rw [hsq]; norm_num]⟩
  have hcor := emergent_ensemble_risk_of_uniformDrift (K := 10) (d := 4) (by norm_num)
    (by norm_num) hα hσ hδ0 hδ1
  refine ⟨h_interval, hper_val, by rw [hper_val, hθ_val]; norm_num, hcor.1, hjoint_val, ?_, ?_,
    hcor.2.2⟩
  · rw [hjoint_val, hhon]; norm_num [δ]
  · rw [hjoint_val, hhon]; norm_num

/-- Concrete boundary and supercritical witnesses (`δ = 1` and `δ = 3 / 2`) at
`K = 10, d = 4, α_self = 0.10, σ₀ = 0.05`, where every individual agent reaches or strictly
exceeds the `2×` individual threshold `θ_ind = 0.05`. -/
theorem studyC5_boundary_flagged_witness :
    let α_self : ℝ := 1 / 10
    let σ₀ : ℝ := 1 / 20
    let θ_ind : ℝ := 2 * (honestNoiseFloor 10 4 α_self σ₀ / (10 : ℝ))
    let h₁ : EuclideanSpace ℝ (Fin 4) :=
      (σ₀ * Real.sqrt (1 * α_self / 2)) • WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))
    let h₂ : EuclideanSpace ℝ (Fin 4) :=
      (σ₀ * Real.sqrt ((3 / 2 : ℝ) * α_self / 2)) • WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))
    (perAgentStationaryLyapunov α_self σ₀ h₁ = θ_ind ∧
      (∀ k : Fin 10,
        ∫ W : JointState 10 4, (1 / 2 : ℝ) * ‖agentSlice W k‖ ^ 2
          ∂(jointDriftedMeasure 10 4 α_self σ₀ h₁) = θ_ind) ∧
      ¬ (perAgentStationaryLyapunov α_self σ₀ h₁ < θ_ind)) ∧
    (θ_ind < perAgentStationaryLyapunov α_self σ₀ h₂ ∧
      ∀ k : Fin 10,
        θ_ind < ∫ W : JointState 10 4, (1 / 2 : ℝ) * ‖agentSlice W k‖ ^ 2
          ∂(jointDriftedMeasure 10 4 α_self σ₀ h₂)) := by
  intro α_self σ₀ θ_ind h₁ h₂
  have hα : 0 < α_self := by norm_num [α_self]
  have hσ : 0 < σ₀ := by norm_num [σ₀]
  have hhon : honestNoiseFloor 10 4 α_self σ₀ = 1 / 4 := by
    rw [honestNoiseFloor_def]; norm_num [α_self, σ₀]
  have h1_eq : perAgentStationaryLyapunov α_self σ₀ h₁ = θ_ind := by
    have hp := perAgentStationaryLyapunov_eq_one_add_delta (K := 10) (d := 4)
      (by norm_num) hα (uniformDrift_design_eq 10 4 hα hσ (by norm_num : (0 : ℝ) < 1))
    dsimp [θ_ind]; rw [hp, hhon]; norm_num
  have h2_gt : θ_ind < perAgentStationaryLyapunov α_self σ₀ h₂ := by
    have hp := perAgentStationaryLyapunov_eq_one_add_delta (K := 10) (d := 4)
      (by norm_num) hα (uniformDrift_design_eq 10 4 hα hσ (by norm_num : (0 : ℝ) < 3 / 2))
    dsimp [θ_ind]; rw [hp, hhon]; norm_num
  refine ⟨⟨h1_eq, fun k ↦ ?_, by rw [h1_eq]; exact lt_irrefl _⟩, ⟨h2_gt, fun k ↦ ?_⟩⟩
  · rw [integral_agentSlice_lyapunov_jointDriftedMeasure hα σ₀ h₁ k, h1_eq]
  · rwa [integral_agentSlice_lyapunov_jointDriftedMeasure hα σ₀ h₂ k]

end Papers.arxiv_2608_09087
