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

public import PaperLib.Probability.Diffusion.MultivariateOUErgodic
public import PaperLib.Probability.Diffusion.MultivariateOULaw
public import PaperLib.Probability.Diffusion.MultivariateOUStability
public import Papers.arxiv_2608_09087.EmergentRisk
public import Papers.arxiv_2608_09087.TopologyOrdering
public import TauCeti.Probability.Distributions.Gaussian.Density
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Moments.Covariance

/-!
# Well-Posedness, Joint Lyapunov Stability, Noise Floor, and Ergodic Convergence

This module formalizes Proposition 2.4 (Section 2.3), Theorems 3.7, 3.8, and 3.10 (Section 3),
Appendix A.2 (Eq. (27)), and the associated sharp discrepancy disproofs for `arXiv:2608.09087v1`
under standard Lean axioms:

1. **Well-posedness (Proposition 2.4)**: Markov and Feller path-law family `coupledPathLaw`,
   pathwise adapted continuous solution `coupledPathwiseSol`, global existence and uniqueness of
   solutions to the coupled `jointDrift` and per-agent `agentDrift` integral equations, cocycle
   property, and canonical Wiener family instantiation.
2. **Stability theorem (Theorem 3.7)**: Bochner integrability of `jointLyapunov` and
   `coupledGenerator ... jointLyapunov` under `coupledStationaryMeasure`, proof of the stationary
   generator identity `∫ L V dπ = 0`, the full Foster–Lyapunov + stationary moment bound
   `E_π[V] ≤ β / α_eff`, and an explicit `K = 5` counterexample refuting the paper's `4 * ε₀`
   denominator in Eq. (16).
3. **Noise floor & Fokker–Planck (Theorem 3.8, Eq. (27))**: decoupled coordinatewise
   1D OU equations and mutual coordinate independence, stationary `K`-agent product and `Kd`-fold
   Gaussian factorizations, exact expectation `E_π[V] = honestNoiseFloor K d α_self σ₀`, and
   both the 1D and `Kd`-dimensional stationary Gaussian Fokker–Planck PDE identities.
4. **Almost-sure ergodic and exponential convergence (Theorem 3.10)**: time-ergodic a.s.
   convergence under both `coupledPathLaw` and arbitrary `IsIndepBrownian` driving processes,
   repaired kernel and pathwise exponential moment convergence, an explicit counterexample refuting
   the paper's `(V(w₀) - E_π[V])⁺` factor in Eq. (19), the exact meta-parameter
   perturbation sensitivity `Δ(L V)` for Study C4, and a joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2608_09087

open MeasureTheory Filter Matrix ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace NNReal Topology

/-! ### Section 1: Well-Posedness of the Coupled K-Agent SDE (Proposition 2.4) -/

/-- Canonical continuous-path law family of the coupled `K`-agent Ornstein–Uhlenbeck system on
`C(ℝ≥0, JointState K d)`. -/
@[nolint defsWithUnderscore]
noncomputable def coupledPathLaw {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) : Measure C(ℝ≥0, JointState K d) :=
  multivariateOUPathLaw (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ w₀

/-- Definitional expansion of `coupledPathLaw`. -/
theorem coupledPathLaw_def {K : ℕ} (d : ℕ) (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (w₀ : JointState K d) :
    coupledPathLaw d α_self γ A Φ σ₀ w₀ =
      multivariateOUPathLaw (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ w₀ := by
  rfl

/-- `coupledPathLaw` is a probability measure on `C(ℝ≥0, JointState K d)`. -/
instance instIsProbabilityMeasureCoupledPathLaw {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) : IsProbabilityMeasure (coupledPathLaw d α_self γ A Φ σ₀ w₀) := by
  rw [coupledPathLaw_def]; infer_instance

/-- Pathwise strong solution `W_t(ω)` of the coupled `K`-agent SDE driven by `K * d` Brownian
coordinates `B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def coupledPathwiseSol {Ω : Type*} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) (B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : JointState K d :=
  multivariateOUPathwise (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ w₀ B t ω

/-- Definitional expansion of `coupledPathwiseSol`. -/
theorem coupledPathwiseSol_def {Ω : Type*} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) (B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ) :
    coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B =
      multivariateOUPathwise (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ w₀ B := by
  rfl

/-- Pointwise evaluation of `coupledPathwiseSol`. -/
theorem coupledPathwiseSol_apply {Ω : Type*} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) (B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω =
      multivariateOUPathwise (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ w₀ B t ω :=
  by rw [coupledPathwiseSol_def]

/-- Initial value of `coupledPathwiseSol` at `t = 0`. -/
@[simp] theorem coupledPathwiseSol_zero {Ω : Type*} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) (B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B 0 ω = w₀ :=
  multivariateOUPathwise_zero _ _ σ₀ w₀ B ω

/-- Sample paths of `coupledPathwiseSol` are continuous when driving paths are continuous. -/
theorem continuous_coupledPathwiseSol {Ω : Type*} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ p, Continuous (fun t ↦ B p t ω)) :
    Continuous (fun t : ℝ≥0 ↦ coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω) :=
  continuous_multivariateOUPathwise _ _ σ₀ w₀ hcont

/-- Filtration adaptedness of `coupledPathwiseSol`. -/
theorem stronglyAdapted_coupledPathwiseSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ}
    (hadp : ∀ p, StronglyAdapted ℱ (B p))
    (hcont : ∀ ω p, Continuous (fun t ↦ B p t ω)) :
    StronglyAdapted ℱ (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B) :=
  stronglyAdapted_multivariateOUPathwise _ _ σ₀ w₀ hadp hcont

/-- Global pathwise integral equation for `coupledPathwiseSol` expressed directly via
`jointDrift`. -/
theorem coupledPathwiseSol_eq_integral {Ω : Type*} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ p, Continuous (fun t ↦ B p t ω)) (t : ℝ≥0) :
    coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω =
      w₀ + (∫ s in (0 : ℝ)..(t : ℝ),
        jointDrift α_self γ A Φ (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B s.toNNReal ω)) +
        σ₀ • (WithLp.toLp 2 fun p ↦ B p t ω - B p 0 ω) := by
  rw [coupledPathwiseSol_apply, multivariateOUPathwise_eq_integral _ _ σ₀ w₀ hcont t]
  simp_rw [coupledPathwiseSol_apply, jointDrift_eq_affine]

/-- Per-agent coordinate slice integral equation matching Eqs. (2)–(5). -/
theorem agentSlice_coupledPathwiseSol_eq_integral {Ω : Type*} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ p, Continuous (fun t ↦ B p t ω)) (t : ℝ≥0) (k : Fin K) :
    agentSlice (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω) k =
      agentSlice w₀ k + (∫ s in (0 : ℝ)..(t : ℝ),
        agentDrift α_self γ A Φ (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B s.toNNReal ω) k) +
        σ₀ • (WithLp.toLp 2 fun i ↦ B (k, i) t ω - B (k, i) 0 ω) := by
  let proj : JointState K d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun w ↦ agentSlice w k
      map_add' := fun w v ↦ agentSlice_add w v k
      map_smul' := fun c w ↦ agentSlice_smul c w k
      cont := by
        have h : (fun w : JointState K d ↦ agentSlice w k) =
            fun w ↦ WithLp.toLp 2 (fun i ↦ w.ofLp (k, i)) := funext fun w ↦ agentSlice_def w k
        rw [h]
        exact (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (k, i)) }
  have hc : Continuous (fun s : ℝ ↦
      jointDrift α_self γ A Φ (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B s.toNNReal ω)) := by
    have hc_path := (continuous_coupledPathwiseSol d α_self γ A Φ σ₀ w₀ hcont).comp
      continuous_real_toNNReal
    obtain ⟨L, hL⟩ := exists_lipschitzWith_jointDrift (K := K) (d := d) α_self γ A Φ
    exact hL.continuous.comp hc_path
  have hint := hc.intervalIntegrable (μ := volume) 0 (t : ℝ)
  have heq := congr_arg (fun w ↦ proj w)
    (coupledPathwiseSol_eq_integral d α_self γ A Φ σ₀ w₀ hcont t)
  simp only [map_add, map_smul] at heq
  rw [← proj.intervalIntegral_comp_comm hint] at heq
  change agentSlice (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω) k = _ at heq
  rw [heq]; congr 1
  · congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ agentSlice_jointDrift _ _ _ _ _ _
  · congr 1; ext i; simp [proj, agentSlice_apply]

/-- Global pathwise existence and uniqueness for the coupled `jointDrift` integral equation. -/
theorem existsUnique_continuous_coupled_integral_eq {Ω : Type*} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ p, Continuous (fun t ↦ B p t ω)) :
    ∃! Y : ℝ≥0 → JointState K d, Continuous Y ∧
      ∀ t : ℝ≥0, Y t = w₀ + (∫ s in (0 : ℝ)..(t : ℝ), jointDrift α_self γ A Φ (Y s.toNNReal)) +
        σ₀ • (WithLp.toLp 2 fun p ↦ B p t ω - B p 0 ω) := by
  have heq : (fun Y : ℝ≥0 → JointState K d ↦ Continuous Y ∧
      ∀ t : ℝ≥0, Y t = w₀ + (∫ s in (0 : ℝ)..(t : ℝ), jointDrift α_self γ A Φ (Y s.toNNReal)) +
        σ₀ • (WithLp.toLp 2 fun p ↦ B p t ω - B p 0 ω)) =
      (fun Y : ℝ≥0 → JointState K d ↦ Continuous Y ∧
        ∀ t : ℝ≥0, Y t = w₀ + (∫ s in (0 : ℝ)..(t : ℝ),
          (-(jointDriftMatrix d α_self γ A).toEuclideanLin (Y s.toNNReal) +
            jointForcing γ A Φ)) +
          σ₀ • (WithLp.toLp 2 fun p ↦ B p t ω - B p 0 ω)) := by
    funext Y; congr 1; simp_rw [jointDrift_eq_affine]
  rw [heq]
  exact existsUnique_continuous_multivariateOU_integral_eq _ _ σ₀ w₀ hcont

/-- Time-shift cocycle identity for `coupledPathwiseSol`. -/
theorem coupledPathwiseSol_add {Ω : Type*} {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w₀ : JointState K d) {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ p, Continuous (fun t ↦ B p t ω)) (s r : ℝ≥0) :
    coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B (s + r) ω =
      coupledPathwiseSol d α_self γ A Φ σ₀ (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B s ω)
        (fun p u ω' ↦ B p (s + u) ω' - B p s ω') r ω :=
  multivariateOUPathwise_add _ _ σ₀ w₀ hcont s r

/-- **Proposition 2.4 (path-law family and arbitrary filtered Brownian solution)**:
`jointDrift` satisfies global Lipschitz and linear-growth bounds, `coupledPathLaw` is a Markov
and Feller continuous-path law family with transition marginals `coupledKernel`, and for every
filtered independent Brownian family `(ℱ, B)` with continuous paths, `coupledPathwiseSol` is the
unique continuous strong adapted solution with law `coupledPathLaw` and marginals `coupledKernel`.
-/
theorem prop_wellposed {K d : ℕ} {α_self γ Φ_max : ℝ} (hα : 0 ≤ α_self) (hγ : 0 ≤ γ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max) (σ₀ : ℝ) :
    (∃ L : NNReal, LipschitzWith L (jointDrift α_self γ A Φ)) ∧
    (∀ (w : JointState K d) (k : Fin K),
      ‖agentDrift α_self γ A Φ w k‖ ≤ (α_self + γ) * ‖w‖ + γ * Φ_max) ∧
    (∃ C > 0, ∀ w : JointState K d, ‖jointDrift α_self γ A Φ w‖ ≤ C * (1 + ‖w‖)) ∧
    IsMarkovPathLawFamily (coupledPathLaw d α_self γ A Φ σ₀) ∧
    IsFellerPathLawFamily (coupledPathLaw d α_self γ A Φ σ₀) ∧
    (∀ (w₀ : JointState K d) (t : ℝ≥0),
      HasLaw (fun γp : C(ℝ≥0, JointState K d) ↦ γp t)
        (coupledKernel d α_self γ A Φ σ₀ t w₀) (coupledPathLaw d α_self γ A Φ σ₀ w₀)) ∧
    (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) {P : Measure Ω}
      {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ},
      IsIndepBrownian B P → (∀ p, StronglyAdapted ℱ (B p)) →
      (∀ ω p, Continuous (fun t ↦ B p t ω)) →
      ∀ w₀ : JointState K d,
        StronglyAdapted ℱ (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B) ∧
        (∀ ω, coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B 0 ω = w₀) ∧
        (∀ ω, Continuous (fun t ↦ coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω)) ∧
        (∀ ω, ∃! Y : ℝ≥0 → JointState K d, Continuous Y ∧
          ∀ t : ℝ≥0, Y t = w₀ + (∫ s in (0 : ℝ)..(t : ℝ), jointDrift α_self γ A Φ (Y s.toNNReal)) +
            σ₀ • (WithLp.toLp 2 fun p ↦ B p t ω - B p 0 ω)) ∧
        (∀ ω t k, agentSlice (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω) k =
          agentSlice w₀ k + (∫ s in (0 : ℝ)..(t : ℝ),
            agentDrift α_self γ A Φ (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B s.toNNReal ω) k) +
            σ₀ • (WithLp.toLp 2 fun i ↦ B (k, i) t ω - B (k, i) 0 ω)) ∧
        (∃ X : Ω → C(ℝ≥0, JointState K d),
          HasLaw X (coupledPathLaw d α_self γ A Φ σ₀ w₀) P ∧
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
            coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω = X ω t) ∧
        (∀ t : ℝ≥0, HasLaw (fun ω ↦ coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω)
          (coupledKernel d α_self γ A Φ σ₀ t w₀) P)) := by
  refine ⟨exists_lipschitzWith_jointDrift α_self γ A Φ,
    fun w k ↦ norm_agentDrift_le hα hγ hA hΦ w k,
    exists_linear_growth_jointDrift α_self γ A Φ,
    isMarkovPathLawFamily_multivariateOUPathLaw _ _ σ₀,
    isFellerPathLawFamily_multivariateOUPathLaw _ _ σ₀,
    fun w₀ t ↦ ?_, ?_⟩
  · rw [coupledKernel_def, coupledPathLaw_def]
    exact hasLaw_eval_multivariateOUPathLaw (jointDriftMatrix d α_self γ A)
      (jointForcing γ A Φ) σ₀ w₀ t
  · intro Ω mΩ ℱ P B hB hadp hcont w₀
    refine ⟨stronglyAdapted_coupledPathwiseSol d α_self γ A Φ σ₀ w₀ hadp hcont,
      fun ω ↦ coupledPathwiseSol_zero d α_self γ A Φ σ₀ w₀ B ω,
      fun ω ↦ continuous_coupledPathwiseSol d α_self γ A Φ σ₀ w₀ (hcont ω),
      fun ω ↦ existsUnique_continuous_coupled_integral_eq d α_self γ A Φ σ₀ w₀ (hcont ω),
      fun ω t k ↦ agentSlice_coupledPathwiseSol_eq_integral d α_self γ A Φ σ₀ w₀ (hcont ω) t k,
      ?_, fun t ↦ ?_⟩
    · rw [coupledPathLaw_def]
      simpa only [coupledPathwiseSol_def] using
        hB.exists_path_hasLaw_multivariateOUPathLaw (jointDriftMatrix d α_self γ A)
          (jointForcing γ A Φ) σ₀ w₀
    · rw [coupledKernel_def]
      simpa only [coupledPathwiseSol_def] using
        hB.hasLaw_multivariateOUPathwise (jointDriftMatrix d α_self γ A)
          (jointForcing γ A Φ) σ₀ w₀ t

/-- Canonical Wiener-space instantiation of Proposition 2.4 with natural filtration
`Filtration.natural`, verifying all filtration, continuity, and independence hypotheses jointly. -/
theorem prop_wellposed_canonical (K d : ℕ) (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (w₀ : JointState K d) :
    let Ω := (Fin K × Fin d) → C(ℝ≥0, ℝ)
    let P := canonicalWienerFamilyMeasure (Fin K × Fin d)
    let B := canonicalWienerFamilyProcess (Fin K × Fin d)
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
      Filtration.natural (β := fun _ ↦ (Fin K × Fin d) → ℝ) (fun t ω p ↦ B p t ω) (fun t ↦ by
        have hsub : (fun ω p ↦ B p t ω) = fun ω p ↦ ω p t := by
          ext ω p; exact canonicalWienerFamilyProcess_apply _ p t ω
        rw [hsub]
        exact (measurable_pi_iff.mpr fun p ↦
          (ContinuousEvalConst.continuous_eval_const t).measurable.comp
            (measurable_pi_apply p)).stronglyMeasurable)
    IsIndepBrownian B P ∧
      StronglyAdapted ℱ (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B) ∧
      (∀ ω, ∃! Y : ℝ≥0 → JointState K d, Continuous Y ∧
        ∀ t : ℝ≥0, Y t = w₀ + (∫ s in (0 : ℝ)..(t : ℝ), jointDrift α_self γ A Φ (Y s.toNNReal)) +
          σ₀ • (WithLp.toLp 2 fun p ↦ B p t ω - B p 0 ω)) ∧
      (∀ t : ℝ≥0, HasLaw (fun ω ↦ coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t ω)
        (coupledKernel d α_self γ A Φ σ₀ t w₀) P) := by
  intro Ω P B ℱ
  have hB := isIndepBrownian_canonicalWienerFamilyProcess (Fin K × Fin d)
  have hcont : ∀ ω p, Continuous (fun t ↦ B p t ω) := fun ω p ↦ by
    simp only [B, canonicalWienerFamilyProcess_apply]; exact (ω p).continuous
  have hadp : ∀ p, StronglyAdapted ℱ (B p) := fun p t ↦ by
    have hum : ∀ s : ℝ≥0, StronglyMeasurable (fun (ω : Ω) (q : Fin K × Fin d) ↦ B q s ω) := by
      intro s
      have hsub : (fun (ω : Ω) (q : Fin K × Fin d) ↦ B q s ω) = fun ω q ↦ ω q s := by
        ext ω q; exact canonicalWienerFamilyProcess_apply _ q s ω
      rw [hsub]
      exact (measurable_pi_iff.mpr fun q ↦
        (ContinuousEvalConst.continuous_eval_const s).measurable.comp
          (measurable_pi_apply q)).stronglyMeasurable
    have hst : StronglyMeasurable[ℱ t] (fun ω (q : Fin K × Fin d) ↦ B q t ω) :=
      Filtration.stronglyAdapted_natural hum t
    exact (continuous_apply p).comp_stronglyMeasurable hst
  refine ⟨hB, stronglyAdapted_coupledPathwiseSol d α_self γ A Φ σ₀ w₀ hadp hcont,
    fun ω ↦ existsUnique_continuous_coupled_integral_eq d α_self γ A Φ σ₀ w₀ (hcont ω),
    fun t ↦ ?_⟩
  rw [coupledKernel_def]
  simpa only [coupledPathwiseSol_def] using
    hB.hasLaw_multivariateOUPathwise (jointDriftMatrix d α_self γ A)
      (jointForcing γ A Φ) σ₀ w₀ t

/-! ### Section 2: Joint Lyapunov Stability Theorem (Theorem 3.7) -/

/-- The joint quadratic Lyapunov function `jointLyapunov` is Bochner integrable under any
Gaussian probability measure on `JointState K d`, in particular `coupledStationaryMeasure`. -/
theorem integrable_jointLyapunov_of_isGaussian {K d : ℕ} (μ : Measure (JointState K d))
    [IsGaussian μ] : Integrable (jointLyapunov (K := K) (d := d)) μ := by
  have hmem : MemLp (id : JointState K d → JointState K d) 2 μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).memLp_two
  have hsq : Integrable (fun w : JointState K d ↦ ‖w‖ ^ 2) μ := hmem.norm.integrable_sq
  have heq : (jointLyapunov (K := K) (d := d)) = fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
    funext jointLyapunov_eq_half_norm_sq
  rw [heq]
  exact hsq.const_mul (1 / 2 : ℝ)

private lemma coupledGenerator_jointLyapunov_eq_inner_drift {K d : ℕ} (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (w : JointState K d) :
    coupledGenerator α_self γ A Φ σ₀ jointLyapunov w =
      -⟪(jointDriftMatrix d α_self γ A).toEuclideanLin w, w⟫_ℝ +
        ⟪jointForcing γ A Φ, w⟫_ℝ + (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 := by
  rw [coupledGenerator_eq_sum_coordPartial]
  simp only [coordPartial_jointLyapunov, coordPartial_coordPartial_jointLyapunov, ↓reduceIte,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Finset.sum_add_distrib]
  have hsum_inner :
      (∑ k : Fin K, ∑ i : Fin d, (agentDrift α_self γ A Φ w k).ofLp i * w.ofLp (k, i)) =
        ⟪jointDrift α_self γ A Φ w, w⟫_ℝ := by
    rw [inner_eq_sum_agentSlice]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [agentSlice_jointDrift, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hsum_inner, jointDrift_eq_affine, inner_add_left, inner_neg_left]
  ring

/-- Bochner integrability of `coupledGenerator α_self γ A Φ σ₀ jointLyapunov` under any
Gaussian probability measure on `JointState K d`. -/
theorem integrable_coupledGenerator_jointLyapunov_of_isGaussian {K d : ℕ}
    (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ)
    (μ : Measure (JointState K d)) [IsGaussian μ] :
    Integrable (coupledGenerator α_self γ A Φ σ₀ jointLyapunov) μ := by
  have hmem : MemLp (id : JointState K d → JointState K d) 2 μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).memLp_two
  let M := jointDriftMatrix d α_self γ A
  have hquad_int : Integrable (fun w : JointState K d ↦ ⟪M.toEuclideanLin w, w⟫_ℝ) μ := by
    have hcont : Continuous (fun w : JointState K d ↦ ⟪M.toEuclideanLin w, w⟫_ℝ) :=
      (M.toEuclideanLin.continuous_of_finiteDimensional).inner continuous_id
    have hbd : ∀ w : JointState K d, ‖⟪M.toEuclideanLin w, w⟫_ℝ‖ ≤
        ‖(toEuclideanCLM (𝕜 := ℝ) M)‖ * ‖w‖ ^ 2 := fun w ↦ by
      rw [Real.norm_eq_abs, ← toEuclideanCLM_apply]
      calc |⟪(toEuclideanCLM (𝕜 := ℝ) M) w, w⟫_ℝ|
          ≤ ‖(toEuclideanCLM (𝕜 := ℝ) M) w‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖(toEuclideanCLM (𝕜 := ℝ) M)‖ * ‖w‖) * ‖w‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖(toEuclideanCLM (𝕜 := ℝ) M)‖ * ‖w‖ ^ 2 := by ring
    exact (hmem.norm.integrable_sq.const_mul ‖(toEuclideanCLM (𝕜 := ℝ) M)‖).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall hbd)
  have hlin_int : Integrable (fun w : JointState K d ↦ ⟪jointForcing γ A Φ, w⟫_ℝ) μ :=
    ((innerSL ℝ (jointForcing γ A Φ)).integrable_comp (hmem.integrable one_le_two))
  have heq : coupledGenerator α_self γ A Φ σ₀ jointLyapunov =
      fun w ↦ -⟪M.toEuclideanLin w, w⟫_ℝ + ⟪jointForcing γ A Φ, w⟫_ℝ +
        (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 :=
    funext (coupledGenerator_jointLyapunov_eq_inner_drift α_self γ A Φ σ₀)
  rw [heq]
  exact ((hquad_int.neg).add hlin_int).add (integrable_const _)

/-- Exact equilibrium identity `E_π[L V(W)] = 0` for the joint quadratic Lyapunov function under
the stationary OU measure `coupledStationaryMeasure`, whenever `-jointDriftMatrix d α_self γ A`
is Hurwitz stable. -/
theorem integral_coupledGenerator_jointLyapunov_eq_zero {K d : ℕ} {α_self γ : ℝ}
    {A : Matrix (Fin K) (Fin K) ℝ} (hM : (-jointDriftMatrix d α_self γ A).IsHurwitzStable)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    ∫ w, coupledGenerator α_self γ A Φ σ₀ jointLyapunov w
        ∂(coupledStationaryMeasure d α_self γ A Φ σ₀) = 0 := by
  let M := jointDriftMatrix d α_self γ A
  let b := jointForcing γ A Φ
  let π := coupledStationaryMeasure d α_self γ A Φ σ₀
  let μ_inf := multivariateOUStationaryMean M b
  have hπ_gauss : IsGaussian π := by
    dsimp [π]; rw [coupledStationaryMeasure_def, multivariateOUStationaryMeasure_def]
    infer_instance
  have hmem : MemLp (id : JointState K d → JointState K d) 2 π :=
    (IsGaussian.hasGaussianLaw_id (μ := π)).memLp_two
  have hmean : ∫ y, y ∂π = μ_inf := by
    dsimp [π, μ_inf]; rw [coupledStationaryMeasure_def, integral_id_multivariateOUStationaryMeasure]
  have hcov : TauCeti.covMatrix π = multivariateOUStationaryCov M σ₀ := by
    dsimp [π]; rw [coupledStationaryMeasure_def, covMatrix_multivariateOUStationaryMeasure]
  have hMb : M.toEuclideanLin μ_inf = b := toEuclideanLin_multivariateOUStationaryMean hM b
  have hcov_trace : (M * multivariateOUStationaryCov M σ₀).trace =
      (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 := by
    let S_inf := multivariateOUStationaryCov M σ₀
    have hlyap := mul_multivariateOUStationaryCov_add_mul_transpose hM σ₀
    have hsymm : S_infᵀ = S_inf := isSymm_multivariateOUStationaryCov M σ₀
    have htr_sym : (S_inf * Mᵀ).trace = (M * S_inf).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, hsymm, Matrix.transpose_transpose]
    have htr_sum : (M * S_inf + S_inf * Mᵀ).trace = 2 * (M * S_inf).trace := by
      rw [Matrix.trace_add, htr_sym]; ring
    have htr_rhs : (σ₀ ^ 2 • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)).trace =
        (K : ℝ) * (d : ℝ) * σ₀ ^ 2 := by
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]
      push_cast; ring
    have h2 : 2 * (M * S_inf).trace = (K : ℝ) * (d : ℝ) * σ₀ ^ 2 := by
      rw [← htr_sum, hlyap, htr_rhs]
    linarith
  have hquad_sub : ∫ w, ⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ ∂π =
      (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 := by
    have h1 := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix π hmem M
    rwa [hmean, hcov, hcov_trace] at h1
  have hquad_int : Integrable (fun w : JointState K d ↦
      ⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ) π := by
    have hcont : Continuous (fun w : JointState K d ↦
        ⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ) :=
      (M.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)).inner (continuous_id.sub continuous_const)
    have hbd : ∀ w : JointState K d, ‖⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ‖ ≤
        ‖toEuclideanCLM (𝕜 := ℝ) M‖ * ‖w - μ_inf‖ ^ 2 := fun w ↦ by
      rw [Real.norm_eq_abs, ← toEuclideanCLM_apply]
      calc |⟪(toEuclideanCLM (𝕜 := ℝ) M) (w - μ_inf), w - μ_inf⟫_ℝ|
          ≤ ‖(toEuclideanCLM (𝕜 := ℝ) M) (w - μ_inf)‖ * ‖w - μ_inf‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖(toEuclideanCLM (𝕜 := ℝ) M)‖ * ‖w - μ_inf‖) * ‖w - μ_inf‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖(toEuclideanCLM (𝕜 := ℝ) M)‖ * ‖w - μ_inf‖ ^ 2 := by ring
    exact ((hmem.sub (memLp_const μ_inf)).norm.integrable_sq.const_mul _).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall hbd)
  have hcross_int : Integrable (fun w : JointState K d ↦ ⟪M.toEuclideanLin (w - μ_inf), μ_inf⟫_ℝ)
      π := by
    let L : JointState K d →L[ℝ] ℝ := (innerSL ℝ μ_inf).comp (toEuclideanCLM (𝕜 := ℝ) M)
    have heq : (fun w : JointState K d ↦ ⟪M.toEuclideanLin (w - μ_inf), μ_inf⟫_ℝ) =
        fun w ↦ L (w - μ_inf) := funext fun w ↦ by
      simp [L, toEuclideanCLM_apply, real_inner_comm]
    rw [heq]
    exact L.integrable_comp ((hmem.integrable one_le_two).sub (integrable_const μ_inf))
  have hcross_zero : ∫ w, ⟪M.toEuclideanLin (w - μ_inf), μ_inf⟫_ℝ ∂π = 0 := by
    let L : JointState K d →L[ℝ] ℝ := (innerSL ℝ μ_inf).comp (toEuclideanCLM (𝕜 := ℝ) M)
    have heq : (fun w : JointState K d ↦ ⟪M.toEuclideanLin (w - μ_inf), μ_inf⟫_ℝ) =
        fun w ↦ L (w - μ_inf) := funext fun w ↦ by
      simp [L, toEuclideanCLM_apply, real_inner_comm]
    have hid_int : Integrable (fun w : JointState K d ↦ w) π := hmem.integrable one_le_two
    rw [heq]
    simp_rw [map_sub]
    rw [integral_sub (L.integrable_comp hid_int) (integrable_const (L μ_inf)),
      L.integral_comp_comm hid_int, hmean, integral_const, probReal_univ,
      one_smul, sub_self]
  have hpt (w : JointState K d) : coupledGenerator α_self γ A Φ σ₀ jointLyapunov w =
      -⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ - ⟪M.toEuclideanLin (w - μ_inf), μ_inf⟫_ℝ +
        (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 := by
    rw [coupledGenerator_jointLyapunov_eq_inner_drift]
    change -⟪M.toEuclideanLin w, w⟫_ℝ + ⟪b, w⟫_ℝ + (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 = _
    rw [← hMb]
    have h1 : ⟪M.toEuclideanLin w, w⟫_ℝ - ⟪M.toEuclideanLin μ_inf, w⟫_ℝ =
        ⟪M.toEuclideanLin (w - μ_inf), w⟫_ℝ := by
      rw [map_sub, inner_sub_left]
    have h2 : ⟪M.toEuclideanLin (w - μ_inf), w⟫_ℝ =
        ⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ +
          ⟪M.toEuclideanLin (w - μ_inf), μ_inf⟫_ℝ := by
      rw [← inner_add_right, sub_add_cancel]
    linarith
  have heq_fn : coupledGenerator α_self γ A Φ σ₀ jointLyapunov =
      fun w ↦ (-⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ -
        ⟪M.toEuclideanLin (w - μ_inf), μ_inf⟫_ℝ) +
        (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 :=
    funext hpt
  have hdiff_int : Integrable (fun w : JointState K d ↦
      -⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ -
        ⟪M.toEuclideanLin (w - μ_inf), μ_inf⟫_ℝ) π :=
    hquad_int.neg.sub hcross_int
  change ∫ w, coupledGenerator α_self γ A Φ σ₀ jointLyapunov w ∂π = 0
  rw [heq_fn, integral_add hdiff_int (integrable_const _)]
  have hneg_quad : Integrable
      (fun w : JointState K d ↦ -⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ) π :=
    hquad_int.neg
  have hsub_int : ∫ w, (-⟪M.toEuclideanLin (w - μ_inf), w - μ_inf⟫_ℝ -
      ⟪M.toEuclideanLin (w - μ_inf), μ_inf⟫_ℝ) ∂π =
      -(1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 := by
    rw [integral_sub hneg_quad hcross_int, integral_neg, hquad_sub, hcross_zero]
    ring
  rw [hsub_int, integral_const, probReal_univ, one_smul]
  ring

/-- **Theorem 3.7 (Joint Lyapunov stability — sufficient certificate)**:
when `0 ≤ γ < gammaCert α_self A` and `0 < ε₀ < 2 * (α_self + γ * minSymEigenvalue A)`,
`α_eff = lyapunovEffectiveRate α_self γ A ε₀ > 0`,
`β = lyapunovDriftConstant K d γ Φ_max σ₀ ε₀ > 0`,
the Foster–Lyapunov bound `L V(W) ≤ -α_eff V(W) + β` holds everywhere, `coupledStationaryMeasure`
is the unique stationary probability distribution, `E_π[L V(W)] = 0`, and
`E_π[V(W)] ≤ β / α_eff`. -/
theorem thm_stability {K d : ℕ} (hK : 0 < K) (hd : 0 < d) {α_self γ Φ_max σ₀ ε₀ : ℝ}
    (hα : 0 < α_self) (hσ : 0 < σ₀) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) {Φ : EuclideanSpace ℝ (Fin d)} (hΦ : ‖Φ‖ ≤ Φ_max)
    (hcert : γ < gammaCert α_self A) (hε₀ : 0 < ε₀)
    (hε_lt : ε₀ < 2 * (α_self + γ * minSymEigenvalue A)) :
    let α_eff := lyapunovEffectiveRate α_self γ A ε₀
    let β := lyapunovDriftConstant K d γ Φ_max σ₀ ε₀
    let π := coupledStationaryMeasure d α_self γ A Φ σ₀
    0 < α_eff ∧ 0 < β ∧
      (∀ w : JointState K d,
        coupledGenerator α_self γ A Φ σ₀ jointLyapunov w ≤ -α_eff * jointLyapunov w + β) ∧
      (-jointDriftMatrix d α_self γ A).IsHurwitzStable ∧
      (∀ t : ℝ, 0 ≤ t → (coupledKernel d α_self γ A Φ σ₀ t).Invariant π) ∧
      (∀ t : ℝ, 0 < t → ∃! ν : Measure (JointState K d),
        IsProbabilityMeasure ν ∧ (coupledKernel d α_self γ A Φ σ₀ t).Invariant ν) ∧
      (∀ t : ℝ, 0 < t → ∀ ν : Measure (JointState K d), IsProbabilityMeasure ν →
        (coupledKernel d α_self γ A Φ σ₀ t).Invariant ν → ν = π) ∧
      Integrable (jointLyapunov (K := K) (d := d)) π ∧
      Integrable (coupledGenerator α_self γ A Φ σ₀ jointLyapunov) π ∧
      ∫ w, coupledGenerator α_self γ A Φ σ₀ jointLyapunov w ∂π = 0 ∧
      ∫ w, jointLyapunov w ∂π ≤ β / α_eff ∧
      gammaCert α_self A ≤ gammaStar α_self A ∧
      (A.IsSymm → gammaCert α_self A = gammaStar α_self A) := by
  intro α_eff β π
  have hK2 : 2 ≤ K := hA.two_le hK
  obtain ⟨hα_pos, hfoster⟩ := prop_tautology_le hK hγ hε₀ hε_lt hA hΦ
  have hΦ_nn : 0 ≤ Φ_max := (norm_nonneg Φ).trans hΦ
  have hβ_pos : 0 < β := by
    have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hnoise : 0 < (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2 := by positivity
    have hcoup : 0 ≤ γ ^ 2 * Φ_max ^ 2 * (K : ℝ) / (2 * ε₀) := by positivity
    dsimp [β]; rw [lyapunovDriftConstant_def]; linarith
  have hphase := phase_stable_regime hK hd hα hγ hA
    (lt_gammaStar_of_lt_gammaCert hK2 hα hA hcert) Φ σ₀
  have hπ_gauss : IsGaussian π := by
    dsimp [π]; rw [coupledStationaryMeasure_def, multivariateOUStationaryMeasure_def]
    infer_instance
  have hV_int : Integrable (jointLyapunov (K := K) (d := d)) π :=
    integrable_jointLyapunov_of_isGaussian π
  have hLV_int : Integrable (coupledGenerator α_self γ A Φ σ₀ jointLyapunov) π :=
    integrable_coupledGenerator_jointLyapunov_of_isGaussian α_self γ A Φ σ₀ π
  have hLV_zero : ∫ w, coupledGenerator α_self γ A Φ σ₀ jointLyapunov w ∂π = 0 :=
    integral_coupledGenerator_jointLyapunov_eq_zero hphase.1 Φ σ₀
  have hstat_bd : ∫ w, jointLyapunov w ∂π ≤ β / α_eff := by
    have hrhs_int : Integrable (fun w : JointState K d ↦ -α_eff * jointLyapunov w + β) π :=
      (hV_int.const_mul (-α_eff)).add (integrable_const β)
    have hmono := integral_mono hLV_int hrhs_int hfoster
    rw [hLV_zero, integral_add (hV_int.const_mul (-α_eff)) (integrable_const β),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
    exact (le_div_iff₀ hα_pos).mpr (by linarith)
  exact ⟨hα_pos, hβ_pos, hfoster, hphase.1, hphase.2.1,
    fun t ht ↦ ⟨π, ⟨inferInstance, hphase.2.1 t ht.le⟩,
      fun ν ⟨hν, hinv⟩ ↦ hphase.2.2.1 t ht ν hν hinv⟩,
    hphase.2.2.1, hV_int, hLV_int, hLV_zero, hstat_bd,
    gammaCert_le_gammaStar hK2 hα hA,
    fun hsym ↦ gammaCert_eq_gammaStar_of_normal hK α_self (by rw [hsym.eq])⟩

/-- Explicit genuine-carrier counterexample refuting the un-repaired `4 * ε₀` denominator in the
stationary bound `E_π[V] ≤ β_wrong / α_eff` of Theorem 3.7 (Eq. (16), `jlp.tex:669, 679`) under
all standing and stability assumptions (`K = 5, d = 1`, `A = completeAdjacency 5`, `α_self = 1`,
`γ = 1 / 10`, `Φ = single 0 1`, `Φ_max = 1`, `ε₀ = 1`, `σ₀ = 1 / 1000`). -/
theorem counterexample_thm_stability_stationary_bound_four_eps :
    let A := completeAdjacency 5
    let α_self : ℝ := 1
    let σ₀ : ℝ := 1 / 1000
    let γ : ℝ := 1 / 10
    let Φ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Φ_max : ℝ := 1
    let ε₀ : ℝ := 1
    let α_eff := lyapunovEffectiveRate α_self γ A ε₀
    let β_wrong := (1 / 2 : ℝ) * (5 : ℝ) * (1 : ℝ) * σ₀ ^ 2 +
      γ ^ 2 * Φ_max ^ 2 * (5 : ℝ) / (4 * ε₀)
    IsAdmissibleAdjacency A ∧ 0 < α_self ∧ 0 < σ₀ ∧ 0 ≤ γ ∧ γ < gammaCert α_self A ∧
      ‖Φ‖ ≤ Φ_max ∧ 0 < ε₀ ∧ ε₀ < 2 * (α_self + γ * minSymEigenvalue A) ∧
      β_wrong / α_eff <
        ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 α_self γ A Φ σ₀) := by
  intro A α_self σ₀ γ Φ Φ_max ε₀ α_eff β_wrong
  have hA := isAdmissibleAdjacency_completeAdjacency (K := 5) (by decide)
  have hmin : minSymEigenvalue A = -1 / 4 := minSymEigenvalue_completeAdjacency_five
  have hcert : gammaCert α_self A = 4 := by rw [gammaCert_def, hmin]; norm_num [α_self]
  have hlt_cert : γ < gammaCert α_self A := by rw [hcert]; norm_num [γ]
  have hM := isHurwitzStable_neg_jointDriftMatrix_of_lt_gammaCert (K := 5) (d := 1)
    (by decide) (by decide) (by norm_num [α_self]) (by norm_num [γ]) hA hlt_cert
  have hmean_val : ‖(γ / (α_self + γ)) • kronVec (fun _ : Fin 5 ↦ (1 : ℝ)) Φ‖ ^ 2 = 5 / 121 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_kronVec]
    have hdot : ((fun _ : Fin 5 ↦ (1 : ℝ)) ⬝ᵥ fun _ ↦ 1) = (5 : ℝ) := by simp [dotProduct]
    have hΦn : ‖Φ‖ ^ 2 = 1 := by simp [Φ]
    rw [hdot, hΦn]; norm_num [α_self, γ]
  have htr_nn : 0 ≤ (multivariateOUStationaryCov (jointDriftMatrix 1 α_self γ A) σ₀).trace :=
    (posSemidef_multivariateOUStationaryCov _ σ₀).trace_nonneg
  have hEV : (5 / 242 : ℝ) ≤
      ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 α_self γ A Φ σ₀) := by
    rw [integral_jointLyapunov_coupledStationaryMeasure_eq (by norm_num [α_self])
      (by norm_num [γ]) hA hM Φ σ₀, hmean_val]
    linarith
  have hα_val : α_eff = 19 / 20 := by
    dsimp [α_eff]; rw [lyapunovEffectiveRate_def, hmin]; norm_num [α_self, γ, ε₀]
  have hgap : β_wrong / α_eff < 5 / 242 := by
    rw [hα_val]; dsimp [β_wrong]; norm_num [γ, σ₀, Φ_max, ε₀]
  refine ⟨hA, by norm_num [α_self], by norm_num [σ₀], by norm_num [γ], hlt_cert,
    by simp [Φ, Φ_max], by norm_num [ε₀], by rw [hmin]; norm_num [α_self, γ, ε₀],
    lt_of_lt_of_le hgap hEV⟩

/-! ### Section 3: The Noise-Floor Theorem and Fokker–Planck Equation (Theorem 3.8) -/

private noncomputable def jointCoordPath {K d : ℕ} (p : Fin K × Fin d)
    (γ : C(ℝ≥0, JointState K d)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ (γ t).ofLp p, (PiLp.continuous_apply 2 _ p).comp γ.continuous⟩

private lemma continuous_jointCoordPath {K d : ℕ} (p : Fin K × Fin d) :
    Continuous (jointCoordPath (K := K) (d := d) p) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    (PiLp.continuous_apply 2 (fun _ : Fin K × Fin d ↦ ℝ) p).comp continuous_eval

private lemma measurable_jointCoordPath {K d : ℕ} (p : Fin K × Fin d) :
    Measurable (jointCoordPath (K := K) (d := d) p) :=
  (continuous_jointCoordPath p).measurable

private noncomputable def scalarCoordOUPath {K d : ℕ} (α_self σ₀ : ℝ) (w₀ : JointState K d)
    (p : Fin K × Fin d) (ωp : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ (multivariateOUPathwise (α_self • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 σ₀
      (WithLp.toLp 2 fun _ : Fin 1 ↦ w₀.ofLp p) (fun _ u _ ↦ ωp u) t ()).ofLp 0,
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_multivariateOUPathwise _ _ σ₀ _ fun _ ↦ ωp.continuous)⟩

private lemma continuous_scalarCoordOUPath {K d : ℕ} (α_self σ₀ : ℝ) (w₀ : JointState K d)
    (p : Fin K × Fin d) : Continuous (scalarCoordOUPath α_self σ₀ w₀ p) := by
  let emb : C(ℝ≥0, ℝ) → (Fin 1 → C(ℝ≥0, ℝ)) := fun γ _ ↦ γ
  have hemb : Continuous emb := continuous_pi fun _ ↦ continuous_id
  have hmap : Continuous (fun γ : C(ℝ≥0, ℝ) ↦
      multivariateOUPathMap (α_self • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 σ₀
        (WithLp.toLp 2 fun _ : Fin 1 ↦ w₀.ofLp p) (emb γ)) :=
    (continuous_multivariateOUPathMap (α_self • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 σ₀).comp
      (continuous_const.prodMk hemb)
  have heval : Continuous (fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦
      scalarCoordOUPath α_self σ₀ w₀ p q.1 q.2) := by
    have hsub : (fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ scalarCoordOUPath α_self σ₀ w₀ p q.1 q.2) =
        fun q ↦ (multivariateOUPathMap (α_self • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 σ₀
          (WithLp.toLp 2 fun _ : Fin 1 ↦ w₀.ofLp p) (emb q.1) q.2).ofLp 0 := by
      ext ⟨γ, t⟩
      change (multivariateOUPathwise _ _ _ _ (fun _ u _ ↦ γ u) t ()).ofLp 0 = _
      rw [multivariateOUPathMap_apply, multivariateOUPathwise_apply, multivariateOUPathwise_apply]
      simp [emb, canonicalWienerFamilyProcess_apply]
    rw [hsub]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_eval.comp ((hmap.comp continuous_fst).prodMk continuous_snd))
  exact ContinuousMap.continuous_of_continuous_uncurry _ heval

private lemma coupledPathwiseSol_zero_coord_integral_and_eq {Ω : Type*} {K d : ℕ} (α_self : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (σ₀ : ℝ) (w₀ : JointState K d)
    (B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ) {ω : Ω} (hcont : ∀ q, Continuous (fun t ↦ B q t ω))
    (p : Fin K × Fin d) :
    (∀ t : ℝ≥0,
      (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B t ω).ofLp p =
        w₀.ofLp p + (∫ s in (0 : ℝ)..(t : ℝ),
          (-α_self * (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B s.toNNReal ω).ofLp p)) +
          σ₀ * (B p t ω - B p 0 ω)) ∧
    (∀ t : ℝ≥0,
      (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B t ω).ofLp p =
        (multivariateOUPathwise (α_self • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 σ₀
          (WithLp.toLp 2 fun _ : Fin 1 ↦ w₀.ofLp p)
          (fun _ u ω' ↦ B p u ω') t ω).ofLp 0) := by
  let proj : JointState K d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) p
  let proj₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hint_joint (t : ℝ≥0) : IntervalIntegrable (fun s : ℝ ↦
      jointDrift α_self 0 A 0 (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B s.toNNReal ω))
      volume 0 (t : ℝ) := by
    have hc_path := (continuous_coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ hcont).comp
      continuous_real_toNNReal
    obtain ⟨L, hL⟩ := exists_lipschitzWith_jointDrift (K := K) (d := d) α_self 0 A 0
    exact (hL.continuous.comp hc_path).intervalIntegrable 0 (t : ℝ)
  have h1 (t : ℝ≥0) :
      (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B t ω).ofLp p =
        w₀.ofLp p + (∫ s in (0 : ℝ)..(t : ℝ),
          (-α_self * (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B s.toNNReal ω).ofLp p)) +
          σ₀ * (B p t ω - B p 0 ω) := by
    have heq := congr_arg (fun w ↦ proj w)
      (coupledPathwiseSol_eq_integral d α_self 0 A 0 σ₀ w₀ hcont t)
    simp only [map_add, map_smul, smul_eq_mul] at heq
    rw [← proj.intervalIntegral_comp_comm (hint_joint t)] at heq
    change (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B t ω).ofLp p = _ at heq
    rw [heq]; congr 2
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (jointDrift α_self 0 A 0
      (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B s.toNNReal ω)).ofLp p = _
    rw [jointDrift_eq_affine]
    have hjM : jointDriftMatrix d α_self 0 A =
        α_self • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) := by
      rw [jointDriftMatrix_def, zero_smul, add_zero]
    have hjb : jointForcing 0 A (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
      ext ⟨_, _⟩; simp [jointForcing_def]
    rw [hjM, hjb, add_zero]
    change -(((α_self • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)) *ᵥ
      (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B s.toNNReal ω).ofLp) p) = _
    simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨h1, fun t ↦ ?_⟩
  let Y : ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun s ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B s ω).ofLp p
  have hY_cont : Continuous Y :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      (PiLp.continuous_apply 2 _ p).comp
        (continuous_coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ hcont))
  have hY_int (s : ℝ≥0) : Y s = (WithLp.toLp 2 fun _ : Fin 1 ↦ w₀.ofLp p) +
      (∫ u in (0 : ℝ)..(s : ℝ),
        (-(α_self • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (Y u.toNNReal) + 0)) +
      σ₀ • (WithLp.toLp 2 fun _ : Fin 1 ↦ B p s ω - B p 0 ω) := by
    let M1 : Matrix (Fin 1) (Fin 1) ℝ := α_self • 1
    have hc_Y : Continuous (fun u : ℝ ↦ -(M1.toEuclideanLin (Y u.toNNReal)) + 0) :=
      ((M1.toEuclideanLin.continuous_of_finiteDimensional.comp
        (hY_cont.comp continuous_real_toNNReal)).neg).add continuous_const
    ext i; fin_cases i
    have hrhs_step :
        (w₀.ofLp p + ∫ u in (0 : ℝ)..(s : ℝ),
            -α_self * (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B u.toNNReal ω).ofLp p) +
          σ₀ * (B p s ω - B p 0 ω) =
        (((WithLp.toLp 2 fun _ : Fin 1 ↦ w₀.ofLp p) +
            ∫ u in (0 : ℝ)..(s : ℝ), -(M1.toEuclideanLin (Y u.toNNReal)) + 0) +
          σ₀ • WithLp.toLp 2 fun _ : Fin 1 ↦ B p s ω - B p 0 ω).ofLp 0 := by
      have hcomm' := proj₁.intervalIntegral_comp_comm
        (hc_Y.intervalIntegrable (μ := volume) 0 (s : ℝ))
      change _ = proj₁ (((WithLp.toLp 2 fun _ : Fin 1 ↦ w₀.ofLp p) +
            ∫ u in (0 : ℝ)..(s : ℝ), -(M1.toEuclideanLin (Y u.toNNReal)) + 0) +
          σ₀ • WithLp.toLp 2 fun _ : Fin 1 ↦ B p s ω - B p 0 ω)
      simp only [map_add, map_smul, ← hcomm']
      congr 1; congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      change -α_self * (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B u.toNNReal ω).ofLp p =
        (-(M1 *ᵥ (Y u.toNNReal).ofLp) 0) + 0
      simp [M1, Y, Matrix.smul_mulVec, Matrix.one_mulVec]
    change (Y s).ofLp 0 = _
    have hY0 : (Y s).ofLp 0 = (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B s ω).ofLp p := rfl
    rw [hY0, h1 s]
    exact hrhs_step
  have huniq := eq_multivariateOUPathwise_of_integral_eq
    (α_self • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 σ₀
    (WithLp.toLp 2 fun _ : Fin 1 ↦ w₀.ofLp p) (fun _ ↦ hcont p) hY_cont hY_int t
  exact congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) huniq

/-- Pathwise coordinate independence for decoupled systems (`γ = 0, Φ = 0`): for any
independent Brownian motion `B` under `P`, the `K * d` scalar coordinate trajectories
`p ↦ (fun ω (t : ℝ≥0) ↦ (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B t ω).ofLp p)` are
mutually independent 1D Ornstein–Uhlenbeck processes. -/
theorem iIndepFun_coupledPathwiseSol_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K d : ℕ} (α_self : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) (σ₀ : ℝ) (w₀ : JointState K d)
    {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P) :
    iIndepFun (fun (p : Fin K × Fin d) (ω : Ω) (t : ℝ≥0) ↦
      (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B t ω).ofLp p) P := by
  have := hB.1.isProbabilityMeasure
  let μ := coupledPathLaw d α_self 0 A 0 σ₀ w₀
  have hcoord_indep :
      iIndepFun (fun (p : Fin K × Fin d) ↦ jointCoordPath (K := K) (d := d) p) μ := by
    let g (p : Fin K × Fin d) := scalarCoordOUPath α_self σ₀ w₀ p
    have hg_meas (p : Fin K × Fin d) : Measurable (g p) :=
      (continuous_scalarCoordOUPath α_self σ₀ w₀ p).measurable
    have hind_pi : iIndepFun (fun (p : Fin K × Fin d) (ω : (Fin K × Fin d) → C(ℝ≥0, ℝ)) ↦
        g p (ω p)) (canonicalWienerFamilyMeasure (Fin K × Fin d)) := by
      rw [canonicalWienerFamilyMeasure_def]
      exact iIndepFun_pi fun p ↦ (hg_meas p).aemeasurable
    let γmap := multivariateOUPathMap (jointDriftMatrix d α_self 0 A)
      (jointForcing 0 A 0) σ₀ w₀
    have hmap_eq :
        μ.map (fun γ p ↦ jointCoordPath p γ) =
          (canonicalWienerFamilyMeasure (Fin K × Fin d)).map (fun ω p ↦ g p (ω p)) := by
      have hγ_meas : Measurable γmap := measurable_multivariateOUPathMap _ _ σ₀ w₀
      have heq_fn :
          (fun ω : (Fin K × Fin d) → C(ℝ≥0, ℝ) ↦ fun p ↦ jointCoordPath p (γmap ω)) =
            fun ω p ↦ g p (ω p) := by
        ext ω p t
        have hcont_ω :
            ∀ q, Continuous (fun s ↦ canonicalWienerFamilyProcess (Fin K × Fin d) q s ω) :=
          fun q ↦ by simp only [canonicalWienerFamilyProcess_apply]; exact (ω q).continuous
        have h := (coupledPathwiseSol_zero_coord_integral_and_eq α_self A σ₀ w₀
          (canonicalWienerFamilyProcess (Fin K × Fin d)) hcont_ω p).2 t
        rw [coupledPathwiseSol_apply] at h
        change ((γmap ω) t).ofLp p = _
        rw [show γmap = multivariateOUPathMap _ _ σ₀ w₀ from rfl, multivariateOUPathMap_apply, h]
        dsimp [g, scalarCoordOUPath]
        rw [multivariateOUPathwise_apply, multivariateOUPathwise_apply]
        simp [canonicalWienerFamilyProcess_apply]
      rw [show μ = (canonicalWienerFamilyMeasure (Fin K × Fin d)).map γmap by
          dsimp [μ]; rw [coupledPathLaw_def, multivariateOUPathLaw_def],
        Measure.map_map (measurable_pi_iff.mpr fun p ↦ measurable_jointCoordPath p) hγ_meas]
      congr 1
    have hind_all :
        iIndepFun (fun (p : Fin K × Fin d) ↦ jointCoordPath (K := K) (d := d) p) μ := by
      refine (iIndepFun_iff_map_fun_eq_pi_map fun p ↦
        (measurable_jointCoordPath p).aemeasurable).mpr ?_
      have hpi := hind_pi.map_fun_eq_pi_map fun p ↦
        ((hg_meas p).comp (measurable_pi_apply p)).aemeasurable
      dsimp only [Function.comp_def] at hpi
      rw [hmap_eq, hpi]
      congr 1; ext p
      have hsub : (fun ω : (Fin K × Fin d) → C(ℝ≥0, ℝ) ↦ jointCoordPath p (multivariateOUPathMap
          (jointDriftMatrix d α_self 0 A) (jointForcing 0 A 0) σ₀ w₀ ω)) =
          fun ω ↦ g p (ω p) := by
        ext ω t
        have hcont_ω :
            ∀ q, Continuous (fun s ↦ canonicalWienerFamilyProcess (Fin K × Fin d) q s ω) :=
          fun q ↦ by simp only [canonicalWienerFamilyProcess_apply]; exact (ω q).continuous
        have h := (coupledPathwiseSol_zero_coord_integral_and_eq α_self A σ₀ w₀
          (canonicalWienerFamilyProcess (Fin K × Fin d)) hcont_ω p).2 t
        rw [coupledPathwiseSol_apply] at h
        change ((multivariateOUPathMap _ _ σ₀ w₀ ω) t).ofLp p = _
        rw [multivariateOUPathMap_apply, h]
        dsimp [g, scalarCoordOUPath]
        rw [multivariateOUPathwise_apply, multivariateOUPathwise_apply]
        simp [canonicalWienerFamilyProcess_apply]
      rw [show μ = (canonicalWienerFamilyMeasure (Fin K × Fin d)).map
          (multivariateOUPathMap (jointDriftMatrix d α_self 0 A) (jointForcing 0 A 0) σ₀ w₀) by
          dsimp [μ]; rw [coupledPathLaw_def, multivariateOUPathLaw_def],
        Measure.map_map (measurable_jointCoordPath p) (measurable_multivariateOUPathMap _ _ σ₀ w₀),
        show jointCoordPath (K := K) (d := d) p ∘ multivariateOUPathMap
          (jointDriftMatrix d α_self 0 A) (jointForcing 0 A 0) σ₀ w₀ = fun ω ↦ g p (ω p) from hsub]
    exact hind_all
  obtain ⟨X, hX_law, hX_ae⟩ := hB.exists_path_hasLaw_multivariateOUPathLaw
    (jointDriftMatrix d α_self 0 A) (jointForcing 0 A 0) σ₀ w₀
  have hX_law' : HasLaw X μ P := by dsimp [μ]; rwa [coupledPathLaw_def]
  have hX_coord : iIndepFun (fun (p : Fin K × Fin d) (ω : Ω) ↦ jointCoordPath p (X ω)) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun p ↦
      (measurable_jointCoordPath p).comp_aemeasurable hX_law'.aemeasurable).mpr ?_
    have hmap_lhs : P.map (fun ω p ↦ jointCoordPath p (X ω)) =
        μ.map (fun γ p ↦ jointCoordPath p γ) := by
      have hm : Measurable (fun (γ : C(ℝ≥0, JointState K d)) p ↦ jointCoordPath p γ) :=
        measurable_pi_iff.mpr fun p ↦ measurable_jointCoordPath (K := K) (d := d) p
      rw [← hX_law'.map_eq, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
        hX_law'.aemeasurable]
      rfl
    have hmap_rhs : (fun p ↦ P.map (fun ω ↦ jointCoordPath p (X ω))) =
        fun p ↦ μ.map (jointCoordPath p) := funext fun p ↦ by
      rw [← hX_law'.map_eq, AEMeasurable.map_map_of_aemeasurable
        (measurable_jointCoordPath p).aemeasurable hX_law'.aemeasurable]
      rfl
    change P.map (fun ω p ↦ jointCoordPath p (X ω)) =
      Measure.pi fun p ↦ P.map (fun ω ↦ jointCoordPath p (X ω))
    rw [hmap_lhs, hmap_rhs]
    exact hcoord_indep.map_fun_eq_pi_map fun p ↦ (measurable_jointCoordPath p).aemeasurable
  let evalAll : C(ℝ≥0, ℝ) → (ℝ≥0 → ℝ) := fun f t ↦ f t
  have heval_meas : Measurable evalAll :=
    measurable_pi_iff.mpr fun t ↦ (ContinuousEvalConst.continuous_eval_const t).measurable
  have hX_fn : iIndepFun (fun (p : Fin K × Fin d) (ω : Ω) (t : ℝ≥0) ↦ (X ω t).ofLp p) P :=
    hX_coord.comp (fun _ ↦ evalAll) (fun _ ↦ heval_meas)
  exact hX_fn.congr fun p ↦ hX_ae.mono fun ω hω ↦ funext fun t ↦ by
    dsimp only
    rw [coupledPathwiseSol_apply, hω t]

/-- **Theorem 3.8 (Decoupled noise-floor characterization)**:
at `γ = 0, Φ = 0`, the joint drift reduces to `-α_self • W`, the coordinate processes decouple
into `K * d` mutually independent scalar 1D Ornstein–Uhlenbeck processes with invariant product
Gaussian law `⨂_k N(0, (σ₀ ^ 2 / (2 * α_self)) I_d)` and
`⨂_{(k,i)} N(0, σ₀ ^ 2 / (2 * α_self))`, the invariant measure is unique for all `t > 0`, and
`E_π[V(W)] = honestNoiseFloor K d α_self σ₀ = β₀ / (2 * α_self)`. -/
theorem thm_noise_floor {K d : ℕ} {α_self : ℝ} (hα : 0 < α_self)
    (A : Matrix (Fin K) (Fin K) ℝ) (σ₀ : ℝ) :
    let π := coupledStationaryMeasure d α_self 0 A 0 σ₀
    let β₀ : ℝ := (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2
    let v : ℝ≥0 := ⟨σ₀ ^ 2 / (2 * α_self), by positivity⟩
    jointDriftMatrix d α_self 0 A = α_self • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) ∧
      jointForcing 0 A (0 : EuclideanSpace ℝ (Fin d)) = 0 ∧
      (∀ w : JointState K d, jointDrift α_self 0 A 0 w = -(α_self • w)) ∧
      (π.map (fun w k ↦ agentSlice w k) =
        Measure.pi fun _ : Fin K ↦
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
            ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      (π.map WithLp.ofLp = Measure.pi fun _ : Fin K × Fin d ↦ gaussianReal 0 v) ∧
      (∀ t : ℝ, 0 < t → ∃! ν : Measure (JointState K d),
        IsProbabilityMeasure ν ∧ (coupledKernel d α_self 0 A 0 σ₀ t).Invariant ν) ∧
      (∀ t : ℝ, 0 < t → ∀ ν : Measure (JointState K d), IsProbabilityMeasure ν →
        (coupledKernel d α_self 0 A 0 σ₀ t).Invariant ν → ν = π) ∧
      ∫ y, jointLyapunov y ∂π = β₀ / (2 * α_self) ∧
      ∫ y, jointLyapunov y ∂π = honestNoiseFloor K d α_self σ₀ ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ}
        (_hB : IsIndepBrownian B P) (w₀ : JointState K d),
        iIndepFun (fun p ω t ↦
          (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B t ω).ofLp p) P ∧
        ∀ ω, (∀ q, Continuous (fun t ↦ B q t ω)) → ∀ p t,
          (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B t ω).ofLp p =
            w₀.ofLp p + (∫ s in (0 : ℝ)..(t : ℝ),
              (-α_self * (coupledPathwiseSol d α_self 0 A 0 σ₀ w₀ B s.toNNReal ω).ofLp p)) +
              σ₀ * (B p t ω - B p 0 ω)) := by
  intro π β₀ v
  have hM_eq : jointDriftMatrix d α_self 0 A =
      α_self • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) := by
    rw [jointDriftMatrix_def, zero_smul, add_zero]
  have hb_eq : jointForcing 0 A (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
    ext ⟨_, _⟩; simp [jointForcing_def]
  have hM_hur : (-jointDriftMatrix d α_self 0 A).IsHurwitzStable := by
    rw [hM_eq]; by_cases hne : Nonempty (Fin K × Fin d)
    · rw [← neg_smul, Matrix.isHurwitzStable_smul_one_iff]; linarith
    · rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
      intro _ u hu; exact False.elim (hu (funext fun p ↦ False.elim (hne ⟨p⟩)))
  have hπ_eq : π = multivariateGaussian (0 : JointState K d)
      ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)) := by
    dsimp [π]
    rw [coupledStationaryMeasure_def, hM_eq, hb_eq, multivariateOUStationaryMeasure_def,
      multivariateOUStationaryMean_zero, multivariateOUStationaryCov_smul_one hα]
  have hslice_map : π.map (fun w k ↦ agentSlice w k) =
      Measure.pi fun _ : Fin K ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          ((σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    dsimp [π]
    rw [coupledStationaryMeasure_def, hM_eq, hb_eq,
      show (fun w : JointState K d ↦ fun k ↦ agentSlice w k) =
        fun w k ↦ WithLp.toLp 2 (fun i ↦ w.ofLp (k, i)) from
          funext fun w ↦ funext fun k ↦ agentSlice_def w k,
      map_slices_multivariateOUStationaryMeasure_smul_one hα σ₀]
    congr 1; ext k
    rw [multivariateOUStationaryMeasure_def, multivariateOUStationaryMean_zero,
      multivariateOUStationaryCov_smul_one hα]
  have hoflp_map : π.map WithLp.ofLp = Measure.pi fun _ : Fin K × Fin d ↦ gaussianReal 0 v := by
    rw [hπ_eq, show (σ₀ ^ 2 / (2 * α_self)) •
        (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) =
        Matrix.diagonal (fun _ : Fin K × Fin d ↦ σ₀ ^ 2 / (2 * α_self)) by
          ext p q; simp [Matrix.diagonal_apply, Matrix.one_apply],
      map_ofLp_multivariateGaussian_diagonal _ (fun _ ↦ by positivity)]
    have hv_eq : (σ₀ ^ 2 / (2 * α_self)).toNNReal = v :=
      Real.toNNReal_of_nonneg (by positivity)
    congr 1; ext p; simp [hv_eq]
  have hexp : ∫ y, jointLyapunov y ∂π = β₀ / (2 * α_self) := by
    dsimp [π]
    rw [coupledStationaryMeasure_def, hM_eq, hb_eq]
    simp_rw [jointLyapunov_eq_half_norm_sq, integral_const_mul,
      integral_norm_sq_multivariateOUStationaryMeasure_smul_one hα σ₀, Fintype.card_prod,
      Fintype.card_fin]
    dsimp [β₀]; push_cast; ring
  have huniq : ∀ t : ℝ, 0 < t → ∃! ν : Measure (JointState K d),
      IsProbabilityMeasure ν ∧ (coupledKernel d α_self 0 A 0 σ₀ t).Invariant ν := fun t ht ↦ by
    simpa [coupledKernel_def, coupledStationaryMeasure_def] using
      existsUnique_invariant_multivariateOUKernel hM_hur (jointForcing 0 A 0) σ₀ ht
  refine ⟨hM_eq, hb_eq, fun w ↦ ?_, hslice_map, hoflp_map, huniq, fun t ht ν hν hinv ↦ ?_,
    hexp, ?_, fun hB w₀ ↦ ⟨iIndepFun_coupledPathwiseSol_zero α_self A σ₀ w₀ hB, fun ω hcont p t ↦
      (coupledPathwiseSol_zero_coord_integral_and_eq α_self A σ₀ w₀ _ hcont p).1 t⟩⟩
  · rw [jointDrift_eq_affine, hM_eq, hb_eq, add_zero]
    ext ⟨k, i⟩
    change _ = -(α_self * w.ofLp (k, i))
    have : ((α_self • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)) *ᵥ w.ofLp) (k, i) =
        α_self * w.ofLp (k, i) := by simp [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← this]; rfl
  · have hinv_π : (coupledKernel d α_self 0 A 0 σ₀ t).Invariant π := by
      dsimp [π]; rw [coupledKernel_def, coupledStationaryMeasure_def]
      exact invariant_multivariateOUKernel hM_hur (jointForcing 0 A 0) σ₀ ht.le
    exact (huniq t ht).unique ⟨hν, hinv⟩ ⟨inferInstance, hinv_π⟩
  · rw [hexp, honestNoiseFloor_def]; dsimp [β₀]; ring

/-- **Stationarity of the 1D Fokker–Planck equation (Theorem 3.8, Step 2)**:
for `α_self > 0` and `σ₀ ≠ 0`, the 1D Gaussian density `gaussianPDFReal 0 (σ₀ ^ 2 / (2 * α_self))`
solves `(α_self * x * p(x))' + (σ₀ ^ 2 / 2) * p''(x) = 0` everywhere on `ℝ`. -/
theorem gaussian_fokker_planck_1d {α_self σ₀ : ℝ} (hα : 0 < α_self) (hσ : σ₀ ≠ 0) (x : ℝ) :
    let v : ℝ≥0 := ⟨σ₀ ^ 2 / (2 * α_self), by positivity⟩
    let p : ℝ → ℝ := gaussianPDFReal 0 v
    deriv (fun y ↦ α_self * y * p y) x + (σ₀ ^ 2 / 2) * deriv (deriv p) x = 0 := by
  intro v p
  have hv_pos : (0 : ℝ) < (v : ℝ) := div_pos (sq_pos_of_ne_zero hσ) (by linarith)
  let c : ℝ := α_self / σ₀ ^ 2
  let C₀ : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hp_eq (y : ℝ) : p y = C₀ * Real.exp (-c * y ^ 2) := by
    dsimp [p, C₀, c]
    rw [gaussianPDFReal_def]
    dsimp only
    congr 1; congr 1
    have hv_val : (v : ℝ) = σ₀ ^ 2 / (2 * α_self) := rfl
    rw [hv_val, sub_zero, neg_div]
    field_simp [hα.ne', hσ]
  have hderiv_p (y : ℝ) : HasDerivAt p (-2 * c * y * p y) y := by
    have hfun : p = fun z ↦ C₀ * Real.exp (-c * z ^ 2) := funext hp_eq
    rw [hfun]
    have harg : HasDerivAt (fun z : ℝ ↦ -c * z ^ 2) (-2 * c * y) y := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 y).const_mul (-c)).congr_deriv (by ring)
    refine ((harg.exp).const_mul C₀).congr_deriv ?_
    dsimp only; ring
  have hdp_eq : deriv p = fun y ↦ -2 * c * y * p y := funext fun y ↦ (hderiv_p y).deriv
  have hd_flux : HasDerivAt (fun y ↦ α_self * y * p y)
      (α_self * p x + α_self * x * (-2 * c * x * p x)) x := by
    have heq : (fun y : ℝ ↦ α_self * y * p y) = fun y ↦ (α_self * y) * p y := rfl
    rw [heq]
    refine (((hasDerivAt_id x).const_mul α_self).mul (hderiv_p x)).congr_deriv ?_
    simp only [id_eq, mul_one]
  have hd2 : HasDerivAt (deriv p) (-2 * c * p x + (-2 * c * x) * (-2 * c * x * p x)) x := by
    rw [hdp_eq]
    refine (((hasDerivAt_id x).const_mul (-2 * c)).mul (hderiv_p x)).congr_deriv ?_
    simp only [id_eq, mul_one]
  rw [hd_flux.deriv, hd2.deriv]
  dsimp [c]; field_simp [hσ]; ring

/-- **Appendix A.2 stationary Gaussian Fokker–Planck PDE (Eq. (27)) via `eucDiv` and
`eucLaplacian`**: on `EuclideanSpace ℝ (Fin n)` with `α_self > 0` and `σ₀ ≠ 0`, the stationary
Gaussian probability density `p_inf = multivariateGaussianPDFReal 0 ((σ₀ ^ 2 / (2 * α_self)) • 1)`
satisfies `∇ · [α_self w p_inf(w)] + (σ₀ ^ 2 / 2) Δ p_inf(w) = 0` everywhere. -/
theorem gaussian_fokker_planck_eucDiv (n : ℕ) {α_self σ₀ : ℝ} (hα : 0 < α_self)
    (hσ : σ₀ ≠ 0) (w : EuclideanSpace ℝ (Fin n)) :
    let S : Matrix (Fin n) (Fin n) ℝ := (σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let p_inf : EuclideanSpace ℝ (Fin n) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 S
    S.PosDef ∧
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S =
        volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S) ∧
      (∀ x, 0 < p_inf x) ∧
      eucDiv (fun x ↦ α_self • (p_inf x • x)) w + (σ₀ ^ 2 / 2) * eucLaplacian p_inf w = 0 := by
  intro S p_inf
  have hv_pos : 0 < σ₀ ^ 2 / (2 * α_self) := div_pos (sq_pos_of_ne_zero hσ) (by linarith)
  have hS_pd : S.PosDef := Matrix.PosDef.one.smul hv_pos
  have hmeas : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd 0
  have hp_pos (x : EuclideanSpace ℝ (Fin n)) : 0 < p_inf x :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hS_pd.det_pos 0 x
  let C₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let c : ℝ := α_self / σ₀ ^ 2
  let φ : ℝ → ℝ := fun r ↦ C₀ * Real.exp (-c * r)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hSinv : S⁻¹ = (σ₀ ^ 2 / (2 * α_self))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hv_pos.ne',
      one_smul]
  have hp_eq (x : EuclideanSpace ℝ (Fin n)) : p_inf x = φ (g x) := by
    dsimp [p_inf, φ, g, C₀, c]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
    dsimp only
    congr 1; congr 1
    rw [sub_zero, hSinv, map_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
      LinearMap.coe_smul, LinearMap.id_coe, Pi.smul_apply, id_eq, inner_smul_right,
      real_inner_self_eq_norm_sq, inv_div]
    field_simp [hσ]
  have hp_fun : p_inf = fun x ↦ φ (g x) := funext hp_eq
  have hg_cd : ContDiff ℝ 2 g := contDiff_norm_sq ℝ
  have hg_diff (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ g x :=
    (hg_cd.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hfderiv_g (x : EuclideanSpace ℝ (Fin n)) : fderiv ℝ g x = (2 : ℝ) • innerSL ℝ x := by
    rw [show g = fun x ↦ ‖x‖ ^ 2 from rfl, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
    ext y; simp [two_smul]
  have hgrad_g (x : EuclideanSpace ℝ (Fin n)) : eucGrad g x = (2 : ℝ) • x := by
    apply ext_inner_right ℝ; intro y
    rw [inner_eucGrad, hfderiv_g, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real]
  have hhess_g (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : eucHessian i i g x = 2 := by
    rw [eucHessian_apply]
    have hp1 : eucPartial i g = fun y ↦ 2 * y i := funext fun y ↦ by
      rw [← eucGrad_coord, hgrad_g]; simp
    rw [hp1, eucPartial_apply]
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) * y i)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul 2
    rw [hf.fderiv]; simp
  have hlap_g (x : EuclideanSpace ℝ (Fin n)) : eucLaplacian g x = 2 * (n : ℝ) := by
    rw [eucLaplacian_apply]; simp_rw [hhess_g]; simp [mul_comm]
  have hd_φ (r : ℝ) : HasDerivAt φ (-c * φ r) r := by
    have h := ((((hasDerivAt_id r).const_mul (-c)).exp).const_mul C₀)
    refine h.congr_deriv ?_; dsimp [φ]; simp only [mul_one]; ring
  have hd_dφ (r : ℝ) : HasDerivAt (deriv φ) (c ^ 2 * φ r) r := by
    have hdeq : deriv φ = fun s ↦ (-c) * φ s := funext fun s ↦ (hd_φ s).deriv
    rw [hdeq]
    refine ((hd_φ r).const_mul (-c)).congr_deriv ?_; ring
  have hdiv_id : eucDiv (fun y : EuclideanSpace ℝ (Fin n) ↦ y) w = (n : ℝ) := by
    rw [eucDiv_apply]
    have hterm (i : Fin n) : eucPartial i (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) w = 1 := by
      rw [eucPartial_apply]
      have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      rw [hf.fderiv]; simp
    simp_rw [hterm]; simp
  have hflux_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ α_self • (p_inf x • x)) =
      fun x ↦ (α_self * p_inf x) • x := funext fun x ↦ by rw [smul_smul]
  have hu_diff : DifferentiableAt ℝ (fun x ↦ α_self * p_inf x) w := by
    rw [hp_fun]
    exact ((hd_φ (g w)).differentiableAt.comp w (hg_diff w)).const_mul α_self
  have hF_diff (i : Fin n) : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hgrad_flux : eucGrad (fun x ↦ α_self * p_inf x) w = (-2 * α_self * c * p_inf w) • w := by
    apply ext_inner_right ℝ; intro y
    rw [inner_eucGrad, hp_fun]
    have hf : HasFDerivAt (fun x ↦ α_self * φ (g x))
        ((α_self * deriv φ (g w)) • fderiv ℝ g w) w := by
      have h1 := ((hd_φ (g w)).comp_hasFDerivAt w (hg_diff w).hasFDerivAt).const_mul α_self
      rw [← (hd_φ (g w)).deriv] at h1
      simpa [smul_smul] using h1
    rw [hf.fderiv, hfderiv_g, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      innerSL_apply_apply, (hd_φ (g w)).deriv]
    dsimp only; rw [← hp_eq w, inner_smul_left, RCLike.conj_to_real]; ring
  have hdiv_val : eucDiv (fun x ↦ α_self • (p_inf x • x)) w =
      α_self * (n : ℝ) * p_inf w - 2 * α_self * c * ‖w‖ ^ 2 * p_inf w := by
    rw [hflux_eq, eucDiv_smul hu_diff hF_diff, hgrad_flux, hdiv_id, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hlap_val : eucLaplacian p_inf w =
      c ^ 2 * p_inf w * (4 * ‖w‖ ^ 2) + (-c * p_inf w) * (2 * (n : ℝ)) := by
    rw [hp_fun, eucLaplacian_comp_scalar hg_cd
      (Eventually.of_forall fun y ↦ (hd_φ (g y)).differentiableAt) (hd_dφ (g w)).differentiableAt,
      (hd_dφ (g w)).deriv, (hd_φ (g w)).deriv, hgrad_g, norm_smul, Real.norm_eq_abs,
      show |(2 : ℝ)| = 2 by norm_num, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hlap_g]
  refine ⟨hS_pd, hmeas, hp_pos, ?_⟩
  rw [hdiv_val, hlap_val]
  dsimp [c]; field_simp [hσ]; ring

/-- **Joint `JointState K d` stationary Fokker–Planck PDE identity (Eq. (27))**:
expressed directly on `JointState K d` via `coordPartial` for the stationary isotropic Gaussian
density `multivariateGaussianPDFReal 0 ((σ₀ ^ 2 / (2 * α_self)) • 1)`. -/
theorem gaussian_fokker_planck_joint {K d : ℕ} {α_self σ₀ : ℝ} (hα : 0 < α_self)
    (hσ : σ₀ ≠ 0) (w : JointState K d) :
    let S : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ :=
      (σ₀ ^ 2 / (2 * α_self)) • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ)
    let p_inf : JointState K d → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 S
    (∑ p : Fin K × Fin d,
      ProbabilityTheory.coordPartial p (fun x ↦ α_self * x p * p_inf (WithLp.toLp 2 x)) w.ofLp) +
      (σ₀ ^ 2 / 2) * (∑ p : Fin K × Fin d,
        ProbabilityTheory.coordPartial p
          (ProbabilityTheory.coordPartial p (fun x ↦ p_inf (WithLp.toLp 2 x))) w.ofLp) = 0 := by
  intro S p_inf
  have hv_pos : 0 < σ₀ ^ 2 / (2 * α_self) := div_pos (sq_pos_of_ne_zero hσ) (by linarith)
  have hS_pd : S.PosDef := Matrix.PosDef.one.smul hv_pos
  let C₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin K × Fin d) : ℝ) / 2) *
    S.det ^ (-(1 : ℝ) / 2)
  let c : ℝ := α_self / σ₀ ^ 2
  have hSinv : S⁻¹ = (σ₀ ^ 2 / (2 * α_self))⁻¹ •
      (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hv_pos.ne',
      one_smul]
  have hp_eq (x : Fin K × Fin d → ℝ) :
      p_inf (WithLp.toLp 2 x) = C₀ * Real.exp (-c * ∑ q : Fin K × Fin d, (x q) ^ 2) := by
    dsimp [p_inf, C₀, c]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    congr 1; congr 1
    rw [sub_zero, hSinv, map_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
      LinearMap.coe_smul, LinearMap.id_coe, Pi.smul_apply, id_eq, inner_smul_right,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, inv_div]
    simp only [Real.norm_eq_abs, sq_abs]
    change -(2 * α_self / σ₀ ^ 2 * ∑ q, x q ^ 2) / 2 = _
    field_simp [hσ]
  have hsum_upd (p : Fin K × Fin d) (x : Fin K × Fin d → ℝ) (t : ℝ) :
      ∑ q : Fin K × Fin d, (Function.update x p t q) ^ 2 =
        t ^ 2 + ∑ q ∈ Finset.univ.erase p, (x q) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun q hq ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  have hd_p (p : Fin K × Fin d) (x : Fin K × Fin d → ℝ) :
      ProbabilityTheory.coordPartial p (fun y ↦ p_inf (WithLp.toLp 2 y)) x =
        -2 * c * x p * p_inf (WithLp.toLp 2 x) := by
    rw [ProbabilityTheory.coordPartial_eq_deriv_update]
    let rest : ℝ := ∑ q ∈ Finset.univ.erase p, (x q) ^ 2
    have hfun : (fun t : ℝ ↦ p_inf (WithLp.toLp 2 (Function.update x p t))) =
        fun t : ℝ ↦ C₀ * Real.exp (-c * (t ^ 2 + rest)) := by
      ext t; rw [hp_eq, hsum_upd]
    rw [hfun]
    have harg : HasDerivAt (fun t : ℝ ↦ -c * (t ^ 2 + rest)) (-2 * c * x p) (x p) := by
      simpa using (((hasDerivAt_pow 2 (x p)).add_const rest).const_mul (-c)).congr_deriv (by ring)
    rw [((harg.exp).const_mul C₀).deriv, hp_eq x]
    dsimp [rest]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]; ring
  have hd_flux (p : Fin K × Fin d) (x : Fin K × Fin d → ℝ) :
      ProbabilityTheory.coordPartial p (fun y ↦ α_self * y p * p_inf (WithLp.toLp 2 y)) x =
        α_self * p_inf (WithLp.toLp 2 x) - 2 * α_self * c * x p ^ 2 * p_inf (WithLp.toLp 2 x) := by
    rw [ProbabilityTheory.coordPartial_eq_deriv_update]
    let rest : ℝ := ∑ q ∈ Finset.univ.erase p, (x q) ^ 2
    have hfun : (fun t : ℝ ↦ α_self * Function.update x p t p *
          p_inf (WithLp.toLp 2 (Function.update x p t))) =
        fun t : ℝ ↦ α_self * t * (C₀ * Real.exp (-c * (t ^ 2 + rest))) := by
      ext t; rw [Function.update_self, hp_eq, hsum_upd]
    rw [hfun]
    have harg : HasDerivAt (fun t : ℝ ↦ -c * (t ^ 2 + rest)) (-2 * c * x p) (x p) := by
      simpa using (((hasDerivAt_pow 2 (x p)).add_const rest).const_mul (-c)).congr_deriv (by ring)
    have hp_d : HasDerivAt (fun t : ℝ ↦ C₀ * Real.exp (-c * (t ^ 2 + rest)))
        (-2 * c * x p * (C₀ * Real.exp (-c * (x p ^ 2 + rest)))) (x p) := by
      refine ((harg.exp).const_mul C₀).congr_deriv ?_; ring
    have hmul : HasDerivAt (fun t : ℝ ↦ α_self * t * (C₀ * Real.exp (-c * (t ^ 2 + rest))))
        (α_self * 1 * (C₀ * Real.exp (-c * (x p ^ 2 + rest))) +
          α_self * x p * (-2 * c * x p * (C₀ * Real.exp (-c * (x p ^ 2 + rest))))) (x p) :=
      ((hasDerivAt_id (x p)).const_mul α_self).mul hp_d
    rw [hmul.deriv, hp_eq x, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [mul_one]; dsimp [rest]; ring
  have hd2_p (p : Fin K × Fin d) (x : Fin K × Fin d → ℝ) :
      ProbabilityTheory.coordPartial p
          (ProbabilityTheory.coordPartial p (fun y ↦ p_inf (WithLp.toLp 2 y))) x =
        -2 * c * p_inf (WithLp.toLp 2 x) + 4 * c ^ 2 * x p ^ 2 * p_inf (WithLp.toLp 2 x) := by
    have hfun : ProbabilityTheory.coordPartial p (fun y ↦ p_inf (WithLp.toLp 2 y)) =
        fun y ↦ -2 * c * y p * p_inf (WithLp.toLp 2 y) := funext (hd_p p)
    rw [hfun, ProbabilityTheory.coordPartial_eq_deriv_update]
    let rest : ℝ := ∑ q ∈ Finset.univ.erase p, (x q) ^ 2
    have hfun2 : (fun t : ℝ ↦ -2 * c * Function.update x p t p *
          p_inf (WithLp.toLp 2 (Function.update x p t))) =
        fun t : ℝ ↦ (-2 * c * t) * (C₀ * Real.exp (-c * (t ^ 2 + rest))) := by
      ext t; rw [Function.update_self, hp_eq, hsum_upd]
    rw [hfun2]
    have harg : HasDerivAt (fun t : ℝ ↦ -c * (t ^ 2 + rest)) (-2 * c * x p) (x p) := by
      simpa using (((hasDerivAt_pow 2 (x p)).add_const rest).const_mul (-c)).congr_deriv (by ring)
    have hp_d : HasDerivAt (fun t : ℝ ↦ C₀ * Real.exp (-c * (t ^ 2 + rest)))
        (-2 * c * x p * (C₀ * Real.exp (-c * (x p ^ 2 + rest)))) (x p) := by
      refine ((harg.exp).const_mul C₀).congr_deriv ?_; ring
    have hmul : HasDerivAt (fun t : ℝ ↦ (-2 * c * t) * (C₀ * Real.exp (-c * (t ^ 2 + rest))))
        (-2 * c * 1 * (C₀ * Real.exp (-c * (x p ^ 2 + rest))) +
          (-2 * c * x p) * (-2 * c * x p * (C₀ * Real.exp (-c * (x p ^ 2 + rest))))) (x p) :=
      ((hasDerivAt_id (x p)).const_mul (-2 * c)).mul hp_d
    rw [hmul.deriv, hp_eq x, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [mul_one]; dsimp [rest]; ring
  simp_rw [hd_flux, hd2_p, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ p : Fin K × Fin d, α_self * p_inf (WithLp.toLp 2 w.ofLp)) =
      (K : ℝ) * (d : ℝ) * α_self * p_inf (WithLp.toLp 2 w.ofLp) := by
    simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]; ring
  have h2 : (∑ p : Fin K × Fin d, -2 * c * p_inf (WithLp.toLp 2 w.ofLp)) =
      -2 * c * ((K : ℝ) * (d : ℝ)) * p_inf (WithLp.toLp 2 w.ofLp) := by
    simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]; ring
  have h3 : (∑ p : Fin K × Fin d, 2 * α_self * c * w.ofLp p ^ 2 * p_inf (WithLp.toLp 2 w.ofLp)) =
      2 * α_self * c * p_inf (WithLp.toLp 2 w.ofLp) * ∑ p : Fin K × Fin d, w.ofLp p ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  have h4 : (∑ p : Fin K × Fin d, 4 * c ^ 2 * w.ofLp p ^ 2 * p_inf (WithLp.toLp 2 w.ofLp)) =
      4 * c ^ 2 * p_inf (WithLp.toLp 2 w.ofLp) * ∑ p : Fin K × Fin d, w.ofLp p ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  rw [h1, h2, h3, h4]
  dsimp [c]; field_simp [hσ]; ring

/-! ### Section 4: Almost-Sure Ergodic and Exponential Convergence (Theorem 3.10) -/

/-- `jointLyapunov` satisfies the quadratic-Lipschitz growth bound
`|V(y) - V(z)| ≤ (1 / 2) * (1 + ‖y‖ + ‖z‖) * ‖y - z‖`. -/
theorem jointLyapunov_quadLipschitz (K d : ℕ) (y z : JointState K d) :
    |jointLyapunov y - jointLyapunov z| ≤ (1 / 2 : ℝ) * (1 + ‖y‖ + ‖z‖) * ‖y - z‖ := by
  rw [jointLyapunov_eq_half_norm_sq, jointLyapunov_eq_half_norm_sq, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    show ‖y‖ ^ 2 - ‖z‖ ^ 2 = (‖y‖ - ‖z‖) * (‖y‖ + ‖z‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg z))]
  have hle : |‖y‖ - ‖z‖| * (‖y‖ + ‖z‖) ≤ ‖y - z‖ * (1 + ‖y‖ + ‖z‖) :=
    mul_le_mul (abs_norm_sub_norm_le y z) (by linarith)
      (add_nonneg (norm_nonneg y) (norm_nonneg z)) (norm_nonneg (y - z))
  linarith

/-- **Theorem 3.10 (Almost-sure time-ergodic and exponential convergence)**:
when `0 ≤ γ < gammaStar α_self A` (in particular under `γ < gammaCert α_self A`), for every
initial condition `w₀ : JointState K d`:
1. The continuous-time averages `T⁻¹ ∫₀ᵀ V(W_t) dt` converge almost surely to `E_π[V]` under
   both `coupledPathLaw` and any `IsIndepBrownian` pathwise solution `coupledPathwiseSol`.
2. Both the kernel expectation `E_{P_t}[V(W_t)]` and the pathwise expectation `E[V(W_t)]`
   converge exponentially fast to `E_π[V]`. -/
theorem thm_as_convergence {K d : ℕ} (hK : 0 < K) (hd : 0 < d) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (hlt : γ < gammaStar α_self A)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (w₀ : JointState K d) :
    let π := coupledStationaryMeasure d α_self γ A Φ σ₀
    (∀ᵐ γp ∂(coupledPathLaw d α_self γ A Φ σ₀ w₀),
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, jointLyapunov (γp t.toNNReal))
        atTop (𝓝 (∫ y, jointLyapunov y ∂π))) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      |∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀) -
        ∫ y, jointLyapunov y ∂π| ≤ C * Real.exp (-c * t)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : (Fin K × Fin d) → ℝ≥0 → Ω → ℝ},
      IsIndepBrownian B P →
      (∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          jointLyapunov (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t.toNNReal ω))
        atTop (𝓝 (∫ y, jointLyapunov y ∂π))) ∧
      (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        Integrable (fun ω ↦
          jointLyapunov (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t.toNNReal ω)) P ∧
        |∫ ω, jointLyapunov (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t.toNNReal ω) ∂P -
          ∫ y, jointLyapunov y ∂π| ≤ C * Real.exp (-c * t))) := by
  intro π
  have hM := (isHurwitzStable_neg_jointDriftMatrix_iff hK hd hα hγ hA).mpr hlt
  have hV_cont : Continuous (jointLyapunov (K := K) (d := d)) := by
    have heq : jointLyapunov (K := K) (d := d) = fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
      funext jointLyapunov_eq_half_norm_sq
    rw [heq]; fun_prop
  have hV_lip : ∃ C ≥ 0, ∀ y z : JointState K d,
      |jointLyapunov y - jointLyapunov z| ≤ C * (1 + ‖y‖ + ‖z‖) * ‖y - z‖ :=
    ⟨1 / 2, by norm_num, jointLyapunov_quadLipschitz K d⟩
  have hphase := phase_stable_regime hK hd hα hγ hA hlt Φ σ₀
  obtain ⟨C, c, hC_pos, hc_pos, hbd⟩ := hphase.2.2.2.1 w₀
  refine ⟨?_, ⟨C, c, hC_pos, hc_pos, hbd⟩, ?_⟩
  · dsimp [π]; rw [coupledPathLaw_def, coupledStationaryMeasure_def]
    exact ae_tendsto_timeAvg_multivariateOUPathLaw hM _ σ₀ hV_cont hV_lip w₀
  · intro Ω _ P B hB
    refine ⟨?_, ⟨C, c, hC_pos, hc_pos, fun t ht ↦ ?_⟩⟩
    · simp_rw [coupledPathwiseSol_def]
      dsimp [π]; rw [coupledStationaryMeasure_def]
      exact hB.ae_tendsto_timeAvg_multivariateOUPathwise hM _ σ₀ hV_cont hV_lip w₀
    · have hlaw := hB.hasLaw_multivariateOUPathwise
        (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ w₀ t.toNNReal
      have hV_int_kern : Integrable (jointLyapunov (K := K) (d := d))
          (multivariateOUKernel (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀
            t.toNNReal w₀) := by
        rw [multivariateOUKernel_of_nonneg _ _ σ₀ t.toNNReal.coe_nonneg]
        exact integrable_jointLyapunov_of_isGaussian _
      have hV_int_P : Integrable (fun ω ↦
          jointLyapunov (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t.toNNReal ω)) P := by
        have hcomp : Integrable (fun ω ↦ jointLyapunov (multivariateOUPathwise
            (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ w₀ B t.toNNReal ω)) P :=
          hlaw.integrable_comp hV_int_kern
        simpa only [coupledPathwiseSol_def] using hcomp
      have heq_int : ∫ ω, jointLyapunov
            (coupledPathwiseSol d α_self γ A Φ σ₀ w₀ B t.toNNReal ω) ∂P =
          ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀) := by
        simp_rw [coupledPathwiseSol_def]
        rw [coupledKernel_def]
        conv_rhs => rw [← Real.coe_toNNReal t ht]
        rw [← hlaw.integral_comp hV_cont.aestronglyMeasurable]
        rfl
      exact ⟨hV_int_P, by rw [heq_int]; exact hbd t ht⟩

/-- Explicit genuine-carrier counterexample refuting the paper's `(V(W₀) - E_π[V])⁺` factor in
Theorem 3.10 (Eq. (19)) under all standing and stability assumptions (`K = 5, d = 1`,
`A = completeAdjacency 5`, `α_self = 1`, `γ = 0`, `Φ = 0`, `σ₀ = 1`, `w₀ = 0`): for **every**
`C, c : ℝ` and **every** `t ≥ 0`, `(V(w₀) - E_π[V])⁺ = 0` while
`|E[V(W_t)] - E_π[V]| = (5 / 4) * exp (-2 * t) > 0`. -/
theorem counterexample_as_convergence_pos_part :
    let A := completeAdjacency 5
    let α_self : ℝ := 1
    let σ₀ : ℝ := 1
    let γ : ℝ := 0
    let Φ : EuclideanSpace ℝ (Fin 1) := 0
    let Φ_max : ℝ := 0
    let ε₀ : ℝ := 1
    let w₀ : JointState 5 1 := 0
    let π := coupledStationaryMeasure 1 α_self γ A Φ σ₀
    IsAdmissibleAdjacency A ∧ 0 < α_self ∧ 0 < σ₀ ∧ 0 ≤ γ ∧ γ < gammaCert α_self A ∧
      ‖Φ‖ ≤ Φ_max ∧ 0 < ε₀ ∧ ε₀ < 2 * (α_self + γ * minSymEigenvalue A) ∧
      max (jointLyapunov w₀ - ∫ y, jointLyapunov y ∂π) 0 = 0 ∧
      ∀ t : ℝ, 0 ≤ t → ∀ C c : ℝ,
        ¬ (|∫ y, jointLyapunov y ∂(coupledKernel 1 α_self γ A Φ σ₀ t w₀) -
            ∫ y, jointLyapunov y ∂π| ≤
          C * Real.exp (-c * t) * max (jointLyapunov w₀ - ∫ y, jointLyapunov y ∂π) 0) := by
  intro A α_self σ₀ γ Φ Φ_max ε₀ w₀ π
  have hA := isAdmissibleAdjacency_completeAdjacency (K := 5) (by decide)
  have hmin : minSymEigenvalue A = -1 / 4 := minSymEigenvalue_completeAdjacency_five
  have hcert : gammaCert α_self A = 4 := by rw [gammaCert_def, hmin]; norm_num [α_self]
  have hπ_val : ∫ y, jointLyapunov y ∂π = 5 / 4 := by
    rw [(thm_noise_floor.{0} (K := 5) (d := 1) (by norm_num [α_self]) A σ₀).2.2.2.2.2.2.2.2.1,
      honestNoiseFloor_def]
    norm_num [α_self, σ₀]
  have hmax0 : max (jointLyapunov w₀ - ∫ y, jointLyapunov y ∂π) 0 = 0 := by
    rw [show jointLyapunov w₀ = 0 from jointLyapunov_zero, hπ_val]; norm_num
  have hM : jointDriftMatrix 1 α_self γ A =
      α_self • (1 : Matrix (Fin 5 × Fin 1) (Fin 5 × Fin 1) ℝ) := by
    rw [jointDriftMatrix_def, zero_smul, add_zero]
  have hb : jointForcing γ A Φ = 0 := by ext ⟨_, _⟩; simp [jointForcing_def, γ]
  refine ⟨hA, by norm_num [α_self], by norm_num [σ₀], by norm_num [γ],
    by rw [hcert]; norm_num [γ], by simp [Φ, Φ_max], by norm_num [ε₀],
    by rw [hmin]; norm_num [α_self, γ, ε₀], hmax0, fun t ht C c hle ↦ ?_⟩
  have hk_val : ∫ y, jointLyapunov y ∂(coupledKernel 1 α_self γ A Φ σ₀ t w₀) =
      (5 / 4 : ℝ) * (1 - Real.exp (-2 * t)) := by
    rw [coupledKernel_def, hM, hb]
    simp_rw [jointLyapunov_eq_half_norm_sq, integral_const_mul]
    rw [integral_norm_sq_multivariateOUKernel _ _ _ ht,
      multivariateOUMean_smul_one (α_self := α_self) (by norm_num [α_self]),
      multivariateOUCov_smul_one (α_self := α_self) (by norm_num [α_self]) σ₀ ht]
    simp only [w₀, smul_zero, add_zero, norm_zero, zero_pow two_ne_zero, zero_add,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    dsimp [α_self, σ₀]
    rw [show (-2 * (1 : ℝ) * t) = -2 * t by ring]; ring
  rw [hmax0, hk_val, hπ_val, mul_zero] at hle
  have hdiff : |(5 / 4 : ℝ) * (1 - Real.exp (-2 * t)) - 5 / 4| =
      (5 / 4 : ℝ) * Real.exp (-2 * t) := by
    rw [show (5 / 4 : ℝ) * (1 - Real.exp (-2 * t)) - 5 / 4 = -((5 / 4 : ℝ) * Real.exp (-2 * t))
        by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _)]
  rw [hdiff] at hle
  linarith [Real.exp_pos (-2 * t)]

/-- Exact theoretical meta-parameter perturbation shift for Stage 5 / Numerical Study C4
(`jlp.tex:1474-1478, 1835-1892`): injecting `ΔΦ` into `Φ` shifts the generator `L V(w)` by
`γ * ∑ k, ⟪W^k, ΔΦ⟫`. -/
theorem coupledGenerator_jointLyapunov_add_phi {K d : ℕ} (α_self γ : ℝ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    (Φ ΔΦ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (w : JointState K d) :
    coupledGenerator α_self γ A (Φ + ΔΦ) σ₀ jointLyapunov w -
      coupledGenerator α_self γ A Φ σ₀ jointLyapunov w =
        γ * ∑ k : Fin K, ⟪agentSlice w k, ΔΦ⟫_ℝ := by
  rw [coupledGenerator_jointLyapunov, coupledGenerator_jointLyapunov,
    couplingTerm_eq γ hA (Φ + ΔΦ) w, couplingTerm_eq γ hA Φ w]
  simp_rw [inner_add_right, Finset.sum_add_distrib]
  ring

/-- Joint non-vacuity witness instantiating `thm_stability` and `thm_as_convergence` on `K = 5,
d = 1` with `starAdjacency 5`, `α_self = 1 / 10`, `γ = 1 / 25 < gammaCert = 2 / 25`,
`Φ = single 0 (3 / 10)`, `σ₀ = 1 / 20`, `ε₀ = 1 / 100`, and `canonicalWienerFamilyProcess`. -/
theorem nonVacuity_lyapunov_joint_five :
    let A := starAdjacency 5
    let α_self : ℝ := 1 / 10
    let γ : ℝ := 1 / 25
    let Φ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 10)
    let σ₀ : ℝ := 1 / 20
    let ε₀ : ℝ := 1 / 100
    let w₀ : JointState 5 1 := 0
    let π := coupledStationaryMeasure 1 α_self γ A Φ σ₀
    IsAdmissibleAdjacency A ∧
      γ < gammaCert α_self A ∧
      ε₀ < 2 * (α_self + γ * minSymEigenvalue A) ∧
      0 < lyapunovEffectiveRate α_self γ A ε₀ ∧
      0 < lyapunovDriftConstant 5 1 γ (3 / 10) σ₀ ε₀ ∧
      (∀ w : JointState 5 1, coupledGenerator α_self γ A Φ σ₀ jointLyapunov w ≤
        -lyapunovEffectiveRate α_self γ A ε₀ * jointLyapunov w +
          lyapunovDriftConstant 5 1 γ (3 / 10) σ₀ ε₀) ∧
      ∫ w, coupledGenerator α_self γ A Φ σ₀ jointLyapunov w ∂π = 0 ∧
      ∫ w, jointLyapunov w ∂π ≤
        lyapunovDriftConstant 5 1 γ (3 / 10) σ₀ ε₀ / lyapunovEffectiveRate α_self γ A ε₀ ∧
      (∀ᵐ ω ∂(canonicalWienerFamilyMeasure (Fin 5 × Fin 1)),
        Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, jointLyapunov (coupledPathwiseSol 1 α_self γ
          A Φ σ₀ w₀ (canonicalWienerFamilyProcess (Fin 5 × Fin 1)) t.toNNReal ω))
          atTop (𝓝 (∫ y, jointLyapunov y ∂π))) := by
  intro A α_self γ Φ σ₀ ε₀ w₀ π
  have hA := isAdmissibleAdjacency_starAdjacency (K := 5) (by decide)
  have hcert_val : gammaCert α_self A = 2 / 25 := gammaCert_starAdjacency_five
  have hcert : γ < gammaCert α_self A := by rw [hcert_val]; norm_num [γ]
  have hmin : minSymEigenvalue A = -5 / 4 := minSymEigenvalue_starAdjacency_five
  have hε_lt : ε₀ < 2 * (α_self + γ * minSymEigenvalue A) := by
    rw [hmin]; norm_num [α_self, γ, ε₀]
  have hΦ : ‖Φ‖ ≤ (3 / 10 : ℝ) := by simp [Φ]
  have hstab := thm_stability (K := 5) (d := 1) (α_self := α_self) (γ := γ)
    (Φ_max := 3 / 10) (σ₀ := σ₀) (ε₀ := ε₀) (by decide) (by decide)
    (by norm_num [α_self]) (by norm_num [σ₀]) (by norm_num [γ]) hA hΦ hcert
    (by norm_num [ε₀]) hε_lt
  have hconv := thm_as_convergence (K := 5) (d := 1) (by decide) (by decide)
    (by norm_num [α_self]) (by norm_num [γ]) hA
    (lt_gammaStar_of_lt_gammaCert (by decide) (by norm_num [α_self]) hA hcert) Φ σ₀ w₀
  exact ⟨hA, hcert, hε_lt, hstab.1, hstab.2.1, hstab.2.2.1, hstab.2.2.2.2.2.2.2.2.2.1,
    hstab.2.2.2.2.2.2.2.2.2.2.1,
    (hconv.2.2 (isIndepBrownian_canonicalWienerFamilyProcess (Fin 5 × Fin 1))).1⟩

end Papers.arxiv_2608_09087
