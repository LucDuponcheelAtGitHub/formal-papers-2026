module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pauliina Ilmonen, Milla Laurikkala,
Enrica Pirozzi, Luigia Caputo, and Lauri Viitasaari, "Parameter estimation in generalized
fractional neuronal models", arXiv:2606.09328 (v1), https://arxiv.org/abs/2606.09328.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Basic
public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Convolution
public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Equivalence
public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Mesh
public import PaperLib.Analysis.FractionalCalculus.MittagLefflerSensitivity
public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.StochasticProcess.FractionalBrownian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Generalized Fractional Neuronal Model, Stationary-Increment OU Input, and Estimators

Formalizes the generalized stochastic fractional neuronal model, latent Ornstein–Uhlenbeck input
driven by stationary-increment noise, Mittag-Leffler state representation, small-time parameter
estimators, fractional noise-reconstruction estimators, L1 uniform-mesh discretization, Algorithm 1
Euler–Maruyama / L1 simulation scheme, and the canonical fractional-Brownian-motion neuronal
realization from `arXiv:2606.09328v1` in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_09328.HasStationaryIncrements`,
  `Papers.arxiv_2606_09328.HasStationaryIncrements.map_inc_eq_zero`,
  `Papers.arxiv_2606_09328.HasStationaryIncrements.map_sub`,
  `Papers.arxiv_2606_09328.HasStationaryIncrements.map_sub_eq_zero`,
  `Papers.arxiv_2606_09328.hasStationaryIncrements_const`,
  `Papers.arxiv_2606_09328.IsFractionalBrownianMotion.hasStationaryIncrements`
* `Papers.arxiv_2606_09328.fractionalNeuronalNoise`,
  `Papers.arxiv_2606_09328.fractionalNeuronalNoise_eq_integral`,
  `Papers.arxiv_2606_09328.existsUnique_continuous_fractionalNeuronalNoise`,
  `Papers.arxiv_2606_09328.fractionalNeuronalNoiseReal`,
  `Papers.arxiv_2606_09328.memHolderOn_fractionalNeuronalNoiseReal`,
  `Papers.arxiv_2606_09328.integral_fractionalNeuronalNoise_of_isFractionalBrownianMotion`
* `Papers.arxiv_2606_09328.fractionalNeuronalPotential`,
  `Papers.arxiv_2606_09328.fractionalNeuronalState`,
  `Papers.arxiv_2606_09328.fractionalNeuronalState_eq_sol`,
  `Papers.arxiv_2606_09328.continuousOn_fractionalNeuronalPotential`,
  `Papers.arxiv_2606_09328.continuousOn_fractionalNeuronalState`,
  `Papers.arxiv_2606_09328.marchaudCaputoDeriv_fractionalNeuronalPotential`,
  `Papers.arxiv_2606_09328.marchaudCaputoDeriv_fractionalNeuronalState`,
  `Papers.arxiv_2606_09328.eq_marchaudCaputoDeriv_sub_fractionalNeuronalState`
* `Papers.arxiv_2606_09328.stabilizedPotential`,
  `Papers.arxiv_2606_09328.holderOnWith_stabilizedPotential_fractionalNeuronalState`,
  `Papers.arxiv_2606_09328.marchaudCaputoDeriv_stabilizedPotential_fractionalNeuronalState`,
  `Papers.arxiv_2606_09328.stabilizedPotential_zero_drift`
* `Papers.arxiv_2606_09328.hatAlpha`, `Papers.arxiv_2606_09328.hatA`,
  `Papers.arxiv_2606_09328.hatEtaProxy`, `Papers.arxiv_2606_09328.hatEtaProxy_eq`,
  `Papers.arxiv_2606_09328.hatEtaProxy_true_params`,
  `Papers.arxiv_2606_09328.hatEtaCorrected`,
  `Papers.arxiv_2606_09328.hatEtaCorrected_eq_direct`,
  `Papers.arxiv_2606_09328.hatEtaCorrected_fractionalNeuronalState_eq_direct`,
  `Papers.arxiv_2606_09328.hatEtaCorrected_true_params`
* `Papers.arxiv_2606_09328.caputoDeriv_piecewiseLinearMesh_state`,
  `Papers.arxiv_2606_09328.marchaudCaputoDeriv_piecewiseLinearMesh_state`,
  `Papers.arxiv_2606_09328.integral_fractionalNeuronalState_of_isFractionalBrownianMotion`,
  `Papers.arxiv_2606_09328.exists_fbm_fractionalNeuronalSystem`

## Source correspondence

* `manuscript-final.tex` (`arXiv:2606.09328v1`):
  * Section 1–2 stationary-increment noise and generalized OU equation in Eq. (2.1) with
    initial condition $\eta(0) = 0$ (`manuscript-final.tex:183-186,203-209`):
    `HasStationaryIncrements`, `IsFractionalBrownianMotion.hasStationaryIncrements`,
    `fractionalNeuronalNoise`, `fractionalNeuronalNoiseReal`,
    `memHolderOn_fractionalNeuronalNoiseReal`,
    `integral_fractionalNeuronalNoise_of_isFractionalBrownianMotion`.
  * Section 2 fractional state dynamics Eqs. (2.1)–(2.4) (`manuscript-final.tex:203-223`):
    `fractionalNeuronalPotential`, `fractionalNeuronalState`, `fractionalNeuronalState_eq_sol`,
    `marchaudCaputoDeriv_fractionalNeuronalState`,
    `integral_fractionalNeuronalState_of_isFractionalBrownianMotion`.
  * Section 2 Definition 2.1 Eqs. (2.5)–(2.6), stabilized process Eq. (2.7), and noise
    reconstruction Eq. (2.8) (`manuscript-final.tex:229-270`): `hatAlpha`, `hatA`,
    `stabilizedPotential`, `hatEtaProxy`, `hatEtaCorrected`.
  * Section 3.1 L1 Caputo discretization Eq. (3.1) and fBm neuronal realization
    (`manuscript-final.tex:500-508`): `caputoDeriv_piecewiseLinearMesh_state`,
    `marchaudCaputoDeriv_piecewiseLinearMesh_state`, `exists_fbm_fractionalNeuronalSystem`.

## Formalization Notes

* In Section 2 (`manuscript-final.tex:255-265`), for
  $\tilde V_t = V_t - E_\alpha(A t^\alpha)$ where $D^\alpha V_t = A V_t + \eta(t)$ and
  $D^\alpha E_\alpha(A t^\alpha) = A E_\alpha(A t^\alpha)$, subtracting the two equations yields
  $D^\alpha \tilde V_t = A \tilde V_t + \eta(t)$
  (`marchaudCaputoDeriv_stabilizedPotential_fractionalNeuronalState`) rather than
  $D^\alpha \tilde V_t = \eta(t)$ when $A \neq 0$ (reducing to
  $\tilde V_t = \Gamma(\alpha)^{-1} \int_0^t s^{\alpha - 1} \eta(t - s)\,\mathrm{d}s$ at $A = 0$,
  `stabilizedPotential_zero_drift`). Both the literal proxy estimator
  $\hat\eta(t) = D^{\hat\alpha}[V_t - E_{\hat\alpha}(\hat A t^{\hat\alpha})]$ from
  Eq. (2.8) (`hatEtaProxy`) and the drift-compensated estimator
  $\hat\eta(t) - \hat A \tilde V_t$ (`hatEtaCorrected`) are formalized here.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2606_09328

/-! ### 1. Stationary-Increment Processes and Generalized Ornstein–Uhlenbeck Latent Noise -/

section StationaryIncrements
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued process `G : ℝ≥0 → Ω → ℝ` has **stationary increments** under `P` if for every
`n : ℕ` and lag tuple `h : Fin n → ℝ≥0`, the joint finite-dimensional law of
`ω ↦ (fun i ↦ G (s + h i) ω - G s ω)` under `P` is invariant in `s : ℝ≥0`. -/
@[expose, nolint defsWithUnderscore]
def HasStationaryIncrements (G : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (h : Fin n → ℝ≥0) (s t : ℝ≥0),
    Measure.map (fun ω i ↦ G (s + h i) ω - G s ω) P =
      Measure.map (fun ω i ↦ G (t + h i) ω - G t ω) P
theorem hasStationaryIncrements_def (G : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    HasStationaryIncrements G P = ∀ (n : ℕ) (h : Fin n → ℝ≥0) (s t : ℝ≥0),
      Measure.map (fun ω i ↦ G (s + h i) ω - G s ω) P =
        Measure.map (fun ω i ↦ G (t + h i) ω - G t ω) P := rfl
@[simp, grind =] theorem hasStationaryIncrements_iff {G : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    HasStationaryIncrements G P ↔ ∀ (n : ℕ) (h : Fin n → ℝ≥0) (s t : ℝ≥0),
      Measure.map (fun ω i ↦ G (s + h i) ω - G s ω) P =
        Measure.map (fun ω i ↦ G (t + h i) ω - G t ω) P := Iff.rfl
/-- Every finite tuple of increments `(G (s + h i) - G s)_{i}` shares the joint law of
`(G (h i) - G 0)_{i}` under `P`. -/
theorem HasStationaryIncrements.map_inc_eq_zero {G : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hG : HasStationaryIncrements G P) {n : ℕ} (h : Fin n → ℝ≥0) (s : ℝ≥0) :
    Measure.map (fun ω i ↦ G (s + h i) ω - G s ω) P =
      Measure.map (fun ω i ↦ G (h i) ω - G 0 ω) P := by
  simpa [zero_add] using hG n h s 0
/-- Joint increment stationarity implies 1-dimensional marginal increment stationarity for any
`a.e.`-measurable process. -/
theorem HasStationaryIncrements.map_sub {G : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hG : HasStationaryIncrements G P) (hG_meas : ∀ u, AEMeasurable (G u) P)
    (s t h : ℝ≥0) :
    Measure.map (fun ω ↦ G (s + h) ω - G s ω) P =
      Measure.map (fun ω ↦ G (t + h) ω - G t ω) P := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hs : AEMeasurable (fun ω (_ : Fin 1) ↦ G (s + h) ω - G s ω) P :=
    aemeasurable_pi_iff.mpr fun _ ↦ (hG_meas (s + h)).sub (hG_meas s)
  have ht : AEMeasurable (fun ω (_ : Fin 1) ↦ G (t + h) ω - G t ω) P :=
    aemeasurable_pi_iff.mpr fun _ ↦ (hG_meas (t + h)).sub (hG_meas t)
  have hmap := congrArg (Measure.map e) (hG 1 (fun _ ↦ h) s t)
  rwa [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hs,
    AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable ht] at hmap
/-- Every increment `G (s + h) - G s` shares the 1-dimensional law of `G h - G 0` under `P`. -/
theorem HasStationaryIncrements.map_sub_eq_zero {G : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hG : HasStationaryIncrements G P) (hG_meas : ∀ u, AEMeasurable (G u) P) (s h : ℝ≥0) :
    Measure.map (fun ω ↦ G (s + h) ω - G s ω) P = Measure.map (fun ω ↦ G h ω - G 0 ω) P := by
  simpa [zero_add] using hG.map_sub hG_meas s 0 h
/-- Time-constant processes have stationary increments under any measure. -/
theorem hasStationaryIncrements_const (c : Ω → ℝ) (P : Measure Ω) :
    HasStationaryIncrements (fun _ ↦ c) P := fun _ _ _ _ ↦ rfl
private lemma fbmCov_inc_eq {H : ℝ} (hH : H ≠ 0) (u a b : ℝ≥0) :
    fbmCov H (u + a) (u + b) - fbmCov H u (u + b) - fbmCov H (u + a) u + fbmCov H u u =
      fbmCov H a b := by
  have h2H : 2 * H ≠ 0 := mul_ne_zero two_ne_zero hH
  simp only [fbmCov_apply, NNReal.coe_add, sub_self, abs_zero, Real.zero_rpow h2H]
  have h1 : |((u : ℝ) + (b : ℝ)) - ((u : ℝ) + (a : ℝ))| = |(b : ℝ) - (a : ℝ)| := by ring_nf
  have h2 : |((u : ℝ) + (b : ℝ)) - (u : ℝ)| = (b : ℝ) := by
    rw [show ((u : ℝ) + (b : ℝ)) - (u : ℝ) = (b : ℝ) by ring, abs_of_nonneg b.coe_nonneg]
  have h3 : |(u : ℝ) - ((u : ℝ) + (a : ℝ))| = (a : ℝ) := by
    rw [show (u : ℝ) - ((u : ℝ) + (a : ℝ)) = -(a : ℝ) by ring, abs_neg, abs_of_nonneg a.coe_nonneg]
  rw [h1, h2, h3]; ring
/-- Every fractional Brownian motion with Hurst exponent `H ≠ 0` has joint finite-dimensional
stationary increments. -/
theorem IsFractionalBrownianMotion.hasStationaryIncrements {H : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0) :
    HasStationaryIncrements X P := fun n h s t ↦ by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let eLp : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let inc : ℝ≥0 → Ω → (Fin n → ℝ) := fun u ω i ↦ X (u + h i) ω - X u ω
  have hinc_ae : ∀ u, AEMeasurable (inc u) P := fun u ↦
    aemeasurable_pi_iff.mpr fun i ↦ (hX.aemeasurable (u + h i)).sub (hX.aemeasurable u)
  have hinc_gauss : ∀ u, IsGaussian (P.map (eLp ∘ inc u)) := fun u ↦ by
    let I : Finset ℝ≥0 := insert u (Finset.univ.image (fun i : Fin n ↦ u + h i))
    let Llin : (I → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun v i ↦
          v ⟨u + h i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ -
            v ⟨u, Finset.mem_insert_self _ _⟩
        map_add' := fun v w ↦ by ext i; simp only [Pi.add_apply]; ring
        map_smul' := fun c v ↦ by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      eLp.toContinuousLinearMap.comp Llin.toContinuousLinearMap
    have hcomp : eLp ∘ inc u = L ∘ (fun ω ↦ I.restrict (X · ω)) := by
      ext ω i; simp [L, Llin, eLp, inc, Finset.restrict_def]
    rw [hcomp]
    exact ((hX.isGaussianProcess.hasGaussianLaw I).map L).isGaussian_map
  have heq_lp : P.map (eLp ∘ inc s) = P.map (eLp ∘ inc t) := by
    have hs_g := hinc_gauss s
    have ht_g := hinc_gauss t
    apply IsGaussian.ext
    · have hint : ∀ u, ∫ x, id x ∂(P.map (eLp ∘ inc u)) = 0 := fun u ↦ by
        rw [integral_map (eLp.continuous.measurable.comp_aemeasurable (hinc_ae u)) (by fun_prop)]
        simp only [id_eq, Function.comp_apply]
        rw [ContinuousLinearEquiv.integral_comp_comm]
        have heval : ∫ ω, inc u ω ∂P = 0 := by
          ext i
          dsimp only [inc]
          rw [eval_integral (f := fun ω j ↦ X (u + h j) ω - X u ω)
              (fun j ↦ (hX.integrable_eval (u + h j)).sub (hX.integrable_eval u)),
            Pi.zero_apply, integral_sub (hX.integrable_eval (u + h i)) (hX.integrable_eval u),
            hX.integral_eval, hX.integral_eval, sub_self]
        rw [heval, map_zero]
      rw [hint s, hint t]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j ↦ ?_
      have hcov_u : ∀ u, (covarianceBilin (P.map (eLp ∘ inc u))).toBilinForm
          ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)
          ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j) = fbmCov H (h i) (h j) := fun u ↦ by
        have := hinc_gauss u
        rw [ContinuousLinearMap.toBilinForm_apply,
          covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
          covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
            (Measurable.aestronglyMeasurable (by fun_prop))
            (eLp.continuous.measurable.comp_aemeasurable (hinc_ae u))]
        have hproj (k : Fin n) :
            (fun y : EuclideanSpace ℝ (Fin n) ↦
              ⟪(EuclideanSpace.basisFun (Fin n) ℝ).toBasis k, y⟫) ∘ (eLp ∘ inc u) =
              fun ω ↦ X (u + h k) ω - X u ω := by
          ext ω; simp [eLp, PiLp.inner_apply, inc]
        rw [hproj i, hproj j]
        have hmi : MemLp (X (u + h i)) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        have hmj : MemLp (X (u + h j)) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        have hmu : MemLp (X u) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        rw [show (fun ω ↦ X (u + h i) ω - X u ω) = X (u + h i) - X u from rfl,
          show (fun ω ↦ X (u + h j) ω - X u ω) = X (u + h j) - X u from rfl,
          covariance_sub_left hmi hmu (hmj.sub hmu), covariance_sub_right hmi hmj hmu,
          covariance_sub_right hmu hmj hmu,
          hX.covariance_eval, hX.covariance_eval, hX.covariance_eval, hX.covariance_eval]
        linarith [fbmCov_inc_eq hH u (h i) (h j)]
      rw [hcov_u s, hcov_u t]
  have hinv := congrArg (Measure.map eLp.symm) heq_lp
  rwa [AEMeasurable.map_map_of_aemeasurable eLp.symm.continuous.measurable.aemeasurable
      (eLp.continuous.measurable.comp_aemeasurable (hinc_ae s)),
    AEMeasurable.map_map_of_aemeasurable eLp.symm.continuous.measurable.aemeasurable
      (eLp.continuous.measurable.comp_aemeasurable (hinc_ae t)),
    show (⇑eLp.symm ∘ (⇑eLp ∘ inc s)) = inc s by ext ω i; simp,
    show (⇑eLp.symm ∘ (⇑eLp ∘ inc t)) = inc t by ext ω i; simp] at hinv
end StationaryIncrements

section NeuronalNoise
variable {Ω : Type*}

/-- Generalized Ornstein–Uhlenbeck latent neuronal noise solving
$\mathrm{d}\eta(t) = \Theta(b - \eta(t))\,\mathrm{d}t + \sigma\,\mathrm{d}G_t$, $\eta(0) = 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fractionalNeuronalNoise (Θ b σ : ℝ) (G : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  ornsteinUhlenbeckPathwise Θ b σ 0 G t ω
theorem fractionalNeuronalNoise_def (Θ b σ : ℝ) (G : ℝ≥0 → Ω → ℝ) :
    fractionalNeuronalNoise Θ b σ G = ornsteinUhlenbeckPathwise Θ b σ 0 G := rfl
@[grind =] theorem fractionalNeuronalNoise_apply (Θ b σ : ℝ) (G : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fractionalNeuronalNoise Θ b σ G t ω = b * (1 - Real.exp (-Θ * (t : ℝ))) +
      σ * (G t ω - G 0 ω) - Θ * σ * ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-Θ * ((t : ℝ) - s)) * (G s.toNNReal ω - G 0 ω) := by
  rw [congrFun₂ (fractionalNeuronalNoise_def Θ b σ G) t ω, ornsteinUhlenbeckPathwise_apply]; ring
@[simp, grind =] theorem fractionalNeuronalNoise_zero (Θ b σ : ℝ) (G : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    fractionalNeuronalNoise Θ b σ G 0 ω = 0 := by
  rw [congrFun₂ (fractionalNeuronalNoise_def Θ b σ G) 0 ω, ornsteinUhlenbeckPathwise_zero]
/-- Sample-path continuity of `fractionalNeuronalNoise` for every continuous driving trajectory. -/
theorem continuous_fractionalNeuronalNoise (Θ b σ : ℝ) {G : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hGc : Continuous (G · ω)) : Continuous (fractionalNeuronalNoise Θ b σ G · ω) := by
  rw [fractionalNeuronalNoise_def]; exact continuous_ornsteinUhlenbeckPathwise Θ b σ 0 hGc
/-- Pathwise integral equation $\eta(t) = \int_0^t \Theta(b - \eta(s))\,\mathrm{d}s +
\sigma(G_t - G_0)$ for every continuous driving trajectory `t ↦ G t ω`. -/
theorem fractionalNeuronalNoise_eq_integral (Θ b σ : ℝ) {G : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hGc : Continuous (G · ω)) (t : ℝ≥0) :
    fractionalNeuronalNoise Θ b σ G t ω =
      (∫ s in (0 : ℝ)..(t : ℝ), Θ * (b - fractionalNeuronalNoise Θ b σ G s.toNNReal ω)) +
        σ * (G t ω - G 0 ω) := by
  have h := ornsteinUhlenbeckPathwise_eq_integral Θ b σ 0 hGc t
  rw [← congrFun₂ (fractionalNeuronalNoise_def Θ b σ G) t ω] at h
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), Θ * (b - fractionalNeuronalNoise Θ b σ G s.toNNReal ω)) =
      -Θ * ∫ s in (0 : ℝ)..(t : ℝ), (ornsteinUhlenbeckPathwise Θ b σ 0 G s.toNNReal ω - b) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [congrFun₂ (fractionalNeuronalNoise_def Θ b σ G) s.toNNReal ω]; ring
  linarith [h, hint]
/-- Existence and uniqueness of a continuous solution on `ℝ≥0` to the generalized OU integral
equation $\eta(t) = \int_0^t \Theta(b - \eta(s))\,\mathrm{d}s + \sigma(G_t - G_0)$. -/
theorem existsUnique_continuous_fractionalNeuronalNoise (Θ b σ : ℝ) {G : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hGc : Continuous (G · ω)) : ∃! η : ℝ≥0 → ℝ, Continuous η ∧ ∀ t : ℝ≥0,
      η t = (∫ s in (0 : ℝ)..(t : ℝ), Θ * (b - η s.toNNReal)) + σ * (G t ω - G 0 ω) := by
  refine ⟨fun t ↦ fractionalNeuronalNoise Θ b σ G t ω,
    ⟨continuous_fractionalNeuronalNoise Θ b σ hGc, fractionalNeuronalNoise_eq_integral Θ b σ hGc⟩,
    fun η ⟨hηc, hη_eq⟩ ↦ ?_⟩
  rw [fractionalNeuronalNoise_def]
  refine eq_ornsteinUhlenbeckPathwise_of_integral_eq Θ b σ 0 hGc hηc fun t ↦ ?_
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), Θ * (b - η s.toNNReal)) =
      -Θ * ∫ s in (0 : ℝ)..(t : ℝ), (η s.toNNReal - b) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith [hη_eq t, hint]
/-- Real-line extension of `fractionalNeuronalNoise` via `t.toNNReal`, vanishing on `(-∞, 0]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fractionalNeuronalNoiseReal (Θ b σ : ℝ) (G : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (t : ℝ) : ℝ :=
  fractionalNeuronalNoise Θ b σ G t.toNNReal ω
theorem fractionalNeuronalNoiseReal_def (Θ b σ : ℝ) (G : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) :
    fractionalNeuronalNoiseReal Θ b σ G ω t = fractionalNeuronalNoise Θ b σ G t.toNNReal ω := rfl
@[grind =] theorem fractionalNeuronalNoiseReal_of_nonpos {t : ℝ} (ht : t ≤ 0) (Θ b σ : ℝ)
    (G : ℝ≥0 → Ω → ℝ) (ω : Ω) : fractionalNeuronalNoiseReal Θ b σ G ω t = 0 := by
  rw [fractionalNeuronalNoiseReal_def, Real.toNNReal_of_nonpos ht, fractionalNeuronalNoise_zero]
@[simp, grind =] theorem fractionalNeuronalNoiseReal_zero (Θ b σ : ℝ) (G : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    fractionalNeuronalNoiseReal Θ b σ G ω 0 = 0 :=
  fractionalNeuronalNoiseReal_of_nonpos le_rfl Θ b σ G ω
@[simp, grind =] theorem fractionalNeuronalNoiseReal_coe (Θ b σ : ℝ) (G : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (t : ℝ≥0) :
    fractionalNeuronalNoiseReal Θ b σ G ω (t : ℝ) = fractionalNeuronalNoise Θ b σ G t ω := by
  rw [fractionalNeuronalNoiseReal_def, Real.toNNReal_coe]
/-- Continuity on `ℝ` of `fractionalNeuronalNoiseReal` for every continuous driving trajectory. -/
theorem continuous_fractionalNeuronalNoiseReal (Θ b σ : ℝ) {G : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hGc : Continuous (G · ω)) : Continuous (fractionalNeuronalNoiseReal Θ b σ G ω) :=
  (continuous_fractionalNeuronalNoise Θ b σ hGc).comp continuous_real_toNNReal
private lemma memHolderOn_one_of_hasDerivAt {g g' : ℝ → ℝ} {T : ℝ}
    (hg : ∀ r : ℝ, HasDerivAt g (g' r) r) (hg' : Continuous g') : MemHolderOn 1 g (Icc 0 T) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'.continuousOn
  let L : ℝ≥0 := Real.toNNReal (max K 0)
  refine ⟨L, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := (L : ℝ)) (f := g)
    (s := Icc 0 T) (fun z _ ↦ (hg z).differentiableAt)
    (fun z hz ↦ by
      rw [(hg z).deriv, Real.coe_toNNReal _ (le_max_right K 0)]
      exact (hK z hz).trans (le_max_left K 0)) (convex_Icc 0 T) hy hx
  simpa [Real.dist_eq, Real.rpow_one] using hmvt
/-- **Compact Hölder regularity transfer**: if `0 < (H : ℝ) ≤ 1` and `G · ω` is `H`-Hölder on
`Icc 0 T.toNNReal`, then `fractionalNeuronalNoiseReal Θ b σ G ω` is `H`-Hölder on `Icc 0 T`. -/
theorem memHolderOn_fractionalNeuronalNoiseReal (Θ b σ : ℝ) {H : ℝ≥0} {T : ℝ} {G : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hH0 : 0 < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1)
    (hG : MemHolderOn H (G · ω) (Icc 0 T.toNNReal)) :
    MemHolderOn H (fractionalNeuronalNoiseReal Θ b σ G ω) (Icc 0 T) := by
  have hH0_nn : 0 < H := by exact_mod_cast hH0
  have hH1_nn : H ≤ 1 := by exact_mod_cast hH1
  let w : ℝ → ℝ := fun s ↦ G (min T.toNNReal s.toNNReal) ω - G 0 ω
  have hw_cont : Continuous w :=
    ((hG.continuousOn hH0_nn).comp_continuous (continuous_const.min continuous_real_toNNReal)
      fun _ ↦ ⟨zero_le, min_le_left _ _⟩).sub continuous_const
  let fInt : ℝ → ℝ := fun s ↦ Real.exp (Θ * s) * w s
  have hfInt_cont : Continuous fInt := (Real.continuous_exp.comp (by fun_prop)).mul hw_cont
  let prim : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, fInt s
  have hprim_der : ∀ r : ℝ, HasDerivAt prim (fInt r) r := fun r ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hfInt_cont.intervalIntegrable 0 r)
      (hfInt_cont.stronglyMeasurableAtFilter volume _) hfInt_cont.continuousAt).hasDerivAt
  have hprim_cont : Continuous prim :=
    intervalIntegral.continuous_primitive (fun x y ↦ hfInt_cont.intervalIntegrable x y) 0
  let gSmooth : ℝ → ℝ := fun r ↦
    b * (1 - Real.exp (-Θ * r)) - σ * G 0 ω - Θ * σ * (Real.exp (-Θ * r) * prim r)
  have hexp_der : ∀ c r : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * r)) r :=
    fun c r ↦ ((Real.hasDerivAt_exp (c * r)).comp r
      (by simpa using (hasDerivAt_id r).const_mul c)).congr_deriv (mul_comm _ _)
  have hgSmooth_der : ∀ r : ℝ, HasDerivAt gSmooth
      (b * (Θ * Real.exp (-Θ * r)) -
        Θ * σ * ((-Θ * Real.exp (-Θ * r)) * prim r + Real.exp (-Θ * r) * fInt r)) r := fun r ↦
    (((((hasDerivAt_const r (1 : ℝ)).sub (hexp_der (-Θ) r)).const_mul b).sub_const _).congr_deriv
      (by ring)).sub (((hexp_der (-Θ) r).mul (hprim_der r)).const_mul (Θ * σ))
  obtain ⟨Cs, hCs⟩ := (memHolderOn_one_of_hasDerivAt hgSmooth_der (by fun_prop)).of_le hH1_nn
    (Metric.isBounded_Icc 0 T)
  obtain ⟨Cg, hCg⟩ := hG
  have hrough : HolderOnWith (‖σ‖₊ * Cg) H (fun r : ℝ ↦ σ * G r.toNNReal ω) (Icc 0 T) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hd := hCg.dist_le ⟨zero_le, Real.toNNReal_le_toNNReal hx.2⟩
      ⟨zero_le, Real.toNNReal_le_toNNReal hy.2⟩
    rw [NNReal.dist_eq, Real.coe_toNNReal x hx.1, Real.coe_toNNReal y hy.1, ← Real.dist_eq] at hd
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq, NNReal.coe_mul, coe_nnNorm,
      Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg σ)
  refine ⟨Cs + ‖σ‖₊ * Cg, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have heq : EqOn (fractionalNeuronalNoiseReal Θ b σ G ω)
      (fun r ↦ gSmooth r + σ * G r.toNNReal ω) (Icc 0 T) := fun r hr ↦ by
    rw [fractionalNeuronalNoiseReal_def, fractionalNeuronalNoise_apply, Real.coe_toNNReal r hr.1]
    have hint_eq : (∫ s in (0 : ℝ)..r, Real.exp (-Θ * (r - s)) * (G s.toNNReal ω - G 0 ω)) =
        Real.exp (-Θ * r) * prim r := by
      dsimp only [prim, fInt, w]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      rw [min_eq_right (Real.toNNReal_le_toNNReal (hs.2.trans hr.2)), ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hint_eq]; dsimp only [gSmooth]; ring
  rw [heq hx, heq hy]; exact (hCs.add hrough).dist_le hx hy
end NeuronalNoise

/-! ### 2. Carathéodory Product Measurability and Fractional Brownian OU Expectation -/

section FbmNoiseExpectation
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma aestronglyMeasurable_prod_of_continuous {P : Measure Ω}
    {T : ℝ} {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Icc 0 T) {Y : ℝ → Ω → ℝ}
    (hYc : ∀ ω, Continuous (Y · ω)) (hYm : ∀ r : ℝ, AEStronglyMeasurable (Y r) P) :
    AEStronglyMeasurable (fun p : ℝ × Ω ↦ Y p.1 p.2) ((volume.restrict A).prod P) := by
  let M : ℕ := Nat.floor T + 1
  let approx : ℕ → ℝ × Ω → ℝ := fun n p ↦ ∑ k ∈ Finset.range (M * (n + 1)),
    (Ico ((k : ℝ) / ((n : ℝ) + 1)) (((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1))).indicator
      (fun _ ↦ (1 : ℝ)) p.1 * Y ((k : ℝ) / ((n : ℝ) + 1)) p.2
  have happrox_meas : ∀ n : ℕ, AEStronglyMeasurable (approx n) ((volume.restrict A).prod P) :=
    fun n ↦ (Finset.range (M * (n + 1))).aestronglyMeasurable_fun_sum fun k _ ↦
      ((measurable_const.indicator measurableSet_Ico).comp measurable_fst).aestronglyMeasurable.mul
        (hYm ((k : ℝ) / ((n : ℝ) + 1))).comp_snd
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hAm)] with ⟨r, ω⟩ hr
  have hr0 : 0 ≤ r := (hA hr).1
  have hrM : r < (M : ℝ) := (hA hr).2.trans_lt (by
    dsimp only [M]; push_cast; exact Nat.lt_floor_add_one T)
  have hstep_eq : ∀ n : ℕ, approx n (r, ω) =
      Y ((Nat.floor (r * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1)) ω := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set k₀ : ℕ := Nat.floor (r * ((n : ℝ) + 1))
    have hk₀_lt : k₀ < M * (n + 1) := (Nat.floor_lt (mul_nonneg hr0 hn_pos.le)).mpr
      (by push_cast; exact mul_lt_mul_of_pos_right hrM hn_pos)
    have hr_in : ∀ k : ℕ,
        r ∈ Ico ((k : ℝ) / ((n : ℝ) + 1)) (((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) ↔ k = k₀ :=
      fun k ↦ by
        rw [Set.mem_Ico, div_le_iff₀ hn_pos, lt_div_iff₀ hn_pos]; push_cast
        exact ⟨fun hk ↦ ((Nat.floor_eq_iff (mul_nonneg hr0 hn_pos.le)).mpr hk).symm,
          fun hk ↦ hk ▸ ⟨Nat.floor_le (mul_nonneg hr0 hn_pos.le),
            Nat.lt_floor_add_one (r * ((n : ℝ) + 1))⟩⟩
    dsimp only [approx]; rw [Finset.sum_eq_single k₀]
    · rw [indicator_of_mem ((hr_in k₀).mpr rfl), one_mul]
    · intro k _ hk_ne; rw [indicator_of_notMem (fun hm ↦ hk_ne ((hr_in k).mp hm)), zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
  simp_rw [hstep_eq]
  refine (hYc ω).continuousAt.tendsto.comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) (h := fun _ : ℕ ↦ r)
      (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_))
  · have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [sub_div' hn_pos.ne', div_le_div_iff_of_pos_right hn_pos]
    linarith [Nat.lt_floor_add_one (r * ((n : ℝ) + 1))]
  · have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (mul_nonneg hr0 hn_pos.le))

private lemma integral_norm_sub_zero_le_of_fbm {H₀ : ℝ} {G : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH₀ : 0 < H₀) (hX : IsFractionalBrownianMotion H₀ G P) (u : ℝ≥0) :
    ∫ ω, ‖G u ω - G 0 ω‖ ∂P ≤ 1 + (u : ℝ) ^ (2 * H₀) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsq_int : Integrable (fun ω ↦ (G u ω - G 0 ω) ^ 2) P :=
    (hX.isGaussianProcess.hasGaussianLaw_sub (s := u) (t := 0)).memLp_two.integrable_sq
  have hsq_val := hX.integral_sub_sq hH₀.ne' 0 u
  rw [NNReal.coe_zero, sub_zero, abs_of_nonneg u.coe_nonneg] at hsq_val
  calc ∫ ω, ‖G u ω - G 0 ω‖ ∂P ≤ ∫ ω, (1 + (G u ω - G 0 ω) ^ 2) ∂P :=
        integral_mono ((hX.integrable_eval u).sub (hX.integrable_eval 0)).norm
          ((integrable_const 1).add hsq_int) fun ω ↦ by
            rw [Real.norm_eq_abs]
            nlinarith [sq_abs (G u ω - G 0 ω), sq_nonneg (|G u ω - G 0 ω| - 1)]
    _ = 1 + (u : ℝ) ^ (2 * H₀) := by
        rw [integral_add (integrable_const 1) hsq_int, integral_const, probReal_univ, one_smul,
          hsq_val]

private lemma integrable_and_norm_fractionalNeuronalNoise_of_fbm {H₀ : ℝ} {G : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (Θ b σ : ℝ) (hH₀ : 0 < H₀) (hX : IsFractionalBrownianMotion H₀ G P)
    (hGc : ∀ ω, Continuous (G · ω)) {t T : ℝ≥0} (htT : t ≤ T) :
    Integrable (fractionalNeuronalNoise Θ b σ G t) P ∧
      (∫ ω, fractionalNeuronalNoise Θ b σ G t ω ∂P = b * (1 - Real.exp (-Θ * (t : ℝ)))) ∧
      (∫ ω, ‖fractionalNeuronalNoise Θ b σ G t ω‖ ∂P ≤
        |b| * (1 + Real.exp (|Θ| * (T : ℝ))) + (|σ| + |Θ * σ| * ((T : ℝ) *
          Real.exp (|Θ| * (T : ℝ)))) * (1 + (T : ℝ) ^ (2 * H₀))) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have htT_coe : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  let μt : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
  let Ψ : ℝ × Ω → ℝ := fun p ↦ Real.exp (-Θ * ((t : ℝ) - p.1)) * (G p.1.toNNReal p.2 - G 0 p.2)
  have hΨ_meas : AEStronglyMeasurable Ψ (μt.prod P) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_fst))).aestronglyMeasurable.mul
      (aestronglyMeasurable_prod_of_continuous (T := (t : ℝ)) (A := Ioc 0 (t : ℝ))
        measurableSet_Ioc Ioc_subset_Icc_self
        (fun ω ↦ ((hGc ω).comp continuous_real_toNNReal).sub continuous_const)
        (fun r ↦ ((hX.integrable_eval r.toNNReal).sub (hX.integrable_eval 0)).aestronglyMeasurable))
  let K_T : ℝ := Real.exp (|Θ| * (T : ℝ)) * (1 + (T : ℝ) ^ (2 * H₀))
  have hΨ_slice_bd : ∀ s ∈ Ioc (0 : ℝ) (t : ℝ), ∫ ω, ‖Ψ (s, ω)‖ ∂P ≤ K_T := fun s hs ↦ by
    have hdiff_bd : ∫ ω, ‖G s.toNNReal ω - G 0 ω‖ ∂P ≤ 1 + (T : ℝ) ^ (2 * H₀) :=
      (integral_norm_sub_zero_le_of_fbm hH₀ hX s.toNNReal).trans (by
        rw [Real.coe_toNNReal s hs.1.le]
        linarith [Real.rpow_le_rpow hs.1.le (hs.2.trans htT_coe) (by positivity : 0 ≤ 2 * H₀)])
    have hexp_le : Real.exp (-Θ * ((t : ℝ) - s)) ≤ Real.exp (|Θ| * (T : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have hle := mul_le_mul_of_nonneg_right (le_abs_self (-Θ)) (sub_nonneg.mpr hs.2)
        rw [abs_neg] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (abs_nonneg Θ)))
    rw [funext fun ω ↦ show ‖Ψ (s, ω)‖ =
      Real.exp (-Θ * ((t : ℝ) - s)) * ‖G s.toNNReal ω - G 0 ω‖ by
        dsimp only [Ψ]; rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le], integral_const_mul]
    exact mul_le_mul hexp_le hdiff_bd (integral_nonneg fun _ ↦ norm_nonneg _) (Real.exp_pos _).le
  have hΨ_int : Integrable Ψ (μt.prod P) := by
    rw [integrable_prod_iff hΨ_meas]
    refine ⟨Eventually.of_forall fun s ↦ ?_,
      (integrableOn_const (C := K_T) measure_Ioc_lt_top.ne).mono'
        hΨ_meas.norm.integral_prod_right' ?_⟩
    · change Integrable (fun ω ↦ Real.exp (-Θ * ((t : ℝ) - s)) * (G s.toNNReal - G 0) ω) P
      exact ((hX.integrable_eval s.toNNReal).sub (hX.integrable_eval 0)).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hΨ_slice_bd s hs
  let It : Ω → ℝ := fun ω ↦
    ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-Θ * ((t : ℝ) - s)) * (G s.toNNReal ω - G 0 ω)
  have hIt_eq : It = fun ω ↦ ∫ s, Ψ (s, ω) ∂μt :=
    funext fun _ ↦ intervalIntegral.integral_of_le t.coe_nonneg
  have hIt_int : Integrable It P := hIt_eq ▸ hΨ_int.integral_prod_right
  have hIt_mean : ∫ ω, It ω ∂P = 0 := by
    rw [hIt_eq, (MeasureTheory.integral_integral_swap (f := fun s ω ↦ Ψ (s, ω)) hΨ_int).symm]
    have hzero : ∀ s : ℝ, ∫ ω, Ψ (s, ω) ∂P = 0 := fun s ↦ by
      dsimp only [Ψ]
      rw [integral_const_mul, integral_sub (hX.integrable_eval s.toNNReal) (hX.integrable_eval 0),
        hX.integral_eval s.toNNReal, hX.integral_eval 0, sub_self, mul_zero]
    simp [hzero]
  have hIt_norm : ∫ ω, ‖It ω‖ ∂P ≤ (T : ℝ) * K_T := by
    have hle1 : ∫ ω, ‖It ω‖ ∂P ≤ ∫ ω, (∫ s, ‖Ψ (s, ω)‖ ∂μt) ∂P :=
      integral_mono hIt_int.norm hΨ_int.norm.integral_prod_right fun ω ↦ by
        rw [hIt_eq]; exact norm_integral_le_integral_norm _
    rw [(MeasureTheory.integral_integral_swap
      (f := fun s ω ↦ ‖Ψ (s, ω)‖) hΨ_int.norm).symm] at hle1
    have hle2 : ∫ s, (∫ ω, ‖Ψ (s, ω)‖ ∂P) ∂μt ≤ ∫ _, K_T ∂μt :=
      setIntegral_mono_on hΨ_int.norm.integral_prod_left
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hΨ_slice_bd
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul] at hle2
    exact (hle1.trans hle2).trans (mul_le_mul_of_nonneg_right htT_coe (by dsimp [K_T]; positivity))
  let cTerm : ℝ := b * (1 - Real.exp (-Θ * (t : ℝ)))
  have hc_int : Integrable (fun _ : Ω ↦ cTerm) P := integrable_const cTerm
  have hmid_int : Integrable (fun ω ↦ σ * (G t ω - G 0 ω)) P :=
    ((hX.integrable_eval t).sub (hX.integrable_eval 0)).const_mul σ
  have htail_int : Integrable (fun ω ↦ Θ * σ * It ω) P := hIt_int.const_mul (Θ * σ)
  have hfn_eq : fractionalNeuronalNoise Θ b σ G t =
      fun ω ↦ cTerm + σ * (G t ω - G 0 ω) - Θ * σ * It ω :=
    funext fun ω ↦ fractionalNeuronalNoise_apply Θ b σ G t ω
  have hfn_int : Integrable (fractionalNeuronalNoise Θ b σ G t) P :=
    hfn_eq ▸ (hc_int.fun_add hmid_int).sub htail_int
  refine ⟨hfn_int, ?_, ?_⟩
  · rw [hfn_eq, integral_sub (hc_int.fun_add hmid_int) htail_int, integral_add hc_int hmid_int,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub (hX.integrable_eval t) (hX.integrable_eval 0),
      hX.integral_eval t, hX.integral_eval 0, integral_const_mul, hIt_mean]; ring
  · have hc_abs : |cTerm| ≤ |b| * (1 + Real.exp (|Θ| * (T : ℝ))) := by
      dsimp only [cTerm]; rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
      have hexp_le : Real.exp (-Θ * (t : ℝ)) ≤ Real.exp (|Θ| * (T : ℝ)) := Real.exp_le_exp.mpr (by
        have h1 := mul_le_mul_of_nonneg_right (le_abs_self (-Θ)) t.coe_nonneg
        rw [abs_neg] at h1; exact h1.trans (mul_le_mul_of_nonneg_left htT_coe (abs_nonneg Θ)))
      exact (abs_sub _ _).trans (by rw [abs_one, abs_of_pos (Real.exp_pos _)]; linarith)
    have hmid_norm : ∫ ω, ‖σ * (G t ω - G 0 ω)‖ ∂P ≤ |σ| * (1 + (T : ℝ) ^ (2 * H₀)) := by
      rw [funext fun ω ↦ norm_mul σ (G t ω - G 0 ω), Real.norm_eq_abs, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((integral_norm_sub_zero_le_of_fbm hH₀ hX t).trans ?_)
        (abs_nonneg σ)
      linarith [Real.rpow_le_rpow t.coe_nonneg htT_coe (by positivity : 0 ≤ 2 * H₀)]
    have htail_norm : ∫ ω, ‖Θ * σ * It ω‖ ∂P ≤ |Θ * σ| * ((T : ℝ) * K_T) := by
      rw [funext fun ω ↦ norm_mul (Θ * σ) (It ω), Real.norm_eq_abs, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hIt_norm (abs_nonneg _)
    calc ∫ ω, ‖fractionalNeuronalNoise Θ b σ G t ω‖ ∂P
        ≤ ∫ ω, (‖cTerm‖ + ‖σ * (G t ω - G 0 ω)‖ + ‖Θ * σ * It ω‖) ∂P :=
          integral_mono hfn_int.norm ((hc_int.norm.fun_add hmid_int.norm).fun_add htail_int.norm)
            fun ω ↦ by
              rw [hfn_eq]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ |b| * (1 + Real.exp (|Θ| * (T : ℝ))) + (|σ| + |Θ * σ| * ((T : ℝ) *
            Real.exp (|Θ| * (T : ℝ)))) * (1 + (T : ℝ) ^ (2 * H₀)) := by
          rw [integral_add (hc_int.norm.fun_add hmid_int.norm) htail_int.norm,
            integral_add hc_int.norm hmid_int.norm, integral_const, probReal_univ, one_smul,
            Real.norm_eq_abs]
          dsimp only [K_T] at htail_norm; linarith
/-- **Integrability and expectation of fBm-driven Ornstein–Uhlenbeck noise**: for Hurst index
`H₀ > 0` and everywhere continuous paths, `fractionalNeuronalNoise Θ b σ G t` is integrable under
`P` with exact expectation $b(1 - e^{-\Theta t})$ for every `t : ℝ≥0`. -/
theorem integral_fractionalNeuronalNoise_of_isFractionalBrownianMotion {H₀ : ℝ}
    {G : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (Θ b σ : ℝ) (hH₀ : 0 < H₀)
    (hX : IsFractionalBrownianMotion H₀ G P) (hGc : ∀ ω, Continuous (G · ω)) (t : ℝ≥0) :
    Integrable (fractionalNeuronalNoise Θ b σ G t) P ∧
      ∫ ω, fractionalNeuronalNoise Θ b σ G t ω ∂P = b * (1 - Real.exp (-Θ * (t : ℝ))) :=
  let ⟨hint, hmean, _⟩ :=
    integrable_and_norm_fractionalNeuronalNoise_of_fbm Θ b σ hH₀ hX hGc le_rfl
  ⟨hint, hmean⟩
end FbmNoiseExpectation

/-! ### 3. Fractional Neuronal Potential, State Process, and Stabilized Auxiliary Process -/

section NeuronalPotential

/-- Generalized fractional neuronal potential: equal to `v₀` on `(-∞, 0]` and to
$v_0 E_\alpha(A t^\alpha) + (\mathcal{K}_{\alpha, A} \eta)(t)$ for `t > 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fractionalNeuronalPotential (α A v₀ : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then v₀ else v₀ * Real.mittagLefflerOne α (A * t ^ α) + mittagLefflerConv α A η t
theorem fractionalNeuronalPotential_def (α A v₀ : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    fractionalNeuronalPotential α A v₀ η t = if t ≤ 0 then v₀
      else v₀ * Real.mittagLefflerOne α (A * t ^ α) + mittagLefflerConv α A η t := rfl
@[grind =] theorem fractionalNeuronalPotential_of_nonpos {t : ℝ} (ht : t ≤ 0) (α A v₀ : ℝ)
    (η : ℝ → ℝ) : fractionalNeuronalPotential α A v₀ η t = v₀ := by
  simp [fractionalNeuronalPotential_def, ht]
@[simp, grind =] theorem fractionalNeuronalPotential_zero (α A v₀ : ℝ) (η : ℝ → ℝ) :
    fractionalNeuronalPotential α A v₀ η 0 = v₀ :=
  fractionalNeuronalPotential_of_nonpos le_rfl α A v₀ η
theorem fractionalNeuronalPotential_of_pos {t : ℝ} (ht : 0 < t) (α A v₀ : ℝ) (η : ℝ → ℝ) :
    fractionalNeuronalPotential α A v₀ η t =
      v₀ * Real.mittagLefflerOne α (A * t ^ α) + mittagLefflerConv α A η t := by
  rw [fractionalNeuronalPotential_def, ite_eq_right (not_le.mpr ht)]
/-- Unified formula for `fractionalNeuronalPotential` on `[0, ∞)` whenever `0 < α`. -/
theorem fractionalNeuronalPotential_of_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (A v₀ : ℝ)
    (η : ℝ → ℝ) : fractionalNeuronalPotential α A v₀ η t =
      v₀ * Real.mittagLefflerOne α (A * t ^ α) + mittagLefflerConv α A η t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hα.ne']
  · exact fractionalNeuronalPotential_of_pos hpos α A v₀ η
/-- Normalized fractional neuronal state $V_t$ with unit initial value $V_0 = 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fractionalNeuronalState (α A : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  fractionalNeuronalPotential α A 1 η t
theorem fractionalNeuronalState_def (α A : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    fractionalNeuronalState α A η t = fractionalNeuronalPotential α A 1 η t := rfl
@[grind =] theorem fractionalNeuronalState_of_nonpos {t : ℝ} (ht : t ≤ 0) (α A : ℝ) (η : ℝ → ℝ) :
    fractionalNeuronalState α A η t = 1 := by
  rw [fractionalNeuronalState_def, fractionalNeuronalPotential_of_nonpos ht]
@[simp, grind =] theorem fractionalNeuronalState_zero (α A : ℝ) (η : ℝ → ℝ) :
    fractionalNeuronalState α A η 0 = 1 := fractionalNeuronalState_of_nonpos le_rfl α A η
theorem fractionalNeuronalState_of_pos {t : ℝ} (ht : 0 < t) (α A : ℝ) (η : ℝ → ℝ) :
    fractionalNeuronalState α A η t =
      Real.mittagLefflerOne α (A * t ^ α) + mittagLefflerConv α A η t := by
  rw [fractionalNeuronalState_def, fractionalNeuronalPotential_of_pos ht, one_mul]
/-- Unified formula for `fractionalNeuronalState` on `[0, ∞)` whenever `0 < α`. -/
theorem fractionalNeuronalState_of_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (A : ℝ)
    (η : ℝ → ℝ) : fractionalNeuronalState α A η t =
      Real.mittagLefflerOne α (A * t ^ α) + mittagLefflerConv α A η t := by
  rw [fractionalNeuronalState_def, fractionalNeuronalPotential_of_nonneg hα ht, one_mul]
/-- Mittag-Leffler variation-of-constants formula $V_t = E_\alpha(A t^\alpha) +
\int_{(0, t)} s^{\alpha - 1} E_{\alpha, \alpha}(A s^\alpha) \eta(t - s)\,\mathrm{d}s$ (`t > 0`). -/
theorem fractionalNeuronalState_eq_sol {t : ℝ} (ht : 0 < t) (α A : ℝ) (η : ℝ → ℝ) :
    fractionalNeuronalState α A η t = Real.mittagLefflerOne α (A * t ^ α) +
      ∫ s in Ioo 0 t, s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α) * η (t - s) := by
  rw [fractionalNeuronalState_of_pos ht, mittagLefflerConv_eq_reverse]
private lemma integrableOn_rpow_mittagLeffler_Ioo {α A T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)) (Ioo 0 T) := by
  have hml_cont : ContinuousOn (fun s ↦ Real.mittagLeffler α α (A * s ^ α)) (Icc 0 T) :=
    (Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hml_cont
  have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine (hrpow.const_mul (max M 0)).mono'
    ((measurable_id.pow_const (α - 1)).mul
      ((Real.contDiff_mittagLeffler hα α).continuous.measurable.comp
        (measurable_const.mul (measurable_id.pow_const α)))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
    (Real.rpow_nonneg hs.1.le _)
/-- Continuity of `fractionalNeuronalPotential α A v₀ η` on `[0, T]` for `0 < α` and continuous `η`
on `[0, T]`. -/
theorem continuousOn_fractionalNeuronalPotential {α T : ℝ} (hα : 0 < α) (A v₀ : ℝ) {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc 0 T)) :
    ContinuousOn (fractionalNeuronalPotential α A v₀ η) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · rw [Icc_eq_empty (not_le.mpr hT_neg)]; exact continuousOn_empty _
  · let clamp : ℝ → ℝ := fun r ↦ max 0 (min T r)
    have hclamp_mem : ∀ r : ℝ, clamp r ∈ Icc 0 T := fun r ↦
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    let ηExt : ℝ → ℝ := fun r ↦ η (clamp r)
    have hηExt_cont : Continuous ηExt :=
      hη.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
    let K : ℝ → ℝ := fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)
    have hK_meas : Measurable K := (measurable_id.pow_const (α - 1)).mul
      ((Real.contDiff_mittagLeffler hα α).continuous.measurable.comp
        (measurable_const.mul (measurable_id.pow_const α)))
    let Φ : ℝ → ℝ → ℝ := fun t s ↦ (Ioo 0 t).indicator (fun s ↦ K s * ηExt (t - s)) s
    have hΦ_cont : Continuous fun t : ℝ ↦ ∫ s in Ioo 0 T, Φ t s := by
      rw [continuous_iff_continuousAt]; intro t₀
      refine continuousAt_of_dominated (μ := volume.restrict (Ioo 0 T))
        (Eventually.of_forall fun t ↦
          ((hK_meas.mul (hηExt_cont.comp (continuous_const.sub continuous_id)).measurable)
            |>.indicator measurableSet_Ioo).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ae_of_all _ fun s ↦ ?_)
        ((integrableOn_rpow_mittagLeffler_Ioo (A := A) hα hT).norm.const_mul (max M₀ 0)) ?_
      · dsimp only [Φ]; by_cases hst : s ∈ Ioo 0 t
        · rw [indicator_of_mem hst, norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hM₀ (clamp (t - s)) (hclamp_mem (t - s))).trans (le_max_left M₀ 0)) (norm_nonneg _)
        · rw [indicator_of_notMem hst, norm_zero]
          exact mul_nonneg (le_max_right M₀ 0) (norm_nonneg _)
      · have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with s hs hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ((by fun_prop : Continuous fun t : ℝ ↦ K s * ηExt (t - s)).continuousAt).congr ?_
          filter_upwards [Ioi_mem_nhds hlt] with t ht
          dsimp only [Φ]; rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs.1, ht⟩)]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [Iio_mem_nhds hgt] with t ht
          dsimp only [Φ]; rw [indicator_of_notMem (fun hm : s ∈ Ioo 0 t ↦ not_lt_of_ge hm.2.le ht)]
    have hml_cont : ContinuousOn (fun t ↦ v₀ * Real.mittagLefflerOne α (A * t ^ α)) (Icc 0 T) :=
      continuousOn_const.mul ((Real.contDiff_mittagLefflerOne hα).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le)))
    refine (hml_cont.add hΦ_cont.continuousOn).congr fun t ht ↦ ?_
    rw [fractionalNeuronalPotential_of_nonneg hα ht.1, mittagLefflerConv_eq_reverse]
    dsimp only [Pi.add_apply]; congr 1; dsimp only [Φ]
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_; dsimp only [ηExt, clamp]
    rw [min_eq_right (by linarith [hs.1, ht.2] : t - s ≤ T),
      max_eq_right (by linarith [hs.2] : 0 ≤ t - s)]
/-- Continuity of `fractionalNeuronalState α A η` on `[0, T]` for `0 < α` and continuous `η`. -/
theorem continuousOn_fractionalNeuronalState {α T : ℝ} (hα : 0 < α) (A : ℝ) {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc 0 T)) : ContinuousOn (fractionalNeuronalState α A η) (Icc 0 T) :=
  continuousOn_fractionalNeuronalPotential hα A 1 hη
/-- **Marchaud–Caputo ODE for `fractionalNeuronalPotential`**: $D_{0^+, \mathrm{MC}}^\alpha V(t) =
A V(t) + \eta(t)$ on `(0, T)` for `0 < α < H ≤ 1` and `HolderOnWith C H η (Icc 0 T)`. -/
theorem marchaudCaputoDeriv_fractionalNeuronalPotential {α A v₀ T : ℝ} {C H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1)
    (hη : HolderOnWith C H η (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    marchaudCaputoDeriv α 0 (fractionalNeuronalPotential α A v₀ η) t =
      A * fractionalNeuronalPotential α A v₀ η t + η t := by
  have heq : EqOn (fractionalNeuronalPotential α A v₀ η)
      (fun s ↦ v₀ * Real.mittagLefflerOne α (A * s ^ α) + mittagLefflerConv α A η s) (Icc 0 t) :=
    fun s hs ↦ fractionalNeuronalPotential_of_nonneg hα0 hs.1 A v₀ η
  rw [marchaudCaputoDeriv_congr heq,
    marchaudCaputoDeriv_mittagLeffler_add_conv hα0 hαH hH1 hη ht,
    fractionalNeuronalPotential_of_pos ht.1]
/-- **Marchaud–Caputo ODE for `fractionalNeuronalState`**: $D_{0^+, \mathrm{MC}}^\alpha V_t =
A V_t + \eta(t)$ on `(0, T)` for `0 < α < H ≤ 1` and `HolderOnWith C H η (Icc 0 T)`. -/
theorem marchaudCaputoDeriv_fractionalNeuronalState {α A T : ℝ} {C H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1)
    (hη : HolderOnWith C H η (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    marchaudCaputoDeriv α 0 (fractionalNeuronalState α A η) t =
      A * fractionalNeuronalState α A η t + η t :=
  marchaudCaputoDeriv_fractionalNeuronalPotential hα0 hαH hH1 hη ht
/-- Exact latent-noise inversion $\eta(t) = D_{0^+, \mathrm{MC}}^\alpha V_t - A V_t$ on `(0, T)`. -/
theorem eq_marchaudCaputoDeriv_sub_fractionalNeuronalState {α A T : ℝ} {C H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1)
    (hη : HolderOnWith C H η (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    η t = marchaudCaputoDeriv α 0 (fractionalNeuronalState α A η) t -
      A * fractionalNeuronalState α A η t := by
  linarith [marchaudCaputoDeriv_fractionalNeuronalState (A := A) hα0 hαH hH1 hη ht]
end NeuronalPotential

section StabilizedAndEstimators

/-- Stabilized auxiliary potential $\tilde V_t = V_t - E_\alpha(A t^\alpha)$ for `t > 0`, extended
constantly by `V 0 - 1` on `(-∞, 0]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stabilizedPotential (α A : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then V 0 - 1 else V t - Real.mittagLefflerOne α (A * t ^ α)
theorem stabilizedPotential_def (α A : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    stabilizedPotential α A V t =
      if t ≤ 0 then V 0 - 1 else V t - Real.mittagLefflerOne α (A * t ^ α) := rfl
@[grind =] theorem stabilizedPotential_of_nonpos {t : ℝ} (ht : t ≤ 0) (α A : ℝ) (V : ℝ → ℝ) :
    stabilizedPotential α A V t = V 0 - 1 := by simp [stabilizedPotential_def, ht]
@[simp, grind =] theorem stabilizedPotential_zero (α A : ℝ) (V : ℝ → ℝ) :
    stabilizedPotential α A V 0 = V 0 - 1 := stabilizedPotential_of_nonpos le_rfl α A V
theorem stabilizedPotential_of_pos {t : ℝ} (ht : 0 < t) (α A : ℝ) (V : ℝ → ℝ) :
    stabilizedPotential α A V t = V t - Real.mittagLefflerOne α (A * t ^ α) := by
  rw [stabilizedPotential_def, ite_eq_right (not_le.mpr ht)]
/-- Unified formula for `stabilizedPotential` on `[0, ∞)` whenever `0 < α`. -/
theorem stabilizedPotential_of_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (A : ℝ) (V : ℝ → ℝ) :
    stabilizedPotential α A V t = V t - Real.mittagLefflerOne α (A * t ^ α) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hα.ne']
  · exact stabilizedPotential_of_pos hpos α A V
/-- Subtracting the homogeneous Mittag-Leffler mode from `fractionalNeuronalState` leaves
`mittagLefflerConv α A η` at every `t : ℝ`. -/
@[simp, grind =] theorem stabilizedPotential_fractionalNeuronalState (α A : ℝ) (η : ℝ → ℝ)
    (t : ℝ) :
    stabilizedPotential α A (fractionalNeuronalState α A η) t = mittagLefflerConv α A η t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [stabilizedPotential_of_nonpos ht, fractionalNeuronalState_zero, sub_self,
      mittagLefflerConv_of_le η ht]
  · rw [stabilizedPotential_of_pos ht, fractionalNeuronalState_of_pos ht]; ring
/-- Horizon-independent `H`-Hölder preservation for `stabilizedPotential` when `A < 0` and
`η 0 = 0`. -/
theorem holderOnWith_stabilizedPotential_fractionalNeuronalState {α A T : ℝ} {C H : ℝ≥0}
    {η : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hA : A < 0) (hH0 : 0 < (H : ℝ)) (hη0 : η 0 = 0)
    (hη : HolderOnWith C H η (Icc 0 T)) :
    HolderOnWith (Real.toNNReal (2 / (-A)) * C) H
      (stabilizedPotential α A (fractionalNeuronalState α A η)) (Icc 0 T) := by
  rw [funext (stabilizedPotential_fractionalNeuronalState α A η)]
  exact holderOnWith_mittagLefflerConv_of_neg hα0 hα1 hA hH0 hη0 hη
/-- **Exact Marchaud–Caputo ODE for the stabilized neuronal state**:
$D_{0^+, \mathrm{MC}}^\alpha \tilde V_t = A \tilde V_t + \eta(t)$ on `(0, T)`. -/
theorem marchaudCaputoDeriv_stabilizedPotential_fractionalNeuronalState {α A T : ℝ} {C H : ℝ≥0}
    {η : ℝ → ℝ} (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1)
    (hη : HolderOnWith C H η (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    marchaudCaputoDeriv α 0 (stabilizedPotential α A (fractionalNeuronalState α A η)) t =
      A * stabilizedPotential α A (fractionalNeuronalState α A η) t + η t := by
  simp only [funext (stabilizedPotential_fractionalNeuronalState α A η),
    stabilizedPotential_fractionalNeuronalState]
  exact marchaudCaputoDeriv_mittagLefflerConv hα0 hαH hH1 hη ht
/-- At zero drift (`A = 0`), `stabilizedPotential` reduces to
$\Gamma(\alpha)^{-1} \int_{(0, t)} s^{\alpha - 1} \eta(t - s)\,\mathrm{d}s$. -/
theorem stabilizedPotential_zero_drift (α : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    stabilizedPotential α 0 (fractionalNeuronalState α 0 η) t =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo 0 t, s ^ (α - 1) * η (t - s) := by
  rw [stabilizedPotential_fractionalNeuronalState, mittagLefflerConv_eq_reverse,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [zero_mul, Real.mittagLeffler_zero]; ring

/-! ### 4. Small-Time Estimators and Fractional Noise-Reconstruction Estimators -/

/-- Small-time two-point log-ratio estimator of the fractional order `α`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hatAlpha (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  if V (2 * t) < 1 ∧ V t < 1 then (Real.log (1 - V (2 * t)) - Real.log (1 - V t)) / Real.log 2
  else 0
theorem hatAlpha_def (V : ℝ → ℝ) (t : ℝ) :
    hatAlpha V t = if V (2 * t) < 1 ∧ V t < 1 then
      (Real.log (1 - V (2 * t)) - Real.log (1 - V t)) / Real.log 2 else 0 := rfl
/-- Active-branch formula for `hatAlpha` when both `V (2 * t) < 1` and `V t < 1`. -/
theorem hatAlpha_of_lt_one {V : ℝ → ℝ} {t : ℝ} (h2t : V (2 * t) < 1) (ht : V t < 1) :
    hatAlpha V t = (Real.log (1 - V (2 * t)) - Real.log (1 - V t)) / Real.log 2 := by
  rw [hatAlpha_def, ite_eq_left ⟨h2t, ht⟩]
/-- Convention branch `hatAlpha V t = 0` outside `{V (2 * t) < 1 ∧ V t < 1}`. -/
theorem hatAlpha_of_not {V : ℝ → ℝ} {t : ℝ} (h : ¬ (V (2 * t) < 1 ∧ V t < 1)) :
    hatAlpha V t = 0 := by rw [hatAlpha_def, ite_eq_right h]
/-- At `t = 0`, any trajectory anchored at `V 0 = 1` gives `hatAlpha V 0 = 0`. -/
@[simp, grind =] theorem hatAlpha_at_zero {V : ℝ → ℝ} (hV0 : V 0 = 1) : hatAlpha V 0 = 0 := by
  apply hatAlpha_of_not; rw [mul_zero, hV0]; simp
/-- Small-time plug-in drift estimator
$\hat A_t = \Gamma(1 + \hat\alpha_t)\,t^{-\hat\alpha_t}(V_t - 1)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hatA (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.Gamma (1 + hatAlpha V t) * t ^ (-hatAlpha V t) * (V t - 1)
theorem hatA_def (V : ℝ → ℝ) (t : ℝ) :
    hatA V t = Real.Gamma (1 + hatAlpha V t) * t ^ (-hatAlpha V t) * (V t - 1) := rfl
/-- At `t = 0`, any trajectory anchored at `V 0 = 1` gives `hatA V 0 = 0`. -/
@[simp, grind =] theorem hatA_at_zero {V : ℝ → ℝ} (hV0 : V 0 = 1) : hatA V 0 = 0 := by
  simp [hatA_def, hV0]
/-- Proxy fractional noise estimator
$\hat\eta(t) = D_{0^+, \mathrm{MC}}^{\hat\alpha}[\tilde V_{\hat\alpha, \hat A}(t)]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hatEtaProxy (αHat AHat : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  marchaudCaputoDeriv αHat 0 (stabilizedPotential αHat AHat V) t
theorem hatEtaProxy_def (αHat AHat : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    hatEtaProxy αHat AHat V t = marchaudCaputoDeriv αHat 0 (stabilizedPotential αHat AHat V) t :=
  rfl
/-- Direct representation $\hat\eta(t) = D_{0^+, \mathrm{MC}}^{\hat\alpha}(s \mapsto V(s) -
E_{\hat\alpha}(\hat A s^{\hat\alpha}))(t)$ for `0 < αHat`. -/
theorem hatEtaProxy_eq {αHat : ℝ} (hαHat : 0 < αHat) (AHat : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    hatEtaProxy αHat AHat V t = marchaudCaputoDeriv αHat 0
      (fun s ↦ V s - Real.mittagLefflerOne αHat (AHat * s ^ αHat)) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [hatEtaProxy_def, marchaudCaputoDeriv_of_le ht, marchaudCaputoDeriv_of_le ht]
  · rw [hatEtaProxy_def]
    exact marchaudCaputoDeriv_congr fun s hs ↦ stabilizedPotential_of_nonneg hαHat hs.1 AHat V
/-- At the true parameters `(α, A)`, `hatEtaProxy` evaluates on `(0, T)` to
$A (\mathcal{K}_{\alpha, A} \eta)(t) + \eta(t)$. -/
theorem hatEtaProxy_true_params {α A T : ℝ} {C H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1)
    (hη : HolderOnWith C H η (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    hatEtaProxy α A (fractionalNeuronalState α A η) t =
      A * mittagLefflerConv α A η t + η t := by
  rw [hatEtaProxy_def, marchaudCaputoDeriv_stabilizedPotential_fractionalNeuronalState hα0 hαH hH1
    hη ht, stabilizedPotential_fractionalNeuronalState]
/-- Drift-compensated fractional noise estimator subtracting $\hat A \tilde V_t$ from
`hatEtaProxy`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hatEtaCorrected (αHat AHat : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  hatEtaProxy αHat AHat V t - AHat * stabilizedPotential αHat AHat V t
theorem hatEtaCorrected_def (αHat AHat : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    hatEtaCorrected αHat AHat V t =
      hatEtaProxy αHat AHat V t - AHat * stabilizedPotential αHat AHat V t := rfl
private lemma integrableOn_marchaud_mittagLefflerOne {μ α A t : ℝ} (hμ1 : μ < 1) (hα : 0 < α)
    (ht : 0 < t) : IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) •
      (Real.mittagLefflerOne α (A * t ^ α) - Real.mittagLefflerOne α (A * s ^ α))) (Ioo 0 t) := by
  let E : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (A * s ^ α)
  have hcont : ContinuousOn E (Icc 0 t) :=
    (Real.contDiff_mittagLefflerOne hα).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
  have hder : ∀ x ∈ Icc (t / 2) t,
      HasDerivAt E (A * x ^ (α - 1) * Real.mittagLeffler α α (A * x ^ α)) x := fun x hx ↦
    Real.hasDerivAt_mittagLefflerOne_mul_rpow hα A (by linarith [hx.1])
  have hder_cont : ContinuousOn
      (fun x ↦ A * x ^ (α - 1) * Real.mittagLeffler α α (A * x ^ α)) (Icc (t / 2) t) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id (s := Icc (t / 2) t))
      fun x hx ↦ Or.inl (by change x ≠ 0; linarith [hx.1]))).mul
      ((Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le)))
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hder_cont
  let L : ℝ := max L₀ 0
  have hE_lip : ∀ s ∈ Ico (t / 2) t, ‖E t - E s‖ ≤ L * (t - s) := fun s hs ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := L) (f := E)
      (s := Icc (t / 2) t) (fun x hx ↦ (hder x hx).differentiableAt)
      (fun x hx ↦ by rw [(hder x hx).deriv]; exact (hL₀ x hx).trans (le_max_left L₀ 0))
      (convex_Icc (t / 2) t) ⟨hs.1, hs.2.le⟩ ⟨(half_lt_self ht).le, le_rfl⟩
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)] at hmvt
  have hmid : t / 2 < t := half_lt_self ht
  rw [(Ioo_union_Ico_eq_Ioo (half_pos ht) hmid.le).symm]
  refine IntegrableOn.union ((ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self) ?_
  · refine (ContinuousOn.rpow_const
      ((continuousOn_const (s := Icc 0 (t / 2))).sub continuousOn_id) fun s hs ↦ Or.inl ?_).smul
      (continuousOn_const.sub (hcont.mono (Icc_subset_Icc_right hmid.le)))
    change t - s ≠ 0; linarith [hs.2]
  · have hrpow : IntegrableOn (fun s : ℝ ↦ L * (t - s) ^ (-μ)) (Ico (t / 2) t) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-μ)) volume 0 (t - t / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-μ)) (Ioo (t / 2) t) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hmid.le).mp
          (by simpa [sub_self] using (h0.comp_sub_left t).symm)
      exact ((integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm).mpr h1).const_mul L
    have hmeas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-1 - μ) • (E t - E s))
        (volume.restrict (Ioo (t / 2) t)) :=
      ((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo (t / 2) t)).sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')).smul
        (continuousOn_const.sub (hcont.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩)))
        |>.aestronglyMeasurable measurableSet_Ioo
    refine hrpow.mono' (hmeas.mono_measure (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _)]
    calc (t - s) ^ (-1 - μ) * ‖E t - E s‖ ≤ (t - s) ^ (-1 - μ) * (L * (t - s)) :=
          mul_le_mul_of_nonneg_left (hE_lip s hs) (Real.rpow_nonneg hts.le _)
      _ = L * ((t - s) ^ (-1 - μ) * (t - s) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = L * (t - s) ^ (-μ) := by rw [← Real.rpow_add hts]; congr 2; ring
/-- Algebraic cancellation of the Mittag-Leffler eigenmode inside `hatEtaCorrected`. -/
theorem hatEtaCorrected_eq_direct {αHat t : ℝ} (hαHat0 : 0 < αHat) (hαHat1 : αHat < 1)
    (AHat : ℝ) {V : ℝ → ℝ} (ht : 0 < t)
    (hV_int : IntegrableOn (fun s ↦ (t - s) ^ (-1 - αHat) • (V t - V s)) (Ioo 0 t)) :
    hatEtaCorrected αHat AHat V t = marchaudCaputoDeriv αHat 0 V t - AHat * V t := by
  let E : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne αHat (AHat * s ^ αHat)
  have hE_int := integrableOn_marchaud_mittagLefflerOne (A := AHat) hαHat1 hαHat0 ht
  have hmcE : marchaudCaputoDeriv αHat 0 E t = AHat * E t := by
    have h := marchaudCaputoDeriv_mittagLefflerOne_rpow hαHat1 hαHat0 AHat ht
    simpa only [E, sub_self, Real.rpow_zero, mul_one, show αHat + 1 - αHat = 1 by ring,
      ← Real.mittagLefflerOne_def] using h
  rw [hatEtaCorrected_def, hatEtaProxy_eq hαHat0, stabilizedPotential_of_pos ht]
  change marchaudCaputoDeriv αHat 0 (V - E) t - AHat * (V t - E t) = _
  rw [marchaudCaputoDeriv_sub hV_int hE_int, hmcE]; ring
/-- Direct noise-inversion representation of `hatEtaCorrected` on `fractionalNeuronalState α A η`
when `A < 0`, `0 < α < H ≤ 1`, `0 < αHat < H`, and `η 0 = 0`. -/
theorem hatEtaCorrected_fractionalNeuronalState_eq_direct {α A αHat T : ℝ} {C H : ℝ≥0}
    {η : ℝ → ℝ} (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1) (hA : A < 0)
    (hαHat0 : 0 < αHat) (hαHatH : αHat < (H : ℝ)) (hη0 : η 0 = 0)
    (hη : HolderOnWith C H η (Icc 0 T)) (AHat : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    hatEtaCorrected αHat AHat (fractionalNeuronalState α A η) t =
      marchaudCaputoDeriv αHat 0 (fractionalNeuronalState α A η) t -
        AHat * fractionalNeuronalState α A η t := by
  have hα1 : α < 1 := lt_of_lt_of_le hαH hH1
  have hαHat1 : αHat < 1 := lt_of_lt_of_le hαHatH hH1
  have hH0 : 0 < (H : ℝ) := lt_trans hα0 hαH
  have hconv_hol := holderOnWith_mittagLefflerConv_of_neg (A := A) hα0 hα1 hA hH0 hη0 hη
  have hconv_int := integrableOn_marchaud_of_holderOnWith (μ := αHat) hH0 hαHatH ht.1.le
    (hconv_hol.mono (Icc_subset_Icc_right ht.2.le))
  have hml_int := integrableOn_marchaud_mittagLefflerOne (A := A) hαHat1 hα0 ht.1
  refine hatEtaCorrected_eq_direct hαHat0 hαHat1 AHat ht.1 ?_
  refine IntegrableOn.congr_fun (hml_int.add hconv_int) (fun s hs ↦ ?_) measurableSet_Ioo
  rw [fractionalNeuronalState_of_pos ht.1, fractionalNeuronalState_of_pos hs.1]
  simp only [Pi.add_apply, smul_eq_mul]; ring
/-- Exact recovery of `η t` by `hatEtaCorrected` at the true parameters `(α, A)` on `(0, T)`. -/
theorem hatEtaCorrected_true_params {α A T : ℝ} {C H : ℝ≥0} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hH1 : (H : ℝ) ≤ 1)
    (hη : HolderOnWith C H η (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    hatEtaCorrected α A (fractionalNeuronalState α A η) t = η t := by
  rw [hatEtaCorrected_def, hatEtaProxy_true_params hα0 hαH hH1 hη ht,
    stabilizedPotential_fractionalNeuronalState]; ring
end StabilizedAndEstimators

/-! ### 5. Uniform-Mesh L1 Caputo Discretization of Discrete Trajectory Observations -/

section MeshDiscretization
/-- Exact L1 Caputo quadrature for discrete observations `k ↦ V (k * Δt)` at `t = N * Δt`. -/
theorem caputoDeriv_piecewiseLinearMesh_state {α Δt : ℝ} (hα : α < 1) (hΔt : 0 < Δt)
    (V : ℝ → ℝ) (N : ℕ) :
    caputoDeriv α 0 (piecewiseLinearMesh Δt (fun k ↦ V ((k : ℝ) * Δt))) ((N : ℝ) * Δt) =
      (Δt ^ (-α) / Real.Gamma (2 - α)) *
        ∑ k ∈ Finset.range N, (V (((k + 1 : ℕ) : ℝ) * Δt) - V ((k : ℝ) * Δt)) *
          (((N - k : ℕ) : ℝ) ^ (1 - α) - ((N - k - 1 : ℕ) : ℝ) ^ (1 - α)) :=
  caputoDeriv_piecewiseLinearMesh hα hΔt (fun k ↦ V ((k : ℝ) * Δt)) N
/-- Exact L1 Marchaud–Caputo quadrature for discrete observations `k ↦ V (k * Δt)` at `N * Δt`. -/
theorem marchaudCaputoDeriv_piecewiseLinearMesh_state {α Δt : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hΔt : 0 < Δt) (V : ℝ → ℝ) (N : ℕ) :
    marchaudCaputoDeriv α 0 (piecewiseLinearMesh Δt (fun k ↦ V ((k : ℝ) * Δt))) ((N : ℝ) * Δt) =
      (Δt ^ (-α) / Real.Gamma (2 - α)) *
        ∑ k ∈ Finset.range N, (V (((k + 1 : ℕ) : ℝ) * Δt) - V ((k : ℝ) * Δt)) *
          (((N - k : ℕ) : ℝ) ^ (1 - α) - ((N - k - 1 : ℕ) : ℝ) ^ (1 - α)) := by
  rw [marchaudCaputoDeriv_piecewiseLinearMesh hα0 hα1 hΔt (fun k ↦ V ((k : ℝ) * Δt)) N,
    caputoDeriv_piecewiseLinearMesh_state hα1 hΔt V N]
end MeshDiscretization

/-! ### 6. State Expectation and Canonical Fractional-Brownian Neuronal Realization -/

section FbmNeuronalRealization

/-- **Integrability and expectation of `fractionalNeuronalState` under fBm-OU forcing**:
for `0 < α`, `0 < H₀`, continuous fBm `G`, and `t > 0`, $V_t(\omega)$ is integrable under `P` with
mean $E_\alpha(A t^\alpha) + b \int_{(0, t)} s^{\alpha - 1} E_{\alpha, \alpha}(A s^\alpha)
(1 - e^{-\Theta(t - s)})\,\mathrm{d}s$. -/
theorem integral_fractionalNeuronalState_of_isFractionalBrownianMotion
    {Ω : Type*} [MeasurableSpace Ω] {α H₀ t : ℝ} {G : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (A Θ b σ : ℝ) (hα : 0 < α) (hH₀ : 0 < H₀) (hX : IsFractionalBrownianMotion H₀ G P)
    (hGc : ∀ ω, Continuous (G · ω)) (ht : 0 < t) :
    Integrable (fun ω ↦ fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω) t) P ∧
      ∫ ω, fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω) t ∂P =
        Real.mittagLefflerOne α (A * t ^ α) +
          b * ∫ s in Ioo 0 t, s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α) *
            (1 - Real.exp (-Θ * (t - s))) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μt : Measure ℝ := volume.restrict (Ioo 0 t)
  let K : ℝ → ℝ := fun s ↦ s ^ (α - 1) * Real.mittagLeffler α α (A * s ^ α)
  let Φ : ℝ × Ω → ℝ := fun p ↦ K p.1 * fractionalNeuronalNoiseReal Θ b σ G p.2 (t - p.1)
  have hΦ_meas : AEStronglyMeasurable Φ (μt.prod P) :=
    (((measurable_id.pow_const (α - 1)).mul
      ((Real.contDiff_mittagLeffler hα α).continuous.measurable.comp
        (measurable_const.mul (measurable_id.pow_const α)))).comp
      measurable_fst).aestronglyMeasurable.mul
      (aestronglyMeasurable_prod_of_continuous (T := t) (A := Ioo 0 t)
        measurableSet_Ioo Ioo_subset_Icc_self
        (fun ω ↦ (continuous_fractionalNeuronalNoiseReal Θ b σ (hGc ω)).comp
          (continuous_const.sub continuous_id))
        (fun r ↦ (integral_fractionalNeuronalNoise_of_isFractionalBrownianMotion Θ b σ hH₀ hX
          hGc (t - r).toNNReal).1.aestronglyMeasurable))
  let Tnn : ℝ≥0 := t.toNNReal
  let B_noise : ℝ := |b| * (1 + Real.exp (|Θ| * (Tnn : ℝ))) +
    (|σ| + |Θ * σ| * ((Tnn : ℝ) * Real.exp (|Θ| * (Tnn : ℝ)))) * (1 + (Tnn : ℝ) ^ (2 * H₀))
  have hΦ_int : Integrable Φ (μt.prod P) := by
    rw [integrable_prod_iff hΦ_meas]
    refine ⟨Eventually.of_forall fun s ↦
      (integral_fractionalNeuronalNoise_of_isFractionalBrownianMotion Θ b σ hH₀ hX hGc
        (t - s).toNNReal).1.const_mul (K s),
      ((integrableOn_rpow_mittagLeffler_Ioo (A := A) hα ht.le).norm.mul_const
        B_noise).mono' hΦ_meas.norm.integral_prod_right' ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      funext fun ω ↦ norm_mul (K s) (fractionalNeuronalNoiseReal Θ b σ G ω (t - s)),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      ((integrable_and_norm_fractionalNeuronalNoise_of_fbm Θ b σ hH₀ hX hGc
        (Real.toNNReal_le_toNNReal (by linarith [hs.1] : t - s ≤ t))).2.2) (norm_nonneg _)
  have hstate_eq : (fun ω ↦ fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω) t) =
      fun ω ↦ Real.mittagLefflerOne α (A * t ^ α) + ∫ s, Φ (s, ω) ∂μt :=
    funext fun ω ↦ fractionalNeuronalState_eq_sol ht α A (fractionalNeuronalNoiseReal Θ b σ G ω)
  have hconv_int : Integrable (fun ω ↦ ∫ s, Φ (s, ω) ∂μt) P := hΦ_int.integral_prod_right
  refine ⟨hstate_eq ▸ (integrable_const _).fun_add hconv_int, ?_⟩
  rw [hstate_eq, integral_add (integrable_const _) hconv_int, integral_const, probReal_univ,
    one_smul, (MeasureTheory.integral_integral_swap (f := fun s ω ↦ Φ (s, ω)) hΦ_int).symm]
  congr 1
  have hslice_eq : EqOn (fun s ↦ ∫ ω, Φ (s, ω) ∂P)
      (fun s ↦ b * (K s * (1 - Real.exp (-Θ * (t - s))))) (Ioo 0 t) := fun s hs ↦ by
    dsimp only [Φ]; rw [integral_const_mul]
    have hmean := (integral_fractionalNeuronalNoise_of_isFractionalBrownianMotion Θ b σ hH₀ hX hGc
      (t - s).toNNReal).2
    rw [Real.coe_toNNReal (t - s) (sub_pos.mpr hs.2).le] at hmean
    change K s * (∫ ω, fractionalNeuronalNoise Θ b σ G (t - s).toNNReal ω ∂P) = _
    rw [hmean]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hslice_eq, integral_const_mul]

/-- **Canonical fractional-Brownian neuronal system realization**: for `0 < α < H < H₀ ≤ 1`,
`A < 0`, and `Θ, b, σ ∈ ℝ`, exhibits a probability measure `P` on `ℝ≥0 → ℝ` and an fBm `G` with
stationary increments, `Var[G 1; P] = 1`, continuous OU noise `η(0) = 0`, compact `H`-Hölder
regularity, dissipative `stabilizedPotential` `H`-Hölder preservation, and pathwise fractional ODE
$D_{0^+, \mathrm{MC}}^\alpha V_t = A V_t + \eta(t)$ with `hatEtaCorrected α A V t = η t`. -/
theorem exists_fbm_fractionalNeuronalSystem {α H₀ A : ℝ} {H : ℝ≥0}
    (hα0 : 0 < α) (hαH : α < (H : ℝ)) (hHH₀ : (H : ℝ) < H₀) (hH₀1 : H₀ ≤ 1) (hA : A < 0)
    (Θ b σ : ℝ) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (G : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      (IsFractionalBrownianMotion H₀ G P ∧ HasStationaryIncrements G P ∧ Var[G 1; P] = 1) ∧
      ((∀ ω, Continuous (G · ω)) ∧ (∀ ω, fractionalNeuronalNoise Θ b σ G 0 ω = 0) ∧
        ∀ ω (t : ℝ≥0), fractionalNeuronalNoise Θ b σ G t ω =
          (∫ s in (0 : ℝ)..(t : ℝ), Θ * (b - fractionalNeuronalNoise Θ b σ G s.toNNReal ω)) +
            σ * (G t ω - G 0 ω)) ∧
      ((∀ ω (T : ℝ), MemHolderOn H (fractionalNeuronalNoiseReal Θ b σ G ω) (Icc 0 T)) ∧
        ∀ ω {T : ℝ} {C : ℝ≥0},
          HolderOnWith C H (fractionalNeuronalNoiseReal Θ b σ G ω) (Icc 0 T) →
          HolderOnWith (Real.toNNReal (2 / (-A)) * C) H
            (stabilizedPotential α A
              (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω))) (Icc 0 T)) ∧
      ∀ ω (T t : ℝ), t ∈ Ioo 0 T →
        marchaudCaputoDeriv α 0
            (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω)) t =
          A * fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω) t +
            fractionalNeuronalNoiseReal Θ b σ G ω t ∧
          hatEtaCorrected α A
            (fractionalNeuronalState α A (fractionalNeuronalNoiseReal Θ b σ G ω)) t =
            fractionalNeuronalNoiseReal Θ b σ G ω t := by
  have hH0 : 0 < (H : ℝ) := lt_trans hα0 hαH
  have hH₀0 : 0 < H₀ := lt_trans hH0 hHH₀
  have hH1 : (H : ℝ) ≤ 1 := hHH₀.le.trans hH₀1
  have hα1 : α < 1 := lt_of_lt_of_le hαH hH1
  obtain ⟨P, hP_prob, G, hG_fbm, hG_cont, hG_hold, _⟩ :=
    exists_continuous_isFractionalBrownianMotion hH₀0 hH₀1
  have hvar1 : Var[G 1; P] = 1 := by
    rw [hG_fbm.variance_eval hH₀0.ne' 1, NNReal.coe_one, Real.one_rpow]
  have hη_hold : ∀ ω (T : ℝ), MemHolderOn H (fractionalNeuronalNoiseReal Θ b σ G ω) (Icc 0 T) :=
    fun ω T ↦ memHolderOn_fractionalNeuronalNoiseReal Θ b σ hH0 hH1
      (hG_hold ω H hH0 hHH₀ T.toNNReal)
  refine ⟨P, hP_prob, G,
    ⟨hG_fbm, IsFractionalBrownianMotion.hasStationaryIncrements hG_fbm hH₀0.ne', hvar1⟩,
    ⟨hG_cont, fun ω ↦ fractionalNeuronalNoise_zero Θ b σ G ω,
      fun ω t ↦ fractionalNeuronalNoise_eq_integral Θ b σ (hG_cont ω) t⟩,
    ⟨hη_hold, fun ω {T C} hC ↦ holderOnWith_stabilizedPotential_fractionalNeuronalState
      hα0 hα1 hA hH0 (fractionalNeuronalNoiseReal_zero Θ b σ G ω) hC⟩, fun ω T t ht ↦ ?_⟩
  obtain ⟨C, hC⟩ := hη_hold ω T
  exact ⟨marchaudCaputoDeriv_fractionalNeuronalState hα0 hαH hH1 hC ht,
    hatEtaCorrected_true_params hα0 hαH hH1 hC ht⟩
end FbmNeuronalRealization

end Papers.arxiv_2606_09328
