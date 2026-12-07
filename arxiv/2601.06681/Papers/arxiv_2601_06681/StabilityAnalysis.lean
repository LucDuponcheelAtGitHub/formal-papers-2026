module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.EllipticWater
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.KineticStates
public import Papers.arxiv_2601_06681.Model
public import Papers.arxiv_2601_06681.SpectralTheory
public import Papers.arxiv_2601_06681.StationarySolutions
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.Spectrum.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Linearized Stability and Coupled Reaction-Diffusion Analysis (`arXiv:2601.06681v2`)

This module formalizes the linearized $L^2(\Omega)$ vegetation stability, variational
$W^{1,2}_0(\Omega)$ water perturbation energy estimates, and spatially homogeneous / high-frequency
coupled linearization obstructions from Section 4.2 of Tadej, Martinez-Garcia, and Hecht
(`arXiv:2601.06681v2`), proved under standard Lean axioms:

- **Decoupled $L^2(\Omega)$ vegetation stability & stationary connection**: bounded multiplication
  `mulCZeroOmegaL2`, linearized non-local vegetation generator `linearizedVegOpL2` and semigroup
  `linearizedVegFlow`, Rayleigh-quotient exponential decay `norm_sq_le_exp_of_linearizedVegOpL2`,
  and direct connection `existsUnique_localKinetic_stationary_linearizedVegFlow_decay` to the
  stationary profiles of `StationarySolutions`.
- **Variational $W^{1,2}_0(\Omega)$ water & joint $L^2(\Omega) \times L^2(\Omega)$ decay**:
  parameter-free variational Dirichlet coercivity `waterEnergyForm_ge_firstDirichletEigenvalue` via
  `TauCeti.PDE.dirichletVariationalEigenvalue`, spatial Cauchy–Schwarz / $\varepsilon$-Young
  coupling `abs_inner_waterCoupling_le`, connected non-resonant, resonant, and resonance-free joint
  perturbation decay on `W1p0 volume Ω 2` (`norm_sq_waterPerturbation_le_nonresonant`,
  `norm_sq_waterPerturbation_le_resonant`, `exists_joint_perturbation_exp_decay`), and the concrete
  1D witness `exists_nontrivial_joint_perturbation_decay_1D` on $(-1, 1)$.
- **Coupled reaction Jacobian & $(1,1)$-block localization**: the $2 \times 2$ reaction Jacobian
  `kineticJacobian` of the compiled reaction-diffusion system at $(v_*, w_*)$ with Hurwitz
  criterion `kineticJacobian_hurwitz_iff`, homogeneous instability counterexample
  `trace_kineticJacobian_counterexample`, and high-frequency $(1,1)$-block non-dissipativity
  `exists_unit_inner_coupledVegBlock_pos` whenever $d_v < B$.

For the one-dimensional rescaled dispersal second-order Taylor expansion in Section 5, see
`DispersalTaylor`.

## Main declarations

- `mulCZeroOmegaL2`, `coeFn_mulCZeroOmegaL2`, `norm_mulCZeroOmegaL2_le`,
  `mulCZeroOmegaL2_constIndicator`, `inner_mulCZeroOmegaL2_le`
- `linearizedVegOpL2`, `linearizedVegOpL2_apply`, `inner_linearizedVegOpL2_le`,
  `linearizedVegFlow`, `linearizedVegFlow_zero`, `hasDerivAt_linearizedVegFlow`,
  `eq_linearizedVegFlow`, `norm_sq_le_exp_of_linearizedVegOpL2`, `norm_sq_linearizedVegFlow_le`,
  `existsUnique_localKinetic_stationary_linearizedVegFlow_decay`
- `waterPerturbationReaction_sub_eq`, `dirichletVariationalEigenvalue_one_pos`,
  `waterEnergyForm_ge_firstDirichletEigenvalue`, `waterEnergyForm_ge_poincare`,
  `abs_inner_waterCoupling_le`, `IsVariationalWaterPerturbationSubsolution`,
  `norm_sq_waterPerturbation_le_nonresonant`, `norm_sq_waterPerturbation_le_resonant`,
  `exists_joint_perturbation_exp_decay`, `exists_nontrivial_joint_perturbation_decay_1D`
- `kineticJacobian`, `kineticJacobian_def`, `kineticJacobian_eq_at_steadyState`,
  `trace_kineticJacobian`, `det_kineticJacobian`, `det_kineticJacobian_vStar3_pos`,
  `eval_charpoly_kineticJacobian_complex`, `kineticJacobian_hurwitz_iff`,
  `trace_kineticJacobian_counterexample`, `exists_unit_inner_linearizedVegOpL2_near`,
  `exists_unit_inner_coupledVegBlock_ge`, `exists_unit_inner_coupledVegBlock_pos`

## Source correspondence

- `main.tex` Section 4.2 (`main.tex:873-949`,
  `\label{thm:Stationary-Solutions-Stability}`, `\label{eq:varphi}`,
  `\label{eq:v_energy_estimate_1}`, `\label{eq:v_energy_estimate_2}`,
  `\label{eq:v_energy_estimate_3}`, `\label{eq:w_non-linear_term}`,
  `\label{eq:w_energy_estimate_1}`, `\label{eq:w_energy_estimate_2}`,
  `\label{eq:w_energy_estimate_3}`, `\label{eq:w_energy_estimate_4}`).
- `main.tex` Section 1.1 (`main.tex:132-135`,
  `\label{eq:u}`–`\label{eq:v}`) and Section 4.2 (`main.tex:873-876`,
  `\label{thm:Stationary-Solutions-Stability}`): $2 \times 2$ reaction Jacobian `kineticJacobian`
  at $(v_*, w_*)$ and $(1,1)$-block high-frequency localization.

## Formalization notes

- Erratum 1 (`main.tex:947`, `\label{eq:w_energy_estimate_4}`): divides by $\mu - 2 d_v \beta_1$
  without handling the resonant case $\mu = 2 \gamma_v$; repaired on canonical $W^{1,2}_0(\Omega)$
  and $L^2(\Omega)$ carriers by `norm_sq_waterPerturbation_le_resonant` and
  `exists_joint_perturbation_exp_decay`.
- Erratum 2 (`main.tex:873-908`, `\label{thm:Stationary-Solutions-Stability}`): the compiled proof
  analyzes the decoupled quasi-stationary linearization, whereas the $2 \times 2$ reaction Jacobian
  of the compiled reaction-diffusion system (`\label{eq:u}`–`\label{eq:v}`, `main.tex:132-135`) at
  $(v_*, w_*)$ requires the Hopf threshold $B < v_*^2 + 1$ (`kineticJacobian_hurwitz_iff`),
  furnishing a spatially homogeneous ($d_v, d_w \to 0$) instability counterexample at
  $(A, B) = (21, 10)$ (`trace_kineticJacobian_counterexample`), and the coupled $(1,1)$ vegetation
  block $d_v \mathcal{L} + B I$ loses $L^2(\Omega)$ dissipativity whenever $d_v < B$
  (`exists_unit_inner_coupledVegBlock_pos`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

namespace Papers.arxiv_2601_06681

open TauCeti TauCeti.PDE

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Private abstract $L^2$, Sobolev, measure, and ODE comparison helpers -/

section PrivateHelpers

private lemma memLp_mul_of_bdd_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hm_meas : AEStronglyMeasurable m μ) {C : ℝ} (hC : 0 ≤ C)
    (hm_bd : ∀ᵐ x ∂μ, |m x| ≤ C) (φ : Lp ℝ 2 μ) : MemLp (fun x ↦ m x * φ x) 2 μ :=
  ((Lp.memLp φ).const_mul C).mono (hm_meas.mul (Lp.aestronglyMeasurable φ)) <|
    hm_bd.mono fun _ hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private lemma norm_toLp_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hm_meas : AEStronglyMeasurable m μ) {C : ℝ} (hC : 0 ≤ C)
    (hm_bd : ∀ᵐ x ∂μ, |m x| ≤ C) (φ : Lp ℝ 2 μ) :
    ‖(memLp_mul_of_bdd_ae hm_meas hC hm_bd φ).toLp (fun x ↦ m x * φ x)‖ ≤ C * ‖φ‖ := by
  have hle : eLpNorm (fun x ↦ m x * φ x) 2 μ ≤ eLpNorm (C • (φ : α → ℝ)) 2 μ :=
    eLpNorm_mono_ae (hm_meas.mul (Lp.aestronglyMeasurable φ)) <| hm_bd.mono fun _ hx ↦ by
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hC]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hmul : eLpNorm (C • (φ : α → ℝ)) 2 μ = ENNReal.ofReal C * eLpNorm φ 2 μ := by
    simpa [Real.eNorm_eq_ofReal hC] using eLpNorm_const_smul C (φ : α → ℝ) 2 μ
  rw [Lp.norm_toLp, Lp.norm_def]
  calc (eLpNorm (fun x ↦ m x * φ x) 2 μ).toReal
      ≤ (ENNReal.ofReal C * eLpNorm φ 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top φ))
          (hle.trans_eq hmul)
    _ = C * (eLpNorm φ 2 μ).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

private lemma inner_toLp_mul_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hm_meas : AEStronglyMeasurable m μ) {C : ℝ} (hC : 0 ≤ C)
    (hm_bd : ∀ᵐ x ∂μ, |m x| ≤ C) (φ : Lp ℝ 2 μ) :
    ⟪(memLp_mul_of_bdd_ae hm_meas hC hm_bd φ).toLp (fun x ↦ m x * φ x), φ⟫_ℝ =
      ∫ x, m x * φ x ^ 2 ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae <| (memLp_mul_of_bdd_ae hm_meas hC hm_bd φ).coeFn_toLp.mono fun _ hx ↦ by
    dsimp only; rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma integral_sq_lp_eq_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : Lp ℝ 2 μ) : ∫ x, φ x ^ 2 ∂μ = ‖φ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq])

private lemma integrable_mul_lp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hm_meas : AEStronglyMeasurable m μ) {C : ℝ}
    (hm_bd : ∀ᵐ x ∂μ, |m x| ≤ C) (φ : Lp ℝ 2 μ) : Integrable (fun x ↦ m x * φ x ^ 2) μ :=
  ((Lp.memLp φ).integrable_sq.const_mul C).mono'
    (hm_meas.mul ((Lp.aestronglyMeasurable φ).pow 2)) <| hm_bd.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (φ x))]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

private lemma inner_toLp_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hm_meas : AEStronglyMeasurable m μ) {C M : ℝ} (hC : 0 ≤ C)
    (hm_bd : ∀ᵐ x ∂μ, |m x| ≤ C) (hm_le : ∀ᵐ x ∂μ, m x ≤ M) (φ : Lp ℝ 2 μ) :
    ⟪(memLp_mul_of_bdd_ae hm_meas hC hm_bd φ).toLp (fun x ↦ m x * φ x), φ⟫_ℝ ≤ M * ‖φ‖ ^ 2 := by
  rw [inner_toLp_mul_eq_integral hm_meas hC hm_bd φ, ← integral_sq_lp_eq_norm_sq φ,
    ← integral_const_mul]
  exact integral_mono_ae (integrable_mul_lp_sq hm_meas hm_bd φ)
    ((Lp.memLp φ).integrable_sq.const_mul M)
    (hm_le.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg _))

private lemma abs_inner_toLp_mul_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : α → ℝ} (hm_meas : AEStronglyMeasurable m μ) {C c₀ δ : ℝ} (hC : 0 ≤ C)
    (hm_bd : ∀ᵐ x ∂μ, |m x| ≤ C) (φ : Lp ℝ 2 μ)
    (hclose : ∀ᵐ x ∂μ, φ x ≠ 0 → |m x - c₀| ≤ δ) :
    |⟪(memLp_mul_of_bdd_ae hm_meas hC hm_bd φ).toLp (fun x ↦ m x * φ x), φ⟫_ℝ - c₀ * ‖φ‖ ^ 2| ≤
      δ * ‖φ‖ ^ 2 := by
  rw [inner_toLp_mul_eq_integral hm_meas hC hm_bd φ, ← integral_sq_lp_eq_norm_sq φ,
    ← integral_const_mul]
  have h1 := integrable_mul_lp_sq hm_meas hm_bd φ
  have h2 : Integrable (fun x ↦ c₀ * φ x ^ 2) μ := (Lp.memLp φ).integrable_sq.const_mul c₀
  rw [← integral_sub h1 h2]
  calc |∫ x, (m x * φ x ^ 2 - c₀ * φ x ^ 2) ∂μ|
      ≤ ∫ x, ‖m x * φ x ^ 2 - c₀ * φ x ^ 2‖ ∂μ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, δ * φ x ^ 2 ∂μ := integral_mono_ae (h1.sub h2).norm
        ((Lp.memLp φ).integrable_sq.const_mul δ) <| hclose.mono fun x hx ↦ by
          dsimp only
          by_cases hφ : φ x = 0
          · simp [hφ]
          · rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (φ x))]
            exact mul_le_mul_of_nonneg_right (hx hφ) (sq_nonneg _)
    _ = δ * ∫ x, φ x ^ 2 ∂μ := integral_const_mul _ _

private lemma norm_sq_le_exp_of_hasDerivWithinAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ φ' : ℝ → H} {γ : ℝ} (hcont : ContinuousOn φ (Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ici t) t)
    (hdiss : ∀ t ∈ Ici (0 : ℝ), ⟪φ' t, φ t⟫_ℝ ≤ -γ * ‖φ t‖ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖φ t‖ ^ 2 ≤ ‖φ 0‖ ^ 2 * Real.exp (-2 * γ * t) := by
  have hV : ContinuousOn (fun s ↦ ‖φ s‖ ^ 2) (Ici 0) :=
    (continuous_norm.comp_continuousOn hcont).pow 2
  simpa [sub_zero, neg_mul] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV
    (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (hderiv s hs))
    (fun s hs ↦ by rw [real_inner_comm]; linarith [hdiss s hs]) ht

private lemma isFiniteMeasure_restrict_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).1 hΩb
  exact isFiniteMeasure_restrict.2
    ((measure_mono hR).trans_lt (isCompact_closedBall 0 R).measure_lt_top).ne

private lemma dotProduct_ofLp_eq_inner {n : ℕ} (η ξ : EuclideanSpace ℝ (Fin n)) :
    η.ofLp ⬝ᵥ ξ.ofLp = ⟪η, ξ⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp

private lemma waterEnergyForm_ge_grad_plus_val {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 ≤ d_w) (v : CZeroOmega Ω) (u : W1p volume Ω 2) :
    d_w * ‖W1p.gradient u‖ ^ 2 + ‖W1p.value u‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ 1 + v x ^ 2) u u := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isBounded hΩb
  have hcoeff_w : MemLp (fun x ↦ energyIntegrand
      (d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (1 + v x ^ 2)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine memLp_energyIntegrand_of_bounds (Lam := d_w) (beta := 0) (gamma := 1 + ‖v‖ ^ 2) hd_w
      aestronglyMeasurable_const aestronglyMeasurable_const
      ((continuousOn_const.add (v.continuousOn.pow 2)).aestronglyMeasurable Ω.isOpen.measurableSet)
      (fun _ _ η ξ ↦ ?_) (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
        abs_of_nonneg hd_w, dotProduct_ofLp_eq_inner, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm η ξ) hd_w
    · rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [v.norm_apply_le x, sq_abs (v x), abs_nonneg (v x), norm_nonneg v]
  have hint_grad : Integrable (fun x ↦ d_w * ‖(jetField u x).2‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_norm_jetField_snd_sq u).const_mul d_w
  have hint_val : Integrable (fun x ↦ (W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.value u)).integrable_sq
  have hint_le : ∫ x in (Ω : Set _), (d_w * ‖(jetField u x).2‖ ^ 2 + (W1p.value u x) ^ 2) ≤
      energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ 1 + v x ^ 2) u u := by
    rw [energyFormH1_def]
    refine integral_mono (hint_grad.add hint_val)
      (integrable_energyIntegrand_jetField hcoeff_w u u) fun x ↦ ?_
    rw [Pi.zero_apply, energyIntegrand_apply, matrixBilinearForm_smul_apply,
      matrixBilinearForm_apply, Matrix.one_mulVec, driftForm_apply, inner_zero_left, zero_mul,
      add_zero, massForm_apply, jetField_apply, dotProduct_ofLp_eq_inner,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (v x * W1p.value u x)]
  rwa [integral_add hint_grad hint_val, integral_const_mul,
    integral_norm_jetField_snd_sq_eq_norm_gradient_sq, integral_sq_lp_eq_norm_sq] at hint_le

private lemma hasDerivAt_exp_real_mul (a s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (Real.exp (a * s) * a) s :=
  (by simpa using (hasDerivAt_id s).const_mul a : HasDerivAt (fun u : ℝ ↦ a * u) a s).exp

private lemma le_barrier_of_waterEnergy_ineq {E_ψ E_ψ' : ℝ → ℝ} (B : ℝ → ℝ)
    {d_w lam₁ C M₀ eps γ_v : ℝ} (heps : 0 < eps) (hcont : ContinuousOn E_ψ (Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt E_ψ (E_ψ' t) (Ici t) t)
    (hineq : ∀ t ∈ Ici (0 : ℝ), (1 / 2 : ℝ) * E_ψ' t ≤
      (-d_w * lam₁ - 1 + C * eps / 2) * E_ψ t + (C * M₀ / (2 * eps)) * Real.exp (-2 * γ_v * t))
    (hB0 : B 0 = E_ψ 0) (hB_deriv : ∀ s : ℝ, HasDerivAt B
      (-(2 * (d_w * lam₁ + 1) - C * eps) * B s + (C * M₀ / eps) * Real.exp (-2 * γ_v * s)) s)
    {t : ℝ} (ht : 0 ≤ t) : E_ψ t ≤ B t := by
  let μ : ℝ := 2 * (d_w * lam₁ + 1) - C * eps
  let W : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * (E_ψ s - B s)
  have hW_cont : ContinuousOn W (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hcont.sub (continuous_iff_continuousAt.2 fun s ↦ (hB_deriv s).continuousAt).continuousOn)
  have hW_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W
      (Real.exp (μ * s) * (E_ψ' s + μ * E_ψ s - (C * M₀ / eps) * Real.exp (-2 * γ_v * s)))
      (Ici s) s := fun s hs ↦
    ((hasDerivAt_exp_real_mul μ s).hasDerivWithinAt.mul
      ((hderiv s hs).sub (hB_deriv s).hasDerivWithinAt)).congr_deriv
      (by dsimp only [Pi.sub_apply, μ]; ring)
  have hW_le : ∀ s ∈ Ici (0 : ℝ),
      Real.exp (μ * s) * (E_ψ' s + μ * E_ψ s - (C * M₀ / eps) * Real.exp (-2 * γ_v * s)) ≤
        -(0 : ℝ) * W s := fun s hs ↦ by
    rw [neg_zero, zero_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hi := hineq s hs
    have h2 : (C * M₀ / eps) * Real.exp (-2 * γ_v * s) =
        2 * ((C * M₀ / (2 * eps)) * Real.exp (-2 * γ_v * s)) := by field_simp [heps.ne']
    dsimp only [μ]; linarith
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_le ht
  rw [show W 0 = 0 by simp [W, hB0], zero_mul] at hbound
  linarith [nonpos_of_mul_nonpos_right hbound (Real.exp_pos (μ * t))]

private theorem water_nonlinear_perturbation_decomp (V W v w : ℝ) :
    V ^ 2 * W - v ^ 2 * w = (V - v) * (V + v) * W + v ^ 2 * (W - w) := by ring

private theorem waterEnergy_le_nonresonant {E_ψ E_ψ' : ℝ → ℝ}
    {d_w lam₁ C M₀ eps γ_v : ℝ} (heps : 0 < eps) (hcont : ContinuousOn E_ψ (Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt E_ψ (E_ψ' t) (Ici t) t)
    (hineq : ∀ t ∈ Ici (0 : ℝ), (1 / 2 : ℝ) * E_ψ' t ≤
      (-d_w * lam₁ - 1 + C * eps / 2) * E_ψ t + (C * M₀ / (2 * eps)) * Real.exp (-2 * γ_v * t))
    (hne : 2 * (d_w * lam₁ + 1) - C * eps ≠ 2 * γ_v) {t : ℝ} (ht : 0 ≤ t) :
    let μ := 2 * (d_w * lam₁ + 1) - C * eps
    E_ψ t ≤ E_ψ 0 * Real.exp (-μ * t) +
      (C * M₀ / (eps * (μ - 2 * γ_v))) * (Real.exp (-2 * γ_v * t) - Real.exp (-μ * t)) := by
  intro μ; have hμ_ne : μ - 2 * γ_v ≠ 0 := sub_ne_zero.2 hne
  refine le_barrier_of_waterEnergy_ineq (fun s ↦ E_ψ 0 * Real.exp (-μ * s) +
      (C * M₀ / (eps * (μ - 2 * γ_v))) * (Real.exp (-2 * γ_v * s) - Real.exp (-μ * s)))
    heps hcont hderiv hineq (by simp) (fun s ↦ ?_) ht
  have h1 := hasDerivAt_exp_real_mul (-μ) s
  refine ((h1.const_mul (E_ψ 0)).add (((hasDerivAt_exp_real_mul (-2 * γ_v) s).sub h1).const_mul
    (C * M₀ / (eps * (μ - 2 * γ_v))))).congr_deriv ?_
  dsimp only [μ]; field_simp [heps.ne', hμ_ne]; ring

private theorem waterEnergy_le_resonant {E_ψ E_ψ' : ℝ → ℝ}
    {d_w lam₁ C M₀ eps γ_v : ℝ} (heps : 0 < eps) (hcont : ContinuousOn E_ψ (Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt E_ψ (E_ψ' t) (Ici t) t)
    (hineq : ∀ t ∈ Ici (0 : ℝ), (1 / 2 : ℝ) * E_ψ' t ≤
      (-d_w * lam₁ - 1 + C * eps / 2) * E_ψ t + (C * M₀ / (2 * eps)) * Real.exp (-2 * γ_v * t))
    (heq : 2 * (d_w * lam₁ + 1) - C * eps = 2 * γ_v) {t : ℝ} (ht : 0 ≤ t) :
    let μ := 2 * (d_w * lam₁ + 1) - C * eps
    E_ψ t ≤ E_ψ 0 * Real.exp (-μ * t) + (C * M₀ / eps) * t * Real.exp (-μ * t) := by
  intro μ
  refine le_barrier_of_waterEnergy_ineq (fun s ↦ E_ψ 0 * Real.exp (-μ * s) +
      (C * M₀ / eps) * s * Real.exp (-μ * s))
    heps hcont hderiv hineq (by simp) (fun s ↦ ?_) ht
  have h1 := hasDerivAt_exp_real_mul (-μ) s
  refine ((h1.const_mul (E_ψ 0)).add
    (((hasDerivAt_id s).const_mul (C * M₀ / eps)).mul h1)).congr_deriv ?_
  change E_ψ 0 * (Real.exp (-μ * s) * -μ) +
      (C * M₀ / eps * 1 * Real.exp (-μ * s) + C * M₀ / eps * s * (Real.exp (-μ * s) * -μ)) =
    -μ * (E_ψ 0 * Real.exp (-μ * s) + C * M₀ / eps * s * Real.exp (-μ * s)) +
      C * M₀ / eps * Real.exp (-2 * γ_v * s)
  rw [show Real.exp (-2 * γ_v * s) = Real.exp (-μ * s) by
    congr 1; dsimp only [μ]; linear_combination s * heq]; ring

private theorem exists_resonanceFree_waterEnergy_decay {E_ψ E_ψ' : ℝ → ℝ}
    {d_w lam₁ C M₀ γ_v : ℝ} (hd_w : 0 ≤ d_w) (hlam₁ : 0 ≤ lam₁)
    (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ_v) (hcont : ContinuousOn E_ψ (Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt E_ψ (E_ψ' t) (Ici t) t)
    (hineq : ∀ eps > 0, ∀ t ∈ Ici (0 : ℝ), (1 / 2 : ℝ) * E_ψ' t ≤
      (-d_w * lam₁ - 1 + C * eps / 2) * E_ψ t + (C * M₀ / (2 * eps)) * Real.exp (-2 * γ_v * t)) :
    ∃ K > 0, ∃ η > 0, ∀ t ≥ 0, E_ψ t ≤ K * Real.exp (-η * t) := by
  by_cases hC0 : C = 0
  · refine ⟨max (E_ψ 0) 0 + 1, by positivity, 2 * (d_w * lam₁ + 1), by positivity, fun t ht ↦ ?_⟩
    have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 2 * (d_w * lam₁ + 1))
      hcont hderiv (fun s hs ↦ by have hi := hineq 1 zero_lt_one s hs; rw [hC0] at hi; linarith) ht
    rw [sub_zero] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left (E_ψ 0) 0]) (Real.exp_pos _).le)
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    let M₁ : ℝ := 2 * (d_w * lam₁ + 1)
    have hM₁ : 2 ≤ M₁ := by dsimp only [M₁]; nlinarith
    have h_choose : ∃ eps > 0, 1 ≤ M₁ - C * eps ∧ M₁ - C * eps ≠ 2 * γ_v := by
      by_cases h1 : M₁ - C * (1 / (2 * C)) = 2 * γ_v
      · refine ⟨1 / (3 * C), by positivity, ?_, ?_⟩
        · rw [show C * (1 / (3 * C)) = 1 / 3 by field_simp [hCpos.ne']]; linarith
        · rw [show C * (1 / (2 * C)) = 1 / 2 by field_simp [hCpos.ne']] at h1
          rw [show C * (1 / (3 * C)) = 1 / 3 by field_simp [hCpos.ne']]; linarith
      · refine ⟨1 / (2 * C), by positivity, ?_, h1⟩
        rw [show C * (1 / (2 * C)) = 1 / 2 by field_simp [hCpos.ne']]; linarith
    obtain ⟨eps, heps, hμ_ge1, hμ_ne⟩ := h_choose
    let μ : ℝ := M₁ - C * eps; let η : ℝ := min μ (2 * γ_v)
    let c₀ : ℝ := C * M₀ / (eps * |μ - 2 * γ_v|)
    have hc₀ : 0 ≤ c₀ := div_nonneg (mul_nonneg hC hM₀) (mul_nonneg heps.le (abs_nonneg _))
    refine ⟨max (E_ψ 0) 0 + c₀ + 1, by positivity, η, lt_min (by linarith) (by positivity),
      fun t ht ↦ ?_⟩
    have hnr := waterEnergy_le_nonresonant heps hcont hderiv (hineq eps heps) hμ_ne ht
    dsimp only at hnr
    have hμ_exp : Real.exp (-μ * t) ≤ Real.exp (-η * t) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left μ (2 * γ_v)])
    have hγ_exp : Real.exp (-2 * γ_v * t) ≤ Real.exp (-η * t) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right μ (2 * γ_v)])
    have hterm2 : (C * M₀ / (eps * (μ - 2 * γ_v))) *
        (Real.exp (-2 * γ_v * t) - Real.exp (-μ * t)) ≤ c₀ * Real.exp (-η * t) := by
      rcases lt_or_gt_of_ne hμ_ne with hlt | hgt
      · have hneg : μ - 2 * γ_v < 0 := sub_neg.2 hlt
        rw [show (C * M₀ / (eps * (μ - 2 * γ_v))) *
              (Real.exp (-2 * γ_v * t) - Real.exp (-μ * t)) =
              c₀ * (Real.exp (-μ * t) - Real.exp (-2 * γ_v * t)) by
            dsimp only [c₀]; rw [abs_of_neg hneg]; field_simp [heps.ne', hneg.ne]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-2 * γ_v * t)]) hc₀
      · rw [show C * M₀ / (eps * (μ - 2 * γ_v)) = c₀ by
            dsimp only [c₀]; rw [abs_of_pos (sub_pos.2 hgt)]]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-μ * t)]) hc₀
    have hterm1 : E_ψ 0 * Real.exp (-μ * t) ≤ max (E_ψ 0) 0 * Real.exp (-η * t) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hμ_exp (le_max_right _ _))
    linarith [Real.exp_pos (-η * t)]

end PrivateHelpers

/-! ### Section 1: Decoupled Linearized Vegetation Operator and $L^2$ Energy Stability -/

section LinearizedVegetation

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Pointwise multiplication by $m \in C_{0,\Omega}(\mathbb{R}^n)$ on $L^2(\Omega)$. -/
def mulCZeroOmegaL2 (Ω : Opens (EuclideanSpace ℝ (Fin n))) (m : CZeroOmega Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  have hm_meas : AEStronglyMeasurable (m : EuclideanSpace ℝ (Fin n) → ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    m.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet
  have hm_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |m x| ≤ ‖m‖ :=
    Eventually.of_forall fun x ↦ m.norm_apply_le x
  let hmem := memLp_mul_of_bdd_ae hm_meas (norm_nonneg m) hm_bd
  LinearMap.mkContinuous
    { toFun φ := (hmem φ).toLp (fun x ↦ m x * φ x)
      map_add' φ ψ := Lp.ext <| by
        filter_upwards [(hmem (φ + ψ)).coeFn_toLp,
          Lp.coeFn_add ((hmem φ).toLp _) ((hmem ψ).toLp _),
          (hmem φ).coeFn_toLp, (hmem ψ).coeFn_toLp, Lp.coeFn_add φ ψ] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' c φ := Lp.ext <| by
        rw [RingHom.id_apply]
        filter_upwards [(hmem (c • φ)).coeFn_toLp, Lp.coeFn_smul c ((hmem φ).toLp _),
          (hmem φ).coeFn_toLp, Lp.coeFn_smul c φ] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    ‖m‖ (norm_toLp_mul_le hm_meas (norm_nonneg m) hm_bd)

/-- Almost-everywhere pointwise action of `mulCZeroOmegaL2`. -/
theorem coeFn_mulCZeroOmegaL2 (Ω : Opens (EuclideanSpace ℝ (Fin n))) (m : CZeroOmega Ω)
    (φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (mulCZeroOmegaL2 Ω m φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ m x * φ x := by
  dsimp only [mulCZeroOmegaL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Operator norm bound `‖mulCZeroOmegaL2 Ω m‖ ≤ ‖m‖`. -/
theorem norm_mulCZeroOmegaL2_le (Ω : Opens (EuclideanSpace ℝ (Fin n))) (m : CZeroOmega Ω) :
    ‖mulCZeroOmegaL2 Ω m‖ ≤ ‖m‖ := by
  unfold mulCZeroOmegaL2; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg m) _

/-- Constant multiplier `c • 1_Ω` acts as scalar multiplication on $L^2(\Omega)$. -/
theorem mulCZeroOmegaL2_constIndicator (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    mulCZeroOmegaL2 Ω (CZeroOmega.constIndicator Ω c) φ = c • φ := Lp.ext <| by
  filter_upwards [coeFn_mulCZeroOmegaL2 Ω (CZeroOmega.constIndicator Ω c) φ,
    Lp.coeFn_smul c φ, ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hx
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, CZeroOmega.constIndicator_apply_mem Ω c hx]

/-- Quadratic-form upper bound for `mulCZeroOmegaL2 Ω m`: if $m \le M$ on $\Omega$, then
$\langle m \varphi, \varphi \rangle_{L^2(\Omega)} \le M \|\varphi\|_{L^2(\Omega)}^2$. -/
theorem inner_mulCZeroOmegaL2_le (Ω : Opens (EuclideanSpace ℝ (Fin n))) {m : CZeroOmega Ω}
    {M : ℝ} (hm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), m x ≤ M)
    (φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ⟪mulCZeroOmegaL2 Ω m φ, φ⟫_ℝ ≤ M * ‖φ‖ ^ 2 :=
  inner_toLp_mul_le (m.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) (norm_nonneg m)
    (Eventually.of_forall fun x ↦ m.norm_apply_le x)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono hm) φ

/-- Linearized non-local vegetation operator $d_v \mathcal{L} + m$ on $L^2(\Omega)$. -/
@[expose]
def linearizedVegOpL2 (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (d_v : ℝ) (m : CZeroOmega Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  d_v • dispersalOpL2 hJ Ω hΩb + mulCZeroOmegaL2 Ω m

/-- Pointwise formula for `linearizedVegOpL2`. -/
@[simp]
theorem linearizedVegOpL2_apply (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (d_v : ℝ) (m : CZeroOmega Ω)
    (φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    linearizedVegOpL2 hJ Ω hΩb d_v m φ =
      d_v • dispersalOpL2 hJ Ω hΩb φ + mulCZeroOmegaL2 Ω m φ := rfl

/-- Dissipativity / Rayleigh-quotient energy estimate: if $d_v \ge 0$ and $m(x) \le -c$ on
$\Omega$, then $\langle (d_v \mathcal{L} + m) \varphi, \varphi \rangle_{L^2(\Omega)} \le
-(d_v \beta_1(\Omega) + c) \|\varphi\|_{L^2(\Omega)}^2$. -/
theorem inner_linearizedVegOpL2_le (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {d_v c : ℝ} (hd_v : 0 ≤ d_v)
    {m : CZeroOmega Ω} (hm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), m x ≤ -c)
    (φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ⟪linearizedVegOpL2 hJ Ω hΩb d_v m φ, φ⟫_ℝ ≤
      -(d_v * principalEigenvalue hJ Ω hΩb hΩne + c) * ‖φ‖ ^ 2 := by
  rw [linearizedVegOpL2_apply, inner_add_left, real_inner_smul_left]
  have hdisp : ⟪dispersalOpL2 hJ Ω hΩb φ, φ⟫_ℝ ≤
      -principalEigenvalue hJ Ω hΩb hΩne * ‖φ‖ ^ 2 := by
    have h := principalEigenvalue_mul_norm_sq_le hJ Ω hΩb hΩne φ
    rw [inner_neg_left] at h; linarith
  linarith [mul_le_mul_of_nonneg_left hdisp hd_v, inner_mulCZeroOmegaL2_le Ω hm φ]

/-- Exponential semigroup flow $t \mapsto e^{t (d_v \mathcal{L} + m)} \varphi_0$ solving the
linearized vegetation evolution equation on $L^2(\Omega)$. -/
def linearizedVegFlow (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (d_v : ℝ) (m : CZeroOmega Ω)
    (φ₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  NormedSpace.exp (t • linearizedVegOpL2 hJ Ω hΩb d_v m) φ₀

/-- Initial condition `linearizedVegFlow ... φ₀ 0 = φ₀`. -/
@[simp]
theorem linearizedVegFlow_zero (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (d_v : ℝ) (m : CZeroOmega Ω)
    (φ₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    linearizedVegFlow hJ Ω hΩb d_v m φ₀ 0 = φ₀ := by simp [linearizedVegFlow]

/-- The semigroup flow `linearizedVegFlow` is $C^1$ and solves
$\varphi'(t) = (d_v \mathcal{L} + m) \varphi(t)$. -/
theorem hasDerivAt_linearizedVegFlow (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (d_v : ℝ) (m : CZeroOmega Ω)
    (φ₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (t : ℝ) :
    HasDerivAt (linearizedVegFlow hJ Ω hΩb d_v m φ₀)
      (linearizedVegOpL2 hJ Ω hΩb d_v m (linearizedVegFlow hJ Ω hΩb d_v m φ₀ t)) t := by
  let A := linearizedVegOpL2 hJ Ω hΩb d_v m
  refine ((hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t φ₀)).congr_deriv ?_
  change (A * NormedSpace.exp (t • A)) φ₀ + NormedSpace.exp (t • A) 0 =
    A (NormedSpace.exp (t • A) φ₀)
  rw [map_zero, add_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Uniqueness of solutions to the linearized vegetation Cauchy problem on $[0, \infty)$. -/
theorem eq_linearizedVegFlow (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (d_v : ℝ) (m : CZeroOmega Ω)
    {φ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hcont : ContinuousOn φ (Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt φ (linearizedVegOpL2 hJ Ω hΩb d_v m (φ t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    φ t = linearizedVegFlow hJ Ω hΩb d_v m (φ 0) t :=
  ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hcont hderiv ht

/-- Energy-method exponential decay for any solution of $\varphi_t = d_v \mathcal{L} \varphi +
m \varphi$ with $m \le -c$ on $\Omega$. -/
theorem norm_sq_le_exp_of_linearizedVegOpL2 (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {d_v c : ℝ} (hd_v : 0 ≤ d_v)
    {m : CZeroOmega Ω} (hm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), m x ≤ -c)
    {φ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hcont : ContinuousOn φ (Ici 0))
    (hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt φ (linearizedVegOpL2 hJ Ω hΩb d_v m (φ t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖φ t‖ ^ 2 ≤
      ‖φ 0‖ ^ 2 * Real.exp (-2 * (d_v * principalEigenvalue hJ Ω hΩb hΩne + c) * t) :=
  norm_sq_le_exp_of_hasDerivWithinAt hcont hderiv
    (fun s _ ↦ inner_linearizedVegOpL2_le hJ Ω hΩb hΩne hd_v hm (φ s)) ht

/-- Exponential $L^2(\Omega)$ stability of the semigroup flow `linearizedVegFlow`. -/
theorem norm_sq_linearizedVegFlow_le (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {d_v c : ℝ} (hd_v : 0 ≤ d_v)
    {m : CZeroOmega Ω} (hm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), m x ≤ -c)
    (φ₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) {t : ℝ} (ht : 0 ≤ t) :
    ‖linearizedVegFlow hJ Ω hΩb d_v m φ₀ t‖ ^ 2 ≤
      ‖φ₀‖ ^ 2 * Real.exp (-2 * (d_v * principalEigenvalue hJ Ω hΩb hΩne + c) * t) := by
  simpa only [linearizedVegFlow_zero] using norm_sq_le_exp_of_linearizedVegOpL2 hJ Ω hΩb hΩne hd_v
    hm (continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_linearizedVegFlow hJ Ω hΩb d_v m φ₀ s).continuousAt).continuousOn
    (fun s _ ↦ (hasDerivAt_linearizedVegFlow hJ Ω hΩb d_v m φ₀ s).hasDerivWithinAt) ht

/-- Connected stationary existence and linearized $L^2(\Omega)$ semigroup decay: for any bounded
nonempty open $\Omega \subset \mathbb{R}^n$, $B > 0$, and $A > 2 B$, there exist $R_* > 0$,
$D_v > 0$, and $c > 0$ such that for every $0 < d_v < D_v$, the unique stationary solution $V$ of
$d_v \mathcal{L} V + g_{\mathrm{kin}}(V) = 0$ near $v_{*,3} \mathbf{1}_\Omega$ has Fréchet
derivative acting by `localKineticDerivMultiplier Ω A B V ≤ -c` on $\Omega$, and its linearized
semigroup flow decays exponentially in $L^2(\Omega)$ at rate $2 (d_v \beta_1(\Omega) + c)$. -/
theorem existsUnique_localKinetic_stationary_linearizedVegFlow_decay (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {A B : ℝ} (hB : 0 < B)
    (hAB : 2 * B < A) :
    ∃ R_star > 0, ∃ D_v > 0, ∃ c > 0,
      ∀ {d_v : ℝ}, 0 < d_v → d_v < D_v →
        ∃! V : CZeroOmega Ω,
          V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω (vStar3 A B)) R_star ∧
          V ≠ 0 ∧ d_v • dispersalOp hJ Ω hΩb V + localKineticMap Ω A B V = 0 ∧
          (∀ h : CZeroOmega Ω,
            fderiv ℝ (localKineticMap Ω A B) V h =
              (localKineticDerivMultiplier Ω A B V).mul h) ∧
          (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
            localKineticDerivMultiplier Ω A B V x ≤ -c) ∧
          ∀ (φ₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) {t : ℝ},
            0 ≤ t →
            ‖linearizedVegFlow hJ Ω hΩb d_v (localKineticDerivMultiplier Ω A B V) φ₀ t‖ ^ 2 ≤
              ‖φ₀‖ ^ 2 * Real.exp (-2 * (d_v * principalEigenvalue hJ Ω hΩb hΩne + c) * t) := by
  obtain ⟨R_star, hR_pos, D_v, hD_pos, c, hc_pos, hball, huniq⟩ :=
    existsUnique_localKinetic_stationary hJ hΩb hΩne hB hAB
  refine ⟨R_star, hR_pos, D_v, hD_pos, c, hc_pos, fun {d_v} hd_v hd_v_lt ↦ ?_⟩
  obtain ⟨V, ⟨hV_mem, hV_ne, hV_sol⟩, hV_uniq⟩ := huniq d_v hd_v hd_v_lt
  have hm_le := (hball V hV_mem).1
  refine ⟨V, ⟨hV_mem, hV_ne, hV_sol, fderiv_localKineticMap_apply Ω A B V, hm_le,
      fun φ₀ {t} ht ↦ norm_sq_linearizedVegFlow_le hJ Ω hΩb hΩne hd_v.le hm_le φ₀ ht⟩,
    fun V' ⟨h1, h2, h3, _, _, _⟩ ↦ hV_uniq V' ⟨h1, h2, h3⟩⟩

end LinearizedVegetation

/-! ### Section 2: Variational $W^{1,2}_0(\Omega)$ Water Perturbation and Joint $L^2$ Decay -/

section WaterEnergyStability

/-- Function-space decomposition of the nonlinear water reaction difference
$V^2 W - v^2 w = (V - v)(V + v) W + v^2 (W - w)$ in $C_{0,\Omega}(\mathbb{R}^n)$ for
$V, v \in C_{0,\Omega}(\mathbb{R}^n)$ and $W, w \in C_0(\Omega)$. -/
theorem waterPerturbationReaction_sub_eq {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (V v : CZeroOmega Ω) (W w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (V.mul V).mul (dirichletC0ToCZeroOmega Ω W) - (v.mul v).mul (dirichletC0ToCZeroOmega Ω w) =
      ((V - v).mul (V + v)).mul (dirichletC0ToCZeroOmega Ω W) +
        (v.mul v).mul (dirichletC0ToCZeroOmega Ω (W - w)) := by
  ext x
  rw [map_sub, CZeroOmega.sub_apply, CZeroOmega.add_apply]
  simp only [CZeroOmega.mul_apply, CZeroOmega.sub_apply, CZeroOmega.add_apply, ← sq]
  exact water_nonlinear_perturbation_decomp _ _ _ _

/-- Strict positivity of the first variational Dirichlet eigenvalue
`dirichletVariationalEigenvalue Ω 1` on any bounded nonempty open domain
$\Omega \subset \mathbb{R}^n$ with $n \ge 1$. -/
theorem dirichletVariationalEigenvalue_one_pos {n : ℕ} (hn : 0 < n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    0 < dirichletVariationalEigenvalue Ω 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded hΩb
  rw [dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue hcoeff hcoercive hΩne]
  exact firstDirichletEigenvalue_pos hcoeff hcoercive hΩb
    (fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _) hΩne

/-- Coercivity of the water perturbation Dirichlet energy form on $W^{1,2}_0(\Omega)$ via the
first variational Dirichlet eigenvalue $\lambda_1(\Omega) =
\mathrm{dirichletVariationalEigenvalue}\,\Omega\,1$ of $-\Delta$. -/
theorem waterEnergyForm_ge_firstDirichletEigenvalue {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 ≤ d_w) (v : CZeroOmega Ω) (ψ : W1p0 volume Ω 2) :
    (d_w * dirichletVariationalEigenvalue Ω 1 + 1) *
        ‖W1p.value (ψ : W1p volume Ω 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ 1 + v x ^ 2) (ψ : W1p volume Ω 2) (ψ : W1p volume Ω 2) := by
  have hlam1 := dirichletVariationalEigenvalue_one_mul_norm_sq_le ψ
  rw [dirichletL2NormSq_def, dirichletEnergy_def] at hlam1
  have hge := waterEnergyForm_ge_grad_plus_val Ω hΩb hd_w v (ψ : W1p volume Ω 2)
  linarith [mul_le_mul_of_nonneg_left hlam1 hd_w]

/-- Explicit ball-Poincaré lower bound for the water perturbation energy form on
$W^{1,2}_0(\Omega)$ when $\Omega \subset B(z, R)$ ($R > 0$). -/
theorem waterEnergyForm_ge_poincare {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    {d_w : ℝ} (hd_w : 0 ≤ d_w) (v : CZeroOmega Ω) (ψ : W1p0 volume Ω 2) :
    (d_w / (4 * R ^ 2) + 1) * ‖W1p.value (ψ : W1p volume Ω 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0
        (fun x ↦ 1 + v x ^ 2) (ψ : W1p volume Ω 2) (ψ : W1p volume Ω 2) := by
  have hpoin : ‖W1p.value ψ.1‖ ^ 2 / (4 * R ^ 2) ≤ ‖W1p.gradient ψ.1‖ ^ 2 := by
    have h := mul_self_le_mul_self (norm_nonneg _)
      (W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball ψ.2)
    have hsq : ‖W1p.value ψ.1‖ ^ 2 ≤ 4 * R ^ 2 * ‖W1p.gradient ψ.1‖ ^ 2 := by
      calc ‖W1p.value ψ.1‖ ^ 2 = ‖W1p.value ψ.1‖ * ‖W1p.value ψ.1‖ := sq _
        _ ≤ (2 * R * ‖W1p.gradient ψ.1‖) * (2 * R * ‖W1p.gradient ψ.1‖) := h
        _ = 4 * R ^ 2 * ‖W1p.gradient ψ.1‖ ^ 2 := by ring
    exact (div_le_iff₀ (by positivity : 0 < 4 * R ^ 2)).2 (by linarith)
  have hmul : d_w / (4 * R ^ 2) * ‖W1p.value ψ.1‖ ^ 2 ≤ d_w * ‖W1p.gradient ψ.1‖ ^ 2 := by
    simpa [div_mul_eq_mul_div, mul_div_assoc] using mul_le_mul_of_nonneg_left hpoin hd_w
  linarith [waterEnergyForm_ge_grad_plus_val Ω (isBounded_ball.subset hball) hd_w v ψ.1]

/-- Spatial $L^2(\Omega)$ Cauchy–Schwarz and $\varepsilon$-Young bound on the water-vegetation
coupling inner product $\langle W (V + v_t) \varphi, \psi \rangle_{L^2(\Omega)}$. -/
theorem abs_inner_waterCoupling_le {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (W : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) (V v_t : CZeroOmega Ω)
    (φ ψ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) {C eps : ℝ}
    (hC : ‖W‖ * (‖V‖ + ‖v_t‖) ≤ C) (heps : 0 < eps) :
    |⟪mulCZeroOmegaL2 Ω ((dirichletC0ToCZeroOmega Ω W).mul (V + v_t)) φ, ψ⟫_ℝ| ≤
      (C * eps / 2) * ‖ψ‖ ^ 2 + (C / (2 * eps)) * ‖φ‖ ^ 2 := by
  let m : CZeroOmega Ω := (dirichletC0ToCZeroOmega Ω W).mul (V + v_t)
  have hm_norm : ‖m‖ ≤ C := by
    refine (CZeroOmega.norm_mul_le _ _).trans ?_
    rw [(dirichletC0ToCZeroOmega Ω).norm_map]
    exact (mul_le_mul_of_nonneg_left (norm_add_le V v_t) (norm_nonneg W)).trans hC
  have hC0 : 0 ≤ C := (norm_nonneg m).trans hm_norm
  have hcs : |⟪mulCZeroOmegaL2 Ω m φ, ψ⟫_ℝ| ≤ C * (‖φ‖ * ‖ψ‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖mulCZeroOmegaL2 Ω m φ‖ * ‖ψ‖
        ≤ (‖mulCZeroOmegaL2 Ω m‖ * ‖φ‖) * ‖ψ‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg ψ)
      _ ≤ (C * ‖φ‖) * ‖ψ‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((norm_mulCZeroOmegaL2_le Ω m).trans hm_norm)
            (norm_nonneg φ)) (norm_nonneg ψ)
      _ = C * (‖φ‖ * ‖ψ‖) := by ring
  have hyoung : ‖φ‖ * ‖ψ‖ ≤ (eps ^ 2 * ‖ψ‖ ^ 2 + ‖φ‖ ^ 2) / (2 * eps) :=
    (le_div_iff₀ (by positivity : 0 < 2 * eps)).2 (by nlinarith [sq_nonneg (eps * ‖ψ‖ - ‖φ‖)])
  calc |⟪mulCZeroOmegaL2 Ω m φ, ψ⟫_ℝ|
      ≤ C * ((eps ^ 2 * ‖ψ‖ ^ 2 + ‖φ‖ ^ 2) / (2 * eps)) :=
        hcs.trans (mul_le_mul_of_nonneg_left hyoung hC0)
    _ = (C * eps / 2) * ‖ψ‖ ^ 2 + (C / (2 * eps)) * ‖φ‖ ^ 2 := by field_simp [heps.ne']

/-- Variational $L^2(\Omega)$ energy dissipation inequality for a $W^{1,2}_0(\Omega)$-valued water
perturbation $u(t) = W - w(t)$ coupled to a vegetation perturbation $\varphi(t) \in L^2(\Omega)$
along a vegetation trajectory $v(t) \in C_{0,\Omega}(\mathbb{R}^n)$ and stationary pair $(V, W)$. -/
structure IsVariationalWaterPerturbationSubsolution {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (d_w : ℝ) (V : CZeroOmega Ω)
    (W : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : ℝ → CZeroOmega Ω)
    (φ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (u : ℝ → W1p0 volume Ω 2) : Prop where
  /-- Continuity of $t \mapsto \|u(t)\|_{L^2(\Omega)}^2$ on $[0, \infty)$. -/
  continuousOn_norm_sq : ContinuousOn (fun t ↦ ‖W1p.value (u t : W1p volume Ω 2)‖ ^ 2) (Ici 0)
  /-- Right-hand derivative upper bound from testing the water perturbation PDE with $u(t) \in
  W^{1,2}_0(\Omega)$. -/
  exists_hasDerivWithinAt_le :
    ∀ t ∈ Ici (0 : ℝ), ∃ E' : ℝ,
      HasDerivWithinAt (fun s ↦ ‖W1p.value (u s : W1p volume Ω 2)‖ ^ 2) E' (Ici t) t ∧
      (1 / 2 : ℝ) * E' ≤
        -energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x ↦ 1 + v t x ^ 2) (u t : W1p volume Ω 2) (u t : W1p volume Ω 2) -
        ⟪mulCZeroOmegaL2 Ω ((dirichletC0ToCZeroOmega Ω W).mul (V + v t)) (φ t),
          W1p.value (u t : W1p volume Ω 2)⟫_ℝ

private lemma exists_deriv_ineq_of_variationalSubsolution {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {d_v d_w c R_v : ℝ} (hd_v : 0 ≤ d_v)
    (hd_w : 0 ≤ d_w) {m : CZeroOmega Ω} (hm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), m x ≤ -c)
    {V : CZeroOmega Ω} {W : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v : ℝ → CZeroOmega Ω} (hv_bd : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ R_v)
    {φ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt φ (linearizedVegOpL2 hJ Ω hΩb d_v m (φ t)) (Ici t) t)
    {u : ℝ → W1p0 volume Ω 2} (hu : IsVariationalWaterPerturbationSubsolution d_w V W v φ u) :
    let E_ψ := fun t ↦ ‖W1p.value (u t : W1p volume Ω 2)‖ ^ 2
    let C := ‖W‖ * (‖V‖ + R_v)
    let lam₁ := dirichletVariationalEigenvalue Ω 1
    let γ_v := d_v * principalEigenvalue hJ Ω hΩb hΩne + c
    0 ≤ C ∧ ∃ E_ψ' : ℝ → ℝ,
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt E_ψ (E_ψ' t) (Ici t) t) ∧
      ∀ eps > 0, ∀ t ∈ Ici (0 : ℝ), (1 / 2 : ℝ) * E_ψ' t ≤
        (-d_w * lam₁ - 1 + C * eps / 2) * E_ψ t +
          (C * ‖φ 0‖ ^ 2 / (2 * eps)) * Real.exp (-2 * γ_v * t) := by
  classical
  intro E_ψ C lam₁ γ_v
  have hR_v : 0 ≤ R_v := (norm_nonneg (v 0)).trans (hv_bd 0 (le_rfl : (0 : ℝ) ≤ 0))
  have hC_nn : 0 ≤ C := mul_nonneg (norm_nonneg W) (add_nonneg (norm_nonneg V) hR_v)
  let E_ψ' : ℝ → ℝ := fun t ↦
    if ht : t ∈ Ici (0 : ℝ) then (hu.exists_hasDerivWithinAt_le t ht).choose else 0
  refine ⟨hC_nn, E_ψ', fun t ht ↦ ?_, fun eps heps t ht ↦ ?_⟩
  · simpa only [E_ψ', dite_eq_left ht] using (hu.exists_hasDerivWithinAt_le t ht).choose_spec.1
  · have hE' := (hu.exists_hasDerivWithinAt_le t ht).choose_spec.2
    have hcoer := waterEnergyForm_ge_firstDirichletEigenvalue Ω hΩb hd_w (v t) (u t)
    have hC_t : ‖W‖ * (‖V‖ + ‖v t‖) ≤ C :=
      mul_le_mul_of_nonneg_left (add_le_add_right (hv_bd t ht) _) (norm_nonneg W)
    have hcpl := abs_inner_waterCoupling_le Ω W V (v t) (φ t)
      (W1p.value (u t : W1p volume Ω 2)) hC_t heps
    have hneg_cpl : -⟪mulCZeroOmegaL2 Ω ((dirichletC0ToCZeroOmega Ω W).mul (V + v t)) (φ t),
        W1p.value (u t : W1p volume Ω 2)⟫_ℝ ≤
        (C * eps / 2) * E_ψ t + (C / (2 * eps)) * ‖φ t‖ ^ 2 := (neg_le_abs _).trans hcpl
    have hφ_exp : ‖φ t‖ ^ 2 ≤ ‖φ 0‖ ^ 2 * Real.exp (-2 * γ_v * t) :=
      norm_sq_le_exp_of_linearizedVegOpL2 hJ Ω hΩb hΩne hd_v hm hφ_cont hφ_deriv ht
    have hφ_term : (C / (2 * eps)) * ‖φ t‖ ^ 2 ≤
        (C * ‖φ 0‖ ^ 2 / (2 * eps)) * Real.exp (-2 * γ_v * t) :=
      (mul_le_mul_of_nonneg_left hφ_exp (div_nonneg hC_nn (by positivity))).trans_eq (by ring)
    have hE'_eq : E_ψ' t = (hu.exists_hasDerivWithinAt_le t ht).choose := dite_eq_left ht
    rw [hE'_eq]; dsimp only [E_ψ, lam₁] at hcoer hneg_cpl ⊢; linarith

/-- Non-resonant $L^2(\Omega)$ decay estimate for a variational $W^{1,2}_0(\Omega)$ water
perturbation coupled to the linearized vegetation evolution when
$\mu := 2(d_w \lambda_1(\Omega) + 1) - C \varepsilon \ne 2(d_v \beta_1(\Omega) + c)$. -/
theorem norm_sq_waterPerturbation_le_nonresonant {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {d_v d_w c R_v eps : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 ≤ d_w) (heps : 0 < eps)
    {m : CZeroOmega Ω} (hm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), m x ≤ -c)
    {V : CZeroOmega Ω} {W : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v : ℝ → CZeroOmega Ω} (hv_bd : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ R_v)
    {φ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt φ (linearizedVegOpL2 hJ Ω hΩb d_v m (φ t)) (Ici t) t)
    {u : ℝ → W1p0 volume Ω 2} (hu : IsVariationalWaterPerturbationSubsolution d_w V W v φ u)
    (hne : 2 * (d_w * dirichletVariationalEigenvalue Ω 1 + 1) -
      ‖W‖ * (‖V‖ + R_v) * eps ≠ 2 * (d_v * principalEigenvalue hJ Ω hΩb hΩne + c))
    {t : ℝ} (ht : 0 ≤ t) :
    let C := ‖W‖ * (‖V‖ + R_v)
    let μ := 2 * (d_w * dirichletVariationalEigenvalue Ω 1 + 1) - C * eps
    let γ_v := d_v * principalEigenvalue hJ Ω hΩb hΩne + c
    ‖W1p.value (u t : W1p volume Ω 2)‖ ^ 2 ≤
      ‖W1p.value (u 0 : W1p volume Ω 2)‖ ^ 2 * Real.exp (-μ * t) +
        (C * ‖φ 0‖ ^ 2 / (eps * (μ - 2 * γ_v))) *
          (Real.exp (-2 * γ_v * t) - Real.exp (-μ * t)) := by
  obtain ⟨_, E_ψ', hderiv, hineq⟩ := exists_deriv_ineq_of_variationalSubsolution hJ Ω hΩb hΩne
    hd_v hd_w hm hv_bd hφ_cont hφ_deriv hu
  exact waterEnergy_le_nonresonant heps hu.continuousOn_norm_sq hderiv (hineq eps heps) hne ht

/-- Repaired resonant $L^2(\Omega)$ secular decay estimate for a variational $W^{1,2}_0(\Omega)$
water perturbation when
$\mu := 2(d_w \lambda_1(\Omega) + 1) - C \varepsilon = 2(d_v \beta_1(\Omega) + c)$. -/
theorem norm_sq_waterPerturbation_le_resonant {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {d_v d_w c R_v eps : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 ≤ d_w) (heps : 0 < eps)
    {m : CZeroOmega Ω} (hm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), m x ≤ -c)
    {V : CZeroOmega Ω} {W : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {v : ℝ → CZeroOmega Ω} (hv_bd : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ R_v)
    {φ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt φ (linearizedVegOpL2 hJ Ω hΩb d_v m (φ t)) (Ici t) t)
    {u : ℝ → W1p0 volume Ω 2} (hu : IsVariationalWaterPerturbationSubsolution d_w V W v φ u)
    (heq : 2 * (d_w * dirichletVariationalEigenvalue Ω 1 + 1) -
      ‖W‖ * (‖V‖ + R_v) * eps = 2 * (d_v * principalEigenvalue hJ Ω hΩb hΩne + c))
    {t : ℝ} (ht : 0 ≤ t) :
    let C := ‖W‖ * (‖V‖ + R_v)
    let μ := 2 * (d_w * dirichletVariationalEigenvalue Ω 1 + 1) - C * eps
    ‖W1p.value (u t : W1p volume Ω 2)‖ ^ 2 ≤
      ‖W1p.value (u 0 : W1p volume Ω 2)‖ ^ 2 * Real.exp (-μ * t) +
        (C * ‖φ 0‖ ^ 2 / eps) * t * Real.exp (-μ * t) := by
  obtain ⟨_, E_ψ', hderiv, hineq⟩ := exists_deriv_ineq_of_variationalSubsolution hJ Ω hΩb hΩne
    hd_v hd_w hm hv_bd hφ_cont hφ_deriv hu
  exact waterEnergy_le_resonant heps hu.continuousOn_norm_sq hderiv (hineq eps heps) heq ht

/-- Connected joint $L^2(\Omega) \times L^2(\Omega)$ exponential decay of the vegetation and
variational $W^{1,2}_0(\Omega)$ water perturbations whenever $d_v \beta_1(\Omega) + c > 0$ and
$d_w \ge 0$, unconditionally avoiding resonance by tuning $\varepsilon > 0$. -/
theorem exists_joint_perturbation_exp_decay {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {d_v d_w c R_v : ℝ} (hd_v : 0 ≤ d_v)
    (hd_w : 0 ≤ d_w) (hγ : 0 < d_v * principalEigenvalue hJ Ω hΩb hΩne + c) {m : CZeroOmega Ω}
    (hm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), m x ≤ -c) {V : CZeroOmega Ω}
    {W : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))} {v : ℝ → CZeroOmega Ω}
    (hv_bd : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ R_v)
    {φ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt φ (linearizedVegOpL2 hJ Ω hΩb d_v m (φ t)) (Ici t) t)
    {u : ℝ → W1p0 volume Ω 2} (hu : IsVariationalWaterPerturbationSubsolution d_w V W v φ u) :
    ∃ K > 0, ∃ η > 0, ∀ t ≥ 0,
      ‖φ t‖ ^ 2 + ‖W1p.value (u t : W1p volume Ω 2)‖ ^ 2 ≤ K * Real.exp (-η * t) := by
  obtain ⟨hC_nn, E_ψ', hderiv, hineq⟩ := exists_deriv_ineq_of_variationalSubsolution hJ Ω hΩb hΩne
    hd_v hd_w hm hv_bd hφ_cont hφ_deriv hu
  obtain ⟨K_w, hK_w, η_w, hη_w, hw_decay⟩ := exists_resonanceFree_waterEnergy_decay hd_w
    (dirichletVariationalEigenvalue_nonneg Ω 1) hC_nn (sq_nonneg ‖φ 0‖) hγ
    hu.continuousOn_norm_sq hderiv hineq
  let γ_v := d_v * principalEigenvalue hJ Ω hΩb hΩne + c
  let η : ℝ := min (2 * γ_v) η_w
  refine ⟨‖φ 0‖ ^ 2 + K_w, by positivity, η, lt_min (by positivity) hη_w, fun t ht ↦ ?_⟩
  have hφ_t := norm_sq_le_exp_of_linearizedVegOpL2 hJ Ω hΩb hΩne hd_v hm hφ_cont hφ_deriv ht
  have hw_t := hw_decay t ht
  have hexp1 : Real.exp (-2 * γ_v * t) ≤ Real.exp (-η * t) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left (2 * γ_v) η_w])
  have hexp2 : Real.exp (-η_w * t) ≤ Real.exp (-η * t) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right (2 * γ_v) η_w])
  calc ‖φ t‖ ^ 2 + ‖W1p.value (u t : W1p volume Ω 2)‖ ^ 2
      ≤ ‖φ 0‖ ^ 2 * Real.exp (-2 * γ_v * t) + K_w * Real.exp (-η_w * t) := add_le_add hφ_t hw_t
    _ ≤ ‖φ 0‖ ^ 2 * Real.exp (-η * t) + K_w * Real.exp (-η * t) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hexp2 hK_w.le)
    _ = (‖φ 0‖ ^ 2 + K_w) * Real.exp (-η * t) := by ring

private lemma waterProfile_ne_zero_of_eigenbasis {n : ℕ} {hn : 0 < n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (heig : HasUniformDirichletEigenbasis Ω) {d_w A : ℝ} (hd_w : 0 < d_w) (hA : A ≠ 0)
    (v : CZeroOmega Ω) : waterProfile hΩ hd_w A v ≠ 0 := by
  intro hW0
  obtain ⟨_, _, e, _, u_eig, _, _, hu_val, _, _⟩ := (hasUniformDirichletEigenbasis_def Ω).1 heig
  obtain ⟨u_W, ⟨hu_W, _⟩, _⟩ := existsUnique_waterProfile_weak hΩ hd_w A v
  have hval_zero : W1p.value (u_W : W1p volume Ω 2) = 0 := by
    rw [← dirichletC0ToL2_waterResolvent_eq hΩ hd_w v _ hu_W, ← waterProfile_def, hW0, map_zero]
  have hu_W_zero : (u_W : W1p volume Ω 2) = (0 : ℝ) • (0 : W1p volume Ω 2) := by
    rw [zero_smul]
    exact W1p.ext_value (hval_zero.trans (by rw [← W1p.valueL_apply, map_zero]))
  let fA := CZeroOmega.toLp Ω 2 hΩ.isBounded (CZeroOmega.constIndicator Ω A)
  have hfA_orth : ∀ k : ℕ, e.repr fA k = 0 := fun k ↦ by
    have htest := (isWeakSolutionDirichlet_iff _ _).1 hu_W (u_eig k)
    rw [hu_W_zero, energyFormH1_smul_left, zero_mul, hu_val k] at htest
    rw [e.repr_apply_apply, real_inner_comm, L2.inner_def]
    refine (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)).trans htest.symm
    dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have hfA_zero : fA = 0 := e.repr.injective (by ext k; simp [hfA_orth k])
  have hfA_ae0 : (fA : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    rw [hfA_zero]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), A = 0 := by
    filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded (CZeroOmega.constIndicator Ω A),
      hfA_ae0, ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hxΩ
    have h := hx1.symm.trans hx2
    rwa [CZeroOmega.constIndicator_apply_mem Ω A hxΩ, Pi.zero_apply] at h
  have hbot : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) univ = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hae.mono fun _ hA0 _ ↦ hA hA0)
  rw [Measure.restrict_apply_univ] at hbot
  exact (Ω.isOpen.measure_pos volume hΩ.nonempty).ne' hbot

private lemma exists_galerkin_waterSubsolution {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (heig : HasUniformDirichletEigenbasis Ω) (d_v d_w : ℝ) (V m : CZeroOmega Ω)
    (W : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (φ₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (u : ℝ → W1p0 volume Ω 2),
      linearizedVegFlow hJ Ω hΩb d_v m φ₀ 0 ≠ 0 ∧
      W1p.value (u 0 : W1p volume Ω 2) ≠ 0 ∧
      IsVariationalWaterPerturbationSubsolution d_w V W (fun _ ↦ V)
        (linearizedVegFlow hJ Ω hΩb d_v m φ₀) u := by
  obtain ⟨_, _, e, _, u_eig, _, _, hu_val, _, _⟩ := (hasUniformDirichletEigenbasis_def Ω).1 heig
  let e₀ := e 0; let u₀ := u_eig 0
  have he₀_norm : ‖e₀‖ = 1 := e.orthonormal.1 0
  have he₀_ne : e₀ ≠ 0 := e.orthonormal.ne_zero 0
  let φ := linearizedVegFlow hJ Ω hΩb d_v m e₀
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_linearizedVegFlow hJ Ω hΩb d_v m e₀ t).continuousAt
  let μ_cpl := mulCZeroOmegaL2 Ω ((dirichletC0ToCZeroOmega Ω W).mul (V + V))
  let q : ℝ → ℝ := fun s ↦ ⟪μ_cpl (φ s), e₀⟫_ℝ
  have hq_cont : Continuous q := (μ_cpl.continuous.comp hφ_cont).inner continuous_const
  let α₀ : ℝ := energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
    (fun x ↦ 1 + V x ^ 2) (u₀ : W1p volume Ω 2) (u₀ : W1p volume Ω 2)
  let F_int : ℝ → ℝ := fun s ↦ Real.exp (α₀ * s) * q s
  have hF_cont : Continuous F_int :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hq_cont
  let g : ℝ → ℝ := fun t ↦ Real.exp (-α₀ * t) * (1 - ∫ s in (0 : ℝ)..t, F_int s)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-α₀ * g t - q t) t := fun t ↦ by
    have h1 := hasDerivAt_exp_real_mul (-α₀) t
    have h2 := (hasDerivAt_const t (1 : ℝ)).sub (hF_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g, F_int]
    have hexp : Real.exp (-α₀ * t) * Real.exp (α₀ * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (-α₀ * t) * -α₀ * (1 - ∫ s in (0 : ℝ)..t, Real.exp (α₀ * s) * q s) +
          Real.exp (-α₀ * t) * (0 - Real.exp (α₀ * t) * q t)
        = -α₀ * (Real.exp (-α₀ * t) * (1 - ∫ s in (0 : ℝ)..t, Real.exp (α₀ * s) * q s)) -
            (Real.exp (-α₀ * t) * Real.exp (α₀ * t)) * q t := by ring
      _ = -α₀ * (Real.exp (-α₀ * t) * (1 - ∫ s in (0 : ℝ)..t, Real.exp (α₀ * s) * q s)) -
            q t := by rw [hexp, one_mul]
  let u : ℝ → W1p0 volume Ω 2 := fun t ↦ g t • u₀
  have hu_val_eq : ∀ t : ℝ, W1p.value (u t : W1p volume Ω 2) = g t • e₀ := fun t ↦ by
    rw [← W1p0.valueL_apply, show u t = g t • u₀ from rfl, map_smul, W1p0.valueL_apply, hu_val 0]
  have hu_norm_sq : (fun t ↦ ‖W1p.value (u t : W1p volume Ω 2)‖ ^ 2) = fun t ↦ g t ^ 2 := by
    ext t; rw [hu_val_eq t, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg_deriv t).continuousAt
  refine ⟨e₀, u, by simpa using he₀_ne, ?_, ⟨?_, fun t _ ↦ ⟨2 * g t * (-α₀ * g t - q t), ?_, ?_⟩⟩⟩
  · rw [hu_val_eq 0, show g 0 = 1 by simp [g], one_smul]; exact he₀_ne
  · rw [hu_norm_sq]; exact (hg_cont.pow 2).continuousOn
  · rw [hu_norm_sq]
    exact (((hg_deriv t).mul (hg_deriv t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ sq (g s))).congr_deriv (by ring) |>.hasDerivWithinAt
  · have hen : energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
        (fun x ↦ 1 + V x ^ 2) (u t : W1p volume Ω 2) (u t : W1p volume Ω 2) = α₀ * g t ^ 2 := by
      change energyFormH1 _ _ _ (g t • (u₀ : W1p volume Ω 2)) (g t • (u₀ : W1p volume Ω 2)) = _
      rw [energyFormH1_smul_left, energyFormH1_smul_right]; dsimp only [α₀]; ring
    have hcpl : ⟪μ_cpl (φ t), W1p.value (u t : W1p volume Ω 2)⟫_ℝ = g t * q t := by
      rw [hu_val_eq t, real_inner_smul_right]
    rw [hen, hcpl]; linarith

/-- Concrete non-degenerate 1D witness on the benchmark habitat $\Omega = (-1, 1)$
(`intervalHalfWidthDomain 1`) with kernel $J_1$ (`kernelJ1`), $A = 3$, $B = 1$, and $d_w = 1$:
there exist $d_v > 0$, a nonzero stationary vegetation profile $V \ne 0$ with nonzero elliptic
water profile $W = W(V) \ne 0$, and nontrivial perturbations $\varphi(0) \ne 0$, $u(0) \ne 0$ in
$L^2((-1, 1)) \times W^{1,2}_0((-1, 1))$ satisfying all hypotheses of
`exists_joint_perturbation_exp_decay` and decaying exponentially in
$L^2((-1, 1)) \times L^2((-1, 1))$. -/
theorem exists_nontrivial_joint_perturbation_decay_1D :
    ∃ d_v > 0, ∃ c > 0, ∃ V : CZeroOmega (intervalHalfWidthDomain 1),
      ∃ φ₀ : Lp ℝ 2
        (volume.restrict (intervalHalfWidthDomain 1 : Set (EuclideanSpace ℝ (Fin 1)))),
      ∃ u : ℝ → W1p0 volume (intervalHalfWidthDomain 1) 2,
      V ≠ 0 ∧
      d_v • dispersalOp isKlausmeierKernel_kernelJ1 (intervalHalfWidthDomain 1)
          (isBounded_intervalHalfWidthDomain 1) V +
        localKineticMap (intervalHalfWidthDomain 1) 3 1 V = 0 ∧
      waterProfile (isC11Domain_intervalHalfWidthDomain one_pos) zero_lt_one 3 V ≠ 0 ∧
      (∀ x ∈ (intervalHalfWidthDomain 1 : Set (EuclideanSpace ℝ (Fin 1))),
        localKineticDerivMultiplier (intervalHalfWidthDomain 1) 3 1 V x ≤ -c) ∧
      0 < d_v * principalEigenvalue isKlausmeierKernel_kernelJ1 (intervalHalfWidthDomain 1)
          (isBounded_intervalHalfWidthDomain 1) (nonempty_intervalHalfWidthDomain one_pos) + c ∧
      linearizedVegFlow isKlausmeierKernel_kernelJ1 (intervalHalfWidthDomain 1)
          (isBounded_intervalHalfWidthDomain 1) d_v
          (localKineticDerivMultiplier (intervalHalfWidthDomain 1) 3 1 V) φ₀ 0 ≠ 0 ∧
      W1p.value (u 0 : W1p volume (intervalHalfWidthDomain 1) 2) ≠ 0 ∧
      IsVariationalWaterPerturbationSubsolution 1 V
        (waterProfile (isC11Domain_intervalHalfWidthDomain one_pos) zero_lt_one 3 V) (fun _ ↦ V)
        (linearizedVegFlow isKlausmeierKernel_kernelJ1 (intervalHalfWidthDomain 1)
          (isBounded_intervalHalfWidthDomain 1) d_v
          (localKineticDerivMultiplier (intervalHalfWidthDomain 1) 3 1 V) φ₀) u ∧
      ∃ K > 0, ∃ η > 0, ∀ t ≥ 0,
        ‖linearizedVegFlow isKlausmeierKernel_kernelJ1 (intervalHalfWidthDomain 1)
            (isBounded_intervalHalfWidthDomain 1) d_v
            (localKineticDerivMultiplier (intervalHalfWidthDomain 1) 3 1 V) φ₀ t‖ ^ 2 +
          ‖W1p.value (u t : W1p volume (intervalHalfWidthDomain 1) 2)‖ ^ 2 ≤
          K * Real.exp (-η * t) := by
  obtain ⟨R_star, _, D_v, hD_pos, c, hc_pos, hball, huniq⟩ :=
    existsUnique_localKinetic_stationary isKlausmeierKernel_kernelJ1
      (isBounded_intervalHalfWidthDomain 1) (nonempty_intervalHalfWidthDomain one_pos)
      zero_lt_one (by norm_num : 2 * (1 : ℝ) < 3)
  let d_v : ℝ := D_v / 2
  have hd_v : 0 < d_v := half_pos hD_pos
  obtain ⟨V, ⟨hV_mem, hV_ne, hV_sol⟩, _⟩ := huniq d_v hd_v (half_lt_self hD_pos)
  have hm_le := (hball V hV_mem).1
  have hγ_pos : 0 < d_v * principalEigenvalue isKlausmeierKernel_kernelJ1
      (intervalHalfWidthDomain 1) (isBounded_intervalHalfWidthDomain 1)
      (nonempty_intervalHalfWidthDomain one_pos) + c := by
    have hβ := principalEigenvalue_pos zero_lt_one isKlausmeierKernel_kernelJ1
      (intervalHalfWidthDomain 1) (isBounded_intervalHalfWidthDomain 1)
      (nonempty_intervalHalfWidthDomain one_pos)
    positivity
  have heig := hasUniformDirichletEigenbasis_intervalHalfWidthDomain (L := 1) one_pos
  have hW_ne := waterProfile_ne_zero_of_eigenbasis (isC11Domain_intervalHalfWidthDomain one_pos)
    heig zero_lt_one (by norm_num : (3 : ℝ) ≠ 0) V
  obtain ⟨φ₀, u, hφ0_ne, hu0_ne, hu_sub⟩ := exists_galerkin_waterSubsolution
    isKlausmeierKernel_kernelJ1 (isBounded_intervalHalfWidthDomain 1) heig d_v 1 V
    (localKineticDerivMultiplier (intervalHalfWidthDomain 1) 3 1 V)
    (waterProfile (isC11Domain_intervalHalfWidthDomain one_pos) zero_lt_one 3 V)
  have hφ_deriv := hasDerivAt_linearizedVegFlow isKlausmeierKernel_kernelJ1
    (intervalHalfWidthDomain 1) (isBounded_intervalHalfWidthDomain 1) d_v
    (localKineticDerivMultiplier (intervalHalfWidthDomain 1) 3 1 V) φ₀
  refine ⟨d_v, hd_v, c, hc_pos, V, φ₀, u, hV_ne, hV_sol, hW_ne, hm_le, hγ_pos, hφ0_ne, hu0_ne,
    hu_sub, exists_joint_perturbation_exp_decay isKlausmeierKernel_kernelJ1
      (intervalHalfWidthDomain 1) (isBounded_intervalHalfWidthDomain 1)
      (nonempty_intervalHalfWidthDomain one_pos) hd_v.le zero_le_one hγ_pos hm_le
      (fun _ _ ↦ le_rfl) (continuous_iff_continuousAt.2 fun t ↦
        (hφ_deriv t).continuousAt).continuousOn (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) hu_sub⟩

end WaterEnergyStability

/-! ### Section 3: Coupled Reaction Jacobian and High-Frequency $(1,1)$-Block Analysis -/

section CoupledLinearizationAnalysis

/-- The $2 \times 2$ reaction Jacobian of the compiled reaction-diffusion system at a uniform
steady state $(v_*, w_*)$ satisfying $v_* w_* = B$:
$\begin{pmatrix} B & v_*^2 \\ -2B & -(v_*^2 + 1) \end{pmatrix}$. -/
@[expose]
def kineticJacobian (v_star B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![B, v_star ^ 2], ![-2 * B, -(v_star ^ 2 + 1)]]

/-- Definitional formula for `kineticJacobian`. -/
theorem kineticJacobian_def (v_star B : ℝ) :
    kineticJacobian v_star B =
      Matrix.of ![![B, v_star ^ 2], ![-2 * B, -(v_star ^ 2 + 1)]] := rfl

/-- At any `(v_star, w_star)` with `v_star * w_star = B`, the exact reaction Jacobian of
`(v, w) ↦ (v^2 w - B v, A - w - v^2 w)` coincides with `kineticJacobian v_star B`. -/
theorem kineticJacobian_eq_at_steadyState {v_star w_star B : ℝ} (h : v_star * w_star = B) :
    Matrix.of ![![2 * v_star * w_star - B, v_star ^ 2],
      ![-2 * v_star * w_star, -(v_star ^ 2 + 1)]] = kineticJacobian v_star B := by
  rw [kineticJacobian_def]; ext i j; fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply]
  · change 2 * v_star * w_star - B = B; linear_combination 2 * h
  · rfl
  · change -2 * v_star * w_star = -2 * B; linear_combination -2 * h
  · rfl

/-- Trace of the reaction Jacobian `kineticJacobian v_star B`: $B - (v_*^2 + 1)$. -/
@[simp]
theorem trace_kineticJacobian (v_star B : ℝ) :
    (kineticJacobian v_star B).trace = B - (v_star ^ 2 + 1) := by
  rw [kineticJacobian_def, Matrix.trace_fin_two_of]; ring

/-- Determinant of the reaction Jacobian `kineticJacobian v_star B`: $B (v_*^2 - 1)$. -/
@[simp]
theorem det_kineticJacobian (v_star B : ℝ) :
    (kineticJacobian v_star B).det = B * (v_star ^ 2 - 1) := by
  rw [kineticJacobian_def, Matrix.det_fin_two_of]; ring

/-- For $B > 0$ and $A > 2 B$, the determinant of `kineticJacobian (vStar3 A B) B` is strictly
positive. -/
theorem det_kineticJacobian_vStar3_pos {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    0 < (kineticJacobian (vStar3 A B) B).det := by
  rw [det_kineticJacobian]; exact mul_pos hB (by nlinarith [one_lt_vStar3 hB hAB])

/-- Characteristic polynomial of `kineticJacobian v_star B` evaluated at `z : ℂ`. -/
theorem eval_charpoly_kineticJacobian_complex (v_star B : ℝ) (z : ℂ) :
    ((kineticJacobian v_star B).map (algebraMap ℝ ℂ)).charpoly.eval z =
      (z - (B : ℂ)) * (z + ((v_star : ℂ) ^ 2 + 1)) + 2 * (B : ℂ) * (v_star : ℂ) ^ 2 := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [kineticJacobian_def, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.coe_algebraMap]
  push_cast; ring

/-- Hurwitz stability characterization for `kineticJacobian v_star B` ($v_*, B > 0$): every complex
root of the characteristic polynomial has strictly negative real part iff $1 < v_*$ and
$B < v_*^2 + 1$. -/
theorem kineticJacobian_hurwitz_iff {v_star B : ℝ} (hv : 0 < v_star) (hB : 0 < B) :
    (∀ z : ℂ, ((kineticJacobian v_star B).map (algebraMap ℝ ℂ)).charpoly.eval z = 0 → z.re < 0) ↔
      1 < v_star ∧ B < v_star ^ 2 + 1 := by
  set tr : ℝ := B - (v_star ^ 2 + 1); set det : ℝ := B * (v_star ^ 2 - 1)
  have hpoly : ∀ z : ℂ, ((kineticJacobian v_star B).map (algebraMap ℝ ℂ)).charpoly.eval z =
      z ^ 2 - (tr : ℂ) * z + (det : ℂ) := fun z ↦ by
    rw [eval_charpoly_kineticJacobian_complex]; dsimp only [tr, det]; push_cast; ring
  constructor
  · intro hhur
    have hreal_root : 0 ≤ tr ^ 2 - 4 * det → (tr + Real.sqrt (tr ^ 2 - 4 * det)) / 2 < 0 := by
      intro hD; let r : ℝ := (tr + Real.sqrt (tr ^ 2 - 4 * det)) / 2
      have hr : ((kineticJacobian v_star B).map (algebraMap ℝ ℂ)).charpoly.eval (r : ℂ) = 0 := by
        rw [hpoly]; norm_cast; dsimp only [r]; linear_combination (1 / 4 : ℝ) * Real.sq_sqrt hD
      simpa using hhur (r : ℂ) hr
    have htr_neg : tr < 0 := by
      rcases le_or_gt 0 (tr ^ 2 - 4 * det) with hD | hD
      · linarith [hreal_root hD, Real.sqrt_nonneg (tr ^ 2 - 4 * det)]
      · let z : ℂ := ⟨tr / 2, Real.sqrt (4 * det - tr ^ 2) / 2⟩
        have hz_root : ((kineticJacobian v_star B).map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
          rw [hpoly, sq]; apply Complex.ext
          · simp only [z, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
            linear_combination -(1 / 4 : ℝ) * Real.sq_sqrt (by linarith : 0 ≤ 4 * det - tr ^ 2)
          · simp only [z, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]; ring
        have : tr / 2 < 0 := hhur z hz_root
        linarith
    have hdet_pos : 0 < det := by
      by_contra hdet_le; push Not at hdet_le
      have hD : 0 ≤ tr ^ 2 - 4 * det := by nlinarith [sq_nonneg tr]
      have hsqrt_ge : -tr ≤ Real.sqrt (tr ^ 2 - 4 * det) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ -tr)]; exact Real.sqrt_le_sqrt (by nlinarith)
      linarith [hreal_root hD]
    have hsq : 1 < v_star ^ 2 := by dsimp only [det] at hdet_pos; nlinarith
    exact ⟨by nlinarith, by dsimp only [tr] at htr_neg; linarith⟩
  · rintro ⟨hv1, hB_lt⟩ z hz
    rw [hpoly] at hz
    have htr_neg : tr < 0 := by dsimp only [tr]; linarith
    have hdet_pos : 0 < det := by dsimp only [det]; exact mul_pos hB (by nlinarith)
    have hre := congrArg Complex.re hz; have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      sq, zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
      add_zero, Complex.zero_im] at hre him
    by_cases hzim : z.im = 0
    · rw [hzim] at hre; by_contra hzre; push Not at hzre; nlinarith
    · have : 2 * z.re - tr = 0 :=
        (mul_eq_zero.1 (show z.im * (2 * z.re - tr) = 0 by linarith)).resolve_left hzim
      linarith

/-- Concrete spatially homogeneous ($d_v, d_w \to 0$) instability counterexample showing that
$A > 2 B > 0$ alone does not ensure stability of the reaction Jacobian at $(v_{*,3}, w_{*,3})$:
for $(A, B) = (21, 10)$, $2 B < A$ yet `(kineticJacobian (vStar3 21 10) 10).trace > 0`. -/
theorem trace_kineticJacobian_counterexample :
    (0 : ℝ) < 10 ∧ 2 * (10 : ℝ) < 21 ∧ 0 < (kineticJacobian (vStar3 21 10) 10).trace := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [trace_kineticJacobian, vStar3_def]
  have hsqrt : Real.sqrt ((21 : ℝ) ^ 2 - 4 * 10 ^ 2) < 7 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hv_lt : (21 + Real.sqrt ((21 : ℝ) ^ 2 - 4 * 10 ^ 2)) / (2 * 10) < 7 / 5 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have hv_nonneg : 0 ≤ (21 + Real.sqrt ((21 : ℝ) ^ 2 - 4 * 10 ^ 2)) / (2 * 10) := by positivity
  nlinarith

/-- Localization of `d_v • ℒ + m` on shrinking balls around any interior point $x_0 \in \Omega$:
for every $\varepsilon > 0$, some unit $\varphi \in L^2(\Omega)$ satisfies
$|\langle (d_v \mathcal{L} + m) \varphi, \varphi \rangle_{L^2(\Omega)} - (m(x_0) - d_v)| <
\varepsilon$. -/
theorem exists_unit_inner_linearizedVegOpL2_near {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (d_v : ℝ) (m : CZeroOmega Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ‖φ‖ = 1 ∧ |⟪linearizedVegOpL2 hJ Ω hΩb d_v m φ, φ⟫_ℝ - (m x₀ - d_v)| < ε := by
  obtain ⟨M_J, hM_J_pos, hM_J⟩ := hJ.exists_bound
  obtain ⟨r₁, hr₁, hballΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  obtain ⟨r₂, hr₂, hm_cont⟩ :=
    Metric.continuousOn_iff.1 m.continuousOn x₀ hx₀ (ε / 2) (half_pos hε)
  have hvol_unit_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne'
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall 0 1).measure_lt_top).ne
  let c_K : ℝ := (|d_v| + 1) * M_J * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hc_K_pos : 0 < c_K := by positivity
  let r : ℝ := min (min r₁ r₂) (min 1 (ε / (4 * c_K)))
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min zero_lt_one (by positivity))
  let B : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ r
  have hB_sub : B ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hballΩ
  have hB_fin : volume B < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall x₀ r).measure_lt_top
  have hB_lt : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) B < ∞ := by
    rwa [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.2 hB_sub]
  have hB_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' hB_fin.ne
  have hvol_small : |d_v| * M_J * (volume B).toReal < ε / 2 := by
    have hB_vol : (volume B).toReal =
        r ^ n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
      have h1 := Measure.addHaar_ball_mul_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n)))
        x₀ hr (1 : ℝ)
      rw [mul_one, finrank_euclideanSpace_fin] at h1
      rw [show B = ball x₀ r from rfl, h1, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    rw [hB_vol]
    have hr_pow : r ^ n ≤ r := by
      simpa using pow_le_pow_of_le_one hr.le ((min_le_right _ _).trans (min_le_left _ _)) hn
    have h0 : 0 ≤ M_J * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by positivity
    calc |d_v| * M_J * (r ^ n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
        ≤ c_K * r ^ n := by dsimp only [c_K]; nlinarith [pow_nonneg hr.le n]
      _ ≤ c_K * r := mul_le_mul_of_nonneg_left hr_pow hc_K_pos.le
      _ ≤ c_K * (ε / (4 * c_K)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hc_K_pos.le
      _ = ε / 4 := by field_simp [hc_K_pos.ne']
      _ < ε / 2 := by linarith
  let c_n : ℝ := (volume B).toReal ^ (-(1 / 2 : ℝ))
  have hc_n_pos : 0 < c_n := Real.rpow_pos_of_pos hB_pos _
  let φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    indicatorConstLp 2 measurableSet_ball hB_lt.ne c_n
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
      Measure.real_def, Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.2 hB_sub,
      Real.norm_of_nonneg hc_n_pos.le, show (1 : ℝ) / ENNReal.toReal 2 = (1 / 2 : ℝ) by norm_num]
    dsimp only [c_n]; rw [← Real.rpow_add hB_pos]; norm_num
  have hφ_ae : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      B.indicator (fun _ ↦ c_n) := indicatorConstLp_coeFn
  have hK_eq : ⟪dispersalKernelOpL2 hJ Ω hΩb φ, φ⟫_ℝ =
      (volume B).toReal⁻¹ * ∫ x in B, ∫ y in B, J (x - y) := by
    rw [L2.inner_def]
    have h1 : ∫ x in (Ω : Set _), ⟪dispersalKernelOpL2 hJ Ω hΩb φ x, φ x⟫_ℝ =
        ∫ x in (Ω : Set _), (∫ y in (Ω : Set _), J (x - y) * φ y) * φ x :=
      integral_congr_ae ((coeFn_dispersalKernelOpL2 hJ Ω hΩb φ).mono fun _ hx ↦ by
        dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm, hx])
    have h2 : ∀ x, ∫ y in (Ω : Set _), J (x - y) * φ y = c_n * ∫ y in B, J (x - y) := fun x ↦ by
      have hy1 : ∫ y in (Ω : Set _), J (x - y) * φ y =
          ∫ y in (Ω : Set _), J (x - y) * B.indicator (fun _ ↦ c_n) y :=
        integral_congr_ae (hφ_ae.mono fun _ hy ↦ by dsimp only; rw [hy])
      rw [hy1, ← integral_indicator Ω.isOpen.measurableSet, ← integral_const_mul,
        ← integral_indicator measurableSet_ball]
      congr 1; ext y; by_cases hyB : y ∈ B
      · simp [B, hyB, hB_sub hyB, mul_comm]
      · simp [B, hyB]
    rw [h1]; simp_rw [h2]
    have hx1 : ∫ x in (Ω : Set _), (c_n * ∫ y in B, J (x - y)) * φ x =
        ∫ x in (Ω : Set _), (c_n * ∫ y in B, J (x - y)) * B.indicator (fun _ ↦ c_n) x :=
      integral_congr_ae (hφ_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
    rw [hx1, ← integral_indicator Ω.isOpen.measurableSet, ← integral_const_mul,
      ← integral_indicator measurableSet_ball]
    have hcn_sq : c_n * c_n = (volume B).toReal⁻¹ := by
      dsimp only [c_n]
      rw [← Real.rpow_add hB_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    congr 1; ext x; by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem (hB_sub hxB), Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
      calc (c_n * ∫ y in B, J (x - y)) * c_n = (c_n * c_n) * ∫ y in B, J (x - y) := by ring
        _ = (volume B).toReal⁻¹ * ∫ y in B, J (x - y) := by rw [hcn_sq]
    · by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;> simp [B, hxB, hxΩ]
  have hK_nonneg : 0 ≤ ⟪dispersalKernelOpL2 hJ Ω hΩb φ, φ⟫_ℝ := by
    rw [hK_eq]; exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦
        setIntegral_nonneg measurableSet_ball fun _ _ ↦ hJ.nonneg _)
  have hK_le : ⟪dispersalKernelOpL2 hJ Ω hΩb φ, φ⟫_ℝ ≤ M_J * (volume B).toReal := by
    rw [hK_eq]
    have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB_fin.ne
    have hsub_int : ∀ x, IntegrableOn (fun y ↦ J (x - y)) B := fun x ↦ by
      rw [show (fun y ↦ J (x - y)) = fun y ↦ J (y - x) from
        funext fun y ↦ by rw [← hJ.symm (y - x), neg_sub]]
      exact (hJ.integrable.comp_sub_right x).integrableOn
    have hinner_le : ∀ x ∈ B, ∫ y in B, J (x - y) ≤ M_J * (volume B).toReal := fun x _ ↦
      (setIntegral_mono_on (hsub_int x) (integrableOn_const (hs := hB_fin.ne))
        measurableSet_ball fun _ _ ↦ hM_J _).trans_eq (by simp [Measure.real_def, mul_comm])
    have houter_int : IntegrableOn (fun x ↦ ∫ y in B, J (x - y)) B :=
      (integrableOn_const (hs := hB_fin.ne) (C := M_J * (volume B).toReal)).mono'
        (continuous_of_dominated (bound := fun _ ↦ M_J)
          (fun x ↦ (hsub_int x).aestronglyMeasurable)
          (fun _ ↦ Eventually.of_forall fun _ ↦ by
            rw [Real.norm_of_nonneg (hJ.nonneg _)]; exact hM_J _)
          (integrable_const _) (Eventually.of_forall fun _ ↦
            hJ.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ ↦ hJ.nonneg _)]
          exact hinner_le x hx)
    have hdbl : ∫ x in B, ∫ y in B, J (x - y) ≤ M_J * (volume B).toReal ^ 2 :=
      (setIntegral_mono_on houter_int (integrableOn_const (hs := hB_fin.ne))
        measurableSet_ball hinner_le).trans_eq (by simp [Measure.real_def, sq]; ring)
    calc (volume B).toReal⁻¹ * ∫ x in B, ∫ y in B, J (x - y)
        ≤ (volume B).toReal⁻¹ * (M_J * (volume B).toReal ^ 2) :=
          mul_le_mul_of_nonneg_left hdbl (inv_nonneg.2 hB_pos.le)
      _ = M_J * (volume B).toReal := by field_simp [hB_pos.ne']
  have hm_close : |⟪mulCZeroOmegaL2 Ω m φ, φ⟫_ℝ - m x₀| ≤ ε / 2 := by
    have hcl : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        φ x ≠ 0 → |m x - m x₀| ≤ ε / 2 := by
      filter_upwards [hφ_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hxφ hxΩ hne
      have hxB : x ∈ B := by
        by_contra hxnot; rw [Set.indicator_of_notMem hxnot] at hxφ; exact hne hxφ
      simpa only [Real.dist_eq] using
        (hm_cont x hxΩ (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hxB)).le
    simpa [mulCZeroOmegaL2, hφ_norm] using abs_inner_toLp_mul_sub_le
      (m.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) (norm_nonneg m)
      (Eventually.of_forall fun x ↦ m.norm_apply_le x) φ hcl
  refine ⟨φ, hφ_norm, ?_⟩
  rw [show ⟪linearizedVegOpL2 hJ Ω hΩb d_v m φ, φ⟫_ℝ - (m x₀ - d_v) =
      d_v * ⟪dispersalKernelOpL2 hJ Ω hΩb φ, φ⟫_ℝ + (⟪mulCZeroOmegaL2 Ω m φ, φ⟫_ℝ - m x₀) by
    rw [linearizedVegOpL2_apply, inner_add_left, real_inner_smul_left, dispersalOpL2_def,
      sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, real_inner_self_eq_norm_sq, hφ_norm]
    ring]
  calc |d_v * ⟪dispersalKernelOpL2 hJ Ω hΩb φ, φ⟫_ℝ + (⟪mulCZeroOmegaL2 Ω m φ, φ⟫_ℝ - m x₀)|
      ≤ |d_v * ⟪dispersalKernelOpL2 hJ Ω hΩb φ, φ⟫_ℝ| + |⟪mulCZeroOmegaL2 Ω m φ, φ⟫_ℝ - m x₀| :=
        abs_add_le _ _
    _ = |d_v| * ⟪dispersalKernelOpL2 hJ Ω hΩb φ, φ⟫_ℝ + |⟪mulCZeroOmegaL2 Ω m φ, φ⟫_ℝ - m x₀| := by
        rw [abs_mul, abs_of_nonneg hK_nonneg]
    _ ≤ |d_v| * (M_J * (volume B).toReal) + ε / 2 := by gcongr
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- At $(v_*, w_*)$ (where $2 v_* w_* - B = B$), the $(1,1)$ vegetation block
$d_v \mathcal{L} + B I$ achieves Rayleigh quotient arbitrarily close to $B - d_v$ on unit
$L^2(\Omega)$ test functions. -/
theorem exists_unit_inner_coupledVegBlock_ge {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (d_v B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ‖φ‖ = 1 ∧ B - d_v - ε ≤ ⟪d_v • dispersalOpL2 hJ Ω hΩb φ + B • φ, φ⟫_ℝ := by
  obtain ⟨x₀, hx₀⟩ := hΩne
  obtain ⟨φ, hφ_norm, hnear⟩ := exists_unit_inner_linearizedVegOpL2_near hn hJ Ω hΩb d_v
    (CZeroOmega.constIndicator Ω B) hx₀ hε
  refine ⟨φ, hφ_norm, ?_⟩
  rw [linearizedVegOpL2_apply, mulCZeroOmegaL2_constIndicator,
    CZeroOmega.constIndicator_apply_mem Ω B hx₀] at hnear
  linarith [(abs_lt.1 hnear).1]

/-- High-frequency non-dissipativity of the coupled $(1,1)$ vegetation block: whenever
$d_v < B$, there exists a unit $\varphi \in L^2(\Omega)$ with
$\langle (d_v \mathcal{L} + B I) \varphi, \varphi \rangle_{L^2(\Omega)} > 0$. -/
theorem exists_unit_inner_coupledVegBlock_pos {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {d_v B : ℝ} (hd_v_lt : d_v < B) :
    ∃ φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ‖φ‖ = 1 ∧ 0 < ⟪d_v • dispersalOpL2 hJ Ω hΩb φ + B • φ, φ⟫_ℝ := by
  obtain ⟨φ, hφ_norm, hge⟩ := exists_unit_inner_coupledVegBlock_ge hn hJ Ω hΩb hΩne d_v B
    (half_pos (sub_pos.2 hd_v_lt))
  exact ⟨φ, hφ_norm, by linarith⟩

end CoupledLinearizationAnalysis

end Papers.arxiv_2601_06681
