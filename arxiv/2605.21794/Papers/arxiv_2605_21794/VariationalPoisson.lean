module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandela B. Quashie, J. W. Burby, Andrew J.
   Christlieb, Qi Tang, "A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson
   System", arXiv:2605.21794, https://arxiv.org/abs/2605.21794v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21794.PhaseSpaceLiePoisson
public import Papers.arxiv_2605_21794.PrescribedDynamics
public import Papers.arxiv_2605_21794.ScovelWeinsteinMap
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Variational Galerkin Poisson Solver and Electrostatic Field-Energy Differentiation

This module formalizes the Hilbert-space Riesz variational Poisson solver, exact Fréchet
differentiation of the self-consistent electrostatic field energy, spatial $H^1$ Galerkin
subspaces, the dipole-corrected Scovel–Weinstein Particle-in-Cell (SWPIC) Galerkin Poisson
equation, equivalence with the mollified continuum Poisson law applied to the multi-particle
monopole–dipole distribution, and reduction to traditional PIC when spatial dipoles vanish, from
Mandela B. Quashie, J. W. Burby, Andrew J. Christlieb, and Qi Tang, *A Structure-Preserving
Decorated Particle Method for the Vlasov-Poisson System* (`arXiv:2605.21794v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21794.rieszVariationalSolverCLM`,
  `Papers.arxiv_2605_21794.rieszVariationalPotential`,
  `Papers.arxiv_2605_21794.rieszVariationalPotential_spec`,
  `Papers.arxiv_2605_21794.existsUnique_rieszVariationalPotential`: continuous linear Riesz
  variational solver and unique solution of $\epsilon_0 \langle \varphi, v \rangle = \ell(v)$.
* `Papers.arxiv_2605_21794.rieszFieldEnergy`,
  `Papers.arxiv_2605_21794.hasFDerivAt_rieszFieldEnergy`,
  `Papers.arxiv_2605_21794.fderiv_rieszFieldEnergy_apply`,
  `Papers.arxiv_2605_21794.hasFDerivAt_rieszFieldEnergy_of_eval`: self-consistent electrostatic
  field energy $E_{\mathrm{field}}(\theta) = \frac{\epsilon_0}{2}\|\varphi(\theta)\|^2$ and its
  exact Fréchet derivative $D E_{\mathrm{field}}(\theta)(\delta\theta) =
  (D\ell(\theta)(\delta\theta))(\varphi(\theta))$.
* `Papers.arxiv_2605_21794.SpatialGalerkinSubspace`,
  `Papers.arxiv_2605_21794.rieszFieldEnergy_eq_dirichlet_integral`,
  `Papers.arxiv_2605_21794.galerkinL2Functional`,
  `Papers.arxiv_2605_21794.galerkinL2Functional_apply`: spatial $C^1$ Galerkin subspace
  $\mathcal{E}$ equipped with the Dirichlet gradient $L^2(\mu)$ inner product and finite-dimensional
  $L^2(\mu)$ pairing functional.
* `Papers.arxiv_2605_21794.multiMonopoleDipolePairing`,
  `Papers.arxiv_2605_21794.swpicChargeDensity`,
  `Papers.arxiv_2605_21794.swpicPotential`,
  `Papers.arxiv_2605_21794.existsUnique_swpic_poisson`,
  `Papers.arxiv_2605_21794.discretePoissonChargeDensity`,
  `Papers.arxiv_2605_21794.discretePoissonChargeDensity_multiMonopoleDipole`,
  `Papers.arxiv_2605_21794.picMollifiedChargeDensity`,
  `Papers.arxiv_2605_21794.swpicPotential_zero_dipoles`: dipole-corrected SWPIC Galerkin Poisson
  solver, existence and uniqueness, identity with the mollified continuum charge density of
  $\bm{\Gamma}_2$, and zero-dipole reduction to traditional PIC.

## Source correspondence

* `main.tex`, lines 167–185: spatial $H^1$ Galerkin subspace $\mathcal{E}$, self-consistent
  PIC Galerkin Poisson equation, and mollified continuum Poisson law.
* `main.tex`, lines 348–359: electrostatic field energy, dipole-corrected SWPIC Galerkin Poisson
  equation, equivalence with `\eqref{eq:discrete_poisson}` evaluated on $\bm{\Gamma}_2$, and
  reduction to traditional PIC when $p^*_a = 0$.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Hilbert-space Riesz variational solver and field-energy differentiation -/

/-- Continuous linear Riesz solver sending $\ell \in E_{\mathrm{pot}}^*$ to the unique solution of
$\epsilon_0 \langle \varphi, v \rangle = \ell(v)$ when $\epsilon_0 > 0$. -/
def rieszVariationalSolverCLM {E_pot : Type*} [NormedAddCommGroup E_pot]
    [InnerProductSpace ℝ E_pot] [CompleteSpace E_pot] (ε₀ : ℝ) :
    StrongDual ℝ E_pot →L[ℝ] E_pot :=
  (1 / ε₀) • (InnerProductSpace.toDual ℝ E_pot).symm.toLinearIsometry.toContinuousLinearMap

lemma rieszVariationalSolverCLM_def {E_pot : Type*} [NormedAddCommGroup E_pot]
    [InnerProductSpace ℝ E_pot] [CompleteSpace E_pot] (ε₀ : ℝ) :
    rieszVariationalSolverCLM (E_pot := E_pot) ε₀ =
      (1 / ε₀) •
        (InnerProductSpace.toDual ℝ E_pot).symm.toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Unique Hilbert-space variational potential solving $\epsilon_0 \langle \varphi, v \rangle =
\ell(v)$ for all $v \in E_{\mathrm{pot}}$. -/
def rieszVariationalPotential {E_pot : Type*} [NormedAddCommGroup E_pot]
    [InnerProductSpace ℝ E_pot] [CompleteSpace E_pot] (ε₀ : ℝ) (ℓ : StrongDual ℝ E_pot) : E_pot :=
  rieszVariationalSolverCLM ε₀ ℓ

lemma rieszVariationalPotential_def {E_pot : Type*} [NormedAddCommGroup E_pot]
    [InnerProductSpace ℝ E_pot] [CompleteSpace E_pot] (ε₀ : ℝ) (ℓ : StrongDual ℝ E_pot) :
    rieszVariationalPotential ε₀ ℓ = rieszVariationalSolverCLM ε₀ ℓ := by rfl

/-- Variational identity $\epsilon_0 \langle \varphi, v \rangle = \ell(v)$ for
`rieszVariationalPotential` when $\epsilon_0 > 0$. -/
theorem rieszVariationalPotential_spec {E_pot : Type*} [NormedAddCommGroup E_pot]
    [InnerProductSpace ℝ E_pot] [CompleteSpace E_pot] {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (ℓ : StrongDual ℝ E_pot) (v : E_pot) :
    ε₀ * inner ℝ (rieszVariationalPotential ε₀ ℓ) v = ℓ v := by
  have hne : ε₀ ≠ 0 := hε₀.ne'
  dsimp [rieszVariationalPotential, rieszVariationalSolverCLM]
  rw [smul_apply, real_inner_smul_left, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, InnerProductSpace.toDual_symm_apply]
  field_simp [hne]

/-- Existence and uniqueness of $\varphi \in E_{\mathrm{pot}}$ solving
$\forall v,\; \epsilon_0 \langle \varphi, v \rangle = \ell(v)$ for $\epsilon_0 > 0$. -/
theorem existsUnique_rieszVariationalPotential {E_pot : Type*} [NormedAddCommGroup E_pot]
    [InnerProductSpace ℝ E_pot] [CompleteSpace E_pot] {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (ℓ : StrongDual ℝ E_pot) :
    ∃! φ : E_pot, ∀ v : E_pot, ε₀ * inner ℝ φ v = ℓ v := by
  refine ⟨rieszVariationalPotential ε₀ ℓ, rieszVariationalPotential_spec hε₀ ℓ, fun φ hφ ↦ ?_⟩
  have hdiff : ∀ v : E_pot, inner ℝ (φ - rieszVariationalPotential ε₀ ℓ) v = 0 := fun v ↦ by
    have hsub : ε₀ * inner ℝ (φ - rieszVariationalPotential ε₀ ℓ) v = 0 := by
      rw [inner_sub_left, mul_sub, hφ v, rieszVariationalPotential_spec hε₀ ℓ v, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left hε₀.ne'
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff _))

/-- Electrostatic field energy
$E_{\mathrm{field}}(\theta) = \frac{\epsilon_0}{2} \|\varphi(\theta)\|^2$ associated with a
parameterized family of potentials $\varphi : \Theta \to E_{\mathrm{pot}}$. -/
def rieszFieldEnergy {Θ E_pot : Type*} [SeminormedAddCommGroup E_pot]
    (ε₀ : ℝ) (φ : Θ → E_pot) (θ : Θ) : ℝ :=
  (ε₀ / 2) * ‖φ θ‖ ^ 2

lemma rieszFieldEnergy_def {Θ E_pot : Type*} [SeminormedAddCommGroup E_pot]
    (ε₀ : ℝ) (φ : Θ → E_pot) (θ : Θ) :
    rieszFieldEnergy ε₀ φ θ = (ε₀ / 2) * ‖φ θ‖ ^ 2 := by rfl

/-- **Riesz field-energy differentiation theorem**: if $\epsilon_0 > 0$, $\varphi(\theta')$ solves
$\forall v,\; \epsilon_0 \langle \varphi(\theta'), v \rangle = \ell(\theta')(v)$ for a family
$\ell : \Theta \to E_{\mathrm{pot}}^*$ differentiable at $\theta$ with derivative $D\ell$, then
$E_{\mathrm{field}}(\theta') = \frac{\epsilon_0}{2}\|\varphi(\theta')\|^2$ has Fréchet derivative
$\delta\theta \mapsto (D\ell(\delta\theta))(\varphi(\theta))$ at $\theta$. -/
theorem hasFDerivAt_rieszFieldEnergy {Θ E_pot : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot] [CompleteSpace E_pot]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {φ : Θ → E_pot} {ℓ : Θ → StrongDual ℝ E_pot}
    {Dℓ : Θ →L[ℝ] StrongDual ℝ E_pot} {θ : Θ}
    (hvar : ∀ θ' v, ε₀ * inner ℝ (φ θ') v = ℓ θ' v) (hℓ : HasFDerivAt ℓ Dℓ θ) :
    HasFDerivAt (rieszFieldEnergy ε₀ φ) ((ContinuousLinearMap.apply ℝ ℝ (φ θ)).comp Dℓ) θ := by
  have hφ_eq : φ = fun θ' ↦ rieszVariationalSolverCLM ε₀ (ℓ θ') := funext fun θ' ↦
    (existsUnique_rieszVariationalPotential hε₀ (ℓ θ')).unique
      (hvar θ') (rieszVariationalPotential_spec hε₀ (ℓ θ'))
  have hφ_deriv : HasFDerivAt φ ((rieszVariationalSolverCLM ε₀).comp Dℓ) θ := by
    rw [hφ_eq]; exact (rieszVariationalSolverCLM ε₀).hasFDerivAt.comp θ hℓ
  have hE_eq : rieszFieldEnergy ε₀ φ = fun θ' ↦ (ε₀ / 2) * inner ℝ (φ θ') (φ θ') :=
    funext fun θ' ↦ by rw [rieszFieldEnergy_def, real_inner_self_eq_norm_sq]
  rw [hE_eq]
  refine ((hφ_deriv.inner ℝ hφ_deriv).const_mul (ε₀ / 2)).congr_fderiv
    (ContinuousLinearMap.ext fun δθ ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, smul_eq_mul, ContinuousLinearMap.apply_apply]
  have hspec := rieszVariationalPotential_spec hε₀ (Dℓ δθ) (φ θ)
  rw [rieszVariationalPotential_def] at hspec
  calc (ε₀ / 2) * (inner ℝ (φ θ) (rieszVariationalSolverCLM ε₀ (Dℓ δθ)) +
        inner ℝ (rieszVariationalSolverCLM ε₀ (Dℓ δθ)) (φ θ))
      = ε₀ * inner ℝ (rieszVariationalSolverCLM ε₀ (Dℓ δθ)) (φ θ) := by
          rw [real_inner_comm (φ θ)]; ring
    _ = (Dℓ δθ) (φ θ) := hspec

/-- Directional form of `hasFDerivAt_rieszFieldEnergy`:
$D E_{\mathrm{field}}(\theta)(\delta\theta) = (D\ell(\delta\theta))(\varphi(\theta))$. -/
theorem fderiv_rieszFieldEnergy_apply {Θ E_pot : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot] [CompleteSpace E_pot]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {φ : Θ → E_pot} {ℓ : Θ → StrongDual ℝ E_pot}
    {Dℓ : Θ →L[ℝ] StrongDual ℝ E_pot} {θ : Θ}
    (hvar : ∀ θ' v, ε₀ * inner ℝ (φ θ') v = ℓ θ' v) (hℓ : HasFDerivAt ℓ Dℓ θ) (δθ : Θ) :
    fderiv ℝ (rieszFieldEnergy ε₀ φ) θ δθ = (Dℓ δθ) (φ θ) := by
  rw [(hasFDerivAt_rieszFieldEnergy hε₀ hvar hℓ).fderiv]; rfl

/-- Finite-dimensional evaluation form of `hasFDerivAt_rieszFieldEnergy`: on a finite-dimensional
Galerkin space `E_pot`, if $\theta' \mapsto \ell(\theta')(v)$ has scalar Fréchet derivative
`dℓ v` at $\theta$ for every fixed test function $v \in E_{\mathrm{pot}}$, then
`rieszFieldEnergy ε₀ φ` has Fréchet derivative `dℓ (φ θ)` at $\theta$. -/
theorem hasFDerivAt_rieszFieldEnergy_of_eval {Θ E_pot : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot] [FiniteDimensional ℝ E_pot]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {φ : Θ → E_pot} {ℓ : Θ → StrongDual ℝ E_pot}
    {dℓ : E_pot → (Θ →L[ℝ] ℝ)} {θ : Θ}
    (hvar : ∀ θ' v, ε₀ * inner ℝ (φ θ') v = ℓ θ' v)
    (hdℓ : ∀ v : E_pot, HasFDerivAt (fun θ' ↦ ℓ θ' v) (dℓ v) θ) :
    HasFDerivAt (rieszFieldEnergy ε₀ φ) (dℓ (φ θ)) θ := by
  let b := stdOrthonormalBasis ℝ E_pot
  have hℓ_sum : ℓ = fun θ' ↦ ∑ i : Fin (Module.finrank ℝ E_pot),
      (ℓ θ' (b i)) • InnerProductSpace.toDual ℝ E_pot (b i) := by
    funext θ'; refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [sum_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hd_sum : HasFDerivAt ℓ (∑ i : Fin (Module.finrank ℝ E_pot),
      (dℓ (b i)).smulRight (InnerProductSpace.toDual ℝ E_pot (b i))) θ := by
    rw [hℓ_sum]
    convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hdℓ (b i)).smul_const (InnerProductSpace.toDual ℝ E_pot (b i)) using 1
    funext θ'; simp
  refine (hasFDerivAt_rieszFieldEnergy hε₀ hvar hd_sum).congr_fderiv ?_
  have hv_eq : (fun θ' ↦ ℓ θ' (φ θ)) =
      fun θ' ↦ ∑ i : Fin (Module.finrank ℝ E_pot), inner ℝ (b i) (φ θ) * ℓ θ' (b i) := by
    funext θ'; conv_lhs => rw [hℓ_sum]
    simp only [sum_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hv_sum : HasFDerivAt (fun θ' ↦ ℓ θ' (φ θ))
      (∑ i : Fin (Module.finrank ℝ E_pot), inner ℝ (b i) (φ θ) • dℓ (b i)) θ := by
    rw [hv_eq]
    convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hdℓ (b i)).const_mul (inner ℝ (b i) (φ θ)) using 1
    funext θ'; simp
  have hunique := (hdℓ (φ θ)).unique hv_sum
  refine ContinuousLinearMap.ext fun δθ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, hunique]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-! ### Section 2: Spatial $H^1$ Galerkin subspace and Poisson equations -/

/-- Spatial $C^1$ Galerkin subspace $\mathcal{E}$ over $(\mathbb{R}^d, \mu)$ whose Hilbert inner
product equals the Dirichlet integral
$\int \langle \nabla\varphi(q), \nabla v(q)\rangle\,d\mu(q)$. -/
structure SpatialGalerkinSubspace (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E_pot : Type*) [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot] where
  /-- Linear realization of each element of $E_{\mathrm{pot}}$ as a spatial function on
  $\mathbb{R}^d$. -/
  eval : E_pot →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)
  /-- Every realized Galerkin function is continuously differentiable on $\mathbb{R}^d$. -/
  eval_contDiff : ∀ v : E_pot, ContDiff ℝ 1 (eval v)
  /-- The inner product on $E_{\mathrm{pot}}$ equals the Dirichlet gradient $L^2(\mu)$ pairing. -/
  inner_eq_dirichlet : ∀ φ v : E_pot,
    inner ℝ φ v = ∫ q, inner ℝ (potentialGrad (eval φ) q) (potentialGrad (eval v) q) ∂μ

/-- In any `SpatialGalerkinSubspace`, `rieszFieldEnergy` equals the physical electrostatic field
energy $\frac{\epsilon_0}{2} \int \|\nabla \varphi(q)\|^2\,d\mu(q)$. -/
theorem rieszFieldEnergy_eq_dirichlet_integral {Θ E_pot : Type*} {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ε₀ : ℝ) (φ : Θ → E_pot) (θ : Θ) :
    rieszFieldEnergy ε₀ φ θ =
      (ε₀ / 2) * ∫ q, ‖potentialGrad (G.eval (φ θ)) q‖ ^ 2 ∂μ := by
  rw [rieszFieldEnergy_def, ← real_inner_self_eq_norm_sq, G.inner_eq_dirichlet]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ real_inner_self_eq_norm_sq _)

/-- Multi-particle monopole–dipole distributional pairing
$\langle \bm{\Gamma}_2(\widetilde{\bm{\zeta}}), g \rangle =
\sum_{a=1}^{N_p} \langle \Gamma_2(\widetilde{\zeta}_a), g \rangle$. -/
def multiMonopoleDipolePairing {N_p d : ℕ} (ζ : MultiParticleSWPhaseSpace N_p d)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ a : Fin N_p, monopoleDipolePairing (ζ a) g

lemma multiMonopoleDipolePairing_def {N_p d : ℕ} (ζ : MultiParticleSWPhaseSpace N_p d)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    multiMonopoleDipolePairing ζ g = ∑ a : Fin N_p, monopoleDipolePairing (ζ a) g := by rfl

/-- Exact agreement between `multiMonopoleDipolePairing` and the multi-particle reduced
Scovel–Weinstein map `multiParticleSWGamma2` ($\bm{\Gamma}_2 : \mathcal{P}_2^{N_p} \to
\mathfrak{g}^*$) on smooth observables $h \in \mathfrak{g}$. -/
@[simp]
theorem multiMonopoleDipolePairing_eq_multiParticleSWGamma2 {N_p d : ℕ}
    (ζ : MultiParticleSWPhaseSpace N_p d) (h : PhaseSpaceObservable d) :
    multiMonopoleDipolePairing ζ h.val = multiParticleSWGamma2 ζ h := by
  rw [multiMonopoleDipolePairing_def, multiParticleSWGamma2_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact monopoleDipolePairing_eq_reducedSWGamma2 (ζ a) h

/-- Pointwise dipole-corrected mollified charge density of an $N_p$-decorated-particle state
$\widetilde{\bm{\zeta}}$ at $q \in \mathbb{R}^d$. -/
def swpicChargeDensity {N_p d : ℕ} (e : ℝ) (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  e * ((∑ a : Fin N_p, (ζ a).ψStar * S_h (q - (ζ a).Q)) - n₀ q) +
    e * ∑ a : Fin N_p, inner ℝ (ζ a).pStar (potentialGrad S_h (q - (ζ a).Q))

lemma swpicChargeDensity_def {N_p d : ℕ} (e : ℝ) (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p d) (q : EuclideanSpace ℝ (Fin d)) :
    swpicChargeDensity e S_h n₀ ζ q =
      e * ((∑ a : Fin N_p, (ζ a).ψStar * S_h (q - (ζ a).Q)) - n₀ q) +
        e * ∑ a : Fin N_p, inner ℝ (ζ a).pStar (potentialGrad S_h (q - (ζ a).Q)) := by rfl

private lemma integrable_sum_fin {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ {n : ℕ} {f : Fin n → α → ℝ}, (∀ i : Fin n, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i : Fin n, f i x) μ
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
      simp_rw [Fin.sum_univ_succ]
      exact (hf 0).add (integrable_sum_fin fun i ↦ hf i.succ)

private lemma integral_sum_fin {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ {n : ℕ} {f : Fin n → α → ℝ}, (∀ i : Fin n, Integrable (f i) μ) →
      (∫ x, ∑ i : Fin n, f i x ∂μ) = ∑ i : Fin n, ∫ x, f i x ∂μ
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
      simp_rw [Fin.sum_univ_succ]
      rw [MeasureTheory.integral_add (hf 0) (integrable_sum_fin fun i ↦ hf i.succ),
        integral_sum_fin fun i ↦ hf i.succ]

/-- Finite-dimensional Galerkin $L^2(\mu)$ pairing functional mapping $v \in \mathcal{E}$ to
$\int \rho(q)\,G.\mathrm{eval}(v)(q)\,d\mu(q)$ via an orthonormal basis of $\mathcal{E}$. -/
def galerkinL2Functional {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    StrongDual ℝ E_pot :=
  let b := stdOrthonormalBasis ℝ E_pot
  ∑ i : Fin (Module.finrank ℝ E_pot),
    (∫ q, ρ q * G.eval (b i) q ∂μ) • InnerProductSpace.toDual ℝ E_pot (b i)

lemma galerkinL2Functional_def {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    galerkinL2Functional G ρ =
      let b := stdOrthonormalBasis ℝ E_pot
      ∑ i : Fin (Module.finrank ℝ E_pot),
        (∫ q, ρ q * G.eval (b i) q ∂μ) • InnerProductSpace.toDual ℝ E_pot (b i) := by rfl

/-- Whenever $\rho \cdot G.\mathrm{eval}(v)$ is $\mu$-integrable for all $v \in E_{\mathrm{pot}}$,
`galerkinL2Functional G ρ v` equals the exact Bochner $L^2(\mu)$ pairing
$\int \rho(q) \, G.\mathrm{eval}(v)(q)\,d\mu(q)$. -/
theorem galerkinL2Functional_apply {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_int : ∀ u : E_pot, Integrable (fun q ↦ ρ q * G.eval u q) μ) (v : E_pot) :
    galerkinL2Functional G ρ v = ∫ q, ρ q * G.eval v q ∂μ := by
  let b := stdOrthonormalBasis ℝ E_pot
  dsimp [galerkinL2Functional]
  simp only [sum_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  conv_rhs => rw [← b.sum_repr' v]
  have hfun : (fun q ↦ ρ q * G.eval (∑ i, inner ℝ (b i) v • b i) q) =
      fun q ↦ ∑ i : Fin (Module.finrank ℝ E_pot),
        inner ℝ (b i) v * (ρ q * G.eval (b i) q) := by
    funext q; rw [map_sum, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun, integral_sum_fin fun i ↦ (h_int (b i)).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, mul_comm]

/-- Self-consistent SWPIC Galerkin electrostatic potential
$\varphi_{\mathrm{SW}}(\widetilde{\bm{\zeta}}) \in \mathcal{E}$ solving the dipole-corrected
variational Poisson equation. -/
def swpicPotential {N_p d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) : E_pot :=
  rieszVariationalPotential ε₀ (galerkinL2Functional G (swpicChargeDensity e S_h n₀ ζ))

lemma swpicPotential_def {N_p d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) :
    swpicPotential G ε₀ e S_h n₀ ζ =
      rieszVariationalPotential ε₀ (galerkinL2Functional G (swpicChargeDensity e S_h n₀ ζ)) := by
  rfl

/-- Hilbert-space variational identity for `swpicPotential` against `galerkinL2Functional` when
$\epsilon_0 > 0$. -/
theorem swpicPotential_spec {N_p d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d) (v : E_pot) :
    ε₀ * inner ℝ (swpicPotential G ε₀ e S_h n₀ ζ) v =
      galerkinL2Functional G (swpicChargeDensity e S_h n₀ ζ) v :=
  rieszVariationalPotential_spec hε₀ _ v

/-- Existence and uniqueness of the Galerkin potential $\varphi \in \mathcal{E}$ solving the
self-consistent SWPIC Poisson equation when $\epsilon_0 > 0$. -/
theorem existsUnique_swpic_poisson {N_p d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ} {ζ : MultiParticleSWPhaseSpace N_p d}
    (h_int : ∀ v : E_pot, Integrable (fun q ↦ swpicChargeDensity e S_h n₀ ζ q * G.eval v q) μ) :
    (∀ v : E_pot,
      ε₀ * ∫ q, inner ℝ (potentialGrad (G.eval (swpicPotential G ε₀ e S_h n₀ ζ)) q)
          (potentialGrad (G.eval v) q) ∂μ =
        ∫ q, swpicChargeDensity e S_h n₀ ζ q * G.eval v q ∂μ) ∧
    ∀ φ : E_pot,
      (∀ v : E_pot,
        ε₀ * ∫ q, inner ℝ (potentialGrad (G.eval φ) q) (potentialGrad (G.eval v) q) ∂μ =
          ∫ q, swpicChargeDensity e S_h n₀ ζ q * G.eval v q ∂μ) →
      φ = swpicPotential G ε₀ e S_h n₀ ζ := by
  refine ⟨fun v ↦ ?_, fun φ hφ ↦ ?_⟩
  · rw [← G.inner_eq_dirichlet, ← galerkinL2Functional_apply G h_int v]
    exact rieszVariationalPotential_spec hε₀ _ v
  · refine (existsUnique_rieszVariationalPotential hε₀
      (galerkinL2Functional G (swpicChargeDensity e S_h n₀ ζ))).unique (fun v ↦ ?_)
      (rieszVariationalPotential_spec hε₀ _)
    rw [G.inner_eq_dirichlet, galerkinL2Functional_apply G h_int v]
    exact hφ v

/-- Mollified continuum charge density associated with a phase-space distribution functional
$\mathcal{D}$:
$\rho_{\mathcal{D}}(q) = e\,\mathcal{D}((\bar{q}, \bar{p}) \mapsto S_h(q - \bar{q})) -
e\,n_0(q)$. -/
def discretePoissonChargeDensity {d : ℕ} (e : ℝ) (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  e * D (fun z ↦ S_h (q - z.1)) - e * n₀ q

lemma discretePoissonChargeDensity_def {d : ℕ} (e : ℝ) (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    discretePoissonChargeDensity e S_h n₀ D q =
      e * D (fun z ↦ S_h (q - z.1)) - e * n₀ q := by rfl

/-- **Equivalence of the SWPIC and mollified continuum charge densities on $\bm{\Gamma}_2$**: for
any differentiable shape function $S_h$, evaluating `discretePoissonChargeDensity` on
`multiMonopoleDipolePairing ζ` yields `swpicChargeDensity` identically via
$\nabla_{\bar{q}}[S_h(q - \bar{q})] = -\nabla S_h(q - \bar{q})$. -/
theorem discretePoissonChargeDensity_multiMonopoleDipole {N_p d : ℕ} (e : ℝ)
    {S_h : EuclideanSpace ℝ (Fin d) → ℝ} (hSh : Differentiable ℝ S_h)
    (n₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d)
    (q : EuclideanSpace ℝ (Fin d)) :
    discretePoissonChargeDensity e S_h n₀ (multiMonopoleDipolePairing ζ) q =
      swpicChargeDensity e S_h n₀ ζ q := by
  dsimp [discretePoissonChargeDensity, swpicChargeDensity]
  rw [multiMonopoleDipolePairing_def]
  have hterm : ∀ a : Fin N_p,
      monopoleDipolePairing (ζ a) (fun z ↦ S_h (q - z.1)) =
        (ζ a).ψStar * S_h (q - (ζ a).Q) +
          inner ℝ (ζ a).pStar (potentialGrad S_h (q - (ζ a).Q)) := fun a ↦ by
    let fstCLM :=
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    have hsub : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q - z.1)
        (-fstCLM) ((ζ a).Q, (ζ a).P) :=
      ((hasFDerivAt_const q _).sub
        (fstCLM.hasFDerivAt (x := ((ζ a).Q, (ζ a).P)))).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [fstCLM])
    have hd : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ S_h (q - z.1))
        ((InnerProductSpace.toDual ℝ _ (potentialGrad S_h (q - (ζ a).Q))).comp (-fstCLM))
        ((ζ a).Q, (ζ a).P) :=
      (hasFDerivAt_potential (hSh (q - (ζ a).Q))).comp ((ζ a).Q, (ζ a).P) hsub
    rw [monopoleDipolePairing_def, inner_phaseObsGradQ_right, inner_phaseObsGradP_right,
      hd.fderiv]
    simp [fstCLM, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-- Traditional mollified PIC charge density for marker positions and weights $(Q_a, \psi^*_a)$. -/
def picMollifiedChargeDensity {N_p d : ℕ} (e : ℝ) (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Fin N_p → EuclideanSpace ℝ (Fin d)) (ψStar : Fin N_p → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  e * ((∑ a : Fin N_p, ψStar a * S_h (q - Q a)) - n₀ q)

lemma picMollifiedChargeDensity_def {N_p d : ℕ} (e : ℝ) (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Fin N_p → EuclideanSpace ℝ (Fin d)) (ψStar : Fin N_p → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    picMollifiedChargeDensity e S_h n₀ Q ψStar q =
      e * ((∑ a : Fin N_p, ψStar a * S_h (q - Q a)) - n₀ q) := by rfl

/-- Exact agreement between `discretePoissonChargeDensity` evaluated on the Klimontovich
distribution `klimontovichMap ζ` ($\Gamma_0(\bm{\zeta})$) against the shifted shape observable
$z \mapsto S_h(q - z.1)$ and `picMollifiedChargeDensity`. -/
theorem discretePoissonChargeDensity_klimontovichMap {N_PIC d : ℕ} (e : ℝ)
    {S_h : EuclideanSpace ℝ (Fin d) → ℝ} (hSh : ContDiff ℝ ∞ S_h)
    (n₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiPICPhaseSpace N_PIC d)
    (q : EuclideanSpace ℝ (Fin d)) :
    let hShape : PhaseSpaceObservable d :=
      ⟨fun z ↦ S_h (q - z.1), hSh.comp (contDiff_const.sub contDiff_fst)⟩
    e * klimontovichMap ζ hShape - e * n₀ q =
      picMollifiedChargeDensity e S_h n₀ (fun A ↦ (ζ A).Q) (fun A ↦ (ζ A).ψStar) q := by
  intro hShape
  rw [klimontovichMap_apply, picMollifiedChargeDensity_def]
  simp only [hShape]
  ring

/-- Exact agreement between `discretePoissonChargeDensity` evaluated on `multiParticleSWGamma2`
($\bm{\Gamma}_2(\widetilde{\bm{\zeta}})$) against smooth $S_h$ and `swpicChargeDensity`. -/
theorem discretePoissonChargeDensity_multiParticleSWGamma2 {N_p d : ℕ} (e : ℝ)
    {S_h : EuclideanSpace ℝ (Fin d) → ℝ} (hSh : ContDiff ℝ ∞ S_h)
    (n₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiParticleSWPhaseSpace N_p d)
    (q : EuclideanSpace ℝ (Fin d)) :
    let hShape : PhaseSpaceObservable d :=
      ⟨fun z ↦ S_h (q - z.1), hSh.comp (contDiff_const.sub contDiff_fst)⟩
    e * multiParticleSWGamma2 ζ hShape - e * n₀ q = swpicChargeDensity e S_h n₀ ζ q := by
  intro hShape
  rw [← multiMonopoleDipolePairing_eq_multiParticleSWGamma2,
    ← discretePoissonChargeDensity_def,
    discretePoissonChargeDensity_multiMonopoleDipole e
      ((hSh.of_le (by simp)).differentiable one_ne_zero) n₀ ζ q]

/-- When $p^*_a = 0$ for all $a$, `swpicChargeDensity` reduces identically to
`picMollifiedChargeDensity`. -/
theorem swpicChargeDensity_zero_dipoles {N_p d : ℕ} (e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ) {ζ : MultiParticleSWPhaseSpace N_p d}
    (hp : ∀ a : Fin N_p, (ζ a).pStar = 0) :
    swpicChargeDensity e S_h n₀ ζ =
      picMollifiedChargeDensity e S_h n₀ (fun a ↦ (ζ a).Q) (fun a ↦ (ζ a).ψStar) := by
  funext q; simp [swpicChargeDensity, picMollifiedChargeDensity, hp]

/-- When $p^*_a = 0$ for all $a$, `swpicChargeDensity` reduces identically to
`picMollifiedChargeDensity`, so `swpicPotential` recovers the traditional mollified PIC
potential. -/
theorem swpicPotential_zero_dipoles {N_p d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ) {ζ : MultiParticleSWPhaseSpace N_p d}
    (hp : ∀ a : Fin N_p, (ζ a).pStar = 0) :
    swpicPotential G ε₀ e S_h n₀ ζ =
      rieszVariationalPotential ε₀
        (galerkinL2Functional G
          (picMollifiedChargeDensity e S_h n₀ (fun a ↦ (ζ a).Q) (fun a ↦ (ζ a).ψStar))) := by
  rw [swpicPotential, swpicChargeDensity_zero_dipoles e S_h n₀ hp]

end Papers.arxiv_2605_21794

end
