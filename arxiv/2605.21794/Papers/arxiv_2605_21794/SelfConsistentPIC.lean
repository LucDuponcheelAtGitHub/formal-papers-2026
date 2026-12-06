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
public import Papers.arxiv_2605_21794.ScovelWeinsteinMap
public import Papers.arxiv_2605_21794.SelfConsistentDynamics

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Self-Consistent Klimontovich Particle-in-Cell Dynamics and Periodic Fourier Benchmark

This module formalizes self-consistent Galerkin Particle-in-Cell (PIC) Hamiltonian dynamics on
the canonical weighted multi-particle PIC phase space (`MultiPICPhaseSpace`, `picBracket`,
`picHamVecField`, and `klimontovichMap` from `PhaseSpaceLiePoisson.lean`) for both Dirac-delta
point evaluation ($S_h = \delta$) and smooth shape functions $S_h$ (on $\mathbb{R}^d$ and 1D
periodic domains), proves weak modified Vlasov–Poisson collectivization along `klimontovichMap`,
constructs a concrete periodic Fourier
Galerkin subspace, provides a positive-weight charge-neutral counterexample distinguishing the
shape-mollified Hamiltonian force from pointwise field evaluation for smooth $S_h$, and gives a
joint non-vacuity benchmark for self-consistent monopole–dipole SWPIC dynamics, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_21794.picPointwiseChargeFunctional`,
  `Papers.arxiv_2605_21794.picPointwisePotential`,
  `Papers.arxiv_2605_21794.picPointwiseHamiltonian`,
  `Papers.arxiv_2605_21794.selfConsistentPICHamVecField_pointwise`: self-consistent PIC Galerkin
  potential, Hamiltonian, and exact pointwise equations of motion $\dot{Q}_A = \frac{1}{m} P_A$,
  $\dot{P}_A = -e \nabla\varphi(Q_A)$ when $S_h = \delta$.
* `Papers.arxiv_2605_21794.picMollifiedPotential`,
  `Papers.arxiv_2605_21794.picMollifiedHamiltonian`,
  `Papers.arxiv_2605_21794.picToZeroDipoleSW`,
  `Papers.arxiv_2605_21794.selfConsistentPICHamVecField_mollified_volume`,
  `Papers.arxiv_2605_21794.selfConsistentPICHamVecField_mollified_periodic1D`: zero-dipole
  embedding into Scovel–Weinstein phase space and exact shape-mollified Hamiltonian equations of
  motion $\dot{P}_A = -e \int S_h(q - Q_A)\nabla\varphi(q)\,d\mu(q)$ for smooth $S_h$.
* `Papers.arxiv_2605_21794.hasDerivAt_klimontovichMap_pic_selfConsistent_volume`,
  `Papers.arxiv_2605_21794.hasDerivAt_klimontovichMap_pic_selfConsistent_periodic1D`:
  concrete `\label{eq:discrete_poisson}` weak modified Vlasov–Poisson collectivization along
  `klimontovichMap` ($\Gamma_0$) for trajectories of `picHamVecField (picMollifiedHamiltonian ...)`.
* `Papers.arxiv_2605_21794.fourierGalerkinEval1D`,
  `Papers.arxiv_2605_21794.fourierGalerkinSubspace1D`,
  `Papers.arxiv_2605_21794.fourierMollifier1D`,
  `Papers.arxiv_2605_21794.pic_dynamics_mollified_force_ne_pointwise_counterexample`,
  `Papers.arxiv_2605_21794.exists_nontrivial_selfConsistent_swpic_periodic1D`: concrete periodic
  Fourier Galerkin subspace, charge-neutral smooth-$S_h$ vs pointwise force counterexample, and
  non-vacuity benchmark for self-consistent SWPIC.

## Source correspondence

* `main.tex`, lines 151–185: weighted PIC Poisson bracket, self-consistent PIC Hamiltonian,
  Galerkin Poisson equation, equations of motion, and weak modified-VP collectivization.
* `main.tex`, lines 354–376: zero-dipole reduction ($p^*_a = 0$) of SWPIC to mollified PIC and
  periodic domain formulation.

## Formalization notes

* In `arXiv:2605.21794v1` (`main.tex`, lines 169–179, `\label{eq:pic_poisson}` and
  `\label{eq:pic_dynamics}`), the momentum equation $\dot{P}_A = -e \nabla\varphi(Q_A)$ holds
  verbatim when the shape function is a point-evaluation Dirac delta $S_h = \delta$ (`main.tex`,
  line 172), formalized in `selfConsistentPICHamVecField_pointwise`. When $\varphi \in \mathcal{E}$
  is instead defined using a smooth shape function $S_h$ in `\eqref{eq:pic_poisson}`,
  differentiating the self-consistent field energy yields the shape-mollified force
  $\dot{P}_A = -e \int S_h(q - Q_A) \nabla\varphi(q)\,dq$ (matching the paper's formula
  `\eqref{eq:swpic_dynamics}` at $p^*_a = 0$), formalized in
  `selfConsistentPICHamVecField_mollified_volume` and
  `selfConsistentPICHamVecField_mollified_periodic1D`. A charge-neutral counterexample on the
  periodic Fourier Galerkin subspace (`fourierGalerkinSubspace1D` with $\psi^*_0 = 1$,
  $\psi^*_1 = -1$, and $n_0 = 0$) is proved in
  `pic_dynamics_mollified_force_ne_pointwise_counterexample`. -/

public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Self-consistent PIC Hamiltonians and Poisson potentials -/

/-- Galerkin charge functional for Dirac-delta point-evaluation PIC ($S_h = \delta$):
$\ell_{\mathrm{pt}}(\bm{\zeta})(v) =
e \left(\sum_A \psi^*_A v(Q_A) - \int n_0(q) v(q)\,d\mu(q)\right)$. -/
def picPointwiseChargeFunctional {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : StrongDual ℝ E_pot :=
  let b := stdOrthonormalBasis ℝ E_pot
  ∑ i : Fin (Module.finrank ℝ E_pot),
    (e * ((∑ A : Fin N_PIC, (ζ A).ψStar * G.eval (b i) (ζ A).Q) -
      ∫ q, n₀ q * G.eval (b i) q ∂μ)) • InnerProductSpace.toDual ℝ E_pot (b i)

lemma picPointwiseChargeFunctional_def {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) :
    picPointwiseChargeFunctional G e n₀ ζ =
      let b := stdOrthonormalBasis ℝ E_pot
      ∑ i : Fin (Module.finrank ℝ E_pot),
        (e * ((∑ A : Fin N_PIC, (ζ A).ψStar * G.eval (b i) (ζ A).Q) -
          ∫ q, n₀ q * G.eval (b i) q ∂μ)) • InnerProductSpace.toDual ℝ E_pot (b i) := by rfl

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

lemma picPointwiseChargeFunctional_apply {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ζ : MultiPICPhaseSpace N_PIC d}
    (hn0 : ∀ u : E_pot, Integrable (fun q ↦ n₀ q * G.eval u q) μ) (v : E_pot) :
    picPointwiseChargeFunctional G e n₀ ζ v =
      e * ((∑ A : Fin N_PIC, (ζ A).ψStar * G.eval v (ζ A).Q) -
        ∫ q, n₀ q * G.eval v q ∂μ) := by
  let b := stdOrthonormalBasis ℝ E_pot
  dsimp [picPointwiseChargeFunctional]
  simp only [sum_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  conv_rhs => rw [← b.sum_repr' v]
  have hsum_pt :
      (∑ A : Fin N_PIC, (ζ A).ψStar * G.eval (∑ i, inner ℝ (b i) v • b i) (ζ A).Q) =
        ∑ i : Fin (Module.finrank ℝ E_pot), inner ℝ (b i) v *
          (∑ A : Fin N_PIC, (ζ A).ψStar * G.eval (b i) (ζ A).Q) := by
    simp_rw [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun A _ ↦ by ring
  have hint_pt : (∫ q, n₀ q * G.eval (∑ i, inner ℝ (b i) v • b i) q ∂μ) =
      ∑ i : Fin (Module.finrank ℝ E_pot),
        inner ℝ (b i) v * (∫ q, n₀ q * G.eval (b i) q ∂μ) := by
    have hfun : (fun q ↦ n₀ q * G.eval (∑ i, inner ℝ (b i) v • b i) q) =
        fun q ↦ ∑ i : Fin (Module.finrank ℝ E_pot),
          inner ℝ (b i) v * (n₀ q * G.eval (b i) q) := by
      funext q; rw [map_sum, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_sum_fin fun i ↦ (hn0 (b i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul]
  rw [hsum_pt, hint_pt, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Self-consistent PIC Galerkin potential $\varphi_{\mathrm{PIC,pt}}(\bm{\zeta}) \in \mathcal{E}$
with point-evaluation charges $S_h = \delta$. -/
def picPointwisePotential {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ε₀ e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : E_pot :=
  rieszVariationalPotential ε₀ (picPointwiseChargeFunctional G e n₀ ζ)

lemma picPointwisePotential_def {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ε₀ e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) :
    picPointwisePotential G ε₀ e n₀ ζ =
      rieszVariationalPotential ε₀ (picPointwiseChargeFunctional G e n₀ ζ) := by rfl

/-- Hilbert-space variational identity for `picPointwisePotential` when $\epsilon_0 > 0$. -/
theorem picPointwisePotential_spec {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (e : ℝ)
    (n₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ζ : MultiPICPhaseSpace N_PIC d) (v : E_pot) :
    ε₀ * inner ℝ (picPointwisePotential G ε₀ e n₀ ζ) v =
      picPointwiseChargeFunctional G e n₀ ζ v :=
  rieszVariationalPotential_spec hε₀ _ v

/-- Self-consistent PIC Hamiltonian for point-evaluation charges $S_h = \delta$. -/
def picPointwiseHamiltonian {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (m ε₀ e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : ℝ :=
  (∑ A : Fin N_PIC, (ζ A).ψStar * (‖(ζ A).P‖ ^ 2 / (2 * m))) +
    rieszFieldEnergy ε₀ (picPointwisePotential G ε₀ e n₀) ζ

lemma picPointwiseHamiltonian_def {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (m ε₀ e : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) :
    picPointwiseHamiltonian G m ε₀ e n₀ ζ =
      (∑ A : Fin N_PIC, (ζ A).ψStar * (‖(ζ A).P‖ ^ 2 / (2 * m))) +
        rieszFieldEnergy ε₀ (picPointwisePotential G ε₀ e n₀) ζ := by rfl

/-- Self-consistent PIC Galerkin potential $\varphi_{\mathrm{PIC},S_h}(\bm{\zeta}) \in \mathcal{E}$
with smooth shape function $S_h$. -/
def picMollifiedPotential {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : E_pot :=
  rieszVariationalPotential ε₀
    (galerkinL2Functional G
      (picMollifiedChargeDensity e S_h n₀ (fun A ↦ (ζ A).Q) (fun A ↦ (ζ A).ψStar)))

lemma picMollifiedPotential_def {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) :
    picMollifiedPotential G ε₀ e S_h n₀ ζ =
      rieszVariationalPotential ε₀
        (galerkinL2Functional G
          (picMollifiedChargeDensity e S_h n₀ (fun A ↦ (ζ A).Q) (fun A ↦ (ζ A).ψStar))) := by
  rfl

/-- Self-consistent PIC Hamiltonian with smooth shape function $S_h$. -/
def picMollifiedHamiltonian {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (m ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) : ℝ :=
  (∑ A : Fin N_PIC, (ζ A).ψStar * (‖(ζ A).P‖ ^ 2 / (2 * m))) +
    rieszFieldEnergy ε₀ (picMollifiedPotential G ε₀ e S_h n₀) ζ

lemma picMollifiedHamiltonian_def {N_PIC d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (m ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) :
    picMollifiedHamiltonian G m ε₀ e S_h n₀ ζ =
      (∑ A : Fin N_PIC, (ζ A).ψStar * (‖(ζ A).P‖ ^ 2 / (2 * m))) +
        rieszFieldEnergy ε₀ (picMollifiedPotential G ε₀ e S_h n₀) ζ := by rfl

/-! ### Section 2: Self-consistent PIC equations of motion ($S_h = \delta$ and smooth $S_h$) -/

private lemma hasFDerivAt_kineticNormSqDiv_pic {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    (P : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ 2 / (2 * m))
      ((1 / m) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) P) P := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖p‖ ^ 2 / (2 * m)) =
      fun p ↦ (1 / (2 * m)) * inner ℝ p p := by
    funext p; rw [real_inner_self_eq_norm_sq]; ring
  rw [heq]
  have hinner : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) ↦ inner ℝ p p)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) P) P := by
    refine ((hasFDerivAt_id P).inner ℝ (hasFDerivAt_id P)).congr_fderiv ?_
    ext w; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm w P, two_mul]
  refine (hinner.const_mul (1 / (2 * m))).congr_fderiv ?_
  ext w; simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]; field_simp [hm]

/-- **Self-consistent PIC equations of motion for $S_h = \delta$**: when the Galerkin Poisson
equation uses point evaluation $S_h = \delta$, Hamilton's equations for `picPointwiseHamiltonian`
reduce verbatim to $\dot{Q}_A = \frac{1}{m} P_A$, $\dot{P}_A = -e \nabla\varphi(Q_A)$ for all
markers with $\psi^*_A \ne 0$. -/
theorem selfConsistentPICHamVecField_pointwise {N_PIC d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {n₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) μ)
    {ζ : MultiPICPhaseSpace N_PIC d} (hψ : ∀ A : Fin N_PIC, (ζ A).ψStar ≠ 0) :
    picHamVecField (picPointwiseHamiltonian G m ε₀ e n₀) ζ =
      fun A ↦ PICMarkerState.mk
        ((1 / m) • (ζ A).P)
        (-e • potentialGrad (G.eval (picPointwisePotential G ε₀ e n₀ ζ)) (ζ A).Q) 0 := by
  let πQ : PICMarkerState d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.fst ℝ _ _
  let πP : PICMarkerState d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let πψ : PICMarkerState d →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hπQ (w : PICMarkerState d) : πQ w = w.Q := rfl
  have hπP (w : PICMarkerState d) : πP w = w.P := rfl
  have hπψ (w : PICMarkerState d) : πψ w = w.ψStar := rfl
  have hd_ell : ∀ v : E_pot, HasFDerivAt
      (fun ζ' : MultiPICPhaseSpace N_PIC d ↦ picPointwiseChargeFunctional G e n₀ ζ' v)
      (∑ B : Fin N_PIC,
        ((e * G.eval v (ζ B).Q) • (πψ.comp (ContinuousLinearMap.proj B)) +
          (e * (ζ B).ψStar) •
            ((InnerProductSpace.toDual ℝ _ (potentialGrad (G.eval v) (ζ B).Q)).comp
              (πQ.comp (ContinuousLinearMap.proj B))))) ζ := fun v ↦ by
    have heq : (fun ζ' : MultiPICPhaseSpace N_PIC d ↦
        picPointwiseChargeFunctional G e n₀ ζ' v) =
        fun ζ' ↦ (∑ B : Fin N_PIC, (e * (ζ' B).ψStar) * G.eval v (ζ' B).Q) -
          e * ∫ q, n₀ q * G.eval v q ∂μ := funext fun ζ' ↦ by
      rw [picPointwiseChargeFunctional_apply G e n₀ hn0 v, mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
    rw [heq]
    have h_term : ∀ B : Fin N_PIC, HasFDerivAt
        (fun ζ' : MultiPICPhaseSpace N_PIC d ↦ (e * (ζ' B).ψStar) * G.eval v (ζ' B).Q)
        ((e * G.eval v (ζ B).Q) • (πψ.comp (ContinuousLinearMap.proj B)) +
          (e * (ζ B).ψStar) •
            ((InnerProductSpace.toDual ℝ _ (potentialGrad (G.eval v) (ζ B).Q)).comp
              (πQ.comp (ContinuousLinearMap.proj B)))) ζ := fun B ↦ by
      let proj_B : MultiPICPhaseSpace N_PIC d →L[ℝ] PICMarkerState d :=
        ContinuousLinearMap.proj B
      have hvB := (hasFDerivAt_potential
        ((G.eval_contDiff v).differentiable one_ne_zero (ζ B).Q)).comp (ζ B)
        (πQ.hasFDerivAt (x := ζ B))
      have hloc := (((πψ.hasFDerivAt (x := ζ B)).const_mul e).mul hvB).comp ζ proj_B.hasFDerivAt
      refine hloc.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      simp only [proj_B, add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
        smul_apply, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, hπQ, hπψ]
      ring
    refine HasFDerivAt.sub_const _ ?_
    convert HasFDerivAt.sum fun B (_ : B ∈ Finset.univ) ↦ h_term B using 1
    funext ζ'; simp
  have hd_field := hasFDerivAt_rieszFieldEnergy_of_eval hε₀
    (fun ζ' v ↦ picPointwisePotential_spec G hε₀ e n₀ ζ' v) hd_ell
  have hd_kin : HasFDerivAt
      (fun ζ' : MultiPICPhaseSpace N_PIC d ↦
        ∑ B : Fin N_PIC, (ζ' B).ψStar * (‖(ζ' B).P‖ ^ 2 / (2 * m)))
      (∑ B : Fin N_PIC,
        ((‖(ζ B).P‖ ^ 2 / (2 * m)) • (πψ.comp (ContinuousLinearMap.proj B)) +
          (((ζ B).ψStar / m) • InnerProductSpace.toDual ℝ _ (ζ B).P).comp
            (πP.comp (ContinuousLinearMap.proj B)))) ζ := by
    have h_term : ∀ B : Fin N_PIC, HasFDerivAt
        (fun ζ' : MultiPICPhaseSpace N_PIC d ↦ (ζ' B).ψStar * (‖(ζ' B).P‖ ^ 2 / (2 * m)))
        ((‖(ζ B).P‖ ^ 2 / (2 * m)) • (πψ.comp (ContinuousLinearMap.proj B)) +
          (((ζ B).ψStar / m) • InnerProductSpace.toDual ℝ _ (ζ B).P).comp
            (πP.comp (ContinuousLinearMap.proj B))) ζ := fun B ↦ by
      let proj_B : MultiPICPhaseSpace N_PIC d →L[ℝ] PICMarkerState d :=
        ContinuousLinearMap.proj B
      have hp_sq := hasFDerivAt_kineticNormSqDiv_pic hm (ζ B).P
      have hloc := ((πψ.hasFDerivAt (x := ζ B)).mul
        (hp_sq.comp (ζ B) (πP.hasFDerivAt (x := ζ B)))).comp ζ proj_B.hasFDerivAt
      refine hloc.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      simp only [proj_B, add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
        smul_apply, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, hπP, hπψ]
      ring
    convert HasFDerivAt.sum fun B (_ : B ∈ Finset.univ) ↦ h_term B using 1
    funext ζ'; simp
  have hH_eq : picPointwiseHamiltonian G m ε₀ e n₀ =
      (fun ζ' : MultiPICPhaseSpace N_PIC d ↦
        ∑ B : Fin N_PIC, (ζ' B).ψStar * (‖(ζ' B).P‖ ^ 2 / (2 * m))) +
        rieszFieldEnergy ε₀ (picPointwisePotential G ε₀ e n₀) :=
    funext fun ζ' ↦ picPointwiseHamiltonian_def G m ε₀ e n₀ ζ'
  have hd_H := hH_eq.symm ▸ (hd_kin.add hd_field)
  funext A
  have hgQ : picGradQ A (picPointwiseHamiltonian G m ε₀ e n₀) ζ =
      (e * (ζ A).ψStar) •
        potentialGrad (G.eval (picPointwisePotential G ε₀ e n₀ ζ)) (ζ A).Q := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_picGradQ_left, hd_H.fderiv]
    simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.single_apply, smul_eq_mul, hπQ, hπP, hπψ, real_inner_smul_left]
    have h0Q : (0 : PICMarkerState d).Q = 0 := rfl
    have h0P : (0 : PICMarkerState d).P = 0 := rfl
    have h0ψ : (0 : PICMarkerState d).ψStar = 0 := rfl
    rw [Finset.sum_eq_single A (fun B _ hBA ↦ by simp [hBA, h0P, h0ψ])
        (fun hA ↦ absurd (Finset.mem_univ A) hA),
      Finset.sum_eq_single A (fun B _ hBA ↦ by simp [hBA, h0Q, h0ψ])
        (fun hA ↦ absurd (Finset.mem_univ A) hA)]
    have h1 : (PICMarkerState.inlQ d u).Q = u := rfl
    have h2 : (PICMarkerState.inlQ d u).P = 0 := rfl
    have h3 : (PICMarkerState.inlQ d u).ψStar = 0 := rfl
    simp only [Pi.single_eq_same, h1, h2, h3, inner_zero_right, mul_zero, zero_add]
  have hgP : picGradP A (picPointwiseHamiltonian G m ε₀ e n₀) ζ =
      ((ζ A).ψStar / m) • (ζ A).P := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_picGradP_left, hd_H.fderiv]
    simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.single_apply, smul_eq_mul, hπQ, hπP, hπψ, real_inner_smul_left]
    have h0Q : (0 : PICMarkerState d).Q = 0 := rfl
    have h0P : (0 : PICMarkerState d).P = 0 := rfl
    have h0ψ : (0 : PICMarkerState d).ψStar = 0 := rfl
    rw [Finset.sum_eq_single A (fun B _ hBA ↦ by simp [hBA, h0P, h0ψ])
        (fun hA ↦ absurd (Finset.mem_univ A) hA),
      Finset.sum_eq_single A (fun B _ hBA ↦ by simp [hBA, h0Q, h0ψ])
        (fun hA ↦ absurd (Finset.mem_univ A) hA)]
    have h1 : (PICMarkerState.inlP d u).Q = 0 := rfl
    have h2 : (PICMarkerState.inlP d u).P = u := rfl
    have h3 : (PICMarkerState.inlP d u).ψStar = 0 := rfl
    simp only [Pi.single_eq_same, h1, h2, h3, inner_zero_right, mul_zero, zero_add, add_zero]
  have hψA := hψ A
  rw [picHamVecField_def]
  dsimp only
  rw [hgQ, hgP, PICMarkerState.mk_def, PICMarkerState.mk_def]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · ext i; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hψA]
  · ext i; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hψA]

/-- Embedding of `MultiPICPhaseSpace N_PIC d` into `MultiParticleSWPhaseSpace N_PIC d`
with zero dipoles $(q^*_A, p^*_A) = (0, 0)$. -/
def picToZeroDipoleSW {N_PIC d : ℕ} (ζ : MultiPICPhaseSpace N_PIC d) :
    MultiParticleSWPhaseSpace N_PIC d :=
  fun A ↦ ReducedSWPhaseSpace.mk (ζ A).Q (ζ A).P 0 0 (ζ A).ψStar

lemma picToZeroDipoleSW_def {N_PIC d : ℕ} (ζ : MultiPICPhaseSpace N_PIC d) :
    picToZeroDipoleSW ζ = fun A ↦ ReducedSWPhaseSpace.mk (ζ A).Q (ζ A).P 0 0 (ζ A).ψStar := by rfl

@[simp, grind =] lemma picToZeroDipoleSW_Q {N_PIC d : ℕ}
    (ζ : MultiPICPhaseSpace N_PIC d) (A : Fin N_PIC) :
    (picToZeroDipoleSW ζ A).Q = (ζ A).Q := by
  simp [picToZeroDipoleSW]

@[simp, grind =] lemma picToZeroDipoleSW_P {N_PIC d : ℕ}
    (ζ : MultiPICPhaseSpace N_PIC d) (A : Fin N_PIC) :
    (picToZeroDipoleSW ζ A).P = (ζ A).P := by
  simp [picToZeroDipoleSW]

@[simp, grind =] lemma picToZeroDipoleSW_qStar {N_PIC d : ℕ}
    (ζ : MultiPICPhaseSpace N_PIC d) (A : Fin N_PIC) :
    (picToZeroDipoleSW ζ A).qStar = 0 := by
  simp [picToZeroDipoleSW]

@[simp, grind =] lemma picToZeroDipoleSW_pStar {N_PIC d : ℕ}
    (ζ : MultiPICPhaseSpace N_PIC d) (A : Fin N_PIC) :
    (picToZeroDipoleSW ζ A).pStar = 0 := by
  simp [picToZeroDipoleSW]

@[simp, grind =] lemma picToZeroDipoleSW_ψStar {N_PIC d : ℕ}
    (ζ : MultiPICPhaseSpace N_PIC d) (A : Fin N_PIC) :
    (picToZeroDipoleSW ζ A).ψStar = (ζ A).ψStar := by
  simp [picToZeroDipoleSW]

private lemma swpicPotential_picToZeroDipoleSW {N_PIC d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : MultiPICPhaseSpace N_PIC d) :
    swpicPotential G ε₀ e S_h n₀ (picToZeroDipoleSW ζ) =
      picMollifiedPotential G ε₀ e S_h n₀ ζ := by
  rw [swpicPotential_zero_dipoles G ε₀ e S_h n₀ (fun A ↦ picToZeroDipoleSW_pStar ζ A),
    picMollifiedPotential_def]
  simp only [picToZeroDipoleSW_Q, picToZeroDipoleSW_ψStar]

private lemma selfConsistentPICHamVecField_mollified_of_swpic {N_PIC d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d μ E_pot) (m ε₀ e : ℝ)
    (S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ζ : MultiPICPhaseSpace N_PIC d} (hψ : ∀ A : Fin N_PIC, (ζ A).ψStar ≠ 0)
    (hdH : DifferentiableAt ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀)
      (picToZeroDipoleSW ζ))
    (hsw : multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀)
        (picToZeroDipoleSW ζ) =
      fun A ↦ ReducedSWPhaseSpace.mk
        ((1 / m) • (ζ A).P)
        (swpicForceIntegral μ e S_h (G.eval (picMollifiedPotential G ε₀ e S_h n₀ ζ)) (ζ A).Q)
        0 (-(1 / m) • 0) 0) :
    picHamVecField (picMollifiedHamiltonian G m ε₀ e S_h n₀) ζ =
      fun A ↦ PICMarkerState.mk
        ((1 / m) • (ζ A).P)
        (swpicForceIntegral μ e S_h
          (G.eval (picMollifiedPotential G ε₀ e S_h n₀ ζ)) (ζ A).Q) 0 := by
  have hH_comp :
      (picMollifiedHamiltonian G m ε₀ e S_h n₀ : MultiPICPhaseSpace N_PIC d → ℝ) =
        swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ∘ picToZeroDipoleSW := by
    funext η
    rw [picMollifiedHamiltonian_def, Function.comp_apply, swpicSelfConsistentHamiltonian_def,
      rieszFieldEnergy_def, rieszFieldEnergy_def, swpicPotential_picToZeroDipoleSW]
    simp
  let lift : MultiPICPhaseSpace N_PIC d →L[ℝ] MultiParticleSWPhaseSpace N_PIC d :=
    LinearMap.toContinuousLinearMap
      { toFun := picToZeroDipoleSW
        map_add' := fun η₁ η₂ ↦ by
          funext A
          simp only [picToZeroDipoleSW_def, PICMarkerState.Q_def, PICMarkerState.P_def,
            PICMarkerState.ψStar_def, reducedSW_mk_eq]
          ext <;> simp
        map_smul' := fun c η ↦ by
          funext A
          simp only [picToZeroDipoleSW_def, PICMarkerState.Q_def, PICMarkerState.P_def,
            PICMarkerState.ψStar_def, reducedSW_mk_eq]
          ext <;> simp }
  have hchain : fderiv ℝ (picMollifiedHamiltonian G m ε₀ e S_h n₀) ζ =
      (fderiv ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) (picToZeroDipoleSW ζ)).comp
        lift := by rw [hH_comp]; exact (hdH.hasFDerivAt.comp ζ lift.hasFDerivAt).fderiv
  funext A
  have hA := congr_fun hsw A
  have hQ_eq := congr_arg ReducedSWPhaseSpace.Q hA
  have hP_eq := congr_arg ReducedSWPhaseSpace.P hA
  have hqS_eq := congr_arg ReducedSWPhaseSpace.qStar hA
  have hpS_eq := congr_arg ReducedSWPhaseSpace.pStar hA
  rw [multiParticleSWHamVecField_apply_eq, reducedSWHamVecField_eq_mk] at hQ_eq hP_eq hqS_eq hpS_eq
  simp only [ReducedSWPhaseSpace.Q_mk, ReducedSWPhaseSpace.P_mk,
    ReducedSWPhaseSpace.qStar_mk, ReducedSWPhaseSpace.pStar_mk] at hQ_eq hP_eq hqS_eq hpS_eq
  rw [hP_eq, picToZeroDipoleSW_ψStar] at hqS_eq
  rw [hQ_eq, picToZeroDipoleSW_ψStar] at hpS_eq
  have hupd_fderiv : fderiv ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ∘
      updateParticle (picToZeroDipoleSW ζ) A) (picToZeroDipoleSW ζ A) =
      (fderiv ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀) (picToZeroDipoleSW ζ)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ ReducedSWPhaseSpace d) A) := by
    have hu : updateParticle (picToZeroDipoleSW ζ) A (picToZeroDipoleSW ζ A) =
        picToZeroDipoleSW ζ := by rw [updateParticle_eq]; exact Function.update_eq_self A _
    have hd_at : DifferentiableAt ℝ (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀)
        (updateParticle (picToZeroDipoleSW ζ) A (picToZeroDipoleSW ζ A)) := hu.symm ▸ hdH
    rw [(hd_at.hasFDerivAt.comp (picToZeroDipoleSW ζ A)
      (hasFDerivAt_updateParticle (picToZeroDipoleSW ζ) A)).fderiv, hu]
  have h_lift_inlQ (u : EuclideanSpace ℝ (Fin d)) :
      lift (ContinuousLinearMap.single ℝ
        (fun _ : Fin N_PIC ↦ PICMarkerState d) A
        (PICMarkerState.inlQ d u)) =
      ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ ReducedSWPhaseSpace d) A
        (ReducedSWPhaseSpace.inlQ d u) := by
    funext B
    dsimp [lift]
    rw [picToZeroDipoleSW_def, PICMarkerState.inlQ_def]
    by_cases hBA : B = A
    · subst hBA; simp [ContinuousLinearMap.single_apply, reducedSW_mk_eq, reducedSW_inlQ_apply,
        PICMarkerState.Q_def, PICMarkerState.P_def, PICMarkerState.ψStar_def]
    · simp [ContinuousLinearMap.single_apply, hBA, reducedSW_mk_eq,
        PICMarkerState.Q_def, PICMarkerState.P_def, PICMarkerState.ψStar_def]
  have h_lift_inlP (u : EuclideanSpace ℝ (Fin d)) :
      lift (ContinuousLinearMap.single ℝ
        (fun _ : Fin N_PIC ↦ PICMarkerState d) A
        (PICMarkerState.inlP d u)) =
      ContinuousLinearMap.single ℝ (fun _ : Fin N_PIC ↦ ReducedSWPhaseSpace d) A
        (ReducedSWPhaseSpace.inlP d u) := by
    funext B
    dsimp [lift]
    rw [picToZeroDipoleSW_def, PICMarkerState.inlP_def]
    by_cases hBA : B = A
    · subst hBA; simp [ContinuousLinearMap.single_apply, reducedSW_mk_eq, reducedSW_inlP_apply,
        PICMarkerState.Q_def, PICMarkerState.P_def, PICMarkerState.ψStar_def]
    · simp [ContinuousLinearMap.single_apply, hBA, reducedSW_mk_eq,
        PICMarkerState.Q_def, PICMarkerState.P_def, PICMarkerState.ψStar_def]
  have hgQ : picGradQ A (picMollifiedHamiltonian G m ε₀ e S_h n₀) ζ =
      -(ζ A).ψStar •
        swpicForceIntegral μ e S_h (G.eval (picMollifiedPotential G ε₀ e S_h n₀ ζ)) (ζ A).Q := by
    have hgrad_eq : picGradQ A (picMollifiedHamiltonian G m ε₀ e S_h n₀) ζ =
        ReducedSWPhaseSpace.gradQ
          (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ∘
            updateParticle (picToZeroDipoleSW ζ) A)
          (picToZeroDipoleSW ζ A) := by
      refine ext_inner_right ℝ fun u ↦ ?_
      rw [inner_picGradQ_left, hchain, ContinuousLinearMap.comp_apply, h_lift_inlQ,
        inner_reducedSW_gradQ, hupd_fderiv, ContinuousLinearMap.comp_apply]
    rw [hgrad_eq]
    ext i; have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i) hqS_eq
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hi ⊢; linarith
  have hgP : picGradP A (picMollifiedHamiltonian G m ε₀ e S_h n₀) ζ =
      ((ζ A).ψStar / m) • (ζ A).P := by
    have hgrad_eq : picGradP A (picMollifiedHamiltonian G m ε₀ e S_h n₀) ζ =
        ReducedSWPhaseSpace.gradP
          (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀ ∘
            updateParticle (picToZeroDipoleSW ζ) A)
          (picToZeroDipoleSW ζ A) := by
      refine ext_inner_right ℝ fun u ↦ ?_
      rw [inner_picGradP_left, hchain, ContinuousLinearMap.comp_apply, h_lift_inlP,
        inner_reducedSW_gradP, hupd_fderiv, ContinuousLinearMap.comp_apply]
    rw [hgrad_eq]
    ext i; have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i) hpS_eq
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, mul_zero, div_eq_mul_inv] at hi ⊢
    linarith [show (ζ A).ψStar * (1 * m⁻¹ * (ζ A).P.ofLp i) =
      (ζ A).ψStar * m⁻¹ * (ζ A).P.ofLp i by ring]
  have hψA := hψ A
  rw [picHamVecField_def]
  dsimp only
  rw [hgQ, hgP, PICMarkerState.mk_def, PICMarkerState.mk_def]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · ext i; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hψA]
  · ext i; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hψA]

/-- **Self-consistent PIC equations of motion on $\mathbb{R}^d$ with smooth shape function $S_h$**:
when $\varphi \in \mathcal{E}$ solves the Galerkin Poisson equation with a smooth compactly
supported shape function $S_h$, Hamilton's equations for `picMollifiedHamiltonian` yield the
shape-mollified force $\dot{P}_A = -e \int S_h(q - Q_A)\nabla\varphi(q)\,dq$ (matching the SWPIC
equations of motion at $p^*_a = 0$). -/
theorem selfConsistentPICHamVecField_mollified_volume {N_PIC d : ℕ}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d volume E_pot) {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hSh : ContDiff ℝ 2 S_h) (hsupp : HasCompactSupport S_h)
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) volume)
    {ζ : MultiPICPhaseSpace N_PIC d} (hψ : ∀ A : Fin N_PIC, (ζ A).ψStar ≠ 0) :
    picHamVecField (picMollifiedHamiltonian G m ε₀ e S_h n₀) ζ =
      fun A ↦ PICMarkerState.mk
        ((1 / m) • (ζ A).P)
        (swpicForceIntegral volume e S_h
          (G.eval (picMollifiedPotential G ε₀ e S_h n₀ ζ)) (ζ A).Q) 0 := by
  have hdH := differentiableAt_swpic_volume G hm hε₀ e hSh hsupp hn0 (picToZeroDipoleSW ζ)
  have heom := multiParticleSWHamVecField_swpic_volume G hm hε₀ e hSh hsupp hn0
    (picToZeroDipoleSW ζ)
  refine selfConsistentPICHamVecField_mollified_of_swpic G m ε₀ e S_h n₀ hψ hdH ?_
  rw [heom]; funext A
  simp only [picToZeroDipoleSW_Q, picToZeroDipoleSW_P, picToZeroDipoleSW_qStar,
    picToZeroDipoleSW_pStar, swpicPotential_picToZeroDipoleSW, swpicDipoleForceIntegral_zero]

/-- **Self-consistent PIC equations of motion on the 1D periodic domain with smooth shape function
$S_h$**: when $\varphi \in \mathcal{E}$ solves the Galerkin Poisson equation with a smooth
$L$-periodic shape function $S_h$, Hamilton's equations for `picMollifiedHamiltonian` yield the
shape-mollified force $\dot{P}_A = -e \int S_h(q - Q_A)\nabla\varphi(q)\,d\mu(q)$ (matching the
SWPIC equations of motion at $p^*_a = 0$). -/
theorem selfConsistentPICHamVecField_mollified_periodic1D {N_PIC : ℕ} {L : ℝ} (hL : 0 < L)
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace 1 (periodicBoxMeasure1D L) E_pot)
    (hG_per : ∀ (v : E_pot) (x : ℝ),
      G.eval v (WithLp.toLp 2 (fun _ ↦ x + L)) = G.eval v (WithLp.toLp 2 (fun _ ↦ x)))
    {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hSh : ContDiff ℝ 2 S_h)
    (hSh_per : ∀ x : ℝ, S_h (WithLp.toLp 2 (fun _ ↦ x + L)) = S_h (WithLp.toLp 2 (fun _ ↦ x)))
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) (periodicBoxMeasure1D L))
    {ζ : MultiPICPhaseSpace N_PIC 1} (hψ : ∀ A : Fin N_PIC, (ζ A).ψStar ≠ 0) :
    picHamVecField (picMollifiedHamiltonian G m ε₀ e S_h n₀) ζ =
      fun A ↦ PICMarkerState.mk
        ((1 / m) • (ζ A).P)
        (swpicForceIntegral (periodicBoxMeasure1D L) e S_h
          (G.eval (picMollifiedPotential G ε₀ e S_h n₀ ζ)) (ζ A).Q) 0 := by
  have hdH := differentiableAt_swpic_periodic1D hL G hG_per hm hε₀ e hSh hSh_per hn0
    (picToZeroDipoleSW ζ)
  have heom := multiParticleSWHamVecField_swpic_periodic1D hL G hG_per hm hε₀ e hSh hSh_per hn0
    (picToZeroDipoleSW ζ)
  refine selfConsistentPICHamVecField_mollified_of_swpic G m ε₀ e S_h n₀ hψ hdH ?_
  rw [heom]; funext A
  simp only [picToZeroDipoleSW_Q, picToZeroDipoleSW_P, picToZeroDipoleSW_qStar,
    picToZeroDipoleSW_pStar, swpicPotential_picToZeroDipoleSW, swpicDipoleForceIntegral_zero]

private def picToZeroDipoleSWCLM (N_PIC d : ℕ) :
    MultiPICPhaseSpace N_PIC d →L[ℝ] MultiParticleSWPhaseSpace N_PIC d :=
  LinearMap.toContinuousLinearMap
    { toFun := picToZeroDipoleSW
      map_add' := fun η₁ η₂ ↦ by
        funext A
        simp only [picToZeroDipoleSW_def, PICMarkerState.Q_def, PICMarkerState.P_def,
          PICMarkerState.ψStar_def, reducedSW_mk_eq]
        ext <;> simp
      map_smul' := fun c η ↦ by
        funext A
        simp only [picToZeroDipoleSW_def, PICMarkerState.Q_def, PICMarkerState.P_def,
          PICMarkerState.ψStar_def, reducedSW_mk_eq]
        ext <;> simp }

private lemma multiMonopoleDipolePairing_picToZeroDipoleSW {N_PIC d : ℕ}
    (η : MultiPICPhaseSpace N_PIC d)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    multiMonopoleDipolePairing (picToZeroDipoleSW η) g =
      ∑ A : Fin N_PIC, (η A).ψStar * g ((η A).Q, (η A).P) := by
  rw [multiMonopoleDipolePairing_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [monopoleDipolePairing_def]
  simp

private lemma multiParticleSWGamma2_picToZeroDipoleSW {N_PIC d : ℕ}
    (η : MultiPICPhaseSpace N_PIC d) (h : PhaseSpaceObservable d) :
    multiParticleSWGamma2 (picToZeroDipoleSW η) h = klimontovichMap η h := by
  rw [← multiMonopoleDipolePairing_eq_multiParticleSWGamma2,
    multiMonopoleDipolePairing_picToZeroDipoleSW, klimontovichMap_apply]

/-- **Weak modified Vlasov–Poisson collectivization along `klimontovichMap` ($\Gamma_0$) on
$\mathbb{R}^d$**: every trajectory $\bm{\zeta}(t)$ of the self-consistent mollified PIC
Hamiltonian system pushes forward under $\Gamma_0$ to a weak solution of the modified Vlasov–Poisson
transport equation. -/
theorem hasDerivAt_klimontovichMap_pic_selfConsistent_volume {N_PIC d : ℕ}
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace d volume E_pot) {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hSh : ContDiff ℝ 2 S_h) (hsupp : HasCompactSupport S_h)
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) volume)
    {ζ : ℝ → MultiPICPhaseSpace N_PIC d} {t : ℝ}
    (hψ : ∀ A : Fin N_PIC, (ζ t A).ψStar ≠ 0)
    (hζ : HasDerivAt ζ (picHamVecField (picMollifiedHamiltonian G m ε₀ e S_h n₀) (ζ t)) t)
    (h : PhaseSpaceObservable d) :
    HasDerivAt (fun s ↦ klimontovichMap (ζ s) h)
      (∑ A : Fin N_PIC, (ζ t A).ψStar *
        mollifiedVlasovTransportObs volume m e S_h
          (G.eval (picMollifiedPotential G ε₀ e S_h n₀ (ζ t))) h.val ((ζ t A).Q, (ζ t A).P))
      t := by
  have hγ : HasDerivAt (fun s ↦ picToZeroDipoleSW (ζ s))
      (picToZeroDipoleSWCLM N_PIC d
        (picHamVecField (picMollifiedHamiltonian G m ε₀ e S_h n₀) (ζ t))) t :=
    (picToZeroDipoleSWCLM N_PIC d).hasFDerivAt.comp_hasDerivAt t hζ
  have hvec : picToZeroDipoleSWCLM N_PIC d
        (picHamVecField (picMollifiedHamiltonian G m ε₀ e S_h n₀) (ζ t)) =
      multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀)
        (picToZeroDipoleSW (ζ t)) := by
    rw [selfConsistentPICHamVecField_mollified_volume G hm hε₀ e hSh hsupp hn0 hψ,
      multiParticleSWHamVecField_swpic_volume G hm hε₀ e hSh hsupp hn0]
    funext A
    dsimp [picToZeroDipoleSWCLM]
    rw [picToZeroDipoleSW_def]
    simp [reducedSW_mk_eq, swpicPotential_picToZeroDipoleSW]
  have hsw := hasDerivAt_multiParticleSWGamma2_swpic_selfConsistent_volume G hm hε₀ e hSh hsupp
    hn0 (hvec ▸ hγ) h
  simp_rw [multiParticleSWGamma2_picToZeroDipoleSW] at hsw
  rwa [swpicPotential_picToZeroDipoleSW, multiMonopoleDipolePairing_picToZeroDipoleSW] at hsw

/-- **Weak modified Vlasov–Poisson collectivization along `klimontovichMap` ($\Gamma_0$) on
$[0, L]$**: every trajectory $\bm{\zeta}(t)$ of the periodic self-consistent mollified PIC
Hamiltonian system pushes forward under $\Gamma_0$ to a weak solution of the periodic modified
Vlasov–Poisson transport equation. -/
theorem hasDerivAt_klimontovichMap_pic_selfConsistent_periodic1D {N_PIC : ℕ} {L : ℝ} (hL : 0 < L)
    {E_pot : Type*} [NormedAddCommGroup E_pot] [InnerProductSpace ℝ E_pot]
    [FiniteDimensional ℝ E_pot]
    (G : SpatialGalerkinSubspace 1 (periodicBoxMeasure1D L) E_pot)
    (hG_per : ∀ (v : E_pot) (x : ℝ),
      G.eval v (WithLp.toLp 2 (fun _ ↦ x + L)) = G.eval v (WithLp.toLp 2 (fun _ ↦ x)))
    {m : ℝ} (hm : m ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (e : ℝ) {S_h n₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hSh : ContDiff ℝ 2 S_h)
    (hSh_per : ∀ x : ℝ, S_h (WithLp.toLp 2 (fun _ ↦ x + L)) = S_h (WithLp.toLp 2 (fun _ ↦ x)))
    (hn0 : ∀ v : E_pot, Integrable (fun q ↦ n₀ q * G.eval v q) (periodicBoxMeasure1D L))
    {ζ : ℝ → MultiPICPhaseSpace N_PIC 1} {t : ℝ}
    (hψ : ∀ A : Fin N_PIC, (ζ t A).ψStar ≠ 0)
    (hζ : HasDerivAt ζ (picHamVecField (picMollifiedHamiltonian G m ε₀ e S_h n₀) (ζ t)) t)
    (h : PhaseSpaceObservable 1) :
    HasDerivAt (fun s ↦ klimontovichMap (ζ s) h)
      (∑ A : Fin N_PIC, (ζ t A).ψStar *
        mollifiedVlasovTransportObs (periodicBoxMeasure1D L) m e S_h
          (G.eval (picMollifiedPotential G ε₀ e S_h n₀ (ζ t))) h.val ((ζ t A).Q, (ζ t A).P))
      t := by
  have hγ : HasDerivAt (fun s ↦ picToZeroDipoleSW (ζ s))
      (picToZeroDipoleSWCLM N_PIC 1
        (picHamVecField (picMollifiedHamiltonian G m ε₀ e S_h n₀) (ζ t))) t :=
    (picToZeroDipoleSWCLM N_PIC 1).hasFDerivAt.comp_hasDerivAt t hζ
  have hvec : picToZeroDipoleSWCLM N_PIC 1
        (picHamVecField (picMollifiedHamiltonian G m ε₀ e S_h n₀) (ζ t)) =
      multiParticleSWHamVecField (swpicSelfConsistentHamiltonian G m ε₀ e S_h n₀)
        (picToZeroDipoleSW (ζ t)) := by
    rw [selfConsistentPICHamVecField_mollified_periodic1D hL G hG_per hm hε₀ e hSh hSh_per hn0 hψ,
      multiParticleSWHamVecField_swpic_periodic1D hL G hG_per hm hε₀ e hSh hSh_per hn0]
    funext A
    dsimp [picToZeroDipoleSWCLM]
    rw [picToZeroDipoleSW_def]
    simp [reducedSW_mk_eq, swpicPotential_picToZeroDipoleSW]
  have hsw := hasDerivAt_multiParticleSWGamma2_swpic_selfConsistent_periodic1D hL G hG_per hm hε₀
    e hSh hSh_per hn0 (hvec ▸ hγ) h
  simp_rw [multiParticleSWGamma2_picToZeroDipoleSW] at hsw
  rwa [swpicPotential_picToZeroDipoleSW, multiMonopoleDipolePairing_picToZeroDipoleSW] at hsw

/-! ### Section 3: Concrete 1D periodic Fourier Galerkin counterexample and non-vacuity witness -/

/-- Evaluation of two-mode Fourier coefficients $c = (c_0, c_1) \in \mathbb{R}^2$ as the spatial
function $q \mapsto (c_0 \sin q_0 + c_1 \cos q_0) / \sqrt{\pi}$ on $\mathbb{R}^1$. -/
def fourierGalerkinEval1D (c : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (c.ofLp 0 * Real.sin (q.ofLp 0) + c.ofLp 1 * Real.cos (q.ofLp 0)) / Real.sqrt Real.pi

lemma fourierGalerkinEval1D_def (c : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 1)) :
    fourierGalerkinEval1D c q =
      (c.ofLp 0 * Real.sin (q.ofLp 0) + c.ofLp 1 * Real.cos (q.ofLp 0)) / Real.sqrt Real.pi := by
  rfl

private lemma fourierGalerkinEval1D_contDiff (c : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 2 (fourierGalerkinEval1D c) := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact ((contDiff_const.mul (Real.contDiff_sin.comp π₀.contDiff)).add
    (contDiff_const.mul (Real.contDiff_cos.comp π₀.contDiff))).div_const _

private lemma potentialGrad_fourierGalerkinEval1D (c : EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 1)) :
    (potentialGrad (fourierGalerkinEval1D c) q).ofLp 0 =
      (c.ofLp 0 * Real.cos (q.ofLp 0) - c.ofLp 1 * Real.sin (q.ofLp 0)) / Real.sqrt Real.pi := by
  have heq : (potentialGrad (fourierGalerkinEval1D c) q).ofLp 0 =
      inner ℝ (potentialGrad (fourierGalerkinEval1D c) q) (EuclideanSpace.single 0 1) := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [heq, inner_potentialGrad_left]
  have hcurve : HasDerivAt (fun s : ℝ ↦ q + s • EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add q
  have hcomp := (((fourierGalerkinEval1D_contDiff c).differentiable two_ne_zero
    (q + (0 : ℝ) • EuclideanSpace.single 0 1)).hasFDerivAt.comp_hasDerivAt 0 hcurve)
  simp only [zero_smul, add_zero] at hcomp
  have hscalar : HasDerivAt
      (fun s : ℝ ↦ fourierGalerkinEval1D c (q + s • EuclideanSpace.single 0 1))
      ((c.ofLp 0 * Real.cos (q.ofLp 0) - c.ofLp 1 * Real.sin (q.ofLp 0)) / Real.sqrt Real.pi)
      0 := by
    have hfun : (fun s : ℝ ↦ fourierGalerkinEval1D c (q + s • EuclideanSpace.single 0 1)) =
        fun s ↦ (c.ofLp 0 * Real.sin (q.ofLp 0 + s) +
          c.ofLp 1 * Real.cos (q.ofLp 0 + s)) / Real.sqrt Real.pi :=
      funext fun s ↦ by simp [fourierGalerkinEval1D]
    rw [hfun]
    have hd_arg : HasDerivAt (fun s : ℝ ↦ q.ofLp 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q.ofLp 0)
    simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      (((((Real.hasDerivAt_sin (q.ofLp 0 + 0)).comp 0 hd_arg).const_mul (c.ofLp 0)).add
        (((Real.hasDerivAt_cos (q.ofLp 0 + 0)).comp 0 hd_arg).const_mul (c.ofLp 1))).div_const
          (Real.sqrt Real.pi))
  simpa using hcomp.unique hscalar

private lemma integral_cos_two_pi : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
    (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))]
  simp [Real.sin_two_pi]

private lemma integral_sin_two_pi : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg _))
    (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi))]
  simp [Real.cos_two_pi]

private lemma integral_cos_sq_two_pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2 = Real.pi := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ t / 2 + Real.sin (2 * t) / 4) (Real.cos x ^ 2) x := fun x _ ↦ by
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    refine ((hasDerivAt_id x).div_const 2 |>.add
      (((Real.hasDerivAt_sin (2 * x)).comp x h2t).div_const 4)).congr_deriv ?_
    rw [Real.cos_two_mul]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by continuity : Continuous fun x ↦ Real.cos x ^ 2).intervalIntegrable 0 (2 * Real.pi))]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  rw [hsin4]; simp

private lemma integral_sin_sq_two_pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ 2 = Real.pi := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ t / 2 - Real.sin (2 * t) / 4) (Real.sin x ^ 2) x := fun x _ ↦ by
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    refine ((hasDerivAt_id x).div_const 2 |>.sub
      (((Real.hasDerivAt_sin (2 * x)).comp x h2t).div_const 4)).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq x
    rw [Real.cos_two_mul]; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by continuity : Continuous fun x ↦ Real.sin x ^ 2).intervalIntegrable 0 (2 * Real.pi))]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  rw [hsin4]; simp

private lemma integral_sin_mul_cos_two_pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x * Real.cos x = 0 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.sin x * Real.cos x) x := fun x _ ↦ by
    refine (((Real.hasDerivAt_sin x).pow 2).div_const 2).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by continuity : Continuous fun x ↦ Real.sin x * Real.cos x).intervalIntegrable
      0 (2 * Real.pi))]
  simp [Real.sin_two_pi]

/-- Concrete 2-dimensional Fourier Galerkin subspace
$\mathcal{E} = \mathrm{span}\{\frac{\sin q}{\sqrt{\pi}}, \frac{\cos q}{\sqrt{\pi}}\} \subset
H^1([0, 2\pi])$ isometric to `EuclideanSpace ℝ (Fin 2)` under the Dirichlet inner product. -/
def fourierGalerkinSubspace1D :
    SpatialGalerkinSubspace 1 (periodicBoxMeasure1D (2 * Real.pi)) (EuclideanSpace ℝ (Fin 2)) where
  eval :=
    { toFun := fourierGalerkinEval1D
      map_add' := fun c d ↦ by funext q; simp [fourierGalerkinEval1D]; ring
      map_smul' := fun r c ↦ by funext q; simp [fourierGalerkinEval1D]; ring }
  eval_contDiff c := (fourierGalerkinEval1D_contDiff c).of_le (by norm_num)
  inner_eq_dirichlet c d := by
    rw [integral_periodicBoxMeasure1D_eq Real.two_pi_pos]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hpt : (fun x : ℝ ↦ inner ℝ
        (potentialGrad (fourierGalerkinEval1D c) (WithLp.toLp 2 fun _ ↦ x))
        (potentialGrad (fourierGalerkinEval1D d) (WithLp.toLp 2 fun _ ↦ x))) =
        fun x ↦ (1 / Real.pi) *
          ((c.ofLp 0 * d.ofLp 0) * Real.cos x ^ 2 +
            (c.ofLp 1 * d.ofLp 1) * Real.sin x ^ 2 -
            (c.ofLp 0 * d.ofLp 1 + c.ofLp 1 * d.ofLp 0) * (Real.sin x * Real.cos x)) := by
      funext x
      rw [PiLp.inner_apply, Fin.sum_univ_one, potentialGrad_fourierGalerkinEval1D,
        potentialGrad_fourierGalerkinEval1D]
      simp only [RCLike.inner_apply, conj_trivial]
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      calc ((d.ofLp 0 * Real.cos x - d.ofLp 1 * Real.sin x) / Real.sqrt Real.pi) *
              ((c.ofLp 0 * Real.cos x - c.ofLp 1 * Real.sin x) / Real.sqrt Real.pi)
          = ((d.ofLp 0 * Real.cos x - d.ofLp 1 * Real.sin x) *
              (c.ofLp 0 * Real.cos x - c.ofLp 1 * Real.sin x)) /
              (Real.sqrt Real.pi * Real.sqrt Real.pi) := div_mul_div_comm _ _ _ _
        _ = (1 / Real.pi) * ((c.ofLp 0 * d.ofLp 0) * Real.cos x ^ 2 +
              (c.ofLp 1 * d.ofLp 1) * Real.sin x ^ 2 -
              (c.ofLp 0 * d.ofLp 1 + c.ofLp 1 * d.ofLp 0) * (Real.sin x * Real.cos x)) := by
            rw [hsq]; ring
    rw [hpt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by continuity : Continuous fun x ↦ (c.ofLp 0 * d.ofLp 0) * Real.cos x ^ 2 +
          (c.ofLp 1 * d.ofLp 1) * Real.sin x ^ 2).intervalIntegrable 0 (2 * Real.pi))
        ((by continuity : Continuous fun x ↦
          (c.ofLp 0 * d.ofLp 1 + c.ofLp 1 * d.ofLp 0) *
            (Real.sin x * Real.cos x)).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_add
        ((by continuity : Continuous fun x ↦
          (c.ofLp 0 * d.ofLp 0) * Real.cos x ^ 2).intervalIntegrable 0 (2 * Real.pi))
        ((by continuity : Continuous fun x ↦
          (c.ofLp 1 * d.ofLp 1) * Real.sin x ^ 2).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq_two_pi, integral_sin_sq_two_pi,
      integral_sin_mul_cos_two_pi, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring

@[simp, grind =] lemma fourierGalerkinSubspace1D_eval_apply
    (c : EuclideanSpace ℝ (Fin 2)) :
    fourierGalerkinSubspace1D.eval c = fourierGalerkinEval1D c := by rfl

/-- Smooth positive normalized $2\pi$-periodic shape function
$S_h(q) = \frac{1}{2\pi}(1 + \frac{1}{2}\cos q_0)$ on $[0, 2\pi]$. -/
def fourierMollifier1D (q : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 + (1 / 2) * Real.cos (q.ofLp 0)) / (2 * Real.pi)

lemma fourierMollifier1D_def (q : EuclideanSpace ℝ (Fin 1)) :
    fourierMollifier1D q = (1 + (1 / 2) * Real.cos (q.ofLp 0)) / (2 * Real.pi) := by rfl

private lemma fourierMollifier1D_contDiff : ContDiff ℝ 2 fourierMollifier1D := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp π₀.contDiff))).div_const _

private lemma fourierMollifier1D_periodic (x : ℝ) :
    fourierMollifier1D (WithLp.toLp 2 (fun _ ↦ x + 2 * Real.pi)) =
      fourierMollifier1D (WithLp.toLp 2 (fun _ ↦ x)) := by
  simp [fourierMollifier1D, Real.cos_add_two_pi]

private lemma fourierGalerkinSubspace1D_periodic (v : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    fourierGalerkinSubspace1D.eval v (WithLp.toLp 2 (fun _ ↦ x + 2 * Real.pi)) =
      fourierGalerkinSubspace1D.eval v (WithLp.toLp 2 (fun _ ↦ x)) := by
  simp [fourierGalerkinEval1D, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- **Counterexample witness**: on the concrete two-mode periodic Fourier Galerkin subspace
`fourierGalerkinSubspace1D` with smooth positive unit-integral shape function `fourierMollifier1D`
and a charge-neutral two-particle state ($\psi^*_0 = 1, \psi^*_1 = -1$), the true Hamiltonian force
$(X_{H_{\mathrm{PIC}}}(\bm{\zeta})_0)_P = \frac{1}{16\pi}$ differs strictly from the pointwise
force $-e\,\nabla\varphi(Q_0) = \frac{1}{4\pi}$ obtained by evaluating $-\nabla\varphi$ at $Q_0$. -/
theorem pic_dynamics_mollified_force_ne_pointwise_counterexample :
    let G := fourierGalerkinSubspace1D
    let S_h := fourierMollifier1D
    let n₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ζ : MultiPICPhaseSpace 2 1 :=
      ![PICMarkerState.mk 0 0 1,
        PICMarkerState.mk ((Real.pi / 2) • e₀) 0 (-1)]
    let φ := picMollifiedPotential G 1 1 S_h n₀ ζ
    (∀ q, 0 < S_h q) ∧
    (∫ q, S_h q ∂periodicBoxMeasure1D (2 * Real.pi) = 1) ∧
    ((ζ 0).ψStar + (ζ 1).ψStar = 0) ∧
    (picHamVecField (picMollifiedHamiltonian G 1 1 1 S_h n₀) ζ 0).P.ofLp 0 =
      1 / (16 * Real.pi) ∧
    (-1 • potentialGrad (G.eval φ) (ζ 0).Q).ofLp 0 = 1 / (4 * Real.pi) ∧
    (picHamVecField (picMollifiedHamiltonian G 1 1 1 S_h n₀) ζ 0).P ≠
      -1 • potentialGrad (G.eval φ) (ζ 0).Q := by
  intro G S_h n₀ e₀ ζ φ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpos : ∀ q, 0 < S_h q := fun q ↦ by
    dsimp [S_h, fourierMollifier1D]
    have hcos := Real.neg_one_le_cos (q.ofLp 0)
    exact div_pos (by linarith) (by positivity)
  have hnorm : ∫ q, S_h q ∂periodicBoxMeasure1D (2 * Real.pi) = 1 := by
    rw [integral_periodicBoxMeasure1D_eq Real.two_pi_pos]
    have hpt : (fun x : ℝ ↦ S_h (WithLp.toLp 2 fun _ ↦ x)) =
        fun x ↦ (1 / (2 * Real.pi)) * (1 : ℝ) + (1 / (4 * Real.pi)) * Real.cos x := by
      funext x; dsimp [S_h, fourierMollifier1D]; ring
    rw [hpt, intervalIntegral.integral_add
      ((by continuity : Continuous fun _ : ℝ ↦ (1 / (2 * Real.pi)) * (1 : ℝ)).intervalIntegrable
        0 (2 * Real.pi))
      ((by continuity : Continuous fun x : ℝ ↦ (1 / (4 * Real.pi)) * Real.cos x).intervalIntegrable
        0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_two_pi, intervalIntegral.integral_const]
    simp; field_simp [hpi_ne]
  have hρ_cont : Continuous
      (picMollifiedChargeDensity 1 S_h n₀ (fun A ↦ (ζ A).Q) (fun A ↦ (ζ A).ψStar)) := by
    have hfn : picMollifiedChargeDensity 1 S_h n₀ (fun A ↦ (ζ A).Q) (fun A ↦ (ζ A).ψStar) =
        fun q ↦ 1 * (((ζ 0).ψStar * S_h (q - (ζ 0).Q) + (ζ 1).ψStar * S_h (q - (ζ 1).Q)) -
          n₀ q) := by
      funext q; rw [picMollifiedChargeDensity_def, Fin.sum_univ_two]
    rw [hfn]
    exact continuous_const.mul (((continuous_const.mul
      (fourierMollifier1D_contDiff.continuous.comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul (fourierMollifier1D_contDiff.continuous.comp
        (continuous_id.sub continuous_const)))).sub continuous_const)
  have hφ_eq :
      φ = WithLp.toLp 2 ![-1 / (4 * Real.sqrt Real.pi), 1 / (4 * Real.sqrt Real.pi)] := by
    refine ((existsUnique_rieszVariationalPotential zero_lt_one
      (galerkinL2Functional G
        (picMollifiedChargeDensity 1 S_h n₀ (fun A ↦ (ζ A).Q) (fun A ↦ (ζ A).ψStar)))).unique
      (by simpa [φ, picMollifiedPotential_def] using rieszVariationalPotential_spec zero_lt_one _)
      (fun v ↦ ?_))
    rw [one_mul, galerkinL2Functional_apply G
      (fun u ↦ integrable_periodicBoxMeasure1D_of_continuous
        (hρ_cont.mul (G.eval_contDiff u).continuous)),
      integral_periodicBoxMeasure1D_eq Real.two_pi_pos]
    have hpt : (fun x : ℝ ↦
        picMollifiedChargeDensity 1 S_h n₀ (fun A ↦ (ζ A).Q) (fun A ↦ (ζ A).ψStar)
          (WithLp.toLp 2 fun _ ↦ x) * G.eval v (WithLp.toLp 2 fun _ ↦ x)) =
        fun x ↦ (1 / (4 * Real.pi * Real.sqrt Real.pi)) *
          ((-v.ofLp 0) * Real.sin x ^ 2 + v.ofLp 1 * Real.cos x ^ 2 +
            (v.ofLp 0 - v.ofLp 1) * (Real.sin x * Real.cos x)) := by
      funext x
      rw [picMollifiedChargeDensity_def]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, PICMarkerState.Q_mk,
        PICMarkerState.ψStar_mk, ζ, n₀, S_h, fourierMollifier1D, G,
        fourierGalerkinSubspace1D_eval_apply, fourierGalerkinEval1D, e₀, PiLp.sub_apply,
        PiLp.zero_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one, one_mul, neg_mul, sub_zero]
      have hcos_shift : Real.cos (x - Real.pi / 2) = Real.sin x := by
        rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
      rw [hcos_shift]; ring
    rw [hpt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((by continuity : Continuous fun x ↦
           (-v.ofLp 0) * Real.sin x ^ 2 + v.ofLp 1 * Real.cos x ^ 2).intervalIntegrable
             0 (2 * Real.pi))
        ((by continuity : Continuous fun x ↦
          (v.ofLp 0 - v.ofLp 1) * (Real.sin x * Real.cos x)).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_add
        ((by continuity : Continuous fun x ↦
          (-v.ofLp 0) * Real.sin x ^ 2).intervalIntegrable 0 (2 * Real.pi))
        ((by continuity : Continuous fun x ↦
          v.ofLp 1 * Real.cos x ^ 2).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sin_sq_two_pi, integral_cos_sq_two_pi,
      integral_sin_mul_cos_two_pi, PiLp.inner_apply, Fin.sum_univ_two]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc v.ofLp 0 * (-1 / (4 * Real.sqrt Real.pi)) + v.ofLp 1 * (1 / (4 * Real.sqrt Real.pi))
        = ((-v.ofLp 0 + v.ofLp 1) * (Real.sqrt Real.pi * Real.sqrt Real.pi)) /
            (4 * Real.pi * Real.sqrt Real.pi) := by rw [hsq]; field_simp [hpi_ne, hsqrt_ne]
      _ = 1 / (4 * Real.pi * Real.sqrt Real.pi) *
            (-v.ofLp 0 * Real.pi + v.ofLp 1 * Real.pi + (v.ofLp 0 - v.ofLp 1) * 0) := by
          rw [hsq]; ring
  have hgrad_at : ∀ x : ℝ,
      (potentialGrad (G.eval φ) (WithLp.toLp 2 fun _ ↦ x)).ofLp 0 =
        (-Real.cos x - Real.sin x) / (4 * Real.pi) := fun x ↦ by
    dsimp only [G]
    rw [fourierGalerkinSubspace1D_eval_apply, potentialGrad_fourierGalerkinEval1D, hφ_eq]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (-1 / (4 * Real.sqrt Real.pi) * Real.cos x -
            1 / (4 * Real.sqrt Real.pi) * Real.sin x) / Real.sqrt Real.pi
        = (-Real.cos x - Real.sin x) / (4 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by
          field_simp [hsqrt_ne]
      _ = (-Real.cos x - Real.sin x) / (4 * Real.pi) := by rw [hsq]
  have hpt_force : (-1 • potentialGrad (G.eval φ) (ζ 0).Q).ofLp 0 = 1 / (4 * Real.pi) := by
    have h0 : (ζ 0).Q = WithLp.toLp 2 (fun _ ↦ 0) := by ext i; fin_cases i; rfl
    rw [neg_one_smul, PiLp.neg_apply, h0, hgrad_at 0]; simp; ring
  have hmol_force :
      (picHamVecField (picMollifiedHamiltonian G 1 1 1 S_h n₀) ζ 0).P.ofLp 0 =
        1 / (16 * Real.pi) := by
    have hψ_ne : ∀ A : Fin 2, (ζ A).ψStar ≠ 0 := by
      intro A; fin_cases A <;> simp [ζ]
    have hn0_int : ∀ v : EuclideanSpace ℝ (Fin 2),
        Integrable (fun q ↦ n₀ q * G.eval v q) (periodicBoxMeasure1D (2 * Real.pi)) := fun _ ↦ by
      simpa only [n₀, zero_mul] using
        (integrable_periodicBoxMeasure1D_of_continuous
          (continuous_const : Continuous fun _ ↦ (0 : ℝ)))
    have heom := congr_fun (selfConsistentPICHamVecField_mollified_periodic1D Real.two_pi_pos G
      fourierGalerkinSubspace1D_periodic one_ne_zero zero_lt_one 1 fourierMollifier1D_contDiff
      fourierMollifier1D_periodic hn0_int hψ_ne) 0
    have hint_force : Integrable (fun q ↦ S_h (q - (ζ 0).Q) • potentialGrad (G.eval φ) q)
        (periodicBoxMeasure1D (2 * Real.pi)) :=
      integrable_periodicBoxMeasure1D_of_continuous
        ((fourierMollifier1D_contDiff.continuous.comp (continuous_id.sub continuous_const)).smul
          (continuous_potentialGrad (G.eval_contDiff φ)))
    rw [congr_arg (fun w : PICMarkerState 1 ↦ w.P.ofLp 0) heom,
      PICMarkerState.P_mk, swpicForceIntegral_def, neg_one_smul, PiLp.neg_apply,
      show (∫ q, S_h (q - (ζ 0).Q) • potentialGrad (G.eval (picMollifiedPotential G 1 1 S_h n₀ ζ)) q
        ∂periodicBoxMeasure1D (2 * Real.pi)).ofLp 0 =
        (EuclideanSpace.proj 0)
          (∫ q, S_h (q - (ζ 0).Q) • potentialGrad (G.eval φ) q
            ∂periodicBoxMeasure1D (2 * Real.pi)) from rfl,
      ← (EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm hint_force,
      integral_periodicBoxMeasure1D_eq Real.two_pi_pos]
    have hpt : (fun x : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) 0)
        (S_h (WithLp.toLp 2 (fun _ ↦ x) - (ζ 0).Q) •
          potentialGrad (G.eval φ) (WithLp.toLp 2 fun _ ↦ x))) =
        fun x ↦ (-1 / (8 * Real.pi ^ 2)) *
          (Real.cos x + Real.sin x + (1 / 2) * Real.cos x ^ 2 +
            (1 / 2) * (Real.sin x * Real.cos x)) := by
      funext x
      have hsub : WithLp.toLp 2 (fun _ : Fin 1 ↦ x) - (ζ 0).Q =
          WithLp.toLp 2 (fun _ ↦ x) := by
        ext i; fin_cases i; simp [ζ]
      change (S_h (WithLp.toLp 2 (fun _ ↦ x) - (ζ 0).Q) •
        potentialGrad (G.eval φ) (WithLp.toLp 2 fun _ ↦ x)).ofLp 0 = _
      rw [hsub, PiLp.smul_apply, smul_eq_mul, hgrad_at x]
      dsimp [S_h, fourierMollifier1D]; ring
    rw [hpt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((by continuity : Continuous fun x ↦
          Real.cos x + Real.sin x + (1 / 2) * Real.cos x ^ 2).intervalIntegrable
            0 (2 * Real.pi))
        ((by continuity : Continuous fun x ↦
          (1 / 2) * (Real.sin x * Real.cos x)).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_add
        ((by continuity : Continuous fun x ↦
          Real.cos x + Real.sin x).intervalIntegrable 0 (2 * Real.pi))
        ((by continuity : Continuous fun x ↦
          (1 / 2) * Real.cos x ^ 2).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_add
        (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))
        (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_two_pi, integral_sin_two_pi, integral_cos_sq_two_pi,
      integral_sin_mul_cos_two_pi]
    field_simp [hpi_ne]; ring
  refine ⟨hpos, hnorm, by simp [ζ], hmol_force, hpt_force, ?_⟩
  intro hvec_eq
  have hcoord := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hvec_eq
  rw [hmol_force, hpt_force] at hcoord
  have h1 : (0 : ℝ) < 1 / (16 * Real.pi) := by positivity
  have h2 : 1 / (16 * Real.pi) < 1 / (4 * Real.pi) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- **Non-vacuity benchmark for self-consistent monopole–dipole SWPIC**: on the concrete
periodic Fourier Galerkin space `fourierGalerkinSubspace1D` with $N_p = 2$ decorated particles
having nonzero spatial dipoles $p^*_a \ne 0$, momentum dipoles $q^*_a \ne 0$, and weights
$\psi^*_a \ne 0$, the self-consistent SWPIC Hamiltonian vector field is well-defined and
produces nonzero velocity $\dot{Q}_0$ and nonzero spatial-dipole evolution $\dot{p}^*_0$. -/
theorem exists_nontrivial_selfConsistent_swpic_periodic1D :
    ∃ (ζ : MultiParticleSWPhaseSpace 2 1),
      (ζ 0).pStar ≠ 0 ∧ (ζ 0).qStar ≠ 0 ∧ (ζ 0).ψStar ≠ 0 ∧
      (multiParticleSWHamVecField
        (swpicSelfConsistentHamiltonian fourierGalerkinSubspace1D 1 1 1
          fourierMollifier1D (fun _ ↦ 0)) ζ 0).Q ≠ 0 ∧
      (multiParticleSWHamVecField
        (swpicSelfConsistentHamiltonian fourierGalerkinSubspace1D 1 1 1
          fourierMollifier1D (fun _ ↦ 0)) ζ 0).pStar ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ζ : MultiParticleSWPhaseSpace 2 1 :=
    ![ReducedSWPhaseSpace.mk 0 e₀ (2 • e₀) e₀ 1,
      ReducedSWPhaseSpace.mk ((Real.pi / 2) • e₀) 0 0 (-e₀) (-1)]
  have hn0_int : ∀ v : EuclideanSpace ℝ (Fin 2),
      Integrable (fun q ↦ (0 : ℝ) * fourierGalerkinSubspace1D.eval v q)
        (periodicBoxMeasure1D (2 * Real.pi)) := fun _ ↦ by
    simpa only [zero_mul] using
      (integrable_periodicBoxMeasure1D_of_continuous
        (continuous_const : Continuous fun _ ↦ (0 : ℝ)))
  have heom := congr_fun (multiParticleSWHamVecField_swpic_periodic1D Real.two_pi_pos
    fourierGalerkinSubspace1D fourierGalerkinSubspace1D_periodic one_ne_zero zero_lt_one 1
    fourierMollifier1D_contDiff fourierMollifier1D_periodic hn0_int ζ) 0
  refine ⟨ζ, ?_, ?_, by simp [ζ], ?_, ?_⟩
  · intro h0; have := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) h0
    simp [ζ, e₀] at this
  · intro h0; have := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) h0
    simp [ζ, e₀] at this
  · intro h0
    have hQ := congr_arg (fun w : ReducedSWPhaseSpace 1 ↦ w.Q.ofLp 0) heom
    rw [h0] at hQ; simp [ζ, e₀] at hQ
  · intro h0
    have hpS := congr_arg (fun w : ReducedSWPhaseSpace 1 ↦ w.pStar.ofLp 0) heom
    rw [h0] at hpS; simp [ζ, e₀] at hpS

end Papers.arxiv_2605_21794

end
