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

public import Papers.arxiv_2605_21794.PeriodicStiffness
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Spatially Discretized Scovel–Weinstein Hamiltonian, Leapfrog Integrator, and Test-Particle Model

This module formalizes the spatially discretized Scovel–Weinstein Hamiltonian, semi-discrete
Hamilton equations, symplectic leapfrog time integrator, 3-cluster periodic cosine test-particle
benchmark, and root-mean-square electric-field amplitude diagnostic from Sections 5, 7.1, and 7.2
of Mandela B. Quashie, J. W. Burby, Andrew J. Christlieb, and Qi Tang, *A Structure-Preserving
Decorated Particle Method for the Vlasov-Poisson System* (`arXiv:2605.21794v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21794.periodicWrap`, `Papers.arxiv_2605_21794.swShiftLattice1D`,
  `Papers.arxiv_2605_21794.swDiscretePotential`,
  `Papers.arxiv_2605_21794.swDiscretePotential_swShiftLattice1D`,
  `Papers.arxiv_2605_21794.swDiscreteHamiltonian`,
  `Papers.arxiv_2605_21794.swDiscreteHamiltonian_swShiftLattice1D`,
  `Papers.arxiv_2605_21794.swDiscreteHamiltonian_p1_eq_stiffnessQuad`,
  `Papers.arxiv_2605_21794.swNonNodalCell`, `Papers.arxiv_2605_21794.isOpen_swNonNodalCell`,
  `Papers.arxiv_2605_21794.differentiableAt_swDiscreteHamiltonian`,
  `Papers.arxiv_2605_21794.multiParticleSWHamVecField_swDiscreteHamiltonian`,
  `Papers.arxiv_2605_21794.swDiscreteHamiltonian_and_ψStar_conserved`: periodic torus modulo-$L$
  reduction, spatially discretized Scovel–Weinstein Hamiltonian $H_h$ for arbitrary degree
  $k \ge 1$, lattice-shift invariance on $\mathbb{T} = \mathbb{R}/L\mathbb{Z}$, semi-discrete
  Hamilton equations, and conservation of $H_h$ and $\psi_a^{\ast}$.
* `Papers.arxiv_2605_21794.swDriftStep`, `Papers.arxiv_2605_21794.swKickStep`,
  `Papers.arxiv_2605_21794.swLeapfrogStep`,
  `Papers.arxiv_2605_21794.swLeapfrogStep_swShiftLattice1D`,
  `Papers.arxiv_2605_21794.swLeapfrogStep_ψStar`,
  `Papers.arxiv_2605_21794.swLeapfrogStep_time_reversible`,
  `Papers.arxiv_2605_21794.swPhaseSplitEquiv`, `Papers.arxiv_2605_21794.swPhaseMeasure`,
  `Papers.arxiv_2605_21794.measurePreserving_swLeapfrogStep`: kick–drift–kick splitting leapfrog
  integrator preserving lattice periodicity, weights $\psi_a^{\ast}$, exact time-reversibility, and
  Liouville volume.
* `Papers.arxiv_2605_21794.periodicCosinePotential`,
  `Papers.arxiv_2605_21794.testParticleSWHamiltonian`,
  `Papers.arxiv_2605_21794.finrank_testParticlePhaseSpace`,
  `Papers.arxiv_2605_21794.multiParticleSWHamVecField_testParticle`,
  `Papers.arxiv_2605_21794.testParticleSWHamiltonian_conserved`,
  `Papers.arxiv_2605_21794.electricFieldAmplitude`,
  `Papers.arxiv_2605_21794.electricFieldAmplitude_sq_mul_half_L`: 3-cluster 15-DOF periodic
  cosine test-particle model and RMS electric-field amplitude diagnostic $E_{\mathrm{amp}}$.

## Source correspondence

* `main.tex`, lines 550–600: spatially discretized Scovel–Weinstein Hamiltonian, semi-discrete
  Hamilton equations, and leapfrog time integrator.
* `main.tex`, lines 610–656 and lines 895–900: 3-cluster periodic
  test-particle benchmark and RMS electric-field amplitude.

## Formalization notes

None in this module (see `Papers/arxiv_2605_21794/PeriodicStiffness.lean` and
`Papers/arxiv_2605_21794/README.md` for the background-neutralized load discussion in Section 5).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology ContDiff Matrix

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Spatially Discretized Hamiltonian and Semi-Discrete Hamilton Equations -/

/-- Periodic reduction $q \bmod L := q - \lfloor q / L \rfloor L$ mapping $\mathbb{R}$ into
$[0, L)$. -/
@[expose] def periodicWrap (L q : ℝ) : ℝ := q - ⌊q / L⌋ * L

lemma periodicWrap_def (L q : ℝ) : periodicWrap L q = q - ⌊q / L⌋ * L := rfl

lemma periodicWrap_mem_Ico {L : ℝ} (hL : 0 < L) (q : ℝ) : periodicWrap L q ∈ Ico 0 L := by
  rw [periodicWrap_def]
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (q / L)) hL.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (q / L)) hL
  rw [div_mul_cancel₀ _ hL.ne'] at h1 h2
  exact ⟨by linarith, by linarith⟩

lemma periodicWrap_eq_self {L q : ℝ} (hL : 0 < L) (hq : q ∈ Ico 0 L) :
    periodicWrap L q = q := by
  have hfl : (⌊q / L⌋ : ℤ) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hq.1 hL.le, (div_lt_one hL).mpr hq.2⟩
  simp [periodicWrap_def, hfl]

lemma periodicWrap_add_int_mul {L : ℝ} (hL : 0 < L) (q : ℝ) (m : ℤ) :
    periodicWrap L (q + m * L) = periodicWrap L q := by
  rw [periodicWrap_def, periodicWrap_def]
  have harg : (q + m * L) / L = q / L + m := by field_simp [hL.ne']
  rw [harg, Int.floor_add_intCast]
  push_cast; ring

/-- Lattice shift translating particle $a$'s 1D spatial coordinate by an integer multiple $m_a L$ of
the torus period $L$. -/
def swShiftLattice1D (L : ℝ) {N_p : ℕ} (m : Fin N_p → ℤ)
    (ζ : MultiParticleSWPhaseSpace N_p 1) : MultiParticleSWPhaseSpace N_p 1 :=
  fun a ↦ ReducedSWPhaseSpace.mk ((ζ a).Q + (m a * L) • EuclideanSpace.single 0 1)
    (ζ a).P (ζ a).qStar (ζ a).pStar (ζ a).ψStar

@[simp]
lemma swShiftLattice1D_Q_ofLp {L : ℝ} {N_p : ℕ} (m : Fin N_p → ℤ)
    (ζ : MultiParticleSWPhaseSpace N_p 1) (a : Fin N_p) :
    (swShiftLattice1D L m ζ a).Q.ofLp 0 = (ζ a).Q.ofLp 0 + m a * L := by
  simp [swShiftLattice1D]

private lemma cgMultiParticleApprox_congr {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} {Q₁ Q₂ : Fin N_p → ℝ} (hQ₁ : ∀ a, Q₁ a ∈ Ico 0 L)
    (hnode₁ : ∀ a, ¬ M.IsMeshNode (Q₁ a)) (hQ₂ : ∀ a, Q₂ a ∈ Ico 0 L)
    (hnode₂ : ∀ a, ¬ M.IsMeshNode (Q₂ a)) {ψStar₁ ψStar₂ pStar₁ pStar₂ : Fin N_p → ℝ}
    (hQeq : Q₁ = Q₂) (hψeq : ψStar₁ = ψStar₂) (hpeq : pStar₁ = pStar₂) :
    cgMultiParticleApprox M k Q₁ hQ₁ hnode₁ ψStar₁ pStar₁ =
      cgMultiParticleApprox M k Q₂ hQ₂ hnode₂ ψStar₂ pStar₂ := by
  subst hQeq hψeq hpeq; rfl

private def cgPotentialOfCoords {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (Q ψStar pStar : Fin N_p → ℝ) : ℝ → ℝ := by
  classical
  let qMod : Fin N_p → ℝ := fun a ↦ periodicWrap L (Q a)
  exact if hnode : ∀ a, ¬ M.IsMeshNode (qMod a) then
    cgMultiParticleApprox M k qMod (fun a ↦ periodicWrap_mem_Ico M.pos_L (Q a)) hnode ψStar pStar
  else 0

/-- Totalized discrete CG electrostatic potential $\varphi_h(\bm{\zeta}) \in V_h^{(k)}$ on
`MultiParticleSWPhaseSpace N_p 1`: reduces each real particle position modulo $L$ into $[0, L)$,
coincides with `cgMultiParticleApprox` whenever every wrapped position `periodicWrap L (Q_a)` is
non-nodal, and vanishes on the null nodal hyperplanes. -/
def swDiscretePotential {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (ζ : MultiParticleSWPhaseSpace N_p 1) : ℝ → ℝ :=
  cgPotentialOfCoords M k (fun a ↦ (ζ a).Q.ofLp 0) (fun a ↦ (ζ a).ψStar)
    (fun a ↦ (ζ a).pStar.ofLp 0)

/-- Every discrete potential `swDiscretePotential M k ζ` is $L$-periodic in space
$q \in \mathbb{R}$. -/
theorem swDiscretePotential_periodic {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (ζ : MultiParticleSWPhaseSpace N_p 1) : Function.Periodic (swDiscretePotential M k ζ) L := by
  dsimp only [swDiscretePotential, cgPotentialOfCoords]
  split_ifs with hnode
  · have hmem := mem_periodicCGSpace_iff.mp
      (cgMultiParticleApprox_mem M k (fun a ↦ periodicWrap L ((ζ a).Q.ofLp 0))
        (fun a ↦ periodicWrap_mem_Ico M.pos_L ((ζ a).Q.ofLp 0)) hnode
        (fun a ↦ (ζ a).ψStar) (fun a ↦ (ζ a).pStar.ofLp 0))
    exact (mem_periodicLagrangeSpace_iff.mp hmem.1).2.1
  · intro _; rfl

/-- Unfolding of `swDiscretePotential` at non-nodal particle positions in $[0, L)$. -/
theorem swDiscretePotential_eq_cgMultiParticleApprox {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {N_p : ℕ} (ζ : MultiParticleSWPhaseSpace N_p 1)
    (hQ : ∀ a, (ζ a).Q.ofLp 0 ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode ((ζ a).Q.ofLp 0)) :
    swDiscretePotential M k ζ =
      cgMultiParticleApprox M k (fun a ↦ (ζ a).Q.ofLp 0) hQ hnode
        (fun a ↦ (ζ a).ψStar) (fun a ↦ (ζ a).pStar.ofLp 0) := by
  classical
  have hwrap : (fun a ↦ periodicWrap L ((ζ a).Q.ofLp 0)) = fun a ↦ (ζ a).Q.ofLp 0 :=
    funext fun a ↦ periodicWrap_eq_self M.pos_L (hQ a)
  dsimp only [swDiscretePotential, cgPotentialOfCoords]
  split_ifs with hnode'
  · exact cgMultiParticleApprox_congr M k _ hnode' hQ hnode hwrap rfl rfl
  · exact absurd (fun a ↦ by simpa only [congr_fun hwrap a] using hnode a) hnode'

/-- Unfolding of `swDiscretePotential` for arbitrary real coordinates $(Q_a) \in \mathbb{R}^{N_p}$
whose modulo-$L$ wrapped torus representatives are non-nodal. -/
theorem swDiscretePotential_eq_cgMultiParticleApprox_wrap {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {N_p : ℕ} (ζ : MultiParticleSWPhaseSpace N_p 1)
    (hnode : ∀ a, ¬ M.IsMeshNode (periodicWrap L ((ζ a).Q.ofLp 0))) :
    swDiscretePotential M k ζ =
      cgMultiParticleApprox M k (fun a ↦ periodicWrap L ((ζ a).Q.ofLp 0))
        (fun a ↦ periodicWrap_mem_Ico M.pos_L ((ζ a).Q.ofLp 0)) hnode
        (fun a ↦ (ζ a).ψStar) (fun a ↦ (ζ a).pStar.ofLp 0) := by
  classical
  dsimp only [swDiscretePotential, cgPotentialOfCoords]
  exact dite_eq_left_of_eq_true (eq_true hnode)

/-- Exact $L\mathbb{Z}$-periodicity of `swDiscretePotential` in particle positions on
$\mathbb{T} = \mathbb{R}/L\mathbb{Z}$. -/
@[simp]
theorem swDiscretePotential_swShiftLattice1D {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (m : Fin N_p → ℤ) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swDiscretePotential M k (swShiftLattice1D L m ζ) = swDiscretePotential M k ζ := by
  classical
  have hwrap : (fun a ↦ periodicWrap L ((swShiftLattice1D L m ζ a).Q.ofLp 0)) =
      fun a ↦ periodicWrap L ((ζ a).Q.ofLp 0) :=
    funext fun a ↦ by
      rw [swShiftLattice1D_Q_ofLp, periodicWrap_add_int_mul M.pos_L]
  dsimp only [swDiscretePotential, cgPotentialOfCoords]
  split_ifs with h1 h2 h2
  · exact cgMultiParticleApprox_congr M k _ h1 _ h2 hwrap rfl rfl
  · exact absurd (fun a ↦ by simpa only [← congr_fun hwrap a] using h1 a) h2
  · exact absurd (fun a ↦ by simpa only [congr_fun hwrap a] using h2 a) h1
  · rfl

private lemma swDiscretePotential_congr {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    {ζ₁ ζ₂ : MultiParticleSWPhaseSpace N_p 1}
    (hQ : ∀ a, (ζ₁ a).Q = (ζ₂ a).Q) (hp : ∀ a, (ζ₁ a).pStar = (ζ₂ a).pStar)
    (hψ : ∀ a, (ζ₁ a).ψStar = (ζ₂ a).ψStar) :
    swDiscretePotential M k ζ₁ = swDiscretePotential M k ζ₂ := by
  dsimp only [swDiscretePotential]
  rw [show (fun a ↦ (ζ₁ a).Q.ofLp 0) = (fun a ↦ (ζ₂ a).Q.ofLp 0) from funext fun a ↦ by rw [hQ a],
    show (fun a ↦ (ζ₁ a).ψStar) = (fun a ↦ (ζ₂ a).ψStar) from funext hψ,
    show (fun a ↦ (ζ₁ a).pStar.ofLp 0) = (fun a ↦ (ζ₂ a).pStar.ofLp 0) from
      funext fun a ↦ by rw [hp a]]

/-- Spatially discretized Scovel–Weinstein Hamiltonian $H_h$ on `MultiParticleSWPhaseSpace N_p 1`:
$$H_h(\widetilde{\bm{\zeta}}) =
  \sum_{a=1}^{N_p}\left(\frac{\psi_a^{\ast}}{2m} P_a^2 + \frac{1}{m} q_a^{\ast} P_a\right) +
  \frac{1}{2}\int_0^L \bigl(\varphi_h'(q)\bigr)^2\,dq.$$ -/
def swDiscreteHamiltonian {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (m : ℝ)
    {N_p : ℕ} (ζ : MultiParticleSWPhaseSpace N_p 1) : ℝ :=
  (∑ a : Fin N_p,
    (((ζ a).ψStar / (2 * m)) * ((ζ a).P.ofLp 0) ^ 2 +
      (1 / m) * (ζ a).qStar.ofLp 0 * (ζ a).P.ofLp 0)) +
    (1 / 2) * dirichletForm L (swDiscretePotential M k ζ) (swDiscretePotential M k ζ)

/-- Exact $L\mathbb{Z}$-periodicity of `swDiscreteHamiltonian` in particle positions on
$\mathbb{T} = \mathbb{R}/L\mathbb{Z}$. -/
@[simp]
theorem swDiscreteHamiltonian_swShiftLattice1D {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    (m : ℝ) {N_p : ℕ} (m_shift : Fin N_p → ℤ) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swDiscreteHamiltonian M k m (swShiftLattice1D L m_shift ζ) =
      swDiscreteHamiltonian M k m ζ := by
  dsimp only [swDiscreteHamiltonian]
  rw [swDiscretePotential_swShiftLattice1D]
  rfl

/-- Definitional unfolding of `swDiscreteHamiltonian`. -/
theorem swDiscreteHamiltonian_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) (m : ℝ)
    {N_p : ℕ} (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swDiscreteHamiltonian M k m ζ =
      (∑ a : Fin N_p,
        (((ζ a).ψStar / (2 * m)) * ((ζ a).P.ofLp 0) ^ 2 +
          (1 / m) * (ζ a).qStar.ofLp 0 * (ζ a).P.ofLp 0)) +
        (1 / 2) * dirichletForm L (swDiscretePotential M k ζ) (swDiscretePotential M k ζ) := by rfl

/-- For $P_1$ elements ($k = 1$) with nodal potential vector $\Phi$, the electrostatic energy
term in `swDiscreteHamiltonian` equals $\frac{1}{2}\Phi^{\mathrm{T}} A\Phi$. -/
theorem swDiscreteHamiltonian_p1_eq_stiffnessQuad {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (m : ℝ)
    {N_p : ℕ} (ζ : MultiParticleSWPhaseSpace N_p 1)
    (Φ : Fin N → ℝ) (hΦ : p1NodalSynthesis M Φ = swDiscretePotential M 1 ζ) :
    swDiscreteHamiltonian M 1 m ζ =
      (∑ a : Fin N_p,
        (((ζ a).ψStar / (2 * m)) * ((ζ a).P.ofLp 0) ^ 2 +
          (1 / m) * (ζ a).qStar.ofLp 0 * (ζ a).P.ofLp 0)) +
      (1 / 2) * dotProduct Φ (periodicStiffnessMatrix M *ᵥ Φ) := by
  dsimp only [swDiscreteHamiltonian]; rw [← hΦ, periodicStiffnessMatrix_quadForm]

/-- Open cell $U(\bm{i}_0) \subset \mathcal{P}_2^{N_p}(d=1)$ on which every particle $a$ lies
strictly inside open mesh element $(q_{i_{0,a}}, q_{i_{0,a}+1})$. -/
def swNonNodalCell {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (i₀ : Fin N_p → Fin N) : Set (MultiParticleSWPhaseSpace N_p 1) :=
  {ζ : MultiParticleSWPhaseSpace N_p 1 | ∀ a : Fin N_p, (ζ a).Q.ofLp 0 ∈ M.elemIoo (i₀ a)}

/-- Membership characterization for `swNonNodalCell`. -/
@[simp]
theorem mem_swNonNodalCell_iff {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (i₀ : Fin N_p → Fin N) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    ζ ∈ swNonNodalCell M i₀ ↔ ∀ a : Fin N_p, (ζ a).Q.ofLp 0 ∈ M.elemIoo (i₀ a) := by rfl

/-- Openness of each non-nodal cell $U(\bm{i}_0)$ in $\mathcal{P}_2^{N_p}(d=1)$. -/
theorem isOpen_swNonNodalCell {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (i₀ : Fin N_p → Fin N) : IsOpen (swNonNodalCell M i₀) := by
  rw [show swNonNodalCell M i₀ =
      ⋂ a : Fin N_p, (fun ζ : MultiParticleSWPhaseSpace N_p 1 ↦ (ζ a).Q.ofLp 0) ⁻¹'
        M.elemIoo (i₀ a) by ext ζ; simp [swNonNodalCell]]
  refine isOpen_iInter_of_finite fun a ↦ ?_; rw [M.elemIoo_def]
  exact isOpen_Ioo.preimage ((EuclideanSpace.proj 0).continuous.comp
    (continuous_fst.comp (continuous_fst.comp (continuous_apply a))))

private lemma swNonNodalCell_mem_Ico_and_not_isMeshNode {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    {N_p : ℕ} {i₀ : Fin N_p → Fin N} {ζ : MultiParticleSWPhaseSpace N_p 1}
    (hζ : ζ ∈ swNonNodalCell M i₀) :
    (∀ a, (ζ a).Q.ofLp 0 ∈ Ico 0 L) ∧ (∀ a, ¬ M.IsMeshNode ((ζ a).Q.ofLp 0)) := by
  have hQ : ∀ a, (ζ a).Q.ofLp 0 ∈ Ico 0 L := fun a ↦ by
    have hmem := hζ a; rw [M.elemIoo_def] at hmem
    exact ⟨(M.nodes_nonneg (i₀ a).castSucc).trans hmem.1.le,
      hmem.2.trans_le (M.nodes_le_L (i₀ a).succ)⟩
  exact ⟨hQ, fun a ↦ (M.not_isMeshNode_iff_existsUnique_elemIoo (hQ a)).mpr
    ⟨i₀ a, hζ a, fun i' hi' ↦ by
      by_contra hne; exact Set.disjoint_left.mp (M.disjoint_elemIoo hne) hi' (hζ a)⟩⟩

private lemma reducedSWPhaseSpace1_ext {x y : ReducedSWPhaseSpace 1}
    (hQ : x.Q = y.Q) (hP : x.P = y.P) (hq : x.qStar = y.qStar)
    (hp : x.pStar = y.pStar) (hψ : x.ψStar = y.ψStar) : x = y :=
  Prod.ext (Prod.ext hQ hP) (Prod.ext hq (Prod.ext hp hψ))

private lemma zero_eq_mk : (0 : ReducedSWPhaseSpace 1) = ReducedSWPhaseSpace.mk 0 0 0 0 0 := rfl
private lemma inlQ1_eq_mk (w : EuclideanSpace ℝ (Fin 1)) :
    ReducedSWPhaseSpace.inlQ 1 w = ReducedSWPhaseSpace.mk w 0 0 0 0 := rfl
private lemma inlP1_eq_mk (w : EuclideanSpace ℝ (Fin 1)) :
    ReducedSWPhaseSpace.inlP 1 w = ReducedSWPhaseSpace.mk 0 w 0 0 0 := rfl
private lemma inlqStar1_eq_mk (w : EuclideanSpace ℝ (Fin 1)) :
    ReducedSWPhaseSpace.inlqStar 1 w = ReducedSWPhaseSpace.mk 0 0 w 0 0 := rfl
private lemma inlpStar1_eq_mk (w : EuclideanSpace ℝ (Fin 1)) :
    ReducedSWPhaseSpace.inlpStar 1 w = ReducedSWPhaseSpace.mk 0 0 0 w 0 := rfl

private lemma gradQ1_eq (f : ReducedSWPhaseSpace 1 → ℝ) (ζ : ReducedSWPhaseSpace 1) :
    ReducedSWPhaseSpace.gradQ f ζ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
      ((fderiv ℝ f ζ).comp (ReducedSWPhaseSpace.inlQ 1)) := rfl
private lemma gradP1_eq (f : ReducedSWPhaseSpace 1 → ℝ) (ζ : ReducedSWPhaseSpace 1) :
    ReducedSWPhaseSpace.gradP f ζ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
      ((fderiv ℝ f ζ).comp (ReducedSWPhaseSpace.inlP 1)) := rfl
private lemma gradQStar1_eq (f : ReducedSWPhaseSpace 1 → ℝ) (ζ : ReducedSWPhaseSpace 1) :
    ReducedSWPhaseSpace.gradQStar f ζ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
      ((fderiv ℝ f ζ).comp (ReducedSWPhaseSpace.inlqStar 1)) := rfl
private lemma gradPStar1_eq (f : ReducedSWPhaseSpace 1 → ℝ) (ζ : ReducedSWPhaseSpace 1) :
    ReducedSWPhaseSpace.gradPStar f ζ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
      ((fderiv ℝ f ζ).comp (ReducedSWPhaseSpace.inlpStar 1)) := rfl

private def projQ1D {N_p : ℕ} (a : Fin N_p) : MultiParticleSWPhaseSpace N_p 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj a)))
private def projP1D {N_p : ℕ} (a : Fin N_p) : MultiParticleSWPhaseSpace N_p 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj a)))
private def projqS1D {N_p : ℕ} (a : Fin N_p) : MultiParticleSWPhaseSpace N_p 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj a)))
private def projpS1D {N_p : ℕ} (a : Fin N_p) : MultiParticleSWPhaseSpace N_p 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.proj a))))
private def projψS1D {N_p : ℕ} (a : Fin N_p) : MultiParticleSWPhaseSpace N_p 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj a)))

private lemma projQ1D_apply {N_p : ℕ} (a : Fin N_p) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    projQ1D a ζ = (ζ a).Q.ofLp 0 := rfl
private lemma projP1D_apply {N_p : ℕ} (a : Fin N_p) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    projP1D a ζ = (ζ a).P.ofLp 0 := rfl
private lemma projqS1D_apply {N_p : ℕ} (a : Fin N_p) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    projqS1D a ζ = (ζ a).qStar.ofLp 0 := rfl
private lemma projpS1D_apply {N_p : ℕ} (a : Fin N_p) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    projpS1D a ζ = (ζ a).pStar.ofLp 0 := rfl
private lemma projψS1D_apply {N_p : ℕ} (a : Fin N_p) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    projψS1D a ζ = (ζ a).ψStar := rfl

private lemma poly_eval_comp_hasFDerivAt {N_p : ℕ} (P : Polynomial ℝ) (a : Fin N_p)
    (ζ : MultiParticleSWPhaseSpace N_p 1) :
    HasFDerivAt (fun η ↦ P.eval (projQ1D a η))
      ((P.derivative.eval (projQ1D a ζ)) • projQ1D a) ζ :=
  (P.hasDerivAt (projQ1D a ζ)).comp_hasFDerivAt ζ (projQ1D a).hasFDerivAt

private def cellRHSFunctional {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (i₀ : Fin N_p → Fin N) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    Module.Dual ℝ (periodicCGSpace M k) where
  toFun v := ∑ a : Fin N_p,
    (projψS1D a ζ *
        (elemPoly M k v.1 (mem_periodicCGSpace_iff.mp v.2).1 (i₀ a)).eval (projQ1D a ζ) -
      projpS1D a ζ *
        (elemPoly M k v.1 (mem_periodicCGSpace_iff.mp v.2).1 (i₀ a)).derivative.eval (projQ1D a ζ))
  map_add' v₁ v₂ := by
    have hv₁ := (mem_periodicCGSpace_iff.mp v₁.2).1; have hv₂ := (mem_periodicCGSpace_iff.mp v₂.2).1
    simp only [Submodule.coe_add, elemPoly_add M k hv₁ hv₂, Polynomial.derivative_add,
      Polynomial.eval_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  map_smul' c v := by
    have hv := (mem_periodicCGSpace_iff.mp v.2).1
    simp only [SetLike.val_smul, elemPoly_smul M k c hv, Polynomial.derivative_smul,
      Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma cellRHSFunctional_eq_sum_dualBasis {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (i₀ : Fin N_p → Fin N) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    cellRHSFunctional M k i₀ ζ =
      ∑ μ, (cellRHSFunctional M k i₀ ζ (Module.finBasis ℝ (periodicCGSpace M k) μ)) •
        (Module.finBasis ℝ (periodicCGSpace M k)).dualBasis μ := by
  ext v; conv_lhs => rw [← (Module.finBasis ℝ (periodicCGSpace M k)).sum_repr v, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.dualBasis_apply, map_smul]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

private lemma swDiscretePotential_eq_cellRiesz_on_cell {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {N_p : ℕ} {i₀ : Fin N_p → Fin N} {ζ : MultiParticleSWPhaseSpace N_p 1}
    (hζ : ζ ∈ swNonNodalCell M i₀) :
    swDiscretePotential M k ζ = (dirichletRieszEquiv M k (cellRHSFunctional M k i₀ ζ)).1 := by
  obtain ⟨hQ, hnode⟩ := swNonNodalCell_mem_Ico_and_not_isMeshNode M hζ
  rw [swDiscretePotential_eq_cgMultiParticleApprox M k ζ hQ hnode]
  obtain ⟨hmem, hvar⟩ := (isCGMultiParticleSol_def M k _ _ _ _).mp
    (isCGMultiParticleSol_cgMultiParticleApprox M k
      (fun a ↦ (ζ a).Q.ofLp 0) hQ hnode (fun a ↦ (ζ a).ψStar) (fun a ↦ (ζ a).pStar.ofLp 0))
  exact congrArg Subtype.val (eq_dirichletRieszEquiv_of_forall M k (cellRHSFunctional M k i₀ ζ)
    (u := ⟨_, hmem⟩) fun v ↦ by
      rw [dirichletForm_def, hvar v.1 v.2]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hv := (mem_periodicCGSpace_iff.mp v.2).1
      rw [← eval_elemPoly_eq_on_elemIcc M k v.1 hv (i₀ a)
          (M.elemIoo_subset_elemIcc (i₀ a) (hζ a)),
        deriv_eq_of_mem_elemIoo M k hv (i₀ a) (hζ a),
        projψS1D_apply, projQ1D_apply, projpS1D_apply])

private def cellFieldEnergy {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (i₀ : Fin N_p → Fin N) (ζ : MultiParticleSWPhaseSpace N_p 1) : ℝ :=
  (1 / 2) * dirichletForm L
    (dirichletRieszEquiv M k (cellRHSFunctional M k i₀ ζ)).1
    (dirichletRieszEquiv M k (cellRHSFunctional M k i₀ ζ)).1

private def cellRHSComponentCLM {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (i₀ : Fin N_p → Fin N) (v : periodicCGSpace M k)
    (ζ : MultiParticleSWPhaseSpace N_p 1) :
    MultiParticleSWPhaseSpace N_p 1 →L[ℝ] ℝ :=
  let hv := (mem_periodicCGSpace_iff.mp v.2).1
  ∑ a : Fin N_p,
    (((elemPoly M k v.1 hv (i₀ a)).eval (projQ1D a ζ)) • projψS1D a +
      (projψS1D a ζ * (elemPoly M k v.1 hv (i₀ a)).derivative.eval (projQ1D a ζ) -
        projpS1D a ζ *
          (elemPoly M k v.1 hv (i₀ a)).derivative.derivative.eval (projQ1D a ζ)) • projQ1D a -
      ((elemPoly M k v.1 hv (i₀ a)).derivative.eval (projQ1D a ζ)) • projpS1D a)

private lemma cellRHSComponentCLM_linear {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (i₀ : Fin N_p → Fin N) (ζ w : MultiParticleSWPhaseSpace N_p 1) :
    (∀ u v : periodicCGSpace M k,
      cellRHSComponentCLM M k i₀ (u + v) ζ w =
        cellRHSComponentCLM M k i₀ u ζ w + cellRHSComponentCLM M k i₀ v ζ w) ∧
    (∀ (c : ℝ) (v : periodicCGSpace M k),
      cellRHSComponentCLM M k i₀ (c • v) ζ w = c * cellRHSComponentCLM M k i₀ v ζ w) := by
  refine ⟨fun u v ↦ ?_, fun c v ↦ ?_⟩
  · have hu := (mem_periodicCGSpace_iff.mp u.2).1; have hv := (mem_periodicCGSpace_iff.mp v.2).1
    dsimp only [cellRHSComponentCLM]
    simp only [Submodule.coe_add, elemPoly_add M k hu hv, Polynomial.derivative_add,
      Polynomial.eval_add, sum_apply, sub_apply, add_apply, smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · have hv := (mem_periodicCGSpace_iff.mp v.2).1; dsimp only [cellRHSComponentCLM]
    simp only [SetLike.val_smul, elemPoly_smul M k c hv, Polynomial.derivative_smul,
      Polynomial.eval_smul, sum_apply, sub_apply, add_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma cellRHSComponentCLM_sum {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (i₀ : Fin N_p → Fin N) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → periodicCGSpace M k) (ζ w : MultiParticleSWPhaseSpace N_p 1) :
    cellRHSComponentCLM M k i₀ (∑ μ ∈ s, c μ • v μ) ζ w =
      ∑ μ ∈ s, c μ * cellRHSComponentCLM M k i₀ (v μ) ζ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (cellRHSComponentCLM_linear M k i₀ ζ w).2 0 0
  | insert μ s hμ ih =>
    rw [Finset.sum_insert hμ, (cellRHSComponentCLM_linear M k i₀ ζ w).1,
      (cellRHSComponentCLM_linear M k i₀ ζ w).2, ih, Finset.sum_insert hμ]

private lemma hasFDerivAt_cellRHSComponent {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (i₀ : Fin N_p → Fin N) (v : periodicCGSpace M k)
    (ζ : MultiParticleSWPhaseSpace N_p 1) :
    HasFDerivAt (fun η ↦ cellRHSFunctional M k i₀ η v)
      (cellRHSComponentCLM M k i₀ v ζ) ζ := by
  let P := fun a ↦ elemPoly M k v.1 (mem_periodicCGSpace_iff.mp v.2).1 (i₀ a)
  have hterm : ∀ a : Fin N_p, HasFDerivAt
      (fun η ↦ projψS1D a η * (P a).eval (projQ1D a η) -
        projpS1D a η * (P a).derivative.eval (projQ1D a η))
      ((projψS1D a ζ) • ((P a).derivative.eval (projQ1D a ζ) • projQ1D a) +
        ((P a).eval (projQ1D a ζ)) • projψS1D a -
        ((projpS1D a ζ) • ((P a).derivative.derivative.eval (projQ1D a ζ) • projQ1D a) +
          ((P a).derivative.eval (projQ1D a ζ)) • projpS1D a)) ζ := fun a ↦
    ((projψS1D a).hasFDerivAt.mul (poly_eval_comp_hasFDerivAt (P a) a ζ)).sub
      ((projpS1D a).hasFDerivAt.mul (poly_eval_comp_hasFDerivAt (P a).derivative a ζ))
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun a _ ↦ hterm a
  rw [show (fun η ↦ cellRHSFunctional M k i₀ η v) =
      ∑ a : Fin N_p, fun η ↦
        projψS1D a η * (P a).eval (projQ1D a η) -
          projpS1D a η * (P a).derivative.eval (projQ1D a η)
    by ext η; simp [cellRHSFunctional, P, Finset.sum_apply]]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  dsimp only [cellRHSComponentCLM, P]
  simp only [sum_apply, sub_apply, add_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private def cellFieldEnergyDerivCLM {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (i₀ : Fin N_p → Fin N) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    MultiParticleSWPhaseSpace N_p 1 →L[ℝ] ℝ :=
  let u := (dirichletRieszEquiv M k (cellRHSFunctional M k i₀ ζ)).1
  ∑ a : Fin N_p,
    ((u (projQ1D a ζ)) • projψS1D a +
      (projψS1D a ζ * deriv u (projQ1D a ζ) -
        projpS1D a ζ * deriv (deriv u) (projQ1D a ζ)) • projQ1D a -
      (deriv u (projQ1D a ζ)) • projpS1D a)

private lemma hasFDerivAt_cellFieldEnergy {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} {i₀ : Fin N_p → Fin N} {ζ : MultiParticleSWPhaseSpace N_p 1}
    (hζ : ζ ∈ swNonNodalCell M i₀) :
    HasFDerivAt (cellFieldEnergy M k i₀) (cellFieldEnergyDerivCLM M k i₀ ζ) ζ := by
  classical
  let bV := Module.finBasis ℝ (periodicCGSpace M k); let εV := bV.dualBasis
  let R := dirichletRieszEquiv M k
  let G : _ → _ → ℝ := fun μ ν ↦ dirichletForm L (R (εV μ)).1 (R (εV ν)).1
  have hR_sum : ∀ η, R (cellRHSFunctional M k i₀ η) =
      ∑ μ, (cellRHSFunctional M k i₀ η (bV μ)) • R (εV μ) := fun η ↦ by
    conv_lhs => rw [cellRHSFunctional_eq_sum_dualBasis M k i₀ η, map_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ map_smul R (cellRHSFunctional M k i₀ η (bV μ)) (εV μ)
  have hE_eq : cellFieldEnergy M k i₀ =
      fun η ↦ (1 / 2) * ∑ μ, ∑ ν,
        (cellRHSFunctional M k i₀ η (bV μ)) * (cellRHSFunctional M k i₀ η (bV ν)) * G μ ν := by
    ext η; dsimp only [cellFieldEnergy]; congr 1
    rw [← dirichletBilinForm_apply M k (R (cellRHSFunctional M k i₀ η))
      (R (cellRHSFunctional M k i₀ η)), hR_sum η]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      dirichletBilinForm_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by dsimp only [G]; ring
  rw [hE_eq]
  have hsum_deriv : HasFDerivAt
      (∑ μ, ∑ ν, fun η : MultiParticleSWPhaseSpace N_p 1 ↦
        (cellRHSFunctional M k i₀ η (bV μ)) * (cellRHSFunctional M k i₀ η (bV ν)) * G μ ν)
      (∑ μ, ∑ ν,
        ((cellRHSFunctional M k i₀ ζ (bV ν) * G μ ν) • cellRHSComponentCLM M k i₀ (bV μ) ζ +
          (cellRHSFunctional M k i₀ ζ (bV μ) * G μ ν) •
            cellRHSComponentCLM M k i₀ (bV ν) ζ)) ζ := by
    refine HasFDerivAt.sum fun μ _ ↦ HasFDerivAt.sum fun ν _ ↦ ?_
    refine (((hasFDerivAt_cellRHSComponent M k i₀ (bV μ) ζ).mul
      (hasFDerivAt_cellRHSComponent M k i₀ (bV ν) ζ)).mul_const (G μ ν)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [smul_apply, add_apply, smul_eq_mul]; ring
  rw [show (fun η ↦ (1 / 2) * ∑ μ, ∑ ν,
      (cellRHSFunctional M k i₀ η (bV μ)) * (cellRHSFunctional M k i₀ η (bV ν)) * G μ ν) =
    (1 / 2 : ℝ) • (∑ μ, ∑ ν, fun η ↦
      (cellRHSFunctional M k i₀ η (bV μ)) * (cellRHSFunctional M k i₀ η (bV ν)) * G μ ν)
    by ext η; simp [Finset.sum_apply]]
  refine (hsum_deriv.const_mul (1 / 2)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [smul_apply, sum_apply, add_apply, smul_eq_mul]
  have hsym :
      (∑ μ, ∑ ν,
        (cellRHSFunctional M k i₀ ζ (bV ν) * G μ ν * cellRHSComponentCLM M k i₀ (bV μ) ζ w +
          cellRHSFunctional M k i₀ ζ (bV μ) * G μ ν * cellRHSComponentCLM M k i₀ (bV ν) ζ w)) =
      2 * ∑ ν, cellRHSFunctional M k i₀ ζ (bV ν) *
        ∑ μ, (εV μ (R (εV ν))) * cellRHSComponentCLM M k i₀ (bV μ) ζ w := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun μ ν ↦ cellRHSFunctional M k i₀ ζ (bV ν) * G μ ν *
        cellRHSComponentCLM M k i₀ (bV μ) ζ w)]
    have h2 : (∑ μ, ∑ ν,
        cellRHSFunctional M k i₀ ζ (bV μ) * G μ ν * cellRHSComponentCLM M k i₀ (bV ν) ζ w) =
      ∑ μ, ∑ ν,
        cellRHSFunctional M k i₀ ζ (bV μ) * G ν μ * cellRHSComponentCLM M k i₀ (bV ν) ζ w :=
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
        dsimp only [G]; rw [dirichletForm_comm L _ _]
    rw [h2, ← two_mul]; congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by
      dsimp only [G, R]
      rw [dirichletForm_dirichletRieszEquiv M k (εV μ) (dirichletRieszEquiv M k (εV ν))]; ring
  have hR_collapse :
      (∑ ν, cellRHSFunctional M k i₀ ζ (bV ν) *
        ∑ μ, (εV μ (R (εV ν))) * cellRHSComponentCLM M k i₀ (bV μ) ζ w) =
      cellRHSComponentCLM M k i₀ (R (cellRHSFunctional M k i₀ ζ)) ζ w := by
    have hinner : ∀ ν,
        (∑ μ, (εV μ (R (εV ν))) * cellRHSComponentCLM M k i₀ (bV μ) ζ w) =
        cellRHSComponentCLM M k i₀ (R (εV ν)) ζ w := fun ν ↦ by
      rw [← cellRHSComponentCLM_sum]; congr 1
      have hrepr : (∑ μ, (εV μ (R (εV ν))) • bV μ) = ∑ μ, (bV.repr (R (εV ν)) μ) • bV μ :=
        Finset.sum_congr rfl fun μ _ ↦ by simp [εV]
      rw [hrepr, bV.sum_repr]
    simp_rw [hinner]; rw [← cellRHSComponentCLM_sum, hR_sum ζ]
  rw [hsym, hR_collapse]
  let u := (R (cellRHSFunctional M k i₀ ζ)).1
  have hu_lag : u ∈ periodicLagrangeSpace M k :=
    (mem_periodicCGSpace_iff.mp (R (cellRHSFunctional M k i₀ ζ)).2).1
  have hcomp_eq : cellRHSComponentCLM M k i₀ (R (cellRHSFunctional M k i₀ ζ)) ζ w =
      cellFieldEnergyDerivCLM M k i₀ ζ w := by
    dsimp only [cellRHSComponentCLM, cellFieldEnergyDerivCLM]; simp only [sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hqa_oo : projQ1D a ζ ∈ M.elemIoo (i₀ a) := hζ a
    have hqa_cc : projQ1D a ζ ∈ M.elemIcc (i₀ a) := M.elemIoo_subset_elemIcc (i₀ a) hqa_oo
    have hev0 := eval_elemPoly_eq_on_elemIcc M k u hu_lag (i₀ a) hqa_cc
    have hev1 := (deriv_eq_of_mem_elemIoo M k hu_lag (i₀ a) hqa_oo).symm
    have hev2 : (elemPoly M k u hu_lag (i₀ a)).derivative.derivative.eval (projQ1D a ζ) =
        deriv (deriv u) (projQ1D a ζ) := by
      have hq_oo := hqa_oo; rw [M.elemIoo_def] at hq_oo
      have hev : deriv u =ᶠ[nhds (projQ1D a ζ)]
          fun x ↦ (elemPoly M k u hu_lag (i₀ a)).derivative.eval x :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hq_oo.1 hq_oo.2) fun x hx ↦
          deriv_eq_of_mem_elemIoo M k hu_lag (i₀ a) (by rwa [M.elemIoo_def])
      exact (((elemPoly M k u hu_lag (i₀ a)).derivative.hasDerivAt
        (projQ1D a ζ)).congr_of_eventuallyEq hev).deriv.symm
    change (((elemPoly M k u hu_lag (i₀ a)).eval (projQ1D a ζ)) • projψS1D a +
        (projψS1D a ζ * (elemPoly M k u hu_lag (i₀ a)).derivative.eval (projQ1D a ζ) -
          projpS1D a ζ *
            (elemPoly M k u hu_lag (i₀ a)).derivative.derivative.eval (projQ1D a ζ)) • projQ1D a -
        ((elemPoly M k u hu_lag (i₀ a)).derivative.eval (projQ1D a ζ)) • projpS1D a) w =
      ((u (projQ1D a ζ)) • projψS1D a +
        (projψS1D a ζ * deriv u (projQ1D a ζ) -
          projpS1D a ζ * deriv (deriv u) (projQ1D a ζ)) • projQ1D a -
        (deriv u (projQ1D a ζ)) • projpS1D a) w
    rw [hev0, hev1, hev2]
  rw [hcomp_eq]; ring

private lemma hasFDerivAt_swKinTerm {N_p : ℕ} (m : ℝ) (a : Fin N_p)
    (ζ : MultiParticleSWPhaseSpace N_p 1) :
    HasFDerivAt
      (fun η : MultiParticleSWPhaseSpace N_p 1 ↦
        (projψS1D a η / (2 * m)) * (projP1D a η) ^ 2)
      (((projP1D a ζ) ^ 2 / (2 * m)) • projψS1D a +
        ((projψS1D a ζ / m) * projP1D a ζ) • projP1D a) ζ := by
  have hP2 : HasFDerivAt (fun η : MultiParticleSWPhaseSpace N_p 1 ↦ (projP1D a η) ^ 2)
      ((2 * projP1D a ζ) • projP1D a) ζ := by
    simp_rw [sq]
    exact ((projP1D a).hasFDerivAt.mul (projP1D a).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp only [add_apply, smul_apply, smul_eq_mul]; ring)
  have hψ : HasFDerivAt (fun η : MultiParticleSWPhaseSpace N_p 1 ↦ projψS1D a η / (2 * m))
      ((2 * m)⁻¹ • projψS1D a) ζ := by
    simp_rw [div_eq_mul_inv]; exact (projψS1D a).hasFDerivAt.mul_const (2 * m)⁻¹
  refine (hψ.mul hP2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]; ring

private def swDiscreteHamiltonianDerivCLM {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) (m : ℝ) {N_p : ℕ} (i₀ : Fin N_p → Fin N) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    MultiParticleSWPhaseSpace N_p 1 →L[ℝ] ℝ :=
  let u := (dirichletRieszEquiv M k (cellRHSFunctional M k i₀ ζ)).1
  ∑ a : Fin N_p,
    ((((projP1D a ζ) ^ 2 / (2 * m) + u (projQ1D a ζ))) • projψS1D a +
      ((projψS1D a ζ / m) * projP1D a ζ + (1 / m) * projqS1D a ζ) • projP1D a +
      ((1 / m) * projP1D a ζ) • projqS1D a +
      (projψS1D a ζ * deriv u (projQ1D a ζ) -
        projpS1D a ζ * deriv (deriv u) (projQ1D a ζ)) • projQ1D a -
      (deriv u (projQ1D a ζ)) • projpS1D a)

private theorem hasFDerivAt_swDiscreteHamiltonian {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {m : ℝ} (hm : m ≠ 0) {N_p : ℕ} {i₀ : Fin N_p → Fin N}
    {ζ : MultiParticleSWPhaseSpace N_p 1} (hζ : ζ ∈ swNonNodalCell M i₀) :
    HasFDerivAt (swDiscreteHamiltonian M k m) (swDiscreteHamiltonianDerivCLM M k m i₀ ζ) ζ := by
  have hev : swDiscreteHamiltonian M k m =ᶠ[nhds ζ]
      (∑ a : Fin N_p, fun η : MultiParticleSWPhaseSpace N_p 1 ↦
        (projψS1D a η / (2 * m)) * (projP1D a η) ^ 2 + (1 / m) * projqS1D a η * projP1D a η) +
        cellFieldEnergy M k i₀ := by
    filter_upwards [(isOpen_swNonNodalCell M i₀).mem_nhds hζ] with η hη
    dsimp only [swDiscreteHamiltonian, cellFieldEnergy, Pi.add_apply]
    rw [swDiscretePotential_eq_cellRiesz_on_cell M k hη, Finset.sum_apply]; rfl
  have hkin : HasFDerivAt
      (∑ a : Fin N_p, fun η : MultiParticleSWPhaseSpace N_p 1 ↦
        (projψS1D a η / (2 * m)) * (projP1D a η) ^ 2 + (1 / m) * projqS1D a η * projP1D a η)
      (∑ a : Fin N_p,
        (((projP1D a ζ) ^ 2 / (2 * m)) • projψS1D a +
          ((projψS1D a ζ / m) * projP1D a ζ + (1 / m) * projqS1D a ζ) • projP1D a +
          ((1 / m) * projP1D a ζ) • projqS1D a)) ζ := by
    refine HasFDerivAt.sum fun a _ ↦ ?_
    refine ((hasFDerivAt_swKinTerm m a ζ).add
      (((projqS1D a).hasFDerivAt.const_mul (1 / m)).mul (projP1D a).hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hm]; ring
  refine ((hkin.add (hasFDerivAt_cellFieldEnergy M k hζ)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)).congr_of_eventuallyEq hev
  dsimp only [swDiscreteHamiltonianDerivCLM, cellFieldEnergyDerivCLM]
  simp only [add_apply, sum_apply, sub_apply, smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Differentiability of `swDiscreteHamiltonian` at every non-nodal phase-space state for
arbitrary polynomial degree $k \ge 1$. -/
theorem differentiableAt_swDiscreteHamiltonian {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {m : ℝ} (hm : m ≠ 0) {N_p : ℕ} {i₀ : Fin N_p → Fin N}
    {ζ : MultiParticleSWPhaseSpace N_p 1} (hζ : ζ ∈ swNonNodalCell M i₀) :
    DifferentiableAt ℝ (swDiscreteHamiltonian M k m) ζ :=
  (hasFDerivAt_swDiscreteHamiltonian M k hm hζ).differentiableAt

private lemma multiParticleSWHamVecField_of_swCoordCLM {N_p : ℕ}
    {H : MultiParticleSWPhaseSpace N_p 1 → ℝ} {ζ : MultiParticleSWPhaseSpace N_p 1}
    (cψ cP cq cQ cp : Fin N_p → ℝ)
    (hD : HasFDerivAt H
      (∑ b : Fin N_p,
        (cψ b • projψS1D b + cP b • projP1D b + cq b • projqS1D b +
          cQ b • projQ1D b - cp b • projpS1D b)) ζ)
    (a : Fin N_p) :
    multiParticleSWHamVecField H ζ a =
      ReducedSWPhaseSpace.mk (cq a • EuclideanSpace.single 0 1)
        ((-cp a) • EuclideanSpace.single 0 1)
        ((-cQ a + (ζ a).ψStar * cp a) • EuclideanSpace.single 0 1)
        ((-cP a + (ζ a).ψStar * cq a) • EuclideanSpace.single 0 1) 0 := by
  classical
  let D := ∑ b : Fin N_p,
    (cψ b • projψS1D b + cP b • projP1D b + cq b • projqS1D b +
      cQ b • projQ1D b - cp b • projpS1D b)
  have heval : ∀ (emb : EuclideanSpace ℝ (Fin 1) →L[ℝ] ReducedSWPhaseSpace 1) (c : ℝ),
      ((cψ a • projψS1D a + cP a • projP1D a + cq a • projqS1D a + cQ a • projQ1D a -
          cp a • projpS1D a)
        (Pi.single a (emb (EuclideanSpace.single 0 1))) = c) →
      D (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace 1) a
        (emb (EuclideanSpace.single 0 1))) = c := by
    intro emb c hterm
    have hterm_all : ∀ b : Fin N_p,
        (cψ b • projψS1D b + cP b • projP1D b + cq b • projqS1D b + cQ b • projQ1D b -
            cp b • projpS1D b)
          (Pi.single a (emb (EuclideanSpace.single 0 1))) = if b = a then c else 0 := fun b ↦ by
      by_cases hba : b = a
      · subst hba; simpa using hterm
      · simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, projQ1D_apply, projP1D_apply,
          projqS1D_apply, projpS1D_apply, projψS1D_apply, Pi.single_eq_of_ne hba, hba, ↓reduceIte]
        rw [zero_eq_mk]; simp
    simp only [D, sum_apply, ContinuousLinearMap.single_apply, hterm_all,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hQ_eq := heval (ReducedSWPhaseSpace.inlQ 1) (cQ a) (by
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, projQ1D_apply, projP1D_apply,
      projqS1D_apply, projpS1D_apply, projψS1D_apply, Pi.single_eq_same]
    rw [inlQ1_eq_mk]; simp)
  have hP_eq := heval (ReducedSWPhaseSpace.inlP 1) (cP a) (by
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, projQ1D_apply, projP1D_apply,
      projqS1D_apply, projpS1D_apply, projψS1D_apply, Pi.single_eq_same]
    rw [inlP1_eq_mk]; simp)
  have hqS_eq := heval (ReducedSWPhaseSpace.inlqStar 1) (cq a) (by
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, projQ1D_apply, projP1D_apply,
      projqS1D_apply, projpS1D_apply, projψS1D_apply, Pi.single_eq_same]
    rw [inlqStar1_eq_mk]; simp)
  have hpS_eq := heval (ReducedSWPhaseSpace.inlpStar 1) (-cp a) (by
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, projQ1D_apply, projP1D_apply,
      projqS1D_apply, projpS1D_apply, projψS1D_apply, Pi.single_eq_same]
    rw [inlpStar1_eq_mk]; simp)
  have hd_slice : fderiv ℝ (H ∘ updateParticle ζ a) (ζ a) =
      D.comp (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace 1) a) := by
    have hupd : updateParticle ζ a (ζ a) = ζ := Function.update_eq_self a ζ
    have hD' : HasFDerivAt H D (updateParticle ζ a (ζ a)) := by rw [hupd]; exact hD
    exact (hD'.comp (ζ a) (hasFDerivAt_updateParticle ζ a)).fderiv
  have h1d : ∀ (emb : EuclideanSpace ℝ (Fin 1) →L[ℝ] ReducedSWPhaseSpace 1) (c : ℝ),
      D (ContinuousLinearMap.single ℝ (fun _ : Fin N_p ↦ ReducedSWPhaseSpace 1) a
        (emb (EuclideanSpace.single 0 1))) = c →
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
        ((fderiv ℝ (H ∘ updateParticle ζ a) (ζ a)).comp emb) = c • EuclideanSpace.single 0 1 := by
    intro emb c hc; apply ext_inner_right ℝ; intro v
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, hd_slice,
      ContinuousLinearMap.comp_apply]
    have hv : v = (v.ofLp 0) • EuclideanSpace.single 0 1 := by ext j; fin_cases j; simp
    conv_lhs => rw [hv, map_smul, map_smul, map_smul, hc]
    simp [PiLp.inner_apply, mul_comm]
  change reducedSWHamVecField (H ∘ updateParticle ζ a) (ζ a) = _
  refine reducedSWPhaseSpace1_ext ?_ ?_ ?_ ?_ (by simp)
  · rw [reducedSWHamVecField_Q, ReducedSWPhaseSpace.Q_mk, gradQStar1_eq, h1d _ _ hqS_eq]
  · rw [reducedSWHamVecField_P, ReducedSWPhaseSpace.P_mk, gradPStar1_eq, h1d _ _ hpS_eq]
  · rw [reducedSWHamVecField_qStar, ReducedSWPhaseSpace.qStar_mk, gradQ1_eq, gradPStar1_eq,
      h1d _ _ hQ_eq, h1d _ _ hpS_eq]
    ext j; fin_cases j; simp [sub_eq_add_neg]
  · rw [reducedSWHamVecField_pStar, ReducedSWPhaseSpace.pStar_mk, gradP1_eq, gradQStar1_eq,
      h1d _ _ hP_eq, h1d _ _ hqS_eq]
    ext j; fin_cases j; simp

/-- **Semi-discrete Scovel–Weinstein Hamilton equations**:
for arbitrary polynomial degree $k \ge 1$ and $m \ne 0$, at every non-nodal state
$\widetilde{\bm{\zeta}} \in U(\bm{i}_0)$ with discrete potential
$\varphi_h = \mathrm{swDiscretePotential}\ M\ k\ \widetilde{\bm{\zeta}}$,
$$\dot{Q}_a = \frac{P_a}{m}, \quad \dot{P}_a = -\varphi_h'(Q_a), \quad \dot{\psi}_a^{\ast} = 0,
  \quad \dot{p}_a^{\ast} = -\frac{q_a^{\ast}}{m}, \quad
  \dot{q}_a^{\ast} = p_a^{\ast}\varphi_h''(Q_a).$$ -/
theorem multiParticleSWHamVecField_swDiscreteHamiltonian {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {m : ℝ} (hm : m ≠ 0) {N_p : ℕ} {i₀ : Fin N_p → Fin N}
    {ζ : MultiParticleSWPhaseSpace N_p 1} (hζ : ζ ∈ swNonNodalCell M i₀) (a : Fin N_p) :
    let φ_h := swDiscretePotential M k ζ
    multiParticleSWHamVecField (swDiscreteHamiltonian M k m) ζ a =
      ReducedSWPhaseSpace.mk ((1 / m) • (ζ a).P)
        ((-deriv φ_h ((ζ a).Q.ofLp 0)) • EuclideanSpace.single 0 1)
        (((ζ a).pStar.ofLp 0 * deriv (deriv φ_h) ((ζ a).Q.ofLp 0)) • EuclideanSpace.single 0 1)
        (-(1 / m) • (ζ a).qStar) 0 := by
  intro φ_h
  have hφ_eq := swDiscretePotential_eq_cellRiesz_on_cell M k hζ
  rw [multiParticleSWHamVecField_of_swCoordCLM _ _ _ _ _
    (hasFDerivAt_swDiscreteHamiltonian M k hm hζ) a]
  refine reducedSWPhaseSpace1_ext ?_ ?_ ?_ ?_ rfl
  · ext j; fin_cases j; simp [projP1D_apply]
  · ext j; fin_cases j; simp [projQ1D_apply, hφ_eq, φ_h]
  · ext j; fin_cases j; simp [projψS1D_apply, projQ1D_apply, projpS1D_apply, hφ_eq, φ_h]
  · rw [ReducedSWPhaseSpace.pStar_mk, ReducedSWPhaseSpace.pStar_mk]
    have hc : -((projψS1D a ζ / m) * projP1D a ζ + (1 / m) * projqS1D a ζ) +
        (ζ a).ψStar * ((1 / m) * projP1D a ζ) = -(1 / m) * (ζ a).qStar.ofLp 0 := by
      dsimp only [projψS1D_apply, projP1D_apply, projqS1D_apply]; ring
    rw [hc]; ext j; fin_cases j; simp

private lemma conserved_of_multiParticleSWHamVecField {N_p : ℕ}
    (H : MultiParticleSWPhaseSpace N_p 1 → ℝ) {γ : ℝ → MultiParticleSWPhaseSpace N_p 1}
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ H (γ t))
    (hγ : ∀ t : ℝ, HasDerivAt γ (multiParticleSWHamVecField H (γ t)) t) (t₁ t₂ : ℝ) :
    H (γ t₁) = H (γ t₂) ∧ ∀ a : Fin N_p, (γ t₁ a).ψStar = (γ t₂ a).ψStar := by
  have hHzero : ∀ t, HasDerivAt (H ∘ γ) 0 t := fun t ↦ by
    have h := (hdiff t).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have hbr : fderiv ℝ H (γ t) (multiParticleSWHamVecField H (γ t)) = 0 := by
      rw [← multiParticleSWBracket_eq_fderiv_hamVecField_right H (hdiff t)]
      have ha := multiParticleSWBracket_antisymm H H (γ t); linarith
    rwa [hbr] at h
  refine ⟨is_const_of_deriv_eq_zero (fun t ↦ (hHzero t).differentiableAt)
    (fun t ↦ (hHzero t).deriv) t₁ t₂, fun a ↦ ?_⟩
  have hψzero : ∀ t, HasDerivAt ((projψS1D a) ∘ γ) 0 t := fun t ↦ by
    have hcomp := (projψS1D a).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h0 : (projψS1D a) (multiParticleSWHamVecField H (γ t)) = 0 := rfl
    rwa [h0] at hcomp
  exact is_const_of_deriv_eq_zero (fun t ↦ (hψzero t).differentiableAt)
    (fun t ↦ (hψzero t).deriv) t₁ t₂

/-- **Exact energy and Casimir conservation** along any semi-discrete trajectory remaining inside
a non-nodal open cell $U(\bm{i}_0)$. -/
theorem swDiscreteHamiltonian_and_ψStar_conserved {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {m : ℝ} (hm : m ≠ 0) {N_p : ℕ} {i₀ : Fin N_p → Fin N}
    {γ : ℝ → MultiParticleSWPhaseSpace N_p 1} (hcell : ∀ t : ℝ, γ t ∈ swNonNodalCell M i₀)
    (hγ : ∀ t : ℝ, HasDerivAt γ (multiParticleSWHamVecField (swDiscreteHamiltonian M k m) (γ t)) t)
    (t₁ t₂ : ℝ) :
    swDiscreteHamiltonian M k m (γ t₁) = swDiscreteHamiltonian M k m (γ t₂) ∧
      ∀ a : Fin N_p, (γ t₁ a).ψStar = (γ t₂ a).ψStar :=
  conserved_of_multiParticleSWHamVecField (swDiscreteHamiltonian M k m)
    (fun t ↦ differentiableAt_swDiscreteHamiltonian M k hm (hcell t)) hγ t₁ t₂

/-! ### Section 2: Symplectic Splitting Leapfrog Integrator and Volume Preservation -/

/-- Exact kinetic drift step of step size $\Delta t$: advances $Q_a$ by $(\Delta t / m) P_a$ and
$p_a^{\ast}$ by $-(\Delta t / m) q_a^{\ast}$. -/
def swDriftStep {N_p : ℕ} (m dt : ℝ) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    MultiParticleSWPhaseSpace N_p 1 :=
  fun a ↦ ReducedSWPhaseSpace.mk ((ζ a).Q + (dt / m) • (ζ a).P) (ζ a).P (ζ a).qStar
    ((ζ a).pStar - (dt / m) • (ζ a).qStar) (ζ a).ψStar

/-- Particle-wise evaluation of `swDriftStep`. -/
theorem swDriftStep_apply {N_p : ℕ} (m dt : ℝ) (ζ : MultiParticleSWPhaseSpace N_p 1)
    (a : Fin N_p) :
    swDriftStep m dt ζ a =
      ReducedSWPhaseSpace.mk ((ζ a).Q + (dt / m) • (ζ a).P) (ζ a).P (ζ a).qStar
        ((ζ a).pStar - (dt / m) • (ζ a).qStar) (ζ a).ψStar := by rfl

/-- Exact electrostatic kick step of step size $\Delta t$: solves the CG Poisson problem for
$\varphi_h(\bm{\zeta})$ and updates $P_a$ by $-\Delta t\,\varphi_h'(Q_a)$ and $q_a^{\ast}$ by
$\Delta t\,p_a^{\ast}\varphi_h''(Q_a)$. -/
def swKickStep {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ} (dt : ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p 1) : MultiParticleSWPhaseSpace N_p 1 :=
  let φ_h := swDiscretePotential M k ζ
  fun a ↦ ReducedSWPhaseSpace.mk (ζ a).Q
    ((ζ a).P - (dt * deriv φ_h ((ζ a).Q.ofLp 0)) • EuclideanSpace.single 0 1)
    ((ζ a).qStar + (dt * ((ζ a).pStar.ofLp 0 * deriv (deriv φ_h) ((ζ a).Q.ofLp 0))) •
      EuclideanSpace.single 0 1) (ζ a).pStar (ζ a).ψStar

/-- Particle-wise evaluation of `swKickStep`. -/
theorem swKickStep_apply {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ} (dt : ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p 1) (a : Fin N_p) :
    swKickStep M k dt ζ a = ReducedSWPhaseSpace.mk (ζ a).Q
      ((ζ a).P - (dt * deriv (swDiscretePotential M k ζ) ((ζ a).Q.ofLp 0)) •
        EuclideanSpace.single 0 1)
      ((ζ a).qStar + (dt * ((ζ a).pStar.ofLp 0 *
          deriv (deriv (swDiscretePotential M k ζ)) ((ζ a).Q.ofLp 0))) •
        EuclideanSpace.single 0 1) (ζ a).pStar (ζ a).ψStar := by rfl

/-- Kick–drift–kick symplectic leapfrog step of step size $\Delta t$. -/
def swLeapfrogStep {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (m dt : ℝ) (ζ : MultiParticleSWPhaseSpace N_p 1) : MultiParticleSWPhaseSpace N_p 1 :=
  swKickStep M k (dt / 2) (swDriftStep m dt (swKickStep M k (dt / 2) ζ))

/-- Definitional unfolding of `swLeapfrogStep`. -/
theorem swLeapfrogStep_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (m dt : ℝ) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swLeapfrogStep M k m dt ζ =
      swKickStep M k (dt / 2) (swDriftStep m dt (swKickStep M k (dt / 2) ζ)) := by rfl

/-- Exact conservation of every particle weight $\psi_a^{\ast}$ under `swLeapfrogStep`. -/
@[simp]
theorem swLeapfrogStep_ψStar {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (m dt : ℝ) (ζ : MultiParticleSWPhaseSpace N_p 1) (a : Fin N_p) :
    (swLeapfrogStep M k m dt ζ a).ψStar = (ζ a).ψStar := by rfl

private lemma shifted_cell_wrap_eq {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (i₀ : Fin N_p → Fin N) (m : Fin N_p → ℤ) {Q : Fin N_p → ℝ}
    (hQ : ∀ a, Q a - m a * L ∈ M.elemIoo (i₀ a)) (a : Fin N_p) :
    periodicWrap L (Q a) = Q a - m a * L ∧ periodicWrap L (Q a) ∈ M.elemIoo (i₀ a) := by
  have ha := hQ a; rw [M.elemIoo_def] at ha
  have hIco : Q a - m a * L ∈ Ico 0 L :=
    ⟨(M.nodes_nonneg (i₀ a).castSucc).trans ha.1.le,
      ha.2.trans_le (M.nodes_le_L (i₀ a).succ)⟩
  have hwrap : periodicWrap L (Q a) = Q a - m a * L := by
    have hsplit : Q a = (Q a - m a * L) + m a * L := by ring
    conv_lhs => rw [hsplit, periodicWrap_add_int_mul M.pos_L, periodicWrap_eq_self M.pos_L hIco]
  exact ⟨hwrap, hwrap.symm ▸ hQ a⟩

private lemma deriv_swDiscretePotential_periodic_shift {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (k : ℕ) {N_p : ℕ} (ζ : MultiParticleSWPhaseSpace N_p 1) (q : ℝ) (m : ℤ) :
    deriv (swDiscretePotential M k ζ) (q + m * L) = deriv (swDiscretePotential M k ζ) q ∧
      deriv (deriv (swDiscretePotential M k ζ)) (q + m * L) =
        deriv (deriv (swDiscretePotential M k ζ)) q := by
  have hper1 := (swDiscretePotential_periodic M k ζ).deriv
  have hper2 := hper1.deriv
  have heq1 : ∀ (f : ℝ → ℝ), Function.Periodic f L → ∀ q : ℝ, ∀ m : ℤ, f (q + m * L) = f q :=
    fun f hf q₀ m₀ ↦ by simpa [zsmul_eq_mul] using hf.zsmul m₀ q₀
  exact ⟨heq1 _ hper1 q m, heq1 _ hper2 q m⟩

/-- **Exact $L\mathbb{Z}$-equivariance of the electrostatic kick step**: shifting particle
positions by integer multiples $m_a L$ commutes with `swKickStep`. -/
@[simp]
theorem swKickStep_swShiftLattice1D {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (dt : ℝ) (m_shift : Fin N_p → ℤ) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swKickStep M k dt (swShiftLattice1D L m_shift ζ) =
      swShiftLattice1D L m_shift (swKickStep M k dt ζ) := by
  funext a
  have hpot := swDiscretePotential_swShiftLattice1D M k m_shift ζ
  have hd := deriv_swDiscretePotential_periodic_shift M k ζ ((ζ a).Q.ofLp 0) (m_shift a)
  dsimp only [swKickStep, swShiftLattice1D]
  rw [hpot]
  have hq : (ReducedSWPhaseSpace.mk ((ζ a).Q + (m_shift a * L) • EuclideanSpace.single 0 1)
      (ζ a).P (ζ a).qStar (ζ a).pStar (ζ a).ψStar).Q.ofLp 0 =
      (ζ a).Q.ofLp 0 + m_shift a * L := by simp
  rw [hq, hd.1, hd.2]
  rfl

/-- **Exact $L\mathbb{Z}$-equivariance of the kinetic drift step**: shifting particle positions by
integer multiples $m_a L$ commutes with `swDriftStep`. -/
@[simp]
theorem swDriftStep_swShiftLattice1D (L : ℝ) {N_p : ℕ} (m dt : ℝ) (m_shift : Fin N_p → ℤ)
    (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swDriftStep m dt (swShiftLattice1D L m_shift ζ) =
      swShiftLattice1D L m_shift (swDriftStep m dt ζ) := by
  funext a
  dsimp only [swDriftStep, swShiftLattice1D]
  refine reducedSWPhaseSpace1_ext ?_ rfl rfl rfl rfl
  simp only [ReducedSWPhaseSpace.Q_mk]
  abel

/-- **Exact $L\mathbb{Z}$-equivariance of the kick–drift–kick leapfrog integrator**:
advancing a $L\mathbb{Z}$-shifted state produces the identically shifted updated state. -/
@[simp]
theorem swLeapfrogStep_swShiftLattice1D {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (m dt : ℝ) (m_shift : Fin N_p → ℤ) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swLeapfrogStep M k m dt (swShiftLattice1D L m_shift ζ) =
      swShiftLattice1D L m_shift (swLeapfrogStep M k m dt ζ) := by
  dsimp only [swLeapfrogStep]
  rw [swKickStep_swShiftLattice1D, swDriftStep_swShiftLattice1D, swKickStep_swShiftLattice1D]

private lemma swDriftStep_rev {N_p : ℕ} (m dt : ℝ) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swDriftStep m (-dt) (swDriftStep m dt ζ) = ζ := by
  funext a; refine reducedSWPhaseSpace1_ext ?_ rfl rfl ?_ rfl
  all_goals simp [swDriftStep, neg_div]

private lemma swKickStep_rev {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ} (dt : ℝ)
    (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swKickStep M k (-dt) (swKickStep M k dt ζ) = ζ := by
  let ζ' := swKickStep M k dt ζ
  have hQ' : ∀ a, (ζ' a).Q = (ζ a).Q := fun _ ↦ rfl
  have hp' : ∀ a, (ζ' a).pStar = (ζ a).pStar := fun _ ↦ rfl
  have hpot : swDiscretePotential M k ζ' = swDiscretePotential M k ζ :=
    swDiscretePotential_congr M k hQ' hp' (fun _ ↦ rfl)
  change swKickStep M k (-dt) ζ' = ζ
  funext a; refine reducedSWPhaseSpace1_ext (hQ' a) ?_ ?_ (hp' a) rfl
  · dsimp only [swKickStep]; rw [hpot]; ext j; fin_cases j; simp [ζ', swKickStep]
  · dsimp only [swKickStep]; rw [hpot]; ext j; fin_cases j; simp [ζ', swKickStep]

/-- **Exact time-reversibility** of the kick–drift–kick leapfrog step: advancing by $\Delta t$ and
then by $-\Delta t$ recovers the initial phase-space state identically. -/
theorem swLeapfrogStep_time_reversible {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (m dt : ℝ) (ζ : MultiParticleSWPhaseSpace N_p 1) :
    swLeapfrogStep M k m (-dt) (swLeapfrogStep M k m dt ζ) = ζ := by
  dsimp only [swLeapfrogStep]; rw [neg_div, swKickStep_rev, swDriftStep_rev, swKickStep_rev]

/-- Coordinate equivalence splitting $\mathcal{P}_2^{N_p}(d=1)$ into slow/kick-invariant
coordinates $(Q_a, p_a^{\ast}, \psi_a^{\ast}) \in \mathbb{R}^{3 N_p}$ and fast/drift-invariant
coordinates $(P_a, q_a^{\ast}) \in \mathbb{R}^{2 N_p}$. -/
def swPhaseSplitEquiv (N_p : ℕ) :
    MultiParticleSWPhaseSpace N_p 1 ≃ₗ[ℝ]
      (Fin N_p × Fin 3 → ℝ) × (Fin N_p × Fin 2 → ℝ) where
  toFun ζ :=
    (fun ⟨a, r⟩ ↦ match r with
      | ⟨0, _⟩ => (ζ a).Q.ofLp 0 | ⟨1, _⟩ => (ζ a).pStar.ofLp 0 | ⟨2, _⟩ => (ζ a).ψStar,
     fun ⟨a, r⟩ ↦ match r with
      | ⟨0, _⟩ => (ζ a).P.ofLp 0 | ⟨1, _⟩ => (ζ a).qStar.ofLp 0)
  invFun p a :=
    ReducedSWPhaseSpace.mk (WithLp.toLp 2 fun _ ↦ p.1 (a, 0)) (WithLp.toLp 2 fun _ ↦ p.2 (a, 0))
      (WithLp.toLp 2 fun _ ↦ p.2 (a, 1)) (WithLp.toLp 2 fun _ ↦ p.1 (a, 1)) (p.1 (a, 2))
  left_inv ζ := by
    funext a; refine reducedSWPhaseSpace1_ext ?_ ?_ ?_ ?_ rfl
    all_goals (ext j; fin_cases j; rfl)
  right_inv p := by ext ⟨a, r⟩ <;> fin_cases r <;> rfl
  map_add' ζ₁ ζ₂ := by ext ⟨a, r⟩ <;> fin_cases r <;> rfl
  map_smul' c ζ := by ext ⟨a, r⟩ <;> fin_cases r <;> rfl

/-- Canonical Liouville/Lebesgue phase-space measure on $\mathcal{P}_2^{N_p}(d=1)$ pushed forward
from Euclidean Lebesgue measure via `(swPhaseSplitEquiv N_p).symm`. -/
def swPhaseMeasure (N_p : ℕ) : Measure (MultiParticleSWPhaseSpace N_p 1) :=
  Measure.map (swPhaseSplitEquiv N_p).symm volume

/-- Definitional unfolding of `swPhaseMeasure`. -/
theorem swPhaseMeasure_def (N_p : ℕ) :
    swPhaseMeasure N_p = Measure.map (swPhaseSplitEquiv N_p).symm volume := by rfl

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (q : ℝ) :
    (∑ μ ∈ s, f μ).eval q = ∑ μ ∈ s, (f μ).eval q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert μ s hμ ih => rw [Finset.sum_insert hμ, Polynomial.eval_add, ih, Finset.sum_insert hμ]

private lemma continuous_finset_sum_pi {X ι : Type*} [TopologicalSpace X] (t : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ μ ∈ t, Continuous (f μ)) :
    Continuous (fun x ↦ ∑ μ ∈ t, f μ x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert μ t hμ ih =>
    simp_rw [Finset.sum_insert hμ]
    exact (hf μ (Finset.mem_insert_self μ t)).add
      (ih fun ν hν ↦ hf ν (Finset.mem_insert_of_mem hν))

private lemma swDiscretePotential_shift_unwrap {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (m : Fin N_p → ℤ) (x : Fin N_p × Fin 3 → ℝ) :
    let x' : Fin N_p × Fin 3 → ℝ := fun ⟨b, r⟩ ↦ match r with
      | ⟨0, _⟩ => x (b, 0) - m b * L | ⟨1, _⟩ => x (b, 1) | ⟨2, _⟩ => x (b, 2)
    swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0)) =
      swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x', 0)) := by
  intro x'
  have hshift : (swPhaseSplitEquiv N_p).symm (x, 0) =
      swShiftLattice1D L m ((swPhaseSplitEquiv N_p).symm (x', 0)) := by
    funext b
    refine reducedSWPhaseSpace1_ext ?_ rfl rfl rfl rfl
    ext j; fin_cases j
    simp [swShiftLattice1D, swPhaseSplitEquiv, x']
  rw [hshift, swDiscretePotential_swShiftLattice1D]

private lemma derivs_swDiscretePotential_on_cell {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (a : Fin N_p) (i₀ : Fin N_p → Fin N) {x : Fin N_p × Fin 3 → ℝ}
    (hx : ∀ b : Fin N_p, x (b, 0) ∈ M.elemIoo (i₀ b)) :
    let bV := Module.finBasis ℝ (periodicCGSpace M k)
    let R := dirichletRieszEquiv M k
    let ePoly := fun μ ↦ elemPoly M k (R (bV.dualBasis μ)).1
      (mem_periodicCGSpace_iff.mp (R (bV.dualBasis μ)).2).1 (i₀ a)
    deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0))) (x (a, 0)) =
      (∑ μ, (cellRHSFunctional M k i₀ ((swPhaseSplitEquiv N_p).symm (x, 0)) (bV μ)) *
        (ePoly μ).derivative.eval (x (a, 0))) ∧
    deriv (deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0)))) (x (a, 0)) =
      (∑ μ, (cellRHSFunctional M k i₀ ((swPhaseSplitEquiv N_p).symm (x, 0)) (bV μ)) *
        (ePoly μ).derivative.derivative.eval (x (a, 0))) := by
  intro bV R ePoly
  have hcell : (swPhaseSplitEquiv N_p).symm (x, 0) ∈ swNonNodalCell M i₀ := fun b ↦ by
    simpa [swPhaseSplitEquiv] using hx b
  have hxa : x (a, 0) ∈ Ioo (M.nodes (i₀ a).castSucc) (M.nodes (i₀ a).succ) := by
    rw [← M.elemIoo_def]; exact hx a
  let P : Polynomial ℝ :=
    ∑ μ, (cellRHSFunctional M k i₀ ((swPhaseSplitEquiv N_p).symm (x, 0)) (bV μ)) • ePoly μ
  have hev_Ioo : ∀ q ∈ Ioo (M.nodes (i₀ a).castSucc) (M.nodes (i₀ a).succ),
      swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0)) q = P.eval q := by
    intro q hq
    have hq_cc : q ∈ M.elemIcc (i₀ a) := M.elemIoo_subset_elemIcc (i₀ a) (by rwa [M.elemIoo_def])
    rw [swDiscretePotential_eq_cellRiesz_on_cell M k hcell]
    change (R (cellRHSFunctional M k i₀ ((swPhaseSplitEquiv N_p).symm (x, 0)))).1 q = _
    rw [cellRHSFunctional_eq_sum_dualBasis M k i₀ ((swPhaseSplitEquiv N_p).symm (x, 0)),
      map_sum, Submodule.coe_sum, Finset.sum_apply]
    dsimp only [P]; rw [poly_eval_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Polynomial.eval_smul, smul_eq_mul,
      eval_elemPoly_eq_on_elemIcc M k _ (mem_periodicCGSpace_iff.mp (R (bV.dualBasis μ)).2).1
        (i₀ a) hq_cc]
  have hd1_Ioo : ∀ q ∈ Ioo (M.nodes (i₀ a).castSucc) (M.nodes (i₀ a).succ),
      deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0))) q =
        P.derivative.eval q := fun q hq ↦
    ((P.hasDerivAt q).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hq.1 hq.2) fun y hy ↦ hev_Ioo y hy)).deriv
  have hd1 := hd1_Ioo (x (a, 0)) hxa
  have hd2 :
      deriv (deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0)))) (x (a, 0)) =
        P.derivative.derivative.eval (x (a, 0)) :=
    ((P.derivative.hasDerivAt (x (a, 0))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxa.1 hxa.2) fun y hy ↦ hd1_Ioo y hy)).deriv
  rw [hd1, hd2]; dsimp only [P]
  refine ⟨?_, ?_⟩ <;>
    simp only [Polynomial.derivative_sum, Polynomial.derivative_smul, poly_eval_sum,
      Polynomial.eval_smul, smul_eq_mul]

private lemma measurable_swDiscretePotential_derivs {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ)
    {N_p : ℕ} (a : Fin N_p) :
    Measurable (fun x : Fin N_p × Fin 3 → ℝ ↦
      deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0))) (x (a, 0))) ∧
    Measurable (fun x : Fin N_p × Fin 3 → ℝ ↦
      deriv (deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0))))
        (x (a, 0))) := by
  classical
  let X := Fin N_p × Fin 3 → ℝ
  let shiftCoord : (Fin N_p → ℤ) → X → X := fun m x ⟨b, r⟩ ↦ match r with
    | ⟨0, _⟩ => x (b, 0) - m b * L | ⟨1, _⟩ => x (b, 1) | ⟨2, _⟩ => x (b, 2)
  have hshiftCoord_cont : ∀ m : Fin N_p → ℤ, Continuous (shiftCoord m) := fun m ↦
    continuous_pi fun ⟨b, r⟩ ↦ by
      fin_cases r
      · exact (continuous_apply (b, 0)).sub continuous_const
      · exact continuous_apply (b, 1)
      · exact continuous_apply (b, 2)
  let U : (Fin N_p → Fin N) × (Fin N_p → ℤ) → Set X := fun ⟨i₀, m⟩ ↦
    ⋂ b : Fin N_p, (fun x : X ↦ x (b, 0) - m b * L) ⁻¹' M.elemIoo (i₀ b)
  have hU_open : ∀ p, IsOpen (U p) := fun ⟨i₀, m⟩ ↦ isOpen_iInter_of_finite fun b ↦ by
    rw [M.elemIoo_def]
    exact isOpen_Ioo.preimage ((continuous_apply (b, 0)).sub continuous_const)
  let s : Set X := ⋃ p : (Fin N_p → Fin N) × (Fin N_p → ℤ), U p
  have hs_open : IsOpen s := isOpen_iUnion hU_open
  have hs_iff : ∀ x : X, x ∈ s ↔ ∀ b : Fin N_p, ¬ M.IsMeshNode (periodicWrap L (x (b, 0))) :=
    fun x ↦ by
      simp only [s, U, mem_iUnion, mem_iInter, mem_preimage]
      constructor
      · rintro ⟨⟨i₀, m⟩, hm⟩ b
        obtain ⟨_, hmem⟩ := shifted_cell_wrap_eq M i₀ m (Q := fun b ↦ x (b, 0)) hm b
        have hwrap_Ico := periodicWrap_mem_Ico M.pos_L (x (b, 0))
        exact (M.not_isMeshNode_iff_existsUnique_elemIoo hwrap_Ico).mpr
          ⟨i₀ b, hmem, fun i' hi' ↦ by
            by_contra hne; exact Set.disjoint_left.mp (M.disjoint_elemIoo hne) hi' hmem⟩
      · intro hnode
        refine ⟨⟨fun b ↦ M.elemOf (periodicWrap_mem_Ico M.pos_L (x (b, 0))) (hnode b),
          fun b ↦ ⌊x (b, 0) / L⌋⟩, fun b ↦ ?_⟩
        exact M.mem_elemIoo_elemOf (periodicWrap_mem_Ico M.pos_L (x (b, 0))) (hnode b)
  let bV := Module.finBasis ℝ (periodicCGSpace M k); let R := dirichletRieszEquiv M k
  let ePoly : (Fin N_p → Fin N) → _ → Polynomial ℝ := fun i₀ μ ↦
    elemPoly M k (R (bV.dualBasis μ)).1
      (mem_periodicCGSpace_iff.mp (R (bV.dualBasis μ)).2).1 (i₀ a)
  have hsymm_shift_cont : ∀ m : Fin N_p → ℤ,
      Continuous (fun x : X ↦ (swPhaseSplitEquiv N_p).symm (shiftCoord m x, 0)) := fun m ↦
    (swPhaseSplitEquiv N_p).symm.toContinuousLinearEquiv.continuous.comp
      ((hshiftCoord_cont m).prodMk continuous_const)
  have hcont_op : ∀ (op : Polynomial ℝ → Polynomial ℝ) (p : (Fin N_p → Fin N) × (Fin N_p → ℤ)),
      ContinuousOn (fun x : X ↦
        ∑ μ, (cellRHSFunctional M k p.1 ((swPhaseSplitEquiv N_p).symm (shiftCoord p.2 x, 0))
          (bV μ)) * (op (ePoly p.1 μ)).eval (shiftCoord p.2 x (a, 0))) (U p) :=
    fun op ⟨i₀, m⟩ ↦
      (continuous_finset_sum_pi _ _ fun μ _ ↦ Continuous.mul
        ((continuous_iff_continuousAt.mpr fun η ↦
          (hasFDerivAt_cellRHSComponent M k i₀ (bV μ) η).continuousAt).comp
            (hsymm_shift_cont m))
        ((op (ePoly i₀ μ)).continuous.comp
          ((continuous_apply (a, 0)).comp (hshiftCoord_cont m)))).continuousOn
  have hcell_eq : ∀ (p : (Fin N_p → Fin N) × (Fin N_p → ℤ)) (x : X), x ∈ U p →
      deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0))) (x (a, 0)) =
        (∑ μ, (cellRHSFunctional M k p.1 ((swPhaseSplitEquiv N_p).symm (shiftCoord p.2 x, 0))
          (bV μ)) * ((ePoly p.1 μ).derivative).eval (shiftCoord p.2 x (a, 0))) ∧
      deriv (deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0)))) (x (a, 0)) =
        (∑ μ, (cellRHSFunctional M k p.1 ((swPhaseSplitEquiv N_p).symm (shiftCoord p.2 x, 0))
          (bV μ)) * ((ePoly p.1 μ).derivative.derivative).eval (shiftCoord p.2 x (a, 0))) := by
    rintro ⟨i₀, m⟩ x hx
    have hx' : ∀ b : Fin N_p, shiftCoord m x (b, 0) ∈ M.elemIoo (i₀ b) := fun b ↦
      mem_iInter.mp hx b
    have hpot_shift := swDiscretePotential_shift_unwrap M k m x
    have hderiv_shift :
        deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0))) (x (a, 0)) =
          deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (shiftCoord m x, 0)))
            (shiftCoord m x (a, 0)) ∧
        deriv (deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0)))) (x (a, 0)) =
          deriv (deriv (swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (shiftCoord m x, 0))))
            (shiftCoord m x (a, 0)) := by
      have hd := deriv_swDiscretePotential_periodic_shift M k
        ((swPhaseSplitEquiv N_p).symm (shiftCoord m x, 0)) (shiftCoord m x (a, 0)) (m a)
      have harg : shiftCoord m x (a, 0) + (m a : ℝ) * L = x (a, 0) := by
        dsimp only [shiftCoord]; ring
      rw [hpot_shift, ← harg]
      exact hd
    rw [hderiv_shift.1, hderiv_shift.2]
    exact derivs_swDiscretePotential_on_cell M k a i₀ hx'
  have hmeas_formula : ∀ (op : Polynomial ℝ → Polynomial ℝ) (g : X → ℝ),
      (∀ (p : (Fin N_p → Fin N) × (Fin N_p → ℤ)) (x : X), x ∈ U p →
        g x = ∑ μ, (cellRHSFunctional M k p.1
          ((swPhaseSplitEquiv N_p).symm (shiftCoord p.2 x, 0)) (bV μ)) *
          (op (ePoly p.1 μ)).eval (shiftCoord p.2 x (a, 0))) →
      (∀ x : X, x ∉ s → g x = 0) → Measurable g := by
    intro op g hg_cell hg_out
    have hcont_s : ContinuousOn g s := hs_open.continuousOn_iff.mpr fun x₀ hx₀ ↦ by
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx₀
      exact ((hcont_op op p).continuousAt ((hU_open p).mem_nhds hp)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((hU_open p).mem_nhds hp) fun x hx ↦ hg_cell p x hx)
    have hpw : g = s.piecewise g 0 := funext fun x ↦ by
      by_cases hx : x ∈ s
      · simp [Set.piecewise_eq_of_mem _ _ _ hx]
      · simp [Set.piecewise_eq_of_notMem _ _ _ hx, hg_out x hx]
    exact hpw ▸ hcont_s.measurable_piecewise continuousOn_const hs_open.measurableSet
  have hzero_out : ∀ x : X, x ∉ s →
      swDiscretePotential M k ((swPhaseSplitEquiv N_p).symm (x, 0)) = 0 := fun x hx ↦ by
    have hnot : ¬ ∀ b : Fin N_p, ¬ M.IsMeshNode (periodicWrap L (x (b, 0))) := fun h ↦
      hx ((hs_iff x).mpr h)
    dsimp only [swDiscretePotential, cgPotentialOfCoords]; split_ifs with h
    · exact False.elim (hnot fun b ↦ by simpa [swPhaseSplitEquiv] using h b)
    · rfl
  exact ⟨hmeas_formula Polynomial.derivative _
      (fun p x hx ↦ (hcell_eq p x hx).1)
      (fun x hx ↦ by simp [hzero_out x hx]),
    hmeas_formula (Polynomial.derivative ∘ Polynomial.derivative) _
      (fun p x hx ↦ (hcell_eq p x hx).2)
      (fun x hx ↦ by simp [hzero_out x hx])⟩

/-- **Exact Liouville / phase-space volume preservation** of the kick–drift–kick leapfrog
integrator `swLeapfrogStep` on $\mathcal{P}_2^{N_p}(d=1)$. -/
theorem measurePreserving_swLeapfrogStep {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (k : ℕ) {N_p : ℕ}
    (m dt : ℝ) :
    MeasurePreserving (swLeapfrogStep M k m dt) (swPhaseMeasure N_p) (swPhaseMeasure N_p) := by
  let e := swPhaseSplitEquiv N_p; let X := Fin N_p × Fin 3 → ℝ; let Y := Fin N_p × Fin 2 → ℝ
  have : BorelSpace (MultiParticleSWPhaseSpace N_p 1) := Pi.borelSpace
  have he_cont : Continuous e := e.toContinuousLinearEquiv.continuous
  have he_symm_cont : Continuous e.symm := e.symm.toContinuousLinearEquiv.continuous
  let he_mp : MeasurePreserving e (swPhaseMeasure N_p) volume :=
    ⟨he_cont.measurable, by
      dsimp only [swPhaseMeasure]
      rw [Measure.map_map he_cont.measurable he_symm_cont.measurable,
        show (e ∘ e.symm) = id from funext e.apply_symm_apply, Measure.map_id]⟩
  have hkick_mp : ∀ h : ℝ,
      MeasurePreserving (fun p : X × Y ↦ e (swKickStep M k h (e.symm p))) volume volume := by
    intro h
    let g : X → Y := fun x ⟨a, r⟩ ↦ match r with
      | ⟨0, _⟩ => -(h * deriv (swDiscretePotential M k (e.symm (x, 0))) (x (a, 0)))
      | ⟨1, _⟩ =>
          h * (x (a, 1) * deriv (deriv (swDiscretePotential M k (e.symm (x, 0)))) (x (a, 0)))
    have hform : (fun p : X × Y ↦ e (swKickStep M k h (e.symm p))) =
        fun p : X × Y ↦ (p.1, p.2 + g p.1) := by
      funext ⟨x, y⟩; refine Prod.ext (funext fun ⟨a, r⟩ ↦ ?_) (funext fun ⟨a, r⟩ ↦ ?_)
      · fin_cases r <;> rfl
      · let ζ := e.symm (x, y)
        have hpot : swDiscretePotential M k ζ = swDiscretePotential M k (e.symm (x, 0)) :=
          swDiscretePotential_congr M k (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        change (e (swKickStep M k h ζ)).2 (a, r) = y (a, r) + g x (a, r)
        fin_cases r <;> dsimp only [swKickStep, g] <;> rw [hpot] <;>
          simp [ζ, e, swPhaseSplitEquiv, sub_eq_add_neg]
    rw [hform]
    have hg_meas : Measurable g := by
      refine measurable_pi_iff.mpr fun ⟨a, r⟩ ↦ ?_; fin_cases r
      · exact (measurable_const.mul (measurable_swDiscretePotential_derivs M k a).1).neg
      · exact measurable_const.mul ((measurable_pi_apply (a, 1)).mul
          (measurable_swDiscretePotential_derivs M k a).2)
    rw [Measure.volume_eq_prod X Y]
    exact (MeasurePreserving.id volume).skew_product
      (measurable_snd.add (hg_meas.comp measurable_fst))
      (Eventually.of_forall fun x ↦ (measurePreserving_add_right volume (g x)).map_eq)
  have hdrift_mp :
      MeasurePreserving (fun p : X × Y ↦ e (swDriftStep m dt (e.symm p))) volume volume := by
    let f : Y → X := fun y ⟨a, r⟩ ↦
      match r with | ⟨0, _⟩ => (dt / m) * y (a, 0) | ⟨1, _⟩ => -((dt / m) * y (a, 1)) | ⟨2, _⟩ => 0
    have hform : (fun p : X × Y ↦ e (swDriftStep m dt (e.symm p))) =
        fun p : X × Y ↦ (p.1 + f p.2, p.2) := by
      funext ⟨x, y⟩; refine Prod.ext (funext fun ⟨a, r⟩ ↦ ?_) (funext fun ⟨a, r⟩ ↦ ?_)
      · change (e (swDriftStep m dt (e.symm (x, y)))).1 (a, r) = x (a, r) + f y (a, r)
        fin_cases r <;> simp [e, swPhaseSplitEquiv, swDriftStep, f, sub_eq_add_neg]
      · fin_cases r <;> rfl
    rw [hform]
    have hf_meas : Measurable f := by
      refine measurable_pi_iff.mpr fun ⟨a, r⟩ ↦ ?_; fin_cases r
      · exact measurable_const.mul (measurable_pi_apply (a, 0))
      · exact (measurable_const.mul (measurable_pi_apply (a, 1))).neg
      · exact measurable_const
    rw [Measure.volume_eq_prod X Y]
    have hskew : MeasurePreserving (fun q : Y × X ↦ (q.1, q.2 + f q.1))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (measurable_snd.add (hf_meas.comp measurable_fst))
        (Eventually.of_forall fun y ↦ (measurePreserving_add_right volume (f y)).map_eq)
    rw [show (fun p : X × Y ↦ (p.1 + f p.2, p.2)) =
        Prod.swap ∘ (fun q : Y × X ↦ (q.1, q.2 + f q.1)) ∘ Prod.swap by funext ⟨x, y⟩; rfl]
    exact MeasurePreserving.comp ⟨measurable_swap, Measure.prod_swap⟩
      (hskew.comp ⟨measurable_swap, Measure.prod_swap⟩)
  rw [show swLeapfrogStep M k m dt =
      e.symm ∘ (fun p : X × Y ↦ e (swKickStep M k (dt / 2) (e.symm p))) ∘
        (fun p : X × Y ↦ e (swDriftStep m dt (e.symm p))) ∘
        (fun p : X × Y ↦ e (swKickStep M k (dt / 2) (e.symm p))) ∘ e
    by funext ζ; simp [Function.comp_apply, swLeapfrogStep, e.symm_apply_apply]]
  exact MeasurePreserving.comp ⟨he_symm_cont.measurable, rfl⟩
    ((hkick_mp (dt / 2)).comp (hdrift_mp.comp ((hkick_mp (dt / 2)).comp he_mp)))

/-! ### Section 3: Periodic Cosine Test-Particle Benchmark and Electric-Field Amplitude -/

/-- Periodic external cosine potential $V_L(q) = 1 - \cos(\kappa q)$ with wave number
$\kappa = 2\pi / L$. -/
def periodicCosinePotential (L q : ℝ) : ℝ := 1 - Real.cos ((2 * Real.pi / L) * q)

/-- Definitional unfolding of `periodicCosinePotential`. -/
theorem periodicCosinePotential_def (L q : ℝ) :
    periodicCosinePotential L q = 1 - Real.cos ((2 * Real.pi / L) * q) := by rfl

/-- $L$-periodicity of `periodicCosinePotential L` for $L \ne 0$. -/
theorem periodic_periodicCosinePotential {L : ℝ} (hL : L ≠ 0) :
    Function.Periodic (periodicCosinePotential L) L := fun q ↦ by
  dsimp only [periodicCosinePotential]
  rw [show (2 * Real.pi / L) * (q + L) = (2 * Real.pi / L) * q + 2 * Real.pi by field_simp [hL],
    Real.cos_add_two_pi]

/-- First spatial derivative $V_L'(q) = \kappa \sin(\kappa q)$. -/
theorem deriv_periodicCosinePotential (L q : ℝ) :
    deriv (periodicCosinePotential L) q =
      (2 * Real.pi / L) * Real.sin ((2 * Real.pi / L) * q) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 * Real.pi / L) * x) (2 * Real.pi / L) q := by
    simpa using (hasDerivAt_id q).const_mul (2 * Real.pi / L)
  exact (((Real.hasDerivAt_cos ((2 * Real.pi / L) * q)).comp q hlin).const_sub 1).congr_deriv
    (by ring) |>.deriv

/-- Second spatial derivative $V_L''(q) = \kappa^2 \cos(\kappa q)$. -/
theorem deriv_deriv_periodicCosinePotential (L q : ℝ) :
    deriv (deriv (periodicCosinePotential L)) q =
      (2 * Real.pi / L) ^ 2 * Real.cos ((2 * Real.pi / L) * q) := by
  rw [show deriv (periodicCosinePotential L) =
      fun x ↦ (2 * Real.pi / L) * Real.sin ((2 * Real.pi / L) * x) from
    funext (deriv_periodicCosinePotential L)]
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 * Real.pi / L) * x) (2 * Real.pi / L) q := by
    simpa using (hasDerivAt_id q).const_mul (2 * Real.pi / L)
  exact (((Real.hasDerivAt_sin ((2 * Real.pi / L) * q)).comp q hlin).const_mul
    (2 * Real.pi / L)).congr_deriv (by ring) |>.deriv

/-- Three-cluster ($3 \times 5 = 15$ degrees of freedom) reduced Scovel–Weinstein Hamiltonian
for the periodic cosine test-particle system:
$$H_{\mathrm{test}}(\widetilde{\bm{\zeta}}) =
  \sum_{a=1}^{3}\left(\frac{\psi_a^{\ast}}{2m} P_a^2 + \frac{1}{m} P_a q_a^{\ast} +
  \psi_a^{\ast}[1 - \cos(\kappa Q_a)] - p_a^{\ast}\kappa\sin(\kappa Q_a)\right).$$ -/
def testParticleSWHamiltonian (L m : ℝ) (ζ : MultiParticleSWPhaseSpace 3 1) : ℝ :=
  let κ := 2 * Real.pi / L
  ∑ a : Fin 3,
    (((ζ a).ψStar / (2 * m)) * ((ζ a).P.ofLp 0) ^ 2 +
      (1 / m) * (ζ a).P.ofLp 0 * (ζ a).qStar.ofLp 0 +
      (ζ a).ψStar * (1 - Real.cos (κ * (ζ a).Q.ofLp 0)) -
      (ζ a).pStar.ofLp 0 * κ * Real.sin (κ * (ζ a).Q.ofLp 0))

/-- Definitional unfolding of `testParticleSWHamiltonian`. -/
theorem testParticleSWHamiltonian_def (L m : ℝ) (ζ : MultiParticleSWPhaseSpace 3 1) :
    testParticleSWHamiltonian L m ζ =
      ∑ a : Fin 3,
        (((ζ a).ψStar / (2 * m)) * ((ζ a).P.ofLp 0) ^ 2 +
          (1 / m) * (ζ a).P.ofLp 0 * (ζ a).qStar.ofLp 0 +
          (ζ a).ψStar * (1 - Real.cos ((2 * Real.pi / L) * (ζ a).Q.ofLp 0)) -
          (ζ a).pStar.ofLp 0 * (2 * Real.pi / L) *
            Real.sin ((2 * Real.pi / L) * (ζ a).Q.ofLp 0)) := by rfl

/-- Dimension count confirming that the 3-cluster 1D1V decorated phase space
`MultiParticleSWPhaseSpace 3 1` has $3 \times 5 = 15$ degrees of freedom. -/
theorem finrank_testParticlePhaseSpace :
    Module.finrank ℝ (MultiParticleSWPhaseSpace 3 1) = 15 := by
  rw [(swPhaseSplitEquiv 3).finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card]; simp

private def testParticleHamDerivCLM (L m : ℝ) (ζ : MultiParticleSWPhaseSpace 3 1) :
    MultiParticleSWPhaseSpace 3 1 →L[ℝ] ℝ :=
  let κ := 2 * Real.pi / L
  ∑ a : Fin 3,
    ((((projP1D a ζ) ^ 2 / (2 * m)) + (1 - Real.cos (κ * projQ1D a ζ))) • projψS1D a +
      ((projψS1D a ζ / m) * projP1D a ζ + (1 / m) * projqS1D a ζ) • projP1D a +
      ((1 / m) * projP1D a ζ) • projqS1D a +
      (projψS1D a ζ * κ * Real.sin (κ * projQ1D a ζ) -
        projpS1D a ζ * κ ^ 2 * Real.cos (κ * projQ1D a ζ)) • projQ1D a -
      (κ * Real.sin (κ * projQ1D a ζ)) • projpS1D a)

private lemma hasFDerivAt_testParticleSWHamiltonian (L m : ℝ)
    (ζ : MultiParticleSWPhaseSpace 3 1) :
    HasFDerivAt (testParticleSWHamiltonian L m) (testParticleHamDerivCLM L m ζ) ζ := by
  let κ := 2 * Real.pi / L
  rw [show testParticleSWHamiltonian L m =
      ∑ a : Fin 3, fun η : MultiParticleSWPhaseSpace 3 1 ↦
        (projψS1D a η / (2 * m)) * (projP1D a η) ^ 2 +
          (1 / m) * projP1D a η * projqS1D a η +
          projψS1D a η * (1 - Real.cos (κ * projQ1D a η)) -
          projpS1D a η * κ * Real.sin (κ * projQ1D a η)
    by ext η; simp [testParticleSWHamiltonian, κ, Finset.sum_apply, projQ1D_apply, projP1D_apply,
      projqS1D_apply, projpS1D_apply, projψS1D_apply]]
  refine HasFDerivAt.sum fun a _ ↦ ?_
  have hlin : HasDerivAt (fun x : ℝ ↦ κ * x) κ (projQ1D a ζ) := by
    simpa using (hasDerivAt_id (projQ1D a ζ)).const_mul κ
  have hcos : HasFDerivAt (fun η ↦ 1 - Real.cos (κ * projQ1D a η))
      ((κ * Real.sin (κ * projQ1D a ζ)) • projQ1D a) ζ :=
    ((((Real.hasDerivAt_cos (κ * projQ1D a ζ)).comp (projQ1D a ζ) hlin).const_sub 1).congr_deriv
      (by ring)).comp_hasFDerivAt ζ (projQ1D a).hasFDerivAt
  have hsin : HasFDerivAt (fun η ↦ Real.sin (κ * projQ1D a η))
      ((κ * Real.cos (κ * projQ1D a ζ)) • projQ1D a) ζ :=
    (((Real.hasDerivAt_sin (κ * projQ1D a ζ)).comp (projQ1D a ζ) hlin).congr_deriv
      (by ring)).comp_hasFDerivAt ζ (projQ1D a).hasFDerivAt
  refine ((((hasFDerivAt_swKinTerm m a ζ).add
    (((projP1D a).hasFDerivAt.const_mul (1 / m)).mul (projqS1D a).hasFDerivAt)).add
    ((projψS1D a).hasFDerivAt.mul hcos)).sub
    (((projpS1D a).hasFDerivAt.mul_const κ).mul hsin)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  dsimp only [testParticleHamDerivCLM, κ]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

/-- **Test-particle equations of motion**: under `multiParticleSWHamVecField`,
`testParticleSWHamiltonian` generates
$$\dot{Q}_a = \frac{P_a}{m}, \quad \dot{P}_a = -\kappa\sin(\kappa Q_a), \quad
  \dot{\psi}_a^{\ast} = 0, \quad \dot{p}_a^{\ast} = -\frac{q_a^{\ast}}{m}, \quad
  \dot{q}_a^{\ast} = p_a^{\ast}\kappa^2\cos(\kappa Q_a).$$ -/
theorem multiParticleSWHamVecField_testParticle (L : ℝ) {m : ℝ} (hm : m ≠ 0)
    (ζ : MultiParticleSWPhaseSpace 3 1) (a : Fin 3) :
    let κ := 2 * Real.pi / L
    multiParticleSWHamVecField (testParticleSWHamiltonian L m) ζ a =
      ReducedSWPhaseSpace.mk ((1 / m) • (ζ a).P)
        ((-κ * Real.sin (κ * (ζ a).Q.ofLp 0)) • EuclideanSpace.single 0 1)
        (((ζ a).pStar.ofLp 0 * κ ^ 2 * Real.cos (κ * (ζ a).Q.ofLp 0)) • EuclideanSpace.single 0 1)
        (-(1 / m) • (ζ a).qStar) 0 := by
  intro κ
  rw [multiParticleSWHamVecField_of_swCoordCLM _ _ _ _ _
    (hasFDerivAt_testParticleSWHamiltonian L m ζ) a]
  refine reducedSWPhaseSpace1_ext ?_ ?_ ?_ ?_ rfl
  · ext j; fin_cases j; simp [projP1D_apply]
  · ext j; fin_cases j; simp [projQ1D_apply, κ]
  · rw [ReducedSWPhaseSpace.qStar_mk, ReducedSWPhaseSpace.qStar_mk]
    have hc : -(projψS1D a ζ * (2 * Real.pi / L) * Real.sin ((2 * Real.pi / L) * projQ1D a ζ) -
          projpS1D a ζ * (2 * Real.pi / L) ^ 2 * Real.cos ((2 * Real.pi / L) * projQ1D a ζ)) +
        (ζ a).ψStar * ((2 * Real.pi / L) * Real.sin ((2 * Real.pi / L) * projQ1D a ζ)) =
        (ζ a).pStar.ofLp 0 * κ ^ 2 * Real.cos (κ * (ζ a).Q.ofLp 0) := by
      dsimp only [projψS1D_apply, projQ1D_apply, projpS1D_apply, κ]; ring
    rw [hc]
  · rw [ReducedSWPhaseSpace.pStar_mk, ReducedSWPhaseSpace.pStar_mk]
    have hc : -((projψS1D a ζ / m) * projP1D a ζ + (1 / m) * projqS1D a ζ) +
        (ζ a).ψStar * ((1 / m) * projP1D a ζ) = -(1 / m) * (ζ a).qStar.ofLp 0 := by
      dsimp only [projψS1D_apply, projP1D_apply, projqS1D_apply]; field_simp [hm]; ring
    rw [hc]; ext j; fin_cases j; simp

/-- Exact conservation of `testParticleSWHamiltonian` and every cluster weight $\psi_a^{\ast}$
along Hamiltonian trajectories of the 3-cluster periodic cosine test-particle system. -/
theorem testParticleSWHamiltonian_conserved (L m : ℝ)
    {γ : ℝ → MultiParticleSWPhaseSpace 3 1}
    (hγ : ∀ t : ℝ,
      HasDerivAt γ (multiParticleSWHamVecField (testParticleSWHamiltonian L m) (γ t)) t)
    (t₁ t₂ : ℝ) :
    testParticleSWHamiltonian L m (γ t₁) = testParticleSWHamiltonian L m (γ t₂) ∧
      ∀ a : Fin 3, (γ t₁ a).ψStar = (γ t₂ a).ψStar :=
  conserved_of_multiParticleSWHamVecField (testParticleSWHamiltonian L m)
    (fun t ↦ (hasFDerivAt_testParticleSWHamiltonian L m (γ t)).differentiableAt) hγ t₁ t₂

/-- Exact conservation of `testParticleSWHamiltonian` and every cluster weight $\psi_a^{\ast}$
along any solution of the explicit 3-cluster periodic cosine test-particle ODE ($m \ne 0$). -/
theorem testParticleSWHamiltonian_conserved_of_ode (L : ℝ) {m : ℝ} (hm : m ≠ 0)
    {γ : ℝ → MultiParticleSWPhaseSpace 3 1}
    (hγ : ∀ t : ℝ, HasDerivAt γ (fun a ↦
      let κ := 2 * Real.pi / L
      ReducedSWPhaseSpace.mk ((1 / m) • (γ t a).P)
        ((-κ * Real.sin (κ * (γ t a).Q.ofLp 0)) • EuclideanSpace.single 0 1)
        (((γ t a).pStar.ofLp 0 * κ ^ 2 * Real.cos (κ * (γ t a).Q.ofLp 0)) •
          EuclideanSpace.single 0 1)
        (-(1 / m) • (γ t a).qStar) 0) t)
    (t₁ t₂ : ℝ) :
    testParticleSWHamiltonian L m (γ t₁) = testParticleSWHamiltonian L m (γ t₂) ∧
      ∀ a : Fin 3, (γ t₁ a).ψStar = (γ t₂ a).ψStar :=
  testParticleSWHamiltonian_conserved L m (fun t ↦ by
    have hvec : (fun a ↦
        let κ := 2 * Real.pi / L
        ReducedSWPhaseSpace.mk ((1 / m) • (γ t a).P)
          ((-κ * Real.sin (κ * (γ t a).Q.ofLp 0)) • EuclideanSpace.single 0 1)
          (((γ t a).pStar.ofLp 0 * κ ^ 2 * Real.cos (κ * (γ t a).Q.ofLp 0)) •
            EuclideanSpace.single 0 1)
          (-(1 / m) • (γ t a).qStar) 0) =
        multiParticleSWHamVecField (testParticleSWHamiltonian L m) (γ t) :=
      funext fun a ↦ (multiParticleSWHamVecField_testParticle L hm (γ t) a).symm
    have ht := hγ t; rwa [hvec] at ht) t₁ t₂

/-- Root-mean-square electric-field amplitude
$E_{\mathrm{amp}} = \bigl(\frac{1}{L}\int_0^L E(q)^2\,dq\bigr)^{1/2}$. -/
def electricFieldAmplitude (L : ℝ) (E : ℝ → ℝ) : ℝ :=
  Real.sqrt ((1 / L) * ∫ q in (0 : ℝ)..L, (E q) ^ 2)

/-- Definitional unfolding of `electricFieldAmplitude`. -/
theorem electricFieldAmplitude_def (L : ℝ) (E : ℝ → ℝ) :
    electricFieldAmplitude L E = Real.sqrt ((1 / L) * ∫ q in (0 : ℝ)..L, (E q) ^ 2) := by rfl

/-- Nonnegativity of `electricFieldAmplitude`. -/
theorem electricFieldAmplitude_nonneg (L : ℝ) (E : ℝ → ℝ) :
    0 ≤ electricFieldAmplitude L E := Real.sqrt_nonneg _

/-- Exact relation between the RMS electric-field amplitude $E_{\mathrm{amp}}$ of $E = -\varphi_h'$
and the electrostatic field energy in $H_h$:
$\frac{L}{2} E_{\mathrm{amp}}(L, -\varphi_h')^2 = \frac{1}{2}\int_0^L (\varphi_h'(q))^2\,dq$. -/
theorem electricFieldAmplitude_sq_mul_half_L {L : ℝ} (hL : 0 < L) (φ_h : ℝ → ℝ) :
    (L / 2) * (electricFieldAmplitude L (fun q ↦ -deriv φ_h q)) ^ 2 =
      (1 / 2) * dirichletForm L φ_h φ_h := by
  have hnonneg : 0 ≤ (1 / L) * ∫ q in (0 : ℝ)..L, (-deriv φ_h q) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
  rw [electricFieldAmplitude_def, dirichletForm_def, Real.sq_sqrt hnonneg,
    show (∫ q in (0 : ℝ)..L, (-deriv φ_h q) ^ 2) = ∫ q in (0 : ℝ)..L, deriv φ_h q * deriv φ_h q
      from intervalIntegral.integral_congr fun q _ ↦ by ring]
  field_simp [hL.ne']

end Papers.arxiv_2605_21794

end
