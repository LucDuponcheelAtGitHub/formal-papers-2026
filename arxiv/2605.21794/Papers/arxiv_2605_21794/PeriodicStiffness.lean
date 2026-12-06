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

public import Papers.arxiv_2605_21794.PeriodicCG
public import Papers.arxiv_2605_21794.PeriodicPoisson1D
public import Papers.arxiv_2605_21794.ScovelWeinsteinBracket
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic $P_1$ Lagrange Basis, Stiffness Matrix, and Neutralized Load Assembly

This module formalizes the 1D1V decorated charge-density pairing, neutrality condition, periodic
$P_1$ Lagrange nodal hat basis, stiffness matrix, and discrete Poisson linear system from Section 5
of Mandela B. Quashie, J. W. Burby, Andrew J. Christlieb, and Qi Tang, *A Structure-Preserving
Decorated Particle Method for the Vlasov-Poisson System* (`arXiv:2605.21794v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21794.decoratedPhasePairing1D`,
  `Papers.arxiv_2605_21794.chargeDensityPairing`,
  `Papers.arxiv_2605_21794.decoratedPhasePairing1D_spatialTest`,
  `Papers.arxiv_2605_21794.chargeDensityNeutrality_iff`: 1D1V monopole–dipole phase-space
  pairing, momentum marginalization onto spatial test functions, and neutrality
  $n_0 L = \sum_a \psi_a^{\ast}$.
* `Papers.arxiv_2605_21794.periodicHatBasis`,
  `Papers.arxiv_2605_21794.p1NodalSynthesis`,
  `Papers.arxiv_2605_21794.eq_p1NodalSynthesis_of_mem_periodicLagrangeSpace`,
  `Papers.arxiv_2605_21794.sum_periodicHatBasis`,
  `Papers.arxiv_2605_21794.sum_deriv_periodicHatBasis`,
  `Papers.arxiv_2605_21794.periodicHatWeight`,
  `Papers.arxiv_2605_21794.integral_p1NodalSynthesis`: periodic $P_1$ Lagrange nodal hat basis,
  nodal synthesis, partition of unity, and positive quadrature weights $w_j = \int_0^L \phi_j$.
* `Papers.arxiv_2605_21794.periodicStiffnessMatrix`,
  `Papers.arxiv_2605_21794.periodicStiffnessMatrix_isSymm`,
  `Papers.arxiv_2605_21794.periodicStiffnessMatrix_posSemidef`,
  `Papers.arxiv_2605_21794.periodicStiffnessMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2605_21794.sum_periodicStiffnessMatrix_mulVec`: symmetric positive semidefinite
  periodic stiffness matrix $A$ with exact 1D kernel $\mathrm{span}\{(1,\dots,1)\}$.
* `Papers.arxiv_2605_21794.periodicLoadVec`,
  `Papers.arxiv_2605_21794.linSys_uncentered_rhs_unsolvable_counterexample`,
  `Papers.arxiv_2605_21794.periodicNeutralLoadVec`,
  `Papers.arxiv_2605_21794.existsUnique_periodicNeutralLinSys`,
  `Papers.arxiv_2605_21794.existsUnique_periodicNeutralLinSys_uniform`: load assembly,
  uncentered-RHS solvability counterexample when $\sum_a \psi_a^{\ast} \ne 0$, and unique
  zero-mean-gauge solvability for the background-neutralized load.

## Source correspondence

* `main.tex`, lines 480–510: 1D1V decorated charge density and neutrality
  constraint.
* `main.tex`, lines 512–549: periodic $P_1$ Lagrange hat basis, stiffness
  matrix $A$, load vector assembly, and zero-mean gauge.

## Formalization notes

* In `main.tex`, lines 534–548 (`\label{eq:lin-sys}` and `\label{eq:rhs-assembly}`), the discrete
  linear system is written as $A\Phi = b$ with
  $b_j = \sum_{a=1}^{N_p} [\psi_a^{\ast}\phi_j(Q_a) - p_a^{\ast}\phi_j'(Q_a)]$ (omitting the
  constant background term $-n_0\int_0^L \phi_j(q)\,dq$ from `\label{eq:poisson}` and
  `\label{eq:galerkin}`). Because $\mathbf{1}^{\mathrm{T}} A\Phi = 0$ for every $\Phi$ whereas
  $\mathbf{1}^{\mathrm{T}} b = \sum_{a=1}^{N_p} \psi_a^{\ast}$, $A\Phi = b$ has no solution
  whenever $\sum_{a=1}^{N_p} \psi_a^{\ast} \ne 0$ (witnessed by
  `linSys_uncentered_rhs_unsolvable_counterexample`). Subtracting the neutralizing background
  $\tilde{b}_j = b_j - n_0\int_0^L \phi_j(q)\,dq$ with $n_0 = (\sum_a \psi_a^{\ast})/L$ restores
  $\mathbf{1}^{\mathrm{T}}\tilde{b} = 0$ and yields unique solvability under the zero-mean gauge
  $\sum_j w_j\Phi_j = 0$ (`existsUnique_periodicNeutralLinSys`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2605_21794

/-! ### Section 1: 1D1V Charge Density Pairing and Neutrality -/

/-- Distributional pairing of an $N_p$-decorated-particle 1D1V phase-space configuration
$\widetilde{\bm{\zeta}} \in \mathcal{P}_2^{N_p}(d=1)$ against a phase-space observable $h(q, p)$:
$\sum_{a=1}^{N_p}\bigl(\psi_a^{\ast} h(Q_a, P_a) - p_a^{\ast} \partial_q h(Q_a, P_a) +
q_a^{\ast} \partial_p h(Q_a, P_a)\bigr)$. -/
def decoratedPhasePairing1D (N_p : ℕ) (ζ : MultiParticleSWPhaseSpace N_p 1)
    (h : ℝ × ℝ → ℝ) : ℝ :=
  ∑ a : Fin N_p,
    ((ζ a).ψStar * h ((ζ a).Q.ofLp 0, (ζ a).P.ofLp 0) -
      (ζ a).pStar.ofLp 0 * deriv (fun q ↦ h (q, (ζ a).P.ofLp 0)) ((ζ a).Q.ofLp 0) +
      (ζ a).qStar.ofLp 0 * deriv (fun p ↦ h ((ζ a).Q.ofLp 0, p)) ((ζ a).P.ofLp 0))

/-- Definitional unfolding of `decoratedPhasePairing1D`. -/
theorem decoratedPhasePairing1D_def (N_p : ℕ) (ζ : MultiParticleSWPhaseSpace N_p 1)
    (h : ℝ × ℝ → ℝ) :
    decoratedPhasePairing1D N_p ζ h =
      ∑ a : Fin N_p,
        ((ζ a).ψStar * h ((ζ a).Q.ofLp 0, (ζ a).P.ofLp 0) -
          (ζ a).pStar.ofLp 0 * deriv (fun q ↦ h (q, (ζ a).P.ofLp 0)) ((ζ a).Q.ofLp 0) +
          (ζ a).qStar.ofLp 0 * deriv (fun p ↦ h ((ζ a).Q.ofLp 0, p)) ((ζ a).P.ofLp 0)) := by
  rfl

/-- Spatial pairing of the 1D decorated charge density
$\rho(q) = \sum_{a=1}^{N_p}\bigl(\psi_a^{\ast}\delta(q - Q_a) + p_a^{\ast}\delta'(q - Q_a)\bigr)$
against $v : \mathbb{R} \to \mathbb{R}$:
$\langle \rho, v \rangle =
  \sum_{a=1}^{N_p}\bigl(\psi_a^{\ast} v(Q_a) - p_a^{\ast} v'(Q_a)\bigr)$. -/
def chargeDensityPairing (N_p : ℕ) (Q ψStar pStar : Fin N_p → ℝ) (v : ℝ → ℝ) : ℝ :=
  ∑ a : Fin N_p, (ψStar a * v (Q a) - pStar a * deriv v (Q a))

/-- Definitional unfolding of `chargeDensityPairing`. -/
theorem chargeDensityPairing_def (N_p : ℕ) (Q ψStar pStar : Fin N_p → ℝ) (v : ℝ → ℝ) :
    chargeDensityPairing N_p Q ψStar pStar v =
      ∑ a : Fin N_p, (ψStar a * v (Q a) - pStar a * deriv v (Q a)) := by
  rfl

/-- **Momentum marginalization of the 1D1V decorated distribution**: pairing
`decoratedPhasePairing1D` against a momentum-independent spatial test function $(q, p) \mapsto v(q)$
eliminates the $q_a^{\ast}\partial_p$ terms and equals `chargeDensityPairing`. -/
theorem decoratedPhasePairing1D_spatialTest (N_p : ℕ) (ζ : MultiParticleSWPhaseSpace N_p 1)
    (v : ℝ → ℝ) :
    decoratedPhasePairing1D N_p ζ (fun z ↦ v z.1) =
      chargeDensityPairing N_p
        (fun a ↦ (ζ a).Q.ofLp 0) (fun a ↦ (ζ a).ψStar) (fun a ↦ (ζ a).pStar.ofLp 0) v :=
  Finset.sum_congr rfl fun a _ ↦ by
    dsimp only; rw [deriv_const, mul_zero, add_zero]

/-- Invariance of `chargeDensityPairing` under integer period shifts $Q_a \mapsto Q_a + k_a L$
for any $L$-periodic spatial test function $v$. -/
theorem chargeDensityPairing_periodic_shift {L : ℝ} (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (k : Fin N_p → ℤ) {v : ℝ → ℝ}
    (hv_per : Function.Periodic v L) :
    chargeDensityPairing N_p (fun a ↦ Q a + (k a : ℝ) * L) ψStar pStar v =
      chargeDensityPairing N_p Q ψStar pStar v :=
  Finset.sum_congr rfl fun a _ ↦ by
    dsimp only; rw [hv_per.int_mul (k a) (Q a), hv_per.deriv.int_mul (k a) (Q a)]

/-- Pairing the 1D decorated charge density against the constant test function $1$ extracts
the total monopole charge $\sum_{a=1}^{N_p} \psi_a^{\ast}$. -/
@[simp]
theorem chargeDensityPairing_const_one (N_p : ℕ) (Q ψStar pStar : Fin N_p → ℝ) :
    chargeDensityPairing N_p Q ψStar pStar (fun _ ↦ 1) = ∑ a : Fin N_p, ψStar a :=
  Finset.sum_congr rfl fun a _ ↦ by
    dsimp only; rw [deriv_const _ (1 : ℝ), mul_zero, sub_zero, mul_one]

/-- **Compatibility / neutrality condition**: the net charge pairing
$\langle \rho - n_0, 1 \rangle = \langle \rho, 1 \rangle - n_0 \int_0^L 1\,dq$ vanishes if and
only if $n_0 L = \sum_{a=1}^{N_p} \psi_a^{\ast}$. -/
theorem chargeDensityNeutrality_iff (L : ℝ) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (n₀ : ℝ) :
    chargeDensityPairing N_p Q ψStar pStar (fun _ ↦ 1) -
        n₀ * (∫ _ in (0 : ℝ)..L, (1 : ℝ)) = 0 ↔
      n₀ * L = ∑ a : Fin N_p, ψStar a := by
  rw [chargeDensityPairing_const_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one, sub_eq_zero, eq_comm]

/-! ### Section 2: Periodic $P_1$ Nodal Hat Basis, Stiffness Matrix, and Linear System -/

/-- Periodic Kronecker nodal indicator on $\mathbb{R}$ equal to $1$ at $q_j + m L$
($m \in \mathbb{Z}$) and $0$ elsewhere. -/
def hatNodeIndicator {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) (q : ℝ) : ℝ := by
  classical
  exact if ∃ m : ℤ, q = M.nodes j.castSucc + (m : ℝ) * L then 1 else 0

private lemma hatNodeIndicator_periodic {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) :
    Function.Periodic (hatNodeIndicator M j) L := by
  classical
  intro q; dsimp only [hatNodeIndicator]
  have heq : (∃ m : ℤ, q + L = M.nodes j.castSucc + (m : ℝ) * L) ↔
      ∃ m : ℤ, q = M.nodes j.castSucc + (m : ℝ) * L :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by push_cast; linarith⟩,
     fun ⟨m, hm⟩ ↦ ⟨m + 1, by push_cast; linarith⟩⟩
  simp only [heq]

private lemma hatNodeIndicator_nodes_castSucc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (j i : Fin N) :
    hatNodeIndicator M j (M.nodes i.castSucc) = if i = j then 1 else 0 := by
  classical
  dsimp only [hatNodeIndicator]
  have hiff : (∃ m : ℤ, M.nodes i.castSucc = M.nodes j.castSucc + (m : ℝ) * L) ↔ i = j := by
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ h ▸ ⟨0, by simp⟩⟩
    have hi0 := M.nodes_nonneg i.castSucc
    have hj0 := M.nodes_nonneg j.castSucc
    have hiL : M.nodes i.castSucc < L :=
      (M.nodes_castSucc_lt_succ i).trans_le (M.nodes_le_L i.succ)
    have hjL : M.nodes j.castSucc < L :=
      (M.nodes_castSucc_lt_succ j).trans_le (M.nodes_le_L j.succ)
    have hm_gt : (-1 : ℤ) < m := by
      exact_mod_cast (mul_lt_mul_iff_left₀ M.pos_L).mp (by linarith : (-1 : ℝ) * L < (m : ℝ) * L)
    have hm_lt : m < (1 : ℤ) := by
      exact_mod_cast (mul_lt_mul_iff_left₀ M.pos_L).mp (by linarith : (m : ℝ) * L < (1 : ℝ) * L)
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact Fin.castSucc_injective N (M.strictMono_nodes.injective hm)
  simp only [hiff]

private lemma hatNodeIndicator_last {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) :
    hatNodeIndicator M j (M.nodes (Fin.last N)) =
      if (⟨0, M.one_le_N⟩ : Fin N) = j then 1 else 0 := by
  have hper := hatNodeIndicator_periodic M j 0
  rw [zero_add] at hper
  rw [M.nodes_last, hper]
  simpa [M.nodes_zero] using hatNodeIndicator_nodes_castSucc M j ⟨0, M.one_le_N⟩

/-- Periodic $P_1$ Lagrange nodal hat basis function $\phi_j$ in `periodicLagrangeSpace M 1`
associated with mesh node $q_j$ ($j \in \mathrm{Fin}\ N$). -/
def periodicHatBasis {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) : ℝ → ℝ :=
  nodalInterpP1 M (hatNodeIndicator M j)

/-- Definitional unfolding of `periodicHatBasis`. -/
theorem periodicHatBasis_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) :
    periodicHatBasis M j = nodalInterpP1 M (hatNodeIndicator M j) := by rfl

/-- Each periodic $P_1$ hat basis function belongs to `periodicLagrangeSpace M 1`. -/
theorem periodicHatBasis_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) :
    periodicHatBasis M j ∈ periodicLagrangeSpace M 1 :=
  nodalInterpP1_mem_periodicLagrangeSpace M (by simpa using hatNodeIndicator_periodic M j 0)

/-- Nodal Kronecker delta property of `periodicHatBasis` at interior/left nodes $q_i$ ($i < N$). -/
@[simp]
theorem periodicHatBasis_nodes_castSucc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j i : Fin N) :
    periodicHatBasis M j (M.nodes i.castSucc) = if i = j then 1 else 0 := by
  rw [periodicHatBasis, nodalInterpP1_nodes M (by simpa using hatNodeIndicator_periodic M j 0)
    i.castSucc, hatNodeIndicator_nodes_castSucc]

/-- Periodic boundary value of `periodicHatBasis` at $q_N = L$. -/
@[simp]
theorem periodicHatBasis_nodes_last {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) :
    periodicHatBasis M j (M.nodes (Fin.last N)) =
      if (⟨0, M.one_le_N⟩ : Fin N) = j then 1 else 0 := by
  rw [periodicHatBasis, nodalInterpP1_nodes M (by simpa using hatNodeIndicator_periodic M j 0)
    (Fin.last N), hatNodeIndicator_last]

/-- Nodal synthesis operator $\Phi \mapsto \sum_{j=0}^{N-1} \Phi_j \phi_j$ in
`periodicLagrangeSpace M 1`. -/
def p1NodalSynthesis {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Φ : Fin N → ℝ) (q : ℝ) : ℝ :=
  ∑ j : Fin N, Φ j * periodicHatBasis M j q

/-- Definitional unfolding of `p1NodalSynthesis`. -/
theorem p1NodalSynthesis_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Φ : Fin N → ℝ) (q : ℝ) :
    p1NodalSynthesis M Φ q = ∑ j : Fin N, Φ j * periodicHatBasis M j q := by rfl

/-- Every nodal synthesis $\sum_{j=0}^{N-1} \Phi_j \phi_j$ belongs to
`periodicLagrangeSpace M 1`. -/
theorem p1NodalSynthesis_mem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Φ : Fin N → ℝ) :
    p1NodalSynthesis M Φ ∈ periodicLagrangeSpace M 1 := by
  rw [show p1NodalSynthesis M Φ = ∑ j : Fin N, Φ j • periodicHatBasis M j by
    ext q; simp [p1NodalSynthesis, Finset.sum_apply, smul_eq_mul]]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (periodicHatBasis_mem M j)

/-- Nodal evaluation of `p1NodalSynthesis`: $(\sum_j \Phi_j \phi_j)(q_i) = \Phi_i$. -/
@[simp]
theorem p1NodalSynthesis_nodes_castSucc {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (Φ : Fin N → ℝ) (i : Fin N) :
    p1NodalSynthesis M Φ (M.nodes i.castSucc) = Φ i := by simp [p1NodalSynthesis]

private lemma elemPoly_one_eq_zero_of_nodes_zero {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M 1)
    (hnodes : ∀ i : Fin N, v (M.nodes i.castSucc) = 0)
    (hlast : v (M.nodes (Fin.last N)) = 0) (i : Fin N) :
    elemPoly M 1 v hv i = 0 := by
  let p := elemPoly M 1 v hv i
  have hnd : p.natDegree ≤ 1 :=
    Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp (elemPoly_mem_degreeLE M 1 v hv i))
  have hp_lin : ∀ q : ℝ, p.eval q = p.coeff 0 + p.coeff 1 * q := fun q ↦ by
    rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [pow_one, mul_comm]
  have hpL : p.eval (M.nodes i.castSucc) = 0 := by
    rw [eval_elemPoly_eq_on_elemIcc M 1 v hv i
      (by rw [M.elemIcc_def]; exact ⟨le_rfl, (M.nodes_castSucc_lt_succ i).le⟩), hnodes i]
  have hpR : p.eval (M.nodes i.succ) = 0 := by
    rw [eval_elemPoly_eq_on_elemIcc M 1 v hv i
      (by rw [M.elemIcc_def]; exact ⟨(M.nodes_castSucc_lt_succ i).le, le_rfl⟩)]
    by_cases hlast_i : i.1 + 1 = N
    · rw [show i.succ = Fin.last N from Fin.ext hlast_i, hlast]
    · let i' : Fin N := ⟨i.1 + 1, by omega⟩
      rw [show i.succ = i'.castSucc from Fin.ext rfl, hnodes i']
  have h1 := hp_lin (M.nodes i.castSucc); rw [hpL] at h1
  have h2 := hp_lin (M.nodes i.succ); rw [hpR] at h2
  have hc1 : p.coeff 1 = 0 :=
    (mul_eq_zero.mp
      (by linarith : p.coeff 1 * (M.nodes i.succ - M.nodes i.castSucc) = 0)).resolve_right
      (M.elemLen_pos i).ne'
  have hc0 : p.coeff 0 = 0 := by rw [hc1, zero_mul, add_zero] at h1; exact h1.symm
  exact poly_eq_zero_of_eval_eq_zero_on_Icc (M.nodes_castSucc_lt_succ i) fun q _ ↦ by
    rw [hp_lin q, hc0, hc1, zero_mul, add_zero]

/-- Any function in `periodicLagrangeSpace M 1` vanishing at all nodes $q_0, \dots, q_{N-1}$ is
identically zero. -/
theorem eq_zero_of_mem_periodicLagrangeSpace_one_of_nodes {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M 1)
    (hnodes : ∀ i : Fin N, v (M.nodes i.castSucc) = 0) :
    v = 0 := by
  have hv_props := mem_periodicLagrangeSpace_iff.mp hv
  have hlast : v (M.nodes (Fin.last N)) = 0 := by
    rw [M.nodes_last, show v L = v 0 by simpa using hv_props.2.1 0]
    simpa [M.nodes_zero] using hnodes ⟨0, M.one_le_N⟩
  have hp0 := elemPoly_one_eq_zero_of_nodes_zero M hv hnodes hlast
  have hmean : ∫ q in (0 : ℝ)..L, v q = 0 := by
    rw [M.integral_zero_to_L_eq_sum_elem (hv_props.1.intervalIntegrable 0 L)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcongr : EqOn v (fun _ ↦ (0 : ℝ)) (uIcc (M.nodes i.castSucc) (M.nodes i.succ)) := by
      rw [uIcc_of_le (M.nodes_castSucc_lt_succ i).le]; intro q hq
      rw [← eval_elemPoly_eq_on_elemIcc M 1 v hv i (by rwa [M.elemIcc_def]), hp0 i,
        Polynomial.eval_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hdir0 : dirichletForm L v v = 0 := by
    rw [dirichletForm_def, integral_deriv_mul_deriv_eq_sum_elem M 1 hv hv]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hp0 i]
  exact (dirichletForm_eq_zero_iff_of_mem_periodicCGSpace M 1
    (mem_periodicCGSpace_iff.mpr ⟨hv, hmean⟩)).mp hdir0

/-- **Unique nodal expansion** in `periodicLagrangeSpace M 1`: every $v_h \in V_h^{(1)}$ equals
$\sum_{j=0}^{N-1} v_h(q_j)\,\phi_j$. -/
theorem eq_p1NodalSynthesis_of_mem_periodicLagrangeSpace {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    {v : ℝ → ℝ} (hv : v ∈ periodicLagrangeSpace M 1) :
    v = p1NodalSynthesis M (fun j ↦ v (M.nodes j.castSucc)) := by
  rw [← sub_eq_zero]
  exact eq_zero_of_mem_periodicLagrangeSpace_one_of_nodes M
    (Submodule.sub_mem _ hv (p1NodalSynthesis_mem M _)) fun i ↦ by simp

/-- **Partition of unity** for the periodic $P_1$ hat basis: $\sum_{j=0}^{N-1} \phi_j(q) = 1$. -/
@[simp]
theorem sum_periodicHatBasis {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (q : ℝ) :
    ∑ j : Fin N, periodicHatBasis M j q = 1 := by
  simpa [p1NodalSynthesis] using
    (congrFun (eq_p1NodalSynthesis_of_mem_periodicLagrangeSpace M
      (const_mem_periodicLagrangeSpace M 1 1)) q).symm

/-- Constant nodal vector synthesis: $\sum_{j=0}^{N-1} c\,\phi_j(q) = c$. -/
@[simp]
theorem p1NodalSynthesis_const {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (c : ℝ) (q : ℝ) :
    p1NodalSynthesis M (fun _ ↦ c) q = c := by simp [p1NodalSynthesis, ← Finset.mul_sum]

/-- Derivative partition-of-zero identity: $\sum_{j=0}^{N-1} \phi_j'(q) = 0$ at every non-nodal
$q \in [0, L)$. -/
theorem sum_deriv_periodicHatBasis {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {q : ℝ}
    (hq : q ∈ Ico 0 L) (hnode : ¬ M.IsMeshNode q) :
    ∑ j : Fin N, deriv (periodicHatBasis M j) q = 0 := by
  have hd : HasDerivAt (∑ j : Fin N, periodicHatBasis M j)
      (∑ j : Fin N, deriv (periodicHatBasis M j) q) q :=
    HasDerivAt.sum fun j _ ↦
      (differentiableAt_of_not_isMeshNode M 1 (periodicHatBasis_mem M j) hq hnode).hasDerivAt
  rw [show (∑ j : Fin N, periodicHatBasis M j) = fun _ ↦ (1 : ℝ) by ext x; simp [Finset.sum_apply]]
    at hd
  exact ((hasDerivAt_const q (1 : ℝ)).unique hd).symm

/-- Nodal quadrature weight $w_j = \int_0^L \phi_j(q)\,dq$ of the $j$-th periodic $P_1$ hat basis
function. -/
def periodicHatWeight {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) : ℝ :=
  ∫ q in (0 : ℝ)..L, periodicHatBasis M j q

/-- Definitional unfolding of `periodicHatWeight`. -/
theorem periodicHatWeight_def {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) :
    periodicHatWeight M j = ∫ q in (0 : ℝ)..L, periodicHatBasis M j q := by rfl

private lemma integral_periodicHatBasis_elem {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (j i : Fin N) :
    (∫ q in M.nodes i.castSucc..M.nodes i.succ, periodicHatBasis M j q) =
      M.elemLen i *
        (periodicHatBasis M j (M.nodes i.castSucc) +
          periodicHatBasis M j (M.nodes i.succ)) / 2 := by
  have hg : hatNodeIndicator M j L = hatNodeIndicator M j 0 := by
    simpa using hatNodeIndicator_periodic M j 0
  let a := M.nodes i.castSucc
  let b := M.nodes i.succ
  let m := (hatNodeIndicator M j b - hatNodeIndicator M j a) / M.elemLen i
  have hcongr :
      EqOn (periodicHatBasis M j) (fun q ↦ hatNodeIndicator M j a + m * (q - a)) (uIcc a b) := by
    rw [uIcc_of_le (M.nodes_castSucc_lt_succ i).le]; intro q hq
    exact nodalInterpP1_eq_on_elemIcc M hg i (by rwa [M.elemIcc_def])
  have hint_sub : (∫ q in a..b, (q - a)) = (b - a) ^ 2 / 2 := by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ (t - a) ^ 2 / 2) (x - a) x := fun x _ ↦ by
      simpa using (((hasDerivAt_id x).sub_const a).pow 2).div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable a b)]
    ring
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ hatNodeIndicator M j a) volume a b :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun q : ℝ ↦ m * (q - a)) volume a b :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_sub, smul_eq_mul,
    periodicHatBasis, nodalInterpP1_nodes M hg i.castSucc, nodalInterpP1_nodes M hg i.succ,
    (M.elemLen_def i).symm]
  dsimp only [m, a, b]
  field_simp [(M.elemLen_pos i).ne']
  ring

/-- Positivity of every periodic hat weight: $w_j = \int_0^L \phi_j(q)\,dq > 0$. -/
theorem periodicHatWeight_pos {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (j : Fin N) :
    0 < periodicHatWeight M j := by
  have hφ := (mem_periodicLagrangeSpace_iff.mp (periodicHatBasis_mem M j)).1
  have hnode_nn : ∀ k : Fin (N + 1), 0 ≤ periodicHatBasis M j (M.nodes k) :=
    Fin.lastCases (by rw [periodicHatBasis_nodes_last]; split_ifs <;> norm_num)
      (fun i ↦ by rw [periodicHatBasis_nodes_castSucc]; split_ifs <;> norm_num)
  rw [periodicHatWeight_def, M.integral_zero_to_L_eq_sum_elem (hφ.intervalIntegrable 0 L)]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · rw [integral_periodicHatBasis_elem]
    have hL := hnode_nn i.castSucc
    have hR := hnode_nn i.succ
    have hlen := M.elemLen_pos i
    positivity
  · rw [integral_periodicHatBasis_elem, periodicHatBasis_nodes_castSucc]
    simp only [↓reduceIte]
    have hR := hnode_nn j.succ
    have hlen := M.elemLen_pos j
    positivity

/-- The periodic hat weights partition the domain length: $\sum_{j=0}^{N-1} w_j = L$. -/
@[simp]
theorem sum_periodicHatWeight {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) :
    ∑ j : Fin N, periodicHatWeight M j = L := by
  simp only [periodicHatWeight_def]
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦
    (mem_periodicLagrangeSpace_iff.mp (periodicHatBasis_mem M j)).1.intervalIntegrable 0 L,
    show (fun q ↦ ∑ j : Fin N, periodicHatBasis M j q) = fun _ ↦ (1 : ℝ) from
      funext (sum_periodicHatBasis M),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- On a uniform mesh of $N$ elements, every nodal weight equals $w_j = L / N$. -/
@[simp]
theorem periodicHatWeight_uniformPeriodicMesh (L : ℝ) (N : ℕ) (hL : 0 < L) (hN : 1 ≤ N)
    (j : Fin N) :
    periodicHatWeight (uniformPeriodicMesh L N hL hN) j = L / (N : ℝ) := by
  let M := uniformPeriodicMesh L N hL hN
  rw [periodicHatWeight_def, M.integral_zero_to_L_eq_sum_elem
    ((mem_periodicLagrangeSpace_iff.mp (periodicHatBasis_mem M j)).1.intervalIntegrable 0 L)]
  dsimp only [M]
  simp only [integral_periodicHatBasis_elem, uniformPeriodicMesh_elemLen]
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsumL : (∑ i : Fin N, periodicHatBasis (uniformPeriodicMesh L N hL hN) j
      ((uniformPeriodicMesh L N hL hN).nodes i.castSucc)) = 1 := by
    simp_rw [periodicHatBasis_nodes_castSucc]
    simp
  let σ : Fin N ≃ Fin N :=
    { toFun := fun i ↦ ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩
      invFun := fun i ↦ ⟨(i.1 + N - 1) % N, Nat.mod_lt _ hN⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp; by_cases h1 : i.1 + 1 < N
        · rw [Nat.mod_eq_of_lt h1, show i.1 + 1 + N - 1 = i.1 + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have hi : i.1 + 1 = N := by omega
          rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hN zero_lt_one)]; omega)
      right_inv := fun i ↦ Fin.ext (by
        dsimp; by_cases h0 : i.1 = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hN zero_lt_one),
            show N - 1 + 1 = N by omega, Nat.mod_self]
        · have hlt : i.1 + N - 1 = (i.1 - 1) + N := by omega
          rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < N),
            show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]) }
  have hsumR : (∑ i : Fin N, periodicHatBasis (uniformPeriodicMesh L N hL hN) j
      ((uniformPeriodicMesh L N hL hN).nodes i.succ)) = 1 := by
    have hterm : ∀ i : Fin N, periodicHatBasis (uniformPeriodicMesh L N hL hN) j
        ((uniformPeriodicMesh L N hL hN).nodes i.succ) = if σ i = j then 1 else 0 := fun i ↦ by
      by_cases hlt : i.1 + 1 < N
      · let i' : Fin N := ⟨i.1 + 1, hlt⟩
        rw [show i.succ = i'.castSucc from Fin.ext rfl,
          show σ i = i' from Fin.ext (Nat.mod_eq_of_lt hlt), periodicHatBasis_nodes_castSucc]
      · have hsucc : i.succ = Fin.last N := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; omega)
        have hσ : σ i = ⟨0, hN⟩ := Fin.ext (by
          dsimp [σ]; rw [show i.1 + 1 = N by omega, Nat.mod_self])
        rw [hsucc, hσ, periodicHatBasis_nodes_last]
    simp_rw [hterm]
    rw [Equiv.sum_comp σ (fun k : Fin N ↦ if k = j then (1 : ℝ) else 0)]
    simp
  rw [hsumL, hsumR]
  ring

/-- Quadrature formula for `p1NodalSynthesis`:
$\int_0^L \bigl(\sum_j \Phi_j \phi_j(q)\bigr)\,dq = \sum_{j=0}^{N-1} w_j \Phi_j$. -/
theorem integral_p1NodalSynthesis {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Φ : Fin N → ℝ) :
    (∫ q in (0 : ℝ)..L, p1NodalSynthesis M Φ q) =
      ∑ j : Fin N, periodicHatWeight M j * Φ j := by
  dsimp only [p1NodalSynthesis, periodicHatWeight]
  have hint : ∀ j : Fin N,
      IntervalIntegrable (fun q ↦ Φ j * periodicHatBasis M j q) volume 0 L := fun j ↦
    ((mem_periodicLagrangeSpace_iff.mp (periodicHatBasis_mem M j)).1.const_mul
      (Φ j)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm]

private lemma deriv_subMean_eq (L : ℝ) (w : ℝ → ℝ) : deriv (subMean L w) = deriv w :=
  funext fun _ ↦ by
    have hsub : subMean L w = fun x ↦ w x - (1 / L) * ∫ s in (0 : ℝ)..L, w s :=
      funext (subMean_def L w)
    rw [hsub, deriv_sub_const]

/-- Periodic $P_1$ stiffness matrix $A \in \mathbb{R}^{N \times N}$ with entries
$A_{ij} = \int_0^L \phi_i'(q)\,\phi_j'(q)\,dq$. -/
def periodicStiffnessMatrix {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ dirichletForm L (periodicHatBasis M i) (periodicHatBasis M j)

/-- Entrywise evaluation of `periodicStiffnessMatrix`. -/
@[simp]
theorem periodicStiffnessMatrix_apply {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (i j : Fin N) :
    periodicStiffnessMatrix M i j =
      dirichletForm L (periodicHatBasis M i) (periodicHatBasis M j) := by rfl

/-- Symmetry $A^{\mathrm{T}} = A$ of the periodic stiffness matrix. -/
theorem periodicStiffnessMatrix_isSymm {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) :
    (periodicStiffnessMatrix M).IsSymm := funext₂ fun i j ↦
  dirichletForm_comm L (periodicHatBasis M j) (periodicHatBasis M i)

/-- Bilinear identity $\Phi^{\mathrm{T}} A \Psi = a(\sum_i \Phi_i \phi_i, \sum_j \Psi_j \phi_j)$
relating the stiffness matrix to the Dirichlet form on $V_h^{(1)}$. -/
theorem periodicStiffnessMatrix_dotProduct_mulVec {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (Φ Ψ : Fin N → ℝ) :
    dotProduct Φ (periodicStiffnessMatrix M *ᵥ Ψ) =
      dirichletForm L (p1NodalSynthesis M Φ) (p1NodalSynthesis M Ψ) := by
  let b : Fin N → periodicCGSpace M 1 := fun j ↦
    ⟨subMean L (periodicHatBasis M j), subMean_mem_periodicCGSpace M 1 (periodicHatBasis_mem M j)⟩
  have hsub_syn : ∀ X : Fin N → ℝ,
      (⟨subMean L (p1NodalSynthesis M X),
        subMean_mem_periodicCGSpace M 1 (p1NodalSynthesis_mem M X)⟩ : periodicCGSpace M 1) =
        ∑ i : Fin N, X i • b i := fun X ↦ by
    ext q; change subMean L (p1NodalSynthesis M X) q = (∑ i : Fin N, X i • b i).1 q
    rw [subMean_def, integral_p1NodalSynthesis, p1NodalSynthesis_def, Submodule.coe_sum,
      Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [b, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, subMean_def,
        periodicHatWeight_def]
      ring
  have hbilin : dirichletForm L (subMean L (p1NodalSynthesis M Φ))
      (subMean L (p1NodalSynthesis M Ψ)) =
      ∑ i : Fin N, ∑ j : Fin N, Φ i * (Ψ j * dirichletForm L (b i).1 (b j).1) := by
    let uΦ : periodicCGSpace M 1 :=
      ⟨subMean L (p1NodalSynthesis M Φ),
        subMean_mem_periodicCGSpace M 1 (p1NodalSynthesis_mem M Φ)⟩
    let uΨ : periodicCGSpace M 1 :=
      ⟨subMean L (p1NodalSynthesis M Ψ),
        subMean_mem_periodicCGSpace M 1 (p1NodalSynthesis_mem M Ψ)⟩
    rw [← dirichletBilinForm_apply M 1 uΦ uΨ,
      show uΦ = ∑ i : Fin N, Φ i • b i from hsub_syn Φ,
      show uΨ = ∑ i : Fin N, Ψ i • b i from hsub_syn Ψ, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, dirichletBilinForm_apply]
      ring
  simp only [dirichletForm_def, deriv_subMean_eq] at hbilin
  rw [dirichletForm_def, hbilin]
  simp only [dotProduct, Matrix.mulVec, periodicStiffnessMatrix, b, dirichletForm_def,
    deriv_subMean_eq, Finset.mul_sum, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic energy identity
$\Phi^{\mathrm{T}} A \Phi = \int_0^L ((\sum_j \Phi_j \phi_j)')^2\,dq$. -/
theorem periodicStiffnessMatrix_quadForm {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Φ : Fin N → ℝ) :
    dotProduct Φ (periodicStiffnessMatrix M *ᵥ Φ) =
      dirichletForm L (p1NodalSynthesis M Φ) (p1NodalSynthesis M Φ) :=
  periodicStiffnessMatrix_dotProduct_mulVec M Φ Φ

/-- Positive semidefiniteness of the periodic $P_1$ stiffness matrix $A \succeq 0$. -/
theorem periodicStiffnessMatrix_posSemidef {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) :
    (periodicStiffnessMatrix M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨periodicStiffnessMatrix_isSymm M, fun Φ ↦ by
    rw [star_trivial, periodicStiffnessMatrix_quadForm]
    exact dirichletForm_nonneg M 1 (p1NodalSynthesis_mem M Φ)⟩

/-- **Exact 1D kernel characterization** of the periodic stiffness matrix: $A \Phi = 0$ if and
only if $\Phi = c\,\mathbf{1}$ for some $c \in \mathbb{R}$, i.e.
$\ker A = \mathrm{span}\{(1, \dots, 1)\}$. -/
theorem periodicStiffnessMatrix_mulVec_eq_zero_iff {L : ℝ} {N : ℕ} (M : PeriodicMesh L N)
    (Φ : Fin N → ℝ) :
    periodicStiffnessMatrix M *ᵥ Φ = 0 ↔ ∃ c : ℝ, Φ = fun _ ↦ c := by
  constructor
  · intro hzero
    have hquad : dotProduct Φ (periodicStiffnessMatrix M *ᵥ Φ) = 0 := by rw [hzero, dotProduct_zero]
    rw [periodicStiffnessMatrix_quadForm] at hquad
    have hu0 : subMean L (p1NodalSynthesis M Φ) = 0 :=
      (dirichletForm_eq_zero_iff_of_mem_periodicCGSpace M 1
        (subMean_mem_periodicCGSpace M 1 (p1NodalSynthesis_mem M Φ))).mp
        (by simpa [dirichletForm_def, deriv_subMean_eq] using hquad)
    refine ⟨(1 / L) * ∫ s in (0 : ℝ)..L, p1NodalSynthesis M Φ s, funext fun i ↦ ?_⟩
    have hval := congrFun hu0 (M.nodes i.castSucc)
    change subMean L (p1NodalSynthesis M Φ) (M.nodes i.castSucc) = 0 at hval
    rw [subMean_def, p1NodalSynthesis_nodes_castSucc] at hval
    linarith
  · rintro ⟨c, rfl⟩; ext i
    have hdot : dotProduct (Pi.single i (1 : ℝ)) (periodicStiffnessMatrix M *ᵥ (fun _ ↦ c)) =
        (periodicStiffnessMatrix M *ᵥ (fun _ ↦ c)) i := by simp [dotProduct, Pi.single_apply]
    rw [Pi.zero_apply, ← hdot, periodicStiffnessMatrix_dotProduct_mulVec, dirichletForm_def,
      show p1NodalSynthesis M (fun _ ↦ c) = fun _ ↦ c from funext (p1NodalSynthesis_const M c)]
    simp

/-- Compatibility sum $\sum_{i=0}^{N-1} (A\Phi)_i = 0$ for every nodal vector $\Phi$. -/
@[simp]
theorem sum_periodicStiffnessMatrix_mulVec {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) (Φ : Fin N → ℝ) :
    ∑ i : Fin N, (periodicStiffnessMatrix M *ᵥ Φ) i = 0 := by
  have h1 : dotProduct (fun _ : Fin N ↦ (1 : ℝ)) (periodicStiffnessMatrix M *ᵥ Φ) =
      ∑ i : Fin N, (periodicStiffnessMatrix M *ᵥ Φ) i := by simp only [dotProduct, one_mul]
  have hconst : p1NodalSynthesis M (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) :=
    funext (p1NodalSynthesis_const M 1)
  rw [← h1, periodicStiffnessMatrix_dotProduct_mulVec, dirichletForm_def, hconst]
  simp

/-- Uncentered discrete right-hand side load vector
$b_j = \sum_{a=1}^{N_p}\bigl[\psi_a^{\ast}\phi_j(Q_a) - p_a^{\ast}\phi_j'(Q_a)\bigr]$. -/
def periodicLoadVec {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (Q ψStar pStar : Fin N_p → ℝ) : Fin N → ℝ :=
  fun j ↦ chargeDensityPairing N_p Q ψStar pStar (periodicHatBasis M j)

/-- Entrywise unfolding of `periodicLoadVec`. -/
theorem periodicLoadVec_apply {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (Q ψStar pStar : Fin N_p → ℝ) (j : Fin N) :
    periodicLoadVec M Q ψStar pStar j =
      chargeDensityPairing N_p Q ψStar pStar (periodicHatBasis M j) := by rfl

/-- Sum of the uncentered load vector entries for non-nodal particles $Q_a \in [0, L)$ equals the
total monopole charge $\sum_{a=1}^{N_p} \psi_a^{\ast}$. -/
theorem sum_periodicLoadVec {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) :
    ∑ j : Fin N, periodicLoadVec M Q ψStar pStar j = ∑ a : Fin N_p, ψStar a := by
  dsimp only [periodicLoadVec, chargeDensityPairing]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_periodicHatBasis M (Q a),
      sum_deriv_periodicHatBasis M (hQ a) (hnode a), mul_one, mul_zero, sub_zero]

/-- **Counterexample witness for the uncentered discrete linear system**:
on the $N = 2$ uniform mesh on $[0, 1]$ with a single neutral-background particle ($N_p = 1$,
$Q_0 = 1/4$, $\psi_0^{\ast} = 1$, $p_0^{\ast} = 0$, $n_0 = 1$), the uncentered linear system
$A \Phi = b$ has **no** solution $\Phi \in \mathbb{R}^2$ because $\sum_j (A\Phi)_j = 0$ while
$\sum_j b_j = \psi_0^{\ast} = 1 \ne 0$. -/
theorem linSys_uncentered_rhs_unsolvable_counterexample :
    let L : ℝ := 1; let N : ℕ := 2
    let M := uniformPeriodicMesh L N (by norm_num [L]) (by norm_num [N])
    let Q : Fin 1 → ℝ := fun _ ↦ 1 / 4; let ψStar : Fin 1 → ℝ := fun _ ↦ 1
    let pStar : Fin 1 → ℝ := fun _ ↦ 0
    (1 : ℝ) * L = ∑ a : Fin 1, ψStar a ∧
      ¬ ∃ Φ : Fin N → ℝ, periodicStiffnessMatrix M *ᵥ Φ = periodicLoadVec M Q ψStar pStar := by
  intro L N M Q ψStar pStar
  have hQ : ∀ a : Fin 1, Q a ∈ Ico 0 L := fun a ↦ by fin_cases a; norm_num [Q, L]
  have hnode : ∀ a : Fin 1, ¬ M.IsMeshNode (Q a) := fun a ↦ by
    fin_cases a; rw [M.isMeshNode_def]; rintro ⟨j, hj⟩
    rw [uniformPeriodicMesh_nodes] at hj; fin_cases j <;> norm_num [Q, L, N] at hj
  refine ⟨by norm_num [L, ψStar], fun ⟨Φ, hΦ⟩ ↦ ?_⟩
  have hsumL := sum_periodicStiffnessMatrix_mulVec M Φ
  have hsumR := sum_periodicLoadVec M Q hQ hnode ψStar pStar
  rw [hΦ] at hsumL
  norm_num [ψStar] at hsumR
  linarith

/-- Background-neutralized load vector $\tilde{b}_j = b_j - n_0 \int_0^L \phi_j(q)\,dq$ where
$n_0 = (\sum_{a=1}^{N_p} \psi_a^{\ast}) / L$. -/
def periodicNeutralLoadVec {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (Q ψStar pStar : Fin N_p → ℝ) : Fin N → ℝ :=
  fun j ↦ periodicLoadVec M Q ψStar pStar j -
    ((∑ a : Fin N_p, ψStar a) / L) * periodicHatWeight M j

/-- Entrywise unfolding of `periodicNeutralLoadVec`. -/
theorem periodicNeutralLoadVec_apply {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (Q ψStar pStar : Fin N_p → ℝ) (j : Fin N) :
    periodicNeutralLoadVec M Q ψStar pStar j =
      periodicLoadVec M Q ψStar pStar j -
        ((∑ a : Fin N_p, ψStar a) / L) * periodicHatWeight M j := by rfl

/-- Compatibility sum $\sum_{j=0}^{N-1} \tilde{b}_j = 0$ for the neutralized load vector. -/
@[simp]
theorem sum_periodicNeutralLoadVec {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) :
    ∑ j : Fin N, periodicNeutralLoadVec M Q ψStar pStar j = 0 := by
  dsimp only [periodicNeutralLoadVec]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_periodicHatWeight,
    sum_periodicLoadVec M Q hQ hnode ψStar pStar, div_mul_cancel₀ _ M.pos_L.ne', sub_self]

/-- On a uniform mesh of $N$ elements,
$\tilde{b}_j = b_j - \frac{1}{N}\sum_{\ell=0}^{N-1} b_\ell$. -/
theorem periodicNeutralLoadVec_uniformPeriodicMesh (L : ℝ) (N : ℕ) (hL : 0 < L) (hN : 1 ≤ N)
    {N_p : ℕ} (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L)
    (hnode : ∀ a, ¬ (uniformPeriodicMesh L N hL hN).IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) (j : Fin N) :
    periodicNeutralLoadVec (uniformPeriodicMesh L N hL hN) Q ψStar pStar j =
      periodicLoadVec (uniformPeriodicMesh L N hL hN) Q ψStar pStar j -
        (1 / (N : ℝ)) * ∑ l : Fin N,
          periodicLoadVec (uniformPeriodicMesh L N hL hN) Q ψStar pStar l := by
  let M := uniformPeriodicMesh L N hL hN
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  dsimp only [periodicNeutralLoadVec]
  rw [periodicHatWeight_uniformPeriodicMesh L N hL hN j,
    sum_periodicLoadVec M Q hQ hnode ψStar pStar]
  congr 1
  field_simp [hL.ne', hN_ne]

/-- **Existence and uniqueness for the neutralized discrete linear system**:
for any periodic mesh $M$ and non-nodal particles $Q_a \in [0, L)$, there exists a unique nodal
vector $\Phi \in \mathbb{R}^N$ satisfying $A\Phi = \tilde{b}$ and the zero-mean gauge
$\sum_{j=0}^{N-1} w_j \Phi_j = 0$, and its nodal synthesis $\sum_j \Phi_j \phi_j$ coincides with
the $P_1$ Galerkin solution `cgMultiParticleApprox M 1 Q hQ hnode ψStar pStar`. -/
theorem existsUnique_periodicNeutralLinSys {L : ℝ} {N : ℕ} (M : PeriodicMesh L N) {N_p : ℕ}
    (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L) (hnode : ∀ a, ¬ M.IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) :
    ∃! Φ : Fin N → ℝ,
      periodicStiffnessMatrix M *ᵥ Φ = periodicNeutralLoadVec M Q ψStar pStar ∧
      (∑ j : Fin N, periodicHatWeight M j * Φ j = 0) ∧
      p1NodalSynthesis M Φ = cgMultiParticleApprox M 1 Q hQ hnode ψStar pStar := by
  let φ_h := cgMultiParticleApprox M 1 Q hQ hnode ψStar pStar
  have hφ_sol := (isCGMultiParticleSol_def M 1 _ _ _ _).mp
    (isCGMultiParticleSol_cgMultiParticleApprox M 1 Q hQ hnode ψStar pStar)
  have hφ_cg := mem_periodicCGSpace_iff.mp hφ_sol.1
  let Φ₀ : Fin N → ℝ := fun j ↦ φ_h (M.nodes j.castSucc)
  have hsyn : p1NodalSynthesis M Φ₀ = φ_h :=
    (eq_p1NodalSynthesis_of_mem_periodicLagrangeSpace M hφ_cg.1).symm
  have hgauge : ∑ j : Fin N, periodicHatWeight M j * Φ₀ j = 0 := by
    rw [← integral_p1NodalSynthesis, hsyn, hφ_cg.2]
  have hsys : periodicStiffnessMatrix M *ᵥ Φ₀ = periodicNeutralLoadVec M Q ψStar pStar := by
    ext i
    let eᵢ : Fin N → ℝ := Pi.single i 1
    have hdot : dotProduct eᵢ (periodicStiffnessMatrix M *ᵥ Φ₀) =
        (periodicStiffnessMatrix M *ᵥ Φ₀) i := by simp [dotProduct, eᵢ, Pi.single_apply]
    have hsyn_e : p1NodalSynthesis M eᵢ = periodicHatBasis M i := by
      ext q; simp [p1NodalSynthesis, eᵢ, Pi.single_apply]
    rw [← hdot, periodicStiffnessMatrix_dotProduct_mulVec, hsyn_e, hsyn,
      dirichletForm_comm L (periodicHatBasis M i) φ_h]
    let ψᵢ := subMean L (periodicHatBasis M i)
    have hdir_eq : dirichletForm L φ_h (periodicHatBasis M i) =
        ∫ q in (0 : ℝ)..L, deriv φ_h q * deriv ψᵢ q := by
      simp only [dirichletForm_def, ψᵢ, deriv_subMean_eq]
    rw [hdir_eq, hφ_sol.2 ψᵢ (subMean_mem_periodicCGSpace M 1 (periodicHatBasis_mem M i))]
    dsimp only [periodicNeutralLoadVec, periodicLoadVec, chargeDensityPairing]
    simp only [ψᵢ, subMean_def, periodicHatWeight_def, deriv_subMean_eq, mul_sub, sub_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  refine ⟨Φ₀, ⟨hsys, hgauge, hsyn⟩, fun Ψ ⟨hΨ_sys, hΨ_gauge, _⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := (periodicStiffnessMatrix_mulVec_eq_zero_iff M (Ψ - Φ₀)).mp
    (by rw [Matrix.mulVec_sub, hΨ_sys, hsys, sub_self])
  have hc0 : c = 0 := by
    have hsum_diff : ∑ j : Fin N, periodicHatWeight M j * (Ψ j - Φ₀ j) = 0 := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hΨ_gauge, hgauge, sub_self]
    have hcongr : (∑ j : Fin N, periodicHatWeight M j * (Ψ j - Φ₀ j)) =
        ∑ j : Fin N, periodicHatWeight M j * c :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hj := congrFun hc j; dsimp only [Pi.sub_apply] at hj; rw [hj]
    rw [hcongr, ← Finset.sum_mul, sum_periodicHatWeight] at hsum_diff
    exact (mul_eq_zero.mp hsum_diff).resolve_left M.pos_L.ne'
  ext j
  have hj := congrFun hc j
  dsimp only [Pi.sub_apply] at hj
  linarith [hj, hc0]

/-- **Uniform-mesh specialization**: on a uniform mesh of $N$ elements, $A\Phi = \tilde{b}$ has a
unique solution under the standard zero-mean vector gauge $\mathbf{1}^{\mathrm{T}}\Phi = 0$. -/
theorem existsUnique_periodicNeutralLinSys_uniform (L : ℝ) (N : ℕ) (hL : 0 < L) (hN : 1 ≤ N)
    {N_p : ℕ} (Q : Fin N_p → ℝ) (hQ : ∀ a, Q a ∈ Ico 0 L)
    (hnode : ∀ a, ¬ (uniformPeriodicMesh L N hL hN).IsMeshNode (Q a))
    (ψStar pStar : Fin N_p → ℝ) :
    ∃! Φ : Fin N → ℝ,
      periodicStiffnessMatrix (uniformPeriodicMesh L N hL hN) *ᵥ Φ =
        periodicNeutralLoadVec (uniformPeriodicMesh L N hL hN) Q ψStar pStar ∧
      (∑ j : Fin N, Φ j = 0) ∧
      p1NodalSynthesis (uniformPeriodicMesh L N hL hN) Φ =
        cgMultiParticleApprox (uniformPeriodicMesh L N hL hN) 1 Q hQ hnode ψStar pStar := by
  let M := uniformPeriodicMesh L N hL hN
  have hLN_ne : L / (N : ℝ) ≠ 0 := by positivity
  obtain ⟨Φ₀, ⟨h1, h2, h3⟩, huniq⟩ := existsUnique_periodicNeutralLinSys M Q hQ hnode ψStar pStar
  have hgauge_iff : ∀ Φ : Fin N → ℝ,
      (∑ j : Fin N, periodicHatWeight M j * Φ j = 0) ↔ (∑ j : Fin N, Φ j = 0) := fun Φ ↦ by
    dsimp only [M]
    simp only [periodicHatWeight_uniformPeriodicMesh L N hL hN, ← Finset.mul_sum,
      mul_eq_zero, hLN_ne, false_or]
  exact ⟨Φ₀, ⟨h1, (hgauge_iff Φ₀).mp h2, h3⟩,
    fun Φ ⟨hΦ1, hΦ2, hΦ3⟩ ↦ huniq Φ ⟨hΦ1, (hgauge_iff Φ).mpr hΦ2, hΦ3⟩⟩

end Papers.arxiv_2605_21794

end
