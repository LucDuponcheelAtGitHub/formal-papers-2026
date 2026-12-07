module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Kinch, Xiaozhe Hu, Yilong Huang,
   Martine Dyring Hansen, Sunniva Meltzer, Nathaniel Donald Hamlin, David Sirajuddin, Eric C.
   Cyr, Nathaniel Trask, "A Hybridizable Neural Time Integrator for Stable Autoregressive
   Forecasting", arXiv:2604.21101 (v1), https://arxiv.org/abs/2604.21101v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21101.MixedFEM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Summation by Parts, Energy Preservation, and Energy Dissipation

Proofs of the single-interval and multi-rollout discrete and variational summation-by-parts
identities, exact discrete energy preservation for conservative and piecewise-constant projected
nonlinearities, exact Hamiltonian preservation for constant forcing, and discrete energy
dissipation for general and linear-damping dissipative perturbations.

## Main declarations

* `Papers.arxiv_2604_21101.RolloutTrajectory`:
  coupled multi-rollout sequence of mixed Galerkin steps satisfying interface continuity
  $J_{i+1,0} = J_{i,M}$ and $\lambda_{i+1,i+1} = \lambda_{i,i+1}$.
* `Papers.arxiv_2604_21101.discrete_sbp_single`,
  `Papers.arxiv_2604_21101.discrete_sbp_single_zero_bc`,
  `Papers.arxiv_2604_21101.fin_sum_telescope`,
  `Papers.arxiv_2604_21101.discrete_sbp_global`,
  `Papers.arxiv_2604_21101.variational_sbp_single`,
  `Papers.arxiv_2604_21101.variational_sbp_global`:
  single-interval and global telescoping matrix and $L^2$-variational summation-by-parts
  identities (Lemma 1).
* `Papers.arxiv_2604_21101.single_rollout_kinetic_increment`,
  `Papers.arxiv_2604_21101.discrete_energy_preservation_single`,
  `Papers.arxiv_2604_21101.discrete_energy_preservation`,
  `Papers.arxiv_2604_21101.cellAvgProj`,
  `Papers.arxiv_2604_21101.discrete_energy_preservation_projected`,
  `Papers.arxiv_2604_21101.discrete_energy_preservation_const_forcing`:
  exact discrete energy preservation across $N$ rollouts for conservative, projected, and constant
  forcing (Theorem 2 and Remarks 2–3).
* `Papers.arxiv_2604_21101.dissipative_eq_iff_ansatz`,
  `Papers.arxiv_2604_21101.discrete_energy_dissipation`,
  `Papers.arxiv_2604_21101.discrete_energy_dissipation_of_ansatz`,
  `Papers.arxiv_2604_21101.discrete_energy_dissipation_projected`,
  `Papers.arxiv_2604_21101.discrete_energy_dissipation_linear_damping`:
  equivalence between the trajectory ansatz on `nHat` and Eq. (15), and
  non-positivity of total discrete energy variation under dissipative bilinear forcing
  (Theorem 3, linear-damping specialization, and Remark 5).

## Source notes

* `main_ncs.tex` (`arXiv:2604.21101v1`):
  * Section 4 (Lemma 1, Eqs. (4)–(5)):
    the interior cell-difference sum runs over `Fin (M - 1)` (indices `0 .. M - 2`) and the
    right-hand boundary pairing is the mortar difference `lambdaRight * v_M - lambdaLeft * v_0`.
  * Section 4 & Appendix C.2 (Theorem 2, lines 233–238, 603–663):
    the exact discrete potential work is
    $\sum_{k=0}^{M-1} V'(u_{i,k}) \int_{t_{i,k}}^{t_{i,k+1}} J_i(t)\,\mathrm{d}t$ (or with
    `cellAvgProj` for general $V'(u) \notin \mathcal{Q}_h^i$, line 642), which simplifies to the
    mortar difference for constant forcing (line 646).
  * Section 4 & Appendix C.3 (Theorem 3, lines 246–259, 665–709):
    general positive-semidefinite bilinear form $a_i$, linear damping example
    $a_i(p, q) = \beta_i (p, q)_{L^2}$ (line 670), and Remark 5 (lines 707–709);
    matching `(J_i', q) - (N, q) = 0` with Eq. (15) requires
    `(N, q) = -a_i(π J, q) + (V'(u), q)` rather than the printed signs at lines 253 and 672.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21101

open MeasureTheory Matrix Finset
open scoped BigOperators

/-! ### Internal Helpers -/

private lemma incidenceMatrix_mulVec_apply {M : ℕ} (v : Fin (M + 1) → ℝ) (k : Fin M) :
    (incidenceMatrix M *ᵥ v) k = v k.succ - v k.castSucc := by
  classical
  simp only [mulVec, dotProduct, FiniteElement.WhitneyDeRham.incidenceMatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ ({k.succ, k.castSucc} : Finset (Fin (M + 1))))]
  · rw [Finset.sum_pair (by simp [Fin.ext_iff])]
    simp; ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hj.1 (Fin.ext h)
    have h2 : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hj.2 (Fin.ext h)
    simp [h1, h2]

private lemma dotProduct_incidenceMatrix_transpose {M : ℕ} (u : Fin M → ℝ)
    (v : Fin (M + 1) → ℝ) :
    dotProduct v ((incidenceMatrix M)ᵀ *ᵥ u) = ∑ k : Fin M, u k * (v k.succ - v k.castSucc) := by
  rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
  simp only [dotProduct, incidenceMatrix_mulVec_apply]

/-! ### Coupled Multi-Rollout Trajectory -/

/-- A sequence of `N ≥ 1` sequential mixed Galerkin rollouts on uniform subgrids of size `M ≥ 1`
with nodal flux continuity `J_{i+1,0} = J_{i,M}` and mortar continuity
`lambda_{i+1,i+1} = lambda_{i,i+1}`. -/
structure RolloutTrajectory where
  /-- Number of rollout domains `N`. -/ N : ℕ
  /-- Positivity of `N`. -/ hN : 0 < N
  /-- Template uniform subgrid on each rollout interval. -/ grid : UniformGrid
  /-- Nodal `P_1` flux coefficients `J_{i,k}`. -/ jHat : Fin N → Fin (grid.M + 1) → ℝ
  /-- Cell `dgP_0` state coefficients `u_{i,k}`. -/ uHat : Fin N → Fin grid.M → ℝ
  /-- Left endpoint mortar `lambda_{i,i}`. -/ lambdaLeft : Fin N → ℝ
  /-- Right endpoint mortar `lambda_{i,i+1}`. -/ lambdaRight : Fin N → ℝ
  /-- Modal nonlinearity `N_hat(u_i, J_i; theta)`. -/ nHat : Fin N → Fin grid.M → ℝ
  /-- Mixed Galerkin equations hold on every rollout `i : Fin N`. -/
  step_eq : ∀ i : Fin N,
    IsMixedGalerkinStep grid.M grid.step (jHat i) (uHat i) (lambdaLeft i) (lambdaRight i) (nHat i)
  /-- Continuity of `J` across rollout interfaces: `J_{i+1,0} = J_{i,M}`. -/
  j_cont : ∀ (i : ℕ) (hi : i + 1 < N),
    jHat ⟨i + 1, hi⟩ 0 = jHat ⟨i, by omega⟩ (Fin.last grid.M)
  /-- Continuity of mortar variables across rollout interfaces:
  `lambda_{i+1,i+1} = lambda_{i,i+1}`. -/
  lambda_cont : ∀ (i : ℕ) (hi : i + 1 < N),
    lambdaLeft ⟨i + 1, hi⟩ = lambdaRight ⟨i, by omega⟩

/-! ### Discrete and Variational Summation by Parts (Lemma 1) -/

/-- Single-interval discrete summation-by-parts formula (Lemma 1, Eq. (4)):
for any solution of the mixed Galerkin flux equation and any `v ∈ V_h^i`,
`v^T M_V J + ∑_{k=0}^{M-2} (u_k - u_{k+1}) v_{k+1} + u_{M-1} v_M - u_0 v_0 =
  lambdaRight * v_M - lambdaLeft * v_0`. -/
theorem discrete_sbp_single {M : ℕ} (hM : 0 < M) {h : ℝ}
    {jHat : Fin (M + 1) → ℝ} {uHat : Fin M → ℝ}
    {lambdaLeft lambdaRight : ℝ} {nHat : Fin M → ℝ}
    (hstep : IsMixedGalerkinStep M h jHat uHat lambdaLeft lambdaRight nHat)
    (vHat : Fin (M + 1) → ℝ) :
    dotProduct vHat (massVMatrix M h *ᵥ jHat) +
      (∑ k : Fin (M - 1),
        (uHat ⟨(k : ℕ), by omega⟩ - uHat ⟨(k : ℕ) + 1, by omega⟩) *
          vHat ⟨(k : ℕ) + 1, by omega⟩) +
      uHat ⟨M - 1, by omega⟩ * vHat (Fin.last M) - uHat ⟨0, hM⟩ * vHat 0 =
      lambdaRight * vHat (Fin.last M) - lambdaLeft * vHat 0 := by
  have hdot := congrArg (dotProduct vHat) hstep.flux_eq
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_zero, smul_eq_mul,
    dotProduct_eLast, dotProduct_eFirst] at hdot
  rw [dotProduct_incidenceMatrix_transpose, abel_summation_p0_p1 hM] at hdot
  linarith

/-- Homogeneous boundary specialization of `discrete_sbp_single`: when `vHat 0 = 0` and
`vHat (Fin.last M) = 0`, the boundary mortar terms vanish identically. -/
theorem discrete_sbp_single_zero_bc {M : ℕ} (hM : 0 < M) {h : ℝ}
    {jHat : Fin (M + 1) → ℝ} {uHat : Fin M → ℝ}
    {lambdaLeft lambdaRight : ℝ} {nHat : Fin M → ℝ}
    (hstep : IsMixedGalerkinStep M h jHat uHat lambdaLeft lambdaRight nHat)
    (vHat : Fin (M + 1) → ℝ) (hv0 : vHat 0 = 0) (hvM : vHat (Fin.last M) = 0) :
    dotProduct vHat (massVMatrix M h *ᵥ jHat) +
      (∑ k : Fin (M - 1),
        (uHat ⟨(k : ℕ), by omega⟩ - uHat ⟨(k : ℕ) + 1, by omega⟩) *
          vHat ⟨(k : ℕ) + 1, by omega⟩) = 0 := by
  have hsbp := discrete_sbp_single hM hstep vHat
  rw [hv0, hvM] at hsbp
  linarith

/-- Telescoping sum lemma on `Fin N` for `N ≥ 1`. -/
theorem fin_sum_telescope {N : ℕ} (hN : 0 < N) (a b : Fin N → ℝ)
    (hcont : ∀ (i : ℕ) (hi : i + 1 < N), a ⟨i + 1, hi⟩ = b ⟨i, by omega⟩) :
    ∑ i : Fin N, (b i - a i) = b ⟨N - 1, by omega⟩ - a ⟨0, hN⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ihn (Nat.succ_pos n) (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
      (fun i hi ↦ hcont i (by omega))
    have hc : a (Fin.last (n + 1)) = b (Fin.last n).castSucc := hcont n (by omega)
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).castSucc = ⟨0, Nat.succ_pos (n + 1)⟩ := rfl
    have hlast1 : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)).castSucc = (Fin.last n).castSucc := by
      ext; simp
    have hlast2 : (⟨n + 1 + 1 - 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
      ext; simp
    rw [h0, hlast1] at hprev
    rw [hlast2, hprev, hc]
    ring

/-- Global multi-rollout discrete summation-by-parts formula (Lemma 1,
Eq. (5)): summing `discrete_sbp_single` across `N` rollouts telescopes
the interior interface mortars to `lambda_{N-1,N} v_{N-1,M} - lambda_{0,0} v_{0,0}`. -/
theorem discrete_sbp_global (traj : RolloutTrajectory)
    (vHat : Fin traj.N → Fin (traj.grid.M + 1) → ℝ)
    (hv_cont : ∀ (i : ℕ) (hi : i + 1 < traj.N),
      vHat ⟨i + 1, hi⟩ 0 = vHat ⟨i, by omega⟩ (Fin.last traj.grid.M)) :
    ∑ i : Fin traj.N,
      (dotProduct (vHat i) (massVMatrix traj.grid.M traj.grid.step *ᵥ traj.jHat i) +
        (∑ k : Fin (traj.grid.M - 1),
          (traj.uHat i ⟨(k : ℕ), by omega⟩ - traj.uHat i ⟨(k : ℕ) + 1, by omega⟩) *
            vHat i ⟨(k : ℕ) + 1, by omega⟩) +
        traj.uHat i ⟨traj.grid.M - 1, Nat.sub_lt traj.grid.hM zero_lt_one⟩ *
          vHat i (Fin.last traj.grid.M) -
        traj.uHat i ⟨0, traj.grid.hM⟩ * vHat i 0) =
      traj.lambdaRight ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ *
          vHat ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ (Fin.last traj.grid.M) -
        traj.lambdaLeft ⟨0, traj.hN⟩ * vHat ⟨0, traj.hN⟩ 0 := by
  have hterm : ∀ i : Fin traj.N,
      dotProduct (vHat i) (massVMatrix traj.grid.M traj.grid.step *ᵥ traj.jHat i) +
        (∑ k : Fin (traj.grid.M - 1),
          (traj.uHat i ⟨(k : ℕ), by omega⟩ - traj.uHat i ⟨(k : ℕ) + 1, by omega⟩) *
            vHat i ⟨(k : ℕ) + 1, by omega⟩) +
        traj.uHat i ⟨traj.grid.M - 1, Nat.sub_lt traj.grid.hM zero_lt_one⟩ *
          vHat i (Fin.last traj.grid.M) -
        traj.uHat i ⟨0, traj.grid.hM⟩ * vHat i 0 =
      traj.lambdaRight i * vHat i (Fin.last traj.grid.M) - traj.lambdaLeft i * vHat i 0 :=
    fun i ↦ discrete_sbp_single traj.grid.hM (traj.step_eq i) (vHat i)
  simp_rw [hterm]
  exact fin_sum_telescope traj.hN
    (fun i ↦ traj.lambdaLeft i * vHat i 0)
    (fun i ↦ traj.lambdaRight i * vHat i (Fin.last traj.grid.M))
    (fun i hi ↦ by rw [traj.lambda_cont i hi, hv_cont i hi])

/-- Single-interval continuous `L^2`-variational summation-by-parts formula (Lemma 1,
Eq. (4)) written directly with the integral `∫_a^b J(t) v(t) dt`. -/
theorem variational_sbp_single (g : UniformGrid)
    {jHat : Fin (g.M + 1) → ℝ} {uHat : Fin g.M → ℝ}
    {lambdaLeft lambdaRight : ℝ} {nHat : Fin g.M → ℝ}
    (hstep : IsMixedGalerkinStep g.M g.step jHat uHat lambdaLeft lambdaRight nHat)
    (vHat : Fin (g.M + 1) → ℝ) :
    (∫ t in g.a..g.b, g.evalP1 jHat t * g.evalP1 vHat t) +
      (∑ k : Fin (g.M - 1),
        (uHat ⟨(k : ℕ), by omega⟩ - uHat ⟨(k : ℕ) + 1, by omega⟩) *
          vHat ⟨(k : ℕ) + 1, by omega⟩) +
      uHat ⟨g.M - 1, Nat.sub_lt g.hM zero_lt_one⟩ * vHat (Fin.last g.M) -
        uHat ⟨0, g.hM⟩ * vHat 0 =
      lambdaRight * vHat (Fin.last g.M) - lambdaLeft * vHat 0 := by
  rw [massV_inner g jHat vHat]
  exact discrete_sbp_single g.hM hstep vHat

/-- Global multi-rollout continuous `L^2`-variational summation-by-parts formula (Lemma 1,
Eq. (5)) telescoping across `N` rollouts. -/
theorem variational_sbp_global (traj : RolloutTrajectory)
    (vHat : Fin traj.N → Fin (traj.grid.M + 1) → ℝ)
    (hv_cont : ∀ (i : ℕ) (hi : i + 1 < traj.N),
      vHat ⟨i + 1, hi⟩ 0 = vHat ⟨i, by omega⟩ (Fin.last traj.grid.M)) :
    ∑ i : Fin traj.N,
      ((∫ t in traj.grid.a..traj.grid.b,
          traj.grid.evalP1 (traj.jHat i) t * traj.grid.evalP1 (vHat i) t) +
        (∑ k : Fin (traj.grid.M - 1),
          (traj.uHat i ⟨(k : ℕ), by omega⟩ - traj.uHat i ⟨(k : ℕ) + 1, by omega⟩) *
            vHat i ⟨(k : ℕ) + 1, by omega⟩) +
        traj.uHat i ⟨traj.grid.M - 1, Nat.sub_lt traj.grid.hM zero_lt_one⟩ *
          vHat i (Fin.last traj.grid.M) -
        traj.uHat i ⟨0, traj.grid.hM⟩ * vHat i 0) =
      traj.lambdaRight ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ *
          vHat ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ (Fin.last traj.grid.M) -
        traj.lambdaLeft ⟨0, traj.hN⟩ * vHat ⟨0, traj.hN⟩ 0 := by
  simp_rw [massV_inner traj.grid]
  exact discrete_sbp_global traj vHat hv_cont

/-! ### Discrete Energy Preservation (Theorem 2) -/

private lemma dotProduct_l2ProjToP0_incidence (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ) :
    dotProduct (g.l2ProjToP0 jHat) (incidenceMatrix g.M *ᵥ jHat) =
      jHat (Fin.last g.M) ^ 2 / 2 - jHat 0 ^ 2 / 2 := by
  simp only [dotProduct, UniformGrid.l2ProjToP0_apply, incidenceMatrix_mulVec_apply]
  have hcell : ∀ k : Fin g.M,
      (jHat k.castSucc + jHat k.succ) / 2 * (jHat k.succ - jHat k.castSucc) =
        jHat k.succ ^ 2 / 2 - jHat k.castSucc ^ 2 / 2 := fun k ↦ by ring
  simp_rw [hcell]
  have htel := fin_sum_telescope g.hM
    (fun k : Fin g.M ↦ jHat k.castSucc ^ 2 / 2)
    (fun k : Fin g.M ↦ jHat k.succ ^ 2 / 2)
    (fun _ _ ↦ rfl)
  have h0 : (⟨0, g.hM⟩ : Fin g.M).castSucc = 0 := rfl
  have hlast : (⟨g.M - 1, Nat.sub_lt g.hM zero_lt_one⟩ : Fin g.M).succ = Fin.last g.M :=
    Fin.ext (Nat.sub_add_cancel g.hM)
  rwa [h0, hlast] at htel

private lemma dotProduct_l2ProjToP0_massQ (g : UniformGrid) (jHat : Fin (g.M + 1) → ℝ)
    (w : Fin g.M → ℝ) :
    dotProduct (g.l2ProjToP0 jHat) (massQMatrix g.M g.step *ᵥ w) =
      ∑ k : Fin g.M, w k * ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t := by
  simp_rw [g.intervalIntegral_evalP1_cell jHat]
  simp only [dotProduct, UniformGrid.l2ProjToP0_apply, mulVec,
    FiniteElement.WhitneyDeRham.massQMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro j _ hjk; simp [Ne.symm hjk]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-- Single-rollout kinetic energy increment identity:
testing `momentum_eq` with `l2ProjToP0` yields
`(J_{i,M}^2 - J_{i,0}^2) / 2 = ∑_{k=0}^{M-1} N_{i,k} ∫_{t_{i,k}}^{t_{i,k+1}} J_i(t) dt`. -/
theorem single_rollout_kinetic_increment (g : UniformGrid)
    {jHat : Fin (g.M + 1) → ℝ} {uHat : Fin g.M → ℝ}
    {lambdaLeft lambdaRight : ℝ} {nHat : Fin g.M → ℝ}
    (hstep : IsMixedGalerkinStep g.M g.step jHat uHat lambdaLeft lambdaRight nHat) :
    (jHat (Fin.last g.M) ^ 2 - jHat 0 ^ 2) / 2 =
      ∑ k : Fin g.M, nHat k * ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t := by
  have h := congrArg (dotProduct (g.l2ProjToP0 jHat)) hstep.momentum_eq
  rw [dotProduct_l2ProjToP0_incidence, dotProduct_l2ProjToP0_massQ] at h
  linarith

/-- Single-rollout discrete energy preservation for conservative forcing `N_{i,k} = dV (u_{i,k})`
(Theorem 2, Eq. (6)). -/
theorem discrete_energy_preservation_single (g : UniformGrid) (dV : ℝ → ℝ)
    {jHat : Fin (g.M + 1) → ℝ} {uHat : Fin g.M → ℝ}
    {lambdaLeft lambdaRight : ℝ} {nHat : Fin g.M → ℝ}
    (hstep : IsMixedGalerkinStep g.M g.step jHat uHat lambdaLeft lambdaRight nHat)
    (hcons : ∀ k : Fin g.M, nHat k = dV (uHat k)) :
    (jHat (Fin.last g.M) ^ 2 / 2 - jHat 0 ^ 2 / 2) -
      ∑ k : Fin g.M, dV (uHat k) *
        ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t = 0 := by
  have hkin := single_rollout_kinetic_increment g hstep
  simp_rw [hcons] at hkin
  linarith

private lemma rollout_kinetic_telescope (traj : RolloutTrajectory) :
    (traj.jHat ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ (Fin.last traj.grid.M) ^ 2 / 2 -
      traj.jHat ⟨0, traj.hN⟩ 0 ^ 2 / 2) =
    ∑ i : Fin traj.N,
      (traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) :=
  (fin_sum_telescope traj.hN
    (fun i ↦ traj.jHat i 0 ^ 2 / 2)
    (fun i ↦ traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2)
    (fun i hi ↦ by rw [traj.j_cont i hi])).symm

/-- Global multi-rollout discrete energy preservation across `N` rollouts for conservative
forcing `N_{i,k} = dV (u_{i,k})` (Theorem 2):
`[‖J‖^2 / 2]_{t_0}^{t_N} - ∑_i ∑_k V'(u_{i,k}) ∫_{t_{i,k}}^{t_{i,k+1}} J_i(t) dt = 0`. -/
theorem discrete_energy_preservation (traj : RolloutTrajectory) (dV : ℝ → ℝ)
    (hcons : ∀ (i : Fin traj.N) (k : Fin traj.grid.M), traj.nHat i k = dV (traj.uHat i k)) :
    (traj.jHat ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ (Fin.last traj.grid.M) ^ 2 / 2 -
      traj.jHat ⟨0, traj.hN⟩ 0 ^ 2 / 2) -
      ∑ i : Fin traj.N, ∑ k : Fin traj.grid.M,
        dV (traj.uHat i k) *
          ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
            traj.grid.evalP1 (traj.jHat i) t = 0 := by
  rw [rollout_kinetic_telescope traj, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i _ ↦
    discrete_energy_preservation_single traj.grid dV (traj.step_eq i) (hcons i)

/-- Piecewise constant cell-average projection `Π_Q : L^1([a, b]) → Q_h^i` mapping a forcing
function `f` to its cell averages `h⁻¹ ∫_{t_{i,k}}^{t_{i,k+1}} f(t) dt`
(`main_ncs.tex`, Remark 2 at line 642). -/
def cellAvgProj (g : UniformGrid) (f : ℝ → ℝ) : Fin g.M → ℝ :=
  fun k ↦ g.step⁻¹ * ∫ t in g.node k.castSucc..g.node k.succ, f t

theorem cellAvgProj_apply (g : UniformGrid) (f : ℝ → ℝ) (k : Fin g.M) :
    cellAvgProj g f k = g.step⁻¹ * ∫ t in g.node k.castSucc..g.node k.succ, f t := by
  unfold cellAvgProj; rfl

/-- `L^2`-orthogonality of `cellAvgProj` on each subinterval against `dgP_0` test functions. -/
theorem cellAvgProj_l2_orthog_cell (g : UniformGrid) (f : ℝ → ℝ) (qHat : Fin g.M → ℝ)
    (k : Fin g.M) :
    ∫ t in g.node k.castSucc..g.node k.succ, g.evalP0 (cellAvgProj g f) t * g.evalP0 qHat t =
      ∫ t in g.node k.castSucc..g.node k.succ, g.evalP0 qHat t * f t := by
  rw [g.intervalIntegral_evalP0_mul_evalP0_cell (cellAvgProj g f) qHat k,
    g.intervalIntegral_evalP0_mul_cell qHat f k]
  simp only [cellAvgProj]
  field_simp [g.step_pos.ne']

/-- Projected discrete energy preservation (`main_ncs.tex`, Remark 2 at line 642): if the momentum
equation holds against the piecewise-constant projection `Π_Q f_i` on every rollout,
`(J_i', q) = (Π_Q f_i, q)` for all `q ∈ Q_h^i`, then
`[‖J‖^2 / 2]_{t_0}^{t_N} - ∑_{i,k} (Π_Q f_i)_k ∫_{t_{i,k}}^{t_{i,k+1}} J_i(t) dt = 0`. -/
theorem discrete_energy_preservation_projected (traj : RolloutTrajectory)
    (f : Fin traj.N → ℝ → ℝ)
    (hproj : ∀ (i : Fin traj.N) (qHat : Fin traj.grid.M → ℝ),
      (∫ t in traj.grid.a..traj.grid.b,
        traj.grid.evalP1Deriv (traj.jHat i) t * traj.grid.evalP0 qHat t) =
      (∫ t in traj.grid.a..traj.grid.b,
        traj.grid.evalP0 (cellAvgProj traj.grid (f i)) t * traj.grid.evalP0 qHat t)) :
    (traj.jHat ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ (Fin.last traj.grid.M) ^ 2 / 2 -
      traj.jHat ⟨0, traj.hN⟩ 0 ^ 2 / 2) -
      ∑ i : Fin traj.N, ∑ k : Fin traj.grid.M,
        cellAvgProj traj.grid (f i) k *
          ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
            traj.grid.evalP1 (traj.jHat i) t = 0 := by
  rw [rollout_kinetic_telescope traj, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hq := hproj i (traj.grid.l2ProjToP0 (traj.jHat i))
  rw [strong_deriv_inner, massQ_inner, dotProduct_l2ProjToP0_incidence,
    dotProduct_l2ProjToP0_massQ] at hq
  linarith

/-- Exact Hamiltonian preservation for constant forcing `V'(u) ≡ c` (e.g. uniform gravity /
linear potential `V(u) = c u`, `main_ncs.tex`, Remark 3 at line 646): the total impulse equals
the mortar difference `λ_{N-1,N} - λ_{0,0}`, so
`(J_{N-1,M}^2 - J_{0,0}^2) / 2 - c (λ_{N-1,N} - λ_{0,0}) = 0`. -/
theorem discrete_energy_preservation_const_forcing (traj : RolloutTrajectory) (c : ℝ)
    (hconst : ∀ (i : Fin traj.N) (k : Fin traj.grid.M), traj.nHat i k = c) :
    (traj.jHat ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ (Fin.last traj.grid.M) ^ 2 / 2 -
      traj.jHat ⟨0, traj.hN⟩ 0 ^ 2 / 2) -
      c * (traj.lambdaRight ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ -
        traj.lambdaLeft ⟨0, traj.hN⟩) = 0 := by
  have hpres := discrete_energy_preservation traj (fun _ ↦ c) hconst
  have himpulse : ∀ i : Fin traj.N,
      ∑ k : Fin traj.grid.M,
        ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
          traj.grid.evalP1 (traj.jHat i) t =
        traj.lambdaRight i - traj.lambdaLeft i := by
    intro i
    have hsbp := discrete_sbp_single traj.grid.hM (traj.step_eq i) (fun _ ↦ 1)
    simp only [mul_one] at hsbp
    have hmass_int : dotProduct (fun _ : Fin (traj.grid.M + 1) ↦ (1 : ℝ))
        (massVMatrix traj.grid.M traj.grid.step *ᵥ traj.jHat i) =
        ∑ k : Fin traj.grid.M,
          ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
            traj.grid.evalP1 (traj.jHat i) t := by
      rw [FiniteElement.WhitneyDeRham.massVMatrix_bilinear_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [traj.grid.intervalIntegral_evalP1_cell (traj.jHat i) k]
      ring
    have hsum_u : (∑ k : Fin (traj.grid.M - 1),
        (traj.uHat i ⟨(k : ℕ), by omega⟩ - traj.uHat i ⟨(k : ℕ) + 1, by omega⟩)) +
        traj.uHat i ⟨traj.grid.M - 1, Nat.sub_lt traj.grid.hM zero_lt_one⟩ -
        traj.uHat i ⟨0, traj.grid.hM⟩ = 0 := by
      have habel := abel_summation_p0_p1 traj.grid.hM (traj.uHat i) (fun _ ↦ 1)
      simp only [sub_self, mul_zero, Finset.sum_const_zero, mul_one] at habel
      exact habel.symm
    linarith [hsbp, hmass_int, hsum_u]
  have htot_imp : ∑ i : Fin traj.N, ∑ k : Fin traj.grid.M,
      c * ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
        traj.grid.evalP1 (traj.jHat i) t =
      c * (traj.lambdaRight ⟨traj.N - 1, Nat.sub_lt traj.hN zero_lt_one⟩ -
        traj.lambdaLeft ⟨0, traj.hN⟩) := by
    simp_rw [← Finset.mul_sum, himpulse]
    rw [fin_sum_telescope traj.hN traj.lambdaLeft traj.lambdaRight traj.lambda_cont]
  linarith [hpres, htot_imp]

/-! ### Discrete Energy Dissipation (Theorem 3) -/

/-- Equivalence between the trajectory nonlinearity ansatz on `traj.nHat`
`(N_i, q) = -a_i(π J_i, q) + (V'(u_i), q)` (linked via `traj.step_eq`) and the dissipative
momentum equation `(J_i', q) + a_i(π J_i, q) - (V'(u_i), q) = 0`
(Eq. (15), `main_ncs.tex:675-679`). Note that under Eq. (2) (`(J_i', q) - (N_i, q) = 0`), the
printed signs `+ a_i` at `main_ncs.tex:253` and `- (V'(u), q)` at `main_ncs.tex:672` are reversed
relative to Eq. (15). -/
theorem dissipative_eq_iff_ansatz (traj : RolloutTrajectory) (dV : ℝ → ℝ)
    (a : Fin traj.N → (Fin traj.grid.M → ℝ) → (Fin traj.grid.M → ℝ) → ℝ) :
    (∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ),
      dotProduct q (massQMatrix traj.grid.M traj.grid.step *ᵥ traj.nHat i) =
        -a i (traj.grid.l2ProjToP0 (traj.jHat i)) q +
          dotProduct q
            (massQMatrix traj.grid.M traj.grid.step *ᵥ (fun k ↦ dV (traj.uHat i k)))) ↔
    (∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ),
      dotProduct q (incidenceMatrix traj.grid.M *ᵥ traj.jHat i) +
        a i (traj.grid.l2ProjToP0 (traj.jHat i)) q -
        dotProduct q
          (massQMatrix traj.grid.M traj.grid.step *ᵥ (fun k ↦ dV (traj.uHat i k))) = 0) := by
  refine ⟨fun h i q ↦ ?_, fun h i q ↦ ?_⟩
  · have hmom := congrArg (dotProduct q) (traj.step_eq i).momentum_eq
    linarith [h i q]
  · have hmom := congrArg (dotProduct q) (traj.step_eq i).momentum_eq
    linarith [h i q]

/-- Global discrete energy dissipation inequality across `N` rollouts (Theorem 3,
Eq. (16)): if `a_i` is positive semidefinite on `Q_h^i` and
`(J_i', q) + a_i(π J_i, q) - (V'(u_i), q) = 0`, then
`∑_{i=0}^{N-1} δE_i = -∑_{i=0}^{N-1} a_i(π J_i, π J_i) ≤ 0`. -/
theorem discrete_energy_dissipation (traj : RolloutTrajectory) (dV : ℝ → ℝ)
    (a : Fin traj.N → (Fin traj.grid.M → ℝ) → (Fin traj.grid.M → ℝ) → ℝ)
    (ha_nonneg : ∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ), 0 ≤ a i q q)
    (hdiss : ∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ),
      dotProduct q (incidenceMatrix traj.grid.M *ᵥ traj.jHat i) +
        a i (traj.grid.l2ProjToP0 (traj.jHat i)) q -
        dotProduct q
          (massQMatrix traj.grid.M traj.grid.step *ᵥ (fun k ↦ dV (traj.uHat i k))) = 0) :
    ∑ i : Fin traj.N,
      ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          dV (traj.uHat i k) *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t) =
      -∑ i : Fin traj.N,
        a i (traj.grid.l2ProjToP0 (traj.jHat i)) (traj.grid.l2ProjToP0 (traj.jHat i)) ∧
    ∑ i : Fin traj.N,
      ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          dV (traj.uHat i k) *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t) ≤ 0 := by
  have hsingle : ∀ i : Fin traj.N,
      (traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          dV (traj.uHat i k) *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t =
        -a i (traj.grid.l2ProjToP0 (traj.jHat i)) (traj.grid.l2ProjToP0 (traj.jHat i)) := by
    intro i
    have hq := hdiss i (traj.grid.l2ProjToP0 (traj.jHat i))
    rw [dotProduct_l2ProjToP0_incidence, dotProduct_l2ProjToP0_massQ] at hq
    linarith
  refine ⟨?_, ?_⟩ <;> simp_rw [hsingle, Finset.sum_neg_distrib]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ ha_nonneg i _)

/-- Trajectory-coupled form of `discrete_energy_dissipation`: deduces discrete energy dissipation
directly from the corrected ansatz `(N_i, q) = -a_i(π J_i, q) + (V'(u_i), q)` on `traj.nHat`
via `traj.step_eq`. -/
theorem discrete_energy_dissipation_of_ansatz (traj : RolloutTrajectory) (dV : ℝ → ℝ)
    (a : Fin traj.N → (Fin traj.grid.M → ℝ) → (Fin traj.grid.M → ℝ) → ℝ)
    (ha_nonneg : ∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ), 0 ≤ a i q q)
    (hansatz : ∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ),
      dotProduct q (massQMatrix traj.grid.M traj.grid.step *ᵥ traj.nHat i) =
        -a i (traj.grid.l2ProjToP0 (traj.jHat i)) q +
          dotProduct q
            (massQMatrix traj.grid.M traj.grid.step *ᵥ (fun k ↦ dV (traj.uHat i k)))) :
    ∑ i : Fin traj.N,
      ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          dV (traj.uHat i k) *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t) =
      -∑ i : Fin traj.N,
        a i (traj.grid.l2ProjToP0 (traj.jHat i)) (traj.grid.l2ProjToP0 (traj.jHat i)) ∧
    ∑ i : Fin traj.N,
      ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          dV (traj.uHat i k) *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t) ≤ 0 :=
  discrete_energy_dissipation traj dV a ha_nonneg
    ((dissipative_eq_iff_ansatz traj dV a).mp hansatz)

/-- Projected discrete energy dissipation (`main_ncs.tex`, Remark at lines 707–709):
for general forcing `f_i` (`V'(u) ∉ Q_h^i`), replacing `V'(u_i)` by its `L^2` cell average
`Π_Q f_i = cellAvgProj traj.grid (f i)` in `(J_i', q) + a_i(π J_i, q) - (Π_Q f_i, q) = 0`
preserves the exact dissipation identity and non-positivity. -/
theorem discrete_energy_dissipation_projected (traj : RolloutTrajectory)
    (f : Fin traj.N → ℝ → ℝ)
    (a : Fin traj.N → (Fin traj.grid.M → ℝ) → (Fin traj.grid.M → ℝ) → ℝ)
    (ha_nonneg : ∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ), 0 ≤ a i q q)
    (hdiss : ∀ (i : Fin traj.N) (qHat : Fin traj.grid.M → ℝ),
      (∫ t in traj.grid.a..traj.grid.b,
        traj.grid.evalP1Deriv (traj.jHat i) t * traj.grid.evalP0 qHat t) +
        a i (traj.grid.l2ProjToP0 (traj.jHat i)) qHat -
      (∫ t in traj.grid.a..traj.grid.b,
        traj.grid.evalP0 (cellAvgProj traj.grid (f i)) t * traj.grid.evalP0 qHat t) = 0) :
    ∑ i : Fin traj.N,
      ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          cellAvgProj traj.grid (f i) k *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t) =
      -∑ i : Fin traj.N,
        a i (traj.grid.l2ProjToP0 (traj.jHat i)) (traj.grid.l2ProjToP0 (traj.jHat i)) ∧
    ∑ i : Fin traj.N,
      ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          cellAvgProj traj.grid (f i) k *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t) ≤ 0 := by
  have hsingle : ∀ i : Fin traj.N,
      (traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          cellAvgProj traj.grid (f i) k *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t =
        -a i (traj.grid.l2ProjToP0 (traj.jHat i)) (traj.grid.l2ProjToP0 (traj.jHat i)) := by
    intro i
    have hq := hdiss i (traj.grid.l2ProjToP0 (traj.jHat i))
    rw [strong_deriv_inner, massQ_inner, dotProduct_l2ProjToP0_incidence,
      dotProduct_l2ProjToP0_massQ] at hq
    linarith
  refine ⟨?_, ?_⟩ <;> simp_rw [hsingle, Finset.sum_neg_distrib]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ ha_nonneg i _)

/-- Linear-damping specialization of `discrete_energy_dissipation` (`main_ncs.tex`, line 670):
for the `L^2` damping bilinear form `a_i(p, q) = β_i (p, q)_{L^2} = β_i h ∑_k p_k q_k` with
`0 ≤ β_i`, the total discrete energy change satisfies
`∑_i δE_i = -∑_i β_i h ∑_k (π J_i)_k^2 ≤ 0`. -/
theorem discrete_energy_dissipation_linear_damping (traj : RolloutTrajectory) (dV : ℝ → ℝ)
    (β : Fin traj.N → ℝ) (hβ : ∀ i : Fin traj.N, 0 ≤ β i)
    (hdiss : ∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ),
      dotProduct q (incidenceMatrix traj.grid.M *ᵥ traj.jHat i) +
        β i * (traj.grid.step * ∑ k : Fin traj.grid.M,
          traj.grid.l2ProjToP0 (traj.jHat i) k * q k) -
        dotProduct q
          (massQMatrix traj.grid.M traj.grid.step *ᵥ (fun k ↦ dV (traj.uHat i k))) = 0) :
    ∑ i : Fin traj.N,
      ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          dV (traj.uHat i k) *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t) =
      -∑ i : Fin traj.N, β i * traj.grid.step *
        ∑ k : Fin traj.grid.M, traj.grid.l2ProjToP0 (traj.jHat i) k ^ 2 ∧
    ∑ i : Fin traj.N,
      ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
        ∑ k : Fin traj.grid.M,
          dV (traj.uHat i k) *
            ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
              traj.grid.evalP1 (traj.jHat i) t) ≤ 0 := by
  let a : Fin traj.N → (Fin traj.grid.M → ℝ) → (Fin traj.grid.M → ℝ) → ℝ :=
    fun i p q ↦ β i * (traj.grid.step * ∑ k : Fin traj.grid.M, p k * q k)
  have ha_nonneg : ∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ), 0 ≤ a i q q := by
    intro i q
    have hβi := hβ i
    have hstep := traj.grid.step_pos
    have hsum : 0 ≤ ∑ k : Fin traj.grid.M, q k * q k :=
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (q k)
    dsimp only [a]
    positivity
  have hres := discrete_energy_dissipation traj dV a ha_nonneg hdiss
  refine ⟨?_, hres.2⟩
  rw [hres.1]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [a, ← sq, mul_assoc]

end Papers.arxiv_2604_21101
