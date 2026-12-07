module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Iman Shames, "Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
   Variance-Free Gradient Estimation", arXiv:2610.24373v1, https://arxiv.org/abs/2610.24373v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.InputStateStability
public import PaperLib.Dynamics.DiscreteStability.InputToState
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2610_24373.Defs

import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Discrete-Time Input-to-State Stability and Lyapunov Transfer

Formalization of Section 2.2 of `arXiv:2610.24373v1`
(*"Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic, Variance-Free
Gradient Estimation"*), covering unperturbed and additively perturbed discrete-time systems,
local asymptotic stability, local input-to-state stability (ISS), local Lyapunov certificates,
and Proposition 1, both in the general class-$\mathcal{KL}$
setting and in the quadratic exponential-decay setting.

All results are formulated on general normed additive commutative groups `[NormedAddCommGroup E]`
(with `[ProperSpace E]` when passing from `LocallyLipschitz` to a uniform Lipschitz constant on a
compact closed ball), so they apply uniformly to both `EuclideanSpace ℝ (Fin d)` and product
state spaces `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` (for momentum methods).

## Main declarations

* `Papers.arxiv_2610_24373.unperturbedTraj`, `Papers.arxiv_2610_24373.perturbedTraj`,
  `Papers.arxiv_2610_24373.perturbedTraj_sub_eq_shifted`.
* `Papers.arxiv_2610_24373.IsLocallyAsympStable`, `Papers.arxiv_2610_24373.IsLocallyISS`,
  `Papers.arxiv_2610_24373.HasLocalLyapunovCert`,
  `Papers.arxiv_2610_24373.HasLocalQuadLyapunovCert`.
* `Papers.arxiv_2610_24373.locallyLipschitz_lipschitzOnWith_of_isCompact`,
  `Papers.arxiv_2610_24373.locallyLipschitz_lipschitzOnWith_closedBall`.
* `Papers.arxiv_2610_24373.locallyAsympStable_of_lyapunov`,
  `Papers.arxiv_2610_24373.prop_iss_transfer_general_of_lipschitzOn`,
  `Papers.arxiv_2610_24373.prop_iss_transfer_general`,
  `Papers.arxiv_2610_24373.isLocallyISS_of_lyapunov`.
* `Papers.arxiv_2610_24373.expDecayKL`, `Papers.arxiv_2610_24373.isClassKL_expDecayKL`,
  `Papers.arxiv_2610_24373.prop_iss_transfer_exponential_of_lipschitzOn`,
  `Papers.arxiv_2610_24373.prop_iss_transfer_exponential`.

## Source correspondence

* `v2_MP_sphere.tex`:
  `\label{sec:prelim-iss}`, `\label{eq:lyap-conditions}`.

## Formalization notes

Proposition 1 requires continuity of `w` at the equilibrium `z^e`
(or an explicit small-ball invariance condition) to ensure iterates starting near `z^e` remain in
the Lyapunov domain `B_R(z^e)`; see `Papers/arxiv_2610_24373/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2610_24373

/-! ### 1. Unperturbed and Perturbed Discrete-Time Trajectories -/

section Trajectories

variable {E : Type*}

/-- Unperturbed discrete-time trajectory `z_{k+1} = w(z_k)` initialized at `z₀`. -/
def unperturbedTraj (w : E → E) (z₀ : E) : ℕ → E :=
  fun k ↦ w^[k] z₀

theorem unperturbedTraj_def (w : E → E) (z₀ : E) :
    unperturbedTraj w z₀ = fun k ↦ w^[k] z₀ := by
  rfl

@[simp]
theorem unperturbedTraj_apply (w : E → E) (z₀ : E) (k : ℕ) :
    unperturbedTraj w z₀ k = w^[k] z₀ := by
  rfl

theorem unperturbedTraj_zero (w : E → E) (z₀ : E) :
    unperturbedTraj w z₀ 0 = z₀ := by
  rfl

theorem unperturbedTraj_succ (w : E → E) (z₀ : E) (k : ℕ) :
    unperturbedTraj w z₀ (k + 1) = w (unperturbedTraj w z₀ k) := by
  rw [unperturbedTraj_apply, Function.iterate_succ_apply']
  rfl

/-- Additively perturbed discrete-time trajectory `z_{k+1} = w(z_k) + q_k`. -/
def perturbedTraj [Add E] (w : E → E) (z₀ : E) (q : ℕ → E) : ℕ → E :=
  Dynamics.discreteDisturbanceTraj (fun z d ↦ w z + d) z₀ q

theorem perturbedTraj_def [Add E] (w : E → E) (z₀ : E) (q : ℕ → E) :
    perturbedTraj w z₀ q = Dynamics.discreteDisturbanceTraj (fun z d ↦ w z + d) z₀ q := by
  rfl

@[simp]
theorem perturbedTraj_zero [Add E] (w : E → E) (z₀ : E) (q : ℕ → E) :
    perturbedTraj w z₀ q 0 = z₀ := by
  rfl

@[simp]
theorem perturbedTraj_succ [Add E] (w : E → E) (z₀ : E) (q : ℕ → E) (k : ℕ) :
    perturbedTraj w z₀ q (k + 1) = w (perturbedTraj w z₀ q k) + q k := by
  rfl

/-- Under zero perturbation `q ≡ 0`, the perturbed trajectory coincides with the unperturbed
trajectory `k ↦ w^[k] z₀`. -/
@[simp]
theorem perturbedTraj_zero_disturbance [AddZeroClass E] (w : E → E) (z₀ : E) (k : ℕ) :
    perturbedTraj w z₀ (fun _ ↦ 0) k = w^[k] z₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [perturbedTraj_succ, ih, add_zero, Function.iterate_succ_apply']

/-- Coordinate-shift identity: `z_k - z^e` follows the shifted disturbance dynamics
`y_{k+1} = w(z^e + y_k) + q_k - z^e` initialized at `z₀ - z^e`. -/
theorem perturbedTraj_sub_eq_shifted [AddCommGroup E] (w : E → E) (zEq z₀ : E)
    (q : ℕ → E) (k : ℕ) :
    perturbedTraj w z₀ q k - zEq =
      Dynamics.discreteDisturbanceTraj (fun y d ↦ w (zEq + y) + d - zEq) (z₀ - zEq) q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [perturbedTraj_succ, Dynamics.discreteDisturbanceTraj_succ, ← ih, add_sub_cancel]

/-- Prefix supremum monotonicity from `[0, k - 1]` to `[0, k]`:
`sup_{0 ≤ j < k} ‖q_j‖ ≤ sup_{0 ≤ j ≤ k} ‖q_j‖`. -/
theorem disturbanceSup_le_succ [SeminormedAddCommGroup E] (q : ℕ → E) (k : ℕ) :
    Dynamics.disturbanceSup q k ≤ Dynamics.disturbanceSup q (k + 1) :=
  Dynamics.disturbanceSup_mono q (Nat.le_succ k)

/-- The prefix disturbance supremum of the identically zero sequence vanishes. -/
@[simp]
theorem disturbanceSup_zero_seq [SeminormedAddCommGroup E] (k : ℕ) :
    Dynamics.disturbanceSup (fun _ : ℕ ↦ (0 : E)) k = 0 := by
  refine le_antisymm ?_ (Dynamics.disturbanceSup_nonneg _ k)
  exact Dynamics.disturbanceSup_le _ le_rfl fun _ _ ↦ by simp

/-- Every sample `q j` with `j ≤ k` is bounded by `Dynamics.disturbanceSup q (k + 1)`. -/
theorem norm_le_disturbanceSup_succ [SeminormedAddCommGroup E] (q : ℕ → E) {j k : ℕ}
    (hjk : j ≤ k) : ‖q j‖ ≤ Dynamics.disturbanceSup q (k + 1) :=
  Dynamics.norm_le_disturbanceSup q (Nat.lt_succ_of_le hjk)

/-- Reduction of a state-dependent perturbation `z_{k+1} = w(z_k) + g(z_k)` staying in a domain
`S` to an open-loop perturbed trajectory `perturbedTraj w z₀ q` with uniformly bounded `q`. -/
theorem iterate_add_eq_perturbedTraj_of_mem [NormedAddCommGroup E]
    {w g : E → E} {S : Set E} {z₀ : E} {qBar : ℝ} (hqBar : 0 ≤ qBar)
    (hg : ∀ z ∈ S, ‖g z‖ ≤ qBar)
    (hstay : ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) → ∀ k : ℕ, perturbedTraj w z₀ q k ∈ S) :
    ∃ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) ∧
      (∀ k : ℕ, (fun z ↦ w z + g z)^[k] z₀ = perturbedTraj w z₀ q k) ∧
      (∀ k : ℕ, (fun z ↦ w z + g z)^[k] z₀ ∈ S) ∧
      (∀ k : ℕ, q k = g ((fun z ↦ w z + g z)^[k] z₀)) := by
  classical
  let traj : ℕ → E := fun k ↦ (fun z ↦ w z + g z)^[k] z₀
  let q : ℕ → E := fun k ↦ if traj k ∈ S then g (traj k) else 0
  have hq_le : ∀ j, ‖q j‖ ≤ qBar := fun j ↦ by
    dsimp only [q]
    split_ifs with h
    · exact hg (traj j) h
    · simpa using hqBar
  have hmem' : ∀ k, perturbedTraj w z₀ q k ∈ S := hstay q hq_le
  have heq : ∀ k, traj k = perturbedTraj w z₀ q k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkS : traj k ∈ S := ih ▸ hmem' k
      have hqk : q k = g (traj k) := ite_eq_left_iff.mpr fun h ↦ absurd hkS h
      change (fun z ↦ w z + g z)^[k + 1] z₀ = w (perturbedTraj w z₀ q k) + q k
      rw [Function.iterate_succ_apply', ← ih, hqk]
  have hmem : ∀ k, traj k ∈ S := fun k ↦ (heq k).symm ▸ hmem' k
  refine ⟨q, hq_le, heq, hmem, fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hmem k) h⟩

end Trajectories

/-! ### 2. Local Stability, Local ISS, and Lyapunov Certificates -/

section StabilityPredicates

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Local asymptotic stability of `z_{k+1} = w(z_k)` at `zEq` via a class-`\mathcal{KL}`
bound on a closed ball `closedBall zEq δ`. -/
def IsLocallyAsympStable (w : E → E) (zEq : E) : Prop :=
  ∃ δ > (0 : ℝ), ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
    ∀ z₀ ∈ Metric.closedBall zEq δ, ∀ k : ℕ, ‖w^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ)

theorem isLocallyAsympStable_def (w : E → E) (zEq : E) :
    IsLocallyAsympStable w zEq =
      (∃ δ > (0 : ℝ), ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ z₀ ∈ Metric.closedBall zEq δ, ∀ k : ℕ, ‖w^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ)) := by
  rfl

@[simp]
theorem isLocallyAsympStable_iff {w : E → E} {zEq : E} :
    IsLocallyAsympStable w zEq ↔
      ∃ δ > (0 : ℝ), ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ z₀ ∈ Metric.closedBall zEq δ, ∀ k : ℕ, ‖w^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ) :=
  Iff.rfl

/-- Local input-to-state stability of `z_{k+1} = w(z_k) + q_k` about `zEq` for initial
states in `closedBall zEq rBar` and perturbations bounded by `qBar`. -/
def IsLocallyISS (w : E → E) (zEq : E) : Prop :=
  ∃ rBar > (0 : ℝ), ∃ qBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
    ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
        ∀ k : ℕ, ‖perturbedTraj w z₀ q k - zEq‖ ≤
          β ‖z₀ - zEq‖ (k : ℝ) + γ (Dynamics.disturbanceSup q (k + 1))

theorem isLocallyISS_def (w : E → E) (zEq : E) :
    IsLocallyISS w zEq =
      (∃ rBar > (0 : ℝ), ∃ qBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
            ∀ k : ℕ, ‖perturbedTraj w z₀ q k - zEq‖ ≤
              β ‖z₀ - zEq‖ (k : ℝ) + γ (Dynamics.disturbanceSup q (k + 1))) := by
  rfl

@[simp]
theorem isLocallyISS_iff {w : E → E} {zEq : E} :
    IsLocallyISS w zEq ↔
      ∃ rBar > (0 : ℝ), ∃ qBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
            ∀ k : ℕ, ‖perturbedTraj w z₀ q k - zEq‖ ≤
              β ‖z₀ - zEq‖ (k : ℝ) + γ (Dynamics.disturbanceSup q (k + 1)) :=
  Iff.rfl

/-- Setting `q_k ≡ 0` in a local ISS estimate recovers local asymptotic stability of the
unperturbed system `z_{k+1} = w(z_k)`. -/
theorem IsLocallyISS.isLocallyAsympStable {w : E → E} {zEq : E} (h : IsLocallyISS w zEq) :
    IsLocallyAsympStable w zEq := by
  obtain ⟨rBar, hrBar, qBar, hqBar, β, γ, hβ, hγ, hbound⟩ := h
  refine ⟨rBar, hrBar, β, hβ, fun z₀ hz₀ k ↦ ?_⟩
  have h0 := hbound z₀ hz₀ (fun _ ↦ 0) (fun _ ↦ by simpa using hqBar.le) k
  simpa [hγ.map_zero] using h0

/-- Local Lyapunov certificate on `closedBall zEq R`:
`0 < R`, `α₁, α₂, α₃ ∈ \mathcal{K}_∞`, `V ≥ 0`, and on `closedBall zEq R`,
`α₁ ‖z - zEq‖ ≤ V z ≤ α₂ ‖z - zEq‖` and `V (w z) - V z ≤ -α₃ ‖z - zEq‖`. -/
def HasLocalLyapunovCert (w : E → E) (zEq : E) (R : ℝ) (V : E → ℝ)
    (α₁ α₂ α₃ : ℝ → ℝ) : Prop :=
  0 < R ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧
    (∀ z, 0 ≤ V z) ∧
    ∀ z ∈ Metric.closedBall zEq R,
      α₁ ‖z - zEq‖ ≤ V z ∧ V z ≤ α₂ ‖z - zEq‖ ∧ V (w z) - V z ≤ -α₃ ‖z - zEq‖

theorem hasLocalLyapunovCert_def (w : E → E) (zEq : E) (R : ℝ) (V : E → ℝ)
    (α₁ α₂ α₃ : ℝ → ℝ) :
    HasLocalLyapunovCert w zEq R V α₁ α₂ α₃ =
      (0 < R ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧
        (∀ z, 0 ≤ V z) ∧
        ∀ z ∈ Metric.closedBall zEq R,
          α₁ ‖z - zEq‖ ≤ V z ∧ V z ≤ α₂ ‖z - zEq‖ ∧ V (w z) - V z ≤ -α₃ ‖z - zEq‖) := by
  rfl

@[simp]
theorem hasLocalLyapunovCert_iff {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ}
    {α₁ α₂ α₃ : ℝ → ℝ} :
    HasLocalLyapunovCert w zEq R V α₁ α₂ α₃ ↔
      0 < R ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧
        (∀ z, 0 ≤ V z) ∧
        ∀ z ∈ Metric.closedBall zEq R,
          α₁ ‖z - zEq‖ ≤ V z ∧ V z ≤ α₂ ‖z - zEq‖ ∧ V (w z) - V z ≤ -α₃ ‖z - zEq‖ :=
  Iff.rfl

namespace HasLocalLyapunovCert

variable {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}

theorem pos_R (h : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) : 0 < R := h.1

theorem isClassKInf_α₁ (h : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) : ODE.IsClassKInf α₁ :=
  h.2.1

theorem isClassKInf_α₂ (h : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) : ODE.IsClassKInf α₂ :=
  h.2.2.1

theorem isClassKInf_α₃ (h : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) : ODE.IsClassKInf α₃ :=
  h.2.2.2.1

theorem nonneg (h : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) (z : E) : 0 ≤ V z :=
  h.2.2.2.2.1 z

theorem lower (h : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) {z : E}
    (hz : z ∈ Metric.closedBall zEq R) : α₁ ‖z - zEq‖ ≤ V z :=
  (h.2.2.2.2.2 z hz).1

theorem upper (h : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) {z : E}
    (hz : z ∈ Metric.closedBall zEq R) : V z ≤ α₂ ‖z - zEq‖ :=
  (h.2.2.2.2.2 z hz).2.1

theorem decrease (h : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) {z : E}
    (hz : z ∈ Metric.closedBall zEq R) : V (w z) - V z ≤ -α₃ ‖z - zEq‖ :=
  (h.2.2.2.2.2 z hz).2.2

end HasLocalLyapunovCert

/-- Local quadratic exponential Lyapunov certificate: `0 < R`, `0 < c₁`, `0 < c₂`, `0 < c < 1`,
`V ≥ 0`, and on
`closedBall zEq R`, `c₁ ‖z - zEq‖^2 ≤ V z ≤ c₂ ‖z - zEq‖^2` and `V (w z) - V z ≤ -c * V z`. -/
def HasLocalQuadLyapunovCert (w : E → E) (zEq : E) (R : ℝ) (V : E → ℝ)
    (c₁ c₂ c : ℝ) : Prop :=
  0 < R ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧ c < 1 ∧ (∀ z, 0 ≤ V z) ∧
    ∀ z ∈ Metric.closedBall zEq R,
      c₁ * ‖z - zEq‖ ^ 2 ≤ V z ∧ V z ≤ c₂ * ‖z - zEq‖ ^ 2 ∧ V (w z) - V z ≤ -c * V z

theorem hasLocalQuadLyapunovCert_def (w : E → E) (zEq : E) (R : ℝ) (V : E → ℝ)
    (c₁ c₂ c : ℝ) :
    HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c =
      (0 < R ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧ c < 1 ∧ (∀ z, 0 ≤ V z) ∧
        ∀ z ∈ Metric.closedBall zEq R,
          c₁ * ‖z - zEq‖ ^ 2 ≤ V z ∧ V z ≤ c₂ * ‖z - zEq‖ ^ 2 ∧
            V (w z) - V z ≤ -c * V z) := by
  rfl

@[simp]
theorem hasLocalQuadLyapunovCert_iff {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ}
    {c₁ c₂ c : ℝ} :
    HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c ↔
      0 < R ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧ c < 1 ∧ (∀ z, 0 ≤ V z) ∧
        ∀ z ∈ Metric.closedBall zEq R,
          c₁ * ‖z - zEq‖ ^ 2 ≤ V z ∧ V z ≤ c₂ * ‖z - zEq‖ ^ 2 ∧
            V (w z) - V z ≤ -c * V z :=
  Iff.rfl

namespace HasLocalQuadLyapunovCert

variable {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ} {c₁ c₂ c : ℝ}

theorem pos_R (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) : 0 < R := h.1

theorem pos_c₁ (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) : 0 < c₁ := h.2.1

theorem pos_c₂ (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) : 0 < c₂ := h.2.2.1

theorem pos_c (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) : 0 < c := h.2.2.2.1

theorem c_lt_one (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) : c < 1 := h.2.2.2.2.1

theorem nonneg (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) (z : E) : 0 ≤ V z :=
  h.2.2.2.2.2.1 z

theorem lower (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) {z : E}
    (hz : z ∈ Metric.closedBall zEq R) : c₁ * ‖z - zEq‖ ^ 2 ≤ V z :=
  (h.2.2.2.2.2.2 z hz).1

theorem upper (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) {z : E}
    (hz : z ∈ Metric.closedBall zEq R) : V z ≤ c₂ * ‖z - zEq‖ ^ 2 :=
  (h.2.2.2.2.2.2 z hz).2.1

theorem decrease (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) {z : E}
    (hz : z ∈ Metric.closedBall zEq R) : V (w z) - V z ≤ -c * V z :=
  (h.2.2.2.2.2.2 z hz).2.2

/-- Every local quadratic exponential Lyapunov certificate induces a general local Lyapunov
certificate with `α₁(r) = c₁ r^2`, `α₂(r) = c₂ r^2`, and `α₃(r) = c c₁ r^2`. -/
theorem toLocalLyapunovCert (h : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) :
    HasLocalLyapunovCert w zEq R V
      (fun r ↦ c₁ * r ^ 2) (fun r ↦ c₂ * r ^ 2) (fun r ↦ c * c₁ * r ^ 2) := by
  have hsq : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) := ODE.isClassKInf_pow two_ne_zero
  refine ⟨h.pos_R, hsq.const_mul h.pos_c₁, hsq.const_mul h.pos_c₂,
    hsq.const_mul (mul_pos h.pos_c h.pos_c₁), h.nonneg, fun z hz ↦ ?_⟩
  refine ⟨h.lower hz, h.upper hz, ?_⟩
  have hdec := h.decrease hz
  have hlow := h.lower hz
  have hc := h.pos_c
  nlinarith

end HasLocalQuadLyapunovCert

end StabilityPredicates

/-! ### 3. Locally Lipschitz Functions on Compact Sets and Comparison Functions -/

section LipschitzAndComparison

/-- Every locally Lipschitz map between pseudometric spaces is globally Lipschitz on any compact
subset `K`. -/
theorem locallyLipschitz_lipschitzOnWith_of_isCompact
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {K : Set X} (hf : LocallyLipschitz f) (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K :=
  (hf.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact hK

/-- In a proper normed space, a locally Lipschitz map is globally Lipschitz on every closed ball. -/
theorem locallyLipschitz_lipschitzOnWith_closedBall
    {E Y : Type*} [NormedAddCommGroup E] [ProperSpace E] [PseudoMetricSpace Y]
    {f : E → Y} (hf : LocallyLipschitz f) (zEq : E) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.closedBall zEq R) :=
  locallyLipschitz_lipschitzOnWith_of_isCompact hf (isCompact_closedBall zEq R)

/-- Explicit exponential class-`\mathcal{KL}` profile
`\beta(s, t) = \sqrt{c_2 / c_1} \cdot s \cdot (1 - c)^{t / 2}`. -/
def expDecayKL (c₁ c₂ c : ℝ) (s t : ℝ) : ℝ :=
  Real.sqrt (c₂ / c₁) * s * (1 - c) ^ (t / 2)

theorem expDecayKL_def (c₁ c₂ c : ℝ) :
    expDecayKL c₁ c₂ c = fun s t ↦ Real.sqrt (c₂ / c₁) * s * (1 - c) ^ (t / 2) := by
  rfl

@[simp]
theorem expDecayKL_apply (c₁ c₂ c s t : ℝ) :
    expDecayKL c₁ c₂ c s t = Real.sqrt (c₂ / c₁) * s * (1 - c) ^ (t / 2) := by
  rfl

/-- For `0 < c₁`, `0 < c₂`, and `0 < c < 1`, `expDecayKL c₁ c₂ c` is a strict class-`\mathcal{KL}`
function. -/
theorem isStrictClassKL_expDecayKL {c₁ c₂ c : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₀ : 0 < c) (hc₁' : c < 1) :
    Dynamics.IsStrictClassKL (expDecayKL c₁ c₂ c) := by
  have h1c_pos : 0 < 1 - c := by linarith
  have h1c_lt : 1 - c < 1 := by linarith
  have hC_pos : 0 < Real.sqrt (c₂ / c₁) := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  have ha_pos : 0 < -Real.log (1 - c) / 2 := by
    have hlog_neg : Real.log (1 - c) < 0 := Real.log_neg h1c_pos h1c_lt
    linarith
  have heq : expDecayKL c₁ c₂ c =
      fun s t ↦ Real.sqrt (c₂ / c₁) * s * Real.exp (-(-Real.log (1 - c) / 2) * t) := by
    funext s t
    rw [expDecayKL_apply, Real.rpow_def_of_pos h1c_pos]
    congr 2
    ring
  rw [heq]
  exact Dynamics.isStrictClassKL_mul_exp hC_pos ha_pos

/-- For `0 < c₁`, `0 < c₂`, and `0 < c < 1`, `expDecayKL c₁ c₂ c` belongs to `ODE.IsClassKL`. -/
theorem isClassKL_expDecayKL {c₁ c₂ c : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₀ : 0 < c) (hc₁' : c < 1) :
    ODE.IsClassKL (expDecayKL c₁ c₂ c) :=
  (isStrictClassKL_expDecayKL hc₁ hc₂ hc₀ hc₁').isClassKL

/-- For `C > 0`, the square-root gain `s ↦ \sqrt{C \cdot s}` belongs to `ODE.IsClassK`. -/
theorem isClassK_sqrt_mul {C : ℝ} (hC : 0 < C) :
    ODE.IsClassK (fun s : ℝ ↦ Real.sqrt (C * s)) := by
  refine ⟨(Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn,
    by simp, fun a ha b hb hab ↦ ?_⟩
  exact Real.sqrt_lt_sqrt (mul_nonneg hC.le ha) (mul_lt_mul_of_pos_left hab hC)

private lemma exists_radius_mapsTo_closedBall {E : Type*} [SeminormedAddCommGroup E]
    {w : E → E} {zEq : E} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq) :
    ∃ r₀ > (0 : ℝ), r₀ ≤ R ∧ ∀ z ∈ Metric.closedBall zEq r₀, w z ∈ Metric.closedBall zEq ρ := by
  have hmem : Metric.closedBall zEq ρ ∈ 𝓝 (w zEq) := by
    rw [hw_eq]
    exact Metric.closedBall_mem_nhds zEq hρ
  obtain ⟨δ, hδ, hmap⟩ := Metric.mem_nhds_iff.mp (hw_cont.preimage_mem_nhds hmem)
  refine ⟨min R (δ / 2), lt_min hR (half_pos hδ), min_le_left R (δ / 2), fun z hz ↦ ?_⟩
  have hball : z ∈ Metric.ball zEq δ := by
    rw [Metric.mem_ball]
    have hle : dist z zEq ≤ min R (δ / 2) := Metric.mem_closedBall.mp hz
    linarith [min_le_right R (δ / 2)]
  exact hmap hball

end LipschitzAndComparison

/-! ### 4. Proposition 1: Unperturbed LAS and General / Exponential ISS Transfer -/

section ISSTransfer

/-- Under continuity of `w` at the equilibrium `zEq`, a local Lyapunov certificate on
`closedBall zEq R` implies local asymptotic stability of `z_{k+1} = w(z_k)`. -/
theorem locallyAsympStable_of_lyapunov {E : Type*} [SeminormedAddCommGroup E]
    {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq)
    (hV : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) :
    IsLocallyAsympStable w zEq := by
  obtain ⟨r₀, hr₀_pos, hr₀_le, hmap⟩ :=
    exists_radius_mapsTo_closedBall hV.pos_R hV.pos_R hw_eq hw_cont
  let c₀ : ℝ := α₁ r₀
  have hc₀_pos : 0 < c₀ := hV.isClassKInf_α₁.isClassK.pos hr₀_pos
  let ftilde : E → E → E := fun y d ↦ w (zEq + y) + d - zEq
  let Vtilde : E → ℝ := fun y ↦ V (zEq + y)
  let X : Set E := {y | y ∈ Metric.closedBall 0 R ∧ Vtilde y ≤ c₀}
  have hrpi : Dynamics.IsRobustPositiveInvariantSet ftilde univ {(0 : E)} X := by
    refine ⟨subset_univ X, fun y hy d hd ↦ ?_⟩
    rcases Set.mem_singleton_iff.mp hd with rfl
    have hyR : zEq + y ∈ Metric.closedBall zEq R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hy.1
    have hynorm_le : ‖y‖ ≤ r₀ := by
      have hα₁ : α₁ ‖y‖ ≤ α₁ r₀ := by
        have hlow := hV.lower hyR
        rw [add_sub_cancel_left] at hlow
        exact hlow.trans hy.2
      exact hV.isClassKInf_α₁.isClassK.le_of_apply_le (norm_nonneg y) hr₀_pos.le hα₁
    have hyr₀ : zEq + y ∈ Metric.closedBall zEq r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hynorm_le
    have hwyR : w (zEq + y) ∈ Metric.closedBall zEq R := hmap _ hyr₀
    have hstep_mem : ftilde y 0 ∈ Metric.closedBall 0 R := by
      rw [mem_closedBall_zero_iff]
      simpa [ftilde, dist_eq_norm] using Metric.mem_closedBall.mp hwyR
    have hVdec : Vtilde (ftilde y 0) ≤ c₀ := by
      have hdec := hV.decrease hyR
      rw [add_sub_cancel_left] at hdec
      have hα₃_nn : 0 ≤ α₃ ‖y‖ := hV.isClassKInf_α₃.isClassK.nonneg (norm_nonneg y)
      have hft : zEq + ftilde y 0 = w (zEq + y) := by simp [ftilde]
      have hVy : Vtilde y ≤ c₀ := hy.2
      change V (zEq + ftilde y 0) ≤ c₀
      rw [hft]
      linarith
    exact ⟨hstep_mem, hVdec⟩
  have hlyap : Dynamics.IsDiscreteISSLyapunovOn ftilde X {(0 : E)} Vtilde := by
    refine ⟨hrpi, α₁, α₂, α₃, id, hV.isClassKInf_α₁, hV.isClassKInf_α₂, hV.isClassKInf_α₃,
      ODE.isClassK_id, fun y hy ↦ ?_, fun y hy d hd ↦ ?_⟩
    · have hyR : zEq + y ∈ Metric.closedBall zEq R := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact mem_closedBall_zero_iff.mp hy.1
      have hlow := hV.lower hyR
      have hup := hV.upper hyR
      rw [add_sub_cancel_left] at hlow hup
      exact ⟨hlow, hup⟩
    · rcases Set.mem_singleton_iff.mp hd with rfl
      have hyR : zEq + y ∈ Metric.closedBall zEq R := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact mem_closedBall_zero_iff.mp hy.1
      have hdec := hV.decrease hyR
      rw [add_sub_cancel_left] at hdec
      have hft : zEq + ftilde y 0 = w (zEq + y) := by simp [ftilde]
      change V (zEq + ftilde y 0) - V (zEq + y) ≤ -α₃ ‖y‖ + id ‖(0 : E)‖
      rw [hft, norm_zero, id_eq, add_zero]
      exact hdec
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := Dynamics.isDiscreteISSOn_of_lyapunov hlyap
  let s₂ : ℝ := Dynamics.invClassKInf α₂ hV.isClassKInf_α₂ c₀
  have hs₂_nn : 0 ≤ s₂ := Dynamics.invClassKInf_mem_Ici hV.isClassKInf_α₂ hc₀_pos.le
  have hs₂_pos : 0 < s₂ := by
    refine hV.isClassKInf_α₂.isClassK.lt_of_apply_lt le_rfl hs₂_nn ?_
    rw [hV.isClassKInf_α₂.isClassK.map_zero,
      Dynamics.apply_invClassKInf hV.isClassKInf_α₂ hc₀_pos.le]
    exact hc₀_pos
  refine ⟨min R s₂, lt_min hV.pos_R hs₂_pos, β, hβ, fun z₀ hz₀ k ↦ ?_⟩
  have hy₀_norm : ‖z₀ - zEq‖ ≤ min R s₂ := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz₀
  have hy₀_R : z₀ - zEq ∈ Metric.closedBall 0 R :=
    mem_closedBall_zero_iff.mpr (hy₀_norm.trans (min_le_left R s₂))
  have hz₀_R : z₀ ∈ Metric.closedBall zEq R :=
    Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy₀_norm.trans (min_le_left R s₂))
  have hy₀_V : Vtilde (z₀ - zEq) ≤ c₀ := by
    change V (zEq + (z₀ - zEq)) ≤ c₀
    rw [add_sub_cancel]
    have hup := hV.upper hz₀_R
    have hmono := hV.isClassKInf_α₂.isClassK.monotoneOn (norm_nonneg _) hs₂_nn
      (hy₀_norm.trans (min_le_right R s₂))
    rw [Dynamics.apply_invClassKInf hV.isClassKInf_α₂ hc₀_pos.le] at hmono
    exact hup.trans hmono
  have hstep := hbound (z₀ - zEq) (fun _ ↦ 0) ⟨hy₀_R, hy₀_V⟩ (fun _ ↦ rfl) k
  rw [← perturbedTraj_sub_eq_shifted, perturbedTraj_zero_disturbance, disturbanceSup_zero_seq,
    hγ.map_zero, add_zero] at hstep
  exact hstep

/-- General local ISS transfer on any normed space given an explicit Lipschitz constant `L_V`
of `V` on `closedBall zEq R`: yields a single class-`\mathcal{KL}` profile `β` valid for both
the unperturbed and perturbed trajectories, positive radii `rBar ≤ R` and `qBar`, domain
invariance in `closedBall zEq R`, and class-`\mathcal{K}` gain `γ`. -/
theorem prop_iss_transfer_general_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ} {α₁ α₂ α₃ : ℝ → ℝ} {L_V : ℝ≥0}
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq)
    (hV : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃)
    (hV_lip : LipschitzOnWith L_V V (Metric.closedBall zEq R)) :
    ∃ rBar > (0 : ℝ), ∃ qBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        w^[k] z₀ ∈ Metric.closedBall zEq R ∧
        ‖w^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ)) ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
        ∀ k : ℕ,
          perturbedTraj w z₀ q k ∈ Metric.closedBall zEq R ∧
          ‖perturbedTraj w z₀ q k - zEq‖ ≤
            β ‖z₀ - zEq‖ (k : ℝ) + γ (Dynamics.disturbanceSup q (k + 1))) := by
  obtain ⟨r₀, hr₀_pos, _, hmap⟩ :=
    exists_radius_mapsTo_closedBall hV.pos_R (half_pos hV.pos_R) hw_eq hw_cont
  let c₀ : ℝ := α₁ r₀
  have hc₀_pos : 0 < c₀ := hV.isClassKInf_α₁.isClassK.pos hr₀_pos
  have hhalf_pos : 0 < c₀ / 2 := half_pos hc₀_pos
  let s₀ : ℝ := Dynamics.invClassKInf α₂ hV.isClassKInf_α₂ (c₀ / 2)
  have hs₀_nn : 0 ≤ s₀ := Dynamics.invClassKInf_mem_Ici hV.isClassKInf_α₂ hhalf_pos.le
  have hs₀_pos : 0 < s₀ := by
    refine hV.isClassKInf_α₂.isClassK.lt_of_apply_lt le_rfl hs₀_nn ?_
    rw [hV.isClassKInf_α₂.isClassK.map_zero,
      Dynamics.apply_invClassKInf hV.isClassKInf_α₂ hhalf_pos.le]
    exact hhalf_pos
  have hα₃s₀_pos : 0 < α₃ s₀ := hV.isClassKInf_α₃.isClassK.pos hs₀_pos
  let L' : ℝ := (L_V : ℝ) + 1
  have hL'_pos : 0 < L' := by positivity
  have hLV_le : (L_V : ℝ) ≤ L' := by linarith
  let qBar : ℝ := min (R / 2) (min (c₀ / (2 * L')) (α₃ s₀ / L'))
  have hqBar_pos : 0 < qBar :=
    lt_min (half_pos hV.pos_R)
      (lt_min (div_pos hc₀_pos (by positivity)) (div_pos hα₃s₀_pos hL'_pos))
  let ftilde : E → E → E := fun y d ↦ w (zEq + y) + d - zEq
  let Vtilde : E → ℝ := fun y ↦ V (zEq + y)
  let X : Set E := {y | y ∈ Metric.closedBall 0 R ∧ Vtilde y ≤ c₀}
  let 𝕎 : Set E := Metric.closedBall 0 qBar
  have hstep_est : ∀ y ∈ X, ∀ d ∈ 𝕎,
      w (zEq + y) + d ∈ Metric.closedBall zEq R ∧
      V (w (zEq + y) + d) - V (zEq + y) ≤ -α₃ ‖y‖ + L' * ‖d‖ := by
    intro y hy d hd
    have hyR : zEq + y ∈ Metric.closedBall zEq R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hy.1
    have hynorm_le : ‖y‖ ≤ r₀ := by
      have hα₁ : α₁ ‖y‖ ≤ α₁ r₀ := by
        have hlow := hV.lower hyR
        rw [add_sub_cancel_left] at hlow
        exact hlow.trans hy.2
      exact hV.isClassKInf_α₁.isClassK.le_of_apply_le (norm_nonneg y) hr₀_pos.le hα₁
    have hwy_half : w (zEq + y) ∈ Metric.closedBall zEq (R / 2) :=
      hmap _ (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hynorm_le)
    have hwyR : w (zEq + y) ∈ Metric.closedBall zEq R :=
      Metric.closedBall_subset_closedBall (by linarith [hV.pos_R]) hwy_half
    have hd_le : ‖d‖ ≤ qBar := mem_closedBall_zero_iff.mp hd
    have hwydR : w (zEq + y) + d ∈ Metric.closedBall zEq R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖w (zEq + y) - zEq‖ ≤ R / 2 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hwy_half
      have h2 : ‖d‖ ≤ R / 2 := hd_le.trans (min_le_left _ _)
      have htri : ‖w (zEq + y) + d - zEq‖ ≤ ‖w (zEq + y) - zEq‖ + ‖d‖ := by
        simpa [add_sub_right_comm] using norm_add_le (w (zEq + y) - zEq) d
      linarith
    have hlip_diff : V (w (zEq + y) + d) - V (w (zEq + y)) ≤ L' * ‖d‖ := by
      have hdist := hV_lip.dist_le_mul (w (zEq + y) + d) hwydR (w (zEq + y)) hwyR
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hdist
      have hle1 : V (w (zEq + y) + d) - V (w (zEq + y)) ≤ (L_V : ℝ) * ‖d‖ :=
        (le_abs_self _).trans hdist
      have hle2 : (L_V : ℝ) * ‖d‖ ≤ L' * ‖d‖ :=
        mul_le_mul_of_nonneg_right hLV_le (norm_nonneg d)
      exact hle1.trans hle2
    have hdec := hV.decrease hyR
    rw [add_sub_cancel_left] at hdec
    exact ⟨hwydR, by linarith⟩
  have hrpi : Dynamics.IsRobustPositiveInvariantSet ftilde univ 𝕎 X := by
    refine ⟨subset_univ X, fun y hy d hd ↦ ?_⟩
    obtain ⟨hwydR, hdiss⟩ := hstep_est y hy d hd
    have hft_mem : ftilde y d ∈ Metric.closedBall 0 R := by
      rw [mem_closedBall_zero_iff]
      simpa [ftilde, dist_eq_norm] using Metric.mem_closedBall.mp hwydR
    have hd_le : ‖d‖ ≤ qBar := mem_closedBall_zero_iff.mp hd
    have hL'd_half : L' * ‖d‖ ≤ c₀ / 2 := by
      have h1 : qBar ≤ c₀ / (2 * L') :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : L' * ‖d‖ ≤ L' * (c₀ / (2 * L')) :=
        mul_le_mul_of_nonneg_left (hd_le.trans h1) hL'_pos.le
      have h3 : L' * (c₀ / (2 * L')) = c₀ / 2 := by field_simp [hL'_pos.ne']
      linarith
    have hL'd_dec : L' * ‖d‖ ≤ α₃ s₀ := by
      have h1 : qBar ≤ α₃ s₀ / L' :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : L' * ‖d‖ ≤ L' * (α₃ s₀ / L') :=
        mul_le_mul_of_nonneg_left (hd_le.trans h1) hL'_pos.le
      have h3 : L' * (α₃ s₀ / L') = α₃ s₀ := by field_simp [hL'_pos.ne']
      linarith
    have hV_next : Vtilde (ftilde y d) ≤ c₀ := by
      have hft_eq : zEq + ftilde y d = w (zEq + y) + d := by simp [ftilde]
      change V (zEq + ftilde y d) ≤ c₀
      rw [hft_eq]
      rcases le_or_gt (V (zEq + y)) (c₀ / 2) with hle | hgt
      · have hα₃_nn : 0 ≤ α₃ ‖y‖ := hV.isClassKInf_α₃.isClassK.nonneg (norm_nonneg y)
        linarith
      · have hyR : zEq + y ∈ Metric.closedBall zEq R := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          exact mem_closedBall_zero_iff.mp hy.1
        have hup := hV.upper hyR
        rw [add_sub_cancel_left] at hup
        have hs₀_le : s₀ ≤ ‖y‖ := by
          refine hV.isClassKInf_α₂.isClassK.le_of_apply_le hs₀_nn (norm_nonneg y) ?_
          rw [Dynamics.apply_invClassKInf hV.isClassKInf_α₂ hhalf_pos.le]
          linarith
        have hα₃_ge : α₃ s₀ ≤ α₃ ‖y‖ :=
          hV.isClassKInf_α₃.isClassK.monotoneOn hs₀_nn (norm_nonneg y) hs₀_le
        have hVy : V (zEq + y) ≤ c₀ := hy.2
        linarith
    exact ⟨hft_mem, hV_next⟩
  have hlyap : Dynamics.IsDiscreteISSLyapunovOn ftilde X 𝕎 Vtilde := by
    refine ⟨hrpi, α₁, α₂, α₃, fun r ↦ L' * r, hV.isClassKInf_α₁, hV.isClassKInf_α₂,
      hV.isClassKInf_α₃, ODE.isClassK_mul_left hL'_pos, fun y hy ↦ ?_, fun y hy d hd ↦ ?_⟩
    · have hyR : zEq + y ∈ Metric.closedBall zEq R := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact mem_closedBall_zero_iff.mp hy.1
      have hlow := hV.lower hyR
      have hup := hV.upper hyR
      rw [add_sub_cancel_left] at hlow hup
      exact ⟨hlow, hup⟩
    · have hft_eq : zEq + ftilde y d = w (zEq + y) + d := by simp [ftilde]
      change V (zEq + ftilde y d) - V (zEq + y) ≤ -α₃ ‖y‖ + L' * ‖d‖
      rw [hft_eq]
      exact (hstep_est y hy d hd).2
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := Dynamics.isDiscreteISSOn_of_lyapunov hlyap
  let s₂ : ℝ := Dynamics.invClassKInf α₂ hV.isClassKInf_α₂ c₀
  have hs₂_nn : 0 ≤ s₂ := Dynamics.invClassKInf_mem_Ici hV.isClassKInf_α₂ hc₀_pos.le
  have hs₂_pos : 0 < s₂ := by
    refine hV.isClassKInf_α₂.isClassK.lt_of_apply_lt le_rfl hs₂_nn ?_
    rw [hV.isClassKInf_α₂.isClassK.map_zero,
      Dynamics.apply_invClassKInf hV.isClassKInf_α₂ hc₀_pos.le]
    exact hc₀_pos
  let rBar : ℝ := min R s₂
  have hrBar_pos : 0 < rBar := lt_min hV.pos_R hs₂_pos
  have hmem_X : ∀ z₀ ∈ Metric.closedBall zEq rBar, z₀ - zEq ∈ X := by
    intro z₀ hz₀
    have hy₀_norm : ‖z₀ - zEq‖ ≤ rBar := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz₀
    have hy₀_R : z₀ - zEq ∈ Metric.closedBall 0 R :=
      mem_closedBall_zero_iff.mpr (hy₀_norm.trans (min_le_left R s₂))
    have hz₀_R : z₀ ∈ Metric.closedBall zEq R :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy₀_norm.trans (min_le_left R s₂))
    refine ⟨hy₀_R, ?_⟩
    change V (zEq + (z₀ - zEq)) ≤ c₀
    rw [add_sub_cancel]
    have hmono := hV.isClassKInf_α₂.isClassK.monotoneOn (norm_nonneg _) hs₂_nn
      (hy₀_norm.trans (min_le_right R s₂))
    rw [Dynamics.apply_invClassKInf hV.isClassKInf_α₂ hc₀_pos.le] at hmono
    exact (hV.upper hz₀_R).trans hmono
  have htraj_mem : ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
      ∀ k : ℕ, perturbedTraj w z₀ q k ∈ Metric.closedBall zEq R := by
    intro z₀ hz₀ q hq k
    have hX_k : Dynamics.discreteDisturbanceTraj ftilde (z₀ - zEq) q k ∈ X := by
      induction k with
      | zero => exact hmem_X z₀ hz₀
      | succ k ih =>
        exact hrpi.step_mem ih (mem_closedBall_zero_iff.mpr (hq k))
    rw [Metric.mem_closedBall, dist_eq_norm, perturbedTraj_sub_eq_shifted]
    exact mem_closedBall_zero_iff.mp hX_k.1
  have hpert : ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
      ∀ k : ℕ, perturbedTraj w z₀ q k ∈ Metric.closedBall zEq R ∧
        ‖perturbedTraj w z₀ q k - zEq‖ ≤
          β ‖z₀ - zEq‖ (k : ℝ) + γ (Dynamics.disturbanceSup q (k + 1)) := by
    intro z₀ hz₀ q hq k
    refine ⟨htraj_mem z₀ hz₀ q hq k, ?_⟩
    have hstep := hbound (z₀ - zEq) q (hmem_X z₀ hz₀)
      (fun j ↦ mem_closedBall_zero_iff.mpr (hq j)) k
    rw [← perturbedTraj_sub_eq_shifted] at hstep
    have hγ_le : γ (Dynamics.disturbanceSup q k) ≤ γ (Dynamics.disturbanceSup q (k + 1)) :=
      hγ.monotoneOn (Dynamics.disturbanceSup_nonneg q k)
        (Dynamics.disturbanceSup_nonneg q (k + 1)) (disturbanceSup_le_succ q k)
    linarith
  refine ⟨rBar, hrBar_pos, qBar, hqBar_pos, β, γ, min_le_left R s₂, hβ, hγ, ?_, hpert⟩
  intro z₀ hz₀ k
  obtain ⟨hmem0, hbd0⟩ := hpert z₀ hz₀ (fun _ ↦ 0) (fun _ ↦ by simpa using hqBar_pos.le) k
  rw [perturbedTraj_zero_disturbance] at hmem0 hbd0
  rw [disturbanceSup_zero_seq, hγ.map_zero, add_zero] at hbd0
  exact ⟨hmem0, hbd0⟩

/-- General local ISS transfer in any proper normed space: a locally Lipschitz Lyapunov
certificate on `closedBall zEq R` together with `w zEq = zEq` and `ContinuousAt w zEq` yields
local ISS with the same class-`\mathcal{KL}` profile `β` as the unperturbed dynamics. -/
theorem prop_iss_transfer_general {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq)
    (hV : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V) :
    ∃ rBar > (0 : ℝ), ∃ qBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        w^[k] z₀ ∈ Metric.closedBall zEq R ∧
        ‖w^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ)) ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
        ∀ k : ℕ,
          perturbedTraj w z₀ q k ∈ Metric.closedBall zEq R ∧
          ‖perturbedTraj w z₀ q k - zEq‖ ≤
            β ‖z₀ - zEq‖ (k : ℝ) + γ (Dynamics.disturbanceSup q (k + 1))) := by
  obtain ⟨L_V, hlip⟩ := locallyLipschitz_lipschitzOnWith_closedBall hV_lip zEq R
  exact prop_iss_transfer_general_of_lipschitzOn hw_eq hw_cont hV hlip

/-- A locally Lipschitz local Lyapunov certificate at a continuity equilibrium implies
`IsLocallyISS w zEq`. -/
theorem isLocallyISS_of_lyapunov {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq)
    (hV : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V) :
    IsLocallyISS w zEq := by
  obtain ⟨rBar, hrBar, qBar, hqBar, β, γ, _, hβ, hγ, _, hpert⟩ :=
    prop_iss_transfer_general hw_eq hw_cont hV hV_lip
  exact ⟨rBar, hrBar, qBar, hqBar, β, γ, hβ, hγ,
    fun z₀ hz₀ q hq k ↦ (hpert z₀ hz₀ q hq k).2⟩

/-- Exponential local ISS transfer on any normed space given an explicit Lipschitz constant `L_V`
of `V` on `closedBall zEq R`: achieves the exact exponential decay profile
`expDecayKL c₁ c₂ c s k = \sqrt{c₂ / c₁} \cdot s \cdot (1 - c)^{k / 2}` for both the
unperturbed and perturbed trajectories. -/
theorem prop_iss_transfer_exponential_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ} {c₁ c₂ c : ℝ} {L_V : ℝ≥0}
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq)
    (hV : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c)
    (hV_lip : LipschitzOnWith L_V V (Metric.closedBall zEq R)) :
    ∃ rBar > (0 : ℝ), ∃ qBar > (0 : ℝ), ∃ γ : ℝ → ℝ,
      rBar ≤ R ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        w^[k] z₀ ∈ Metric.closedBall zEq R ∧
        ‖w^[k] z₀ - zEq‖ ≤ expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ)) ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
        ∀ k : ℕ,
          perturbedTraj w z₀ q k ∈ Metric.closedBall zEq R ∧
          ‖perturbedTraj w z₀ q k - zEq‖ ≤
            expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ) +
              γ (Dynamics.disturbanceSup q (k + 1))) := by
  obtain ⟨r₀, hr₀_pos, _, hmap⟩ :=
    exists_radius_mapsTo_closedBall hV.pos_R (half_pos hV.pos_R) hw_eq hw_cont
  have hc₁ := hV.pos_c₁
  have hc₂ := hV.pos_c₂
  have hc := hV.pos_c
  have h1c_pos : 0 < 1 - c := by linarith [hV.c_lt_one]
  let c₀ : ℝ := c₁ * r₀ ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  let L' : ℝ := (L_V : ℝ) + 1
  have hL'_pos : 0 < L' := by positivity
  have hLV_le : (L_V : ℝ) ≤ L' := by linarith
  let qBar : ℝ := min (R / 2) (c * c₀ / L')
  have hqBar_pos : 0 < qBar :=
    lt_min (half_pos hV.pos_R) (div_pos (mul_pos hc hc₀_pos) hL'_pos)
  let rBar : ℝ := min R (Real.sqrt (c₀ / c₂))
  have hrBar_pos : 0 < rBar :=
    lt_min hV.pos_R (Real.sqrt_pos.mpr (div_pos hc₀_pos hc₂))
  let Cgain : ℝ := L' / (c * c₁)
  have hCgain_pos : 0 < Cgain := div_pos hL'_pos (mul_pos hc hc₁)
  let γ : ℝ → ℝ := fun s ↦ Real.sqrt (Cgain * s)
  have hγ : ODE.IsClassK γ := isClassK_sqrt_mul hCgain_pos
  have hstep : ∀ z ∈ Metric.closedBall zEq R, V z ≤ c₀ → ∀ d : E, ‖d‖ ≤ qBar →
      w z + d ∈ Metric.closedBall zEq R ∧
      V (w z + d) ≤ (1 - c) * V z + L' * ‖d‖ ∧
      V (w z + d) ≤ c₀ := by
    intro z hz hVz d hd
    have hnorm_sq : ‖z - zEq‖ ^ 2 ≤ r₀ ^ 2 := by
      have hlow := hV.lower hz
      nlinarith
    have hnorm_le : ‖z - zEq‖ ≤ r₀ := by
      have h1 : Real.sqrt (‖z - zEq‖ ^ 2) ≤ Real.sqrt (r₀ ^ 2) := Real.sqrt_le_sqrt hnorm_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr₀_pos.le] at h1
    have hwz_half : w z ∈ Metric.closedBall zEq (R / 2) :=
      hmap z (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hnorm_le))
    have hwzR : w z ∈ Metric.closedBall zEq R :=
      Metric.closedBall_subset_closedBall (by linarith [hV.pos_R]) hwz_half
    have hwzdR : w z + d ∈ Metric.closedBall zEq R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖w z - zEq‖ ≤ R / 2 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hwz_half
      have h2 : ‖d‖ ≤ R / 2 := hd.trans (min_le_left _ _)
      have htri : ‖w z + d - zEq‖ ≤ ‖w z - zEq‖ + ‖d‖ := by
        simpa [add_sub_right_comm] using norm_add_le (w z - zEq) d
      linarith
    have hlip_diff : V (w z + d) - V (w z) ≤ L' * ‖d‖ := by
      have hdist := hV_lip.dist_le_mul (w z + d) hwzdR (w z) hwzR
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hdist
      have hle1 : V (w z + d) - V (w z) ≤ (L_V : ℝ) * ‖d‖ := (le_abs_self _).trans hdist
      exact hle1.trans (mul_le_mul_of_nonneg_right hLV_le (norm_nonneg d))
    have hdec := hV.decrease hz
    have hV_step : V (w z + d) ≤ (1 - c) * V z + L' * ‖d‖ := by linarith
    have hL'd : L' * ‖d‖ ≤ c * c₀ := by
      have h1 : ‖d‖ ≤ c * c₀ / L' := hd.trans (min_le_right _ _)
      have h2 : L' * ‖d‖ ≤ L' * (c * c₀ / L') := mul_le_mul_of_nonneg_left h1 hL'_pos.le
      have h3 : L' * (c * c₀ / L') = c * c₀ := by field_simp [hL'_pos.ne']
      linarith
    have hV_c₀ : V (w z + d) ≤ c₀ := by nlinarith
    exact ⟨hwzdR, hV_step, hV_c₀⟩
  have hpert : ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
      ∀ k : ℕ, perturbedTraj w z₀ q k ∈ Metric.closedBall zEq R ∧
        ‖perturbedTraj w z₀ q k - zEq‖ ≤
          expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ) +
            γ (Dynamics.disturbanceSup q (k + 1)) := by
    intro z₀ hz₀ q hq k
    have hz₀_norm : ‖z₀ - zEq‖ ≤ rBar := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz₀
    have hz₀_R : z₀ ∈ Metric.closedBall zEq R :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz₀_norm.trans (min_le_left _ _))
    have hVz₀_c₀ : V z₀ ≤ c₀ := by
      have hle_sqrt : ‖z₀ - zEq‖ ≤ Real.sqrt (c₀ / c₂) :=
        hz₀_norm.trans (min_le_right _ _)
      have hsq_le : ‖z₀ - zEq‖ ^ 2 ≤ c₀ / c₂ := by
        calc ‖z₀ - zEq‖ ^ 2 ≤ (Real.sqrt (c₀ / c₂)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
          _ = c₀ / c₂ := Real.sq_sqrt (div_nonneg hc₀_pos.le hc₂.le)
      have hup := hV.upper hz₀_R
      have hmul : c₂ * ‖z₀ - zEq‖ ^ 2 ≤ c₂ * (c₀ / c₂) :=
        mul_le_mul_of_nonneg_left hsq_le hc₂.le
      have hcancel : c₂ * (c₀ / c₂) = c₀ := by field_simp [hc₂.ne']
      linarith
    have hind : ∀ n : ℕ,
        perturbedTraj w z₀ q n ∈ Metric.closedBall zEq R ∧
        V (perturbedTraj w z₀ q n) ≤ c₀ ∧
        V (perturbedTraj w z₀ q n) ≤
          (1 - c) ^ n * V z₀ + (L' / c) * Dynamics.disturbanceSup q n := by
      intro n
      induction n with
      | zero =>
        simp only [perturbedTraj_zero, pow_zero, one_mul, Dynamics.disturbanceSup_zero,
          mul_zero, add_zero]
        exact ⟨hz₀_R, hVz₀_c₀, le_rfl⟩
      | succ n ih =>
        obtain ⟨hnR, hnV_c₀, hnV_bd⟩ := ih
        obtain ⟨hnextR, hnext_step, hnext_c₀⟩ :=
          hstep _ hnR hnV_c₀ (q n) (hq n)
        refine ⟨hnextR, hnext_c₀, ?_⟩
        rw [perturbedTraj_succ]
        have hdn : Dynamics.disturbanceSup q n ≤ Dynamics.disturbanceSup q (n + 1) :=
          disturbanceSup_le_succ q n
        have hqn : ‖q n‖ ≤ Dynamics.disturbanceSup q (n + 1) :=
          Dynamics.norm_le_disturbanceSup q (Nat.lt_succ_self n)
        have hLc_nn : 0 ≤ L' / c := div_nonneg hL'_pos.le hc.le
        have halg : (1 - c) * (L' / c) + L' = L' / c := by field_simp [hc.ne']; ring
        calc V (w (perturbedTraj w z₀ q n) + q n)
            ≤ (1 - c) * V (perturbedTraj w z₀ q n) + L' * ‖q n‖ := hnext_step
          _ ≤ (1 - c) * ((1 - c) ^ n * V z₀ + (L' / c) * Dynamics.disturbanceSup q n) +
                L' * Dynamics.disturbanceSup q (n + 1) := by
              have h1 := mul_le_mul_of_nonneg_left hnV_bd h1c_pos.le
              have h2 := mul_le_mul_of_nonneg_left hqn hL'_pos.le
              linarith
          _ ≤ (1 - c) * ((1 - c) ^ n * V z₀ + (L' / c) * Dynamics.disturbanceSup q (n + 1)) +
                L' * Dynamics.disturbanceSup q (n + 1) := by
              have h1 : (L' / c) * Dynamics.disturbanceSup q n ≤
                  (L' / c) * Dynamics.disturbanceSup q (n + 1) :=
                mul_le_mul_of_nonneg_left hdn hLc_nn
              have h2 := mul_le_mul_of_nonneg_left h1 h1c_pos.le
              linarith
          _ = (1 - c) ^ (n + 1) * V z₀ + ((1 - c) * (L' / c) + L') *
                Dynamics.disturbanceSup q (n + 1) := by ring
          _ = (1 - c) ^ (n + 1) * V z₀ + (L' / c) * Dynamics.disturbanceSup q (n + 1) := by
              rw [halg]
    obtain ⟨hkR, _, hkV⟩ := hind k
    refine ⟨hkR, ?_⟩
    have hlow := hV.lower hkR
    have hup0 := hV.upper hz₀_R
    have hpow_nn : 0 ≤ (1 - c) ^ k := pow_nonneg h1c_pos.le k
    have hV_quad : c₁ * ‖perturbedTraj w z₀ q k - zEq‖ ^ 2 ≤
        (1 - c) ^ k * (c₂ * ‖z₀ - zEq‖ ^ 2) + (L' / c) * Dynamics.disturbanceSup q k := by
      have h1 := mul_le_mul_of_nonneg_left hup0 hpow_nn
      linarith
    have hsq_le : ‖perturbedTraj w z₀ q k - zEq‖ ^ 2 ≤
        (expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ)) ^ 2 +
          Cgain * Dynamics.disturbanceSup q k := by
      have hdiv : ‖perturbedTraj w z₀ q k - zEq‖ ^ 2 ≤
          ((1 - c) ^ k * (c₂ * ‖z₀ - zEq‖ ^ 2) +
            (L' / c) * Dynamics.disturbanceSup q k) / c₁ :=
        (le_div_iff₀' hc₁).mpr hV_quad
      have hrpow_sq : ((1 - c) ^ ((k : ℝ) / 2)) ^ 2 = (1 - c) ^ k := by
        rw [sq, ← Real.rpow_add h1c_pos, add_halves, Real.rpow_natCast]
      have hexp_sq : (expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ)) ^ 2 =
          (c₂ / c₁) * ‖z₀ - zEq‖ ^ 2 * (1 - c) ^ k := by
        rw [expDecayKL_apply, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le), hrpow_sq]
      rw [hexp_sq]
      have hEq : ((1 - c) ^ k * (c₂ * ‖z₀ - zEq‖ ^ 2) +
            (L' / c) * Dynamics.disturbanceSup q k) / c₁ =
          (c₂ / c₁) * ‖z₀ - zEq‖ ^ 2 * (1 - c) ^ k + Cgain * Dynamics.disturbanceSup q k := by
        dsimp only [Cgain]
        field_simp [hc₁.ne', hc.ne']
      linarith
    have hA_nn : 0 ≤ expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ) := by
      rw [expDecayKL_apply]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (Real.rpow_nonneg h1c_pos.le _)
    have hB_nn : 0 ≤ γ (Dynamics.disturbanceSup q k) := Real.sqrt_nonneg _
    have hsum_sq : (expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ)) ^ 2 +
          Cgain * Dynamics.disturbanceSup q k ≤
        (expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ) + γ (Dynamics.disturbanceSup q k)) ^ 2 := by
      have hB_sq : (γ (Dynamics.disturbanceSup q k)) ^ 2 =
          Cgain * Dynamics.disturbanceSup q k :=
        Real.sq_sqrt (mul_nonneg hCgain_pos.le (Dynamics.disturbanceSup_nonneg q k))
      have hcross : 0 ≤ 2 * expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ) *
          γ (Dynamics.disturbanceSup q k) := by positivity
      nlinarith
    have hnorm_le_k : ‖perturbedTraj w z₀ q k - zEq‖ ≤
        expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ) + γ (Dynamics.disturbanceSup q k) := by
      have h1 := Real.sqrt_le_sqrt (hsq_le.trans hsum_sq)
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (add_nonneg hA_nn hB_nn)] at h1
    have hγ_le : γ (Dynamics.disturbanceSup q k) ≤ γ (Dynamics.disturbanceSup q (k + 1)) :=
      hγ.monotoneOn (Dynamics.disturbanceSup_nonneg q k)
        (Dynamics.disturbanceSup_nonneg q (k + 1)) (disturbanceSup_le_succ q k)
    linarith
  refine ⟨rBar, hrBar_pos, qBar, hqBar_pos, γ, min_le_left _ _, hγ, ?_, hpert⟩
  intro z₀ hz₀ k
  obtain ⟨hmem0, hbd0⟩ := hpert z₀ hz₀ (fun _ ↦ 0) (fun _ ↦ by simpa using hqBar_pos.le) k
  rw [perturbedTraj_zero_disturbance] at hmem0 hbd0
  rw [disturbanceSup_zero_seq, hγ.map_zero, add_zero] at hbd0
  exact ⟨hmem0, hbd0⟩

/-- Exponential local ISS transfer in any proper normed space: a locally Lipschitz local
quadratic Lyapunov certificate yields local ISS with the exact exponential decay profile
`expDecayKL c₁ c₂ c s k = \sqrt{c₂ / c₁} \cdot s \cdot (1 - c)^{k / 2}` matching the
unperturbed decay rate. -/
theorem prop_iss_transfer_exponential {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {w : E → E} {zEq : E} {R : ℝ} {V : E → ℝ} {c₁ c₂ c : ℝ}
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq)
    (hV : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) (hV_lip : LocallyLipschitz V) :
    ∃ rBar > (0 : ℝ), ∃ qBar > (0 : ℝ), ∃ γ : ℝ → ℝ,
      rBar ≤ R ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        w^[k] z₀ ∈ Metric.closedBall zEq R ∧
        ‖w^[k] z₀ - zEq‖ ≤ expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ)) ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → E, (∀ j, ‖q j‖ ≤ qBar) →
        ∀ k : ℕ,
          perturbedTraj w z₀ q k ∈ Metric.closedBall zEq R ∧
          ‖perturbedTraj w z₀ q k - zEq‖ ≤
            expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ) +
              γ (Dynamics.disturbanceSup q (k + 1))) := by
  obtain ⟨L_V, hlip⟩ := locallyLipschitz_lipschitzOnWith_closedBall hV_lip zEq R
  exact prop_iss_transfer_exponential_of_lipschitzOn hw_eq hw_cont hV hlip

end ISSTransfer

end Papers.arxiv_2610_24373
