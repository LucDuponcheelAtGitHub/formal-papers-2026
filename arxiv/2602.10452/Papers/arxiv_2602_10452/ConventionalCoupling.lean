module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoye Pan, Haozhe Lei, Fan Zuo, Zilin
   Bian, Tao Li, "Distributed Online Convex Optimization with Nonseparable Costs and
   Constraints", arXiv:2602.10452, https://arxiv.org/abs/2602.10452. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10452.ProblemAndAlgorithm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conventional Decision-Sharing Trajectory and Consensus Coupling Analysis

Formalization in Lean under standard Lean axioms of the conventional local decision-sharing
primal-dual consensus trajectory and cumulative consensus coupling bounds from Zhaoye Pan, Haozhe
Lei, Fan Zuo, Zilin Bian, and Tao Li, *Distributed Online Convex Optimization with Nonseparable
Costs and Constraints* (`arXiv:2602.10452v2`), contrasting conventional local decision-sharing
consensus with global belief consensus:

1. **Conventional local decision-sharing operators and trajectory**: the local Lagrangian update
   direction `conventionalUpdateDir`, the instantaneous-violation penalty multiplier
   `violationDual`, and the projected consensus primal sequence `conventionalDecisionSeq` with
   feasibility invariance (`conventionalDecisionSeq_mem`, `kronIdMap_conventionalDecisionSeq_mem`).
2. **Update-direction norm and spectral consensus coupling bounds**: deriving local update norm
   bounds (`norm_conventionalUpdateDir_le`, `norm_violationDual_le`,
   `norm_conventionalUpdateDir_violationDual_le`), spectral network disagreement accumulation
   bounds (`conventionalDecisionSeq_dispersion_one_step_le`,
   `conventionalDecisionSeq_dispersion_sum_le`,
   `conventionalDecisionSeq_dispersion_sum_le_consensusReplicate`) directly from
   `IsNetworkConsensusMatrix`, the end-to-end coupling inequalities
   (`conventional_consensus_coupling_bound_general`, `conventional_consensus_coupling_bound`,
   `conventional_consensus_coupling_bound_single_agent`,
   `conventional_consensus_coupling_bound_scalar`), and the `α_t = T^{-1/2}` consequences
   (`conventional_coupling_three_quarters_rate`,
   `conventional_coupling_three_quarters_rate_scalar`).
3. **Genuine trajectory witnesses on `Fin 4`**: explicit 4-agent trajectories over
   `EuclideanSpace ℝ (Fin 1)` with lazy complete-graph mixing (`σ = 1 / 2`, `C_net = 4`), proving
   strict failure of the unscaled `C_net * G_f` constant on an unclipped Slater-feasible trajectory
   (`errata_eq18_missing_agent_factor_trajectory`) and non-vacuity of the positive violation
   coupling rate (`conventional_coupling_positive_violation_trajectory_witness`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.10452v2`):

- Section 3.2, Proposition 1 (`\label{cor:global_belief_advantage}`, lines 331–353) and Eq.
  (`\label{eq:coupling_bound}`, lines 341–348): `conventional_consensus_coupling_bound_general`,
  `conventional_consensus_coupling_bound`, `conventional_consensus_coupling_bound_single_agent`,
  `conventional_consensus_coupling_bound_scalar`, `conventional_coupling_three_quarters_rate`,
  `conventional_coupling_three_quarters_rate_scalar`.
- Appendix E (`Derivation of Inequality \eqref{eq:coupling_bound}`, lines 793–819):
  - Local update direction (line 804) and penalty dual multiplier (line 810):
    `conventionalUpdateDir`, `violationDual`, `conventionalDecisionSeq`.
  - Eq. (`\label{eq:norm_bound}`, line 808) and violation-dual substitution (lines 810–813):
    `norm_conventionalUpdateDir_le`, `norm_violationDual_le`,
    `norm_conventionalUpdateDir_violationDual_le`.
  - Eq. (`\label{eq:consensus_general}`, line 800):
    `conventionalDecisionSeq_dispersion_sum_le`,
    `conventionalDecisionSeq_dispersion_sum_le_consensusReplicate`.

## Formalization Notes

In `main.tex` (`arXiv:2602.10452v2`, Appendix E, lines 814–817),
substituting the per-agent update bound
`‖d_{i,t}‖ ≤ G_f + G'_g ∑_{k=1}^m max(g_{i,t,k}(x_{i,t}), 0)` into the network consensus
inequality `∑_t ∑_i ‖x_{i,t} - x̄_t‖ ≤ C_net ∑_t α_t ∑_i ‖d_{i,t}‖` sums the constant `G_f` over
all `N` agents, yielding `C_1 = N C_net G_f` rather than `C_net G_f` whenever `N ≠ 1`. Below,
`conventional_consensus_coupling_bound_general`, `conventional_consensus_coupling_bound`, and
`conventional_consensus_coupling_bound_scalar` prove the bound with `(N : ℝ) * C_net * G_f` (and
`conventional_consensus_coupling_bound_single_agent` recovers `C_net * G_f` at `N = 1`), while
`errata_eq18_missing_agent_factor_trajectory` demonstrates on a `4`-agent trajectory over horizon
`T = 16` with `C_net = √4 / (1 - 1 / 2) = 4` that cumulative consensus disagreement equals
`28 + 1 / 16384`, strictly exceeding `C_net * G_f * ∑_t α_t = 16`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_10452

/-! ### 1. Conventional Local Decision-Sharing Operators and Trajectory -/

section Trajectory

/-- Local primal-dual update direction `∇ f_i(x_i) + ∑ k, λ_{i,k} • ∇ g_{i,k}(x_i)` of agent `i`
on a common Hilbert decision space `E`. -/
noncomputable def conventionalUpdateDir {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_t : Fin N → E → ℝ) (g_t : Fin N → E → EuclideanSpace ℝ (Fin m))
    (lam_t : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin N) (x_i : E) : E :=
  gradient (f_t i) x_i + ∑ k : Fin m, lam_t i k • gradient (fun z ↦ g_t i z k) x_i

/-- Definitional unfolding of `conventionalUpdateDir`. -/
@[grind =]
theorem conventionalUpdateDir_def {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_t : Fin N → E → ℝ) (g_t : Fin N → E → EuclideanSpace ℝ (Fin m))
    (lam_t : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin N) (x_i : E) :
    conventionalUpdateDir f_t g_t lam_t i x_i =
      gradient (f_t i) x_i + ∑ k : Fin m, lam_t i k • gradient (fun z ↦ g_t i z k) x_i := rfl

/-- Scalar coordinate evaluation of `conventionalUpdateDir` on `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem conventionalUpdateDir_apply {N m d : ℕ}
    (f_t : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g_t : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (lam_t : Fin N → EuclideanSpace ℝ (Fin m))
    (i : Fin N) (x_i : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    conventionalUpdateDir f_t g_t lam_t i x_i r =
      gradient (f_t i) x_i r + ∑ k : Fin m, lam_t i k * gradient (fun z ↦ g_t i z k) x_i r := by
  simp [conventionalUpdateDir_def]

/-- Penalty dual multiplier `k ↦ γ * max (g_t i x_i k) 0` proportional to instantaneous local
constraint violations. -/
noncomputable def violationDual {N m : ℕ} {E : Type*} (γ : ℝ)
    (g_t : Fin N → E → EuclideanSpace ℝ (Fin m)) (i : Fin N) (x_i : E) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ γ * max (g_t i x_i k) 0

/-- Definitional unfolding of `violationDual`. -/
theorem violationDual_def {N m : ℕ} {E : Type*} (γ : ℝ)
    (g_t : Fin N → E → EuclideanSpace ℝ (Fin m)) (i : Fin N) (x_i : E) :
    violationDual γ g_t i x_i = WithLp.toLp 2 fun k ↦ γ * max (g_t i x_i k) 0 := rfl

/-- Coordinate evaluation of `violationDual`. -/
@[simp, grind =]
theorem violationDual_apply {N m : ℕ} {E : Type*} (γ : ℝ)
    (g_t : Fin N → E → EuclideanSpace ℝ (Fin m)) (i : Fin N) (x_i : E) (k : Fin m) :
    violationDual γ g_t i x_i k = γ * max (g_t i x_i k) 0 := rfl

/-- Coordinatewise nonnegativity of `violationDual` when `0 ≤ γ`. -/
theorem violationDual_nonneg {N m : ℕ} {E : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    (g_t : Fin N → E → EuclideanSpace ℝ (Fin m)) (i : Fin N) (x_i : E) (k : Fin m) :
    0 ≤ violationDual γ g_t i x_i k :=
  mul_nonneg hγ (le_max_right _ 0)

/-- Zero-indexed primal trajectory `t ↦ x_t` of conventional local decision-sharing consensus
with penalty dual multipliers `violationDual` and coordinatewise metric projection onto `X`. -/
noncomputable def conventionalDecisionSeq {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (X : Set E) (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ E) : ℕ → PiLp 2 fun _ : Fin N ↦ E
  | 0 => x₀
  | t + 1 =>
    let x_t := conventionalDecisionSeq X f g γ W α x₀ t
    WithLp.toLp 2 fun i ↦ Optimization.metricProj X
      (Matrix.kronIdMap W x_t i -
        α t • conventionalUpdateDir (f t) (g t)
          (fun j ↦ violationDual γ (g t) j (x_t j)) i (x_t i))

/-- Initial state of `conventionalDecisionSeq` at `t = 0`. -/
@[simp, grind =]
theorem conventionalDecisionSeq_zero {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (X : Set E) (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ E) :
    conventionalDecisionSeq X f g γ W α x₀ 0 = x₀ := rfl

/-- One-step recursion for `conventionalDecisionSeq`. -/
@[simp]
theorem conventionalDecisionSeq_succ {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (X : Set E) (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ E) (t : ℕ) :
    conventionalDecisionSeq X f g γ W α x₀ (t + 1) =
      WithLp.toLp 2 fun i ↦ Optimization.metricProj X
        (Matrix.kronIdMap W (conventionalDecisionSeq X f g γ W α x₀ t) i -
          α t • conventionalUpdateDir (f t) (g t)
            (fun j ↦ violationDual γ (g t) j (conventionalDecisionSeq X f g γ W α x₀ t j))
            i (conventionalDecisionSeq X f g γ W α x₀ t i)) := rfl

/-- Feasibility invariance of `conventionalDecisionSeq`: if `X` is nonempty, closed, and convex
and every agent starts in `X`, then every iterate remains in `X`. -/
theorem conventionalDecisionSeq_mem {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ E} (hx₀ : ∀ i : Fin N, x₀ i ∈ X) (t : ℕ) (i : Fin N) :
    conventionalDecisionSeq X f g γ W α x₀ t i ∈ X := by
  induction t generalizing i with
  | zero => exact hx₀ i
  | succ t _ => exact Optimization.metricProj_mem hX_ne hX_cl hX_conv _

/-- Doubly stochastic consensus mixing preserves feasibility in `X` along
`conventionalDecisionSeq`. -/
theorem kronIdMap_conventionalDecisionSeq_mem {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (α : ℕ → ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ E} (hx₀ : ∀ i : Fin N, x₀ i ∈ X)
    (t : ℕ) (i : Fin N) :
    Matrix.kronIdMap W (conventionalDecisionSeq X f g γ W α x₀ t) i ∈ X := by
  rw [Matrix.kronIdMap_apply]
  exact hX_conv.sum_mem (fun _ _ ↦ nonneg_of_mem_doublyStochastic hW)
    (sum_row_of_mem_doublyStochastic hW i)
    (fun j _ ↦ conventionalDecisionSeq_mem hX_ne hX_cl hX_conv f g γ W α hx₀ t j)

end Trajectory

/-! ### 2. Update-Direction Norm Bounds and Network Consensus Coupling -/

section CouplingBounds

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    ∑ i : ι, a i ^ 2 ≤ (∑ i : ι, a i) ^ 2 := by
  calc ∑ i : ι, a i ^ 2
      = ∑ i : ι, a i * a i := by simp [sq]
    _ ≤ ∑ i : ι, a i * (∑ j : ι, a j) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)) (ha i)
    _ = (∑ i : ι, a i) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma consensusDispersion_le_sum_norm {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : PiLp 2 fun _ : Fin N ↦ E) :
    Optimization.consensusDispersion p ≤ ∑ i : Fin N, ‖p i‖ := by
  have hsq : Optimization.consensusDispersion p ^ 2 ≤ (∑ i : Fin N, ‖p i‖) ^ 2 := by
    rw [Optimization.consensusDispersion_sq]
    exact (Optimization.consensusDispersionSq_le_sum_norm_sq p).trans
      (sum_sq_le_sq_sum_of_nonneg fun i ↦ norm_nonneg (p i))
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun i _ ↦ norm_nonneg (p i))

private lemma sum_norm_sub_agentAvg_le {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : Fin N ↦ E) :
    ∑ i : Fin N, ‖x i - Optimization.agentAvg x‖ ≤
      Real.sqrt N * Optimization.consensusDispersion x := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin N ↦ (1 : ℝ)) (fun i : Fin N ↦ ‖x i - Optimization.agentAvg x‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Optimization.consensusDispersionSq_eq_sum] at hcs
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Optimization.consensusDispersion_def, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  exact Real.sqrt_le_sqrt hcs

/-- Norm bound on `conventionalUpdateDir`: if the local cost gradient has norm at most `G_f` and
the local constraint Jacobian has Frobenius norm squared at most `G_g ^ 2` (`0 ≤ G_g`), then
`‖conventionalUpdateDir f_t g_t lam_t i x_i‖ ≤ G_f + G_g * ‖lam_t i‖`. -/
theorem norm_conventionalUpdateDir_le {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_t : Fin N → E → ℝ) (g_t : Fin N → E → EuclideanSpace ℝ (Fin m))
    (lam_t : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin N) (x_i : E)
    {G_f G_g : ℝ} (hGg : 0 ≤ G_g)
    (hf : ‖gradient (f_t i) x_i‖ ≤ G_f)
    (hg : ∑ k : Fin m, ‖gradient (fun z ↦ g_t i z k) x_i‖ ^ 2 ≤ G_g ^ 2) :
    ‖conventionalUpdateDir f_t g_t lam_t i x_i‖ ≤ G_f + G_g * ‖lam_t i‖ := by
  rw [conventionalUpdateDir_def]
  have htri : ‖gradient (f_t i) x_i + ∑ k : Fin m, lam_t i k • gradient (fun z ↦ g_t i z k) x_i‖ ≤
      ‖gradient (f_t i) x_i‖ + ∑ k : Fin m, ‖lam_t i k • gradient (fun z ↦ g_t i z k) x_i‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦ |lam_t i k|
  let v : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun k ↦ ‖gradient (fun z ↦ g_t i z k) x_i‖
  have huv : ∑ k : Fin m, ‖lam_t i k • gradient (fun z ↦ g_t i z k) x_i‖ = ⟪u, v⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, mul_comm]
  have hu_norm : ‖u‖ = ‖lam_t i‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [u]
  have hv_le : ‖v‖ ≤ G_g := by
    refine le_of_sq_le_sq ?_ hGg
    rw [PiLp.norm_sq_eq_of_L2]
    exact (Finset.sum_congr rfl fun k _ ↦ by simp [v]).trans_le hg
  have hcs : ∑ k : Fin m, ‖lam_t i k • gradient (fun z ↦ g_t i z k) x_i‖ ≤ ‖lam_t i‖ * G_g := by
    rw [huv, ← hu_norm]
    exact (real_inner_le_norm u v).trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg u))
  linarith

/-- Euclidean norm bound on `violationDual`: for `0 ≤ γ`,
`‖violationDual γ g_t i x_i‖ ≤ γ * ∑ k : Fin m, max (g_t i x_i k) 0`. -/
theorem norm_violationDual_le {N m : ℕ} {E : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    (g_t : Fin N → E → EuclideanSpace ℝ (Fin m)) (i : Fin N) (x_i : E) :
    ‖violationDual γ g_t i x_i‖ ≤ γ * ∑ k : Fin m, max (g_t i x_i k) 0 := by
  have hrhs_nn : 0 ≤ γ * ∑ k : Fin m, max (g_t i x_i k) 0 :=
    mul_nonneg hγ (Finset.sum_nonneg fun k _ ↦ le_max_right (g_t i x_i k) 0)
  refine le_of_sq_le_sq ?_ hrhs_nn
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ k : Fin m, ‖violationDual γ g_t i x_i k‖ ^ 2
      = ∑ k : Fin m, (γ * max (g_t i x_i k) 0) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [violationDual_apply, Real.norm_eq_abs, sq_abs]
    _ ≤ (∑ k : Fin m, γ * max (g_t i x_i k) 0) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg fun k ↦ mul_nonneg hγ (le_max_right _ 0)
    _ = (γ * ∑ k : Fin m, max (g_t i x_i k) 0) ^ 2 := by rw [← Finset.mul_sum]

/-- Combined local update norm bound with `violationDual`: under objective gradient bound `G_f`,
constraint Jacobian bound `G_g` (`0 ≤ G_g`), and `0 ≤ γ`,
`‖conventionalUpdateDir f_t g_t (fun j ↦ violationDual γ g_t j (x j)) i (x i)‖` is at most
`G_f + (G_g * γ) * ∑ k : Fin m, max (g_t i (x i) k) 0`. -/
theorem norm_conventionalUpdateDir_violationDual_le {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_t : Fin N → E → ℝ) (g_t : Fin N → E → EuclideanSpace ℝ (Fin m))
    (x : Fin N → E) (i : Fin N) {G_f G_g γ : ℝ}
    (hGg : 0 ≤ G_g) (hγ : 0 ≤ γ)
    (hf : ‖gradient (f_t i) (x i)‖ ≤ G_f)
    (hg : ∑ k : Fin m, ‖gradient (fun z ↦ g_t i z k) (x i)‖ ^ 2 ≤ G_g ^ 2) :
    ‖conventionalUpdateDir f_t g_t (fun j ↦ violationDual γ g_t j (x j)) i (x i)‖ ≤
      G_f + (G_g * γ) * ∑ k : Fin m, max (g_t i (x i) k) 0 := by
  calc ‖conventionalUpdateDir f_t g_t (fun j ↦ violationDual γ g_t j (x j)) i (x i)‖
      ≤ G_f + G_g * ‖violationDual γ g_t i (x i)‖ :=
        norm_conventionalUpdateDir_le f_t g_t _ i (x i) hGg hf hg
    _ ≤ G_f + G_g * (γ * ∑ k : Fin m, max (g_t i (x i) k) 0) := by
        have hvd := norm_violationDual_le hγ g_t i (x i)
        gcongr
    _ = G_f + (G_g * γ) * ∑ k : Fin m, max (g_t i (x i) k) 0 := by ring

/-- One-step spectral contraction recursion for the Euclidean consensus dispersion of
`conventionalDecisionSeq` under `IsNetworkConsensusMatrix`. -/
theorem conventionalDecisionSeq_dispersion_one_step_le {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    {X : Set E} (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α : ℕ → ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ E) (t : ℕ) :
    let x := conventionalDecisionSeq X f g γ W α x₀
    let d : Fin N → E := fun i ↦
      conventionalUpdateDir (f t) (g t) (fun j ↦ violationDual γ (g t) j (x t j)) i (x t i)
    Optimization.consensusDispersion (x (t + 1)) ≤
      σ * Optimization.consensusDispersion (x t) + |α t| * ∑ i : Fin N, ‖d i‖ := by
  intro x d
  let p : PiLp 2 fun _ : Fin N ↦ E := WithLp.toLp 2 d
  have hbase := Optimization.consensusDispersion_proj_kronIdMap_sub_le
    hW.doublyStochastic hW.posSemidef hX_ne hX_cl hX_conv (α t) (x t) p
  have h1 : Optimization.secondLargestEigenvalueMax W hW.posSemidef.isHermitian *
      Optimization.consensusDispersion (x t) ≤
        σ * Optimization.consensusDispersion (x t) :=
    mul_le_mul_of_nonneg_right hW.secondLargestEigenvalueMax_le
      (Optimization.consensusDispersion_nonneg (x t))
  have h2 : |α t| * Optimization.consensusDispersion p ≤ |α t| * ∑ i : Fin N, ‖d i‖ :=
    mul_le_mul_of_nonneg_left (consensusDispersion_le_sum_norm p) (abs_nonneg (α t))
  exact hbase.trans (add_le_add h1 h2)

/-- Cumulative primal consensus disagreement bound for `conventionalDecisionSeq` in terms of
initial dispersion and accumulated local update norms under `IsNetworkConsensusMatrix`. -/
theorem conventionalDecisionSeq_dispersion_sum_le {N m T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    {X : Set E} (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α : ℕ → ℝ) (hα : ∀ t < T, 0 ≤ α t)
    (x₀ : PiLp 2 fun _ : Fin N ↦ E) :
    let x := conventionalDecisionSeq X f g γ W α x₀
    let d : ℕ → Fin N → E := fun t i ↦
      conventionalUpdateDir (f t) (g t) (fun j ↦ violationDual γ (g t) j (x t j)) i (x t i)
    ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      Real.sqrt N * Optimization.consensusDispersion x₀ / (1 - σ) +
        (Real.sqrt N / (1 - σ)) * ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ‖d t i‖ := by
  intro x d
  have hrec : ∀ t : ℕ,
      Optimization.consensusDispersion (x (t + 1)) ≤
        σ * Optimization.consensusDispersion (x t) + |α t| * ∑ i : Fin N, ‖d t i‖ :=
    conventionalDecisionSeq_dispersion_one_step_le hW hX_ne hX_cl hX_conv f g γ α x₀
  have hsum_l2 := Optimization.sum_le_of_linear_contraction_seq
    (fun t ↦ Optimization.consensusDispersion_nonneg (x t)) hrec hW.spectral_gap_lt_one T
  have habs_eq : ∑ t ∈ Finset.range T, |α t| * ∑ i : Fin N, ‖d t i‖ =
      ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ‖d t i‖ :=
    Finset.sum_congr rfl fun t ht ↦ by rw [abs_of_nonneg (hα t (Finset.mem_range.mp ht))]
  rw [habs_eq, show x 0 = x₀ from rfl] at hsum_l2
  calc ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖
      ≤ ∑ t ∈ Finset.range T, Real.sqrt N * Optimization.consensusDispersion (x t) :=
        Finset.sum_le_sum fun t _ ↦ sum_norm_sub_agentAvg_le (x t)
    _ = Real.sqrt N * ∑ t ∈ Finset.range T, Optimization.consensusDispersion (x t) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt N *
          (Optimization.consensusDispersion x₀ / (1 - σ) +
            (∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ‖d t i‖) / (1 - σ)) :=
        mul_le_mul_of_nonneg_left hsum_l2 (Real.sqrt_nonneg N)
    _ = Real.sqrt N * Optimization.consensusDispersion x₀ / (1 - σ) +
          (Real.sqrt N / (1 - σ)) * ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ‖d t i‖ := by ring

/-- Common-initialization specialization of `conventionalDecisionSeq_dispersion_sum_le`: when
`x₀ = Optimization.consensusReplicate x_init`, cumulative consensus disagreement is bounded by
`(Real.sqrt N / (1 - σ)) * ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ‖d t i‖`. -/
theorem conventionalDecisionSeq_dispersion_sum_le_consensusReplicate {N m T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    {X : Set E} (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α : ℕ → ℝ) (hα : ∀ t < T, 0 ≤ α t) (x_init : E) :
    let x := conventionalDecisionSeq X f g γ W α (Optimization.consensusReplicate x_init)
    let d : ℕ → Fin N → E := fun t i ↦
      conventionalUpdateDir (f t) (g t) (fun j ↦ violationDual γ (g t) j (x t j)) i (x t i)
    ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      (Real.sqrt N / (1 - σ)) * ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ‖d t i‖ := by
  have h := conventionalDecisionSeq_dispersion_sum_le hW hX_ne hX_cl hX_conv f g γ α hα
    (Optimization.consensusReplicate x_init)
  simpa using h

/-- General conventional local decision-sharing consensus coupling bound along
`conventionalDecisionSeq` from any feasible initial profile
`x₀ ∈ Optimization.productSet fun _ : Fin N ↦ X`: cumulative primal disagreement is bounded by
`Real.sqrt N * Optimization.consensusDispersion x₀ / (1 - σ)` plus the step-weighted gradient and
local constraint violation terms with leading constant `(N : ℝ) * (Real.sqrt N / (1 - σ)) * G_f`. -/
theorem conventional_consensus_coupling_bound_general {N m T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    {X : Set E} (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {x₀ : PiLp 2 fun _ : Fin N ↦ E} (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ X)
    (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    {G_f G_g γ : ℝ} (hGg : 0 ≤ G_g) (hγ : 0 ≤ γ)
    (α : ℕ → ℝ) (hα : ∀ t < T, 0 ≤ α t)
    (hf : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X, ‖gradient (f t i) z‖ ≤ G_f)
    (hg : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X,
      ∑ k : Fin m, ‖gradient (fun w ↦ g t i w k) z‖ ^ 2 ≤ G_g ^ 2) :
    let x := conventionalDecisionSeq X f g γ W α x₀
    let C_net := Real.sqrt N / (1 - σ)
    ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      Real.sqrt N * Optimization.consensusDispersion x₀ / (1 - σ) +
        ((N : ℝ) * C_net * G_f) * (∑ t ∈ Finset.range T, α t) +
        (C_net * (G_g * γ)) *
          ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 := by
  intro x C_net
  have hx_mem : ∀ t i, x t i ∈ X :=
    conventionalDecisionSeq_mem hX_ne hX_cl hX_conv f g γ W α hx₀
  have hcons := conventionalDecisionSeq_dispersion_sum_le hW hX_ne hX_cl hX_conv f g γ α hα x₀
  let d : ℕ → Fin N → E := fun t i ↦
    conventionalUpdateDir (f t) (g t) (fun j ↦ violationDual γ (g t) j (x t j)) i (x t i)
  have hstep : ∀ t ∈ Finset.range T,
      α t * ∑ i : Fin N, ‖d t i‖ ≤
        ((N : ℝ) * G_f) * α t +
          (G_g * γ) * (α t * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0) := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have hsum_i : ∑ i : Fin N, ‖d t i‖ ≤
        (N : ℝ) * G_f + (G_g * γ) * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 := by
      calc ∑ i : Fin N, ‖d t i‖
          ≤ ∑ i : Fin N, (G_f + (G_g * γ) * ∑ k : Fin m, max (g t i (x t i) k) 0) :=
            Finset.sum_le_sum fun i _ ↦
              norm_conventionalUpdateDir_violationDual_le (f t) (g t) (fun j ↦ x t j) i hGg hγ
                (hf t ht i (x t i) (hx_mem t i)) (hg t ht i (x t i) (hx_mem t i))
        _ = (N : ℝ) * G_f +
              (G_g * γ) * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_i (hα t ht)).trans_eq (by ring)
  have hsum_t : ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ‖d t i‖ ≤
      ((N : ℝ) * G_f) * (∑ t ∈ Finset.range T, α t) +
        (G_g * γ) * ∑ t ∈ Finset.range T, α t *
          ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 := by
    refine (Finset.sum_le_sum hstep).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hCnet_nn : 0 ≤ C_net :=
    div_nonneg (Real.sqrt_nonneg N) (sub_pos.mpr hW.spectral_gap_lt_one).le
  calc ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖
      ≤ Real.sqrt N * Optimization.consensusDispersion x₀ / (1 - σ) +
          C_net * ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ‖d t i‖ := hcons
    _ ≤ Real.sqrt N * Optimization.consensusDispersion x₀ / (1 - σ) +
          C_net * (((N : ℝ) * G_f) * (∑ t ∈ Finset.range T, α t) +
            (G_g * γ) * ∑ t ∈ Finset.range T, α t *
              ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_t hCnet_nn)
    _ = Real.sqrt N * Optimization.consensusDispersion x₀ / (1 - σ) +
          ((N : ℝ) * C_net * G_f) * (∑ t ∈ Finset.range T, α t) +
          (C_net * (G_g * γ)) *
            ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 := by
        ring

/-- End-to-end conventional local decision-sharing consensus coupling bound along
`conventionalDecisionSeq` initialized at `Optimization.consensusReplicate x_init`: under
`IsNetworkConsensusMatrix G W σ`, closed convex `X` containing `x_init`, nonnegative penalty `γ`
and step sizes `α t`, and uniform gradient/Jacobian bounds `G_f, G_g` on `X`, cumulative primal
disagreement is bounded in terms of `∑ t, α t` and step-weighted local constraint violations with
leading constant `(N : ℝ) * (Real.sqrt N / (1 - σ)) * G_f`. -/
theorem conventional_consensus_coupling_bound {N m T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    {X : Set E} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {x_init : E} (hx_init : x_init ∈ X)
    (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    {G_f G_g γ : ℝ} (hGg : 0 ≤ G_g) (hγ : 0 ≤ γ)
    (α : ℕ → ℝ) (hα : ∀ t < T, 0 ≤ α t)
    (hf : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X, ‖gradient (f t i) z‖ ≤ G_f)
    (hg : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X,
      ∑ k : Fin m, ‖gradient (fun w ↦ g t i w k) z‖ ^ 2 ≤ G_g ^ 2) :
    let x := conventionalDecisionSeq X f g γ W α (Optimization.consensusReplicate x_init)
    let C_net := Real.sqrt N / (1 - σ)
    ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      ((N : ℝ) * C_net * G_f) * (∑ t ∈ Finset.range T, α t) +
        (C_net * (G_g * γ)) *
          ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 := by
  have h := conventional_consensus_coupling_bound_general hW ⟨x_init, hx_init⟩ hX_cl hX_conv
    (x₀ := Optimization.consensusReplicate x_init) (fun _ ↦ hx_init) f g hGg hγ α hα hf hg
  simpa [Optimization.consensusDispersion_consensusReplicate] using h

/-- Single-agent specialization (`N = 1`) of `conventional_consensus_coupling_bound`, where
`(N : ℝ) * C_net * G_f` simplifies to `C_net * G_f`. -/
theorem conventional_consensus_coupling_bound_single_agent {N m T : ℕ} (hN : N = 1) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    {X : Set E} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {x_init : E} (hx_init : x_init ∈ X)
    (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    {G_f G_g γ : ℝ} (hGg : 0 ≤ G_g) (hγ : 0 ≤ γ)
    (α : ℕ → ℝ) (hα : ∀ t < T, 0 ≤ α t)
    (hf : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X, ‖gradient (f t i) z‖ ≤ G_f)
    (hg : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X,
      ∑ k : Fin m, ‖gradient (fun w ↦ g t i w k) z‖ ^ 2 ≤ G_g ^ 2) :
    let x := conventionalDecisionSeq X f g γ W α (Optimization.consensusReplicate x_init)
    let C_net := Real.sqrt N / (1 - σ)
    ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      (C_net * G_f) * (∑ t ∈ Finset.range T, α t) +
        (C_net * (G_g * γ)) *
          ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 := by
  have h := conventional_consensus_coupling_bound hW hX_cl hX_conv hx_init f g hGg hγ α hα hf hg
  simpa [hN] using h

/-- Scalar local constraint specialization (`m = 1`, `g_local : ℕ → Fin N → E → ℝ`) of
`conventional_consensus_coupling_bound`, matching Eq.. -/
theorem conventional_consensus_coupling_bound_scalar {N T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    {X : Set E} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {x_init : E} (hx_init : x_init ∈ X)
    (f : ℕ → Fin N → E → ℝ) (g_local : ℕ → Fin N → E → ℝ)
    {G_f G_g γ : ℝ} (hGg : 0 ≤ G_g) (hγ : 0 ≤ γ)
    (α : ℕ → ℝ) (hα : ∀ t < T, 0 ≤ α t)
    (hf : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X, ‖gradient (f t i) z‖ ≤ G_f)
    (hg : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X, ‖gradient (g_local t i) z‖ ≤ G_g) :
    let g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin 1) :=
      fun t i z ↦ WithLp.toLp 2 ![g_local t i z]
    let x := conventionalDecisionSeq X f g γ W α (Optimization.consensusReplicate x_init)
    let C_net := Real.sqrt N / (1 - σ)
    ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      ((N : ℝ) * C_net * G_f) * (∑ t ∈ Finset.range T, α t) +
        (C_net * (G_g * γ)) *
          ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, max (g_local t i (x t i)) 0 := by
  intro g x C_net
  have hg_vec : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X,
      ∑ k : Fin 1, ‖gradient (fun w ↦ g t i w k) z‖ ^ 2 ≤ G_g ^ 2 := fun t ht i z hz ↦ by
    rw [Fin.sum_univ_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg t ht i z hz) 2
  have h := conventional_consensus_coupling_bound hW hX_cl hX_conv hx_init f g hGg hγ α hα hf hg_vec
  simpa [g, Fin.sum_univ_one] using h

/-- Power-schedule consensus coupling bound for `conventionalDecisionSeq` under step size
`α t = (T : ℝ) ^ (-(1 / 2 : ℝ))` (`1 ≤ T`) and cumulative local constraint violation at most
`M_v * (T : ℝ) ^ (3 / 4 : ℝ)`. -/
theorem conventional_coupling_three_quarters_rate {N m T : ℕ} (hT : 1 ≤ T) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    {X : Set E} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {x_init : E} (hx_init : x_init ∈ X)
    (f : ℕ → Fin N → E → ℝ) (g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin m))
    {G_f G_g γ M_v : ℝ} (hGg : 0 ≤ G_g) (hγ : 0 ≤ γ)
    (α : ℕ → ℝ) (hα : ∀ t < T, α t = (T : ℝ) ^ (-(1 / 2 : ℝ)))
    (hf : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X, ‖gradient (f t i) z‖ ≤ G_f)
    (hg : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X,
      ∑ k : Fin m, ‖gradient (fun w ↦ g t i w k) z‖ ^ 2 ≤ G_g ^ 2)
    (hV : ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ k : Fin m,
        max (g t i (conventionalDecisionSeq X f g γ W α
          (Optimization.consensusReplicate x_init) t i) k) 0 ≤
      M_v * (T : ℝ) ^ (3 / 4 : ℝ)) :
    let x := conventionalDecisionSeq X f g γ W α (Optimization.consensusReplicate x_init)
    let C_net := Real.sqrt N / (1 - σ)
    ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      ((N : ℝ) * C_net * G_f) * (T : ℝ) ^ (1 / 2 : ℝ) +
        (C_net * (G_g * γ) * M_v) * (T : ℝ) ^ (1 / 4 : ℝ) := by
  intro x C_net
  have hα_nn : ∀ t < T, 0 ≤ α t := fun t ht ↦ by
    rw [hα t ht]; exact Real.rpow_nonneg (Nat.cast_nonneg T) _
  have hbase := conventional_consensus_coupling_bound hW hX_cl hX_conv hx_init f g hGg hγ α
    hα_nn hf hg
  have hsum_α : ∑ t ∈ Finset.range T, α t = (T : ℝ) ^ (1 / 2 : ℝ) := by
    calc ∑ t ∈ Finset.range T, α t
        = ∑ _ ∈ Finset.range T, (T : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Finset.sum_congr rfl fun t ht ↦ hα t (Finset.mem_range.mp ht)
      _ = (T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ = (T : ℝ) ^ (1 - (1 / 2 : ℝ)) := Optimization.tpow_neg_mul_nat_eq hT (1 / 2)
      _ = (T : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hviol_sum :
      ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 ≤
        M_v * (T : ℝ) ^ (1 / 4 : ℝ) := by
    calc ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0
        = ∑ t ∈ Finset.range T, (T : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 :=
          Finset.sum_congr rfl fun t ht ↦ by rw [hα t (Finset.mem_range.mp ht)]
      _ = (T : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (T : ℝ) ^ (-(1 / 2 : ℝ)) * (M_v * (T : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg (Nat.cast_nonneg T) _)
      _ = M_v * ((T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = M_v * (T : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hTpos]; norm_num
  have hCnet_nn : 0 ≤ C_net :=
    div_nonneg (Real.sqrt_nonneg N) (sub_pos.mpr hW.spectral_gap_lt_one).le
  have hcoef_nn : 0 ≤ C_net * (G_g * γ) := mul_nonneg hCnet_nn (mul_nonneg hGg hγ)
  calc ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖
      ≤ ((N : ℝ) * C_net * G_f) * (∑ t ∈ Finset.range T, α t) +
          (C_net * (G_g * γ)) *
            ∑ t ∈ Finset.range T, α t * ∑ i : Fin N, ∑ k : Fin m, max (g t i (x t i) k) 0 := hbase
    _ ≤ ((N : ℝ) * C_net * G_f) * (T : ℝ) ^ (1 / 2 : ℝ) +
          (C_net * (G_g * γ)) * (M_v * (T : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [hsum_α]; gcongr
    _ = ((N : ℝ) * C_net * G_f) * (T : ℝ) ^ (1 / 2 : ℝ) +
          (C_net * (G_g * γ) * M_v) * (T : ℝ) ^ (1 / 4 : ℝ) := by ring

/-- Scalar local constraint specialization (`m = 1`, `g_local : ℕ → Fin N → E → ℝ`) of
`conventional_coupling_three_quarters_rate`. -/
theorem conventional_coupling_three_quarters_rate_scalar {N T : ℕ} (hT : 1 ≤ T) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    {X : Set E} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {x_init : E} (hx_init : x_init ∈ X)
    (f : ℕ → Fin N → E → ℝ) (g_local : ℕ → Fin N → E → ℝ)
    {G_f G_g γ M_v : ℝ} (hGg : 0 ≤ G_g) (hγ : 0 ≤ γ)
    (α : ℕ → ℝ) (hα : ∀ t < T, α t = (T : ℝ) ^ (-(1 / 2 : ℝ)))
    (hf : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X, ‖gradient (f t i) z‖ ≤ G_f)
    (hg : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X, ‖gradient (g_local t i) z‖ ≤ G_g)
    (hV : ∑ t ∈ Finset.range T, ∑ i : Fin N,
        max (g_local t i (conventionalDecisionSeq X f
          (fun s j z ↦ WithLp.toLp 2 ![g_local s j z]) γ W α
          (Optimization.consensusReplicate x_init) t i)) 0 ≤
      M_v * (T : ℝ) ^ (3 / 4 : ℝ)) :
    let g : ℕ → Fin N → E → EuclideanSpace ℝ (Fin 1) :=
      fun t i z ↦ WithLp.toLp 2 ![g_local t i z]
    let x := conventionalDecisionSeq X f g γ W α (Optimization.consensusReplicate x_init)
    let C_net := Real.sqrt N / (1 - σ)
    ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      ((N : ℝ) * C_net * G_f) * (T : ℝ) ^ (1 / 2 : ℝ) +
        (C_net * (G_g * γ) * M_v) * (T : ℝ) ^ (1 / 4 : ℝ) := by
  intro g x C_net
  have hg_vec : ∀ t < T, ∀ i : Fin N, ∀ z ∈ X,
      ∑ k : Fin 1, ‖gradient (fun w ↦ g t i w k) z‖ ^ 2 ≤ G_g ^ 2 := fun t ht i z hz ↦ by
    rw [Fin.sum_univ_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg t ht i z hz) 2
  have hV_vec : ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ k : Fin 1,
      max (g t i (x t i) k) 0 ≤ M_v * (T : ℝ) ^ (3 / 4 : ℝ) := by
    simpa [g, x, Fin.sum_univ_one] using hV
  exact conventional_coupling_three_quarters_rate hT hW hX_cl hX_conv hx_init f g hGg hγ α hα hf
    hg_vec hV_vec

end CouplingBounds

/-! ### 3. Genuine Trajectory Witnesses and Counterexample on Fin 4 -/

section TrajectoryWitnesses

private noncomputable def lazyCompleteMatrixFour : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • ((1 / (4 : ℝ)) • Matrix.of fun _ _ ↦ 1)

private lemma lazyCompleteMatrixFour_mem_doublyStochastic :
    lazyCompleteMatrixFour ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [lazyCompleteMatrixFour] <;> norm_num
  · fin_cases i <;> simp [lazyCompleteMatrixFour, Fin.sum_univ_four] <;> norm_num
  · fin_cases j <;> simp [lazyCompleteMatrixFour, Fin.sum_univ_four] <;> norm_num

private lemma posSemidef_lazyCompleteMatrixFour : lazyCompleteMatrixFour.PosSemidef := by
  have hHerm : lazyCompleteMatrixFour.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lazyCompleteMatrixFour]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hquad : v ⬝ᵥ (lazyCompleteMatrixFour *ᵥ v) =
      (1 / 2 : ℝ) * (∑ i : Fin 4, v i ^ 2) + (1 / 8 : ℝ) * (∑ i : Fin 4, v i) ^ 2 := by
    simp [lazyCompleteMatrixFour, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
  rw [star_trivial, hquad]; positivity

private lemma secondLargestEigenvalueMax_lazyCompleteMatrixFour :
    Optimization.secondLargestEigenvalueMax lazyCompleteMatrixFour
      posSemidef_lazyCompleteMatrixFour.isHermitian = 1 / 2 := by
  let hPSD := posSemidef_lazyCompleteMatrixFour
  rw [Optimization.secondLargestEigenvalueMax_def, dite_eq_left (by decide)]
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
  let d : Fin 4 → ℝ := ![1, 1 / 2, 1 / 2, 1 / 2]
  let Q : Matrix (Fin 4) (Fin 4) ℝ := (1 / 4 : ℝ) • P
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, P, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hW_eq : lazyCompleteMatrixFour = P * Matrix.diagonal d * Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lazyCompleteMatrixFour, P, d, Q, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_four] <;> norm_num
  have hroots : lazyCompleteMatrixFour.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hW_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      Matrix.charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hlist : List.ofFn hPSD.isHermitian.eigenvalues₀ = [1, 1 / 2, 1 / 2, 1 / 2] := by
    rw [← hPSD.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, hroots,
      show (Finset.univ : Finset (Fin 4)).val = ↑[(0 : Fin 4), 1, 2, 3] from rfl]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, RCLike.re_to_real,
      Multiset.coe_sort, d]
    apply List.mergeSort_of_pairwise; simp; norm_num
  rw [List.ofFn_congr (Fintype.card_fin 4) hPSD.isHermitian.eigenvalues₀,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hlist
  simp only [List.cons.injEq] at hlist; exact hlist.2.1

private lemma lazyCompleteMatrixFour_isNetworkConsensusMatrix :
    IsNetworkConsensusMatrix (⊤ : SimpleGraph (Fin 4)) lazyCompleteMatrixFour (1 / 2) :=
  ⟨SimpleGraph.connected_top, fun _ _ hij hadj ↦ (hadj hij).elim,
    lazyCompleteMatrixFour_mem_doublyStochastic, posSemidef_lazyCompleteMatrixFour,
    secondLargestEigenvalueMax_lazyCompleteMatrixFour.le, by norm_num⟩

private def affine1D (c b : ℝ) (z : EuclideanSpace ℝ (Fin 1)) : ℝ := c * z 0 + b

private lemma hasGradientAt_affine1D (c b : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (affine1D c b) (WithLp.toLp 2 ![c]) z := by
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c]
  rw [hasGradientAt_iff_hasFDerivAt, show affine1D c b =
    fun w : EuclideanSpace ℝ (Fin 1) ↦ (innerSL ℝ v) w + b from
      funext fun w ↦ by simp [affine1D, v, PiLp.inner_apply, mul_comm]]
  exact ((innerSL ℝ v).hasFDerivAt.add_const b).congr_fderiv (by
    ext w; simp [v, InnerProductSpace.toDual_apply_apply])

private lemma gradient_affine1D (c b : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    gradient (affine1D c b) z = WithLp.toLp 2 ![c] :=
  (hasGradientAt_affine1D c b z).gradient

private lemma convexOn_affine1D {S : Set (EuclideanSpace ℝ (Fin 1))} (hS : Convex ℝ S)
    (c b : ℝ) : ConvexOn ℝ S (affine1D c b) := by
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c]
  rw [show affine1D c b = fun w : EuclideanSpace ℝ (Fin 1) ↦
      (innerₗ (EuclideanSpace ℝ (Fin 1)) v) w + b from
    funext fun w ↦ by simp [affine1D, v, PiLp.inner_apply, mul_comm]]
  exact ((innerₗ (EuclideanSpace ℝ (Fin 1)) v).convexOn hS).add (convexOn_const b hS)

private lemma norm_toLp_fin1 (r : ℝ) :
    ‖(WithLp.toLp 2 ![r] : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private def sgnFour (i : Fin 4) : ℝ := if i.val < 2 then 1 else -1

private lemma abs_sgnFour (i : Fin 4) : |sgnFour i| = 1 := by fin_cases i <;> simp [sgnFour]

private abbrev sgnFourVec (u : ℝ) : PiLp 2 fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun j ↦ WithLp.toLp 2 ![u * sgnFour j]

private lemma kronIdMap_lazyComplete_sgnFour (u : ℝ) (i : Fin 4) :
    Matrix.kronIdMap lazyCompleteMatrixFour (sgnFourVec u) i =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * u * sgnFour i] := by
  ext r; fin_cases r; rw [Matrix.kronIdMap_apply]
  change (∑ j : Fin 4, lazyCompleteMatrixFour i j •
    (WithLp.toLp 2 ![u * sgnFour j] : EuclideanSpace ℝ (Fin 1))) 0 =
    (1 / 2 : ℝ) * u * sgnFour i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Matrix.cons_val_fin_one]
  fin_cases i <;> simp [lazyCompleteMatrixFour, sgnFour] <;> ring

private lemma sum_disagreement_sgnFour (u : ℝ) (hu : 0 ≤ u) :
    ∑ i : Fin 4, ‖sgnFourVec u i - Optimization.agentAvg (sgnFourVec u)‖ = 4 * u := by
  have havg : Optimization.agentAvg (sgnFourVec u) = 0 := by
    ext r; fin_cases r; rw [Optimization.agentAvg_def]; simp [sgnFour, Fin.sum_univ_four]
  rw [havg]; simp_rw [sub_zero, norm_toLp_fin1, abs_mul, abs_of_nonneg hu, abs_sgnFour, mul_one]
  simp

private lemma sgnFour_step {f_t : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {g_t : Fin 4 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {c_g : Fin 4 → ℝ} {b_g γ α_t u m_val u' : ℝ}
    (hf : ∀ i, f_t i = affine1D (-sgnFour i) 0)
    (hg : ∀ i, (fun z ↦ g_t i z 0) = affine1D (c_g i) b_g)
    (hm : ∀ i, max (g_t i (sgnFourVec u i) 0) 0 * c_g i = m_val * sgnFour i)
    (hu' : (1 / 2 : ℝ) * u + α_t * (1 - γ * m_val) = u')
    (hu'_nn : 0 ≤ u') (hu'_le : u' ≤ 10) :
    (WithLp.toLp 2 fun i ↦ Optimization.metricProj (Metric.closedBall 0 10)
      (Matrix.kronIdMap lazyCompleteMatrixFour (sgnFourVec u) i -
        α_t • conventionalUpdateDir f_t g_t
          (fun j ↦ violationDual γ g_t j (sgnFourVec u j)) i (sgnFourVec u i))) =
      sgnFourVec u' := by
  refine PiLp.ext fun i ↦ ?_
  change Optimization.metricProj (Metric.closedBall 0 10) _ = WithLp.toLp 2 ![u' * sgnFour i]
  have hmi : max (g_t i (WithLp.toLp 2 ![u * sgnFour i]) 0) 0 * c_g i = m_val * sgnFour i := hm i
  have harg : Matrix.kronIdMap lazyCompleteMatrixFour (sgnFourVec u) i -
      α_t • conventionalUpdateDir f_t g_t
        (fun j ↦ violationDual γ g_t j (sgnFourVec u j)) i (sgnFourVec u i) =
          WithLp.toLp 2 ![u' * sgnFour i] := by
    rw [kronIdMap_lazyComplete_sgnFour u i, conventionalUpdateDir_def, Fin.sum_univ_one,
      violationDual_apply, hf i, hg i, gradient_affine1D, gradient_affine1D]
    ext r; rw [Subsingleton.elim r 0]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one]
    linear_combination -α_t * γ * hmi + sgnFour i * hu'
  rw [harg]; refine Optimization.metricProj_eq_self ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_toLp_fin1, abs_mul, abs_of_nonneg hu'_nn,
    abs_sgnFour, mul_one]; exact hu'_le

/-- Genuine `4`-agent trajectory on `conventionalDecisionSeq` over horizon `T = 16` (`α = 1 / 4`)
showing that with lazy complete-graph consensus (`σ = 1 / 2`, exact spectral constant
`C_net = √4 / (1 - 1 / 2) = 4`), opposing unit-gradient linear costs, and strictly Slater-feasible
unit-gradient affine constraints on `Metric.closedBall 0 10`, all iterates remain strictly inside
the ball (`‖x t i‖ < 1 / 2`) without projection clipping, cumulative consensus disagreement equals
`28 + 1 / 16384`, the unscaled constant `(C_net * G_f) * ∑_t α_t = 16` strictly fails, and the
`4 * C_net * G_f` bound holds. -/
theorem errata_eq18_missing_agent_factor_trajectory :
    let E := EuclideanSpace ℝ (Fin 1)
    let X : Set E := Metric.closedBall 0 10
    let G : SimpleGraph (Fin 4) := ⊤
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • ((1 / (4 : ℝ)) • Matrix.of fun _ _ ↦ 1)
    let σ : ℝ := 1 / 2
    let C_net : ℝ := Real.sqrt 4 / (1 - σ)
    let G_f : ℝ := 1
    let G_g : ℝ := 1
    let γ : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ (16 : ℝ) ^ (-(1 / 2 : ℝ))
    let f : ℕ → Fin 4 → E → ℝ := fun _ i z ↦ (if i.val < 2 then (-1 : ℝ) else 1) * z 0
    let g : ℕ → Fin 4 → E → EuclideanSpace ℝ (Fin 1) := fun _ _ z ↦ WithLp.toLp 2 ![z 0 - 20]
    let x := conventionalDecisionSeq X f g γ W α (Optimization.consensusReplicate 0)
    IsCompact X ∧ IsClosed X ∧ Convex ℝ X ∧ (0 : E) ∈ X ∧
      IsNetworkConsensusMatrix G W σ ∧
      (∃ hPSD : W.PosSemidef,
        Optimization.secondLargestEigenvalueMax W hPSD.isHermitian = σ) ∧
      (∀ t i, ConvexOn ℝ X (f t i) ∧ Differentiable ℝ (f t i) ∧
        ∀ z ∈ X, ‖gradient (f t i) z‖ = G_f) ∧
      (∀ t i k, ConvexOn ℝ X (fun z ↦ g t i z k) ∧ Differentiable ℝ (fun z ↦ g t i z k)) ∧
      (∀ t i, g t i 0 0 < 0) ∧
      (∀ t i, ∀ z ∈ X, ∑ k : Fin 1, ‖gradient (fun w ↦ g t i w k) z‖ ^ 2 = G_g ^ 2) ∧
      (∀ t i, ‖x t i‖ < 1 / 2) ∧
      (∑ t ∈ Finset.range 16, ∑ i : Fin 4, ‖x t i - Optimization.agentAvg (x t)‖ =
        28 + 1 / 16384) ∧
      ((C_net * G_f) * (∑ t ∈ Finset.range 16, α t) +
          (C_net * (G_g * γ)) *
            ∑ t ∈ Finset.range 16, α t * ∑ i : Fin 4, ∑ k : Fin 1, max (g t i (x t i) k) 0 <
        ∑ t ∈ Finset.range 16, ∑ i : Fin 4, ‖x t i - Optimization.agentAvg (x t)‖) ∧
      (∑ t ∈ Finset.range 16, ∑ i : Fin 4, ‖x t i - Optimization.agentAvg (x t)‖ ≤
        ((4 : ℝ) * C_net * G_f) * (∑ t ∈ Finset.range 16, α t) +
          (C_net * (G_g * γ)) *
            ∑ t ∈ Finset.range 16, α t * ∑ i : Fin 4, ∑ k : Fin 1, max (g t i (x t i) k) 0) := by
  intro E X G W σ C_net G_f G_g γ α f g x
  have hX_cp : IsCompact X := isCompact_closedBall 0 10
  have hX_cl : IsClosed X := hX_cp.isClosed
  have hX_cv : Convex ℝ X := convex_closedBall 0 10
  have h0_mem : (0 : E) ∈ X := Metric.mem_closedBall_self (by norm_num)
  have hα_val : ∀ t, α t = 1 / 4 := fun _ ↦ by
    change (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4
    rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hf_eq : ∀ t i, f t i = affine1D (-sgnFour i) 0 := fun _ i ↦ by
    ext z; fin_cases i <;> simp [f, affine1D, sgnFour]
  have hg_eq : ∀ t i (k : Fin 1), (fun z : E ↦ g t i z k) = affine1D 1 (-20) := fun _ _ k ↦ by
    fin_cases k; ext z; simp [g, affine1D, sub_eq_add_neg]
  let u : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ t)
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦ by
    dsimp [u]; linarith [pow_le_one₀ (n := t) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  have hu_lt : ∀ t, u t < 1 / 2 := fun t ↦ by
    dsimp [u]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t]
  have hviol_vec : ∀ t (v : ℝ), 0 ≤ v → v ≤ 1 / 2 → ∀ i, max (g t i (sgnFourVec v i) 0) 0 = 0 :=
    fun _ v hv0 hv1 i ↦ by
      have habs : |v * sgnFour i| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hv0, abs_sgnFour, mul_one]; exact hv1
      simp only [g, Matrix.cons_val_fin_one]; exact max_eq_right (by linarith [(abs_le.mp habs).2])
  have htraj : ∀ t : ℕ, x t = sgnFourVec (u t) := fun t ↦ by
    induction t with
    | zero => ext i r; fin_cases r; simp [x, u]
    | succ t ih =>
      change (WithLp.toLp 2 fun i ↦ Optimization.metricProj X
        (Matrix.kronIdMap lazyCompleteMatrixFour (x t) i -
          α t • conventionalUpdateDir (f t) (g t)
            (fun j ↦ violationDual γ (g t) j (x t j)) i (x t i))) = sgnFourVec (u (t + 1))
      rw [ih, hα_val t]
      exact sgnFour_step (m_val := 0) (hf_eq t) (fun i ↦ hg_eq t i 0)
        (fun i ↦ by rw [hviol_vec t (u t) (hu_nn t) (hu_lt t).le i]; ring)
        (by dsimp [u, γ]; ring) (hu_nn (t + 1)) (by linarith [hu_lt (t + 1)])
  have hdis_sum : ∑ t ∈ Finset.range 16, ∑ i : Fin 4, ‖x t i - Optimization.agentAvg (x t)‖ =
      28 + 1 / 16384 := by
    simp_rw [htraj, fun t ↦ sum_disagreement_sgnFour (u t) (hu_nn t), u]
    norm_num [Finset.sum_range_succ]
  have hCnet_val : C_net = 4 := by
    dsimp [C_net, σ]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hf_props : ∀ t i, ConvexOn ℝ X (f t i) ∧ Differentiable ℝ (f t i) ∧
      ∀ z ∈ X, ‖gradient (f t i) z‖ = G_f := fun t i ↦
    ⟨(hf_eq t i) ▸ convexOn_affine1D hX_cv (-sgnFour i) 0,
      (hf_eq t i) ▸ fun z ↦ (hasGradientAt_affine1D (-sgnFour i) 0 z).differentiableAt,
      fun z _ ↦ by rw [hf_eq t i, gradient_affine1D, norm_toLp_fin1, abs_neg, abs_sgnFour]⟩
  have hg_jac : ∀ t i, ∀ z ∈ X,
      ∑ k : Fin 1, ‖gradient (fun w ↦ g t i w k) z‖ ^ 2 = G_g ^ 2 := fun t i z _ ↦ by
    rw [Fin.sum_univ_one, hg_eq t i 0, gradient_affine1D, norm_toLp_fin1]; norm_num [G_g]
  refine ⟨hX_cp, hX_cl, hX_cv, h0_mem, lazyCompleteMatrixFour_isNetworkConsensusMatrix,
    ⟨posSemidef_lazyCompleteMatrixFour, secondLargestEigenvalueMax_lazyCompleteMatrixFour⟩,
    hf_props,
    fun t i k ↦ ⟨(hg_eq t i k) ▸ convexOn_affine1D hX_cv 1 (-20),
      (hg_eq t i k) ▸ fun z ↦ (hasGradientAt_affine1D 1 (-20) z).differentiableAt⟩,
    fun _ _ ↦ by simp [g], hg_jac,
    fun t i ↦ by
      rw [htraj t, norm_toLp_fin1, abs_mul, abs_of_nonneg (hu_nn t), abs_sgnFour, mul_one]
      exact hu_lt t,
    hdis_sum, ?_, ?_⟩
  · rw [hdis_sum, hCnet_val]
    simp_rw [Fin.sum_univ_one, htraj,
      fun t i ↦ hviol_vec t (u t) (hu_nn t) (hu_lt t).le i, hα_val]
    norm_num [G_f, G_g, γ]
  · exact conventional_consensus_coupling_bound lazyCompleteMatrixFour_isNetworkConsensusMatrix
      hX_cl hX_cv h0_mem f g (by norm_num) (by norm_num) α
      (fun t _ ↦ by rw [hα_val t]; norm_num)
      (fun t _ i z hz ↦ ((hf_props t i).2.2 z hz).le)
      (fun t _ i z hz ↦ (hg_jac t i z hz).le)

/-- Genuine `4`-agent trajectory witness on `conventionalDecisionSeq` over horizon `T = 4`
(`α = 1 / 2`) with Slater-feasible local constraints (`g t i 0 0 = -1 / 4 < 0`) that incur strictly
positive instantaneous violations (`∑_{t < 4} ∑_i ∑_k max (g t i (x t i) k) 0 = 4 > 0`),
exercising `conventional_coupling_three_quarters_rate` with `M_v = 2 > 0`. -/
theorem conventional_coupling_positive_violation_trajectory_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let X : Set E := Metric.closedBall 0 10
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • ((1 / (4 : ℝ)) • Matrix.of fun _ _ ↦ 1)
    let C_net : ℝ := Real.sqrt 4 / (1 - (1 / 2 : ℝ))
    let α : ℕ → ℝ := fun _ ↦ (4 : ℝ) ^ (-(1 / 2 : ℝ))
    let f : ℕ → Fin 4 → E → ℝ := fun _ i z ↦ (if i.val < 2 then (-1 : ℝ) else 1) * z 0
    let g : ℕ → Fin 4 → E → EuclideanSpace ℝ (Fin 1) :=
      fun _ i z ↦ WithLp.toLp 2 ![(if i.val < 2 then (1 : ℝ) else -1) * z 0 - 1 / 4]
    let x := conventionalDecisionSeq X f g 1 W α (Optimization.consensusReplicate 0)
    IsNetworkConsensusMatrix (⊤ : SimpleGraph (Fin 4)) W (1 / 2) ∧
      (∀ t i, g t i 0 0 < 0) ∧
      (∑ t ∈ Finset.range 4, ∑ i : Fin 4, ∑ k : Fin 1, max (g t i (x t i) k) 0 = 4) ∧
      (∑ t ∈ Finset.range 4, ∑ i : Fin 4, ‖x t i - Optimization.agentAvg (x t)‖ = 7) ∧
      (∑ t ∈ Finset.range 4, ∑ i : Fin 4, ‖x t i - Optimization.agentAvg (x t)‖ ≤
        ((4 : ℝ) * C_net * 1) * (4 : ℝ) ^ (1 / 2 : ℝ) +
          (C_net * (1 * 1) * 2) * (4 : ℝ) ^ (1 / 4 : ℝ)) := by
  intro E X W C_net α f g x
  have hX_cl : IsClosed X := (isCompact_closedBall (0 : E) 10).isClosed
  have hX_cv : Convex ℝ X := convex_closedBall 0 10
  have h0_mem : (0 : E) ∈ X := Metric.mem_closedBall_self (by norm_num)
  have hα_val : ∀ t, α t = 1 / 2 := fun _ ↦ by
    change (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hf_eq : ∀ t i, f t i = affine1D (-sgnFour i) 0 := fun _ i ↦ by
    ext z; fin_cases i <;> simp [f, affine1D, sgnFour]
  have hg_eq : ∀ t i (k : Fin 1), (fun z : E ↦ g t i z k) = affine1D (sgnFour i) (-1 / 4) :=
    fun _ i k ↦ by fin_cases k; ext z; fin_cases i <;> simp [g, affine1D, sgnFour] <;> ring
  have hg_vec : ∀ t (v : ℝ) i, g t i (sgnFourVec v i) 0 = v - 1 / 4 := fun t v i ↦ by
    have h := congrFun (hg_eq t i 0) (sgnFourVec v i)
    have hsgn_sq : sgnFour i * (v * sgnFour i) = v := by fin_cases i <;> simp [sgnFour]
    rw [h]; simp [affine1D, hsgn_sq]; ring
  have hstep_from : ∀ (t : ℕ) (v v' : ℝ),
      (1 / 2 : ℝ) * v + (1 / 2 : ℝ) * (1 - max (v - 1 / 4) 0) = v' → 0 ≤ v' → v' ≤ 10 →
      x t = sgnFourVec v → x (t + 1) = sgnFourVec v' := by
    intro t v v' hv' hv'0 hv'10 hxt
    change (WithLp.toLp 2 fun i ↦ Optimization.metricProj X
      (Matrix.kronIdMap lazyCompleteMatrixFour (x t) i -
        α t • conventionalUpdateDir (f t) (g t)
          (fun j ↦ violationDual 1 (g t) j (x t j)) i (x t i))) = sgnFourVec v'
    rw [hxt, hα_val t]
    exact sgnFour_step (m_val := max (v - 1 / 4) 0) (hf_eq t) (fun i ↦ hg_eq t i 0)
      (fun i ↦ by rw [hg_vec t v i]) (by linarith [hv']) hv'0 hv'10
  have hx0 : x 0 = sgnFourVec 0 := by ext i r; fin_cases r; simp [x]
  have hx1 : x 1 = sgnFourVec (1 / 2) :=
    hstep_from 0 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) hx0
  have hx2 : x 2 = sgnFourVec (5 / 8) :=
    hstep_from 1 (1 / 2) (5 / 8) (by norm_num) (by norm_num) (by norm_num) hx1
  have hx3 : x 3 = sgnFourVec (5 / 8) :=
    hstep_from 2 (5 / 8) (5 / 8) (by norm_num) (by norm_num) (by norm_num) hx2
  have hg_at : ∀ (t : ℕ) (v : ℝ), x t = sgnFourVec v →
      ∑ i : Fin 4, ∑ k : Fin 1, max (g t i (x t i) k) 0 = 4 * max (v - 1 / 4) 0 := by
    intro t v hxt; simp_rw [Fin.sum_univ_one, hxt, hg_vec t v]; simp
  have hviol_eq : ∑ t ∈ Finset.range 4, ∑ i : Fin 4, ∑ k : Fin 1, max (g t i (x t i) k) 0 = 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hg_at 0 0 hx0, hg_at 1 (1 / 2) hx1, hg_at 2 (5 / 8) hx2, hg_at 3 (5 / 8) hx3]; norm_num
  have hdis_at : ∀ (t : ℕ) (v : ℝ), 0 ≤ v → x t = sgnFourVec v →
      ∑ i : Fin 4, ‖x t i - Optimization.agentAvg (x t)‖ = 4 * v := fun _ v hv hxt ↦
    hxt ▸ sum_disagreement_sgnFour v hv
  have hdis_eq : ∑ t ∈ Finset.range 4, ∑ i : Fin 4, ‖x t i - Optimization.agentAvg (x t)‖ = 7 := by
    simp [Finset.sum_range_succ, hdis_at 0 0 le_rfl hx0, hdis_at 1 (1 / 2) (by norm_num) hx1,
      hdis_at 2 (5 / 8) (by norm_num) hx2, hdis_at 3 (5 / 8) (by norm_num) hx3]; norm_num
  have hV : ∑ t ∈ Finset.range 4, ∑ i : Fin 4, ∑ k : Fin 1, max (g t i (x t i) k) 0 ≤
      2 * (4 : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith [hviol_eq, h1 ▸ Real.rpow_le_rpow_of_exponent_le (x := 4) (y := 1 / 2) (z := 3 / 4)
      (by norm_num) (by norm_num)]
  refine ⟨lazyCompleteMatrixFour_isNetworkConsensusMatrix,
    fun _ i ↦ by fin_cases i <;> simp [g], hviol_eq, hdis_eq,
    conventional_coupling_three_quarters_rate (by decide)
      lazyCompleteMatrixFour_isNetworkConsensusMatrix hX_cl hX_cv h0_mem f g (by norm_num)
      (by norm_num) α (fun _ _ ↦ rfl)
      (fun t _ i z _ ↦ by rw [hf_eq t i, gradient_affine1D, norm_toLp_fin1, abs_neg, abs_sgnFour])
      (fun t _ i z _ ↦ by
        rw [Fin.sum_univ_one, hg_eq t i 0, gradient_affine1D, norm_toLp_fin1, abs_sgnFour]) hV⟩

end TrajectoryWitnesses

end Papers.arxiv_2602_10452
