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

public import Papers.arxiv_2602_10452.ConsensusRecursion

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Step Primal-Dual Lyapunov Drift Analysis

Formalization in Lean with standard axioms of the one-step primal-dual Lyapunov drift analysis
(Lemma 2) for the Distributed Online Primal-Dual with Belief Consensus (DOPBC) algorithm from
Zhaoye Pan, Haozhe Lei, Fan Zuo, Zilin Bian, and Tao Li, *Distributed Online Convex Optimization
with Nonseparable Costs and Constraints* (`arXiv:2602.10452v2`):

1. **Network-wide primal and dual Lyapunov potentials**: `primalLyapunov` and `dualLyapunov`,
   together with one-step descent/ascent inequalities `primal_lyapunov_one_step_le` and
   `dual_lyapunov_one_step_le` (stated directly via `constraintNormBound` without gradient
   smoothness hypotheses).
2. **Instantaneous saddle-point Lagrangian drift bounds**: `lemma_drift_agentAvg` (at the network
   primal average), `lemma_drift_action` (at the executed joint action `dopbcActionSeq`), and
   their feasible-comparator specializations `lemma_drift_agentAvg_feasible` and
   `lemma_drift_action_feasible`, stated under `IsRegularOnlineInstance`, explicit domain-local
   gradient Lipschitz smoothness hypotheses on `jointActionSet X`, and `constraintNormBound`.
3. **Intended-domain non-vacuity and sign counterexample**: 3-agent non-vacuity witness
   `consensus_and_drift_finThree_witness` and 2-agent strict-Slater counterexample
   `exists_counterexample_lemma_drift_sign`.

## Main declarations

- `Papers.arxiv_2602_10452.primalLyapunov`
- `Papers.arxiv_2602_10452.dualLyapunov`
- `Papers.arxiv_2602_10452.primal_lyapunov_one_step_le`
- `Papers.arxiv_2602_10452.dual_lyapunov_one_step_le`
- `Papers.arxiv_2602_10452.lemma_drift_agentAvg`
- `Papers.arxiv_2602_10452.lemma_drift_action`
- `Papers.arxiv_2602_10452.lemma_drift_agentAvg_feasible`
- `Papers.arxiv_2602_10452.lemma_drift_action_feasible`
- `Papers.arxiv_2602_10452.consensus_and_drift_finThree_witness`
- `Papers.arxiv_2602_10452.exists_counterexample_lemma_drift_sign`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.10452v2`), Section 3.1,
Lemma 2 and Appendix B: `primalLyapunov`, `dualLyapunov`,
`primal_lyapunov_one_step_le`, `dual_lyapunov_one_step_le`, `lemma_drift_agentAvg`,
`lemma_drift_action`, `lemma_drift_agentAvg_feasible`, and `lemma_drift_action_feasible`.

## Formalization Notes

1. **Explicit constants, gradient smoothness, and dual dispersion in Lemma 2**:
   In `main.tex` (`arXiv:2602.10452v2`), Lemma 2 omits the
   agent-count factor `N` in the quadratic step-size term `(α_t / 2) * (N * G_d^2 + G_val^2)`,
   uses gradient Lipschitz continuity in Appendix B (`|\mathcal{E}_t| ≤ C_E δ_{x,t}`) without
   including `L_f, L_g` in Assumption 1, and omits `dualConsensusDispersion`.
   Both `lemma_drift_agentAvg` and `lemma_drift_action` take explicit domain-local gradient
   Lipschitz binders `L_f, L_g` on `jointActionSet X` alongside `IsRegularOnlineInstance` and
   record the exact constants involving `N`, `constraintNormBound T X g`, `L_f`, `L_g`, and
   `dualConsensusDispersion`.
2. **Dual inner-product sign and missing comparator term in Lemma 2**:
   In `main.tex` (`arXiv:2602.10452v2`), Lemma 2 states the
   left-hand side as `f_t(a_t) - f_t(x*) + ⟪λ̄_t - λ*, g_t(a_t)⟫`, which has the opposite sign on
   `λ̄_t - λ*` and omits `-⟪λ̄_t, g_t(x*)⟫` (nonnegative when `x*` is feasible and `λ̄_t ≥ 0`). A
   2-agent strict-Slater counterexample (`exists_counterexample_lemma_drift_sign`) with
   `G_f = G_g = 1 > 0`, `Λ_max = 2 > 0`, `σ = 0 < 1`, and step size `α_t = T^{-1/2}` falsifies
   the literal inequality for every `(K_c, C_E)` and sufficiently large `T`, whereas
   `lemma_drift_action` and `lemma_drift_action_feasible` hold with
   `f_t(a_t) - f_t(x*) + ⟪λ*, g_t(a_t)⟫ - ⟪λ̄_t, g_t(x*)⟫`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_10452

/-! ### 1. One-Step Primal-Dual Lyapunov Drift Analysis -/

section LyapunovDrift

/-- Network-wide primal Lyapunov potential `∑ i, ‖x_{i,t} - x_star‖ ^ 2`. -/
noncomputable def primalLyapunov {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d)
    (x_star : JointSpace d) (t : ℕ) : ℝ :=
  ∑ i : Fin N, ‖dopbcPrimalSeq X f g W α Λ_max x₀ t i - x_star‖ ^ 2

/-- Definitional unfolding of `primalLyapunov`. -/
theorem primalLyapunov_def {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d)
    (x_star : JointSpace d) (t : ℕ) :
    primalLyapunov X f g W α Λ_max x₀ x_star t =
      ∑ i : Fin N, ‖dopbcPrimalSeq X f g W α Λ_max x₀ t i - x_star‖ ^ 2 := rfl

/-- Nonnegativity of `primalLyapunov`. -/
theorem primalLyapunov_nonneg {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d)
    (x_star : JointSpace d) (t : ℕ) : 0 ≤ primalLyapunov X f g W α Λ_max x₀ x_star t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Network-wide dual Lyapunov potential `∑ i, ‖λ_{i,t} - lam_star‖ ^ 2`. -/
noncomputable def dualLyapunov {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d)
    (lam_star : EuclideanSpace ℝ (Fin m)) (t : ℕ) : ℝ :=
  ∑ i : Fin N, ‖dopbcDualSeq X f g W α Λ_max x₀ t i - lam_star‖ ^ 2

/-- Definitional unfolding of `dualLyapunov`. -/
theorem dualLyapunov_def {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d)
    (lam_star : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    dualLyapunov X f g W α Λ_max x₀ lam_star t =
      ∑ i : Fin N, ‖dopbcDualSeq X f g W α Λ_max x₀ t i - lam_star‖ ^ 2 := rfl

/-- Nonnegativity of `dualLyapunov`. -/
theorem dualLyapunov_nonneg {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d)
    (lam_star : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    0 ≤ dualLyapunov X f g W α Λ_max x₀ lam_star t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- One-step primal Lyapunov descent inequality relative to any comparator
`x_star ∈ jointActionSet X`. -/
theorem primal_lyapunov_one_step_le {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) {x_star : JointSpace d} (hx_star : x_star ∈ jointActionSet X) :
    primalLyapunov X f g W α Λ_max x₀ x_star (t + 1) ≤
      primalLyapunov X f g W α Λ_max x₀ x_star t -
        2 * α t * ∑ i : Fin N, ⟪primalPseudoGrad (f t) (g t) i
            (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)
            (dopbcConsensusDualSeq X f g W α Λ_max x₀ t i),
            dopbcActionSeq X f g W α Λ_max x₀ t i - x_star i⟫_ℝ +
        (N : ℝ) * (α t) ^ 2 * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 := by
  let xhat := dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t
  let lamhat := dopbcConsensusDualSeq X f g W α Λ_max x₀ t
  let d_vec : ∀ i : Fin N, AgentSpace d i :=
    fun i ↦ primalPseudoGrad (f t) (g t) i (xhat i) (lamhat i)
  have hxhat_mem := dopbcConsensusPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex
    f g hW.doublyStochastic α Λ_max hx₀ t
  have hlamhat_mem := dopbcConsensusDualSeq_mem X f g hW.doublyStochastic α
    hinst.dual_bound_nonneg x₀ t
  have hpt : ∀ i : Fin N, ‖dopbcPrimalSeq X f g W α Λ_max x₀ (t + 1) i - x_star‖ ^ 2 ≤
      ‖xhat i - x_star‖ ^ 2 - 2 * α t * ⟪d_vec i, xhat i i - x_star i⟫_ℝ +
        (α t) ^ 2 * ‖d_vec i‖ ^ 2 := fun i ↦ by
    rw [dopbcPrimalSeq_succ]; dsimp only
    rw [primalBeliefUpdate_eq_metricProj hinst.action_nonempty
      (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex (hxhat_mem i)]
    exact Optimization.norm_metricProj_sub_blockSingle_sq_le (xhat i) (α t) i (d_vec i) hx_star
  have hsum_pt : primalLyapunov X f g W α Λ_max x₀ x_star (t + 1) ≤
      (∑ i : Fin N, ‖xhat i - x_star‖ ^ 2) -
        2 * α t * ∑ i : Fin N, ⟪d_vec i, dopbcActionSeq X f g W α Λ_max x₀ t i - x_star i⟫_ℝ +
        ∑ i : Fin N, (α t) ^ 2 * ‖d_vec i‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      dopbcActionSeq_apply]; rfl
  have hmix : ∑ i : Fin N, ‖xhat i - x_star‖ ^ 2 ≤
      primalLyapunov X f g W α Λ_max x₀ x_star t :=
    Optimization.sum_norm_kronIdMap_sub_sq_le hW.doublyStochastic
      (dopbcPrimalSeq X f g W α Λ_max x₀ t) x_star
  have hgrad_sq : ∑ i : Fin N, (α t) ^ 2 * ‖d_vec i‖ ^ 2 ≤
      (N : ℝ) * (α t) ^ 2 * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_primalPseudoGrad_le hinst.dual_bound_nonneg hinst.grad_bounds_nonneg.2 (f t) (g t) i
        (xhat i) (hlamhat_mem i) (hinst.cost_grad_bound t ht _ (hxhat_mem i))
        (hinst.constraint_jac_bound t ht _ (hxhat_mem i))) 2) (sq_nonneg _)).trans_eq ?_
    simp [mul_assoc]
  linarith

/-- One-step dual Lyapunov ascent inequality relative to any dual comparator
`lam_star ∈ Optimization.dualBox m Λ_max`, bounded via `constraintNormBound T X g`. -/
theorem dual_lyapunov_one_step_le {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T)
    {lam_star : EuclideanSpace ℝ (Fin m)} (hlam_star : lam_star ∈ Optimization.dualBox m Λ_max) :
    dualLyapunov X f g W α Λ_max x₀ lam_star (t + 1) ≤
      dualLyapunov X f g W α Λ_max x₀ lam_star t +
        2 * α t * ∑ i : Fin N,
          ⟪dopbcConsensusDualSeq X f g W α Λ_max x₀ t i - lam_star,
           g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)⟫_ℝ +
        (N : ℝ) * (α t) ^ 2 * constraintNormBound T X g ^ 2 := by
  let xhat := dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t
  let lamhat := dopbcConsensusDualSeq X f g W α Λ_max x₀ t
  have hxhat_mem := dopbcConsensusPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex
    f g hW.doublyStochastic α Λ_max hx₀ t
  have hpt : ∀ i : Fin N, ‖dopbcDualSeq X f g W α Λ_max x₀ (t + 1) i - lam_star‖ ^ 2 ≤
      ‖lamhat i - lam_star‖ ^ 2 + 2 * α t * ⟪lamhat i - lam_star, g t (xhat i)⟫_ℝ +
        (α t) ^ 2 * ‖g t (xhat i)‖ ^ 2 := fun i ↦ by
    rw [dopbcDualSeq_succ]; dsimp only; rw [dualBeliefUpdate_def]
    have h := Optimization.norm_metricProj_dualBox_sub_sq_le
      (lamhat i) (α t) (g t (xhat i)) hlam_star
    rwa [real_inner_comm] at h
  have hsum_pt : dualLyapunov X f g W α Λ_max x₀ lam_star (t + 1) ≤
      (∑ i : Fin N, ‖lamhat i - lam_star‖ ^ 2) +
        2 * α t * ∑ i : Fin N, ⟪lamhat i - lam_star, g t (xhat i)⟫_ℝ +
        ∑ i : Fin N, (α t) ^ 2 * ‖g t (xhat i)‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmix : ∑ i : Fin N, ‖lamhat i - lam_star‖ ^ 2 ≤
      dualLyapunov X f g W α Λ_max x₀ lam_star t :=
    Optimization.sum_norm_kronIdMap_sub_sq_le hW.doublyStochastic
      (dopbcDualSeq X f g W α Λ_max x₀ t) lam_star
  have hg_sq : ∑ i : Fin N, (α t) ^ 2 * ‖g t (xhat i)‖ ^ 2 ≤
      (N : ℝ) * (α t) ^ 2 * constraintNormBound T X g ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_constraint_le_constraintNormBound hinst ht (hxhat_mem i)) 2)
      (sq_nonneg _)).trans_eq ?_
    simp [mul_assoc]
  linarith

private lemma agentAvg_mem_jointActionSet {N : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} (hX : ∀ i, Convex ℝ (X i))
    {x : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx : x ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) :
    Optimization.agentAvg x ∈ jointActionSet X := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Optimization.agentAvg_def, Fintype.card_fin, Finset.smul_sum]
  exact (convex_jointActionSet hX).sum_mem (fun _ _ ↦ by positivity) (by simp [hNpos.ne'])
    (fun i _ ↦ hx i)

private lemma agentAvg_mem_dualBox {N m : ℕ} (hN : 0 < N) {Λ_max : ℝ}
    {lam : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)}
    (hlam : lam ∈ Optimization.productSet fun _ : Fin N ↦ Optimization.dualBox m Λ_max) :
    Optimization.agentAvg lam ∈ Optimization.dualBox m Λ_max := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Optimization.agentAvg_def, Fintype.card_fin, Finset.smul_sum]
  exact (Optimization.convex_dualBox m Λ_max).sum_mem (fun _ _ ↦ by positivity)
    (by simp [hNpos.ne']) (fun i _ ↦ hlam i)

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

private lemma sum_mul_norm_le_norm_mul_G_g {m : ℕ} {G_g : ℝ} (hGg : 0 ≤ G_g)
    (u : EuclideanSpace ℝ (Fin m)) (v : Fin m → ℝ) (hv : ∀ k, 0 ≤ v k)
    (hsum : ∑ k : Fin m, v k ^ 2 ≤ G_g ^ 2) : ∑ k : Fin m, |u k| * v k ≤ ‖u‖ * G_g := by
  let u' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦ |u k|
  let v' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have huv : ∑ k : Fin m, |u k| * v k = ⟪u', v'⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hu' : ‖u'‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [u']
  have hv' : ‖v'‖ ≤ G_g := le_of_sq_le_sq (by
    rw [PiLp.norm_sq_eq_of_L2]
    exact (Finset.sum_le_sum fun k _ ↦ by rw [Real.norm_of_nonneg (hv k)]).trans hsum) hGg
  exact huv.trans_le ((real_inner_le_norm u' v').trans (by
    rw [hu']; exact mul_le_mul_of_nonneg_left hv' (norm_nonneg u)))

private lemma norm_constraint_sub_le {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {t : ℕ} (ht : t < T) {x y : JointSpace d}
    (hx : x ∈ jointActionSet X) (hy : y ∈ jointActionSet X) :
    ‖g t x - g t y‖ ≤ Real.sqrt 2 * G_g * ‖x - y‖ := by
  have hpt : ∀ k : Fin m, ‖g t x k - g t y k‖ ^ 2 ≤
      (‖gradient (fun z ↦ g t z k) x‖ ^ 2 + ‖gradient (fun z ↦ g t z k) y‖ ^ 2) *
        ‖x - y‖ ^ 2 := fun k ↦ by
    have h1 : g t x k - g t y k ≤ ‖gradient (fun z ↦ g t z k) x‖ * ‖x - y‖ := by
      have hc := Optimization.add_inner_gradient_sub_le_of_convexOn
        (hinst.constraint_convex t ht k) hx hy (hinst.constraint_diff t ht k x hx)
      have hneg : ⟪gradient (fun z ↦ g t z k) x, y - x⟫_ℝ =
          -⟪gradient (fun z ↦ g t z k) x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      have hi := real_inner_le_norm (gradient (fun z ↦ g t z k) x) (x - y); linarith
    have h2 : -(g t x k - g t y k) ≤ ‖gradient (fun z ↦ g t z k) y‖ * ‖x - y‖ := by
      have hc := Optimization.add_inner_gradient_sub_le_of_convexOn
        (hinst.constraint_convex t ht k) hy hx (hinst.constraint_diff t ht k y hy)
      have hneg : ⟪gradient (fun z ↦ g t z k) y, x - y⟫_ℝ =
          -⟪gradient (fun z ↦ g t z k) y, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      have hi := real_inner_le_norm (gradient (fun z ↦ g t z k) y) (y - x)
      rw [norm_sub_rev] at hi; linarith
    have habs : |g t x k - g t y k| ≤
        max ‖gradient (fun z ↦ g t z k) x‖ ‖gradient (fun z ↦ g t z k) y‖ * ‖x - y‖ := by
      rw [abs_le]; constructor
      · have hm := mul_le_mul_of_nonneg_right
          (le_max_right ‖gradient (fun z ↦ g t z k) x‖ ‖gradient (fun z ↦ g t z k) y‖)
          (norm_nonneg (x - y)); linarith
      · have hm := mul_le_mul_of_nonneg_right
          (le_max_left ‖gradient (fun z ↦ g t z k) x‖ ‖gradient (fun z ↦ g t z k) y‖)
          (norm_nonneg (x - y)); linarith
    have hsq_k : (g t x k - g t y k) ^ 2 ≤
        max ‖gradient (fun z ↦ g t z k) x‖ ‖gradient (fun z ↦ g t z k) y‖ ^ 2 * ‖x - y‖ ^ 2 := by
      rw [← sq_abs (g t x k - g t y k), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hmax_sq : max ‖gradient (fun z ↦ g t z k) x‖ ‖gradient (fun z ↦ g t z k) y‖ ^ 2 ≤
        ‖gradient (fun z ↦ g t z k) x‖ ^ 2 + ‖gradient (fun z ↦ g t z k) y‖ ^ 2 := by
      rcases le_total ‖gradient (fun z ↦ g t z k) x‖ ‖gradient (fun z ↦ g t z k) y‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖gradient (fun z ↦ g t z k) x‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖gradient (fun z ↦ g t z k) y‖]
    rw [Real.norm_eq_abs, sq_abs]
    exact hsq_k.trans (mul_le_mul_of_nonneg_right hmax_sq (sq_nonneg ‖x - y‖))
  have hsq : ‖g t x - g t y‖ ^ 2 ≤ (Real.sqrt 2 * G_g * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ k : Fin m, ‖g t x k - g t y k‖ ^ 2
        ≤ ((∑ k : Fin m, ‖gradient (fun z ↦ g t z k) x‖ ^ 2) +
            ∑ k : Fin m, ‖gradient (fun z ↦ g t z k) y‖ ^ 2) * ‖x - y‖ ^ 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ hpt k
      _ ≤ (G_g ^ 2 + G_g ^ 2) * ‖x - y‖ ^ 2 := by
          have hxjac := hinst.constraint_jac_bound t ht x hx
          have hyjac := hinst.constraint_jac_bound t ht y hy; gcongr
      _ = (Real.sqrt 2 * G_g * ‖x - y‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  exact le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hinst.grad_bounds_nonneg.2) (norm_nonneg _))

private lemma norm_blockGradient_sub_le_of_lipschitzOn {N : ℕ} {d : Fin N → ℕ}
    {S : Set (JointSpace d)} {φ : JointSpace d → ℝ} {L : ℝ≥0}
    (hφ : LipschitzOnWith L (gradient φ) S) (i : Fin N)
    {x y : JointSpace d} (hx : x ∈ S) (hy : y ∈ S) :
    ‖Optimization.blockGradient φ i x - Optimization.blockGradient φ i y‖ ≤
      (L : ℝ) * ‖x - y‖ := by
  calc ‖Optimization.blockGradient φ i x - Optimization.blockGradient φ i y‖
      = ‖(gradient φ x - gradient φ y) i‖ := by
        rw [Optimization.blockGradient_def, Optimization.blockGradient_def, PiLp.sub_apply]
    _ ≤ ‖gradient φ x - gradient φ y‖ := PiLp.norm_apply_le _ i
    _ ≤ (L : ℝ) * ‖x - y‖ := by
        simpa only [dist_eq_norm] using hφ.dist_le_mul x hx y hy

private lemma primal_cost_pseudoGrad_gap_le {N m T : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    (α : ℕ → ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) {L_f L_g : ℝ≥0}
    (hf_lip : LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k)) (jointActionSet X))
    {x_star : JointSpace d} (hx_star : x_star ∈ jointActionSet X) :
    let x_bar := Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)
    let lam_bar := Optimization.agentAvg (dopbcDualSeq X f g W α Λ_max x₀ t)
    let a := dopbcActionSeq X f g W α Λ_max x₀ t
    f t x_bar - f t x_star + ⟪lam_bar, g t x_bar - g t x_star⟫_ℝ -
        ∑ i : Fin N,
          ⟪primalPseudoGrad (f t) (g t) i
            (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)
            (dopbcConsensusDualSeq X f g W α Λ_max x₀ t i),
           a i - x_star i⟫_ℝ ≤
      (G_f + Real.sqrt N * (L_f : ℝ) * D + Real.sqrt m * Λ_max * G_g +
          (m : ℝ) * Λ_max * Real.sqrt N * (L_g : ℝ) * D) *
        primalConsensusDispersion X f g W α Λ_max x₀ t +
      Real.sqrt N * G_g * D * dualConsensusDispersion X f g W α Λ_max x₀ t := by
  intro x_bar lam_bar a
  let x := dopbcPrimalSeq X f g W α Λ_max x₀ t
  let xhat := dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t
  let lam := dopbcDualSeq X f g W α Λ_max x₀ t
  let lamhat := dopbcConsensusDualSeq X f g W α Λ_max x₀ t
  have hWds := hW.doublyStochastic
  have hx_mem := dopbcPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
  have hxhat_mem := dopbcConsensusPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
  have hlam_mem : lam ∈ Optimization.productSet fun _ : Fin N ↦ Optimization.dualBox m Λ_max :=
    dopbcDualSeq_mem X f g W α hinst.dual_bound_nonneg x₀ t
  have hlamhat_mem : lamhat ∈
      Optimization.productSet fun _ : Fin N ↦ Optimization.dualBox m Λ_max :=
    dopbcConsensusDualSeq_mem X f g hWds α hinst.dual_bound_nonneg x₀ t
  have hxbar_mem := agentAvg_mem_jointActionSet hN hinst.action_convex hx_mem
  have hlambar_mem := agentAvg_mem_dualBox hN hlam_mem
  have ha_mem := dopbcActionSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
  have hxhat_avg := dopbcConsensusPrimalSeq_agentAvg X f g hWds α Λ_max x₀ t
  have hlamhat_avg := dopbcConsensusDualSeq_agentAvg X f g hWds α Λ_max x₀ t
  have hxhat_disp := Optimization.consensusDispersion_kronIdMap_le_of_doublyStochastic hWds x
  have hlamhat_disp := Optimization.consensusDispersion_kronIdMap_le_of_doublyStochastic hWds lam
  have ha_dist : ‖x_bar - a‖ ≤ primalConsensusDispersion X f g W α Λ_max x₀ t := by
    dsimp only [x_bar, a, xhat]; rw [norm_sub_rev, ← hxhat_avg]
    exact (norm_executedJointAction_sub_agentAvg_le xhat).trans hxhat_disp
  have hxhat_sum : ∑ i : Fin N, ‖x_bar - xhat i‖ ≤
      Real.sqrt N * primalConsensusDispersion X f g W α Λ_max x₀ t := by
    rw [show ∑ i : Fin N, ‖x_bar - xhat i‖ = ∑ i : Fin N, ‖xhat i - Optimization.agentAvg xhat‖ from
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [x_bar, xhat]; rw [hxhat_avg, norm_sub_rev]]
    exact (sum_norm_sub_agentAvg_le xhat).trans
      (mul_le_mul_of_nonneg_left hxhat_disp (Real.sqrt_nonneg N))
  have hlamhat_sum : ∑ i : Fin N, ‖lam_bar - lamhat i‖ ≤
      Real.sqrt N * dualConsensusDispersion X f g W α Λ_max x₀ t := by
    rw [show ∑ i : Fin N, ‖lam_bar - lamhat i‖ =
        ∑ i : Fin N, ‖lamhat i - Optimization.agentAvg lamhat‖ from
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [lam_bar, lamhat]; rw [hlamhat_avg, norm_sub_rev]]
    exact (sum_norm_sub_agentAvg_le lamhat).trans
      (mul_le_mul_of_nonneg_left hlamhat_disp (Real.sqrt_nonneg N))
  have ha_star_dist : ∀ i : Fin N, ‖a i - x_star i‖ ≤ D := fun i ↦
    (PiLp.norm_apply_le (a - x_star) i).trans (hinst.diameter_bound a ha_mem x_star hx_star)
  have hf_conv : f t x_bar - f t x_star ≤ ⟪gradient (f t) x_bar, x_bar - a⟫_ℝ +
      ∑ i : Fin N, ⟪Optimization.blockGradient (f t) i x_bar, a i - x_star i⟫_ℝ := by
    have hc := Optimization.add_inner_gradient_sub_le_of_convexOn
      (hinst.cost_convex t ht) hxbar_mem hx_star (hinst.cost_diff t ht x_bar hxbar_mem)
    have hneg : ⟪gradient (f t) x_bar, x_star - x_bar⟫_ℝ =
        -⟪gradient (f t) x_bar, x_bar - x_star⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hlin : ⟪gradient (f t) x_bar, x_bar - x_star⟫_ℝ =
        ⟪gradient (f t) x_bar, x_bar - a⟫_ℝ +
          ∑ i : Fin N, ⟪Optimization.blockGradient (f t) i x_bar, a i - x_star i⟫_ℝ := by
      rw [show x_bar - x_star = (x_bar - a) + (a - x_star) from by abel, inner_add_right,
        Optimization.inner_gradient_eq_sum_blockGradient]; rfl
    linarith
  have hg_conv : ⟪lam_bar, g t x_bar - g t x_star⟫_ℝ ≤
      (∑ k : Fin m, lam_bar k * ⟪gradient (fun z ↦ g t z k) x_bar, x_bar - a⟫_ℝ) +
        ∑ i : Fin N, ∑ k : Fin m,
          lam_bar k * ⟪Optimization.blockGradient (fun z ↦ g t z k) i x_bar, a i - x_star i⟫_ℝ := by
    have hinner : ⟪lam_bar, g t x_bar - g t x_star⟫_ℝ =
        ∑ k : Fin m, lam_bar k * (g t x_bar k - g t x_star k) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have hterm : ∀ k : Fin m, lam_bar k * (g t x_bar k - g t x_star k) ≤
        lam_bar k * ⟪gradient (fun z ↦ g t z k) x_bar, x_bar - a⟫_ℝ +
          ∑ i : Fin N, lam_bar k *
            ⟪Optimization.blockGradient (fun z ↦ g t z k) i x_bar, a i - x_star i⟫_ℝ := fun k ↦ by
      have hc := Optimization.add_inner_gradient_sub_le_of_convexOn
        (hinst.constraint_convex t ht k) hxbar_mem hx_star
        (hinst.constraint_diff t ht k x_bar hxbar_mem)
      have hneg : ⟪gradient (fun z ↦ g t z k) x_bar, x_star - x_bar⟫_ℝ =
          -⟪gradient (fun z ↦ g t z k) x_bar, x_bar - x_star⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have hlin : ⟪gradient (fun z ↦ g t z k) x_bar, x_bar - x_star⟫_ℝ =
          ⟪gradient (fun z ↦ g t z k) x_bar, x_bar - a⟫_ℝ + ∑ i : Fin N,
            ⟪Optimization.blockGradient (fun z ↦ g t z k) i x_bar, a i - x_star i⟫_ℝ := by
        rw [show x_bar - x_star = (x_bar - a) + (a - x_star) from by abel, inner_add_right,
          Optimization.inner_gradient_eq_sum_blockGradient]; rfl
      have hle : g t x_bar k - g t x_star k ≤
          ⟪gradient (fun z ↦ g t z k) x_bar, x_bar - a⟫_ℝ + ∑ i : Fin N,
            ⟪Optimization.blockGradient (fun z ↦ g t z k) i x_bar, a i - x_star i⟫_ℝ := by
        linarith
      simpa [mul_add, Finset.mul_sum] using mul_le_mul_of_nonneg_left hle (hlambar_mem k).1
    rw [hinner]
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hf_avg_err : ⟪gradient (f t) x_bar, x_bar - a⟫_ℝ ≤
      G_f * primalConsensusDispersion X f g W α Λ_max x₀ t :=
    (real_inner_le_norm _ _).trans (mul_le_mul (hinst.cost_grad_bound t ht x_bar hxbar_mem)
      ha_dist (norm_nonneg _) hinst.grad_bounds_nonneg.1)
  have hg_avg_err :
      ∑ k : Fin m, lam_bar k * ⟪gradient (fun z ↦ g t z k) x_bar, x_bar - a⟫_ℝ ≤
        Real.sqrt m * Λ_max * G_g * primalConsensusDispersion X f g W α Λ_max x₀ t := by
    have hlambar_norm := Optimization.norm_le_sqrt_mul_of_mem_dualBox
      hinst.dual_bound_nonneg hlambar_mem
    have hcs := sum_mul_norm_le_norm_mul_G_g hinst.grad_bounds_nonneg.2 lam_bar
      (fun k ↦ ‖gradient (fun z ↦ g t z k) x_bar‖) (fun _ ↦ norm_nonneg _)
      (hinst.constraint_jac_bound t ht x_bar hxbar_mem)
    have h1 : ∑ k : Fin m, lam_bar k * ⟪gradient (fun z ↦ g t z k) x_bar, x_bar - a⟫_ℝ ≤
        (∑ k : Fin m, |lam_bar k| * ‖gradient (fun z ↦ g t z k) x_bar‖) * ‖x_bar - a‖ := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_of_nonneg (hlambar_mem k).1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hlambar_mem k).1
    exact h1.trans (mul_le_mul
      (hcs.trans (mul_le_mul_of_nonneg_right hlambar_norm hinst.grad_bounds_nonneg.2))
      ha_dist (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m)
        hinst.dual_bound_nonneg) hinst.grad_bounds_nonneg.2))
  have hpg_expand :
      ∑ i : Fin N, ⟪primalPseudoGrad (f t) (g t) i (xhat i) (lamhat i), a i - x_star i⟫_ℝ =
        (∑ i : Fin N, ⟪Optimization.blockGradient (f t) i (xhat i), a i - x_star i⟫_ℝ) +
          ∑ i : Fin N, ∑ k : Fin m, lamhat i k *
            ⟪Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ := by
    simp_rw [primalPseudoGrad_def, inner_add_left, sum_inner, real_inner_smul_left,
      Finset.sum_add_distrib]
  have hf_lip_err : ∑ i : Fin N, ⟪Optimization.blockGradient (f t) i x_bar -
      Optimization.blockGradient (f t) i (xhat i), a i - x_star i⟫_ℝ ≤
      Real.sqrt N * (L_f : ℝ) * D * primalConsensusDispersion X f g W α Λ_max x₀ t := by
    have hsum : ∑ i : Fin N, ⟪Optimization.blockGradient (f t) i x_bar -
        Optimization.blockGradient (f t) i (xhat i), a i - x_star i⟫_ℝ ≤
        ((L_f : ℝ) * D) * ∑ i : Fin N, ‖x_bar - xhat i‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := real_inner_le_norm
        (Optimization.blockGradient (f t) i x_bar - Optimization.blockGradient (f t) i (xhat i))
        (a i - x_star i)
      have h2 := norm_blockGradient_sub_le_of_lipschitzOn hf_lip i hxbar_mem (hxhat_mem i)
      have h3 := mul_le_mul h2 (ha_star_dist i) (norm_nonneg _)
        (mul_nonneg L_f.coe_nonneg (norm_nonneg _))
      linarith
    have hm := mul_le_mul_of_nonneg_left hxhat_sum (mul_nonneg L_f.coe_nonneg hinst.diameter_nonneg)
    linarith
  have hg_dual_err : ∑ i : Fin N, ∑ k : Fin m, (lam_bar k - lamhat i k) *
      ⟪Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ ≤
      Real.sqrt N * G_g * D * dualConsensusDispersion X f g W α Λ_max x₀ t := by
    have hpt : ∀ i : Fin N, ∑ k : Fin m, (lam_bar k - lamhat i k) *
        ⟪Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ ≤
        ‖lam_bar - lamhat i‖ * G_g * D := fun i ↦ by
      have h1 : ∑ k : Fin m, (lam_bar k - lamhat i k) *
          ⟪Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ ≤
          (∑ k : Fin m, |(lam_bar - lamhat i) k| * ‖gradient (fun z ↦ g t z k) (xhat i)‖) * D := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
        have hle_abs : (lam_bar k - lamhat i k) *
            ⟪Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ ≤
            |lam_bar k - lamhat i k| * ‖Optimization.blockGradient (fun z ↦ g t z k) i (xhat i)‖ *
              ‖a i - x_star i‖ := by
          refine (le_abs_self _).trans ?_; rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        exact hle_abs.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Optimization.norm_blockGradient_le (fun z ↦ g t z k) i (xhat i)) (abs_nonneg _))
          (ha_star_dist i) (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
      have hcs := sum_mul_norm_le_norm_mul_G_g hinst.grad_bounds_nonneg.2 (lam_bar - lamhat i)
        (fun k ↦ ‖gradient (fun z ↦ g t z k) (xhat i)‖) (fun _ ↦ norm_nonneg _)
        (hinst.constraint_jac_bound t ht (xhat i) (hxhat_mem i))
      exact h1.trans (mul_le_mul_of_nonneg_right hcs hinst.diameter_nonneg)
    have hsum : ∑ i : Fin N, ∑ k : Fin m, (lam_bar k - lamhat i k) *
        ⟪Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ ≤
        (∑ i : Fin N, ‖lam_bar - lamhat i‖) * (G_g * D) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ (hpt i).trans_eq (by ring)
    have hm := mul_le_mul_of_nonneg_right hlamhat_sum
      (mul_nonneg hinst.grad_bounds_nonneg.2 hinst.diameter_nonneg)
    linarith
  have hg_lip_err : ∑ i : Fin N, ∑ k : Fin m, lam_bar k *
      ⟪Optimization.blockGradient (fun z ↦ g t z k) i x_bar -
        Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ ≤
      (m : ℝ) * Λ_max * Real.sqrt N * (L_g : ℝ) * D *
        primalConsensusDispersion X f g W α Λ_max x₀ t := by
    have hpt : ∀ (i : Fin N) (k : Fin m), lam_bar k *
        ⟪Optimization.blockGradient (fun z ↦ g t z k) i x_bar -
          Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ ≤
        Λ_max * ((L_g : ℝ) * ‖x_bar - xhat i‖ * D) := fun i k ↦ by
      have hk := hlambar_mem k
      have h1 := real_inner_le_norm (Optimization.blockGradient (fun z ↦ g t z k) i x_bar -
        Optimization.blockGradient (fun z ↦ g t z k) i (xhat i)) (a i - x_star i)
      have h2 := norm_blockGradient_sub_le_of_lipschitzOn (hg_lip k) i hxbar_mem (hxhat_mem i)
      have hinner_le := h1.trans (mul_le_mul h2 (ha_star_dist i) (norm_nonneg _)
        (mul_nonneg L_g.coe_nonneg (norm_nonneg _)))
      exact (mul_le_mul_of_nonneg_left hinner_le hk.1).trans
        (mul_le_mul_of_nonneg_right hk.2
          (mul_nonneg (mul_nonneg L_g.coe_nonneg (norm_nonneg _)) hinst.diameter_nonneg))
    have hsum : ∑ i : Fin N, ∑ k : Fin m, lam_bar k *
        ⟪Optimization.blockGradient (fun z ↦ g t z k) i x_bar -
          Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ ≤
        ((m : ℝ) * Λ_max * (L_g : ℝ) * D) * ∑ i : Fin N, ‖x_bar - xhat i‖ := by
      have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hpt i k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul] at hle; linarith
    have hm := mul_le_mul_of_nonneg_left hxhat_sum (mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hinst.dual_bound_nonneg) L_g.coe_nonneg)
      hinst.diameter_nonneg)
    linarith
  have hsum_diff :
      (∑ i : Fin N, ⟪Optimization.blockGradient (f t) i x_bar, a i - x_star i⟫_ℝ +
          ∑ i : Fin N, ∑ k : Fin m, lam_bar k *
            ⟪Optimization.blockGradient (fun z ↦ g t z k) i x_bar, a i - x_star i⟫_ℝ) -
        ∑ i : Fin N, ⟪primalPseudoGrad (f t) (g t) i (xhat i) (lamhat i), a i - x_star i⟫_ℝ =
      (∑ i : Fin N, ⟪Optimization.blockGradient (f t) i x_bar -
        Optimization.blockGradient (f t) i (xhat i), a i - x_star i⟫_ℝ) +
      (∑ i : Fin N, ∑ k : Fin m, (lam_bar k - lamhat i k) *
        ⟪Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ) +
      (∑ i : Fin N, ∑ k : Fin m, lam_bar k *
        ⟪Optimization.blockGradient (fun z ↦ g t z k) i x_bar -
          Optimization.blockGradient (fun z ↦ g t z k) i (xhat i), a i - x_star i⟫_ℝ) := by
    rw [hpg_expand, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [inner_sub_left, sub_mul, mul_sub, Finset.sum_sub_distrib]; abel
  linarith

private lemma dual_eval_consensus_gap_le {N m T : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    (α : ℕ → ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) {lam_star : EuclideanSpace ℝ (Fin m)}
    (hlam_star : lam_star ∈ Optimization.dualBox m Λ_max) :
    let x_bar := Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)
    let lam_bar := Optimization.agentAvg (dopbcDualSeq X f g W α Λ_max x₀ t)
    ⟪lam_star - lam_bar, g t x_bar⟫_ℝ -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          ⟪lam_star - dopbcConsensusDualSeq X f g W α Λ_max x₀ t i,
           g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)⟫_ℝ ≤
      2 * Real.sqrt 2 * Real.sqrt m * Λ_max * G_g *
        primalConsensusDispersion X f g W α Λ_max x₀ t := by
  intro x_bar lam_bar
  let x := dopbcPrimalSeq X f g W α Λ_max x₀ t
  let xhat := dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t
  let lamhat := dopbcConsensusDualSeq X f g W α Λ_max x₀ t
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΛ : 0 ≤ Λ_max := hinst.dual_bound_nonneg
  have hWds := hW.doublyStochastic
  have hx_mem := dopbcPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
  have hxhat_mem := dopbcConsensusPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
  have hlamhat_mem := dopbcConsensusDualSeq_mem X f g hWds α hΛ x₀ t
  have hxbar_mem := agentAvg_mem_jointActionSet hN hinst.action_convex hx_mem
  have hxhat_avg := dopbcConsensusPrimalSeq_agentAvg X f g hWds α Λ_max x₀ t
  have hlamhat_avg := dopbcConsensusDualSeq_agentAvg X f g hWds α Λ_max x₀ t
  have hlambar_eq : lam_star - lam_bar = (1 / (N : ℝ)) • ∑ i : Fin N, (lam_star - lamhat i) := by
    have havg : (1 / (N : ℝ)) • ∑ i : Fin N, lamhat i = lam_bar := by
      dsimp only [lam_bar, lamhat]; rw [← hlamhat_avg, Optimization.agentAvg_def, Fintype.card_fin]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, one_div_mul_cancel hNpos.ne', one_smul, havg]
  have hdiff :
      ⟪lam_star - lam_bar, g t x_bar⟫_ℝ -
          (1 / (N : ℝ)) * ∑ i : Fin N, ⟪lam_star - lamhat i, g t (xhat i)⟫_ℝ =
        (1 / (N : ℝ)) * ∑ i : Fin N, ⟪lam_star - lamhat i, g t x_bar - g t (xhat i)⟫_ℝ := by
    rw [hlambar_eq, real_inner_smul_left, sum_inner, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg ((1 / (N : ℝ)) * ·)
      (Finset.sum_congr rfl fun i _ ↦ (inner_sub_right _ _ _).symm)
  have hlam_star_norm := Optimization.norm_le_sqrt_mul_of_mem_dualBox hΛ hlam_star
  have hpt : ∀ i : Fin N, ⟪lam_star - lamhat i, g t x_bar - g t (xhat i)⟫_ℝ ≤
      (2 * Real.sqrt m * Λ_max * Real.sqrt 2 * G_g) * ‖x_bar - xhat i‖ := fun i ↦ by
    have hlam_diff : ‖lam_star - lamhat i‖ ≤ 2 * Real.sqrt m * Λ_max := (norm_sub_le _ _).trans
      (by linarith [Optimization.norm_le_sqrt_mul_of_mem_dualBox hΛ (hlamhat_mem i)])
    exact (real_inner_le_norm _ _).trans ((mul_le_mul hlam_diff
      (norm_constraint_sub_le hinst ht hxbar_mem (hxhat_mem i)) (norm_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg m)) hΛ)).trans_eq (by ring))
  have hxhat_sum : ∑ i : Fin N, ‖x_bar - xhat i‖ ≤
      Real.sqrt N * primalConsensusDispersion X f g W α Λ_max x₀ t := by
    rw [show ∑ i : Fin N, ‖x_bar - xhat i‖ = ∑ i : Fin N, ‖xhat i - Optimization.agentAvg xhat‖ from
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [x_bar, xhat]; rw [hxhat_avg, norm_sub_rev]]
    exact (sum_norm_sub_agentAvg_le xhat).trans (mul_le_mul_of_nonneg_left
      (Optimization.consensusDispersion_kronIdMap_le_of_doublyStochastic hWds x)
      (Real.sqrt_nonneg N))
  have hsqrt_div : (1 / (N : ℝ)) * Real.sqrt N ≤ 1 := by
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : Real.sqrt N ≤ N :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (Nat.cast_nonneg N)]; nlinarith) (Nat.cast_nonneg N)
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (one_div_mul_cancel hNpos.ne')
  rw [hdiff]
  have hcoeff : 0 ≤ 2 * Real.sqrt m * Λ_max * Real.sqrt 2 * G_g := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg m)) hΛ) (Real.sqrt_nonneg 2))
    hinst.grad_bounds_nonneg.2
  have hsum_pt : ∑ i : Fin N, ⟪lam_star - lamhat i, g t x_bar - g t (xhat i)⟫_ℝ ≤
      (2 * Real.sqrt m * Λ_max * Real.sqrt 2 * G_g) * ∑ i : Fin N, ‖x_bar - xhat i‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hpt i
  have hmul := mul_le_mul_of_nonneg_left hsum_pt (by positivity : 0 ≤ 1 / (N : ℝ))
  have havg_disp : (1 / (N : ℝ)) * ∑ i : Fin N, ‖x_bar - xhat i‖ ≤
      1 * primalConsensusDispersion X f g W α Λ_max x₀ t := by
    have hm := mul_le_mul_of_nonneg_left hxhat_sum (by positivity : 0 ≤ 1 / (N : ℝ))
    have h2 := mul_le_mul_of_nonneg_right hsqrt_div
      (primalConsensusDispersion_nonneg X f g W α Λ_max x₀ t)
    linarith
  have hfinal := mul_le_mul_of_nonneg_left havg_disp hcoeff
  linarith

/-- One-step saddle-point Lagrangian drift inequality at the network primal and dual averages
`(x̄_t, λ̄_t)`: for `0 < N`, `t < T`, `0 < α t`, gradient Lipschitz constants `L_f, L_g`,
`x_star ∈ jointActionSet X`, and `lam_star ∈ Optimization.dualBox m Λ_max`, the instantaneous
Lagrangian difference is bounded by the primal/dual Lyapunov telescoping differences, the
quadratic step-size term with `constraintNormBound T X g`, and the primal/dual consensus
dispersions. -/
theorem lemma_drift_agentAvg {N m T : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) (hα : 0 < α t) {L_f L_g : ℝ≥0}
    (hf_lip : LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k)) (jointActionSet X))
    {x_star : JointSpace d} (hx_star : x_star ∈ jointActionSet X)
    {lam_star : EuclideanSpace ℝ (Fin m)} (hlam_star : lam_star ∈ Optimization.dualBox m Λ_max) :
    let x_bar := Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)
    let lam_bar := Optimization.agentAvg (dopbcDualSeq X f g W α Λ_max x₀ t)
    f t x_bar - f t x_star + ⟪lam_star, g t x_bar⟫_ℝ - ⟪lam_bar, g t x_star⟫_ℝ ≤
      (1 / (2 * α t)) *
        (primalLyapunov X f g W α Λ_max x₀ x_star t -
          primalLyapunov X f g W α Λ_max x₀ x_star (t + 1)) +
      (1 / (2 * (N : ℝ) * α t)) *
        (dualLyapunov X f g W α Λ_max x₀ lam_star t -
          dualLyapunov X f g W α Λ_max x₀ lam_star (t + 1)) +
      (α t / 2) *
        ((N : ℝ) * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 + constraintNormBound T X g ^ 2) +
      (G_f + Real.sqrt N * (L_f : ℝ) * D +
        Real.sqrt m * Λ_max * ((1 + 2 * Real.sqrt 2) * G_g +
          Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)) *
        primalConsensusDispersion X f g W α Λ_max x₀ t +
      Real.sqrt N * G_g * D * dualConsensusDispersion X f g W α Λ_max x₀ t := by
  intro x_bar lam_bar
  let G_val := constraintNormBound T X g
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp := primal_lyapunov_one_step_le hinst hW α hx₀ ht hx_star
  have hd := dual_lyapunov_one_step_le hinst hW α hx₀ ht hlam_star
  have hp_div :
      ∑ i : Fin N, ⟪primalPseudoGrad (f t) (g t) i
          (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)
          (dopbcConsensusDualSeq X f g W α Λ_max x₀ t i),
          dopbcActionSeq X f g W α Λ_max x₀ t i - x_star i⟫_ℝ ≤
        (1 / (2 * α t)) * (primalLyapunov X f g W α Λ_max x₀ x_star t -
          primalLyapunov X f g W α Λ_max x₀ x_star (t + 1)) +
        (α t / 2) * ((N : ℝ) * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / (2 * α t))
    have h1 : (1 / (2 * α t)) * (2 * α t) = 1 := one_div_mul_cancel (by positivity)
    have h2 : (1 / (2 * α t)) * ((N : ℝ) * (α t) ^ 2 * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2) =
        (α t / 2) * ((N : ℝ) * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2) := by field_simp
    rw [mul_add, mul_sub, ← mul_assoc, h1, one_mul, h2] at hmul; linarith
  have hd_div :
      (1 / (N : ℝ)) * ∑ i : Fin N, ⟪lam_star - dopbcConsensusDualSeq X f g W α Λ_max x₀ t i,
          g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)⟫_ℝ ≤
        (1 / (2 * (N : ℝ) * α t)) * (dualLyapunov X f g W α Λ_max x₀ lam_star t -
          dualLyapunov X f g W α Λ_max x₀ lam_star (t + 1)) +
        (α t / 2) * G_val ^ 2 := by
    have hneg_sum : ∑ i : Fin N, ⟪lam_star - dopbcConsensusDualSeq X f g W α Λ_max x₀ t i,
          g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)⟫_ℝ =
        -∑ i : Fin N, ⟪dopbcConsensusDualSeq X f g W α Λ_max x₀ t i - lam_star,
          g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)⟫_ℝ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← inner_neg_left, neg_sub]
    have hmul := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 / (2 * (N : ℝ) * α t))
    have h1 : (1 / (2 * (N : ℝ) * α t)) * (2 * α t) = 1 / (N : ℝ) := by field_simp
    have h2 : (1 / (2 * (N : ℝ) * α t)) * ((N : ℝ) * (α t) ^ 2 * G_val ^ 2) =
        (α t / 2) * G_val ^ 2 := by field_simp
    rw [mul_add, mul_add, ← mul_assoc, h1] at hmul
    dsimp only [G_val] at h2
    rw [h2] at hmul
    rw [hneg_sum]; dsimp only [G_val]; linarith
  have hg1 := primal_cost_pseudoGrad_gap_le hN hinst hW α hx₀ ht hf_lip hg_lip hx_star
  have hg2 := dual_eval_consensus_gap_le hN hinst hW α hx₀ ht hlam_star
  have hlhs : f t x_bar - f t x_star + ⟪lam_star, g t x_bar⟫_ℝ - ⟪lam_bar, g t x_star⟫_ℝ =
      (f t x_bar - f t x_star + ⟪lam_bar, g t x_bar - g t x_star⟫_ℝ) +
        ⟪lam_star - lam_bar, g t x_bar⟫_ℝ := by rw [inner_sub_right, inner_sub_left]; ring
  have hsqrtm : Real.sqrt m * Λ_max * ((1 + 2 * Real.sqrt 2) * G_g +
      Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D) =
      Real.sqrt m * Λ_max * G_g + (m : ℝ) * Λ_max * Real.sqrt N * (L_g : ℝ) * D +
        2 * Real.sqrt 2 * Real.sqrt m * Λ_max * G_g := by
    calc Real.sqrt m * Λ_max * ((1 + 2 * Real.sqrt 2) * G_g +
          Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)
        = Real.sqrt m * Λ_max * G_g +
            (Real.sqrt m * Real.sqrt m) * Λ_max * Real.sqrt N * (L_g : ℝ) * D +
            2 * Real.sqrt 2 * Real.sqrt m * Λ_max * G_g := by ring
      _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]
  dsimp only [G_val] at hd_div
  rw [hlhs, hsqrtm]; linarith

/-- One-step saddle-point Lagrangian drift inequality at the executed joint action
`a_t = dopbcActionSeq ... t`: for `0 < N`, `t < T`, `0 < α t`, domain-local gradient Lipschitz
constants `L_f, L_g` on `jointActionSet X`, `x_star ∈ jointActionSet X`, and
`lam_star ∈ Optimization.dualBox m Λ_max`, the instantaneous Lagrangian difference at `a_t` is
bounded by the primal/dual Lyapunov telescoping differences, the quadratic step-size term with
`constraintNormBound T X g`, and the primal/dual consensus dispersions. -/
theorem lemma_drift_action {N m T : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) (hα : 0 < α t) {L_f L_g : ℝ≥0}
    (hf_lip : LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k)) (jointActionSet X))
    {x_star : JointSpace d} (hx_star : x_star ∈ jointActionSet X)
    {lam_star : EuclideanSpace ℝ (Fin m)} (hlam_star : lam_star ∈ Optimization.dualBox m Λ_max) :
    let a := dopbcActionSeq X f g W α Λ_max x₀ t
    let lam_bar := Optimization.agentAvg (dopbcDualSeq X f g W α Λ_max x₀ t)
    f t a - f t x_star + ⟪lam_star, g t a⟫_ℝ - ⟪lam_bar, g t x_star⟫_ℝ ≤
      (1 / (2 * α t)) *
        (primalLyapunov X f g W α Λ_max x₀ x_star t -
          primalLyapunov X f g W α Λ_max x₀ x_star (t + 1)) +
      (1 / (2 * (N : ℝ) * α t)) *
        (dualLyapunov X f g W α Λ_max x₀ lam_star t -
          dualLyapunov X f g W α Λ_max x₀ lam_star (t + 1)) +
      (α t / 2) *
        ((N : ℝ) * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 + constraintNormBound T X g ^ 2) +
      (2 * G_f + Real.sqrt N * (L_f : ℝ) * D +
        Real.sqrt m * Λ_max * ((2 + 2 * Real.sqrt 2) * G_g +
          Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)) *
        primalConsensusDispersion X f g W α Λ_max x₀ t +
      Real.sqrt N * G_g * D * dualConsensusDispersion X f g W α Λ_max x₀ t := by
  intro a lam_bar
  let x := dopbcPrimalSeq X f g W α Λ_max x₀ t
  let x_bar := Optimization.agentAvg x
  let xhat := dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t
  have hWds := hW.doublyStochastic
  have hx_mem := dopbcPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
  have hxbar_mem := agentAvg_mem_jointActionSet hN hinst.action_convex hx_mem
  have ha_mem := dopbcActionSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
  have hxhat_avg := dopbcConsensusPrimalSeq_agentAvg X f g hWds α Λ_max x₀ t
  have ha_dist : ‖a - x_bar‖ ≤ primalConsensusDispersion X f g W α Λ_max x₀ t := by
    dsimp only [a, x_bar, xhat]; rw [← hxhat_avg]
    exact (norm_executedJointAction_sub_agentAvg_le xhat).trans
      (Optimization.consensusDispersion_kronIdMap_le_of_doublyStochastic hWds x)
  have hf_diff : f t a - f t x_bar ≤ G_f * primalConsensusDispersion X f g W α Λ_max x₀ t :=
    (le_abs_self _).trans ((Optimization.abs_sub_le_of_convexOn_norm_gradient_le
      (hinst.cost_convex t ht) (fun z hz ↦ hinst.cost_diff t ht z hz)
      (fun z hz ↦ hinst.cost_grad_bound t ht z hz) ha_mem hxbar_mem).trans
      (mul_le_mul_of_nonneg_left ha_dist hinst.grad_bounds_nonneg.1))
  have hg_diff : ⟪lam_star, g t a - g t x_bar⟫_ℝ ≤
      Real.sqrt m * Λ_max * G_g * primalConsensusDispersion X f g W α Λ_max x₀ t := by
    have hinner : ⟪lam_star, g t a - g t x_bar⟫_ℝ =
        ∑ k : Fin m, lam_star k * (g t a k - g t x_bar k) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have hterm : ∀ k : Fin m, lam_star k * (g t a k - g t x_bar k) ≤
        |lam_star k| * ‖gradient (fun z ↦ g t z k) a‖ * ‖a - x_bar‖ := fun k ↦ by
      have hc := Optimization.add_inner_gradient_sub_le_of_convexOn
        (hinst.constraint_convex t ht k) ha_mem hxbar_mem (hinst.constraint_diff t ht k a ha_mem)
      have hneg : ⟪gradient (fun z ↦ g t z k) a, x_bar - a⟫_ℝ =
          -⟪gradient (fun z ↦ g t z k) a, a - x_bar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      have hi := real_inner_le_norm (gradient (fun z ↦ g t z k) a) (a - x_bar)
      rw [abs_of_nonneg (hlam_star k).1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (hlam_star k).1
    have hlam_norm := Optimization.norm_le_sqrt_mul_of_mem_dualBox
      hinst.dual_bound_nonneg hlam_star
    have hcs := sum_mul_norm_le_norm_mul_G_g hinst.grad_bounds_nonneg.2 lam_star
      (fun k ↦ ‖gradient (fun z ↦ g t z k) a‖) (fun _ ↦ norm_nonneg _)
      (hinst.constraint_jac_bound t ht a ha_mem)
    rw [hinner]
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul (hcs.trans (mul_le_mul_of_nonneg_right hlam_norm hinst.grad_bounds_nonneg.2))
      ha_dist (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m)
        hinst.dual_bound_nonneg) hinst.grad_bounds_nonneg.2)
  have havg := lemma_drift_agentAvg hN hinst hW α hx₀ ht hα hf_lip hg_lip hx_star hlam_star
  have hlhs : f t a - f t x_star + ⟪lam_star, g t a⟫_ℝ - ⟪lam_bar, g t x_star⟫_ℝ =
      (f t a - f t x_bar) + ⟪lam_star, g t a - g t x_bar⟫_ℝ +
        (f t x_bar - f t x_star + ⟪lam_star, g t x_bar⟫_ℝ - ⟪lam_bar, g t x_star⟫_ℝ) := by
    rw [inner_sub_right]; ring
  rw [hlhs]; linarith

private lemma dual_agentAvg_inner_nonpos {N m T : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d)
    {t : ℕ} (ht : t < T) {x_star : JointSpace d}
    (hx_star : x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val)) :
    ⟪Optimization.agentAvg (dopbcDualSeq X f g W α Λ_max x₀ t), g t x_star⟫_ℝ ≤ 0 := by
  have hlambar := agentAvg_mem_dualBox hN (dopbcDualSeq_mem X f g W α hΛ x₀ t)
  rw [PiLp.inner_apply]
  exact Finset.sum_nonpos fun k _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (hlambar k).1 (hx_star.2 ⟨t, ht⟩ k)

/-- Feasible-comparator specialization of `lemma_drift_agentAvg`: for
`x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val)`, nonnegativity of `λ̄_t` and
`g_t(x*) ≤ 0` yield `⟪λ̄_t, g_t(x*)⟫ ≤ 0`. -/
theorem lemma_drift_agentAvg_feasible {N m T : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) {t : ℕ} (ht : t < T)
    (hα : 0 < α t) {L_f L_g : ℝ≥0}
    (hf_lip : LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k)) (jointActionSet X))
    {x_star : JointSpace d} (hx_star : x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val))
    {lam_star : EuclideanSpace ℝ (Fin m)} (hlam_star : lam_star ∈ Optimization.dualBox m Λ_max) :
    let x_bar := Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)
    f t x_bar - f t x_star + ⟪lam_star, g t x_bar⟫_ℝ ≤
      (1 / (2 * α t)) * (primalLyapunov X f g W α Λ_max x₀ x_star t -
        primalLyapunov X f g W α Λ_max x₀ x_star (t + 1)) +
      (1 / (2 * (N : ℝ) * α t)) * (dualLyapunov X f g W α Λ_max x₀ lam_star t -
        dualLyapunov X f g W α Λ_max x₀ lam_star (t + 1)) +
      (α t / 2) *
        ((N : ℝ) * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 + constraintNormBound T X g ^ 2) +
      (G_f + Real.sqrt N * (L_f : ℝ) * D + Real.sqrt m * Λ_max *
        ((1 + 2 * Real.sqrt 2) * G_g + Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)) *
        primalConsensusDispersion X f g W α Λ_max x₀ t +
      Real.sqrt N * G_g * D * dualConsensusDispersion X f g W α Λ_max x₀ t := by
  have hinner := dual_agentAvg_inner_nonpos hN X f g W α hinst.dual_bound_nonneg x₀ ht hx_star
  have havg := lemma_drift_agentAvg hN hinst hW α hx₀ ht hα hf_lip hg_lip hx_star.1 hlam_star
  linarith

/-- Feasible-comparator specialization of `lemma_drift_action`: for
`x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val)`, nonnegativity of `λ̄_t` and
`g_t(x*) ≤ 0` yield `⟪λ̄_t, g_t(x*)⟫ ≤ 0`. -/
theorem lemma_drift_action_feasible {N m T : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) {t : ℕ} (ht : t < T)
    (hα : 0 < α t) {L_f L_g : ℝ≥0}
    (hf_lip : LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k)) (jointActionSet X))
    {x_star : JointSpace d} (hx_star : x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val))
    {lam_star : EuclideanSpace ℝ (Fin m)} (hlam_star : lam_star ∈ Optimization.dualBox m Λ_max) :
    let a := dopbcActionSeq X f g W α Λ_max x₀ t
    f t a - f t x_star + ⟪lam_star, g t a⟫_ℝ ≤
      (1 / (2 * α t)) * (primalLyapunov X f g W α Λ_max x₀ x_star t -
        primalLyapunov X f g W α Λ_max x₀ x_star (t + 1)) +
      (1 / (2 * (N : ℝ) * α t)) * (dualLyapunov X f g W α Λ_max x₀ lam_star t -
        dualLyapunov X f g W α Λ_max x₀ lam_star (t + 1)) +
      (α t / 2) *
        ((N : ℝ) * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 + constraintNormBound T X g ^ 2) +
      (2 * G_f + Real.sqrt N * (L_f : ℝ) * D + Real.sqrt m * Λ_max *
        ((2 + 2 * Real.sqrt 2) * G_g + Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)) *
        primalConsensusDispersion X f g W α Λ_max x₀ t +
      Real.sqrt N * G_g * D * dualConsensusDispersion X f g W α Λ_max x₀ t := by
  have hinner := dual_agentAvg_inner_nonpos hN X f g W α hinst.dual_bound_nonneg x₀ ht hx_star
  have hact := lemma_drift_action hN hinst hW α hx₀ ht hα hf_lip hg_lip hx_star.1 hlam_star
  linarith

end LyapunovDrift

/-! ### 3. Intended-Domain Non-Vacuity and Erratum Counterexample Witnesses -/

section Witnesses

private lemma hasGradientAt_of_hasFDerivAt_innerSL_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {v x : E}
    (hf : HasFDerivAt f (innerSL ℝ v) x) : HasGradientAt f v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

private lemma gradient_norm_sq_half_eq_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id := by
  ext x : 1
  refine (hasGradientAt_of_hasFDerivAt_innerSL_local ?_).gradient
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ)
  refine h1.congr_fderiv ?_
  ext w; simp

private lemma gradient_norm_sq_half_sub_one_eq_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - 1) = id := by
  ext x : 1
  refine (hasGradientAt_of_hasFDerivAt_innerSL_local ?_).gradient
  have h1 :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ)).sub_const (1 : ℝ)
  refine h1.congr_fderiv ?_
  ext w; simp

/-- Concrete 3-agent non-vacuity witness exercising `norm_primal_consensus_recur`,
`sum_primal_consensus_dispersion_le`, `constraintNormBound_le`, and `lemma_drift_action` on
`Optimization.lazyCycleMatrixThree` and the coupled quadratic instance. -/
theorem consensus_and_drift_finThree_witness :
    let d : Fin 3 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 3, Set (AgentSpace d i) := fun _ ↦ Metric.closedBall 0 1
    let f : ℕ → JointSpace d → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![((1 / 2 : ℝ) * ‖x‖ ^ 2 - 1)]
    let W := Optimization.lazyCycleMatrixThree
    let α : ℕ → ℝ := fun _ ↦ (2 : ℝ) ^ (-1 : ℝ)
    let x₀ : PiLp 2 fun _ : Fin 3 ↦ JointSpace d := 0
    constraintNormBound 2 X g ≤ 1 ∧
    (primalConsensusDispersion X f g W α 1 x₀ (0 + 1) ≤
      (1 / 4) * primalConsensusDispersion X f g W α 1 x₀ 0 +
        |α 0| * Real.sqrt (3 : ℕ) * (Real.sqrt 3 + Real.sqrt (1 : ℕ) * 1 * Real.sqrt 3)) ∧
    (∑ t ∈ Finset.range 2, primalConsensusDispersion X f g W α 1 x₀ t ≤
      primalConsensusDispersion X f g W α 1 x₀ 0 / (1 - 1 / 4) +
        (Real.sqrt (3 : ℕ) * (Real.sqrt 3 + Real.sqrt (1 : ℕ) * 1 * Real.sqrt 3) / (1 - 1 / 4)) *
          ((2 : ℕ) : ℝ) ^ (1 - (1 : ℝ))) ∧
    (let a := dopbcActionSeq X f g W α 1 x₀ 0
     let lam_bar := Optimization.agentAvg (dopbcDualSeq X f g W α 1 x₀ 0)
     f 0 a - f 0 0 + ⟪0, g 0 a⟫_ℝ - ⟪lam_bar, g 0 0⟫_ℝ ≤
       (1 / (2 * α 0)) * (primalLyapunov X f g W α 1 x₀ 0 0 -
         primalLyapunov X f g W α 1 x₀ 0 (0 + 1)) +
       (1 / (2 * ((3 : ℕ) : ℝ) * α 0)) * (dualLyapunov X f g W α 1 x₀ 0 0 -
         dualLyapunov X f g W α 1 x₀ 0 (0 + 1)) +
       (α 0 / 2) * (((3 : ℕ) : ℝ) *
         (Real.sqrt 3 + Real.sqrt (1 : ℕ) * 1 * Real.sqrt 3) ^ 2 + (1 : ℝ) ^ 2) +
       (2 * Real.sqrt 3 + Real.sqrt (3 : ℕ) * ((1 : ℝ≥0) : ℝ) * (2 * Real.sqrt 3) +
         Real.sqrt (1 : ℕ) * 1 * ((2 + 2 * Real.sqrt 2) * Real.sqrt 3 +
           Real.sqrt (1 : ℕ) * Real.sqrt (3 : ℕ) * ((1 : ℝ≥0) : ℝ) * (2 * Real.sqrt 3))) *
         primalConsensusDispersion X f g W α 1 x₀ 0 +
       Real.sqrt (3 : ℕ) * Real.sqrt 3 * (2 * Real.sqrt 3) *
         dualConsensusDispersion X f g W α 1 x₀ 0) := by
  intro d X f g W α x₀
  have hinst : IsRegularOnlineInstance 2 X f g (2 * Real.sqrt 3) (Real.sqrt 3) (Real.sqrt 3) 1 :=
    regularOnlineInstance_finThree_witness.1
  have hW : IsNetworkConsensusMatrix ⊤ W (1 / 4) :=
    lazyCycleMatrixThree_isNetworkConsensusMatrix
  have hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin 3 ↦ jointActionSet X :=
    fun _ _ ↦ Metric.mem_closedBall_self zero_le_one
  have hg_val : ∀ t < 2, ∀ x ∈ jointActionSet X, ‖g t x‖ ≤ (1 : ℝ) := fun _ _ x hx ↦ by
    have hsq : ‖x‖ ^ 2 ≤ 3 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [X, dist_zero_right] using hx i : ‖x i‖ ≤ 1) 2).trans_eq (by simp)
    have hnn := sq_nonneg ‖x‖
    have hgn : ‖g 0 x‖ = |(1 / 2 : ℝ) * ‖x‖ ^ 2 - 1| := by
      rw [PiLp.norm_eq_of_L2]; simpa [g] using Real.sqrt_sq_eq_abs ((1 / 2 : ℝ) * ‖x‖ ^ 2 - 1)
    change ‖g 0 x‖ ≤ 1
    rw [hgn, abs_le]; constructor <;> linarith
  have hcnb : constraintNormBound 2 X g ≤ 1 := constraintNormBound_le zero_le_one hg_val
  have hcnb_sq : constraintNormBound 2 X g ^ 2 ≤ (1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (constraintNormBound_nonneg 2 X g) hcnb 2
  have hf_lip : LipschitzOnWith 1 (gradient (f 0)) (jointActionSet X) := by
    dsimp [f]; rw [gradient_norm_sq_half_eq_id]; exact LipschitzWith.id.lipschitzOnWith
  have hg_lip : ∀ k : Fin 1, LipschitzOnWith 1 (gradient (fun z ↦ g 0 z k)) (jointActionSet X) :=
    fun k ↦ by
      fin_cases k
      change LipschitzOnWith 1 (gradient (fun z : JointSpace d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - 1))
        (jointActionSet X)
      rw [gradient_norm_sq_half_sub_one_eq_id]; exact LipschitzWith.id.lipschitzOnWith
  have hdrift := lemma_drift_action (x_star := (0 : JointSpace d))
    (lam_star := (0 : EuclideanSpace ℝ (Fin 1)))
    (by decide : 0 < 3) hinst hW α hx₀ (by decide : 0 < 2)
    (by norm_num [α]) hf_lip hg_lip (fun _ ↦ Metric.mem_closedBall_self zero_le_one)
    (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  have hα0_nn : 0 ≤ α 0 / 2 := by norm_num [α]
  have hquad_le :
      (α 0 / 2) * (((3 : ℕ) : ℝ) *
          (Real.sqrt 3 + Real.sqrt (1 : ℕ) * 1 * Real.sqrt 3) ^ 2 +
            constraintNormBound 2 X g ^ 2) ≤
        (α 0 / 2) * (((3 : ℕ) : ℝ) *
          (Real.sqrt 3 + Real.sqrt (1 : ℕ) * 1 * Real.sqrt 3) ^ 2 + (1 : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hcnb_sq _) hα0_nn
  refine ⟨hcnb, norm_primal_consensus_recur hinst hW α hx₀ (by decide : 0 < 2),
    sum_primal_consensus_dispersion_le (by decide : 1 ≤ 2) hinst hW α 1 (fun _ _ ↦ rfl) hx₀, ?_⟩
  intro a lam_bar
  dsimp only [a, lam_bar]
  exact hdrift.trans (by linarith)

private noncomputable def twoAgentAvgMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))

private lemma posSemidef_twoAgentAvgMatrix : twoAgentAvgMatrix.PosSemidef := by
  have hHerm : twoAgentAvgMatrix.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoAgentAvgMatrix]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hquad : v ⬝ᵥ (twoAgentAvgMatrix *ᵥ v) = (1 / 2 : ℝ) * (v 0 + v 1) ^ 2 := by
    simp [twoAgentAvgMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [star_trivial, hquad]
  positivity

private lemma secondLargestEigenvalueMax_twoAgentAvgMatrix :
    Optimization.secondLargestEigenvalueMax twoAgentAvgMatrix
      posSemidef_twoAgentAvgMatrix.isHermitian = 0 := by
  have hPSD := posSemidef_twoAgentAvgMatrix
  refine le_antisymm ?_ (Optimization.secondLargestEigenvalueMax_nonneg hPSD)
  let hSh := hPSD.isHermitian
  rw [Optimization.secondLargestEigenvalueMax_def,
    dite_eq_left (by decide : 2 ≤ Fintype.card (Fin 2))]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  have htrace : ∑ k : Fin (Fintype.card (Fin 2)), hSh.eigenvalues₀ k = 1 := by
    have htr1 : Matrix.trace twoAgentAvgMatrix = 1 := by
      simp [twoAgentAvgMatrix, Matrix.trace]
    have hsum : ∑ i : Fin 2, hSh.eigenvalues i =
        ∑ k : Fin (Fintype.card (Fin 2)), hSh.eigenvalues₀ k :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    have htr2 := hSh.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr2
    rw [htr1, hsum] at htr2
    exact htr2.symm
  let k₀ : Fin (Fintype.card (Fin 2)) := ⟨0, Fintype.card_pos⟩
  let k₁ : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
  have hle_eig0 : 1 ≤ hSh.eigenvalues₀ k₀ := by
    let r : Fin 2 → ℝ := Matrix.consensusUnitVec (Fin 2)
    have hr_dot : r ⬝ᵥ r = 1 := Matrix.consensusUnitVec_dotProduct_self
    have hWr_dot : r ⬝ᵥ (twoAgentAvgMatrix *ᵥ r) = 1 := by
      have hWr : twoAgentAvgMatrix *ᵥ r = r := by
        ext i; fin_cases i <;>
          simp [twoAgentAvgMatrix, r, Matrix.mulVec, dotProduct, Matrix.consensusUnitVec_apply]
      rw [hWr, hr_dot]
    let U : Matrix (Fin 2) (Fin 2) ℝ := hSh.eigenvectorUnitary
    have hUs : (star U)ᵀ = U := by simp [U, Matrix.star_eq_conjTranspose]
    have hUs2 : Uᵀ = star U := by simp [U, Matrix.star_eq_conjTranspose]
    have hsum_c : ∑ i : Fin 2, ((star U *ᵥ r) i) ^ 2 = 1 := by
      have h1 : (star U *ᵥ r) ⬝ᵥ (star U *ᵥ r) = r ⬝ᵥ r := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs, Matrix.mulVec_mulVec,
          ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec]
      simpa [dotProduct, sq] using h1.trans hr_dot
    have hdot_spec : r ⬝ᵥ (twoAgentAvgMatrix *ᵥ r) =
        ∑ i : Fin 2, hSh.eigenvalues i * ((star U *ᵥ r) i) ^ 2 := by
      have hspec : twoAgentAvgMatrix = U * Matrix.diagonal hSh.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hSh.spectral_theorem
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs2]
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    have hbound : ∑ i : Fin 2, hSh.eigenvalues i * ((star U *ᵥ r) i) ^ 2 ≤
        hSh.eigenvalues₀ k₀ * ∑ i : Fin 2, ((star U *ᵥ r) i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hSh.eigenvalues₀_antitone (Fin.zero_le _)) (sq_nonneg _)
    rw [hsum_c, mul_one] at hbound; linarith
  have hsplit := Finset.add_sum_erase Finset.univ hSh.eigenvalues₀ (Finset.mem_univ k₀)
  have hsplit2 := Finset.add_sum_erase (Finset.univ.erase k₀) hSh.eigenvalues₀
    (Finset.mem_erase.mpr ⟨by simp [k₀, k₁, Fin.ext_iff], Finset.mem_univ k₁⟩)
  have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase k₀).erase k₁, hSh.eigenvalues₀ k :=
    Finset.sum_nonneg fun k _ ↦ by
      rw [show hSh.eigenvalues₀ k = hSh.eigenvalues (e k) by
        change hSh.eigenvalues₀ k = hSh.eigenvalues₀ (e.symm (e k)); rw [Equiv.symm_apply_apply]]
      exact hPSD.eigenvalues_nonneg _
  linarith

private lemma twoAgentAvgMatrix_isNetworkConsensusMatrix :
    IsNetworkConsensusMatrix (⊤ : SimpleGraph (Fin 2)) twoAgentAvgMatrix 0 := by
  have hds : twoAgentAvgMatrix ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [twoAgentAvgMatrix]
    · fin_cases i <;> simp [twoAgentAvgMatrix]
    · fin_cases j <;> simp [twoAgentAvgMatrix]
  exact ⟨SimpleGraph.connected_top, fun i j hij hadj ↦ (hadj hij).elim, hds,
    posSemidef_twoAgentAvgMatrix, secondLargestEigenvalueMax_twoAgentAvgMatrix.le, zero_lt_one⟩

/-- Strict-Slater 2-agent counterexample demonstrating that reversing the dual inner-product sign
to `⟪λ̄_t - λ*, g_t(a_t)⟫` (while omitting `-⟪λ̄_t, g_t(x*)⟫`) violates the one-step primal-dual
drift bound for every pair of constants `(K_c, C_E)` and all sufficiently large horizons `T` under
step size `α_t = T^{-1/2}`, strictly positive gradient and dual bounds `G_f = 1 > 0`,
`G_g = 1 > 0`, `Λ_max = 2 > 0`, `0`-Lipschitz gradients, and complete-graph uniform averaging
(`σ = 0 < 1`). -/
theorem exists_counterexample_lemma_drift_sign :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 2, Set (AgentSpace d i) := fun _ ↦ Metric.closedBall 0 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))
    let f : ℕ → JointSpace d → ℝ := fun _ _ ↦ 0
    let g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![(x 0 0 + x 1 0) / Real.sqrt 2]
    let x_star : JointSpace d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
    let x₀ : PiLp 2 fun _ : Fin 2 ↦ JointSpace d := Optimization.consensusReplicate x_star
    let lam_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
    (∀ T : ℕ, IsRegularOnlineInstance T X f g (2 * Real.sqrt 2) 1 1 2) ∧
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
    (∀ t : ℕ, LipschitzWith 0 (gradient (f t)) ∧
      LipschitzWith 0 (gradient (fun z ↦ g t z 0))) ∧
    IsNetworkConsensusMatrix (⊤ : SimpleGraph (Fin 2)) W 0 ∧
    (x₀ ∈ Optimization.productSet fun _ : Fin 2 ↦ jointActionSet X) ∧
    (x_star ∈ jointActionSet X ∧ ∀ t : ℕ, g t x_star 0 < 0) ∧
    lam_star ∈ Optimization.dualBox 1 2 ∧
    ∀ K_c C_E : ℝ, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      let α : ℕ → ℝ := fun _ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))
      let a₀ := dopbcActionSeq X f g W α 2 x₀ 0
      let x_bar₀ := Optimization.agentAvg (dopbcPrimalSeq X f g W α 2 x₀ 0)
      let x_bar₁ := Optimization.agentAvg (dopbcPrimalSeq X f g W α 2 x₀ 1)
      let lam_bar₀ := Optimization.agentAvg (dopbcDualSeq X f g W α 2 x₀ 0)
      let lam_bar₁ := Optimization.agentAvg (dopbcDualSeq X f g W α 2 x₀ 1)
      (¬ (f 0 a₀ - f 0 x_star + ⟪lam_bar₀ - lam_star, g 0 a₀⟫_ℝ ≤
        (1 / (2 * α 0)) * (‖x_bar₀ - x_star‖ ^ 2 - ‖x_bar₁ - x_star‖ ^ 2) +
          (1 / (2 * α 0)) * (‖lam_bar₀ - lam_star‖ ^ 2 - ‖lam_bar₁ - lam_star‖ ^ 2) +
          (α 0 / 2) * K_c + C_E * primalConsensusDispersion X f g W α 2 x₀ 0)) ∧
      (¬ (f 0 x_bar₀ - f 0 x_star + ⟪lam_bar₀ - lam_star, g 0 x_bar₀⟫_ℝ ≤
        (1 / (2 * α 0)) *
            (primalLyapunov X f g W α 2 x₀ x_star 0 -
              primalLyapunov X f g W α 2 x₀ x_star 1) +
          (1 / (2 * (2 : ℝ) * α 0)) *
            (dualLyapunov X f g W α 2 x₀ lam_star 0 -
              dualLyapunov X f g W α 2 x₀ lam_star 1) +
          (α 0 / 2) * K_c + C_E * primalConsensusDispersion X f g W α 2 x₀ 0)) := by
  intro d X W f g x_star x₀ lam_star
  have hX_ne : ∀ i, (X i).Nonempty := fun _ ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hX_cp : ∀ i, IsCompact (X i) := fun _ ↦ isCompact_closedBall 0 1
  have hX_cv : ∀ i, Convex ℝ (X i) := fun _ ↦ convex_closedBall 0 1
  have hnorm_le : ∀ x ∈ jointActionSet X, ‖x‖ ≤ Real.sqrt 2 := fun x hx ↦ by
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt zero_le_two]
      calc ∑ i : Fin 2, ‖x i‖ ^ 2
          ≤ ∑ _ : Fin 2, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
            (norm_nonneg _) (by simpa [X, dist_zero_right] using hx i : ‖x i‖ ≤ 1) 2
        _ = 2 := by simp
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)
  let u : JointSpace d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![(1 / Real.sqrt 2)]
  have hu_inner : ∀ z : JointSpace d, ⟪u, z⟫_ℝ = (z 0 0 + z 1 0) / Real.sqrt 2 := fun z ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, RCLike.inner_apply, conj_trivial, Matrix.cons_val_fin_one]
    ring
  have hg0_eq_lin : ∀ t : ℕ, (fun z : JointSpace d ↦ g t z 0) = fun z ↦ ⟪u, z⟫_ℝ := fun _ ↦ by
    ext z; exact (hu_inner z).symm
  have hgrad_f : ∀ t : ℕ, gradient (f t) = 0 := fun _ ↦ by
    ext x : 1; simp [f]
  have hgrad_g : ∀ t : ℕ, gradient (fun z : JointSpace d ↦ g t z 0) = fun _ ↦ u := fun t ↦ by
    ext x : 1
    rw [hg0_eq_lin t]
    exact (hasGradientAt_of_hasFDerivAt_innerSL_local (innerSL ℝ u).hasFDerivAt).gradient
  have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [u, PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Matrix.cons_val_fin_one, one_div, inv_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  have hinst : ∀ T : ℕ, IsRegularOnlineInstance T X f g (2 * Real.sqrt 2) 1 1 2 := fun T ↦ by
    refine ⟨hX_ne, hX_cp, hX_cv, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨zero_le_one, zero_le_one⟩, zero_le_two⟩
    · intro x hx y hy
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ Real.sqrt 2 + Real.sqrt 2 := add_le_add (hnorm_le x hx) (hnorm_le y hy)
        _ = 2 * Real.sqrt 2 := by ring
    · exact fun _ _ ↦ convexOn_const (0 : ℝ) (convex_jointActionSet hX_cv)
    · intro t _ k; fin_cases k
      change ConvexOn ℝ (jointActionSet X) (fun z ↦ g t z 0)
      rw [show (fun z ↦ g t z 0) = ⇑(innerₗ (JointSpace d) u) from
        funext fun z ↦ by rw [innerₗ_apply_apply]; exact (hu_inner z).symm]
      exact (innerₗ (JointSpace d) u).convexOn (convex_jointActionSet hX_cv)
    · exact fun _ _ _ _ ↦ differentiableAt_const (0 : ℝ)
    · intro t _ k z _; fin_cases k
      change DifferentiableAt ℝ (fun z ↦ g t z 0) z
      rw [hg0_eq_lin t]
      exact (innerSL ℝ u).differentiableAt
    · intro t _ z _; rw [hgrad_f t]; simp
    · intro t _ z _
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        hgrad_g t, hu_norm_sq, one_pow, le_rfl]
  have hlip : ∀ t : ℕ, LipschitzWith 0 (gradient (f t)) ∧
      LipschitzWith 0 (gradient (fun z ↦ g t z 0)) := fun t ↦ by
    rw [hgrad_f t, hgrad_g t]
    exact ⟨LipschitzWith.const 0, LipschitzWith.const u⟩
  have hW : IsNetworkConsensusMatrix (⊤ : SimpleGraph (Fin 2)) W 0 :=
    twoAgentAvgMatrix_isNetworkConsensusMatrix
  have hx_star_mem : x_star ∈ jointActionSet X := fun i ↦ by
    change x_star i ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simp [x_star]
  have hx₀_mem : x₀ ∈ Optimization.productSet fun _ : Fin 2 ↦ jointActionSet X :=
    fun _ ↦ hx_star_mem
  have hg_xstar : ∀ t : ℕ, g t x_star 0 = -Real.sqrt 2 := fun _ ↦ by
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp only [g, x_star, Matrix.cons_val_fin_one]
    rw [div_eq_iff hsq2]
    calc (-1 : ℝ) + -1 = -2 := by norm_num
      _ = -(Real.sqrt 2 * Real.sqrt 2) := by rw [Real.mul_self_sqrt zero_le_two]
      _ = -Real.sqrt 2 * Real.sqrt 2 := by ring
  have h_slater : ∀ t : ℕ, g t x_star 0 < 0 := fun t ↦ by
    rw [hg_xstar t]; linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hlam_star_mem : lam_star ∈ Optimization.dualBox 1 2 := fun k ↦ by
    fin_cases k; simp [lam_star]
  refine ⟨hinst, zero_lt_one, zero_lt_two, hlip, hW, hx₀_mem, ⟨hx_star_mem, h_slater⟩,
    hlam_star_mem, fun K_c C_E ↦ ?_⟩
  refine ⟨Nat.ceil (max K_c 0 ^ 2) + 1, by omega, fun T hT ↦ ?_⟩
  intro α a₀ x_bar₀ x_bar₁ lam_bar₀ lam_bar₁
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α 0 := Real.rpow_pos_of_pos hT_pos _
  have hxhat0 : dopbcConsensusPrimalSeq X f g W α 2 x₀ 0 = x₀ := by
    rw [dopbcConsensusPrimalSeq_def, dopbcPrimalSeq_zero, consensusPrimal_def]
    exact Optimization.kronIdMap_consensusReplicate_of_mem_doublyStochastic
      hW.doublyStochastic x_star
  have hlamhat0 : dopbcConsensusDualSeq X f g W α 2 x₀ 0 = 0 := by
    rw [dopbcConsensusDualSeq_def, dopbcDualSeq_zero, consensusDual_def, map_zero]
  have ha0 : a₀ = x_star := by
    dsimp only [a₀]; rw [dopbcActionSeq_def, hxhat0]; ext i k; rfl
  have hxbar0 : x_bar₀ = x_star := by
    dsimp only [x_bar₀, x₀]; rw [dopbcPrimalSeq_zero, Optimization.agentAvg_consensusReplicate]
  have hx1 : dopbcPrimalSeq X f g W α 2 x₀ 1 = x₀ := by
    ext i : 1
    rw [dopbcPrimalSeq_succ]; dsimp only
    rw [hxhat0, hlamhat0, PiLp.zero_apply]
    have hpg0 : primalPseudoGrad (f 0) (g 0) i (x₀ i) 0 = 0 := by
      rw [primalPseudoGrad_def]
      have hbg : Optimization.blockGradient (f 0) i (x₀ i) = 0 := by
        rw [Optimization.blockGradient_def, hgrad_f 0]; rfl
      rw [hbg, zero_add]
      simp
    rw [hpg0]
    change primalBeliefUpdate X (α 0) i x_star 0 = x_star
    rw [primalBeliefUpdate_eq_metricProj hX_ne (fun j ↦ (hX_cp j).isClosed) hX_cv hx_star_mem,
      Optimization.blockSingle_zero, smul_zero, sub_zero]
    exact Optimization.metricProj_eq_self hx_star_mem
  have hxbar1 : x_bar₁ = x_star := by
    dsimp only [x_bar₁]; rw [hx1, Optimization.agentAvg_consensusReplicate]
  have hlam1 : dopbcDualSeq X f g W α 2 x₀ 1 = 0 := by
    ext i k; fin_cases k
    change (dopbcDualSeq X f g W α 2 x₀ 1 i) 0 = 0
    rw [dopbcDualSeq_succ]; dsimp only
    rw [hxhat0, hlamhat0, PiLp.zero_apply, dualBeliefUpdate_apply zero_le_two,
      PiLp.zero_apply, zero_add, Optimization.consensusReplicate_apply, hg_xstar 0]
    have hnonpos : α 0 * (-Real.sqrt 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα_pos.le (by linarith [Real.sqrt_nonneg 2])
    rw [min_eq_left (by linarith), max_eq_right hnonpos]
  have hlambar0 : lam_bar₀ = 0 := by
    dsimp only [lam_bar₀]; rw [dopbcDualSeq_zero, Optimization.agentAvg_zero]
  have hlambar1 : lam_bar₁ = 0 := by
    dsimp only [lam_bar₁]; rw [hlam1, Optimization.agentAvg_zero]
  have hdisp0 : primalConsensusDispersion X f g W α 2 x₀ 0 = 0 := by
    rw [primalConsensusDispersion_def, dopbcPrimalSeq_zero]
    exact Optimization.consensusDispersion_consensusReplicate x_star
  have hplyap : primalLyapunov X f g W α 2 x₀ x_star 0 =
      primalLyapunov X f g W α 2 x₀ x_star 1 := by
    rw [primalLyapunov_def, primalLyapunov_def, dopbcPrimalSeq_zero, hx1]
  have hdlyap : dualLyapunov X f g W α 2 x₀ lam_star 0 =
      dualLyapunov X f g W α 2 x₀ lam_star 1 := by
    rw [dualLyapunov_def, dualLyapunov_def, dopbcDualSeq_zero, hlam1]
  have hlhs_val : ⟪(0 : EuclideanSpace ℝ (Fin 1)) - lam_star, g 0 x_star⟫_ℝ =
      2 * Real.sqrt 2 := by
    rw [zero_sub, inner_neg_left, PiLp.inner_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      RCLike.inner_apply, conj_trivial, lam_star, Matrix.cons_val_fin_one, hg_xstar 0]
    ring
  have hrhs_lt : (α 0 / 2) * K_c < 2 * Real.sqrt 2 := by
    have hα_inv : α 0 = (Real.sqrt T)⁻¹ := by
      dsimp [α]; rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]
    have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hKc_lt_sqT : K_c < Real.sqrt T := by
      have hceil : max K_c 0 ^ 2 ≤ (Nat.ceil (max K_c 0 ^ 2) : ℝ) := Nat.le_ceil _
      have hT_gt : max K_c 0 ^ 2 < (T : ℝ) := by
        have hcast : (Nat.ceil (max K_c 0 ^ 2) : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hT
        linarith
      have hmax_lt : max K_c 0 < Real.sqrt T := by
        by_contra hge; push Not at hge
        have hsq_le : (T : ℝ) ≤ max K_c 0 ^ 2 := by
          calc (T : ℝ) = Real.sqrt T ^ 2 := (Real.sq_sqrt hT_pos.le).symm
            _ ≤ max K_c 0 ^ 2 := pow_le_pow_left₀ hsqT_pos.le hge 2
        linarith
      exact (le_max_left K_c 0).trans_lt hmax_lt
    have hprod_lt : α 0 * K_c < 1 := by
      rw [hα_inv]
      calc (Real.sqrt T)⁻¹ * K_c < (Real.sqrt T)⁻¹ * Real.sqrt T :=
            mul_lt_mul_of_pos_left hKc_lt_sqT (inv_pos.mpr hsqT_pos)
        _ = 1 := inv_mul_cancel₀ hsqT_pos.ne'
    have h1_lt_sq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  constructor <;> intro hle
  · rw [ha0, hxbar0, hxbar1, hlambar0, hlambar1, hdisp0, hlhs_val] at hle
    simp only [f, sub_self, zero_add, mul_zero, add_zero] at hle
    linarith
  · rw [hxbar0, hlambar0, hplyap, hdlyap, hdisp0, hlhs_val] at hle
    simp only [f, sub_self, zero_add, mul_zero, add_zero] at hle
    linarith

end Witnesses
end Papers.arxiv_2602_10452
