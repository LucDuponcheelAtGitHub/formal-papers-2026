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

public import Papers.arxiv_2602_10452.ConsensusAndDrift

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulative Constraint Violation, Static Regret, and Belief-Consensus Decoupling

Formalization under standard Lean axioms of the main finite-horizon performance theorems and
global-belief consensus decoupling guarantees for the Distributed Online Primal-Dual with Belief
Consensus (DOPBC) algorithm from Zhaoye Pan, Haozhe Lei, Fan Zuo, Zilin Bian, and Tao Li,
*Distributed Online Convex Optimization with Nonseparable Costs and Constraints*
(`arXiv:2602.10452v2`):

1. **Cumulative constraint violation bounds (Theorem 1)**: finite-horizon signed constraint sum
   bounds `thm_violation_agentAvg` (at the network primal average), `thm_violation_action` (at
   the executed joint action `dopbcActionSeq`), `thm_violation_common_init`, `thm_violation_sqrt`
   at `c = 1 / 2`, `thm_violation_cumConstraintViolation_of_nonneg` when executed constraint values
   are nonnegative, and `thm_violation_pos_signedSum_action` (holding under
   `IsRegularOnlineInstance` without gradient smoothness).
2. **Static regret bounds (Theorem 2)**: uniform constraint-norm bound existence
   `exists_constraint_norm_bound_of_regular`, canonical power-law static regret bound
   `thm_static_regret` in terms of `constraintNormBound T X g` under explicit domain-local
   gradient Lipschitz smoothness `(L_f, L_g)` on `jointActionSet X`, upper-bound specialization
   `thm_static_regret_of_bound`, `c = 1 / 2` common-initialization rate `thm_static_regret_sqrt`,
   and optimal-comparator existence bounds `thm_static_regret_optimal` and
   `thm_static_regret_optimal_sqrt`.
3. **Global-belief consensus decoupling (Proposition 1)**: decoupled one-step belief-consensus
   recursion `belief_consensus_decoupled_recur`, arbitrary nonnegative step-size cumulative `ℓ²`
   and `ℓ¹` dispersion bounds `sum_belief_consensus_le_of_stepsize`, simultaneous `O(√T)`
   dispersion/regret/violation rates `belief_consensus_simultaneous_sqrt_rates`, coordinatewise
   separable-constraint specializations `separable_constraint_signedSum_le` and
   `separable_constraint_total_signedSum_le`, and coupled sum separable-constraint specialization
   `coupled_separable_constraint_signedSum_le`.
4. **Intended-domain witness**: `regret_and_violation_finThree_witness` exercising Theorem 1,
   Theorem 2 (including optimal-comparator existence), and Proposition 1 on
   `Optimization.lazyCycleMatrixThree` and the coupled quadratic online instance.

## Main declarations

- `Papers.arxiv_2602_10452.thm_violation_agentAvg`
- `Papers.arxiv_2602_10452.thm_violation_action`
- `Papers.arxiv_2602_10452.thm_violation_sqrt`
- `Papers.arxiv_2602_10452.thm_violation_pos_signedSum_action`
- `Papers.arxiv_2602_10452.exists_constraint_norm_bound_of_regular`
- `Papers.arxiv_2602_10452.thm_static_regret`
- `Papers.arxiv_2602_10452.thm_static_regret_of_bound`
- `Papers.arxiv_2602_10452.thm_static_regret_sqrt`
- `Papers.arxiv_2602_10452.thm_static_regret_optimal`
- `Papers.arxiv_2602_10452.thm_static_regret_optimal_sqrt`
- `Papers.arxiv_2602_10452.belief_consensus_decoupled_recur`
- `Papers.arxiv_2602_10452.sum_belief_consensus_le_of_stepsize`
- `Papers.arxiv_2602_10452.belief_consensus_simultaneous_sqrt_rates`
- `Papers.arxiv_2602_10452.separable_constraint_signedSum_le`
- `Papers.arxiv_2602_10452.separable_constraint_total_signedSum_le`
- `Papers.arxiv_2602_10452.coupled_separable_constraint_signedSum_le`
- `Papers.arxiv_2602_10452.regret_and_violation_finThree_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.10452v2`), Section 3.2,
Theorem 1, Theorem 2, Proposition 1, and Appendix C.

## Formalization Notes

1. **Unclipped dual updates and signed vs. positive-part constraint violation in Theorem 1**:
   As demonstrated by `errata_thm1_dual_clipping_linear_ccv` and
   `errata_thm1_unclipped_oscillation_linear_ccv` in `ViolationAndPropErrata.lean`, box projection
   clipping at `Λ_max` or dual-primal oscillation can cause `cumConstraintViolation`
   (`∑_t max (g_t(a_t)_k) 0`) to grow linearly `Ω(T)`. Here `thm_violation_agentAvg`,
   `thm_violation_action`, and `thm_violation_sqrt` assume the unclipped dual condition
   `λ̂_{i,t,k} + α_t g_t(x̂_{i,t})_k ≤ Λ_max` and bound `signedConstraintSum`
   (`∑_t g_t(a_t)_k`), matching `cumConstraintViolation` when `0 ≤ g_t(a_t)_k`.
2. **Agent factor `N` on `D²` and explicit `L_f, L_g` constants in Theorem 2**:
   As demonstrated by `errata_lemma2_and_thm2_missing_agent_factor` in
   `ErrataCounterexamples.lean`, summing the `N` agents' initial primal Lyapunov terms
   `‖x_{i,0} - x*‖² ≤ D²` yields `N * D²` rather than `D²`, and the consensus-dispersion error
   depends explicitly on gradient Lipschitz smoothness constants `L_f, L_g` and
   `constraintNormBound T X g`. Starting from `λ_{i,0} = 0` and comparing against `λ* = 0` makes
   the dual Lyapunov telescoping sum nonpositive.
3. **From `ℓ²` to `ℓ¹` dispersion in Proposition 1**:
   As demonstrated by `errata_prop1_l1_dispersion_contraction` in `ViolationAndPropErrata.lean`,
   mean `ℓ¹` dispersion does not contract by `σ` in a single mixing step for `N ≥ 4`.
   `sum_belief_consensus_le_of_stepsize` establishes the cumulative `ℓ¹` dispersion bound
   rigorously via Cauchy–Schwarz from the `ℓ²` spectral contraction recursion.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2602_10452

/-! ### 1. Shared Convexity, Dispersion, and Averaging Helpers -/

section Helpers

private lemma agentAvg_mem_jointActionSet' {N : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} (hX : ∀ i, Convex ℝ (X i))
    {x : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx : x ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) :
    Optimization.agentAvg x ∈ jointActionSet X := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Optimization.agentAvg_def, Fintype.card_fin, Finset.smul_sum]
  exact (convex_jointActionSet hX).sum_mem (fun _ _ ↦ by positivity) (by simp [hNpos.ne'])
    (fun i _ ↦ hx i)

private lemma sum_norm_sub_agentAvg_le' {N : ℕ} {E : Type*}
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

private lemma one_div_nat_mul_sqrt_le_one {N : ℕ} (hN : 0 < N) :
    (1 / (N : ℝ)) * Real.sqrt N ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : Real.sqrt N ≤ N :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (Nat.cast_nonneg N)]; nlinarith) (Nat.cast_nonneg N)
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (one_div_mul_cancel hNpos.ne')

private lemma abs_constraint_coord_sub_le {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {t : ℕ} (ht : t < T) (k : Fin m) {x y : JointSpace d}
    (hx : x ∈ jointActionSet X) (hy : y ∈ jointActionSet X) :
    |g t x k - g t y k| ≤ G_g * ‖x - y‖ := by
  have h1 : g t x k - g t y k ≤ G_g * ‖x - y‖ := by
    have hc := Optimization.add_inner_gradient_sub_le_of_convexOn
      (hinst.constraint_convex t ht k) hx hy (hinst.constraint_diff t ht k x hx)
    have hneg : ⟪gradient (fun z ↦ g t z k) x, y - x⟫_ℝ =
        -⟪gradient (fun z ↦ g t z k) x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hi := real_inner_le_norm (gradient (fun z ↦ g t z k) x) (x - y)
    have hgrad : ‖gradient (fun z ↦ g t z k) x‖ ≤ G_g := by
      have h0 : ‖gradient (fun z ↦ g t z k) x‖ ^ 2 ≤ G_g ^ 2 := by
        have hle := Finset.single_le_sum
          (f := fun k' : Fin m ↦ ‖gradient (fun z ↦ g t z k') x‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        exact hle.trans (hinst.constraint_jac_bound t ht x hx)
      exact le_of_sq_le_sq h0 hinst.grad_bounds_nonneg.2
    have hmul := mul_le_mul_of_nonneg_right hgrad (norm_nonneg (x - y))
    linarith
  have h2 : g t y k - g t x k ≤ G_g * ‖x - y‖ := by
    have hc := Optimization.add_inner_gradient_sub_le_of_convexOn
      (hinst.constraint_convex t ht k) hy hx (hinst.constraint_diff t ht k y hy)
    have hneg : ⟪gradient (fun z ↦ g t z k) y, x - y⟫_ℝ =
        -⟪gradient (fun z ↦ g t z k) y, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hi := real_inner_le_norm (gradient (fun z ↦ g t z k) y) (y - x)
    have hgrad : ‖gradient (fun z ↦ g t z k) y‖ ≤ G_g := by
      have h0 : ‖gradient (fun z ↦ g t z k) y‖ ^ 2 ≤ G_g ^ 2 := by
        have hle := Finset.single_le_sum
          (f := fun k' : Fin m ↦ ‖gradient (fun z ↦ g t z k') y‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        exact hle.trans (hinst.constraint_jac_bound t ht y hy)
      exact le_of_sq_le_sq h0 hinst.grad_bounds_nonneg.2
    have hmul := mul_le_mul_of_nonneg_right hgrad (norm_nonneg (y - x))
    rw [norm_sub_rev] at hmul hi
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma primalConsensusDispersion_eq_zero_of_consensusReplicate {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x_init : JointSpace d) :
    primalConsensusDispersion X f g W α Λ_max (Optimization.consensusReplicate x_init) 0 = 0 := by
  rw [primalConsensusDispersion_def, dopbcPrimalSeq_zero,
    Optimization.consensusDispersion_consensusReplicate]

end Helpers

/-! ### 2. Cumulative Constraint Violation Bounds (Theorem 1) -/

section CumulativeViolation

private lemma unclipped_avg_constraint_sum_le {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T)
    {d : Fin N → ℕ} {X : ∀ i : Fin N, Set (AgentSpace d i)}
    {f : ℕ → JointSpace d → ℝ} {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (k : Fin m)
    (hunclip : ∀ t < T, ∀ i : Fin N,
      dopbcConsensusDualSeq X f g W α Λ_max x₀ t i k +
        α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k ≤ Λ_max) :
    ∑ t ∈ Finset.range T,
        (1 / (N : ℝ)) * ∑ i : Fin N,
          g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k ≤
      Λ_max * (T : ℝ) ^ c := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hα_pos : 0 < (T : ℝ) ^ (-c) := Real.rpow_pos_of_pos hTpos (-c)
  have hbase := Optimization.sum_le_div_alpha_of_unclipped_dualBox_fin hN
    hinst.dual_bound_nonneg hα_pos T
    (fun i t ↦ dopbcDualSeq X f g W α Λ_max x₀ t i)
    (fun i t ↦ dopbcConsensusDualSeq X f g W α Λ_max x₀ t i)
    (fun i t ↦ dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)
    g k
    (fun i ↦ by simp)
    (fun t ht i ↦ by rw [dopbcDualSeq_succ, ← hα t ht]; rfl)
    (fun t ht ↦ by
      have hsum := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v k)
        (Optimization.sum_kronIdMap_of_mem_doublyStochastic hW.doublyStochastic
          (dopbcDualSeq X f g W α Λ_max x₀ t))
      simpa [dopbcConsensusDualSeq_def, WithLp.ofLp_sum, Finset.sum_apply] using hsum)
    (fun t ht i ↦ by rw [← hα t ht]; exact hunclip t ht i)
  rwa [Optimization.div_tpow_neg_eq] at hbase

/-- Under `0 < N`, `1 ≤ T`, `IsRegularOnlineInstance`, `IsNetworkConsensusMatrix`, power-law step
size `α t = (T : ℝ) ^ (-c)`, and the unclipped dual condition
`λ̂_{i,t,k} + α_t g_t(x̂_{i,t})_k ≤ Λ_max`, the cumulative signed constraint sum at the network
primal average `x̄_t = agentAvg (dopbcPrimalSeq ... t)` grows as `O(T^c + T^{1 - c})`. -/
theorem thm_violation_agentAvg {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) (k : Fin m)
    (hunclip : ∀ t < T, ∀ i : Fin N,
      dopbcConsensusDualSeq X f g W α Λ_max x₀ t i k +
        α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k ≤ Λ_max) :
    ∑ t ∈ Finset.range T,
        g t (Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)) k ≤
      Λ_max * (T : ℝ) ^ c +
        G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
        (G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) *
          (T : ℝ) ^ (1 - c) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hWds := hW.doublyStochastic
  have hstep : ∀ t ∈ Finset.range T,
      g t (Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)) k ≤
        (1 / (N : ℝ)) * ∑ i : Fin N,
          g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k +
        G_g * primalConsensusDispersion X f g W α Λ_max x₀ t := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    let x := dopbcPrimalSeq X f g W α Λ_max x₀ t
    let xhat := dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t
    let x_bar := Optimization.agentAvg x
    have hx_mem := dopbcPrimalSeq_mem hinst.action_nonempty
      (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
    have hxhat_mem := dopbcConsensusPrimalSeq_mem hinst.action_nonempty
      (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
    have hxbar_mem := agentAvg_mem_jointActionSet' hN hinst.action_convex hx_mem
    have hxhat_avg := dopbcConsensusPrimalSeq_agentAvg X f g hWds α Λ_max x₀ t
    have hsplit : g t x_bar k - (1 / (N : ℝ)) * ∑ i : Fin N, g t (xhat i) k =
        (1 / (N : ℝ)) * ∑ i : Fin N, (g t x_bar k - g t (xhat i) k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, one_div_mul_cancel hNpos.ne', one_mul]
    have hpt : ∑ i : Fin N, (g t x_bar k - g t (xhat i) k) ≤
        G_g * ∑ i : Fin N, ‖x_bar - xhat i‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans (abs_constraint_coord_sub_le hinst ht k hxbar_mem (hxhat_mem i))
    have hxhat_sum : ∑ i : Fin N, ‖x_bar - xhat i‖ ≤
        Real.sqrt N * primalConsensusDispersion X f g W α Λ_max x₀ t := by
      rw [show ∑ i : Fin N, ‖x_bar - xhat i‖ =
          ∑ i : Fin N, ‖xhat i - Optimization.agentAvg xhat‖ from
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [x_bar, xhat]; rw [hxhat_avg, norm_sub_rev]]
      exact (sum_norm_sub_agentAvg_le' xhat).trans (mul_le_mul_of_nonneg_left
        (Optimization.consensusDispersion_kronIdMap_le_of_doublyStochastic hWds x)
        (Real.sqrt_nonneg N))
    have havg_le : (1 / (N : ℝ)) * ∑ i : Fin N, ‖x_bar - xhat i‖ ≤
        primalConsensusDispersion X f g W α Λ_max x₀ t := by
      have hm1 := mul_le_mul_of_nonneg_left hxhat_sum (by positivity : 0 ≤ 1 / (N : ℝ))
      have hm2 := mul_le_mul_of_nonneg_right (one_div_nat_mul_sqrt_le_one hN)
        (primalConsensusDispersion_nonneg X f g W α Λ_max x₀ t)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ 1 / (N : ℝ))
    have hdisp := mul_le_mul_of_nonneg_left havg_le hinst.grad_bounds_nonneg.2
    linarith
  have hsum_step : ∑ t ∈ Finset.range T,
        g t (Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)) k ≤
      (∑ t ∈ Finset.range T,
        (1 / (N : ℝ)) * ∑ i : Fin N,
          g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k) +
      G_g * ∑ t ∈ Finset.range T, primalConsensusDispersion X f g W α Λ_max x₀ t := by
    calc ∑ t ∈ Finset.range T,
          g t (Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)) k
        ≤ ∑ t ∈ Finset.range T,
            ((1 / (N : ℝ)) * ∑ i : Fin N,
              g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k +
            G_g * primalConsensusDispersion X f g W α Λ_max x₀ t) :=
          Finset.sum_le_sum hstep
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hunclip_sum := unclipped_avg_constraint_sum_le hN hT hinst hW α c hα k hunclip
  have hdisp_sum := mul_le_mul_of_nonneg_left
    (sum_primal_consensus_dispersion_le hT hinst hW α c hα hx₀) hinst.grad_bounds_nonneg.2
  have hdisp_rhs :
      G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
        (Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) * (T : ℝ) ^ (1 - c)) =
      G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
        (G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
    ring
  rw [hdisp_rhs] at hdisp_sum
  linarith

/-- Under the hypotheses of `thm_violation_agentAvg`, the cumulative signed constraint sum
`signedConstraintSum` of the executed joint action sequence `dopbcActionSeq` satisfies
`signedConstraintSum ... k ≤ Λ_max * T^c + 2 G_g δ_{x,0} / (1 - σ) +`
`(2 G_g √N G_d / (1 - σ)) T^{1 - c}`. -/
theorem thm_violation_action {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) (k : Fin m)
    (hunclip : ∀ t < T, ∀ i : Fin N,
      dopbcConsensusDualSeq X f g W α Λ_max x₀ t i k +
        α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k ≤ Λ_max) :
    signedConstraintSum (fun s : Fin T ↦ g s.val)
        (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) k ≤
      Λ_max * (T : ℝ) ^ c +
        2 * G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
        (2 * G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) *
          (T : ℝ) ^ (1 - c) := by
  have hWds := hW.doublyStochastic
  have hact_diff : ∀ t ∈ Finset.range T,
      g t (dopbcActionSeq X f g W α Λ_max x₀ t) k ≤
        g t (Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)) k +
        G_g * primalConsensusDispersion X f g W α Λ_max x₀ t := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    let x := dopbcPrimalSeq X f g W α Λ_max x₀ t
    let xhat := dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t
    let x_bar := Optimization.agentAvg x
    let a := dopbcActionSeq X f g W α Λ_max x₀ t
    have hx_mem := dopbcPrimalSeq_mem hinst.action_nonempty
      (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
    have ha_mem := dopbcActionSeq_mem hinst.action_nonempty
      (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex f g hWds α Λ_max hx₀ t
    have hxbar_mem := agentAvg_mem_jointActionSet' hN hinst.action_convex hx_mem
    have ha_dist : ‖a - x_bar‖ ≤ primalConsensusDispersion X f g W α Λ_max x₀ t := by
      dsimp only [a, x_bar, xhat]
      rw [← dopbcConsensusPrimalSeq_agentAvg X f g hWds α Λ_max x₀ t]
      exact (norm_executedJointAction_sub_agentAvg_le xhat).trans
        (Optimization.consensusDispersion_kronIdMap_le_of_doublyStochastic hWds x)
    have hg_diff : g t a k - g t x_bar k ≤
        G_g * primalConsensusDispersion X f g W α Λ_max x₀ t :=
      (le_abs_self _).trans ((abs_constraint_coord_sub_le hinst ht k ha_mem hxbar_mem).trans
        (mul_le_mul_of_nonneg_left ha_dist hinst.grad_bounds_nonneg.2))
    linarith
  have hsum_act :
      signedConstraintSum (fun s : Fin T ↦ g s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) k ≤
        (∑ t ∈ Finset.range T,
          g t (Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)) k) +
        G_g * ∑ t ∈ Finset.range T, primalConsensusDispersion X f g W α Λ_max x₀ t := by
    rw [signedConstraintSum_def, Fin.sum_univ_eq_sum_range
      (fun t ↦ g t (dopbcActionSeq X f g W α Λ_max x₀ t) k) T]
    calc ∑ t ∈ Finset.range T, g t (dopbcActionSeq X f g W α Λ_max x₀ t) k
        ≤ ∑ t ∈ Finset.range T,
            (g t (Optimization.agentAvg (dopbcPrimalSeq X f g W α Λ_max x₀ t)) k +
              G_g * primalConsensusDispersion X f g W α Λ_max x₀ t) :=
          Finset.sum_le_sum hact_diff
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have havg := thm_violation_agentAvg hN hT hinst hW α c hα hx₀ k hunclip
  have hdisp_sum := mul_le_mul_of_nonneg_left
    (sum_primal_consensus_dispersion_le hT hinst hW α c hα hx₀) hinst.grad_bounds_nonneg.2
  have hdisp_rhs :
      G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
        (Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) * (T : ℝ) ^ (1 - c)) =
      G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
        (G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
    ring
  rw [hdisp_rhs] at hdisp_sum
  have hcomb :
      signedConstraintSum (fun s : Fin T ↦ g s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) k ≤
        Λ_max * (T : ℝ) ^ c +
          2 * (G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ))) +
          2 * ((G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) *
            (T : ℝ) ^ (1 - c)) := by
    linarith
  exact hcomb.trans_eq (by ring)

/-- Common-initialization specialization of `thm_violation_action` for
`x₀ = Optimization.consensusReplicate x_init`, eliminating the initial dispersion term. -/
theorem thm_violation_common_init {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x_init : JointSpace d}
    (hx_init : x_init ∈ jointActionSet X) (k : Fin m)
    (hunclip : ∀ t < T, ∀ i : Fin N,
      dopbcConsensusDualSeq X f g W α Λ_max (Optimization.consensusReplicate x_init) t i k +
        α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max
          (Optimization.consensusReplicate x_init) t i) k ≤ Λ_max) :
    signedConstraintSum (fun s : Fin T ↦ g s.val)
        (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max
          (Optimization.consensusReplicate x_init) s.val) k ≤
      Λ_max * (T : ℝ) ^ c +
        (2 * G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) *
          (T : ℝ) ^ (1 - c) := by
  have hbase := thm_violation_action hN hT hinst hW α c hα
    (fun _ ↦ hx_init) k hunclip
  rwa [primalConsensusDispersion_eq_zero_of_consensusReplicate, zero_div, mul_zero, add_zero]
    at hbase

/-- Square-root horizon specialization (`c = 1 / 2`) of `thm_violation_common_init`, yielding
`O(√T)` cumulative signed constraint sum. -/
theorem thm_violation_sqrt {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-(1 / 2 : ℝ))) {x_init : JointSpace d}
    (hx_init : x_init ∈ jointActionSet X) (k : Fin m)
    (hunclip : ∀ t < T, ∀ i : Fin N,
      dopbcConsensusDualSeq X f g W α Λ_max (Optimization.consensusReplicate x_init) t i k +
        α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max
          (Optimization.consensusReplicate x_init) t i) k ≤ Λ_max) :
    signedConstraintSum (fun s : Fin T ↦ g s.val)
        (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max
          (Optimization.consensusReplicate x_init) s.val) k ≤
      (Λ_max + 2 * G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) *
        (T : ℝ) ^ (1 / 2 : ℝ) := by
  have hbase := thm_violation_common_init hN hT hinst hW α (1 / 2) hα hx_init k hunclip
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← add_mul] at hbase
  exact hbase

/-- When executed constraint values are nonnegative (`0 ≤ g t (a t) k` for all `t < T`),
`cumConstraintViolation` coincides with `signedConstraintSum` and obeys the same
`O(T^c + T^{1 - c})` bound. -/
theorem thm_violation_cumConstraintViolation_of_nonneg {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T)
    {d : Fin N → ℕ} {X : ∀ i : Fin N, Set (AgentSpace d i)}
    {f : ℕ → JointSpace d → ℝ} {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) (k : Fin m)
    (hunclip : ∀ t < T, ∀ i : Fin N,
      dopbcConsensusDualSeq X f g W α Λ_max x₀ t i k +
        α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k ≤ Λ_max)
    (hnonneg : ∀ t < T, 0 ≤ g t (dopbcActionSeq X f g W α Λ_max x₀ t) k) :
    cumConstraintViolation (fun s : Fin T ↦ g s.val)
        (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) k ≤
      Λ_max * (T : ℝ) ^ c +
        2 * G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
        (2 * G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) *
          (T : ℝ) ^ (1 - c) := by
  have heq :
      cumConstraintViolation (fun s : Fin T ↦ g s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) k =
        signedConstraintSum (fun s : Fin T ↦ g s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) k :=
    Finset.sum_congr rfl fun s _ ↦ max_eq_left (hnonneg s.val s.isLt)
  rw [heq]
  exact thm_violation_action hN hT hinst hW α c hα hx₀ k hunclip

/-- Positive-part cumulative signed constraint sum `max (signedConstraintSum ...) 0` bound under
the hypotheses of `thm_violation_action` (since the right-hand side is nonnegative). -/
theorem thm_violation_pos_signedSum_action {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T)
    {d : Fin N → ℕ} {X : ∀ i : Fin N, Set (AgentSpace d i)}
    {f : ℕ → JointSpace d → ℝ} {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) (k : Fin m)
    (hunclip : ∀ t < T, ∀ i : Fin N,
      dopbcConsensusDualSeq X f g W α Λ_max x₀ t i k +
        α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k ≤ Λ_max) :
    max (signedConstraintSum (fun s : Fin T ↦ g s.val)
        (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) k) 0 ≤
      Λ_max * (T : ℝ) ^ c +
        2 * G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
        (2 * G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) *
          (T : ℝ) ^ (1 - c) := by
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hW.spectral_gap_lt_one
  have hrhs_nn : 0 ≤ Λ_max * (T : ℝ) ^ c +
      2 * G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
      (2 * G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) *
        (T : ℝ) ^ (1 - c) := by
    have h1 : 0 ≤ Λ_max * (T : ℝ) ^ c :=
      mul_nonneg hinst.dual_bound_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    have h2 : 0 ≤ 2 * G_g * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) :=
      mul_nonneg (mul_nonneg zero_le_two hinst.grad_bounds_nonneg.2)
        (div_nonneg (primalConsensusDispersion_nonneg X f g W α Λ_max x₀ 0) h1mσ.le)
    have hGd : 0 ≤ G_f + Real.sqrt m * Λ_max * G_g :=
      add_nonneg hinst.grad_bounds_nonneg.1 (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m)
        hinst.dual_bound_nonneg) hinst.grad_bounds_nonneg.2)
    have h3 : 0 ≤ (2 * G_g * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) *
        (T : ℝ) ^ (1 - c) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        hinst.grad_bounds_nonneg.2) (Real.sqrt_nonneg N)) hGd) h1mσ.le)
        (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    linarith
  exact max_le (thm_violation_action hN hT hinst hW α c hα hx₀ k hunclip) hrhs_nn

end CumulativeViolation

/-! ### 3. Static Regret Bounds (Theorem 2) -/

section StaticRegret

/-- Existence of a uniform nonnegative constraint-norm bound on `jointActionSet X` over `t < T`
for any regular online instance, witnessed by `constraintNormBound T X g`. -/
theorem exists_constraint_norm_bound_of_regular {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max) :
    ∃ G_val : ℝ, 0 ≤ G_val ∧ ∀ t < T, ∀ x ∈ jointActionSet X, ‖g t x‖ ≤ G_val :=
  ⟨constraintNormBound T X g, constraintNormBound_nonneg T X g,
    fun _ ht _ hx ↦ norm_constraint_le_constraintNormBound hinst ht hx⟩

/-- Explicit finite-horizon `O(T^c + T^{1 - c})` static regret upper bound formula. -/
noncomputable abbrev staticRegretBound (N T : ℕ) (D G_d G_val G_g σ δ₀ c K_c : ℝ) : ℝ :=
  ((N : ℝ) * D ^ 2 / 2) * (T : ℝ) ^ c +
    (((N : ℝ) * G_d ^ 2 + G_val ^ 2) / 2) * (T : ℝ) ^ (1 - c) +
    K_c * (δ₀ / (1 - σ)) +
    (K_c * Real.sqrt N * G_d / (1 - σ) + (N : ℝ) * G_g * G_val * D / (1 - σ)) *
      (T : ℝ) ^ (1 - c)

/-- Under `0 < N`, `1 ≤ T`, `IsRegularOnlineInstance`, `IsNetworkConsensusMatrix`, power-law step
size `α t = (T : ℝ) ^ (-c)`, gradient Lipschitz smoothness `(L_f, L_g)` of `f t` and `g t · k` over
`t < T`, and any feasible comparator `x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val)`,
the static regret of `dopbcActionSeq` grows as `O(T^c + T^{1 - c})` in terms of
`constraintNormBound T X g`. -/
theorem thm_static_regret {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {L_f L_g : ℝ≥0}
    (hf_lip : ∀ t < T, LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ t < T, ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k))
      (jointActionSet X))
    {x_star : JointSpace d}
    (hx_star : x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val)) :
    let G_val := constraintNormBound T X g
    let G_d := G_f + Real.sqrt m * Λ_max * G_g
    let K_c := 2 * G_f + Real.sqrt N * (L_f : ℝ) * D +
      Real.sqrt m * Λ_max * ((2 + 2 * Real.sqrt 2) * G_g +
        Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)
    staticRegret (fun s : Fin T ↦ f s.val)
        (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) x_star ≤
      ((N : ℝ) * D ^ 2 / 2) * (T : ℝ) ^ c +
        (((N : ℝ) * G_d ^ 2 + G_val ^ 2) / 2) * (T : ℝ) ^ (1 - c) +
        K_c * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
        (K_c * Real.sqrt N * G_d / (1 - σ) + (N : ℝ) * G_g * G_val * D / (1 - σ)) *
          (T : ℝ) ^ (1 - c) := by
  intro G_val G_d K_c
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlam0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ Optimization.dualBox m Λ_max :=
    fun _ ↦ ⟨le_rfl, hinst.dual_bound_nonneg⟩
  have hdrift : ∀ t ∈ Finset.range T,
      f t (dopbcActionSeq X f g W α Λ_max x₀ t) - f t x_star ≤
        ((T : ℝ) ^ c / 2) *
          (primalLyapunov X f g W α Λ_max x₀ x_star t -
            primalLyapunov X f g W α Λ_max x₀ x_star (t + 1)) +
        ((T : ℝ) ^ c / (2 * (N : ℝ))) *
          (dualLyapunov X f g W α Λ_max x₀ 0 t -
            dualLyapunov X f g W α Λ_max x₀ 0 (t + 1)) +
        ((T : ℝ) ^ (-c) / 2) * ((N : ℝ) * G_d ^ 2 + G_val ^ 2) +
        K_c * primalConsensusDispersion X f g W α Λ_max x₀ t +
        (Real.sqrt N * G_g * D) * dualConsensusDispersion X f g W α Λ_max x₀ t := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have hα_t : 0 < α t := by rw [hα t ht]; exact Real.rpow_pos_of_pos hTpos (-c)
    have hd := lemma_drift_action_feasible hN hinst hW α hx₀ ht hα_t (hf_lip t ht)
      (hg_lip t ht) hx_star hlam0_mem
    dsimp only at hd
    rw [inner_zero_left (𝕜 := ℝ), add_zero] at hd
    have h1 : 1 / (2 * α t) = (T : ℝ) ^ c / 2 := by
      rw [hα t ht, show 1 / (2 * (T : ℝ) ^ (-c)) = (1 / 2) / (T : ℝ) ^ (-c) by ring,
        Optimization.div_tpow_neg_eq]; ring
    have h2 : 1 / (2 * (N : ℝ) * α t) = (T : ℝ) ^ c / (2 * (N : ℝ)) := by
      rw [hα t ht, show 1 / (2 * (N : ℝ) * (T : ℝ) ^ (-c)) =
        (1 / (2 * (N : ℝ))) / (T : ℝ) ^ (-c) by ring, Optimization.div_tpow_neg_eq]; ring
    rw [h1, h2, hα t ht] at hd
    exact hd
  have hsum_reg :
      staticRegret (fun s : Fin T ↦ f s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) x_star ≤
        ((T : ℝ) ^ c / 2) *
          (primalLyapunov X f g W α Λ_max x₀ x_star 0 -
            primalLyapunov X f g W α Λ_max x₀ x_star T) +
        ((T : ℝ) ^ c / (2 * (N : ℝ))) *
          (dualLyapunov X f g W α Λ_max x₀ 0 0 -
            dualLyapunov X f g W α Λ_max x₀ 0 T) +
        (T : ℝ) * (((T : ℝ) ^ (-c) / 2) * ((N : ℝ) * G_d ^ 2 + G_val ^ 2)) +
        K_c * ∑ t ∈ Finset.range T, primalConsensusDispersion X f g W α Λ_max x₀ t +
        (Real.sqrt N * G_g * D) *
          ∑ t ∈ Finset.range T, dualConsensusDispersion X f g W α Λ_max x₀ t := by
    rw [staticRegret_def, ← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range
      (fun t ↦ f t (dopbcActionSeq X f g W α Λ_max x₀ t) - f t x_star) T]
    refine (Finset.sum_le_sum hdrift).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_range_sub' (primalLyapunov X f g W α Λ_max x₀ x_star) T,
      Finset.sum_range_sub' (dualLyapunov X f g W α Λ_max x₀ 0) T]
    ring
  have hTc_nn : 0 ≤ (T : ℝ) ^ c := Real.rpow_nonneg hTpos.le c
  have hp_tele :
      ((T : ℝ) ^ c / 2) *
          (primalLyapunov X f g W α Λ_max x₀ x_star 0 -
            primalLyapunov X f g W α Λ_max x₀ x_star T) ≤
        ((N : ℝ) * D ^ 2 / 2) * (T : ℝ) ^ c := by
    have hp0 : primalLyapunov X f g W α Λ_max x₀ x_star 0 ≤ (N : ℝ) * D ^ 2 := by
      rw [primalLyapunov_def]
      calc ∑ i : Fin N, ‖dopbcPrimalSeq X f g W α Λ_max x₀ 0 i - x_star‖ ^ 2
          ≤ ∑ _ : Fin N, D ^ 2 := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            (hinst.diameter_bound (x₀ i) (hx₀ i) x_star hx_star.1) 2
        _ = (N : ℝ) * D ^ 2 := by simp
    have hp_diff : primalLyapunov X f g W α Λ_max x₀ x_star 0 -
        primalLyapunov X f g W α Λ_max x₀ x_star T ≤ (N : ℝ) * D ^ 2 := by
      linarith [primalLyapunov_nonneg X f g W α Λ_max x₀ x_star T]
    exact (mul_le_mul_of_nonneg_left hp_diff (by positivity)).trans_eq (by ring)
  have hd_tele :
      ((T : ℝ) ^ c / (2 * (N : ℝ))) *
          (dualLyapunov X f g W α Λ_max x₀ 0 0 - dualLyapunov X f g W α Λ_max x₀ 0 T) ≤ 0 := by
    have hd0 : dualLyapunov X f g W α Λ_max x₀ 0 0 = 0 := by simp [dualLyapunov_def]
    rw [hd0, zero_sub, mul_neg, neg_nonpos]
    exact mul_nonneg (by positivity) (dualLyapunov_nonneg X f g W α Λ_max x₀ 0 T)
  have hquad_eq :
      (T : ℝ) * (((T : ℝ) ^ (-c) / 2) * ((N : ℝ) * G_d ^ 2 + G_val ^ 2)) =
        (((N : ℝ) * G_d ^ 2 + G_val ^ 2) / 2) * (T : ℝ) ^ (1 - c) := by
    calc (T : ℝ) * (((T : ℝ) ^ (-c) / 2) * ((N : ℝ) * G_d ^ 2 + G_val ^ 2))
        = (((N : ℝ) * G_d ^ 2 + G_val ^ 2) / 2) * ((T : ℝ) ^ (-c) * (T : ℝ)) := by ring
      _ = (((N : ℝ) * G_d ^ 2 + G_val ^ 2) / 2) * (T : ℝ) ^ (1 - c) := by
        rw [Optimization.tpow_neg_mul_nat_eq hT c]
  have hKc_nn : 0 ≤ K_c := by
    have h1 : 0 ≤ Real.sqrt N * (L_f : ℝ) * D :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg N) (NNReal.coe_nonneg L_f)) hinst.diameter_nonneg
    have h2 : 0 ≤ Real.sqrt m * Λ_max * ((2 + 2 * Real.sqrt 2) * G_g +
        Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) hinst.dual_bound_nonneg)
        (add_nonneg (mul_nonneg (by positivity) hinst.grad_bounds_nonneg.2)
          (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg N))
            (NNReal.coe_nonneg L_g)) hinst.diameter_nonneg))
    linarith [hinst.grad_bounds_nonneg.1]
  have hp_disp :
      K_c * ∑ t ∈ Finset.range T, primalConsensusDispersion X f g W α Λ_max x₀ t ≤
        K_c * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
        (K_c * Real.sqrt N * G_d / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
    have hm := mul_le_mul_of_nonneg_left
      (sum_primal_consensus_dispersion_le hT hinst hW α c hα hx₀) hKc_nn
    have hrhs : K_c * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
        (Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) * (T : ℝ) ^ (1 - c)) =
        K_c * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ)) +
          (K_c * Real.sqrt N * G_d / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
      dsimp only [G_d]; ring
    rw [hrhs] at hm
    exact hm
  have hd_disp :
      (Real.sqrt N * G_g * D) *
          ∑ t ∈ Finset.range T, dualConsensusDispersion X f g W α Λ_max x₀ t ≤
        ((N : ℝ) * G_g * G_val * D / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
    have hcoeff : 0 ≤ Real.sqrt N * G_g * D :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg N) hinst.grad_bounds_nonneg.2)
        hinst.diameter_nonneg
    have hm := mul_le_mul_of_nonneg_left
      (sum_dual_consensus_dispersion_le hT hinst hW α c hα hx₀) hcoeff
    have hrhs : (Real.sqrt N * G_g * D) *
        ((Real.sqrt N * G_val / (1 - σ)) * (T : ℝ) ^ (1 - c)) =
        ((N : ℝ) * G_g * G_val * D / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
      calc (Real.sqrt N * G_g * D) *
            ((Real.sqrt N * G_val / (1 - σ)) * (T : ℝ) ^ (1 - c))
          = ((Real.sqrt N * Real.sqrt N) * G_g * G_val * D / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
            ring
        _ = ((N : ℝ) * G_g * G_val * D / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
    dsimp only [G_val] at hrhs ⊢
    linarith
  linarith

/-- Specialization of `thm_static_regret` substituting any explicit nonnegative uniform upper bound
`G_val` on `‖g t x‖` over `t < T` and `x ∈ jointActionSet X` via `constraintNormBound_le`. -/
theorem thm_static_regret_of_bound {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {L_f L_g : ℝ≥0}
    (hf_lip : ∀ t < T, LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ t < T, ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k))
      (jointActionSet X))
    {G_val : ℝ} (hGval : 0 ≤ G_val)
    (hg_val : ∀ t < T, ∀ x ∈ jointActionSet X, ‖g t x‖ ≤ G_val)
    {x_star : JointSpace d}
    (hx_star : x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val)) :
    let G_d := G_f + Real.sqrt m * Λ_max * G_g
    let K_c := 2 * G_f + Real.sqrt N * (L_f : ℝ) * D +
      Real.sqrt m * Λ_max * ((2 + 2 * Real.sqrt 2) * G_g +
        Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)
    staticRegret (fun s : Fin T ↦ f s.val)
        (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) x_star ≤
      staticRegretBound N T D G_d G_val G_g σ
        (primalConsensusDispersion X f g W α Λ_max x₀ 0) c K_c := by
  intro G_d K_c
  dsimp only [staticRegretBound]
  have hbase := thm_static_regret hN hT hinst hW α c hα hx₀ hf_lip hg_lip hx_star
  dsimp only at hbase
  have hcnb : constraintNormBound T X g ≤ G_val := constraintNormBound_le hGval hg_val
  have hcnb_sq : constraintNormBound T X g ^ 2 ≤ G_val ^ 2 :=
    pow_le_pow_left₀ (constraintNormBound_nonneg T X g) hcnb 2
  have hT_nn : 0 ≤ (T : ℝ) ^ (1 - c) := Real.rpow_nonneg (Nat.cast_nonneg T) _
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hW.spectral_gap_lt_one
  have hterm1 :
      (((N : ℝ) * G_d ^ 2 + constraintNormBound T X g ^ 2) / 2) * (T : ℝ) ^ (1 - c) ≤
        (((N : ℝ) * G_d ^ 2 + G_val ^ 2) / 2) * (T : ℝ) ^ (1 - c) :=
    mul_le_mul_of_nonneg_right (by linarith) hT_nn
  have hdiv :
      (N : ℝ) * G_g * constraintNormBound T X g * D / (1 - σ) ≤
        (N : ℝ) * G_g * G_val * D / (1 - σ) := by
    refine div_le_div_of_nonneg_right ?_ h1mσ_pos.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcnb
        (mul_nonneg (Nat.cast_nonneg N) hinst.grad_bounds_nonneg.2))
      hinst.diameter_nonneg
  have hterm2 :
      (K_c * Real.sqrt N * G_d / (1 - σ) +
          (N : ℝ) * G_g * constraintNormBound T X g * D / (1 - σ)) * (T : ℝ) ^ (1 - c) ≤
        (K_c * Real.sqrt N * G_d / (1 - σ) +
          (N : ℝ) * G_g * G_val * D / (1 - σ)) * (T : ℝ) ^ (1 - c) :=
    mul_le_mul_of_nonneg_right (by linarith) hT_nn
  exact hbase.trans (by linarith)

/-- Square-root horizon specialization (`c = 1 / 2`) of `thm_static_regret` from a common
initialization `x₀ = Optimization.consensusReplicate x_init`, yielding `O(√T)` static regret in
terms of `constraintNormBound T X g`. -/
theorem thm_static_regret_sqrt {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-(1 / 2 : ℝ))) {x_init : JointSpace d}
    (hx_init : x_init ∈ jointActionSet X)
    {L_f L_g : ℝ≥0}
    (hf_lip : ∀ t < T, LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ t < T, ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k))
      (jointActionSet X))
    {x_star : JointSpace d}
    (hx_star : x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val)) :
    let G_val := constraintNormBound T X g
    let G_d := G_f + Real.sqrt m * Λ_max * G_g
    let K_c := 2 * G_f + Real.sqrt N * (L_f : ℝ) * D + Real.sqrt m * Λ_max *
      ((2 + 2 * Real.sqrt 2) * G_g + Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)
    staticRegret (fun s : Fin T ↦ f s.val)
        (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max
          (Optimization.consensusReplicate x_init) s.val) x_star ≤
      ((N : ℝ) * D ^ 2 / 2 + ((N : ℝ) * G_d ^ 2 + G_val ^ 2) / 2 +
          K_c * Real.sqrt N * G_d / (1 - σ) + (N : ℝ) * G_g * G_val * D / (1 - σ)) *
        (T : ℝ) ^ (1 / 2 : ℝ) := by
  intro G_val G_d K_c
  have hx₀ : Optimization.consensusReplicate (ι := Fin N) x_init ∈
      Optimization.productSet fun _ : Fin N ↦ jointActionSet X := fun _ ↦ hx_init
  have hbase := thm_static_regret hN hT hinst hW α (1 / 2) hα hx₀ hf_lip hg_lip hx_star
  dsimp only at hbase
  rw [primalConsensusDispersion_eq_zero_of_consensusReplicate, zero_div] at hbase
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hbase
  dsimp only [G_val, G_d, K_c]
  linarith

/-- Optimal-comparator existence and static regret bound over `feasibleComparatorSet`: under
`IsRegularOnlineInstance`, gradient Lipschitz smoothness `(L_f, L_g)` on `jointActionSet X`, and
nonemptiness of `feasibleComparatorSet`, there exists an optimal fixed feasible comparator
`a_star` minimizing cumulative cost whose static regret obeys the `O(T^c + T^{1 - c})` bound. -/
theorem thm_static_regret_optimal {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {L_f L_g : ℝ≥0}
    (hf_lip : ∀ t < T, LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ t < T, ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k))
      (jointActionSet X))
    (hne : (feasibleComparatorSet X (fun s : Fin T ↦ g s.val)).Nonempty) :
    let G_val := constraintNormBound T X g
    let G_d := G_f + Real.sqrt m * Λ_max * G_g
    let K_c := 2 * G_f + Real.sqrt N * (L_f : ℝ) * D +
      Real.sqrt m * Λ_max * ((2 + 2 * Real.sqrt 2) * G_g +
        Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)
    ∃ a_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val),
      IsMinOn (fun a ↦ ∑ s : Fin T, f s.val a)
        (feasibleComparatorSet X (fun s : Fin T ↦ g s.val)) a_star ∧
      (∀ x ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val),
        staticRegret (fun s : Fin T ↦ f s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) x ≤
        staticRegret (fun s : Fin T ↦ f s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) a_star) ∧
      staticRegret (fun s : Fin T ↦ f s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) a_star ≤
        staticRegretBound N T D G_d G_val G_g σ
          (primalConsensusDispersion X f g W α Λ_max x₀ 0) c K_c := by
  obtain ⟨a_star, ha_mem, ha_min⟩ := exists_isMinOn_cumCost hinst.action_compact
    (fun s ↦ hinst.continuous_cost s.isLt) (fun s ↦ hinst.continuous_constraint s.isLt) hne
  exact ⟨a_star, ha_mem, ha_min,
    fun x hx ↦ staticRegret_le_of_isMinOn ha_min _ hx,
    thm_static_regret hN hT hinst hW α c hα hx₀ hf_lip hg_lip ha_mem⟩

/-- Square-root horizon (`c = 1 / 2`) common-initialization specialization of
`thm_static_regret_optimal` yielding `O(√T)` static regret at a cumulative-cost minimizer
`a_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val)`. -/
theorem thm_static_regret_optimal_sqrt {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-(1 / 2 : ℝ))) {x_init : JointSpace d}
    (hx_init : x_init ∈ jointActionSet X)
    {L_f L_g : ℝ≥0}
    (hf_lip : ∀ t < T, LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ t < T, ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k))
      (jointActionSet X))
    (hne : (feasibleComparatorSet X (fun s : Fin T ↦ g s.val)).Nonempty) :
    let G_val := constraintNormBound T X g
    let G_d := G_f + Real.sqrt m * Λ_max * G_g
    let K_c := 2 * G_f + Real.sqrt N * (L_f : ℝ) * D + Real.sqrt m * Λ_max *
      ((2 + 2 * Real.sqrt 2) * G_g + Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)
    ∃ a_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val),
      IsMinOn (fun a ↦ ∑ s : Fin T, f s.val a)
        (feasibleComparatorSet X (fun s : Fin T ↦ g s.val)) a_star ∧
      staticRegret (fun s : Fin T ↦ f s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max
            (Optimization.consensusReplicate x_init) s.val) a_star ≤
        ((N : ℝ) * D ^ 2 / 2 + ((N : ℝ) * G_d ^ 2 + G_val ^ 2) / 2 +
            K_c * Real.sqrt N * G_d / (1 - σ) + (N : ℝ) * G_g * G_val * D / (1 - σ)) *
          (T : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨a_star, ha_mem, ha_min⟩ := exists_isMinOn_cumCost hinst.action_compact
    (fun s ↦ hinst.continuous_cost s.isLt) (fun s ↦ hinst.continuous_constraint s.isLt) hne
  exact ⟨a_star, ha_mem, ha_min,
    thm_static_regret_sqrt hN hT hinst hW α hα hx_init hf_lip hg_lip ha_mem⟩

end StaticRegret

/-! ### 4. Global-Belief Consensus Decoupling (Proposition 1) -/

section GlobalBeliefAdvantage

/-- Decoupled one-step belief-consensus recursion: for any nonnegative step size `0 ≤ α t` and
`t < T`, the primal consensus dispersion satisfies `δ_{x,t+1} ≤ σ * δ_{x,t} + α_t * √N * G_d`,
independent of instantaneous constraint violations `max (g_t(x_t)_k) 0`. -/
theorem belief_consensus_decoupled_recur {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) (hα : 0 ≤ α t) :
    let G_d := G_f + Real.sqrt m * Λ_max * G_g
    primalConsensusDispersion X f g W α Λ_max x₀ (t + 1) ≤
      σ * primalConsensusDispersion X f g W α Λ_max x₀ t + α t * Real.sqrt N * G_d := by
  have hrec := norm_primal_consensus_recur hinst hW α hx₀ ht
  rwa [abs_of_nonneg hα] at hrec

/-- For any nonnegative step-size sequence `α : ℕ → ℝ` (`∀ t < T, 0 ≤ α t`), both the cumulative
`ℓ²` consensus dispersion and the cumulative agentwise `ℓ¹` consensus dispersion grow as
`O(δ_{x,0} + ∑_{t < T} α_t)` without constraint-violation coupling. -/
theorem sum_belief_consensus_le_of_stepsize {N m T : ℕ} (hN : 0 < N) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    (hα : ∀ t < T, 0 ≤ α t) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) :
    let G_d := G_f + Real.sqrt m * Λ_max * G_g
    let x := dopbcPrimalSeq X f g W α Λ_max x₀
    (∑ t ∈ Finset.range T, primalConsensusDispersion X f g W α Λ_max x₀ t ≤
      primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
        (Real.sqrt N * G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t) ∧
    (∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      Real.sqrt N * primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
        ((N : ℝ) * G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t) ∧
    (∑ t ∈ Finset.range T, (1 / (N : ℝ)) * ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      primalConsensusDispersion X f g W α Λ_max x₀ 0 / (Real.sqrt N * (1 - σ)) +
        (G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t) := by
  intro G_d x
  have hGd_nn : 0 ≤ G_d := add_nonneg hinst.grad_bounds_nonneg.1
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) hinst.dual_bound_nonneg)
      hinst.grad_bounds_nonneg.2)
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hW.spectral_gap_lt_one
  have hl2 :
      ∑ t ∈ Finset.range T, primalConsensusDispersion X f g W α Λ_max x₀ t ≤
        primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
          (Real.sqrt N * G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t := by
    cases T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact div_nonneg (primalConsensusDispersion_nonneg X f g W α Λ_max x₀ 0) h1mσ_pos.le
    | succ T' =>
      let δ : ℕ → ℝ := fun t ↦
        if t < T' + 1 then primalConsensusDispersion X f g W α Λ_max x₀ t else 0
      let b : ℕ → ℝ := fun t ↦ if t < T' + 1 then α t * Real.sqrt N * G_d else 0
      have hδ_nn : ∀ t, 0 ≤ δ t := fun t ↦ by
        dsimp [δ]; split_ifs
        · exact primalConsensusDispersion_nonneg X f g W α Λ_max x₀ t
        · exact le_rfl
      have hstep : ∀ t, δ (t + 1) ≤ σ * δ t + b t := fun t ↦ by
        by_cases hlt : t < T' + 1
        · have hb_nn : 0 ≤ α t * Real.sqrt N * G_d :=
            mul_nonneg (mul_nonneg (hα t hlt) (Real.sqrt_nonneg N)) hGd_nn
          by_cases hlt1 : t + 1 < T' + 1
          · simp only [δ, b, hlt, hlt1, ↓reduceIte]
            exact belief_consensus_decoupled_recur hinst hW α hx₀ hlt (hα t hlt)
          · simp only [δ, b, hlt, hlt1, ↓reduceIte]
            exact add_nonneg (mul_nonneg hW.nonneg_sigma
              (primalConsensusDispersion_nonneg X f g W α Λ_max x₀ t)) hb_nn
        · have hlt1 : ¬ (t + 1 < T' + 1) := by omega
          simp only [δ, b, hlt, hlt1, ↓reduceIte]
          exact add_nonneg (mul_nonneg hW.nonneg_sigma le_rfl) le_rfl
      have hsum := Optimization.sum_le_of_linear_contraction_seq hδ_nn hstep
        hW.spectral_gap_lt_one (T' + 1)
      have hsum_δ : ∑ t ∈ Finset.range (T' + 1), δ t =
          ∑ t ∈ Finset.range (T' + 1), primalConsensusDispersion X f g W α Λ_max x₀ t :=
        Finset.sum_congr rfl fun t ht ↦ by
          dsimp [δ]; split_ifs; exacts [rfl, absurd (Finset.mem_range.mp ht) ‹_›]
      have hδ0 : δ 0 = primalConsensusDispersion X f g W α Λ_max x₀ 0 := by
        simp [δ]
      have hsum_b : ∑ t ∈ Finset.range (T' + 1), b t =
          (Real.sqrt N * G_d) * ∑ t ∈ Finset.range (T' + 1), α t := by
        calc ∑ t ∈ Finset.range (T' + 1), b t
            = ∑ t ∈ Finset.range (T' + 1), α t * Real.sqrt N * G_d :=
              Finset.sum_congr rfl fun t ht ↦ by
                dsimp [b]; split_ifs; exacts [rfl, absurd (Finset.mem_range.mp ht) ‹_›]
          _ = (Real.sqrt N * G_d) * ∑ t ∈ Finset.range (T' + 1), α t := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hsum_δ, hδ0, hsum_b, mul_div_right_comm] at hsum
      exact hsum
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hl1_total :
      ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
        Real.sqrt N * primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
          ((N : ℝ) * G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t := by
    have h1 : ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
        Real.sqrt N * ∑ t ∈ Finset.range T, primalConsensusDispersion X f g W α Λ_max x₀ t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦ sum_norm_sub_agentAvg_le' (x t)
    have h2 := mul_le_mul_of_nonneg_left hl2 hsqN_pos.le
    have hrhs : Real.sqrt N * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
          (Real.sqrt N * G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t) =
        Real.sqrt N * primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
          ((N : ℝ) * G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t := by
      calc Real.sqrt N * (primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
              (Real.sqrt N * G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t)
          = Real.sqrt N * primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
              ((Real.sqrt N * Real.sqrt N) * G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t := by
            ring
        _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
    linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hl1_mean :
      ∑ t ∈ Finset.range T, (1 / (N : ℝ)) * ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
        primalConsensusDispersion X f g W α Λ_max x₀ 0 / (Real.sqrt N * (1 - σ)) +
          (G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t := by
    rw [← Finset.mul_sum]
    have hm := mul_le_mul_of_nonneg_left hl1_total (by positivity : 0 ≤ 1 / (N : ℝ))
    have hsqN_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have h1 : (1 / (N : ℝ)) * (Real.sqrt N * primalConsensusDispersion X f g W α Λ_max x₀ 0 /
        (1 - σ)) = primalConsensusDispersion X f g W α Λ_max x₀ 0 / (Real.sqrt N * (1 - σ)) := by
      have hsq_ne : Real.sqrt N ≠ 0 := hsqN_pos.ne'
      have h1mσ_ne : 1 - σ ≠ 0 := h1mσ_pos.ne'
      rw [eq_comm, div_eq_iff (mul_ne_zero hsq_ne h1mσ_ne)]
      calc primalConsensusDispersion X f g W α Λ_max x₀ 0
          = ((Real.sqrt N * Real.sqrt N) * (1 / (N : ℝ))) *
              primalConsensusDispersion X f g W α Λ_max x₀ 0 := by
            rw [hsqN_sq, mul_one_div_cancel hNpos.ne', one_mul]
        _ = (1 / (N : ℝ)) * (Real.sqrt N * primalConsensusDispersion X f g W α Λ_max x₀ 0 /
              (1 - σ)) * (Real.sqrt N * (1 - σ)) := by
            field_simp [hNpos.ne', h1mσ_ne]
    have h2 : (1 / (N : ℝ)) * (((N : ℝ) * G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t) =
        (G_d / (1 - σ)) * ∑ t ∈ Finset.range T, α t := by
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      field_simp [hNne]
    rw [mul_add, h1, h2] at hm
    exact hm
  exact ⟨hl2, hl1_total, hl1_mean⟩

/-- From a common initialization `x₀ = Optimization.consensusReplicate x_init` with step size
`α t = (T : ℝ) ^ (-(1 / 2 : ℝ))` and gradient Lipschitz smoothness `(L_f, L_g)` over `t < T`,
the global-belief primal-dual updates simultaneously achieve `O(√T)` cumulative `ℓ¹`/`ℓ²` belief
dispersion, `O(√T)` static regret against all feasible comparators in terms of
`constraintNormBound T X g`, and `O(√T)` signed constraint sum on every unclipped coordinate. -/
theorem belief_consensus_simultaneous_sqrt_rates {N m T : ℕ} (hN : 0 < N) (hT : 1 ≤ T)
    {d : Fin N → ℕ} {X : ∀ i : Fin N, Set (AgentSpace d i)}
    {f : ℕ → JointSpace d → ℝ} {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)}
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-(1 / 2 : ℝ))) {x_init : JointSpace d}
    (hx_init : x_init ∈ jointActionSet X)
    {L_f L_g : ℝ≥0}
    (hf_lip : ∀ t < T, LipschitzOnWith L_f (gradient (f t)) (jointActionSet X))
    (hg_lip : ∀ t < T, ∀ k : Fin m, LipschitzOnWith L_g (gradient (fun z ↦ g t z k))
      (jointActionSet X)) :
    let G_val := constraintNormBound T X g
    let G_d := G_f + Real.sqrt m * Λ_max * G_g
    let K_c := 2 * G_f + Real.sqrt N * (L_f : ℝ) * D + Real.sqrt m * Λ_max *
      ((2 + 2 * Real.sqrt 2) * G_g + Real.sqrt m * Real.sqrt N * (L_g : ℝ) * D)
    let x₀ := Optimization.consensusReplicate (ι := Fin N) x_init
    let x := dopbcPrimalSeq X f g W α Λ_max x₀
    (∑ t ∈ Finset.range T, ∑ i : Fin N, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      ((N : ℝ) * G_d / (1 - σ)) * (T : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∀ x_star ∈ feasibleComparatorSet X (fun s : Fin T ↦ g s.val),
      staticRegret (fun s : Fin T ↦ f s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) x_star ≤
        ((N : ℝ) * D ^ 2 / 2 + ((N : ℝ) * G_d ^ 2 + G_val ^ 2) / 2 +
            K_c * Real.sqrt N * G_d / (1 - σ) + (N : ℝ) * G_g * G_val * D / (1 - σ)) *
          (T : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∀ k : Fin m,
      (∀ t < T, ∀ i : Fin N,
        dopbcConsensusDualSeq X f g W α Λ_max x₀ t i k +
          α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) k ≤ Λ_max) →
      signedConstraintSum (fun s : Fin T ↦ g s.val)
          (fun s : Fin T ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val) k ≤
        (Λ_max + 2 * G_g * Real.sqrt N * G_d / (1 - σ)) * (T : ℝ) ^ (1 / 2 : ℝ)) := by
  intro G_val G_d K_c x₀ x
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hα_nn : ∀ t < T, 0 ≤ α t := fun t ht ↦ by
    rw [hα t ht]; exact Real.rpow_nonneg hTpos.le _
  have hsum_α : ∑ t ∈ Finset.range T, α t = (T : ℝ) ^ (1 / 2 : ℝ) := by
    calc ∑ t ∈ Finset.range T, α t
        = ∑ _ ∈ Finset.range T, (T : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Finset.sum_congr rfl fun t ht ↦ hα t (Finset.mem_range.mp ht)
      _ = (T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) := by simp [mul_comm]
      _ = (T : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Optimization.tpow_neg_mul_nat_eq hT (1 / 2)]; norm_num
  have hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X := fun _ ↦ hx_init
  have hdisp := (sum_belief_consensus_le_of_stepsize hN hinst hW α hα_nn hx₀).2.1
  rw [primalConsensusDispersion_eq_zero_of_consensusReplicate, mul_zero, zero_div, zero_add,
    hsum_α] at hdisp
  exact ⟨hdisp,
    fun _ hx_star ↦ thm_static_regret_sqrt hN hT hinst hW α hα hx_init hf_lip hg_lip hx_star,
    fun k hunclip ↦ thm_violation_sqrt hN hT hinst hW α hα hx_init k hunclip⟩

/-- Coordinatewise separable-constraint specialization (`m = N`, `g t x i = g_local t i (x i)`):
`signedConstraintSum` equals `∑ s : Fin T, g_local s.val i (dopbcActionSeq ... s.val i)` and
satisfies the `O(√T)` bound of `thm_violation_sqrt`. -/
theorem separable_constraint_signedSum_le {N T : ℕ} (hN : 0 < N) (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    (g_local : ℕ → ∀ i : Fin N, AgentSpace d i → ℝ)
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f
      (fun t x ↦ WithLp.toLp 2 fun i ↦ g_local t i (x i)) D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-(1 / 2 : ℝ))) {x_init : JointSpace d}
    (hx_init : x_init ∈ jointActionSet X) (i : Fin N)
    (hunclip : ∀ t < T, ∀ j : Fin N,
      dopbcConsensusDualSeq X f (fun s x ↦ WithLp.toLp 2 fun r ↦ g_local s r (x r))
          W α Λ_max (Optimization.consensusReplicate x_init) t j i +
        α t * g_local t i (dopbcConsensusPrimalSeq X f
          (fun s x ↦ WithLp.toLp 2 fun r ↦ g_local s r (x r))
          W α Λ_max (Optimization.consensusReplicate x_init) t j i) ≤ Λ_max) :
    ∑ s : Fin T, g_local s.val i
        (dopbcActionSeq X f (fun t x ↦ WithLp.toLp 2 fun r ↦ g_local t r (x r))
          W α Λ_max (Optimization.consensusReplicate x_init) s.val i) ≤
      (Λ_max + 2 * G_g * Real.sqrt N * (G_f + Real.sqrt N * Λ_max * G_g) / (1 - σ)) *
        (T : ℝ) ^ (1 / 2 : ℝ) :=
  thm_violation_sqrt hN hT hinst hW α hα hx_init i hunclip

/-- Coupled sum-separable constraint specialization (`m = 1`,
`g t x = WithLp.toLp 2 ![∑ i : Fin N, g_local t i (x i)]`): under the unclipped dual condition on
the shared scalar constraint, the cumulative signed sum
`∑ s : Fin T, ∑ i : Fin N, g_local s.val i (dopbcActionSeq ... s.val i)` grows at rate `O(√T)`. -/
theorem coupled_separable_constraint_signedSum_le {N T : ℕ} (hN : 0 < N) (hT : 1 ≤ T)
    {d : Fin N → ℕ} {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    (g_local : ℕ → ∀ i : Fin N, AgentSpace d i → ℝ)
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f
      (fun t x ↦ WithLp.toLp 2 ![∑ i : Fin N, g_local t i (x i)]) D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-(1 / 2 : ℝ))) {x_init : JointSpace d}
    (hx_init : x_init ∈ jointActionSet X)
    (hunclip : ∀ t < T, ∀ j : Fin N,
      dopbcConsensusDualSeq X f
          (fun s x ↦ WithLp.toLp 2 ![∑ i : Fin N, g_local s i (x i)])
          W α Λ_max (Optimization.consensusReplicate x_init) t j 0 +
        α t * ∑ i : Fin N, g_local t i (dopbcConsensusPrimalSeq X f
          (fun s x ↦ WithLp.toLp 2 ![∑ r : Fin N, g_local s r (x r)])
          W α Λ_max (Optimization.consensusReplicate x_init) t j i) ≤ Λ_max) :
    ∑ s : Fin T, ∑ i : Fin N, g_local s.val i
        (dopbcActionSeq X f (fun t x ↦ WithLp.toLp 2 ![∑ r : Fin N, g_local t r (x r)])
          W α Λ_max (Optimization.consensusReplicate x_init) s.val i) ≤
      (Λ_max + 2 * G_g * Real.sqrt N * (G_f + Λ_max * G_g) / (1 - σ)) *
        (T : ℝ) ^ (1 / 2 : ℝ) := by
  have hbase := thm_violation_sqrt hN hT hinst hW α hα hx_init 0 hunclip
  simpa [signedConstraintSum_def] using hbase

/-- Total signed sum across all agents `∑ s : Fin T, ∑ i : Fin N, g_local s.val i (a_s i)`
for coordinatewise separable constraints (`m = N`, `g t x i = g_local t i (x i)`) under the
unclipped dual condition, growing at rate `O(√T)`. -/
theorem separable_constraint_total_signedSum_le {N T : ℕ} (hN : 0 < N) (hT : 1 ≤ T)
    {d : Fin N → ℕ} {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    (g_local : ℕ → ∀ i : Fin N, AgentSpace d i → ℝ)
    {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f
      (fun t x ↦ WithLp.toLp 2 fun i ↦ g_local t i (x i)) D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-(1 / 2 : ℝ))) {x_init : JointSpace d}
    (hx_init : x_init ∈ jointActionSet X)
    (hunclip : ∀ i : Fin N, ∀ t < T, ∀ j : Fin N,
      dopbcConsensusDualSeq X f (fun s x ↦ WithLp.toLp 2 fun r ↦ g_local s r (x r))
          W α Λ_max (Optimization.consensusReplicate x_init) t j i +
        α t * g_local t i (dopbcConsensusPrimalSeq X f
          (fun s x ↦ WithLp.toLp 2 fun r ↦ g_local s r (x r))
          W α Λ_max (Optimization.consensusReplicate x_init) t j i) ≤ Λ_max) :
    ∑ s : Fin T, ∑ i : Fin N, g_local s.val i
        (dopbcActionSeq X f (fun t x ↦ WithLp.toLp 2 fun r ↦ g_local t r (x r))
          W α Λ_max (Optimization.consensusReplicate x_init) s.val i) ≤
      (N : ℝ) * (Λ_max + 2 * G_g * Real.sqrt N * (G_f + Real.sqrt N * Λ_max * G_g) / (1 - σ)) *
        (T : ℝ) ^ (1 / 2 : ℝ) := by
  rw [Finset.sum_comm]
  calc ∑ i : Fin N, ∑ s : Fin T, g_local s.val i
        (dopbcActionSeq X f (fun t x ↦ WithLp.toLp 2 fun r ↦ g_local t r (x r))
          W α Λ_max (Optimization.consensusReplicate x_init) s.val i)
      ≤ ∑ _ : Fin N,
          (Λ_max + 2 * G_g * Real.sqrt N * (G_f + Real.sqrt N * Λ_max * G_g) / (1 - σ)) *
            (T : ℝ) ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦
          separable_constraint_signedSum_le hN hT g_local hinst hW α hα hx_init i (hunclip i)
    _ = (N : ℝ) *
          (Λ_max + 2 * G_g * Real.sqrt N * (G_f + Real.sqrt N * Λ_max * G_g) / (1 - σ)) *
            (T : ℝ) ^ (1 / 2 : ℝ) := by
        simp [mul_assoc]

end GlobalBeliefAdvantage

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section Witnesses

private lemma hasGradientAt_of_hasFDerivAt_innerSL_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {v x : E}
    (hf : HasFDerivAt f (innerSL ℝ v) x) : HasGradientAt f v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

private lemma gradient_norm_sq_half_eq_id_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id := by
  ext x : 1
  refine (hasGradientAt_of_hasFDerivAt_innerSL_witness ?_).gradient
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ)
  refine h1.congr_fderiv ?_
  ext w; simp

private lemma gradient_norm_sq_half_sub_one_eq_id_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - 1) = id := by
  ext x : 1
  refine (hasGradientAt_of_hasFDerivAt_innerSL_witness ?_).gradient
  have h1 :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ)).sub_const (1 : ℝ)
  refine h1.congr_fderiv ?_
  ext w; simp

private lemma norm_sq_le_three_of_mem_closedBall {d : Fin 3 → ℕ}
    {X : ∀ i : Fin 3, Set (AgentSpace d i)} (hX : X = fun _ ↦ Metric.closedBall 0 1)
    {z : JointSpace d} (hz : z ∈ jointActionSet X) : ‖z‖ ^ 2 ≤ 3 := by
  subst hX
  rw [PiLp.norm_sq_eq_of_L2]
  exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [dist_zero_right] using hz j : ‖z j‖ ≤ 1) 2).trans_eq (by simp)

/-- Concrete 3-agent non-vacuity witness exercising `thm_violation_sqrt`, `thm_static_regret_sqrt`,
`constraintNormBound_le`, and `belief_consensus_simultaneous_sqrt_rates` on
`Optimization.lazyCycleMatrixThree` and the coupled quadratic instance (`T = 4`,
`α_t = 4^{-1/2} = 1 / 2`, boundary initialization `x_init = (1, 1, 1)` where `g(x_init) = 1 / 2 > 0`
activates positive dual variables). -/
theorem regret_and_violation_finThree_witness :
    let d : Fin 3 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 3, Set (AgentSpace d i) := fun _ ↦ Metric.closedBall 0 1
    let f : ℕ → JointSpace d → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![((1 / 2 : ℝ) * ‖x‖ ^ 2 - 1)]
    let W := Optimization.lazyCycleMatrixThree
    let α : ℕ → ℝ := fun _ ↦ (4 : ℝ) ^ (-(1 / 2 : ℝ))
    let D : ℝ := 2 * Real.sqrt 3
    let G_f : ℝ := Real.sqrt 3
    let G_g : ℝ := Real.sqrt 3
    let L_f : ℝ≥0 := 1
    let L_g : ℝ≥0 := 1
    let Λ_max : ℝ := 1
    let G_val : ℝ := 1
    let G_d := G_f + Real.sqrt (1 : ℕ) * Λ_max * G_g
    let K_c := 2 * G_f + Real.sqrt (3 : ℕ) * (L_f : ℝ) * D +
      Real.sqrt (1 : ℕ) * Λ_max * ((2 + 2 * Real.sqrt 2) * G_g +
        Real.sqrt (1 : ℕ) * Real.sqrt (3 : ℕ) * (L_g : ℝ) * D)
    let x_init : JointSpace d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    let x₀ := Optimization.consensusReplicate (ι := Fin 3) x_init
    let x := dopbcPrimalSeq X f g W α Λ_max x₀
    let a : Fin 4 → JointSpace d := fun s ↦ dopbcActionSeq X f g W α Λ_max x₀ s.val
    constraintNormBound 4 X g ≤ G_val ∧
    (∀ s : Fin 4, a s ∈ jointActionSet X) ∧
    (0 : JointSpace d) ∈ feasibleComparatorSet X (fun s : Fin 4 ↦ g s.val) ∧
    (∑ t ∈ Finset.range 4, ∑ i : Fin 3, ‖x t i - Optimization.agentAvg (x t)‖ ≤
      ((3 : ℝ) * G_d / (1 - 1 / 4)) * (4 : ℝ) ^ (1 / 2 : ℝ)) ∧
    (staticRegret (fun s : Fin 4 ↦ f s.val) a 0 ≤
      ((3 : ℝ) * D ^ 2 / 2 + ((3 : ℝ) * G_d ^ 2 + G_val ^ 2) / 2 +
          K_c * Real.sqrt (3 : ℕ) * G_d / (1 - 1 / 4) +
          (3 : ℝ) * G_g * G_val * D / (1 - 1 / 4)) *
        (4 : ℝ) ^ (1 / 2 : ℝ)) ∧
    (signedConstraintSum (fun s : Fin 4 ↦ g s.val) a 0 ≤
      (Λ_max + 2 * G_g * Real.sqrt (3 : ℕ) * G_d / (1 - 1 / 4)) * (4 : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∃ a_star ∈ feasibleComparatorSet X (fun s : Fin 4 ↦ g s.val),
      IsMinOn (fun b ↦ ∑ s : Fin 4, f s.val b)
        (feasibleComparatorSet X (fun s : Fin 4 ↦ g s.val)) a_star ∧
      staticRegret (fun s : Fin 4 ↦ f s.val) a a_star ≤
        ((3 : ℝ) * D ^ 2 / 2 + ((3 : ℝ) * G_d ^ 2 + G_val ^ 2) / 2 +
            K_c * Real.sqrt (3 : ℕ) * G_d / (1 - 1 / 4) +
            (3 : ℝ) * G_g * G_val * D / (1 - 1 / 4)) *
          (4 : ℝ) ^ (1 / 2 : ℝ)) := by
  intro d X f g W α D G_f G_g L_f L_g Λ_max G_val G_d K_c x_init x₀ x a
  have hbase := regularOnlineInstance_finThree_witness
  obtain ⟨hinst2, _, _, _, _⟩ := hbase
  have hX_ne : ∀ i, (X i).Nonempty := hinst2.action_nonempty
  have hX_cp : ∀ i, IsCompact (X i) := hinst2.action_compact
  have hX_cv : ∀ i, Convex ℝ (X i) := hinst2.action_convex
  have hinst4 : IsRegularOnlineInstance 4 X f g D G_f G_g Λ_max :=
    ⟨hX_ne, hX_cp, hX_cv, hinst2.diameter_nonneg, hinst2.diameter_bound,
      fun _ _ ↦ hinst2.cost_convex 0 (by decide),
      fun _ _ k ↦ hinst2.constraint_convex 0 (by decide) k,
      fun _ _ z hz ↦ hinst2.cost_diff 0 (by decide) z hz,
      fun _ _ k z hz ↦ hinst2.constraint_diff 0 (by decide) k z hz,
      fun _ _ z hz ↦ hinst2.cost_grad_bound 0 (by decide) z hz,
      fun _ _ z hz ↦ hinst2.constraint_jac_bound 0 (by decide) z hz,
      hinst2.grad_bounds_nonneg, hinst2.dual_bound_nonneg⟩
  have hW : IsNetworkConsensusMatrix ⊤ W (1 / 4) := lazyCycleMatrixThree_isNetworkConsensusMatrix
  have hx_init_mem : x_init ∈ jointActionSet X := fun i ↦ by
    change x_init i ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simp [x_init]
  have hx0_mem : x₀ ∈ Optimization.productSet fun _ : Fin 3 ↦ jointActionSet X :=
    fun _ ↦ hx_init_mem
  have hg_val : ∀ t < 4, ∀ z ∈ jointActionSet X, ‖g t z‖ ≤ G_val := fun _ _ z hz ↦ by
    have hsq := norm_sq_le_three_of_mem_closedBall rfl hz
    have hnn := sq_nonneg ‖z‖
    have hgn : ‖g 0 z‖ = |(1 / 2 : ℝ) * ‖z‖ ^ 2 - 1| := by
      rw [PiLp.norm_eq_of_L2]; simpa [g] using Real.sqrt_sq_eq_abs ((1 / 2 : ℝ) * ‖z‖ ^ 2 - 1)
    change ‖g 0 z‖ ≤ 1
    rw [hgn, abs_le]; constructor <;> linarith
  have hcnb : constraintNormBound 4 X g ≤ G_val := constraintNormBound_le zero_le_one hg_val
  have hcnb_sq : constraintNormBound 4 X g ^ 2 ≤ G_val ^ 2 :=
    pow_le_pow_left₀ (constraintNormBound_nonneg 4 X g) hcnb 2
  have hf_lip : ∀ t < 4, LipschitzOnWith L_f (gradient (f t)) (jointActionSet X) :=
    fun _ _ ↦ by
      dsimp [f, L_f]
      rw [gradient_norm_sq_half_eq_id_witness]
      exact LipschitzWith.id.lipschitzOnWith
  have hg_lip : ∀ t < 4, ∀ k : Fin 1,
      LipschitzOnWith L_g (gradient (fun z ↦ g t z k)) (jointActionSet X) :=
    fun _ _ k ↦ by
      fin_cases k
      change LipschitzOnWith 1 (gradient (fun z : JointSpace d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - 1))
        (jointActionSet X)
      rw [gradient_norm_sq_half_sub_one_eq_id_witness]
      exact LipschitzWith.id.lipschitzOnWith
  have h0_feas : (0 : JointSpace d) ∈ feasibleComparatorSet X (fun s : Fin 4 ↦ g s.val) := by
    refine ⟨fun _ ↦ Metric.mem_closedBall_self zero_le_one, fun _ k ↦ ?_⟩
    fin_cases k; simp [g]
  have hsim := belief_consensus_simultaneous_sqrt_rates (by decide : 0 < 3) (by decide : 1 ≤ 4)
    hinst4 hW α (fun _ _ ↦ rfl) hx_init_mem hf_lip hg_lip
  have hreg : staticRegret (fun s : Fin 4 ↦ f s.val) a 0 ≤
      ((3 : ℝ) * D ^ 2 / 2 + ((3 : ℝ) * G_d ^ 2 + G_val ^ 2) / 2 +
          K_c * Real.sqrt (3 : ℕ) * G_d / (1 - 1 / 4) +
          (3 : ℝ) * G_g * G_val * D / (1 - 1 / 4)) *
        (4 : ℝ) ^ (1 / 2 : ℝ) := by
    have hr := hsim.2.1 0 h0_feas
    dsimp only [G_d, K_c, x₀, a] at hr ⊢
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hcoeff : 0 ≤ (3 : ℝ) * G_g * D := by dsimp only [G_g, D]; positivity
    have hterm2 :
        (3 : ℝ) * G_g * constraintNormBound 4 X g * D / (1 - 1 / 4) ≤
          (3 : ℝ) * G_g * G_val * D / (1 - 1 / 4) := by
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hcnb hcoeff
      linarith
    have hNat3 : (((3 : ℕ) : ℝ)) = 3 := by norm_num
    rw [hNat3]
    linarith
  have hα_half : ∀ t, α t = 1 / 2 := fun _ ↦ by
    dsimp [α]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hg_le_half : ∀ s (z : JointSpace d), z ∈ jointActionSet X → g s z 0 ≤ 1 / 2 :=
    fun _ z hz ↦ by
      have hsq := norm_sq_le_three_of_mem_closedBall rfl hz
      simp only [g, Matrix.cons_val_fin_one]; linarith
  have hdual_le : ∀ t : ℕ, ∀ i : Fin 3,
      dopbcDualSeq X f g W α Λ_max x₀ t i 0 ≤ (t : ℝ) * (1 / 4) := fun t ↦ by
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      have hxhat_mem := dopbcConsensusPrimalSeq_mem hX_ne (fun j ↦ (hX_cp j).isClosed) hX_cv
        f g hW.doublyStochastic α Λ_max hx0_mem t
      have hlamhat_le : dopbcConsensusDualSeq X f g W α Λ_max x₀ t i 0 ≤ (t : ℝ) * (1 / 4) := by
        rw [dopbcConsensusDualSeq_apply]
        calc (∑ j : Fin 3, W i j • dopbcDualSeq X f g W α Λ_max x₀ t j) 0
            = ∑ j : Fin 3, W i j * dopbcDualSeq X f g W α Λ_max x₀ t j 0 := by
              simp [smul_eq_mul]
          _ ≤ ∑ j : Fin 3, W i j * ((t : ℝ) * (1 / 4)) := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (ih j) (hW.nonneg_entry i j)
          _ = (∑ j : Fin 3, W i j) * ((t : ℝ) * (1 / 4)) := (Finset.sum_mul _ _ _).symm
          _ = (t : ℝ) * (1 / 4) := by rw [hW.row_sum_eq_one i, one_mul]
      have hpre_le : dopbcConsensusDualSeq X f g W α Λ_max x₀ t i 0 +
          α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) 0 ≤
          ((t + 1 : ℕ) : ℝ) * (1 / 4) := by
        have hg_t := hg_le_half t _ (hxhat_mem i)
        rw [hα_half t, Nat.cast_succ]
        linarith
      rw [dopbcDualSeq_succ]
      dsimp only
      rw [dualBeliefUpdate_apply zero_le_one]
      calc max (min (dopbcConsensusDualSeq X f g W α Λ_max x₀ t i 0 +
              α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) 0) Λ_max) 0
          ≤ max (dopbcConsensusDualSeq X f g W α Λ_max x₀ t i 0 +
              α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) 0) 0 :=
            max_le_max_right 0 (min_le_left _ _)
        _ ≤ max (((t + 1 : ℕ) : ℝ) * (1 / 4)) 0 := max_le_max_right 0 hpre_le
        _ = ((t + 1 : ℕ) : ℝ) * (1 / 4) := max_eq_left (by positivity)
  have hunclip_witness : ∀ t < 4, ∀ i : Fin 3,
      dopbcConsensusDualSeq X f g W α Λ_max x₀ t i 0 +
        α t * g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) 0 ≤ Λ_max := by
    intro t ht i
    have hxhat_mem := dopbcConsensusPrimalSeq_mem hX_ne (fun j ↦ (hX_cp j).isClosed) hX_cv
      f g hW.doublyStochastic α Λ_max hx0_mem t
    have hlamhat_le : dopbcConsensusDualSeq X f g W α Λ_max x₀ t i 0 ≤ (t : ℝ) * (1 / 4) := by
      rw [dopbcConsensusDualSeq_apply]
      calc (∑ j : Fin 3, W i j • dopbcDualSeq X f g W α Λ_max x₀ t j) 0
          = ∑ j : Fin 3, W i j * dopbcDualSeq X f g W α Λ_max x₀ t j 0 := by
            simp [smul_eq_mul]
        _ ≤ ∑ j : Fin 3, W i j * ((t : ℝ) * (1 / 4)) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hdual_le t j) (hW.nonneg_entry i j)
        _ = (∑ j : Fin 3, W i j) * ((t : ℝ) * (1 / 4)) := (Finset.sum_mul _ _ _).symm
        _ = (t : ℝ) * (1 / 4) := by rw [hW.row_sum_eq_one i, one_mul]
    have hg_t := hg_le_half t _ (hxhat_mem i)
    have ht_le : (t : ℝ) ≤ 3 := by exact_mod_cast (by omega : t ≤ 3)
    rw [hα_half t]
    dsimp only [Λ_max]
    linarith
  obtain ⟨a_star, ha_star_mem, ha_star_min, ha_star_reg⟩ :=
    thm_static_regret_optimal_sqrt (by decide : 0 < 3) (by decide : 1 ≤ 4) hinst4 hW α
      (fun _ _ ↦ rfl) hx_init_mem hf_lip hg_lip ⟨0, h0_feas⟩
  have ha_star_reg' : staticRegret (fun s : Fin 4 ↦ f s.val) a a_star ≤
      ((3 : ℝ) * D ^ 2 / 2 + ((3 : ℝ) * G_d ^ 2 + G_val ^ 2) / 2 +
          K_c * Real.sqrt (3 : ℕ) * G_d / (1 - 1 / 4) +
          (3 : ℝ) * G_g * G_val * D / (1 - 1 / 4)) *
        (4 : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [G_d, K_c, x₀, a] at ha_star_reg ⊢
    refine ha_star_reg.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hcoeff : 0 ≤ (3 : ℝ) * G_g * D := by dsimp only [G_g, D]; positivity
    have hterm2 :
        (3 : ℝ) * G_g * constraintNormBound 4 X g * D / (1 - 1 / 4) ≤
          (3 : ℝ) * G_g * G_val * D / (1 - 1 / 4) := by
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hcnb hcoeff
      linarith
    have hNat3 : (((3 : ℕ) : ℝ)) = 3 := by norm_num
    rw [hNat3]
    linarith
  refine ⟨hcnb,
    fun s ↦ dopbcActionSeq_mem hX_ne (fun i ↦ (hX_cp i).isClosed) hX_cv f g
      hW.doublyStochastic α Λ_max hx0_mem s.val,
    h0_feas, hsim.1, hreg, hsim.2.2 0 hunclip_witness, ⟨a_star, ha_star_mem, ha_star_min,
      ha_star_reg'⟩⟩

end Witnesses

end Papers.arxiv_2602_10452
