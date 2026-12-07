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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Step Consensus Error Recursion and Finite-Horizon Dispersion Bounds

Formalization under standard Lean axioms of the primal and dual consensus dispersions, the
one-step quadratic primal consensus error recursion (Lemma 1), the triangle-inequality linear
consensus recursions, and finite-horizon cumulative dispersion bounds for the Distributed Online
Primal-Dual with Belief Consensus (DOPBC) algorithm from Zhaoye Pan, Haozhe Lei, Fan Zuo, Zilin
Bian, and Tao Li, *Distributed Online Convex Optimization with Nonseparable Costs and
Constraints* (`arXiv:2602.10452v2`):

1. **Primal and dual consensus dispersions**: `primalConsensusDispersionSq`,
   `primalConsensusDispersion`, `dualConsensusDispersionSq`, `dualConsensusDispersion`, and their
   definitional, nonnegativity, squaring, and initial-vanishing identities.
2. **One-step primal consensus error recursion (Lemma 1)**: quadratic Young-type recursion
   `lemma_consensus_recur` and its single-constraint specialization
   `lemma_consensus_recur_single_constraint`, proved under `IsRegularOnlineInstance` without any
   gradient Lipschitz smoothness assumption.
3. **Linear consensus recursions and cumulative bounds**: one-step triangle-inequality recursions
   `norm_primal_consensus_recur` and `norm_dual_consensus_recur` (stated via
   `constraintNormBound`), and finite-horizon summation bounds `sum_primal_consensus_dispersion_le`
   and `sum_dual_consensus_dispersion_le` under power-law step sizes `α t = (T : ℝ) ^ (-c)`.

## Main declarations

- `Papers.arxiv_2602_10452.primalConsensusDispersionSq`
- `Papers.arxiv_2602_10452.primalConsensusDispersion`
- `Papers.arxiv_2602_10452.dualConsensusDispersionSq`
- `Papers.arxiv_2602_10452.dualConsensusDispersion`
- `Papers.arxiv_2602_10452.lemma_consensus_recur`
- `Papers.arxiv_2602_10452.lemma_consensus_recur_single_constraint`
- `Papers.arxiv_2602_10452.norm_primal_consensus_recur`
- `Papers.arxiv_2602_10452.norm_dual_consensus_recur`
- `Papers.arxiv_2602_10452.sum_primal_consensus_dispersion_le`
- `Papers.arxiv_2602_10452.sum_dual_consensus_dispersion_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.10452v2`):

- Section 3.1, Lemma 1 and Appendix A:
  `primalConsensusDispersionSq`, `primalConsensusDispersion`, `lemma_consensus_recur`,
  `lemma_consensus_recur_single_constraint`, `norm_primal_consensus_recur`, and
  `sum_primal_consensus_dispersion_le`.
- Section 3.1, Lemma 2 and Appendix B (dual dispersion recursion):
  `dualConsensusDispersionSq`, `dualConsensusDispersion`, `norm_dual_consensus_recur`, and
  `sum_dual_consensus_dispersion_le`.

## Formalization Notes

In `main.tex` (`arXiv:2602.10452v2`), Lemma 1 defines `G_d := G_f + Λ_max * G_g` when bounding
`‖d_{i,t}‖`.
Because `λ̂_{i,t} ∈ [0, Λ_max]^m` has Euclidean norm up to `√m * Λ_max` (Assumption 1(3)),
Cauchy–Schwarz over `k = 1, ..., m` yields `‖d_{i,t}‖ ≤ G_f + √m * Λ_max * G_g`
(`norm_primalPseudoGrad_le`). Here `lemma_consensus_recur` uses
`G_d = G_f + Real.sqrt m * Λ_max * G_g`, while `lemma_consensus_recur_single_constraint` recovers
`G_f + Λ_max * G_g` when `m = 1`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2602_10452

/-! ### 1. Primal and Dual Consensus Dispersions and Recursions -/

section ConsensusRecursion

/-- Squared network-wide primal consensus dispersion `∑ i, ‖x_{i,t} - x̄_t‖ ^ 2`. -/
noncomputable def primalConsensusDispersionSq {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) : ℝ :=
  Optimization.consensusDispersionSq (dopbcPrimalSeq X f g W α Λ_max x₀ t)

/-- Definitional unfolding of `primalConsensusDispersionSq`. -/
theorem primalConsensusDispersionSq_def {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    primalConsensusDispersionSq X f g W α Λ_max x₀ t =
      Optimization.consensusDispersionSq (dopbcPrimalSeq X f g W α Λ_max x₀ t) := rfl

/-- Nonnegativity of `primalConsensusDispersionSq`. -/
theorem primalConsensusDispersionSq_nonneg {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    0 ≤ primalConsensusDispersionSq X f g W α Λ_max x₀ t :=
  Optimization.consensusDispersionSq_nonneg _

/-- Euclidean network-wide primal consensus dispersion `√(∑ i, ‖x_{i,t} - x̄_t‖ ^ 2)`. -/
noncomputable def primalConsensusDispersion {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) : ℝ :=
  Optimization.consensusDispersion (dopbcPrimalSeq X f g W α Λ_max x₀ t)

/-- Definitional unfolding of `primalConsensusDispersion`. -/
theorem primalConsensusDispersion_def {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    primalConsensusDispersion X f g W α Λ_max x₀ t =
      Optimization.consensusDispersion (dopbcPrimalSeq X f g W α Λ_max x₀ t) := rfl

/-- Nonnegativity of `primalConsensusDispersion`. -/
theorem primalConsensusDispersion_nonneg {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    0 ≤ primalConsensusDispersion X f g W α Λ_max x₀ t :=
  Optimization.consensusDispersion_nonneg _

/-- Squaring `primalConsensusDispersion` recovers `primalConsensusDispersionSq`. -/
@[simp]
theorem primalConsensusDispersion_sq {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    primalConsensusDispersion X f g W α Λ_max x₀ t ^ 2 =
      primalConsensusDispersionSq X f g W α Λ_max x₀ t :=
  Optimization.consensusDispersion_sq _

/-- Squared network-wide dual consensus dispersion `∑ i, ‖λ_{i,t} - λ̄_t‖ ^ 2`. -/
noncomputable def dualConsensusDispersionSq {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) : ℝ :=
  Optimization.consensusDispersionSq (dopbcDualSeq X f g W α Λ_max x₀ t)

/-- Definitional unfolding of `dualConsensusDispersionSq`. -/
theorem dualConsensusDispersionSq_def {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dualConsensusDispersionSq X f g W α Λ_max x₀ t =
      Optimization.consensusDispersionSq (dopbcDualSeq X f g W α Λ_max x₀ t) := rfl

/-- Nonnegativity of `dualConsensusDispersionSq`. -/
theorem dualConsensusDispersionSq_nonneg {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    0 ≤ dualConsensusDispersionSq X f g W α Λ_max x₀ t :=
  Optimization.consensusDispersionSq_nonneg _

/-- Initial vanishing of `dualConsensusDispersionSq` at `t = 0`. -/
@[simp]
theorem dualConsensusDispersionSq_zero {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
    dualConsensusDispersionSq X f g W α Λ_max x₀ 0 = 0 := by
  rw [dualConsensusDispersionSq_def, dopbcDualSeq_zero, Optimization.consensusDispersionSq_zero]

/-- Euclidean network-wide dual consensus dispersion `√(∑ i, ‖λ_{i,t} - λ̄_t‖ ^ 2)`. -/
noncomputable def dualConsensusDispersion {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) : ℝ :=
  Optimization.consensusDispersion (dopbcDualSeq X f g W α Λ_max x₀ t)

/-- Definitional unfolding of `dualConsensusDispersion`. -/
theorem dualConsensusDispersion_def {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dualConsensusDispersion X f g W α Λ_max x₀ t =
      Optimization.consensusDispersion (dopbcDualSeq X f g W α Λ_max x₀ t) := rfl

/-- Nonnegativity of `dualConsensusDispersion`. -/
theorem dualConsensusDispersion_nonneg {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    0 ≤ dualConsensusDispersion X f g W α Λ_max x₀ t :=
  Optimization.consensusDispersion_nonneg _

/-- Squaring `dualConsensusDispersion` recovers `dualConsensusDispersionSq`. -/
@[simp]
theorem dualConsensusDispersion_sq {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    dualConsensusDispersion X f g W α Λ_max x₀ t ^ 2 =
      dualConsensusDispersionSq X f g W α Λ_max x₀ t :=
  Optimization.consensusDispersion_sq _

/-- Initial vanishing of `dualConsensusDispersion` at `t = 0`. -/
@[simp]
theorem dualConsensusDispersion_zero {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i)) (f : ℕ → JointSpace d → ℝ)
    (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin N) (Fin N) ℝ)
    (α : ℕ → ℝ) (Λ_max : ℝ) (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) :
    dualConsensusDispersion X f g W α Λ_max x₀ 0 = 0 := by
  rw [dualConsensusDispersion_def, dopbcDualSeq_zero, Optimization.consensusDispersion_zero]

private noncomputable def primalStepVec {N m : ℕ} {d : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (AgentSpace d i))
    (f : ℕ → JointSpace d → ℝ) (g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (Λ_max : ℝ)
    (x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d) (t : ℕ) :
    PiLp 2 fun _ : Fin N ↦ JointSpace d :=
  WithLp.toLp 2 fun i ↦ Optimization.blockSingle i
    (primalPseudoGrad (f t) (g t) i (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)
      (dopbcConsensusDualSeq X f g W α Λ_max x₀ t i))

private lemma dopbcPrimalSeq_succ_eq_metricProj {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) (t : ℕ) :
    dopbcPrimalSeq X f g W α Λ_max x₀ (t + 1) =
      WithLp.toLp 2 fun i ↦ Optimization.metricProj (jointActionSet X)
        (Matrix.kronIdMap W (dopbcPrimalSeq X f g W α Λ_max x₀ t) i -
          α t • primalStepVec X f g W α Λ_max x₀ t i) := by
  have hxhat := dopbcConsensusPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex
    f g hW.doublyStochastic α Λ_max hx₀ t
  ext i; rw [dopbcPrimalSeq_succ]; dsimp only
  rw [primalBeliefUpdate_eq_metricProj hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex (hxhat i)]; rfl

private lemma consensusDispersionSq_primalStepVec_le {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) :
    Optimization.consensusDispersionSq (primalStepVec X f g W α Λ_max x₀ t) ≤
      (N : ℝ) * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 := by
  have hxhat := dopbcConsensusPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex
    f g hW.doublyStochastic α Λ_max hx₀ t
  have hlamhat := dopbcConsensusDualSeq_mem X f g hW.doublyStochastic α
    hinst.dual_bound_nonneg x₀ t
  refine (Optimization.consensusDispersionSq_le_sum_norm_sq _).trans ?_
  calc ∑ i : Fin N, ‖primalStepVec X f g W α Λ_max x₀ t i‖ ^ 2
      ≤ ∑ _ : Fin N, (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        change ‖Optimization.blockSingle i _‖ ≤ G_f + Real.sqrt m * Λ_max * G_g
        rw [Optimization.norm_blockSingle]
        exact norm_primalPseudoGrad_le hinst.dual_bound_nonneg hinst.grad_bounds_nonneg.2
          (f t) (g t) i (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i) (hlamhat i)
          (hinst.cost_grad_bound t ht _ (hxhat i)) (hinst.constraint_jac_bound t ht _ (hxhat i))
    _ = (N : ℝ) * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 := by simp

/-- One-step quadratic primal consensus error recursion: for any `β > 0` and `t < T`, the
squared primal consensus dispersion satisfies
`δ_{x,t+1}^2 ≤ (1 + β) * σ^2 * δ_{x,t}^2 + (1 + 1 / β) * α_t^2 * N * G_d^2`
with `G_d = G_f + √m * Λ_max * G_g`. -/
theorem lemma_consensus_recur {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) {β : ℝ} (hβ : 0 < β) :
    primalConsensusDispersionSq X f g W α Λ_max x₀ (t + 1) ≤
      (1 + β) * σ ^ 2 * primalConsensusDispersionSq X f g W α Λ_max x₀ t +
        (1 + 1 / β) * (α t) ^ 2 * (N : ℝ) * (G_f + Real.sqrt m * Λ_max * G_g) ^ 2 := by
  let G_d : ℝ := G_f + Real.sqrt m * Λ_max * G_g
  let p := primalStepVec X f g W α Λ_max x₀ t
  have hbase := Optimization.consensusDispersionSq_proj_kronIdMap_sub_le
    hW.doublyStochastic hW.posSemidef hinst.nonempty_jointActionSet
    hinst.isClosed_jointActionSet hinst.convex_jointActionSet hβ (α t)
    (dopbcPrimalSeq X f g W α Λ_max x₀ t) p
  rw [← dopbcPrimalSeq_succ_eq_metricProj hinst hW α hx₀ t] at hbase
  have hlam2 := pow_le_pow_left₀ hW.secondLargestEigenvalueMax_nonneg
    hW.secondLargestEigenvalueMax_le 2
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam2 (by linarith : 0 ≤ 1 + β))
    (primalConsensusDispersionSq_nonneg X f g W α Λ_max x₀ t)
  have h2 : (1 + 1 / β) * (α t) ^ 2 * Optimization.consensusDispersionSq p ≤
      (1 + 1 / β) * (α t) ^ 2 * (N : ℝ) * G_d ^ 2 :=
    (mul_le_mul_of_nonneg_left (consensusDispersionSq_primalStepVec_le hinst hW α hx₀ ht)
      (by positivity : 0 ≤ (1 + 1 / β) * (α t) ^ 2)).trans_eq (by ring)
  exact hbase.trans (add_le_add h1 h2)

/-- Single-constraint specialization (`m = 1`) of `lemma_consensus_recur`, where the gradient
bound simplifies to `G_d = G_f + Λ_max * G_g`. -/
theorem lemma_consensus_recur_single_constraint {N m T : ℕ} (hm : m = 1)
    {d : Fin N → ℕ} {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) {β : ℝ} (hβ : 0 < β) :
    primalConsensusDispersionSq X f g W α Λ_max x₀ (t + 1) ≤
      (1 + β) * σ ^ 2 * primalConsensusDispersionSq X f g W α Λ_max x₀ t +
        (1 + 1 / β) * (α t) ^ 2 * (N : ℝ) * (G_f + Λ_max * G_g) ^ 2 := by
  subst hm; simpa using lemma_consensus_recur hinst hW α hx₀ ht hβ

/-- Triangle-inequality linear one-step recursion for Euclidean primal consensus dispersion:
`δ_{x,t+1} ≤ σ * δ_{x,t} + |α_t| * √N * (G_f + √m * Λ_max * G_g)`. -/
theorem norm_primal_consensus_recur {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ)
    {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) :
    primalConsensusDispersion X f g W α Λ_max x₀ (t + 1) ≤
      σ * primalConsensusDispersion X f g W α Λ_max x₀ t +
        |α t| * Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) := by
  let G_d : ℝ := G_f + Real.sqrt m * Λ_max * G_g
  let p := primalStepVec X f g W α Λ_max x₀ t
  have hGd_nn : 0 ≤ G_d := add_nonneg hinst.grad_bounds_nonneg.1
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) hinst.dual_bound_nonneg)
      hinst.grad_bounds_nonneg.2)
  have hbase := Optimization.consensusDispersion_proj_kronIdMap_sub_le
    hW.doublyStochastic hW.posSemidef hinst.nonempty_jointActionSet
    hinst.isClosed_jointActionSet hinst.convex_jointActionSet (α t)
    (dopbcPrimalSeq X f g W α Λ_max x₀ t) p
  rw [← dopbcPrimalSeq_succ_eq_metricProj hinst hW α hx₀ t] at hbase
  have h1 := mul_le_mul_of_nonneg_right hW.secondLargestEigenvalueMax_le
    (primalConsensusDispersion_nonneg X f g W α Λ_max x₀ t)
  have hp : Optimization.consensusDispersion p ≤ Real.sqrt N * G_d := by
    rw [Optimization.consensusDispersion_def]
    calc Real.sqrt (Optimization.consensusDispersionSq p)
        ≤ Real.sqrt ((N : ℝ) * G_d ^ 2) :=
          Real.sqrt_le_sqrt (consensusDispersionSq_primalStepVec_le hinst hW α hx₀ ht)
      _ = Real.sqrt N * G_d := by
          rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hGd_nn]
  have h2 : |α t| * Optimization.consensusDispersion p ≤ |α t| * Real.sqrt N * G_d :=
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_eq (by ring)
  exact hbase.trans (add_le_add h1 h2)

/-- Triangle-inequality linear one-step recursion for Euclidean dual consensus dispersion:
`δ_{λ,t+1} ≤ σ * δ_{λ,t} + |α_t| * √N * constraintNormBound T X g`. -/
theorem norm_dual_consensus_recur {N m T : ℕ} {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ)
    (α : ℕ → ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X)
    {t : ℕ} (ht : t < T) :
    dualConsensusDispersion X f g W α Λ_max x₀ (t + 1) ≤
      σ * dualConsensusDispersion X f g W α Λ_max x₀ t +
        |α t| * Real.sqrt N * constraintNormBound T X g := by
  let G_val := constraintNormBound T X g
  have hGval : 0 ≤ G_val := constraintNormBound_nonneg T X g
  let q : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ g t (dopbcConsensusPrimalSeq X f g W α Λ_max x₀ t i)
  have hsucc : dopbcDualSeq X f g W α Λ_max x₀ (t + 1) =
      WithLp.toLp 2 fun i ↦ Optimization.metricProj (Optimization.dualBox m Λ_max)
        (Matrix.kronIdMap W (dopbcDualSeq X f g W α Λ_max x₀ t) i - (-α t) • q i) := by
    ext i; rw [dopbcDualSeq_succ]; dsimp only; simp only [neg_smul, sub_neg_eq_add]; rfl
  have hbase := Optimization.consensusDispersion_proj_kronIdMap_sub_le
    hW.doublyStochastic hW.posSemidef (Optimization.nonempty_dualBox hinst.dual_bound_nonneg)
    (Optimization.isClosed_dualBox m Λ_max) (Optimization.convex_dualBox m Λ_max)
    (-α t) (dopbcDualSeq X f g W α Λ_max x₀ t) q
  rw [← hsucc, abs_neg] at hbase
  have hxhat := dopbcConsensusPrimalSeq_mem hinst.action_nonempty
    (fun j ↦ (hinst.action_compact j).isClosed) hinst.action_convex
    f g hW.doublyStochastic α Λ_max hx₀ t
  have hq_sq : Optimization.consensusDispersionSq q ≤ (N : ℝ) * G_val ^ 2 :=
    (Optimization.consensusDispersionSq_le_sum_norm_sq q).trans
      ((Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_constraint_le_constraintNormBound hinst ht (hxhat i)) 2).trans_eq (by simp [G_val]))
  have hq : Optimization.consensusDispersion q ≤ Real.sqrt N * G_val := by
    rw [Optimization.consensusDispersion_def]
    calc Real.sqrt (Optimization.consensusDispersionSq q)
        ≤ Real.sqrt ((N : ℝ) * G_val ^ 2) := Real.sqrt_le_sqrt hq_sq
      _ = Real.sqrt N * G_val := by
          rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hGval]
  have h1 := mul_le_mul_of_nonneg_right hW.secondLargestEigenvalueMax_le
    (dualConsensusDispersion_nonneg X f g W α Λ_max x₀ t)
  have h2 : |α t| * Optimization.consensusDispersion q ≤ |α t| * Real.sqrt N * G_val :=
    (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_eq (by ring)
  exact hbase.trans (add_le_add h1 h2)

private lemma sum_le_of_linear_contraction_lt {δ : ℕ → ℝ} {σ A : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hnonneg : ∀ t, 0 ≤ δ t) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hA : 0 ≤ A)
    (c : ℝ) (hstep : ∀ t < T, δ (t + 1) ≤ σ * δ t + (T : ℝ) ^ (-c) * A) :
    ∑ t ∈ Finset.range T, δ t ≤ δ 0 / (1 - σ) + (A / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
  let δ' : ℕ → ℝ := fun t ↦ if t < T then δ t else 0
  let η : ℝ := (T : ℝ) ^ (-c) * A
  have hη : 0 ≤ η := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _) hA
  have hnonneg' : ∀ t, 0 ≤ δ' t := fun t ↦ by dsimp [δ']; split_ifs; exacts [hnonneg t, le_rfl]
  have hstep' : ∀ t, δ' (t + 1) ≤ σ * δ' t + η := fun t ↦ by
    dsimp [δ']; split_ifs with h1 h2
    · exact hstep t h2
    · omega
    · exact add_nonneg (mul_nonneg hσ0 (hnonneg t)) hη
    · exact add_nonneg (mul_nonneg hσ0 le_rfl) hη
  have hsum := Optimization.sum_le_of_linear_contraction hnonneg' hstep' hσ1 T
  have hsum_eq : ∑ t ∈ Finset.range T, δ' t = ∑ t ∈ Finset.range T, δ t :=
    Finset.sum_congr rfl fun t ht ↦ by
      dsimp [δ']; split_ifs; exacts [rfl, absurd (Finset.mem_range.mp ht) ‹_›]
  have h0_eq : δ' 0 = δ 0 := by dsimp [δ']; split_ifs; exacts [rfl, by omega]
  rw [hsum_eq, h0_eq] at hsum
  have hrhs : (T : ℝ) * η / (1 - σ) = (A / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
    calc (T : ℝ) * ((T : ℝ) ^ (-c) * A) / (1 - σ)
        = (A / (1 - σ)) * ((T : ℝ) ^ (-c) * (T : ℝ)) := by ring
      _ = (A / (1 - σ)) * (T : ℝ) ^ (1 - c) := by rw [Optimization.tpow_neg_mul_nat_eq hT c]
  linarith

/-- Cumulative primal consensus dispersion bound under constant step size `α t = (T : ℝ) ^ (-c)`
for `1 ≤ T`. -/
theorem sum_primal_consensus_dispersion_le {N m T : ℕ} (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) :
    ∑ t ∈ Finset.range T, primalConsensusDispersion X f g W α Λ_max x₀ t ≤
      primalConsensusDispersion X f g W α Λ_max x₀ 0 / (1 - σ) +
        (Real.sqrt N * (G_f + Real.sqrt m * Λ_max * G_g) / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
  have hGd_nn : 0 ≤ G_f + Real.sqrt m * Λ_max * G_g := add_nonneg hinst.grad_bounds_nonneg.1
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) hinst.dual_bound_nonneg)
      hinst.grad_bounds_nonneg.2)
  refine sum_le_of_linear_contraction_lt hT
    (primalConsensusDispersion_nonneg X f g W α Λ_max x₀)
    hW.nonneg_sigma hW.spectral_gap_lt_one (mul_nonneg (Real.sqrt_nonneg N) hGd_nn) c fun t ht ↦ ?_
  have hrec := norm_primal_consensus_recur hinst hW α hx₀ ht
  rw [hα t ht, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)] at hrec; linarith

/-- Cumulative dual consensus dispersion bound under constant step size `α t = (T : ℝ) ^ (-c)`
for `1 ≤ T`, using initial vanishing `dualConsensusDispersion ... 0 = 0` and
`constraintNormBound T X g`. -/
theorem sum_dual_consensus_dispersion_le {N m T : ℕ} (hT : 1 ≤ T) {d : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (AgentSpace d i)} {f : ℕ → JointSpace d → ℝ}
    {g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin m)} {D G_f G_g Λ_max : ℝ}
    (hinst : IsRegularOnlineInstance T X f g D G_f G_g Λ_max)
    {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} {σ : ℝ}
    (hW : IsNetworkConsensusMatrix G W σ) (α : ℕ → ℝ) (c : ℝ)
    (hα : ∀ t < T, α t = (T : ℝ) ^ (-c)) {x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦ jointActionSet X) :
    ∑ t ∈ Finset.range T, dualConsensusDispersion X f g W α Λ_max x₀ t ≤
      (Real.sqrt N * constraintNormBound T X g / (1 - σ)) * (T : ℝ) ^ (1 - c) := by
  have hsum := sum_le_of_linear_contraction_lt hT
    (dualConsensusDispersion_nonneg X f g W α Λ_max x₀)
    hW.nonneg_sigma hW.spectral_gap_lt_one
    (mul_nonneg (Real.sqrt_nonneg N) (constraintNormBound_nonneg T X g)) c fun t ht ↦ ?_
  · rw [dualConsensusDispersion_zero, zero_div, zero_add] at hsum; exact hsum
  · have hrec := norm_dual_consensus_recur hinst hW α hx₀ ht
    rw [hα t ht, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)] at hrec; linarith

end ConsensusRecursion

end Papers.arxiv_2602_10452
