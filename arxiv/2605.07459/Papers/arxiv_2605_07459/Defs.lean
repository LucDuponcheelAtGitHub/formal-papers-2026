module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Alipasha
   Montaseri, Ali Shafiee, "On the Complexity of Discounted Robust MDPs with $L_p$ Uncertainty
   Sets", arXiv:2605.07459, https://arxiv.org/abs/2605.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.RobustMDP
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Order.Compact

/-!
# Preliminaries: Discounted RMDPs, RMCs, $L_p$ Uncertainty Sets, and Policy Iteration

This module formalizes the foundational definitions and algorithmic specifications from Section 2
(`preliminaries.tex`) and Section 3 (`results.tex`) of Asadi, Chatterjee, Montaseri, and Shafiee,
*On the Complexity of Discounted Robust MDPs with $L_p$ Uncertainty Sets* (`arXiv:2605.07459`):

* Markov Chains (`MarkovChain`), Robust Markov Chains (`RMC` as 4-tuples `(S, c, succ, P)`),
  and $(s, a)$-rectangular Robust Markov Decision Processes (`RMDP` as 5-tuples
  `(S, c, A, succ, P)` with explicit successor sets `succ(s, a) ⊆ S`).
* Infinite-horizon discounted payoff `Disc(ω) = ∑' t, γ ^ t * c(s_t)`, positional agent and
  adversary policies, optimal value minimax identity `v*_R(s) = ⨅ σ, ⨆ τ, E_s^{σ,τ}[Disc]`,
  and optimal policy predicates.
* $L_1$, $L_∞$, and $L_p$ ($p ∈ ℕ, p ≥ 1$) transition uncertainty balls around a nominal
  distribution `p̂_s ∈ Δ(succ(s))` with radius `δ(s) ≥ 0` (`results.tex`, Assumption).
* Policy Iteration algorithms `RMDP-PI` (Algorithm 1, `algo:RMDPPI`) and `RMC-PI`
  (Algorithm 2, `algo:RMCPI`) with exact termination characterizations `σ^t = σ^{t-1} ↔
  v^{t-1} = v*` and `τ^t = τ^{t-1} ↔ v^{t-1} = v*`.
-/

public section

universe u v

namespace Papers.arxiv_2605_07459

open Finset Matrix PaperLib PaperLib.MarkovDecision Topology

/-! ### Runs, Markov Chains, RMCs, and RMDPs (`preliminaries.tex`) -/

/-- Infinite-horizon discounted cost `Disc(ω) = ∑' t : ℕ, γ ^ t * c (ω t)` of a state trajectory
`ω : ℕ → S` (`preliminaries.tex`, line 24). -/
@[expose]
noncomputable def discountedTrajectoryCost {S : Type u} (cost : S → ℝ) (γ : ℝ) (ω : ℕ → S) : ℝ :=
  ∑' t : ℕ, (γ ^ t) * cost (ω t)

/-- A finite-state **Markov Chain** `M = (S, c, P)` (`preliminaries.tex`, line 48). -/
@[ext]
structure MarkovChain (S : Type u) [Fintype S] where
  /-- Per-step state cost `c : S → ℝ`. -/
  cost : S → ℝ
  /-- Fixed transition probabilities `P : S → Δ(S)`. -/
  trans : S → S → ℝ
  /-- Each row `trans s` is a probability distribution on `S`. -/
  trans_prob : ∀ s, IsProbDist (trans s)

namespace MarkovChain

variable {S : Type u} [Fintype S] (M : MarkovChain S)

/-- Transition matrix of a Markov chain. -/
@[expose]
def transMatrix : Matrix S S ℝ :=
  Matrix.of M.trans

theorem isRowStochastic_transMatrix : IsRowStochastic M.transMatrix :=
  M.trans_prob

/-- Discounted value vector `v*_M = (I - γ P)⁻¹ c = ∑' t, γ ^ t P^t c` of a Markov chain. -/
@[expose]
noncomputable def value [DecidableEq S] (γ : ℝ) : S → ℝ :=
  (1 - γ • M.transMatrix)⁻¹ *ᵥ M.cost

theorem value_eq_discountedValue [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.value γ = discountedValue M.transMatrix γ M.cost :=
  (M.isRowStochastic_transMatrix.discountedValue_eq_resolvent hγ₀ hγ₁ M.cost).symm

end MarkovChain

/-- Probability distributions supported on a given successor set `succ ⊆ S`:
`Δ(succ) = {p ∈ Δ(S) | ∀ s' ∉ succ, p s' = 0}`. -/
@[expose]
def simplexOnSucc {S : Type u} [Fintype S] (succ : Finset S) : Set (S → ℝ) :=
  {p : S → ℝ | IsProbDist p ∧ ∀ s', s' ∉ succ → p s' = 0}

theorem mem_simplexOnSucc_sum {S : Type u} [Fintype S] {succ : Finset S} {p : S → ℝ}
    (hp : p ∈ simplexOnSucc succ) : ∑ s' ∈ succ, p s' = 1 := by
  rw [← hp.1.2]
  exact sum_subset (subset_univ succ) fun s' _ hs' ↦ hp.2 s' hs'

theorem isClosed_simplexOnSucc {S : Type u} [Fintype S] (succ : Finset S) :
    IsClosed (simplexOnSucc succ) := by
  have heq : simplexOnSucc succ =
      {p : S → ℝ | IsProbDist p} ∩ ⋂ s' : {x : S // x ∉ succ}, {p : S → ℝ | p s'.1 = 0} := by
    ext p
    simp [simplexOnSucc]
  rw [heq]
  exact isCompact_setOf_isProbDist.isClosed.inter
    (isClosed_iInter fun s' ↦ isClosed_eq (continuous_apply s'.1) continuous_const)

theorem isCompact_simplexOnSucc {S : Type u} [Fintype S] (succ : Finset S) :
    IsCompact (simplexOnSucc succ) :=
  isCompact_setOf_isProbDist.of_isClosed_subset (isClosed_simplexOnSucc succ) fun _ hp ↦ hp.1

/-- A **Robust Markov Chain (RMC)** `M = (S, c, succ, P)` (`preliminaries.tex`, line 43). -/
@[ext]
structure RMC (S : Type u) [Fintype S] where
  /-- Per-step state cost `c : S → ℝ`. -/
  cost : S → ℝ
  /-- Allowed successor states `succ(s) ⊆ S`. -/
  succ : S → Finset S
  /-- Compact nonempty transition uncertainty set `P(s) ⊆ Δ(succ(s))`. -/
  uncertainty : S → Set (S → ℝ)
  /-- Every `p ∈ P(s)` is a probability distribution on `S`. -/
  uncertainty_prob : ∀ s p, p ∈ uncertainty s → IsProbDist p
  /-- Every `p ∈ P(s)` is supported on `succ(s)`. -/
  uncertainty_supp : ∀ s p, p ∈ uncertainty s → ∀ s', s' ∉ succ s → p s' = 0
  /-- Each `P(s)` is nonempty. -/
  uncertainty_nonempty : ∀ s, (uncertainty s).Nonempty
  /-- Each `P(s)` is compact. -/
  uncertainty_compact : ∀ s, IsCompact (uncertainty s)

namespace RMC

variable {S : Type u} [Fintype S] (M : RMC S)

/-- Underlying `PaperLib.MarkovDecision.RobustMarkovChain` of an `RMC`. -/
@[expose]
def toRobustMarkovChain : RobustMarkovChain S where
  cost := M.cost
  uncertainty := M.uncertainty
  uncertainty_prob := M.uncertainty_prob
  uncertainty_nonempty := M.uncertainty_nonempty
  uncertainty_compact := M.uncertainty_compact

/-- Every state has at least one successor because `P(s) ⊆ Δ(succ(s))` is nonempty. -/
theorem succ_nonempty (s : S) : (M.succ s).Nonempty := by
  obtain ⟨p, hp⟩ := M.uncertainty_nonempty s
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have h1 : ∑ s' ∈ M.succ s, p s' = 1 :=
    mem_simplexOnSucc_sum ⟨M.uncertainty_prob s p hp, M.uncertainty_supp s p hp⟩
  rw [hemp, sum_empty] at h1
  norm_num at h1

/-- Positional adversary policy feasibility `∀ s, τ s ∈ P(s)`. -/
abbrev IsFeasiblePolicy (τ : S → S → ℝ) : Prop :=
  M.toRobustMarkovChain.IsFeasiblePolicy τ

/-- Discounted value vector `v^τ = (I - γ P^τ)⁻¹ c` of an adversary policy `τ`. -/
noncomputable abbrev policyValue [DecidableEq S] (γ : ℝ) (τ : S → S → ℝ) : S → ℝ :=
  M.toRobustMarkovChain.policyValue γ τ

/-- Robust Bellman operator `(T v)_s = c_s + γ sup_{p ∈ P(s)} p ⬝ᵥ v` of an RMC. -/
noncomputable abbrev bellmanOp (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  M.toRobustMarkovChain.bellmanOp γ v

/-- Unique optimal value vector `v*_M` of an RMC (`preliminaries.tex`, line 43). -/
noncomputable abbrev optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  M.toRobustMarkovChain.optimalValue hγ₀ hγ₁

/-- An adversary policy `τ*` is optimal if it is feasible and achieves `v^(τ*) = v*_M`. -/
@[expose]
def IsOptimalAdversaryPolicy [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ : S → S → ℝ) : Prop :=
  M.IsFeasiblePolicy τ ∧ M.policyValue γ τ = M.optimalValue hγ₀ hγ₁

/-- Minimax (supremum over positional adversary policies) characterization of `v*_M`. -/
theorem optimalValue_eq_iSup [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    M.optimalValue hγ₀ hγ₁ s =
      ⨆ τ : {τ : S → S → ℝ // M.IsFeasiblePolicy τ}, M.policyValue γ τ.1 s := by
  obtain ⟨τ_opt, hfeas, hval, -⟩ := M.toRobustMarkovChain.exists_optimalPolicy hγ₀ hγ₁
  have : Nonempty {τ : S → S → ℝ // M.IsFeasiblePolicy τ} := ⟨⟨τ_opt, hfeas⟩⟩
  have hb : BddAbove (Set.range fun τ : {τ : S → S → ℝ // M.IsFeasiblePolicy τ} ↦
      M.policyValue γ τ.1 s) := by
    refine ⟨M.optimalValue hγ₀ hγ₁ s, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact M.toRobustMarkovChain.policyValue_le_optimalValue hγ₀ hγ₁ τ.2 s
  refine le_antisymm ?_ ?_
  · have hval_s : M.policyValue γ τ_opt s = M.optimalValue hγ₀ hγ₁ s := congr_fun hval s
    rw [← hval_s]
    exact le_ciSup hb ⟨τ_opt, hfeas⟩
  · exact ciSup_le fun τ ↦ M.toRobustMarkovChain.policyValue_le_optimalValue hγ₀ hγ₁ τ.2 s

/-- Conservative greedy adversary update step in Algorithm 2 (`RMC-PI`, `results.tex`, lines
68–71): `τ'` greedily maximizes `p ⬝ᵥ v` on `P(s)` and retains `τ s` whenever `τ s` already
attains the maximum, ensuring `τ' = τ ↔ v^τ = v*`. -/
@[expose]
def IsConservativeGreedyStep (v : S → ℝ) (τ τ' : S → S → ℝ) : Prop :=
  M.toRobustMarkovChain.IsGreedyAdversaryStep v τ' ∧
    ∀ s, τ s ∈ M.uncertainty s → τ s ⬝ᵥ v = worstCaseExpect (M.uncertainty s) v → τ' s = τ s

theorem exists_conservativeGreedyStep (v : S → ℝ) (τ : S → S → ℝ) :
    ∃ τ' : S → S → ℝ, M.IsConservativeGreedyStep v τ τ' := by
  classical
  have hex : ∀ s, ∃ p ∈ M.uncertainty s, p ⬝ᵥ v = worstCaseExpect (M.uncertainty s) v := by
    intro s
    obtain ⟨p, hp, heq, -⟩ := exists_mem_worstCaseExpect (M.uncertainty_compact s)
      (M.uncertainty_nonempty s) v
    exact ⟨p, hp, heq⟩
  choose p hp heq using hex
  let τ' : S → S → ℝ := fun s ↦
    if τ s ∈ M.uncertainty s ∧ τ s ⬝ᵥ v = worstCaseExpect (M.uncertainty s) v then τ s else p s
  refine ⟨τ', ⟨fun s ↦ ?_, fun s ↦ ?_⟩, fun s hmem hmax ↦ ite_eq_left ⟨hmem, hmax⟩⟩
  · dsimp only [τ']
    split_ifs with h
    · exact h.1
    · exact hp s
  · dsimp only [τ']
    split_ifs with h
    · exact h.2
    · exact heq s

/-- Termination criterion for `RMC-PI`: a conservative greedy step from `v^τ` repeats `τ` if and
only if `τ` is already optimal (`v^τ = v*_M`). -/
theorem conservativeGreedyStep_eq_self_iff [DecidableEq S] {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {τ τ' : S → S → ℝ} (hτ : M.IsFeasiblePolicy τ)
    (hstep : M.IsConservativeGreedyStep (M.policyValue γ τ) τ τ') :
    τ' = τ ↔ M.policyValue γ τ = M.optimalValue hγ₀.le hγ₁ := by
  constructor
  · rintro rfl
    have hfp : M.bellmanOp γ (M.policyValue γ τ') = M.policyValue γ τ' := by
      ext s
      have h1 := M.toRobustMarkovChain.policyValue_apply_eq hγ₀.le hγ₁ hτ s
      have h2 := hstep.1.2 s
      change M.policyValue γ τ' s = M.cost s + γ * (τ' s ⬝ᵥ M.policyValue γ τ') at h1
      change τ' s ⬝ᵥ M.policyValue γ τ' =
        worstCaseExpect (M.uncertainty s) (M.policyValue γ τ') at h2
      change M.cost s + γ * worstCaseExpect (M.uncertainty s) (M.policyValue γ τ') =
        M.policyValue γ τ' s
      rw [← h2, ← h1]
    exact (M.toRobustMarkovChain.existsUnique_fixedPt_bellmanOp hγ₀.le hγ₁).unique hfp
      (M.toRobustMarkovChain.bellmanOp_optimalValue hγ₀.le hγ₁)
  · intro hopt
    ext s s'
    have hkeep : τ' s = τ s := by
      apply hstep.2 s (hτ s)
      have h1 := M.toRobustMarkovChain.policyValue_apply_eq hγ₀.le hγ₁ hτ s
      have h2 := congr_fun (M.toRobustMarkovChain.bellmanOp_optimalValue hγ₀.le hγ₁) s
      change M.policyValue γ τ s = M.cost s + γ * (τ s ⬝ᵥ M.policyValue γ τ) at h1
      change M.cost s + γ * worstCaseExpect (M.uncertainty s) (M.optimalValue hγ₀.le hγ₁) =
        M.optimalValue hγ₀.le hγ₁ s at h2
      rw [hopt] at h1 ⊢
      nlinarith
    rw [hkeep]

/-- Execution trace of Algorithm 2 (`RMC-PI`, `results.tex`, lines 54–75). -/
@[expose]
def IsPolicyIterationRun [DecidableEq S] {γ : ℝ} (_hγ₀ : 0 ≤ γ) (_hγ₁ : γ < 1)
    (τ : ℕ → S → S → ℝ) : Prop :=
  M.IsFeasiblePolicy (τ 0) ∧
    ∀ t, M.IsConservativeGreedyStep (M.policyValue γ (τ t)) (τ t) (τ (t + 1))

end RMC

/-- An **$(s, a)$-rectangular Robust Markov Decision Process (RMDP)**
`R = (S, c, A, succ, P)` (`preliminaries.tex`, line 6). -/
@[ext]
structure RMDP (S : Type u) (A : Type v) [Fintype S] where
  /-- Per-step state cost `c : S → ℝ`. -/
  cost : S → ℝ
  /-- Allowed successor states `succ(s, a) ⊆ S`. -/
  succ : S → A → Finset S
  /-- Compact nonempty transition uncertainty set `P(s, a) ⊆ Δ(succ(s, a))`. -/
  uncertainty : S → A → Set (S → ℝ)
  /-- Every `p ∈ P(s, a)` is a probability distribution on `S`. -/
  uncertainty_prob : ∀ s a p, p ∈ uncertainty s a → IsProbDist p
  /-- Every `p ∈ P(s, a)` is supported on `succ(s, a)`. -/
  uncertainty_supp : ∀ s a p, p ∈ uncertainty s a → ∀ s', s' ∉ succ s a → p s' = 0
  /-- Each `P(s, a)` is nonempty. -/
  uncertainty_nonempty : ∀ s a, (uncertainty s a).Nonempty
  /-- Each `P(s, a)` is compact. -/
  uncertainty_compact : ∀ s a, IsCompact (uncertainty s a)

namespace RMDP

variable {S : Type u} {A : Type v} [Fintype S] (R : RMDP S A)

/-- Underlying `PaperLib.MarkovDecision.RobustMDP` of an `RMDP`. -/
@[expose]
def toRobustMDP : RobustMDP S A where
  cost := R.cost
  uncertainty := R.uncertainty
  uncertainty_prob := R.uncertainty_prob
  uncertainty_nonempty := R.uncertainty_nonempty
  uncertainty_compact := R.uncertainty_compact

/-- Induced RMC `R^σ` obtained by fixing a positional agent policy `σ : S → A`
(`appendix_theorem1.tex`, line 3). -/
@[expose]
def inducedRMC (σ : S → A) : RMC S where
  cost := R.cost
  succ s := R.succ s (σ s)
  uncertainty s := R.uncertainty s (σ s)
  uncertainty_prob s := R.uncertainty_prob s (σ s)
  uncertainty_supp s := R.uncertainty_supp s (σ s)
  uncertainty_nonempty s := R.uncertainty_nonempty s (σ s)
  uncertainty_compact s := R.uncertainty_compact s (σ s)

/-- Worst-case value vector `v^σ` of a positional agent policy `σ : S → A`. -/
noncomputable abbrev agentPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (σ : S → A) :
    S → ℝ :=
  R.toRobustMDP.agentPolicyValue hγ₀ hγ₁ σ

/-- Expected discounted cost vector `E^{σ, τ}[Disc] = (I - γ P^{σ, τ})⁻¹ c` of a positional
agent policy `σ : S → A` and positional adversary policy `τ : S → A → S → ℝ`. -/
@[expose]
noncomputable def jointPolicyValue [DecidableEq S] (γ : ℝ) (σ : S → A)
    (τ : S → A → S → ℝ) : S → ℝ :=
  (R.inducedRMC σ).policyValue γ (fun s ↦ τ s (σ s))

/-- Conservative greedy agent update step in Algorithm 1 (`RMDP-PI`, `results.tex`, lines 45–48):
`σ'` minimizes `worstCaseExpect (P(s, a)) v` and keeps `σ s` whenever `σ s` already attains the
minimum, guaranteeing `σ' = σ ↔ v^σ = v*`. -/
@[expose]
def IsConservativeGreedyStep (v : S → ℝ) (σ σ' : S → A) : Prop :=
  R.toRobustMDP.IsGreedyAgentStep v σ' ∧
    ∀ s, (∀ b, worstCaseExpect (R.uncertainty s (σ s)) v ≤ worstCaseExpect (R.uncertainty s b) v) →
      σ' s = σ s

theorem exists_conservativeGreedyStep [Finite A] [Nonempty A] (v : S → ℝ) (σ : S → A) :
    ∃ σ' : S → A, R.IsConservativeGreedyStep v σ σ' := by
  classical
  cases nonempty_fintype A
  choose a_min _ ha_min using fun s ↦ R.toRobustMDP.exists_action_bellmanOp 0 v s
  let σ' : S → A := fun s ↦
    if ∀ b, worstCaseExpect (R.uncertainty s (σ s)) v ≤ worstCaseExpect (R.uncertainty s b) v then
      σ s
    else
      a_min s
  refine ⟨σ', ?_, fun s h ↦ ite_eq_left h⟩
  intro s b
  dsimp only [σ']
  split_ifs with h
  · exact h b
  · exact ha_min s b

section FiniteActions

variable [Fintype A] [Nonempty A]

/-- Robust Bellman optimality operator `(T v)_s = c_s + γ min_{a ∈ A} sup_{p ∈ P(s, a)} p ⬝ᵥ v`. -/
noncomputable abbrev bellmanOp (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  R.toRobustMDP.bellmanOp γ v

/-- Unique optimal value vector `v*_R` of an RMDP (`preliminaries.tex`, line 32). -/
noncomputable abbrev optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  R.toRobustMDP.optimalValue hγ₀ hγ₁

/-- An agent policy `σ*` is optimal if `v^(σ*) = v*_R` (`preliminaries.tex`, line 39). -/
@[expose]
def IsOptimalAgentPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (σ : S → A) : Prop :=
  R.agentPolicyValue hγ₀ hγ₁ σ = R.optimalValue hγ₀ hγ₁

/-- Minimax value identity `v*_R(s) = ⨅ σ, ⨆ τ, E_s^{σ, τ}[Disc]` (`preliminaries.tex`, Eq. (1)). -/
theorem optimalValue_eq_inf_sup [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    R.optimalValue hγ₀ hγ₁ s =
      ⨅ σ : S → A,
        ⨆ τ : {τ : S → A → S → ℝ // ∀ s' a, τ s' a ∈ R.uncertainty s' a},
          R.jointPolicyValue γ σ τ.1 s := by
  have hsup_eq : ∀ σ : S → A,
      (⨆ τ : {τ : S → A → S → ℝ // ∀ s' a, τ s' a ∈ R.uncertainty s' a},
        R.jointPolicyValue γ σ τ.1 s) = R.agentPolicyValue hγ₀ hγ₁ σ s := by
    intro σ
    obtain ⟨τ_br, hbr_feas, hbr_val, -⟩ :=
      (R.inducedRMC σ).toRobustMarkovChain.exists_optimalPolicy hγ₀ hγ₁
    classical
    let τ_full : S → A → S → ℝ := fun s' a ↦
      if a = σ s' then τ_br s' else (R.uncertainty_nonempty s' a).some
    have hfull_mem : ∀ s' a, τ_full s' a ∈ R.uncertainty s' a := by
      intro s' a
      dsimp only [τ_full]
      split_ifs with h
      · subst h; exact hbr_feas s'
      · exact (R.uncertainty_nonempty s' a).some_mem
    have : Nonempty {τ : S → A → S → ℝ // ∀ s' a, τ s' a ∈ R.uncertainty s' a} :=
      ⟨⟨τ_full, hfull_mem⟩⟩
    have hb : BddAbove (Set.range
        fun τ : {τ : S → A → S → ℝ // ∀ s' a, τ s' a ∈ R.uncertainty s' a} ↦
          R.jointPolicyValue γ σ τ.1 s) := by
      refine ⟨R.agentPolicyValue hγ₀ hγ₁ σ s, ?_⟩
      rintro _ ⟨τ, rfl⟩
      exact (R.inducedRMC σ).toRobustMarkovChain.policyValue_le_optimalValue hγ₀ hγ₁
        (fun s' ↦ τ.2 s' (σ s')) s
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun τ ↦
        (R.inducedRMC σ).toRobustMarkovChain.policyValue_le_optimalValue hγ₀ hγ₁
          (fun s' ↦ τ.2 s' (σ s')) s
    · have hmatch : R.jointPolicyValue γ σ τ_full s = R.agentPolicyValue hγ₀ hγ₁ σ s := by
        have hfun : (fun s' ↦ τ_full s' (σ s')) = τ_br := funext fun _ ↦ ite_eq_left rfl
        unfold jointPolicyValue
        rw [hfun]
        exact congr_fun hbr_val s
      rw [← hmatch]
      exact le_ciSup hb ⟨τ_full, hfull_mem⟩
  simp_rw [hsup_eq]
  obtain ⟨σ_opt, hσ_opt, -⟩ := R.toRobustMDP.exists_optimalAgentPolicy hγ₀ hγ₁
  have hb_inf : BddBelow (Set.range fun σ : S → A ↦ R.agentPolicyValue hγ₀ hγ₁ σ s) :=
    ⟨R.optimalValue hγ₀ hγ₁ s, by
      rintro _ ⟨σ, rfl⟩; exact R.toRobustMDP.optimalValue_le_agentPolicyValue hγ₀ hγ₁ σ s⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun σ ↦ R.toRobustMDP.optimalValue_le_agentPolicyValue hγ₀ hγ₁ σ s
  · have h1 := ciInf_le hb_inf σ_opt
    have hopt_s : R.agentPolicyValue hγ₀ hγ₁ σ_opt s = R.optimalValue hγ₀ hγ₁ s :=
      congr_fun hσ_opt s
    rwa [hopt_s] at h1

/-- Termination criterion for `RMDP-PI`: a conservative greedy step from `v^σ` repeats `σ` if and
only if `σ` is already an optimal agent policy (`v^σ = v*_R`). -/
theorem conservativeGreedyStep_eq_self_iff {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {σ σ' : S → A} (hstep : R.IsConservativeGreedyStep (R.agentPolicyValue hγ₀.le hγ₁ σ) σ σ') :
    σ' = σ ↔ R.agentPolicyValue hγ₀.le hγ₁ σ = R.optimalValue hγ₀.le hγ₁ := by
  constructor
  · rintro rfl
    have hfp : R.bellmanOp γ (R.agentPolicyValue hγ₀.le hγ₁ σ') =
        R.agentPolicyValue hγ₀.le hγ₁ σ' := by
      ext s
      have hb := R.toRobustMDP.agentPolicyValue_bellman hγ₀.le hγ₁ σ' s
      change R.agentPolicyValue hγ₀.le hγ₁ σ' s =
        R.cost s + γ * worstCaseExpect (R.uncertainty s (σ' s))
          (R.agentPolicyValue hγ₀.le hγ₁ σ') at hb
      have hinf : univ.inf' univ_nonempty
          (fun a ↦ worstCaseExpect (R.uncertainty s a) (R.agentPolicyValue hγ₀.le hγ₁ σ')) =
          worstCaseExpect (R.uncertainty s (σ' s)) (R.agentPolicyValue hγ₀.le hγ₁ σ') :=
        le_antisymm (inf'_le _ (mem_univ (σ' s))) (le_inf' _ _ fun b _ ↦ hstep.1 s b)
      change R.cost s + γ * univ.inf' univ_nonempty
        (fun a ↦ worstCaseExpect (R.uncertainty s a) (R.agentPolicyValue hγ₀.le hγ₁ σ')) =
        R.agentPolicyValue hγ₀.le hγ₁ σ' s
      rw [hinf]
      exact hb.symm
    exact (R.toRobustMDP.existsUnique_fixedPt_bellmanOp hγ₀.le hγ₁).unique hfp
      (R.toRobustMDP.bellmanOp_optimalValue hγ₀.le hγ₁)
  · intro hopt
    ext s
    apply hstep.2 s
    intro b
    have hb := R.toRobustMDP.agentPolicyValue_bellman hγ₀.le hγ₁ σ s
    have hle := R.toRobustMDP.bellmanOp_le_action hγ₀.le (R.optimalValue hγ₀.le hγ₁) s b
    rw [R.toRobustMDP.bellmanOp_optimalValue hγ₀.le hγ₁] at hle
    change R.agentPolicyValue hγ₀.le hγ₁ σ s =
      R.cost s + γ * worstCaseExpect (R.uncertainty s (σ s)) (R.agentPolicyValue hγ₀.le hγ₁ σ) at hb
    change R.optimalValue hγ₀.le hγ₁ s ≤
      R.cost s + γ * worstCaseExpect (R.uncertainty s b) (R.optimalValue hγ₀.le hγ₁) at hle
    rw [hopt] at hb ⊢
    nlinarith

/-- Execution trace of Algorithm 1 (`RMDP-PI`, `results.tex`, lines 29–52). -/
@[expose]
def IsPolicyIterationRun {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (σ : ℕ → S → A) : Prop :=
  ∀ t, R.IsConservativeGreedyStep (R.agentPolicyValue hγ₀ hγ₁ (σ t)) (σ t) (σ (t + 1))

end FiniteActions

end RMDP

/-! ### Assumption (`results.tex`, lines 138–140): $L_1$, $L_∞$, and $L_p$ Uncertainty Balls -/

/-- $L_1$ uncertainty ball `{p ∈ Δ(succ) | ∑_{s' ∈ succ} |p_{s'} - p̂_{s'}| ≤ δ}` around a
nominal distribution `p̂` on `succ`. -/
@[expose]
def l1BallSet {S : Type u} [Fintype S] (succ : Finset S) (pHat : S → ℝ) (δ : ℝ) : Set (S → ℝ) :=
  {p ∈ simplexOnSucc succ | ∑ s' ∈ succ, |p s' - pHat s'| ≤ δ}

/-- $L_∞$ uncertainty ball `{p ∈ Δ(succ) | ∀ s' ∈ succ, |p_{s'} - p̂_{s'}| ≤ δ}` around a
nominal distribution `p̂` on `succ`. -/
@[expose]
def linfBallSet {S : Type u} [Fintype S] (succ : Finset S) (pHat : S → ℝ) (δ : ℝ) : Set (S → ℝ) :=
  {p ∈ simplexOnSucc succ | ∀ s' ∈ succ, |p s' - pHat s'| ≤ δ}

/-- $L_p$ uncertainty ball `{p ∈ Δ(succ) | (∑_{s' ∈ succ} |p_{s'} - p̂_{s'}|^p)^(1/p) ≤ δ}`
around a nominal distribution `p̂` on `succ` (`results.tex`, line 139). -/
@[expose]
noncomputable def lpBallSet {S : Type u} [Fintype S] (pExp : ℕ) (succ : Finset S) (pHat : S → ℝ)
    (δ : ℝ) : Set (S → ℝ) :=
  {p ∈ simplexOnSucc succ | (∑ s' ∈ succ, |p s' - pHat s'| ^ pExp) ^ (1 / (pExp : ℝ)) ≤ δ}

/-- Equivalence between `(∑ |p - p̂|^p)^(1/p) ≤ δ` and `∑ |p - p̂|^p ≤ δ^p` for `p ≥ 1`, `δ ≥ 0`. -/
theorem mem_lpBallSet_iff_sum_pow_le {S : Type u} [Fintype S] {pExp : ℕ} (hpExp : 1 ≤ pExp)
    {succ : Finset S} {pHat : S → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {p : S → ℝ} :
    p ∈ lpBallSet pExp succ pHat δ ↔
      p ∈ simplexOnSucc succ ∧ ∑ s' ∈ succ, |p s' - pHat s'| ^ pExp ≤ δ ^ pExp := by
  simp only [lpBallSet, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ ?_
  set S_sum := ∑ s' ∈ succ, |p s' - pHat s'| ^ pExp
  have hS_nonneg : 0 ≤ S_sum := sum_nonneg fun s' _ ↦ pow_nonneg (abs_nonneg _) pExp
  have hp_pos : (0 : ℝ) < (pExp : ℝ) := by exact_mod_cast hpExp
  constructor
  · intro hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_nonneg _) hle hp_pos.le
    rw [← Real.rpow_mul hS_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow
  · intro hle
    have hpow := Real.rpow_le_rpow hS_nonneg hle (by positivity : 0 ≤ 1 / (pExp : ℝ))
    rw [← Real.rpow_natCast δ pExp, ← Real.rpow_mul hδ, mul_one_div_cancel hp_pos.ne',
      Real.rpow_one] at hpow
    exact hpow

theorem pHat_mem_l1BallSet {S : Type u} [Fintype S] {succ : Finset S} {pHat : S → ℝ} {δ : ℝ}
    (hpHat : pHat ∈ simplexOnSucc succ) (hδ : 0 ≤ δ) :
    pHat ∈ l1BallSet succ pHat δ :=
  ⟨hpHat, by simp [hδ]⟩

theorem pHat_mem_linfBallSet {S : Type u} [Fintype S] {succ : Finset S} {pHat : S → ℝ} {δ : ℝ}
    (hpHat : pHat ∈ simplexOnSucc succ) (hδ : 0 ≤ δ) :
    pHat ∈ linfBallSet succ pHat δ :=
  ⟨hpHat, fun _ _ ↦ by simp [hδ]⟩

theorem pHat_mem_lpBallSet {S : Type u} [Fintype S] {pExp : ℕ} (hpExp : 1 ≤ pExp)
    {succ : Finset S} {pHat : S → ℝ} {δ : ℝ}
    (hpHat : pHat ∈ simplexOnSucc succ) (hδ : 0 ≤ δ) :
    pHat ∈ lpBallSet pExp succ pHat δ := by
  rw [mem_lpBallSet_iff_sum_pow_le hpExp hδ]
  refine ⟨hpHat, ?_⟩
  have h0 : ∑ s' ∈ succ, |pHat s' - pHat s'| ^ pExp = 0 :=
    sum_eq_zero fun _ _ ↦ by simp [zero_pow (by omega : pExp ≠ 0)]
  rw [h0]
  exact pow_nonneg hδ pExp

private lemma continuous_finset_sum_real {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using continuous_const
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

theorem isCompact_l1BallSet {S : Type u} [Fintype S] (succ : Finset S) (pHat : S → ℝ) (δ : ℝ) :
    IsCompact (l1BallSet succ pHat δ) := by
  refine (isCompact_simplexOnSucc succ).of_isClosed_subset ?_ (fun _ hp ↦ hp.1)
  have heq : l1BallSet succ pHat δ =
      simplexOnSucc succ ∩ {p : S → ℝ | ∑ s' ∈ succ, |p s' - pHat s'| ≤ δ} := rfl
  rw [heq]
  refine (isClosed_simplexOnSucc succ).inter (isClosed_le ?_ continuous_const)
  exact continuous_finset_sum_real succ _ fun s' _ ↦
    ((continuous_apply s').sub continuous_const).abs

theorem isCompact_linfBallSet {S : Type u} [Fintype S] (succ : Finset S) (pHat : S → ℝ) (δ : ℝ) :
    IsCompact (linfBallSet succ pHat δ) := by
  refine (isCompact_simplexOnSucc succ).of_isClosed_subset ?_ (fun _ hp ↦ hp.1)
  have heq : linfBallSet succ pHat δ =
      simplexOnSucc succ ∩ ⋂ s' : {x : S // x ∈ succ}, {p : S → ℝ | |p s'.1 - pHat s'.1| ≤ δ} := by
    ext p
    simp [linfBallSet]
  rw [heq]
  refine (isClosed_simplexOnSucc succ).inter (isClosed_iInter fun s' ↦ ?_)
  exact isClosed_le (((continuous_apply s'.1).sub continuous_const).abs) continuous_const

theorem isCompact_lpBallSet {S : Type u} [Fintype S] {pExp : ℕ} (hpExp : 1 ≤ pExp)
    (succ : Finset S) (pHat : S → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsCompact (lpBallSet pExp succ pHat δ) := by
  refine (isCompact_simplexOnSucc succ).of_isClosed_subset ?_ (fun _ hp ↦ hp.1)
  have heq : lpBallSet pExp succ pHat δ =
      simplexOnSucc succ ∩ {p : S → ℝ | ∑ s' ∈ succ, |p s' - pHat s'| ^ pExp ≤ δ ^ pExp} := by
    ext p
    exact mem_lpBallSet_iff_sum_pow_le hpExp hδ
  rw [heq]
  refine (isClosed_simplexOnSucc succ).inter (isClosed_le ?_ continuous_const)
  exact continuous_finset_sum_real succ _ fun s' _ ↦
    (((continuous_apply s').sub continuous_const).abs).pow pExp

/-- Canonical `L_1`-ball RMC constructor from nominal distributions `p̂_s ∈ Δ(succ(s))` and radii
`δ_s ≥ 0`. -/
@[expose]
def mkL1RMC {S : Type u} [Fintype S] (cost : S → ℝ) (succ : S → Finset S)
    (pHat : S → S → ℝ) (δ : S → ℝ)
    (hpHat : ∀ s, pHat s ∈ simplexOnSucc (succ s)) (hδ : ∀ s, 0 ≤ δ s) : RMC S where
  cost := cost
  succ := succ
  uncertainty s := l1BallSet (succ s) (pHat s) (δ s)
  uncertainty_prob _ _ hp := hp.1.1
  uncertainty_supp _ _ hp := hp.1.2
  uncertainty_nonempty s := ⟨pHat s, pHat_mem_l1BallSet (hpHat s) (hδ s)⟩
  uncertainty_compact s := isCompact_l1BallSet (succ s) (pHat s) (δ s)

/-- Canonical `L_∞`-ball RMC constructor from nominal distributions `p̂_s ∈ Δ(succ(s))` and radii
`δ_s ≥ 0`. -/
@[expose]
def mkLinfRMC {S : Type u} [Fintype S] (cost : S → ℝ) (succ : S → Finset S)
    (pHat : S → S → ℝ) (δ : S → ℝ)
    (hpHat : ∀ s, pHat s ∈ simplexOnSucc (succ s)) (hδ : ∀ s, 0 ≤ δ s) : RMC S where
  cost := cost
  succ := succ
  uncertainty s := linfBallSet (succ s) (pHat s) (δ s)
  uncertainty_prob _ _ hp := hp.1.1
  uncertainty_supp _ _ hp := hp.1.2
  uncertainty_nonempty s := ⟨pHat s, pHat_mem_linfBallSet (hpHat s) (hδ s)⟩
  uncertainty_compact s := isCompact_linfBallSet (succ s) (pHat s) (δ s)

/-- Canonical `L_p`-ball RMC constructor (`p ≥ 1`) from nominal distributions `p̂_s ∈ Δ(succ(s))`
and radii `δ_s ≥ 0`. -/
@[expose]
noncomputable def mkLpRMC {S : Type u} [Fintype S] (pExp : ℕ) (hpExp : 1 ≤ pExp)
    (cost : S → ℝ) (succ : S → Finset S) (pHat : S → S → ℝ) (δ : S → ℝ)
    (hpHat : ∀ s, pHat s ∈ simplexOnSucc (succ s)) (hδ : ∀ s, 0 ≤ δ s) : RMC S where
  cost := cost
  succ := succ
  uncertainty s := lpBallSet pExp (succ s) (pHat s) (δ s)
  uncertainty_prob _ _ hp := hp.1.1
  uncertainty_supp _ _ hp := hp.1.2
  uncertainty_nonempty s := ⟨pHat s, pHat_mem_lpBallSet hpExp (hpHat s) (hδ s)⟩
  uncertainty_compact s := isCompact_lpBallSet hpExp (succ s) (pHat s) (hδ s)

end Papers.arxiv_2605_07459
