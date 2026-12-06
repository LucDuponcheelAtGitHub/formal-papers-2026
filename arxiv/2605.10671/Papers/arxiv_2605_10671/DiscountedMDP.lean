module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phalguni Nanda, Zaiwei Chen, "Natural
   Policy Gradient as Doubly Smoothed Policy Iteration: A Bellman-Operator Framework",
   arXiv:2605.10671 (v1), https://arxiv.org/abs/2605.10671. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import PaperLib.InformationTheory.Entropy.Shannon
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted MDPs, Smoothed Bellman Operators, and DSPI / NPG / PDA Equivalence

Formalization of the discounted Markov decision process foundations, $Q$-Bellman operators,
policy iteration convergence, smoothed Bellman operators, doubly smoothed policy iteration (DSPI),
natural policy gradient (NPG), policy dual averaging (PDA), and the exact equivalence between NPG,
PDA, and DSPI.

## Main declarations

- `IsDiscountedMDP`, `vFunc`, `qFunc`, `vStar`, `qStar`, `stateActionKernel`, `trajQFunc`,
  `trajQFunc_eq_qFunc`: discounted MDP model, value/$Q$-functions, bounds, and trajectory-series
  equivalence.
- `bellmanQ`, `optBellmanQ`, `IsPIBellman`, `IsPIExplicit`, `pi_qFunc_mono`,
  `norm_qStar_sub_qFunc_le_of_isPIBellman`, `norm_vStar_sub_vFunc_le_of_isPIExplicit`,
  `norm_vStar_sub_vFunc_le_of_isPIBellman_reachable`: $Q$-Bellman operators and policy iteration
  convergence.
- `smoothRegField`, `smoothBellmanQ`, `smoothOptBellmanQ`, `norm_smoothBellmanQ_sub_le`,
  `smoothBellmanQ_mono`, `norm_smoothOptBellmanQ_sub_le`, `smoothOptBellmanQ_mono`: smoothed
  Bellman operators, Lipschitz contractions, and monotonicity.
- `dspiQbar`, `dspiEta`, `IsDSPIBellman`, `IsDSPIExplicit`, `IsNPG`, `isNPG_iff_gibbs`, `npgSeq`,
  `isNPG_npgSeq`, `isDSPIExplicit_of_isNPG`, `isNPG_of_isDSPIExplicit_shannon`, `IsPDA`,
  `isDSPIExplicit_of_isPDA`, `alpha_schedule_beta_eq`, `dspi_geom_sum_eq`: DSPI, NPG, PDA, and
  their equivalence.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2605.10671v1`):
- Section 2 and Section 2.1: discounted MDP setup, $Q$-Bellman operators, and policy iteration.
- Section 2.2 and Section 3: NPG, DSPI, PDA, and the DSPI–NPG–PDA equivalence.
- Appendices B.1 and B.2: policy iteration convergence and smoothed Bellman operator properties.
- Appendix B.3: stepsize correspondence (`alpha_schedule_beta_eq`) and geometric-sum identity
  (`dspi_geom_sum_eq`).

## Formalization Notes

None for the formalized definitions and results below; `IsPIBellman` requires either the explicit
greedy condition (`IsPIExplicit`) or state reachability to control the value gap `vStar - vFunc`
at every state.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_10671

section Helpers
private lemma abs_apply_le_norm2 {S A : Type*} [Fintype S] [Fintype A] (f : S → A → ℝ)
    (s : S) (a : A) : |f s a| ≤ ‖f‖ := by
  have h1 := norm_le_pi_norm f s; have h2 := norm_le_pi_norm (f s) a
  rw [Real.norm_eq_abs] at h2; exact h2.trans h1

private lemma sum_pmf_mul_const {ι : Type*} [Fintype ι] (p : PMF ι) (c : ℝ) :
    ∑ i : ι, (p i).toReal * c = c := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma sum_pmf_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, f i ≤ C) : ∑ i : ι, (p i).toReal * f i ≤ C :=
  (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg).trans_eq
    (sum_pmf_mul_const p C)

private lemma abs_sum_pmf_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, |f i| ≤ C) : |∑ i : ι, (p i).toReal * f i| ≤ C := by
  calc |∑ i : ι, (p i).toReal * f i|
      ≤ ∑ i : ι, |(p i).toReal * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, (p i).toReal * C := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg
    _ = C := sum_pmf_mul_const p C

private lemma one_add_mul_inv_one_sub {γ : ℝ} (hγ₁ : γ < 1) :
    1 + γ * (1 - γ)⁻¹ = (1 - γ)⁻¹ := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'; field_simp [h1γ]; ring
end Helpers

/-! ### Discounted MDP Model and Trajectory Representation -/

section DiscountedModel

/-- Predicate expressing that `(S, A, P, r, γ)` is a discounted MDP with rewards in `[0, 1]`
and discount factor `γ ∈ (0, 1)`. -/
def IsDiscountedMDP {S A : Type*} (_P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) : Prop :=
  (∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) ∧ 0 < γ ∧ γ < 1

lemma isDiscountedMDP_def {S A : Type*} (_P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) :
    IsDiscountedMDP _P r γ = ((∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) ∧ 0 < γ ∧ γ < 1) := (rfl)

@[simp, grind =]
lemma isDiscountedMDP_iff {S A : Type*} (_P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) :
    IsDiscountedMDP _P r γ ↔ (∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) ∧ 0 < γ ∧ γ < 1 := Iff.rfl

/-- Reward lower bound `0 ≤ r s a` from `IsDiscountedMDP`. -/
lemma IsDiscountedMDP.reward_nonneg {S A : Type*} {_P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ}
    (h : IsDiscountedMDP _P r γ) (s : S) (a : A) : 0 ≤ r s a := (h.1 s a).1

/-- Reward upper bound `r s a ≤ 1` from `IsDiscountedMDP`. -/
lemma IsDiscountedMDP.reward_le_one {S A : Type*} {_P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ}
    (h : IsDiscountedMDP _P r γ) (s : S) (a : A) : r s a ≤ 1 := (h.1 s a).2

/-- Strict positivity `0 < γ` from `IsDiscountedMDP`. -/
lemma IsDiscountedMDP.gamma_pos {S A : Type*} {_P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ}
    (h : IsDiscountedMDP _P r γ) : 0 < γ := h.2.1

/-- Nonnegativity `0 ≤ γ` from `IsDiscountedMDP`. -/
lemma IsDiscountedMDP.gamma_nonneg {S A : Type*} {_P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ}
    (h : IsDiscountedMDP _P r γ) : 0 ≤ γ := h.2.1.le

/-- Upper bound `γ < 1` from `IsDiscountedMDP`. -/
lemma IsDiscountedMDP.gamma_lt_one {S A : Type*} {_P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ}
    (h : IsDiscountedMDP _P r γ) : γ < 1 := h.2.2

section ValueDefs
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Value function $V^\pi : S \to \mathbb{R}$ of a randomized stationary policy $\pi$. -/
def vFunc {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : S → ℝ :=
  ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ π

lemma vFunc_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    vFunc P r hγ₀ hγ₁ π = ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ π := (rfl)

@[simp, grind =] lemma vFunc_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    vFunc P r hγ₀ hγ₁ π s = ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ π s := (rfl)

/-- State-action $Q$-function $Q^\pi : S \to A \to \mathbb{R}$ of a randomized policy $\pi$. -/
def qFunc {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P r γ (vFunc P r hγ₀ hγ₁ π) s a

lemma qFunc_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : qFunc P r hγ₀ hγ₁ π =
    fun s a ↦ ProbabilityTheory.bellmanActionVal P r γ (vFunc P r hγ₀ hγ₁ π) s a := (rfl)

@[simp, grind =] lemma qFunc_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) : qFunc P r hγ₀ hγ₁ π s a =
      ProbabilityTheory.bellmanActionVal P r γ (vFunc P r hγ₀ hγ₁ π) s a := (rfl)

/-- Expressing $V^\pi(s)$ as the $\pi(s)$-expectation of $Q^\pi(s, \cdot)$. -/
theorem vFunc_eq_sum_qFunc {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    vFunc P r hγ₀ hγ₁ π s = ∑ a : A, (π s a).toReal * qFunc P r hγ₀ hγ₁ π s a := by
  have hfp := congr_fun (ProbabilityTheory.randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π) s
  rw [ProbabilityTheory.randPolicyBellmanOp_apply] at hfp; exact hfp.symm

section OptimalDefs
variable [Nonempty A]

/-- Optimal value function $V^* : S \to \mathbb{R}$. -/
def vStar {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ := ProbabilityTheory.optValue P r hγ₀ hγ₁

lemma vStar_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    vStar P r hγ₀ hγ₁ = ProbabilityTheory.optValue P r hγ₀ hγ₁ := (rfl)

@[simp, grind =] lemma vStar_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    vStar P r hγ₀ hγ₁ s = ProbabilityTheory.optValue P r hγ₀ hγ₁ s := (rfl)

/-- Optimal $Q$-function $Q^* : S \to A \to \mathbb{R}$. -/
def qStar {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P r γ (vStar P r hγ₀ hγ₁) s a

lemma qStar_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : qStar P r hγ₀ hγ₁ =
    fun s a ↦ ProbabilityTheory.bellmanActionVal P r γ (vStar P r hγ₀ hγ₁) s a := (rfl)

@[simp, grind =] lemma qStar_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    qStar P r hγ₀ hγ₁ s a =
      ProbabilityTheory.bellmanActionVal P r γ (vStar P r hγ₀ hγ₁) s a := (rfl)

/-- Expressing $V^*(s)$ as $\max_{a \in A} Q^*(s, a)$. -/
theorem vStar_eq_sup'_qStar {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    vStar P r hγ₀ hγ₁ s = Finset.univ.sup' Finset.univ_nonempty (qStar P r hγ₀ hγ₁ s) := by
  have hfp := congr_fun (ProbabilityTheory.optBellmanOp_optValue P r hγ₀ hγ₁) s
  rw [ProbabilityTheory.optBellmanOp_apply] at hfp
  exact hfp.symm

/-- Policy value optimality inequality $V^\pi \le V^*$. -/
theorem vFunc_le_vStar {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    vFunc P r hγ₀ hγ₁ π ≤ vStar P r hγ₀ hγ₁ :=
  ProbabilityTheory.randPolicyValue_le_optValue P r hγ₀ hγ₁ π

/-- Action-value optimality inequality $Q^\pi \le Q^*$. -/
theorem qFunc_le_qStar {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    qFunc P r hγ₀ hγ₁ π ≤ qStar P r hγ₀ hγ₁ := fun s a ↦
  ProbabilityTheory.bellmanActionVal_mono P r hγ₀ (vFunc_le_vStar P r hγ₀ hγ₁ π) s a

/-- One-step contraction bound $\|Q^* - Q^\pi\|_\infty \le \gamma \|V^* - V^\pi\|_\infty$. -/
theorem norm_qStar_sub_qFunc_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ π‖ ≤
      γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ π‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, qStar_apply, qFunc_apply,
    ProbabilityTheory.bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def]
  have hsub : r s a + γ * ∑ s' : S, (P s a s').toReal * vStar P r hγ₀ hγ₁ s' -
      (r s a + γ * ∑ s' : S, (P s a s').toReal * vFunc P r hγ₀ hγ₁ π s') =
      γ * ∑ s' : S, (P s a s').toReal * (vStar P r hγ₀ hγ₁ s' - vFunc P r hγ₀ hγ₁ π s') := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (P s a) fun s' ↦ ?_) hγ₀
  simpa [Pi.sub_apply, Real.norm_eq_abs] using
    norm_le_pi_norm (vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ π) s'
end OptimalDefs

section Bounds
variable {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)

/-- Nonnegativity $0 \le V^\pi(s)$ for a discounted MDP with nonnegative rewards. -/
theorem vFunc_nonneg (π : S → PMF A) (s : S) :
    0 ≤ vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one π s := by
  refine ProbabilityTheory.le_randPolicyValue_of_le_randPolicyBellmanOp
    P r hmdp.gamma_nonneg hmdp.gamma_lt_one π (v := 0) (fun s' ↦ ?_) s
  rw [Pi.zero_apply, ProbabilityTheory.randPolicyBellmanOp_apply]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (by
    rw [ProbabilityTheory.bellmanActionVal_zero_val]; exact hmdp.reward_nonneg s' a)

/-- Upper bound $V^\pi(s) \le (1 - \gamma)^{-1}$ for a discounted MDP with rewards in $[0, 1]$. -/
theorem vFunc_le_inv (π : S → PMF A) (s : S) :
    vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one π s ≤ (1 - γ)⁻¹ := by
  refine ProbabilityTheory.randPolicyValue_le_of_randPolicyBellmanOp_le
    P r hmdp.gamma_nonneg hmdp.gamma_lt_one π (v := Function.const S (1 - γ)⁻¹) (fun s' ↦ ?_) s
  rw [ProbabilityTheory.randPolicyBellmanOp_apply, Function.const_apply]
  refine sum_pmf_mul_le (π s') fun a ↦ ?_
  rw [ProbabilityTheory.bellmanActionVal_def,
    show ∑ s'' : S, (P s' a s'').toReal * Function.const S (1 - γ)⁻¹ s'' = (1 - γ)⁻¹ from
      sum_pmf_mul_const (P s' a) _]
  linarith [hmdp.reward_le_one s' a, one_add_mul_inv_one_sub hmdp.gamma_lt_one]

/-- Nonnegativity $0 \le Q^\pi(s, a)$ for a discounted MDP with nonnegative rewards. -/
theorem qFunc_nonneg (π : S → PMF A) (s : S) (a : A) :
    0 ≤ qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one π s a := by
  rw [qFunc_apply, ProbabilityTheory.bellmanActionVal_def]
  exact add_nonneg (hmdp.reward_nonneg s a) (mul_nonneg hmdp.gamma_nonneg
    (Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (vFunc_nonneg P r hmdp π s')))

/-- Upper bound $Q^\pi(s, a) \le (1 - \gamma)^{-1}$ for rewards in $[0, 1]$. -/
theorem qFunc_le_inv (π : S → PMF A) (s : S) (a : A) :
    qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one π s a ≤ (1 - γ)⁻¹ := by
  rw [qFunc_apply, ProbabilityTheory.bellmanActionVal_def]
  have hsum := sum_pmf_mul_le (P s a) (vFunc_le_inv P r hmdp π)
  have hmul := mul_le_mul_of_nonneg_left hsum hmdp.gamma_nonneg
  linarith [hmdp.reward_le_one s a, one_add_mul_inv_one_sub hmdp.gamma_lt_one]

/-- Nonnegativity $0 \le V^*(s)$ for a discounted MDP with nonnegative rewards. -/
theorem vStar_nonneg [Nonempty A] (s : S) :
    0 ≤ vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s :=
  (vFunc_nonneg P r hmdp (fun _ ↦ PMF.pure (Classical.arbitrary A)) s).trans
    (vFunc_le_vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one _ s)

/-- Upper bound $V^*(s) \le (1 - \gamma)^{-1}$ for rewards in $[0, 1]$. -/
theorem vStar_le_inv [Nonempty A] (s : S) :
    vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s ≤ (1 - γ)⁻¹ := by
  refine ProbabilityTheory.optValue_le_of_optBellmanOp_le
    P r hmdp.gamma_nonneg hmdp.gamma_lt_one (v := Function.const S (1 - γ)⁻¹) (fun s' ↦ ?_) s
  rw [ProbabilityTheory.optBellmanOp_apply, Function.const_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
  rw [ProbabilityTheory.bellmanActionVal_def,
    show ∑ s'' : S, (P s' a s'').toReal * Function.const S (1 - γ)⁻¹ s'' = (1 - γ)⁻¹ from
      sum_pmf_mul_const (P s' a) _]
  linarith [hmdp.reward_le_one s' a, one_add_mul_inv_one_sub hmdp.gamma_lt_one]

/-- Nonnegativity $0 \le Q^*(s, a)$ for a discounted MDP with nonnegative rewards. -/
theorem qStar_nonneg [Nonempty A] (s : S) (a : A) :
    0 ≤ qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s a :=
  (qFunc_nonneg P r hmdp (fun _ ↦ PMF.pure a) s a).trans
    (qFunc_le_qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one _ s a)

/-- Upper bound $Q^*(s, a) \le (1 - \gamma)^{-1}$ for rewards in $[0, 1]$. -/
theorem qStar_le_inv [Nonempty A] (s : S) (a : A) :
    qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s a ≤ (1 - γ)⁻¹ := by
  rw [qStar_apply, ProbabilityTheory.bellmanActionVal_def]
  have hsum := sum_pmf_mul_le (P s a) (vStar_le_inv P r hmdp)
  have hmul := mul_le_mul_of_nonneg_left hsum hmdp.gamma_nonneg
  linarith [hmdp.reward_le_one s a, one_add_mul_inv_one_sub hmdp.gamma_lt_one]

/-- Value-gap bound $\|V^* - V^\pi\|_\infty \le (1 - \gamma)^{-1}$ for a discounted MDP. -/
theorem norm_vStar_sub_vFunc_le [Nonempty A] (π : S → PMF A) :
    ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
        vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one π‖ ≤ (1 - γ)⁻¹ := by
  have h1γ : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hmdp.gamma_lt_one).le
  refine (pi_norm_le_iff_of_nonneg h1γ).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (vFunc_le_vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one π s))]
  linarith [vStar_le_inv P r hmdp s, vFunc_nonneg P r hmdp π s]

/-- Action-value gap bound $\|Q^* - Q^\pi\|_\infty \le (1 - \gamma)^{-1}$ for a discounted MDP. -/
theorem norm_qStar_sub_qFunc_le_inv [Nonempty A] (π : S → PMF A) :
    ‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
        qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one π‖ ≤ (1 - γ)⁻¹ := by
  have h1γ : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hmdp.gamma_lt_one).le
  refine (pi_norm_le_iff_of_nonneg h1γ).mpr fun s ↦ (pi_norm_le_iff_of_nonneg h1γ).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (qFunc_le_qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one π s a))]
  linarith [qStar_le_inv P r hmdp s a, qFunc_nonneg P r hmdp π s a]
end Bounds

end ValueDefs
end DiscountedModel

/-! ### Q-Bellman Operators and Policy Iteration Convergence -/

section QBellmanDefs
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Policy $Q$-Bellman operator $\mathcal{H}^\pi$ acting on $S \to A \to \mathbb{R}$. -/
def bellmanQ (γ : ℝ) (π : S → PMF A) (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * Q s' a'

lemma bellmanQ_def (γ : ℝ) (π : S → PMF A) (Q : S → A → ℝ) :
    bellmanQ P r γ π Q = fun s a ↦
      r s a + γ * ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * Q s' a' := (rfl)

@[simp, grind =]
lemma bellmanQ_apply (γ : ℝ) (π : S → PMF A) (Q : S → A → ℝ) (s : S) (a : A) :
    bellmanQ P r γ π Q s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * Q s' a' := (rfl)

/-- Fixed-point equation $\mathcal{H}^\pi(Q^\pi) = Q^\pi$. -/
@[simp, grind =]
theorem bellmanQ_qFunc {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    bellmanQ P r γ π (qFunc P r hγ₀ hγ₁ π) = qFunc P r hγ₀ hγ₁ π := by
  ext s a
  rw [bellmanQ_apply, qFunc_apply, ProbabilityTheory.bellmanActionVal_def]
  congr 2
  exact Finset.sum_congr rfl fun s' _ ↦ by rw [vFunc_eq_sum_qFunc P r hγ₀ hγ₁ π s']

/-- Uniqueness of the fixed point of $\mathcal{H}^\pi$: if $\mathcal{H}^\pi(Q) = Q$ then
$Q = Q^\pi$. -/
theorem qFunc_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) {Q : S → A → ℝ}
    (hQ : bellmanQ P r γ π Q = Q) : Q = qFunc P r hγ₀ hγ₁ π := by
  let v : S → ℝ := fun s' ↦ ∑ a' : A, (π s' a').toReal * Q s' a'
  have hQ_eq : ∀ s a, Q s a = ProbabilityTheory.bellmanActionVal P r γ v s a := fun s a ↦ by
    have hs := congr_fun (congr_fun hQ s) a; rw [bellmanQ_apply] at hs
    exact hs.symm.trans (ProbabilityTheory.bellmanActionVal_def P r γ v s a).symm
  have hv_fp : ProbabilityTheory.randPolicyBellmanOp P r γ π v = v := by
    ext s; rw [ProbabilityTheory.randPolicyBellmanOp_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← hQ_eq s a]
  have hv_eq : v = vFunc P r hγ₀ hγ₁ π :=
    ProbabilityTheory.randPolicyValue_unique P r hγ₀ hγ₁ π hv_fp
  ext s a; rw [hQ_eq s a, hv_eq, qFunc_apply]

/-- Monotonicity of $\mathcal{H}^\pi$ for $\gamma \ge 0$. -/
theorem bellmanQ_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) :
    Monotone (bellmanQ P r γ π) := fun _ _ hQ s a ↦ by
  rw [bellmanQ_apply, bellmanQ_apply]; gcongr with s' _ a' _; exact hQ s' a'

/-- Constant-shift equivariance $\mathcal{H}^\pi(Q + c) = \mathcal{H}^\pi(Q) + \gamma c$. -/
theorem bellmanQ_add_const (γ : ℝ) (π : S → PMF A) (Q : S → A → ℝ) (c : ℝ) :
    bellmanQ P r γ π (fun s a ↦ Q s a + c) = fun s a ↦ bellmanQ P r γ π Q s a + γ * c := by
  ext s a
  simp only [bellmanQ_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul]; ring

/-- Supremum-norm $\gamma$-Lipschitz bound for $\mathcal{H}^\pi$. -/
theorem norm_bellmanQ_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (Q₁ Q₂ : S → A → ℝ) :
    ‖bellmanQ P r γ π Q₁ - bellmanQ P r γ π Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, bellmanQ_apply, bellmanQ_apply]
  have hsub : r s a + γ * ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * Q₁ s' a' -
      (r s a + γ * ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * Q₂ s' a') =
      γ * ∑ s' : S, (P s a s').toReal *
        ∑ a' : A, (π s' a').toReal * (Q₁ s' a' - Q₂ s' a') := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (P s a) fun s' ↦
    abs_sum_pmf_mul_le (π s') fun a' ↦ abs_apply_le_norm2 (Q₁ - Q₂) s' a') hγ₀

/-- Subharmonic verification principle for $\mathcal{H}^\pi$: if $Q \le \mathcal{H}^\pi(Q)$,
then $Q \le Q^\pi$. -/
theorem le_qFunc_of_le_bellmanQ {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {Q : S → A → ℝ} (hQ : Q ≤ bellmanQ P r γ π Q) : Q ≤ qFunc P r hγ₀ hγ₁ π := by
  have hiter : ∀ n : ℕ, Q ≤ (bellmanQ P r γ π)^[n] Q := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact hQ.trans (bellmanQ_mono P r hγ₀ π ih)
  have hnorm : ∀ n : ℕ,
      ‖(bellmanQ P r γ π)^[n] Q - qFunc P r hγ₀ hγ₁ π‖ ≤
        γ ^ n * ‖Q - qFunc P r hγ₀ hγ₁ π‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc ‖bellmanQ P r γ π ((bellmanQ P r γ π)^[n] Q) - qFunc P r hγ₀ hγ₁ π‖
          = ‖bellmanQ P r γ π ((bellmanQ P r γ π)^[n] Q) -
              bellmanQ P r γ π (qFunc P r hγ₀ hγ₁ π)‖ := by rw [bellmanQ_qFunc]
        _ ≤ γ * ‖(bellmanQ P r γ π)^[n] Q - qFunc P r hγ₀ hγ₁ π‖ :=
            norm_bellmanQ_sub_le P r hγ₀ π _ _
        _ ≤ γ * (γ ^ n * ‖Q - qFunc P r hγ₀ hγ₁ π‖) := mul_le_mul_of_nonneg_left ih hγ₀
        _ = γ * γ ^ n * ‖Q - qFunc P r hγ₀ hγ₁ π‖ := by ring
  have htend : Filter.Tendsto (fun n ↦ γ ^ n * ‖Q - qFunc P r hγ₀ hγ₁ π‖)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const
      ‖Q - qFunc P r hγ₀ hγ₁ π‖
  intro s a
  refine sub_nonpos.mp (ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_))
  have h3 := (le_abs_self _).trans
    ((abs_apply_le_norm2 ((bellmanQ P r γ π)^[n] Q - qFunc P r hγ₀ hγ₁ π) s a).trans (hnorm n))
  rw [Pi.sub_apply, Pi.sub_apply] at h3
  linarith [hiter n s a]

section OptBellmanQ
variable [Nonempty A]

/-- Optimal $Q$-Bellman operator $\mathcal{H}$ acting on $S \to A \to \mathbb{R}$. -/
def optBellmanQ (γ : ℝ) (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑ s' : S, (P s a s').toReal * Finset.univ.sup' Finset.univ_nonempty (Q s')

lemma optBellmanQ_def (γ : ℝ) (Q : S → A → ℝ) :
    optBellmanQ P r γ Q = fun s a ↦
      r s a + γ * ∑ s' : S, (P s a s').toReal * Finset.univ.sup' Finset.univ_nonempty (Q s') :=
  (rfl)

@[simp, grind =]
lemma optBellmanQ_apply (γ : ℝ) (Q : S → A → ℝ) (s : S) (a : A) :
    optBellmanQ P r γ Q s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal * Finset.univ.sup' Finset.univ_nonempty (Q s') :=
  (rfl)

/-- Fixed-point equation $\mathcal{H}(Q^*) = Q^*$. -/
@[simp, grind =]
theorem optBellmanQ_qStar {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optBellmanQ P r γ (qStar P r hγ₀ hγ₁) = qStar P r hγ₀ hγ₁ := by
  ext s a; rw [optBellmanQ_apply, qStar_apply, ProbabilityTheory.bellmanActionVal_def]; congr 2
  exact Finset.sum_congr rfl fun s' _ ↦ by rw [vStar_eq_sup'_qStar P r hγ₀ hγ₁ s']

/-- Uniqueness of the fixed point of $\mathcal{H}$: if $\mathcal{H}(Q) = Q$ then $Q = Q^*$. -/
theorem qStar_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S → A → ℝ}
    (hQ : optBellmanQ P r γ Q = Q) : Q = qStar P r hγ₀ hγ₁ := by
  let v : S → ℝ := fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (Q s')
  have hQ_eq : ∀ s a, Q s a = ProbabilityTheory.bellmanActionVal P r γ v s a := fun s a ↦ by
    have hs := congr_fun (congr_fun hQ s) a; rw [optBellmanQ_apply] at hs
    exact hs.symm.trans (ProbabilityTheory.bellmanActionVal_def P r γ v s a).symm
  have hv_fp : ProbabilityTheory.optBellmanOp P r γ v = v := by
    ext s; rw [ProbabilityTheory.optBellmanOp_apply]
    exact congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun a ↦ (hQ_eq s a).symm)
  have hv_eq : v = vStar P r hγ₀ hγ₁ := ProbabilityTheory.optValue_unique P r hγ₀ hγ₁ hv_fp
  ext s a; rw [hQ_eq s a, hv_eq, qStar_apply]

/-- Monotonicity of $\mathcal{H}$ for $\gamma \ge 0$. -/
theorem optBellmanQ_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) : Monotone (optBellmanQ P r γ) :=
  fun Q₁ Q₂ hQ s a ↦ by
    rw [optBellmanQ_apply, optBellmanQ_apply]
    refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) hγ₀)
    exact Finset.sup'_le Finset.univ_nonempty (Q₁ s') fun a' _ ↦
      (hQ s' a').trans (Finset.le_sup' (Q₂ s') (Finset.mem_univ a'))

/-- Constant-shift equivariance $\mathcal{H}(Q + c) = \mathcal{H}(Q) + \gamma c$. -/
theorem optBellmanQ_add_const (γ : ℝ) (Q : S → A → ℝ) (c : ℝ) :
    optBellmanQ P r γ (fun s a ↦ Q s a + c) = fun s a ↦ optBellmanQ P r γ Q s a + γ * c := by
  ext s a; simp only [optBellmanQ_apply]
  have hsup : ∀ s' : S,
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a' + c) =
        Finset.univ.sup' Finset.univ_nonempty (Q s') + c := fun s' ↦ by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦
        by linarith [Finset.le_sup' (Q s') (Finset.mem_univ a')]
    · obtain ⟨a', -, ha'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Q s')
      rw [ha']; exact Finset.le_sup' (fun b ↦ Q s' b + c) (Finset.mem_univ a')
  simp_rw [hsup, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
    one_mul]; ring

/-- Supremum-norm $\gamma$-Lipschitz bound for $\mathcal{H}$. -/
theorem norm_optBellmanQ_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S → A → ℝ) :
    ‖optBellmanQ P r γ Q₁ - optBellmanQ P r γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, optBellmanQ_apply, optBellmanQ_apply]
  have hsub : r s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (Q₁ s') -
      (r s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (Q₂ s')) =
      γ * ∑ s' : S, (P s a s').toReal *
        (Finset.univ.sup' Finset.univ_nonempty (Q₁ s') -
          Finset.univ.sup' Finset.univ_nonempty (Q₂ s')) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (P s a) fun s' ↦ ?_) hγ₀
  have hle : ∀ X Y : S → A → ℝ, Finset.univ.sup' Finset.univ_nonempty (X s') -
      Finset.univ.sup' Finset.univ_nonempty (Y s') ≤ ‖X - Y‖ := fun X Y ↦ by
    obtain ⟨a', -, ha'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (X s')
    rw [ha']
    linarith [Finset.le_sup' (Y s') (Finset.mem_univ a'),
      (le_abs_self (X s' a' - Y s' a')).trans
        (by simpa [Pi.sub_apply] using abs_apply_le_norm2 (X - Y) s' a')]
  exact abs_le.mpr ⟨by linarith [hle Q₂ Q₁, norm_sub_rev Q₁ Q₂], hle Q₁ Q₂⟩

/-- Comparison $\mathcal{H}^\pi(Q) \le \mathcal{H}(Q)$ for $\gamma \ge 0$. -/
theorem bellmanQ_le_optBellmanQ {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (Q : S → A → ℝ) :
    bellmanQ P r γ π Q ≤ optBellmanQ P r γ Q := fun s a ↦ by
  rw [bellmanQ_apply, optBellmanQ_apply]
  gcongr with s' _
  exact sum_pmf_mul_le (π s') fun a' ↦ Finset.le_sup' (Q s') (Finset.mem_univ a')
end OptBellmanQ
end QBellmanDefs

section TrajectoryBridge
variable {S A : Type*} (P : S → A → PMF S) (r : S → A → ℝ)

/-- One-step state-action transition kernel on `S × A` induced by `P` and `π`. -/
def stateActionKernel (π : S → PMF A) (sa : S × A) : PMF (S × A) :=
  (P sa.1 sa.2).bind fun s' ↦ (π s').map fun a' ↦ (s', a')

lemma stateActionKernel_def (π : S → PMF A) (sa : S × A) :
    stateActionKernel P π sa = (P sa.1 sa.2).bind fun s' ↦ (π s').map fun a' ↦ (s', a') :=
  (rfl)

@[simp, grind =]
lemma stateActionKernel_apply (π : S → PMF A) (sa sa' : S × A) :
    stateActionKernel P π sa sa' = P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 := by
  classical
  rw [stateActionKernel_def, PMF.bind_apply]
  have hterm : ∀ s' : S, P sa.1 sa.2 s' * ((π s').map fun a' ↦ (s', a')) sa' =
      if s' = sa'.1 then P sa.1 sa.2 s' * π s' sa'.2 else 0 := fun s' ↦ by
    by_cases hs : s' = sa'.1
    · subst hs; rw [PMF.map_apply, tsum_eq_single sa'.2 (fun a' ha' ↦ by
        simp [Prod.ext_iff, ha'.symm])]; simp
    · have hmap0 : ((π s').map fun a' ↦ (s', a')) sa' = 0 := by
        rw [PMF.map_apply]; simp [Prod.ext_iff, Ne.symm hs]
      rw [hmap0, mul_zero, eq_comm, ite_eq_right_iff]; exact fun h ↦ absurd h hs
  simp_rw [hterm, tsum_ite_eq]

/-- Trajectory discounted-sum definition of $Q^\pi(s, a)$ via `markovChainLaw`. -/
def trajQFunc [Fintype S] [Fintype A] (γ : ℝ) (π : S → PMF A) (s : S) (a : A) : ℝ :=
  let _ : MeasurableSpace (S × A) := ⊤
  let _ : MeasurableSingletonClass (S × A) := ⟨fun _ ↦ trivial⟩
  let κ : Kernel (S × A) (S × A) := Kernel.ofPMF (stateActionKernel P π)
  ∑' k : ℕ, γ ^ k * ∫ x : ℕ → S × A, r (x k).1 (x k).2
    ∂(TauCeti.Probability.markovChainLaw (Measure.dirac (s, a)) κ)

lemma trajQFunc_def [Fintype S] [Fintype A] (γ : ℝ) (π : S → PMF A) :
    trajQFunc P r γ π = fun s a ↦
      let _ : MeasurableSpace (S × A) := ⊤
      let _ : MeasurableSingletonClass (S × A) := ⟨fun _ ↦ trivial⟩
      let κ : Kernel (S × A) (S × A) := Kernel.ofPMF (stateActionKernel P π)
      ∑' k : ℕ, γ ^ k * ∫ x : ℕ → S × A, r (x k).1 (x k).2
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac (s, a)) κ) := (rfl)

@[simp, grind =]
lemma trajQFunc_apply [Fintype S] [Fintype A] (γ : ℝ) (π : S → PMF A) (s : S) (a : A) :
    trajQFunc P r γ π s a =
      let _ : MeasurableSpace (S × A) := ⊤
      let _ : MeasurableSingletonClass (S × A) := ⟨fun _ ↦ trivial⟩
      let κ : Kernel (S × A) (S × A) := Kernel.ofPMF (stateActionKernel P π)
      ∑' k : ℕ, γ ^ k * ∫ x : ℕ → S × A, r (x k).1 (x k).2
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac (s, a)) κ) := (rfl)

private lemma tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' k : ℕ, ∑ i ∈ s, f i k) = ∑ i ∈ s, ∑' k : ℕ, f i k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hsi : Summable (fun k ↦ ∑ j ∈ s, f j k) :=
      summable_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [(hf i (Finset.mem_insert_self i s)).tsum_add hsi,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Equivalence between `trajQFunc` and `qFunc` for $0 \le \gamma < 1$. -/
theorem trajQFunc_eq_qFunc [Fintype S] [Fintype A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : trajQFunc P r γ π = qFunc P r hγ₀ hγ₁ π := by
  let _ : MeasurableSpace (S × A) := ⊤
  let _ : MeasurableSingletonClass (S × A) := ⟨fun _ ↦ trivial⟩
  let κ : Kernel (S × A) (S × A) := Kernel.ofPMF (stateActionKernel P π)
  have hmk : ∀ n : ℕ, IsMarkovKernel (κ ^ n) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel Kernel.id)
    | succ n ih => rw [Kernel.pow_add, pow_one]; let _ := ih; exact inferInstance
  let R : ℕ → S → A → ℝ := fun k s a ↦ ∫ x : ℕ → S × A, r (x k).1 (x k).2
    ∂(TauCeti.Probability.markovChainLaw (Measure.dirac (s, a)) κ)
  have hf_meas : Measurable (fun p : S × A ↦ r p.1 p.2) := measurable_of_countable _
  have hR0 : ∀ s a, R 0 s a = r s a := fun s a ↦ by
    have him := integral_map (φ := fun x ↦ x 0)
      (μ := TauCeti.Probability.markovChainLaw (Measure.dirac (s, a)) κ)
      (measurable_pi_apply 0).aemeasurable hf_meas.aestronglyMeasurable
    rw [TauCeti.Probability.markovChainLaw_map_eval_zero, integral_dirac] at him
    exact him.symm
  have hRsucc : ∀ k s a,
      R (k + 1) s a = ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * R k s' a' :=
    fun k s a ↦ by
      let _ := hmk k; let qk : S × A → PMF (S × A) := (κ ^ k).toPMF
      have hlaw1 : (TauCeti.Probability.markovChainLaw (Measure.dirac (s, a)) κ).map
          (fun x ↦ x (k + 1)) = ((stateActionKernel P π (s, a)).bind qk).toMeasure := by
        rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _),
          Kernel.pow_add, pow_one, Kernel.comp_apply, Kernel.ofPMF_apply, PMF.toMeasure_bind,
          Kernel.ofPMF_toPMF]
      have him1 := integral_map (φ := fun x ↦ x (k + 1))
        (μ := TauCeti.Probability.markovChainLaw (Measure.dirac (s, a)) κ)
        (measurable_pi_apply (k + 1)).aemeasurable hf_meas.aestronglyMeasurable
      rw [hlaw1, PMF.integral_eq_sum] at him1
      have hRk : ∀ sa' : S × A, (∑ y : S × A, (qk sa' y).toReal * r y.1 y.2) = R k sa'.1 sa'.2 :=
        fun sa' ↦ by
          have him2 := integral_map (φ := fun x ↦ x k)
            (μ := TauCeti.Probability.markovChainLaw (Measure.dirac sa') κ)
            (measurable_pi_apply k).aemeasurable hf_meas.aestronglyMeasurable
          have hlaw2 : (TauCeti.Probability.markovChainLaw (Measure.dirac sa') κ).map
              (fun x ↦ x k) = (qk sa').toMeasure := by
            rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _),
              Kernel.toPMF_toMeasure]
          rw [hlaw2, PMF.integral_eq_sum] at him2; simpa [smul_eq_mul] using him2
      have hsum_bind :
          ∑ y : S × A, ((stateActionKernel P π (s, a)).bind qk y).toReal • r y.1 y.2 =
            ∑ sa' : S × A, ((stateActionKernel P π (s, a)) sa').toReal *
              ∑ y : S × A, (qk sa' y).toReal * r y.1 y.2 := by
        have hterm : ∀ y : S × A, ((stateActionKernel P π (s, a)).bind qk y).toReal =
            ∑ sa' : S × A, ((stateActionKernel P π (s, a)) sa').toReal * (qk sa' y).toReal :=
          fun y ↦ by
            rw [PMF.bind_apply, tsum_fintype,
              ENNReal.toReal_sum fun sa' _ ↦ ENNReal.mul_ne_top
                ((stateActionKernel P π (s, a)).apply_ne_top sa') ((qk sa').apply_ne_top y)]
            simp_rw [ENNReal.toReal_mul]
        simp_rw [smul_eq_mul, hterm, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun sa' _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
      dsimp only [R]; rw [← him1, hsum_bind]
      simp_rw [hRk, Fintype.sum_prod_type, stateActionKernel_apply, ENNReal.toReal_mul,
        mul_assoc, ← Finset.mul_sum]; rfl
  let M : ℝ := ∑ p : S × A, |r p.1 p.2|
  have hsum : ∀ s a, Summable (fun k ↦ γ ^ k * R k s a) := fun s a ↦ by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M)
      fun k ↦ ?_
    have hRb : |R k s a| ≤ M := (abs_integral_le_integral_abs).trans
      ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const M) (Filter.Eventually.of_forall fun x ↦ Finset.single_le_sum
          (fun p _ ↦ abs_nonneg (r p.1 p.2)) (Finset.mem_univ (x k)))).trans_eq (by simp))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
    exact mul_le_mul_of_nonneg_left hRb (pow_nonneg hγ₀ k)
  refine qFunc_unique P r hγ₀ hγ₁ π ?_; ext s a
  change bellmanQ P r γ π (fun s' a' ↦ ∑' k : ℕ, γ ^ k * R k s' a') s a =
    ∑' k : ℕ, γ ^ k * R k s a
  rw [bellmanQ_apply]
  have hsplit := (hsum s a).tsum_eq_zero_add; rw [pow_zero, one_mul, hR0 s a] at hsplit
  rw [hsplit]; congr 1; simp_rw [pow_succ', mul_assoc, tsum_mul_left]; congr 1; simp_rw [hRsucc]
  have hsum_in : ∀ s' : S,
      (∑' k : ℕ, γ ^ k * ∑ a' : A, (π s' a').toReal * R k s' a') =
        ∑ a' : A, (π s' a').toReal * ∑' k : ℕ, γ ^ k * R k s' a' := fun s' ↦ by
    simp_rw [Finset.mul_sum]
    rw [tsum_finset_sum Finset.univ (fun a' k ↦ γ ^ k * ((π s' a').toReal * R k s' a'))
      fun a' _ ↦ by simpa [mul_left_comm] using (hsum s' a').mul_left (π s' a').toReal]
    exact Finset.sum_congr rfl fun a' _ ↦ by
      simp_rw [← mul_assoc, mul_comm (γ ^ _) (π s' a').toReal, mul_assoc, tsum_mul_left]
  have hmul_sum : ∀ k : ℕ,
      γ ^ k * ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * R k s' a' =
        ∑ s' : S, γ ^ k * ((P s a s').toReal * ∑ a' : A, (π s' a').toReal * R k s' a') :=
    fun k ↦ Finset.mul_sum _ _ _
  simp_rw [hmul_sum]
  rw [tsum_finset_sum Finset.univ
    (fun s' k ↦ γ ^ k * ((P s a s').toReal * ∑ a' : A, (π s' a').toReal * R k s' a'))
    fun s' _ ↦ by
      have hss : Summable (fun k ↦ γ ^ k * ∑ a' : A, (π s' a').toReal * R k s' a') := by
        simp_rw [Finset.mul_sum]; exact summable_sum fun a' _ ↦ by
          simpa [mul_left_comm] using (hsum s' a').mul_left (π s' a').toReal
      simpa only [mul_left_comm] using hss.mul_left (P s a s').toReal]
  exact Finset.sum_congr rfl fun s' _ ↦ by
    simp_rw [← mul_assoc, mul_comm (γ ^ _) (P s a s').toReal, mul_assoc, tsum_mul_left, hsum_in s']
end TrajectoryBridge

section PolicyIteration
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Explicit greedy Policy Iteration: $\pi_{k+1}(s) \in \arg\max_\mu \mu^\top Q^{\pi_k}(s)$. -/
def IsPIExplicit (_γ : ℝ) (hγ₀ : 0 ≤ _γ) (hγ₁ : _γ < 1) (π : ℕ → S → PMF A) : Prop :=
  ∀ (k : ℕ) (s : S) (μ : PMF A),
    ∑ a : A, (μ a).toReal * qFunc P r hγ₀ hγ₁ (π k) s a ≤
      ∑ a : A, (π (k + 1) s a).toReal * qFunc P r hγ₀ hγ₁ (π k) s a

lemma isPIExplicit_def (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ℕ → S → PMF A) :
    IsPIExplicit P r γ hγ₀ hγ₁ π =
      (∀ (k : ℕ) (s : S) (μ : PMF A),
        ∑ a : A, (μ a).toReal * qFunc P r hγ₀ hγ₁ (π k) s a ≤
          ∑ a : A, (π (k + 1) s a).toReal * qFunc P r hγ₀ hγ₁ (π k) s a) := (rfl)

@[simp, grind =]
lemma isPIExplicit_iff (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ℕ → S → PMF A) :
    IsPIExplicit P r γ hγ₀ hγ₁ π ↔
      ∀ (k : ℕ) (s : S) (μ : PMF A),
        ∑ a : A, (μ a).toReal * qFunc P r hγ₀ hγ₁ (π k) s a ≤
          ∑ a : A, (π (k + 1) s a).toReal * qFunc P r hγ₀ hγ₁ (π k) s a := Iff.rfl

section PolicyIterationNonempty
variable [Nonempty A]

/-- Bellman-operator Policy Iteration: $\mathcal{H}^{\pi_{k+1}}(Q^{\pi_k}) =
\mathcal{H}(Q^{\pi_k})$. -/
def IsPIBellman (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ℕ → S → PMF A) : Prop :=
  ∀ k : ℕ, bellmanQ P r γ (π (k + 1)) (qFunc P r hγ₀ hγ₁ (π k)) =
    optBellmanQ P r γ (qFunc P r hγ₀ hγ₁ (π k))

lemma isPIBellman_def (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ℕ → S → PMF A) :
    IsPIBellman P r γ hγ₀ hγ₁ π =
      (∀ k : ℕ, bellmanQ P r γ (π (k + 1)) (qFunc P r hγ₀ hγ₁ (π k)) =
        optBellmanQ P r γ (qFunc P r hγ₀ hγ₁ (π k))) := (rfl)

@[simp, grind =]
lemma isPIBellman_iff (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ℕ → S → PMF A) :
    IsPIBellman P r γ hγ₀ hγ₁ π ↔
      ∀ k : ℕ, bellmanQ P r γ (π (k + 1)) (qFunc P r hγ₀ hγ₁ (π k)) =
        optBellmanQ P r γ (qFunc P r hγ₀ hγ₁ (π k)) := Iff.rfl

private lemma sum_eq_sup'_of_forall_le {π : PMF A} {q : A → ℝ}
    (hmax : ∀ μ : PMF A, ∑ a : A, (μ a).toReal * q a ≤ ∑ a : A, (π a).toReal * q a) :
    ∑ a : A, (π a).toReal * q a = Finset.univ.sup' Finset.univ_nonempty q := by
  apply le_antisymm
  · exact sum_pmf_mul_le π fun a ↦ Finset.le_sup' q (Finset.mem_univ a)
  · refine Finset.sup'_le Finset.univ_nonempty q fun a _ ↦ ?_
    have hp := hmax (PMF.pure a)
    have hpure : ∑ b : A, (PMF.pure a b).toReal * q b = q a := by
      classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]
    linarith

/-- Explicit greedy Policy Iteration satisfies `IsPIBellman`. -/
theorem isPIBellman_of_isPIExplicit {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : ℕ → S → PMF A}
    (hpi : IsPIExplicit P r γ hγ₀ hγ₁ π) : IsPIBellman P r γ hγ₀ hγ₁ π := fun k ↦ by
  ext s a; rw [bellmanQ_apply, optBellmanQ_apply]
  congr 2; exact Finset.sum_congr rfl fun s' _ ↦ by rw [sum_eq_sup'_of_forall_le (hpi k s')]

/-- Monotonic policy improvement $Q^{\pi_k} \le Q^{\pi_{k+1}}$ under `IsPIBellman`. -/
theorem pi_qFunc_mono {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : ℕ → S → PMF A}
    (hpi : IsPIBellman P r γ hγ₀ hγ₁ π) (k : ℕ) :
    qFunc P r hγ₀ hγ₁ (π k) ≤ qFunc P r hγ₀ hγ₁ (π (k + 1)) := by
  refine le_qFunc_of_le_bellmanQ P r hγ₀ hγ₁ (π (k + 1)) ?_
  calc qFunc P r hγ₀ hγ₁ (π k)
      = bellmanQ P r γ (π k) (qFunc P r hγ₀ hγ₁ (π k)) := (bellmanQ_qFunc P r hγ₀ hγ₁ (π k)).symm
    _ ≤ optBellmanQ P r γ (qFunc P r hγ₀ hγ₁ (π k)) := bellmanQ_le_optBellmanQ P r hγ₀ (π k) _
    _ = bellmanQ P r γ (π (k + 1)) (qFunc P r hγ₀ hγ₁ (π k)) := (hpi k).symm

/-- Geometric $Q$-function convergence $\|Q^* - Q^{\pi_k}\|_\infty \le \gamma^k
\|Q^* - Q^{\pi_0}\|_\infty$ under `IsPIBellman`. -/
theorem norm_qStar_sub_qFunc_le_of_isPIBellman {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {π : ℕ → S → PMF A} (hpi : IsPIBellman P r γ hγ₀ hγ₁ π) (k : ℕ) :
    ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π k)‖ ≤
      γ ^ k * ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π 0)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π (k + 1))‖ ≤
        γ * ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π k)‖ := by
      have hnorm_le : ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π (k + 1))‖ ≤
          ‖optBellmanQ P r γ (qStar P r hγ₀ hγ₁) -
            optBellmanQ P r γ (qFunc P r hγ₀ hγ₁ (π k))‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ ?_
        have h1 : qStar P r hγ₀ hγ₁ s a = optBellmanQ P r γ (qStar P r hγ₀ hγ₁) s a := by
          rw [optBellmanQ_qStar]
        have h2 := bellmanQ_mono P r hγ₀ (π (k + 1)) (pi_qFunc_mono P r hpi k) s a
        rw [bellmanQ_qFunc, hpi k] at h2
        rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (qFunc_le_qStar P r hγ₀ hγ₁ (π (k + 1)) s a))]
        have h3 := (le_abs_self _).trans (abs_apply_le_norm2
          (optBellmanQ P r γ (qStar P r hγ₀ hγ₁) - optBellmanQ P r γ (qFunc P r hγ₀ hγ₁ (π k))) s a)
        rw [Pi.sub_apply, Pi.sub_apply] at h3; linarith
      exact hnorm_le.trans (norm_optBellmanQ_sub_le P r hγ₀ _ _)
    rw [pow_succ']
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih hγ₀).trans_eq (by ring))

/-- Geometric value-function convergence $\|V^* - V^{\pi_k}\|_\infty \le \gamma^k
\|V^* - V^{\pi_0}\|_\infty$ under `IsPIExplicit`. -/
theorem norm_vStar_sub_vFunc_le_of_isPIExplicit {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {π : ℕ → S → PMF A} (hpi : IsPIExplicit P r γ hγ₀ hγ₁ π) (k : ℕ) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖ ≤
      γ ^ k * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ := by
  cases k with
  | zero => simp
  | succ k =>
    have hbell := isPIBellman_of_isPIExplicit P r hpi
    have hmono := pi_qFunc_mono P r hbell k
    have hv_le_q : ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (k + 1))‖ ≤
        ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π k)‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (vFunc_le_vStar P r hγ₀ hγ₁ (π (k + 1)) s)),
        vStar_eq_sup'_qStar, vFunc_eq_sum_qFunc]
      have h1 : ∑ a : A, (π (k + 1) s a).toReal * qFunc P r hγ₀ hγ₁ (π k) s a ≤
          ∑ a : A, (π (k + 1) s a).toReal * qFunc P r hγ₀ hγ₁ (π (k + 1)) s a :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hmono s a) ENNReal.toReal_nonneg
      have h2 := sum_eq_sup'_of_forall_le (hpi k s)
      obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qStar P r hγ₀ hγ₁ s)
      have ha_le := (le_abs_self _).trans
        (abs_apply_le_norm2 (qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π k)) s a)
      rw [Pi.sub_apply, Pi.sub_apply] at ha_le
      linarith [Finset.le_sup' (qFunc P r hγ₀ hγ₁ (π k) s) (Finset.mem_univ a)]
    have hq_k := norm_qStar_sub_qFunc_le_of_isPIBellman P r hbell k
    have hq_0 := norm_qStar_sub_qFunc_le P r hγ₀ hγ₁ (π 0)
    have hmul := mul_le_mul_of_nonneg_left hq_0 (pow_nonneg hγ₀ k)
    rw [pow_succ']; linarith [hv_le_q.trans hq_k]

/-- Under $\gamma > 0$ and reachability, `IsPIBellman` implies `IsPIExplicit`. -/
theorem isPIExplicit_of_isPIBellman_reachable {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {π : ℕ → S → PMF A} (hpi : IsPIBellman P r γ hγ₀.le hγ₁ π)
    (hreach : ∀ s' : S, ∃ (s : S) (a : A), 0 < (P s a s').toReal) :
    IsPIExplicit P r γ hγ₀.le hγ₁ π := by
  intro k s' μ
  obtain ⟨s, a, hP⟩ := hreach s'
  have heq := congr_fun (congr_fun (hpi k) s) a
  rw [bellmanQ_apply, optBellmanQ_apply] at heq
  have hsum_eq :
      ∑ s₁ : S, (P s a s₁).toReal *
          ∑ a' : A, (π (k + 1) s₁ a').toReal * qFunc P r hγ₀.le hγ₁ (π k) s₁ a' =
        ∑ s₁ : S, (P s a s₁).toReal *
          Finset.univ.sup' Finset.univ_nonempty (qFunc P r hγ₀.le hγ₁ (π k) s₁) :=
    mul_left_cancel₀ hγ₀.ne' (add_left_cancel heq)
  have hdiff_zero :
      ∑ s₁ : S, (P s a s₁).toReal *
        (Finset.univ.sup' Finset.univ_nonempty (qFunc P r hγ₀.le hγ₁ (π k) s₁) -
          ∑ a' : A, (π (k + 1) s₁ a').toReal * qFunc P r hγ₀.le hγ₁ (π k) s₁ a') = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hterm_nn : ∀ s₁ : S, 0 ≤ (P s a s₁).toReal *
      (Finset.univ.sup' Finset.univ_nonempty (qFunc P r hγ₀.le hγ₁ (π k) s₁) -
        ∑ a' : A, (π (k + 1) s₁ a').toReal * qFunc P r hγ₀.le hγ₁ (π k) s₁ a') := fun s₁ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr
      (sum_pmf_mul_le (π (k + 1) s₁) fun a' ↦ Finset.le_sup' _ (Finset.mem_univ a')))
  have hs' := ((Finset.sum_eq_zero_iff_of_nonneg fun s₁ _ ↦ hterm_nn s₁).mp hdiff_zero)
    s' (Finset.mem_univ s')
  have hs'_eq : ∑ a' : A, (π (k + 1) s' a').toReal * qFunc P r hγ₀.le hγ₁ (π k) s' a' =
      Finset.univ.sup' Finset.univ_nonempty (qFunc P r hγ₀.le hγ₁ (π k) s') := by
    have := (mul_eq_zero.mp hs').resolve_left hP.ne'; linarith
  rw [hs'_eq]; exact sum_pmf_mul_le μ fun a' ↦ Finset.le_sup' _ (Finset.mem_univ a')

/-- Geometric value-function convergence $\|V^* - V^{\pi_k}\|_\infty \le \gamma^k
\|V^* - V^{\pi_0}\|_\infty$ under `IsPIBellman` with $\gamma > 0$ and reachability. -/
theorem norm_vStar_sub_vFunc_le_of_isPIBellman_reachable {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {π : ℕ → S → PMF A} (hpi : IsPIBellman P r γ hγ₀.le hγ₁ π)
    (hreach : ∀ s' : S, ∃ (s : S) (a : A), 0 < (P s a s').toReal) (k : ℕ) :
    ‖vStar P r hγ₀.le hγ₁ - vFunc P r hγ₀.le hγ₁ (π k)‖ ≤
      γ ^ k * ‖vStar P r hγ₀.le hγ₁ - vFunc P r hγ₀.le hγ₁ (π 0)‖ :=
  norm_vStar_sub_vFunc_le_of_isPIExplicit P r
    (isPIExplicit_of_isPIBellman_reachable P r hγ₀ hγ₁ hpi hreach) k

end PolicyIterationNonempty
end PolicyIteration

/-! ### Smoothed Bellman Operators -/

section SmoothedBellman
variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Regularization field $[f(\pi)](s, a) = \gamma \sum_{s'} P(s' \mid s, a) \nu(\pi(s'))$. -/
def smoothRegField (γ : ℝ) (ν : PMF A → ℝ) (π : S → PMF A) (s : S) (a : A) : ℝ :=
  γ * ∑ s' : S, (P s a s').toReal * ν (π s')

lemma smoothRegField_def (γ : ℝ) (ν : PMF A → ℝ) (π : S → PMF A) :
    smoothRegField P γ ν π =
      fun s a ↦ γ * ∑ s' : S, (P s a s').toReal * ν (π s') := (rfl)

@[simp, grind =]
lemma smoothRegField_apply (γ : ℝ) (ν : PMF A → ℝ) (π : S → PMF A) (s : S) (a : A) :
    smoothRegField P γ ν π s a = γ * ∑ s' : S, (P s a s').toReal * ν (π s') := (rfl)

section SmoothedBellmanFintypeA
variable [Fintype A]

/-- Smoothed policy $Q$-Bellman operator $\mathcal{H}_\eta^\pi$. -/
def smoothBellmanQ (γ : ℝ) (ν : PMF A → ℝ) (η : ℝ) (π : S → PMF A)
    (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑ s' : S, (P s a s').toReal * ((∑ a' : A, (π s' a').toReal * Q s' a') + η * ν (π s'))

lemma smoothBellmanQ_def (γ : ℝ) (ν : PMF A → ℝ) (η : ℝ) (π : S → PMF A) (Q : S → A → ℝ) :
    smoothBellmanQ P r γ ν η π Q = fun s a ↦
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        ((∑ a' : A, (π s' a').toReal * Q s' a') + η * ν (π s')) := (rfl)

@[simp, grind =]
lemma smoothBellmanQ_apply (γ : ℝ) (ν : PMF A → ℝ) (η : ℝ) (π : S → PMF A) (Q : S → A → ℝ)
    (s : S) (a : A) :
    smoothBellmanQ P r γ ν η π Q s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        ((∑ a' : A, (π s' a').toReal * Q s' a') + η * ν (π s')) := (rfl)

/-- Smoothed optimal $Q$-Bellman operator $\mathcal{H}_\eta$. -/
def smoothOptBellmanQ (γ : ℝ) (ν : PMF A → ℝ) (η : ℝ) (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑ s' : S, (P s a s').toReal *
    sSup (Set.range fun μ : PMF A ↦ (∑ a' : A, (μ a').toReal * Q s' a') + η * ν μ)

lemma smoothOptBellmanQ_def (γ : ℝ) (ν : PMF A → ℝ) (η : ℝ) (Q : S → A → ℝ) :
    smoothOptBellmanQ P r γ ν η Q = fun s a ↦
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        sSup (Set.range fun μ : PMF A ↦ (∑ a' : A, (μ a').toReal * Q s' a') + η * ν μ) :=
  (rfl)

@[simp, grind =]
lemma smoothOptBellmanQ_apply (γ : ℝ) (ν : PMF A → ℝ) (η : ℝ) (Q : S → A → ℝ)
    (s : S) (a : A) :
    smoothOptBellmanQ P r γ ν η Q s a =
      r s a + γ * ∑ s' : S, (P s a s').toReal *
        sSup (Set.range fun μ : PMF A ↦ (∑ a' : A, (μ a').toReal * Q s' a') + η * ν μ) :=
  (rfl)

/-- Additive decomposition $\mathcal{H}_\eta^\pi(Q) = \mathcal{H}^\pi(Q) + \eta f(\pi)$. -/
theorem smoothBellmanQ_eq_bellmanQ_add (γ : ℝ) (ν : PMF A → ℝ) (η : ℝ) (π : S → PMF A)
    (Q : S → A → ℝ) (s : S) (a : A) :
    smoothBellmanQ P r γ ν η π Q s a =
      bellmanQ P r γ π Q s a + η * smoothRegField P γ ν π s a := by
  rw [smoothBellmanQ_apply, bellmanQ_apply, smoothRegField_apply]
  simp only [mul_add, Finset.sum_add_distrib]
  have hreg : γ * ∑ s' : S, (P s a s').toReal * (η * ν (π s')) =
      η * (γ * ∑ s' : S, (P s a s').toReal * ν (π s')) := by
    simp_rw [mul_left_comm _ η, ← Finset.mul_sum]; ring
  rw [hreg]; ring

/-- Affine invariance of $\mathcal{H}_\eta^\pi$ under $(1 - \beta) Q_1 + \beta Q_2$. -/
theorem smoothBellmanQ_affine (γ : ℝ) (ν : PMF A → ℝ) (η : ℝ) (π : S → PMF A)
    (β : ℝ) (Q₁ Q₂ : S → A → ℝ) :
    smoothBellmanQ P r γ ν η π (fun s a ↦ (1 - β) * Q₁ s a + β * Q₂ s a) =
      fun s a ↦ (1 - β) * smoothBellmanQ P r γ ν η π Q₁ s a +
        β * smoothBellmanQ P r γ ν η π Q₂ s a := by
  ext s a
  simp only [smoothBellmanQ_apply]
  have hlin : ∀ s' : S,
      ∑ a' : A, (π s' a').toReal * ((1 - β) * Q₁ s' a' + β * Q₂ s' a') =
        (1 - β) * (∑ a' : A, (π s' a').toReal * Q₁ s' a') +
          β * (∑ a' : A, (π s' a').toReal * Q₂ s' a') := fun s' ↦ by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ (1 - β), mul_left_comm _ β,
      ← Finset.mul_sum]
  have hcomb : ∀ s' : S,
      (P s a s').toReal *
          (((1 - β) * (∑ a' : A, (π s' a').toReal * Q₁ s' a') +
            β * (∑ a' : A, (π s' a').toReal * Q₂ s' a')) + η * ν (π s')) =
        (1 - β) * ((P s a s').toReal *
            ((∑ a' : A, (π s' a').toReal * Q₁ s' a') + η * ν (π s'))) +
          β * ((P s a s').toReal *
            ((∑ a' : A, (π s' a').toReal * Q₂ s' a') + η * ν (π s'))) := fun s' ↦ by ring
  simp_rw [hlin, hcomb, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma bddAbove_smooth_range {ν : PMF A → ℝ} {η : ℝ} (hη₀ : 0 ≤ η)
    (hν : BddAbove (Set.range ν)) (q : A → ℝ) :
    BddAbove (Set.range fun μ : PMF A ↦ (∑ a : A, (μ a).toReal * q a) + η * ν μ) := by
  obtain ⟨C, hC⟩ := hν
  refine ⟨(∑ a : A, |q a|) + η * C, fun x ⟨μ, hx⟩ ↦ ?_⟩
  rw [← hx]
  have h1 : ∑ a : A, (μ a).toReal * q a ≤ ∑ a : A, |q a| := Finset.sum_le_sum fun a _ ↦
    (mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg).trans
      ((mul_le_mul_of_nonneg_right (ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one a))
        (abs_nonneg _)).trans_eq (one_mul _))
  linarith [mul_le_mul_of_nonneg_left (hC ⟨μ, rfl⟩) hη₀]

/-- Comparison $\mathcal{H}_\eta^\pi(Q) \le \mathcal{H}_\eta(Q)$ for $\gamma \ge 0$,
$\eta \ge 0$, and bounded-above $\nu$. -/
theorem smoothBellmanQ_le_smoothOptBellmanQ {γ : ℝ} (hγ₀ : 0 ≤ γ) {ν : PMF A → ℝ}
    {η : ℝ} (hη₀ : 0 ≤ η) (hν : BddAbove (Set.range ν)) (π : S → PMF A) (Q : S → A → ℝ) :
    smoothBellmanQ P r γ ν η π Q ≤ smoothOptBellmanQ P r γ ν η Q := fun s a ↦ by
  rw [smoothBellmanQ_apply, smoothOptBellmanQ_apply]
  gcongr with s' _
  exact le_csSup (bddAbove_smooth_range hη₀ hν (Q s')) ⟨π s', rfl⟩

/-- Comparison $\mathcal{H}(Q) \le \mathcal{H}_\eta(Q)$ when $\gamma \ge 0$, $\eta \ge 0$,
and $0 \le \nu \le C$. -/
theorem optBellmanQ_le_smoothOptBellmanQ [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) {ν : PMF A → ℝ}
    {η : ℝ} (hη₀ : 0 ≤ η) (hν₀ : ∀ μ, 0 ≤ ν μ) (hν : BddAbove (Set.range ν))
    (Q : S → A → ℝ) : optBellmanQ P r γ Q ≤ smoothOptBellmanQ P r γ ν η Q := fun s a ↦ by
  rw [optBellmanQ_apply, smoothOptBellmanQ_apply]
  gcongr with s' _
  obtain ⟨a', -, ha'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Q s')
  rw [ha']
  have hpure : Q s' a' ≤
      (∑ b : A, ((PMF.pure a') b).toReal * Q s' b) + η * ν (PMF.pure a') := by
    have hsum : ∑ b : A, ((PMF.pure a') b).toReal * Q s' b = Q s' a' := by
      classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]
    rw [hsum]; exact le_add_of_nonneg_right (mul_nonneg hη₀ (hν₀ _))
  exact hpure.trans (le_csSup (bddAbove_smooth_range hη₀ hν (Q s')) ⟨PMF.pure a', rfl⟩)

/-- Supremum-norm $\gamma$-Lipschitz contraction for $\mathcal{H}_\eta^\pi$. -/
theorem norm_smoothBellmanQ_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (ν : PMF A → ℝ) (η : ℝ) (π : S → PMF A)
    (Q₁ Q₂ : S → A → ℝ) :
    ‖smoothBellmanQ P r γ ν η π Q₁ - smoothBellmanQ P r γ ν η π Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  have hdiff : smoothBellmanQ P r γ ν η π Q₁ - smoothBellmanQ P r γ ν η π Q₂ =
      bellmanQ P r γ π Q₁ - bellmanQ P r γ π Q₂ := by
    ext s a; simp only [Pi.sub_apply, smoothBellmanQ_eq_bellmanQ_add]; ring
  rw [hdiff]; exact norm_bellmanQ_sub_le P r hγ₀ π Q₁ Q₂

/-- Monotonicity of $\mathcal{H}_\eta^\pi$ for $\gamma \ge 0$. -/
theorem smoothBellmanQ_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (ν : PMF A → ℝ) (η : ℝ) (π : S → PMF A) :
    Monotone (smoothBellmanQ P r γ ν η π) := fun Q₁ Q₂ hQ s a ↦ by
  rw [smoothBellmanQ_eq_bellmanQ_add, smoothBellmanQ_eq_bellmanQ_add]
  linarith [bellmanQ_mono P r hγ₀ π hQ s a]

/-- Supremum-norm $\gamma$-Lipschitz contraction for $\mathcal{H}_\eta$. -/
theorem norm_smoothOptBellmanQ_sub_le [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) {ν : PMF A → ℝ}
    {η : ℝ} (hη₀ : 0 ≤ η) (hν : BddAbove (Set.range ν)) (Q₁ Q₂ : S → A → ℝ) :
    ‖smoothOptBellmanQ P r γ ν η Q₁ - smoothOptBellmanQ P r γ ν η Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, smoothOptBellmanQ_apply, smoothOptBellmanQ_apply]
  let f : (S → A → ℝ) → S → PMF A → ℝ :=
    fun Q s' μ ↦ (∑ a' : A, (μ a').toReal * Q s' a') + η * ν μ
  have hsub : r s a + γ * ∑ s' : S, (P s a s').toReal * sSup (Set.range (f Q₁ s')) -
      (r s a + γ * ∑ s' : S, (P s a s').toReal * sSup (Set.range (f Q₂ s'))) =
      γ * ∑ s' : S, (P s a s').toReal *
        (sSup (Set.range (f Q₁ s')) - sSup (Set.range (f Q₂ s'))) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (P s a) fun s' ↦ ?_) hγ₀
  have hsup_le : ∀ (X Y : S → A → ℝ),
      sSup (Set.range (f X s')) - sSup (Set.range (f Y s')) ≤ ‖X - Y‖ := fun X Y ↦ by
    have hne : (Set.range (f X s')).Nonempty :=
      ⟨f X s' (PMF.pure (Classical.arbitrary A)), ⟨_, rfl⟩⟩
    have hcs : sSup (Set.range (f X s')) ≤ sSup (Set.range (f Y s')) + ‖X - Y‖ :=
      csSup_le hne fun y ⟨μ, hμ⟩ ↦ by
        rw [← hμ]
        have hsum : ∑ a' : A, (μ a').toReal * (X s' a' - Y s' a') ≤ ‖X - Y‖ :=
          sum_pmf_mul_le μ fun a' ↦
            (le_abs_self _).trans (by simpa [Pi.sub_apply] using abs_apply_le_norm2 (X - Y) s' a')
        simp only [mul_sub, Finset.sum_sub_distrib] at hsum
        have hy_sup := le_csSup (bddAbove_smooth_range hη₀ hν (Y s')) ⟨μ, rfl⟩
        dsimp only [f] at hy_sup ⊢; linarith
    linarith
  exact abs_le.mpr ⟨by linarith [hsup_le Q₂ Q₁, norm_sub_rev Q₁ Q₂], hsup_le Q₁ Q₂⟩

/-- Monotonicity of $\mathcal{H}_\eta$ for $\gamma \ge 0$, $\eta \ge 0$, and bounded-above $\nu$. -/
theorem smoothOptBellmanQ_mono [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) {ν : PMF A → ℝ}
    {η : ℝ} (hη₀ : 0 ≤ η) (hν : BddAbove (Set.range ν)) :
    Monotone (smoothOptBellmanQ P r γ ν η) := fun Q₁ Q₂ hQ s a ↦ by
  rw [smoothOptBellmanQ_apply, smoothOptBellmanQ_apply]
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) hγ₀)
  have hne : (Set.range fun μ : PMF A ↦
      (∑ a' : A, (μ a').toReal * Q₁ s' a') + η * ν μ).Nonempty :=
    ⟨_, ⟨PMF.pure (Classical.arbitrary A), rfl⟩⟩
  refine csSup_le hne fun y ⟨μ, hμ⟩ ↦ ?_
  rw [← hμ]
  have hle : (∑ a' : A, (μ a').toReal * Q₁ s' a') + η * ν μ ≤
      (∑ a' : A, (μ a').toReal * Q₂ s' a') + η * ν μ :=
    add_le_add (Finset.sum_le_sum fun a' _ ↦
      mul_le_mul_of_nonneg_left (hQ s' a') ENNReal.toReal_nonneg) (le_refl _)
  exact hle.trans (le_csSup (bddAbove_smooth_range hη₀ hν (Q₂ s')) ⟨μ, rfl⟩)

end SmoothedBellmanFintypeA
end SmoothedBellman

/-! ### Doubly Smoothed Policy Iteration, NPG, PDA, and Equivalence -/

section DSPIAndNPG
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Running weighted average of past $Q$-functions in DSPI: $\bar{Q}_0 = 0$ and
$\bar{Q}_{k+1} = (1 - \beta_k)\bar{Q}_k + \beta_k Q^{\pi_k}$. -/
def dspiQbar {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (π : ℕ → S → PMF A) :
    ℕ → S → A → ℝ
  | 0 => 0
  | k + 1 => fun s a ↦
      (1 - β k) * dspiQbar hγ₀ hγ₁ β π k s a + β k * qFunc P r hγ₀ hγ₁ (π k) s a

lemma dspiQbar_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (π : ℕ → S → PMF A) :
    dspiQbar P r hγ₀ hγ₁ β π 0 = 0 ∧ ∀ k s a, dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a =
      (1 - β k) * dspiQbar P r hγ₀ hγ₁ β π k s a + β k * qFunc P r hγ₀ hγ₁ (π k) s a :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =]
lemma dspiQbar_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (π : ℕ → S → PMF A) :
    dspiQbar P r hγ₀ hγ₁ β π 0 = 0 := (rfl)

@[simp, grind =]
lemma dspiQbar_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (π : ℕ → S → PMF A)
    (k : ℕ) (s : S) (a : A) :
    dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a =
      (1 - β k) * dspiQbar P r hγ₀ hγ₁ β π k s a + β k * qFunc P r hγ₀ hγ₁ (π k) s a := (rfl)

lemma dspiQbar_succ {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (π : ℕ → S → PMF A)
    (k : ℕ) :
    dspiQbar P r hγ₀ hγ₁ β π (k + 1) = fun s a ↦
      (1 - β k) * dspiQbar P r hγ₀ hγ₁ β π k s a + β k * qFunc P r hγ₀ hγ₁ (π k) s a := (rfl)

section EtaSchedule
omit [Fintype S] [Fintype A] P r

/-- Smoothing schedule $\eta_k = \tau \prod_{j=1}^k (1 - \beta_j)$ for DSPI. -/
def dspiEta (τ : ℝ) (β : ℕ → ℝ) (k : ℕ) : ℝ := τ * ∏ j ∈ Finset.Icc 1 k, (1 - β j)

lemma dspiEta_def (τ : ℝ) (β : ℕ → ℝ) :
    dspiEta τ β = fun k ↦ τ * ∏ j ∈ Finset.Icc 1 k, (1 - β j) := (rfl)

@[grind =]
lemma dspiEta_apply (τ : ℝ) (β : ℕ → ℝ) (k : ℕ) :
    dspiEta τ β k = τ * ∏ j ∈ Finset.Icc 1 k, (1 - β j) := (rfl)

@[simp]
lemma dspiEta_zero (τ : ℝ) (β : ℕ → ℝ) : dspiEta τ β 0 = τ := by simp [dspiEta]

lemma dspiEta_succ (τ : ℝ) (β : ℕ → ℝ) (k : ℕ) :
    dspiEta τ β (k + 1) = (1 - β (k + 1)) * dspiEta τ β k := by
  rw [dspiEta_apply, dspiEta_apply, Finset.prod_Icc_succ_top (Nat.succ_pos k)]; ring

/-- Nonnegativity $\eta_k \ge 0$ when $\tau \ge 0$ and $\beta_j \le 1$. -/
lemma dspiEta_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ j, β j ≤ 1) (k : ℕ) :
    0 ≤ dspiEta τ β k :=
  mul_nonneg hτ (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hβ j))
end EtaSchedule

/-- Bellman-operator formulation of DSPI: $\pi_0(s) \in \arg\max_\mu \nu(\mu)$ and
$\mathcal{H}_{\eta_k}^{\pi_{k+1}}(\bar{Q}_{k+1}) = \mathcal{H}_{\eta_k}(\bar{Q}_{k+1})$. -/
def IsDSPIBellman {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ν : PMF A → ℝ) (τ : ℝ)
    (β : ℕ → ℝ) (π : ℕ → S → PMF A) : Prop :=
  (∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
    ∀ k : ℕ,
      smoothBellmanQ P r γ ν (dspiEta τ β k) (π (k + 1)) (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) =
        smoothOptBellmanQ P r γ ν (dspiEta τ β k) (dspiQbar P r hγ₀ hγ₁ β π (k + 1))

lemma isDSPIBellman_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ν : PMF A → ℝ) (τ : ℝ)
    (β : ℕ → ℝ) (π : ℕ → S → PMF A) :
    IsDSPIBellman P r hγ₀ hγ₁ ν τ β π =
      ((∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ k : ℕ, smoothBellmanQ P r γ ν (dspiEta τ β k) (π (k + 1))
          (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) =
          smoothOptBellmanQ P r γ ν (dspiEta τ β k) (dspiQbar P r hγ₀ hγ₁ β π (k + 1))) := (rfl)

@[simp, grind =]
lemma isDSPIBellman_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ν : PMF A → ℝ) (τ : ℝ)
    (β : ℕ → ℝ) (π : ℕ → S → PMF A) :
    IsDSPIBellman P r hγ₀ hγ₁ ν τ β π ↔
      (∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ k : ℕ, smoothBellmanQ P r γ ν (dspiEta τ β k) (π (k + 1))
          (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) =
          smoothOptBellmanQ P r γ ν (dspiEta τ β k) (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) :=
  Iff.rfl

/-- Explicit regularized greedy formulation of DSPI. -/
def IsDSPIExplicit {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ν : PMF A → ℝ) (τ : ℝ)
    (β : ℕ → ℝ) (π : ℕ → S → PMF A) : Prop :=
  (∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
    ∀ (k : ℕ) (s : S) (μ : PMF A),
      (∑ a : A, (μ a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a) + dspiEta τ β k * ν μ ≤
        (∑ a : A, (π (k + 1) s a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a) +
          dspiEta τ β k * ν (π (k + 1) s)

lemma isDSPIExplicit_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ν : PMF A → ℝ) (τ : ℝ)
    (β : ℕ → ℝ) (π : ℕ → S → PMF A) :
    IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π =
      ((∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧ ∀ (k : ℕ) (s : S) (μ : PMF A),
        (∑ a : A, (μ a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a) + dspiEta τ β k * ν μ ≤
          (∑ a : A, (π (k + 1) s a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a) +
            dspiEta τ β k * ν (π (k + 1) s)) := (rfl)

@[simp, grind =]
lemma isDSPIExplicit_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ν : PMF A → ℝ) (τ : ℝ)
    (β : ℕ → ℝ) (π : ℕ → S → PMF A) :
    IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π ↔
      (∀ (s : S) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧ ∀ (k : ℕ) (s : S) (μ : PMF A),
        (∑ a : A, (μ a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a) + dspiEta τ β k * ν μ ≤
          (∑ a : A, (π (k + 1) s a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a) +
            dspiEta τ β k * ν (π (k + 1) s) := Iff.rfl

/-- Explicit regularized greedy DSPI satisfies `IsDSPIBellman`. -/
theorem isDSPIBellman_of_isDSPIExplicit {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ν : PMF A → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ j, β j ≤ 1) (hν : BddAbove (Set.range ν))
    {π : ℕ → S → PMF A} (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π) :
    IsDSPIBellman P r hγ₀ hγ₁ ν τ β π := by
  refine ⟨hdspi.1, fun k ↦ ?_⟩
  ext s a; rw [smoothBellmanQ_apply, smoothOptBellmanQ_apply]; congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ congr_arg _ (le_antisymm ?_ ?_).symm
  · exact csSup_le ⟨_, ⟨π (k + 1) s', rfl⟩⟩ fun y ⟨μ, hμ⟩ ↦ hμ ▸ hdspi.2 k s' μ
  · exact le_csSup (bddAbove_smooth_range (dspiEta_nonneg hτ hβ k) hν
      (dspiQbar P r hγ₀ hγ₁ β π (k + 1) s')) ⟨π (k + 1) s', rfl⟩

/-- Natural Policy Gradient (NPG) update predicate. -/
def IsNPG {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℕ → ℝ) (θ : ℕ → S → A → ℝ)
    (π : ℕ → S → PMF A) : Prop :=
  (∀ (s : S) (μ : PMF A),
      InformationTheory.pmfShannonEntropyReal μ ≤ InformationTheory.pmfShannonEntropyReal (π 0 s)) ∧
    (θ 0 = 0) ∧
    (∀ (k : ℕ) (s : S) (a : A),
      θ (k + 1) s a = θ k s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a) ∧
    (∀ (k : ℕ) (s : S) (μ : PMF A),
      (∑ a : A, (μ a).toReal * θ (k + 1) s a) + InformationTheory.pmfShannonEntropyReal μ ≤
        (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) +
          InformationTheory.pmfShannonEntropyReal (π (k + 1) s))

lemma isNPG_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℕ → ℝ) (θ : ℕ → S → A → ℝ)
    (π : ℕ → S → PMF A) :
    IsNPG P r hγ₀ hγ₁ α θ π =
      ((∀ (s : S) (μ : PMF A), InformationTheory.pmfShannonEntropyReal μ ≤
          InformationTheory.pmfShannonEntropyReal (π 0 s)) ∧
        (θ 0 = 0) ∧ (∀ (k : ℕ) (s : S) (a : A),
          θ (k + 1) s a = θ k s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a) ∧
        (∀ (k : ℕ) (s : S) (μ : PMF A),
          (∑ a : A, (μ a).toReal * θ (k + 1) s a) + InformationTheory.pmfShannonEntropyReal μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) +
              InformationTheory.pmfShannonEntropyReal (π (k + 1) s))) := (rfl)

@[simp, grind =]
lemma isNPG_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℕ → ℝ) (θ : ℕ → S → A → ℝ)
    (π : ℕ → S → PMF A) :
    IsNPG P r hγ₀ hγ₁ α θ π ↔
      (∀ (s : S) (μ : PMF A), InformationTheory.pmfShannonEntropyReal μ ≤
          InformationTheory.pmfShannonEntropyReal (π 0 s)) ∧
        (θ 0 = 0) ∧ (∀ (k : ℕ) (s : S) (a : A),
          θ (k + 1) s a = θ k s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a) ∧
        (∀ (k : ℕ) (s : S) (μ : PMF A),
          (∑ a : A, (μ a).toReal * θ (k + 1) s a) + InformationTheory.pmfShannonEntropyReal μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) +
              InformationTheory.pmfShannonEntropyReal (π (k + 1) s)) := Iff.rfl

section NPGConstructive
variable [Nonempty A]

/-- Unique Boltzmann–Gibbs characterization of NPG. -/
theorem isNPG_iff_gibbs {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℕ → ℝ) (θ : ℕ → S → A → ℝ)
    (π : ℕ → S → PMF A) :
    IsNPG P r hγ₀ hγ₁ α θ π ↔
      (∀ s : S, π 0 s = PMF.uniformFintype A) ∧ (θ 0 = 0) ∧
      (∀ (k : ℕ) (s : S) (a : A),
        θ (k + 1) s a = θ k s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a) ∧
      (∀ (k : ℕ) (s : S), π (k + 1) s = ProbabilityTheory.gibbsPMF 1 (θ (k + 1) s)) := by
  have hinit : ∀ p : PMF A, (∀ μ : PMF A, InformationTheory.pmfShannonEntropyReal μ ≤
      InformationTheory.pmfShannonEntropyReal p) ↔ p = PMF.uniformFintype A := fun p ↦ ⟨fun h ↦ by
    have h1 := h (PMF.uniformFintype A)
    rw [(InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl] at h1
    exact (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p).mp
      (le_antisymm (InformationTheory.pmfShannonEntropyReal_le_log_card p) h1),
    fun hp μ ↦ by
      rw [hp, (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]
      exact InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩
  have hstep : ∀ (q : A → ℝ) (p : PMF A), (∀ μ : PMF A,
      (∑ a : A, (μ a).toReal * q a) + InformationTheory.pmfShannonEntropyReal μ ≤
        (∑ a : A, (p a).toReal * q a) + InformationTheory.pmfShannonEntropyReal p) ↔
      p = ProbabilityTheory.gibbsPMF 1 q := fun q p ↦ by
    have hsoft : ∀ μ : PMF A, (∑ a : A, (μ a).toReal * q a) +
        InformationTheory.pmfShannonEntropyReal μ ≤ ProbabilityTheory.softMax 1 q := fun μ ↦ by
      simpa [InformationTheory.pmfShannonEntropyReal_def] using
        ProbabilityTheory.expectation_add_entropy_le_softMax zero_lt_one q μ
    have hg : (∑ a : A, (ProbabilityTheory.gibbsPMF 1 q a).toReal * q a) +
        InformationTheory.pmfShannonEntropyReal (ProbabilityTheory.gibbsPMF 1 q) =
        ProbabilityTheory.softMax 1 q := by
      have h0 := (ProbabilityTheory.softMax_sub_expectation_add_entropy_eq_zero_iff
        zero_lt_one q (ProbabilityTheory.gibbsPMF 1 q)).mpr rfl
      simp only [InformationTheory.pmfShannonEntropyReal_def] at *; linarith
    refine ⟨fun hmax ↦ ?_, fun hp μ ↦ by rw [hp, hg]; exact hsoft μ⟩
    have h1 := hmax (ProbabilityTheory.gibbsPMF 1 q); rw [hg] at h1
    have h2 := hsoft p
    exact (ProbabilityTheory.softMax_sub_expectation_add_entropy_eq_zero_iff
      zero_lt_one q p).mp (by
        simp only [InformationTheory.pmfShannonEntropyReal_def] at h1 h2; linarith)
  simp only [isNPG_iff]
  exact ⟨fun ⟨h0, hθ0, hθs, hs⟩ ↦ ⟨fun s ↦ (hinit _).mp (h0 s), hθ0, hθs,
      fun k s ↦ (hstep _ _).mp (hs k s)⟩,
    fun ⟨h0, hθ0, hθs, hs⟩ ↦ ⟨fun s ↦ (hinit _).mpr (h0 s), hθ0, hθs,
      fun k s ↦ (hstep _ _).mpr (hs k s)⟩⟩

/-- Canonical constructive NPG sequence `k ↦ (θ_k, π_k)` generated by the NPG update recursion. -/
def npgSeq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℕ → ℝ) :
    ℕ → (S → A → ℝ) × (S → PMF A)
  | 0 => (0, fun _ ↦ PMF.uniformFintype A)
  | k + 1 => let prev := npgSeq hγ₀ hγ₁ α k
      let θnext := fun s a ↦ prev.1 s a + α k * qFunc P r hγ₀ hγ₁ prev.2 s a
      (θnext, fun s ↦ ProbabilityTheory.gibbsPMF 1 (θnext s))

lemma npgSeq_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℕ → ℝ) :
    npgSeq P r hγ₀ hγ₁ α 0 = (0, fun _ ↦ PMF.uniformFintype A) ∧ ∀ k,
      npgSeq P r hγ₀ hγ₁ α (k + 1) = let prev := npgSeq P r hγ₀ hγ₁ α k
        let θnext := fun s a ↦ prev.1 s a + α k * qFunc P r hγ₀ hγ₁ prev.2 s a
        (θnext, fun s ↦ ProbabilityTheory.gibbsPMF 1 (θnext s)) := ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma npgSeq_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℕ → ℝ) :
    npgSeq P r hγ₀ hγ₁ α 0 = (0, fun _ ↦ PMF.uniformFintype A) := (rfl)

@[simp, grind =]
lemma npgSeq_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℕ → ℝ) (k : ℕ) :
    npgSeq P r hγ₀ hγ₁ α (k + 1) = let prev := npgSeq P r hγ₀ hγ₁ α k
      let θnext := fun s a ↦ prev.1 s a + α k * qFunc P r hγ₀ hγ₁ prev.2 s a
      (θnext, fun s ↦ ProbabilityTheory.gibbsPMF 1 (θnext s)) := (rfl)

/-- The constructive `npgSeq` sequence satisfies `IsNPG`. -/
theorem isNPG_npgSeq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℕ → ℝ) :
    IsNPG P r hγ₀ hγ₁ α (fun k ↦ (npgSeq P r hγ₀ hγ₁ α k).1)
      (fun k ↦ (npgSeq P r hγ₀ hγ₁ α k).2) := by
  rw [isNPG_iff_gibbs]; exact ⟨fun _ ↦ rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
end NPGConstructive

private lemma sum_alpha_pos {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) (k : ℕ) :
    0 < ∑ i ∈ Finset.range (k + 1), α i := by
  induction k with
  | zero => simpa using hα₀
  | succ k ih => rw [Finset.sum_range_succ]; linarith [hα (k + 1)]

private lemma dspi_alpha_identities {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {α : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) {θ : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hθ0 : θ 0 = 0)
    (hθs : ∀ (k : ℕ) (s : S) (a : A),
      θ (k + 1) s a = θ k s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a) :
    (∀ (k : ℕ) (s : S) (a : A),
      dspiQbar P r hγ₀ hγ₁ (fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i) π (k + 1) s a =
        θ (k + 1) s a / ∑ i ∈ Finset.range (k + 1), α i) ∧
    (∀ k : ℕ, dspiEta (α 0)⁻¹ (fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i) k =
        (∑ i ∈ Finset.range (k + 1), α i)⁻¹) := by
  have hS : ∀ k, 0 < ∑ i ∈ Finset.range (k + 1), α i := sum_alpha_pos hα₀ hα
  have h1β : ∀ k, 1 - α (k + 1) / ∑ i ∈ Finset.range (k + 2), α i =
      (∑ i ∈ Finset.range (k + 1), α i) / ∑ i ∈ Finset.range (k + 2), α i := fun k ↦ by
    have hne := (hS (k + 1)).ne'
    field_simp [hne]; rw [Finset.sum_range_succ α (k + 1)]; ring
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · induction k with
    | zero =>
      intro s a; rw [dspiQbar_apply, dspiQbar_zero, hθs 0 s a, hθ0]
      simp [div_self hα₀.ne', mul_div_cancel_left₀ _ hα₀.ne']
    | succ k ih =>
      intro s a; rw [dspiQbar_apply, ih s a, hθs (k + 1) s a]
      have h1 := (hS k).ne'; have h2 := (hS (k + 1)).ne'
      rw [show k + 1 + 1 = k + 2 from rfl, h1β k]; field_simp [h1, h2]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [dspiEta_succ, ih, show k + 1 + 1 = k + 2 from rfl, h1β k]
      have h1 := (hS k).ne'; have h2 := (hS (k + 1)).ne'; field_simp [h1, h2]

omit [Fintype S] in
private lemma dspi_scale_eq {k : ℕ} {s : S} {α : ℕ → ℝ} {θ Qbar : S → A → ℝ} {η : ℝ}
    (hQ : ∀ a, Qbar s a = θ s a / ∑ i ∈ Finset.range (k + 1), α i)
    (hη : η = (∑ i ∈ Finset.range (k + 1), α i)⁻¹) (ν : PMF A → ℝ) (p : PMF A) :
    (∑ i ∈ Finset.range (k + 1), α i)⁻¹ * ((∑ a : A, (p a).toReal * θ s a) + ν p) =
      (∑ a : A, (p a).toReal * Qbar s a) + η * ν p := by
  rw [hη, mul_add, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hQ a]; ring

/-- **DSPI–NPG Equivalence (forward direction)**: every NPG sequence with $\alpha_0 > 0$ and
$\alpha_k \ge 0$ satisfies `IsDSPIExplicit` with $\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i$,
$\tau = \alpha_0^{-1}$, and $\nu = h$. -/
theorem isDSPIExplicit_of_isNPG {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {α : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) {θ : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hnpg : IsNPG P r hγ₀ hγ₁ α θ π) :
    IsDSPIExplicit P r hγ₀ hγ₁ InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π := by
  obtain ⟨hQ, hη⟩ := dspi_alpha_identities P r hγ₀ hγ₁ hα₀ hα hnpg.2.1 hnpg.2.2.1
  refine ⟨hnpg.1, fun k s μ ↦ ?_⟩
  have hS := sum_alpha_pos hα₀ hα k
  have hm := mul_le_mul_of_nonneg_left (hnpg.2.2.2 k s μ) (inv_nonneg.mpr hS.le)
  rwa [dspi_scale_eq (hQ k s) (hη k) _ μ, dspi_scale_eq (hQ k s) (hη k) _ (π (k + 1) s)] at hm

/-- **DSPI–NPG Equivalence (converse direction)**: if $\theta$ satisfies the NPG parameter
recursion and $\pi$ satisfies `IsDSPIExplicit` with Shannon entropy, $\tau = \alpha_0^{-1}$, and
$\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i$, then $(\theta, \pi)$ satisfies `IsNPG`. -/
theorem isNPG_of_isDSPIExplicit_shannon {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {α : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) {θ : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hθ0 : θ 0 = 0) (hθs : ∀ (k : ℕ) (s : S) (a : A),
      θ (k + 1) s a = θ k s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a)
    (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π) :
    IsNPG P r hγ₀ hγ₁ α θ π := by
  obtain ⟨hQ, hη⟩ := dspi_alpha_identities P r hγ₀ hγ₁ hα₀ hα hθ0 hθs
  refine ⟨hdspi.1, hθ0, hθs, fun k s μ ↦ ?_⟩
  have hS := sum_alpha_pos hα₀ hα k
  have hm := mul_le_mul_of_nonneg_left (hdspi.2 k s μ) hS.le
  rw [← dspi_scale_eq (hQ k s) (hη k) _ μ,
    ← dspi_scale_eq (hQ k s) (hη k) _ (π (k + 1) s)] at hm
  simpa [← mul_assoc, mul_inv_cancel₀ hS.ne'] using hm

/-- **Policy-sequence uniqueness for the DSPI–NPG equivalence**: any `IsDSPIExplicit`
policy sequence with Shannon entropy, $\tau = \alpha_0^{-1}$, and
$\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i$ agrees with any NPG sequence under $\alpha$. -/
theorem eq_of_isDSPIExplicit_shannon_of_isNPG [Nonempty A] {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π)
    {θ' : ℕ → S → A → ℝ} {π' : ℕ → S → PMF A} (hnpg : IsNPG P r hγ₀ hγ₁ α θ' π') :
    π = π' := by
  let θ : ℕ → S → A → ℝ := Nat.rec 0 fun k θk s a ↦ θk s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a
  have hnpg1 : IsNPG P r hγ₀ hγ₁ α θ π :=
    isNPG_of_isDSPIExplicit_shannon P r hα₀ hα rfl (fun _ _ _ ↦ rfl) hdspi
  rw [isNPG_iff_gibbs] at hnpg1 hnpg
  funext k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => ext s : 1; exact (hnpg1.1 s).trans (hnpg.1 s).symm
    | succ k =>
      have hθeq : θ (k + 1) = θ' (k + 1) := by
        have hrec : ∀ j ≤ k + 1, θ j = θ' j := fun j hj ↦ by
          induction j with
          | zero => exact hnpg1.2.1.trans hnpg.2.1.symm
          | succ j ihj =>
            ext s a; rw [hnpg1.2.2.1 j s a, hnpg.2.2.1 j s a, ihj (Nat.le_of_lt hj), ih j hj]
        exact hrec (k + 1) le_rfl
      ext s : 1; rw [hnpg1.2.2.2 k s, hnpg.2.2.2 k s, hθeq]

/-- Policy Dual Averaging (PDA) predicate with convex divergence-generating function $\omega$. -/
def IsPDA {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ω : PMF A → ℝ) (α : ℕ → ℝ)
    (θ : ℕ → S → A → ℝ) (π : ℕ → S → PMF A) : Prop :=
  (∀ (s : S) (μ : PMF A), ω (π 0 s) ≤ ω μ) ∧ (θ 0 = 0) ∧
    (∀ (k : ℕ) (s : S) (a : A), θ (k + 1) s a = θ k s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a) ∧
    (∀ (k : ℕ) (s : S) (μ : PMF A),
      (∑ a : A, (μ a).toReal * θ (k + 1) s a) - ω μ ≤
        (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) - ω (π (k + 1) s))

lemma isPDA_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ω : PMF A → ℝ) (α : ℕ → ℝ)
    (θ : ℕ → S → A → ℝ) (π : ℕ → S → PMF A) :
    IsPDA P r hγ₀ hγ₁ ω α θ π =
      ((∀ (s : S) (μ : PMF A), ω (π 0 s) ≤ ω μ) ∧ (θ 0 = 0) ∧
        (∀ (k : ℕ) (s : S) (a : A), θ (k + 1) s a = θ k s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a) ∧
        (∀ (k : ℕ) (s : S) (μ : PMF A), (∑ a : A, (μ a).toReal * θ (k + 1) s a) - ω μ ≤
          (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) - ω (π (k + 1) s))) := (rfl)

@[simp, grind =]
lemma isPDA_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ω : PMF A → ℝ) (α : ℕ → ℝ)
    (θ : ℕ → S → A → ℝ) (π : ℕ → S → PMF A) :
    IsPDA P r hγ₀ hγ₁ ω α θ π ↔
      (∀ (s : S) (μ : PMF A), ω (π 0 s) ≤ ω μ) ∧ (θ 0 = 0) ∧
        (∀ (k : ℕ) (s : S) (a : A), θ (k + 1) s a = θ k s a + α k * qFunc P r hγ₀ hγ₁ (π k) s a) ∧
        (∀ (k : ℕ) (s : S) (μ : PMF A), (∑ a : A, (μ a).toReal * θ (k + 1) s a) - ω μ ≤
          (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) - ω (π (k + 1) s)) := Iff.rfl

/-- Policy Dual Averaging is a special case of `IsDSPIExplicit` with $\nu(\mu) = C - \omega(\mu)$,
$\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i$, and $\tau = \alpha_0^{-1}$. -/
theorem isDSPIExplicit_of_isPDA {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ω : PMF A → ℝ} (C : ℝ)
    {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) {θ : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hpda : IsPDA P r hγ₀ hγ₁ ω α θ π) :
    IsDSPIExplicit P r hγ₀ hγ₁ (fun μ ↦ C - ω μ) (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π := by
  obtain ⟨hQ, hη⟩ := dspi_alpha_identities P r hγ₀ hγ₁ hα₀ hα hpda.2.1 hpda.2.2.1
  refine ⟨fun s μ ↦ sub_le_sub_left (hpda.1 s μ) C, fun k s μ ↦ ?_⟩
  have hS := sum_alpha_pos hα₀ hα k
  have hm := mul_le_mul_of_nonneg_left
    (show (∑ a : A, (μ a).toReal * θ (k + 1) s a) + (C - ω μ) ≤
        (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) + (C - ω (π (k + 1) s)) from by
      linarith [hpda.2.2.2 k s μ]) (inv_nonneg.mpr hS.le)
  rw [dspi_scale_eq (hQ k s) (hη k) (fun p ↦ C - ω p) μ,
    dspi_scale_eq (hQ k s) (hη k) (fun p ↦ C - ω p) (π (k + 1) s)] at hm
  exact hm
end DSPIAndNPG

section ScheduleIdentities

/-- Partial sum identity $\sum_{i=0}^k \alpha_i = \alpha_0 / (1 - \beta)^k$ for
$\alpha_k = \beta \alpha_0 / (1 - \beta)^k$ ($k \ge 1$). -/
theorem sum_alpha_schedule_eq {α : ℕ → ℝ} {β : ℝ} (hβ : β ≠ 1)
    (hα : ∀ k ≥ 1, α k = β * α 0 / (1 - β) ^ k) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), α i = α 0 / (1 - β) ^ k := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, hα (k + 1) (Nat.succ_pos k), pow_succ']
    field_simp [h1β]; ring

/-- Stepsize correspondence $\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i = \beta$ ($k \ge 1$). -/
theorem alpha_schedule_beta_eq {α : ℕ → ℝ} (hα₀ : α 0 ≠ 0) {β : ℝ} (hβ : β ≠ 1)
    (hα : ∀ k ≥ 1, α k = β * α 0 / (1 - β) ^ k) {k : ℕ} (hk : 1 ≤ k) :
    α k / ∑ i ∈ Finset.range (k + 1), α i = β := by
  have hpow : (1 - β) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hβ.symm)
  rw [hα k hk, sum_alpha_schedule_eq hβ hα k]; field_simp [hα₀, hpow]

/-- Exact telescoping identity $\gamma \beta \sum_{i=1}^k (1 - \beta)^{i-1}
(1 - (1 - \gamma)\beta)^{k-i} = (1 - (1 - \gamma)\beta)^k - (1 - \beta)^k$. -/
theorem dspi_geom_sum_eq (γ β : ℝ) (k : ℕ) :
    γ * β * ∑ i ∈ Finset.Icc 1 k, (1 - β) ^ (i - 1) * (1 - (1 - γ) * β) ^ (k - i) =
      (1 - (1 - γ) * β) ^ k - (1 - β) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∑ i ∈ Finset.Icc 1 (k + 1),
        (1 - β) ^ (i - 1) * (1 - (1 - γ) * β) ^ (k + 1 - i) = (1 - (1 - γ) * β) *
        (∑ i ∈ Finset.Icc 1 k, (1 - β) ^ (i - 1) * (1 - (1 - γ) * β) ^ (k - i)) +
        (1 - β) ^ k := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.sub_self, pow_zero, mul_one,
        Nat.add_sub_cancel, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [show k + 1 - i = (k - i) + 1 by have := (Finset.mem_Icc.mp hi).2; omega, pow_succ']; ring
    rw [hsplit]
    have hcalc : γ * β * ((1 - (1 - γ) * β) *
          (∑ i ∈ Finset.Icc 1 k, (1 - β) ^ (i - 1) * (1 - (1 - γ) * β) ^ (k - i)) +
        (1 - β) ^ k) = (1 - (1 - γ) * β) * (γ * β * ∑ i ∈ Finset.Icc 1 k,
        (1 - β) ^ (i - 1) * (1 - (1 - γ) * β) ^ (k - i)) + γ * β * (1 - β) ^ k := by ring
    rw [hcalc, ih]; ring
end ScheduleIdentities
end Papers.arxiv_2605_10671
end
end
