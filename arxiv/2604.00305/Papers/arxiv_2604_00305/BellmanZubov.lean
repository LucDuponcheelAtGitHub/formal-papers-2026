module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, S. Sivaranjani, and Jun Liu,
   "Set-Based Value Function Characterization and Neural Approximation of Stabilization Domains for
   Input-Constrained Discrete-Time Systems", arXiv:2604.00305 (v2),
   https://arxiv.org/abs/2604.00305. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00305.ValueFunctions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Basic

/-!
# Bellman-Type and Zubov-Type Functional Equations, Uniqueness, and Radial Control Lyapunov Property

This module formalizes Section IV-B (`\label{sec:Zubov}`, lines 513–729) of Mohamed Serry,
S. Sivaranjani, and Jun Liu, *"Set-Based Value Function Characterization and Neural Approximation
of Stabilization Domains for Input-Constrained Discrete-Time Systems"* (`arXiv:2604.00305v2`),
inside `namespace Papers.arxiv_2604_00305`.

## Main results

* `setValueV_eq_add_setStepMap`, `setValueVReal_eq_add_setStepMap`: Theorem 9
  (`\label{Thm:LyapunovEquation}`, `\eqref{eq:LyapunovEqn}`),
  $\mathcal{V}(X) = \Psi(X) + \mathcal{V}(F(X))$.
* `setValueW_sub_setStepMap_eq_zubovXi`, `setValueW_sub_setStepMap_eq_zubovBeta`,
  `zubovEqn1_iff_zubovEqn2`: Theorem 10 (`\label{thm:ZubovEqns}`, `\eqref{eq:ZubovEqn1}`,
  `\eqref{eq:ZubovEqn2}`).
* `lt_one_of_zubovEqn2_of_tendsto_zero`: Lemma 11,
  $w(X) < 1$ on $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$.
* `eq_setValueVReal_of_lyapunovEqn_of_tendsto_zero`,
  `ofReal_eq_setValueV_of_lyapunovEqn_of_tendsto_zero`: Theorem 12, uniqueness of solutions to
  `\eqref{eq:LyapunovEqn}` on
  $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$.
* `eq_setValueW_of_zubovEqn1_of_bounded_of_tendsto_zero`: Theorem 13, global uniqueness of bounded
  solutions to `\eqref{eq:ZubovEqn1}` on $\mathcal{K}(E)$.
* `setStageCost_reachableCompacts_singleton_succ`,
  `setStageCost_reachableCompacts_singleton_eq_radial`,
  `exists_control_setValueV_singleton_eq_add`, `iInf_setValueV_singleton_lt`,
  `sInf_setValueVReal_singleton_lt`, `sInf_setValueW_singleton_lt`: Theorem 14, strict one-step
  control-Lyapunov decrease for
  $\mathcal{V}(\{x\})$ and $\mathcal{W}(\{x\})$ on $\mathcal{D}_{\mathcal{A}} \setminus
  \mathcal{A}$ under radial monotonicity on `[0, ∞)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00305

open TopologicalSpace Filter Set
open scoped Topology ENNReal

/-! ### 1. Theorem 9: Bellman-Type Functional Equation for $\mathcal{V}$ -/

/-- **Theorem 9** (`\label{Thm:LyapunovEquation}`, extended-real version, lines 517–528):
The value function $\mathcal{V}$ satisfies the Bellman-type functional equation
$\mathcal{V}(X) = \Psi(X) + \mathcal{V}(F(X))$ for all $X \in \mathcal{K}(E)$. -/
theorem setValueV_eq_add_setStepMap {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) :
    setValueV f hf U α X =
      ENNReal.ofReal (setStageCost α X) + setValueV f hf U α (setStepMap f hf U X) := by
  rw [setValueV_def, setValueV_def, tsum_eq_zero_add' CompleteLattice.summable,
    reachableCompacts_zero]
  congr 1
  refine tsum_congr (fun k ↦ ?_)
  rw [reachableCompacts_succ_eq_step]

/-- **Theorem 9** (`\label{Thm:LyapunovEquation}`, real-valued version, lines 517–528):
When $\alpha \ge 0$ and $\mathcal{V}(X) < \infty$, the real-valued value function `setValueVReal`
satisfies $\mathcal{V}_{\mathbb{R}}(X) = \Psi(X) + \mathcal{V}_{\mathbb{R}}(F(X))$. -/
theorem setValueVReal_eq_add_setStepMap {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    {X : NonemptyCompacts E} (hX : setValueV f hf U α X < ⊤) :
    setValueVReal f hf U α X =
      setStageCost α X + setValueVReal f hf U α (setStepMap f hf U X) := by
  have h_eq := setValueV_eq_add_setStepMap f hf U α X
  have h_step_lt : setValueV f hf U α (setStepMap f hf U X) < ⊤ := by
    refine lt_of_le_of_lt ?_ hX
    rw [h_eq]
    exact le_add_self
  rw [setValueVReal_def, h_eq,
    ENNReal.toReal_add ENNReal.ofReal_ne_top h_step_lt.ne,
    ENNReal.toReal_ofReal (setStageCost_nonneg hα_nn X), ← setValueVReal_def]

/-- Multi-step Bellman identity for $\mathcal{V}$: for every $k \in \mathbb{N}$,
$\sum_{j=0}^{k-1} \Psi(\mathcal{R}(X, j)) + \mathcal{V}(\mathcal{R}(X, k)) = \mathcal{V}(X)$. -/
theorem setValueV_reachableCompacts_add_sum {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) (k : ℕ) :
    (∑ j ∈ Finset.range k, ENNReal.ofReal (setStageCost α (reachableCompacts f hf U X j))) +
      setValueV f hf U α (reachableCompacts f hf U X k) = setValueV f hf U α X := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc, reachableCompacts_succ_eq_setStepMap,
      ← setValueV_eq_add_setStepMap, ih]

/-- When $\alpha \ge 0$ and $\mathcal{V}(X) < \infty$, the tail value
$\mathcal{V}_{\mathbb{R}}(\mathcal{R}(X, k))$ converges to $0$ as $k \to \infty$. -/
theorem tendsto_setValueVReal_reachableCompacts_zero {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    {X : NonemptyCompacts E} (hX : setValueV f hf U α X < ⊤) :
    Filter.Tendsto (fun k ↦ setValueVReal f hf U α (reachableCompacts f hf U X k))
      Filter.atTop (nhds 0) := by
  have hsum : Summable (fun j : ℕ ↦ setStageCost α (reachableCompacts f hf U X j)) :=
    (setValueV_lt_top_iff_summable hf U hα_nn X).mp hX
  have h_sub : Filter.Tendsto
      (fun k : ℕ ↦ (∑' j : ℕ, setStageCost α (reachableCompacts f hf U X j)) -
        ∑ j ∈ Finset.range k, setStageCost α (reachableCompacts f hf U X j))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds
      (x := ∑' j : ℕ, setStageCost α (reachableCompacts f hf U X j))).sub
      hsum.hasSum.tendsto_sum_nat
    simpa using h1
  refine h_sub.congr (fun k ↦ ?_)
  rw [setValueVReal_eq_tsum hf U hα_nn (reachableCompacts f hf U X k),
    ← hsum.sum_add_tsum_nat_add k, add_sub_cancel_left]
  refine tsum_congr (fun j ↦ ?_)
  rw [Nat.add_comm j k, reachableCompacts_add]

/-- When $\alpha \ge 0$ and $\mathcal{V}(X) < \infty$,
$\lim_{k \to \infty} \mathcal{W}(\mathcal{R}(X, k)) = 0$. -/
theorem tendsto_setValueW_reachableCompacts_zero {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    {X : NonemptyCompacts E} (hX : setValueV f hf U α X < ⊤) :
    Filter.Tendsto (fun k ↦ setValueW f hf U α (reachableCompacts f hf U X k))
      Filter.atTop (nhds 0) := by
  have hV_lim := tendsto_setValueVReal_reachableCompacts_zero f hf U hα_nn hX
  have h_exp : Filter.Tendsto
      (fun k ↦ 1 - Real.exp (-setValueVReal f hf U α (reachableCompacts f hf U X k)))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.continuous_exp.continuousAt.tendsto.comp hV_lim.neg)
    simpa using h1
  refine h_exp.congr (fun k ↦ ?_)
  have hk_lt : setValueV f hf U α (reachableCompacts f hf U X k) < ⊤ := by
    refine lt_of_le_of_lt ?_ hX
    rw [← setValueV_reachableCompacts_add_sum f hf U α X k]
    exact le_add_self
  exact (setValueW_eq_one_sub_exp_of_lt_top hf U α hk_lt).symm

/-! ### 2. Theorem 10: Zubov-Type Functional Equations for $\mathcal{W}$ -/

/-- Reciprocal relation $(1 - \xi(X))(1 + \beta(X)) = 1$. -/
theorem one_sub_zubovXi_mul_one_add_zubovBeta {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (X : NonemptyCompacts E) :
    (1 - zubovXi α X) * (1 + zubovBeta α X) = 1 := by
  rw [one_sub_zubovXi, one_add_zubovBeta, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- When $\alpha \ge 0$, $\xi(X) \ge 0$ for all $X \in \mathcal{K}(E)$. -/
theorem zubovXi_nonneg {E : Type*} [TopologicalSpace E]
    {α : E → ℝ} (hα : ∀ x, 0 ≤ α x) (X : NonemptyCompacts E) :
    0 ≤ zubovXi α X := by
  rw [zubovXi_def, sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact setStageCost_nonneg hα X

/-- When $\alpha \ge 0$, $\beta(X) \ge 0$ for all $X \in \mathcal{K}(E)$. -/
theorem zubovBeta_nonneg {E : Type*} [TopologicalSpace E]
    {α : E → ℝ} (hα : ∀ x, 0 ≤ α x) (X : NonemptyCompacts E) :
    0 ≤ zubovBeta α X := by
  rw [zubovBeta_def, sub_nonneg, Real.one_le_exp_iff]
  exact setStageCost_nonneg hα X

/-- Equivalence between the two Zubov-type equations `\eqref{eq:ZubovEqn1}` and
`\eqref{eq:ZubovEqn2}` for any candidate function $w : \mathcal{K}(E) \to \mathbb{R}$. -/
theorem zubovEqn1_iff_zubovEqn2 {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (w : NonemptyCompacts E → ℝ)
    (X : NonemptyCompacts E) :
    w X - w (setStepMap f hf U X) = zubovXi α X * (1 - w (setStepMap f hf U X)) ↔
      w X - w (setStepMap f hf U X) = zubovBeta α X * (1 - w X) := by
  have h_rec := one_sub_zubovXi_mul_one_add_zubovBeta α X
  constructor
  · intro h1
    have h_factor : 1 - w X = (1 - zubovXi α X) * (1 - w (setStepMap f hf U X)) := by linarith
    have h_mul : (1 + zubovBeta α X) * (1 - w X) = 1 - w (setStepMap f hf U X) := by
      calc (1 + zubovBeta α X) * (1 - w X)
        _ = ((1 - zubovXi α X) * (1 + zubovBeta α X)) * (1 - w (setStepMap f hf U X)) := by
            rw [h_factor]
            ring
        _ = 1 - w (setStepMap f hf U X) := by rw [h_rec, one_mul]
    linarith
  · intro h2
    have h_factor : 1 - w (setStepMap f hf U X) = (1 + zubovBeta α X) * (1 - w X) := by linarith
    have h_mul : (1 - zubovXi α X) * (1 - w (setStepMap f hf U X)) = 1 - w X := by
      calc (1 - zubovXi α X) * (1 - w (setStepMap f hf U X))
        _ = ((1 - zubovXi α X) * (1 + zubovBeta α X)) * (1 - w X) := by
            rw [h_factor]
            ring
        _ = 1 - w X := by rw [h_rec, one_mul]
    linarith

/-- **Theorem 10** (`\label{thm:ZubovEqns}`, first equation `\eqref{eq:ZubovEqn1}`,
lines 529–546): For all $X \in \mathcal{K}(E)$,
$\mathcal{W}(X) - \mathcal{W}(F(X)) = \xi(X)(1 - \mathcal{W}(F(X)))$. -/
theorem setValueW_sub_setStepMap_eq_zubovXi {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    (X : NonemptyCompacts E) :
    setValueW f hf U α X - setValueW f hf U α (setStepMap f hf U X) =
      zubovXi α X * (1 - setValueW f hf U α (setStepMap f hf U X)) := by
  by_cases hX : setValueV f hf U α X = ⊤
  · have h_step_top : setValueV f hf U α (setStepMap f hf U X) = ⊤ := by
      have h_eq := setValueV_eq_add_setStepMap f hf U α X
      rw [hX] at h_eq
      by_contra hne
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hne⟩ h_eq.symm
    have hWX : setValueW f hf U α X = 1 := by simp [setValueW_def, hX]
    have hWStep : setValueW f hf U α (setStepMap f hf U X) = 1 := by
      simp [setValueW_def, h_step_top]
    rw [hWX, hWStep]
    ring
  · have hX_lt : setValueV f hf U α X < ⊤ := lt_top_iff_ne_top.mpr hX
    have hStep_lt : setValueV f hf U α (setStepMap f hf U X) < ⊤ := by
      refine lt_of_le_of_lt ?_ hX_lt
      rw [setValueV_eq_add_setStepMap f hf U α X]
      exact le_add_self
    rw [setValueW_eq_one_sub_exp_of_lt_top hf U α hX_lt,
      setValueW_eq_one_sub_exp_of_lt_top hf U α hStep_lt,
      setValueVReal_eq_add_setStepMap f hf U hα_nn hX_lt,
      zubovXi_def, neg_add, Real.exp_add]
    ring

/-- **Theorem 10** (`\label{thm:ZubovEqns}`, second equation `\eqref{eq:ZubovEqn2}`,
lines 529–546): For all $X \in \mathcal{K}(E)$,
$\mathcal{W}(X) - \mathcal{W}(F(X)) = \beta(X)(1 - \mathcal{W}(X))$. -/
theorem setValueW_sub_setStepMap_eq_zubovBeta {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    (X : NonemptyCompacts E) :
    setValueW f hf U α X - setValueW f hf U α (setStepMap f hf U X) =
      zubovBeta α X * (1 - setValueW f hf U α X) :=
  (zubovEqn1_iff_zubovEqn2 f hf U α (setValueW f hf U α) X).mp
    (setValueW_sub_setStepMap_eq_zubovXi f hf U hα_nn X)

/-! ### 3. Lemma 11: Strict Bound $w(X) < 1$ on $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$ -/

/-- **Lemma 11** (`\label{lem:boundedness}`, lines 555–577): If $w : \mathcal{K}(E) \to \mathbb{R}$
satisfies the Zubov equation `\eqref{eq:ZubovEqn2}` and $\lim_{k \to \infty} w(\mathcal{R}(X, k))
= 0$ for every $X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$, then $w(X) < 1$ for all
$X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$. -/
theorem lt_one_of_zubovEqn2_of_tendsto_zero {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    {w : NonemptyCompacts E → ℝ}
    (hw_eq : ∀ X : NonemptyCompacts E,
      w X - w (setStepMap f hf U X) = zubovBeta α X * (1 - w X))
    (hw_lim : ∀ X ∈ compactsIntersectingDOS f (U : Set U_sp) A,
      Filter.Tendsto (fun k ↦ w (reachableCompacts f hf U X k)) Filter.atTop (nhds 0))
    {X : NonemptyCompacts E} (hX : X ∈ compactsIntersectingDOS f (U : Set U_sp) A) :
    w X < 1 := by
  by_contra h_ge
  have h1_le : 1 ≤ w X := le_of_not_gt h_ge
  have h_all : ∀ k : ℕ, 1 ≤ w (reachableCompacts f hf U X k) := by
    intro k
    induction k with
    | zero => simpa using h1_le
    | succ m ih =>
      rw [reachableCompacts_succ_eq_setStepMap]
      have h_step := hw_eq (reachableCompacts f hf U X m)
      have h_beta_nn := zubovBeta_nonneg hα_nn (reachableCompacts f hf U X m)
      have h_prod_nonpos :
          zubovBeta α (reachableCompacts f hf U X m) *
            (1 - w (reachableCompacts f hf U X m)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h_beta_nn (sub_nonpos.mpr ih)
      linarith
  have h_lim_ge : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto (hw_lim X hX) (Filter.Eventually.of_forall h_all)
  linarith

/-! ### 4. Theorem 12: Uniqueness for the Bellman-Type Equation -/

/-- Finite-horizon telescoping identity for any function $v : \mathcal{K}(E) \to \mathbb{R}$
satisfying the Bellman-type equation $v(Y) = \Psi(Y) + v(F(Y))$. -/
theorem eq_sum_add_reachableCompacts_of_lyapunovEqn {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {v : NonemptyCompacts E → ℝ}
    (hv_eq : ∀ Y : NonemptyCompacts E, v Y = setStageCost α Y + v (setStepMap f hf U Y))
    (X : NonemptyCompacts E) (k : ℕ) :
    v X = (∑ j ∈ Finset.range k, setStageCost α (reachableCompacts f hf U X j)) +
      v (reachableCompacts f hf U X k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc, reachableCompacts_succ_eq_setStepMap,
      ← hv_eq (reachableCompacts f hf U X m), ← ih]

/-- **Theorem 12** (`\label{thm:LyapunovEqnUniqueness}`, lines 580–596): If
$v : \mathcal{K}(E) \to \mathbb{R}$ satisfies $v(Y) = \Psi(Y) + v(F(Y))$ for all
$Y \in \mathcal{K}(E)$ and $\lim_{k \to \infty} v(\mathcal{R}(X, k)) = 0$ for every
$X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$, then $v(X) = \mathcal{V}_{\mathbb{R}}(X)$ for all
$X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$. -/
theorem eq_setValueVReal_of_lyapunovEqn_of_tendsto_zero {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {v : NonemptyCompacts E → ℝ}
    (hv_eq : ∀ X : NonemptyCompacts E, v X = setStageCost α X + v (setStepMap f hf U X))
    (hv_lim : ∀ X ∈ compactsIntersectingDOS f (U : Set U_sp) A,
      Filter.Tendsto (fun k ↦ v (reachableCompacts f hf U X k)) Filter.atTop (nhds 0))
    {X : NonemptyCompacts E} (hX : X ∈ compactsIntersectingDOS f (U : Set U_sp) A) :
    v X = setValueVReal f hf U α X := by
  have hX_lt : setValueV f hf U α X < ⊤ :=
    setValueV_lt_top_of_mem_compactsIntersectingDOS hf U hstab hα hp hX
  have hsum : Summable (fun j : ℕ ↦ setStageCost α (reachableCompacts f hf U X j)) :=
    (setValueV_lt_top_iff_summable hf U hα.nonneg X).mp hX_lt
  have h_rhs_lim : Filter.Tendsto
      (fun k : ℕ ↦ (∑ j ∈ Finset.range k, setStageCost α (reachableCompacts f hf U X j)) +
        v (reachableCompacts f hf U X k))
      Filter.atTop (nhds (setValueVReal f hf U α X)) := by
    rw [setValueVReal_eq_tsum hf U hα.nonneg X, ← add_zero (∑' j : ℕ, _)]
    exact hsum.hasSum.tendsto_sum_nat.add (hv_lim X hX)
  have h_const : Filter.Tendsto
      (fun k : ℕ ↦ (∑ j ∈ Finset.range k, setStageCost α (reachableCompacts f hf U X j)) +
        v (reachableCompacts f hf U X k))
      Filter.atTop (nhds (v X)) := by
    refine tendsto_const_nhds.congr (fun k ↦ ?_)
    exact eq_sum_add_reachableCompacts_of_lyapunovEqn hf U α hv_eq X k
  exact tendsto_nhds_unique h_const h_rhs_lim

/-- Extended-real corollary of Theorem 12: under the
hypotheses of Theorem 12, $\mathrm{ofReal}(v(X)) = \mathcal{V}(X)$ for all
$X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$. -/
theorem ofReal_eq_setValueV_of_lyapunovEqn_of_tendsto_zero {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {v : NonemptyCompacts E → ℝ}
    (hv_eq : ∀ X : NonemptyCompacts E, v X = setStageCost α X + v (setStepMap f hf U X))
    (hv_lim : ∀ X ∈ compactsIntersectingDOS f (U : Set U_sp) A,
      Filter.Tendsto (fun k ↦ v (reachableCompacts f hf U X k)) Filter.atTop (nhds 0))
    {X : NonemptyCompacts E} (hX : X ∈ compactsIntersectingDOS f (U : Set U_sp) A) :
    ENNReal.ofReal (v X) = setValueV f hf U α X := by
  rw [eq_setValueVReal_of_lyapunovEqn_of_tendsto_zero hf U hstab hα hp hv_eq hv_lim hX]
  exact ofReal_setValueVReal_eq_setValueV hf U α
    (setValueV_lt_top_of_mem_compactsIntersectingDOS hf U hstab hα hp hX)

/-! ### 5. Theorem 13: Global Uniqueness for the Zubov-Type Equation -/

/-- Difference equation `\eqref{eq:difference1}` (lines 607–609) for any two solutions $w_1, w_2$
of the Zubov equation `\eqref{eq:ZubovEqn1}`:
$w_1(X) - w_2(X) = (1 - \xi(X))(w_1(F(X)) - w_2(F(X)))$. -/
theorem sub_eq_one_sub_zubovXi_mul_sub {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {w₁ w₂ : NonemptyCompacts E → ℝ}
    {X : NonemptyCompacts E}
    (h₁ : w₁ X - w₁ (setStepMap f hf U X) = zubovXi α X * (1 - w₁ (setStepMap f hf U X)))
    (h₂ : w₂ X - w₂ (setStepMap f hf U X) = zubovXi α X * (1 - w₂ (setStepMap f hf U X))) :
    w₁ X - w₂ X =
      (1 - zubovXi α X) * (w₁ (setStepMap f hf U X) - w₂ (setStepMap f hf U X)) := by
  linarith

/-- Forward difference equation (line 633) for any two solutions $w_1, w_2$ of the Zubov equation
`\eqref{eq:ZubovEqn2}`:
$w_1(F(Y)) - w_2(F(Y)) = (1 + \beta(Y))(w_1(Y) - w_2(Y))$. -/
theorem sub_setStepMap_eq_one_add_zubovBeta_mul_sub {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {w₁ w₂ : NonemptyCompacts E → ℝ}
    {Y : NonemptyCompacts E}
    (h₁ : w₁ Y - w₁ (setStepMap f hf U Y) = zubovBeta α Y * (1 - w₁ Y))
    (h₂ : w₂ Y - w₂ (setStepMap f hf U Y) = zubovBeta α Y * (1 - w₂ Y)) :
    w₁ (setStepMap f hf U Y) - w₂ (setStepMap f hf U Y) =
      (1 + zubovBeta α Y) * (w₁ Y - w₂ Y) := by
  linarith

/-- Multi-step product difference equation (line 635) for any two solutions $w_1, w_2$ of
`\eqref{eq:ZubovEqn2}`:
$w_1(\mathcal{R}(X, j)) - w_2(\mathcal{R}(X, j)) =
\bigl(\prod_{k=0}^{j-1} (1 + \beta(\mathcal{R}(X, k)))\bigr)(w_1(X) - w_2(X))$. -/
theorem sub_reachableCompacts_eq_prod_one_add_zubovBeta_mul_sub {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {w₁ w₂ : NonemptyCompacts E → ℝ}
    (h₁ : ∀ Y : NonemptyCompacts E,
      w₁ Y - w₁ (setStepMap f hf U Y) = zubovBeta α Y * (1 - w₁ Y))
    (h₂ : ∀ Y : NonemptyCompacts E,
      w₂ Y - w₂ (setStepMap f hf U Y) = zubovBeta α Y * (1 - w₂ Y))
    (X : NonemptyCompacts E) (j : ℕ) :
    w₁ (reachableCompacts f hf U X j) - w₂ (reachableCompacts f hf U X j) =
      (∏ k ∈ Finset.range j, (1 + zubovBeta α (reachableCompacts f hf U X k))) *
        (w₁ X - w₂ X) := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, reachableCompacts_succ_eq_setStepMap,
      sub_setStepMap_eq_one_add_zubovBeta_mul_sub hf U α
        (h₁ (reachableCompacts f hf U X m)) (h₂ (reachableCompacts f hf U X m)),
      ih]
    ring

/-- The inverse Kruzhkov transformation $v(Y) = -\ln(1 - w(Y))$ converts a solution $w < 1$ of
`\eqref{eq:ZubovEqn1}` into a solution of the Bellman-type equation `\eqref{eq:LyapunovEqn}`
(proof of Theorem 13, line 611). -/
theorem neg_log_one_sub_satisfies_lyapunovEqn {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {w : NonemptyCompacts E → ℝ}
    {Y : NonemptyCompacts E}
    (hw_eq : w Y - w (setStepMap f hf U Y) = zubovXi α Y * (1 - w (setStepMap f hf U Y)))
    (hw_step : w (setStepMap f hf U Y) < 1) :
    -Real.log (1 - w Y) =
      setStageCost α Y + (-Real.log (1 - w (setStepMap f hf U Y))) := by
  have h_factor : 1 - w Y = Real.exp (-setStageCost α Y) * (1 - w (setStepMap f hf U Y)) := by
    have h1 : 1 - w Y = (1 - zubovXi α Y) * (1 - w (setStepMap f hf U Y)) := by linarith
    rw [h1, one_sub_zubovXi]
  have h_pos : 0 < 1 - w (setStepMap f hf U Y) := sub_pos.mpr hw_step
  rw [h_factor, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt h_pos), Real.log_exp]
  ring

/-- **Theorem 13** (lines 599–643): Let $w : \mathcal{K}(E) \to \mathbb{R}$ be a bounded function
satisfying the Zubov equation `\eqref{eq:ZubovEqn1}` on $\mathcal{K}(E)$ such that
$\lim_{k \to \infty} w(\mathcal{R}(X, k)) = 0$ for all
$X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$. Then $w = \mathcal{W}$. -/
theorem eq_setValueW_of_zubovEqn1_of_bounded_of_tendsto_zero {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {w : NonemptyCompacts E → ℝ}
    (hw_bdd : ∃ B : ℝ, ∀ X : NonemptyCompacts E, |w X| ≤ B)
    (hw_eq : ∀ X : NonemptyCompacts E,
      w X - w (setStepMap f hf U X) = zubovXi α X * (1 - w (setStepMap f hf U X)))
    (hw_lim : ∀ X ∈ compactsIntersectingDOS f (U : Set U_sp) A,
      Filter.Tendsto (fun k ↦ w (reachableCompacts f hf U X k)) Filter.atTop (nhds 0)) :
    w = setValueW f hf U α := by
  ext X
  have hw_beta : ∀ Y : NonemptyCompacts E,
      w Y - w (setStepMap f hf U Y) = zubovBeta α Y * (1 - w Y) :=
    fun Y ↦ (zubovEqn1_iff_zubovEqn2 f hf U α w Y).mp (hw_eq Y)
  have hW_beta : ∀ Y : NonemptyCompacts E,
      setValueW f hf U α Y - setValueW f hf U α (setStepMap f hf U Y) =
        zubovBeta α Y * (1 - setValueW f hf U α Y) :=
    setValueW_sub_setStepMap_eq_zubovBeta f hf U hα.nonneg
  have h_prod_eq : ∀ (Y : NonemptyCompacts E) (j : ℕ),
      w (reachableCompacts f hf U Y j) - setValueW f hf U α (reachableCompacts f hf U Y j) =
        (∏ k ∈ Finset.range j,
          Real.exp (setStageCost α (reachableCompacts f hf U Y k))) *
          (w Y - setValueW f hf U α Y) := by
    intro Y j
    have h1 := sub_reachableCompacts_eq_prod_one_add_zubovBeta_mul_sub
      hf U α hw_beta hW_beta Y j
    simpa only [one_add_zubovBeta] using h1
  have h_one_le_prod : ∀ (Y : NonemptyCompacts E) (j : ℕ),
      1 ≤ ∏ k ∈ Finset.range j,
        Real.exp (setStageCost α (reachableCompacts f hf U Y k)) := by
    intro Y j
    rw [← Real.exp_sum, Real.one_le_exp_iff]
    exact Finset.sum_nonneg (fun k _ ↦ setStageCost_nonneg hα.nonneg _)
  have h_abs_le : ∀ (Y : NonemptyCompacts E) (j : ℕ),
      |w Y - setValueW f hf U α Y| ≤
        |w (reachableCompacts f hf U Y j) -
          setValueW f hf U α (reachableCompacts f hf U Y j)| := by
    intro Y j
    rw [h_prod_eq Y j, abs_mul,
      abs_of_nonneg (zero_le_one.trans (h_one_le_prod Y j))]
    exact le_mul_of_one_le_left (abs_nonneg _) (h_one_le_prod Y j)
  by_cases h_reach : ∃ j : ℕ,
      reachableCompacts f hf U X j ∈ compactsIntersectingDOS f (U : Set U_sp) A
  · rcases h_reach with ⟨j, hj⟩
    let Y := reachableCompacts f hf U X j
    have hY_lt : setValueV f hf U α Y < ⊤ :=
      setValueV_lt_top_of_mem_compactsIntersectingDOS hf U hstab hα hp hj
    have h_diff_lim : Filter.Tendsto
        (fun k : ℕ ↦ |w (reachableCompacts f hf U Y k) -
          setValueW f hf U α (reachableCompacts f hf U Y k)|)
        Filter.atTop (nhds 0) := by
      have h_sub := (hw_lim Y hj).sub
        (tendsto_setValueW_reachableCompacts_zero f hf U hα.nonneg hY_lt)
      simpa using h_sub.abs
    have hY_zero : |w Y - setValueW f hf U α Y| ≤ 0 :=
      ge_of_tendsto h_diff_lim (Filter.Eventually.of_forall (h_abs_le Y))
    have hX_zero : |w X - setValueW f hf U α X| ≤ 0 :=
      (h_abs_le X j).trans hY_zero
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hX_zero)
  · have h_not_reach : ∀ j : ℕ,
        reachableCompacts f hf U X j ∉ compactsIntersectingDOS f (U : Set U_sp) A :=
      fun j hj ↦ h_reach ⟨j, hj⟩
    rcases hw_bdd with ⟨B, hB⟩
    let c : ℝ := α_low * r ^ p_bar
    have hc_pos : 0 < c := mul_pos hα.α_low_pos (Real.rpow_pos_of_pos hstab.r_pos p_bar)
    by_contra h_ne
    have h_diff_pos : 0 < |w X - setValueW f hf U α X| :=
      abs_pos.mpr (sub_ne_zero.mpr h_ne)
    have h_exp_bound : ∀ j : ℕ,
        Real.exp ((j : ℝ) * c) * |w X - setValueW f hf U α X| ≤ B + 1 := by
      intro j
      have h_prod_ge : Real.exp ((j : ℝ) * c) ≤
          ∏ k ∈ Finset.range j,
            Real.exp (setStageCost α (reachableCompacts f hf U X k)) := by
        rw [← Real.exp_sum]
        have h_sum_ge : ∑ _k ∈ Finset.range j, c ≤
            ∑ k ∈ Finset.range j, setStageCost α (reachableCompacts f hf U X k) :=
          Finset.sum_le_sum (fun k _ ↦ by
            simpa only [reachableCompacts_zero] using
              setStageCost_reachableCompacts_ge_of_notMem_compactsIntersectingDOS
                hf U hstab hα hp (h_not_reach k) 0)
        simpa [nsmul_eq_mul, Real.exp_le_exp] using h_sum_ge
      have h1 : Real.exp ((j : ℝ) * c) * |w X - setValueW f hf U α X| ≤
          |w (reachableCompacts f hf U X j) -
            setValueW f hf U α (reachableCompacts f hf U X j)| := by
        rw [h_prod_eq X j, abs_mul,
          abs_of_nonneg (zero_le_one.trans (h_one_le_prod X j))]
        exact mul_le_mul_of_nonneg_right h_prod_ge (abs_nonneg _)
      have h2 : |w (reachableCompacts f hf U X j) -
          setValueW f hf U α (reachableCompacts f hf U X j)| ≤ B + 1 := by
        have h_tri := abs_sub (w (reachableCompacts f hf U X j))
          (setValueW f hf U α (reachableCompacts f hf U X j))
        have hw_le := hB (reachableCompacts f hf U X j)
        have hW_abs : |setValueW f hf U α (reachableCompacts f hf U X j)| ≤ 1 := by
          rw [abs_of_nonneg (setValueW_nonneg f hf U α _)]
          exact setValueW_le_one f hf U α _
        linarith
      exact h1.trans h2
    have h_lim_top : Filter.Tendsto
        (fun j : ℕ ↦ Real.exp ((j : ℝ) * c) * |w X - setValueW f hf U α X|)
        Filter.atTop Filter.atTop :=
      (Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop).atTop_mul_const hc_pos)).atTop_mul_const h_diff_pos
    rcases (h_lim_top.eventually_gt_atTop (B + 1)).exists with ⟨j, hj_gt⟩
    linarith [h_exp_bound j]

/-! ### 6. Theorem 14: Sufficient Radial Condition for Control-Lyapunov Decrease -/

private lemma iterate_nonneg_of_nonneg {Γ : ℝ → ℝ} (hΓ_nn : ∀ s, 0 ≤ s → 0 ≤ Γ s)
    (m : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Γ^[m] s := by
  induction m generalizing s with
  | zero => exact hs
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hΓ_nn s hs)

private lemma monotoneOn_iterate_Ici {Γ : ℝ → ℝ} (hΓ_mono : MonotoneOn Γ (Set.Ici 0))
    (hΓ_nn : ∀ s, 0 ≤ s → 0 ≤ Γ s) (m : ℕ) :
    MonotoneOn (Γ^[m]) (Set.Ici 0) := by
  induction m with
  | zero => exact fun _ _ _ _ h ↦ h
  | succ m ih =>
    intro a ha b hb hab
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (hΓ_nn a ha) (hΓ_nn b hb) (hΓ_mono ha hb hab)

/-- Stepwise singleton stage-cost recurrence (proof of Theorem 14, equation `(673)`):
$m_{k+1}(x) = \inf_{u \in U} m_k(f(x, u))$, where
$m_k(x) = \Psi(\mathcal{R}(\{x\}, k))$. -/
theorem setStageCost_reachableCompacts_singleton_succ {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α) (x : E) (k : ℕ) :
    setStageCost α (reachableCompacts f hf U {x} (k + 1)) =
      sInf ((fun u ↦ setStageCost α (reachableCompacts f hf U {f x u} k)) '' (U : Set U_sp)) := by
  let g : U_sp → ℝ := fun u ↦ setStageCost α (reachableCompacts f hf U {f x u} k)
  have h_le : ∀ u ∈ (U : Set U_sp),
      setStageCost α (reachableCompacts f hf U {x} (k + 1)) ≤ g u := by
    intro u hu
    refine setStageCost_anti hα ?_
    change (reachableCompacts f hf U {f x u} k : Set E) ⊆
      (reachableCompacts f hf U {x} (k + 1) : Set E)
    rw [reachableCompacts_singleton_succ_iUnion]
    intro y hy
    rw [Set.mem_iUnion₂]
    exact ⟨u, hu, hy⟩
  have h_bdd : BddBelow (g '' (U : Set U_sp)) := by
    refine ⟨setStageCost α (reachableCompacts f hf U {x} (k + 1)), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact h_le u hu
  refine le_antisymm ?_ ?_
  · refine le_csInf (U.nonempty.image g) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact h_le u hu
  · rw [le_setStageCost_iff hα]
    intro y hy
    change y ∈ (reachableCompacts f hf U {x} (k + 1) : Set E) at hy
    rw [reachableCompacts_singleton_succ_iUnion, Set.mem_iUnion₂] at hy
    rcases hy with ⟨u, hu, hy_u⟩
    exact (csInf_le h_bdd (Set.mem_image_of_mem g hu)).trans
      (setStageCost_le_of_mem hα hy_u)

/-- Radial stage-cost composition formula (proof of Theorem 14, equations `(689)–(713)`):
if $\alpha(x) = \phi(\rho(x))$ with $\rho \ge 0$, $\Gamma : [0, \infty) \to [0, \infty)$, and
$\inf_{u \in U} \rho(f(x, u)) = \Gamma(\rho(x))$ where $\phi, \Gamma$ are nondecreasing on
$[0, \infty)$, then $\Psi(\mathcal{R}(\{x\}, k)) = \phi(\Gamma^k(\rho(x)))$. -/
theorem setStageCost_reachableCompacts_singleton_eq_radial {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α ρ : E → ℝ} {φ Γ : ℝ → ℝ}
    (hα : Continuous α) (hρ : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hΓ_mono : MonotoneOn Γ (Set.Ici 0))
    (hΓ_nn : ∀ s, 0 ≤ s → 0 ≤ Γ s) (hα_eq : ∀ x, α x = φ (ρ x))
    (hΓ_eq : ∀ x, sInf ((fun u ↦ ρ (f x u)) '' (U : Set U_sp)) = Γ (ρ x))
    (k : ℕ) (x : E) :
    setStageCost α (reachableCompacts f hf U {x} k) = φ (Γ^[k] (ρ x)) := by
  induction k generalizing x with
  | zero =>
    rw [reachableCompacts_zero, setStageCost_singleton, hα_eq x, Function.iterate_zero_apply]
  | succ m ih =>
    rw [setStageCost_reachableCompacts_singleton_succ f hf U hα x m]
    have h_step_cont : Continuous (fun u : U_sp ↦ ρ (f x u)) :=
      hρ.comp (hf.comp (continuous_const.prodMk continuous_id))
    rcases exists_mem_eq_setStageCost h_step_cont U with ⟨u_x, hu_x, hu_x_eq⟩
    rw [setStageCost_def, hΓ_eq x] at hu_x_eq
    have hu_x_le : ∀ u ∈ (U : Set U_sp), ρ (f x u_x) ≤ ρ (f x u) := by
      intro u hu
      have hle := setStageCost_le_of_mem h_step_cont hu
      rwa [setStageCost_def, hΓ_eq x, ← hu_x_eq] at hle
    have hψ_mono : MonotoneOn (fun t ↦ φ (Γ^[m] t)) (Set.Ici 0) := by
      intro a ha b hb hab
      exact hφ_mono (iterate_nonneg_of_nonneg hΓ_nn m ha) (iterate_nonneg_of_nonneg hΓ_nn m hb)
        (monotoneOn_iterate_Ici hΓ_mono hΓ_nn m ha hb hab)
    have h_img_eq :
        ((fun u ↦ setStageCost α (reachableCompacts f hf U {f x u} m)) '' (U : Set U_sp)) =
          ((fun u ↦ φ (Γ^[m] (ρ (f x u)))) '' (U : Set U_sp)) := by
      ext v
      simp only [Set.mem_image, ih]
    rw [h_img_eq, Function.iterate_succ_apply, ← hu_x_eq]
    have h_bdd : BddBelow ((fun u ↦ φ (Γ^[m] (ρ (f x u)))) '' (U : Set U_sp)) := by
      refine ⟨φ (Γ^[m] (ρ (f x u_x))), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hψ_mono (hρ_nn _) (hρ_nn _) (hu_x_le u hu)
    refine le_antisymm ?_ ?_
    · exact csInf_le h_bdd (Set.mem_image_of_mem (fun u ↦ φ (Γ^[m] (ρ (f x u)))) hu_x)
    · refine le_csInf (U.nonempty.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hψ_mono (hρ_nn _) (hρ_nn _) (hu_x_le u hu)

/-- Under the radial hypotheses of Theorem 14, for every $x \in E$ there exists an input
$u_x \in U$ that simultaneously minimizes $u \mapsto \mathcal{V}(\{f(x, u)\})$ over $U$ and
satisfies $\mathcal{V}(\{x\}) = \alpha(x) + \mathcal{V}(\{f(x, u_x)\})$
(proof of Theorem 14, lines 715–727). -/
theorem exists_control_setValueV_singleton_eq_add {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α ρ : E → ℝ} {φ Γ : ℝ → ℝ}
    (hα : Continuous α) (hρ : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hΓ_mono : MonotoneOn Γ (Set.Ici 0))
    (hΓ_nn : ∀ s, 0 ≤ s → 0 ≤ Γ s) (hα_eq : ∀ x, α x = φ (ρ x))
    (hΓ_eq : ∀ x, sInf ((fun u ↦ ρ (f x u)) '' (U : Set U_sp)) = Γ (ρ x))
    (x : E) :
    ∃ u_x ∈ U,
      (∀ u ∈ U, setValueV f hf U α {f x u_x} ≤ setValueV f hf U α {f x u}) ∧
        setValueV f hf U α {x} =
          ENNReal.ofReal (α x) + setValueV f hf U α {f x u_x} := by
  have h_step_cont : Continuous (fun u : U_sp ↦ ρ (f x u)) :=
    hρ.comp (hf.comp (continuous_const.prodMk continuous_id))
  rcases exists_mem_eq_setStageCost h_step_cont U with ⟨u_x, hu_x, hu_x_eq⟩
  rw [setStageCost_def, hΓ_eq x] at hu_x_eq
  have hu_x_le : ∀ u ∈ (U : Set U_sp), ρ (f x u_x) ≤ ρ (f x u) := by
    intro u hu
    have hle := setStageCost_le_of_mem h_step_cont hu
    rwa [setStageCost_def, hΓ_eq x, ← hu_x_eq] at hle
  refine ⟨u_x, hu_x, ?_, ?_⟩
  · intro u hu
    rw [setValueV_def, setValueV_def]
    refine tsum_le_tsum (fun k ↦ ENNReal.ofReal_le_ofReal ?_)
    rw [setStageCost_reachableCompacts_singleton_eq_radial
        f hf U hα hρ hρ_nn hφ_mono hΓ_mono hΓ_nn hα_eq hΓ_eq k (f x u_x),
      setStageCost_reachableCompacts_singleton_eq_radial
        f hf U hα hρ hρ_nn hφ_mono hΓ_mono hΓ_nn hα_eq hΓ_eq k (f x u)]
    exact hφ_mono (iterate_nonneg_of_nonneg hΓ_nn k (hρ_nn _))
      (iterate_nonneg_of_nonneg hΓ_nn k (hρ_nn _))
      (monotoneOn_iterate_Ici hΓ_mono hΓ_nn k (hρ_nn _) (hρ_nn _) (hu_x_le u hu))
  · rw [setValueV_def, setValueV_def, tsum_eq_zero_add' CompleteLattice.summable,
      reachableCompacts_zero, setStageCost_singleton]
    congr 1
    refine tsum_congr (fun k ↦ ?_)
    rw [setStageCost_reachableCompacts_singleton_eq_radial
        f hf U hα hρ hρ_nn hφ_mono hΓ_mono hΓ_nn hα_eq hΓ_eq (k + 1) x,
      setStageCost_reachableCompacts_singleton_eq_radial
        f hf U hα hρ hρ_nn hφ_mono hΓ_mono hΓ_nn hα_eq hΓ_eq k (f x u_x),
      Function.iterate_succ_apply, hu_x_eq]

/-- For any $x \in \mathcal{D}_{\mathcal{A}} \setminus \mathcal{A}$ under the radial hypotheses of
Theorem 14, there exists $u_x \in U$ such that $\mathcal{V}(\{x\}) < \infty$,
$\mathcal{V}(\{f(x, u_x)\}) < \infty$, $\alpha(x) > 0$,
$\mathcal{V}(\{x\}) = \mathrm{ofReal}(\alpha(x)) + \mathcal{V}(\{f(x, u_x)\})$, and
$\mathcal{V}_{\mathbb{R}}(\{x\}) = \alpha(x) + \mathcal{V}_{\mathbb{R}}(\{f(x, u_x)\})$. -/
theorem exists_control_setValueVReal_singleton_eq_add_of_mem_diff {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α ρ : E → ℝ} {φ Γ : ℝ → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (hρ : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hΓ_mono : MonotoneOn Γ (Set.Ici 0))
    (hΓ_nn : ∀ s, 0 ≤ s → 0 ≤ Γ s) (hα_eq : ∀ x, α x = φ (ρ x))
    (hΓ_eq : ∀ x, sInf ((fun u ↦ ρ (f x u)) '' (U : Set U_sp)) = Γ (ρ x))
    {x : E} (hx : x ∈ domainOfStabilization f (U : Set U_sp) A \ A) :
    ∃ u_x ∈ U,
      setValueV f hf U α {x} < ⊤ ∧
      setValueV f hf U α {f x u_x} < ⊤ ∧
      0 < α x ∧
      setValueV f hf U α {x} = ENNReal.ofReal (α x) + setValueV f hf U α {f x u_x} ∧
      setValueVReal f hf U α {x} = α x + setValueVReal f hf U α {f x u_x} := by
  rcases exists_control_setValueV_singleton_eq_add
    f hf U hα.continuous_α hρ hρ_nn hφ_mono hΓ_mono hΓ_nn hα_eq hΓ_eq x with
    ⟨u_x, hu_x, _, h_eq⟩
  have hx_lt_top : setValueV f hf U α {x} < ⊤ := by
    rw [← mem_sublevelVInfty_iff, sublevelVInfty_eq_domainOfStabilization hf U hstab hα hp]
    exact hx.1
  have h_ux_lt_top : setValueV f hf U α {f x u_x} < ⊤ := by
    refine lt_of_le_of_lt ?_ hx_lt_top
    rw [h_eq]
    exact le_add_self
  have hα_pos : 0 < α x := by
    apply hα.pos_of_notMem_closure hA_ne
    rw [hA_closed.closure_eq]
    exact hx.2
  have h_real_eq : setValueVReal f hf U α {x} =
      α x + setValueVReal f hf U α {f x u_x} := by
    rw [setValueVReal_def, h_eq,
      ENNReal.toReal_add ENNReal.ofReal_ne_top h_ux_lt_top.ne,
      ENNReal.toReal_ofReal (hα.nonneg x), ← setValueVReal_def]
  exact ⟨u_x, hu_x, hx_lt_top, h_ux_lt_top, hα_pos, h_eq, h_real_eq⟩

/-- **Theorem 14** (`\label{thm:radial-sufficient-condition}`, extended-real version for
$\mathcal{V}$, lines 645–662): Under the radial hypotheses, for every
$x \in \mathcal{D}_{\mathcal{A}} \setminus \mathcal{A}$,
$\inf_{u \in U} \mathcal{V}(\{f(x, u)\}) < \mathcal{V}(\{x\})$. -/
theorem iInf_setValueV_singleton_lt {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α ρ : E → ℝ} {φ Γ : ℝ → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (hρ : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hΓ_mono : MonotoneOn Γ (Set.Ici 0))
    (hΓ_nn : ∀ s, 0 ≤ s → 0 ≤ Γ s) (hα_eq : ∀ x, α x = φ (ρ x))
    (hΓ_eq : ∀ x, sInf ((fun u ↦ ρ (f x u)) '' (U : Set U_sp)) = Γ (ρ x))
    {x : E} (hx : x ∈ domainOfStabilization f (U : Set U_sp) A \ A) :
    (⨅ u ∈ (U : Set U_sp), setValueV f hf U α {f x u}) < setValueV f hf U α {x} := by
  rcases exists_control_setValueVReal_singleton_eq_add_of_mem_diff
    hf U hstab hα hp hA_closed hA_ne hρ hρ_nn hφ_mono hΓ_mono hΓ_nn hα_eq hΓ_eq hx with
    ⟨u_x, hu_x, _, h_ux_lt_top, hα_pos, h_eq, _⟩
  have h_iInf_le : (⨅ u ∈ (U : Set U_sp), setValueV f hf U α {f x u}) ≤
      setValueV f hf U α {f x u_x} :=
    biInf_le (fun u ↦ setValueV f hf U α {f x u}) hu_x
  refine h_iInf_le.trans_lt ?_
  rw [h_eq, add_comm]
  exact ENNReal.lt_add_right h_ux_lt_top.ne (ENNReal.ofReal_pos.mpr hα_pos).ne'

/-- **Theorem 14** (`\label{thm:radial-sufficient-condition}`, real-valued version for
$\mathcal{V}_{\mathbb{R}}$, lines 645–662): Under the radial hypotheses, for every
$x \in \mathcal{D}_{\mathcal{A}} \setminus \mathcal{A}$, taking the infimum over admissible
controls whose next state stays in the finite-value domain $\mathcal{D}_{\mathcal{A}}$
(`setValueV ... < ⊤`, avoiding `ENNReal.toReal ⊤ = 0`),
$\inf_{u \in U,\, \mathcal{V}(\{f(x,u)\}) < \infty} \mathcal{V}_{\mathbb{R}}(\{f(x, u)\})
< \mathcal{V}_{\mathbb{R}}(\{x\})$. -/
theorem sInf_setValueVReal_singleton_lt {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α ρ : E → ℝ} {φ Γ : ℝ → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (hρ : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hΓ_mono : MonotoneOn Γ (Set.Ici 0))
    (hΓ_nn : ∀ s, 0 ≤ s → 0 ≤ Γ s) (hα_eq : ∀ x, α x = φ (ρ x))
    (hΓ_eq : ∀ x, sInf ((fun u ↦ ρ (f x u)) '' (U : Set U_sp)) = Γ (ρ x))
    {x : E} (hx : x ∈ domainOfStabilization f (U : Set U_sp) A \ A) :
    sInf ((fun u ↦ setValueVReal f hf U α {f x u}) ''
        {u ∈ (U : Set U_sp) | setValueV f hf U α {f x u} < ⊤}) <
      setValueVReal f hf U α {x} := by
  rcases exists_control_setValueVReal_singleton_eq_add_of_mem_diff
    hf U hstab hα hp hA_closed hA_ne hρ hρ_nn hφ_mono hΓ_mono hΓ_nn hα_eq hΓ_eq hx with
    ⟨u_x, hu_x, _, h_ux_lt_top, hα_pos, _, h_real_eq⟩
  let U_fin : Set U_sp := {u ∈ (U : Set U_sp) | setValueV f hf U α {f x u} < ⊤}
  change sInf ((fun u ↦ setValueVReal f hf U α {f x u}) '' U_fin) < setValueVReal f hf U α {x}
  have h_bdd : BddBelow ((fun u ↦ setValueVReal f hf U α {f x u}) '' U_fin) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    dsimp only
    rw [setValueVReal_def]
    exact ENNReal.toReal_nonneg
  have hu_x_mem : u_x ∈ U_fin := ⟨hu_x, h_ux_lt_top⟩
  have h_sInf_le : sInf ((fun u ↦ setValueVReal f hf U α {f x u}) '' U_fin) ≤
      setValueVReal f hf U α {f x u_x} :=
    csInf_le h_bdd (Set.mem_image_of_mem (fun u ↦ setValueVReal f hf U α {f x u}) hu_x_mem)
  linarith

/-- **Theorem 14** (`\label{thm:radial-sufficient-condition}`, version for $\mathcal{W}$,
lines 645–662): Under the radial hypotheses, for every
$x \in \mathcal{D}_{\mathcal{A}} \setminus \mathcal{A}$,
$\inf_{u \in U} \mathcal{W}(\{f(x, u)\}) < \mathcal{W}(\{x\})$. -/
theorem sInf_setValueW_singleton_lt {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α ρ : E → ℝ} {φ Γ : ℝ → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (hρ : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hΓ_mono : MonotoneOn Γ (Set.Ici 0))
    (hΓ_nn : ∀ s, 0 ≤ s → 0 ≤ Γ s) (hα_eq : ∀ x, α x = φ (ρ x))
    (hΓ_eq : ∀ x, sInf ((fun u ↦ ρ (f x u)) '' (U : Set U_sp)) = Γ (ρ x))
    {x : E} (hx : x ∈ domainOfStabilization f (U : Set U_sp) A \ A) :
    sInf ((fun u ↦ setValueW f hf U α {f x u}) '' (U : Set U_sp)) <
      setValueW f hf U α {x} := by
  rcases exists_control_setValueVReal_singleton_eq_add_of_mem_diff
    hf U hstab hα hp hA_closed hA_ne hρ hρ_nn hφ_mono hΓ_mono hΓ_nn hα_eq hΓ_eq hx with
    ⟨u_x, hu_x, hx_lt_top, h_ux_lt_top, hα_pos, _, h_real_eq⟩
  have h_bdd : BddBelow ((fun u ↦ setValueW f hf U α {f x u}) '' (U : Set U_sp)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact setValueW_nonneg f hf U α {f x u}
  have h_sInf_le : sInf ((fun u ↦ setValueW f hf U α {f x u}) '' (U : Set U_sp)) ≤
      setValueW f hf U α {f x u_x} :=
    csInf_le h_bdd (Set.mem_image_of_mem (fun u ↦ setValueW f hf U α {f x u}) hu_x)
  have hWx : setValueW f hf U α {x} = 1 - Real.exp (-setValueVReal f hf U α {x}) :=
    setValueW_eq_one_sub_exp_of_lt_top hf U α hx_lt_top
  have hWux : setValueW f hf U α {f x u_x} =
      1 - Real.exp (-setValueVReal f hf U α {f x u_x}) :=
    setValueW_eq_one_sub_exp_of_lt_top hf U α h_ux_lt_top
  have h_exp_lt : Real.exp (-setValueVReal f hf U α {x}) <
      Real.exp (-setValueVReal f hf U α {f x u_x}) := by
    rw [Real.exp_lt_exp]
    linarith
  linarith

end Papers.arxiv_2604_00305
