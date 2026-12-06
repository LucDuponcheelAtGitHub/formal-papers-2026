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

public import Papers.arxiv_2605_10671.DiscountedMDP

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Convergence Analysis of DSPI, Natural Policy Gradient, and Policy Dual Averaging

Formalization of the Bellman-operator convergence analysis for Doubly Smoothed Policy Iteration
(DSPI), together with the global distribution-free geometric convergence and iteration complexity
of Natural Policy Gradient (NPG) and Policy Dual Averaging (PDA) under standard Lean axioms.

## Main declarations

- `dspi_qFunc_le_bellmanQ`, `dspi_qFunc_mono`, `dspi_qFunc_monotone`, `dspi_vFunc_mono`,
  `dspiQbar_le_qFunc`, `dspiQbar_le_qFunc_of_beta_zero`: vector-valued monotonic policy
  improvement and running-average domination for DSPI.
- `dspi_contraction_recursion`, `dspi_contraction_recursion_mdp`, `dspi_barQ_gap`,
  `dspi_barQ_gap_mdp`: one-step and unrolled contractive recursions for
  $\|Q^* - \bar{Q}_k\|_\infty$.
- `dspi_translation_vFunc`, `dspi_translation_vFunc_mdp`, `dspi_translation_init`,
  `dspi_final_recursion`: translation from $\bar{Q}$-error to value-function suboptimality
  $\|V^* - V^{\pi_k}\|_\infty$.
- `dspi_asymptotic_convergence`, `dspi_asymptotic_convergence_of_beta_zero`,
  `dspi_geometric_convergence`, `dspi_geometric_convergence_sSup`,
  `dspi_iteration_complexity`, `dspi_iteration_complexity_sSup`: asymptotic convergence under
  non-summable stepsizes, global geometric convergence, and $\epsilon$-iteration complexity.
- `npg_geometric_convergence`, `npg_iteration_complexity`, `pda_geometric_convergence`,
  `pda_iteration_complexity`: distribution-free global geometric convergence and iteration
  complexity of NPG and PDA via DSPI equivalence.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2605.10671v1`):
- Section 4.1 ( and its unlabeled iteration-complexity corollary).
- Section 4.2 (, , and the PDA geometric convergence discussion).
- Section 5.
- Appendices B.3 and B.4 (`\eqref{eq:barQ_gap}`, ,
  `\eqref{eq:final_recursion1}`, asymptotic convergence, and geometric rate derivation).

## Formalization Notes

In the unlabeled DSPI iteration-complexity corollary following  and in
, the geometric error bound carries exponent $k - 1$ rather than $k$, so attaining
$\|V^* - V^{\pi_k}\|_\infty \le \epsilon$ requires the index-shifted threshold
$k \ge 1 + 2 (1 - \gamma)^{-1} \log(\epsilon^{-1} (1 - \gamma)^{-1})$ rather than
$k \ge 2 (1 - \gamma)^{-1} \log(\epsilon^{-1} (1 - \gamma)^{-1})$. See
`README.md#formalization-notes` and
`Counterexamples.lean` for concrete MDP counterexamples at $k = 1$.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter

namespace Papers.arxiv_2605_10671

section Helpers
private lemma abs_apply_le_norm2 {S A : Type*} [Fintype S] [Fintype A] (f : S → A → ℝ)
    (s : S) (a : A) : |f s a| ≤ ‖f‖ := by
  have h1 := norm_le_pi_norm f s
  have h2 := norm_le_pi_norm (f s) a
  rw [Real.norm_eq_abs] at h2
  exact h2.trans h1

private lemma sub_apply_le_norm2 {S A : Type*} [Fintype S] [Fintype A] (f g : S → A → ℝ)
    (s : S) (a : A) : f s a - g s a ≤ ‖f - g‖ :=
  (le_abs_self _).trans (abs_apply_le_norm2 (f - g) s a)

private lemma sum_pmf_mul_const {ι : Type*} [Fintype ι] (p : PMF ι) (c : ℝ) :
    ∑ i : ι, (p i).toReal * c = c := by
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma sum_pmf_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, f i ≤ C) : ∑ i : ι, (p i).toReal * f i ≤ C :=
  (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg).trans_eq
    (sum_pmf_mul_const p C)

private lemma one_add_mul_inv_one_sub {γ : ℝ} (hγ₁ : γ < 1) :
    1 + γ * (1 - γ)⁻¹ = (1 - γ)⁻¹ := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  field_simp [h1γ]
  ring

private lemma bddAbove_of_le_max {A : Type*} {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max) : BddAbove (Set.range ν) :=
  ⟨ν_max, fun _ ⟨μ, hμ⟩ ↦ hμ ▸ (hν μ).2⟩

private lemma nu_max_nonneg {A : Type*} [Nonempty A] {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max) : 0 ≤ ν_max := by
  have h := hν (PMF.pure (Classical.arbitrary A))
  exact h.1.trans h.2

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ihs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag ihs hs0 (ha0.trans hag)

private lemma smoothRegField_le_of_le {S A : Type*} [Fintype S] (P : S → A → PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {ν : PMF A → ℝ} {π₁ π₂ : S → PMF A}
    (hν : ∀ s', ν (π₁ s') ≤ ν (π₂ s')) (s : S) (a : A) :
    smoothRegField P γ ν π₁ s a ≤ smoothRegField P γ ν π₂ s a := by
  rw [smoothRegField_apply, smoothRegField_apply]
  gcongr with s' _
  exact hν s'

private lemma smoothRegField_le_max {S A : Type*} [Fintype S] (P : S → A → PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ, ν μ ≤ ν_max) (π : S → PMF A) (s : S) (a : A) :
    smoothRegField P γ ν π s a ≤ γ * ν_max := by
  rw [smoothRegField_apply]
  exact mul_le_mul_of_nonneg_left (sum_pmf_mul_le (P s a) fun s' ↦ hν (π s')) hγ₀
end Helpers

/-! ### Vector-Valued Monotonic Policy Improvement for DSPI -/

section MonotonicImprovement
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

private lemma smoothBellmanQ_dspi_step_decomp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ) (π : ℕ → S → PMF A)
    (σ : S → PMF A) (k : ℕ) (s : S) (a : A) :
    β (k + 1) * bellmanQ P r γ σ (qFunc P r hγ₀ hγ₁ (π (k + 1))) s a =
      smoothBellmanQ P r γ ν (dspiEta τ β (k + 1)) σ
          (dspiQbar P r hγ₀ hγ₁ β π (k + 2)) s a -
        (1 - β (k + 1)) * smoothBellmanQ P r γ ν (dspiEta τ β k) σ
          (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) s a := by
  have haff := congr_fun (congr_fun (smoothBellmanQ_affine P r γ ν (dspiEta τ β k) σ (β (k + 1))
    (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) (qFunc P r hγ₀ hγ₁ (π (k + 1)))) s) a
  have hq2 : dspiQbar P r hγ₀ hγ₁ β π (k + 2) = fun s' a' ↦
      (1 - β (k + 1)) * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s' a' +
        β (k + 1) * qFunc P r hγ₀ hγ₁ (π (k + 1)) s' a' := rfl
  rw [← hq2] at haff
  have hdec1 := smoothBellmanQ_eq_bellmanQ_add P r γ ν (dspiEta τ β k) σ
    (dspiQbar P r hγ₀ hγ₁ β π (k + 2)) s a
  have hdec2 : smoothBellmanQ P r γ ν (dspiEta τ β (k + 1)) σ
        (dspiQbar P r hγ₀ hγ₁ β π (k + 2)) s a =
      bellmanQ P r γ σ (dspiQbar P r hγ₀ hγ₁ β π (k + 2)) s a +
        (1 - β (k + 1)) * dspiEta τ β k * smoothRegField P γ ν σ s a := by
    rw [smoothBellmanQ_eq_bellmanQ_add, dspiEta_succ]
  have hdecq := smoothBellmanQ_eq_bellmanQ_add P r γ ν (dspiEta τ β k) σ
    (qFunc P r hγ₀ hγ₁ (π (k + 1))) s a
  rw [hdec2]
  have hbell_eq : bellmanQ P r γ σ (dspiQbar P r hγ₀ hγ₁ β π (k + 2)) s a =
      smoothBellmanQ P r γ ν (dspiEta τ β k) σ (dspiQbar P r hγ₀ hγ₁ β π (k + 2)) s a -
        dspiEta τ β k * smoothRegField P γ ν σ s a := by linarith
  rw [hbell_eq, haff, hdecq]
  ring

/-- One-step Bellman subharmonic inequality $Q^{\pi_k} \le \mathcal{H}^{\pi_{k+1}}(Q^{\pi_k})$
along any DSPI trajectory with stepsizes $\beta_k \in (0, 1]$. -/
theorem dspi_qFunc_le_bellmanQ {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ν : PMF A → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIBellman P r hγ₀ hγ₁ ν τ β π) (k : ℕ) :
    qFunc P r hγ₀ hγ₁ (π k) ≤ bellmanQ P r γ (π (k + 1)) (qFunc P r hγ₀ hγ₁ (π k)) := by
  intro s a
  cases k with
  | zero =>
    have hq1 : dspiQbar P r hγ₀ hγ₁ β π 1 = fun s' a' ↦
        (1 - β 0) * (0 : S → A → ℝ) s' a' + β 0 * qFunc P r hγ₀ hγ₁ (π 0) s' a' := by
      ext s' a'; simp [dspiQbar_apply]
    have haff : ∀ σ : S → PMF A,
        smoothBellmanQ P r γ ν (dspiEta τ β 0) σ (dspiQbar P r hγ₀ hγ₁ β π 1) s a =
          (1 - β 0) * r s a + β 0 * bellmanQ P r γ σ (qFunc P r hγ₀ hγ₁ (π 0)) s a +
            dspiEta τ β 0 * smoothRegField P γ ν σ s a := fun σ ↦ by
      have ha1 := congr_fun (congr_fun (smoothBellmanQ_affine P r γ ν (dspiEta τ β 0) σ (β 0)
        0 (qFunc P r hγ₀ hγ₁ (π 0))) s) a
      rw [← hq1] at ha1
      rw [ha1, smoothBellmanQ_eq_bellmanQ_add, smoothBellmanQ_eq_bellmanQ_add]
      have hb0 : bellmanQ P r γ σ 0 s a = r s a := by simp [bellmanQ_apply]
      rw [hb0]; ring
    have hopt : smoothBellmanQ P r γ ν (dspiEta τ β 0) (π 0)
          (dspiQbar P r hγ₀ hγ₁ β π 1) s a ≤
        smoothBellmanQ P r γ ν (dspiEta τ β 0) (π 1)
          (dspiQbar P r hγ₀ hγ₁ β π 1) s a := by
      rw [hdspi.2 0]
      exact smoothBellmanQ_le_smoothOptBellmanQ P r hγ₀
        (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) 0) hν (π 0) _ s a
    have hreg : dspiEta τ β 0 * smoothRegField P γ ν (π 1) s a ≤
        dspiEta τ β 0 * smoothRegField P γ ν (π 0) s a :=
      mul_le_mul_of_nonneg_left
        (smoothRegField_le_of_le P hγ₀ (fun s' ↦ hdspi.1 s' (π 1 s')) s a)
        (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) 0)
    rw [haff (π 0), haff (π 1), bellmanQ_qFunc] at hopt
    have hmul : β 0 * qFunc P r hγ₀ hγ₁ (π 0) s a ≤
        β 0 * bellmanQ P r γ (π 1) (qFunc P r hγ₀ hγ₁ (π 0)) s a := by linarith
    exact le_of_mul_le_mul_left hmul (hβ 0).1
  | succ k =>
    have hd1 := smoothBellmanQ_dspi_step_decomp P r hγ₀ hγ₁ ν τ β π (π (k + 1)) k s a
    have hd2 := smoothBellmanQ_dspi_step_decomp P r hγ₀ hγ₁ ν τ β π (π (k + 2)) k s a
    rw [bellmanQ_qFunc] at hd1
    have hle1 : smoothBellmanQ P r γ ν (dspiEta τ β (k + 1)) (π (k + 1))
          (dspiQbar P r hγ₀ hγ₁ β π (k + 2)) s a ≤
        smoothBellmanQ P r γ ν (dspiEta τ β (k + 1)) (π (k + 2))
          (dspiQbar P r hγ₀ hγ₁ β π (k + 2)) s a := by
      rw [hdspi.2 (k + 1)]
      exact smoothBellmanQ_le_smoothOptBellmanQ P r hγ₀
        (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) (k + 1)) hν (π (k + 1)) _ s a
    have hle2 : smoothBellmanQ P r γ ν (dspiEta τ β k) (π (k + 2))
          (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) s a ≤
        smoothBellmanQ P r γ ν (dspiEta τ β k) (π (k + 1))
          (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) s a := by
      rw [hdspi.2 k]
      exact smoothBellmanQ_le_smoothOptBellmanQ P r hγ₀
        (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) k) hν (π (k + 2)) _ s a
    have h1β : 0 ≤ 1 - β (k + 1) := sub_nonneg.mpr (hβ (k + 1)).2
    have hmul : β (k + 1) * qFunc P r hγ₀ hγ₁ (π (k + 1)) s a ≤
        β (k + 1) * bellmanQ P r γ (π (k + 2)) (qFunc P r hγ₀ hγ₁ (π (k + 1))) s a := by
      linarith [mul_le_mul_of_nonneg_left hle2 h1β]
    exact le_of_mul_le_mul_left hmul (hβ (k + 1)).1

/-- Componentwise monotonic $Q$-function improvement $Q^{\pi_k} \le Q^{\pi_{k+1}}$ for DSPI. -/
theorem dspi_qFunc_mono {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ν : PMF A → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIBellman P r hγ₀ hγ₁ ν τ β π) (k : ℕ) :
    qFunc P r hγ₀ hγ₁ (π k) ≤ qFunc P r hγ₀ hγ₁ (π (k + 1)) :=
  le_qFunc_of_le_bellmanQ P r hγ₀ hγ₁ (π (k + 1))
    (dspi_qFunc_le_bellmanQ P r hτ hβ hν hdspi k)

/-- Monotonicity of $k \mapsto Q^{\pi_k}$ along any DSPI sequence with $\beta_k \in (0, 1]$. -/
theorem dspi_qFunc_monotone {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ν : PMF A → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIBellman P r hγ₀ hγ₁ ν τ β π) :
    Monotone (fun k ↦ qFunc P r hγ₀ hγ₁ (π k)) :=
  monotone_nat_of_le_succ (dspi_qFunc_mono P r hτ hβ hν hdspi)

/-- Componentwise monotonic value-function improvement $V^{\pi_k} \le V^{\pi_{k+1}}$ under
explicit regularized greedy DSPI. -/
theorem dspi_vFunc_mono {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ν : PMF A → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π) (k : ℕ) :
    vFunc P r hγ₀ hγ₁ (π k) ≤ vFunc P r hγ₀ hγ₁ (π (k + 1)) := by
  have hbell := isDSPIBellman_of_isDSPIExplicit P r hτ (fun j ↦ (hβ j).2) hν hdspi
  have hqmono := dspi_qFunc_mono P r hτ hβ hν hbell k
  intro s
  rw [vFunc_eq_sum_qFunc P r hγ₀ hγ₁ (π k) s, vFunc_eq_sum_qFunc P r hγ₀ hγ₁ (π (k + 1)) s]
  have hstep : ∑ a : A, (π k s a).toReal * qFunc P r hγ₀ hγ₁ (π k) s a ≤
      ∑ a : A, (π (k + 1) s a).toReal * qFunc P r hγ₀ hγ₁ (π k) s a := by
    cases k with
    | zero =>
      have h0 := hdspi.2 0 s (π 0 s)
      have hbar1 : ∀ μ : PMF A,
          ∑ a : A, (μ a).toReal * dspiQbar P r hγ₀ hγ₁ β π 1 s a =
            β 0 * ∑ a : A, (μ a).toReal * qFunc P r hγ₀ hγ₁ (π 0) s a := fun μ ↦ by
        simp [dspiQbar_apply, mul_left_comm _ (β 0), ← Finset.mul_sum]
      rw [hbar1 (π 0 s), hbar1 (π 1 s)] at h0
      have hreg : dspiEta τ β 0 * ν (π 1 s) ≤ dspiEta τ β 0 * ν (π 0 s) :=
        mul_le_mul_of_nonneg_left (hdspi.1 s (π 1 s)) (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) 0)
      exact le_of_mul_le_mul_left (by linarith) (hβ 0).1
    | succ k =>
      have h1 := hdspi.2 (k + 1) s (π (k + 1) s)
      have h2 := hdspi.2 k s (π (k + 2) s)
      have h1β : 0 ≤ 1 - β (k + 1) := sub_nonneg.mpr (hβ (k + 1)).2
      have h2m := mul_le_mul_of_nonneg_left h2 h1β
      have hbar : ∀ μ : PMF A,
          ∑ a : A, (μ a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1 + 1) s a =
            (1 - β (k + 1)) * (∑ a : A, (μ a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a) +
              β (k + 1) * (∑ a : A, (μ a).toReal * qFunc P r hγ₀ hγ₁ (π (k + 1)) s a) :=
        fun μ ↦ by
          simp_rw [dspiQbar_succ P r hγ₀ hγ₁ β π (k + 1), mul_add, Finset.sum_add_distrib,
            mul_left_comm _ (1 - β (k + 1)), mul_left_comm _ (β (k + 1)), ← Finset.mul_sum]
      rw [hbar (π (k + 1) s), hbar (π (k + 2) s), dspiEta_succ] at h1
      exact le_of_mul_le_mul_left (by linarith) (hβ (k + 1)).1
  exact hstep.trans (Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (hqmono s a) ENNReal.toReal_nonneg)

/-- Monotonicity of $k \mapsto V^{\pi_k}$ under explicit regularized greedy DSPI. -/
theorem dspi_vFunc_monotone {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ν : PMF A → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π) :
    Monotone (fun k ↦ vFunc P r hγ₀ hγ₁ (π k)) :=
  monotone_nat_of_le_succ (dspi_vFunc_mono P r hτ hβ hν hdspi)

private lemma dspiQbar_succ_le_qFunc_aux {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ν : PMF A → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIBellman P r hγ₀ hγ₁ ν τ β π)
    (hq1 : dspiQbar P r hγ₀ hγ₁ β π 1 ≤ qFunc P r hγ₀ hγ₁ (π 0)) (k : ℕ) :
    dspiQbar P r hγ₀ hγ₁ β π (k + 1) ≤ qFunc P r hγ₀ hγ₁ (π k) := by
  induction k with
  | zero => exact hq1
  | succ k ih =>
    intro s a
    rw [dspiQbar_apply]
    have hmono := dspi_qFunc_mono P r hτ hβ hν hdspi k s a
    have h1 : dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a ≤ qFunc P r hγ₀ hγ₁ (π (k + 1)) s a :=
      (ih s a).trans hmono
    have h1β : 0 ≤ 1 - β (k + 1) := sub_nonneg.mpr (hβ (k + 1)).2
    nlinarith

/-- Running-average domination $\bar{Q}_k \le Q^{\pi_k}$ for all $k \ge 1$ when $\beta_0 = 1$. -/
theorem dspiQbar_le_qFunc_of_beta_zero {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {ν : PMF A → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIBellman P r hγ₀ hγ₁ ν τ β π) {k : ℕ} (hk : 1 ≤ k) :
    dspiQbar P r hγ₀ hγ₁ β π k ≤ qFunc P r hγ₀ hγ₁ (π k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hq1 : dspiQbar P r hγ₀ hγ₁ β π 1 ≤ qFunc P r hγ₀ hγ₁ (π 0) := fun s a ↦ by
    simp [dspiQbar_apply, hβ₀]
  exact (dspiQbar_succ_le_qFunc_aux P r hτ hβ hν hdspi hq1 m).trans
    (dspi_qFunc_mono P r hτ hβ hν hdspi m)

/-- Running-average domination $\bar{Q}_k \le Q^{\pi_k}$ for all $k \ge 0$ in a discounted MDP
with rewards in $[0, 1]$ and stepsizes $\beta_k \in (0, 1]$. -/
theorem dspiQbar_le_qFunc {γ : ℝ} (hmdp : IsDiscountedMDP P r γ) {ν : PMF A → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIBellman P r hmdp.gamma_nonneg hmdp.gamma_lt_one ν τ β π) (k : ℕ) :
    dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π k ≤
      qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) := by
  cases k with
  | zero =>
    intro s a; rw [dspiQbar_zero, Pi.zero_apply, Pi.zero_apply]
    exact qFunc_nonneg P r hmdp (π 0) s a
  | succ m =>
    have hq1 : dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 ≤
        qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) := fun s a ↦ by
      rw [dspiQbar_apply, dspiQbar_zero, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_add]
      have hnn := qFunc_nonneg P r hmdp (π 0) s a
      nlinarith [(hβ 0).2]
    exact (dspiQbar_succ_le_qFunc_aux P r hτ hβ hν hdspi hq1 m).trans
      (dspi_qFunc_mono P r hτ hβ hν hdspi m)

end MonotonicImprovement

/-! ### Contractive Recursion and Value-Gap Translation -/

section ContractionAndTranslation
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

private lemma dspi_contraction_step {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A} (hdspi : IsDSPIBellman P r hγ₀ hγ₁ ν τ β π)
    (hq1 : dspiQbar P r hγ₀ hγ₁ β π 1 ≤ qFunc P r hγ₀ hγ₁ (π 0))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (k + 1)‖ ≤
      (1 - (1 - γ) * β k) * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π k‖ +
        γ * β k * dspiEta τ β (k - 1) * ν_max := by
  have hbdd := bddAbove_of_le_max hν
  have hνm := nu_max_nonneg hν
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ₁).le
  have hcoeff : 0 ≤ 1 - (1 - γ) * β k := by
    have : (1 - γ) * β k ≤ 1 * 1 := mul_le_mul (by linarith) (hβ k).2 (hβ k).1.le zero_le_one
    linarith
  have hη : 0 ≤ dspiEta τ β (k - 1) := dspiEta_nonneg hτ (fun j ↦ (hβ j).2) (k - 1)
  have hrhs_nn : 0 ≤ (1 - (1 - γ) * β k) * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π k‖ +
      γ * β k * dspiEta τ β (k - 1) * ν_max :=
    add_nonneg (mul_nonneg hcoeff (norm_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg hγ₀ (hβ k).1.le) hη) hνm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hη hrhs_nn ⊢
  have hbar_le_k : dspiQbar P r hγ₀ hγ₁ β π (m + 1) ≤ qFunc P r hγ₀ hγ₁ (π (m + 1)) :=
    (dspiQbar_succ_le_qFunc_aux P r hτ hβ hbdd hdspi hq1 m).trans
      (dspi_qFunc_mono P r hτ hβ hbdd hdspi m)
  have hbar_le_succ : dspiQbar P r hγ₀ hγ₁ β π (m + 2) ≤ qStar P r hγ₀ hγ₁ :=
    (dspiQbar_succ_le_qFunc_aux P r hτ hβ hbdd hdspi hq1 (m + 1)).trans
      (qFunc_le_qStar P r hγ₀ hγ₁ (π (m + 1)))
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦
    (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hbar_le_succ s a)), dspiQbar_apply]
  have hsplit : qStar P r hγ₀ hγ₁ s a -
        ((1 - β (m + 1)) * dspiQbar P r hγ₀ hγ₁ β π (m + 1) s a +
          β (m + 1) * qFunc P r hγ₀ hγ₁ (π (m + 1)) s a) =
      (1 - β (m + 1)) * (qStar P r hγ₀ hγ₁ s a - dspiQbar P r hγ₀ hγ₁ β π (m + 1) s a) +
        β (m + 1) * (optBellmanQ P r γ (qStar P r hγ₀ hγ₁) s a -
          bellmanQ P r γ (π (m + 1)) (qFunc P r hγ₀ hγ₁ (π (m + 1))) s a) := by
    rw [optBellmanQ_qStar, bellmanQ_qFunc]; ring
  rw [hsplit]
  have hmono_b := bellmanQ_mono P r hγ₀ (π (m + 1)) hbar_le_k s a
  have hsm_eq := smoothBellmanQ_eq_bellmanQ_add P r γ ν (dspiEta τ β m) (π (m + 1))
    (dspiQbar P r hγ₀ hγ₁ β π (m + 1)) s a
  rw [hdspi.2 m] at hsm_eq
  have hopt_le := optBellmanQ_le_smoothOptBellmanQ P r hγ₀ hη (fun μ ↦ (hν μ).1) hbdd
    (dspiQbar P r hγ₀ hγ₁ β π (m + 1)) s a
  have hreg_le := smoothRegField_le_max P hγ₀ (fun μ ↦ (hν μ).2) (π (m + 1)) s a
  have h1 := sub_apply_le_norm2 (qStar P r hγ₀ hγ₁) (dspiQbar P r hγ₀ hγ₁ β π (m + 1)) s a
  have h2 : optBellmanQ P r γ (qStar P r hγ₀ hγ₁) s a -
        optBellmanQ P r γ (dspiQbar P r hγ₀ hγ₁ β π (m + 1)) s a ≤
      γ * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (m + 1)‖ :=
    (sub_apply_le_norm2 (optBellmanQ P r γ (qStar P r hγ₀ hγ₁))
      (optBellmanQ P r γ (dspiQbar P r hγ₀ hγ₁ β π (m + 1))) s a).trans
      (norm_optBellmanQ_sub_le P r hγ₀ _ _)
  have h1β : 0 ≤ 1 - β (m + 1) := sub_nonneg.mpr (hβ (m + 1)).2
  have hβpos : 0 ≤ β (m + 1) := (hβ (m + 1)).1.le
  have hgap : optBellmanQ P r γ (qStar P r hγ₀ hγ₁) s a -
        bellmanQ P r γ (π (m + 1)) (qFunc P r hγ₀ hγ₁ (π (m + 1))) s a ≤
      γ * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (m + 1)‖ +
        dspiEta τ β m * (γ * ν_max) := by
    linarith [mul_le_mul_of_nonneg_left hreg_le hη]
  have hm1 := mul_le_mul_of_nonneg_left h1 h1β
  have hm2 := mul_le_mul_of_nonneg_left hgap hβpos
  linarith [show (1 - β (m + 1)) * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (m + 1)‖ +
      β (m + 1) * (γ * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (m + 1)‖ +
        dspiEta τ β m * (γ * ν_max)) =
    (1 - (1 - γ) * β (m + 1)) * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (m + 1)‖ +
      γ * β (m + 1) * dspiEta τ β m * ν_max by ring]

/-- One-step contractive recursion for $\|Q^* - \bar{Q}_{k+1}\|_\infty$ when $\beta_0 = 1$. -/
theorem dspi_contraction_recursion {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A} (hdspi : IsDSPIBellman P r hγ₀ hγ₁ ν τ β π)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (k + 1)‖ ≤
      (1 - (1 - γ) * β k) * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π k‖ +
        γ * β k * dspiEta τ β (k - 1) * ν_max :=
  dspi_contraction_step P r hν hτ hβ hdspi (fun s a ↦ by simp [dspiQbar_apply, hβ₀]) hk

/-- One-step contractive recursion for $\|Q^* - \bar{Q}_{k+1}\|_\infty$ in a discounted MDP
for arbitrary $\beta_k \in (0, 1]$. -/
theorem dspi_contraction_recursion_mdp {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A}
    (hdspi : IsDSPIBellman P r hmdp.gamma_nonneg hmdp.gamma_lt_one ν τ β π)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
        dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (k + 1)‖ ≤
      (1 - (1 - γ) * β k) * ‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π k‖ +
        γ * β k * dspiEta τ β (k - 1) * ν_max := by
  refine dspi_contraction_step P r hν hτ hβ hdspi (fun s a ↦ ?_) hk
  rw [dspiQbar_apply, dspiQbar_zero, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_add]
  nlinarith [qFunc_nonneg P r hmdp (π 0) s a, (hβ 0).2]

private lemma dspi_barQ_gap_aux {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A} (hdspi : IsDSPIBellman P r hγ₀ hγ₁ ν τ β π)
    (hq1 : dspiQbar P r hγ₀ hγ₁ β π 1 ≤ qFunc P r hγ₀ hγ₁ (π 0)) (k : ℕ) :
    ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (k + 1)‖ ≤
      (∏ j ∈ Finset.Icc 1 k, (1 - (1 - γ) * β j)) *
        ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π 1‖ +
      γ * ν_max * ∑ i ∈ Finset.Icc 1 k, dspiEta τ β (i - 1) * β i *
        ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := dspi_contraction_step P r hν hτ hβ hdspi hq1 (Nat.le_add_left 1 k)
    simp only [Nat.add_sub_cancel] at hstep
    have hcoeff : 0 ≤ 1 - (1 - γ) * β (k + 1) := by
      have : (1 - γ) * β (k + 1) ≤ 1 * 1 :=
        mul_le_mul (by linarith) (hβ (k + 1)).2 (hβ (k + 1)).1.le zero_le_one
      linarith
    have hmul := mul_le_mul_of_nonneg_left ih hcoeff
    have hprod1 : (1 - (1 - γ) * β (k + 1)) * (∏ j ∈ Finset.Icc 1 k, (1 - (1 - γ) * β j)) =
        ∏ j ∈ Finset.Icc 1 (k + 1), (1 - (1 - γ) * β j) := by
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), mul_comm]
    have hsum : ∑ i ∈ Finset.Icc 1 (k + 1), dspiEta τ β (i - 1) * β i *
          (∏ j ∈ Finset.Icc (i + 1) (k + 1), (1 - (1 - γ) * β j)) =
        (1 - (1 - γ) * β (k + 1)) * (∑ i ∈ Finset.Icc 1 k, dspiEta τ β (i - 1) * β i *
          (∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j))) +
          dspiEta τ β k * β (k + 1) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.add_sub_cancel,
        Finset.Icc_eq_empty (by omega : ¬ k + 1 + 1 ≤ k + 1), Finset.prod_empty, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i + 1 ≤ k + 1 := Nat.add_le_add_right (Finset.mem_Icc.mp hi).2 1
      rw [Finset.prod_Icc_succ_top hi_le]
      ring
    rw [hsum]
    have hring : (1 - (1 - γ) * β (k + 1)) *
          ((∏ j ∈ Finset.Icc 1 k, (1 - (1 - γ) * β j)) *
            ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π 1‖ +
          γ * ν_max * ∑ i ∈ Finset.Icc 1 k, dspiEta τ β (i - 1) * β i *
            ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j)) +
        γ * β (k + 1) * dspiEta τ β k * ν_max =
      (∏ j ∈ Finset.Icc 1 (k + 1), (1 - (1 - γ) * β j)) *
          ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π 1‖ +
        γ * ν_max * ((1 - (1 - γ) * β (k + 1)) *
            (∑ i ∈ Finset.Icc 1 k, dspiEta τ β (i - 1) * β i *
              ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j)) +
          dspiEta τ β k * β (k + 1)) := by
      rw [← hprod1]; ring
    linarith

/-- Unrolled contractive bound on $\|Q^* - \bar{Q}_{k+1}\|_\infty$ when $\beta_0 = 1$. -/
theorem dspi_barQ_gap {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A} (hdspi : IsDSPIBellman P r hγ₀ hγ₁ ν τ β π) (k : ℕ) :
    ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (k + 1)‖ ≤
      (∏ j ∈ Finset.Icc 1 k, (1 - (1 - γ) * β j)) *
        ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π 1‖ +
      γ * ν_max * ∑ i ∈ Finset.Icc 1 k, dspiEta τ β (i - 1) * β i *
        ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j) :=
  dspi_barQ_gap_aux P r hν hτ hβ hdspi (fun s a ↦ by simp [dspiQbar_apply, hβ₀]) k

/-- Unrolled contractive bound on $\|Q^* - \bar{Q}_{k+1}\|_\infty$ in a discounted MDP for
arbitrary $\beta_k \in (0, 1]$. -/
theorem dspi_barQ_gap_mdp {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A}
    (hdspi : IsDSPIBellman P r hmdp.gamma_nonneg hmdp.gamma_lt_one ν τ β π) (k : ℕ) :
    ‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
        dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (k + 1)‖ ≤
      (∏ j ∈ Finset.Icc 1 k, (1 - (1 - γ) * β j)) *
        ‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1‖ +
      γ * ν_max * ∑ i ∈ Finset.Icc 1 k, dspiEta τ β (i - 1) * β i *
        ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j) := by
  refine dspi_barQ_gap_aux P r hν hτ hβ hdspi (fun s a ↦ ?_) k
  rw [dspiQbar_apply, dspiQbar_zero, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_add]
  nlinarith [qFunc_nonneg P r hmdp (π 0) s a, (hβ 0).2]

private lemma dspi_translation_vFunc_aux {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A} (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π) {k : ℕ}
    (hbar : dspiQbar P r hγ₀ hγ₁ β π (k + 1) ≤ qFunc P r hγ₀ hγ₁ (π (k + 1))) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (k + 1))‖ ≤
      ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (k + 1)‖ + dspiEta τ β k * ν_max := by
  have hη : 0 ≤ dspiEta τ β k := dspiEta_nonneg hτ (fun j ↦ (hβ j).2) k
  have hrhs_nn : 0 ≤ ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (k + 1)‖ +
      dspiEta τ β k * ν_max :=
    add_nonneg (norm_nonneg _) (mul_nonneg hη (nu_max_nonneg hν))
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (vFunc_le_vStar P r hγ₀ hγ₁ (π (k + 1)) s)),
    vStar_eq_sup'_qStar, vFunc_eq_sum_qFunc]
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qStar P r hγ₀ hγ₁ s)
  rw [ha]
  have hq_ge : ∑ b : A, (π (k + 1) s b).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s b ≤
      ∑ b : A, (π (k + 1) s b).toReal * qFunc P r hγ₀ hγ₁ (π (k + 1)) s b :=
    Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hbar s b) ENNReal.toReal_nonneg
  have hgreed := hdspi.2 k s (PMF.pure a)
  have hpure : ∑ b : A, (PMF.pure a b).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s b =
      dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a := by
    classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  rw [hpure] at hgreed
  have hν_nn : 0 ≤ dspiEta τ β k * ν (PMF.pure a) := mul_nonneg hη (hν _).1
  have hν_ub : dspiEta τ β k * ν (π (k + 1) s) ≤ dspiEta τ β k * ν_max :=
    mul_le_mul_of_nonneg_left (hν _).2 hη
  have hdiff := sub_apply_le_norm2 (qStar P r hγ₀ hγ₁) (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) s a
  linarith

/-- Translation bound $\|V^* - V^{\pi_{k+1}}\|_\infty \le \|Q^* - \bar{Q}_{k+1}\|_\infty +
\eta_k \nu_{\max}$ when $\beta_0 = 1$. -/
theorem dspi_translation_vFunc {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A} (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π) (k : ℕ) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (k + 1))‖ ≤
      ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (k + 1)‖ + dspiEta τ β k * ν_max := by
  have hbdd := bddAbove_of_le_max hν
  have hbell := isDSPIBellman_of_isDSPIExplicit P r hτ (fun j ↦ (hβ j).2) hbdd hdspi
  exact dspi_translation_vFunc_aux P r hν hτ hβ hdspi
    (dspiQbar_le_qFunc_of_beta_zero P r hτ hβ₀ hβ hbdd hbell (Nat.succ_pos k))

/-- Translation bound $\|V^* - V^{\pi_{k+1}}\|_\infty \le \|Q^* - \bar{Q}_{k+1}\|_\infty +
\eta_k \nu_{\max}$ in a discounted MDP for arbitrary $\beta_k \in (0, 1]$. -/
theorem dspi_translation_vFunc_mdp {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A}
    (hdspi : IsDSPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one ν τ β π) (k : ℕ) :
    ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
        vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π (k + 1))‖ ≤
      ‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
          dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (k + 1)‖ +
        dspiEta τ β k * ν_max := by
  have hbdd := bddAbove_of_le_max hν
  have hbell := isDSPIBellman_of_isDSPIExplicit P r hτ (fun j ↦ (hβ j).2) hbdd hdspi
  exact dspi_translation_vFunc_aux P r hν hτ hβ hdspi
    (dspiQbar_le_qFunc P r hmdp hτ hβ hbdd hbell (k + 1))

/-- Initial $\bar{Q}_1$ gap bound $\|Q^* - \bar{Q}_1\|_\infty \le
\gamma \|V^* - V^{\pi_0}\|_\infty$ when $\beta_0 = 1$. -/
theorem dspi_translation_init {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {β : ℕ → ℝ} (hβ₀ : β 0 = 1)
    (π : ℕ → S → PMF A) :
    ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π 1‖ ≤
      γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ := by
  have hq1 : dspiQbar P r hγ₀ hγ₁ β π 1 = qFunc P r hγ₀ hγ₁ (π 0) := by
    ext s a; simp [dspiQbar_apply, hβ₀]
  rw [hq1]
  exact norm_qStar_sub_qFunc_le P r hγ₀ hγ₁ (π 0)

/-- Combined value-gap bound unrolled from step $0$ to $k + 1$ when $\beta_0 = 1$. -/
theorem dspi_final_recursion {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → S → PMF A} (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π) (k : ℕ) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (k + 1))‖ ≤
      (∏ j ∈ Finset.Icc 1 k, (1 - (1 - γ) * β j)) *
        (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖) +
      γ * ν_max * (∑ i ∈ Finset.Icc 1 k, dspiEta τ β (i - 1) * β i *
        ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j)) +
      dspiEta τ β k * ν_max := by
  have hbdd := bddAbove_of_le_max hν
  have hbell := isDSPIBellman_of_isDSPIExplicit P r hτ (fun j ↦ (hβ j).2) hbdd hdspi
  have htr := dspi_translation_vFunc P r hν hτ hβ₀ hβ hdspi k
  have hgap := dspi_barQ_gap P r hν hτ hβ₀ hβ hbell k
  have hinit := dspi_translation_init P r hγ₀ hγ₁ hβ₀ π
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 k, (1 - (1 - γ) * β j) :=
    Finset.prod_nonneg fun j _ ↦ by
      have : (1 - γ) * β j ≤ 1 * 1 :=
        mul_le_mul (by linarith) (hβ j).2 (hβ j).1.le zero_le_one
      linarith
  linarith [mul_le_mul_of_nonneg_left hinit hprod_nn]

end ContractionAndTranslation

/-! ### Asymptotic Convergence, Geometric Convergence, and Complexity of DSPI -/

section DSPIConvergence
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

omit [Fintype S] [Fintype A] [Nonempty A] in
private lemma prod_one_sub_le_exp {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1) :
    ∏ j ∈ s, (1 - f j) ≤ Real.exp (- ∑ j ∈ s, f j) := by
  calc ∏ j ∈ s, (1 - f j)
      ≤ ∏ j ∈ s, Real.exp (- f j) :=
          finset_prod_le_prod s (fun j hj ↦ sub_nonneg.mpr (hf j hj).2)
            (fun j _ ↦ by linarith [Real.add_one_le_exp (- f j)])
    _ = Real.exp (∑ j ∈ s, - f j) := (Real.exp_sum s fun j ↦ - f j).symm
    _ = Real.exp (- ∑ j ∈ s, f j) := by rw [Finset.sum_neg_distrib]

private lemma dspi_asymptotic_aux {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hdiv : ¬ Summable β) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π)
    (hq1 : dspiQbar P r hγ₀ hγ₁ β π 1 ≤ qFunc P r hγ₀ hγ₁ (π 0)) :
    Tendsto (fun k ↦ ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖) atTop (𝓝 0) := by
  have hbdd := bddAbove_of_le_max hν
  have hbell := isDSPIBellman_of_isDSPIExplicit P r hτ (fun j ↦ (hβ j).2) hbdd hdspi
  have hνm := nu_max_nonneg hν
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let S_sum : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, β j
  have hS_tend : Tendsto S_sum atTop atTop := by
    have hrange : Tendsto (fun K ↦ ∑ j ∈ Finset.range K, β j) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ (hβ j).1.le).mp hdiv
    have hshift : Tendsto (fun k ↦ ∑ j ∈ Finset.range (k + 1), β j) atTop atTop :=
      hrange.comp (tendsto_add_atTop_nat 1)
    have heq : S_sum = fun k ↦ (∑ j ∈ Finset.range (k + 1), β j) - β 0 := by
      ext k
      have h0 : ∑ j ∈ Finset.range (k + 1), β j = β 0 + ∑ j ∈ Finset.Icc 1 k, β j := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos k), add_assoc]
      dsimp only [S_sum]; linarith
    rw [heq]
    exact Filter.tendsto_atTop_add_const_right atTop (- β 0) hshift
  have hu_tend : Tendsto (fun k ↦ (1 - γ) * S_sum k) atTop atTop :=
    Filter.Tendsto.const_mul_atTop h1γ hS_tend
  have hexp1 : Tendsto (fun k ↦ Real.exp (- ((1 - γ) * S_sum k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu_tend)
  have hexp2 : Tendsto (fun k ↦ ((1 - γ) * S_sum k) * Real.exp (- ((1 - γ) * S_sum k)))
      atTop (𝓝 0) := by
    simpa [pow_one, Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu_tend
  have hexp3 : Tendsto (fun k ↦ Real.exp (- S_sum k)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hS_tend)
  let C₀ := ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π 1‖
  let C₁ := γ * ν_max * τ * Real.exp (1 - γ) * (1 - γ)⁻¹
  let B : ℕ → ℝ := fun k ↦ Real.exp (- ((1 - γ) * S_sum k)) * C₀ +
    C₁ * (((1 - γ) * S_sum k) * Real.exp (- ((1 - γ) * S_sum k))) +
    τ * ν_max * Real.exp (- S_sum k)
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ((hexp1.mul_const C₀).add (hexp2.const_mul C₁)).add
      (hexp3.const_mul (τ * ν_max))
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hB_tend
  have hbar_le : dspiQbar P r hγ₀ hγ₁ β π (k + 1) ≤ qFunc P r hγ₀ hγ₁ (π (k + 1)) :=
    (dspiQbar_succ_le_qFunc_aux P r hτ hβ hbdd hbell hq1 k).trans
      (dspi_qFunc_mono P r hτ hβ hbdd hbell k)
  have htr := dspi_translation_vFunc_aux P r hν hτ hβ hdspi hbar_le
  have hgap := dspi_barQ_gap_aux P r hν hτ hβ hbell hq1 k
  have hf_bound : ∀ j, 0 ≤ (1 - γ) * β j ∧ (1 - γ) * β j ≤ 1 := fun j ↦
    ⟨mul_nonneg h1γ.le (hβ j).1.le,
      (mul_le_mul (by linarith) (hβ j).2 (hβ j).1.le zero_le_one).trans_eq (one_mul 1)⟩
  have hp1 : (∏ j ∈ Finset.Icc 1 k, (1 - (1 - γ) * β j)) * C₀ ≤
      Real.exp (- ((1 - γ) * S_sum k)) * C₀ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa [S_sum, Finset.mul_sum] using
      prod_one_sub_le_exp (s := Finset.Icc 1 k) (fun j _ ↦ hf_bound j)
  have hp3 : dspiEta τ β k * ν_max ≤ τ * ν_max * Real.exp (- S_sum k) := by
    rw [dspiEta_apply]
    have hp := prod_one_sub_le_exp (s := Finset.Icc 1 k) (fun j _ ↦ ⟨(hβ j).1.le, (hβ j).2⟩)
    nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hτ hνm)]
  have hmid_term : ∀ i ∈ Finset.Icc 1 k,
      dspiEta τ β (i - 1) * β i * (∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j)) ≤
        τ * Real.exp (1 - γ) * Real.exp (- ((1 - γ) * S_sum k)) * β i := fun i hi ↦ by
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    rw [dspiEta_apply]
    have hle_left : ∏ j ∈ Finset.Icc 1 (i - 1), (1 - β j) ≤
        ∏ j ∈ Finset.Icc 1 (i - 1), (1 - (1 - γ) * β j) :=
      finset_prod_le_prod (Finset.Icc 1 (i - 1)) (fun j _ ↦ sub_nonneg.mpr (hβ j).2)
        (fun j _ ↦ by nlinarith [(hβ j).1.le])
    have hdisj : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Icc (i + 1) k) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        have := (Finset.mem_Icc.mp hj1).2; have := (Finset.mem_Icc.mp hj2).1; omega
    have hunion : Finset.Icc 1 (i - 1) ∪ Finset.Icc (i + 1) k = (Finset.Icc 1 k).erase i := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_erase]; omega
    have hprod_u : (∏ j ∈ Finset.Icc 1 (i - 1), (1 - (1 - γ) * β j)) *
          (∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j)) ≤
        Real.exp (1 - γ) * Real.exp (- ((1 - γ) * S_sum k)) := by
      rw [← Finset.prod_union hdisj, hunion]
      have hp := prod_one_sub_le_exp (s := (Finset.Icc 1 k).erase i) fun j _ ↦ hf_bound j
      have hsum_er : ∑ j ∈ (Finset.Icc 1 k).erase i, (1 - γ) * β j =
          (1 - γ) * S_sum k - (1 - γ) * β i := by
        have hadd := Finset.add_sum_erase (Finset.Icc 1 k) (fun j ↦ (1 - γ) * β j) hi
        dsimp only [S_sum]; rw [Finset.mul_sum]; linarith
      rw [hsum_er] at hp
      refine hp.trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [(hβ i).2])
    have hp_nn : 0 ≤ ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j) :=
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hf_bound j).2
    have hm1 := mul_le_mul_of_nonneg_right hle_left hp_nn
    have hm2 := hm1.trans hprod_u
    have hm3 := mul_le_mul_of_nonneg_left hm2 (mul_nonneg hτ (hβ i).1.le)
    linarith
  have hp2 : γ * ν_max * (∑ i ∈ Finset.Icc 1 k, dspiEta τ β (i - 1) * β i *
        ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - γ) * β j)) ≤
      C₁ * (((1 - γ) * S_sum k) * Real.exp (- ((1 - γ) * S_sum k))) := by
    have hsum_le := Finset.sum_le_sum hmid_term
    rw [← Finset.mul_sum] at hsum_le
    have hm := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hγ₀ hνm)
    have hrew : γ * ν_max * (τ * Real.exp (1 - γ) * Real.exp (- ((1 - γ) * S_sum k)) * S_sum k) =
        C₁ * (((1 - γ) * S_sum k) * Real.exp (- ((1 - γ) * S_sum k))) := by
      dsimp only [C₁]
      have hne : 1 - γ ≠ 0 := h1γ.ne'
      field_simp [hne]
    linarith
  dsimp only [B, C₀] at *
  linarith

/-- Asymptotic convergence $\lim_{k \to \infty} \|V^* - V^{\pi_k}\|_\infty = 0$ of DSPI in a
discounted MDP under non-summable stepsizes $\beta_k \in (0, 1]$ and $\sum_{k=0}^\infty \beta_k
= \infty$. -/
theorem dspi_asymptotic_convergence {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hdiv : ¬ Summable β) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one ν τ β π) :
    Tendsto (fun k ↦ ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖) atTop (𝓝 0) := by
  refine dspi_asymptotic_aux P r hν hτ hβ hdiv hdspi fun s a ↦ ?_
  rw [dspiQbar_apply, dspiQbar_zero, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_add]
  nlinarith [qFunc_nonneg P r hmdp (π 0) s a, (hβ 0).2]

/-- Asymptotic convergence $\lim_{k \to \infty} \|V^* - V^{\pi_k}\|_\infty = 0$ of DSPI for
arbitrary bounded rewards when $\beta_0 = 1$, $\beta_k \in (0, 1]$, and $\neg\mathrm{Summable}\
\beta$. -/
theorem dspi_asymptotic_convergence_of_beta_zero {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hdiv : ¬ Summable β) {π : ℕ → S → PMF A}
    (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π) :
    Tendsto (fun k ↦ ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖) atTop (𝓝 0) :=
  dspi_asymptotic_aux P r hν hτ hβ hdiv hdspi fun s a ↦ by simp [dspiQbar_apply, hβ₀]

/-- Global geometric convergence of DSPI under $\beta_0 = 1$ and $\beta_k = \beta_c \in (0, 1]$
for all $k \ge 1$. -/
theorem dspi_geometric_convergence {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} {β_c : ℝ} (hβ₀ : β 0 = 1)
    (hβ_const : ∀ j ≥ 1, β j = β_c) (hβ_c : 0 < β_c ∧ β_c ≤ 1)
    {π : ℕ → S → PMF A} (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖ ≤
      (1 - (1 - γ) * β_c) ^ (k - 1) *
        (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ + τ * ν_max) := by
  have hβ_all : ∀ j, 0 < β j ∧ β j ≤ 1 := fun j ↦ by
    cases j with
    | zero => rw [hβ₀]; exact ⟨zero_lt_one, le_rfl⟩
    | succ m => rw [hβ_const (m + 1) (Nat.succ_pos m)]; exact hβ_c
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hfin := dspi_final_recursion P r hν hτ hβ₀ hβ_all hdspi m
  have hE1 : ∏ j ∈ Finset.Icc 1 m, (1 - (1 - γ) * β j) = (1 - (1 - γ) * β_c) ^ m := by
    calc ∏ j ∈ Finset.Icc 1 m, (1 - (1 - γ) * β j)
        = ∏ _j ∈ Finset.Icc 1 m, (1 - (1 - γ) * β_c) :=
            Finset.prod_congr rfl fun j hj ↦ by rw [hβ_const j (Finset.mem_Icc.mp hj).1]
      _ = (1 - (1 - γ) * β_c) ^ m := by simp [Nat.card_Icc]
  have hEta : ∀ n : ℕ, dspiEta τ β n = τ * (1 - β_c) ^ n := fun n ↦ by
    rw [dspiEta_apply]
    congr 1
    calc ∏ j ∈ Finset.Icc 1 n, (1 - β j)
        = ∏ _j ∈ Finset.Icc 1 n, (1 - β_c) :=
            Finset.prod_congr rfl fun j hj ↦ by rw [hβ_const j (Finset.mem_Icc.mp hj).1]
      _ = (1 - β_c) ^ n := by simp [Nat.card_Icc]
  have hE2 : γ * ν_max * (∑ i ∈ Finset.Icc 1 m, dspiEta τ β (i - 1) * β i *
        ∏ j ∈ Finset.Icc (i + 1) m, (1 - (1 - γ) * β j)) =
      τ * ν_max * ((1 - (1 - γ) * β_c) ^ m - (1 - β_c) ^ m) := by
    have hsum_eq : (∑ i ∈ Finset.Icc 1 m, dspiEta τ β (i - 1) * β i *
          ∏ j ∈ Finset.Icc (i + 1) m, (1 - (1 - γ) * β j)) =
        τ * β_c * ∑ i ∈ Finset.Icc 1 m, (1 - β_c) ^ (i - 1) * (1 - (1 - γ) * β_c) ^ (m - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
      have hp : ∏ j ∈ Finset.Icc (i + 1) m, (1 - (1 - γ) * β j) =
          (1 - (1 - γ) * β_c) ^ (m - i) := by
        calc ∏ j ∈ Finset.Icc (i + 1) m, (1 - (1 - γ) * β j)
            = ∏ _j ∈ Finset.Icc (i + 1) m, (1 - (1 - γ) * β_c) :=
                Finset.prod_congr rfl fun j hj ↦ by
                  rw [hβ_const j (by have := (Finset.mem_Icc.mp hj).1; omega)]
          _ = (1 - (1 - γ) * β_c) ^ (m - i) := by
                simp [Nat.card_Icc, show m + 1 - (i + 1) = m - i by omega]
      rw [hEta (i - 1), hβ_const i hi1, hp]
      ring
    rw [hsum_eq]
    have hg := dspi_geom_sum_eq γ β_c m
    calc γ * ν_max * (τ * β_c * ∑ i ∈ Finset.Icc 1 m,
            (1 - β_c) ^ (i - 1) * (1 - (1 - γ) * β_c) ^ (m - i))
        = τ * ν_max * (γ * β_c * ∑ i ∈ Finset.Icc 1 m,
            (1 - β_c) ^ (i - 1) * (1 - (1 - γ) * β_c) ^ (m - i)) := by ring
      _ = τ * ν_max * ((1 - (1 - γ) * β_c) ^ m - (1 - β_c) ^ m) := by rw [hg]
  rw [hE1, hE2, hEta m] at hfin
  linarith

/-- Global geometric convergence of DSPI expressed directly in terms of
$\nu_{\max} = \sup_{\mu \in \Delta(A)} \nu(\mu)$. -/
theorem dspi_geometric_convergence_sSup {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ν : PMF A → ℝ} (hν₀ : ∀ μ, 0 ≤ ν μ) (hν_bdd : BddAbove (Set.range ν))
    {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} {β_c : ℝ} (hβ₀ : β 0 = 1)
    (hβ_const : ∀ j ≥ 1, β j = β_c) (hβ_c : 0 < β_c ∧ β_c ≤ 1)
    {π : ℕ → S → PMF A} (hdspi : IsDSPIExplicit P r hγ₀ hγ₁ ν τ β π)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖ ≤
      (1 - (1 - γ) * β_c) ^ (k - 1) *
        (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ + τ * sSup (Set.range ν)) :=
  dspi_geometric_convergence P r (fun μ ↦ ⟨hν₀ μ, le_csSup hν_bdd ⟨μ, rfl⟩⟩) hτ hβ₀ hβ_const hβ_c
    hdspi hk

omit [Fintype S] [Fintype A] [Nonempty A] P r in
private lemma geom_half_complexity_bound {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hε : 0 < ε)
    {k : ℕ} (hk_log : 1 + 2 * (1 - γ)⁻¹ * Real.log (ε⁻¹ * (1 - γ)⁻¹) ≤ (k : ℝ))
    {err : ℕ → ℝ} (herr0 : ∀ n, err n ≤ (1 - γ)⁻¹)
    (herr_geom : ∀ n ≥ 1, err n ≤ (1 - (1 - γ) * (1 / 2)) ^ (n - 1) * (1 - γ)⁻¹) :
    err k ≤ ε := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1γ_inv : 0 < (1 - γ)⁻¹ := inv_pos.mpr h1γ
  by_cases htriv : (1 - γ)⁻¹ ≤ ε
  · exact (herr0 k).trans htriv
  · push Not at htriv
    have hprod_gt_one : 1 < ε⁻¹ * (1 - γ)⁻¹ := by
      rw [← mul_inv, one_lt_inv_iff₀]
      exact ⟨mul_pos hε h1γ, (mul_lt_mul_of_pos_right htriv h1γ).trans_eq
        (inv_mul_cancel₀ h1γ.ne')⟩
    have hlog_pos : 0 < Real.log (ε⁻¹ * (1 - γ)⁻¹) := Real.log_pos hprod_gt_one
    have hk_one : 1 ≤ k := by
      have hgt : (1 : ℝ) < (k : ℝ) := by
        have : 0 < 2 * (1 - γ)⁻¹ * Real.log (ε⁻¹ * (1 - γ)⁻¹) := by positivity
        linarith
      exact_mod_cast hgt.le
    have hbase_nn : 0 ≤ 1 - (1 - γ) * (1 / 2) := by linarith
    have hpow_exp : (1 - (1 - γ) * (1 / 2)) ^ (k - 1) ≤
        Real.exp (- (((1 - γ) / 2) * ((k - 1 : ℕ) : ℝ))) := by
      calc (1 - (1 - γ) * (1 / 2)) ^ (k - 1)
          ≤ (Real.exp (- ((1 - γ) / 2))) ^ (k - 1) := by
            refine pow_le_pow_left₀ hbase_nn ?_ (k - 1)
            linarith [Real.add_one_le_exp (- ((1 - γ) / 2))]
        _ = Real.exp (((k - 1 : ℕ) : ℝ) * (- ((1 - γ) / 2))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (- (((1 - γ) / 2) * ((k - 1 : ℕ) : ℝ))) := by ring_nf
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk_one
    have hexp_arg : Real.log (ε⁻¹ * (1 - γ)⁻¹) ≤ ((1 - γ) / 2) * ((k - 1 : ℕ) : ℝ) := by
      rw [hk_sub]
      have hm := mul_le_mul_of_nonneg_left
        (show 2 * (1 - γ)⁻¹ * Real.log (ε⁻¹ * (1 - γ)⁻¹) ≤ (k : ℝ) - 1 by linarith)
        (show 0 ≤ (1 - γ) / 2 by positivity)
      have hsimp : ((1 - γ) / 2) * (2 * (1 - γ)⁻¹ * Real.log (ε⁻¹ * (1 - γ)⁻¹)) =
          Real.log (ε⁻¹ * (1 - γ)⁻¹) := by
        have hne : 1 - γ ≠ 0 := h1γ.ne'
        field_simp [hne]
      linarith
    have hexp_le : Real.exp (- (((1 - γ) / 2) * ((k - 1 : ℕ) : ℝ))) ≤ ε * (1 - γ) := by
      calc Real.exp (- (((1 - γ) / 2) * ((k - 1 : ℕ) : ℝ)))
          ≤ Real.exp (- Real.log (ε⁻¹ * (1 - γ)⁻¹)) := Real.exp_le_exp.mpr (by linarith)
        _ = (ε⁻¹ * (1 - γ)⁻¹)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (mul_pos (inv_pos.mpr hε) h1γ_inv)]
        _ = ε * (1 - γ) := by rw [mul_inv, inv_inv, inv_inv]
    calc err k
        ≤ (1 - (1 - γ) * (1 / 2)) ^ (k - 1) * (1 - γ)⁻¹ := herr_geom k hk_one
      _ ≤ (ε * (1 - γ)) * (1 - γ)⁻¹ :=
          mul_le_mul_of_nonneg_right (hpow_exp.trans hexp_le) h1γ_inv.le
      _ = ε := by rw [mul_assoc, mul_inv_cancel₀ h1γ.ne', mul_one]

/-- Iteration-complexity bound for DSPI with $\beta_0 = 1$, $\beta_k = 1/2$ ($k \ge 1$), and
$\tau \nu_{\max} \le 1$: $\|V^* - V^{\pi_k}\|_\infty \le \epsilon$ whenever
$k \ge 1 + 2 (1 - \gamma)^{-1} \log(\epsilon^{-1} (1 - \gamma)^{-1})$. -/
theorem dspi_iteration_complexity {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτν : τ * ν_max ≤ 1)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ_half : ∀ j ≥ 1, β j = 1 / 2)
    {π : ℕ → S → PMF A}
    (hdspi : IsDSPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one ν τ β π)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 1 + 2 * (1 - γ)⁻¹ * Real.log (ε⁻¹ * (1 - γ)⁻¹) ≤ (k : ℝ)) :
    ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖ ≤ ε := by
  refine geom_half_complexity_bound hmdp.gamma_pos hmdp.gamma_lt_one hε hk
    (fun n ↦ norm_vStar_sub_vFunc_le P r hmdp (π n)) fun n hn ↦ ?_
  have hg := dspi_geometric_convergence P r hν hτ hβ₀ hβ_half (by norm_num) hdspi hn
  have hbase_nn : 0 ≤ (1 - (1 - γ) * (1 / 2)) ^ (n - 1) :=
    pow_nonneg (by linarith [hmdp.gamma_nonneg, hmdp.gamma_lt_one]) _
  have hconst : γ * ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0)‖ + τ * ν_max ≤ (1 - γ)⁻¹ := by
    have hv0 := norm_vStar_sub_vFunc_le P r hmdp (π 0)
    have hmv := mul_le_mul_of_nonneg_left hv0 hmdp.gamma_nonneg
    linarith [one_add_mul_inv_one_sub hmdp.gamma_lt_one]
  exact hg.trans (mul_le_mul_of_nonneg_left hconst hbase_nn)

/-- Iteration-complexity bound for DSPI stated with $\nu_{\max} = \sup_\mu \nu(\mu)$. -/
theorem dspi_iteration_complexity_sSup {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)
    {ν : PMF A → ℝ} (hν₀ : ∀ μ, 0 ≤ ν μ) (hν_bdd : BddAbove (Set.range ν))
    {τ : ℝ} (hτ : 0 ≤ τ) (hτν : τ * sSup (Set.range ν) ≤ 1)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ_half : ∀ j ≥ 1, β j = 1 / 2)
    {π : ℕ → S → PMF A}
    (hdspi : IsDSPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one ν τ β π)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 1 + 2 * (1 - γ)⁻¹ * Real.log (ε⁻¹ * (1 - γ)⁻¹) ≤ (k : ℝ)) :
    ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖ ≤ ε :=
  dspi_iteration_complexity P r hmdp (fun μ ↦ ⟨hν₀ μ, le_csSup hν_bdd ⟨μ, rfl⟩⟩) hτ hτν
    hβ₀ hβ_half hdspi hε hk

end DSPIConvergence

/-! ### Global Geometric Convergence of Natural Policy Gradient and Policy Dual Averaging -/

section NPGAndPDAConvergence
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

private lemma vFunc_eq_vStar_of_subsingleton [Subsingleton A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : vFunc P r hγ₀ hγ₁ π = vStar P r hγ₀ hγ₁ := by
  symm
  refine ProbabilityTheory.randPolicyValue_unique P r hγ₀ hγ₁ π ?_
  ext s
  rw [ProbabilityTheory.randPolicyBellmanOp_apply, vStar_apply]
  have ha₀ : ∀ a : A, a = Classical.arbitrary A := fun a ↦ Subsingleton.elim _ _
  have hconst : ∀ a : A, ProbabilityTheory.bellmanActionVal P r γ (vStar P r hγ₀ hγ₁) s a =
      vStar P r hγ₀ hγ₁ s := fun a ↦ by
    rw [ha₀ a, vStar_eq_sup'_qStar]
    apply le_antisymm
    · exact Finset.le_sup' (qStar P r hγ₀ hγ₁ s) (Finset.mem_univ _)
    · exact Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ by rw [ha₀ b, qStar_apply]
  simp_rw [hconst]
  exact sum_pmf_mul_const (π s) _

/-- Distribution-free global geometric convergence of Natural Policy Gradient under the
geometrically increasing stepsize schedule $\alpha_0 = \log |A|$ and
$\alpha_k = \beta \alpha_0 / (1 - \beta)^k$ ($k \ge 1$) for any $\beta \in (0, 1)$. -/
theorem npg_geometric_convergence {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {α : ℕ → ℝ} (hα₀ : α 0 = Real.log (Fintype.card A))
    (hα_sched : ∀ j ≥ 1, α j = β * α 0 / (1 - β) ^ j)
    {θ : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hnpg : IsNPG P r hγ₀ hγ₁ α θ π) {k : ℕ} (hk : 1 ≤ k) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖ ≤
      (1 - (1 - γ) * β) ^ (k - 1) *
        (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ + 1) := by
  by_cases hcard : Fintype.card A ≤ 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hcard
    rw [vFunc_eq_vStar_of_subsingleton P r hγ₀ hγ₁ (π k), sub_self, norm_zero]
    have hbase : 0 ≤ 1 - (1 - γ) * β := by
      have : (1 - γ) * β ≤ 1 * 1 :=
        mul_le_mul (by linarith) hβ₁.le (by linarith) zero_le_one
      linarith
    exact mul_nonneg (pow_nonneg hbase _)
      (add_nonneg (mul_nonneg hγ₀ (norm_nonneg _)) zero_le_one)
  · push Not at hcard
    have hlog_pos : 0 < Real.log (Fintype.card A) :=
      Real.log_pos (by exact_mod_cast hcard)
    have hα0_pos : 0 < α 0 := hα₀ ▸ hlog_pos
    have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ₁
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
      cases j with
      | zero => exact hα0_pos.le
      | succ m =>
        rw [hα_sched (m + 1) (Nat.succ_pos m)]
        positivity
    have hdspi := isDSPIExplicit_of_isNPG P r hα0_pos hα_nn hnpg
    have hν : ∀ μ : PMF A, 0 ≤ InformationTheory.pmfShannonEntropyReal μ ∧
        InformationTheory.pmfShannonEntropyReal μ ≤ Real.log (Fintype.card A) := fun μ ↦
      ⟨InformationTheory.pmfShannonEntropyReal_nonneg μ,
        InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩
    have hβ_dspi0 : α 0 / ∑ i ∈ Finset.range (0 + 1), α i = 1 := by
      simp [div_self hα0_pos.ne']
    have hβ_dspic : ∀ j ≥ 1, α j / ∑ i ∈ Finset.range (j + 1), α i = β := fun j hj ↦
      alpha_schedule_beta_eq hα0_pos.ne' hβ₁.ne hα_sched hj
    have hg := dspi_geometric_convergence P r hν (inv_nonneg.mpr hα0_pos.le) hβ_dspi0 hβ_dspic
      ⟨hβ₀, hβ₁.le⟩ hdspi hk
    have hτν : (α 0)⁻¹ * (Real.log (Fintype.card A) : ℝ) = 1 := by
      rw [hα₀, inv_mul_cancel₀ hlog_pos.ne']
    rwa [hτν] at hg

/-- Iteration-complexity bound for Natural Policy Gradient with $\alpha_0 = \log |A|$ and
$\alpha_k = \log(|A|) \cdot 2^{k-1}$ ($k \ge 1$): $\|V^* - V^{\pi_k}\|_\infty \le \epsilon$
whenever $k \ge 1 + 2 (1 - \gamma)^{-1} \log(\epsilon^{-1} (1 - \gamma)^{-1})$. -/
theorem npg_iteration_complexity {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)
    {α : ℕ → ℝ} (hα₀ : α 0 = Real.log (Fintype.card A))
    (hα_sched : ∀ j ≥ 1, α j = Real.log (Fintype.card A) * 2 ^ (j - 1))
    {θ : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hnpg : IsNPG P r hmdp.gamma_nonneg hmdp.gamma_lt_one α θ π)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 1 + 2 * (1 - γ)⁻¹ * Real.log (ε⁻¹ * (1 - γ)⁻¹) ≤ (k : ℝ)) :
    ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖ ≤ ε := by
  have hsched_half : ∀ j ≥ 1, α j = (1 / 2 : ℝ) * α 0 / (1 - (1 / 2 : ℝ)) ^ j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [hα_sched (m + 1) (Nat.succ_pos m), hα₀, Nat.add_sub_cancel]
    have hpow : (1 - (1 / 2 : ℝ)) ^ (m + 1) = (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, pow_succ', inv_pow, one_div]
    rw [hpow]
    field_simp
  refine geom_half_complexity_bound hmdp.gamma_pos hmdp.gamma_lt_one hε hk
    (fun n ↦ norm_vStar_sub_vFunc_le P r hmdp (π n)) fun n hn ↦ ?_
  have hg := npg_geometric_convergence P r (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hα₀ hsched_half hnpg hn
  have hbase_nn : 0 ≤ (1 - (1 - γ) * (1 / 2)) ^ (n - 1) :=
    pow_nonneg (by linarith [hmdp.gamma_nonneg, hmdp.gamma_lt_one]) _
  have hconst : γ * ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0)‖ + 1 ≤ (1 - γ)⁻¹ := by
    have hv0 := norm_vStar_sub_vFunc_le P r hmdp (π 0)
    have hmv := mul_le_mul_of_nonneg_left hv0 hmdp.gamma_nonneg
    linarith [one_add_mul_inv_one_sub hmdp.gamma_lt_one]
  exact hg.trans (mul_le_mul_of_nonneg_left hconst hbase_nn)

/-- Distribution-free global geometric convergence of Policy Dual Averaging with bounded
divergence-generating function $\omega$ ($0 \le C - \omega(\mu) \le \nu_{\max}$) under
$\alpha_0 > 0$ and $\alpha_k = \beta \alpha_0 / (1 - \beta)^k$ ($k \ge 1$). -/
theorem pda_geometric_convergence {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ω : PMF A → ℝ} {C ν_max : ℝ} (hω : ∀ μ, 0 ≤ C - ω μ ∧ C - ω μ ≤ ν_max)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {α : ℕ → ℝ} (hα₀ : 0 < α 0)
    (hα_sched : ∀ j ≥ 1, α j = β * α 0 / (1 - β) ^ j)
    {θ : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hpda : IsPDA P r hγ₀ hγ₁ ω α θ π) {k : ℕ} (hk : 1 ≤ k) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π k)‖ ≤
      (1 - (1 - γ) * β) ^ (k - 1) *
        (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π 0)‖ + (α 0)⁻¹ * ν_max) := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ₁
  have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
    cases j with
    | zero => exact hα₀.le
    | succ m => rw [hα_sched (m + 1) (Nat.succ_pos m)]; positivity
  have hdspi := isDSPIExplicit_of_isPDA P r C hα₀ hα_nn hpda
  have hβ_dspi0 : α 0 / ∑ i ∈ Finset.range (0 + 1), α i = 1 := by
    simp [div_self hα₀.ne']
  have hβ_dspic : ∀ j ≥ 1, α j / ∑ i ∈ Finset.range (j + 1), α i = β := fun j hj ↦
    alpha_schedule_beta_eq hα₀.ne' hβ₁.ne hα_sched hj
  exact dspi_geometric_convergence P r hω (inv_nonneg.mpr hα₀.le) hβ_dspi0 hβ_dspic
    ⟨hβ₀, hβ₁.le⟩ hdspi hk

/-- Iteration-complexity bound for Policy Dual Averaging when $\alpha_0 \ge \nu_{\max}$,
$\alpha_0 > 0$, and $\alpha_k = \alpha_0 \cdot 2^{k-1}$ ($k \ge 1$). -/
theorem pda_iteration_complexity {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)
    {ω : PMF A → ℝ} {C ν_max : ℝ} (hω : ∀ μ, 0 ≤ C - ω μ ∧ C - ω μ ≤ ν_max)
    {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hαν : ν_max ≤ α 0)
    (hα_sched : ∀ j ≥ 1, α j = α 0 * 2 ^ (j - 1))
    {θ : ℕ → S → A → ℝ} {π : ℕ → S → PMF A}
    (hpda : IsPDA P r hmdp.gamma_nonneg hmdp.gamma_lt_one ω α θ π)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 1 + 2 * (1 - γ)⁻¹ * Real.log (ε⁻¹ * (1 - γ)⁻¹) ≤ (k : ℝ)) :
    ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k)‖ ≤ ε := by
  have hsched_half : ∀ j ≥ 1, α j = (1 / 2 : ℝ) * α 0 / (1 - (1 / 2 : ℝ)) ^ j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [hα_sched (m + 1) (Nat.succ_pos m), Nat.add_sub_cancel]
    have hpow : (1 - (1 / 2 : ℝ)) ^ (m + 1) = (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, pow_succ', inv_pow, one_div]
    rw [hpow]
    field_simp
  refine geom_half_complexity_bound hmdp.gamma_pos hmdp.gamma_lt_one hε hk
    (fun n ↦ norm_vStar_sub_vFunc_le P r hmdp (π n)) fun n hn ↦ ?_
  have hg := pda_geometric_convergence P r hω (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hα₀ hsched_half hpda hn
  have hbase_nn : 0 ≤ (1 - (1 - γ) * (1 / 2)) ^ (n - 1) :=
    pow_nonneg (by linarith [hmdp.gamma_nonneg, hmdp.gamma_lt_one]) _
  have hτν : (α 0)⁻¹ * ν_max ≤ 1 :=
    (mul_le_mul_of_nonneg_left hαν (inv_nonneg.mpr hα₀.le)).trans_eq (inv_mul_cancel₀ hα₀.ne')
  have hconst : γ * ‖vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0)‖ + (α 0)⁻¹ * ν_max ≤ (1 - γ)⁻¹ := by
    have hv0 := norm_vStar_sub_vFunc_le P r hmdp (π 0)
    have hmv := mul_le_mul_of_nonneg_left hv0 hmdp.gamma_nonneg
    linarith [one_add_mul_inv_one_sub hmdp.gamma_lt_one]
  exact hg.trans (mul_le_mul_of_nonneg_left hconst hbase_nn)

end NPGAndPDAConvergence

end Papers.arxiv_2605_10671
end
end
