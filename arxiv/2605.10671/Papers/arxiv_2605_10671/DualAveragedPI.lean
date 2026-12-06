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

public import Papers.arxiv_2605_10671.DiscountedConvergence

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dual-Averaged Policy Iteration and Finite Termination

Formalization of deterministic Dual-Averaged Policy Iteration (DPI) as the unregularized
($\nu \equiv 0$) specialization of Doubly Smoothed Policy Iteration, together with the policy
difference certificate, Bellman-residual contraction, gap-dependent finite termination of
unrestarted DPI, and strongly polynomial $|S| (|A| - 1) k^*$ finite termination of
epoch-restarted DPI and classical Policy Iteration under standard Lean axioms.

## Main declarations

- `IsDeterministicPolicy`, `detPolicy`, `IsDPIBellman`, `IsDPIExplicit`, `greedyDetAction`,
  `dpiSeq`, `isDPIExplicit_dpiSeq`: deterministic policies, Bellman and explicit statewise-greedy
  formulations of DPI, and constructive tie-breaking implementation.
- `dpiKStar`, `epochResetBeta`: epoch horizon $k^* = \lceil \beta^{-1} (1 - \gamma)^{-1}
  \log(2 (1 - \gamma)^{-1}) \rceil$ and periodic-reset stepsize schedule.
- `dpi_certificate`, `dpi_certificate_bound`, `dpi_certificate_strict_decrease`,
  `dpi_action_change_after_kStar`: Bellman-residual certificate detecting action elimination and
  geometric contraction of $\|Q^* - \mathcal{H}^{\pi_k}(Q^*)\|_\infty$.
- `dpi_optimal_of_barQ_gap_lt`, `dpi_gap_termination`, `dpi_eventually_optimal`: exact finite
  termination of unrestarted DPI and explicit suboptimality-gap iteration complexity.
- `epochResetDPI_strong_polynomial`, `pi_strong_polynomial`: strongly polynomial
  $|S| (|A| - 1) k^*$ exact finite termination for epoch-reset DPI ($\beta \in (0, 1]$) and
  classical Policy Iteration ($\beta = 1$).

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2605.10671v1`):
- Section 4.3.
- Appendix B.5 (, ,
  , and action-elimination termination proof).

## Formalization Notes

1. In  (strict decrease for $k \ge k^*$), when $\pi_0$ is
   already optimal so that $\mathcal{H}^{\pi_0}(Q^*) = Q^*$, both norms equal $0$ and strict
   inequality $0 < 0$ fails; `dpi_certificate_strict_decrease` includes the sharp non-optimality
   hypothesis `bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁) ≠ qStar P r hγ₀ hγ₁`.
2. In , unrestarted DPI with constant $\beta \in (0, 1)$ retains
   historical $\bar{Q}$ weights across epochs so that repeating the single-epoch elimination step
   every $k^*$ iterations requires resetting $\beta_k = 1$ at multiples of $k^*$
   (`epochResetBeta`). Unrestarted DPI terminates in finitely many iterations with a gap-dependent
   bound (`dpi_gap_termination`, `dpi_eventually_optimal`), while `epochResetBeta` (and unmodified
   classical Policy Iteration $\beta = 1$) achieves the strongly polynomial bound
   `|S| * (|A| - 1) * dpiKStar γ β` (`epochResetDPI_strong_polynomial`, `pi_strong_polynomial`).
   See `README.md#formalization-notes` and `Counterexamples.lean` for concrete MDP counterexamples.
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

private lemma sum_pure_mul {A : Type*} [Fintype A] (a : A) (f : A → ℝ) :
    ∑ b : A, (PMF.pure a b).toReal * f b = f a := by
  classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]
end Helpers

/-! ### Deterministic Policies and Dual-Averaged Policy Iteration -/

section DPIDefs
variable {S A : Type*}

/-- Predicate expressing that a stationary policy $\pi : S \to \Delta(A)$ is deterministic
(Dirac at every state). -/
def IsDeterministicPolicy (π : S → PMF A) : Prop :=
  ∀ s : S, ∃ a : A, π s = PMF.pure a

lemma isDeterministicPolicy_def (π : S → PMF A) :
    IsDeterministicPolicy π = (∀ s : S, ∃ a : A, π s = PMF.pure a) := (rfl)

@[simp, grind =]
lemma isDeterministicPolicy_iff (π : S → PMF A) :
    IsDeterministicPolicy π ↔ ∀ s : S, ∃ a : A, π s = PMF.pure a := Iff.rfl

/-- Stationary policy `s ↦ PMF.pure (d s)` induced by a deterministic rule `d : S → A`. -/
def detPolicy (d : S → A) : S → PMF A :=
  fun s ↦ PMF.pure (d s)

lemma detPolicy_def (d : S → A) : detPolicy d = fun s ↦ PMF.pure (d s) := (rfl)

@[simp, grind =]
lemma detPolicy_apply (d : S → A) (s : S) : detPolicy d s = PMF.pure (d s) := (rfl)

/-- Every `detPolicy d` satisfies `IsDeterministicPolicy`. -/
theorem isDeterministicPolicy_detPolicy (d : S → A) :
    IsDeterministicPolicy (detPolicy d) :=
  fun s ↦ ⟨d s, rfl⟩

section FintypeDefs
variable [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Bellman-operator Dual-Averaged Policy Iteration: deterministic policies $\pi_k$ satisfying
$\mathcal{H}^{\pi_{k+1}}(\bar{Q}_{k+1}) = \mathcal{H}(\bar{Q}_{k+1})$ for all $k \ge 0$. -/
def IsDPIBellman [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ)
    (π : ℕ → S → PMF A) : Prop :=
  (∀ k : ℕ, IsDeterministicPolicy (π k)) ∧
    ∀ k : ℕ, bellmanQ P r γ (π (k + 1)) (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) =
      optBellmanQ P r γ (dspiQbar P r hγ₀ hγ₁ β π (k + 1))

lemma isDPIBellman_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ)
    (π : ℕ → S → PMF A) :
    IsDPIBellman P r hγ₀ hγ₁ β π =
      ((∀ k : ℕ, IsDeterministicPolicy (π k)) ∧
        ∀ k : ℕ, bellmanQ P r γ (π (k + 1)) (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) =
          optBellmanQ P r γ (dspiQbar P r hγ₀ hγ₁ β π (k + 1))) := (rfl)

@[simp, grind =]
lemma isDPIBellman_iff [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ)
    (π : ℕ → S → PMF A) :
    IsDPIBellman P r hγ₀ hγ₁ β π ↔
      (∀ k : ℕ, IsDeterministicPolicy (π k)) ∧
        ∀ k : ℕ, bellmanQ P r γ (π (k + 1)) (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) =
          optBellmanQ P r γ (dspiQbar P r hγ₀ hγ₁ β π (k + 1)) := Iff.rfl

/-- Explicit statewise-greedy Dual-Averaged Policy Iteration: deterministic policies $\pi_k$
with $\pi_{k+1}(s) \in \arg\max_\mu \mu^\top \bar{Q}_{k+1}(s)$ at every state $s$. -/
def IsDPIExplicit {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ)
    (π : ℕ → S → PMF A) : Prop :=
  (∀ k : ℕ, IsDeterministicPolicy (π k)) ∧
    ∀ (k : ℕ) (s : S) (μ : PMF A),
      ∑ a : A, (μ a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a ≤
        ∑ a : A, (π (k + 1) s a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a

lemma isDPIExplicit_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ)
    (π : ℕ → S → PMF A) :
    IsDPIExplicit P r hγ₀ hγ₁ β π =
      ((∀ k : ℕ, IsDeterministicPolicy (π k)) ∧
        ∀ (k : ℕ) (s : S) (μ : PMF A),
          ∑ a : A, (μ a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a ≤
            ∑ a : A, (π (k + 1) s a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a) := (rfl)

@[simp, grind =]
lemma isDPIExplicit_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ)
    (π : ℕ → S → PMF A) :
    IsDPIExplicit P r hγ₀ hγ₁ β π ↔
      (∀ k : ℕ, IsDeterministicPolicy (π k)) ∧
        ∀ (k : ℕ) (s : S) (μ : PMF A),
          ∑ a : A, (μ a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a ≤
            ∑ a : A, (π (k + 1) s a).toReal * dspiQbar P r hγ₀ hγ₁ β π (k + 1) s a := Iff.rfl

private lemma smoothBellmanQ_zero_eta (γ : ℝ) (ν : PMF A → ℝ) (π : S → PMF A) (Q : S → A → ℝ) :
    smoothBellmanQ P r γ ν 0 π Q = bellmanQ P r γ π Q := by
  ext s a; simp [smoothBellmanQ_apply, bellmanQ_apply]

private lemma smoothOptBellmanQ_zero_eta [Nonempty A] (γ : ℝ) (ν : PMF A → ℝ) (Q : S → A → ℝ) :
    smoothOptBellmanQ P r γ ν 0 Q = optBellmanQ P r γ Q := by
  ext s a
  rw [smoothOptBellmanQ_apply, optBellmanQ_apply]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ congr_arg _ (le_antisymm ?_ ?_)
  · refine csSup_le ⟨_, ⟨PMF.pure (Classical.arbitrary A), rfl⟩⟩ fun y ⟨μ, hμ⟩ ↦ ?_
    rw [← hμ]; dsimp only; rw [zero_mul, add_zero]
    exact sum_pmf_mul_le μ fun a' ↦ Finset.le_sup' (Q s') (Finset.mem_univ a')
  · obtain ⟨a', -, ha'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Q s')
    rw [ha']
    have hbdd : BddAbove (Set.range fun μ : PMF A ↦
        (∑ b : A, (μ b).toReal * Q s' b) + 0 * ν μ) := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty (Q s'), fun y ⟨μ, hμ⟩ ↦ ?_⟩
      rw [← hμ]; dsimp only; rw [zero_mul, add_zero]
      exact sum_pmf_mul_le μ fun b ↦ Finset.le_sup' (Q s') (Finset.mem_univ b)
    exact (by rw [sum_pure_mul, zero_mul, add_zero] : Q s' a' =
      (∑ b : A, (PMF.pure a' b).toReal * Q s' b) + 0 * ν (PMF.pure a')).trans_le
      (le_csSup hbdd ⟨PMF.pure a', rfl⟩)

/-- Every `IsDPIBellman` trajectory is a DSPI Bellman trajectory with $\nu = 0$ and $\tau = 0$. -/
theorem isDSPIBellman_zero_of_isDPIBellman [Nonempty A] {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℕ → ℝ} {π : ℕ → S → PMF A} (hdpi : IsDPIBellman P r hγ₀ hγ₁ β π) :
    IsDSPIBellman P r hγ₀ hγ₁ 0 0 β π := by
  refine ⟨fun _ _ ↦ le_rfl, fun k ↦ ?_⟩
  have hη : dspiEta 0 β k = 0 := by simp [dspiEta_apply]
  rw [hη, smoothBellmanQ_zero_eta, smoothOptBellmanQ_zero_eta]
  exact hdpi.2 k

/-- Every `IsDPIExplicit` trajectory is an explicit DSPI trajectory with $\nu = 0$ and
$\tau = 0$. -/
theorem isDSPIExplicit_zero_of_isDPIExplicit {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℕ → ℝ} {π : ℕ → S → PMF A} (hdpi : IsDPIExplicit P r hγ₀ hγ₁ β π) :
    IsDSPIExplicit P r hγ₀ hγ₁ 0 0 β π := by
  refine ⟨fun _ _ ↦ le_rfl, fun k s μ ↦ ?_⟩
  have hη : dspiEta 0 β k = 0 := by simp [dspiEta_apply]
  simpa [hη] using hdpi.2 k s μ

/-- Every `IsDPIExplicit` trajectory satisfies `IsDPIBellman`. -/
theorem isDPIBellman_of_isDPIExplicit [Nonempty A] {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℕ → ℝ} {π : ℕ → S → PMF A} (hdpi : IsDPIExplicit P r hγ₀ hγ₁ β π) :
    IsDPIBellman P r hγ₀ hγ₁ β π := by
  refine ⟨hdpi.1, fun k ↦ ?_⟩
  ext s a
  rw [bellmanQ_apply, optBellmanQ_apply]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ congr_arg _ (le_antisymm ?_ ?_)
  · exact sum_pmf_mul_le (π (k + 1) s') fun a' ↦ Finset.le_sup' _ (Finset.mem_univ a')
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
    have hm := hdpi.2 k s' (PMF.pure a')
    rwa [sum_pure_mul] at hm

section TieBreakingConstructive
variable [Nonempty A] [LinearOrder A]

omit [Fintype S] in
/-- Deterministic greedy action under a fixed linear-order tie-breaking rule on $A$. -/
def greedyDetAction (q : A → ℝ) : A :=
  let m := Finset.univ.sup' Finset.univ_nonempty q
  have hne : (Finset.univ.filter fun a : A ↦ q a = m).Nonempty := by
    obtain ⟨a, ha, hqa⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hqa.symm⟩⟩
  (Finset.univ.filter fun a : A ↦ q a = m).min' hne

omit [Fintype S] in
lemma greedyDetAction_def (q : A → ℝ) :
    greedyDetAction q =
      let m := Finset.univ.sup' Finset.univ_nonempty q
      have hne : (Finset.univ.filter fun a : A ↦ q a = m).Nonempty := by
        obtain ⟨a, ha, hqa⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hqa.symm⟩⟩
      (Finset.univ.filter fun a : A ↦ q a = m).min' hne := (rfl)

omit [Fintype S] in
/-- `greedyDetAction q` attains $\max_{a \in A} q(a)$. -/
theorem greedyDetAction_spec (q : A → ℝ) :
    q (greedyDetAction q) = Finset.univ.sup' Finset.univ_nonempty q := by
  let m := Finset.univ.sup' Finset.univ_nonempty q
  have hne : (Finset.univ.filter fun a : A ↦ q a = m).Nonempty := by
    obtain ⟨a, ha, hqa⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hqa.symm⟩⟩
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun a : A ↦ q a = m) hne)).2

/-- Constructive deterministic DPI sequence `k ↦ (Q̄_k, π_k)` under a fixed tie-breaking rule. -/
def dpiSeq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (d₀ : S → A) :
    ℕ → (S → A → ℝ) × (S → PMF A)
  | 0 => (0, detPolicy d₀)
  | k + 1 =>
      let prev := dpiSeq hγ₀ hγ₁ β d₀ k
      let Qnext : S → A → ℝ := fun s a ↦
        (1 - β k) * prev.1 s a + β k * qFunc P r hγ₀ hγ₁ prev.2 s a
      (Qnext, detPolicy fun s ↦ greedyDetAction (Qnext s))

lemma dpiSeq_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (d₀ : S → A) :
    dpiSeq P r hγ₀ hγ₁ β d₀ 0 = (0, detPolicy d₀) ∧
      ∀ k : ℕ, dpiSeq P r hγ₀ hγ₁ β d₀ (k + 1) =
        let prev := dpiSeq P r hγ₀ hγ₁ β d₀ k
        let Qnext : S → A → ℝ := fun s a ↦
          (1 - β k) * prev.1 s a + β k * qFunc P r hγ₀ hγ₁ prev.2 s a
        (Qnext, detPolicy fun s ↦ greedyDetAction (Qnext s)) := ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma dpiSeq_zero {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (d₀ : S → A) :
    dpiSeq P r hγ₀ hγ₁ β d₀ 0 = (0, detPolicy d₀) := (rfl)

@[simp, grind =]
lemma dpiSeq_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (d₀ : S → A) (k : ℕ) :
    dpiSeq P r hγ₀ hγ₁ β d₀ (k + 1) =
      let prev := dpiSeq P r hγ₀ hγ₁ β d₀ k
      let Qnext : S → A → ℝ := fun s a ↦
        (1 - β k) * prev.1 s a + β k * qFunc P r hγ₀ hγ₁ prev.2 s a
      (Qnext, detPolicy fun s ↦ greedyDetAction (Qnext s)) := (rfl)

/-- The constructive `dpiSeq` policy trajectory satisfies `IsDPIExplicit`. -/
theorem isDPIExplicit_dpiSeq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (β : ℕ → ℝ) (d₀ : S → A) :
    IsDPIExplicit P r hγ₀ hγ₁ β (fun k ↦ (dpiSeq P r hγ₀ hγ₁ β d₀ k).2) := by
  have hbar : ∀ k : ℕ, (dpiSeq P r hγ₀ hγ₁ β d₀ k).1 =
      dspiQbar P r hγ₀ hγ₁ β (fun j ↦ (dpiSeq P r hγ₀ hγ₁ β d₀ j).2) k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => ext s a; simp [dpiSeq_apply, dspiQbar_apply, ih]
  refine ⟨fun k ↦ ?_, fun k s μ ↦ ?_⟩
  · cases k with
    | zero => exact isDeterministicPolicy_detPolicy d₀
    | succ k => exact isDeterministicPolicy_detPolicy _
  · dsimp only
    have h2 : (dpiSeq P r hγ₀ hγ₁ β d₀ (k + 1)).2 =
        detPolicy fun s' ↦ greedyDetAction ((dpiSeq P r hγ₀ hγ₁ β d₀ (k + 1)).1 s') := rfl
    rw [h2, hbar (k + 1), detPolicy_apply, sum_pure_mul,
      greedyDetAction_spec (dspiQbar P r hγ₀ hγ₁ β (fun j ↦ (dpiSeq P r hγ₀ hγ₁ β d₀ j).2)
        (k + 1) s)]
    exact sum_pmf_mul_le μ fun a ↦ Finset.le_sup' _ (Finset.mem_univ a)

end TieBreakingConstructive
end FintypeDefs

/-- Epoch length $k^* = \lceil \beta^{-1} (1 - \gamma)^{-1} \log(2 (1 - \gamma)^{-1}) \rceil$
for Dual-Averaged Policy Iteration. -/
def dpiKStar (γ β : ℝ) : ℕ :=
  Nat.ceil (β⁻¹ * (1 - γ)⁻¹ * Real.log (2 * (1 - γ)⁻¹))

lemma dpiKStar_def (γ β : ℝ) :
    dpiKStar γ β = Nat.ceil (β⁻¹ * (1 - γ)⁻¹ * Real.log (2 * (1 - γ)⁻¹)) := (rfl)

@[simp, grind =]
lemma dpiKStar_apply (γ β : ℝ) :
    dpiKStar γ β = Nat.ceil (β⁻¹ * (1 - γ)⁻¹ * Real.log (2 * (1 - γ)⁻¹)) := (rfl)

/-- Strict positivity $1 \le k^*$ whenever $0 \le \gamma < 1$ and $\beta > 0$. -/
theorem dpiKStar_pos {γ β : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hβ : 0 < β) :
    1 ≤ dpiKStar γ β := by
  rw [dpiKStar_apply, Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hgt1 : 1 < 2 * (1 - γ)⁻¹ := by
    have hge1 : 1 ≤ (1 - γ)⁻¹ := by
      rw [ le_inv_comm₀ zero_lt_one h1γ]
      linarith
    linarith
  have hlog : 0 < Real.log (2 * (1 - γ)⁻¹) := Real.log_pos hgt1
  positivity

/-- Periodic-reset stepsize schedule setting $\beta_k = 1$ at multiples of $L$ and $\beta_k =
\beta$ otherwise. -/
def epochResetBeta (L : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  if k % L = 0 then 1 else β

lemma epochResetBeta_def (L : ℕ) (β : ℝ) :
    epochResetBeta L β = fun k ↦ if k % L = 0 then 1 else β := (rfl)

@[simp, grind =]
lemma epochResetBeta_apply (L : ℕ) (β : ℝ) (k : ℕ) :
    epochResetBeta L β k = if k % L = 0 then 1 else β := (rfl)

lemma epochResetBeta_zero (L : ℕ) (β : ℝ) : epochResetBeta L β 0 = 1 := by
  simp [epochResetBeta]

lemma epochResetBeta_one_right (L : ℕ) (k : ℕ) : epochResetBeta L 1 k = 1 := by
  simp [epochResetBeta]

end DPIDefs

/-! ### Policy Difference Certificate and Bellman-Residual Contraction -/

section CertificateAnalysis
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

/-- Bellman-residual certificate detecting that two deterministic policies select distinct
actions at some state $s'$. -/
theorem dpi_certificate {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π₀ π₁ : S → PMF A}
    (hπ₀ : IsDeterministicPolicy π₀) (hπ₁ : IsDeterministicPolicy π₁) {s : S} {a : A}
    (hne : qStar P r hγ₀ hγ₁ s a - bellmanQ P r γ π₀ (qStar P r hγ₀ hγ₁) s a ≠
      qStar P r hγ₀ hγ₁ s a - bellmanQ P r γ π₁ (qStar P r hγ₀ hγ₁) s a) :
    ∃ (s' : S) (a₀' : A), π₀ s' a₀' = 1 ∧ π₁ s' a₀' = 0 := by
  have hbell_ne : bellmanQ P r γ π₀ (qStar P r hγ₀ hγ₁) s a ≠
      bellmanQ P r γ π₁ (qStar P r hγ₀ hγ₁) s a := fun heq ↦ hne (by rw [heq])
  have hex : ∃ s' : S, ∑ a' : A, (π₀ s' a').toReal * qStar P r hγ₀ hγ₁ s' a' ≠
      ∑ a' : A, (π₁ s' a').toReal * qStar P r hγ₀ hγ₁ s' a' := by
    by_contra hall
    push Not at hall
    apply hbell_ne
    rw [bellmanQ_apply, bellmanQ_apply]
    congr 2
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [hall s']
  obtain ⟨s', hs'⟩ := hex
  obtain ⟨a₀', ha₀'⟩ := hπ₀ s'
  obtain ⟨a₁', ha₁'⟩ := hπ₁ s'
  rw [ha₀', ha₁', sum_pure_mul, sum_pure_mul] at hs'
  have hane : a₀' ≠ a₁' := fun h ↦ hs' (by rw [h])
  refine ⟨s', a₀', ?_, ?_⟩
  · classical simp [ha₀', PMF.pure_apply]
  · classical simp [ha₁', PMF.pure_apply, hane]

/-- Bellman-residual contraction bound for Dual-Averaged Policy Iteration:
$\|Q^* - \mathcal{H}^{\pi_k}(Q^*)\|_\infty \le \frac{2 \gamma}{1 - \gamma}
\prod_{i=1}^{k-1} (1 - (1 - \gamma)\beta_i) \|Q^* - \mathcal{H}^{\pi_0}(Q^*)\|_\infty$. -/
theorem dpi_certificate_bound {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ j, 0 < β j ∧ β j ≤ 1)
    {π : ℕ → S → PMF A} (hdpi : IsDPIBellman P r hγ₀ hγ₁ β π) {k : ℕ} (hk : 1 ≤ k) :
    ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π k) (qStar P r hγ₀ hγ₁)‖ ≤
      (2 * γ / (1 - γ)) * (∏ i ∈ Finset.Icc 1 (k - 1), (1 - (1 - γ) * β i)) *
        ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hapi : ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π (m + 1)) (qStar P r hγ₀ hγ₁)‖ ≤
      2 * γ * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (m + 1)‖ := by
    have hrhs_nn : 0 ≤ 2 * γ * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (m + 1)‖ :=
      mul_nonneg (mul_nonneg zero_le_two hγ₀) (norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦
      (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun a ↦ ?_
    have hnn : 0 ≤ qStar P r hγ₀ hγ₁ s a -
        bellmanQ P r γ (π (m + 1)) (qStar P r hγ₀ hγ₁) s a := by
      have hle := bellmanQ_le_optBellmanQ P r hγ₀ (π (m + 1)) (qStar P r hγ₀ hγ₁) s a
      rw [optBellmanQ_qStar] at hle
      linarith
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hdecomp : qStar P r hγ₀ hγ₁ s a -
          bellmanQ P r γ (π (m + 1)) (qStar P r hγ₀ hγ₁) s a =
        (optBellmanQ P r γ (qStar P r hγ₀ hγ₁) s a -
          optBellmanQ P r γ (dspiQbar P r hγ₀ hγ₁ β π (m + 1)) s a) +
        (bellmanQ P r γ (π (m + 1)) (dspiQbar P r hγ₀ hγ₁ β π (m + 1)) s a -
          bellmanQ P r γ (π (m + 1)) (qStar P r hγ₀ hγ₁) s a) := by
      rw [optBellmanQ_qStar, hdpi.2 m]; ring
    have h1 := (sub_apply_le_norm2 (optBellmanQ P r γ (qStar P r hγ₀ hγ₁))
      (optBellmanQ P r γ (dspiQbar P r hγ₀ hγ₁ β π (m + 1))) s a).trans
      (norm_optBellmanQ_sub_le P r hγ₀ _ _)
    have h2 := (sub_apply_le_norm2
      (bellmanQ P r γ (π (m + 1)) (dspiQbar P r hγ₀ hγ₁ β π (m + 1)))
      (bellmanQ P r γ (π (m + 1)) (qStar P r hγ₀ hγ₁)) s a).trans
      (norm_bellmanQ_sub_le P r hγ₀ (π (m + 1)) _ _)
    rw [norm_sub_rev (dspiQbar P r hγ₀ hγ₁ β π (m + 1))] at h2
    linarith
  have hdspi := isDSPIBellman_zero_of_isDPIBellman P r hdpi
  have hbar := dspi_barQ_gap P r (ν_max := 0) (fun _ ↦ ⟨le_rfl, le_rfl⟩) le_rfl hβ₀ hβ hdspi m
  simp only [mul_zero, zero_mul, add_zero] at hbar
  have hq1 : dspiQbar P r hγ₀ hγ₁ β π 1 = qFunc P r hγ₀ hγ₁ (π 0) := by
    ext s a; simp [dspiQbar_apply, hβ₀]
  rw [hq1] at hbar
  have hres0 : ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π 0)‖ ≤
      (1 - γ)⁻¹ * ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)‖ := by
    have hsplit : qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π 0) =
        (qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)) +
        (bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁) -
          bellmanQ P r γ (π 0) (qFunc P r hγ₀ hγ₁ (π 0))) := by
      rw [bellmanQ_qFunc]; ext s a; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have htri1 : ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π 0)‖ ≤
        ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)‖ +
          ‖bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁) -
            bellmanQ P r γ (π 0) (qFunc P r hγ₀ hγ₁ (π 0))‖ := by
      rw [congr_arg norm hsplit]
      exact norm_add_le _ _
    have hlip := norm_bellmanQ_sub_le P r hγ₀ (π 0) (qStar P r hγ₀ hγ₁) (qFunc P r hγ₀ hγ₁ (π 0))
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hm := mul_le_mul_of_nonneg_left
      (show (1 - γ) * ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π 0)‖ ≤
        ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)‖ by linarith)
      (inv_pos.mpr h1γ).le
    rwa [← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul] at hm
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 m, (1 - (1 - γ) * β i) :=
    Finset.prod_nonneg fun i _ ↦ by
      have : (1 - γ) * β i ≤ 1 * 1 :=
        mul_le_mul (by linarith) (hβ i).2 (hβ i).1.le zero_le_one
      linarith
  calc ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π (m + 1)) (qStar P r hγ₀ hγ₁)‖
      ≤ 2 * γ * ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (m + 1)‖ := hapi
    _ ≤ 2 * γ * ((∏ i ∈ Finset.Icc 1 m, (1 - (1 - γ) * β i)) *
          ‖qStar P r hγ₀ hγ₁ - qFunc P r hγ₀ hγ₁ (π 0)‖) :=
        mul_le_mul_of_nonneg_left hbar (mul_nonneg zero_le_two hγ₀)
    _ ≤ 2 * γ * ((∏ i ∈ Finset.Icc 1 m, (1 - (1 - γ) * β i)) *
          ((1 - γ)⁻¹ * ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres0 hprod_nn)
          (mul_nonneg zero_le_two hγ₀)
    _ = (2 * γ / (1 - γ)) * (∏ i ∈ Finset.Icc 1 m, (1 - (1 - γ) * β i)) *
          ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)‖ := by
        rw [div_eq_mul_inv]; ring

omit [Fintype S] [Fintype A] [Nonempty A] P r in
private lemma two_gamma_div_mul_pow_lt_one {γ β : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {k : ℕ} (hk : dpiKStar γ β ≤ k) :
    (2 * γ / (1 - γ)) * (1 - (1 - γ) * β) ^ (k - 1) < 1 := by
  have hk1 : 1 ≤ k := (dpiKStar_pos hγ₀ hγ₁ hβ₀).trans hk
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let u := (1 - γ) * β
  have hu_pos : 0 < u := mul_pos h1γ hβ₀
  have hu_le : u ≤ 1 - γ := (mul_le_mul_of_nonneg_left hβ₁ h1γ.le).trans_eq (mul_one _)
  have h1u_nn : 0 ≤ 1 - u := by linarith
  have hγ_le : γ ≤ 1 - u := by linarith
  have hpow_step : γ * (1 - u) ^ (k - 1) ≤ (1 - u) ^ k := by
    calc γ * (1 - u) ^ (k - 1)
        ≤ (1 - u) * (1 - u) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hγ_le (pow_nonneg h1u_nn _)
      _ = (1 - u) ^ (k - 1 + 1) := (pow_succ' (1 - u) (k - 1)).symm
      _ = (1 - u) ^ k := by rw [Nat.sub_add_cancel hk1]
  have hlt_exp : (1 - u) ^ k < Real.exp (- (u * (k : ℝ))) := by
    have hbase : 1 - u < Real.exp (- u) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')
      linarith
    calc (1 - u) ^ k
        < (Real.exp (- u)) ^ k := pow_lt_pow_left₀ hbase h1u_nn (by omega)
      _ = Real.exp ((k : ℝ) * (- u)) := (Real.exp_nat_mul (- u) k).symm
      _ = Real.exp (- (u * (k : ℝ))) := by ring_nf
  have hk_real : β⁻¹ * (1 - γ)⁻¹ * Real.log (2 * (1 - γ)⁻¹) ≤ (k : ℝ) :=
    Nat.le_ceil _ |>.trans (by exact_mod_cast hk)
  have hu_mul : Real.log (2 * (1 - γ)⁻¹) ≤ u * (k : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hk_real hu_pos.le
    have hsimp : u * (β⁻¹ * (1 - γ)⁻¹ * Real.log (2 * (1 - γ)⁻¹)) =
        Real.log (2 * (1 - γ)⁻¹) := by
      dsimp only [u]
      have hb : β ≠ 0 := hβ₀.ne'
      have hg : 1 - γ ≠ 0 := h1γ.ne'
      field_simp [hb, hg]
    linarith
  have hexp_le : Real.exp (- (u * (k : ℝ))) ≤ (1 - γ) / 2 := by
    calc Real.exp (- (u * (k : ℝ)))
        ≤ Real.exp (- Real.log (2 * (1 - γ)⁻¹)) := Real.exp_le_exp.mpr (by linarith)
      _ = (2 * (1 - γ)⁻¹)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (mul_pos zero_lt_two (inv_pos.mpr h1γ))]
      _ = (1 - γ) / 2 := by field_simp [h1γ.ne']
  have hdiv_pos : 0 < 2 / (1 - γ) := div_pos zero_lt_two h1γ
  calc (2 * γ / (1 - γ)) * (1 - u) ^ (k - 1)
      = (2 / (1 - γ)) * (γ * (1 - u) ^ (k - 1)) := by ring
    _ ≤ (2 / (1 - γ)) * (1 - u) ^ k := mul_le_mul_of_nonneg_left hpow_step hdiv_pos.le
    _ < (2 / (1 - γ)) * ((1 - γ) / 2) :=
        mul_lt_mul_of_pos_left (hlt_exp.trans_le hexp_le) hdiv_pos
    _ = 1 := by field_simp [h1γ.ne']

/-- Strict Bellman-residual decrease $\|Q^* - \mathcal{H}^{\pi_k}(Q^*)\|_\infty <
\|Q^* - \mathcal{H}^{\pi_0}(Q^*)\|_\infty$ for all $k \ge k^*$ when $\beta_0 = 1$,
$\beta_k = \beta_c \in (0, 1]$, and $\mathcal{H}^{\pi_0}(Q^*) \ne Q^*$. -/
theorem dpi_certificate_strict_decrease {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℕ → ℝ} {β_c : ℝ} (hβ₀ : β 0 = 1) (hβ_const : ∀ j ≥ 1, β j = β_c)
    (hβ_c : 0 < β_c ∧ β_c ≤ 1) {π : ℕ → S → PMF A}
    (hdpi : IsDPIBellman P r hγ₀ hγ₁ β π)
    (hnonopt : bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁) ≠ qStar P r hγ₀ hγ₁)
    {k : ℕ} (hk : dpiKStar γ β_c ≤ k) :
    ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π k) (qStar P r hγ₀ hγ₁)‖ <
      ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)‖ := by
  have hk1 : 1 ≤ k := (dpiKStar_pos hγ₀ hγ₁ hβ_c.1).trans hk
  have hβ_all : ∀ j, 0 < β j ∧ β j ≤ 1 := fun j ↦ by
    cases j with
    | zero => rw [hβ₀]; exact ⟨zero_lt_one, le_rfl⟩
    | succ m => rw [hβ_const (m + 1) (Nat.succ_pos m)]; exact hβ_c
  have hbnd := dpi_certificate_bound P r hβ₀ hβ_all hdpi hk1
  have hprod : ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (1 - γ) * β i) =
      (1 - (1 - γ) * β_c) ^ (k - 1) := by
    calc ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (1 - γ) * β i)
        = ∏ _i ∈ Finset.Icc 1 (k - 1), (1 - (1 - γ) * β_c) :=
            Finset.prod_congr rfl fun i hi ↦ by rw [hβ_const i (Finset.mem_Icc.mp hi).1]
      _ = (1 - (1 - γ) * β_c) ^ (k - 1) := by simp [Nat.card_Icc]
  rw [hprod] at hbnd
  have hpos : 0 < ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hnonopt.symm)
  have hlt1 := two_gamma_div_mul_pow_lt_one hγ₀ hγ₁ hβ_c.1 hβ_c.2 hk
  exact hbnd.trans_lt ((mul_lt_mul_of_pos_right hlt1 hpos).trans_eq (one_mul _))

/-- Every iterate $\pi_k$ with $k \ge k^*$ differs from a non-optimal initial deterministic policy
$\pi_0$ at some state $s'$. -/
theorem dpi_action_change_after_kStar {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℕ → ℝ} {β_c : ℝ} (hβ₀ : β 0 = 1) (hβ_const : ∀ j ≥ 1, β j = β_c)
    (hβ_c : 0 < β_c ∧ β_c ≤ 1) {π : ℕ → S → PMF A}
    (hdpi : IsDPIBellman P r hγ₀ hγ₁ β π)
    (hnonopt : bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁) ≠ qStar P r hγ₀ hγ₁)
    {k : ℕ} (hk : dpiKStar γ β_c ≤ k) :
    ∃ (s' : S) (a₀' : A), π 0 s' a₀' = 1 ∧ π k s' a₀' = 0 := by
  have hlt := dpi_certificate_strict_decrease P r hβ₀ hβ_const hβ_c hdpi hnonopt hk
  have hne_norm : ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁)‖ ≠
      ‖qStar P r hγ₀ hγ₁ - bellmanQ P r γ (π k) (qStar P r hγ₀ hγ₁)‖ := hlt.ne'
  have hex : ∃ (s : S) (a : A),
      qStar P r hγ₀ hγ₁ s a - bellmanQ P r γ (π 0) (qStar P r hγ₀ hγ₁) s a ≠
        qStar P r hγ₀ hγ₁ s a - bellmanQ P r γ (π k) (qStar P r hγ₀ hγ₁) s a := by
    by_contra hall
    push Not at hall
    apply hne_norm
    congr 1
    ext s a
    exact hall s a
  obtain ⟨s, a, hsa⟩ := hex
  exact dpi_certificate P r (hdpi.1 0) (hdpi.1 k) hsa

end CertificateAnalysis

/-! ### Finite Termination of Unrestarted and Epoch-Reset Dual-Averaged Policy Iteration -/

section FiniteTermination
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

private lemma optimal_of_forall_qStar_eq {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {σ : S → PMF A} (hdet : IsDeterministicPolicy σ)
    (hopt : ∀ (s : S) (a : A), σ s a = 1 → qStar P r hγ₀ hγ₁ s a = vStar P r hγ₀ hγ₁ s) :
    vFunc P r hγ₀ hγ₁ σ = vStar P r hγ₀ hγ₁ ∧ qFunc P r hγ₀ hγ₁ σ = qStar P r hγ₀ hγ₁ := by
  have hv : vFunc P r hγ₀ hγ₁ σ = vStar P r hγ₀ hγ₁ := by
    symm
    refine ProbabilityTheory.randPolicyValue_unique P r hγ₀ hγ₁ σ ?_
    ext s
    obtain ⟨a, ha⟩ := hdet s
    have ha1 : σ s a = 1 := by classical simp [ha, PMF.pure_apply]
    rw [ProbabilityTheory.randPolicyBellmanOp_apply, ha, sum_pure_mul]
    change qStar P r hγ₀ hγ₁ s a = vStar P r hγ₀ hγ₁ s
    exact hopt s a ha1
  exact ⟨hv, by ext s a; rw [qFunc_apply, qStar_apply, hv]⟩

/-- Whenever $\|Q^* - \bar{Q}_k\|_\infty < \Delta$ for a positive lower bound $\Delta$ on all
strictly suboptimal action gaps $V^*(s) - Q^*(s, a)$, the greedy deterministic policy $\pi_k$ is
exact optimal. -/
theorem dpi_optimal_of_barQ_gap_lt {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ j, 0 < β j ∧ β j ≤ 1)
    {π : ℕ → S → PMF A} (hdpi : IsDPIExplicit P r hγ₀ hγ₁ β π)
    {Δ : ℝ}
    (hgap : ∀ (s : S) (a : A), qStar P r hγ₀ hγ₁ s a < vStar P r hγ₀ hγ₁ s →
      Δ ≤ vStar P r hγ₀ hγ₁ s - qStar P r hγ₀ hγ₁ s a)
    {k : ℕ} (hk : 1 ≤ k)
    (hlt : ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π k‖ < Δ) :
    vFunc P r hγ₀ hγ₁ (π k) = vStar P r hγ₀ hγ₁ ∧
      qFunc P r hγ₀ hγ₁ (π k) = qStar P r hγ₀ hγ₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdspi_b := isDSPIBellman_zero_of_isDPIBellman P r (isDPIBellman_of_isDPIExplicit P r hdpi)
  have hbar_le : dspiQbar P r hγ₀ hγ₁ β π (m + 1) ≤ qStar P r hγ₀ hγ₁ :=
    (dspiQbar_le_qFunc_of_beta_zero P r le_rfl hβ₀ hβ ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ le_rfl⟩
      hdspi_b (Nat.succ_pos m)).trans (qFunc_le_qStar P r hγ₀ hγ₁ (π (m + 1)))
  refine optimal_of_forall_qStar_eq P r (hdpi.1 (m + 1)) fun s a ha1 ↦ ?_
  obtain ⟨d_s, hd_s⟩ := hdpi.1 (m + 1) s
  have hds_eq : a = d_s := by
    by_contra hne
    have h0 : π (m + 1) s a = 0 := by classical simp [hd_s, PMF.pure_apply, hne]
    rw [ha1] at h0
    exact one_ne_zero h0
  subst hds_eq
  by_contra hneq
  have hle_star : qStar P r hγ₀ hγ₁ s a ≤ vStar P r hγ₀ hγ₁ s := by
    rw [vStar_eq_sup'_qStar]
    exact Finset.le_sup' (qStar P r hγ₀ hγ₁ s) (Finset.mem_univ a)
  have hstrict : qStar P r hγ₀ hγ₁ s a < vStar P r hγ₀ hγ₁ s := lt_of_le_of_ne hle_star hneq
  have hΔ := hgap s a hstrict
  obtain ⟨a_opt, -, ha_opt⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (qStar P r hγ₀ hγ₁ s)
  have hv_eq : vStar P r hγ₀ hγ₁ s = qStar P r hγ₀ hγ₁ s a_opt := by
    rw [vStar_eq_sup'_qStar, ha_opt]
  have hgreed := hdpi.2 m s (PMF.pure a_opt)
  rw [hd_s, sum_pure_mul, sum_pure_mul] at hgreed
  have hbar_a := hbar_le s a
  have hdiff := sub_apply_le_norm2 (qStar P r hγ₀ hγ₁) (dspiQbar P r hγ₀ hγ₁ β π (m + 1)) s a_opt
  linarith

/-- Gap-dependent finite-termination complexity of unrestarted Dual-Averaged Policy Iteration in a
discounted MDP: for $\beta_0 = 1$, $\beta_k = \beta_c \in (0, 1]$ ($k \ge 1$), and suboptimality
gap $\Delta > 0$, every iterate with $k \ge 1 + \lceil \beta_c^{-1} (1 - \gamma)^{-1}
\log(2 (1 - \gamma)^{-1} \Delta^{-1}) \rceil$ is exact optimal. -/
theorem dpi_gap_termination {γ : ℝ} (hmdp : IsDiscountedMDP P r γ)
    {β : ℕ → ℝ} {β_c : ℝ} (hβ₀ : β 0 = 1) (hβ_const : ∀ j ≥ 1, β j = β_c)
    (hβ_c : 0 < β_c ∧ β_c ≤ 1) {π : ℕ → S → PMF A}
    (hdpi : IsDPIExplicit P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (s : S) (a : A),
      qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s a <
        vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s →
      Δ ≤ vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s -
        qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one s a)
    {k : ℕ}
    (hk : 1 + Nat.ceil (β_c⁻¹ * (1 - γ)⁻¹ * Real.log (2 * (1 - γ)⁻¹ * Δ⁻¹)) ≤ k) :
    vFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) =
        vStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one ∧
      qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π k) =
        qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one := by
  have hk1 : 1 ≤ k := by omega
  have hβ_all : ∀ j, 0 < β j ∧ β j ≤ 1 := fun j ↦ by
    cases j with
    | zero => rw [hβ₀]; exact ⟨zero_lt_one, le_rfl⟩
    | succ m => rw [hβ_const (m + 1) (Nat.succ_pos m)]; exact hβ_c
  refine dpi_optimal_of_barQ_gap_lt P r hβ₀ hβ_all hdpi hgap hk1 ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hdspi_b := isDSPIBellman_zero_of_isDPIBellman P r (isDPIBellman_of_isDPIExplicit P r hdpi)
  have hbar := dspi_barQ_gap P r (ν_max := 0) (fun _ ↦ ⟨le_rfl, le_rfl⟩) le_rfl hβ₀ hβ_all
    hdspi_b m
  simp only [mul_zero, zero_mul, add_zero] at hbar
  have hprod : ∏ j ∈ Finset.Icc 1 m, (1 - (1 - γ) * β j) = (1 - (1 - γ) * β_c) ^ m := by
    calc ∏ j ∈ Finset.Icc 1 m, (1 - (1 - γ) * β j)
        = ∏ _j ∈ Finset.Icc 1 m, (1 - (1 - γ) * β_c) :=
            Finset.prod_congr rfl fun j hj ↦ by rw [hβ_const j (Finset.mem_Icc.mp hj).1]
      _ = (1 - (1 - γ) * β_c) ^ m := by simp [Nat.card_Icc]
  have hq1 : dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π 1 =
      qFunc P r hmdp.gamma_nonneg hmdp.gamma_lt_one (π 0) := by
    ext s a; simp [dspiQbar_apply, hβ₀]
  rw [hprod, hq1] at hbar
  have h1γ : 0 < 1 - γ := sub_pos.mpr hmdp.gamma_lt_one
  have h1γ_inv : 0 < (1 - γ)⁻¹ := inv_pos.mpr h1γ
  let u := (1 - γ) * β_c
  have hu_pos : 0 < u := mul_pos h1γ hβ_c.1
  have h1u_nn : 0 ≤ 1 - u := by
    have : u ≤ 1 * 1 := mul_le_mul (by linarith [hmdp.gamma_nonneg]) hβ_c.2 hβ_c.1.le zero_le_one
    linarith
  have hq0_le := norm_qStar_sub_qFunc_le_inv P r hmdp (π 0)
  have hbar_inv : ‖qStar P r hmdp.gamma_nonneg hmdp.gamma_lt_one -
      dspiQbar P r hmdp.gamma_nonneg hmdp.gamma_lt_one β π (m + 1)‖ ≤
        (1 - u) ^ m * (1 - γ)⁻¹ :=
    hbar.trans (mul_le_mul_of_nonneg_left hq0_le (pow_nonneg h1u_nn m))
  by_cases hsmall : 2 * (1 - γ)⁻¹ * Δ⁻¹ ≤ 1
  · have hinv_le : (1 - γ)⁻¹ ≤ Δ / 2 := by
      have hm := mul_le_mul_of_nonneg_right hsmall hΔ.le
      rw [mul_assoc, inv_mul_cancel₀ hΔ.ne', mul_one, one_mul] at hm
      linarith
    have hpow_le : (1 - u) ^ m ≤ 1 := pow_le_one₀ h1u_nn (by linarith)
    have hle_half : (1 - u) ^ m * (1 - γ)⁻¹ ≤ Δ / 2 :=
      (mul_le_mul hpow_le hinv_le h1γ_inv.le zero_le_one).trans_eq (one_mul _)
    linarith
  · push Not at hsmall
    have hm_ceil : Nat.ceil (β_c⁻¹ * (1 - γ)⁻¹ * Real.log (2 * (1 - γ)⁻¹ * Δ⁻¹)) ≤ m := by omega
    have hm_real : β_c⁻¹ * (1 - γ)⁻¹ * Real.log (2 * (1 - γ)⁻¹ * Δ⁻¹) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)
    have hu_m : Real.log (2 * (1 - γ)⁻¹ * Δ⁻¹) ≤ u * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hm_real hu_pos.le
      have hsimp : u * (β_c⁻¹ * (1 - γ)⁻¹ * Real.log (2 * (1 - γ)⁻¹ * Δ⁻¹)) =
          Real.log (2 * (1 - γ)⁻¹ * Δ⁻¹) := by
        dsimp only [u]
        field_simp [hβ_c.1.ne', h1γ.ne']
      linarith
    have hpow_exp : (1 - u) ^ m ≤ Real.exp (- (u * (m : ℝ))) := by
      calc (1 - u) ^ m
          ≤ (Real.exp (- u)) ^ m :=
              pow_le_pow_left₀ h1u_nn (by linarith [Real.add_one_le_exp (- u)]) m
        _ = Real.exp ((m : ℝ) * (- u)) := (Real.exp_nat_mul (- u) m).symm
        _ = Real.exp (- (u * (m : ℝ))) := by ring_nf
    have hexp_le : Real.exp (- (u * (m : ℝ))) ≤ (1 - γ) * (Δ / 2) := by
      calc Real.exp (- (u * (m : ℝ)))
          ≤ Real.exp (- Real.log (2 * (1 - γ)⁻¹ * Δ⁻¹)) := Real.exp_le_exp.mpr (by linarith)
        _ = (2 * (1 - γ)⁻¹ * Δ⁻¹)⁻¹ := by
            rw [Real.exp_neg,
              Real.exp_log (mul_pos (mul_pos zero_lt_two h1γ_inv) (inv_pos.mpr hΔ))]
        _ = (1 - γ) * (Δ / 2) := by field_simp [h1γ.ne', hΔ.ne']
    have hprod_le : (1 - u) ^ m * (1 - γ)⁻¹ ≤ Δ / 2 := by
      calc (1 - u) ^ m * (1 - γ)⁻¹
          ≤ ((1 - γ) * (Δ / 2)) * (1 - γ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hpow_exp.trans hexp_le) h1γ_inv.le
        _ = Δ / 2 := by field_simp [h1γ.ne']
    linarith

/-- Unrestarted Dual-Averaged Policy Iteration terminates in finitely many iterations with an
exact optimal policy under any non-summable stepsize sequence $\beta_k \in (0, 1]$ with
$\beta_0 = 1$. -/
theorem dpi_eventually_optimal {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ j, 0 < β j ∧ β j ≤ 1) (hdiv : ¬ Summable β)
    {π : ℕ → S → PMF A} (hdpi : IsDPIExplicit P r hγ₀ hγ₁ β π) :
    ∃ K : ℕ, ∀ k ≥ K,
      vFunc P r hγ₀ hγ₁ (π k) = vStar P r hγ₀ hγ₁ ∧
        qFunc P r hγ₀ hγ₁ (π k) = qStar P r hγ₀ hγ₁ := by
  classical
  let subopt : Finset (S × A) :=
    Finset.univ.filter fun sa ↦ qStar P r hγ₀ hγ₁ sa.1 sa.2 < vStar P r hγ₀ hγ₁ sa.1
  by_cases hne : subopt.Nonempty
  · let Δ : ℝ := subopt.inf' hne fun sa ↦ vStar P r hγ₀ hγ₁ sa.1 - qStar P r hγ₀ hγ₁ sa.1 sa.2
    have hΔ_pos : 0 < Δ :=
      (Finset.lt_inf'_iff hne).mpr fun sa hsa ↦ sub_pos.mpr (Finset.mem_filter.mp hsa).2
    have hgap : ∀ (s : S) (a : A), qStar P r hγ₀ hγ₁ s a < vStar P r hγ₀ hγ₁ s →
        Δ ≤ vStar P r hγ₀ hγ₁ s - qStar P r hγ₀ hγ₁ s a := fun s a hsa ↦
      Finset.inf'_le (fun p ↦ vStar P r hγ₀ hγ₁ p.1 - qStar P r hγ₀ hγ₁ p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (s, a), hsa⟩)
    have hdspi_b :=
      isDSPIBellman_zero_of_isDPIBellman P r (isDPIBellman_of_isDPIExplicit P r hdpi)
    have hS_tend : Tendsto (fun k ↦ ∑ j ∈ Finset.Icc 1 k, β j) atTop atTop := by
      have hrange := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ (hβ j).1.le).mp hdiv
      have hshift := hrange.comp (tendsto_add_atTop_nat 1)
      have heq : (fun k ↦ ∑ j ∈ Finset.Icc 1 k, β j) =
          fun k ↦ (∑ j ∈ Finset.range (k + 1), β j) - β 0 := by
        ext k
        have h0 : ∑ j ∈ Finset.range (k + 1), β j = β 0 + ∑ j ∈ Finset.Icc 1 k, β j := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos k), add_assoc]
        linarith
      rw [heq]
      exact Filter.tendsto_atTop_add_const_right atTop (- β 0) hshift
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hexp : Tendsto
        (fun k ↦ Real.exp (- ((1 - γ) * ∑ j ∈ Finset.Icc 1 k, β j)) *
          ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π 1‖) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop h1γ hS_tend))).mul_const _
    have hbar_tend : Tendsto (fun k ↦ ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ β π (k + 1)‖)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hexp
      have hb := dspi_barQ_gap P r (ν_max := 0) (fun _ ↦ ⟨le_rfl, le_rfl⟩) le_rfl hβ₀ hβ hdspi_b k
      simp only [mul_zero, zero_mul, add_zero] at hb
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      calc ∏ j ∈ Finset.Icc 1 k, (1 - (1 - γ) * β j)
          ≤ ∏ j ∈ Finset.Icc 1 k, Real.exp (- ((1 - γ) * β j)) := by
              have hle : ∀ s : Finset ℕ,
                  ∏ j ∈ s, (1 - (1 - γ) * β j) ≤ ∏ j ∈ s, Real.exp (- ((1 - γ) * β j)) := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert j s hj ih =>
                  rw [Finset.prod_insert hj, Finset.prod_insert hj]
                  have hj0 : 0 ≤ 1 - (1 - γ) * β j := by
                    have : (1 - γ) * β j ≤ 1 * 1 :=
                      mul_le_mul (by linarith) (hβ j).2 (hβ j).1.le zero_le_one
                    linarith
                  have hj_exp : 1 - (1 - γ) * β j ≤ Real.exp (- ((1 - γ) * β j)) := by
                    linarith [Real.add_one_le_exp (- ((1 - γ) * β j))]
                  have hs0 : 0 ≤ ∏ i ∈ s, (1 - (1 - γ) * β i) := Finset.prod_nonneg fun i _ ↦ by
                    have : (1 - γ) * β i ≤ 1 * 1 :=
                      mul_le_mul (by linarith) (hβ i).2 (hβ i).1.le zero_le_one
                    linarith
                  exact mul_le_mul hj_exp ih hs0 (hj0.trans hj_exp)
              exact hle _
        _ = Real.exp (- ((1 - γ) * ∑ j ∈ Finset.Icc 1 k, β j)) := by
              rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hev := (tendsto_order.mp hbar_tend).2 Δ hΔ_pos
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K₀, hK₀⟩ := hev
    refine ⟨K₀ + 1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    exact dpi_optimal_of_barQ_gap_lt P r hβ₀ hβ hdpi hgap (Nat.succ_pos m) (hK₀ m (by omega))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun k _ ↦ optimal_of_forall_qStar_eq P r (hdpi.1 k) fun s a _ ↦ ?_⟩
    have hle : qStar P r hγ₀ hγ₁ s a ≤ vStar P r hγ₀ hγ₁ s := by
      rw [vStar_eq_sup'_qStar]
      exact Finset.le_sup' (qStar P r hγ₀ hγ₁ s) (Finset.mem_univ a)
    by_contra hneq
    have hmem : (s, a) ∈ subopt :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (s, a), lt_of_le_of_ne hle hneq⟩
    rw [hne] at hmem
    exact Finset.notMem_empty _ hmem

private lemma norm_vStar_sub_vFunc_le_of_action_gap {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {d : S → A} {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ s : S, vStar P r hγ₀ hγ₁ s - qStar P r hγ₀ hγ₁ s (d s) ≤ M) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (detPolicy d)‖ ≤ M / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hrhs_nn : 0 ≤ M / (1 - γ) := div_nonneg hM_nn h1γ.le
  have hw_le : ∀ s : S, vStar P r hγ₀ hγ₁ s - M / (1 - γ) ≤
      vFunc P r hγ₀ hγ₁ (detPolicy d) s := by
    intro s
    refine ProbabilityTheory.le_randPolicyValue_of_le_randPolicyBellmanOp
      P r hγ₀ hγ₁ (detPolicy d) (v := fun s' ↦ vStar P r hγ₀ hγ₁ s' - M / (1 - γ))
      (fun s' ↦ ?_) s
    rw [ProbabilityTheory.randPolicyBellmanOp_apply, detPolicy_apply, sum_pure_mul,
      ProbabilityTheory.bellmanActionVal_def]
    have hsum : ∑ s'' : S, (P s' (d s') s'').toReal * (vStar P r hγ₀ hγ₁ s'' - M / (1 - γ)) =
        (∑ s'' : S, (P s' (d s') s'').toReal * vStar P r hγ₀ hγ₁ s'') - M / (1 - γ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, sum_pmf_mul_const]
    rw [hsum]
    have hq : r s' (d s') + γ * ∑ s'' : S, (P s' (d s') s'').toReal * vStar P r hγ₀ hγ₁ s'' =
        qStar P r hγ₀ hγ₁ s' (d s') := by
      rw [qStar_apply, ProbabilityTheory.bellmanActionVal_def]
    have hident : M + γ * (M / (1 - γ)) = M / (1 - γ) := by
      field_simp [h1γ.ne']; ring
    linarith [hM s', hq, hident]
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (vFunc_le_vStar P r hγ₀ hγ₁ (detPolicy d) s))]
  linarith [hw_le s]

private lemma epoch_contraction_vFunc {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {π : ℕ → S → PMF A} (hdpi : IsDPIExplicit P r hγ₀ hγ₁ (epochResetBeta L β) π) (e : ℕ) :
    ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π ((e + 1) * L))‖ ≤
      (1 - (1 - γ) * β) ^ (L - 1) *
        (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (e * L))‖) := by
  have hβ_sched : ∀ k, 0 < epochResetBeta L β k ∧ epochResetBeta L β k ≤ 1 := fun k ↦ by
    rw [epochResetBeta_apply]
    split_ifs
    · exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨hβ₀, hβ₁⟩
  have hdspi_e := isDSPIExplicit_zero_of_isDPIExplicit P r hdpi
  have hdspi_b := isDSPIBellman_zero_of_isDPIBellman P r (isDPIBellman_of_isDPIExplicit P r hdpi)
  have hbar_step : ∀ j : ℕ, j < L →
      ‖qStar P r hγ₀ hγ₁ - dspiQbar P r hγ₀ hγ₁ (epochResetBeta L β) π (e * L + j + 1)‖ ≤
        (1 - (1 - γ) * β) ^ j *
          (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (e * L))‖) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      have hq : dspiQbar P r hγ₀ hγ₁ (epochResetBeta L β) π (e * L + 1) =
          qFunc P r hγ₀ hγ₁ (π (e * L)) := by
        ext s a; simp [dspiQbar_apply]
      rw [hq]
      exact norm_qStar_sub_qFunc_le P r hγ₀ hγ₁ (π (e * L))
    | succ j ih =>
      have hj_lt : j < L := Nat.lt_of_succ_lt hj
      have hrec := dspi_contraction_recursion P r (ν_max := 0) (fun _ ↦ ⟨le_rfl, le_rfl⟩) le_rfl
        (epochResetBeta_zero L β) hβ_sched hdspi_b
        (show 1 ≤ e * L + (j + 1) by omega)
      simp only [mul_zero, add_zero] at hrec
      have hmod : (e * L + (j + 1)) % L ≠ 0 := by
        rw [mul_comm e L, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        omega
      have hβ_eq : epochResetBeta L β (e * L + (j + 1)) = β := by
        rw [epochResetBeta_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hmod
      rw [hβ_eq] at hrec
      have hcoeff : 0 ≤ 1 - (1 - γ) * β := by
        have : (1 - γ) * β ≤ 1 * 1 := mul_le_mul (by linarith) hβ₁ hβ₀.le zero_le_one
        linarith
      calc ‖qStar P r hγ₀ hγ₁ -
              dspiQbar P r hγ₀ hγ₁ (epochResetBeta L β) π (e * L + (j + 1) + 1)‖
          ≤ (1 - (1 - γ) * β) * ‖qStar P r hγ₀ hγ₁ -
              dspiQbar P r hγ₀ hγ₁ (epochResetBeta L β) π (e * L + (j + 1))‖ := hrec
        _ ≤ (1 - (1 - γ) * β) * ((1 - (1 - γ) * β) ^ j *
              (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (e * L))‖)) :=
            mul_le_mul_of_nonneg_left (ih hj_lt) hcoeff
        _ = (1 - (1 - γ) * β) ^ (j + 1) *
              (γ * ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (e * L))‖) := by
            rw [pow_succ']; ring
  have htr := dspi_translation_vFunc P r (ν_max := 0) (fun _ ↦ ⟨le_rfl, le_rfl⟩) le_rfl
    (epochResetBeta_zero L β) hβ_sched hdspi_e (e * L + (L - 1))
  simp only [mul_zero, add_zero] at htr
  have hidx : e * L + (L - 1) + 1 = (e + 1) * L := by
    rw [add_assoc, Nat.sub_add_cancel hL, add_one_mul, add_comm]
  rw [hidx] at htr
  have hb := hbar_step (L - 1) (Nat.sub_lt hL zero_lt_one)
  rw [hidx] at hb
  exact htr.trans hb

/-- Strongly polynomial finite termination of Epoch-Reset Dual-Averaged Policy Iteration:
for any $\beta \in (0, 1]$, resetting $\beta_k = 1$ every $k^* = \lceil \beta^{-1}
(1 - \gamma)^{-1} \log(2 (1 - \gamma)^{-1}) \rceil$ iterations guarantees an exact optimal policy
after at most $|S| (|A| - 1) k^*$ iterations. -/
theorem epochResetDPI_strong_polynomial {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {π : ℕ → S → PMF A}
    (hdpi : IsDPIExplicit P r hγ₀ hγ₁ (epochResetBeta (dpiKStar γ β) β) π)
    {k : ℕ} (hk : Fintype.card S * (Fintype.card A - 1) * dpiKStar γ β ≤ k) :
    vFunc P r hγ₀ hγ₁ (π k) = vStar P r hγ₀ hγ₁ ∧
      qFunc P r hγ₀ hγ₁ (π k) = qStar P r hγ₀ hγ₁ := by
  by_cases hS : IsEmpty S
  · refine ⟨?_, ?_⟩
    · ext s; exact IsEmpty.elim hS s
    · ext s a; exact IsEmpty.elim hS s
  · rw [not_isEmpty_iff] at hS
    let L := dpiKStar γ β
    have hL : 1 ≤ L := dpiKStar_pos hγ₀ hγ₁ hβ₀
    let E := Fintype.card S * (Fintype.card A - 1)
    have hβ_sched : ∀ n, 0 < epochResetBeta L β n ∧ epochResetBeta L β n ≤ 1 := fun n ↦ by
      rw [epochResetBeta_apply]; split_ifs
      · exact ⟨zero_lt_one, le_rfl⟩
      · exact ⟨hβ₀, hβ₁⟩
    have hdspi_e := isDSPIExplicit_zero_of_isDPIExplicit P r hdpi
    have hv_mono : Monotone (fun n ↦ vFunc P r hγ₀ hγ₁ (π n)) :=
      dspi_vFunc_monotone P r le_rfl hβ_sched ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ le_rfl⟩ hdspi_e
    have hv_E : vFunc P r hγ₀ hγ₁ (π (E * L)) = vStar P r hγ₀ hγ₁ := by
      by_contra hne_E
      have hne_all : ∀ e ≤ E, vFunc P r hγ₀ hγ₁ (π (e * L)) ≠ vStar P r hγ₀ hγ₁ :=
        fun e he heq ↦ hne_E (le_antisymm (vFunc_le_vStar P r hγ₀ hγ₁ _)
          (heq ▸ hv_mono (Nat.mul_le_mul_right L he)))
      classical
      let suboptPairs : Finset (S × A) :=
        Finset.univ.filter fun sa ↦ qStar P r hγ₀ hγ₁ sa.1 sa.2 < vStar P r hγ₀ hγ₁ sa.1
      have hcard_sub : suboptPairs.card ≤ E := by
        have hsub_eq : suboptPairs = Finset.univ.biUnion fun s : S ↦
            (Finset.univ.filter fun a : A ↦
              qStar P r hγ₀ hγ₁ s a < vStar P r hγ₀ hγ₁ s).image (fun a ↦ (s, a)) := by
          ext ⟨s, a⟩; simp [suboptPairs]
        rw [hsub_eq]
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ s : S, ((Finset.univ.filter fun a : A ↦
                qStar P r hγ₀ hγ₁ s a < vStar P r hγ₀ hγ₁ s).image (fun a ↦ (s, a))).card
            ≤ ∑ _s : S, (Fintype.card A - 1) := Finset.sum_le_sum fun s _ ↦ by
                refine Finset.card_image_le.trans ?_
                obtain ⟨a_opt, -, ha_opt⟩ :=
                  Finset.exists_mem_eq_sup' Finset.univ_nonempty (qStar P r hγ₀ hγ₁ s)
                have hnot : a_opt ∉ Finset.univ.filter
                    (fun a : A ↦ qStar P r hγ₀ hγ₁ s a < vStar P r hγ₀ hγ₁ s) := by
                  rw [Finset.mem_filter, not_and_or]
                  right
                  rw [vStar_eq_sup'_qStar, ha_opt]
                  exact lt_irrefl _
                have hlt := Finset.card_le_card (Finset.subset_univ (insert a_opt
                  (Finset.univ.filter fun a : A ↦ qStar P r hγ₀ hγ₁ s a < vStar P r hγ₀ hγ₁ s)))
                rw [Finset.card_insert_of_notMem hnot, Finset.card_univ] at hlt
                omega
          _ = E := by simp [E]
      have helim : ∀ e : Fin (E + 1), ∃ sa ∈ suboptPairs,
          π (e.1 * L) sa.1 = PMF.pure sa.2 ∧
            ∀ m ≥ (e.1 + 1) * L, π m sa.1 ≠ PMF.pure sa.2 := fun e ↦ by
        let d_e : S → A := fun s ↦ (hdpi.1 (e.1 * L) s).choose
        have hd_e : π (e.1 * L) = detPolicy d_e := by
          ext s : 1; exact (hdpi.1 (e.1 * L) s).choose_spec
        obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun s : S ↦ vStar P r hγ₀ hγ₁ s - qStar P r hγ₀ hγ₁ s (d_e s))
        let M := vStar P r hγ₀ hγ₁ s₀ - qStar P r hγ₀ hγ₁ s₀ (d_e s₀)
        have hM_ub : ∀ s : S, vStar P r hγ₀ hγ₁ s - qStar P r hγ₀ hγ₁ s (d_e s) ≤ M := fun s ↦ by
          dsimp only [M]; rw [← hs₀]
          exact Finset.le_sup' (fun s' ↦ vStar P r hγ₀ hγ₁ s' - qStar P r hγ₀ hγ₁ s' (d_e s'))
            (Finset.mem_univ s)
        have hM_pos : 0 < M := by
          by_contra hle0
          push Not at hle0
          apply hne_all e.1 (Nat.le_of_lt_succ e.2)
          refine (optimal_of_forall_qStar_eq P r (hdpi.1 (e.1 * L)) fun s a ha1 ↦ ?_).1
          have ha_eq : a = d_e s := by
            by_contra hne
            have h0 : π (e.1 * L) s a = 0 := by simp [hd_e, detPolicy_apply, PMF.pure_apply, hne]
            rw [ha1] at h0
            exact one_ne_zero h0
          rw [ha_eq]
          have hle_star : qStar P r hγ₀ hγ₁ s (d_e s) ≤ vStar P r hγ₀ hγ₁ s := by
            rw [vStar_eq_sup'_qStar]
            exact Finset.le_sup' (qStar P r hγ₀ hγ₁ s) (Finset.mem_univ _)
          linarith [hM_ub s]
        have hmem : (s₀, d_e s₀) ∈ suboptPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [M] at hM_pos; linarith⟩
        have hv_init : ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π (e.1 * L))‖ ≤ M / (1 - γ) := by
          rw [hd_e]
          exact norm_vStar_sub_vFunc_le_of_action_gap P r hM_pos.le hM_ub
        have hepoch := epoch_contraction_vFunc P r hL hβ₀ hβ₁ hdpi e.1
        have hlt_fac := two_gamma_div_mul_pow_lt_one hγ₀ hγ₁ hβ₀ hβ₁ (le_refl L)
        have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
        have hv_next_lt : ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π ((e.1 + 1) * L))‖ < M := by
          have h1 : ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π ((e.1 + 1) * L))‖ ≤
              ((γ / (1 - γ)) * (1 - (1 - γ) * β) ^ (L - 1)) * M := by
            have hpow_nn : 0 ≤ (1 - (1 - γ) * β) ^ (L - 1) :=
              pow_nonneg (by
                have : (1 - γ) * β ≤ 1 * 1 := mul_le_mul (by linarith) hβ₁ hβ₀.le zero_le_one
                linarith) _
            calc ‖vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π ((e.1 + 1) * L))‖
                ≤ (1 - (1 - γ) * β) ^ (L - 1) * (γ * (M / (1 - γ))) :=
                    hepoch.trans (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hv_init hγ₀) hpow_nn)
              _ = ((γ / (1 - γ)) * (1 - (1 - γ) * β) ^ (L - 1)) * M := by ring
          have h2 : (γ / (1 - γ)) * (1 - (1 - γ) * β) ^ (L - 1) < 1 := by
            have hnn : 0 ≤ (γ / (1 - γ)) * (1 - (1 - γ) * β) ^ (L - 1) := by
              have : 0 ≤ 1 - (1 - γ) * β := by
                have : (1 - γ) * β ≤ 1 * 1 := mul_le_mul (by linarith) hβ₁ hβ₀.le zero_le_one
                linarith
              exact mul_nonneg (div_nonneg hγ₀ h1γ.le) (pow_nonneg this _)
            have htwo : 2 * ((γ / (1 - γ)) * (1 - (1 - γ) * β) ^ (L - 1)) =
                (2 * γ / (1 - γ)) * (1 - (1 - γ) * β) ^ (L - 1) := by ring
            linarith
          exact h1.trans_lt ((mul_lt_mul_of_pos_right h2 hM_pos).trans_eq (one_mul M))
        refine ⟨(s₀, d_e s₀), hmem, by rw [hd_e, detPolicy_apply], fun m hm hpure ↦ ?_⟩
        have hv_m_ge : vFunc P r hγ₀ hγ₁ (π ((e.1 + 1) * L)) s₀ ≤ vFunc P r hγ₀ hγ₁ (π m) s₀ :=
          hv_mono hm s₀
        have hv_gap_lt : vStar P r hγ₀ hγ₁ s₀ - vFunc P r hγ₀ hγ₁ (π ((e.1 + 1) * L)) s₀ < M := by
          have hle_n := (le_abs_self _).trans
            (by simpa [Pi.sub_apply, Real.norm_eq_abs] using
              norm_le_pi_norm (vStar P r hγ₀ hγ₁ - vFunc P r hγ₀ hγ₁ (π ((e.1 + 1) * L))) s₀)
          exact hle_n.trans_lt hv_next_lt
        have hv_m_eq : vFunc P r hγ₀ hγ₁ (π m) s₀ = qFunc P r hγ₀ hγ₁ (π m) s₀ (d_e s₀) := by
          rw [vFunc_eq_sum_qFunc, hpure, sum_pure_mul]
        have hq_le := qFunc_le_qStar P r hγ₀ hγ₁ (π m) s₀ (d_e s₀)
        dsimp only [M] at hv_gap_lt
        linarith
      let φ : Fin (E + 1) → S × A := fun e ↦ (helim e).choose
      have hφ_mem : ∀ e, φ e ∈ suboptPairs := fun e ↦ (helim e).choose_spec.1
      have hφ_inj : Function.Injective φ := by
        intro e₁ e₂ heq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hm : (e₁.1 + 1) * L ≤ e₂.1 * L := Nat.mul_le_mul_right L hlt
          have h1 := (helim e₁).choose_spec.2.2 (e₂.1 * L) hm
          have h2 := (helim e₂).choose_spec.2.1
          change π (e₂.1 * L) (φ e₁).1 ≠ PMF.pure (φ e₁).2 at h1
          change π (e₂.1 * L) (φ e₂).1 = PMF.pure (φ e₂).2 at h2
          rw [heq] at h1
          exact h1 h2
        · have hm : (e₂.1 + 1) * L ≤ e₁.1 * L := Nat.mul_le_mul_right L hgt
          have h1 := (helim e₂).choose_spec.2.2 (e₁.1 * L) hm
          have h2 := (helim e₁).choose_spec.2.1
          change π (e₁.1 * L) (φ e₂).1 ≠ PMF.pure (φ e₂).2 at h1
          change π (e₁.1 * L) (φ e₁).1 = PMF.pure (φ e₁).2 at h2
          rw [← heq] at h1
          exact h1 h2
      have himg_sub : Finset.univ.image φ ⊆ suboptPairs := by
        intro sa hsa
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hsa
        exact hφ_mem e
      have hcard_img : (Finset.univ.image φ).card = E + 1 := by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
      have hle_card := (Finset.card_le_card himg_sub).trans hcard_sub
      omega
    have hv_k : vFunc P r hγ₀ hγ₁ (π k) = vStar P r hγ₀ hγ₁ :=
      le_antisymm (vFunc_le_vStar P r hγ₀ hγ₁ (π k)) (hv_E ▸ hv_mono hk)
    exact ⟨hv_k, by ext s a; rw [qFunc_apply, qStar_apply, hv_k]⟩

/-- Strongly polynomial finite termination of classical deterministic greedy Policy Iteration
($\beta_k \equiv 1$, requiring no epoch resets): an exact optimal policy is reached in at most
$|S| (|A| - 1) \lceil (1 - \gamma)^{-1} \log(2 (1 - \gamma)^{-1}) \rceil$ iterations. -/
theorem pi_strong_polynomial {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {π : ℕ → S → PMF A} (hdpi : IsDPIExplicit P r hγ₀ hγ₁ (fun _ ↦ 1) π)
    {k : ℕ} (hk : Fintype.card S * (Fintype.card A - 1) * dpiKStar γ 1 ≤ k) :
    vFunc P r hγ₀ hγ₁ (π k) = vStar P r hγ₀ hγ₁ ∧
      qFunc P r hγ₀ hγ₁ (π k) = qStar P r hγ₀ hγ₁ := by
  have heq : epochResetBeta (dpiKStar γ 1) 1 = fun _ ↦ 1 := by
    ext n; exact epochResetBeta_one_right _ n
  rw [← heq] at hdpi
  exact epochResetDPI_strong_polynomial P r zero_lt_one le_rfl hdpi hk

end FiniteTermination

end Papers.arxiv_2605_10671
end
end
