module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Martin and Giuseppe Belgioioso, "Learning to accelerate Krasnosel'skii-Mann fixed-point
iterations with guarantees", arXiv:2601.07665 (v1), https://arxiv.org/abs/2601.07665. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalSplitting.PerturbedKM
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Problem Formulation: Parametric Nonexpansive Fixed-Point Problems and Dynamic Iterations

This module formalizes Section 1.1 (Notation and Preliminaries) and Section 2 (Problem Formulation)
of Andrea Martin and Giuseppe Belgioioso, *Learning to accelerate Krasnosel'skii–Mann fixed-point
iterations with guarantees* (`arXiv:2601.07665v2`):

- **Sequence spaces, shift operator, and resolvents** (Section 1.1, lines 73–76):
  the forward time-shift operator `shiftSeq` ($z\bm{x} = (x^1, x^2, \dots)$), the $\ell_1$
  summability predicate `IsSummableSeq` ($\bm{v} \in \ell_1^n$), the $\ell_1$ sequence norm
  `l1SeqNorm` ($\|\bm{v}\|_1 = \sum_{t=0}^\infty \|v^t\|$), and the reflected resolvent
  `reflectedResolvent` ($R_A = 2 J_A - \mathrm{Id}$) alongside canonical upstream notions
  (`MonotoneOperator.resolvent`, `MonotoneOperator.IsMaximalMonotone`, `IsCocoercive`,
  `TauCeti.fenchelConjugate`, `VariationalAnalysis.convexNormalCone`).
- **Parametric fixed-point problems and Standing Assumption 1** (Section 2):
  `IsParametricNonexpansive`, together with nonexpansiveness bounds and closedness and convexity of
  the fixed-point set $\mathrm{fix}_{T_\theta}$.
- **Failure of Banach–Picard iteration for general nonexpansive operators** (Section 2, Footnote 1):
  `banachPicardIter` and `banachPicardIter_neg_id_not_convergent` for $T_\theta = -\mathrm{Id}$
  with $x^0 \neq 0$.
- **Dynamic time-varying iterations, Krasnosel'skii–Mann, and Halpern recursions** (Section 2):
  `UpdateRule`, `IsCausalUpdateRule`, `GeneratesTrajectory`, `causalTrajectory`,
  `IsCausalUpdateRule.existsUnique_trajectory`, `kmUpdateRule`, `kmTrajectory`,
  `halpernUpdateRule`, and `halpernTrajectory`.
- **Asymptotic regularity, convergence, and optimal iteration design** (Section 2, Definition 1):
  `IsAsymptoticallyRegularSeq`, `IsConvergentToFixSeq`, `IsAsymptoticallyRegularRule`,
  `IsConvergentRule`, `IsFeasibleIterationRule`, `isFeasibleIterationRule_kmUpdateRule`,
  `residualMetaLoss`, `expectedMetaLoss`, and `expectedResidualMetaLoss`.

## Main declarations

- `shiftSeq`, `IsSummableSeq`, `l1SeqNorm`, `reflectedResolvent`,
  `lipschitzWith_one_reflectedResolvent`
- `IsParametricNonexpansive`, `IsParametricNonexpansive.isClosed_fixedPoints`,
  `IsParametricNonexpansive.convex_fixedPoints`
- `banachPicardIter`, `isParametricNonexpansive_neg_id`,
  `banachPicardIter_neg_id_not_convergent`
- `UpdateRule`, `IsCausalUpdateRule`, `GeneratesTrajectory`, `causalTrajectory`,
  `IsCausalUpdateRule.existsUnique_trajectory`, `kmUpdateRule`, `kmTrajectory`,
  `halpernUpdateRule`, `halpernTrajectory`
- `IsAsymptoticallyRegularSeq`, `IsConvergentToFixSeq`, `IsAsymptoticallyRegularRule`,
  `IsConvergentRule`, `IsFeasibleIterationRule`, `isFeasibleIterationRule_kmUpdateRule`,
  `residualMetaLoss`, `expectedMetaLoss`, `expectedResidualMetaLoss`

## Source correspondence

Read against `main.tex` (`arXiv:2601.07665v2`):

- Section 1.1 (lines 73–76, sequence space $\ell^n$, shift $z\bm{x}$, $\ell_1^n$, resolvents):
  `shiftSeq`, `IsSummableSeq`, `l1SeqNorm`, `reflectedResolvent`,
  `lipschitzWith_one_reflectedResolvent`.
- Section 2 (`\label{eq:parametric-fixed-point-problem}`, Footnote 1, Footnote 2):
  `IsParametricNonexpansive`, `IsParametricNonexpansive.norm_sub_le`,
  `IsParametricNonexpansive.isClosed_fixedPoints`, `IsParametricNonexpansive.convex_fixedPoints`,
  `banachPicardIter`, `banachPicardIter_neg_id_not_convergent`.
- Section 2 (`\label{eq:dynamic-iteration}`, line 109 Halpern):
  `UpdateRule`, `IsCausalUpdateRule`, `GeneratesTrajectory`, `causalTrajectory`,
  `IsCausalUpdateRule.existsUnique_trajectory`, `kmUpdateRule`, `kmTrajectory`,
  `halpernUpdateRule`, `halpernTrajectory`.
- Section 2, Definition 1 and
  `\label{eq:optimal-iteration-design-problem}` / `\label{eq:meta_loss}`:
  `IsAsymptoticallyRegularSeq`, `IsConvergentToFixSeq`, `IsAsymptoticallyRegularRule`,
  `IsConvergentRule`, `IsFeasibleIterationRule`, `isFeasibleIterationRule_kmUpdateRule`,
  `residualMetaLoss`, `expectedMetaLoss`, `expectedResidualMetaLoss`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2601_07665

/-! ### Section 1.1: Sequence Spaces, Forward Time-Shift, and $\ell_1$ Summable Sequences -/

section SequenceSpace

variable {E : Type*}

/-- The one-step forward time-shift operator $z\bm{x} = (x^1, x^2, \dots)$ on sequences
$\bm{x} : \mathbb{N} \to E$. -/
def shiftSeq (x : ℕ → E) : ℕ → E :=
  fun t ↦ x (t + 1)

/-- Definitional formula for `shiftSeq`. -/
theorem shiftSeq_def (x : ℕ → E) :
    shiftSeq x = fun t ↦ x (t + 1) := by
  unfold shiftSeq
  rfl

@[simp, grind =]
theorem shiftSeq_apply (x : ℕ → E) (t : ℕ) :
    shiftSeq x t = x (t + 1) := by
  unfold shiftSeq
  rfl

end SequenceSpace

section SummableSequences

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A vector sequence $\bm{v} : \mathbb{N} \to E$ belongs to the summable space $\ell_1$ if
$\sum_{t=0}^\infty \|v^t\| < \infty$. -/
def IsSummableSeq (v : ℕ → E) : Prop :=
  Summable (fun t ↦ ‖v t‖)

/-- Definitional unfolding of `IsSummableSeq`. -/
theorem isSummableSeq_def (v : ℕ → E) :
    IsSummableSeq v = Summable (fun t ↦ ‖v t‖) := by
  unfold IsSummableSeq
  rfl

@[simp, grind =]
theorem isSummableSeq_iff {v : ℕ → E} :
    IsSummableSeq v ↔ Summable (fun t ↦ ‖v t‖) :=
  Iff.rfl

/-- The zero sequence belongs to $\ell_1$. -/
theorem isSummableSeq_zero :
    IsSummableSeq (0 : ℕ → E) := by
  simp [IsSummableSeq]

/-- Comparison test for `IsSummableSeq`. -/
theorem IsSummableSeq.of_norm_le {v : ℕ → E} {g : ℕ → ℝ} (hg : Summable g)
    (hle : ∀ t, ‖v t‖ ≤ g t) :
    IsSummableSeq v :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hg

/-- Closure of $\ell_1$ vector sequences under pointwise addition. -/
theorem IsSummableSeq.add {u v : ℕ → E} (hu : IsSummableSeq u) (hv : IsSummableSeq v) :
    IsSummableSeq (u + v) :=
  IsSummableSeq.of_norm_le (Summable.add hu hv) fun t ↦ norm_add_le (u t) (v t)

/-- Closure of $\ell_1$ vector sequences under negation. -/
theorem IsSummableSeq.neg {v : ℕ → E} (hv : IsSummableSeq v) :
    IsSummableSeq (-v) := by
  simpa [IsSummableSeq] using hv

/-- Closure of $\ell_1$ vector sequences under subtraction. -/
theorem IsSummableSeq.sub {u v : ℕ → E} (hu : IsSummableSeq u) (hv : IsSummableSeq v) :
    IsSummableSeq (u - v) :=
  IsSummableSeq.of_norm_le (Summable.add hu hv) fun t ↦ norm_sub_le (u t) (v t)

/-- Every $\ell_1$ sequence has norms converging to zero as $t \to \infty$. -/
theorem IsSummableSeq.tendsto_norm_atTop_zero {v : ℕ → E} (hv : IsSummableSeq v) :
    Tendsto (fun t ↦ ‖v t‖) atTop (𝓝 0) :=
  Summable.tendsto_atTop_zero hv

/-- Every $\ell_1$ sequence in a normed group converges to zero as $t \to \infty$. -/
theorem IsSummableSeq.tendsto_atTop_zero {F : Type*} [NormedAddCommGroup F] {v : ℕ → F}
    (hv : IsSummableSeq v) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr hv.tendsto_norm_atTop_zero

/-- The $\ell_1$ norm $\|\bm{v}\|_1 = \sum_{t=0}^\infty \|v^t\|$ of a sequence
$\bm{v} : \mathbb{N} \to E$. -/
noncomputable def l1SeqNorm (v : ℕ → E) : ℝ :=
  ∑' t : ℕ, ‖v t‖

/-- Definitional formula for `l1SeqNorm`. -/
theorem l1SeqNorm_def (v : ℕ → E) :
    l1SeqNorm v = ∑' t : ℕ, ‖v t‖ := by
  unfold l1SeqNorm
  rfl

/-- Nonnegativity of `l1SeqNorm`. -/
theorem l1SeqNorm_nonneg (v : ℕ → E) :
    0 ≤ l1SeqNorm v :=
  tsum_nonneg fun _ ↦ norm_nonneg _

@[simp, grind =]
theorem l1SeqNorm_zero :
    l1SeqNorm (0 : ℕ → E) = 0 := by
  simp [l1SeqNorm]

/-- Every term of a summable sequence is bounded in norm by its $\ell_1$ sequence norm. -/
theorem IsSummableSeq.norm_le_l1SeqNorm {v : ℕ → E} (hv : IsSummableSeq v) (t : ℕ) :
    ‖v t‖ ≤ l1SeqNorm v :=
  hv.le_tsum t fun _ _ ↦ norm_nonneg _

/-- Any finite partial sum of norms of a summable sequence is bounded by its $\ell_1$ norm. -/
theorem IsSummableSeq.sum_range_norm_le_l1SeqNorm {v : ℕ → E} (hv : IsSummableSeq v) (N : ℕ) :
    ∑ t ∈ Finset.range N, ‖v t‖ ≤ l1SeqNorm v :=
  hv.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _

/-- Triangle inequality for `l1SeqNorm` on $\ell_1$ sequences. -/
theorem IsSummableSeq.l1SeqNorm_add_le {u v : ℕ → E} (hu : IsSummableSeq u)
    (hv : IsSummableSeq v) :
    l1SeqNorm (u + v) ≤ l1SeqNorm u + l1SeqNorm v := by
  rw [l1SeqNorm_def, l1SeqNorm_def, l1SeqNorm_def, ← hu.tsum_add hv]
  exact (hu.add hv).tsum_le_tsum (fun t ↦ norm_add_le (u t) (v t)) (Summable.add hu hv)

/-- Upper bound on `l1SeqNorm` from a summable dominating sequence. -/
theorem l1SeqNorm_le_tsum_of_norm_le {v : ℕ → E} {g : ℕ → ℝ} (hg : Summable g)
    (hle : ∀ t, ‖v t‖ ≤ g t) :
    l1SeqNorm v ≤ ∑' t : ℕ, g t :=
  (IsSummableSeq.of_norm_le hg hle).tsum_le_tsum hle hg

end SummableSequences

section SummableScalarMul

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closure of $\ell_1$ vector sequences under scalar multiplication. -/
theorem IsSummableSeq.smul {v : ℕ → E} (hv : IsSummableSeq v) (c : ℝ) :
    IsSummableSeq (fun t ↦ c • v t) := by
  refine IsSummableSeq.of_norm_le (hv.mul_left |c|) fun t ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]

/-- Absolute homogeneity of `l1SeqNorm` under real scalar multiplication. -/
theorem l1SeqNorm_smul (c : ℝ) (v : ℕ → E) :
    l1SeqNorm (fun t ↦ c • v t) = |c| * l1SeqNorm v := by
  simp_rw [l1SeqNorm_def, norm_smul, Real.norm_eq_abs, tsum_mul_left]

end SummableScalarMul

section ResolventAndReflected

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The reflected resolvent $R_{\gamma A} = 2 J_{\gamma A} - \mathrm{Id}$ of a set-valued
operator $A : H \to \mathcal{P}(H)$ at stepsize $\gamma \in \mathbb{R}$ (Section 1.1, line 76;
unscaled case $\gamma = 1$ gives $R_A = 2 J_A - \mathrm{Id}$). -/
noncomputable def reflectedResolvent (A : H → Set H) (γ : ℝ) (x : H) : H :=
  (2 : ℝ) • MonotoneOperator.resolvent A γ x - x

/-- Definitional formula for `reflectedResolvent`. -/
theorem reflectedResolvent_def (A : H → Set H) (γ : ℝ) (x : H) :
    reflectedResolvent A γ x = (2 : ℝ) • MonotoneOperator.resolvent A γ x - x := by
  unfold reflectedResolvent
  rfl

@[simp, grind =]
theorem reflectedResolvent_apply (A : H → Set H) (γ : ℝ) (x : H) :
    reflectedResolvent A γ x = (2 : ℝ) • MonotoneOperator.resolvent A γ x - x := by
  unfold reflectedResolvent
  rfl

/-- For any maximally monotone operator $A$ on a real Hilbert space and $\gamma > 0$, the reflected
resolvent $R_{\gamma A} = 2 J_{\gamma A} - \mathrm{Id}$ is nonexpansive ($1$-Lipschitz). -/
theorem lipschitzWith_one_reflectedResolvent [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    LipschitzWith 1 (reflectedResolvent A γ) := by
  rw [show reflectedResolvent A γ = fun x ↦ (2 : ℝ) • MonotoneOperator.resolvent A γ x - x from
    funext (reflectedResolvent_apply A γ)]
  exact isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
    (hA.isFirmlyNonexpansive_resolvent hγ)

end ResolventAndReflected

/-! ### Section 2: Parametric Fixed-Point Problems and Standing Assumption 1 -/

section ParametricProblem

variable {Θ E : Type*} [PseudoMetricSpace E]

/-- **Standing Assumption 1**: for every parameter
$\theta \in \Theta$, the fixed-point set $\mathrm{fix}_{T_\theta} = \{x : x = T_\theta(x)\}$ is
nonempty and $T_\theta$ is nonexpansive ($1$-Lipschitz). -/
def IsParametricNonexpansive (ΘSet : Set Θ) (T : Θ → E → E) : Prop :=
  ∀ θ ∈ ΘSet, (Function.fixedPoints (T θ)).Nonempty ∧ LipschitzWith 1 (T θ)

/-- Definitional unfolding of `IsParametricNonexpansive`. -/
theorem isParametricNonexpansive_def (ΘSet : Set Θ) (T : Θ → E → E) :
    IsParametricNonexpansive ΘSet T =
      (∀ θ ∈ ΘSet, (Function.fixedPoints (T θ)).Nonempty ∧ LipschitzWith 1 (T θ)) := by
  unfold IsParametricNonexpansive
  rfl

@[simp, grind =]
theorem isParametricNonexpansive_iff {ΘSet : Set Θ} {T : Θ → E → E} :
    IsParametricNonexpansive ΘSet T ↔
      ∀ θ ∈ ΘSet, (Function.fixedPoints (T θ)).Nonempty ∧ LipschitzWith 1 (T θ) :=
  Iff.rfl

/-- Extraction of nonemptiness of $\mathrm{fix}_{T_\theta}$ from Standing Assumption 1. -/
theorem IsParametricNonexpansive.fixedPoints_nonempty {ΘSet : Set Θ} {T : Θ → E → E}
    (hT : IsParametricNonexpansive ΘSet T) {θ : Θ} (hθ : θ ∈ ΘSet) :
    (Function.fixedPoints (T θ)).Nonempty :=
  (hT θ hθ).1

/-- Extraction of $1$-Lipschitzness of $T_\theta$ from Standing Assumption 1. -/
theorem IsParametricNonexpansive.lipschitzWith_one {ΘSet : Set Θ} {T : Θ → E → E}
    (hT : IsParametricNonexpansive ΘSet T) {θ : Θ} (hθ : θ ∈ ΘSet) :
    LipschitzWith 1 (T θ) :=
  (hT θ hθ).2

end ParametricProblem

section ParametricNormedProblem

variable {Θ E : Type*} [NormedAddCommGroup E]

/-- Under Standing Assumption 1, $T_\theta$ satisfies the nonexpansiveness inequality
$\|T_\theta(x) - T_\theta(y)\| \le \|x - y\|$. -/
theorem IsParametricNonexpansive.norm_sub_le {ΘSet : Set Θ} {T : Θ → E → E}
    (hT : IsParametricNonexpansive ΘSet T) {θ : Θ} (hθ : θ ∈ ΘSet) (x y : E) :
    ‖T θ x - T θ y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (hT.lipschitzWith_one hθ).dist_le_mul x y

/-- Under Standing Assumption 1, $\mathrm{fix}_{T_\theta}$ is a closed set (Footnote 2). -/
theorem IsParametricNonexpansive.isClosed_fixedPoints {ΘSet : Set Θ} {T : Θ → E → E}
    (hT : IsParametricNonexpansive ΘSet T) {θ : Θ} (hθ : θ ∈ ΘSet) :
    IsClosed (Function.fixedPoints (T θ)) :=
  MonotoneOperator.isClosed_fixedPoints_of_lipschitzWith_one (hT.lipschitzWith_one hθ)

/-- Under Standing Assumption 1 in a real inner product space, $\mathrm{fix}_{T_\theta}$ is convex
(Footnote 2). -/
theorem IsParametricNonexpansive.convex_fixedPoints {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ΘSet : Set Θ} {T : Θ → H → H}
    (hT : IsParametricNonexpansive ΘSet T) {θ : Θ} (hθ : θ ∈ ΘSet) :
    Convex ℝ (Function.fixedPoints (T θ)) :=
  MonotoneOperator.convex_fixedPoints_of_lipschitzWith_one (hT.lipschitzWith_one hθ)

end ParametricNormedProblem

/-! ### Section 2, Footnote 1: Failure of Banach–Picard Iteration for $T_\theta = -\mathrm{Id}$ -/

section BanachPicardFailure

variable {Θ E : Type*}

/-- The Banach–Picard fixed-point iteration $x^{t+1} = T(x^t)$ initialized at $x^0 = x_0$. -/
def banachPicardIter (T : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => T (banachPicardIter T x₀ t)

/-- Definitional equation for `banachPicardIter`. -/
theorem banachPicardIter_def (T : E → E) (x₀ : E) :
    ∀ t : ℕ,
      banachPicardIter T x₀ t =
        match t with
        | 0 => x₀
        | k + 1 => T (banachPicardIter T x₀ k)
  | 0 => by rw [banachPicardIter]
  | _ + 1 => by rw [banachPicardIter]

@[simp, grind =]
theorem banachPicardIter_zero (T : E → E) (x₀ : E) :
    banachPicardIter T x₀ 0 = x₀ := by
  rw [banachPicardIter]

@[simp, grind =]
theorem banachPicardIter_succ (T : E → E) (x₀ : E) (t : ℕ) :
    banachPicardIter T x₀ (t + 1) = T (banachPicardIter T x₀ t) := by
  rw [banachPicardIter]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reflection operator $T_\theta = -\mathrm{Id}$ has $\mathrm{fix}_{-\mathrm{Id}} = \{0\}$. -/
@[simp, grind =]
theorem fixedPoints_neg_id :
    Function.fixedPoints (fun x : E ↦ -x) = {0} := by
  ext x
  simp only [Function.mem_fixedPoints_iff, mem_singleton_iff]
  constructor
  · intro h
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h.symm
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro rfl
    exact neg_zero

/-- The constant family $T_\theta = -\mathrm{Id}$ satisfies Standing Assumption 1. -/
theorem isParametricNonexpansive_neg_id (ΘSet : Set Θ) :
    IsParametricNonexpansive ΘSet (fun _ (x : E) ↦ -x) := by
  intro _ _
  refine ⟨⟨0, by simp⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, neg_sub_neg, norm_sub_rev, le_rfl]

/-- Closed-form oscillation of the Banach–Picard iteration for $T = -\mathrm{Id}$:
$x^t = (-1)^t \cdot x^0$. -/
theorem banachPicardIter_neg_id_apply (x₀ : E) (t : ℕ) :
    banachPicardIter (fun x : E ↦ -x) x₀ t = ((-1 : ℝ) ^ t) • x₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [banachPicardIter_succ, ih, pow_succ, mul_neg_one, neg_smul]

/-- **Section 2, Footnote 1**: for $T_\theta = -\mathrm{Id}$ and any nonzero initial state
$x^0 \neq 0$, the Banach–Picard iteration has constant nonzero distance $\|x^0\| > 0$ to
$\mathrm{fix}_{T_\theta} = \{0\}$ and constant step residual $2\|x^0\| > 0$, so neither
$\mathrm{dist}(x^t, \mathrm{fix}_{T_\theta}) \to 0$ nor $\|x^t - x^{t+1}\| \to 0$ holds. -/
theorem banachPicardIter_neg_id_not_convergent {x₀ : E} (hx₀ : x₀ ≠ 0) :
    (∀ t : ℕ,
      Metric.infDist (banachPicardIter (fun x : E ↦ -x) x₀ t)
        (Function.fixedPoints (fun x : E ↦ -x)) = ‖x₀‖) ∧
    (∀ t : ℕ,
      ‖banachPicardIter (fun x : E ↦ -x) x₀ t -
        banachPicardIter (fun x : E ↦ -x) x₀ (t + 1)‖ = 2 * ‖x₀‖) ∧
    ¬ Tendsto (fun t ↦
      Metric.infDist (banachPicardIter (fun x : E ↦ -x) x₀ t)
        (Function.fixedPoints (fun x : E ↦ -x))) atTop (𝓝 0) ∧
    ¬ Tendsto (fun t ↦
      ‖banachPicardIter (fun x : E ↦ -x) x₀ t -
        banachPicardIter (fun x : E ↦ -x) x₀ (t + 1)‖) atTop (𝓝 0) := by
  have hdist : ∀ t : ℕ,
      Metric.infDist (banachPicardIter (fun x : E ↦ -x) x₀ t)
        (Function.fixedPoints (fun x : E ↦ -x)) = ‖x₀‖ := fun t ↦ by
    rw [fixedPoints_neg_id, Metric.infDist_singleton, dist_zero_right,
      banachPicardIter_neg_id_apply, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  have hstep : ∀ t : ℕ,
      ‖banachPicardIter (fun x : E ↦ -x) x₀ t -
        banachPicardIter (fun x : E ↦ -x) x₀ (t + 1)‖ = 2 * ‖x₀‖ := fun t ↦ by
    rw [banachPicardIter_succ, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat,
      banachPicardIter_neg_id_apply, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  have hnorm_ne : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  have h2norm_ne : 2 * ‖x₀‖ ≠ 0 := mul_ne_zero two_ne_zero hnorm_ne
  refine ⟨hdist, hstep, ?_, ?_⟩
  · intro hlim
    simp_rw [hdist] at hlim
    exact hnorm_ne (tendsto_nhds_unique tendsto_const_nhds hlim)
  · intro hlim
    simp_rw [hstep] at hlim
    exact h2norm_ne (tendsto_nhds_unique tendsto_const_nhds hlim)

end BanachPicardFailure

/-! ### Section 2: Dynamic Iterations, Standard KM, Halpern, and Definition 1 -/

section DynamicIterations

/-- A parametric time-varying update rule $\bm{S}_\theta(T_\theta, \bm{x})$, mapping a parameter
$\theta \in \Theta$, an operator
$T : E \to E$, a sequence of iterates $\bm{x} : \mathbb{N} \to E$, and a time index
$t \in \mathbb{N}$ to the next iterate $S_\theta^t(T_\theta, x^{t:0})$. -/
abbrev UpdateRule (Θ E : Type*) : Type _ :=
  Θ → (E → E) → (ℕ → E) → ℕ → E

variable {Θ E : Type*}

/-- An update rule $S$ is causal if $S_\theta^t(T, \bm{x})$ depends only on the past iterates
$x^{t:0} = (x^0, \dots, x^t)$. -/
def IsCausalUpdateRule (S : UpdateRule Θ E) : Prop :=
  ∀ (θ : Θ) (T : E → E) (x y : ℕ → E) (t : ℕ),
    (∀ k ≤ t, x k = y k) → S θ T x t = S θ T y t

/-- Definitional unfolding of `IsCausalUpdateRule`. -/
theorem isCausalUpdateRule_def (S : UpdateRule Θ E) :
    IsCausalUpdateRule S =
      (∀ (θ : Θ) (T : E → E) (x y : ℕ → E) (t : ℕ),
        (∀ k ≤ t, x k = y k) → S θ T x t = S θ T y t) := by
  unfold IsCausalUpdateRule
  rfl

/-- Predicate asserting that a sequence $\bm{x} : \mathbb{N} \to E$ satisfies the dynamic
recursion $x^0 = x_0$ and $x^{t+1} = S_\theta^t(T_\theta, \bm{x})$ for all $t \in \mathbb{N}$. -/
def GeneratesTrajectory (S : UpdateRule Θ E) (θ : Θ) (T : Θ → E → E) (x₀ : E)
    (x : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℕ, x (t + 1) = S θ (T θ) x t

/-- Definitional unfolding of `GeneratesTrajectory`. -/
theorem generatesTrajectory_def (S : UpdateRule Θ E) (θ : Θ) (T : Θ → E → E) (x₀ : E)
    (x : ℕ → E) :
    GeneratesTrajectory S θ T x₀ x = (x 0 = x₀ ∧ ∀ t : ℕ, x (t + 1) = S θ (T θ) x t) := by
  unfold GeneratesTrajectory
  rfl

@[simp, grind =]
theorem generatesTrajectory_iff {S : UpdateRule Θ E} {θ : Θ} {T : Θ → E → E} {x₀ : E}
    {x : ℕ → E} :
    GeneratesTrajectory S θ T x₀ x ↔ x 0 = x₀ ∧ ∀ t : ℕ, x (t + 1) = S θ (T θ) x t :=
  Iff.rfl

/-- Shift-operator form of `GeneratesTrajectory`:
$x^0 = x_0$ and $z\bm{x} = \bm{S}_\theta(T_\theta, \bm{x})$. -/
theorem generatesTrajectory_iff_shiftSeq {S : UpdateRule Θ E} {θ : Θ} {T : Θ → E → E} {x₀ : E}
    {x : ℕ → E} :
    GeneratesTrajectory S θ T x₀ x ↔ x 0 = x₀ ∧ shiftSeq x = S θ (T θ) x := by
  rw [generatesTrajectory_iff, funext_iff]
  rfl

/-- Any causal update rule generates at most one trajectory from a given initial state $x^0$. -/
theorem IsCausalUpdateRule.unique_trajectory {S : UpdateRule Θ E} (hS : IsCausalUpdateRule S)
    {θ : Θ} {T : Θ → E → E} {x₀ : E} {x y : ℕ → E}
    (hx : GeneratesTrajectory S θ T x₀ x) (hy : GeneratesTrajectory S θ T x₀ y) :
    x = y := by
  funext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | t
    · exact hx.1.trans hy.1.symm
    · rw [hx.2 t, hy.2 t]
      exact hS θ (T θ) x y t fun k hk ↦ ih k (Nat.lt_succ_of_le hk)

private def causalPrefix (S : UpdateRule Θ E) (θ : Θ) (T : E → E) (x₀ : E) : ℕ → ℕ → E
  | 0 => fun _ ↦ x₀
  | t + 1 =>
      let prev := causalPrefix S θ T x₀ t
      fun k ↦ if k = t + 1 then S θ T prev t else prev k

private lemma causalPrefix_eq_of_le (S : UpdateRule Θ E) (θ : Θ) (T : E → E) (x₀ : E) :
    ∀ s t k : ℕ, t ≤ s → k ≤ t →
      causalPrefix S θ T x₀ s k = causalPrefix S θ T x₀ t k
  | 0, t, _, hts, _ => by
      obtain rfl : t = 0 := Nat.le_zero.mp hts
      rfl
  | s + 1, t, k, hts, hkt => by
      rcases eq_or_lt_of_le hts with rfl | hlt
      · rfl
      · have hle : t ≤ s := Nat.lt_succ_iff.mp hlt
        have hne : k ≠ s + 1 := Nat.ne_of_lt (lt_of_le_of_lt hkt hlt)
        simp only [causalPrefix, hne, ↓reduceIte]
        exact causalPrefix_eq_of_le S θ T x₀ s t k hle hkt

/-- Canonical trajectory rolled out by an update rule $S$ from initial state $x_0$ via finite
prefix recursion. When `S` is causal, this is the unique trajectory satisfying
`GeneratesTrajectory S θ T x₀`. -/
def causalTrajectory (S : UpdateRule Θ E) (θ : Θ) (T : Θ → E → E) (x₀ : E) (t : ℕ) : E :=
  causalPrefix S θ (T θ) x₀ t t

@[simp, grind =]
theorem causalTrajectory_zero (S : UpdateRule Θ E) (θ : Θ) (T : Θ → E → E) (x₀ : E) :
    causalTrajectory S θ T x₀ 0 = x₀ := by
  unfold causalTrajectory causalPrefix
  rfl

/-- For any causal update rule `S`, `causalTrajectory S θ T x₀` satisfies
`GeneratesTrajectory S θ T x₀`. -/
theorem IsCausalUpdateRule.generatesTrajectory_causalTrajectory {S : UpdateRule Θ E}
    (hS : IsCausalUpdateRule S) (θ : Θ) (T : Θ → E → E) (x₀ : E) :
    GeneratesTrajectory S θ T x₀ (causalTrajectory S θ T x₀) := by
  refine ⟨causalTrajectory_zero S θ T x₀, fun t ↦ ?_⟩
  change causalPrefix S θ (T θ) x₀ (t + 1) (t + 1) =
    S θ (T θ) (causalTrajectory S θ T x₀) t
  simp only [causalPrefix, ↓reduceIte]
  refine hS θ (T θ) (causalPrefix S θ (T θ) x₀ t) (causalTrajectory S θ T x₀) t fun k hk ↦ ?_
  exact causalPrefix_eq_of_le S θ (T θ) x₀ t k k hk le_rfl

/-- Stepwise recurrence for `causalTrajectory` when `S` is causal. -/
@[simp, grind =]
theorem IsCausalUpdateRule.causalTrajectory_succ {S : UpdateRule Θ E}
    (hS : IsCausalUpdateRule S) (θ : Θ) (T : Θ → E → E) (x₀ : E) (t : ℕ) :
    causalTrajectory S θ T x₀ (t + 1) = S θ (T θ) (causalTrajectory S θ T x₀) t :=
  (hS.generatesTrajectory_causalTrajectory θ T x₀).2 t

/-- Existence of a trajectory for every causal update rule, parameter $\theta$, and initial state
$x_0$. -/
theorem IsCausalUpdateRule.exists_trajectory {S : UpdateRule Θ E} (hS : IsCausalUpdateRule S)
    (θ : Θ) (T : Θ → E → E) (x₀ : E) :
    ∃ x : ℕ → E, GeneratesTrajectory S θ T x₀ x :=
  ⟨causalTrajectory S θ T x₀, hS.generatesTrajectory_causalTrajectory θ T x₀⟩

/-- Existence and uniqueness of the trajectory generated by any causal update rule from any
initial state $x_0$. -/
theorem IsCausalUpdateRule.existsUnique_trajectory {S : UpdateRule Θ E}
    (hS : IsCausalUpdateRule S) (θ : Θ) (T : Θ → E → E) (x₀ : E) :
    ∃! x : ℕ → E, GeneratesTrajectory S θ T x₀ x :=
  ⟨causalTrajectory S θ T x₀, hS.generatesTrajectory_causalTrajectory θ T x₀,
    fun _ hy ↦ hS.unique_trajectory hy (hS.generatesTrajectory_causalTrajectory θ T x₀)⟩

section LinearSpaceIterations

variable [AddCommGroup E] [Module ℝ E]

/-- The standard Krasnosel'skii–Mann update rule
$S_\theta^t(T_\theta, x^{t:0}) = x^t + \lambda (T_\theta(x^t) - x^t)$. -/
def kmUpdateRule (lam : ℝ) : UpdateRule Θ E :=
  fun _ T x t ↦ x t + lam • (T (x t) - x t)

/-- Definitional formula for `kmUpdateRule`. -/
theorem kmUpdateRule_def (lam : ℝ) :
    (kmUpdateRule lam : UpdateRule Θ E) = fun _ T x t ↦ x t + lam • (T (x t) - x t) := by
  unfold kmUpdateRule
  rfl

@[simp, grind =]
theorem kmUpdateRule_apply (lam : ℝ) (θ : Θ) (T : E → E) (x : ℕ → E) (t : ℕ) :
    kmUpdateRule lam θ T x t = x t + lam • (T (x t) - x t) := by
  unfold kmUpdateRule
  rfl

/-- The standard Krasnosel'skii–Mann update rule is causal. -/
theorem isCausalUpdateRule_kmUpdateRule (lam : ℝ) :
    IsCausalUpdateRule (kmUpdateRule lam : UpdateRule Θ E) := by
  intro _ _ x y t hxy
  simp [hxy t le_rfl]

/-- The standard Krasnosel'skii–Mann trajectory
$x^{t+1} = x^t + \lambda (T(x^t) - x^t)$ initialized at $x^0 = x_0$. -/
def kmTrajectory (T : E → E) (lam : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => kmTrajectory T lam x₀ t + lam • (T (kmTrajectory T lam x₀ t) - kmTrajectory T lam x₀ t)

/-- Definitional equation for `kmTrajectory`. -/
theorem kmTrajectory_def (T : E → E) (lam : ℝ) (x₀ : E) :
    ∀ t : ℕ,
      kmTrajectory T lam x₀ t =
        match t with
        | 0 => x₀
        | k + 1 =>
            kmTrajectory T lam x₀ k +
              lam • (T (kmTrajectory T lam x₀ k) - kmTrajectory T lam x₀ k)
  | 0 => by rw [kmTrajectory]
  | _ + 1 => by rw [kmTrajectory]

@[simp, grind =]
theorem kmTrajectory_zero (T : E → E) (lam : ℝ) (x₀ : E) :
    kmTrajectory T lam x₀ 0 = x₀ := by
  rw [kmTrajectory]

@[simp, grind =]
theorem kmTrajectory_succ (T : E → E) (lam : ℝ) (x₀ : E) (t : ℕ) :
    kmTrajectory T lam x₀ (t + 1) =
      kmTrajectory T lam x₀ t + lam • (T (kmTrajectory T lam x₀ t) - kmTrajectory T lam x₀ t) := by
  rw [kmTrajectory]

/-- `kmTrajectory` coincides with `krasnoselskiiMann` with constant relaxation parameter
$\lambda$. -/
theorem kmTrajectory_eq_krasnoselskiiMann (T : E → E) (lam : ℝ) (x₀ : E) :
    kmTrajectory T lam x₀ = krasnoselskiiMann T (fun _ ↦ lam) x₀ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [kmTrajectory_succ, krasnoselskiiMann_succ, ih]
    module

/-- `kmTrajectory` satisfies `GeneratesTrajectory (kmUpdateRule lam)`. -/
theorem generatesTrajectory_kmUpdateRule (lam : ℝ) (θ : Θ) (T : Θ → E → E) (x₀ : E) :
    GeneratesTrajectory (kmUpdateRule lam) θ T x₀ (kmTrajectory (T θ) lam x₀) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The Halpern update rule $S_\theta^t(T_\theta, x^{t:0}) = x^0 + \lambda (T_\theta(x^t) - x^0)$
with anchor point $x^0$ and constant parameter $\lambda$ as written in Section 2 (line 109). -/
def halpernUpdateRule (lam : ℝ) : UpdateRule Θ E :=
  fun _ T x t ↦ x 0 + lam • (T (x t) - x 0)

/-- Definitional formula for `halpernUpdateRule`. -/
theorem halpernUpdateRule_def (lam : ℝ) :
    (halpernUpdateRule lam : UpdateRule Θ E) = fun _ T x t ↦ x 0 + lam • (T (x t) - x 0) := by
  unfold halpernUpdateRule
  rfl

@[simp, grind =]
theorem halpernUpdateRule_apply (lam : ℝ) (θ : Θ) (T : E → E) (x : ℕ → E) (t : ℕ) :
    halpernUpdateRule lam θ T x t = x 0 + lam • (T (x t) - x 0) := by
  unfold halpernUpdateRule
  rfl

/-- The Halpern update rule is causal (depending on $x^0$ and $x^t$). -/
theorem isCausalUpdateRule_halpernUpdateRule (lam : ℝ) :
    IsCausalUpdateRule (halpernUpdateRule lam : UpdateRule Θ E) := by
  intro _ _ x y t hxy
  simp [hxy 0 (Nat.zero_le t), hxy t le_rfl]

/-- The Halpern trajectory $x^{t+1} = x^0 + \lambda (T(x^t) - x^0)$ initialized at $x^0 = x_0$. -/
def halpernTrajectory (T : E → E) (lam : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => x₀ + lam • (T (halpernTrajectory T lam x₀ t) - x₀)

/-- Definitional equation for `halpernTrajectory`. -/
theorem halpernTrajectory_def (T : E → E) (lam : ℝ) (x₀ : E) :
    ∀ t : ℕ,
      halpernTrajectory T lam x₀ t =
        match t with
        | 0 => x₀
        | k + 1 => x₀ + lam • (T (halpernTrajectory T lam x₀ k) - x₀)
  | 0 => by rw [halpernTrajectory]
  | _ + 1 => by rw [halpernTrajectory]

@[simp, grind =]
theorem halpernTrajectory_zero (T : E → E) (lam : ℝ) (x₀ : E) :
    halpernTrajectory T lam x₀ 0 = x₀ := by
  rw [halpernTrajectory]

@[simp, grind =]
theorem halpernTrajectory_succ (T : E → E) (lam : ℝ) (x₀ : E) (t : ℕ) :
    halpernTrajectory T lam x₀ (t + 1) =
      x₀ + lam • (T (halpernTrajectory T lam x₀ t) - x₀) := by
  rw [halpernTrajectory]

/-- `halpernTrajectory` satisfies `GeneratesTrajectory (halpernUpdateRule lam)`. -/
theorem generatesTrajectory_halpernUpdateRule (lam : ℝ) (θ : Θ) (T : Θ → E → E) (x₀ : E) :
    GeneratesTrajectory (halpernUpdateRule lam) θ T x₀ (halpernTrajectory (T θ) lam x₀) :=
  ⟨rfl, fun _ ↦ rfl⟩

end LinearSpaceIterations

end DynamicIterations

/-! ### Section 2: Definition 1 (Asymptotic Regularity & Convergence) and MetaLoss -/

section DesiderataAndMetaLoss

variable {Θ E : Type*} [SeminormedAddCommGroup E]

/-- Sequence-level asymptotic regularity:
$\lim_{t \to \infty} \|x^t - x^{t+1}\| = 0$. -/
def IsAsymptoticallyRegularSeq (x : ℕ → E) : Prop :=
  Tendsto (fun t ↦ ‖x t - x (t + 1)‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsAsymptoticallyRegularSeq`. -/
theorem isAsymptoticallyRegularSeq_def (x : ℕ → E) :
    IsAsymptoticallyRegularSeq x = Tendsto (fun t ↦ ‖x t - x (t + 1)‖) atTop (𝓝 0) := by
  unfold IsAsymptoticallyRegularSeq
  rfl

@[simp, grind =]
theorem isAsymptoticallyRegularSeq_iff {x : ℕ → E} :
    IsAsymptoticallyRegularSeq x ↔ Tendsto (fun t ↦ ‖x t - x (t + 1)‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Sequence-level convergence to the fixed-point set $\mathrm{fix}_T$:
$\lim_{t \to \infty} \mathrm{dist}(x^t, \mathrm{fix}_T) = 0$. -/
def IsConvergentToFixSeq (T : E → E) (x : ℕ → E) : Prop :=
  Tendsto (fun t ↦ Metric.infDist (x t) (Function.fixedPoints T)) atTop (𝓝 0)

/-- Definitional unfolding of `IsConvergentToFixSeq`. -/
theorem isConvergentToFixSeq_def (T : E → E) (x : ℕ → E) :
    IsConvergentToFixSeq T x =
      Tendsto (fun t ↦ Metric.infDist (x t) (Function.fixedPoints T)) atTop (𝓝 0) := by
  unfold IsConvergentToFixSeq
  rfl

@[simp, grind =]
theorem isConvergentToFixSeq_iff {T : E → E} {x : ℕ → E} :
    IsConvergentToFixSeq T x ↔
      Tendsto (fun t ↦ Metric.infDist (x t) (Function.fixedPoints T)) atTop (𝓝 0) :=
  Iff.rfl

/-- Any sequence converging strongly to a fixed point $x^\star \in \mathrm{fix}_T$ satisfies
`IsConvergentToFixSeq T x`. -/
theorem isConvergentToFixSeq_of_tendsto {T : E → E} {x : ℕ → E} {xStar : E}
    (hxStar : xStar ∈ Function.fixedPoints T) (hlim : Tendsto x atTop (𝓝 xStar)) :
    IsConvergentToFixSeq T x := by
  rw [isConvergentToFixSeq_iff]
  have h0 : Metric.infDist xStar (Function.fixedPoints T) = 0 :=
    Metric.infDist_zero_of_mem hxStar
  simpa only [Function.comp_def, h0] using
    (Metric.continuous_infDist_pt (Function.fixedPoints T)).tendsto xStar |>.comp hlim

/-- **Definition 1, Part 1**: a causal update rule $\bm{S}_\theta$ is asymptotically
regular over $\Theta$ if $\lim_{t \to \infty} \|x^t - S_\theta^t(T_\theta, x^{t:0})\| = 0$ for
every $x^0 \in E$ and $\theta \in \Theta$. Causality (`IsCausalUpdateRule S`) guarantees a unique
trajectory exists for every $\theta$ and $x^0$, preventing vacuous satisfaction. -/
def IsAsymptoticallyRegularRule (ΘSet : Set Θ) (T : Θ → E → E) (S : UpdateRule Θ E) : Prop :=
  IsCausalUpdateRule S ∧
    ∀ θ ∈ ΘSet, ∀ x₀ : E, ∀ x : ℕ → E, GeneratesTrajectory S θ T x₀ x →
      Tendsto (fun t ↦ ‖x t - S θ (T θ) x t‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsAsymptoticallyRegularRule`. -/
theorem isAsymptoticallyRegularRule_def (ΘSet : Set Θ) (T : Θ → E → E) (S : UpdateRule Θ E) :
    IsAsymptoticallyRegularRule ΘSet T S =
      (IsCausalUpdateRule S ∧
        ∀ θ ∈ ΘSet, ∀ x₀ : E, ∀ x : ℕ → E, GeneratesTrajectory S θ T x₀ x →
          Tendsto (fun t ↦ ‖x t - S θ (T θ) x t‖) atTop (𝓝 0)) := by
  unfold IsAsymptoticallyRegularRule
  rfl

@[simp, grind =]
theorem isAsymptoticallyRegularRule_iff {ΘSet : Set Θ} {T : Θ → E → E} {S : UpdateRule Θ E} :
    IsAsymptoticallyRegularRule ΘSet T S ↔
      IsCausalUpdateRule S ∧
        ∀ θ ∈ ΘSet, ∀ x₀ : E, ∀ x : ℕ → E, GeneratesTrajectory S θ T x₀ x →
          Tendsto (fun t ↦ ‖x t - S θ (T θ) x t‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Extraction of causality from `IsAsymptoticallyRegularRule`. -/
theorem IsAsymptoticallyRegularRule.isCausalUpdateRule {ΘSet : Set Θ} {T : Θ → E → E}
    {S : UpdateRule Θ E} (hS : IsAsymptoticallyRegularRule ΘSet T S) :
    IsCausalUpdateRule S :=
  hS.1

/-- Bridge between `IsAsymptoticallyRegularRule` and `IsAsymptoticallyRegularSeq` along any
generated trajectory. -/
theorem isAsymptoticallyRegularRule_iff_seq {ΘSet : Set Θ} {T : Θ → E → E}
    {S : UpdateRule Θ E} :
    IsAsymptoticallyRegularRule ΘSet T S ↔
      IsCausalUpdateRule S ∧
        ∀ θ ∈ ΘSet, ∀ x₀ : E, ∀ x : ℕ → E, GeneratesTrajectory S θ T x₀ x →
          IsAsymptoticallyRegularSeq x := by
  simp only [isAsymptoticallyRegularRule_iff, isAsymptoticallyRegularSeq_iff]
  refine and_congr_right fun _ ↦
    forall₂_congr fun θ _ ↦ forall₃_congr fun x₀ x hx ↦ ?_
  have heq : (fun t ↦ ‖x t - S θ (T θ) x t‖) = fun t ↦ ‖x t - x (t + 1)‖ := by
    funext t
    rw [hx.2 t]
  rw [heq]

/-- **Definition 1, Part 2**: a causal update rule $\bm{S}_\theta$ is convergent for the
parametric fixed-point problem over $\Theta$ if
$\lim_{t \to \infty} \mathrm{dist}(x^t, \mathrm{fix}_{T_\theta}) = 0$ for every $x^0 \in E$ and
$\theta \in \Theta$. -/
def IsConvergentRule (ΘSet : Set Θ) (T : Θ → E → E) (S : UpdateRule Θ E) : Prop :=
  IsCausalUpdateRule S ∧
    ∀ θ ∈ ΘSet, ∀ x₀ : E, ∀ x : ℕ → E, GeneratesTrajectory S θ T x₀ x →
      IsConvergentToFixSeq (T θ) x

/-- Definitional unfolding of `IsConvergentRule`. -/
theorem isConvergentRule_def (ΘSet : Set Θ) (T : Θ → E → E) (S : UpdateRule Θ E) :
    IsConvergentRule ΘSet T S =
      (IsCausalUpdateRule S ∧
        ∀ θ ∈ ΘSet, ∀ x₀ : E, ∀ x : ℕ → E, GeneratesTrajectory S θ T x₀ x →
          IsConvergentToFixSeq (T θ) x) := by
  unfold IsConvergentRule
  rfl

@[simp, grind =]
theorem isConvergentRule_iff {ΘSet : Set Θ} {T : Θ → E → E} {S : UpdateRule Θ E} :
    IsConvergentRule ΘSet T S ↔
      IsCausalUpdateRule S ∧
        ∀ θ ∈ ΘSet, ∀ x₀ : E, ∀ x : ℕ → E, GeneratesTrajectory S θ T x₀ x →
          IsConvergentToFixSeq (T θ) x :=
  Iff.rfl

/-- Extraction of causality from `IsConvergentRule`. -/
theorem IsConvergentRule.isCausalUpdateRule {ΘSet : Set Θ} {T : Θ → E → E}
    {S : UpdateRule Θ E} (hS : IsConvergentRule ΘSet T S) :
    IsCausalUpdateRule S :=
  hS.1

/-- Feasibility of an update rule $\bm{S}_\theta$ for the optimal iteration design problem:
satisfaction of both asymptotic regularity and convergence to $\mathrm{fix}_{T_\theta}$. -/
def IsFeasibleIterationRule (ΘSet : Set Θ) (T : Θ → E → E) (S : UpdateRule Θ E) : Prop :=
  IsAsymptoticallyRegularRule ΘSet T S ∧ IsConvergentRule ΘSet T S

/-- Definitional unfolding of `IsFeasibleIterationRule`. -/
theorem isFeasibleIterationRule_def (ΘSet : Set Θ) (T : Θ → E → E) (S : UpdateRule Θ E) :
    IsFeasibleIterationRule ΘSet T S =
      (IsAsymptoticallyRegularRule ΘSet T S ∧ IsConvergentRule ΘSet T S) := by
  unfold IsFeasibleIterationRule
  rfl

@[simp, grind =]
theorem isFeasibleIterationRule_iff {ΘSet : Set Θ} {T : Θ → E → E} {S : UpdateRule Θ E} :
    IsFeasibleIterationRule ΘSet T S ↔
      IsAsymptoticallyRegularRule ΘSet T S ∧ IsConvergentRule ΘSet T S :=
  Iff.rfl

/-- Extraction of causality from `IsFeasibleIterationRule`. -/
theorem IsFeasibleIterationRule.isCausalUpdateRule {ΘSet : Set Θ} {T : Θ → E → E}
    {S : UpdateRule Θ E} (hS : IsFeasibleIterationRule ΘSet T S) :
    IsCausalUpdateRule S :=
  hS.1.isCausalUpdateRule

/-- Non-vacuity of `IsFeasibleIterationRule`: every feasible rule generates a unique trajectory for
every $\theta \in \Theta$ and $x_0 \in E$. -/
theorem IsFeasibleIterationRule.existsUnique_trajectory {ΘSet : Set Θ} {T : Θ → E → E}
    {S : UpdateRule Θ E} (hS : IsFeasibleIterationRule ΘSet T S) (θ : Θ) (x₀ : E) :
    ∃! x : ℕ → E, GeneratesTrajectory S θ T x₀ x :=
  hS.isCausalUpdateRule.existsUnique_trajectory θ T x₀

/-- Equivalent trajectory-explicit characterization of `IsFeasibleIterationRule` in terms of
`causalTrajectory`. -/
theorem isFeasibleIterationRule_iff_causalTrajectory {ΘSet : Set Θ} {T : Θ → E → E}
    {S : UpdateRule Θ E} :
    IsFeasibleIterationRule ΘSet T S ↔
      IsCausalUpdateRule S ∧
        ∀ θ ∈ ΘSet, ∀ x₀ : E,
          IsAsymptoticallyRegularSeq (causalTrajectory S θ T x₀) ∧
          IsConvergentToFixSeq (T θ) (causalTrajectory S θ T x₀) := by
  rw [isFeasibleIterationRule_iff, isAsymptoticallyRegularRule_iff_seq, isConvergentRule_iff]
  constructor
  · rintro ⟨⟨hC, hreg⟩, ⟨_, hconv⟩⟩
    exact ⟨hC, fun θ hθ x₀ ↦ ⟨hreg θ hθ x₀ _ (hC.generatesTrajectory_causalTrajectory θ T x₀),
      hconv θ hθ x₀ _ (hC.generatesTrajectory_causalTrajectory θ T x₀)⟩⟩
  · rintro ⟨hC, hall⟩
    refine ⟨⟨hC, fun θ hθ x₀ x hx ↦ ?_⟩, ⟨hC, fun θ hθ x₀ x hx ↦ ?_⟩⟩
    · rw [hC.unique_trajectory hx (hC.generatesTrajectory_causalTrajectory θ T x₀)]
      exact (hall θ hθ x₀).1
    · rw [hC.unique_trajectory hx (hC.generatesTrajectory_causalTrajectory θ T x₀)]
      exact (hall θ hθ x₀).2

/-- The $\ell_1$-residual algorithmic meta-loss
$\mathtt{MetaLoss}(\bm{S}_\theta, T_\theta, \bm{x}) =
\|\bm{x} - \bm{S}_\theta(T_\theta, \bm{x})\|_1$
(`\label{eq:meta_loss}`, Section 2, line 137). -/
noncomputable def residualMetaLoss (S : UpdateRule Θ E) (θ : Θ) (T : Θ → E → E) (x : ℕ → E) : ℝ :=
  l1SeqNorm (fun t ↦ x t - S θ (T θ) x t)

/-- Definitional formula for `residualMetaLoss`. -/
theorem residualMetaLoss_def (S : UpdateRule Θ E) (θ : Θ) (T : Θ → E → E) (x : ℕ → E) :
    residualMetaLoss S θ T x = l1SeqNorm (fun t ↦ x t - S θ (T θ) x t) := by
  unfold residualMetaLoss
  rfl

/-- Nonnegativity of `residualMetaLoss`. -/
theorem residualMetaLoss_nonneg (S : UpdateRule Θ E) (θ : Θ) (T : Θ → E → E) (x : ℕ → E) :
    0 ≤ residualMetaLoss S θ T x :=
  l1SeqNorm_nonneg _

/-- Along any trajectory generated by $\bm{S}_\theta$, `residualMetaLoss` equals the $\ell_1$ norm
of the one-step differences $\bm{x} - z\bm{x}$. -/
theorem residualMetaLoss_eq_l1SeqNorm_sub_shiftSeq {S : UpdateRule Θ E} {θ : Θ} {T : Θ → E → E}
    {x₀ : E} {x : ℕ → E} (hx : GeneratesTrajectory S θ T x₀ x) :
    residualMetaLoss S θ T x = l1SeqNorm (fun t ↦ x t - shiftSeq x t) := by
  rw [residualMetaLoss_def]
  congr 1
  funext t
  rw [shiftSeq_apply, hx.2 t]

omit [SeminormedAddCommGroup E] in
/-- The expected meta-loss objective
$\mathbb{E}_{\theta \sim \mathbb{P}}[\mathtt{MetaLoss}(\bm{S}_\theta, T_\theta, \bm{x})]$
of the optimal iteration design problem (`\label{eq:optimal-iteration-design-problem}`,
Section 2, line 125) over a probability distribution $\mathbb{P}$ on parameters $\Theta$,
evaluated along the trajectory generated from $x_0(\theta)$. -/
noncomputable def expectedMetaLoss [MeasurableSpace Θ]
    (ℙ : MeasureTheory.ProbabilityMeasure Θ) (S : UpdateRule Θ E)
    (T : Θ → E → E) (x₀ : Θ → E)
    (loss : UpdateRule Θ E → Θ → (Θ → E → E) → (ℕ → E) → ℝ) : ℝ :=
  ∫ θ : Θ, loss S θ T (causalTrajectory S θ T (x₀ θ)) ∂(ℙ : MeasureTheory.Measure Θ)

omit [SeminormedAddCommGroup E] in
/-- Definitional formula for `expectedMetaLoss`. -/
theorem expectedMetaLoss_def [MeasurableSpace Θ]
    (ℙ : MeasureTheory.ProbabilityMeasure Θ) (S : UpdateRule Θ E)
    (T : Θ → E → E) (x₀ : Θ → E)
    (loss : UpdateRule Θ E → Θ → (Θ → E → E) → (ℕ → E) → ℝ) :
    expectedMetaLoss ℙ S T x₀ loss =
      ∫ θ : Θ, loss S θ T (causalTrajectory S θ T (x₀ θ)) ∂(ℙ : MeasureTheory.Measure Θ) := by
  unfold expectedMetaLoss
  rfl

/-- Expected cumulative residual meta-loss
$\mathbb{E}_{\theta \sim \mathbb{P}}[\|\bm{x}(\theta) -
\bm{S}_\theta(T_\theta, \bm{x}(\theta))\|_1]$
combining `\label{eq:optimal-iteration-design-problem}` and `\label{eq:meta_loss}`. -/
noncomputable def expectedResidualMetaLoss [MeasurableSpace Θ]
    (ℙ : MeasureTheory.ProbabilityMeasure Θ) (S : UpdateRule Θ E)
    (T : Θ → E → E) (x₀ : Θ → E) : ℝ :=
  expectedMetaLoss ℙ S T x₀ residualMetaLoss

/-- Definitional formula for `expectedResidualMetaLoss`. -/
theorem expectedResidualMetaLoss_def [MeasurableSpace Θ]
    (ℙ : MeasureTheory.ProbabilityMeasure Θ) (S : UpdateRule Θ E)
    (T : Θ → E → E) (x₀ : Θ → E) :
    expectedResidualMetaLoss ℙ S T x₀ =
      ∫ θ : Θ, residualMetaLoss S θ T (causalTrajectory S θ T (x₀ θ))
        ∂(ℙ : MeasureTheory.Measure Θ) := by
  unfold expectedResidualMetaLoss expectedMetaLoss
  rfl

/-- Nonnegativity of `expectedResidualMetaLoss`. -/
theorem expectedResidualMetaLoss_nonneg [MeasurableSpace Θ]
    (ℙ : MeasureTheory.ProbabilityMeasure Θ) (S : UpdateRule Θ E)
    (T : Θ → E → E) (x₀ : Θ → E) :
    0 ≤ expectedResidualMetaLoss ℙ S T x₀ :=
  MeasureTheory.integral_nonneg fun _ ↦ residualMetaLoss_nonneg _ _ _ _

end DesiderataAndMetaLoss

section KMFeasibility

variable {Θ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Section 2 (line 147)**: Under Standing Assumption 1 in a finite-dimensional real inner
product space, the standard Krasnosel'skii–Mann update rule `kmUpdateRule lam` with
$\lambda \in (0, 1)$ is feasible for `\label{eq:optimal-iteration-design-problem}`. -/
theorem isFeasibleIterationRule_kmUpdateRule [FiniteDimensional ℝ H]
    {ΘSet : Set Θ} {T : Θ → H → H} (hT : IsParametricNonexpansive ΘSet T)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    IsFeasibleIterationRule ΘSet T (kmUpdateRule lam) := by
  have hC : IsCausalUpdateRule (kmUpdateRule lam : UpdateRule Θ H) :=
    isCausalUpdateRule_kmUpdateRule lam
  rw [isFeasibleIterationRule_iff, isAsymptoticallyRegularRule_iff_seq, isConvergentRule_iff]
  refine ⟨⟨hC, fun θ hθ x₀ x hx ↦ ?_⟩, ⟨hC, fun θ hθ x₀ x hx ↦ ?_⟩⟩
  · have huniq : x = krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ := by
      rw [hC.unique_trajectory hx (generatesTrajectory_kmUpdateRule lam θ T x₀),
        kmTrajectory_eq_krasnoselskiiMann]
    rw [huniq]
    have hdiv : ¬ Summable (fun _ : ℕ ↦ lam * (1 - lam)) := by
      intro hs
      have hc : (0 : ℝ) < lam * (1 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
      exact hc.ne' (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
    have hres := tendsto_norm_sub_krasnoselskiiMann_zero (hT.lipschitzWith_one hθ)
      (fun _ ↦ hlam.1.le) (fun _ ↦ hlam.2.le) hdiv x₀ (hT.fixedPoints_nonempty hθ)
    have hstep : (fun t ↦ ‖krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ t -
        krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ (t + 1)‖) =
        fun t ↦ lam * ‖krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ t -
          T θ (krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ t)‖ := by
      funext t
      rw [krasnoselskiiMann_succ]
      have hid : krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ t -
          ((1 - lam) • krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ t +
            lam • T θ (krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ t)) =
          lam • (krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ t -
            T θ (krasnoselskiiMann (T θ) (fun _ ↦ lam) x₀ t)) := by
        module
      rw [hid, norm_smul, Real.norm_of_nonneg hlam.1.le]
    rw [isAsymptoticallyRegularSeq_iff, hstep]
    simpa using hres.const_mul lam
  · have huniq : x = kmTrajectory (T θ) lam x₀ :=
      hC.unique_trajectory hx (generatesTrajectory_kmUpdateRule lam θ T x₀)
    obtain ⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, -⟩ :=
      PaperLib.Optimization.existsUnique_mem_and_tendsto_inexactKM
        (hT.lipschitzWith_one hθ) (hT.fixedPoints_nonempty hθ)
        (μ := fun _ ↦ lam) (fun _ ↦ hlam.1.le) (fun _ ↦ hlam.2.le)
        ⟨lam * (1 - lam), mul_pos hlam.1 (sub_pos.mpr hlam.2), Eventually.of_forall fun _ ↦ le_rfl⟩
        (e := (0 : ℕ → H)) (x := kmTrajectory (T θ) lam x₀)
        (fun t ↦ by rw [kmTrajectory_succ, Pi.zero_apply, add_zero]; module)
        (by simp : Summable fun k : ℕ ↦ ‖(0 : ℕ → H) k‖)
    rw [huniq]
    exact isConvergentToFixSeq_of_tendsto hxStar_mem hxStar_lim

end KMFeasibility

end Papers.arxiv_2601_07665
