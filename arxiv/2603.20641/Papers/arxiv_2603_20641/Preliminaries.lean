module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Liu, Dongbin Xiu, "Predictability of
   Observables of Dynamical Systems", arXiv:2603.20641v1, https://arxiv.org/abs/2603.20641.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Preliminaries: Autonomous Observables and Admissible Histories

This module formalizes the foundational definitions and examples for autonomous dynamical systems,
state observables, forward-invariant sets, observable history segments, and admissible history
sets under standard Lean axioms.

## Main declarations

- Section 1 observable examples on `EuclideanSpace ℝ (Fin n)`: `averageVector`,
  `averageObservable`, `componentObservable`, `l2NormSqObservable`, and `linfNormObservable`,
  together with inner-product identities, smoothness (`ContDiff`), Lipschitz regularity,
  non-injectivity of `l2NormSqObservable`, and non-differentiability of `linfNormObservable` at
  the origin.
- Section 2 autonomous ODE trajectories and forward invariance: `IsTrajectory` and
  `IsForwardInvariant`, with differentiability, `C¹` regularity, and autonomous time-shift
  invariance.
- Polymorphic observable history operators: `historyInfty`, `historySegment`, `restrictHistory`,
  and `historyContinuousMap`, together with compatibility and shift lemmas.
- Admissible history sets: `admissibleHistoriesInfty` and `admissibleHistories`, with trajectory
  and forward-invariance membership characterizations.
- Planar harmonic rotation benchmark: `harmonicRotationVec` on the compact unit disk
  `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`, proving compactness, forward invariance,
  and admissibility of distinct non-constant periodic histories via `harmonicCosSin`.

## Source correspondence

- Section 1 of `arXiv:2603.20641v1`: autonomous dynamical system (Eq. (1)), observable map
  (Eq. (2)), and the four listed observable examples (average, component selection,
  $\ell_2$-norm squared, and maximum norm).
- Section 2 of `arXiv:2603.20641v1`: forward-invariant compact set $K \subset \mathbb{R}^n$,
  history segment notation (Eq. (3)), and Definition 2.1 of the infinite- and
  finite-horizon admissible history sets $\mathcal{H}_\infty$ and $\mathcal{H}_h$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20641

section ObservableExamples

/-- The uniform weight vector $\frac{1}{n}(1, \dots, 1)^\top \in \mathbb{R}^n$ representing the
empirical average observable via inner product. -/
@[nolint defsWithUnderscore]
noncomputable def averageVector (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (n : ℝ)⁻¹)

/-- Unfolding identity for `averageVector`. -/
theorem averageVector_def (n : ℕ) :
    averageVector n = WithLp.toLp 2 (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by rfl

/-- Coordinate evaluation of `averageVector`. -/
@[simp, grind =]
theorem averageVector_apply (n : ℕ) (i : Fin n) : averageVector n i = (n : ℝ)⁻¹ := by rfl

/-- The empirical average observable $u \mapsto \frac{1}{n} \sum_{i=1}^n u_i$ on $\mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
noncomputable def averageObservable {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, u i

/-- Unfolding identity for `averageObservable`. -/
theorem averageObservable_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    averageObservable u = (n : ℝ)⁻¹ * ∑ i : Fin n, u i := by rfl

/-- `averageObservable` is realized by taking the Euclidean inner product with `averageVector`. -/
theorem averageObservable_eq_inner {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (averageVector n) u = averageObservable u := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, averageVector_apply,
    averageObservable_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Evaluating `averageObservable` on a constant vector recovers that constant whenever `n ≠ 0`. -/
theorem averageObservable_const {n : ℕ} [NeZero n] (c : ℝ) :
    averageObservable (WithLp.toLp 2 (fun _ : Fin n ↦ c)) = c := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [averageObservable_def, hn]

/-- The $k$-th component selection observable $u \mapsto u_k$ on $\mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
def componentObservable {n : ℕ} (k : Fin n) (u : EuclideanSpace ℝ (Fin n)) : ℝ := u k

/-- Unfolding identity for `componentObservable`. -/
theorem componentObservable_def {n : ℕ} (k : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    componentObservable k u = u k := by rfl

/-- Evaluation rule for `componentObservable`. -/
@[simp, grind =]
theorem componentObservable_apply {n : ℕ} (k : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    componentObservable k u = u k := by rfl

/-- `componentObservable k` equals the Euclidean inner product against the $k$-th standard basis
vector `EuclideanSpace.single k 1`. -/
theorem componentObservable_eq_inner {n : ℕ} (k : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (EuclideanSpace.single k (1 : ℝ)) u = componentObservable k u := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, componentObservable_apply]

/-- The squared $\ell_2$-norm observable $u \mapsto \|u\|_2^2$ on $\mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
noncomputable def l2NormSqObservable {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ℝ := ‖u‖ ^ 2

/-- Unfolding identity for `l2NormSqObservable`. -/
theorem l2NormSqObservable_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    l2NormSqObservable u = ‖u‖ ^ 2 := by rfl

/-- Evaluation rule for `l2NormSqObservable`. -/
@[simp, grind =]
theorem l2NormSqObservable_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    l2NormSqObservable u = ‖u‖ ^ 2 := by rfl

/-- `l2NormSqObservable u` equals the Euclidean self inner product `inner ℝ u u`. -/
theorem l2NormSqObservable_eq_inner_self {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    l2NormSqObservable u = inner ℝ u u := by
  rw [l2NormSqObservable_apply, real_inner_self_eq_norm_sq]

/-- Coordinate sum formula `∑ i, (u i) ^ 2` for `l2NormSqObservable`. -/
theorem l2NormSqObservable_eq_sum_sq {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    l2NormSqObservable u = ∑ i : Fin n, (u i) ^ 2 := by
  rw [l2NormSqObservable_apply, EuclideanSpace.real_norm_sq_eq]

/-- Nonnegativity of `l2NormSqObservable`. -/
theorem l2NormSqObservable_nonneg {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ l2NormSqObservable u := by
  rw [l2NormSqObservable_apply]
  exact sq_nonneg _

/-- `l2NormSqObservable` is $C^\infty$ on $\mathbb{R}^n$. -/
theorem contDiff_l2NormSqObservable {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (l2NormSqObservable (n := n)) := by
  change ContDiff ℝ (⊤ : ℕ∞) fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2
  exact contDiff_norm_sq ℝ

/-- `l2NormSqObservable` is not injective whenever `n ≠ 0`, witnessed by `e₀` and `-e₀`. -/
theorem not_injective_l2NormSqObservable {n : ℕ} [NeZero n] :
    ¬ Function.Injective (l2NormSqObservable (n := n)) := by
  intro hinj
  let k₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k₀ (1 : ℝ)
  have heq : l2NormSqObservable (-e₀) = l2NormSqObservable e₀ := by
    simp [l2NormSqObservable_apply]
  have hvec := hinj heq
  have hcoord : (-e₀) k₀ = e₀ k₀ := congrArg (fun v ↦ v k₀) hvec
  have h1 : e₀ k₀ = 1 := by simp [e₀]
  have h2 : (-e₀) k₀ = -1 := by simp [e₀]
  linarith

/-- The maximum-norm ($\ell_\infty$) observable $u \mapsto \max_{1 \le k \le n} |u_k|$ on
$\mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
noncomputable def linfNormObservable {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ℝ := ‖u.ofLp‖

/-- Unfolding identity for `linfNormObservable`. -/
theorem linfNormObservable_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    linfNormObservable u = ‖u.ofLp‖ := by rfl

/-- Evaluation rule for `linfNormObservable`. -/
@[simp, grind =]
theorem linfNormObservable_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    linfNormObservable u = ‖u.ofLp‖ := by rfl

/-- Characterization of `linfNormObservable` as the finite supremum of `|u k|` when `n ≠ 0`. -/
theorem linfNormObservable_eq_sup' {n : ℕ} [NeZero n] (u : EuclideanSpace ℝ (Fin n)) :
    linfNormObservable u = Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ |u k|) := by
  rw [linfNormObservable_apply, Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe : (↑(Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ ‖u.ofLp k‖₊) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ (‖u.ofLp k‖₊ : ℝ)) :=
    Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty NNReal.toReal fun _ _ ↦ rfl
  rw [hcoe]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
  exact Real.norm_eq_abs (u k)

/-- `linfNormObservable` is $1$-Lipschitz with respect to the Euclidean metric on $\mathbb{R}^n$. -/
theorem lipschitzWith_linfNormObservable {n : ℕ} :
    LipschitzWith 1 (linfNormObservable (n := n)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [NNReal.coe_one, one_mul, linfNormObservable_apply, Real.dist_eq]
  have h1 : |‖u.ofLp‖ - ‖v.ofLp‖| ≤ ‖u.ofLp - v.ofLp‖ := abs_norm_sub_norm_le u.ofLp v.ofLp
  have h2 : dist u.ofLp v.ofLp ≤ dist u v := by
    simpa only [NNReal.coe_one, one_mul] using
      (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ)).dist_le_mul u v
  simpa only [dist_eq_norm] using h1.trans h2

/-- `linfNormObservable` fails to be differentiable at `0` whenever `n ≠ 0`. -/
theorem not_differentiableAt_linfNormObservable_zero {n : ℕ} [NeZero n] :
    ¬ DifferentiableAt ℝ (linfNormObservable (n := n)) 0 := by
  intro hdiff
  let k₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k₀ (1 : ℝ)
  let ray : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ t • e₀
  have hray : DifferentiableAt ℝ ray 0 := differentiableAt_id.smul_const e₀
  have hdiff0 : DifferentiableAt ℝ (linfNormObservable (n := n)) (ray 0) := by
    simpa [ray] using hdiff
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ linfNormObservable (ray t)) 0 :=
    hdiff0.comp 0 hray
  have heq : (fun t : ℝ ↦ linfNormObservable (ray t)) = abs := by
    funext t
    have hnorm : ‖e₀.ofLp‖ = 1 := by
      change ‖(Pi.single k₀ (1 : ℝ) : Fin n → ℝ)‖ = 1
      rw [Pi.norm_single, norm_one]
    simp [ray, linfNormObservable_apply, WithLp.ofLp_smul, norm_smul, hnorm]
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

end ObservableExamples

section TrajectoriesAndInvariance

/-- Predicate expressing that `u : ℝ → ℝⁿ` is a global classical solution to the autonomous
system $\dot u(t) = f(u(t))$. -/
@[expose, nolint defsWithUnderscore]
def IsTrajectory {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, HasDerivAt u (f (u t)) t

/-- Unfolding equivalence for `IsTrajectory`. -/
theorem isTrajectory_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsTrajectory f u ↔ ∀ t : ℝ, HasDerivAt u (f (u t)) t := Iff.rfl

/-- Characterization of `IsTrajectory f u` via `HasDerivAt` at all times. -/
@[simp, grind =]
theorem isTrajectory_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsTrajectory f u ↔ ∀ t : ℝ, HasDerivAt u (f (u t)) t := Iff.rfl

/-- Every `IsTrajectory` satisfies `HasDerivAt u (f (u t)) t` at each `t : ℝ`. -/
theorem IsTrajectory.hasDerivAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u) (t : ℝ) :
    HasDerivAt u (f (u t)) t := hu t

/-- Every trajectory of an autonomous ODE is differentiable on `ℝ`. -/
theorem IsTrajectory.differentiable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u) :
    Differentiable ℝ u := fun t ↦ (hu t).differentiableAt

/-- Every trajectory of an autonomous ODE is continuous on `ℝ`. -/
theorem IsTrajectory.continuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u) :
    Continuous u := hu.differentiable.continuous

/-- The derivative `deriv u t` of a trajectory equals `f (u t)` at every `t : ℝ`. -/
theorem IsTrajectory.deriv_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u) (t : ℝ) :
    deriv u t = f (u t) := (hu t).deriv

/-- When the vector field `f` is continuous, every trajectory `u` is `C¹` on `ℝ`. -/
theorem IsTrajectory.contDiff_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) (hu : IsTrajectory f u) :
    ContDiff ℝ 1 u := by
  rw [contDiff_one_iff_deriv]
  refine ⟨hu.differentiable, ?_⟩
  have hderiv : deriv u = fun t ↦ f (u t) := funext hu.deriv_eq
  rw [hderiv]
  exact hf.comp hu.continuous

/-- Time-translation invariance on the left: `t ↦ u (s + t)` is a trajectory whenever `u` is. -/
theorem IsTrajectory.shift {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u) (s : ℝ) :
    IsTrajectory f (fun t ↦ u (s + t)) := by
  intro t
  have hlin : HasDerivAt (fun τ : ℝ ↦ s + τ) 1 t := (hasDerivAt_id t).const_add s
  have hcomp := (hu (s + t)).scomp t hlin
  simpa only [Function.comp_def, one_smul] using hcomp

/-- Time-translation invariance on the right: `t ↦ u (t + s)` is a trajectory whenever `u` is. -/
theorem IsTrajectory.shift_add {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u) (s : ℝ) :
    IsTrajectory f (fun t ↦ u (t + s)) := by
  simpa only [add_comm] using hu.shift s

/-- Forward invariance of a set `K ⊆ ℝⁿ` under the autonomous ODE `IsTrajectory f`: any
trajectory in `K` at time `t₀` remains in `K` for all `t ≥ t₀`. -/
@[expose, nolint defsWithUnderscore]
def IsForwardInvariant {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄, IsTrajectory f u →
    ∀ ⦃t₀ t : ℝ⦄, u t₀ ∈ K → t₀ ≤ t → u t ∈ K

/-- Unfolding equivalence for `IsForwardInvariant`. -/
theorem isForwardInvariant_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsForwardInvariant f K ↔
      ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄, IsTrajectory f u →
        ∀ ⦃t₀ t : ℝ⦄, u t₀ ∈ K → t₀ ≤ t → u t ∈ K := Iff.rfl

/-- Characterization of `IsForwardInvariant`. -/
theorem isForwardInvariant_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsForwardInvariant f K ↔
      ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄, IsTrajectory f u →
        ∀ ⦃t₀ t : ℝ⦄, u t₀ ∈ K → t₀ ≤ t → u t ∈ K := Iff.rfl

/-- A trajectory staying in a forward-invariant set `K` for all `θ ≤ 0` stays in `K` for all
times `t : ℝ`. -/
theorem IsForwardInvariant.mem_of_mem_Iic {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsForwardInvariant f K)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u)
    (hneg : ∀ θ ≤ (0 : ℝ), u θ ∈ K) (t : ℝ) : u t ∈ K := by
  rcases le_total t 0 with ht | ht
  · exact hneg t ht
  · exact hK hu (hneg 0 le_rfl) ht

end TrajectoriesAndInvariance

section HistoryOperators

/-- Infinite-horizon history segment $y_{t,\infty}(\theta) := y(t + \theta)$ for
$\theta \in (-\infty, 0]$. -/
@[nolint defsWithUnderscore]
def historyInfty {E : Type*} (y : ℝ → E) (t : ℝ) : Set.Iic (0 : ℝ) → E :=
  fun θ ↦ y (t + θ.1)

/-- Unfolding identity for `historyInfty`. -/
theorem historyInfty_def {E : Type*} (y : ℝ → E) (t : ℝ) :
    historyInfty y t = fun θ ↦ y (t + θ.1) := by rfl

/-- Evaluation rule for `historyInfty`. -/
@[simp, grind =]
theorem historyInfty_apply {E : Type*} (y : ℝ → E) (t : ℝ) (θ : Set.Iic (0 : ℝ)) :
    historyInfty y t θ = y (t + θ.1) := by rfl

/-- Shifting a trajectory by `t` reduces `historyInfty y t` to the history at `0`. -/
theorem historyInfty_shift {E : Type*} (y : ℝ → E) (t : ℝ) :
    historyInfty (fun s ↦ y (t + s)) 0 = historyInfty y t := by
  ext θ
  simp only [historyInfty_apply, zero_add]

/-- Finite-horizon $h$-history segment $y_{t,h}(\theta) := y(t + \theta)$ for
$\theta \in [-h, 0]$. -/
@[expose, nolint defsWithUnderscore]
def historySegment {E : Type*} (y : ℝ → E) (t h : ℝ) : Set.Icc (-h) 0 → E :=
  fun θ ↦ y (t + θ.1)

/-- Unfolding identity for `historySegment`. -/
theorem historySegment_def {E : Type*} (y : ℝ → E) (t h : ℝ) :
    historySegment y t h = fun θ ↦ y (t + θ.1) := by rfl

/-- Evaluation rule for `historySegment`. -/
@[simp, grind =]
theorem historySegment_apply {E : Type*} (y : ℝ → E) (t h : ℝ) (θ : Set.Icc (-h) 0) :
    historySegment y t h θ = y (t + θ.1) := by rfl

/-- Shifting a trajectory by `t` reduces `historySegment y t h` to the history at `0`. -/
theorem historySegment_shift {E : Type*} (y : ℝ → E) (t h : ℝ) :
    historySegment (fun s ↦ y (t + s)) 0 h = historySegment y t h := by
  ext θ
  simp only [historySegment_apply, zero_add]

/-- Restriction of an infinite-horizon history on $(-\infty, 0]$ to $[-h, 0]$. -/
@[nolint defsWithUnderscore]
def restrictHistory {E : Type*} (φ : Set.Iic (0 : ℝ) → E) (h : ℝ) : Set.Icc (-h) 0 → E :=
  fun θ ↦ φ ⟨θ.1, θ.2.2⟩

/-- Unfolding identity for `restrictHistory`. -/
theorem restrictHistory_def {E : Type*} (φ : Set.Iic (0 : ℝ) → E) (h : ℝ) :
    restrictHistory φ h = fun θ ↦ φ ⟨θ.1, θ.2.2⟩ := by rfl

/-- Evaluation rule for `restrictHistory`. -/
@[simp, grind =]
theorem restrictHistory_apply {E : Type*} (φ : Set.Iic (0 : ℝ) → E) (h : ℝ)
    (θ : Set.Icc (-h) 0) : restrictHistory φ h θ = φ ⟨θ.1, θ.2.2⟩ := by rfl

/-- Restricting `historyInfty y t` to $[-h, 0]$ recovers `historySegment y t h`. -/
@[simp, grind =]
theorem restrictHistory_historyInfty {E : Type*} (y : ℝ → E) (t h : ℝ) :
    restrictHistory (historyInfty y t) h = historySegment y t h := by rfl

/-- Continuous-map packaging of the finite-horizon history segment `historySegment y t h` when
`y` is continuous. -/
@[nolint defsWithUnderscore]
def historyContinuousMap {E : Type*} [TopologicalSpace E] {y : ℝ → E}
    (hy : Continuous y) (t h : ℝ) : C(Set.Icc (-h) 0, E) where
  toFun := historySegment y t h
  continuous_toFun := hy.comp (continuous_const.add continuous_subtype_val)

/-- Unfolding identity for `historyContinuousMap`. -/
theorem historyContinuousMap_def {E : Type*} [TopologicalSpace E] {y : ℝ → E}
    (hy : Continuous y) (t h : ℝ) :
    historyContinuousMap hy t h =
      ⟨historySegment y t h, hy.comp (continuous_const.add continuous_subtype_val)⟩ := by
  rfl

/-- Evaluation rule for `historyContinuousMap`. -/
@[simp, grind =]
theorem historyContinuousMap_apply {E : Type*} [TopologicalSpace E] {y : ℝ → E}
    (hy : Continuous y) (t h : ℝ) (θ : Set.Icc (-h) 0) :
    historyContinuousMap hy t h θ = y (t + θ.1) := by rfl

/-- Underlying function coercion of `historyContinuousMap` equals `historySegment`. -/
theorem coe_historyContinuousMap {E : Type*} [TopologicalSpace E] {y : ℝ → E}
    (hy : Continuous y) (t h : ℝ) :
    ⇑(historyContinuousMap hy t h) = historySegment y t h := by rfl

end HistoryOperators

section AdmissibleHistories

/-- The infinite-horizon admissible history set $\mathcal{H}_\infty$ consisting of functions
$\phi : (-\infty, 0] \to \mathbb{R}^m$ realized as $b(u(\cdot))$ along a trajectory $u$
remaining in $K$ on $(-\infty, 0]$. -/
@[expose, nolint defsWithUnderscore]
def admissibleHistoriesInfty {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Set.Iic (0 : ℝ) → EuclideanSpace ℝ (Fin m)) :=
  {φ | ∃ u : ℝ → EuclideanSpace ℝ (Fin n),
    IsTrajectory f u ∧ (∀ t ≤ (0 : ℝ), u t ∈ K) ∧ ∀ θ : Set.Iic (0 : ℝ), φ θ = b (u θ.1)}

/-- Unfolding identity for `admissibleHistoriesInfty`. -/
theorem admissibleHistoriesInfty_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    admissibleHistoriesInfty f b K =
      {φ | ∃ u : ℝ → EuclideanSpace ℝ (Fin n),
        IsTrajectory f u ∧ (∀ t ≤ (0 : ℝ), u t ∈ K) ∧
          ∀ θ : Set.Iic (0 : ℝ), φ θ = b (u θ.1)} := by rfl

/-- Membership characterization for `admissibleHistoriesInfty`. -/
@[simp, grind =]
theorem mem_admissibleHistoriesInfty_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (φ : Set.Iic (0 : ℝ) → EuclideanSpace ℝ (Fin m)) :
    φ ∈ admissibleHistoriesInfty f b K ↔
      ∃ u : ℝ → EuclideanSpace ℝ (Fin n),
        IsTrajectory f u ∧ (∀ t ≤ (0 : ℝ), u t ∈ K) ∧
          ∀ θ : Set.Iic (0 : ℝ), φ θ = b (u θ.1) := Iff.rfl

/-- The finite-horizon admissible history set $\mathcal{H}_h$ obtained by restricting
$\mathcal{H}_\infty$ to $[-h, 0]$. -/
@[nolint defsWithUnderscore]
def admissibleHistories {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    Set (Set.Icc (-h) 0 → EuclideanSpace ℝ (Fin m)) :=
  {ψ | ∃ φ ∈ admissibleHistoriesInfty f b K, restrictHistory φ h = ψ}

/-- Unfolding identity for `admissibleHistories`. -/
theorem admissibleHistories_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    admissibleHistories f b K h =
      {ψ | ∃ φ ∈ admissibleHistoriesInfty f b K, restrictHistory φ h = ψ} := by rfl

/-- Membership characterization for `admissibleHistories`. -/
@[simp, grind =]
theorem mem_admissibleHistories_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ)
    (ψ : Set.Icc (-h) 0 → EuclideanSpace ℝ (Fin m)) :
    ψ ∈ admissibleHistories f b K h ↔
      ∃ φ ∈ admissibleHistoriesInfty f b K, restrictHistory φ h = ψ := Iff.rfl

/-- Direct trajectory characterization of membership in `admissibleHistories`. -/
theorem mem_admissibleHistories_iff_exists_trajectory {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ)
    (ψ : Set.Icc (-h) 0 → EuclideanSpace ℝ (Fin m)) :
    ψ ∈ admissibleHistories f b K h ↔
      ∃ u : ℝ → EuclideanSpace ℝ (Fin n),
        IsTrajectory f u ∧ (∀ t ≤ (0 : ℝ), u t ∈ K) ∧
          ∀ θ : Set.Icc (-h) 0, ψ θ = b (u θ.1) := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rcases (mem_admissibleHistoriesInfty_iff f b K φ).mp hφ with ⟨u, hu, hK, hφu⟩
    exact ⟨u, hu, hK, fun θ ↦ hφu ⟨θ.1, θ.2.2⟩⟩
  · rintro ⟨u, hu, hK, hψ⟩
    refine ⟨fun θ ↦ b (u θ.1), ?_, ?_⟩
    · exact (mem_admissibleHistoriesInfty_iff f b K _).mpr ⟨u, hu, hK, fun _ ↦ rfl⟩
    · ext θ i
      exact congrArg (fun v ↦ v i) (hψ θ).symm

/-- Restricting an element of `admissibleHistoriesInfty` produces an element of
`admissibleHistories`. -/
theorem restrictHistory_mem_admissibleHistories {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {φ : Set.Iic (0 : ℝ) → EuclideanSpace ℝ (Fin m)}
    (hφ : φ ∈ admissibleHistoriesInfty f b K) (h : ℝ) :
    restrictHistory φ h ∈ admissibleHistories f b K h :=
  ⟨φ, hφ, rfl⟩

/-- The infinite-horizon observable history at `t = 0` belongs to `admissibleHistoriesInfty`
whenever `u` remains in `K` for all nonpositive times. -/
theorem historyInfty_zero_mem_admissibleHistoriesInfty {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin n))} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsTrajectory f u) (hK : ∀ t ≤ (0 : ℝ), u t ∈ K) :
    historyInfty (fun t ↦ b (u t)) 0 ∈ admissibleHistoriesInfty f b K :=
  ⟨u, hu, hK, fun θ ↦ by simp only [historyInfty_apply, zero_add]⟩

/-- The finite-horizon observable history segment at `t = 0` belongs to `admissibleHistories`
whenever `u` remains in `K` for all nonpositive times. -/
theorem historySegment_zero_mem_admissibleHistories {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin n))} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsTrajectory f u) (hK : ∀ t ≤ (0 : ℝ), u t ∈ K) (h : ℝ) :
    historySegment (fun t ↦ b (u t)) 0 h ∈ admissibleHistories f b K h := by
  rw [← restrictHistory_historyInfty (fun t ↦ b (u t)) 0 h]
  exact restrictHistory_mem_admissibleHistories
    (historyInfty_zero_mem_admissibleHistoriesInfty b hu hK) h

/-- By autonomous time-shift invariance, `historyInfty (fun s ↦ b (u s)) t` belongs to
`admissibleHistoriesInfty` whenever `u s ∈ K` for all `s ≤ t`. -/
theorem historyInfty_mem_admissibleHistoriesInfty_of_forall_mem {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin n))} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsTrajectory f u) {t : ℝ} (ht : ∀ s ≤ t, u s ∈ K) :
    historyInfty (fun s ↦ b (u s)) t ∈ admissibleHistoriesInfty f b K := by
  refine ⟨fun s ↦ u (t + s), hu.shift t, ?_, fun θ ↦ rfl⟩
  intro s hs
  exact ht (t + s) (add_le_of_nonpos_right hs)

/-- By autonomous time-shift invariance, `historySegment (fun s ↦ b (u s)) t h` belongs to
`admissibleHistories` whenever `u s ∈ K` for all `s ≤ t`. -/
theorem historySegment_mem_admissibleHistories_of_forall_mem {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin n))} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsTrajectory f u) {t : ℝ} (ht : ∀ s ≤ t, u s ∈ K) (h : ℝ) :
    historySegment (fun s ↦ b (u s)) t h ∈ admissibleHistories f b K h := by
  rw [← restrictHistory_historyInfty (fun s ↦ b (u s)) t h]
  exact restrictHistory_mem_admissibleHistories
    (historyInfty_mem_admissibleHistoriesInfty_of_forall_mem b hu ht) h

/-- If `K` is forward-invariant under `f` and `u` remains in `K` for `θ ≤ 0`, then
`historyInfty (fun s ↦ b (u s)) t` belongs to `admissibleHistoriesInfty` for every `t : ℝ`. -/
theorem historyInfty_mem_admissibleHistoriesInfty_of_isForwardInvariant {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsForwardInvariant f K)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u)
    (hneg : ∀ θ ≤ (0 : ℝ), u θ ∈ K) (t : ℝ) :
    historyInfty (fun s ↦ b (u s)) t ∈ admissibleHistoriesInfty f b K :=
  historyInfty_mem_admissibleHistoriesInfty_of_forall_mem b hu
    fun s _ ↦ hK.mem_of_mem_Iic hu hneg s

/-- If `K` is forward-invariant under `f` and `u` remains in `K` for `θ ≤ 0`, then
`historySegment (fun s ↦ b (u s)) t h` belongs to `admissibleHistories` for every `t : ℝ`. -/
theorem historySegment_mem_admissibleHistories_of_isForwardInvariant {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsForwardInvariant f K)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u)
    (hneg : ∀ θ ≤ (0 : ℝ), u θ ∈ K) (t h : ℝ) :
    historySegment (fun s ↦ b (u s)) t h ∈ admissibleHistories f b K h :=
  historySegment_mem_admissibleHistories_of_forall_mem b hu
    (fun s _ ↦ hK.mem_of_mem_Iic hu hneg s) h

end AdmissibleHistories

section HarmonicBenchmark

/-- Planar harmonic rotation vector field $(u_0, u_1) \mapsto (-u_1, u_0)$ on $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def harmonicRotationVec (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u 1, u 0]

/-- Unfolding identity for `harmonicRotationVec`. -/
theorem harmonicRotationVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    harmonicRotationVec u = WithLp.toLp 2 ![-u 1, u 0] := by rfl

/-- First coordinate of `harmonicRotationVec u`. -/
@[simp, grind =]
theorem harmonicRotationVec_zero (u : EuclideanSpace ℝ (Fin 2)) :
    harmonicRotationVec u 0 = -u 1 := by rfl

/-- Second coordinate of `harmonicRotationVec u`. -/
@[simp, grind =]
theorem harmonicRotationVec_one (u : EuclideanSpace ℝ (Fin 2)) :
    harmonicRotationVec u 1 = u 0 := by rfl

/-- The planar harmonic rotation field is everywhere orthogonal to the position vector. -/
theorem inner_harmonicRotationVec_eq_zero (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (harmonicRotationVec u) = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    harmonicRotationVec_zero, harmonicRotationVec_one]
  ring

/-- The closed unit disk in $\mathbb{R}^2$ is compact. -/
theorem isCompact_unitDisk :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isCompact_closedBall 0 1

/-- Every trajectory of the planar harmonic rotation vector field has constant Euclidean norm. -/
theorem norm_const_of_isTrajectory_harmonicRotationVec
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : IsTrajectory harmonicRotationVec u)
    (t₀ t : ℝ) : ‖u t‖ = ‖u t₀‖ := by
  let g : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hd := (hu s).norm_sq
    rw [inner_harmonicRotationVec_eq_zero (u s), mul_zero] at hd
    exact hd
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hg_zero : ∀ s : ℝ, deriv g s = 0 := fun s ↦ (hg_deriv s).deriv
  have hsq : g t = g t₀ := is_const_of_deriv_eq_zero hg_diff hg_zero t t₀
  have hnorm_sq : ‖u t‖ ^ 2 = ‖u t₀‖ ^ 2 := hsq
  exact (sq_eq_sq₀ (norm_nonneg (u t)) (norm_nonneg (u t₀))).mp hnorm_sq

/-- The compact unit disk is forward-invariant under the planar harmonic rotation vector field. -/
theorem isForwardInvariant_harmonicRotationVec_unitDisk :
    IsForwardInvariant harmonicRotationVec
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro u hu t₀ t ht₀ _
  simpa only [Metric.mem_closedBall, dist_zero_right,
    norm_const_of_isTrajectory_harmonicRotationVec hu t₀ t] using ht₀

/-- The periodic circular trajectory $t \mapsto (\cos t, \sin t)$ on $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def harmonicCosSin (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- Unfolding identity for `harmonicCosSin`. -/
theorem harmonicCosSin_def (t : ℝ) :
    harmonicCosSin t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by rfl

/-- First coordinate of `harmonicCosSin t`. -/
@[simp, grind =]
theorem harmonicCosSin_zero (t : ℝ) : harmonicCosSin t 0 = Real.cos t := by rfl

/-- Second coordinate of `harmonicCosSin t`. -/
@[simp, grind =]
theorem harmonicCosSin_one (t : ℝ) : harmonicCosSin t 1 = Real.sin t := by rfl

/-- Periodicity of `harmonicCosSin` with period $2\pi$. -/
theorem harmonicCosSin_periodic (t : ℝ) :
    harmonicCosSin (t + 2 * Real.pi) = harmonicCosSin t := by
  ext i
  fin_cases i
  · simp [Real.cos_add_two_pi]
  · simp [Real.sin_add_two_pi]

/-- `harmonicCosSin` is an autonomous trajectory of `harmonicRotationVec`. -/
theorem isTrajectory_harmonicCosSin : IsTrajectory harmonicRotationVec harmonicCosSin := by
  intro t
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ Real.cos s • e₀ + Real.sin s • e₁)
      ((-Real.sin t) • e₀ + (Real.cos t) • e₁) t :=
    ((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁)
  have hfun : (fun s : ℝ ↦ Real.cos s • e₀ + Real.sin s • e₁) = harmonicCosSin := by
    funext s
    ext i
    fin_cases i <;> simp [harmonicCosSin, e₀, e₁]
  have hval : (-Real.sin t) • e₀ + (Real.cos t) • e₁ =
      harmonicRotationVec (harmonicCosSin t) := by
    ext i
    fin_cases i <;> simp [harmonicRotationVec, harmonicCosSin, e₀, e₁]
  rwa [hfun, hval] at hd

/-- `harmonicCosSin t` lies on the unit circle and hence inside the unit disk for all `t`. -/
theorem harmonicCosSin_mem_unitDisk (t : ℝ) :
    harmonicCosSin t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, harmonicCosSin_zero, harmonicCosSin_one,
    Real.cos_sq_add_sin_sq]

/-- First-coordinate observable $\mathbb{R}^2 \to \mathbb{R}^1$ used to exhibit non-constant
admissible histories for planar harmonic rotation. -/
@[nolint defsWithUnderscore]
noncomputable def harmonicFirstCoordObservable (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![componentObservable 0 u]

/-- Evaluation rule for `harmonicFirstCoordObservable`. -/
@[simp, grind =]
theorem harmonicFirstCoordObservable_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    harmonicFirstCoordObservable u i = u 0 := by
  fin_cases i
  rfl

/-- Nonemptiness of the infinite-horizon admissible history set for `harmonicRotationVec` on
the compact unit disk. -/
theorem admissibleHistoriesInfty_harmonicRotationVec_nonempty :
    (admissibleHistoriesInfty harmonicRotationVec harmonicFirstCoordObservable
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty :=
  ⟨historyInfty (fun t ↦ harmonicFirstCoordObservable (harmonicCosSin t)) 0,
    historyInfty_zero_mem_admissibleHistoriesInfty harmonicFirstCoordObservable
      isTrajectory_harmonicCosSin fun t _ ↦ harmonicCosSin_mem_unitDisk t⟩

/-- Nonemptiness of the finite-horizon admissible history set for `harmonicRotationVec` on the
compact unit disk for every `h : ℝ`. -/
theorem admissibleHistories_harmonicRotationVec_nonempty (h : ℝ) :
    (admissibleHistories harmonicRotationVec harmonicFirstCoordObservable
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) h).Nonempty :=
  ⟨historySegment (fun t ↦ harmonicFirstCoordObservable (harmonicCosSin t)) 0 h,
    historySegment_zero_mem_admissibleHistories harmonicFirstCoordObservable
      isTrajectory_harmonicCosSin (fun t _ ↦ harmonicCosSin_mem_unitDisk t) h⟩

/-- The infinite-horizon admissible history of `harmonicCosSin` at `t = 0` is non-constant and
distinct from the admissible history at `t = π`. -/
theorem harmonicCosSin_historyInfty_nontrivial :
    let y : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ harmonicFirstCoordObservable (harmonicCosSin t)
    historyInfty y 0 ∈ admissibleHistoriesInfty harmonicRotationVec
      harmonicFirstCoordObservable (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    historyInfty y Real.pi ∈ admissibleHistoriesInfty harmonicRotationVec
      harmonicFirstCoordObservable (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    historyInfty y 0 ≠ historyInfty y Real.pi ∧
    historyInfty y 0 ⟨0, le_rfl⟩ ≠ historyInfty y 0 ⟨-Real.pi, neg_nonpos.mpr Real.pi_nonneg⟩ := by
  let y : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ harmonicFirstCoordObservable (harmonicCosSin t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact historyInfty_mem_admissibleHistoriesInfty_of_isForwardInvariant
      harmonicFirstCoordObservable isForwardInvariant_harmonicRotationVec_unitDisk
      isTrajectory_harmonicCosSin (fun t _ ↦ harmonicCosSin_mem_unitDisk t) 0
  · exact historyInfty_mem_admissibleHistoriesInfty_of_isForwardInvariant
      harmonicFirstCoordObservable isForwardInvariant_harmonicRotationVec_unitDisk
      isTrajectory_harmonicCosSin (fun t _ ↦ harmonicCosSin_mem_unitDisk t) Real.pi
  · intro heq
    have h0 := congrArg (fun φ ↦ φ ⟨0, le_rfl⟩ 0) heq
    simp only [historyInfty_apply, add_zero, harmonicFirstCoordObservable_apply,
      harmonicCosSin_zero, Real.cos_zero, Real.cos_pi] at h0
    linarith
  · intro heq
    have h0 := congrArg (fun v ↦ v 0) heq
    simp only [historyInfty_apply, zero_add, harmonicFirstCoordObservable_apply,
      harmonicCosSin_zero, Real.cos_neg, Real.cos_zero, Real.cos_pi] at h0
    linarith

/-- For every `h ≥ 0`, the finite-horizon admissible histories at `t = 0` and `t = π` are
distinct, and for `h > 0` the history segment at `t = 0` is non-constant. -/
theorem harmonicCosSin_historySegment_nontrivial {h : ℝ} (hh : 0 ≤ h) :
    let y : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ harmonicFirstCoordObservable (harmonicCosSin t)
    historySegment y 0 h ∈ admissibleHistories harmonicRotationVec
      harmonicFirstCoordObservable (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) h ∧
    historySegment y Real.pi h ∈ admissibleHistories harmonicRotationVec
      harmonicFirstCoordObservable (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) h ∧
    historySegment y 0 h ≠ historySegment y Real.pi h ∧
    (0 < h → ∃ θ : Set.Icc (-h) 0,
      historySegment y 0 h ⟨0, neg_nonpos.mpr hh, le_rfl⟩ ≠ historySegment y 0 h θ) := by
  let y : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ harmonicFirstCoordObservable (harmonicCosSin t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact historySegment_mem_admissibleHistories_of_isForwardInvariant
      harmonicFirstCoordObservable isForwardInvariant_harmonicRotationVec_unitDisk
      isTrajectory_harmonicCosSin (fun t _ ↦ harmonicCosSin_mem_unitDisk t) 0 h
  · exact historySegment_mem_admissibleHistories_of_isForwardInvariant
      harmonicFirstCoordObservable isForwardInvariant_harmonicRotationVec_unitDisk
      isTrajectory_harmonicCosSin (fun t _ ↦ harmonicCosSin_mem_unitDisk t) Real.pi h
  · intro heq
    have h0 := congrArg (fun ψ ↦ ψ ⟨0, neg_nonpos.mpr hh, le_rfl⟩ 0) heq
    simp only [historySegment_apply, add_zero, harmonicFirstCoordObservable_apply,
      harmonicCosSin_zero, Real.cos_zero, Real.cos_pi] at h0
    linarith
  · intro hpos
    let δ : ℝ := min h 1
    have hδ_pos : 0 < δ := lt_min hpos one_pos
    have hδ_le_h : δ ≤ h := min_le_left h 1
    have hδ_le_pi : δ ≤ Real.pi := (min_le_right h 1).trans (by linarith [Real.two_le_pi])
    refine ⟨⟨-δ, neg_le_neg hδ_le_h, neg_nonpos.mpr hδ_pos.le⟩, ?_⟩
    intro heq
    have h0 := congrArg (fun v ↦ v 0) heq
    simp only [historySegment_apply, zero_add, harmonicFirstCoordObservable_apply,
      harmonicCosSin_zero, Real.cos_zero, Real.cos_neg] at h0
    have hlt : Real.cos δ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ_pos.le, hδ_le_pi⟩ hδ_pos
    rw [Real.cos_zero] at hlt
    linarith

end HarmonicBenchmark

end Papers.arxiv_2603_20641
