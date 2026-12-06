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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2603_20641.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Basic

/-!
# Nonlinear Systems and Diminishing Ambiguity

This module formalizes Section 4 of `arXiv:2603.20641v1` under standard Lean axioms.

## Main declarations

- Right-hand observable derivatives and Lie derivatives along autonomous vector fields:
  `rightDeriv`, `lieDeriv`, and `hasDerivAt_observable_of_isTrajectory`, establishing
  $\dot y(t^+) = \ell(u(t)) = Db(u(t))A(u(t))$ whenever $b$ is differentiable at $u(t)$.
- Definition 4.1 (`IsHistoryDeterministic`, `IsGlobalHistoryDeterministic`) and Proposition 4.2
  (`isHistoryDeterministic_of_contDiff`), showing $T$-history determinism for every $T > 0$
  whenever $b \in C^1(\mathbb{R}^n; \mathbb{R}^m)$, together with a sharpness counterexample
  (`not_isHistoryDeterministic_reluFirstCoord_pi`) for a non-differentiable Lipschitz observable
  on the compact unit disk.
- Definition 4.3 (`HasDiminishingAmbiguityWith`, `HasDiminishingAmbiguity`) and Theorem 4.4
  (`exists_observable_dynamics_of_diminishingAmbiguity`), constructing both the exact
  infinite-horizon closure operator $L_\infty : \mathcal{H}_\infty \to \mathbb{R}^m$ and the
  approximate finite-memory closure maps $L_h : \mathcal{H}_h \to \mathbb{R}^m$ with
  exponential error bound $C e^{-\alpha h}$.
- Nonlinear benchmarks (`dampedCubicSpiralVec` on the compact unit disk
  `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`, and the nonlinear limit-cycle system
  `stuartLandauVec` on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2` with non-injective
  projection observable `harmonicFirstCoordObservable`), proving compactness, forward invariance,
  diminishing ambiguity, and nontrivial non-constant global admissible trajectories.

## Source correspondence

- Section 4 (Eqs. (22)–(23)) of `arXiv:2603.20641v1`: right derivative
  $\dot y(0^+)$ and Lie derivative $\ell(u) = Db(u)A(u)$.
- Subsection 4.1 (Definition 4.1 and Proposition 4.2) of `arXiv:2603.20641v1`:
  $T$-history determinism and sufficiency of $C^1$ regularity.
- Subsection 4.2 (Definition 4.3 and Theorem 4.4,
  Eqs. (25)–(28)) of `arXiv:2603.20641v1`: diminishing ambiguity and
  existence of infinite- and finite-memory observable dynamics.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20641

section RightAndLieDerivatives

/-- The right-hand derivative $\dot y(t^+)$ of a curve $y : \mathbb{R} \to E$ at time $t$,
formalized as `derivWithin y (Set.Ici t) t`. -/
@[nolint defsWithUnderscore]
noncomputable def rightDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (t : ℝ) : E :=
  derivWithin y (Set.Ici t) t

/-- Unfolding identity for `rightDeriv`. -/
theorem rightDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : ℝ → E) :
    rightDeriv y = fun t ↦ derivWithin y (Set.Ici t) t := by
  unfold rightDeriv
  rfl

/-- Evaluation rule for `rightDeriv`. -/
@[simp, grind =]
theorem rightDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (t : ℝ) : rightDeriv y t = derivWithin y (Set.Ici t) t := by
  unfold rightDeriv
  rfl

/-- If `y` has right derivative `y'` on `Set.Ici t` at `t`, then `rightDeriv y t = y'`. -/
theorem rightDeriv_eq_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {y' : E} {t : ℝ} (hy : HasDerivWithinAt y y' (Set.Ici t) t) :
    rightDeriv y t = y' :=
  hy.derivWithin (uniqueDiffWithinAt_Ici t)

/-- When `y` is differentiable at `t`, `rightDeriv y t` agrees with the two-sided derivative
`deriv y t`. -/
theorem rightDeriv_eq_deriv_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y : ℝ → E} {t : ℝ} (hy : DifferentiableAt ℝ y t) :
    rightDeriv y t = deriv y t :=
  rightDeriv_eq_of_hasDerivWithinAt hy.hasDerivAt.hasDerivWithinAt

/-- The right-hand derivative of a constant curve is zero. -/
theorem rightDeriv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (t : ℝ) : rightDeriv (fun _ : ℝ ↦ c) t = 0 := by
  rw [rightDeriv_eq_deriv_of_differentiableAt (differentiableAt_const c)]
  exact deriv_const t c

/-- Local right-hand congruence preserves `rightDeriv`. -/
theorem rightDeriv_congr_eventually_nhdsWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y₁ y₂ : ℝ → E} {t : ℝ} (h : y₁ =ᶠ[nhdsWithin t (Set.Ici t)] y₂) :
    rightDeriv y₁ t = rightDeriv y₂ t :=
  h.derivWithin_eq (h.self_of_nhdsWithin le_rfl)

/-- Time-shifting a curve by `t` reduces `rightDeriv y t` to the right-hand derivative at `0`. -/
theorem rightDeriv_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (t : ℝ) : rightDeriv (fun s ↦ y (t + s)) 0 = rightDeriv y t := by
  by_cases hy : DifferentiableWithinAt ℝ y (Set.Ici t) t
  · have hg : DifferentiableWithinAt ℝ (fun s : ℝ ↦ t + s) (Set.Ici (0 : ℝ)) 0 :=
      (differentiableAt_id.const_add t).differentiableWithinAt
    have hmap : Set.MapsTo (fun s : ℝ ↦ t + s) (Set.Ici (0 : ℝ)) (Set.Ici t) := by
      intro s hs
      exact le_add_of_nonneg_right hs
    have hy0 : DifferentiableWithinAt ℝ y (Set.Ici t) (t + 0) := by
      simpa only [add_zero] using hy
    rw [rightDeriv_apply, rightDeriv_apply]
    change derivWithin (y ∘ fun s : ℝ ↦ t + s) (Set.Ici (0 : ℝ)) 0 = derivWithin y (Set.Ici t) t
    rw [derivWithin.scomp (0 : ℝ) hy0 hg hmap]
    have hderiv_g : derivWithin (fun s : ℝ ↦ t + s) (Set.Ici (0 : ℝ)) 0 = 1 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ t + s) 1 (Set.Ici (0 : ℝ)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add t).hasDerivWithinAt
      exact hd.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
    rw [hderiv_g, one_smul, add_zero]
  · have hy_shift : ¬ DifferentiableWithinAt ℝ (fun s : ℝ ↦ y (t + s)) (Set.Ici (0 : ℝ)) 0 := by
      intro hshift
      apply hy
      have hg : DifferentiableWithinAt ℝ (fun τ : ℝ ↦ -t + τ) (Set.Ici t) t :=
        (differentiableAt_id.const_add (-t)).differentiableWithinAt
      have hmap : Set.MapsTo (fun τ : ℝ ↦ -t + τ) (Set.Ici t) (Set.Ici (0 : ℝ)) := by
        intro τ hτ
        change 0 ≤ -t + τ
        linarith [show t ≤ τ from hτ]
      have hshift0 :
          DifferentiableWithinAt ℝ (fun s : ℝ ↦ y (t + s)) (Set.Ici (0 : ℝ)) (-t + t) := by
        simpa only [neg_add_cancel] using hshift
      have hcomp := hshift0.comp t hg hmap
      have heq : (fun s : ℝ ↦ y (t + s)) ∘ (fun τ : ℝ ↦ -t + τ) = y := by
        funext τ
        simp only [Function.comp_def, add_neg_cancel_left]
      rwa [heq] at hcomp
    rw [rightDeriv_apply, rightDeriv_apply,
      derivWithin_zero_of_not_differentiableWithinAt hy_shift,
      derivWithin_zero_of_not_differentiableWithinAt hy]

/-- The Lie derivative $\ell(u) := Db(u)A(u)$ of an observable $b : \mathbb{R}^n \to \mathbb{R}^m$
along an autonomous vector field $f : \mathbb{R}^n \to \mathbb{R}^n$ (Eq. (23)). -/
@[nolint defsWithUnderscore]
noncomputable def lieDeriv {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  fderiv ℝ b u (f u)

/-- Unfolding identity for `lieDeriv`. -/
theorem lieDeriv_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    lieDeriv f b = fun u ↦ fderiv ℝ b u (f u) := by
  unfold lieDeriv
  rfl

/-- Evaluation rule for `lieDeriv`. -/
@[simp, grind =]
theorem lieDeriv_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) :
    lieDeriv f b u = fderiv ℝ b u (f u) := by
  unfold lieDeriv
  rfl

/-- Chain rule along a trajectory: if `u` is a trajectory of `f` and `b` is differentiable at
`u t`, then `s ↦ b (u s)` has derivative `lieDeriv f b (u t)` at `t`. -/
theorem hasDerivAt_observable_of_isTrajectory {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u)
    {t : ℝ} (hb : DifferentiableAt ℝ b (u t)) :
    HasDerivAt (fun s ↦ b (u s)) (lieDeriv f b (u t)) t := by
  simpa only [Function.comp_def, lieDeriv_apply] using hb.hasFDerivAt.comp_hasDerivAt t (hu t)

/-- The two-sided derivative of `s ↦ b (u s)` at `t` equals `lieDeriv f b (u t)` whenever `b` is
differentiable at `u t`. -/
theorem deriv_observable_eq_lieDeriv {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u)
    {t : ℝ} (hb : DifferentiableAt ℝ b (u t)) :
    deriv (fun s ↦ b (u s)) t = lieDeriv f b (u t) :=
  (hasDerivAt_observable_of_isTrajectory hu hb).deriv

/-- The right-hand derivative $\dot y(t^+)$ of `s ↦ b (u s)` at `t` equals `lieDeriv f b (u t)`
whenever `b` is differentiable at `u t`. -/
theorem rightDeriv_observable_eq_lieDeriv {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u)
    {t : ℝ} (hb : DifferentiableAt ℝ b (u t)) :
    rightDeriv (fun s ↦ b (u s)) t = lieDeriv f b (u t) :=
  rightDeriv_eq_of_hasDerivWithinAt (hasDerivAt_observable_of_isTrajectory hu hb).hasDerivWithinAt

/-- At `t = 0`, $\dot y(0^+) = \ell(u(0))$ whenever `b` is differentiable at `u 0`. -/
theorem rightDeriv_observable_zero_eq_lieDeriv {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory f u)
    (hb : DifferentiableAt ℝ b (u 0)) :
    rightDeriv (fun s ↦ b (u s)) 0 = lieDeriv f b (u 0) :=
  rightDeriv_observable_eq_lieDeriv hu hb

end RightAndLieDerivatives

section HistoryDeterminism

/-- Definition 4.1 (Subsection 4.1 of `arXiv:2603.20641v1`):
$T$-history determinism of the observable dynamics on `K`. Any two trajectories remaining in `K`
for `t ≤ 0` whose observables agree on `[-T, 0]` have identical right-hand derivatives at `0`. -/
@[nolint defsWithUnderscore]
def IsHistoryDeterministic {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) : Prop :=
  ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
    IsTrajectory f u₁ → IsTrajectory f u₂ →
    (∀ t ≤ (0 : ℝ), u₁ t ∈ K) → (∀ t ≤ (0 : ℝ), u₂ t ∈ K) →
    (∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) →
    rightDeriv (fun t ↦ b (u₁ t)) 0 = rightDeriv (fun t ↦ b (u₂ t)) 0

/-- Unfolding equivalence for `IsHistoryDeterministic`. -/
theorem isHistoryDeterministic_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    IsHistoryDeterministic f b K T ↔
      ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
        IsTrajectory f u₁ → IsTrajectory f u₂ →
        (∀ t ≤ (0 : ℝ), u₁ t ∈ K) → (∀ t ≤ (0 : ℝ), u₂ t ∈ K) →
        (∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) →
        rightDeriv (fun t ↦ b (u₁ t)) 0 = rightDeriv (fun t ↦ b (u₂ t)) 0 := Iff.rfl

/-- Characterization of `IsHistoryDeterministic`. -/
@[simp, grind =]
theorem isHistoryDeterministic_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    IsHistoryDeterministic f b K T ↔
      ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
        IsTrajectory f u₁ → IsTrajectory f u₂ →
        (∀ t ≤ (0 : ℝ), u₁ t ∈ K) → (∀ t ≤ (0 : ℝ), u₂ t ∈ K) →
        (∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) →
        rightDeriv (fun t ↦ b (u₁ t)) 0 = rightDeriv (fun t ↦ b (u₂ t)) 0 := Iff.rfl

/-- Global-in-time variant of $T$-history determinism requiring trajectories to remain in `K`
for all `t : ℝ`. -/
@[nolint defsWithUnderscore]
def IsGlobalHistoryDeterministic {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) : Prop :=
  ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
    IsTrajectory f u₁ → IsTrajectory f u₂ →
    (∀ t : ℝ, u₁ t ∈ K) → (∀ t : ℝ, u₂ t ∈ K) →
    (∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) →
    rightDeriv (fun t ↦ b (u₁ t)) 0 = rightDeriv (fun t ↦ b (u₂ t)) 0

/-- Unfolding equivalence for `IsGlobalHistoryDeterministic`. -/
theorem isGlobalHistoryDeterministic_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    IsGlobalHistoryDeterministic f b K T ↔
      ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
        IsTrajectory f u₁ → IsTrajectory f u₂ →
        (∀ t : ℝ, u₁ t ∈ K) → (∀ t : ℝ, u₂ t ∈ K) →
        (∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) →
        rightDeriv (fun t ↦ b (u₁ t)) 0 = rightDeriv (fun t ↦ b (u₂ t)) 0 := Iff.rfl

/-- Characterization of `IsGlobalHistoryDeterministic`. -/
@[simp, grind =]
theorem isGlobalHistoryDeterministic_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    IsGlobalHistoryDeterministic f b K T ↔
      ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
        IsTrajectory f u₁ → IsTrajectory f u₂ →
        (∀ t : ℝ, u₁ t ∈ K) → (∀ t : ℝ, u₂ t ∈ K) →
        (∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) →
        rightDeriv (fun t ↦ b (u₁ t)) 0 = rightDeriv (fun t ↦ b (u₂ t)) 0 := Iff.rfl

/-- When `K` is forward-invariant under `f`, `IsHistoryDeterministic` and
`IsGlobalHistoryDeterministic` are equivalent. -/
theorem isHistoryDeterministic_iff_global_of_isForwardInvariant {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsForwardInvariant f K) (T : ℝ) :
    IsHistoryDeterministic f b K T ↔ IsGlobalHistoryDeterministic f b K T := by
  constructor
  · intro hdet u₁ u₂ hu₁ hu₂ h1 h2 heq
    exact hdet hu₁ hu₂ (fun t _ ↦ h1 t) (fun t _ ↦ h2 t) heq
  · intro hglob u₁ u₂ hu₁ hu₂ h1 h2 heq
    exact hglob hu₁ hu₂ (hK.mem_of_mem_Iic hu₁ h1) (hK.mem_of_mem_Iic hu₂ h2) heq

/-- $T$-history determinism is monotone in the history length `T`: longer observed history
preserves determinism. -/
theorem IsHistoryDeterministic.mono {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (hdet : IsHistoryDeterministic f b K T₁) :
    IsHistoryDeterministic f b K T₂ := by
  intro u₁ u₂ hu₁ hu₂ h1 h2 heq
  refine hdet hu₁ hu₂ h1 h2 fun t ht ↦ heq t ⟨?_, ht.2⟩
  linarith [ht.1]

/-- Autonomous time-translation of $T$-history determinism to an arbitrary time `t : ℝ`. -/
theorem IsHistoryDeterministic.eq_rightDeriv_at {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hdet : IsHistoryDeterministic f b K T)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₁ : IsTrajectory f u₁) (hu₂ : IsTrajectory f u₂)
    {t : ℝ} (h1 : ∀ s ≤ t, u₁ s ∈ K) (h2 : ∀ s ≤ t, u₂ s ∈ K)
    (heq : ∀ s ∈ Set.Icc (t - T) t, b (u₁ s) = b (u₂ s)) :
    rightDeriv (fun s ↦ b (u₁ s)) t = rightDeriv (fun s ↦ b (u₂ s)) t := by
  rw [← rightDeriv_shift (fun s ↦ b (u₁ s)) t, ← rightDeriv_shift (fun s ↦ b (u₂ s)) t]
  refine hdet (hu₁.shift t) (hu₂.shift t) ?_ ?_ ?_
  · intro τ hτ
    exact h1 (t + τ) (add_le_of_nonpos_right hτ)
  · intro τ hτ
    exact h2 (t + τ) (add_le_of_nonpos_right hτ)
  · intro τ hτ
    refine heq (t + τ) ⟨?_, add_le_of_nonpos_right hτ.2⟩
    linarith [hτ.1]

/-- Differentiability of `b` implies $T$-history determinism for every `T > 0`. -/
theorem isHistoryDeterministic_of_differentiable {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hb : Differentiable ℝ b) (K : Set (EuclideanSpace ℝ (Fin n)))
    {T : ℝ} (hT : 0 < T) :
    IsHistoryDeterministic f b K T := by
  intro u₁ u₂ hu₁ hu₂ _ _ heq
  let y₁ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ b (u₁ t)
  let y₂ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ b (u₂ t)
  have hy₁_diff : DifferentiableAt ℝ y₁ 0 :=
    (hb.differentiableAt).comp (0 : ℝ) (hu₁ 0).differentiableAt
  have hy₂_diff : DifferentiableAt ℝ y₂ 0 :=
    (hb.differentiableAt).comp (0 : ℝ) (hu₂ 0).differentiableAt
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-T) 0 := ⟨neg_nonpos.mpr hT.le, le_rfl⟩
  have hudiff : UniqueDiffWithinAt ℝ (Set.Icc (-T) 0) 0 :=
    uniqueDiffOn_Icc (neg_lt_zero.mpr hT) 0 hmem0
  have hd₁ : HasDerivWithinAt y₁ (deriv y₁ 0) (Set.Icc (-T) 0) 0 :=
    hy₁_diff.hasDerivAt.hasDerivWithinAt
  have hd₂ : HasDerivWithinAt y₂ (deriv y₂ 0) (Set.Icc (-T) 0) 0 :=
    hy₂_diff.hasDerivAt.hasDerivWithinAt
  have hd₂' : HasDerivWithinAt y₁ (deriv y₂ 0) (Set.Icc (-T) 0) 0 :=
    hd₂.congr (fun t ht ↦ heq t ht) (heq 0 hmem0)
  rw [rightDeriv_eq_deriv_of_differentiableAt hy₁_diff,
    rightDeriv_eq_deriv_of_differentiableAt hy₂_diff]
  exact hudiff.eq_deriv _ hd₁ hd₂'

/-- Proposition 4.2 of `arXiv:2603.20641v1`: if $b \in C^1(\mathbb{R}^n; \mathbb{R}^m)$, then
the observable dynamics is $T$-history deterministic for every $T > 0$ (note that every
`IsTrajectory f u` is automatically differentiable on $\mathbb{R}$). -/
theorem isHistoryDeterministic_of_contDiff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hb : ContDiff ℝ 1 b) (K : Set (EuclideanSpace ℝ (Fin n)))
    {T : ℝ} (hT : 0 < T) :
    IsHistoryDeterministic f b K T :=
  isHistoryDeterministic_of_differentiable f (hb.differentiable one_ne_zero) K hT

/-- Piecewise-linear ReLU first-coordinate observable $(u_0, u_1) \mapsto (\max(u_0, 0))$ on
$\mathbb{R}^2$, used to test sharpness of Proposition 4.2 when $b \notin C^1$. -/
@[nolint defsWithUnderscore]
noncomputable def reluFirstCoordObservable (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![max (u 0) 0]

/-- Unfolding identity for `reluFirstCoordObservable`. -/
theorem reluFirstCoordObservable_def (u : EuclideanSpace ℝ (Fin 2)) :
    reluFirstCoordObservable u = WithLp.toLp 2 ![max (u 0) 0] := by
  unfold reluFirstCoordObservable
  rfl

/-- Evaluation rule for `reluFirstCoordObservable`. -/
@[simp, grind =]
theorem reluFirstCoordObservable_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    reluFirstCoordObservable u i = max (u 0) 0 := by
  fin_cases i
  rfl

/-- `reluFirstCoordObservable` is $1$-Lipschitz on $\mathbb{R}^2$. -/
theorem lipschitzWith_reluFirstCoordObservable :
    LipschitzWith 1 reluFirstCoordObservable := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  have hcoord : |u 0 - v 0| ≤ dist u v := by
    rw [dist_eq_norm]
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (u - v) 0
  have hmax : |max (u 0) 0 - max (v 0) 0| ≤ |u 0 - v 0| := by
    rcases le_total (u 0) 0 with hu | hu <;> rcases le_total (v 0) 0 with hv | hv
    · simp [max_eq_right hu, max_eq_right hv]
    · simp only [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg]
      rw [abs_of_nonneg hv, abs_of_nonpos (by linarith)]
      linarith
    · simp only [max_eq_left hu, max_eq_right hv, sub_zero]
      rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]
      linarith
    · simp [max_eq_left hu, max_eq_left hv]
  have hdist_lhs : dist (reluFirstCoordObservable u) (reluFirstCoordObservable v) =
      |max (u 0) 0 - max (v 0) 0| := by
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_one, reluFirstCoordObservable_apply,
      Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
  rw [NNReal.coe_one, one_mul, hdist_lhs]
  exact hmax.trans hcoord

/-- Sharpness of Proposition 4.2: even on the compact forward-invariant unit disk
$K = \overline{B}(0, 1)$ with smooth linear rotation dynamics `harmonicRotationVec`, the
$1$-Lipschitz non-$C^1$ observable `reluFirstCoordObservable` fails $\pi$-history determinism
(`u₁(t) = 0` and `u₂(t) = (sin t, -cos t)` both yield `b(uᵢ(t)) = 0` on `[-\pi, 0]`, yet their
right derivatives at `0` are `0` and `1`). -/
theorem not_isHistoryDeterministic_reluFirstCoord_pi :
    ¬ IsHistoryDeterministic harmonicRotationVec reluFirstCoordObservable
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) Real.pi := by
  intro hdet
  let u₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let u₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ harmonicCosSin (t - Real.pi / 2)
  have hu₁ : IsTrajectory harmonicRotationVec u₁ := by
    intro t
    have h0 : harmonicRotationVec (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i
      fin_cases i <;> simp
    simpa only [u₁, h0] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have hu₂ : IsTrajectory harmonicRotationVec u₂ := by
    have hshift := isTrajectory_harmonicCosSin.shift_add (-(Real.pi / 2))
    simpa only [u₂, sub_eq_add_neg] using hshift
  have hK₁ : ∀ t ≤ (0 : ℝ), u₁ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro t _
    simp [u₁]
  have hK₂ : ∀ t ≤ (0 : ℝ), u₂ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun t _ ↦ harmonicCosSin_mem_unitDisk (t - Real.pi / 2)
  have heq : ∀ t ∈ Set.Icc (-Real.pi) 0,
      reluFirstCoordObservable (u₁ t) = reluFirstCoordObservable (u₂ t) := by
    intro t ht
    have hsin : Real.sin t ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1
    have hcos : u₂ t 0 = Real.sin t := by
      simp only [u₂, harmonicCosSin_zero, Real.cos_sub_pi_div_two]
    ext i
    fin_cases i
    simp [u₁, hcos, max_eq_right hsin]
  have hr₁ : rightDeriv (fun t ↦ reluFirstCoordObservable (u₁ t)) 0 = 0 :=
    rightDeriv_const (reluFirstCoordObservable 0) 0
  have hr₂ : rightDeriv (fun t ↦ reluFirstCoordObservable (u₂ t)) 0 =
      WithLp.toLp 2 ![1] := by
    let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![Real.sin t]
    have hev : (fun t ↦ reluFirstCoordObservable (u₂ t)) =ᶠ[nhdsWithin 0 (Set.Ici 0)] g := by
      filter_upwards [Icc_mem_nhdsGE Real.pi_pos] with t ht
      have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
      have hcos : u₂ t 0 = Real.sin t := by
        simp only [u₂, harmonicCosSin_zero, Real.cos_sub_pi_div_two]
      ext i
      fin_cases i
      simp [g, hcos, max_eq_left hsin]
    rw [rightDeriv_congr_eventually_nhdsWithin hev]
    have hpi : HasDerivAt (fun s : ℝ ↦ ![Real.sin s]) ![Real.cos 0] 0 := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      simpa using Real.hasDerivAt_sin 0
    have hg : HasDerivAt g (WithLp.toLp 2 ![1]) 0 := by
      have hcomp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![Real.sin 0]).comp_hasDerivAt 0 hpi
      have heq_vec :
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm ![Real.cos 0]) =
            WithLp.toLp 2 ![1] := by
        ext i
        fin_cases i
        simp
      have hcomp' : HasDerivAt g
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm ![Real.cos 0]) 0 := hcomp
      convert hcomp' using 1
      exact heq_vec.symm
    exact rightDeriv_eq_of_hasDerivWithinAt hg.hasDerivWithinAt
  have hcontra := hdet hu₁ hu₂ hK₁ hK₂ heq
  rw [hr₁, hr₂] at hcontra
  have h01 : (0 : ℝ) = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcontra
  norm_num at h01

end HistoryDeterminism

section DiminishingAmbiguity

/-- Definition 4.3 (Subsection 4.2 of `arXiv:2603.20641v1`) with explicit
parameters `(C, α)`: `0 < C`, `0 < α`, and any two trajectories remaining in `K` on `(-∞, 0]` whose
observables agree on `[-T, 0]` (`T > 0`) satisfy `‖ẏ₁(0⁺) - ẏ₂(0⁺)‖ ≤ C * exp (-α * T)`. -/
@[nolint defsWithUnderscore]
def HasDiminishingAmbiguityWith {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (C α : ℝ) : Prop :=
  0 < C ∧ 0 < α ∧
    ∀ T > (0 : ℝ), ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
      IsTrajectory f u₁ → IsTrajectory f u₂ →
      (∀ t ≤ (0 : ℝ), u₁ t ∈ K) → (∀ t ≤ (0 : ℝ), u₂ t ∈ K) →
      (∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) →
      ‖rightDeriv (fun t ↦ b (u₁ t)) 0 - rightDeriv (fun t ↦ b (u₂ t)) 0‖ ≤
        C * Real.exp (-α * T)

/-- Unfolding equivalence for `HasDiminishingAmbiguityWith`. -/
theorem hasDiminishingAmbiguityWith_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (C α : ℝ) :
    HasDiminishingAmbiguityWith f b K C α ↔
      0 < C ∧ 0 < α ∧
        ∀ T > (0 : ℝ), ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
          IsTrajectory f u₁ → IsTrajectory f u₂ →
          (∀ t ≤ (0 : ℝ), u₁ t ∈ K) → (∀ t ≤ (0 : ℝ), u₂ t ∈ K) →
          (∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) →
          ‖rightDeriv (fun t ↦ b (u₁ t)) 0 - rightDeriv (fun t ↦ b (u₂ t)) 0‖ ≤
            C * Real.exp (-α * T) := Iff.rfl

/-- Characterization of `HasDiminishingAmbiguityWith`. -/
@[simp, grind =]
theorem hasDiminishingAmbiguityWith_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) (C α : ℝ) :
    HasDiminishingAmbiguityWith f b K C α ↔
      0 < C ∧ 0 < α ∧
        ∀ T > (0 : ℝ), ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
          IsTrajectory f u₁ → IsTrajectory f u₂ →
          (∀ t ≤ (0 : ℝ), u₁ t ∈ K) → (∀ t ≤ (0 : ℝ), u₂ t ∈ K) →
          (∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) →
          ‖rightDeriv (fun t ↦ b (u₁ t)) 0 - rightDeriv (fun t ↦ b (u₂ t)) 0‖ ≤
            C * Real.exp (-α * T) := Iff.rfl

/-- Positivity of the prefactor `C` in `HasDiminishingAmbiguityWith`. -/
theorem HasDiminishingAmbiguityWith.pos_const {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {C α : ℝ}
    (hDA : HasDiminishingAmbiguityWith f b K C α) : 0 < C := hDA.1

/-- Positivity of the decay rate `α` in `HasDiminishingAmbiguityWith`. -/
theorem HasDiminishingAmbiguityWith.pos_rate {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {C α : ℝ}
    (hDA : HasDiminishingAmbiguityWith f b K C α) : 0 < α := hDA.2.1

/-- Exponential ambiguity bound in `HasDiminishingAmbiguityWith`. -/
theorem HasDiminishingAmbiguityWith.norm_sub_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {C α : ℝ}
    (hDA : HasDiminishingAmbiguityWith f b K C α) {T : ℝ} (hT : 0 < T)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₁ : IsTrajectory f u₁) (hu₂ : IsTrajectory f u₂)
    (h1 : ∀ t ≤ (0 : ℝ), u₁ t ∈ K) (h2 : ∀ t ≤ (0 : ℝ), u₂ t ∈ K)
    (heq : ∀ t ∈ Set.Icc (-T) 0, b (u₁ t) = b (u₂ t)) :
    ‖rightDeriv (fun t ↦ b (u₁ t)) 0 - rightDeriv (fun t ↦ b (u₂ t)) 0‖ ≤
      C * Real.exp (-α * T) :=
  hDA.2.2 T hT hu₁ hu₂ h1 h2 heq

/-- Definition 4.3 of `arXiv:2603.20641v1`: existence of constants `C > 0`
and `α > 0` witnessing diminishing ambiguity on `K`. -/
@[nolint defsWithUnderscore]
def HasDiminishingAmbiguity {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ C α : ℝ, HasDiminishingAmbiguityWith f b K C α

/-- Unfolding equivalence for `HasDiminishingAmbiguity`. -/
theorem hasDiminishingAmbiguity_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    HasDiminishingAmbiguity f b K ↔ ∃ C α : ℝ, HasDiminishingAmbiguityWith f b K C α := Iff.rfl

/-- Characterization of `HasDiminishingAmbiguity`. -/
@[simp, grind =]
theorem hasDiminishingAmbiguity_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    HasDiminishingAmbiguity f b K ↔ ∃ C α : ℝ, HasDiminishingAmbiguityWith f b K C α := Iff.rfl

/-- Any system that is $T$-history deterministic for all `T > 0` automatically has diminishing
ambiguity for arbitrary `C > 0` and `α > 0`. -/
theorem HasDiminishingAmbiguityWith.of_isHistoryDeterministic {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hdet : ∀ T > (0 : ℝ), IsHistoryDeterministic f b K T)
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    HasDiminishingAmbiguityWith f b K C α := by
  refine ⟨hC, hα, fun T hT u₁ u₂ hu₁ hu₂ h1 h2 heq ↦ ?_⟩
  rw [hdet T hT hu₁ hu₂ h1 h2 heq, sub_self, norm_zero]
  exact mul_nonneg hC.le (Real.exp_nonneg _)

/-- Any system that is $T$-history deterministic for all `T > 0` has diminishing ambiguity. -/
theorem HasDiminishingAmbiguity.of_isHistoryDeterministic {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hdet : ∀ T > (0 : ℝ), IsHistoryDeterministic f b K T) :
    HasDiminishingAmbiguity f b K :=
  ⟨1, 1, HasDiminishingAmbiguityWith.of_isHistoryDeterministic hdet zero_lt_one zero_lt_one⟩

/-- Infinite-history determinism (`T = ∞` limit of Definition 4.3): under diminishing ambiguity,
any two trajectories in `K` on `(-∞, 0]` sharing the same infinite observable history
`historyInfty (fun t ↦ b (uᵢ t)) 0` have identical right-hand derivatives at `0`. -/
theorem rightDeriv_eq_of_historyInfty_eq {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {C α : ℝ}
    (hDA : HasDiminishingAmbiguityWith f b K C α)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hu₁ : IsTrajectory f u₁) (hu₂ : IsTrajectory f u₂)
    (h1 : ∀ t ≤ (0 : ℝ), u₁ t ∈ K) (h2 : ∀ t ≤ (0 : ℝ), u₂ t ∈ K)
    (hhist : historyInfty (fun t ↦ b (u₁ t)) 0 = historyInfty (fun t ↦ b (u₂ t)) 0) :
    rightDeriv (fun t ↦ b (u₁ t)) 0 = rightDeriv (fun t ↦ b (u₂ t)) 0 := by
  set d : ℝ := ‖rightDeriv (fun t ↦ b (u₁ t)) 0 - rightDeriv (fun t ↦ b (u₂ t)) 0‖
  have hle : ∀ T > (0 : ℝ), d ≤ C * Real.exp (-α * T) := by
    intro T hT
    refine hDA.norm_sub_le hT hu₁ hu₂ h1 h2 fun t ht ↦ ?_
    have hθ := congrFun hhist ⟨t, ht.2⟩
    simpa only [historyInfty_apply, zero_add] using hθ
  have hd_nonpos : d ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlim : Filter.Tendsto (fun T : ℝ ↦ C * Real.exp (-α * T)) Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun T : ℝ ↦ -α * T) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hDA.pos_rate) Filter.tendsto_id
      have hcomp := (Real.tendsto_exp_atBot.comp hneg).const_mul C
      simpa only [Function.comp_def, mul_zero] using hcomp
    have hev : ∀ᶠ T : ℝ in Filter.atTop, C * Real.exp (-α * T) < d :=
      (tendsto_order.1 hlim).2 d hpos
    rcases (Filter.eventually_atTop.1 hev) with ⟨T₀, hT₀⟩
    let T : ℝ := max T₀ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
    have hlt := hT₀ T (le_max_left T₀ 1)
    linarith [hle T hT_pos]
  have hd_zero : d = 0 := le_antisymm hd_nonpos (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hd_zero)

/-- Theorem 4.4 of `arXiv:2603.20641v1` (Existence of observable dynamics): under diminishing
ambiguity with constants `(C, α)`:
1. There exists a unique (on `admissibleHistoriesInfty f b K`) closure operator
   `L_infty : (Set.Iic 0 → ℝᵐ) → ℝᵐ` realizing Eqs. (25) and (26), namely
   `rightDeriv (fun s ↦ b (u s)) t = L_infty (historyInfty (fun s ↦ b (u s)) t)` whenever
   `u s ∈ K` for all `s ≤ t`.
2. For every `h > 0`, there exists a finite-memory closure operator
   `L_h : (Set.Icc (-h) 0 → ℝᵐ) → ℝᵐ` determined up to `C * exp (-α * h)` ambiguity on
   `admissibleHistories f b K h` and yielding the approximate delay differential equation
   (Eq. (28)):
   `rightDeriv (fun s ↦ b (u s)) t = L_h (historySegment (fun s ↦ b (u s)) t h) + r_h t`
   with `‖r_h t‖ ≤ C * exp (-α * h)` whenever `u s ∈ K` for all `s ≤ t`. -/
theorem exists_observable_dynamics_of_diminishingAmbiguity {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {C α : ℝ}
    (hDA : HasDiminishingAmbiguityWith f b K C α) :
    (∃ L_infty : (Set.Iic (0 : ℝ) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
      (∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄, IsTrajectory f u → (∀ s ≤ (0 : ℝ), u s ∈ K) →
        rightDeriv (fun s ↦ b (u s)) 0 = L_infty (historyInfty (fun s ↦ b (u s)) 0)) ∧
      (∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄ ⦃t : ℝ⦄, IsTrajectory f u → (∀ s ≤ t, u s ∈ K) →
        rightDeriv (fun s ↦ b (u s)) t = L_infty (historyInfty (fun s ↦ b (u s)) t)) ∧
      (∀ L' : (Set.Iic (0 : ℝ) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
        (∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄, IsTrajectory f u → (∀ s ≤ (0 : ℝ), u s ∈ K) →
          rightDeriv (fun s ↦ b (u s)) 0 = L' (historyInfty (fun s ↦ b (u s)) 0)) →
        ∀ φ ∈ admissibleHistoriesInfty f b K, L' φ = L_infty φ)) ∧
    (∀ ⦃h : ℝ⦄, 0 < h →
      ∃ L_h : (Set.Icc (-h) 0 → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
        (∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
          IsTrajectory f u₁ → IsTrajectory f u₂ →
          (∀ s ≤ (0 : ℝ), u₁ s ∈ K) → (∀ s ≤ (0 : ℝ), u₂ s ∈ K) →
          historySegment (fun s ↦ b (u₁ s)) 0 h = historySegment (fun s ↦ b (u₂ s)) 0 h →
          ‖rightDeriv (fun s ↦ b (u₁ s)) 0 - rightDeriv (fun s ↦ b (u₂ s)) 0‖ ≤
            C * Real.exp (-α * h)) ∧
        (∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄, IsTrajectory f u → (∀ s ≤ (0 : ℝ), u s ∈ K) →
          ‖rightDeriv (fun s ↦ b (u s)) 0 - L_h (historySegment (fun s ↦ b (u s)) 0 h)‖ ≤
            C * Real.exp (-α * h)) ∧
        (∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄ ⦃t : ℝ⦄, IsTrajectory f u → (∀ s ≤ t, u s ∈ K) →
          let r_h : ℝ → EuclideanSpace ℝ (Fin m) :=
            fun τ ↦ rightDeriv (fun s ↦ b (u s)) τ - L_h (historySegment (fun s ↦ b (u s)) τ h)
          rightDeriv (fun s ↦ b (u s)) t = L_h (historySegment (fun s ↦ b (u s)) t h) + r_h t ∧
            ‖r_h t‖ ≤ C * Real.exp (-α * h))) := by
  classical
  refine ⟨?_, ?_⟩
  · let L_infty : (Set.Iic (0 : ℝ) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) :=
      fun φ ↦
        if hφ : φ ∈ admissibleHistoriesInfty f b K then
          rightDeriv (fun s ↦ b (Classical.choose hφ s)) 0
        else
          0
    have hL0 : ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄,
        IsTrajectory f u → (∀ s ≤ (0 : ℝ), u s ∈ K) →
        rightDeriv (fun s ↦ b (u s)) 0 = L_infty (historyInfty (fun s ↦ b (u s)) 0) := by
      intro u hu hK
      have hmem : historyInfty (fun s ↦ b (u s)) 0 ∈ admissibleHistoriesInfty f b K :=
        historyInfty_zero_mem_admissibleHistoriesInfty b hu hK
      have hspec := Classical.choose_spec hmem
      have hhist : historyInfty (fun s ↦ b (u s)) 0 =
          historyInfty (fun s ↦ b (Classical.choose hmem s)) 0 := by
        funext θ
        simpa only [historyInfty_apply, zero_add] using hspec.2.2 θ
      have hval : L_infty (historyInfty (fun s ↦ b (u s)) 0) =
          rightDeriv (fun s ↦ b (Classical.choose hmem s)) 0 := by
        dsimp only [L_infty]
        rw [dite_eq_left_of_eq_true (eq_true hmem)]
      rw [hval]
      exact rightDeriv_eq_of_historyInfty_eq hDA hu hspec.1 hK hspec.2.1 hhist
    refine ⟨L_infty, hL0, ?_, ?_⟩
    · intro u t hu ht
      rw [← rightDeriv_shift (fun s ↦ b (u s)) t, ← historyInfty_shift (fun s ↦ b (u s)) t]
      exact hL0 (hu.shift t) fun s hs ↦ ht (t + s) (add_le_of_nonpos_right hs)
    · intro L' hL' φ hφ
      rcases (mem_admissibleHistoriesInfty_iff f b K φ).1 hφ with ⟨u, hu, hK, hφu⟩
      have hhist : historyInfty (fun s ↦ b (u s)) 0 = φ := by
        funext θ
        simpa only [historyInfty_apply, zero_add] using (hφu θ).symm
      rw [← hhist, ← hL' hu hK, hL0 hu hK]
  · intro h hh
    let L_h : (Set.Icc (-h) 0 → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) :=
      fun ψ ↦
        if hψ : ψ ∈ admissibleHistories f b K h then
          rightDeriv
            (fun s ↦ b (Classical.choose ((mem_admissibleHistories_iff_exists_trajectory
              f b K h ψ).1 hψ) s)) 0
        else
          0
    have hamb : ∀ ⦃u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
        IsTrajectory f u₁ → IsTrajectory f u₂ →
        (∀ s ≤ (0 : ℝ), u₁ s ∈ K) → (∀ s ≤ (0 : ℝ), u₂ s ∈ K) →
        historySegment (fun s ↦ b (u₁ s)) 0 h = historySegment (fun s ↦ b (u₂ s)) 0 h →
        ‖rightDeriv (fun s ↦ b (u₁ s)) 0 - rightDeriv (fun s ↦ b (u₂ s)) 0‖ ≤
          C * Real.exp (-α * h) := by
      intro u₁ u₂ hu₁ hu₂ h1 h2 hseg
      refine hDA.norm_sub_le hh hu₁ hu₂ h1 h2 fun s hs ↦ ?_
      have hθ := congrFun hseg ⟨s, hs⟩
      simpa only [historySegment_apply, zero_add] using hθ
    have hbound0 : ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄,
        IsTrajectory f u → (∀ s ≤ (0 : ℝ), u s ∈ K) →
        ‖rightDeriv (fun s ↦ b (u s)) 0 - L_h (historySegment (fun s ↦ b (u s)) 0 h)‖ ≤
          C * Real.exp (-α * h) := by
      intro u hu hK
      let ψ := historySegment (fun s ↦ b (u s)) 0 h
      have hmem : ψ ∈ admissibleHistories f b K h :=
        historySegment_zero_mem_admissibleHistories b hu hK h
      have hex := (mem_admissibleHistories_iff_exists_trajectory f b K h ψ).1 hmem
      have hspec := Classical.choose_spec hex
      have hseg : ψ = historySegment (fun s ↦ b (Classical.choose hex s)) 0 h := by
        funext θ
        simpa only [historySegment_apply, zero_add] using hspec.2.2 θ
      have hval : L_h ψ = rightDeriv (fun s ↦ b (Classical.choose hex s)) 0 := by
        dsimp only [L_h]
        rw [dite_eq_left_of_eq_true (eq_true hmem)]
      change ‖rightDeriv (fun s ↦ b (u s)) 0 - L_h ψ‖ ≤ C * Real.exp (-α * h)
      rw [hval]
      exact hamb hu hspec.1 hK hspec.2.1 hseg
    refine ⟨L_h, hamb, hbound0, ?_⟩
    intro u t hu ht
    dsimp only
    refine ⟨(add_sub_cancel (L_h (historySegment (fun s ↦ b (u s)) t h))
      (rightDeriv (fun s ↦ b (u s)) t)).symm, ?_⟩
    rw [← rightDeriv_shift (fun s ↦ b (u s)) t, ← historySegment_shift (fun s ↦ b (u s)) t h]
    exact hbound0 (hu.shift t) fun s hs ↦ ht (t + s) (add_le_of_nonpos_right hs)

/-- Forward-invariant specialization of Theorem 4.4: when `K` is forward-invariant under `f`
and `u` remains in `K` for `s ≤ 0`, both the exact infinite-memory DDE (Eq. (26)) and the
approximate finite-memory DDE (Eq. (28)) hold for every time `t : ℝ`. -/
theorem exists_observable_dynamics_of_isForwardInvariant {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsForwardInvariant f K) {C α : ℝ}
    (hDA : HasDiminishingAmbiguityWith f b K C α) :
    (∃ L_infty : (Set.Iic (0 : ℝ) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
      ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄, IsTrajectory f u → (∀ s ≤ (0 : ℝ), u s ∈ K) →
        ∀ t : ℝ, rightDeriv (fun s ↦ b (u s)) t = L_infty (historyInfty (fun s ↦ b (u s)) t)) ∧
    (∀ ⦃h : ℝ⦄, 0 < h →
      ∃ L_h : (Set.Icc (-h) 0 → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m),
        ∀ ⦃u : ℝ → EuclideanSpace ℝ (Fin n)⦄, IsTrajectory f u → (∀ s ≤ (0 : ℝ), u s ∈ K) →
          ∀ t : ℝ,
            ‖rightDeriv (fun s ↦ b (u s)) t - L_h (historySegment (fun s ↦ b (u s)) t h)‖ ≤
              C * Real.exp (-α * h)) := by
  rcases exists_observable_dynamics_of_diminishingAmbiguity hDA with ⟨⟨L_infty, _, hinf, _⟩, hfin⟩
  refine ⟨⟨L_infty, fun u hu hneg t ↦ hinf hu (fun s _ ↦ hK.mem_of_mem_Iic hu hneg s)⟩, ?_⟩
  intro h hh
  rcases hfin hh with ⟨L_h, _, _, hdde⟩
  refine ⟨L_h, fun u hu hneg t ↦ ?_⟩
  exact (hdde hu (fun s _ ↦ hK.mem_of_mem_Iic hu hneg s)).2

end DiminishingAmbiguity

section NonlinearBenchmark

/-- Nonlinear damped cubic spiral vector field on $\mathbb{R}^2$:
$f(u_0, u_1) = (-u_0 - u_1 - u_0 \|u\|^2,\, u_0 - u_1 - u_1 \|u\|^2)$, combining planar harmonic
rotation with linear-plus-cubic radial damping. -/
@[nolint defsWithUnderscore]
noncomputable def dampedCubicSpiralVec (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u 0 - u 1 - u 0 * ‖u‖ ^ 2, u 0 - u 1 - u 1 * ‖u‖ ^ 2]

/-- Unfolding identity for `dampedCubicSpiralVec`. -/
theorem dampedCubicSpiralVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    dampedCubicSpiralVec u =
      WithLp.toLp 2 ![-u 0 - u 1 - u 0 * ‖u‖ ^ 2, u 0 - u 1 - u 1 * ‖u‖ ^ 2] := by
  unfold dampedCubicSpiralVec
  rfl

/-- First coordinate of `dampedCubicSpiralVec u`. -/
@[simp, grind =]
theorem dampedCubicSpiralVec_zero (u : EuclideanSpace ℝ (Fin 2)) :
    dampedCubicSpiralVec u 0 = -u 0 - u 1 - u 0 * ‖u‖ ^ 2 := by
  unfold dampedCubicSpiralVec
  rfl

/-- Second coordinate of `dampedCubicSpiralVec u`. -/
@[simp, grind =]
theorem dampedCubicSpiralVec_one (u : EuclideanSpace ℝ (Fin 2)) :
    dampedCubicSpiralVec u 1 = u 0 - u 1 - u 1 * ‖u‖ ^ 2 := by
  unfold dampedCubicSpiralVec
  rfl

/-- Exact radial dissipation identity
`inner ℝ u (dampedCubicSpiralVec u) = -‖u‖ ^ 2 * (1 + ‖u‖ ^ 2)`. -/
theorem inner_dampedCubicSpiralVec_eq (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (dampedCubicSpiralVec u) = -‖u‖ ^ 2 * (1 + ‖u‖ ^ 2) := by
  have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    dampedCubicSpiralVec_zero, dampedCubicSpiralVec_one]
  rw [hnorm]
  ring

/-- `dampedCubicSpiralVec` is radially dissipative everywhere on $\mathbb{R}^2$. -/
theorem inner_dampedCubicSpiralVec_nonpos (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (dampedCubicSpiralVec u) ≤ 0 := by
  rw [inner_dampedCubicSpiralVec_eq]
  nlinarith [sq_nonneg ‖u‖]

/-- The compact unit disk $\overline{B}(0, 1) \subset \mathbb{R}^2$ is forward-invariant under
`dampedCubicSpiralVec`. -/
theorem isForwardInvariant_dampedCubicSpiralVec_unitDisk :
    IsForwardInvariant dampedCubicSpiralVec
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro u hu t₀ t ht₀ ht
  let g : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (2 * inner ℝ (u s) (dampedCubicSpiralVec (u s))) s :=
    fun s ↦ (hu s).norm_sq
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hg_nonpos : ∀ s : ℝ, deriv g s ≤ 0 := by
    intro s
    rw [(hg_deriv s).deriv]
    linarith [inner_dampedCubicSpiralVec_nonpos (u s)]
  have hg_anti : Antitone g := antitone_of_deriv_nonpos hg_diff hg_nonpos
  have hsq₀ : ‖u t₀‖ ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at ht₀
    nlinarith [norm_nonneg (u t₀)]
  have hsq : ‖u t‖ ^ 2 ≤ 1 := (hg_anti ht).trans hsq₀
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (u t)]

/-- Monotone-operator contraction inequality for `dampedCubicSpiralVec`:
`inner ℝ (u - v) (dampedCubicSpiralVec u - dampedCubicSpiralVec v) ≤ -‖u - v‖ ^ 2` for all
`u, v ∈ ℝ²`. -/
theorem inner_sub_dampedCubicSpiralVec_le (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (u - v) (dampedCubicSpiralVec u - dampedCubicSpiralVec v) ≤ -‖u - v‖ ^ 2 := by
  have hnu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hnv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hnuv : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]
  have hident :
      2 * (inner ℝ (u - v) (dampedCubicSpiralVec u - dampedCubicSpiralVec v) + ‖u - v‖ ^ 2) =
        -((‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2 + (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      PiLp.sub_apply, dampedCubicSpiralVec_zero, dampedCubicSpiralVec_one]
    rw [hnu, hnv, hnuv]
    ring
  have hnonneg : 0 ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖u - v‖ ^ 2 + (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖, sq_nonneg ‖u - v‖, sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]
  linarith

/-- Exponential contraction of trajectory separation for `dampedCubicSpiralVec`: for any two
trajectories `u₁, u₂` and any `T ≥ 0`, `‖u₁ 0 - u₂ 0‖ ≤ Real.exp (-T) * ‖u₁ (-T) - u₂ (-T)‖`. -/
theorem norm_sub_le_exp_neg_of_isTrajectory_dampedCubicSpiralVec
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu₁ : IsTrajectory dampedCubicSpiralVec u₁)
    (hu₂ : IsTrajectory dampedCubicSpiralVec u₂)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖u₁ 0 - u₂ 0‖ ≤ Real.exp (-T) * ‖u₁ (-T) - u₂ (-T)‖ := by
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ u₁ s - u₂ s
  let φ : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * ‖w s‖ ^ 2
  have hw_deriv : ∀ s : ℝ,
      HasDerivAt w (dampedCubicSpiralVec (u₁ s) - dampedCubicSpiralVec (u₂ s)) s :=
    fun s ↦ (hu₁ s).sub (hu₂ s)
  have hnorm_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ ‖w τ‖ ^ 2)
        (2 * inner ℝ (w s) (dampedCubicSpiralVec (u₁ s) - dampedCubicSpiralVec (u₂ s))) s :=
    fun s ↦ (hw_deriv s).norm_sq
  have hexp_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * τ)) (2 * Real.exp (2 * s)) s := by
    intro s
    have hmul : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul 2
    simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (2 * s)).comp s hmul
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt φ
        (2 * Real.exp (2 * s) *
          (‖w s‖ ^ 2 + inner ℝ (w s) (dampedCubicSpiralVec (u₁ s) - dampedCubicSpiralVec (u₂ s))))
        s := by
    intro s
    have hprod := (hexp_deriv s).mul (hnorm_deriv s)
    convert hprod using 1
    ring
  have hφ_diff : Differentiable ℝ φ := fun s ↦ (hφ_deriv s).differentiableAt
  have hφ_nonpos : ∀ s : ℝ, deriv φ s ≤ 0 := by
    intro s
    rw [(hφ_deriv s).deriv]
    have hinner := inner_sub_dampedCubicSpiralVec_le (u₁ s) (u₂ s)
    have hexp_pos : 0 ≤ 2 * Real.exp (2 * s) := by positivity
    nlinarith
  have hφ_anti : Antitone φ := antitone_of_deriv_nonpos hφ_diff hφ_nonpos
  have hle0 : φ 0 ≤ φ (-T) := hφ_anti (neg_nonpos.mpr hT)
  have hsq : ‖w 0‖ ^ 2 ≤ (Real.exp (-T) * ‖w (-T)‖) ^ 2 := by
    have h1 : ‖w 0‖ ^ 2 ≤ Real.exp (2 * (-T)) * ‖w (-T)‖ ^ 2 := by
      simpa only [φ, mul_zero, Real.exp_zero, one_mul] using hle0
    have hexp_sq : Real.exp (2 * (-T)) = Real.exp (-T) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [mul_pow, ← hexp_sq]
    exact h1
  have hrhs_nonneg : 0 ≤ Real.exp (-T) * ‖w (-T)‖ :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (w 0)]

/-- Exact formula for the Lie derivative of the first-coordinate observable
`harmonicFirstCoordObservable` along `dampedCubicSpiralVec`. -/
theorem lieDeriv_dampedCubicSpiralVec_firstCoord (u : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv dampedCubicSpiralVec harmonicFirstCoordObservable u =
      WithLp.toLp 2 ![-u 0 - u 1 - u 0 * ‖u‖ ^ 2] := by
  let bCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (0 : Fin 2)).smulRight
        (fun _ : Fin 1 ↦ (1 : ℝ)) ∘L
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)
  have hb_eq : harmonicFirstCoordObservable = bCLM := by
    ext v i
    fin_cases i
    simp [bCLM]
  rw [lieDeriv_apply, hb_eq, bCLM.fderiv]
  ext i
  fin_cases i
  simp [bCLM]

/-- Lipschitz bound `‖ℓ(u) - ℓ(v)‖ ≤ 5 * ‖u - v‖` for `u, v` in the unit disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem norm_lieDeriv_dampedCubicSpiralVec_sub_le
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖lieDeriv dampedCubicSpiralVec harmonicFirstCoordObservable u -
        lieDeriv dampedCubicSpiralVec harmonicFirstCoordObservable v‖ ≤
      5 * ‖u - v‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv
  rw [lieDeriv_dampedCubicSpiralVec_firstCoord, lieDeriv_dampedCubicSpiralVec_firstCoord]
  have hnorm1 :
      ‖(WithLp.toLp 2 ![-u 0 - u 1 - u 0 * ‖u‖ ^ 2] : EuclideanSpace ℝ (Fin 1)) -
        WithLp.toLp 2 ![-v 0 - v 1 - v 0 * ‖v‖ ^ 2]‖ =
      |-(u 0 - v 0) - (u 1 - v 1) - (u 0 * ‖u‖ ^ 2 - v 0 * ‖v‖ ^ 2)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    ring_nf
  rw [hnorm1]
  have hc0 : |u 0 - v 0| ≤ ‖u - v‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (u - v) 0
  have hc1 : |u 1 - v 1| ≤ ‖u - v‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (u - v) 1
  have hv0 : |v 0| ≤ 1 := by
    have hle : |v 0| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v 0
    exact hle.trans hv
  have hndiff : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
  have hcub : |u 0 * ‖u‖ ^ 2 - v 0 * ‖v‖ ^ 2| ≤ 3 * ‖u - v‖ := by
    have hsplit : u 0 * ‖u‖ ^ 2 - v 0 * ‖v‖ ^ 2 =
        (u 0 - v 0) * ‖u‖ ^ 2 + v 0 * ((‖u‖ + ‖v‖) * (‖u‖ - ‖v‖)) := by ring
    rw [hsplit]
    have h1 : |(u 0 - v 0) * ‖u‖ ^ 2| ≤ 1 * ‖u - v‖ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
      have hsq1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      nlinarith [abs_nonneg (u 0 - v 0)]
    have h2a : (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| ≤ 2 * ‖u - v‖ := by
      have hsum2 : ‖u‖ + ‖v‖ ≤ 2 := by linarith
      nlinarith [norm_nonneg u, norm_nonneg v, abs_nonneg (‖u‖ - ‖v‖)]
    have h2 : |v 0 * ((‖u‖ + ‖v‖) * (‖u‖ - ‖v‖))| ≤ 2 * ‖u - v‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
      have hprod_nonneg : 0 ≤ (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| :=
        mul_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)) (abs_nonneg _)
      nlinarith [abs_nonneg (v 0)]
    have htri := abs_add_le ((u 0 - v 0) * ‖u‖ ^ 2) (v 0 * ((‖u‖ + ‖v‖) * (‖u‖ - ‖v‖)))
    linarith
  have htri1 := abs_sub (-(u 0 - v 0) - (u 1 - v 1)) (u 0 * ‖u‖ ^ 2 - v 0 * ‖v‖ ^ 2)
  have htri2 := abs_sub (-(u 0 - v 0)) (u 1 - v 1)
  rw [abs_neg] at htri2
  linarith

/-- `harmonicFirstCoordObservable` is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_harmonicFirstCoordObservable :
    ContDiff ℝ (⊤ : ℕ∞) harmonicFirstCoordObservable := by
  let bCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (0 : Fin 2)).smulRight
        (fun _ : Fin 1 ↦ (1 : ℝ)) ∘L
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)
  have hb_eq : harmonicFirstCoordObservable = bCLM := by
    ext v i
    fin_cases i
    simp [bCLM]
  rw [hb_eq]
  exact bCLM.contDiff

/-- The nonlinear damped cubic spiral system with non-injective projection observable
`harmonicFirstCoordObservable` satisfies Diminishing Ambiguity on the compact unit disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with `C = 10` and `α = 1`. -/
theorem hasDiminishingAmbiguityWith_dampedCubicSpiralVec :
    HasDiminishingAmbiguityWith dampedCubicSpiralVec harmonicFirstCoordObservable
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 10 1 := by
  refine ⟨by norm_num, zero_lt_one, ?_⟩
  intro T hT u₁ u₂ hu₁ hu₂ hK₁ hK₂ _
  have hb₁ : DifferentiableAt ℝ harmonicFirstCoordObservable (u₁ 0) :=
    (contDiff_harmonicFirstCoordObservable.differentiable (by simp)).differentiableAt
  have hb₂ : DifferentiableAt ℝ harmonicFirstCoordObservable (u₂ 0) :=
    (contDiff_harmonicFirstCoordObservable.differentiable (by simp)).differentiableAt
  rw [rightDeriv_observable_zero_eq_lieDeriv hu₁ hb₁,
    rightDeriv_observable_zero_eq_lieDeriv hu₂ hb₂]
  have hlip := norm_lieDeriv_dampedCubicSpiralVec_sub_le (hK₁ 0 le_rfl) (hK₂ 0 le_rfl)
  have hcont := norm_sub_le_exp_neg_of_isTrajectory_dampedCubicSpiralVec hu₁ hu₂ hT.le
  have hnegT1 : u₁ (-T) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hK₁ (-T) (neg_nonpos.mpr hT.le)
  have hnegT2 : u₂ (-T) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hK₂ (-T) (neg_nonpos.mpr hT.le)
  rw [Metric.mem_closedBall, dist_zero_right] at hnegT1 hnegT2
  have hdist2 : ‖u₁ (-T) - u₂ (-T)‖ ≤ 2 :=
    (norm_sub_le (u₁ (-T)) (u₂ (-T))).trans (by linarith)
  have hexp_pos : 0 ≤ Real.exp (-T) := Real.exp_nonneg _
  have hmul : Real.exp (-T) * ‖u₁ (-T) - u₂ (-T)‖ ≤ Real.exp (-T) * 2 :=
    mul_le_mul_of_nonneg_left hdist2 hexp_pos
  have hneg1 : -(1 : ℝ) * T = -T := by ring
  rw [hneg1]
  linarith

/-- Existential Diminishing Ambiguity witness for `dampedCubicSpiralVec` on the compact unit
disk. -/
theorem hasDiminishingAmbiguity_dampedCubicSpiralVec :
    HasDiminishingAmbiguity dampedCubicSpiralVec harmonicFirstCoordObservable
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨10, 1, hasDiminishingAmbiguityWith_dampedCubicSpiralVec⟩

/-- `harmonicFirstCoordObservable` is not injective on $\mathbb{R}^2$ (collapsing the entire
second coordinate axis). -/
theorem not_injective_harmonicFirstCoordObservable :
    ¬ Function.Injective harmonicFirstCoordObservable := by
  intro hinj
  have heq : harmonicFirstCoordObservable (WithLp.toLp 2 ![0, 0]) =
      harmonicFirstCoordObservable (WithLp.toLp 2 ![0, 1]) := by
    ext i
    fin_cases i
    simp
  have hvec := hinj heq
  have h1 : (0 : ℝ) = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec
  norm_num at h1

/-- Nonemptiness of the infinite-horizon admissible history set for `dampedCubicSpiralVec` on the
compact unit disk (witnessed by the equilibrium trajectory at the origin). -/
theorem admissibleHistoriesInfty_dampedCubicSpiralVec_nonempty :
    (admissibleHistoriesInfty dampedCubicSpiralVec harmonicFirstCoordObservable
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty := by
  let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hu₀ : IsTrajectory dampedCubicSpiralVec u₀ := by
    intro t
    have h0 : dampedCubicSpiralVec (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i
      fin_cases i <;> simp
    simpa only [u₀, h0] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  exact ⟨historyInfty (fun t ↦ harmonicFirstCoordObservable (u₀ t)) 0,
    historyInfty_zero_mem_admissibleHistoriesInfty harmonicFirstCoordObservable
      hu₀ fun t _ ↦ by simp [u₀]⟩

/-- Explicit non-constant inward-spiraling trajectory of `dampedCubicSpiralVec` parameterized by
`c > 0`, defined by $u(t) = \frac{e^{-t}}{\sqrt{c + 1 - e^{-2t}}}(\cos t, \sin t)$ for $t \ge 0$. -/
@[nolint defsWithUnderscore]
noncomputable def dampedCubicSpiralSol (c t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t)) * Real.cos t,
      Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t)) * Real.sin t]

/-- Unfolding identity for `dampedCubicSpiralSol`. -/
theorem dampedCubicSpiralSol_def (c t : ℝ) :
    dampedCubicSpiralSol c t =
      WithLp.toLp 2
        ![Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t)) * Real.cos t,
          Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t)) * Real.sin t] := by
  unfold dampedCubicSpiralSol
  rfl

/-- First coordinate of `dampedCubicSpiralSol c t`. -/
@[simp, grind =]
theorem dampedCubicSpiralSol_zero (c t : ℝ) :
    dampedCubicSpiralSol c t 0 =
      Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t)) * Real.cos t := by
  unfold dampedCubicSpiralSol
  rfl

/-- Second coordinate of `dampedCubicSpiralSol c t`. -/
@[simp, grind =]
theorem dampedCubicSpiralSol_one (c t : ℝ) :
    dampedCubicSpiralSol c t 1 =
      Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t)) * Real.sin t := by
  unfold dampedCubicSpiralSol
  rfl

/-- For `c ≥ 1` and `t ≥ 0`, `dampedCubicSpiralSol c t` lies inside the compact unit disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` and is nonzero (`u(0) ≠ 0`). -/
theorem dampedCubicSpiralSol_mem_unitDisk_and_ne_zero {c : ℝ} (hc : 1 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    dampedCubicSpiralSol c t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      dampedCubicSpiralSol c 0 ≠ 0 := by
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden_pos : 0 < c + 1 - Real.exp (-2 * t) := by linarith
  have hsq : ‖dampedCubicSpiralSol c t‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dampedCubicSpiralSol_zero,
      dampedCubicSpiralSol_one]
    set r : ℝ := Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t))
    have htrig : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      calc (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2
          = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = r ^ 2 := mul_one _
    rw [htrig]
    have hr_sq : r ^ 2 = Real.exp (-2 * t) / (c + 1 - Real.exp (-2 * t)) := by
      simp only [r, div_pow, Real.sq_sqrt hden_pos.le]
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hr_sq, div_le_one hden_pos]
    linarith
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (dampedCubicSpiralSol c t)]
  · intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp only [dampedCubicSpiralSol_zero, neg_zero, Real.exp_zero, mul_zero,
      Real.cos_zero, mul_one, PiLp.zero_apply, div_eq_zero_iff, one_ne_zero, false_or,
      Real.sqrt_eq_zero'] at h0
    linarith

/-- For `c > 0` and every `t ≥ 0`, `dampedCubicSpiralSol c` solves the nonlinear ODE
$\dot u(t) = f(u(t))$ (`dampedCubicSpiralVec`). -/
theorem hasDerivAt_dampedCubicSpiralSol {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (dampedCubicSpiralSol c)
      (dampedCubicSpiralVec (dampedCubicSpiralSol c t)) t := by
  let D : ℝ → ℝ := fun s ↦ c + 1 - Real.exp (-2 * s)
  let r : ℝ → ℝ := fun s ↦ Real.exp (-s) / Real.sqrt (D s)
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hDt_pos : 0 < D t := by dsimp [D]; linarith
  have hD_deriv : HasDerivAt D (2 * Real.exp (-2 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
      (Real.hasDerivAt_exp (-2 * t)).comp t h1
    have h3 : HasDerivAt (fun s : ℝ ↦ c + 1 - Real.exp (-2 * s))
        (0 - Real.exp (-2 * t) * (-2)) t := (hasDerivAt_const t (c + 1)).sub h2
    convert h3 using 1
    ring
  have hsqrt_deriv : HasDerivAt (fun s ↦ Real.sqrt (D s))
      (2 * Real.exp (-2 * t) / (2 * Real.sqrt (D t))) t :=
    hD_deriv.sqrt hDt_pos.ne'
  have hnum_deriv : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    simpa only [Function.comp_def, mul_neg_one] using (Real.hasDerivAt_exp (-t)).comp t h1
  have hr_deriv : HasDerivAt r (-r t * (1 + r t ^ 2)) t := by
    have hdiv := hnum_deriv.div hsqrt_deriv (Real.sqrt_ne_zero'.mpr hDt_pos)
    convert hdiv using 1
    dsimp [r]
    have hsq_D : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hDt_pos.le
    have hexp_rel : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have hD_ne : D t ≠ 0 := hDt_pos.ne'
    have hsqrt_ne : Real.sqrt (D t) ≠ 0 := Real.sqrt_ne_zero'.mpr hDt_pos
    field_simp [hD_ne, hsqrt_ne]
    rw [hsq_D, hexp_rel]
    dsimp [D]
    ring
  have hx_deriv : HasDerivAt (fun s ↦ r s * Real.cos s)
      ((-r t * (1 + r t ^ 2)) * Real.cos t + r t * (-Real.sin t)) t :=
    hr_deriv.mul (Real.hasDerivAt_cos t)
  have hy_deriv : HasDerivAt (fun s ↦ r s * Real.sin s)
      ((-r t * (1 + r t ^ 2)) * Real.sin t + r t * Real.cos t) t :=
    hr_deriv.mul (Real.hasDerivAt_sin t)
  have hpi : HasDerivAt (fun s : ℝ ↦ ![r s * Real.cos s, r s * Real.sin s])
      ![(-r t * (1 + r t ^ 2)) * Real.cos t + r t * (-Real.sin t),
        (-r t * (1 + r t ^ 2)) * Real.sin t + r t * Real.cos t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hx_deriv
    · simpa using hy_deriv
  have htoLp :=
    (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![r t * Real.cos t, r t * Real.sin t]).comp_hasDerivAt t hpi
  have hnorm_sq : ‖dampedCubicSpiralSol c t‖ ^ 2 = r t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dampedCubicSpiralSol_zero,
      dampedCubicSpiralSol_one]
    dsimp [r, D]
    calc (Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t)) * Real.cos t) ^ 2 +
            (Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t)) * Real.sin t) ^ 2
        = (Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t))) ^ 2 *
            (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = (Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t))) ^ 2 * 1 := by
          rw [Real.cos_sq_add_sin_sq]
      _ = (Real.exp (-t) / Real.sqrt (c + 1 - Real.exp (-2 * t))) ^ 2 := mul_one _
  have heq :
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
        ![(-r t * (1 + r t ^ 2)) * Real.cos t + r t * (-Real.sin t),
          (-r t * (1 + r t ^ 2)) * Real.sin t + r t * Real.cos t]) =
      dampedCubicSpiralVec (dampedCubicSpiralSol c t) := by
    ext i
    fin_cases i
    · change (-r t * (1 + r t ^ 2)) * Real.cos t + r t * (-Real.sin t) =
        dampedCubicSpiralVec (dampedCubicSpiralSol c t) 0
      rw [dampedCubicSpiralVec_zero, dampedCubicSpiralSol_zero, dampedCubicSpiralSol_one,
        hnorm_sq]
      ring
    · change (-r t * (1 + r t ^ 2)) * Real.sin t + r t * Real.cos t =
        dampedCubicSpiralVec (dampedCubicSpiralSol c t) 1
      rw [dampedCubicSpiralVec_one, dampedCubicSpiralSol_zero, dampedCubicSpiralSol_one,
        hnorm_sq]
      ring
  have hfun : (WithLp.toLp 2 ∘ fun s : ℝ ↦ ![r s * Real.cos s, r s * Real.sin s]) =
      dampedCubicSpiralSol c := by
    funext s
    unfold dampedCubicSpiralSol
    rfl
  rw [hfun] at htoLp
  convert htoLp using 1
  exact heq.symm

/-- Nonlinear Stuart--Landau limit-cycle vector field on $\mathbb{R}^2$:
$f(u_0, u_1) = (u_0 (1 - \|u\|^2) - u_1,\, u_1 (1 - \|u\|^2) + u_0)$. Unlike
`dampedCubicSpiralVec` (whose global trajectories blow up in finite negative time unless
identically zero), `stuartLandauVec` admits the global non-constant periodic orbit
`harmonicCosSin` on all of $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def stuartLandauVec (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0 * (1 - ‖u‖ ^ 2) - u 1, u 1 * (1 - ‖u‖ ^ 2) + u 0]

/-- Unfolding identity for `stuartLandauVec`. -/
theorem stuartLandauVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauVec u =
      WithLp.toLp 2 ![u 0 * (1 - ‖u‖ ^ 2) - u 1, u 1 * (1 - ‖u‖ ^ 2) + u 0] := by
  rfl

/-- First coordinate of `stuartLandauVec u`. -/
@[simp, grind =]
theorem stuartLandauVec_zero (u : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauVec u 0 = u 0 * (1 - ‖u‖ ^ 2) - u 1 := by
  rfl

/-- Second coordinate of `stuartLandauVec u`. -/
@[simp, grind =]
theorem stuartLandauVec_one (u : EuclideanSpace ℝ (Fin 2)) :
    stuartLandauVec u 1 = u 1 * (1 - ‖u‖ ^ 2) + u 0 := by
  rfl

/-- `stuartLandauVec` is genuinely nonlinear on $\mathbb{R}^2$. -/
theorem stuartLandauVec_not_homogeneous :
    stuartLandauVec ((2 : ℝ) • WithLp.toLp 2 ![1, 0]) ≠
      (2 : ℝ) • stuartLandauVec (WithLp.toLp 2 ![1, 0]) := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have hnorm1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hnorm2 : ‖(2 : ℝ) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
    rw [norm_smul, Real.norm_ofNat, mul_pow, hnorm1]
    norm_num
  simp only [stuartLandauVec_zero, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hnorm2, hnorm1] at h0
  norm_num at h0

/-- Exact radial inner-product identity `inner ℝ u (stuartLandauVec u) = ‖u‖ ^ 2 * (1 - ‖u‖ ^ 2)`.
-/
theorem inner_stuartLandauVec_eq (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (stuartLandauVec u) = ‖u‖ ^ 2 * (1 - ‖u‖ ^ 2) := by
  have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    stuartLandauVec_zero, stuartLandauVec_one]
  rw [hnorm]
  ring

/-- The compact ball $\overline{B}(0, 2) \subset \mathbb{R}^2$ is forward-invariant under
`stuartLandauVec`. -/
theorem isForwardInvariant_stuartLandauVec_closedBall_two :
    IsForwardInvariant stuartLandauVec
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
  intro u hu t₀ t ht₀ ht
  rw [Metric.mem_closedBall, dist_zero_right] at ht₀ ⊢
  let g : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (2 * inner ℝ (u s) (stuartLandauVec (u s))) s :=
    fun s ↦ (hu s).norm_sq
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hg_t0 : g t₀ ≤ 4 := by dsimp [g]; nlinarith [norm_nonneg (u t₀)]
  by_contra hnot
  have hgt : 4 < g t := by dsimp [g]; nlinarith [norm_nonneg (u t)]
  let S : Set ℝ := {s ∈ Set.Icc t₀ t | g s ≤ 4}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht⟩, hg_t0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le hg_diff.continuous continuous_const)
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t :=
    lt_of_le_of_ne hs₀_mem.1.2 (fun heq ↦ by rw [heq] at hs₀_mem; linarith [hs₀_mem.2])
  have hderiv_nonpos : ∀ s ∈ Set.Ioo s₀ t, deriv g s ≤ 0 := by
    intro s hs
    have hs_not : s ∉ S := fun hsS ↦ absurd (le_csSup hS_bdd hsS) (not_le.mpr hs.1)
    have hs_Icc : s ∈ Set.Icc t₀ t := ⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩
    have h4lt : 4 < g s := not_le.mp fun hle ↦ hs_not ⟨hs_Icc, hle⟩
    rw [(hg_deriv s).deriv, inner_stuartLandauVec_eq]
    dsimp [g] at h4lt
    nlinarith
  have hanti : AntitoneOn g (Set.Icc s₀ t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s₀ t) hg_diff.continuous.continuousOn
      (fun s _ ↦ (hg_diff s).differentiableWithinAt)
      (by simpa only [interior_Icc] using hderiv_nonpos)
  have hle : g t ≤ g s₀ := hanti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
  linarith [hs₀_mem.2]

/-- The periodic orbit `harmonicCosSin` is a global classical trajectory of `stuartLandauVec` on
all of $\mathbb{R}$. -/
theorem isTrajectory_stuartLandauVec_harmonicCosSin :
    IsTrajectory stuartLandauVec harmonicCosSin := by
  intro t
  have hnorm1 : ‖harmonicCosSin t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, harmonicCosSin_zero, harmonicCosSin_one]
    exact Real.cos_sq_add_sin_sq t
  have heq : stuartLandauVec (harmonicCosSin t) = harmonicRotationVec (harmonicCosSin t) := by
    ext i
    fin_cases i
    · simp [stuartLandauVec_zero, harmonicRotationVec_zero, hnorm1]
    · simp [stuartLandauVec_one, harmonicRotationVec_one, hnorm1]
  rw [heq]
  exact isTrajectory_harmonicCosSin t

/-- `stuartLandauVec` with non-injective projection observable `harmonicFirstCoordObservable`
satisfies Diminishing Ambiguity on the compact ball $\overline{B}(0, 2)$. -/
theorem hasDiminishingAmbiguityWith_stuartLandauVec :
    HasDiminishingAmbiguityWith stuartLandauVec harmonicFirstCoordObservable
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) 1 1 :=
  HasDiminishingAmbiguityWith.of_isHistoryDeterministic
    (fun _ hT ↦ isHistoryDeterministic_of_contDiff _
      (contDiff_harmonicFirstCoordObservable.of_le (by simp)) _ hT)
    zero_lt_one zero_lt_one

/-- Existential Diminishing Ambiguity witness for `stuartLandauVec` on $\overline{B}(0, 2)$. -/
theorem hasDiminishingAmbiguity_stuartLandauVec :
    HasDiminishingAmbiguity stuartLandauVec harmonicFirstCoordObservable
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
  ⟨1, 1, hasDiminishingAmbiguityWith_stuartLandauVec⟩

/-- Non-triviality of `admissibleHistoriesInfty` for `stuartLandauVec` on $\overline{B}(0, 2)$:
`harmonicCosSin` generates distinct, non-constant admissible histories at `t = 0` and `t = π`. -/
theorem stuartLandau_historyInfty_nontrivial :
    let y : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ harmonicFirstCoordObservable (harmonicCosSin t)
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    historyInfty y 0 ∈
      admissibleHistoriesInfty stuartLandauVec harmonicFirstCoordObservable K ∧
    historyInfty y Real.pi ∈
      admissibleHistoriesInfty stuartLandauVec harmonicFirstCoordObservable K ∧
    historyInfty y 0 ≠ historyInfty y Real.pi ∧
    historyInfty y 0 ⟨0, le_rfl⟩ ≠ historyInfty y 0 ⟨-Real.pi, neg_nonpos.mpr Real.pi_nonneg⟩ := by
  intro y K
  have hmem : ∀ t : ℝ, harmonicCosSin t ∈ K := fun t ↦
    Metric.closedBall_subset_closedBall (by norm_num) (harmonicCosSin_mem_unitDisk t)
  refine ⟨historyInfty_mem_admissibleHistoriesInfty_of_forall_mem _
      isTrajectory_stuartLandauVec_harmonicCosSin (fun s _ ↦ hmem s),
    historyInfty_mem_admissibleHistoriesInfty_of_forall_mem _
      isTrajectory_stuartLandauVec_harmonicCosSin (fun s _ ↦ hmem s), ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun φ ↦ (φ ⟨0, le_rfl⟩) 0) heq
    simp [y] at h0
    linarith
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [y] at h0
    linarith

end NonlinearBenchmark

end Papers.arxiv_2603_20641
