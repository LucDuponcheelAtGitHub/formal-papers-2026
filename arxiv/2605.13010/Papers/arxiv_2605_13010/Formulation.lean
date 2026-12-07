module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Xun Yu Zhou, "Image AID via
   continuous-time reinforcement learning", arXiv:2605.13010 (v2),
   https://arxiv.org/abs/2605.13010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Control Formulation for Amortized Inpainting with Diffusion (AID)

This module formalizes the deterministic optimal control problem for Amortized Inpainting with
Diffusion (AID) from Section 2 of Huang and Zhou (`arXiv:2605.13010v2`).

## Main declarations

* `Papers.arxiv_2605_13010.IsBinaryDiagonalMask`: predicate characterizing binary diagonal
  mask matrices $M \in \mathbb{R}^{d \times d}$ with $M_{ii} \in \{0, 1\}$.
* `Papers.arxiv_2605_13010.ObservableInput` and `Papers.arxiv_2605_13010.SupervisedTuple`:
  observable masked input $\xi = (M, y)$ and supervised training tuple $\zeta = (\xi, x^\dagger)$
  with $y = M x^\dagger$.
* `Papers.arxiv_2605_13010.visLoss`, `Papers.arxiv_2605_13010.holeLoss`,
  `Papers.arxiv_2605_13010.terminalLoss`, and `Papers.arxiv_2605_13010.condTerminalLoss`:
  visible-region loss $\psi_{\mathrm{vis}}$, missing-region loss $\psi_{\mathrm{hole}}$, weighted
  terminal loss $\Psi(x; \zeta)$, and conditional terminal objective $\bar\Psi(x; \xi)$.
* `Papers.arxiv_2605_13010.reverseDrift`, `Papers.arxiv_2605_13010.IsControlledTrajectory`,
  and `Papers.arxiv_2605_13010.IsAdmissibleControl`: reverse probability-flow drift, guided
  reverse ODE $\dot x = b(t, x) + u(t, x; \xi)$, and admissible feedback control class
  $\mathcal{U}(\xi)$.
* `Papers.arxiv_2605_13010.detCost`, `Papers.arxiv_2605_13010.detValue`,
  `Papers.arxiv_2605_13010.detHamiltonian`, and `Papers.arxiv_2605_13010.IsClassicalDetHJB`:
  deterministic control cost $J^u(t, x; \xi)$, value function $V(t, x; \xi)$, quadratic
  Hamiltonian, deterministic Hamilton–Jacobi–Bellman PDE, and HJB verification optimality of
  $u^*(t, x) = -(1/\beta)\nabla_x V(t, x)$.

## Source correspondence

* Section 2 (`sec:formulation`, `eq:controlled`, `eq:cost`, `eq:value`, `eq:hjb`, `eq:terminal`)
  of `main.tex` (`arXiv:2605.13010v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace Gradient Matrix

namespace Papers.arxiv_2605_13010

section MasksAndInputs

/-- A diagonal matrix `M : Matrix ι ι ℝ` is a binary mask if all off-diagonal entries vanish
and every diagonal entry is either `0` (missing) or `1` (visible). -/
def IsBinaryDiagonalMask {ι : Type*} (M : Matrix ι ι ℝ) : Prop :=
  (∀ ⦃i j : ι⦄, i ≠ j → M i j = 0) ∧ ∀ i : ι, M i i = 0 ∨ M i i = 1

lemma isBinaryDiagonalMask_iff {ι : Type*} (M : Matrix ι ι ℝ) :
    IsBinaryDiagonalMask M ↔ (∀ ⦃i j : ι⦄, i ≠ j → M i j = 0) ∧ ∀ i : ι, M i i = 0 ∨ M i i = 1 :=
  Iff.rfl

/-- A binary diagonal mask is idempotent: `M * M = M`. -/
theorem IsBinaryDiagonalMask.mul_self {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsBinaryDiagonalMask M) :
    M * M = M := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rcases hM.2 i with h | h <;> simp [h]
    · intro k _ hki
      rw [hM.1 hki.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.mul_apply, Finset.sum_eq_zero, hM.1 hij]
    intro k _
    by_cases hki : i = k
    · subst hki
      rw [hM.1 hij, mul_zero]
    · rw [hM.1 hki, zero_mul]

/-- The complementary mask `1 - M` is also idempotent: `(1 - M) * (1 - M) = 1 - M`. -/
theorem IsBinaryDiagonalMask.one_sub_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsBinaryDiagonalMask M) :
    (1 - M) * (1 - M) = 1 - M := by
  calc
    (1 - M) * (1 - M) = 1 - M - M + M * M := by noncomm_ring
    _ = 1 - M := by rw [hM.mul_self]; abel

/-- A binary diagonal mask and its complement are orthogonal: `M * (1 - M) = 0`. -/
theorem IsBinaryDiagonalMask.mul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsBinaryDiagonalMask M) :
    M * (1 - M) = 0 := by
  calc
    M * (1 - M) = M - M * M := by noncomm_ring
    _ = 0 := by rw [hM.mul_self, sub_self]

/-- A binary diagonal mask is symmetric: `Mᵀ = M`. -/
theorem IsBinaryDiagonalMask.transpose_eq {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : IsBinaryDiagonalMask M) :
    Mᵀ = M := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [Matrix.transpose_apply, hM.1 hij, hM.1 (Ne.symm hij)]

/-- Orthogonal Pythagorean decomposition of squared Euclidean norm across the visible region `M`
and the missing region `1 - M`. -/
theorem IsBinaryDiagonalMask.norm_sq_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsBinaryDiagonalMask M) (z : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanLin M z‖ ^ 2 + ‖Matrix.toEuclideanLin (1 - M) z‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (∑ j : ι, M i j * z.ofLp j) = M i i * z.ofLp i := by
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hM.1 hji.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ j : ι, ((if i = j then (1 : ℝ) else 0) - M i j) * z.ofLp j) =
      (1 - M i i) * z.ofLp i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      split_ifs with h
      · exact absurd h.symm hji
      · simp [hM.1 hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h1, h2]
  rcases hM.2 i with h | h <;> simp [h]

/-- Observable inpainting input `ξ = (M, y)` available at deployment time, consisting of the
mask matrix `M` and masked observation `y`. -/
@[ext]
structure ObservableInput (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Binary diagonal mask matrix selecting the visible region. -/
  mask : Matrix ι ι ℝ
  /-- Masked observation vector `y = M x†`. -/
  obs : EuclideanSpace ℝ ι

/-- Supervised training tuple `ζ = (ξ, x†) = (M, y, x†)` containing the observable input `ξ`
together with the clean reference image `x†` satisfying `y = M x†`. -/
@[ext]
structure SupervisedTuple (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Observable input `ξ = (M, y)`. -/
  input : ObservableInput ι
  /-- Clean reference image `x† ∈ ℝ^d`. -/
  clean : EuclideanSpace ℝ ι
  /-- Consistency of the masked observation `y = M x†`. -/
  obs_eq : input.obs = Matrix.toEuclideanLin input.mask clean

end MasksAndInputs

section TerminalObjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Visible-region terminal loss `ψ_vis(x; ζ) := (1 / 2) * ‖M (x - x†)‖ ^ 2`. -/
def visLoss (ζ : SupervisedTuple ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin ζ.input.mask (x - ζ.clean)‖ ^ 2

/-- Missing-region terminal loss `ψ_hole(x; ζ) := (1 / 2) * ‖(I - M)(x - x†)‖ ^ 2`. -/
def holeLoss (ζ : SupervisedTuple ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (1 - ζ.input.mask) (x - ζ.clean)‖ ^ 2

/-- Weighted terminal loss `Ψ(x; ζ) := α_vis * ψ_vis(x; ζ) + α_hole * ψ_hole(x; ζ)`. -/
def terminalLoss (αVis αHole : ℝ) (ζ : SupervisedTuple ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  αVis * visLoss ζ x + αHole * holeLoss ζ x

/-- The visible-region loss depends on `ζ` solely through the observable input `ξ = (M, y)`:
`ψ_vis(x; ζ) = (1 / 2) * ‖M x - y‖ ^ 2`. -/
theorem visLoss_eq_obs (ζ : SupervisedTuple ι) (x : EuclideanSpace ℝ ι) :
    visLoss ζ x = (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin ζ.input.mask x - ζ.input.obs‖ ^ 2 := by
  simp only [visLoss, map_sub, ζ.obs_eq]

/-- Nonnegativity of `terminalLoss` when `αVis ≥ 0` and `αHole ≥ 0`. -/
theorem terminalLoss_nonneg {αVis αHole : ℝ} (hVis : 0 ≤ αVis) (hHole : 0 ≤ αHole)
    (ζ : SupervisedTuple ι) (x : EuclideanSpace ℝ ι) :
    0 ≤ terminalLoss αVis αHole ζ x := by
  unfold terminalLoss visLoss holeLoss
  positivity

/-- When `αVis = 1`, `αHole = 1`, and `M` is a binary diagonal mask, `Ψ(x; ζ)` reduces to the
full squared Euclidean reconstruction error `(1 / 2) * ‖x - x†‖ ^ 2`. -/
theorem terminalLoss_one_one_eq_half_norm_sq {ζ : SupervisedTuple ι}
    (hM : IsBinaryDiagonalMask ζ.input.mask) (x : EuclideanSpace ℝ ι) :
    terminalLoss 1 1 ζ x = (1 / 2 : ℝ) * ‖x - ζ.clean‖ ^ 2 := by
  unfold terminalLoss visLoss holeLoss
  linarith [hM.norm_sq_split (x - ζ.clean)]

/-- Conditional terminal objective `Ψ̄(x; ξ) := 𝔼[Ψ(x; ζ) | ξ]` integrated against the conditional
distribution `ρCond` of clean reference images `x†` given the observable input `ξ = (M, y)`. -/
def condTerminalLoss (ρCond : Measure (EuclideanSpace ℝ ι))
    (ξ : ObservableInput ι) (αVis αHole : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ xDag,
    αVis * ((1 / 2 : ℝ) * ‖Matrix.toEuclideanLin ξ.mask x - ξ.obs‖ ^ 2) +
    αHole * ((1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (1 - ξ.mask) (x - xDag)‖ ^ 2) ∂ρCond

/-- Under a probability measure `ρCond` with integrable missing-region loss, the visible-region
term separates cleanly outside the conditional expectation. -/
theorem condTerminalLoss_eq (ρCond : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ρCond]
    (ξ : ObservableInput ι) (αVis αHole : ℝ) (x : EuclideanSpace ℝ ι)
    (hint : Integrable
      (fun xDag ↦ αHole * ((1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (1 - ξ.mask) (x - xDag)‖ ^ 2))
      ρCond) :
    condTerminalLoss ρCond ξ αVis αHole x =
      αVis * ((1 / 2 : ℝ) * ‖Matrix.toEuclideanLin ξ.mask x - ξ.obs‖ ^ 2) +
      ∫ xDag, αHole * ((1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (1 - ξ.mask) (x - xDag)‖ ^ 2)
        ∂ρCond := by
  unfold condTerminalLoss
  rw [integral_add (integrable_const _) hint, integral_const]
  simp

end TerminalObjective

section DynamicsAndControl

variable {ι : Type*} [Fintype ι]

/-- Reverse-time probability-flow drift induced by a pretrained score model `scoreHat`:
`b(t, x) := f(T - t) x + (1 / 2) g(T - t)^2 scoreHat(T - t, x)`. -/
def reverseDrift (T : ℝ) (f g : ℝ → ℝ)
    (scoreHat : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  f (T - t) • x + ((1 / 2 : ℝ) * (g (T - t)) ^ 2) • scoreHat (T - t) x

/-- A trajectory `traj : ℝ → EuclideanSpace ℝ ι` solves the guided reverse ODE
`ẋ(r) = b(r, x(r)) + u(r, x(r))` on `[t₀, T]` with initial state `traj t₀ = x₀`. -/
def IsControlledTrajectory (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t₀ T : ℝ) (x₀ : EuclideanSpace ℝ ι) (traj : ℝ → EuclideanSpace ℝ ι) : Prop :=
  traj t₀ = x₀ ∧ ∀ r ∈ Icc t₀ T, HasDerivAt traj (b r (traj r) + u r (traj r)) r

lemma isControlledTrajectory_iff {b u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ ι} {traj : ℝ → EuclideanSpace ℝ ι} :
    IsControlledTrajectory b u t₀ T x₀ traj ↔
      traj t₀ = x₀ ∧ ∀ r ∈ Icc t₀ T, HasDerivAt traj (b r (traj r) + u r (traj r)) r :=
  Iff.rfl

theorem IsControlledTrajectory.init {b u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ ι} {traj : ℝ → EuclideanSpace ℝ ι}
    (h : IsControlledTrajectory b u t₀ T x₀ traj) :
    traj t₀ = x₀ :=
  h.1

theorem IsControlledTrajectory.hasDerivAt {b u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ ι} {traj : ℝ → EuclideanSpace ℝ ι}
    (h : IsControlledTrajectory b u t₀ T x₀ traj) {r : ℝ} (hr : r ∈ Icc t₀ T) :
    HasDerivAt traj (b r (traj r) + u r (traj r)) r :=
  h.2 r hr

/-- Every controlled trajectory is continuous on `[t₀, T]`. -/
theorem IsControlledTrajectory.continuousOn {b u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {t₀ T : ℝ} {x₀ : EuclideanSpace ℝ ι} {traj : ℝ → EuclideanSpace ℝ ι}
    (h : IsControlledTrajectory b u t₀ T x₀ traj) :
    ContinuousOn traj (Icc t₀ T) :=
  fun r hr ↦ (h.2 r hr).continuousAt.continuousWithinAt

/-- Admissibility of a feedback control field `u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`:
for every initial pair `(t, x) ∈ [0, T] × ℝ^d`, the closed-loop ODE admits a unique trajectory on
`[t, T]` along which `r ↦ u r (traj r)` is continuous (hence interval-integrable). -/
def IsAdmissibleControl (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι,
    (∃ traj : ℝ → EuclideanSpace ℝ ι,
      IsControlledTrajectory b u t T x traj ∧
      ContinuousOn (fun r ↦ u r (traj r)) (Icc t T)) ∧
    (∀ traj₁ traj₂ : ℝ → EuclideanSpace ℝ ι,
      IsControlledTrajectory b u t T x traj₁ →
      IsControlledTrajectory b u t T x traj₂ →
      EqOn traj₁ traj₂ (Icc t T))

lemma isAdmissibleControl_iff {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsAdmissibleControl b T u ↔
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι,
        (∃ traj : ℝ → EuclideanSpace ℝ ι,
          IsControlledTrajectory b u t T x traj ∧
          ContinuousOn (fun r ↦ u r (traj r)) (Icc t T)) ∧
        (∀ traj₁ traj₂ : ℝ → EuclideanSpace ℝ ι,
          IsControlledTrajectory b u t T x traj₁ →
          IsControlledTrajectory b u t T x traj₂ →
          EqOn traj₁ traj₂ (Icc t T)) :=
  Iff.rfl

/-- Selected closed-loop state trajectory `x^u(·; t, x)` for an admissible control `u`. -/
def controlTraj (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ → EuclideanSpace ℝ ι := by
  classical
  exact if h : ∃ traj : ℝ → EuclideanSpace ℝ ι,
      IsControlledTrajectory b u t T x traj ∧
      ContinuousOn (fun r ↦ u r (traj r)) (Icc t T) then
    Classical.choose h
  else
    fun _ ↦ x

/-- Specification of `controlTraj` for an admissible control `u`. -/
theorem controlTraj_spec {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : IsAdmissibleControl b T u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    IsControlledTrajectory b u t T x (controlTraj b T u t x) ∧
    ContinuousOn (fun r ↦ u r (controlTraj b T u t x r)) (Icc t T) := by
  classical
  have hex := (hu t ht x).1
  simp only [controlTraj, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Any controlled trajectory of an admissible control `u` agrees with `controlTraj` on `[t, T]`. -/
theorem controlTraj_eqOn {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : IsAdmissibleControl b T u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι)
    {traj : ℝ → EuclideanSpace ℝ ι} (htraj : IsControlledTrajectory b u t T x traj) :
    EqOn (controlTraj b T u t x) traj (Icc t T) :=
  (hu t ht x).2 _ _ (controlTraj_spec hu ht x).1 htraj

/-- Deterministic AID control objective
`J^u(t, x; ξ) := Ψ̄(x^u(T)) + ∫_t^T (β / 2) ‖u(r, x^u(r))‖^2 dr`. -/
def detCost (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (psiBar : EuclideanSpace ℝ ι → ℝ) (T β : ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  psiBar (controlTraj b T u t x T) +
    ∫ r in t..T, (β / 2) * ‖u r (controlTraj b T u t x r)‖ ^ 2

theorem detCost_def (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (psiBar : EuclideanSpace ℝ ι → ℝ) (T β : ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    detCost b psiBar T β u t x =
      psiBar (controlTraj b T u t x T) +
        ∫ r in t..T, (β / 2) * ‖u r (controlTraj b T u t x r)‖ ^ 2 := by
  unfold detCost; rfl

/-- Deterministic AID value function `V(t, x; ξ) := inf_{u ∈ U(ξ)} J^u(t, x; ξ)`. -/
def detValue (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (psiBar : EuclideanSpace ℝ ι → ℝ) (T β : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  sInf {v : ℝ | ∃ u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
    IsAdmissibleControl b T u ∧ v = detCost b psiBar T β u t x}

end DynamicsAndControl

section HamiltonianAndHJB

variable {ι : Type*} [Fintype ι]

/-- Deterministic HJB Hamiltonian `H(g, b₀, u) := ⟪g, b₀ + u⟫ + (β / 2) ‖u‖^2`. -/
def detHamiltonian (β : ℝ) (g b₀ u : EuclideanSpace ℝ ι) : ℝ :=
  ⟪g, b₀ + u⟫ + (β / 2) * ‖u‖ ^ 2

theorem detHamiltonian_def (β : ℝ) (g b₀ u : EuclideanSpace ℝ ι) :
    detHamiltonian β g b₀ u = ⟪g, b₀ + u⟫ + (β / 2) * ‖u‖ ^ 2 := by
  unfold detHamiltonian; rfl

/-- Pointwise minimizer `u* = -(1 / β) g` of the strictly convex quadratic Hamiltonian. -/
def detOptimalControlAt (β : ℝ) (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (-(1 / β)) • g

omit [Fintype ι] in
theorem detOptimalControlAt_def (β : ℝ) (g : EuclideanSpace ℝ ι) :
    detOptimalControlAt β g = (-(1 / β)) • g := by
  unfold detOptimalControlAt; rfl

/-- Completing the square for the deterministic Hamiltonian when `β ≠ 0`. -/
theorem detHamiltonian_complete_square {β : ℝ} (hβ : β ≠ 0)
    (g b₀ u : EuclideanSpace ℝ ι) :
    detHamiltonian β g b₀ u =
      ⟪g, b₀⟫ - (1 / (2 * β)) * ‖g‖ ^ 2 + (β / 2) * ‖u - detOptimalControlAt β g‖ ^ 2 := by
  unfold detHamiltonian detOptimalControlAt
  have hnorm :
      ‖u - (-(1 / β)) • g‖ ^ 2 =
        ‖u‖ ^ 2 + 2 * (1 / β) * ⟪g, u⟫ + (1 / β) ^ 2 * ‖g‖ ^ 2 := by
    rw [sub_eq_add_neg, neg_smul, neg_neg, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right, real_inner_comm]
    ring
  rw [inner_add_right, hnorm]
  field_simp [hβ]
  ring

/-- Lower bound `⟪g, b₀⟫ - (1 / (2 * β)) ‖g‖^2 ≤ H(g, b₀, u)` for `β > 0`. -/
theorem detHamiltonian_ge {β : ℝ} (hβ : 0 < β) (g b₀ u : EuclideanSpace ℝ ι) :
    ⟪g, b₀⟫ - (1 / (2 * β)) * ‖g‖ ^ 2 ≤ detHamiltonian β g b₀ u := by
  rw [detHamiltonian_complete_square hβ.ne']
  have hnonneg : 0 ≤ (β / 2) * ‖u - detOptimalControlAt β g‖ ^ 2 := by positivity
  linarith

/-- Characterization of the unique minimizer `u* = -(1 / β) g` of `detHamiltonian` for `β > 0`. -/
theorem detHamiltonian_eq_min_iff {β : ℝ} (hβ : 0 < β) (g b₀ u : EuclideanSpace ℝ ι) :
    detHamiltonian β g b₀ u = ⟪g, b₀⟫ - (1 / (2 * β)) * ‖g‖ ^ 2 ↔
      u = detOptimalControlAt β g := by
  rw [detHamiltonian_complete_square hβ.ne']
  constructor
  · intro h
    have hzero : (β / 2) * ‖u - detOptimalControlAt β g‖ ^ 2 = 0 := by linarith
    have hnorm : ‖u - detOptimalControlAt β g‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by positivity)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · intro hu
    rw [hu, sub_self, norm_zero]
    ring

/-- The infimum of `detHamiltonian β g b₀` over `u ∈ ℝ^d` equals `⟪g, b₀⟫ - (1 / (2 * β)) ‖g‖^2`. -/
theorem sInf_range_detHamiltonian {β : ℝ} (hβ : 0 < β) (g b₀ : EuclideanSpace ℝ ι) :
    sInf (Set.range (detHamiltonian β g b₀)) = ⟪g, b₀⟫ - (1 / (2 * β)) * ‖g‖ ^ 2 := by
  apply le_antisymm
  · apply csInf_le ⟨⟪g, b₀⟫ - (1 / (2 * β)) * ‖g‖ ^ 2, ?_⟩
    · refine ⟨detOptimalControlAt β g, ?_⟩
      exact (detHamiltonian_eq_min_iff hβ g b₀ _).mpr rfl
    · rintro _ ⟨u, rfl⟩
      exact detHamiltonian_ge hβ g b₀ u
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨u, rfl⟩
    exact detHamiltonian_ge hβ g b₀ u

/-- Time partial derivative `V_t(t, x)` of a scalar function `V : ℝ → EuclideanSpace ℝ ι → ℝ`. -/
def timeDeriv (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  deriv (fun s ↦ V s x) t

omit [Fintype ι] in
theorem timeDeriv_def (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    timeDeriv V t x = deriv (fun s ↦ V s x) t := by
  unfold timeDeriv; rfl

/-- Spatial gradient `∇_x V(t, x)` of a scalar function `V : ℝ → EuclideanSpace ℝ ι → ℝ`. -/
def spaceGrad (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  gradient (fun y ↦ V t y) x

theorem spaceGrad_def (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    spaceGrad V t x = gradient (fun y ↦ V t y) x := by
  unfold spaceGrad; rfl

/-- Classical `C^1` regularity of a value function `V(t, x)` on `[0, T] × ℝ^d`: joint
differentiability together with continuity of `V_t` and `∇_x V` on `[0, T] × ℝ^d`. -/
def IsClassicalValueReg (T : ℝ) (V : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι,
    DifferentiableAt ℝ (Function.uncurry V) (t, x)) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ timeDeriv V p.1 p.2) (Icc 0 T ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ spaceGrad V p.1 p.2) (Icc 0 T ×ˢ univ)

lemma isClassicalValueReg_iff {T : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ} :
    IsClassicalValueReg T V ↔
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι,
        DifferentiableAt ℝ (Function.uncurry V) (t, x)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ timeDeriv V p.1 p.2) (Icc 0 T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ spaceGrad V p.1 p.2) (Icc 0 T ×ˢ univ) :=
  Iff.rfl

theorem IsClassicalValueReg.differentiableAt {T : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hreg : IsClassicalValueReg T V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ (Function.uncurry V) (t, x) :=
  hreg.1 t ht x

theorem IsClassicalValueReg.continuousOn_timeDeriv {T : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hreg : IsClassicalValueReg T V) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ timeDeriv V p.1 p.2) (Icc 0 T ×ˢ univ) :=
  hreg.2.1

theorem IsClassicalValueReg.continuousOn_spaceGrad {T : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hreg : IsClassicalValueReg T V) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ spaceGrad V p.1 p.2) (Icc 0 T ×ˢ univ) :=
  hreg.2.2

/-- Chain rule along a differentiable trajectory `traj` for a `C^1` value function `V`:
`d/dr V(r, traj r) = V_t(r, traj r) + ⟪∇_x V(r, traj r), deriv traj r⟫`. -/
theorem IsClassicalValueReg.hasDerivAt_comp {T : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hreg : IsClassicalValueReg T V) {traj : ℝ → EuclideanSpace ℝ ι}
    {v : EuclideanSpace ℝ ι} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (htraj : HasDerivAt traj v r) :
    HasDerivAt (fun s ↦ V s (traj s)) (timeDeriv V r (traj r) + ⟪spaceGrad V r (traj r), v⟫) r := by
  have hdiff := hreg.1 r hr (traj r)
  have hpair : HasDerivAt (fun s ↦ (s, traj s)) ((1 : ℝ), v) r :=
    HasDerivAt.prodMk (hasDerivAt_id r) htraj
  have hcomp : HasDerivAt (Function.uncurry V ∘ fun s ↦ (s, traj s))
      (fderiv ℝ (Function.uncurry V) (r, traj r) (1, v)) r :=
    HasFDerivAt.comp_hasDerivAt r hdiff.hasFDerivAt hpair
  have ht_deriv : HasDerivAt (Function.uncurry V ∘ fun s ↦ (s, traj r))
      (fderiv ℝ (Function.uncurry V) (r, traj r) (1, 0)) r :=
    HasFDerivAt.comp_hasDerivAt r hdiff.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r (traj r)))
  have hx_fderiv : HasFDerivAt (fun y ↦ V r y)
      ((fderiv ℝ (Function.uncurry V) (r, traj r)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)))
      (traj r) :=
    hdiff.hasFDerivAt.comp (traj r)
      (HasFDerivAt.prodMk (hasFDerivAt_const r (traj r)) (hasFDerivAt_id (traj r)))
  have hlin : fderiv ℝ (Function.uncurry V) (r, traj r) (1, v) =
      fderiv ℝ (Function.uncurry V) (r, traj r) (1, 0) +
      fderiv ℝ (Function.uncurry V) (r, traj r) (0, v) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  have hgrad : ⟪spaceGrad V r (traj r), v⟫ =
      fderiv ℝ (Function.uncurry V) (r, traj r) (0, v) := by
    unfold spaceGrad gradient
    rw [InnerProductSpace.toDual_symm_apply, hx_fderiv.fderiv]
    rfl
  change HasDerivAt (Function.uncurry V ∘ fun s ↦ (s, traj s)) _ r
  rw [hlin, ← ht_deriv.deriv, ← hgrad] at hcomp
  exact hcomp

/-- Integral telescoping identity along `[t, T]` for a `C^1` function `V` along a trajectory
`traj` satisfying `traj t = x` and `traj' r = v r` on `[t, T]`. -/
theorem IsClassicalValueReg.sub_eval_eq_integral {T : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hreg : IsClassicalValueReg T V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : EuclideanSpace ℝ ι}
    {traj : ℝ → EuclideanSpace ℝ ι} {v : ℝ → EuclideanSpace ℝ ι}
    (htraj0 : traj t = x) (htraj : ∀ r ∈ Icc t T, HasDerivAt traj (v r) r)
    (hv_cont : ContinuousOn v (Icc t T)) :
    V T (traj T) - V t x =
      ∫ r in t..T, (timeDeriv V r (traj r) + ⟪spaceGrad V r (traj r), v r⟫) := by
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  have htraj_cont : ContinuousOn traj (Icc t T) :=
    fun r hr ↦ (htraj r hr).continuousAt.continuousWithinAt
  have hderiv : ∀ r ∈ uIcc t T, HasDerivAt (fun s ↦ V s (traj s))
      (timeDeriv V r (traj r) + ⟪spaceGrad V r (traj r), v r⟫) r := by
    rw [uIcc_of_le ht.2]
    intro r hr
    exact hreg.hasDerivAt_comp (hsub hr) (htraj r hr)
  have hint : IntervalIntegrable
      (fun r ↦ timeDeriv V r (traj r) + ⟪spaceGrad V r (traj r), v r⟫) volume t T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.2]
    have hmap : ContinuousOn (fun r ↦ (r, traj r)) (Icc t T) :=
      continuousOn_id.prodMk htraj_cont
    have hVt : ContinuousOn (fun r ↦ timeDeriv V r (traj r)) (Icc t T) :=
      (hreg.2.1.mono (Set.prod_mono hsub (subset_univ _))).comp hmap
        (fun r hr ↦ ⟨hr, mem_univ _⟩)
    have hVx : ContinuousOn (fun r ↦ spaceGrad V r (traj r)) (Icc t T) :=
      (hreg.2.2.mono (Set.prod_mono hsub (subset_univ _))).comp hmap
        (fun r hr ↦ ⟨hr, mem_univ _⟩)
    exact hVt.add (hVx.inner hv_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [htraj0] at hftc
  exact hftc.symm

/-- Classical solution predicate for the deterministic HJB equation
`V_t(t, x) + inf_{u ∈ ℝ^d} { ⟪∇_x V(t, x), b(t, x) + u⟫ + (β / 2) ‖u‖^2 } = 0`
with terminal condition `V(T, x) = Ψ̄(x)`. -/
structure IsClassicalDetHJB (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (psiBar : EuclideanSpace ℝ ι → ℝ) (T β : ℝ)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop where
  /-- Classical `C^1` regularity of `V` on `[0, T] × ℝ^d`. -/
  reg : IsClassicalValueReg T V
  /-- Deterministic Hamilton–Jacobi–Bellman PDE on `[0, T] × ℝ^d`. -/
  pde : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι,
    timeDeriv V t x + sInf (Set.range (detHamiltonian β (spaceGrad V t x) (b t x))) = 0
  /-- Terminal condition `V(T, x) = Ψ̄(x)`. -/
  terminal : ∀ x : EuclideanSpace ℝ ι, V T x = psiBar x

/-- Explicit PDE form of the deterministic HJB equation after evaluating the quadratic infimum. -/
theorem IsClassicalDetHJB.pde_explicit {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalDetHJB b psiBar T β V) (hβ : 0 < β)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    timeDeriv V t x + ⟪spaceGrad V t x, b t x⟫ -
      (1 / (2 * β)) * ‖spaceGrad V t x‖ ^ 2 = 0 := by
  have hpde := hV.pde t ht x
  rw [sInf_range_detHamiltonian hβ] at hpde
  linarith

/-- Deterministic verification identity: along any admissible control `u` (when `b` is continuous),
`J^u(t, x) - V(t, x) = ∫_t^T (V_t + H(∇_x V, b, u)) dr`. -/
theorem IsClassicalDetHJB.detCost_sub_eq {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalDetHJB b psiBar T β V)
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : IsAdmissibleControl b T u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    detCost b psiBar T β u t x - V t x =
      ∫ r in t..T,
        (timeDeriv V r (controlTraj b T u t x r) +
          detHamiltonian β (spaceGrad V r (controlTraj b T u t x r))
            (b r (controlTraj b T u t x r))
            (u r (controlTraj b T u t x r))) := by
  have hspec := controlTraj_spec hu ht x
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  have hb_cont : ContinuousOn (fun r ↦ b r (controlTraj b T u t x r)) (Icc t T) :=
    (hb.mono (Set.prod_mono hsub (subset_univ _))).comp
      (continuousOn_id.prodMk hspec.1.continuousOn) (fun r hr ↦ ⟨hr, mem_univ _⟩)
  have htel := hV.reg.sub_eval_eq_integral ht hspec.1.1 hspec.1.2 (hb_cont.add hspec.2)
  rw [hV.terminal] at htel
  have hint_u : IntervalIntegrable
      (fun r ↦ (β / 2) * ‖u r (controlTraj b T u t x r)‖ ^ 2) volume t T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.2]
    exact continuousOn_const.mul (hspec.2.norm.pow 2)
  have hint_V : IntervalIntegrable
      (fun r ↦ timeDeriv V r (controlTraj b T u t x r) +
        ⟪spaceGrad V r (controlTraj b T u t x r),
          b r (controlTraj b T u t x r) + u r (controlTraj b T u t x r)⟫) volume t T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.2]
    have hmap : ContinuousOn (fun r ↦ (r, controlTraj b T u t x r)) (Icc t T) :=
      continuousOn_id.prodMk hspec.1.continuousOn
    have hVt : ContinuousOn (fun r ↦ timeDeriv V r (controlTraj b T u t x r)) (Icc t T) :=
      (hV.reg.2.1.mono (Set.prod_mono hsub (subset_univ _))).comp hmap
        (fun r hr ↦ ⟨hr, mem_univ _⟩)
    have hVx : ContinuousOn (fun r ↦ spaceGrad V r (controlTraj b T u t x r)) (Icc t T) :=
      (hV.reg.2.2.mono (Set.prod_mono hsub (subset_univ _))).comp hmap
        (fun r hr ↦ ⟨hr, mem_univ _⟩)
    exact hVt.add (hVx.inner (hb_cont.add hspec.2))
  unfold detCost detHamiltonian
  calc
    psiBar (controlTraj b T u t x T) +
        (∫ r in t..T, (β / 2) * ‖u r (controlTraj b T u t x r)‖ ^ 2) - V t x
      = (psiBar (controlTraj b T u t x T) - V t x) +
          ∫ r in t..T, (β / 2) * ‖u r (controlTraj b T u t x r)‖ ^ 2 := by ring
    _ = (∫ r in t..T, (timeDeriv V r (controlTraj b T u t x r) +
            ⟪spaceGrad V r (controlTraj b T u t x r),
              b r (controlTraj b T u t x r) + u r (controlTraj b T u t x r)⟫)) +
          ∫ r in t..T, (β / 2) * ‖u r (controlTraj b T u t x r)‖ ^ 2 := by rw [htel]
    _ = ∫ r in t..T, (timeDeriv V r (controlTraj b T u t x r) +
          (⟪spaceGrad V r (controlTraj b T u t x r),
              b r (controlTraj b T u t x r) + u r (controlTraj b T u t x r)⟫ +
            (β / 2) * ‖u r (controlTraj b T u t x r)‖ ^ 2)) := by
        rw [← intervalIntegral.integral_add hint_V hint_u]
        refine intervalIntegral.integral_congr fun r _ ↦ by ring

/-- Deterministic HJB verification lower bound: `V(t, x) ≤ J^u(t, x)` for every admissible
control `u`. -/
theorem IsClassicalDetHJB.verification_le {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalDetHJB b psiBar T β V) (hβ : 0 < β)
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    {u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : IsAdmissibleControl b T u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    V t x ≤ detCost b psiBar T β u t x := by
  have hid := hV.detCost_sub_eq hb hu ht x
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  have hnonneg : 0 ≤ ∫ r in t..T,
      (timeDeriv V r (controlTraj b T u t x r) +
        detHamiltonian β (spaceGrad V r (controlTraj b T u t x r))
          (b r (controlTraj b T u t x r))
          (u r (controlTraj b T u t x r))) := by
    refine intervalIntegral.integral_nonneg ht.2 fun r hr ↦ ?_
    have hpde := hV.pde_explicit hβ (hsub hr) (controlTraj b T u t x r)
    have hge := detHamiltonian_ge hβ (spaceGrad V r (controlTraj b T u t x r))
      (b r (controlTraj b T u t x r)) (u r (controlTraj b T u t x r))
    linarith
  linarith

/-- Feedback control field `u*(t, x) := -(1 / β) ∇_x V(t, x)` induced by a classical deterministic
HJB solution `V`. -/
def detOptimalFeedback (β : ℝ) (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  detOptimalControlAt β (spaceGrad V t x)

theorem detOptimalFeedback_def (β : ℝ) (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    detOptimalFeedback β V t x = detOptimalControlAt β (spaceGrad V t x) := by
  unfold detOptimalFeedback; rfl

/-- Attained cost equality `J^{u*}(t, x) = V(t, x)` for the deterministic feedback guidance
`u*(t, x) = -(1 / β) ∇_x V(t, x)`. -/
theorem IsClassicalDetHJB.detCost_optimalFeedback_eq
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalDetHJB b psiBar T β V) (hβ : 0 < β)
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    (huStar : IsAdmissibleControl b T (detOptimalFeedback β V))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    detCost b psiBar T β (detOptimalFeedback β V) t x = V t x := by
  have hid := hV.detCost_sub_eq hb huStar ht x
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  have hzero : (∫ r in t..T,
      (timeDeriv V r (controlTraj b T (detOptimalFeedback β V) t x r) +
        detHamiltonian β (spaceGrad V r (controlTraj b T (detOptimalFeedback β V) t x r))
          (b r (controlTraj b T (detOptimalFeedback β V) t x r))
          (detOptimalFeedback β V r (controlTraj b T (detOptimalFeedback β V) t x r)))) = 0 := by
    have hcongr : EqOn
        (fun r ↦ timeDeriv V r (controlTraj b T (detOptimalFeedback β V) t x r) +
          detHamiltonian β (spaceGrad V r (controlTraj b T (detOptimalFeedback β V) t x r))
            (b r (controlTraj b T (detOptimalFeedback β V) t x r))
            (detOptimalFeedback β V r (controlTraj b T (detOptimalFeedback β V) t x r)))
        (fun _ ↦ (0 : ℝ)) (uIcc t T) := by
      rw [uIcc_of_le ht.2]
      intro r hr
      have hpde := hV.pde_explicit hβ (hsub hr)
        (controlTraj b T (detOptimalFeedback β V) t x r)
      have hmin := (detHamiltonian_eq_min_iff hβ
        (spaceGrad V r (controlTraj b T (detOptimalFeedback β V) t x r))
        (b r (controlTraj b T (detOptimalFeedback β V) t x r))
        (detOptimalFeedback β V r (controlTraj b T (detOptimalFeedback β V) t x r))).mpr rfl
      linarith
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  linarith

/-- Optimality of `u*(t, x) = -(1 / β) ∇_x V(t, x)` for the deterministic AID problem:
`V(t, x) = detValue(t, x) = J^{u*}(t, x)`. -/
theorem IsClassicalDetHJB.eq_detValue
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalDetHJB b psiBar T β V) (hβ : 0 < β)
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    (huStar : IsAdmissibleControl b T (detOptimalFeedback β V))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    V t x = detValue b psiBar T β t x ∧
      detCost b psiBar T β (detOptimalFeedback β V) t x = detValue b psiBar T β t x := by
  have hval : V t x = detValue b psiBar T β t x := by
    apply le_antisymm
    · have hNE : {v : ℝ | ∃ u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
          IsAdmissibleControl b T u ∧ v = detCost b psiBar T β u t x}.Nonempty :=
        ⟨detCost b psiBar T β (detOptimalFeedback β V) t x,
          ⟨detOptimalFeedback β V, huStar, rfl⟩⟩
      apply le_csInf hNE
      rintro _ ⟨u, hu, rfl⟩
      exact hV.verification_le hβ hb hu ht x
    · have hBdd : BddBelow {v : ℝ | ∃ u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
          IsAdmissibleControl b T u ∧ v = detCost b psiBar T β u t x} := by
        refine ⟨V t x, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        exact hV.verification_le hβ hb hu ht x
      have hMem : detCost b psiBar T β (detOptimalFeedback β V) t x ∈
          {v : ℝ | ∃ u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
            IsAdmissibleControl b T u ∧ v = detCost b psiBar T β u t x} :=
        ⟨detOptimalFeedback β V, huStar, rfl⟩
      rw [← hV.detCost_optimalFeedback_eq hβ hb huStar ht x]
      exact csInf_le hBdd hMem
  exact ⟨hval, (hV.detCost_optimalFeedback_eq hβ hb huStar ht x).trans hval⟩

end HamiltonianAndHJB

end Papers.arxiv_2605_13010
