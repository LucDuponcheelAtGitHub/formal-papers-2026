module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NonlinearEquations.ArmijoResidual
public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2609_30173.GridSFMModel

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrete Step-Halving Power Flow, Wired Fine-Tuning Loss, and Algorithm 1

Complete physics-informed fine-tuning pipeline for `arXiv:2609.30173v2`:

1. **Supremum `ℓ_∞` residual norm (`linfNorm`) and discrete step-halving Newton solver
   (`eq:newton`)**:
   - `linfNorm r := ‖WithLp.equiv 2 (ι → ℝ) r‖` (using the canonical `Pi` sup norm), bridged to
     `NumericalAnalysis.NonlinearEquations.IsAbsLInfConverged` and `‖r‖` (`linfNorm_le_norm`);
   - `newtonStepHalving`: discrete backtracking choosing the largest factor
     `β_k ∈ {(1/2)^0, (1/2)^1, ...}` (`j < maxBacktrack`) that strictly decreases `linfNorm`,
     reusing `armijoBacktrack` (`α = 0`, `γ = 1/2`);
   - `exists_newtonStepHalving_of_hasFDerivAt`: universal existence of a step-halving decrease
     whenever `r(y₀; u) ≠ 0` and `J` is invertible (using `armijoBacktrack` completeness in
     `PaperLib`);
   - `newtonPowerFlowIter` & `newtonPowerFlowSolve` (`40`-step cap, `10⁻⁵` convergence test).
2. **Wired fine-tuning loss (`eq:finetune-loss`) and `pfResidual` IFT specialization**:
   - `ACOPFGrid.finetuneLossAtControls`: evaluates generation cost `genCost`, inequality
     violations `log(1 + [tildeH]_+)` on `grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree`,
     equality violations `log(1 + |r_m|)` and squared failure penalty `‖r‖_2^2` on
     `r = grid.pfResidual pHatGen vHatCtrl θ vFree`, and `pretrainLoss` on `(pHatGen, vHatCtrl)`;
   - zero-violation collapse when `r = 0` and `tildeH ≤ 0`;
   - direct specialization of `implicit_state_fderiv_eq` and `implicit_adjoint_gradient_eq` onto
     `ACOPFGrid.pfResidual` over a local convergent neighborhood `∀ᶠ u in 𝓝 u₀`.
3. **Algorithm 1 (`alg:finetune-step`)**:
   DC-angle initialization, `≤ 40`-step Newton rollout, `‖r‖_∞ < 10⁻⁵` convergence dispatch
   selecting the IFT adjoint gradient vs retained explicit gradient across batch scenarios, and
   `Optimization.adamStep` parameter update.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- Section IV `\label{alg:finetune-step}` (`main.tex:1068-1104`) and `\label{eq:newton}`
  (`1146-1155`): `linfNorm`, `IsPowerFlowConverged`, `newtonStepHalving`,
  `exists_newtonStepHalving_of_hasFDerivAt`, `newtonPowerFlowSolve`, `dcBusAngles`,
  `finetuneScenarioGrad`, `finetuneBatchStep`, `finetuneAdamStep`.
- `\label{eq:finetune-loss}` (`1173-1186`): `ACOPFGrid.finetuneLossAtControls`,
  `finetuneLossAtControls_of_feasible_pf`.
- `\label{eq:grad-routes}` (`1204-1221`): `ACOPFGrid.pfResidual_implicit_state_fderiv_eq`,
  `ACOPFGrid.pfResidual_implicit_adjoint_gradient_eq`.

## Formalization Notes

None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open NumericalAnalysis.NonlinearEquations Optimization Filter
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. `ℓ_∞` Residual Norm and Discrete Step-Halving Newton Solver (`eq:newton`) -/

section DiscreteNewton

/-- Supremum (`ℓ_∞`) norm `‖r‖_∞ := max_i |r_i|` of a vector `r : EuclideanSpace ℝ ι`, realized
via the canonical `Pi` supremum norm on `ι → ℝ`. -/
noncomputable def linfNorm {ι : Type*} [Fintype ι] (r : EuclideanSpace ℝ ι) : ℝ :=
  ‖r.ofLp‖

theorem linfNorm_def {ι : Type*} [Fintype ι] (r : EuclideanSpace ℝ ι) :
    linfNorm r = ‖r.ofLp‖ := by rfl

@[simp]
theorem linfNorm_zero {ι : Type*} [Fintype ι] : linfNorm (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [linfNorm_def]

theorem linfNorm_nonneg {ι : Type*} [Fintype ι] (r : EuclideanSpace ℝ ι) : 0 ≤ linfNorm r := by
  exact norm_nonneg _

@[simp]
theorem linfNorm_eq_zero_iff {ι : Type*} [Fintype ι] {r : EuclideanSpace ℝ ι} :
    linfNorm r = 0 ↔ r = 0 := by
  simp [linfNorm_def]

/-- Every coordinate satisfies `|r i| ≤ linfNorm r`. -/
theorem abs_apply_le_linfNorm {ι : Type*} [Fintype ι] (r : EuclideanSpace ℝ ι) (i : ι) :
    |r i| ≤ linfNorm r := by
  simpa [linfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm r.ofLp i

/-- The `ℓ_∞` norm is bounded above by the Euclidean `ℓ_2` norm: `‖r‖_∞ ≤ ‖r‖_2`. -/
theorem linfNorm_le_norm {ι : Type*} [Fintype ι] (r : EuclideanSpace ℝ ι) :
    linfNorm r ≤ ‖r‖ := by
  simpa [linfNorm_def] using norm_le_l2ResidualNorm r.ofLp

/-- Equivalence between `linfNorm (F x) < ε` and `IsAbsLInfConverged` from `PaperLib`. -/
theorem linfNorm_lt_iff_isAbsLInfConverged {ι : Type*} [Fintype ι]
    (F : (ι → ℝ) → (ι → ℝ)) (ε : ℝ) (x : ι → ℝ) :
    linfNorm ((WithLp.equiv 2 (ι → ℝ)).symm (F x)) < ε ↔ IsAbsLInfConverged F ε x := by
  simp [linfNorm_def, isAbsLInfConverged_iff]

/-- Power-flow `ℓ_∞` convergence criterion `‖r‖_∞ ≤ tol` (paper default `tol = 10⁻⁵` p.u., or
strict `< tol` in Algorithm 1). -/
def IsPowerFlowConverged {ι : Type*} [Fintype ι] (tol : ℝ) (r : EuclideanSpace ℝ ι) : Prop :=
  linfNorm r ≤ tol

theorem isPowerFlowConverged_iff {ι : Type*} [Fintype ι] {tol : ℝ} {r : EuclideanSpace ℝ ι} :
    IsPowerFlowConverged tol r ↔ linfNorm r ≤ tol := Iff.rfl

/-- Discrete step-halving line search (`eq:newton`): picks the largest step size
`β_k ∈ {1, 1/2, 1/4, ..., (1/2)^{maxBacktrack - 1}}` (with floor `βMin`) satisfying the
strict `ℓ_∞` decrease `‖r(y + β d; u)‖_∞ < ‖r(y; u)‖_∞`, realized directly via `armijoBacktrack`
with `α = 0`, `γ = 1 / 2` on `y ↦ (r ((WithLp.equiv 2 _).symm y) u).ofLp`. -/
noncomputable def newtonStepHalving {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y : EuclideanSpace ℝ ιY) (u : EuclideanSpace ℝ ιU) (d : EuclideanSpace ℝ ιY)
    (βMin : ℝ) (maxBacktrack : ℕ) : Option ℝ :=
  armijoBacktrack (fun yv : ιY → ℝ ↦ (r ((WithLp.equiv 2 (ιY → ℝ)).symm yv) u).ofLp)
    0 (1 / 2) βMin y.ofLp d.ofLp maxBacktrack

/-- Characterization of `newtonStepHalving ... = some β`: `β = (1 / 2) ^ j` is the smallest index
`j < maxBacktrack` with `βMin < (1 / 2) ^ j` strictly decreasing `linfNorm`. -/
theorem newtonStepHalving_eq_some_iff {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y : EuclideanSpace ℝ ιY) (u : EuclideanSpace ℝ ιU) (d : EuclideanSpace ℝ ιY)
    {βMin β : ℝ} {maxBacktrack : ℕ} :
    newtonStepHalving r y u d βMin maxBacktrack = some β ↔
      ∃ j < maxBacktrack, β = (1 / 2 : ℝ) ^ j ∧ βMin < β ∧ 0 < β ∧
        linfNorm (r (y + β • d) u) < linfNorm (r y u) ∧
        ∀ i < j, βMin < (1 / 2 : ℝ) ^ i ∧
          ¬ (0 < (1 / 2 : ℝ) ^ i ∧
            linfNorm (r (y + ((1 / 2 : ℝ) ^ i) • d) u) < linfNorm (r y u)) := by
  simp only [newtonStepHalving, armijoBacktrack_eq_some_iff_spec, isResidualArmijoStep_iff,
    zero_mul, sub_zero, one_mul, linfNorm_def, WithLp.equiv_symm_apply]
  have hlin : ∀ a : ℝ, WithLp.toLp 2 (y.ofLp + a • d.ofLp) = y + a • d := fun _ ↦ rfl
  simp only [hlin, WithLp.toLp_ofLp, and_assoc]

/-- Every accepted step `β` returned by `newtonStepHalving` strictly reduces `linfNorm (r · u)`
and lies in `(βMin, 1]` with `β = (1 / 2) ^ j`. -/
theorem linfNorm_lt_of_newtonStepHalving_eq_some {ιU ιY : Type*} [Fintype ιY]
    {r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY}
    {y : EuclideanSpace ℝ ιY} {u : EuclideanSpace ℝ ιU} {d : EuclideanSpace ℝ ιY}
    {βMin β : ℝ} {maxBacktrack : ℕ}
    (h : newtonStepHalving r y u d βMin maxBacktrack = some β) :
    linfNorm (r (y + β • d) u) < linfNorm (r y u) ∧
      βMin < β ∧ β ≤ 1 ∧ ∃ j < maxBacktrack, β = (1 / 2 : ℝ) ^ j := by
  obtain ⟨j, hj, rfl, hmin, _, hlt, _⟩ :=
    (newtonStepHalving_eq_some_iff r y u d).mp h
  exact ⟨hlt, hmin, pow_le_one₀ (by norm_num) (by norm_num), j, hj, rfl⟩

/-- **Existence of Discrete Step-Halving Descent (`eq:newton`)**: whenever `r y₀ u₀ ≠ 0` and
`r (·) u₀` has invertible Fréchet derivative `J` at `y₀`, the Newton direction
`d = -J⁻¹ (r y₀ u₀)` admits a step-halving factor `(1 / 2) ^ m` strictly reducing `linfNorm`,
so `newtonStepHalving` succeeds whenever `maxBacktrack` and `βMin` permit that index `m`. -/
theorem exists_newtonStepHalving_of_hasFDerivAt {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (y₀ : EuclideanSpace ℝ ιY) (u₀ : EuclideanSpace ℝ ιU)
    (J : EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY)
    (hr_ne : r y₀ u₀ ≠ 0)
    (hr_fderiv : HasFDerivAt (fun y ↦ r y u₀) J.toContinuousLinearMap y₀) :
    ∃ m : ℕ, linfNorm (r (y₀ + ((1 / 2 : ℝ) ^ m) • (-J.symm (r y₀ u₀))) u₀) <
      linfNorm (r y₀ u₀) := by
  let e : EuclideanSpace ℝ ιY ≃L[ℝ] (ιY → ℝ) := EuclideanSpace.equiv ιY ℝ
  let F : (ιY → ℝ) → (ιY → ℝ) := fun yv ↦ e (r (e.symm yv) u₀)
  let JPi : (ιY → ℝ) →L[ℝ] (ιY → ℝ) :=
    (e.toContinuousLinearMap.comp J.toContinuousLinearMap).comp e.symm.toContinuousLinearMap
  have he_symm : HasFDerivAt (e.symm : (ιY → ℝ) → EuclideanSpace ℝ ιY)
      e.symm.toContinuousLinearMap (e y₀) :=
    e.symm.toContinuousLinearMap.hasFDerivAt
  have hr_at : HasFDerivAt (fun y ↦ r y u₀) J.toContinuousLinearMap (e.symm (e y₀)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hr_fderiv
  have he_fwd : HasFDerivAt (e : EuclideanSpace ℝ ιY → (ιY → ℝ))
      e.toContinuousLinearMap (r y₀ u₀) :=
    e.toContinuousLinearMap.hasFDerivAt
  have hF : HasFDerivAt F JPi (e y₀) := by
    have h1 := hr_at.comp (e y₀) he_symm
    have he_fwd' : HasFDerivAt (e : EuclideanSpace ℝ ιY → (ιY → ℝ))
        e.toContinuousLinearMap (r (e.symm (e y₀)) u₀) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using he_fwd
    simpa [F, JPi, Function.comp_def, ContinuousLinearMap.comp_assoc] using he_fwd'.comp (e y₀) h1
  let d : EuclideanSpace ℝ ιY := -J.symm (r y₀ u₀)
  have hd : JPi (e d) = -F (e y₀) := by
    have hJd : J.toContinuousLinearMap d = -r y₀ u₀ := by simp [d]
    change e (J.toContinuousLinearMap (e.symm (e d))) = -e (r (e.symm (e y₀)) u₀)
    simp [hJd]
  have hFne : F (e y₀) ≠ 0 := by
    intro h0
    apply hr_ne
    have : e (r y₀ u₀) = 0 := by simpa [F] using h0
    exact e.injective (by simpa using this)
  obtain ⟨m, hm⟩ := exists_isResidualArmijoStep_pow hF hd hFne (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, ?_⟩
  have hlt := hm.2
  rw [show (1 : ℝ) - 0 * (1 / 2 : ℝ) ^ m = 1 by ring, one_mul] at hlt
  have hL : F (e y₀ + ((1 / 2 : ℝ) ^ m) • e d) =
      (r (y₀ + ((1 / 2 : ℝ) ^ m) • d) u₀).ofLp := by
    have hin : e.symm (e y₀ + ((1 / 2 : ℝ) ^ m) • e d) = y₀ + ((1 / 2 : ℝ) ^ m) • d := by
      rw [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    simp only [F, hin]
    rfl
  have hR : F (e y₀) = (r y₀ u₀).ofLp := by
    simp only [F, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  simpa only [linfNorm_def, hL, hR] using hlt

/-- Single discrete Newton update step with backtracking: if `linfNorm (r y u) < tol`, leaves `y`
unchanged; otherwise computes `d = -(J y)⁻¹ (r y u)` (when `J y` is supplied as an invertible
operator) and takes the first accepted step-halving factor `β_k` decreasing `linfNorm`, falling back
to `y` if line search exhausts. -/
noncomputable def newtonStepUpdate {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (J : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU →
      Option (EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY))
    (u : EuclideanSpace ℝ ιU) (tol βMin : ℝ) (maxBacktrack : ℕ)
    (y : EuclideanSpace ℝ ιY) : EuclideanSpace ℝ ιY :=
  if linfNorm (r y u) < tol then y
  else
    match J y u with
    | none => y
    | some Jop =>
        let d := -Jop.symm (r y u)
        match newtonStepHalving r y u d βMin maxBacktrack with
        | none => y
        | some β => y + β • d

/-- Bounded `maxSteps`-iteration discrete Newton power-flow loop (`40` steps in GridSFM). -/
noncomputable def newtonPowerFlowSolve {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (J : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU →
      Option (EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY))
    (u : EuclideanSpace ℝ ιU) (tol βMin : ℝ) (maxBacktrack : ℕ) :
    ℕ → EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιY
  | 0, y => y
  | k + 1, y =>
      if linfNorm (r y u) < tol then y
      else newtonPowerFlowSolve r J u tol βMin maxBacktrack k
        (newtonStepUpdate r J u tol βMin maxBacktrack y)

@[simp]
theorem newtonPowerFlowSolve_zero {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (J : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU →
      Option (EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY))
    (u : EuclideanSpace ℝ ιU) (tol βMin : ℝ) (maxBacktrack : ℕ) (y : EuclideanSpace ℝ ιY) :
    newtonPowerFlowSolve r J u tol βMin maxBacktrack 0 y = y := by rfl

/-- Already converged iterates are fixed points of `newtonPowerFlowSolve` for any step budget. -/
theorem newtonPowerFlowSolve_of_linfNorm_lt {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (J : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU →
      Option (EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY))
    (u : EuclideanSpace ℝ ιU) {tol βMin : ℝ} (maxBacktrack maxSteps : ℕ)
    {y : EuclideanSpace ℝ ιY} (hconv : linfNorm (r y u) < tol) :
    newtonPowerFlowSolve r J u tol βMin maxBacktrack maxSteps y = y := by
  cases maxSteps with
  | zero => rfl
  | succ k => simp [newtonPowerFlowSolve, hconv]

/-- Non-increasing `ℓ_∞` residual invariant across every step of `newtonStepUpdate`. -/
theorem linfNorm_newtonStepUpdate_le {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (J : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU →
      Option (EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY))
    (u : EuclideanSpace ℝ ιU) (tol βMin : ℝ) (maxBacktrack : ℕ) (y : EuclideanSpace ℝ ιY) :
    linfNorm (r (newtonStepUpdate r J u tol βMin maxBacktrack y) u) ≤ linfNorm (r y u) := by
  rw [newtonStepUpdate]
  split_ifs
  · exact le_rfl
  · cases hJ : J y u with
    | none => exact le_rfl
    | some Jop =>
        dsimp only
        cases hbt : newtonStepHalving r y u (-Jop.symm (r y u)) βMin maxBacktrack with
        | none => exact le_rfl
        | some β => exact (linfNorm_lt_of_newtonStepHalving_eq_some hbt).1.le

/-- Non-increasing `ℓ_∞` residual invariant across the entire `maxSteps`-capped
`newtonPowerFlowSolve` trajectory. -/
theorem linfNorm_newtonPowerFlowSolve_le {ιU ιY : Type*} [Fintype ιY]
    (r : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU → EuclideanSpace ℝ ιY)
    (J : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιU →
      Option (EuclideanSpace ℝ ιY ≃L[ℝ] EuclideanSpace ℝ ιY))
    (u : EuclideanSpace ℝ ιU) (tol βMin : ℝ) (maxBacktrack maxSteps : ℕ)
    (y : EuclideanSpace ℝ ιY) :
    linfNorm (r (newtonPowerFlowSolve r J u tol βMin maxBacktrack maxSteps y) u) ≤
      linfNorm (r y u) := by
  induction maxSteps generalizing y with
  | zero => exact le_rfl
  | succ k ih =>
      rw [newtonPowerFlowSolve]
      split_ifs
      · exact le_rfl
      · exact (ih _).trans (linfNorm_newtonStepUpdate_le r J u tol βMin maxBacktrack y)

end DiscreteNewton

/-! ### 2. Wired Fine-Tuning Loss (`eq:finetune-loss`) and `pfResidual` IFT Specialization -/

namespace ACOPFGrid

section FinetuneLossAndIFT
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Hyperparameters of the composite physics-informed fine-tuning objective `Φ_ft`
(`eq:finetune-loss` and `eq:pretrain-loss`). -/
structure FinetuneWeights where
  /-- Cost weight `w_c`. -/
  w_c : ℝ
  /-- Power-flow equality residual log-penalty weight `w_g`. -/
  w_g : ℝ
  /-- AC-OPF inequality violation log-penalty weight `w_h`. -/
  w_h : ℝ
  /-- Squared residual merit weight `w_r`. -/
  w_r : ℝ
  /-- Anchor regression weight `w_u`. -/
  w_u : ℝ
  /-- Pretraining active-power weight `w_p`. -/
  w_p : ℝ
  /-- Pretraining voltage-magnitude weight `w_v`. -/
  w_v : ℝ
  /-- Aggregator mean weight `w_μ`. -/
  w_mu : ℝ
  /-- Aggregator top-`k` mean weight `w_τ`. -/
  w_tau : ℝ
  /-- Aggregator max weight `w_∞`. -/
  w_inf : ℝ
  /-- Active-power error tolerance scale `ε_p`. -/
  eps_p : ℝ
  /-- Voltage-magnitude error tolerance scale `ε_v`. -/
  eps_v : ℝ
  /-- Top-`k` count for active generation errors `k_p`. -/
  k_p : ℕ
  /-- Top-`k` count for voltage errors `k_v`. -/
  k_v : ℕ

/-- **Wired Physics-Informed Fine-Tuning Loss (`eq:finetune-loss`)**:
evaluates the five terms directly on the physically restored state
`x = grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree` and power-flow residual
`r = grid.pfResidual pHatGen vHatCtrl θ vFree`:
1. `w_c ∑_{g} c_g(x (.pGen g))` (using recovered slack active power at `g₀` and predicted `p̂^g`);
2. `w_g ∑_m log(1 + |r_m|)` (power-flow equality residual violation);
3. `w_h ∑_k log(1 + [h̃_k(x)]_+)` (AC-OPF inequality violations on the restored operating point);
4. `w_r ‖r‖_2^2` (squared residual merit for stalled-solve descent);
5. `w_u Φ_pt` (anchor regression loss against reference controls `(pTarget, vTarget)`). -/
noncomputable def finetuneLossAtControls (W : FinetuneWeights) (g₀ : Fin n_g)
    (pHatGen pTarget : Fin n_g → ℝ)
    (vHatCtrl vTarget : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) : ℝ :=
  let x := grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree
  let r := grid.pfResidual pHatGen vHatCtrl θ vFree
  let phiPt := pretrainLoss Finset.univ Finset.univ W.k_p W.k_v
    W.w_p W.w_v W.w_mu W.w_tau W.w_inf W.eps_p W.eps_v pHatGen pTarget vHatCtrl vTarget
  W.w_c * grid.liftedCost x +
    W.w_g * ∑ m : grid.PFResidualIdx, Real.log (1 + |r m|) +
    W.w_h * ∑ k : IneqConIdx n_b n_g n_ℓ, Real.log (1 + posPart (grid.tildeH k x)) +
    W.w_r * ‖r‖ ^ 2 +
    W.w_u * phiPt

theorem finetuneLossAtControls_def (W : FinetuneWeights) (g₀ : Fin n_g)
    (pHatGen pTarget : Fin n_g → ℝ)
    (vHatCtrl vTarget : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) :
    grid.finetuneLossAtControls W g₀ pHatGen pTarget vHatCtrl vTarget θ vFree =
      let x := grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree
      let r := grid.pfResidual pHatGen vHatCtrl θ vFree
      let phiPt := pretrainLoss Finset.univ Finset.univ W.k_p W.k_v
        W.w_p W.w_v W.w_mu W.w_tau W.w_inf W.eps_p W.eps_v pHatGen pTarget vHatCtrl vTarget
      W.w_c * grid.liftedCost x +
        W.w_g * ∑ m : grid.PFResidualIdx, Real.log (1 + |r m|) +
        W.w_h * ∑ k : IneqConIdx n_b n_g n_ℓ, Real.log (1 + posPart (grid.tildeH k x)) +
        W.w_r * ‖r‖ ^ 2 +
        W.w_u * phiPt := by rfl

/-- When the power-flow solve converges (`r = 0`) and the restored state satisfies all inequality
limits (`restoreFromPowerFlow ∈ grid.feasibleSet`), both elastic log-penalty terms and `‖r‖²` vanish
identically, collapsing `finetuneLossAtControls` to generation cost plus `w_u * Φ_pt`. -/
theorem finetuneLossAtControls_of_feasible_pf (W : FinetuneWeights) (g₀ : Fin n_g)
    (hg₀ : grid.genBus g₀ = 0)
    (pHatGen pTarget : Fin n_g → ℝ)
    (vHatCtrl vTarget : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    (hres : grid.pfResidual pHatGen vHatCtrl θ vFree = 0)
    (hfeas : grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree ∈ grid.feasibleSet) :
    grid.finetuneLossAtControls W g₀ pHatGen pTarget vHatCtrl vTarget θ vFree =
      W.w_c * grid.liftedCost (grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree) +
        W.w_u * pretrainLoss Finset.univ Finset.univ W.k_p W.k_v
          W.w_p W.w_v W.w_mu W.w_tau W.w_inf W.eps_p W.eps_v pHatGen pTarget vHatCtrl vTarget := by
  have hineq := (grid.restoreFromPowerFlow_mem_feasibleSet_iff g₀ hg₀ pHatGen vHatCtrl θ vFree
    hres).mp hfeas
  have hlogH : (∑ k : IneqConIdx n_b n_g n_ℓ,
      Real.log (1 + posPart
        (grid.tildeH k (grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [(posPart_eq_zero_iff _).mpr (hineq k), add_zero, Real.log_one]
  rw [finetuneLossAtControls_def]
  dsimp only
  rw [hres, hlogH]
  simp

/-- Control index space `(p̂^g, v̂_{N_v})` packaged for power-flow IFT differentiation. -/
abbrev ControlIdx : Type := Fin n_g ⊕ {i : Fin (n_b + 1) // i ∈ grid.controlledBuses}

/-- Uncurried power-flow residual `r_pf(y, u)` acting on Euclidean state
`y : EuclideanSpace ℝ grid.PFResidualIdx` and Euclidean controls
`u : EuclideanSpace ℝ grid.ControlIdx`. -/
noncomputable def pfResidualMap (y : EuclideanSpace ℝ grid.PFResidualIdx)
    (u : EuclideanSpace ℝ grid.ControlIdx) : EuclideanSpace ℝ grid.PFResidualIdx :=
  grid.pfResidual (fun g ↦ u (.inl g)) (fun i ↦ u (.inr i))
    (fun i ↦ y (.inl i)) (fun j ↦ y (.inr j))

theorem pfResidualMap_def (y : EuclideanSpace ℝ grid.PFResidualIdx)
    (u : EuclideanSpace ℝ grid.ControlIdx) :
    grid.pfResidualMap y u =
      grid.pfResidual (fun g ↦ u (.inl g)) (fun i ↦ u (.inr i))
        (fun i ↦ y (.inl i)) (fun j ↦ y (.inr j)) := by rfl

/-- Specialization of the local implicit state derivative `∂y/∂u = -J⁻¹ (∂r/∂u)` onto
`grid.pfResidualMap` along any locally convergent branch
`∀ᶠ u in 𝓝 u₀, grid.pfResidualMap (ySol u) u = 0`. -/
theorem pfResidual_implicit_state_fderiv_eq
    (ySol : EuclideanSpace ℝ grid.ControlIdx → EuclideanSpace ℝ grid.PFResidualIdx)
    (u₀ : EuclideanSpace ℝ grid.ControlIdx)
    (J : EuclideanSpace ℝ grid.PFResidualIdx ≃L[ℝ] EuclideanSpace ℝ grid.PFResidualIdx)
    (hr_sol : ∀ᶠ u in 𝓝 u₀, grid.pfResidualMap (ySol u) u = 0)
    (hr_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ grid.PFResidualIdx × EuclideanSpace ℝ grid.ControlIdx ↦
        grid.pfResidualMap p.1 p.2) (ySol u₀, u₀))
    (hy_diff : DifferentiableAt ℝ ySol u₀)
    (hJ : J.toContinuousLinearMap = fderiv ℝ (fun y ↦ grid.pfResidualMap y u₀) (ySol u₀)) :
    fderiv ℝ ySol u₀ =
      -J.symm.toContinuousLinearMap.comp (fderiv ℝ (fun u ↦ grid.pfResidualMap (ySol u₀) u) u₀) :=
  implicit_state_fderiv_eq grid.pfResidualMap ySol u₀ J hr_sol hr_diff hy_diff hJ

/-- Specialization of the implicit adjoint gradient identity `∇Φ - (∂r/∂u)ᵀ μ` (`eq:grad-routes`)
onto `grid.pfResidualMap` along a locally convergent power-flow branch `ySol`. -/
theorem pfResidual_implicit_adjoint_gradient_eq
    (Φ : EuclideanSpace ℝ grid.ControlIdx → EuclideanSpace ℝ grid.PFResidualIdx → ℝ)
    (ySol : EuclideanSpace ℝ grid.ControlIdx → EuclideanSpace ℝ grid.PFResidualIdx)
    (u₀ : EuclideanSpace ℝ grid.ControlIdx)
    (J : EuclideanSpace ℝ grid.PFResidualIdx ≃L[ℝ] EuclideanSpace ℝ grid.PFResidualIdx)
    (μ : EuclideanSpace ℝ grid.PFResidualIdx)
    (hr_sol : ∀ᶠ u in 𝓝 u₀, grid.pfResidualMap (ySol u) u = 0)
    (hr_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ grid.PFResidualIdx × EuclideanSpace ℝ grid.ControlIdx ↦
        grid.pfResidualMap p.1 p.2) (ySol u₀, u₀))
    (hΦ_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ grid.ControlIdx × EuclideanSpace ℝ grid.PFResidualIdx ↦
        Φ p.1 p.2) (u₀, ySol u₀))
    (hy_diff : DifferentiableAt ℝ ySol u₀)
    (hJ : J.toContinuousLinearMap = fderiv ℝ (fun y ↦ grid.pfResidualMap y u₀) (ySol u₀))
    (hμ : J.toContinuousLinearMap.adjoint μ = ∇ (fun y ↦ Φ u₀ y) (ySol u₀)) :
    ∇ (fun u ↦ Φ u (ySol u)) u₀ =
      ∇ (fun u ↦ Φ u (ySol u₀)) u₀ -
        (fderiv ℝ (fun u ↦ grid.pfResidualMap (ySol u₀) u) u₀).adjoint μ :=
  implicit_adjoint_gradient_eq grid.pfResidualMap Φ ySol u₀ J μ
    hr_sol hr_diff hΦ_diff hy_diff hJ hμ

end FinetuneLossAndIFT

end ACOPFGrid

/-! ### 3. Algorithm 1: One Fine-Tuning Step Across a Scenario Batch (`alg:finetune-step`) -/

section AlgorithmOne

/-- Scenario specification for one fine-tuning batch element on an underlying `ACOPFGrid` (allowing
per-scenario raw node features, target controls, slack generator index, DC-initialized angles, and
reference loss weights). -/
structure FinetuneScenario
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt) where
  /-- Number of non-slack buses `n_b`. -/
  n_b : ℕ
  /-- Number of generators `n_g`. -/
  n_g : ℕ
  /-- Number of branches `n_ℓ`. -/
  n_ℓ : ℕ
  /-- Scenario AC-OPF network data. -/
  grid : ACOPFGrid n_b n_g n_ℓ
  /-- Designated slack generator index at bus `0`. -/
  slackGen : Fin n_g
  /-- Number of fundamental cycles for graph positional encoding. -/
  nCyc : ℕ
  /-- Signed AC-branch-to-cycle incidence matrix. -/
  acCycleSign : Matrix (Fin n_ℓ) (Fin nCyc) ℝ
  /-- Raw node features for each heterogeneous graph node type. -/
  raw : RawNodeFeatures (grid.toHeteroPowerGraph nCyc acCycleSign) M.encoder
  /-- Per-generator reference voltage setpoints entering `v^{set}_i`. -/
  genSetpoints : Fin n_g → ℝ
  /-- Reference active generation target `p^g` for `Φ_pt`. -/
  pTarget : Fin n_g → ℝ
  /-- Reference controlled-bus voltage target `v_{N_v}` for `Φ_pt`. -/
  vTarget : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ
  /-- DC-OPF warm-start bus angles `θ^{(0)}` (`Fin n_b → ℝ`). -/
  dcAngles : Fin n_b → ℝ
  /-- Initial non-controlled bus voltage magnitude guesses on `N_0 \ N_v`. -/
  initFreeVoltages : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ

/-- Initial power-flow state `y^{(0)}` built from DC bus angles and initial non-controlled bus
voltage guesses (Line 3 of Algorithm 1). -/
def initialPFState
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    {M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt}
    (s : FinetuneScenario M) : EuclideanSpace ℝ s.grid.PFResidualIdx :=
  WithLp.toLp 2 (Sum.elim s.dcAngles s.initFreeVoltages)

theorem initialPFState_def
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    {M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt}
    (s : FinetuneScenario M) :
    initialPFState s = WithLp.toLp 2 (Sum.elim s.dcAngles s.initFreeVoltages) := by rfl

/-- Package predicted controls `(p̂^g, v̂_{N_v})` into `EuclideanSpace ℝ grid.ControlIdx`. -/
def packControls {n_b n_g n_ℓ : ℕ} {grid : ACOPFGrid n_b n_g n_ℓ}
    (out : GridSFMOutput grid) : EuclideanSpace ℝ grid.ControlIdx :=
  WithLp.toLp 2 (Sum.elim out.pHatGen out.vHatCtrl)

theorem packControls_def {n_b n_g n_ℓ : ℕ} {grid : ACOPFGrid n_b n_g n_ℓ}
    (out : GridSFMOutput grid) :
    packControls out = WithLp.toLp 2 (Sum.elim out.pHatGen out.vHatCtrl) := by rfl

/-- Per-scenario forward rollout of Lines 1–9 of Algorithm 1:
1. Evaluate `û = GridSFM(s)`;
2. Run up to `maxIter = 40` discrete step-halving Newton iterations (`eq:newton`) from `y^{(0)}`;
3. Check strict convergence `linfNorm r_final < tol` (`10⁻⁵`);
4. Restore full AC-OPF operating point `restoreFromPowerFlow` and compute
   `finetuneLossAtControls`. -/
structure ScenarioRolloutResult {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ) where
  /-- Predicted GridSFM control output `û = (p̂^g, v̂_{N_v})`. -/
  uHat : GridSFMOutput grid
  /-- Final power-flow unknown vector `y^{(k)}` after bounded Newton iteration. -/
  yFinal : EuclideanSpace ℝ grid.PFResidualIdx
  /-- Power-flow residual `r(y^{(k)}; û)` evaluated at `yFinal`. -/
  rFinal : EuclideanSpace ℝ grid.PFResidualIdx
  /-- Strict convergence indicator `‖rFinal‖_∞ < tol`. -/
  converged : Bool
  /-- Closed-form restored lifted AC-OPF operating state `x̂`. -/
  restoredState : LiftedState n_b n_g n_ℓ
  /-- Composite physics-informed fine-tuning loss `Φ_ft`. -/
  loss : ℝ

/-- Execute Lines 1–10 of Algorithm 1 on a single scenario `s`, using `40` Newton iterations and
convergence tolerance `10⁻⁵` by default. -/
noncomputable def runScenarioPF
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    (W : ACOPFGrid.FinetuneWeights) (s : FinetuneScenario M)
    (J : EuclideanSpace ℝ s.grid.PFResidualIdx →
      EuclideanSpace ℝ s.grid.ControlIdx →
      Option (EuclideanSpace ℝ s.grid.PFResidualIdx ≃L[ℝ] EuclideanSpace ℝ s.grid.PFResidualIdx))
    (tol : ℝ := 1e-5) (βMin : ℝ := 1e-4) (maxBacktrack : ℕ := 20) (maxIter : ℕ := 40) :
    ScenarioRolloutResult s.grid := by
  classical
  let out := M.forward s.grid s.nCyc s.acCycleSign s.raw s.genSetpoints
  let uVec := packControls out
  let y₀ := initialPFState s
  let yEnd := newtonPowerFlowSolve s.grid.pfResidualMap J uVec tol βMin maxBacktrack maxIter y₀
  let rEnd := s.grid.pfResidualMap yEnd uVec
  let conv := decide (linfNorm rEnd < tol)
  let θEnd : Fin s.n_b → ℝ := fun i ↦ yEnd (.inl i)
  let vFreeEnd : {i : Fin (s.n_b + 1) // i ∉ s.grid.controlledBuses} → ℝ := fun j ↦ yEnd (.inr j)
  exact
    { uHat := out
      yFinal := yEnd
      rFinal := rEnd
      converged := conv
      restoredState := s.grid.restoreFromPowerFlow s.slackGen out.pHatGen out.vHatCtrl θEnd vFreeEnd
      loss := s.grid.finetuneLossAtControls W s.slackGen out.pHatGen s.pTarget
        out.vHatCtrl s.vTarget θEnd vFreeEnd }

theorem runScenarioPF_uHat
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    (W : ACOPFGrid.FinetuneWeights) (s : FinetuneScenario M)
    (J : EuclideanSpace ℝ s.grid.PFResidualIdx →
      EuclideanSpace ℝ s.grid.ControlIdx →
      Option (EuclideanSpace ℝ s.grid.PFResidualIdx ≃L[ℝ] EuclideanSpace ℝ s.grid.PFResidualIdx))
    (tol : ℝ := 1e-5) (βMin : ℝ := 1e-4) (maxBacktrack : ℕ := 20) (maxIter : ℕ := 40) :
    (runScenarioPF M W s J tol βMin maxBacktrack maxIter).uHat =
      M.forward s.grid s.nCyc s.acCycleSign s.raw s.genSetpoints := by rfl

/-- When the initial power-flow guess `initialPFState s` already satisfies the strict tolerance
`linfNorm r₀ < tol`, `runScenarioPF` exits at iteration `0` with `converged = true`,
`yFinal = initialPFState s`, exact initial residual `rFinal`, and restored state/loss built
directly from `(s.dcAngles, s.initFreeVoltages)`. -/
theorem runScenarioPF_of_init_converged
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    (W : ACOPFGrid.FinetuneWeights) (s : FinetuneScenario M)
    (J : EuclideanSpace ℝ s.grid.PFResidualIdx →
      EuclideanSpace ℝ s.grid.ControlIdx →
      Option (EuclideanSpace ℝ s.grid.PFResidualIdx ≃L[ℝ] EuclideanSpace ℝ s.grid.PFResidualIdx))
    (tol : ℝ := 1e-5) (βMin : ℝ := 1e-4) (maxBacktrack : ℕ := 20) (maxIter : ℕ := 40)
    (hinit : linfNorm (s.grid.pfResidualMap (initialPFState s)
      (packControls (M.forward s.grid s.nCyc s.acCycleSign s.raw s.genSetpoints))) < tol) :
    let out := M.forward s.grid s.nCyc s.acCycleSign s.raw s.genSetpoints
    let ro := runScenarioPF M W s J tol βMin maxBacktrack maxIter
    ro.uHat = out ∧
      ro.yFinal = initialPFState s ∧
      ro.rFinal = s.grid.pfResidualMap (initialPFState s) (packControls out) ∧
      ro.converged = true ∧
      ro.restoredState = s.grid.restoreFromPowerFlow s.slackGen out.pHatGen out.vHatCtrl
        s.dcAngles s.initFreeVoltages ∧
      ro.loss = s.grid.finetuneLossAtControls W s.slackGen out.pHatGen s.pTarget
        out.vHatCtrl s.vTarget s.dcAngles s.initFreeVoltages := by
  have hy : newtonPowerFlowSolve s.grid.pfResidualMap J
      (packControls (M.forward s.grid s.nCyc s.acCycleSign s.raw s.genSetpoints))
      tol βMin maxBacktrack maxIter (initialPFState s) = initialPFState s :=
    newtonPowerFlowSolve_of_linfNorm_lt s.grid.pfResidualMap J _ maxBacktrack maxIter hinit
  have hθ : (fun i : Fin s.n_b ↦ (initialPFState s) (.inl i)) = s.dcAngles := rfl
  have hv : (fun j : {i : Fin (s.n_b + 1) // i ∉ s.grid.controlledBuses} ↦
      (initialPFState s) (.inr j)) = s.initFreeVoltages := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change newtonPowerFlowSolve s.grid.pfResidualMap J _ tol βMin maxBacktrack maxIter
      (initialPFState s) = initialPFState s
    exact hy
  · change s.grid.pfResidualMap (newtonPowerFlowSolve s.grid.pfResidualMap J _ tol βMin
      maxBacktrack maxIter (initialPFState s)) _ = _
    rw [hy]
  · change @decide _ (Classical.propDecidable _) = true
    refine decide_eq_true ?_
    rw [hy]
    exact hinit
  · change s.grid.restoreFromPowerFlow s.slackGen _ _ _ _ = _
    simp only [hy, hθ, hv]
  · change s.grid.finetuneLossAtControls W s.slackGen _ s.pTarget _ s.vTarget _ _ = _
    simp only [hy, hθ, hv]

/-- Control-gradient dispatch in Lines 13–17 of Algorithm 1:
when `converged` holds and an invertible Jacobian `J` is available at `(yFinal, uVec)`, solves
`Jᵀ μ = γ` (`μ = (Jᵀ)⁻¹ γ`) and returns `∂Φ_ft/∂û - (∂r/∂û)ᵀ μ`; otherwise drops the implicit term
and returns the retained explicit control gradient `∂Φ_ft/∂û`. -/
noncomputable def dispatchScenarioControlGrad {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)
    (converged : Bool)
    (J : Option (EuclideanSpace ℝ grid.PFResidualIdx ≃L[ℝ] EuclideanSpace ℝ grid.PFResidualIdx))
    (dPhiDu : EuclideanSpace ℝ grid.ControlIdx)
    (gamma : EuclideanSpace ℝ grid.PFResidualIdx)
    (drDu : EuclideanSpace ℝ grid.ControlIdx →L[ℝ] EuclideanSpace ℝ grid.PFResidualIdx) :
    EuclideanSpace ℝ grid.ControlIdx :=
  match converged, J with
  | true, some Jop =>
      let mu := (Jop.symm.toContinuousLinearMap.adjoint) gamma
      dPhiDu - drDu.adjoint mu
  | _, _ => dPhiDu

/-- When `dispatchScenarioControlGrad` dispatches along the converged branch with invertible `Jop`,
the multiplier `μ := (Jop.symm)ᵀ γ` solves `Jᵀ μ = γ` identically, and the returned vector equals
`dPhiDu - drDuᵀ μ`. -/
theorem dispatchScenarioControlGrad_converged_spec {n_b n_g n_ℓ : ℕ}
    (grid : ACOPFGrid n_b n_g n_ℓ)
    (Jop : EuclideanSpace ℝ grid.PFResidualIdx ≃L[ℝ] EuclideanSpace ℝ grid.PFResidualIdx)
    (dPhiDu : EuclideanSpace ℝ grid.ControlIdx)
    (gamma : EuclideanSpace ℝ grid.PFResidualIdx)
    (drDu : EuclideanSpace ℝ grid.ControlIdx →L[ℝ] EuclideanSpace ℝ grid.PFResidualIdx) :
    let mu := (Jop.symm.toContinuousLinearMap.adjoint) gamma
    Jop.toContinuousLinearMap.adjoint mu = gamma ∧
      dispatchScenarioControlGrad grid true (some Jop) dPhiDu gamma drDu =
        dPhiDu - drDu.adjoint mu := by
  refine ⟨?_, rfl⟩
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, Jop.symm_apply_apply]

/-- When power flow has not converged (`converged = false`), `dispatchScenarioControlGrad` drops
the restoration sensitivity term and returns `dPhiDu`. -/
@[simp]
theorem dispatchScenarioControlGrad_stalled {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)
    (J : Option (EuclideanSpace ℝ grid.PFResidualIdx ≃L[ℝ] EuclideanSpace ℝ grid.PFResidualIdx))
    (dPhiDu : EuclideanSpace ℝ grid.ControlIdx)
    (gamma : EuclideanSpace ℝ grid.PFResidualIdx)
    (drDu : EuclideanSpace ℝ grid.ControlIdx →L[ℝ] EuclideanSpace ℝ grid.PFResidualIdx) :
    dispatchScenarioControlGrad grid false J dPhiDu gamma drDu = dPhiDu := by
  cases J <;> rfl

/-- Line 18 of Algorithm 1: update the flattened GridSFM parameter vector via
`Optimization.adamStep` (reusing Kingma–Ba Adam from `PaperLib.Optimization.FirstOrder.Adam`)
using the aggregated batch parameter gradient `gradTheta : ιParam → ℝ`. -/
noncomputable def finetuneAdamStep {ιParam : Type*} (cfg : AdamParams) (st : AdamState ιParam)
    (gradTheta : ιParam → ℝ) : AdamState ιParam :=
  adamStep cfg st gradTheta

theorem finetuneAdamStep_def {ιParam : Type*} (cfg : AdamParams) (st : AdamState ιParam)
    (gradTheta : ιParam → ℝ) :
    finetuneAdamStep cfg st gradTheta = adamStep cfg st gradTheta := by rfl

@[simp]
theorem finetuneAdamStep_step {ιParam : Type*} (cfg : AdamParams) (st : AdamState ιParam)
    (gradTheta : ιParam → ℝ) :
    (finetuneAdamStep cfg st gradTheta).step = st.step + 1 := by
  rw [finetuneAdamStep, adamStep_step]

/-- Full single fine-tuning step across a nonempty batch `Fin (batchPred + 1)` of scenarios
(Algorithm 1, Lines 1–18): runs per-scenario `runScenarioPF`, dispatches converged vs stalled
control gradients `dispatchScenarioControlGrad`, pulls them back via per-scenario parameter
Jacobian adjoints `backpropParam`, averages across the batch, and applies `finetuneAdamStep`. -/
noncomputable def finetuneBatchStep {ιParam : Type*}
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt batchPred : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    (W : ACOPFGrid.FinetuneWeights) (cfg : AdamParams) (st : AdamState ιParam)
    (scenarios : Fin (batchPred + 1) → FinetuneScenario M)
    (J : ∀ b : Fin (batchPred + 1),
      EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx →
      EuclideanSpace ℝ (scenarios b).grid.ControlIdx →
      Option (EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx ≃L[ℝ]
        EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx))
    (dPhiDu : ∀ b : Fin (batchPred + 1), EuclideanSpace ℝ (scenarios b).grid.ControlIdx)
    (gamma : ∀ b : Fin (batchPred + 1), EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx)
    (drDu : ∀ b : Fin (batchPred + 1),
      EuclideanSpace ℝ (scenarios b).grid.ControlIdx →L[ℝ]
        EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx)
    (backpropParam : ∀ b : Fin (batchPred + 1),
      EuclideanSpace ℝ (scenarios b).grid.ControlIdx → (ιParam → ℝ))
    (tol : ℝ := 1e-5) (βMin : ℝ := 1e-4) (maxBacktrack : ℕ := 20) (maxIter : ℕ := 40) :
    AdamState ιParam :=
  let rollouts := fun b : Fin (batchPred + 1) ↦
    runScenarioPF M W (scenarios b) (J b) tol βMin maxBacktrack maxIter
  let ctrlGrads := fun b : Fin (batchPred + 1) ↦
    let ro := rollouts b
    dispatchScenarioControlGrad (scenarios b).grid ro.converged
      (J b ro.yFinal (packControls ro.uHat)) (dPhiDu b) (gamma b) (drDu b)
  let gradBatch : ιParam → ℝ := fun k ↦
    (∑ b : Fin (batchPred + 1), backpropParam b (ctrlGrads b) k) / ((batchPred + 1 : ℕ) : ℝ)
  finetuneAdamStep cfg st gradBatch

theorem finetuneBatchStep_def {ιParam : Type*}
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt batchPred : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    (W : ACOPFGrid.FinetuneWeights) (cfg : AdamParams) (st : AdamState ιParam)
    (scenarios : Fin (batchPred + 1) → FinetuneScenario M)
    (J : ∀ b : Fin (batchPred + 1),
      EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx →
      EuclideanSpace ℝ (scenarios b).grid.ControlIdx →
      Option (EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx ≃L[ℝ]
        EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx))
    (dPhiDu : ∀ b : Fin (batchPred + 1), EuclideanSpace ℝ (scenarios b).grid.ControlIdx)
    (gamma : ∀ b : Fin (batchPred + 1), EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx)
    (drDu : ∀ b : Fin (batchPred + 1),
      EuclideanSpace ℝ (scenarios b).grid.ControlIdx →L[ℝ]
        EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx)
    (backpropParam : ∀ b : Fin (batchPred + 1),
      EuclideanSpace ℝ (scenarios b).grid.ControlIdx → (ιParam → ℝ))
    (tol : ℝ := 1e-5) (βMin : ℝ := 1e-4) (maxBacktrack : ℕ := 20) (maxIter : ℕ := 40) :
    finetuneBatchStep M W cfg st scenarios J dPhiDu gamma drDu backpropParam
        tol βMin maxBacktrack maxIter =
      finetuneAdamStep cfg st fun k ↦
        (∑ b : Fin (batchPred + 1), backpropParam b
          (let ro := runScenarioPF M W (scenarios b) (J b) tol βMin maxBacktrack maxIter
          dispatchScenarioControlGrad (scenarios b).grid ro.converged
            (J b ro.yFinal (packControls ro.uHat)) (dPhiDu b) (gamma b) (drDu b)) k) /
          ((batchPred + 1 : ℕ) : ℝ) := by
  rfl

@[simp]
theorem finetuneBatchStep_step {ιParam : Type*}
    {T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt batchPred : ℕ}
    (M : GridSFMParams T dPos dMlpHid nLayers H dHeadK dHeadV dModel dFF dHeadP dHeadVolt)
    (W : ACOPFGrid.FinetuneWeights) (cfg : AdamParams) (st : AdamState ιParam)
    (scenarios : Fin (batchPred + 1) → FinetuneScenario M)
    (J : ∀ b : Fin (batchPred + 1),
      EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx →
      EuclideanSpace ℝ (scenarios b).grid.ControlIdx →
      Option (EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx ≃L[ℝ]
        EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx))
    (dPhiDu : ∀ b : Fin (batchPred + 1), EuclideanSpace ℝ (scenarios b).grid.ControlIdx)
    (gamma : ∀ b : Fin (batchPred + 1), EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx)
    (drDu : ∀ b : Fin (batchPred + 1),
      EuclideanSpace ℝ (scenarios b).grid.ControlIdx →L[ℝ]
        EuclideanSpace ℝ (scenarios b).grid.PFResidualIdx)
    (backpropParam : ∀ b : Fin (batchPred + 1),
      EuclideanSpace ℝ (scenarios b).grid.ControlIdx → (ιParam → ℝ))
    (tol : ℝ := 1e-5) (βMin : ℝ := 1e-4) (maxBacktrack : ℕ := 20) (maxIter : ℕ := 40) :
    (finetuneBatchStep M W cfg st scenarios J dPhiDu gamma drDu backpropParam
        tol βMin maxBacktrack maxIter).step = st.step + 1 := by
  rw [finetuneBatchStep_def M W cfg st scenarios J dPhiDu gamma drDu backpropParam
    tol βMin maxBacktrack maxIter, finetuneAdamStep_step]

end AlgorithmOne

end Papers.arxiv_2609_30173
