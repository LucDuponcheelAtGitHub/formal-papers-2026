module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinye Chen, "Automated Numerical Stability Analysis of Deep Learning Operators",
arXiv:2607.25494 (v1, 2026-11-03), https://arxiv.org/abs/2607.25494.
Original paper copyright (c) 2026 Xinye Chen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.Cancellation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Trajectory Invariance, Relative Conditioning, and Scalar Arithmetic Controls

Formalization of deterministic shadow-instrumentation invariance and classical scalar arithmetic
stability controls from Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning
Operators* (`arXiv:2607.25494v4`), proved under standard Lean axioms:
1. **Deterministic trajectory invariance**: `detTrainTrajectory`, `trainShadowStep`, and
   `trainShadowTraj` separate the deterministic optimizer update from synchronized post-update
   shadow evaluation, proving exact parameter synchronization and complete trajectory invariance.
2. **Relative Fréchet condition measure**: reuses `NumericalAnalysis.cancellationRatio` and
   defines `relConditionMeasure` via `fderiv ℝ f x`, proving continuous-linear-map identities,
   nonzero scaling invariance, chain-rule submultiplicativity, and vanishing-intermediate sharpness.
3. **Four classical scalar arithmetic controls**: `\exp(x) - 1` vs. `\mathrm{expm1}` (`10^{-11}`),
   `\sqrt{x + 1} - \sqrt{x}` vs. `1 / (\sqrt{x + 1} + \sqrt{x})` (`10^{14}`), `1 - \cos(x)` vs.
   `2 \sin^2(x / 2)` (`10^{-6}`), and `(-b - \sqrt{b^2 - 4}) / 2` vs. `2 / (-b + \sqrt{b^2 - 4})`
   (`b = -10^6`), proving exact identities, cancellation bounds, binary32 collapse, and binary64
   non-collapse.

## Main declarations

- `Papers.arxiv_2607_25494.detTrainTrajectory`, `trainShadowStep`, `trainShadowTraj`,
  `trainShadowTraj_fst`, `trainShadowTraj_shadowParam`, `trainShadowTraj_invariant`,
  `trainShadowTraj_grad_threeSample_invariant`, `detTrainTrajectory_shadow_witness`.
- `Papers.arxiv_2607_25494.relConditionMeasure`, `relConditionMeasure_real`,
  `relConditionMeasure_continuousLinearMap`, `one_le_relConditionMeasure_continuousLinearMap`,
  `relConditionMeasure_smul`, `relConditionMeasure_comp`, `relConditionMeasure_sq_witness`,
  `not_relConditionMeasure_comp_of_fx_eq_zero`, `binary32Precision`, `binary32UnitRoundoff`,
  `binary32MachineEps`.
- `Papers.arxiv_2607_25494.expSubOneUnstable`, `expSubOneStable`, `sqrtDiffUnstable`,
  `sqrtDiffStable`, `oneSubCosUnstable`, `oneSubCosStable`, `quadSmallRootUnstable`,
  `quadSmallRootStable`, and their equivalence, cancellation, FP32 collapse, and FP64 theorems.

## Source correspondence (`main.tex`, `arXiv:2607.25494v4`)

- Section 4.1:
  `detTrainTrajectory`, `trainShadowStep`, `trainShadowTraj`, and trajectory invariance lemmas.
- Section 4.2 (`\label{eq:cancellation-ratio}`,
  `\label{eq:control-expm1}`–`\label{eq:control-quadratic}`):
  `relConditionMeasure*`, `expSubOne*`, `sqrtDiff*`, `oneSubCos*`, `quadSmallRoot*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25494

open NumericalAnalysis FloatingPoint

/-! ### Deterministic Optimization Trajectory Invariance -/

section DeterministicTrajectory

/-- Deterministic parameter trajectory generated recursively from `θ₀`, `stepUpdate`, `batch`. -/
def detTrainTrajectory {P B : Type*} (stepUpdate : P → B → P) (θ₀ : P) (batch : ℕ → B) : ℕ → P
  | 0 => θ₀
  | t + 1 => stepUpdate (detTrainTrajectory stepUpdate θ₀ batch t) (batch t)
@[simp, grind =] theorem detTrainTrajectory_zero {P B : Type*} (u : P → B → P) (θ₀ : P)
    (b : ℕ → B) : detTrainTrajectory u θ₀ b 0 = θ₀ := by rfl
@[simp, grind =] theorem detTrainTrajectory_succ {P B : Type*} (u : P → B → P) (θ₀ : P)
    (b : ℕ → B) (t : ℕ) :
    detTrainTrajectory u θ₀ b (t + 1) = u (detTrainTrajectory u θ₀ b t) (b t) := by rfl
/-- Single synchronized training-and-shadow step copying `θ' = stepUpdate state.1 b` into the
shadow parameter slot and evaluating `shadowDiag θ' s` without feedback into `θ'`. -/
def trainShadowStep {P B S R : Type*} (stepUpdate : P → B → P) (shadowDiag : P → S → R)
    (state : P × P × R) (b : B) (s : S) : P × P × R :=
  let θ' := stepUpdate state.1 b; (θ', θ', shadowDiag θ' s)
section ShadowHelpers
variable {P B S R : Type*} (u : P → B → P) (d : P → S → R)
theorem trainShadowStep_def (st : P × P × R) (b : B) (s : S) :
    trainShadowStep u d st b s = (u st.1 b, u st.1 b, d (u st.1 b) s) := by rfl
@[simp, grind =] theorem trainShadowStep_fst (st : P × P × R) (b : B) (s : S) :
    (trainShadowStep u d st b s).1 = u st.1 b := by rfl
@[simp, grind =] theorem trainShadowStep_snd_fst (st : P × P × R) (b : B) (s : S) :
    (trainShadowStep u d st b s).2.1 = u st.1 b := by rfl
@[simp, grind =] theorem trainShadowStep_snd_snd (st : P × P × R) (b : B) (s : S) :
    (trainShadowStep u d st b s).2.2 = d (u st.1 b) s := by rfl
end ShadowHelpers
/-- Iterated synchronized training-and-shadow trajectory over iterations `t : ℕ`. -/
def trainShadowTraj {P B S R : Type*} (stepUpdate : P → B → P) (shadowDiag : P → S → R) (θ₀ : P)
    (r₀ : R) (batch : ℕ → B) (sample : ℕ → S) : ℕ → P × P × R
  | 0 => (θ₀, θ₀, r₀)
  | t + 1 => trainShadowStep stepUpdate shadowDiag
      (trainShadowTraj stepUpdate shadowDiag θ₀ r₀ batch sample t) (batch t) (sample t)
section TrajLemmas
variable {P B S R : Type*} (u : P → B → P) (d : P → S → R) (θ₀ : P) (r₀ : R)
  (b : ℕ → B) (s : ℕ → S)
@[simp, grind =] theorem trainShadowTraj_zero : trainShadowTraj u d θ₀ r₀ b s 0 = (θ₀, θ₀, r₀) := by
  rfl
@[simp, grind =] theorem trainShadowTraj_succ (t : ℕ) : trainShadowTraj u d θ₀ r₀ b s (t + 1) =
    trainShadowStep u d (trainShadowTraj u d θ₀ r₀ b s t) (b t) (s t) := by rfl
/-- Deterministic parameter projection `(trainShadowTraj ... t).1 = detTrainTrajectory ... t`. -/
theorem trainShadowTraj_fst (t : ℕ) :
    (trainShadowTraj u d θ₀ r₀ b s t).1 = detTrainTrajectory u θ₀ b t := by
  induction t with | zero => rfl | succ k ih => simp [trainShadowTraj_succ, ih]
/-- Exact shadow parameter synchronization `(trainShadowTraj ... t).2.1 = detTrainTrajectory`. -/
theorem trainShadowTraj_shadowParam (t : ℕ) :
    (trainShadowTraj u d θ₀ r₀ b s t).2.1 = detTrainTrajectory u θ₀ b t := by
  cases t with | zero => rfl | succ k => simp [trainShadowTraj_succ, trainShadowTraj_fst]
/-- Post-update shadow diagnostic output at iteration `t + 1`. -/
theorem trainShadowTraj_diag_succ (t : ℕ) :
    (trainShadowTraj u d θ₀ r₀ b s (t + 1)).2.2 = d (detTrainTrajectory u θ₀ b (t + 1)) (s t) := by
  simp [trainShadowTraj_succ, trainShadowTraj_fst]
end TrajLemmas
/-- Changing the shadow evaluator, diagnostic type, initial diagnostic, or stochastic sample
stream leaves both `θ_t` and `θ̃_t` invariant for all `t : ℕ`. -/
theorem trainShadowTraj_invariant {P B S₁ R₁ S₂ R₂ : Type*} (u : P → B → P) (d₁ : P → S₁ → R₁)
    (d₂ : P → S₂ → R₂) (θ₀ : P) (r₁ : R₁) (r₂ : R₂) (b : ℕ → B) (s₁ : ℕ → S₁) (s₂ : ℕ → S₂)
    (t : ℕ) : (trainShadowTraj u d₁ θ₀ r₁ b s₁ t).1 = (trainShadowTraj u d₂ θ₀ r₂ b s₂ t).1 ∧
      (trainShadowTraj u d₁ θ₀ r₁ b s₁ t).2.1 = (trainShadowTraj u d₂ θ₀ r₂ b s₂ t).2.1 := by
  simp [trainShadowTraj_fst, trainShadowTraj_shadowParam]
/-- Three-sample gradient-training specialization of `trainShadowTraj_invariant`. -/
theorem trainShadowTraj_grad_threeSample_invariant {P X Y G : Type*} (optUpdate : P → G → P)
    (gradLoss : P → X → Y → G) (shadowEval₁ shadowEval₂ : P → (Fin 3 → X) → (Fin 3 → Y)) (θ₀ : P)
    (r₁ r₂ : Fin 3 → Y) (data : ℕ → X × Y) (xSamples₁ xSamples₂ : ℕ → Fin 3 → X) (t : ℕ) :
    let stepUpdate : P → X × Y → P := fun θ xy ↦ optUpdate θ (gradLoss θ xy.1 xy.2)
    (trainShadowTraj stepUpdate shadowEval₁ θ₀ r₁ data xSamples₁ t).1 =
        (trainShadowTraj stepUpdate shadowEval₂ θ₀ r₂ data xSamples₂ t).1 ∧
      (trainShadowTraj stepUpdate shadowEval₁ θ₀ r₁ data xSamples₁ t).2.1 =
        (trainShadowTraj stepUpdate shadowEval₂ θ₀ r₂ data xSamples₂ t).2.1 ∧
      (trainShadowTraj stepUpdate shadowEval₁ θ₀ r₁ data xSamples₁ t).1 =
        detTrainTrajectory stepUpdate θ₀ data t := by
  dsimp only; let stepUpdate : P → X × Y → P := fun θ xy ↦ optUpdate θ (gradLoss θ xy.1 xy.2)
  obtain ⟨h1, h2⟩ := trainShadowTraj_invariant stepUpdate shadowEval₁ shadowEval₂ θ₀ r₁ r₂
    data xSamples₁ xSamples₂ t
  exact ⟨h1, h2, trainShadowTraj_fst stepUpdate shadowEval₁ θ₀ r₁ data xSamples₁ t⟩
/-- Concrete non-vacuity witness for deterministic trajectory invariance on `P = ℝ`. -/
theorem detTrainTrajectory_shadow_witness :
    let stepUpdate : ℝ → ℝ × ℝ → ℝ := fun θ xy ↦ θ - (1 / 10 : ℝ) * ((θ * xy.1 - xy.2) * xy.1)
    let shadow₁ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun θ xs i ↦ θ * xs i
    let shadow₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun θ xs i ↦ θ * xs i + (1 / 100 : ℝ)
    let data : ℕ → ℝ × ℝ := fun _ ↦ (1, 0)
    let samples : ℕ → Fin 3 → ℝ := fun _ ↦ ![1, 1 + 1 / 1000, 1 - 1 / 1000]
    (∀ t : ℕ, detTrainTrajectory stepUpdate 1 data t = (9 / 10 : ℝ) ^ t) ∧
      (trainShadowTraj stepUpdate shadow₁ 1 0 data samples 1).1 = 9 / 10 ∧
      (trainShadowTraj stepUpdate shadow₂ 1 0 data samples 1).1 = 9 / 10 ∧
      (trainShadowTraj stepUpdate shadow₁ 1 0 data samples 1).2.1 = 9 / 10 ∧
      (trainShadowTraj stepUpdate shadow₁ 1 0 data samples 1).2.2 ≠
        (trainShadowTraj stepUpdate shadow₂ 1 0 data samples 1).2.2 := by
  intro stepUpdate shadow₁ shadow₂ data samples
  have htraj : ∀ t : ℕ, detTrainTrajectory stepUpdate 1 data t = (9 / 10 : ℝ) ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ k ih => rw [detTrainTrajectory_succ, ih]; dsimp only [stepUpdate, data]; ring
  refine ⟨htraj, by rw [trainShadowTraj_fst, htraj 1]; norm_num,
    by rw [trainShadowTraj_fst, htraj 1]; norm_num,
    by rw [trainShadowTraj_shadowParam, htraj 1]; norm_num, ?_⟩
  rw [trainShadowTraj_diag_succ, trainShadowTraj_diag_succ]
  intro heq; have h0 := congr_fun heq 0; dsimp only [shadow₁, shadow₂] at h0; linarith
end DeterministicTrajectory

/-! ### Relative Fréchet Condition Measure -/

section StabilityMeasures
section GeneralSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Local relative condition measure `\kappa_f(x) = \|x\| \|J_f(x)\| / \|f(x)\|` via `fderiv ℝ`. -/
noncomputable def relConditionMeasure (f : E → F) (x : E) : ℝ := ‖x‖ * ‖fderiv ℝ f x‖ / ‖f x‖
theorem relConditionMeasure_def (f : E → F) (x : E) :
    relConditionMeasure f x = ‖x‖ * ‖fderiv ℝ f x‖ / ‖f x‖ := by rfl
/-- `relConditionMeasure f x` is always nonnegative. -/
theorem relConditionMeasure_nonneg (f : E → F) (x : E) : 0 ≤ relConditionMeasure f x := by
  rw [relConditionMeasure_def]; positivity
@[simp, grind =] theorem relConditionMeasure_zero_left (f : E → F) :
    relConditionMeasure f 0 = 0 := by simp [relConditionMeasure_def]
@[simp] theorem relConditionMeasure_const (y : F) (x : E) :
    relConditionMeasure (fun _ : E ↦ y) x = 0 := by simp [relConditionMeasure_def]
/-- Exact relative condition measure of a continuous linear map `L : E →L[ℝ] F`. -/
theorem relConditionMeasure_continuousLinearMap (L : E →L[ℝ] F) (x : E) :
    relConditionMeasure L x = ‖x‖ * ‖L‖ / ‖L x‖ := by rw [relConditionMeasure_def, L.fderiv]
/-- For `L : E →L[ℝ] F`, `1 ≤ relConditionMeasure L x` whenever `L x ≠ 0`. -/
theorem one_le_relConditionMeasure_continuousLinearMap (L : E →L[ℝ] F) {x : E} (hLx : L x ≠ 0) :
    1 ≤ relConditionMeasure L x := by
  rw [relConditionMeasure_continuousLinearMap, one_le_div (norm_pos_iff.mpr hLx), mul_comm]
  exact L.le_opNorm x
/-- Nonzero scalar scaling invariance: `relConditionMeasure (c • f) x = relConditionMeasure f x`. -/
theorem relConditionMeasure_smul {c : ℝ} (hc : c ≠ 0) (f : E → F) (x : E) :
    relConditionMeasure (c • f) x = relConditionMeasure f x := by
  have hf : fderiv ℝ (c • f) x = c • fderiv ℝ f x := by
    rw [← fderivWithin_univ, fderivWithin_const_smul_field c uniqueDiffWithinAt_univ,
      fderivWithin_univ]
  rw [relConditionMeasure_def, relConditionMeasure_def, hf, Pi.smul_apply, norm_smul, norm_smul,
    Real.norm_eq_abs, ← mul_assoc, mul_comm ‖x‖ |c|, mul_assoc]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)
end GeneralSpace
/-- Scalar specialization of `relConditionMeasure` for `f : ℝ → ℝ` via `deriv f x`. -/
theorem relConditionMeasure_real (f : ℝ → ℝ) (x : ℝ) :
    relConditionMeasure f x = |x| * |deriv f x| / |f x| := by
  rw [relConditionMeasure_def, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs]
/-- Chain-rule submultiplicativity of `relConditionMeasure` when `f x ≠ 0` and `g (f x) ≠ 0`. -/
theorem relConditionMeasure_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) (hgfx : g (f x) ≠ 0) :
    relConditionMeasure (g ∘ f) x ≤ relConditionMeasure g (f x) * relConditionMeasure f x := by
  have hfx_ne : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hfx
  have hgfx_ne : ‖g (f x)‖ ≠ 0 := norm_ne_zero_iff.mpr hgfx
  rw [relConditionMeasure_def, relConditionMeasure_def, relConditionMeasure_def,
    fderiv_comp x hg hf, Function.comp_apply]
  have hcomp := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (f x)) (fderiv ℝ f x)
  calc ‖x‖ * ‖(fderiv ℝ g (f x)).comp (fderiv ℝ f x)‖ / ‖g (f x)‖
      ≤ ‖x‖ * (‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ f x‖) / ‖g (f x)‖ := by gcongr
    _ = (‖f x‖ * ‖fderiv ℝ g (f x)‖ / ‖g (f x)‖) * (‖x‖ * ‖fderiv ℝ f x‖ / ‖f x‖) := by
        field_simp [hfx_ne, hgfx_ne]
/-- Non-vacuity witness for `relConditionMeasure` on `t ↦ t ^ 2` and `t ↦ t - 1`. -/
theorem relConditionMeasure_sq_witness :
    (∀ x : ℝ, x ≠ 0 → relConditionMeasure (fun t : ℝ ↦ t ^ 2) x = 2) ∧
      (∀ δ : ℝ, 0 < δ → relConditionMeasure (fun t : ℝ ↦ t - 1) (1 + δ) = (1 + δ) / δ) := by
  refine ⟨fun x hx ↦ ?_, fun δ hδ ↦ ?_⟩
  · have hhas : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    rw [relConditionMeasure_real, hhas.deriv, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      abs_pow, sq]
    have hx_abs : |x| ≠ 0 := abs_ne_zero.mpr hx; field_simp
  · have hhas : HasDerivAt (fun t : ℝ ↦ t - 1) 1 (1 + δ) := by
      simpa using (hasDerivAt_id (1 + δ)).sub_const 1
    rw [relConditionMeasure_real, hhas.deriv, abs_one, mul_one, show 1 + δ - 1 = δ by ring,
      abs_of_pos (by linarith), abs_of_pos hδ]
/-- Sharpness witness for `f x ≠ 0` in `relConditionMeasure_comp`. -/
theorem not_relConditionMeasure_comp_of_fx_eq_zero :
    let f : ℝ → ℝ := fun t ↦ t - 1; let g : ℝ → ℝ := fun y ↦ y + 1
    f 1 = 0 ∧ g (f 1) ≠ 0 ∧ DifferentiableAt ℝ g (f 1) ∧ DifferentiableAt ℝ f 1 ∧
      ¬ (relConditionMeasure (g ∘ f) 1 ≤
        relConditionMeasure g (f 1) * relConditionMeasure f 1) := by
  intro f g; have hf1 : f 1 = 0 := by simp [f]
  have hid : relConditionMeasure (g ∘ f) 1 = 1 := by
    rw [show g ∘ f = id from by ext t; simp [f, g], relConditionMeasure_real,
      (hasDerivAt_id (1 : ℝ)).deriv]; norm_num
  refine ⟨hf1, by simp [f, g], differentiableAt_id.add_const 1, differentiableAt_id.sub_const 1, ?_⟩
  rw [hid, hf1, relConditionMeasure_zero_left, zero_mul]; norm_num
end StabilityMeasures
/-! ### IEEE-754 Binary32 Constants and Binade Rounding Helpers -/
section FloatingPointHelpers
/-- Significand precision `p = 24` of IEEE-754 binary32. -/
def binary32Precision : ℕ := 24
theorem binary32Precision_def : binary32Precision = 24 := by rfl
/-- Unit roundoff `u = 2 ^ (-24)` of IEEE-754 binary32. -/
noncomputable def binary32UnitRoundoff : ℝ := unitRoundoff binary32Precision
theorem binary32UnitRoundoff_def : binary32UnitRoundoff = unitRoundoff 24 := by rfl
/-- Machine epsilon `ε_mach = 2 ^ (-23)` of IEEE-754 binary32. -/
noncomputable def binary32MachineEps : ℝ := machineEps binary32Precision
theorem binary32MachineEps_def : binary32MachineEps = machineEps 24 := by rfl
/-- Exact value `binary32UnitRoundoff = 2 ^ (-24)`. -/
theorem binary32UnitRoundoff_eq : binary32UnitRoundoff = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [binary32UnitRoundoff_def, unitRoundoff_def]; norm_num
/-- Exact value `binary32MachineEps = 2 ^ (-23)`. -/
theorem binary32MachineEps_eq : binary32MachineEps = (2 : ℝ) ^ (-23 : ℤ) := by
  rw [binary32MachineEps_def, machineEps_def]; norm_num
private lemma rnBinade_eq_mul_of_bounds {p : ℕ} {e m : ℤ} {x : ℝ}
    (hlo : (2 : ℝ) ^ e ≤ x) (hhi : x < (2 : ℝ) ^ (e + 1))
    (hmlo : (m : ℝ) - 1 / 2 < x / (2 : ℝ) ^ (e + 1 - (p : ℤ)))
    (hmhi : x / (2 : ℝ) ^ (e + 1 - (p : ℤ)) < (m : ℝ) + 1 / 2) :
    rnBinade p x = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hexp : binadeExponent x = e := by
    rw [binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]; exact ⟨hlo, hhi⟩
  rw [rnBinade_of_ne_zero p hx_pos.ne', binadeUlp_of_ne_zero p hx_pos.ne', hexp,
    roundEven_eq_of_abs_sub_lt_half (n := m) (abs_lt.mpr ⟨by linarith, by linarith⟩)]
private lemma rnBinade_sub_abs_le_unitRoundoff_mul (p : ℕ) (z : ℝ) :
    |rnBinade p z - z| ≤ unitRoundoff p * |z| :=
  (abs_rnBinade_sub_le_half_ulp p z).trans (half_binadeUlp_le_unitRoundoff_mul_abs p z)
private lemma rnBinade_53_eq_self_of_witness {x : ℝ} (e m : ℤ) (hm1 : (2 : ℤ) ^ 52 ≤ m)
    (hm2 : m < (2 : ℤ) ^ 53) (hx : x = (m : ℝ) * (2 : ℝ) ^ (e + 1 - 53)) :
    rnBinade 53 x = x := by
  apply rnBinade_eq_self_of_isBinaryFloat (by omega)
  rw [isBinaryFloat_iff]; exact Or.inr ⟨e, m, by omega, by omega, hx⟩
end FloatingPointHelpers

/-! ### Exponential Subtraction vs. Power-Series `expm1` -/

section ControlExpSubOne
/-- Cancellation-prone direct evaluation `Real.exp x - 1`. -/
noncomputable def expSubOneUnstable (x : ℝ) : ℝ := Real.exp x - 1
theorem expSubOneUnstable_def (x : ℝ) : expSubOneUnstable x = Real.exp x - 1 := by rfl
@[simp, grind =] theorem expSubOneUnstable_zero : expSubOneUnstable 0 = 0 := by
  simp [expSubOneUnstable_def]
/-- Power-series stabilized `expm1(x) = ∑_{n ≥ 0} x^{n+1} / (n + 1)!`. -/
noncomputable def expSubOneStable (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n + 1).factorial : ℝ)
theorem expSubOneStable_def (x : ℝ) :
    expSubOneStable x = ∑' n : ℕ, x ^ (n + 1) / ((n + 1).factorial : ℝ) := by rfl
@[simp, grind =] theorem expSubOneStable_zero : expSubOneStable 0 = 0 := by
  simp [expSubOneStable_def]
/-- Exact equivalence `expSubOneStable x = expSubOneUnstable x` for all `x : ℝ`. -/
theorem expSubOneStable_eq_expSubOneUnstable (x : ℝ) : expSubOneStable x = expSubOneUnstable x := by
  have hsumm := NormedSpace.expSeries_div_summable x
  rw [expSubOneUnstable_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only; rw [hsumm.tsum_eq_zero_add]; simp [expSubOneStable_def]
/-- `expSubOneUnstable x ≠ 0` whenever `x ≠ 0`. -/
theorem expSubOneUnstable_ne_zero {x : ℝ} (hx : x ≠ 0) : expSubOneUnstable x ≠ 0 := by
  rw [expSubOneUnstable_def, sub_ne_zero, ne_eq, Real.exp_eq_one_iff]; exact hx
private lemma cancellationRatio_exp_one_nonneg {t : ℝ} (ht : 0 ≤ t) :
    cancellationRatio (Real.exp t) 1 ≤ t / 2 := by
  let ψ : ℝ → ℝ := fun u ↦ 1 + (u - 1) * Real.exp u
  have hψ_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv ψ u := fun u hu ↦ by
    have h1 := ((hasDerivAt_id u).sub_const 1).mul (Real.hasDerivAt_exp u)
    have hhas : HasDerivAt ψ (u * Real.exp u) u := by
      rw [show u * Real.exp u = 0 + (1 * Real.exp u + (u - 1) * Real.exp u) by ring]
      exact (hasDerivAt_const u (1 : ℝ)).add h1
    rw [hhas.deriv]; exact mul_nonneg (interior_subset hu) (Real.exp_pos u).le
  have hψ_mono := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) hψ_deriv
  let φ : ℝ → ℝ := fun u ↦ (u / 2) * (Real.exp u + 1) - (Real.exp u - 1)
  have hφ_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv φ u := fun u hu ↦ by
    have hφ1 := ((hasDerivAt_id u).div_const 2).mul ((Real.hasDerivAt_exp u).add_const 1)
    have hhas : HasDerivAt φ (ψ u / 2) u := by
      rw [show ψ u / 2 = (1 / 2) * (Real.exp u + 1) + (u / 2) * Real.exp u - Real.exp u by
        dsimp only [ψ]; ring]
      exact hφ1.sub ((Real.hasDerivAt_exp u).sub_const 1)
    have hψ_nn : 0 ≤ ψ u := by
      simpa [ψ] using hψ_mono le_rfl (interior_subset hu) (interior_subset hu)
    rw [hhas.deriv]; exact div_nonneg hψ_nn zero_le_two
  have hφ_mono := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) hφ_deriv
  have hφ_nn : 0 ≤ φ t := by simpa [φ] using hφ_mono le_rfl ht ht
  rw [cancellationRatio_def, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht)),
    abs_of_pos (Real.exp_pos t), abs_one, div_le_iff₀ (by linarith [Real.one_le_exp ht])]
  dsimp only [φ] at hφ_nn; linarith
/-- Cancellation ratio bound `cancellationRatio (Real.exp x) 1 ≤ |x| / 2`. -/
theorem cancellationRatio_exp_one_le (x : ℝ) : cancellationRatio (Real.exp x) 1 ≤ |x| / 2 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact cancellationRatio_exp_one_nonneg hx
  · have hcr : cancellationRatio (Real.exp x) 1 = cancellationRatio (Real.exp (-x)) 1 := by
      have hp := Real.exp_pos x
      rw [cancellationRatio_def, cancellationRatio_def, Real.exp_neg, abs_one, abs_of_pos hp,
        abs_of_pos (inv_pos.mpr hp),
        show (Real.exp x)⁻¹ - 1 = (1 - Real.exp x) / Real.exp x by field_simp,
        show (Real.exp x)⁻¹ + 1 = (1 + Real.exp x) / Real.exp x by field_simp,
        abs_div, abs_of_pos hp, abs_sub_comm, div_div_div_cancel_right₀ hp.ne', add_comm]
    rw [hcr, abs_of_nonpos (le_of_not_ge hx)]; exact cancellationRatio_exp_one_nonneg (by linarith)
/-- Local relative condition measure of `expSubOneUnstable` at any nonzero input `x ≠ 0`. -/
theorem relConditionMeasure_expSubOneUnstable {x : ℝ} (hx : x ≠ 0) :
    relConditionMeasure expSubOneUnstable x = |x| * Real.exp x / |Real.exp x - 1| := by
  have hd : deriv expSubOneUnstable x = Real.exp x := ((Real.hasDerivAt_exp x).sub_const 1).deriv
  have hden : |Real.exp x - 1| ≠ 0 := by
    rw [← expSubOneUnstable_def]; exact abs_ne_zero.mpr (expSubOneUnstable_ne_zero hx)
  rw [eq_div_iff hden, relConditionMeasure_real, expSubOneUnstable_def,
    div_mul_cancel₀ _ hden, hd, abs_of_pos (Real.exp_pos x)]
/-- Well-conditioning of `\exp(x) - 1` on `0 < x ≤ 1`: `relConditionMeasure ≤ Real.exp 1`. -/
theorem relConditionMeasure_expSubOneUnstable_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    relConditionMeasure expSubOneUnstable x ≤ Real.exp 1 := by
  rw [relConditionMeasure_expSubOneUnstable hx0.ne', abs_of_pos hx0]
  have hgt : x < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx0.ne']
  rw [abs_of_pos (lt_trans hx0 hgt), div_le_iff₀ (lt_trans hx0 hgt)]
  exact (mul_le_mul_of_nonneg_right hgt.le (Real.exp_pos x).le).trans
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx1) (lt_trans hx0 hgt).le).trans_eq
      (mul_comm _ _))
/-- Single-precision collapse of `\exp(x) - 1` at `x = 10^{-11}` (`rnBinade 24 (exp x) = 1`). -/
theorem expSubOne_fp32_collapse :
    let x : ℝ := (10 : ℝ) ^ (-11 : ℤ)
    0 < expSubOneStable x ∧ cancellationRatio (Real.exp x) 1 ≤ (10 : ℝ) ^ (-11 : ℤ) / 2 ∧
      rnBinade 24 (Real.exp x) = 1 ∧ rnBinade 24 (Real.exp x) - 1 = 0 := by
  intro x; have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hgt : x < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx_pos.ne']
  have hδ_le : Real.exp x - 1 ≤ unitRoundoff 24 := by
    have habs := Real.abs_exp_sub_one_le (by dsimp only [x]; norm_num : |x| ≤ 1)
    rw [abs_of_pos (lt_trans hx_pos hgt), abs_of_pos hx_pos] at habs
    rw [unitRoundoff_def]; exact habs.trans (by dsimp only [x]; norm_num)
  have hrn : rnBinade 24 (Real.exp x) = 1 := by
    rw [show Real.exp x = 1 + (Real.exp x - 1) by ring]
    exact rnBinade_one_add_eq_one_of_le (by omega) (lt_trans hx_pos hgt).le hδ_le
  exact ⟨by rw [expSubOneStable_eq_expSubOneUnstable, expSubOneUnstable_def]; linarith,
    by simpa [x, abs_of_pos hx_pos] using cancellationRatio_exp_one_le x, hrn,
    by rw [hrn, sub_self]⟩
/-- Double-precision non-collapse of `\exp(x) - 1` at `10^{-11}` (`< 1.2 * 10^{-5}` rel error). -/
theorem expSubOne_fp64_noncollapse :
    let x : ℝ := (10 : ℝ) ^ (-11 : ℤ)
    1 + machineEps 53 ≤ rnBinade 53 (Real.exp x) ∧ 0 < rnBinade 53 (Real.exp x) - 1 ∧
      |(rnBinade 53 (Real.exp x) - 1) - expSubOneUnstable x| /
          |expSubOneUnstable x| < (1.2 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) := by
  intro x; have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hgt : x < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx_pos.ne']
  have hu_lt : unitRoundoff 53 < Real.exp x - 1 := by
    rw [unitRoundoff_def]; exact lt_trans (by dsimp only [x]; norm_num) hgt
  have hrn_ge : 1 + machineEps 53 ≤ rnBinade 53 (Real.exp x) := by
    rw [show Real.exp x = 1 + (Real.exp x - 1) by ring]
    exact one_add_machineEps_le_rnBinade_one_add_of_gt (by omega) hu_lt
  have hexp_lt_two : Real.exp x < 2 := by
    have habs := Real.abs_exp_sub_one_le (by dsimp only [x]; norm_num : |x| ≤ 1)
    rw [abs_of_pos (lt_trans hx_pos hgt), abs_of_pos hx_pos] at habs
    linarith [show 2 * x < 1 by dsimp only [x]; norm_num]
  have herr_rn : |rnBinade 53 (Real.exp x) - Real.exp x| ≤ (2 : ℝ) ^ (-53 : ℤ) := by
    have hexp_exp : binadeExponent (Real.exp x) = 0 := by
      rw [binadeExponent_eq_iff (Real.exp_pos x).ne', abs_of_pos (Real.exp_pos x)]
      exact ⟨by linarith, by simpa using hexp_lt_two⟩
    have hulp : binadeUlp 53 (Real.exp x) = (2 : ℝ) ^ (-52 : ℤ) := by
      rw [binadeUlp_of_ne_zero 53 (Real.exp_pos x).ne', hexp_exp]; norm_num
    exact (abs_rnBinade_sub_le_half_ulp 53 (Real.exp x)).trans (by rw [hulp]; norm_num)
  have hrel : |(rnBinade 53 (Real.exp x) - 1) - expSubOneUnstable x| /
      |expSubOneUnstable x| < (1.2 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) := by
    rw [expSubOneUnstable_def, show (rnBinade 53 (Real.exp x) - 1) -
      (Real.exp x - 1) = rnBinade 53 (Real.exp x) - Real.exp x by ring,
      abs_of_pos (lt_trans hx_pos hgt)]
    exact (div_le_div₀ (by positivity) herr_rn hx_pos hgt.le).trans_lt (by dsimp only [x]; norm_num)
  exact ⟨hrn_ge, by linarith [machineEps_pos 53], hrel⟩
end ControlExpSubOne

/-! ### Square-Root Difference vs. Rationalized Form -/

section ControlSqrtDiff
/-- Cancellation-prone direct subtraction `√(x + 1) - √x`. -/
noncomputable def sqrtDiffUnstable (x : ℝ) : ℝ := Real.sqrt (x + 1) - Real.sqrt x
theorem sqrtDiffUnstable_def (x : ℝ) :
    sqrtDiffUnstable x = Real.sqrt (x + 1) - Real.sqrt x := by rfl
@[simp, grind =] theorem sqrtDiffUnstable_zero : sqrtDiffUnstable 0 = 1 := by
  simp [sqrtDiffUnstable_def]
/-- Rationalized cancellation-free formulation `1 / (√(x + 1) + √x)`. -/
noncomputable def sqrtDiffStable (x : ℝ) : ℝ := 1 / (Real.sqrt (x + 1) + Real.sqrt x)
theorem sqrtDiffStable_def (x : ℝ) :
    sqrtDiffStable x = 1 / (Real.sqrt (x + 1) + Real.sqrt x) := by rfl
@[simp, grind =] theorem sqrtDiffStable_zero : sqrtDiffStable 0 = 1 := by simp [sqrtDiffStable_def]
/-- Exact rationalizing identity on `0 ≤ x`: `sqrtDiffUnstable x = sqrtDiffStable x`. -/
theorem sqrtDiffUnstable_eq_sqrtDiffStable {x : ℝ} (hx : 0 ≤ x) :
    sqrtDiffUnstable x = sqrtDiffStable x := by
  have hden : 0 < Real.sqrt (x + 1) + Real.sqrt x :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg x)
  rw [sqrtDiffUnstable_def, sqrtDiffStable_def, eq_div_iff hden.ne']
  calc (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x)
      = (Real.sqrt (x + 1)) ^ 2 - (Real.sqrt x) ^ 2 := by ring
    _ = 1 := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hx]; ring
/-- Strict positivity of `sqrtDiffStable x` for `0 ≤ x`. -/
theorem sqrtDiffStable_pos {x : ℝ} (hx : 0 ≤ x) : 0 < sqrtDiffStable x := by
  rw [sqrtDiffStable_def]
  exact div_pos one_pos
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg x))
/-- Cancellation ratio bound `cancellationRatio (√(x + 1)) (√x) < 1 / (4 * x)` for `0 < x`. -/
theorem cancellationRatio_sqrt_add_one_lt {x : ℝ} (hx : 0 < x) :
    cancellationRatio (Real.sqrt (x + 1)) (Real.sqrt x) < 1 / (4 * x) := by
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsx1_gt : Real.sqrt x < Real.sqrt (x + 1) := Real.sqrt_lt_sqrt hx.le (by linarith)
  have hsum_sq_gt : 4 * x < (Real.sqrt (x + 1) + Real.sqrt x) ^ 2 := by
    calc 4 * x = (2 * Real.sqrt x) ^ 2 := by rw [mul_pow, Real.sq_sqrt hx.le]; norm_num
      _ < (Real.sqrt (x + 1) + Real.sqrt x) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  rw [cancellationRatio_def, abs_of_pos (sub_pos.mpr hsx1_gt),
    abs_of_pos (lt_trans hsx_pos hsx1_gt), abs_of_pos hsx_pos,
    show Real.sqrt (x + 1) - Real.sqrt x = sqrtDiffUnstable x from rfl,
    sqrtDiffUnstable_eq_sqrtDiffStable hx.le, sqrtDiffStable_def, div_div, ← sq]
  exact one_div_lt_one_div_of_lt (by positivity) hsum_sq_gt
/-- Well-conditioning `relConditionMeasure sqrtDiffUnstable x < 1 / 2` for `0 < x`. -/
theorem relConditionMeasure_sqrtDiffUnstable_lt {x : ℝ} (hx : 0 < x) :
    relConditionMeasure sqrtDiffUnstable x < 1 / 2 := by
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsx1_pos : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have hdiff_pos : 0 < Real.sqrt (x + 1) - Real.sqrt x :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hx.le (by linarith))
  have hd : deriv sqrtDiffUnstable x =
      -(Real.sqrt (x + 1) - Real.sqrt x) / (2 * Real.sqrt (x + 1) * Real.sqrt x) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t + 1)) (1 / (2 * Real.sqrt (x + 1))) x := by
      simpa using ((hasDerivAt_id x).add_const 1).sqrt (by linarith : x + 1 ≠ 0)
    have hsub : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t + 1) - Real.sqrt t)
        (1 / (2 * Real.sqrt (x + 1)) - 1 / (2 * Real.sqrt x)) x :=
      h1.sub (Real.hasDerivAt_sqrt hx.ne')
    rw [show sqrtDiffUnstable = fun t ↦ Real.sqrt (t + 1) - Real.sqrt t from rfl, hsub.deriv]
    field_simp [hsx_pos.ne', hsx1_pos.ne']; ring
  rw [relConditionMeasure_real, sqrtDiffUnstable_def, hd, abs_div, abs_neg,
    abs_of_pos hx, abs_of_pos hdiff_pos, abs_of_pos (by positivity)]
  have hfrac : x / (2 * Real.sqrt (x + 1) * Real.sqrt x) =
      Real.sqrt x / (2 * Real.sqrt (x + 1)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc x * (2 * Real.sqrt (x + 1))
        = (Real.sqrt x * Real.sqrt x) * (2 * Real.sqrt (x + 1)) := by
          rw [Real.mul_self_sqrt hx.le]
      _ = Real.sqrt x * (2 * Real.sqrt (x + 1) * Real.sqrt x) := by ring
  have hval : x * ((Real.sqrt (x + 1) - Real.sqrt x) / (2 * Real.sqrt (x + 1) * Real.sqrt x)) /
      (Real.sqrt (x + 1) - Real.sqrt x) = Real.sqrt x / (2 * Real.sqrt (x + 1)) := by
    rw [← hfrac]; field_simp [hdiff_pos.ne']
  rw [hval, div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
/-- Single-precision collapse of `√(x + 1) - √x` at `x = 10^{14}`. -/
theorem sqrtDiff_fp32_collapse :
    let x : ℝ := (10 : ℝ) ^ 14
    0 < sqrtDiffStable x ∧ cancellationRatio (Real.sqrt (x + 1)) (Real.sqrt x) < 1 / (4 * x) ∧
      rnBinade 24 (x + 1) = rnBinade 24 x ∧
      Real.sqrt (rnBinade 24 (x + 1)) - Real.sqrt (rnBinade 24 x) = 0 := by
  intro x; have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hrnx : rnBinade 24 x = (11920929 : ℝ) * (2 : ℝ) ^ (23 : ℤ) :=
    rnBinade_eq_mul_of_bounds (p := 24) (e := 46) (m := 11920929) (by dsimp only [x]; norm_num)
      (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num)
  have hrnx1 : rnBinade 24 (x + 1) = (11920929 : ℝ) * (2 : ℝ) ^ (23 : ℤ) :=
    rnBinade_eq_mul_of_bounds (p := 24) (e := 46) (m := 11920929) (by dsimp only [x]; norm_num)
      (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num)
  have heq := hrnx1.trans hrnx.symm
  exact ⟨sqrtDiffStable_pos hx_pos.le, cancellationRatio_sqrt_add_one_lt hx_pos, heq,
    by rw [heq, sub_self]⟩
/-- Double-precision non-collapse of `√(x + 1) - √x` at `x = 10^{14}` (`> 3.8 * 10^{-8}`). -/
theorem sqrtDiff_fp64_noncollapse :
    let x : ℝ := (10 : ℝ) ^ 14
    rnBinade 53 (x + 1) = x + 1 ∧ rnBinade 53 x = x ∧
      (3.8 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) <
        rnBinade 53 (Real.sqrt (x + 1)) - rnBinade 53 (Real.sqrt x) := by
  intro x
  have hrn_x : rnBinade 53 x = x := rnBinade_53_eq_self_of_witness 46
    6400000000000000 (by norm_num) (by norm_num) (by dsimp only [x]; norm_num)
  have hrn_x1 : rnBinade 53 (x + 1) = x + 1 := rnBinade_53_eq_self_of_witness 46
    6400000000000064 (by norm_num) (by norm_num) (by dsimp only [x]; norm_num)
  have hrn_sx : rnBinade 53 (Real.sqrt x) = (10 : ℝ) ^ 7 := by
    have hsx : Real.sqrt x = (10 : ℝ) ^ 7 := by
      dsimp only [x]
      rw [show (10 : ℝ) ^ 14 = ((10 : ℝ) ^ 7) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [hsx]
    exact rnBinade_53_eq_self_of_witness 23 5368709120000000 (by norm_num) (by norm_num)
      (by norm_num)
  have hsx1_lo : (10 : ℝ) ^ 7 + (4 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) < Real.sqrt (x + 1) :=
    Real.lt_sqrt_of_sq_lt (by dsimp only [x]; norm_num)
  have hsx1_hi : Real.sqrt (x + 1) < (10 : ℝ) ^ 7 + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; dsimp only [x]; norm_num
  have herr_rn : |rnBinade 53 (Real.sqrt (x + 1)) - Real.sqrt (x + 1)| ≤
      (2 : ℝ) ^ (-53 : ℤ) * ((10 : ℝ) ^ 7 + 1) := by
    have hle := rnBinade_sub_abs_le_unitRoundoff_mul 53 (Real.sqrt (x + 1))
    rw [unitRoundoff_def, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hsx1_hi.le (by positivity))
  have herr_num : (2 : ℝ) ^ (-53 : ℤ) * ((10 : ℝ) ^ 7 + 1) < (2 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
    norm_num
  have hlo_rn : Real.sqrt (x + 1) - (2 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) <
      rnBinade 53 (Real.sqrt (x + 1)) :=
    sub_lt_iff_lt_add.mpr (lt_of_le_of_lt (neg_le_sub_iff_le_add.mp (abs_le.mp herr_rn).1)
      (add_lt_add_right herr_num _))
  have hgap : (10 : ℝ) ^ 7 + (3.8 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) <
      Real.sqrt (x + 1) - (2 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) :=
    lt_sub_iff_add_lt.mpr (lt_of_eq_of_lt (by norm_num) hsx1_lo)
  exact ⟨hrn_x1, hrn_x, by rw [hrn_sx]; exact lt_sub_iff_add_lt'.mpr (hgap.trans hlo_rn)⟩

end ControlSqrtDiff

/-! ### `1 - \cos(x)` vs. Half-Angle `2 \sin^2(x / 2)` -/

section ControlOneSubCos
/-- Cancellation-prone direct subtraction `1 - Real.cos x`. -/
noncomputable def oneSubCosUnstable (x : ℝ) : ℝ := 1 - Real.cos x
theorem oneSubCosUnstable_def (x : ℝ) : oneSubCosUnstable x = 1 - Real.cos x := by rfl
@[simp, grind =] theorem oneSubCosUnstable_zero : oneSubCosUnstable 0 = 0 := by
  simp [oneSubCosUnstable_def]
/-- Half-angle stabilized formulation `2 * Real.sin (x / 2) ^ 2`. -/
noncomputable def oneSubCosStable (x : ℝ) : ℝ := 2 * (Real.sin (x / 2)) ^ 2
theorem oneSubCosStable_def (x : ℝ) : oneSubCosStable x = 2 * (Real.sin (x / 2)) ^ 2 := by rfl
@[simp, grind =] theorem oneSubCosStable_zero : oneSubCosStable 0 = 0 := by
  simp [oneSubCosStable_def]
/-- Exact trigonometric identity `1 - cos x = 2 * sin (x / 2) ^ 2` for all `x : ℝ`. -/
theorem oneSubCosUnstable_eq_oneSubCosStable (x : ℝ) : oneSubCosUnstable x = oneSubCosStable x := by
  rw [oneSubCosUnstable_def, oneSubCosStable_def, Real.sin_sq_eq_half_sub,
    show 2 * (x / 2) = x by ring]; ring
/-- Nonnegativity of `oneSubCosStable`. -/
theorem oneSubCosStable_nonneg (x : ℝ) : 0 ≤ oneSubCosStable x := by
  rw [oneSubCosStable_def]; positivity
/-- Cancellation ratio bound `cancellationRatio 1 (Real.cos x) ≤ x ^ 2 / 2`. -/
theorem cancellationRatio_one_cos_le (x : ℝ) : cancellationRatio 1 (Real.cos x) ≤ x ^ 2 / 2 := by
  have h1c_nn : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
  have h1c_le : 1 - Real.cos x ≤ x ^ 2 / 2 := by
    have heq := oneSubCosUnstable_eq_oneSubCosStable x
    rw [oneSubCosUnstable_def, oneSubCosStable_def] at heq
    linarith [Real.sin_sq_le_sq (x := x / 2)]
  have hden : 1 ≤ |1| + |Real.cos x| := by rw [abs_one]; linarith [abs_nonneg (Real.cos x)]
  rw [cancellationRatio_def, abs_of_nonneg h1c_nn]; exact (div_le_self h1c_nn hden).trans h1c_le
/-- Single-precision collapse of `1 - \cos(x)` at `x = 10^{-6}` (`rnBinade 24 (cos x) = 1`). -/
theorem oneSubCos_fp32_collapse :
    let x : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    0 < oneSubCosStable x ∧ cancellationRatio 1 (Real.cos x) ≤ (10 : ℝ) ^ (-12 : ℤ) / 2 ∧
      rnBinade 24 (Real.cos x) = 1 ∧ 1 - rnBinade 24 (Real.cos x) = 0 := by
  intro x; have hy_pos : 0 < x / 2 := by dsimp only [x]; positivity
  have hsin_lb : (4 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ Real.sin (x / 2) :=
    le_trans (by dsimp only [x]; norm_num) (Real.sin_ge_sub_cube hy_pos.le)
  have hpos : 0 < oneSubCosStable x := by
    rw [oneSubCosStable_def]; linarith [pow_pos (lt_of_lt_of_le (by norm_num) hsin_lb) 2]
  have hc_lt : Real.cos x < 1 := by
    have h1 := oneSubCosUnstable_eq_oneSubCosStable x
    rw [oneSubCosUnstable_def] at h1; linarith [hpos]
  have hc_gt : 1 - (1 / 2 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) < Real.cos x := by
    have h1 := oneSubCosUnstable_eq_oneSubCosStable x
    rw [oneSubCosUnstable_def, oneSubCosStable_def] at h1
    have h2 : 2 * Real.sin (x / 2) ^ 2 ≤ 2 * (x / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left Real.sin_sq_le_sq zero_le_two
    have h3 : 2 * (x / 2) ^ 2 < (1 / 2 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by dsimp only [x]; norm_num
    linarith
  have hrn : rnBinade 24 (Real.cos x) = 1 :=
    (rnBinade_eq_mul_of_bounds (p := 24) (e := -1) (m := 16777216) (x := Real.cos x)
      ((by norm_num : (2 : ℝ) ^ (-1 : ℤ) ≤ 1 - (1 / 2 : ℝ) * (2 : ℝ) ^ (-24 : ℤ)).trans hc_gt.le)
      (hc_lt.trans_eq (by norm_num))
      ((lt_div_iff₀ (by positivity)).mpr (lt_of_eq_of_lt (by norm_num) hc_gt))
      ((div_lt_iff₀ (by positivity)).mpr (hc_lt.trans (by norm_num)))).trans (by norm_num)
  exact ⟨hpos, (cancellationRatio_one_cos_le x).trans (by dsimp only [x]; norm_num), hrn,
    by rw [hrn, sub_self]⟩
/-- Double-precision non-collapse of `1 - \cos(x)` at `x = 10^{-6}` with error `< 4 * 10^{-4}`. -/
theorem oneSubCos_fp64_noncollapse :
    let x : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    0 < 1 - rnBinade 53 (Real.cos x) ∧
      |(1 - rnBinade 53 (Real.cos x)) - oneSubCosUnstable x| /
          |oneSubCosUnstable x| < (4 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) := by
  intro x; have hy_pos : 0 < x / 2 := by dsimp only [x]; positivity
  have hsin_lb : (4 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) ≤ Real.sin (x / 2) :=
    le_trans (by dsimp only [x]; norm_num) (Real.sin_ge_sub_cube hy_pos.le)
  have h1c_lb : (3.2 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) ≤ 1 - Real.cos x := by
    calc (3.2 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) = 2 * ((4 : ℝ) * (10 : ℝ) ^ (-7 : ℤ)) ^ 2 := by norm_num
      _ ≤ 2 * Real.sin (x / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hsin_lb 2) zero_le_two
      _ = 1 - Real.cos x := by
          simpa [oneSubCosUnstable_def, oneSubCosStable_def] using
            (oneSubCosUnstable_eq_oneSubCosStable x).symm
  have herr_rn : |rnBinade 53 (Real.cos x) - Real.cos x| ≤ (2 : ℝ) ^ (-53 : ℤ) := by
    have hle := rnBinade_sub_abs_le_unitRoundoff_mul 53 (Real.cos x)
    rw [unitRoundoff_def] at hle
    exact hle.trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one x))
  have hnum : (2 : ℝ) ^ (-53 : ℤ) < (3.2 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) := by norm_num
  have hrn_pos : 0 < 1 - rnBinade 53 (Real.cos x) := by
    have hdiff := lt_of_le_of_lt (abs_le.mp herr_rn).2 (lt_of_lt_of_le hnum h1c_lb); linarith
  have h1c_pos : 0 < 1 - Real.cos x := lt_of_lt_of_le (by norm_num) h1c_lb
  have hrel : |(1 - rnBinade 53 (Real.cos x)) - oneSubCosUnstable x| /
      |oneSubCosUnstable x| < (4 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) := by
    rw [oneSubCosUnstable_def, show (1 - rnBinade 53 (Real.cos x)) -
      (1 - Real.cos x) = -(rnBinade 53 (Real.cos x) - Real.cos x) by ring,
      abs_neg, abs_of_pos h1c_pos]
    exact (div_le_div₀ (by positivity) herr_rn (by norm_num) h1c_lb).trans_lt (by norm_num)
  exact ⟨hrn_pos, hrel⟩
end ControlOneSubCos

/-! ### Quadratic Small Root vs. Viète Formulation -/

section ControlQuadraticRoot
/-- Cancellation-prone quadratic formula `(-b - √(b^2 - 4)) / 2` for `x^2 + b x + 1 = 0`. -/
noncomputable def quadSmallRootUnstable (b : ℝ) : ℝ := (-b - Real.sqrt (b ^ 2 - 4)) / 2
theorem quadSmallRootUnstable_def (b : ℝ) :
    quadSmallRootUnstable b = (-b - Real.sqrt (b ^ 2 - 4)) / 2 := by rfl
/-- Viète stabilized formula `2 / (-b + √(b^2 - 4))` for the small root when `b ≤ -2`. -/
noncomputable def quadSmallRootStable (b : ℝ) : ℝ := 2 / (-b + Real.sqrt (b ^ 2 - 4))
theorem quadSmallRootStable_def (b : ℝ) :
    quadSmallRootStable b = 2 / (-b + Real.sqrt (b ^ 2 - 4)) := by rfl
private lemma sqrt_sq_sub_four_of_abs_ge_two {b : ℝ} (hb : 2 ≤ |b|) :
    0 ≤ b ^ 2 - 4 ∧ (-b - Real.sqrt (b ^ 2 - 4)) * (-b + Real.sqrt (b ^ 2 - 4)) = 4 := by
  have hb4 : 0 ≤ b ^ 2 - 4 := by
    have hpow := pow_le_pow_left₀ zero_le_two hb 2; rw [sq_abs] at hpow; linarith
  exact ⟨hb4, by nlinarith [Real.sq_sqrt hb4]⟩
/-- Exact Viète equivalence `quadSmallRootUnstable b = quadSmallRootStable b` for `2 ≤ |b|`. -/
theorem quadSmallRootUnstable_eq_quadSmallRootStable {b : ℝ} (hb : 2 ≤ |b|) :
    quadSmallRootUnstable b = quadSmallRootStable b := by
  obtain ⟨_, hprod⟩ := sqrt_sq_sub_four_of_abs_ge_two hb
  have hden_ne : -b + Real.sqrt (b ^ 2 - 4) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod; norm_num at hprod
  rw [quadSmallRootUnstable_def, quadSmallRootStable_def, div_eq_div_iff two_ne_zero hden_ne]
  linarith
/-- Viète product relation `quadSmallRootStable b * ((-b + √(b^2 - 4)) / 2) = 1` for `2 ≤ |b|`. -/
theorem quadSmallRoot_viete_prod {b : ℝ} (hb : 2 ≤ |b|) :
    quadSmallRootStable b * ((-b + Real.sqrt (b ^ 2 - 4)) / 2) = 1 := by
  obtain ⟨_, hprod⟩ := sqrt_sq_sub_four_of_abs_ge_two hb
  have hden_ne : -b + Real.sqrt (b ^ 2 - 4) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod; norm_num at hprod
  rw [quadSmallRootStable_def]; field_simp
/-- `quadSmallRootStable b` solves `r^2 + b * r + 1 = 0` whenever `2 ≤ |b|`. -/
theorem quadSmallRootStable_sq_add_mul_add_one {b : ℝ} (hb : 2 ≤ |b|) :
    (quadSmallRootStable b) ^ 2 + b * quadSmallRootStable b + 1 = 0 := by
  rw [← quadSmallRootUnstable_eq_quadSmallRootStable hb, quadSmallRootUnstable_def]
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (sqrt_sq_sub_four_of_abs_ge_two hb).1
/-- Cancellation bounds `1 / b^2 < cancellationRatio (-b) (√(b^2 - 4)) < 4 / b^2` (`b < -2`). -/
theorem cancellationRatio_quad_lt {b : ℝ} (hb : b < -2) :
    1 / b ^ 2 < cancellationRatio (-b) (Real.sqrt (b ^ 2 - 4)) ∧
      cancellationRatio (-b) (Real.sqrt (b ^ 2 - 4)) < 4 / b ^ 2 := by
  have hnb_pos : 0 < -b := by linarith
  have hb4_pos : 0 < b ^ 2 - 4 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (b ^ 2 - 4) := Real.sqrt_pos.mpr hb4_pos
  have hsqrt_lt : Real.sqrt (b ^ 2 - 4) < -b := by rw [Real.sqrt_lt' hnb_pos]; nlinarith
  have hden_pos : 0 < -b + Real.sqrt (b ^ 2 - 4) := by linarith
  have hratio_eq : cancellationRatio (-b) (Real.sqrt (b ^ 2 - 4)) =
      4 / (-b + Real.sqrt (b ^ 2 - 4)) ^ 2 := by
    rw [cancellationRatio_def, abs_of_pos (sub_pos.mpr hsqrt_lt), abs_of_pos hnb_pos,
      abs_of_pos hsqrt_pos]
    field_simp [hden_pos.ne']; nlinarith [Real.sq_sqrt hb4_pos.le]
  rw [hratio_eq]
  have hsq_lo : b ^ 2 < (-b + Real.sqrt (b ^ 2 - 4)) ^ 2 := by
    calc b ^ 2 = (-b) ^ 2 := by ring
      _ < (-b + Real.sqrt (b ^ 2 - 4)) ^ 2 := pow_lt_pow_left₀ (by linarith) hnb_pos.le two_ne_zero
  have hsq_hi : (-b + Real.sqrt (b ^ 2 - 4)) ^ 2 < 4 * b ^ 2 := by
    calc (-b + Real.sqrt (b ^ 2 - 4)) ^ 2 < (2 * (-b)) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) hden_pos.le two_ne_zero
      _ = 4 * b ^ 2 := by ring
  refine ⟨(div_lt_div_iff₀ (by nlinarith) (pow_pos hden_pos 2)).mpr (by linarith),
    (div_lt_div_iff₀ (pow_pos hden_pos 2) (by nlinarith)).mpr (by linarith)⟩
/-- For `b < -2`, the Viète denominator `(-b) + √(b^2 - 4)` has cancellation ratio `1`. -/
theorem cancellationRatio_quad_stable_denom {b : ℝ} (hb : b < -2) :
    cancellationRatio (-b) (-Real.sqrt (b ^ 2 - 4)) = 1 := by
  have hnb_pos : 0 < -b := by linarith
  have hsqrt_pos : 0 < Real.sqrt (b ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
  have hsum_pos : 0 < -b + Real.sqrt (b ^ 2 - 4) := by linarith
  rw [cancellationRatio_def, sub_neg_eq_add, abs_of_pos hsum_pos, abs_of_pos hnb_pos, abs_neg,
    abs_of_pos hsqrt_pos, div_self hsum_pos.ne']
/-- Single-precision collapse of the direct quadratic formula at `b = -10^6`. -/
theorem quadSmallRoot_fp32_collapse :
    let b : ℝ := -(10 : ℝ) ^ 6
    0 < quadSmallRootStable b ∧
      cancellationRatio (-b) (Real.sqrt (b ^ 2 - 4)) < 4 * (10 : ℝ) ^ (-12 : ℤ) ∧
      rnBinade 24 (b ^ 2 - 4) = rnBinade 24 (b ^ 2) ∧
      rnBinade 24 (Real.sqrt (rnBinade 24 (b ^ 2 - 4))) = -b ∧
      (-b - rnBinade 24 (Real.sqrt (rnBinade 24 (b ^ 2 - 4)))) / 2 = 0 := by
  intro b
  have hrnb2 : rnBinade 24 (b ^ 2) = (15258789 : ℝ) * (2 : ℝ) ^ (16 : ℤ) :=
    rnBinade_eq_mul_of_bounds (p := 24) (e := 39) (m := 15258789) (by dsimp only [b]; norm_num)
      (by dsimp only [b]; norm_num) (by dsimp only [b]; norm_num) (by dsimp only [b]; norm_num)
  have hrnb24 : rnBinade 24 (b ^ 2 - 4) = (15258789 : ℝ) * (2 : ℝ) ^ (16 : ℤ) :=
    rnBinade_eq_mul_of_bounds (p := 24) (e := 39) (m := 15258789) (by dsimp only [b]; norm_num)
      (by dsimp only [b]; norm_num) (by dsimp only [b]; norm_num) (by dsimp only [b]; norm_num)
  have heq_b2 := hrnb24.trans hrnb2.symm
  set s : ℝ := Real.sqrt (rnBinade 24 (b ^ 2 - 4))
  have hs_lo : (10 : ℝ) ^ 6 - 1 / 32 < s := by
    dsimp only [s]; rw [hrnb24]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_hi : s < (10 : ℝ) ^ 6 := by
    dsimp only [s]; rw [hrnb24, Real.sqrt_lt' (by positivity)]; norm_num
  have hpow19 : (2 : ℝ) ^ (19 : ℤ) ≤ (10 : ℝ) ^ 6 - 1 / 32 := by norm_num
  have hpow20 : (10 : ℝ) ^ 6 < (2 : ℝ) ^ ((19 : ℤ) + 1) := by norm_num
  have hmid_lo : ((16000000 : ℝ) - 1 / 2) * (2 : ℝ) ^ (-4 : ℤ) = (10 : ℝ) ^ 6 - 1 / 32 := by
    norm_num
  have hmid_hi : (10 : ℝ) ^ 6 < ((16000000 : ℝ) + 1 / 2) * (2 : ℝ) ^ (-4 : ℤ) := by norm_num
  have hrns : rnBinade 24 s = -b :=
    (rnBinade_eq_mul_of_bounds (p := 24) (e := 19) (m := 16000000) (x := s) (by linarith)
      (by linarith) ((lt_div_iff₀ (by positivity)).mpr (by linarith))
      ((div_lt_iff₀ (by positivity)).mpr (by linarith))).trans (by dsimp only [b]; norm_num)
  have hpos : 0 < quadSmallRootStable b := by
    rw [quadSmallRootStable_def]
    exact div_pos two_pos
      (by dsimp only [b]; linarith [Real.sqrt_nonneg ((-((10 : ℝ) ^ 6)) ^ 2 - 4)])
  have hcr : cancellationRatio (-b) (Real.sqrt (b ^ 2 - 4)) < 4 * (10 : ℝ) ^ (-12 : ℤ) :=
    (cancellationRatio_quad_lt (b := b) (by dsimp only [b]; norm_num)).2.trans_eq
      (by dsimp only [b]; norm_num)
  exact ⟨hpos, hcr, heq_b2, hrns, by rw [hrns, sub_self, zero_div]⟩
/-- Double-precision non-collapse of the direct quadratic formula at `b = -10^6` (`> 5 * 10^{-7}`).
-/
theorem quadSmallRoot_fp64_noncollapse :
    let b : ℝ := -(10 : ℝ) ^ 6
    rnBinade 53 (b ^ 2 - 4) = b ^ 2 - 4 ∧
      (5 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) <
        (-b - rnBinade 53 (Real.sqrt (rnBinade 53 (b ^ 2 - 4)))) / 2 := by
  intro b
  have hrn_exact : rnBinade 53 (b ^ 2 - 4) = b ^ 2 - 4 := rnBinade_53_eq_self_of_witness
    39 8191999999967232 (by norm_num) (by norm_num) (by dsimp only [b]; norm_num)
  have hs_lt : Real.sqrt (b ^ 2 - 4) < (10 : ℝ) ^ 6 - 2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [Real.sqrt_lt' (by norm_num)]; dsimp only [b]; norm_num
  have herr_rn : |rnBinade 53 (Real.sqrt (b ^ 2 - 4)) - Real.sqrt (b ^ 2 - 4)| ≤
      (2 : ℝ) ^ (-53 : ℤ) * (10 : ℝ) ^ 6 := by
    have hle := rnBinade_sub_abs_le_unitRoundoff_mul 53 (Real.sqrt (b ^ 2 - 4))
    rw [unitRoundoff_def, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (by linarith [show (0 : ℝ) ≤ 2 * (10 : ℝ) ^ (-6 : ℤ) by positivity]) (by positivity))
  have herr_num : (2 : ℝ) ^ (-53 : ℤ) * (10 : ℝ) ^ 6 < (10 : ℝ) ^ (-9 : ℤ) := by norm_num
  have hrn_hi : rnBinade 53 (Real.sqrt (b ^ 2 - 4)) <
      (10 : ℝ) ^ 6 - 2 * (10 : ℝ) ^ (-6 : ℤ) + (10 : ℝ) ^ (-9 : ℤ) :=
    lt_of_le_of_lt (sub_le_iff_le_add'.mp (abs_le.mp herr_rn).2) (add_lt_add hs_lt herr_num)
  have hnb : -b = (10 : ℝ) ^ 6 := by dsimp only [b]; norm_num
  have hgap : (5 : ℝ) * (10 : ℝ) ^ (-7 : ℤ) <
      (2 * (10 : ℝ) ^ (-6 : ℤ) - (10 : ℝ) ^ (-9 : ℤ)) / 2 := by norm_num
  refine ⟨hrn_exact, ?_⟩; rw [hrn_exact, hnb]
  exact lt_trans hgap (div_lt_div_of_pos_right (by linarith [hrn_hi]) zero_lt_two)
end ControlQuadraticRoot
end Papers.arxiv_2607_25494
