module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vajahat Karim Khan, "A Time-Varying
   Coefficient-Based Fixed-Time Neurodynamic Approach for Generalized Monotone Inclusion
   Problems and Its Applications", arXiv:2610.05142v1, https://arxiv.org/abs/2610.05142v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2610_05142.LyapunovComparison
public import Papers.arxiv_2610_05142.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Disturbance Robustness Analysis and Illustrative Applications

Formalization under standard Lean axioms of Sections 4 and 5 of `arXiv:2610.05142`:
disturbed fixed-time time-varying coefficient-based neurodynamic model (`eqDistr`), linear
relative disturbance bound (`assINDIs`), a genuine-carrier counterexample showing the necessity
of `δ ≤ q` and effective disturbance-adjusted gains in Theorem 3, the repaired fixed-time
disturbance robustness theorem, and the concrete finite-dimensional Euclidean instantiations in
Section 5 (quadratic/monotone inclusion on $\mathbb{R}^8$ with sinusoidal and constant gains,
and $\ell_1$-regularized quadratic optimization on $\mathbb{R}^2$).

## Main declarations

- `disturbedFxTTVCNDM`, `disturbedFxTTVCNDM_def`, `disturbedFxTTVCNDM_apply`,
  `disturbedFxTTVCNDM_zero`: disturbed fixed-time neurodynamic model (`\label{eqDistr}`).
- `IsDisturbanceBounded`, `isDisturbanceBounded_def`, `isDisturbanceBounded_iff`: bounded
  disturbance condition (`\label{assINDIs}`).
- `exists_counterexample_unadjusted_disturbed_reachability`: genuine-carrier counterexample
  to Theorem 3 when the threshold `q` is not bounded below by `δ`.
- `disturbedFxTTVCNDM_fixedTimeStable`, `effective_gains_pos_of_min_gt`:
  repaired Theorem 3 establishing fixed-time stability and explicit settling bound under
  bounded disturbances.
- `ex1OpP`, `ex1OpQ`, `ex1_resolventOp_eq`, `ex1_fbOp_eq`, `ex1_isStandingAssumption`,
  `ex1_uniqueInclusionSolution_eq_zero`, `ex1_concrete_standingAssumption_and_solution`,
  `ex1Phi₁`, `ex1Phi₁_def`, `ex1Phi₂`, `ex1Phi₂_def`, `eight_le_ex1Phi₁`,
  `oneFiveTwo_le_ex1Phi₂`, `ex1_const_gain_settlingBound`: Section 5 Example 1 and Section 5.1.
- `ex2MatrixA`, `ex2VecB`, `ex2RegPotential`, `lassoObj`, `ex2OpP`, `ex2OpQ`,
  `ex2_isStandingAssumption`, `ex2_isInclusionSolution_iff_isMinOn`, `ex2WStar`,
  `ex2_uniqueInclusionSolution_eq`, `ex2_isMinOn_ex2WStar`, `ex2GainSigma`: Section 5.2
  Example 2 ($\ell_1$-regularized quadratic optimization on $\mathbb{R}^2$).

## Source correspondence

Anchored to `main.tex` (Sections 4–5):
- `\label{eqDistr}`, `\label{assINDIs}`: `disturbedFxTTVCNDM`, `IsDisturbanceBounded`.
- Section 4 Theorem 3: `exists_counterexample_unadjusted_disturbed_reachability`,
  `disturbedFxTTVCNDM_fixedTimeStable`, `effective_gains_pos_of_min_gt`.
- `\label{ICFxTsec5}`, Section 5.1: `ex1OpP`, `ex1OpQ`, `ex1_resolventOp_eq`, `ex1_fbOp_eq`,
  `ex1_isStandingAssumption`, `ex1_concrete_standingAssumption_and_solution`, `ex1Phi₁`,
  `ex1Phi₂`, `ex1_const_gain_settlingBound`.
- Section 5.2: `ex2MatrixA`, `ex2VecB`, `lassoObj`, `ex2OpP`, `ex2OpQ`,
  `ex2_isStandingAssumption`, `ex2_isInclusionSolution_iff_isMinOn`, `ex2WStar`,
  `ex2_uniqueInclusionSolution_eq`, `ex2_isMinOn_ex2WStar`, `ex2GainSigma`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2610_05142

/-! ### 1. Disturbed Fixed-Time Neurodynamic Model and Bounded Disturbance Condition -/

section DisturbedModel

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Disturbed fixed-time time-varying coefficient-based neurodynamic model (`\label{eqDistr}`):
`w'(s) = -(φ₁(s) / ‖w - Ψ(w)‖^(1 - lam₁) + φ₂(s) / ‖w - Ψ(w)‖^(1 - lam₂)) • (w - Ψ(w)) + D(w)`
off `Function.fixedPoints Ψ`, and `D(w)` at fixed points of `Ψ`. -/
@[expose] noncomputable def disturbedFxTTVCNDM (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    (D : H → H) (s : ℝ) (w : H) : H := by
  classical
  exact -(if w ∈ Function.fixedPoints Ψ then 0
    else φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂)) • (w - Ψ w) + D w

/-- Definitional unfolding of `disturbedFxTTVCNDM`. -/
theorem disturbedFxTTVCNDM_def (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) (D : H → H) :
    disturbedFxTTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ D = fun s w ↦ by
      classical
      exact -(if w ∈ Function.fixedPoints Ψ then 0
        else φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂)) • (w - Ψ w) + D w :=
  rfl

/-- Pointwise evaluation formula for `disturbedFxTTVCNDM`. -/
@[simp, grind =] theorem disturbedFxTTVCNDM_apply (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    (D : H → H) (s : ℝ) (w : H) :
    disturbedFxTTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ D s w = by
      classical
      exact -(if w ∈ Function.fixedPoints Ψ then 0
        else φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂)) • (w - Ψ w) + D w :=
  rfl

/-- At a fixed point of `Ψ`, `disturbedFxTTVCNDM` evaluates to `D w`. -/
theorem disturbedFxTTVCNDM_apply_of_mem_fixedPoints {Ψ : H → H} {w : H}
    (hw : w ∈ Function.fixedPoints Ψ) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) (D : H → H) (s : ℝ) :
    disturbedFxTTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ D s w = D w := by
  classical
  simp [disturbedFxTTVCNDM_apply, hw]

/-- Off `Function.fixedPoints Ψ`, `disturbedFxTTVCNDM` expands without the branch. -/
theorem disturbedFxTTVCNDM_apply_of_not_mem_fixedPoints {Ψ : H → H} {w : H}
    (hw : w ∉ Function.fixedPoints Ψ) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) (D : H → H) (s : ℝ) :
    disturbedFxTTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ D s w =
      -(φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂)) • (w - Ψ w) + D w := by
  classical
  simp [disturbedFxTTVCNDM_apply, hw]

/-- Setting `D = 0` recovers the undisturbed fixed-time neurodynamic vector field. -/
theorem disturbedFxTTVCNDM_zero (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) (s : ℝ) (w : H) :
    disturbedFxTTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ 0 s w = by
      classical
      exact -(if w ∈ Function.fixedPoints Ψ then 0
        else φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂)) • (w - Ψ w) := by
  classical
  simp [disturbedFxTTVCNDM_apply]

end DisturbedModel

section DisturbanceBound

variable {H : Type*} [NormedAddCommGroup H]

/-- Linear relative disturbance bound (`\label{assINDIs}`): `0 < δ`, `D wStar = 0`, and
`‖D w‖ < δ * ‖w - wStar‖` for all `w ≠ wStar`. -/
@[expose] def IsDisturbanceBounded (D : H → H) (wStar : H) (δ : ℝ) : Prop :=
  0 < δ ∧ D wStar = 0 ∧ ∀ w : H, w ≠ wStar → ‖D w‖ < δ * ‖w - wStar‖

/-- Definitional unfolding of `IsDisturbanceBounded`. -/
theorem isDisturbanceBounded_def (D : H → H) (wStar : H) (δ : ℝ) :
    IsDisturbanceBounded D wStar δ =
      (0 < δ ∧ D wStar = 0 ∧ ∀ w : H, w ≠ wStar → ‖D w‖ < δ * ‖w - wStar‖) :=
  rfl

/-- Equivalence characterization of `IsDisturbanceBounded`. -/
@[simp, grind =] theorem isDisturbanceBounded_iff (D : H → H) (wStar : H) (δ : ℝ) :
    IsDisturbanceBounded D wStar δ ↔
      0 < δ ∧ D wStar = 0 ∧ ∀ w : H, w ≠ wStar → ‖D w‖ < δ * ‖w - wStar‖ :=
  Iff.rfl

/-- Positivity `0 < δ` under `IsDisturbanceBounded`. -/
theorem IsDisturbanceBounded.pos {D : H → H} {wStar : H} {δ : ℝ}
    (hD : IsDisturbanceBounded D wStar δ) : 0 < δ := hD.1

/-- Equilibrium preservation `D wStar = 0` under `IsDisturbanceBounded`. -/
theorem IsDisturbanceBounded.apply_eq_zero {D : H → H} {wStar : H} {δ : ℝ}
    (hD : IsDisturbanceBounded D wStar δ) : D wStar = 0 := hD.2.1

/-- Strict norm bound `‖D w‖ < δ * ‖w - wStar‖` for `w ≠ wStar`. -/
theorem IsDisturbanceBounded.norm_lt {D : H → H} {wStar : H} {δ : ℝ}
    (hD : IsDisturbanceBounded D wStar δ) {w : H} (hw : w ≠ wStar) :
    ‖D w‖ < δ * ‖w - wStar‖ := hD.2.2 w hw

/-- Non-strict norm bound `‖D w‖ ≤ δ * ‖w - wStar‖` for every `w : H`. -/
theorem IsDisturbanceBounded.norm_le {D : H → H} {wStar : H} {δ : ℝ}
    (hD : IsDisturbanceBounded D wStar δ) (w : H) :
    ‖D w‖ ≤ δ * ‖w - wStar‖ := by
  rcases eq_or_ne w wStar with rfl | hne
  · simp [hD.apply_eq_zero]
  · exact (hD.norm_lt hne).le

end DisturbanceBound

/-! ### 2. Section 4 Erratum Counterexample: Necessity of `δ ≤ q` and Effective Gains -/

section Section4Counterexample

private noncomputable def cexOpP : ℝ → Set ℝ := MonotoneOperator.ofFun fun _ : ℝ ↦ 0

private noncomputable def cexOpQ (w : ℝ) : ℝ := (1 / 2) * w

private lemma cex_isStandingAssumption :
    IsStandingAssumption cexOpP cexOpQ 0 (1 / 2) (1 / 2) 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · simpa [cexOpP] using isMaximalPiMonotone_smul_id (H := ℝ) 0
  · intro w y
    dsimp only [cexOpQ]
    rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    nlinarith [sq_abs (w - y)]
  · intro w₁ w₂
    dsimp only [cexOpQ]
    rw [show (1 / 2) * w₁ - (1 / 2) * w₂ = (1 / 2) * (w₁ - w₂) by ring, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

private lemma cex_fbOp_apply (w : ℝ) : fbOp cexOpP cexOpQ 1 w = (1 / 2) * w := by
  have h0 : cexOpP = MonotoneOperator.ofFun fun z : ℝ ↦ (0 : ℝ) • z := by
    ext x u; simp [cexOpP]
  rw [fbOp_apply, h0, resolventOp_smul_id zero_lt_one (by norm_num)]
  dsimp only [cexOpQ]
  norm_num; ring

private lemma cex_uniqueInclusionSolution :
    uniqueInclusionSolution cex_isStandingAssumption = 0 := by
  symm
  refine uniqueInclusionSolution_eq cex_isStandingAssumption ?_
  rw [isInclusionSolution_iff_neg_mem, cexOpP, MonotoneOperator.mem_ofFun_iff]
  simp [cexOpQ]

private lemma cex_disturbanceBounded :
    IsDisturbanceBounded (fun w : ℝ ↦ (7 / 8) * w) 0 1 := by
  refine ⟨zero_lt_one, by norm_num, fun w hw ↦ ?_⟩
  have h78 : |(7 : ℝ) / 8| = 7 / 8 := abs_of_pos (by norm_num)
  simp only [sub_zero, one_mul, Real.norm_eq_abs, abs_mul, h78]
  linarith [abs_pos.mpr hw]

private lemma cex_rhs_formula {w : ℝ} (hw : 0 < w) :
    disturbedFxTTVCNDM (fbOp cexOpP cexOpQ 1) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 2) (1 / 2) 2
      (fun x : ℝ ↦ (7 / 8) * x) 0 w =
      -(1 / 4) * ((1 / 2) * w) ^ ((1 : ℝ) / 2) - (1 / 2) * ((1 / 2) * w) ^ (2 : ℝ) +
        (7 / 8) * w := by
  have hfix : w ∉ Function.fixedPoints (fbOp cexOpP cexOpQ 1) := by
    rw [Function.mem_fixedPoints_iff, cex_fbOp_apply]; linarith
  have hsub : w - fbOp cexOpP cexOpQ 1 w = (1 / 2) * w := by rw [cex_fbOp_apply]; ring
  have hnorm : ‖(1 / 2 : ℝ) * w‖ = (1 / 2) * w := by
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [disturbedFxTTVCNDM_apply_of_not_mem_fixedPoints hfix, hsub, hnorm, smul_eq_mul]
  set u : ℝ := (1 / 2) * w
  have hu : 0 < u := by dsimp only [u]; linarith
  change -(1 / 4 / u ^ (1 - (1 : ℝ) / 2) + 1 / 2 / u ^ (1 - (2 : ℝ))) * u + (7 / 8) * w =
    -(1 / 4) * u ^ ((1 : ℝ) / 2) - (1 / 2) * u ^ (2 : ℝ) + (7 / 8) * w
  have h1 : u ^ (1 - (1 : ℝ) / 2) = u ^ ((1 : ℝ) / 2) := by congr 1; norm_num
  have h2 : u ^ (1 - (2 : ℝ)) = u⁻¹ := by
    rw [show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg hu.le, Real.rpow_one]
  have h3 : u / u ^ ((1 : ℝ) / 2) = u ^ ((1 : ℝ) / 2) := by
    calc u / u ^ ((1 : ℝ) / 2) = u ^ (1 : ℝ) / u ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = u ^ ((1 : ℝ) - 1 / 2) := (Real.rpow_sub hu _ _).symm
      _ = u ^ ((1 : ℝ) / 2) := by congr 1
  rw [h1, h2, div_inv_eq_mul, Real.rpow_two]
  linear_combination -(1 / 4) * h3

private lemma cex_exists_nonzero_equilibrium :
    ∃ wEq : ℝ, 1 / 4 ≤ wEq ∧ wEq ≤ 10 ∧ wEq ≠ 0 ∧
      ∀ s : ℝ, disturbedFxTTVCNDM (fbOp cexOpP cexOpQ 1) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 2)
        (1 / 2) 2 (fun x : ℝ ↦ (7 / 8) * x) s wEq = 0 := by
  let g : ℝ → ℝ := fun w ↦
    -(1 / 4) * ((1 / 2) * w) ^ ((1 : ℝ) / 2) - (1 / 2) * ((1 / 2) * w) ^ (2 : ℝ) + (7 / 8) * w
  have hhalf : ContinuousOn (fun w : ℝ ↦ (1 / 2) * w) (Set.Icc (1 / 4) 10) :=
    continuousOn_const.mul continuousOn_id
  have hg_cont : ContinuousOn g (Set.Icc (1 / 4) 10) :=
    ((continuousOn_const.mul
      (hhalf.rpow_const fun _ hw ↦ Or.inl (by linarith [hw.1]))).sub
      (continuousOn_const.mul
        (hhalf.rpow_const fun _ hw ↦ Or.inl (by linarith [hw.1])))).add
      (continuousOn_const.mul continuousOn_id)
  have hg_left : 0 ≤ g (1 / 4) := by
    dsimp only [g]
    have hmul : (1 / 2 : ℝ) * (1 / 4) = 1 / 8 := by norm_num
    have hsqrt_le : ((1 / 2 : ℝ) * (1 / 4)) ^ ((1 : ℝ) / 2) ≤ 1 / 2 := by
      rw [hmul, ← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
      norm_num
    rw [Real.rpow_two]
    nlinarith
  have hg_right : g 10 ≤ 0 := by
    dsimp only [g]
    have hsqrt_nn : 0 ≤ ((1 / 2) * (10 : ℝ)) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    rw [Real.rpow_two]
    nlinarith
  obtain ⟨wEq, hw_mem, hw_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 10) hg_cont ⟨hg_right, hg_left⟩
  have hw_pos : 0 < wEq := by linarith [hw_mem.1]
  refine ⟨wEq, hw_mem.1, hw_mem.2, hw_pos.ne', fun s ↦ ?_⟩
  have h0 := cex_rhs_formula hw_pos
  have heq_s : disturbedFxTTVCNDM (fbOp cexOpP cexOpQ 1) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 2)
      (1 / 2) 2 (fun x : ℝ ↦ (7 / 8) * x) s wEq =
    disturbedFxTTVCNDM (fbOp cexOpP cexOpQ 1) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 2)
      (1 / 2) 2 (fun x : ℝ ↦ (7 / 8) * x) 0 wEq := rfl
  rw [heq_s, h0]
  exact hw_zero

/-- **Genuine-carrier counterexample to Section 4 Theorem 3 without `δ ≤ q` and effective gains**:
on `H = ℝ` with `P = 0`, `Q(w) = w / 2`, `μ = 1` (so `Ψ(w) = w / 2` and `w* = 0`), `ℵ = 1 / 2`,
`lam₁ = 1 / 2`, `lam₂ = 2`, `δ = 1`, `q = 1 / 16 > 0`, `D(w) = (7 / 8) w`, `φ₁(s) = 1 / 4`, and
`φ₂(s) = 1 / 2`, every inequality in Theorem 3 (`main.tex` Section 4) holds, yet there exists a
nonzero equilibrium `wEq ∈ [1 / 4, 10]` whose constant forward trajectory never converges to `0`,
so `IsFixedTimeStableAt` fails. -/
theorem exists_counterexample_unadjusted_disturbed_reachability :
    ∃ (P : ℝ → Set ℝ) (Q : ℝ → ℝ) (piP piQ ξ μ ℵ lam₁ lam₂ δ q : ℝ)
      (D : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) (h : IsStandingAssumption P Q piP piQ ξ μ),
      IsDisturbanceBounded D (uniqueInclusionSolution h) δ ∧
      ℵ ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ w₁ w₂ : ℝ, ‖fbOp P Q μ w₁ - fbOp P Q μ w₂‖ ≤ ℵ * ‖w₁ - w₂‖) ∧
      0 < lam₁ ∧ lam₁ < 1 ∧ 1 < lam₂ ∧ 0 < q ∧
      let c₁ := (1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)
      let c₂ := (1 - ℵ) ^ lam₂
      let ϑ₁ := (1 + lam₁) / 2
      let ϑ₂ := (1 + lam₂) / 2
      let m₁ := (2 : ℝ) ^ ϑ₁ * c₁
      let m₂ := (2 : ℝ) ^ ϑ₂ * c₂
      (∀ s ≥ (0 : ℝ), q < min (c₁ * φ₁ s) (c₂ * φ₂ s)) ∧
      (ENNReal.ofReal (1 / (m₂ * (ϑ₂ - 1))) < ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (φ₂ x)) ∧
      (ENNReal.ofReal
        (gainPrimitive (fun x ↦ c₁ * φ₁ x - δ) 0
            (gainPrimitiveInv (fun x ↦ c₂ * φ₂ x - δ) 0 (1 / (m₂ * (ϑ₂ - 1)))) +
          1 / (m₁ * (1 - ϑ₁))) <
        ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (φ₁ x)) ∧
      (∃ (w₀ : ℝ) (w : ℝ → ℝ), w₀ ≠ uniqueInclusionSolution h ∧
        IsForwardTrajectory (disturbedFxTTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂ D) 0 w₀ w ∧
        ∀ s ≥ (0 : ℝ), w s ≠ uniqueInclusionSolution h) ∧
      ¬ IsFixedTimeStableAt (disturbedFxTTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂ D) 0
        (uniqueInclusionSolution h) := by
  refine ⟨cexOpP, cexOpQ, 0, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2, 2, 1, 1 / 16,
    fun w ↦ (7 / 8) * w, fun _ ↦ 1 / 4, fun _ ↦ 1 / 2, cex_isStandingAssumption, ?_,
    ⟨by norm_num, by norm_num⟩, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [cex_uniqueInclusionSolution]; exact cex_disturbanceBounded
  · intro w₁ w₂
    rw [cex_fbOp_apply, cex_fbOp_apply,
      show (1 / 2) * w₁ - (1 / 2) * w₂ = (1 / 2) * (w₁ - w₂) by ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · dsimp only
    have hc₁_gt : 1 / 4 < (1 - (1 : ℝ) / 2) / (1 + 1 / 2) ^ (1 - (1 : ℝ) / 2) := by
      have hpow_lt : (1 + (1 : ℝ) / 2) ^ (1 - (1 : ℝ) / 2) < 2 := by
        rw [show (1 + (1 : ℝ) / 2) = 3 / 2 by norm_num, show (1 - (1 : ℝ) / 2) = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
        norm_num
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      nlinarith
    have hc₂_eq : ((1 - (1 : ℝ) / 2) ^ (2 : ℝ)) = 1 / 4 := by
      rw [show (1 - (1 : ℝ) / 2) = 1 / 2 by norm_num, Real.rpow_two]; norm_num
    obtain ⟨wEq, _, _, hw_ne, hw_eq⟩ := cex_exists_nonzero_equilibrium
    refine ⟨fun _ _ ↦ lt_min (by linarith) (by rw [hc₂_eq]; norm_num), ?_, ?_, ?_, ?_⟩
    · rw [lintegral_const_gain (by norm_num : (0 : ℝ) < 1 / 2)]; exact ENNReal.ofReal_lt_top
    · rw [lintegral_const_gain (by norm_num : (0 : ℝ) < 1 / 4)]; exact ENNReal.ofReal_lt_top
    · refine ⟨wEq, fun _ ↦ wEq, ?_, ?_, fun s _ ↦ ?_⟩
      · rw [cex_uniqueInclusionSolution]; exact hw_ne
      · exact isForwardTrajectory_const_of_isEquilibriumOn fun s _ ↦ hw_eq s
      · rw [cex_uniqueInclusionSolution]; exact hw_ne
    · intro hstab
      rw [cex_uniqueInclusionSolution] at hstab
      rcases hstab.2 with ⟨T, _, _, _, hsettle⟩
      have htraj := isForwardTrajectory_const_of_isEquilibriumOn (vf :=
        disturbedFxTTVCNDM (fbOp cexOpP cexOpQ 1) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 2) (1 / 2) 2
          (fun x : ℝ ↦ (7 / 8) * x)) (s₀ := 0) fun s _ ↦ hw_eq s
      have heq0 := hsettle wEq (fun _ ↦ wEq) hw_ne htraj (max (T wEq) 0) (le_max_left _ _)
      exact hw_ne heq0

end Section4Counterexample

/-! ### 3. Repaired Section 4 Theorem 3: Fixed-Time Stability under Bounded Disturbances -/

section RepairedTheorem3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma disturbed_dissipation_bound {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) {D : H → H} {δ : ℝ}
    (hD : IsDisturbanceBounded D (uniqueInclusionSolution h) δ)
    {ℵ lam₁ lam₂ : ℝ} (hℵ : ℵ ∈ Set.Ioo (0 : ℝ) 1)
    (hΨ_lip : ∀ w₁ w₂ : H, ‖fbOp P Q μ w₁ - fbOp P Q μ w₂‖ ≤ ℵ * ‖w₁ - w₂‖)
    (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < 1) (hlam₂_gt : 1 < lam₂)
    {φ₁ φ₂ : ℝ → ℝ} {s₀ s : ℝ} (hs : s₀ < s)
    (hφ₁_eff : ∀ t ≥ s₀, 0 < (1 - ℵ) / (1 + ℵ) ^ (1 - lam₁) * φ₁ t - δ)
    (hφ₂_eff : ∀ t ≥ s₀, 0 < (1 - ℵ) ^ lam₂ * φ₂ t - δ)
    {w : H} (hw_ne : w ≠ uniqueInclusionSolution h) :
    ⟪w - uniqueInclusionSolution h,
      disturbedFxTTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂ D s w⟫_ℝ ≤
      -(2 : ℝ) ^ ((1 + lam₁) / 2) * ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁) * φ₁ s - δ) *
          (‖w - uniqueInclusionSolution h‖ ^ 2 / 2) ^ ((1 + lam₁) / 2) -
        (2 : ℝ) ^ ((1 + lam₂) / 2) * ((1 - ℵ) ^ lam₂ * φ₂ s - δ) *
          (‖w - uniqueInclusionSolution h‖ ^ 2 / 2) ^ ((1 + lam₂) / 2) := by
  set wStar := uniqueInclusionSolution h
  set Ψ := fbOp P Q μ
  set r := ‖w - wStar‖
  have hr_pos : 0 < r := norm_sub_pos_iff.mpr hw_ne
  have h1mℵ_pos : 0 < 1 - ℵ := sub_pos.mpr hℵ.2
  have h1pℵ_pos : 0 < 1 + ℵ := by linarith [hℵ.1]
  set c₁ := (1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)
  set c₂ := (1 - ℵ) ^ lam₂
  have hc₁_pos : 0 < c₁ := div_pos h1mℵ_pos (Real.rpow_pos_of_pos h1pℵ_pos _)
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos h1mℵ_pos _
  have hφ₁_pos : 0 < φ₁ s := by
    have := hφ₁_eff s hs.le; nlinarith [hD.pos]
  have hφ₂_pos : 0 < φ₂ s := by
    have := hφ₂_eff s hs.le; nlinarith [hD.pos]
  have hnot_fix : w ∉ Function.fixedPoints Ψ := fun hfix ↦
    hw_ne ((mem_fixedPoints_fbOp_iff_eq_uniqueInclusionSolution h).mp hfix)
  obtain ⟨_, hcoerc, ⟨hres_lo, hres_hi⟩, _⟩ :=
    fixedPoint_residual_bounds_of_norm_sub_le hΨ_lip (fbOp_uniqueInclusionSolution h) w
  have hres_pos : 0 < ‖w - Ψ w‖ := lt_of_lt_of_le (mul_pos h1mℵ_pos hr_pos) hres_lo
  have hpow₁_le : ‖w - Ψ w‖ ^ (1 - lam₁) ≤ (1 + ℵ) ^ (1 - lam₁) * r ^ (1 - lam₁) := by
    rw [← Real.mul_rpow h1pℵ_pos.le hr_pos.le]
    exact Real.rpow_le_rpow hres_pos.le hres_hi (sub_nonneg.mpr hlam₁_lt.le)
  have hpow₂_le : ‖w - Ψ w‖ ^ (1 - lam₂) ≤ (1 - ℵ) ^ (1 - lam₂) * r ^ (1 - lam₂) := by
    rw [← Real.mul_rpow h1mℵ_pos.le hr_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos h1mℵ_pos hr_pos) hres_lo (sub_nonpos.mpr hlam₂_gt.le)
  have hterm₁_ge : φ₁ s / ((1 + ℵ) ^ (1 - lam₁) * r ^ (1 - lam₁)) ≤ φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) :=
    div_le_div_of_nonneg_left hφ₁_pos.le (Real.rpow_pos_of_pos hres_pos _) hpow₁_le
  have hterm₂_ge : φ₂ s / ((1 - ℵ) ^ (1 - lam₂) * r ^ (1 - lam₂)) ≤ φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂) :=
    div_le_div_of_nonneg_left hφ₂_pos.le (Real.rpow_pos_of_pos hres_pos _) hpow₂_le
  have hcoeff_nn : 0 ≤ φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂) :=
    add_nonneg (div_nonneg hφ₁_pos.le (Real.rpow_nonneg hres_pos.le _))
      (div_nonneg hφ₂_pos.le (Real.rpow_nonneg hres_pos.le _))
  have hinner_prod :
      (φ₁ s / ((1 + ℵ) ^ (1 - lam₁) * r ^ (1 - lam₁)) +
        φ₂ s / ((1 - ℵ) ^ (1 - lam₂) * r ^ (1 - lam₂))) * ((1 - ℵ) * r ^ 2) =
      c₁ * φ₁ s * r ^ (1 + lam₁) + c₂ * φ₂ s * r ^ (1 + lam₂) := by
    have hr1 : r ^ 2 / r ^ (1 - lam₁) = r ^ (1 + lam₁) := by
      rw [← Real.rpow_two r, ← Real.rpow_sub hr_pos]; congr 1; ring
    have hr2 : r ^ 2 / r ^ (1 - lam₂) = r ^ (1 + lam₂) := by
      rw [← Real.rpow_two r, ← Real.rpow_sub hr_pos]; congr 1; ring
    have hc2_div : (1 - ℵ) / (1 - ℵ) ^ (1 - lam₂) = c₂ := by
      calc (1 - ℵ) / (1 - ℵ) ^ (1 - lam₂)
          = (1 - ℵ) ^ (1 : ℝ) / (1 - ℵ) ^ (1 - lam₂) := by rw [Real.rpow_one]
        _ = (1 - ℵ) ^ (1 - (1 - lam₂)) := (Real.rpow_sub h1mℵ_pos _ _).symm
        _ = c₂ := by dsimp only [c₂]; congr 1; ring
    calc (φ₁ s / ((1 + ℵ) ^ (1 - lam₁) * r ^ (1 - lam₁)) +
            φ₂ s / ((1 - ℵ) ^ (1 - lam₂) * r ^ (1 - lam₂))) * ((1 - ℵ) * r ^ 2)
        = ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)) * φ₁ s * (r ^ 2 / r ^ (1 - lam₁)) +
            ((1 - ℵ) / (1 - ℵ) ^ (1 - lam₂)) * φ₂ s * (r ^ 2 / r ^ (1 - lam₂)) := by ring
      _ = c₁ * φ₁ s * r ^ (1 + lam₁) + c₂ * φ₂ s * r ^ (1 + lam₂) := by rw [hr1, hr2, hc2_div]
  have hD_inner : ⟪w - wStar, D w⟫_ℝ ≤ δ * r ^ 2 := by
    calc ⟪w - wStar, D w⟫_ℝ ≤ r * ‖D w‖ := real_inner_le_norm _ _
      _ ≤ r * (δ * r) := mul_le_mul_of_nonneg_left (hD.norm_le w) hr_pos.le
      _ = δ * r ^ 2 := by ring
  have hquad_bound :
      ⟪w - wStar, disturbedFxTTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ D s w⟫_ℝ ≤
        -c₁ * φ₁ s * r ^ (1 + lam₁) - c₂ * φ₂ s * r ^ (1 + lam₂) + δ * r ^ 2 := by
    rw [disturbedFxTTVCNDM_apply_of_not_mem_fixedPoints hnot_fix, inner_add_right,
      real_inner_smul_right, real_inner_comm (w - Ψ w) (w - wStar)]
    have h1 := mul_le_mul_of_nonneg_left hcoerc hcoeff_nn
    have h2 := mul_le_mul_of_nonneg_right (add_le_add hterm₁_ge hterm₂_ge)
      (mul_nonneg h1mℵ_pos.le (sq_nonneg r))
    linarith [hinner_prod, hD_inner]
  have hcase_bound :
      -c₁ * φ₁ s * r ^ (1 + lam₁) - c₂ * φ₂ s * r ^ (1 + lam₂) + δ * r ^ 2 ≤
        -(c₁ * φ₁ s - δ) * r ^ (1 + lam₁) - (c₂ * φ₂ s - δ) * r ^ (1 + lam₂) := by
    rcases le_or_gt r 1 with hr_le | hr_gt
    · have hr2_le : r ^ (2 : ℝ) ≤ r ^ (1 + lam₁) :=
        Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le (by linarith)
      rw [Real.rpow_two] at hr2_le
      have hδ1 : δ * r ^ 2 ≤ δ * r ^ (1 + lam₁) := mul_le_mul_of_nonneg_left hr2_le hD.pos.le
      have hδ2 : 0 ≤ δ * r ^ (1 + lam₂) := mul_nonneg hD.pos.le (Real.rpow_nonneg hr_pos.le _)
      linarith
    · have hr2_le : r ^ (2 : ℝ) ≤ r ^ (1 + lam₂) :=
        Real.rpow_le_rpow_of_exponent_le hr_gt.le (by linarith)
      rw [Real.rpow_two] at hr2_le
      have hδ2 : δ * r ^ 2 ≤ δ * r ^ (1 + lam₂) := mul_le_mul_of_nonneg_left hr2_le hD.pos.le
      have hδ1 : 0 ≤ δ * r ^ (1 + lam₁) := mul_nonneg hD.pos.le (Real.rpow_nonneg hr_pos.le _)
      linarith
  have hhalf_pos : 0 ≤ r ^ 2 / 2 := by positivity
  have hrpow_id₁ :
      r ^ (1 + lam₁) = (2 : ℝ) ^ ((1 + lam₁) / 2) * (r ^ 2 / 2) ^ ((1 + lam₁) / 2) := by
    rw [← Real.mul_rpow (by norm_num) hhalf_pos,
      show (2 : ℝ) * (r ^ 2 / 2) = r ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
      ← Real.rpow_mul hr_pos.le]
    congr 1; ring
  have hrpow_id₂ :
      r ^ (1 + lam₂) = (2 : ℝ) ^ ((1 + lam₂) / 2) * (r ^ 2 / 2) ^ ((1 + lam₂) / 2) := by
    rw [← Real.mul_rpow (by norm_num) hhalf_pos,
      show (2 : ℝ) * (r ^ 2 / 2) = r ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
      ← Real.rpow_mul hr_pos.le]
    congr 1; ring
  have h1_pos := hφ₁_eff s hs.le
  have h2_pos := hφ₂_eff s hs.le
  calc ⟪w - wStar, disturbedFxTTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ D s w⟫_ℝ
      ≤ -(c₁ * φ₁ s - δ) * r ^ (1 + lam₁) - (c₂ * φ₂ s - δ) * r ^ (1 + lam₂) :=
        hquad_bound.trans hcase_bound
    _ = -(2 : ℝ) ^ ((1 + lam₁) / 2) * (c₁ * φ₁ s - δ) * (r ^ 2 / 2) ^ ((1 + lam₁) / 2) -
          (2 : ℝ) ^ ((1 + lam₂) / 2) * (c₂ * φ₂ s - δ) * (r ^ 2 / 2) ^ ((1 + lam₂) / 2) := by
        rw [hrpow_id₁, hrpow_id₂]; ring

/-- **Repaired Section 4 Theorem 3**: under `IsStandingAssumption P Q piP piQ ξ μ` and
`IsDisturbanceBounded D (uniqueInclusionSolution h) δ`, if the disturbance-adjusted effective gains
`φ₁_eff(s) = ((1 - ℵ) / (1 + ℵ)^(1 - lam₁)) * φ₁(s) - δ` and
`φ₂_eff(s) = (1 - ℵ)^lam₂ * φ₂(s) - δ` are continuous and strictly positive on `[s₀, +∞)` and
satisfy the improper-integral reachability conditions with weights `m₁ = 2 ^ ((1 + lam₁) / 2)` and
`m₂ = 2 ^ ((1 + lam₂) / 2)`, then `disturbedFxTTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂ D` is
fixed-time stable at `uniqueInclusionSolution h` with explicit settling bound
`lyapunovSettlingBound φ₁_eff φ₂_eff s₀ m₁ m₂ ϑ₁ ϑ₂`. -/
theorem disturbedFxTTVCNDM_fixedTimeStable {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) {D : H → H} {δ : ℝ}
    (hD : IsDisturbanceBounded D (uniqueInclusionSolution h) δ)
    {ℵ lam₁ lam₂ s₀ : ℝ} (hℵ : ℵ ∈ Set.Ioo (0 : ℝ) 1)
    (hΨ_lip : ∀ w₁ w₂ : H, ‖fbOp P Q μ w₁ - fbOp P Q μ w₂‖ ≤ ℵ * ‖w₁ - w₂‖)
    (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < 1) (hlam₂_gt : 1 < lam₂)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_cont : ContinuousOn φ₁ (Set.Ici s₀))
    (hφ₂_cont : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_eff_pos : ∀ s ≥ s₀, 0 < (1 - ℵ) / (1 + ℵ) ^ (1 - lam₁) * φ₁ s - δ)
    (hφ₂_eff_pos : ∀ s ≥ s₀, 0 < (1 - ℵ) ^ lam₂ * φ₂ s - δ)
    (hint₂ :
      let φ₂_eff := fun s ↦ (1 - ℵ) ^ lam₂ * φ₂ s - δ
      let ϑ₂ := (1 + lam₂) / 2
      let m₂ := (2 : ℝ) ^ ϑ₂
      ENNReal.ofReal (1 / (m₂ * (ϑ₂ - 1))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₂_eff x))
    (hint₁ :
      let φ₁_eff := fun s ↦ (1 - ℵ) / (1 + ℵ) ^ (1 - lam₁) * φ₁ s - δ
      let φ₂_eff := fun s ↦ (1 - ℵ) ^ lam₂ * φ₂ s - δ
      let ϑ₁ := (1 + lam₁) / 2
      let ϑ₂ := (1 + lam₂) / 2
      let m₁ := (2 : ℝ) ^ ϑ₁
      let m₂ := (2 : ℝ) ^ ϑ₂
      ENNReal.ofReal
        (gainPrimitive φ₁_eff s₀ (gainPrimitiveInv φ₂_eff s₀ (1 / (m₂ * (ϑ₂ - 1)))) +
          1 / (m₁ * (1 - ϑ₁))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₁_eff x)) :
    let φ₁_eff := fun s ↦ (1 - ℵ) / (1 + ℵ) ^ (1 - lam₁) * φ₁ s - δ
    let φ₂_eff := fun s ↦ (1 - ℵ) ^ lam₂ * φ₂ s - δ
    let ϑ₁ := (1 + lam₁) / 2
    let ϑ₂ := (1 + lam₂) / 2
    let m₁ := (2 : ℝ) ^ ϑ₁
    let m₂ := (2 : ℝ) ^ ϑ₂
    IsFixedTimeStableAt (disturbedFxTTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂ D) s₀
        (uniqueInclusionSolution h) ∧
      ∀ (w₀ : H) (w : ℝ → H),
        IsForwardTrajectory (disturbedFxTTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂ D) s₀ w₀ w →
          ∀ s ≥ lyapunovSettlingBound φ₁_eff φ₂_eff s₀ m₁ m₂ ϑ₁ ϑ₂,
            w s = uniqueInclusionSolution h := by
  dsimp only
  set φ₁_eff := fun s ↦ (1 - ℵ) / (1 + ℵ) ^ (1 - lam₁) * φ₁ s - δ
  set φ₂_eff := fun s ↦ (1 - ℵ) ^ lam₂ * φ₂ s - δ
  set ϑ₁ := (1 + lam₁) / 2
  set ϑ₂ := (1 + lam₂) / 2
  set m₁ := (2 : ℝ) ^ ϑ₁
  set m₂ := (2 : ℝ) ^ ϑ₂
  have heq : IsEquilibriumAfter (disturbedFxTTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂ D) s₀
      (uniqueInclusionSolution h) := fun s _ ↦ by
    rw [disturbedFxTTVCNDM_apply_of_mem_fixedPoints (fbOp_uniqueInclusionSolution h),
      hD.apply_eq_zero]
  exact isFixedTimeStableAt_of_half_norm_sq_odi heq
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (by dsimp only [ϑ₁]; linarith) (by dsimp only [ϑ₂]; linarith)
    ((continuousOn_const.mul hφ₁_cont).sub continuousOn_const)
    ((continuousOn_const.mul hφ₂_cont).sub continuousOn_const)
    hφ₁_eff_pos hφ₂_eff_pos hint₂ hint₁
    fun _ w _ s hs hw_ne ↦ disturbed_dissipation_bound h hD hℵ hΨ_lip hlam₁_pos hlam₁_lt hlam₂_gt
      hs hφ₁_eff_pos hφ₂_eff_pos hw_ne

/-- Sufficient positivity of the effective gains from the corrected threshold condition
`q < min (c₁ * φ₁ s) (c₂ * φ₂ s)` with `δ ≤ q`. -/
theorem effective_gains_pos_of_min_gt {c₁ c₂ δ q s₀ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hδq : δ ≤ q) (hmin : ∀ s ≥ s₀, q < min (c₁ * φ₁ s) (c₂ * φ₂ s)) :
    (∀ s ≥ s₀, 0 < c₁ * φ₁ s - δ) ∧ (∀ s ≥ s₀, 0 < c₂ * φ₂ s - δ) :=
  ⟨fun s hs ↦ by linarith [(lt_min_iff.mp (hmin s hs)).1],
   fun s hs ↦ by linarith [(lt_min_iff.mp (hmin s hs)).2]⟩

end RepairedTheorem3

/-! ### 4. Section 5 Example 1: Quadratic / Monotone Inclusion on `EuclideanSpace ℝ (Fin 8)` -/

section Section5Example1

/-- Set-valued operator `P₁(w) = {2 • w}` in Section 5 Example 1 (`\label{ICFxTsec5}`). -/
@[expose] def ex1OpP (n : ℕ) : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
  MonotoneOperator.ofFun fun w ↦ (2 : ℝ) • w

/-- Definitional unfolding of `ex1OpP`. -/
theorem ex1OpP_def (n : ℕ) :
    ex1OpP n = MonotoneOperator.ofFun fun w : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • w :=
  rfl

/-- Membership characterization for `ex1OpP`. -/
@[simp, grind =] theorem mem_ex1OpP_iff {n : ℕ} {w u : EuclideanSpace ℝ (Fin n)} :
    u ∈ ex1OpP n w ↔ u = (2 : ℝ) • w :=
  MonotoneOperator.mem_ofFun_iff

/-- `ex1OpP n` is maximal `2`-monotone on `EuclideanSpace ℝ (Fin n)`. -/
theorem ex1OpP_isMaximalPiMonotone (n : ℕ) : IsMaximalPiMonotone 2 (ex1OpP n) :=
  isMaximalPiMonotone_smul_id 2

/-- Single-valued operator `Q₁(w) = Mᵀ M w` in Section 5 Example 1 (`\label{ICFxTsec5}`). -/
@[expose] noncomputable def ex1OpQ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (Mᵀ * M) w

/-- Definitional unfolding of `ex1OpQ`. -/
theorem ex1OpQ_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ex1OpQ M = fun w ↦ Matrix.toEuclideanLin (Mᵀ * M) w :=
  rfl

/-- Pointwise evaluation formula for `ex1OpQ`. -/
@[simp, grind =] theorem ex1OpQ_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ex1OpQ M w = Matrix.toEuclideanLin (Mᵀ * M) w :=
  rfl

/-- `ex1OpQ M` is `0`-monotone (`⟪w - y, Mᵀ M (w - y)⟫ = ‖M (w - y)‖^2 ≥ 0`). -/
theorem ex1OpQ_isSinglePiMonotone {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsSinglePiMonotone 0 (ex1OpQ M) := by
  intro w y
  have hlin : ex1OpQ M w - ex1OpQ M y =
      (LinearMap.adjoint (Matrix.toEuclideanLin M)) (Matrix.toEuclideanLin M (w - y)) := by
    rw [ex1OpQ_apply, ex1OpQ_apply, ← map_sub,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
      LinearMap.comp_apply,
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hlin, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, zero_mul]
  exact sq_nonneg _

/-- `ex1OpQ M` is Lipschitz with constant
`‖(Matrix.toEuclideanLin (Mᵀ * M)).toContinuousLinearMap‖`. -/
theorem ex1OpQ_lipschitz {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    ‖ex1OpQ M w₁ - ex1OpQ M w₂‖ ≤
      ‖(Matrix.toEuclideanLin (Mᵀ * M)).toContinuousLinearMap‖ * ‖w₁ - w₂‖ := by
  rw [ex1OpQ_apply, ex1OpQ_apply, ← map_sub]
  exact ((Matrix.toEuclideanLin (Mᵀ * M)).toContinuousLinearMap).le_opNorm (w₁ - w₂)

/-- Explicit resolvent formula `R_{μ P₁}(w) = (1 + 2 μ)⁻¹ • w` (`main.tex` Section 5). -/
theorem ex1_resolventOp_eq {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (w : EuclideanSpace ℝ (Fin n)) :
    resolventOp (ex1OpP n) μ w = (1 + 2 * μ)⁻¹ • w := by
  rw [ex1OpP_def, resolventOp_smul_id hμ (by linarith), mul_comm μ 2]

/-- Explicit forward-backward operator `Ψ(w) = (1 + 2 μ)⁻¹ • (w - μ • Mᵀ M w)` (`main.tex`
Section 5). -/
theorem ex1_fbOp_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {μ : ℝ} (hμ : 0 < μ)
    (w : EuclideanSpace ℝ (Fin n)) :
    fbOp (ex1OpP n) (ex1OpQ M) μ w = (1 + 2 * μ)⁻¹ • (w - μ • ex1OpQ M w) := by
  rw [fbOp_apply, ex1_resolventOp_eq hμ]

/-- `IsStandingAssumption` for Example 1 whenever `μ > 0` and `μ * ξ^2 < 4`. -/
theorem ex1_isStandingAssumption {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hquad : μ * ‖(Matrix.toEuclideanLin (Mᵀ * M)).toContinuousLinearMap‖ ^ 2 < 4) :
    IsStandingAssumption (ex1OpP n) (ex1OpQ M) 2 0
      ‖(Matrix.toEuclideanLin (Mᵀ * M)).toContinuousLinearMap‖ μ :=
  ⟨norm_nonneg _, hμ, ex1OpP_isMaximalPiMonotone n, ex1OpQ_isSinglePiMonotone M,
    ex1OpQ_lipschitz M, by linarith, by linarith [sq_nonneg μ]⟩

/-- The unique inclusion solution in Example 1 is `0`. -/
theorem ex1_uniqueInclusionSolution_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {μ : ℝ}
    (h : IsStandingAssumption (ex1OpP n) (ex1OpQ M) 2 0
      ‖(Matrix.toEuclideanLin (Mᵀ * M)).toContinuousLinearMap‖ μ) :
    uniqueInclusionSolution h = 0 := by
  symm
  refine uniqueInclusionSolution_eq h ?_
  rw [isInclusionSolution_iff_neg_mem, mem_ex1OpP_iff, ex1OpQ_apply, map_zero, neg_zero, smul_zero]

/-- Concrete instantiation of Example 1 at `m = 10`, `n = 8`, `μ = 1 / 250` (`0.004`),
`lam₁ = 79 / 100` (`0.79`), `lam₂ = 6 / 5` (`1.2`). -/
theorem ex1_concrete_standingAssumption_and_solution (M : Matrix (Fin 10) (Fin 8) ℝ)
    (hξ : ‖(Matrix.toEuclideanLin (Mᵀ * M)).toContinuousLinearMap‖ < 10 * Real.sqrt 10) :
    ∃ h : IsStandingAssumption (ex1OpP 8) (ex1OpQ M) 2 0
      ‖(Matrix.toEuclideanLin (Mᵀ * M)).toContinuousLinearMap‖ (1 / 250),
      uniqueInclusionSolution h = 0 ∧
      (0 : ℝ) < 79 / 100 ∧ (79 : ℝ) / 100 < 1 ∧ (1 : ℝ) < 6 / 5 := by
  set ξ := ‖(Matrix.toEuclideanLin (Mᵀ * M)).toContinuousLinearMap‖
  have hξ_sq : ξ ^ 2 < 1000 := by
    have hsq := pow_lt_pow_left₀ hξ (norm_nonneg _) (by norm_num : 2 ≠ 0)
    have hrhs : (10 * Real.sqrt 10) ^ 2 = 1000 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hstand := ex1_isStandingAssumption M (by norm_num : (0 : ℝ) < 1 / 250) (by linarith)
  exact ⟨hstand, ex1_uniqueInclusionSolution_eq_zero M hstand,
    by norm_num, by norm_num, by norm_num⟩

/-- First sinusoidal gain `φ₁(s) = 10 (1 + (1 / 5) sin(4 π s))` in Section 5 Example 1. -/
@[expose] noncomputable def ex1Phi₁ (s : ℝ) : ℝ := 10 * (1 + (1 / 5) * Real.sin (4 * Real.pi * s))

/-- Definitional unfolding of `ex1Phi₁`. -/
theorem ex1Phi₁_def :
    ex1Phi₁ = fun s ↦ 10 * (1 + (1 / 5) * Real.sin (4 * Real.pi * s)) :=
  rfl

/-- Pointwise evaluation formula for `ex1Phi₁`. -/
@[simp, grind =] theorem ex1Phi₁_apply (s : ℝ) :
    ex1Phi₁ s = 10 * (1 + (1 / 5) * Real.sin (4 * Real.pi * s)) :=
  rfl

/-- Second sinusoidal gain `φ₂(s) = 190 (1 + (1 / 5) cos(4 π s))` in Section 5 Example 1. -/
@[expose] noncomputable def ex1Phi₂ (s : ℝ) : ℝ := 190 * (1 + (1 / 5) * Real.cos (4 * Real.pi * s))

/-- Definitional unfolding of `ex1Phi₂`. -/
theorem ex1Phi₂_def :
    ex1Phi₂ = fun s ↦ 190 * (1 + (1 / 5) * Real.cos (4 * Real.pi * s)) :=
  rfl

/-- Pointwise evaluation formula for `ex1Phi₂`. -/
@[simp, grind =] theorem ex1Phi₂_apply (s : ℝ) :
    ex1Phi₂ s = 190 * (1 + (1 / 5) * Real.cos (4 * Real.pi * s)) :=
  rfl

/-- Continuity of `ex1Phi₁` on `ℝ`. -/
theorem continuous_ex1Phi₁ : Continuous ex1Phi₁ :=
  continuous_const.mul (continuous_const.add (continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))))

/-- Continuity of `ex1Phi₂` on `ℝ`. -/
theorem continuous_ex1Phi₂ : Continuous ex1Phi₂ :=
  continuous_const.mul (continuous_const.add (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))))

/-- Uniform lower bound `8 ≤ ex1Phi₁ s` (hence strict positivity) for all `s : ℝ`. -/
theorem eight_le_ex1Phi₁ (s : ℝ) : 8 ≤ ex1Phi₁ s := by
  rw [ex1Phi₁_apply]; linarith [Real.neg_one_le_sin (4 * Real.pi * s)]

/-- Uniform lower bound `152 ≤ ex1Phi₂ s` (hence strict positivity) for all `s : ℝ`. -/
theorem oneFiveTwo_le_ex1Phi₂ (s : ℝ) : 152 ≤ ex1Phi₂ s := by
  rw [ex1Phi₂_apply]; linarith [Real.neg_one_le_cos (4 * Real.pi * s)]

/-- Improper integral of `ex1Phi₁` over `(0, +∞)` equals `⊤`. -/
theorem lintegral_ex1Phi₁ : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ex1Phi₁ x) = ⊤ := by
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∫⁻ _x in Set.Ioi (0 : ℝ), ENNReal.ofReal 8 :=
        (lintegral_const_gain (by norm_num : (0 : ℝ) < 8)).symm
    _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ex1Phi₁ x) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (eight_le_ex1Phi₁ x)

/-- Improper integral of `ex1Phi₂` over `(0, +∞)` equals `⊤`. -/
theorem lintegral_ex1Phi₂ : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ex1Phi₂ x) = ⊤ := by
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∫⁻ _x in Set.Ioi (0 : ℝ), ENNReal.ofReal 152 :=
        (lintegral_const_gain (by norm_num : (0 : ℝ) < 152)).symm
    _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ex1Phi₂ x) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (oneFiveTwo_le_ex1Phi₂ x)

/-- Section 5.1 constant-gain instantiation (`ϖ₀ = 15`, `ϱ₀ = 110`) with closed-form settling
bound from Corollary 1 Case (i). -/
theorem ex1_const_gain_settlingBound {m₁ m₂ ϑ₁ ϑ₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hϑ₁ : ϑ₁ < 1) (hϑ₂ : 1 < ϑ₂) :
    (ENNReal.ofReal (1 / (m₂ * (ϑ₂ - 1))) < ∫⁻ _x in Set.Ioi (0 : ℝ), ENNReal.ofReal 110) ∧
      (ENNReal.ofReal
        (gainPrimitive (fun _ ↦ 15) 0 (gainPrimitiveInv (fun _ ↦ 110) 0 (1 / (m₂ * (ϑ₂ - 1)))) +
          1 / (m₁ * (1 - ϑ₁))) < ∫⁻ _x in Set.Ioi (0 : ℝ), ENNReal.ofReal 15) ∧
      lyapunovSettlingBound (fun _ ↦ 15) (fun _ ↦ 110) 0 m₁ m₂ ϑ₁ ϑ₂ =
        1 / (15 * m₁ * (1 - ϑ₁)) + 1 / (110 * m₂ * (ϑ₂ - 1)) :=
  ⟨by rw [lintegral_const_gain (by norm_num : (0 : ℝ) < 110)]; exact ENNReal.ofReal_lt_top,
   by rw [lintegral_const_gain (by norm_num : (0 : ℝ) < 15)]; exact ENNReal.ofReal_lt_top,
   lyapunovSettlingBound_const_const (by norm_num) (by norm_num) hm₁ hm₂ hϑ₁ hϑ₂⟩

end Section5Example1

/-! ### 5. Section 5.2 Example 2: `ℓ₁`-Regularized Quadratic Optimization on `ℝ²` -/

section Section5Example2

/-- Design matrix `A = [[3, 1], [1, 2]]` in Section 5.2 Example 2. -/
@[expose] def ex2MatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 3 else 1)
    else (if j = 0 then 1 else 2)

/-- Definitional unfolding of `ex2MatrixA`. -/
theorem ex2MatrixA_def :
    ex2MatrixA = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 3 else 1)
      else (if j = 0 then 1 else 2) :=
  rfl

/-- Observation vector `b = (1, -1)ᵀ` in `EuclideanSpace ℝ (Fin 2)` for Section 5.2 Example 2. -/
@[expose] noncomputable def ex2VecB : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 1 else -1

/-- Definitional unfolding of `ex2VecB`. -/
theorem ex2VecB_def :
    ex2VecB = (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i : Fin 2 ↦ if i = 0 then 1 else -1 :=
  rfl

/-- Coordinate evaluation of `ex2VecB`. -/
@[simp, grind =] theorem ex2VecB_apply (i : Fin 2) :
    ex2VecB i = if i = 0 then 1 else -1 :=
  rfl

/-- Extended-real `ℓ₁` regularization potential `w ↦ η (|w₀| + |w₁|)` on `EuclideanSpace ℝ (Fin 2)`.
-/
@[expose] def ex2RegPotential (η : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((η * (|w 0| + |w 1|) : ℝ) : EReal)

/-- Definitional unfolding of `ex2RegPotential`. -/
theorem ex2RegPotential_def (η : ℝ) :
    ex2RegPotential η = fun w : EuclideanSpace ℝ (Fin 2) ↦ ((η * (|w 0| + |w 1|) : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation formula for `ex2RegPotential`. -/
@[simp, grind =] theorem ex2RegPotential_apply (η : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ex2RegPotential η w = ((η * (|w 0| + |w 1|) : ℝ) : EReal) :=
  rfl

/-- `ℓ₁`-regularized quadratic objective `(1 / 2) ‖A w - b‖² + (1 / 10) (|w₀| + |w₁|)` in
Section 5.2 Example 2. -/
@[expose] noncomputable def lassoObj (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * ‖Matrix.toEuclideanLin ex2MatrixA w - ex2VecB‖ ^ 2 + (1 / 10) * (|w 0| + |w 1|)

/-- Definitional unfolding of `lassoObj`. -/
theorem lassoObj_def :
    lassoObj = fun w : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2) * ‖Matrix.toEuclideanLin ex2MatrixA w - ex2VecB‖ ^ 2 + (1 / 10) * (|w 0| + |w 1|) :=
  rfl

/-- Pointwise evaluation formula for `lassoObj`. -/
@[simp, grind =] theorem lassoObj_apply (w : EuclideanSpace ℝ (Fin 2)) :
    lassoObj w =
      (1 / 2) * ‖Matrix.toEuclideanLin ex2MatrixA w - ex2VecB‖ ^ 2 + (1 / 10) * (|w 0| + |w 1|) :=
  rfl

/-- Subdifferential operator `P₂ = ∂(η ‖·‖₁)` (`η = 1 / 10`) in Section 5.2 Example 2. -/
@[expose] noncomputable def ex2OpP : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (ex2RegPotential (1 / 10))

/-- Definitional unfolding of `ex2OpP`. -/
theorem ex2OpP_def :
    ex2OpP =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (ex2RegPotential (1 / 10)) :=
  rfl

/-- Quadratic gradient operator `Q₂(w) = Aᵀ A w - Aᵀ b` in Section 5.2 Example 2. -/
@[expose] noncomputable def ex2OpQ (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (ex2MatrixAᵀ * ex2MatrixA) w - Matrix.toEuclideanLin ex2MatrixAᵀ ex2VecB

/-- Definitional unfolding of `ex2OpQ`. -/
theorem ex2OpQ_def :
    ex2OpQ = fun w ↦
      Matrix.toEuclideanLin (ex2MatrixAᵀ * ex2MatrixA) w -
        Matrix.toEuclideanLin ex2MatrixAᵀ ex2VecB :=
  rfl

/-- Pointwise evaluation formula for `ex2OpQ`. -/
@[simp, grind =] theorem ex2OpQ_apply (w : EuclideanSpace ℝ (Fin 2)) :
    ex2OpQ w =
      Matrix.toEuclideanLin (ex2MatrixAᵀ * ex2MatrixA) w -
        Matrix.toEuclideanLin ex2MatrixAᵀ ex2VecB :=
  rfl

private lemma ex2_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma ex2_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ex2_inner_eq]
  ring

private lemma ex2_toEuclideanLin_A_apply (w : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin ex2MatrixA w 0 = 3 * w 0 + w 1 ∧
      Matrix.toEuclideanLin ex2MatrixA w 1 = w 0 + 2 * w 1 := by
  change (ex2MatrixA *ᵥ w.ofLp) 0 = 3 * w.ofLp 0 + w.ofLp 1 ∧
    (ex2MatrixA *ᵥ w.ofLp) 1 = w.ofLp 0 + 2 * w.ofLp 1
  simp [ex2MatrixA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma ex2_toEuclideanLin_AtA_apply (w : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (ex2MatrixAᵀ * ex2MatrixA) w 0 = 10 * w 0 + 5 * w 1 ∧
      Matrix.toEuclideanLin (ex2MatrixAᵀ * ex2MatrixA) w 1 = 5 * w 0 + 5 * w 1 := by
  change ((ex2MatrixAᵀ * ex2MatrixA) *ᵥ w.ofLp) 0 = 10 * w.ofLp 0 + 5 * w.ofLp 1 ∧
    ((ex2MatrixAᵀ * ex2MatrixA) *ᵥ w.ofLp) 1 = 5 * w.ofLp 0 + 5 * w.ofLp 1
  simp [ex2MatrixA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Function.swap]
  constructor <;> ring

private lemma ex2_toEuclideanLin_Atb_apply :
    Matrix.toEuclideanLin ex2MatrixAᵀ ex2VecB 0 = 2 ∧
      Matrix.toEuclideanLin ex2MatrixAᵀ ex2VecB 1 = -1 := by
  change (ex2MatrixAᵀ *ᵥ ex2VecB.ofLp) 0 = 2 ∧ (ex2MatrixAᵀ *ᵥ ex2VecB.ofLp) 1 = -1
  simp [ex2MatrixA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ex2VecB_apply]
  norm_num

/-- `ex2OpP` is maximal `0`-monotone on `EuclideanSpace ℝ (Fin 2)`. -/
theorem ex2OpP_isMaximalPiMonotone : IsMaximalPiMonotone 0 ex2OpP := by
  refine isMaximalPiMonotone_zero_subdifferential ?_ ?_ ?_
  · exact ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  · rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, ex2RegPotential_apply, EReal.coe_le_coe_iff] at hx hy ⊢
    have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    nlinarith
  · refine (EReal.continuous_coe_iff.mpr ?_).lowerSemicontinuous
    have hc0 : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hc1 : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    exact continuous_const.mul (hc0.abs.add hc1.abs)

/-- `ex2OpQ` is `1`-strongly monotone (`IsSinglePiMonotone 1 ex2OpQ`) on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem ex2OpQ_isSinglePiMonotone : IsSinglePiMonotone 1 ex2OpQ := by
  intro w y
  set d := w - y
  have hdiff : ex2OpQ w - ex2OpQ y = Matrix.toEuclideanLin (ex2MatrixAᵀ * ex2MatrixA) d := by
    rw [ex2OpQ_apply, ex2OpQ_apply, sub_sub_sub_cancel_right, ← map_sub]
  obtain ⟨h0, h1⟩ := ex2_toEuclideanLin_AtA_apply d
  rw [hdiff, ex2_inner_eq, ex2_norm_sq_eq, h0, h1, one_mul]
  nlinarith [sq_nonneg (3 * d 0 + 5 / 3 * d 1), sq_nonneg (d 1)]

/-- `ex2OpQ` is `14`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem ex2OpQ_lipschitz (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖ex2OpQ w₁ - ex2OpQ w₂‖ ≤ 14 * ‖w₁ - w₂‖ := by
  set d := w₁ - w₂
  have hdiff : ex2OpQ w₁ - ex2OpQ w₂ = Matrix.toEuclideanLin (ex2MatrixAᵀ * ex2MatrixA) d := by
    rw [ex2OpQ_apply, ex2OpQ_apply, sub_sub_sub_cancel_right, ← map_sub]
  obtain ⟨h0, h1⟩ := ex2_toEuclideanLin_AtA_apply d
  have hsq : ‖ex2OpQ w₁ - ex2OpQ w₂‖ ^ 2 ≤ (14 * ‖d‖) ^ 2 := by
    rw [hdiff, mul_pow, ex2_norm_sq_eq, ex2_norm_sq_eq, h0, h1]
    nlinarith [sq_nonneg (10 * d 0 - 15 / 2 * d 1), sq_nonneg (d 1)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- `IsStandingAssumption ex2OpP ex2OpQ 0 1 14 (1 / 100)` holds in Section 5.2 Example 2. -/
theorem ex2_isStandingAssumption :
    IsStandingAssumption ex2OpP ex2OpQ 0 1 14 (1 / 100) :=
  ⟨by norm_num, by norm_num, ex2OpP_isMaximalPiMonotone, ex2OpQ_isSinglePiMonotone,
    ex2OpQ_lipschitz, by norm_num, by norm_num⟩

private lemma ex2_quad_expand (w v : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2) * ‖Matrix.toEuclideanLin ex2MatrixA v - ex2VecB‖ ^ 2 =
      (1 / 2) * ‖Matrix.toEuclideanLin ex2MatrixA w - ex2VecB‖ ^ 2 +
        ⟪ex2OpQ w, v - w⟫_ℝ + (1 / 2) * ‖Matrix.toEuclideanLin ex2MatrixA (v - w)‖ ^ 2 := by
  obtain ⟨hw0, hw1⟩ := ex2_toEuclideanLin_A_apply w
  obtain ⟨hv0, hv1⟩ := ex2_toEuclideanLin_A_apply v
  obtain ⟨hd0, hd1⟩ := ex2_toEuclideanLin_A_apply (v - w)
  obtain ⟨hq0, hq1⟩ := ex2_toEuclideanLin_AtA_apply w
  obtain ⟨hb0, hb1⟩ := ex2_toEuclideanLin_Atb_apply
  rw [ex2_norm_sq_eq, ex2_norm_sq_eq, ex2_norm_sq_eq, ex2_inner_eq, ex2OpQ_apply]
  simp only [PiLp.sub_apply, ex2VecB_apply, ↓reduceIte, one_ne_zero] at *
  rw [hw0, hw1, hv0, hv1, hd0, hd1, hq0, hq1, hb0, hb1]
  ring

/-- Equivalence between monotone inclusion solutions `0 ∈ P₂(w) + Q₂(w)` and global minimizers of
the `ℓ₁`-regularized quadratic objective `lassoObj` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem ex2_isInclusionSolution_iff_isMinOn (w : EuclideanSpace ℝ (Fin 2)) :
    IsInclusionSolution ex2OpP ex2OpQ w ↔ IsMinOn lassoObj Set.univ w := by
  rw [isInclusionSolution_iff_neg_mem, ex2OpP_def, mem_subdifferential_hilbert_iff, isMinOn_iff]
  simp only [ex2RegPotential_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, mem_univ,
    forall_true_left, lassoObj_apply]
  constructor
  · rintro ⟨_, _, hsub⟩ v
    have h1 := hsub v
    rw [inner_neg_left] at h1
    have hq := ex2_quad_expand w v
    have hnn : 0 ≤ (1 / 2) * ‖Matrix.toEuclideanLin ex2MatrixA (v - w)‖ ^ 2 := by positivity
    linarith
  · intro hmin
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun v ↦ ?_⟩
    by_contra hlt; push Not at hlt
    rw [inner_neg_left] at hlt
    set Δ := (1 / 10) * (|w 0| + |w 1|) - ⟪ex2OpQ w, v - w⟫_ℝ - (1 / 10) * (|v 0| + |v 1|)
    have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
    set C := ‖Matrix.toEuclideanLin ex2MatrixA (v - w)‖ ^ 2 + 1
    have hC : 0 < C := by positivity
    set t := min (1 / 2) (Δ / C)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hΔ hC)
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    set vt : EuclideanSpace ℝ (Fin 2) := w + t • (v - w)
    have hvt_sub : vt - w = t • (v - w) := by dsimp only [vt]; abel
    have hvt_quad := ex2_quad_expand w vt
    rw [hvt_sub, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
      real_inner_smul_right] at hvt_quad
    have hvt_l1 : |vt 0| + |vt 1| ≤ (1 - t) * (|w 0| + |w 1|) + t * (|v 0| + |v 1|) := by
      have h0 : |vt 0| ≤ (1 - t) * |w 0| + t * |v 0| := by
        have heq0 : vt 0 = (1 - t) * w 0 + t * v 0 := by
          simp only [vt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        rw [heq0]
        exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht_le_one), abs_of_nonneg ht_pos.le])
      have h1 : |vt 1| ≤ (1 - t) * |w 1| + t * |v 1| := by
        have heq1 : vt 1 = (1 - t) * w 1 + t * v 1 := by
          simp only [vt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        rw [heq1]
        exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht_le_one), abs_of_nonneg ht_pos.le])
      linarith
    have hmin_vt := hmin vt
    have ht_le_div : t ≤ Δ / C := min_le_right _ _
    have htC_le : t * C ≤ Δ := (le_div_iff₀ hC).mp ht_le_div
    have ht_sq_lt : (1 / 2) * (t ^ 2 * ‖Matrix.toEuclideanLin ex2MatrixA (v - w)‖ ^ 2) < t * Δ := by
      have h1 : (1 / 2) * ‖Matrix.toEuclideanLin ex2MatrixA (v - w)‖ ^ 2 < C := by
        dsimp only [C]; linarith [sq_nonneg ‖Matrix.toEuclideanLin ex2MatrixA (v - w)‖]
      have h2 := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos ht_pos)
      have h3 := mul_le_mul_of_nonneg_left htC_le ht_pos.le
      linarith [show t ^ 2 * ((1 / 2) * ‖Matrix.toEuclideanLin ex2MatrixA (v - w)‖ ^ 2) =
        (1 / 2) * (t ^ 2 * ‖Matrix.toEuclideanLin ex2MatrixA (v - w)‖ ^ 2) by ring,
        show t * (t * C) = t ^ 2 * C by ring]
    dsimp only [Δ] at ht_sq_lt
    linarith

/-- Exact unique solution `w* = (14 / 25, -37 / 50)ᵀ` of the Section 5.2 Example 2 inclusion
problem and `ℓ₁`-regularized quadratic optimization problem. -/
@[expose] noncomputable def ex2WStar : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 14 / 25 else -37 / 50

/-- Definitional unfolding of `ex2WStar`. -/
theorem ex2WStar_def :
    ex2WStar =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i : Fin 2 ↦ if i = 0 then 14 / 25 else -37 / 50 :=
  rfl

/-- Coordinate evaluation of `ex2WStar`. -/
@[simp, grind =] theorem ex2WStar_apply (i : Fin 2) :
    ex2WStar i = if i = 0 then 14 / 25 else -37 / 50 :=
  rfl

/-- `ex2WStar = (14 / 25, -37 / 50)ᵀ` solves `0 ∈ P₂(w*) + Q₂(w*)`. -/
theorem ex2WStar_isInclusionSolution : IsInclusionSolution ex2OpP ex2OpQ ex2WStar := by
  rw [isInclusionSolution_iff_neg_mem, ex2OpP_def, mem_subdifferential_hilbert_iff]
  simp only [ex2RegPotential_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun v ↦ ?_⟩
  obtain ⟨hq0, hq1⟩ := ex2_toEuclideanLin_AtA_apply ex2WStar
  obtain ⟨hb0, hb1⟩ := ex2_toEuclideanLin_Atb_apply
  have hQ0 : ex2OpQ ex2WStar 0 = -1 / 10 := by
    rw [ex2OpQ_apply, PiLp.sub_apply, hq0, hb0]; simp [ex2WStar_apply]; norm_num
  have hQ1 : ex2OpQ ex2WStar 1 = 1 / 10 := by
    rw [ex2OpQ_apply, PiLp.sub_apply, hq1, hb1]; simp [ex2WStar_apply]; norm_num
  rw [inner_neg_left, ex2_inner_eq, hQ0, hQ1]
  simp only [PiLp.sub_apply, ex2WStar_apply, ↓reduceIte, one_ne_zero]
  have habs0 : |((14 : ℝ) / 25)| = 14 / 25 := abs_of_pos (by norm_num)
  have habs1 : |((-37 : ℝ) / 50)| = 37 / 50 := by norm_num
  rw [habs0, habs1]
  linarith [le_abs_self (v.ofLp 0), neg_le_abs (v.ofLp 1)]

/-- The unique inclusion solution in Section 5.2 Example 2 is `ex2WStar`. -/
theorem ex2_uniqueInclusionSolution_eq :
    uniqueInclusionSolution ex2_isStandingAssumption = ex2WStar :=
  (uniqueInclusionSolution_eq ex2_isStandingAssumption ex2WStar_isInclusionSolution).symm

/-- `ex2WStar` is the global minimizer of `lassoObj` over `EuclideanSpace ℝ (Fin 2)`. -/
theorem ex2_isMinOn_ex2WStar : IsMinOn lassoObj Set.univ ex2WStar :=
  (ex2_isInclusionSolution_iff_isMinOn ex2WStar).mp ex2WStar_isInclusionSolution

/-- Exponential-approach gain `σ(s) = 30 + 60 (1 - exp(-4 s))` in Section 5.2 Example 2. -/
@[expose] noncomputable def ex2GainSigma (s : ℝ) : ℝ := 30 + 60 * (1 - Real.exp (-4 * s))

/-- Definitional unfolding of `ex2GainSigma`. -/
theorem ex2GainSigma_def :
    ex2GainSigma = fun s ↦ 30 + 60 * (1 - Real.exp (-4 * s)) :=
  rfl

/-- Pointwise evaluation formula for `ex2GainSigma`. -/
@[simp, grind =] theorem ex2GainSigma_apply (s : ℝ) :
    ex2GainSigma s = 30 + 60 * (1 - Real.exp (-4 * s)) :=
  rfl

/-- Continuity of `ex2GainSigma` on `ℝ`. -/
theorem continuous_ex2GainSigma : Continuous ex2GainSigma :=
  continuous_const.add (continuous_const.mul (continuous_const.sub
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

/-- Uniform lower bound `30 ≤ ex2GainSigma s` (hence strict positivity) for all `s ≥ 0`. -/
theorem thirty_le_ex2GainSigma {s : ℝ} (hs : 0 ≤ s) : 30 ≤ ex2GainSigma s := by
  rw [ex2GainSigma_apply]
  have hexp : Real.exp (-4 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- Improper integral of `ex2GainSigma` over `(0, +∞)` equals `⊤`. -/
theorem lintegral_ex2GainSigma :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ex2GainSigma x) = ⊤ := by
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∫⁻ _x in Set.Ioi (0 : ℝ), ENNReal.ofReal 30 :=
        (lintegral_const_gain (by norm_num : (0 : ℝ) < 30)).symm
    _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ex2GainSigma x) :=
        lintegral_mono_set (Subset.rfl) |>.trans'
          (setLIntegral_mono' measurableSet_Ioi fun x hx ↦
            ENNReal.ofReal_le_ofReal (thirty_le_ex2GainSigma (le_of_lt hx)))

end Section5Example2

end Papers.arxiv_2610_05142
