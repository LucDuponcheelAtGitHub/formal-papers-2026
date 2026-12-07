module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinye Chen, "Automated Numerical Stability Analysis of Deep Learning Operators",
arXiv:2607.25494 (v1, 2026-11-03), https://arxiv.org/abs/2607.25494.
Original paper copyright (c) 2026 Xinye Chen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25494.Defs
public import PaperLib.NumericalAnalysis.FloatingPoint.DirectedBracket
public import PaperLib.NumericalAnalysis.NeuralNetwork.GraphPerturbation
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Operator Lifting, Straight-Through Estimation, Shadow Evaluation, and MLP Graphs

This module formalizes stochastic operator lifting (`liftSampleOp`, `liftOpBoundary`, `cestacPair`),
straight-through estimator derivatives (`steForward`, `steBackwardSurrogate`), synchronized shadow
evaluation (`shadowStep`), and the two-layer ReLU MLP computational-graph instantiation
(`twoLayerMlpGraph`) for Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning
Operators* (`arXiv:2607.25494v4`).

## Main declarations

- `isFloatRound_liftSampleOp`, `abs_liftSampleOp_sub_le`, `isBinaryFloat_liftSampleOp`,
  `roundDownBinade_le_liftSampleOp_le_roundUpBinade`, `isFloatRound_liftOpBoundary`,
  `abs_liftOpBoundary_sub_le`, `roundDownBinade_le_liftOpBoundary_le_roundUpBinade`, `cestacPair`,
  `repValue_cestacPair`, `abs_repValue_cestacPair_sub_stochasticRoundingMean_le`,
  `repValue_cestacPair_eq_stochasticRoundingMean_iff`, `nfloat3_digits_witness`,
  `exists_cestacPair_ne_stochasticRoundingMean_binary64`, `nfloat3_lifted_fp64_witness`.
- `steForward`, `steBackwardSurrogate`, `hasDerivAt_steForward_zero_of_not_isBinaryFloat`,
  `deriv_steForward_eq_zero_of_not_isBinaryFloat`, `hasDerivAt_comp_steForward_zero`,
  `ste_surrogate_bias_witness_binary64`, `shadowStep`, `shadowStep_param_independent`.
- `twoLayerMlpSpace`, `twoLayerMlpState`, `twoLayerMlpGraph`, `twoLayerMlpANN`,
  `respectsPreds_twoLayerMlpGraph`, `twoLayerMlpGraph_eval`, `twoLayerMlpLip`,
  `lipschitzWith_twoLayerMlpGraph_downstream`, `lipschitzWith_coord_twoLayerMlpGraph_downstream`,
  `norm_perturbedEval_sub_eval_twoLayerMlpGraph_le`, `norm_perturbedEval_gemm_twoLayerMlpGraph_le`,
  `twoLayerMlpGraph_witness`.

## Source correspondence

- `main.tex` (`arXiv:2607.25494v4`): Section 3.1
  (`\label{eq:stochastic_representation}`–`\label{eq:significant_digit}`), Section 3.2 (STE),
  Section 3.3 and Section 3.5 (`shadowStep`), and Section 3.4 (`twoLayerMlpGraph`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25494

open NumericalAnalysis FloatingPoint
open scoped Matrix.Norms.L2Operator NNReal

/-! ### 1. Lifted Stochastic Operators and CESTAC Pair Comparison -/

section LiftedOperators

/-- Each sample of `liftSampleOp` satisfies `FloatingPoint.IsFloatRound (machineEps p)`. -/
theorem isFloatRound_liftSampleOp {s m : ℕ} (p : ℕ) (dir : Fin s → Bool) (f : (Fin m → ℝ) → ℝ)
    (X : Fin m → NFloat s) (i : Fin s) : FloatingPoint.IsFloatRound (FloatingPoint.machineEps p)
      (f fun k ↦ (X k).samples i) ((liftSampleOp p dir f X).samples i) := by
  rw [liftSampleOp_def]; exact FloatingPoint.isFloatRound_directedRound p (dir i) _

/-- Relative rounding error bound for `liftSampleOp` at sample `i`. -/
theorem abs_liftSampleOp_sub_le {s m : ℕ} (p : ℕ) (dir : Fin s → Bool) (f : (Fin m → ℝ) → ℝ)
    (X : Fin m → NFloat s) (i : Fin s) :
    |(liftSampleOp p dir f X).samples i - f fun k ↦ (X k).samples i| ≤
      FloatingPoint.machineEps p * |f fun k ↦ (X k).samples i| :=
  (isFloatRound_liftSampleOp p dir f X i).abs_sub_le

/-- Sample-wise directed-rounding bracket for `liftSampleOp`. -/
theorem roundDownBinade_le_liftSampleOp_le_roundUpBinade {s m : ℕ} (p : ℕ) (dir : Fin s → Bool)
    (f : (Fin m → ℝ) → ℝ) (X : Fin m → NFloat s) (i : Fin s) :
    FloatingPoint.roundDownBinade p (f fun k ↦ (X k).samples i) ≤
        (liftSampleOp p dir f X).samples i ∧
      (liftSampleOp p dir f X).samples i ≤
        FloatingPoint.roundUpBinade p (f fun k ↦ (X k).samples i) := by
  rw [liftSampleOp_def]; cases dir i <;> simp [FloatingPoint.roundDownBinade_le_roundUpBinade]

/-- For `1 ≤ p`, every output sample of `liftSampleOp` lies on the precision-`p` binary grid. -/
theorem isBinaryFloat_liftSampleOp {s m : ℕ} {p : ℕ} (hp : 1 ≤ p) (dir : Fin s → Bool)
    (f : (Fin m → ℝ) → ℝ) (X : Fin m → NFloat s) (i : Fin s) :
    FloatingPoint.IsBinaryFloat p ((liftSampleOp p dir f X).samples i) := by
  rw [liftSampleOp_def]; exact FloatingPoint.isBinaryFloat_directedRound hp (dir i) _

/-- Each entry of `liftOpBoundary` satisfies `FloatingPoint.IsFloatRound (machineEps p)`. -/
theorem isFloatRound_liftOpBoundary {s : ℕ} {ι κ : Type*} (p : ℕ) (dir : Fin s → κ → Bool)
    (f : (ι → ℝ) → (κ → ℝ)) (X : StochasticTensor s ι) (i : Fin s) (j : κ) :
    FloatingPoint.IsFloatRound (FloatingPoint.machineEps p)
      (f (X.samples i) j) ((liftOpBoundary p dir f X).samples i j) := by
  rw [liftOpBoundary_def]; exact FloatingPoint.isFloatRound_directedRound p (dir i j) _

/-- Relative rounding error bound for operator-boundary lifting `liftOpBoundary`. -/
theorem abs_liftOpBoundary_sub_le {s : ℕ} {ι κ : Type*} (p : ℕ) (dir : Fin s → κ → Bool)
    (f : (ι → ℝ) → (κ → ℝ)) (X : StochasticTensor s ι) (i : Fin s) (j : κ) :
    |(liftOpBoundary p dir f X).samples i j - f (X.samples i) j| ≤
      FloatingPoint.machineEps p * |f (X.samples i) j| :=
  (isFloatRound_liftOpBoundary p dir f X i j).abs_sub_le

/-- Entrywise directed-rounding bracket for `liftOpBoundary`. -/
theorem roundDownBinade_le_liftOpBoundary_le_roundUpBinade {s : ℕ} {ι κ : Type*} (p : ℕ)
    (dir : Fin s → κ → Bool) (f : (ι → ℝ) → (κ → ℝ)) (X : StochasticTensor s ι)
    (i : Fin s) (j : κ) :
    FloatingPoint.roundDownBinade p (f (X.samples i) j) ≤
        (liftOpBoundary p dir f X).samples i j ∧
      (liftOpBoundary p dir f X).samples i j ≤
        FloatingPoint.roundUpBinade p (f (X.samples i) j) := by
  rw [liftOpBoundary_def]; cases dir i j <;> simp [FloatingPoint.roundDownBinade_le_roundUpBinade]

/-- Two-sample CESTAC directed-rounding pair `[RD_p(x), RU_p(x)]` in `NFloat 2`. -/
noncomputable def cestacPair (p : ℕ) (x : ℝ) : NFloat 2 where
  samples := ![FloatingPoint.roundDownBinade p x, FloatingPoint.roundUpBinade p x]

/-- Definitional expansion of `cestacPair`. -/
theorem cestacPair_def (p : ℕ) (x : ℝ) : (cestacPair p x).samples =
    ![FloatingPoint.roundDownBinade p x, FloatingPoint.roundUpBinade p x] := by rfl

/-- The representative mean of `cestacPair p x` coincides with `cestacRoundingMean p x`. -/
@[simp, grind =]
theorem repValue_cestacPair (p : ℕ) (x : ℝ) :
    (cestacPair p x).repValue = FloatingPoint.cestacRoundingMean p x := by
  rw [NFloat.repValue_def, cestacPair_def, ProbabilityTheory.finsetSampleMean_apply,
    FloatingPoint.cestacRoundingMean_def]
  simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Gap bound between the CESTAC pair mean and unbiased stochastic rounding. -/
theorem abs_repValue_cestacPair_sub_stochasticRoundingMean_le (p : ℕ) (x : ℝ) :
    |(cestacPair p x).repValue - FloatingPoint.stochasticRoundingMean p x| ≤
      FloatingPoint.unitRoundoff p * |x| := by
  rw [repValue_cestacPair, FloatingPoint.stochasticRoundingMean_eq_self]
  exact (FloatingPoint.isFloatRound_cestacRoundingMean p x).abs_sub_le

/-- For `1 ≤ p`, the CESTAC pair mean matches unbiased stochastic rounding iff `x` is a binary
float or has upward rounding probability `1 / 2`. -/
theorem repValue_cestacPair_eq_stochasticRoundingMean_iff {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    (cestacPair p x).repValue = FloatingPoint.stochasticRoundingMean p x ↔
      FloatingPoint.IsBinaryFloat p x ∨ FloatingPoint.stochasticRoundingProb p x = 1 / 2 := by
  rw [repValue_cestacPair, FloatingPoint.stochasticRoundingMean_eq_self]
  exact FloatingPoint.cestacRoundingMean_eq_self_iff_prob_half hp x

/-- Non-vacuity witness separating CESTAC directed-rounding mean from unbiased stochastic rounding
on IEEE-754 binary64 (`p = 53`). -/
theorem exists_cestacPair_ne_stochasticRoundingMean_binary64 :
    ∃ x : ℝ, (cestacPair 53 x).repValue ≠ FloatingPoint.stochasticRoundingMean 53 x ∧
      0 < (cestacPair 53 x).stdDev ∧ FloatingPoint.stochasticRoundingMean 53 x = x := by
  obtain ⟨x, hlo, hhi, hne, hmean⟩ := FloatingPoint.exists_strict_directed_bracket_binary64
  refine ⟨x, by rwa [repValue_cestacPair, hmean], ?_, hmean⟩
  rw [NFloat.stdDev_def, sampleStdDev_pos_iff (by decide)]
  refine ⟨0, Finset.mem_univ _, ?_⟩
  have hm : ProbabilityTheory.finsetSampleMean Finset.univ (cestacPair 53 x).samples =
      (FloatingPoint.roundDownBinade 53 x + FloatingPoint.roundUpBinade 53 x) / 2 := by
    simpa [NFloat.repValue_def, FloatingPoint.cestacRoundingMean_def] using repValue_cestacPair 53 x
  rw [hm, cestacPair_def, Matrix.cons_val_zero]; linarith

/-- Concrete `s = 3` (`NFloat 3`) witness evaluating `NFloat.digits` on `![9, 10, 11]` at `τ = 1`.
-/
theorem nfloat3_digits_witness :
    let X : NFloat 3 := ⟨![9, 10, 11]⟩
    X.repValue = 10 ∧ X.stdDev = 1 ∧
      X.digits 1 = Real.logb 10 (10 * Real.sqrt 3) ∧ 1 < X.digits 1 ∧ X.digits 1 < 2 := by
  intro X; have hw := cestacDigits_perturbation_witness_fin_three
  have hMz : X.repValue = 10 := by simpa [X, NFloat.repValue_def] using hw.1
  have hSz : X.stdDev = 1 := by simpa [X, NFloat.stdDev_def] using hw.2.1
  have hdig : X.digits 1 = Real.logb 10 (10 * Real.sqrt 3) := by
    rw [NFloat.digits_def, cestacDigits_def, ← NFloat.repValue_def, ← NFloat.stdDev_def, hMz, hSz]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_mul, div_one]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 10), mul_comm]
  have hs3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hMz, hSz, hdig, ?_, ?_⟩
  · rw [hdig, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one]; linarith
  · rw [hdig, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith

/-- Concrete IEEE-754 binary64 `s = 3` lifted-operator witness at `x = 1 + 3 * 2 ^ (-54)`. -/
theorem nfloat3_lifted_fp64_witness :
    let x : ℝ := 1 + 3 * (2 : ℝ) ^ (-54 : ℤ)
    let Y : NFloat 3 :=
      liftSampleOp 53 ![false, true, false] (fun v : Fin 1 → ℝ ↦ v 0) (fun _ ↦ NFloat.ofReal 3 x)
    Y.samples 0 = 1 ∧ Y.samples 1 = 1 + (2 : ℝ) ^ (-52 : ℤ) ∧ Y.samples 2 = 1 ∧
      Y.repValue = 1 + (2 : ℝ) ^ (-52 : ℤ) / 3 ∧
      Y.stdDev = (2 : ℝ) ^ (-52 : ℤ) / Real.sqrt 3 ∧
      Y.digits 1 = Real.logb 10 (3 * (2 : ℝ) ^ (52 : ℕ) + 1) ∧
      15 < Y.digits 1 ∧ Y.digits 1 < 17 := by
  intro x Y
  have hs0 : Y.samples 0 = 1 := by
    rw [liftSampleOp_def]; simpa [x] using FloatingPoint.roundDownBinade_binary64_witness
  have hs1 : Y.samples 1 = 1 + (2 : ℝ) ^ (-52 : ℤ) := by
    rw [liftSampleOp_def]; simpa [x] using FloatingPoint.roundUpBinade_binary64_witness
  have hs2 : Y.samples 2 = 1 := by
    rw [liftSampleOp_def]; simpa [x] using FloatingPoint.roundDownBinade_binary64_witness
  have hmean : Y.repValue = 1 + (2 : ℝ) ^ (-52 : ℤ) / 3 := by
    rw [NFloat.repValue_def, ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_three, hs0,
      hs1, hs2]; simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; ring
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hstd : Y.stdDev = (2 : ℝ) ^ (-52 : ℤ) / Real.sqrt 3 := by
    rw [NFloat.stdDev_def, sampleStdDev_def, ProbabilityTheory.besselSampleVariance_def,
      ← NFloat.repValue_def, hmean, Fin.sum_univ_three, hs0, hs1, hs2]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    rw [show ((1 - (1 + (2 : ℝ) ^ (-52 : ℤ) / 3)) ^ 2 +
        (1 + (2 : ℝ) ^ (-52 : ℤ) - (1 + (2 : ℝ) ^ (-52 : ℤ) / 3)) ^ 2 +
        (1 - (1 + (2 : ℝ) ^ (-52 : ℤ) / 3)) ^ 2) / (3 - 1) =
        ((2 : ℝ) ^ (-52 : ℤ)) ^ 2 / 3 by ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  have hdig : Y.digits 1 = Real.logb 10 (3 * (2 : ℝ) ^ (52 : ℕ) + 1) := by
    rw [NFloat.digits_def, cestacDigits_def, ← NFloat.repValue_def, ← NFloat.stdDev_def, hmean,
      hstd]; simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_mul]
    rw [abs_of_pos (by positivity)]
    have h2pow : (2 : ℝ) ^ (-52 : ℤ) = ((2 : ℝ) ^ (52 : ℕ))⁻¹ := by norm_num
    have h2ne : (2 : ℝ) ^ (52 : ℕ) ≠ 0 := by positivity
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [show Real.sqrt 3 * (1 + (2 : ℝ) ^ (-52 : ℤ) / 3) / ((2 : ℝ) ^ (-52 : ℤ) / Real.sqrt 3) =
        3 * (2 : ℝ) ^ (52 : ℕ) + 1 by
      rw [h2pow]; field_simp [hsqrt3_pos.ne', h2ne]; nlinarith [hsq]]
  refine ⟨hs0, hs1, hs2, hmean, hstd, hdig, ?_, ?_⟩
  · rw [hdig, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity),
      show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  · rw [hdig, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity),
      show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

end LiftedOperators

/-! ### 2. Automatic Differentiation and Straight-Through Estimation -/

section StraightThroughEstimator

/-- Forward pass of the straight-through estimator `NFloatSTE`: directed rounding `Q_r(x)`. -/
noncomputable def steForward (p : ℕ) (up : Bool) : ℝ → ℝ := FloatingPoint.directedRound p up

/-- Definitional expansion of `steForward`. -/
theorem steForward_def (p : ℕ) (up : Bool) :
    steForward p up = FloatingPoint.directedRound p up := by rfl

/-- Backward surrogate of the straight-through estimator, passing `g` through unchanged. -/
def steBackwardSurrogate (_ : ℝ → ℝ) (g : ℝ) : ℝ := g

/-- Definitional expansion of `steBackwardSurrogate`. -/
@[simp, grind =]
theorem steBackwardSurrogate_def (L : ℝ → ℝ) (g : ℝ) : steBackwardSurrogate L g = g := by rfl

private lemma eventuallyEq_directedRound_of_pos {p : ℕ} (hp : 1 ≤ p) (up : Bool)
    {x : ℝ} (hxpos : 0 < x) (hx : ¬ FloatingPoint.IsBinaryFloat p x) :
    FloatingPoint.directedRound p up =ᶠ[nhds x] fun _ ↦ FloatingPoint.directedRound p up x := by
  set lo := FloatingPoint.roundDownBinade p x; set hi := FloatingPoint.roundUpBinade p x
  have hlo_lt : lo < x := lt_of_le_of_ne (FloatingPoint.roundDownBinade_le p x)
    (mt (FloatingPoint.roundDownBinade_eq_self_iff hp).mp hx)
  have hlt_hi : x < hi := lt_of_le_of_ne (FloatingPoint.le_roundUpBinade p x)
    (Ne.symm (mt (FloatingPoint.roundUpBinade_eq_self_iff hp).mp hx))
  filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hlo_lt, hlt_hi⟩] with y hy
  have hbin_lo := (FloatingPoint.roundDownBinade_mem_binade hp hxpos).1
  have hbin_hi := (FloatingPoint.roundUpBinade_mem_closed_binade hp hxpos).2
  have hypos : 0 < y := lt_of_le_of_lt (le_trans (by positivity) hbin_lo) hy.1
  have hexp_y : FloatingPoint.binadeExponent y = FloatingPoint.binadeExponent x := by
    rw [FloatingPoint.binadeExponent_eq_iff hypos.ne', abs_of_pos hypos]
    exact ⟨le_trans hbin_lo hy.1.le, lt_of_lt_of_le hy.2 hbin_hi⟩
  set u := FloatingPoint.binadeUlp p x
  have hu_pos : 0 < u := FloatingPoint.binadeUlp_pos p hxpos.ne'
  have hu_y : FloatingPoint.binadeUlp p y = u := by
    rw [FloatingPoint.binadeUlp_of_ne_zero p hypos.ne']
    change _ = FloatingPoint.binadeUlp p x
    rw [FloatingPoint.binadeUlp_of_ne_zero p hxpos.ne', hexp_y]
  have hlo_eq : lo = (Int.floor (x / u) : ℝ) * u :=
    FloatingPoint.roundDownBinade_of_ne_zero p hxpos.ne'
  have hhi_eq : hi = lo + u :=
    FloatingPoint.roundUpBinade_eq_roundDownBinade_add_ulp_of_not_isBinaryFloat hp hx
  have hy_lo : (Int.floor (x / u) : ℝ) < y / u := by rw [lt_div_iff₀ hu_pos, ← hlo_eq]; exact hy.1
  have hy_hi : y / u < (Int.floor (x / u) : ℝ) + 1 := by
    rw [div_lt_iff₀ hu_pos, add_mul, one_mul, ← hlo_eq, ← hhi_eq]; exact hy.2
  have hfl_y : Int.floor (y / u) = Int.floor (x / u) := Int.floor_eq_iff.mpr ⟨hy_lo.le, hy_hi⟩
  have hcl_y : Int.ceil (y / u) = Int.floor (x / u) + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; exact hy_hi.le⟩
  have hx_lo : (Int.floor (x / u) : ℝ) < x / u := by rw [lt_div_iff₀ hu_pos, ← hlo_eq]; exact hlo_lt
  have hx_hi : x / u < (Int.floor (x / u) : ℝ) + 1 := by
    rw [div_lt_iff₀ hu_pos, add_mul, one_mul, ← hlo_eq, ← hhi_eq]; exact hlt_hi
  have hcl_x : Int.ceil (x / u) = Int.floor (x / u) + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; exact hx_hi.le⟩
  cases up
  · simp only [FloatingPoint.directedRound_false]
    rw [FloatingPoint.roundDownBinade_of_ne_zero p hypos.ne', hu_y, hfl_y, ← hlo_eq]
  · simp only [FloatingPoint.directedRound_true]
    rw [FloatingPoint.roundUpBinade_of_ne_zero p hypos.ne', hu_y, hcl_y, ← hcl_x,
      ← FloatingPoint.roundUpBinade_of_ne_zero p hxpos.ne']

/-- **Locally constant derivative of directed rounding**: for `1 ≤ p`, any direction `up`, and any
non-grid real `x` (`¬ IsBinaryFloat p x`), `steForward p up` has true derivative `0` at `x`. -/
theorem hasDerivAt_steForward_zero_of_not_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) (up : Bool)
    {x : ℝ} (hx : ¬ FloatingPoint.IsBinaryFloat p x) :
    HasDerivAt (steForward p up) 0 x := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ FloatingPoint.isBinaryFloat_zero p)
  rw [steForward_def]
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · have hneg_nbin : ¬ FloatingPoint.IsBinaryFloat p (-x) := by
      simpa [FloatingPoint.isBinaryFloat_neg_iff] using hx
    have hpos_d : HasDerivAt (FloatingPoint.directedRound p (!up)) 0 (-x) :=
      (hasDerivAt_const (-x) (FloatingPoint.directedRound p (!up) (-x))).congr_of_eventuallyEq
        (eventuallyEq_directedRound_of_pos hp (!up) (neg_pos.mpr hxneg) hneg_nbin)
    have hcomp : HasDerivAt (-(FloatingPoint.directedRound p (!up)) ∘ Neg.neg) 0 x := by
      simpa using HasDerivAt.neg (hpos_d.comp x (HasDerivAt.neg (hasDerivAt_id x)))
    rwa [show (-(FloatingPoint.directedRound p (!up)) ∘ Neg.neg) =
      FloatingPoint.directedRound p up by funext y; simp [FloatingPoint.directedRound_neg]] at hcomp
  · exact (hasDerivAt_const x (FloatingPoint.directedRound p up x)).congr_of_eventuallyEq
      (eventuallyEq_directedRound_of_pos hp up hxpos hx)

/-- At any non-grid point `x`, `deriv (steForward p up) x = 0`. -/
theorem deriv_steForward_eq_zero_of_not_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) (up : Bool)
    {x : ℝ} (hx : ¬ FloatingPoint.IsBinaryFloat p x) :
    deriv (steForward p up) x = 0 :=
  (hasDerivAt_steForward_zero_of_not_isBinaryFloat hp up hx).deriv

/-- For any differentiable scalar loss `L` at `steForward p up x`, the true chain-rule derivative
of `L ∘ steForward p up` at a non-grid point `x` is `0`. -/
theorem hasDerivAt_comp_steForward_zero {p : ℕ} (hp : 1 ≤ p) (up : Bool)
    {x g : ℝ} (hx : ¬ FloatingPoint.IsBinaryFloat p x)
    {L : ℝ → ℝ} (hL : HasDerivAt L g (steForward p up x)) :
    HasDerivAt (L ∘ steForward p up) 0 x := by
  simpa using hL.comp x (hasDerivAt_steForward_zero_of_not_isBinaryFloat hp up hx)

/-- **STE bias witness on IEEE-754 binary64**: at `x = 1 + 3 * 2 ^ (-54)`, the true derivative of
`steForward 53 up` is `0` while `steBackwardSurrogate id 1 = 1 ≠ 0`. -/
theorem ste_surrogate_bias_witness_binary64 (up : Bool) :
    let x : ℝ := 1 + 3 * (2 : ℝ) ^ (-54 : ℤ)
    HasDerivAt (steForward 53 up) 0 x ∧ deriv (steForward 53 up) x = 0 ∧
      steBackwardSurrogate id 1 = 1 ∧
      deriv (steForward 53 up) x ≠ steBackwardSurrogate id 1 := by
  intro x
  have hx_nbin : ¬ FloatingPoint.IsBinaryFloat 53 x := fun hbin ↦ by
    have hlt : FloatingPoint.roundDownBinade 53 x < x := by
      rw [show FloatingPoint.roundDownBinade 53 x = 1 from
        FloatingPoint.roundDownBinade_binary64_witness]; norm_num [x]
    linarith [FloatingPoint.roundDownBinade_eq_self_of_isBinaryFloat (by decide) hbin]
  have hd := hasDerivAt_steForward_zero_of_not_isBinaryFloat (by decide) up hx_nbin
  refine ⟨hd, hd.deriv, steBackwardSurrogate_def id 1, ?_⟩
  rw [hd.deriv, steBackwardSurrogate_def]; norm_num

end StraightThroughEstimator

/-! ### 3. Synchronized Shadow Evaluation -/

section ShadowEvaluation

/-- Synchronized deterministic parameter update paired with post-update stochastic shadow
evaluation, returning `(θ_{t+1}, Y_t, report)` where `θ_{t+1} = update θ_t x_t y_t` and
`Y_t = fHat θ_{t+1} X_t`. -/
noncomputable def shadowStep {θ x y : Type*} {s d₀ d₂ : ℕ} (hd₂ : 0 < d₂)
    (update : θ → x → y → θ) (thetaCurr : θ) (xDet : x) (yDet : y)
    (fHat : θ → StochasticTensor s (Fin d₀) → StochasticTensor s (Fin d₂))
    (X : StochasticTensor s (Fin d₀)) (operatorName : String) (phase : ExecutionPhase)
    (iteration : ℕ) (τ dMin : ℝ) (allFinite : Bool) (noExceptional : Bool := true) :
    θ × StochasticTensor s (Fin d₂) × KernelReport :=
  let thetaNext := update thetaCurr xDet yDet
  let Y := fHat thetaNext X
  (thetaNext, Y,
    KernelReport.ofTensor operatorName phase iteration hd₂ τ Y dMin allFinite noExceptional)

/-- Definitional expansion of `shadowStep`. -/
theorem shadowStep_def {θ x y : Type*} {s d₀ d₂ : ℕ} (hd₂ : 0 < d₂)
    (update : θ → x → y → θ) (thetaCurr : θ) (xDet : x) (yDet : y)
    (fHat : θ → StochasticTensor s (Fin d₀) → StochasticTensor s (Fin d₂))
    (X : StochasticTensor s (Fin d₀)) (operatorName : String) (phase : ExecutionPhase)
    (iteration : ℕ) (τ dMin : ℝ) (allFinite noExceptional : Bool) :
    shadowStep hd₂ update thetaCurr xDet yDet fHat X
        operatorName phase iteration τ dMin allFinite noExceptional =
      let thetaNext := update thetaCurr xDet yDet
      let Y := fHat thetaNext X
      (thetaNext, Y, KernelReport.ofTensor operatorName phase iteration hd₂ τ Y dMin allFinite
        noExceptional) := by rfl

/-- Optimization invariance under shadow evaluation: the returned parameter state depends only on
`update thetaCurr xDet yDet` and is invariant to the stochastic shadow inputs `X` and `fHat`,
while the emitted report obeys `minDigits ≤ avgDigits ≤ maxDigits` and threshold equivalence. -/
theorem shadowStep_param_independent {θ x y : Type*} {s d₀ d₂ : ℕ} (hd₂ : 0 < d₂)
    (update : θ → x → y → θ) (thetaCurr : θ) (xDet : x) (yDet : y)
    (fHat₁ fHat₂ : θ → StochasticTensor s (Fin d₀) → StochasticTensor s (Fin d₂))
    (X₁ X₂ : StochasticTensor s (Fin d₀)) (operatorName : String) (phase : ExecutionPhase)
    (iteration : ℕ) (τ dMin : ℝ) (allFinite noExceptional : Bool) :
    let res₁ := shadowStep hd₂ update thetaCurr xDet yDet fHat₁ X₁
      operatorName phase iteration τ dMin allFinite noExceptional
    let res₂ := shadowStep hd₂ update thetaCurr xDet yDet fHat₂ X₂
      operatorName phase iteration τ dMin allFinite noExceptional
    res₁.1 = update thetaCurr xDet yDet ∧ res₁.1 = res₂.1 ∧
      res₁.2.2.minDigits ≤ res₁.2.2.avgDigits ∧ res₁.2.2.avgDigits ≤ res₁.2.2.maxDigits ∧
      (res₁.2.2.stable = true ↔
        allFinite = true ∧ noExceptional = true ∧ dMin ≤ res₁.2.2.avgDigits) := by
  intro res₁ res₂
  dsimp only [res₁, res₂]; rw [shadowStep_def, shadowStep_def]; dsimp only
  rw [KernelReport.ofTensor_def]
  have hord := KernelReport.ofDigits_min_le_avg_le_max operatorName phase iteration hd₂
    ((fHat₁ (update thetaCurr xDet yDet) X₁).digitField τ) dMin allFinite noExceptional
  have hst := KernelReport.ofDigits_stable_iff operatorName phase iteration hd₂
    ((fHat₁ (update thetaCurr xDet yDet) X₁).digitField τ) dMin allFinite noExceptional
  exact ⟨rfl, rfl, hord.1, hord.2, hst⟩

end ShadowEvaluation

/-! ### 4. Concrete Two-Layer ReLU MLP Instantiation of `CompGraph` -/

section TwoLayerMlpGraph

/-- Euclidean vertex spaces `EuclideanSpace ℝ (Fin _)` for the 4-node two-layer ReLU MLP. -/
abbrev twoLayerMlpSpace (d₀ d₁ d₂ : ℕ) : Fin 4 → Type :=
  ![EuclideanSpace ℝ (Fin d₀), EuclideanSpace ℝ (Fin d₁),
    EuclideanSpace ℝ (Fin d₁), EuclideanSpace ℝ (Fin d₂)]

/-- Parameter/state types at each node of the 4-node two-layer ReLU MLP. -/
abbrev twoLayerMlpState (d₀ d₁ d₂ : ℕ) : Fin 4 → Type :=
  ![EuclideanSpace ℝ (Fin d₀), NeuralNetwork.AffineLayer d₀ d₁,
    Unit, NeuralNetwork.AffineLayer d₁ d₂]

/-- Concrete 4-node `CompGraph 4` instantiation of the two-layer ReLU MLP
`x ↦ L₂.weight *ᵥ (relu ∘ (L₁.weight *ᵥ x + L₁.bias)) + L₂.bias`. -/
@[expose]
noncomputable def twoLayerMlpGraph {d₀ d₁ d₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin d₀))
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂) :
    CompGraph 4 where
  Space := twoLayerMlpSpace d₀ d₁ d₂
  instNorm := fun
    | ⟨0, _⟩ => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin d₀)))
    | ⟨1, _⟩ => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin d₁)))
    | ⟨2, _⟩ => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin d₁)))
    | ⟨3, _⟩ => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin d₂)))
  State := twoLayerMlpState d₀ d₁ d₂
  preds := fun
    | ⟨0, _⟩ => ∅ | ⟨1, _⟩ => {⟨0, Nat.zero_lt_succ 0⟩}
    | ⟨2, _⟩ => {⟨1, Nat.lt_succ_self 1⟩} | ⟨3, _⟩ => {⟨2, Nat.lt_succ_self 2⟩}
  theta := fun | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => L₁ | ⟨2, _⟩ => () | ⟨3, _⟩ => L₂
  op := fun
    | ⟨0, _⟩ => fun _ θ ↦ θ
    | ⟨1, _⟩ => fun u θ ↦ WithLp.toLp 2 ((θ : NeuralNetwork.AffineLayer d₀ d₁).eval
        (u ⟨0, Nat.zero_lt_succ 0⟩ : EuclideanSpace ℝ (Fin d₀)).ofLp)
    | ⟨2, _⟩ => fun u _ ↦ WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu
        (u ⟨1, Nat.lt_succ_self 1⟩ : EuclideanSpace ℝ (Fin d₁)).ofLp)
    | ⟨3, _⟩ => fun u θ ↦ WithLp.toLp 2 ((θ : NeuralNetwork.AffineLayer d₁ d₂).eval
        (u ⟨2, Nat.lt_succ_self 2⟩ : EuclideanSpace ℝ (Fin d₁)).ofLp)

/-- Equivalent `NeuralNetwork.ANN` representation of the two-layer MLP `(L₁, L₂)`. -/
@[expose]
def twoLayerMlpANN {d₀ d₁ d₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂) :
    NeuralNetwork.ANN :=
  ⟨d₀, d₂, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩

private lemma twoLayerMlpGraph_op_zero {d₀ d₁ d₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin d₀))
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (u)
    (θ : (twoLayerMlpGraph x₀ L₁ L₂).State 0) : (twoLayerMlpGraph x₀ L₁ L₂).op 0 u θ = θ := rfl

private lemma twoLayerMlpGraph_op_one {d₀ d₁ d₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin d₀))
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (u)
    (θ : (twoLayerMlpGraph x₀ L₁ L₂).State 1) : (twoLayerMlpGraph x₀ L₁ L₂).op 1 u θ =
      WithLp.toLp 2 (θ.eval (u ⟨0, Nat.zero_lt_succ 0⟩).ofLp) := rfl

private lemma twoLayerMlpGraph_op_two {d₀ d₁ d₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin d₀))
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (u)
    (θ : (twoLayerMlpGraph x₀ L₁ L₂).State 2) : (twoLayerMlpGraph x₀ L₁ L₂).op 2 u θ =
      WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu
        (u ⟨1, Nat.lt_succ_self 1⟩).ofLp) := rfl

private lemma twoLayerMlpGraph_op_three {d₀ d₁ d₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin d₀))
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (u)
    (θ : (twoLayerMlpGraph x₀ L₁ L₂).State 3) : (twoLayerMlpGraph x₀ L₁ L₂).op 3 u θ =
      WithLp.toLp 2 (θ.eval (u ⟨2, Nat.lt_succ_self 2⟩).ofLp) := rfl

/-- `twoLayerMlpGraph` satisfies predecessor locality `CompGraph.RespectsPreds`. -/
theorem respectsPreds_twoLayerMlpGraph {d₀ d₁ d₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d₀)) (L₁ : NeuralNetwork.AffineLayer d₀ d₁)
    (L₂ : NeuralNetwork.AffineLayer d₁ d₂) :
    (twoLayerMlpGraph x₀ L₁ L₂).RespectsPreds := by
  rw [CompGraph.respectsPreds_iff]; intro v θ x y hxy; rcases v with ⟨_ | _ | _ | _ | k, hk⟩
  · rfl
  · change (twoLayerMlpGraph x₀ L₁ L₂).op 1 x θ = (twoLayerMlpGraph x₀ L₁ L₂).op 1 y θ
    rw [twoLayerMlpGraph_op_one, twoLayerMlpGraph_op_one,
      hxy ⟨0, Nat.zero_lt_succ 0⟩ (Finset.mem_singleton_self _)]
  · change (twoLayerMlpGraph x₀ L₁ L₂).op 2 x θ = (twoLayerMlpGraph x₀ L₁ L₂).op 2 y θ
    rw [twoLayerMlpGraph_op_two, twoLayerMlpGraph_op_two,
      hxy ⟨1, Nat.lt_succ_self 1⟩ (Finset.mem_singleton_self _)]
  · change (twoLayerMlpGraph x₀ L₁ L₂).op 3 x θ = (twoLayerMlpGraph x₀ L₁ L₂).op 3 y θ
    rw [twoLayerMlpGraph_op_three, twoLayerMlpGraph_op_three,
      hxy ⟨2, Nat.lt_succ_self 2⟩ (Finset.mem_singleton_self _)]
  · omega

/-- Exact evaluation of `twoLayerMlpGraph` at all four nodes, agreeing at output node `3` with
`W₂ *ᵥ (relu ∘ (W₁ *ᵥ x₀ + b₁)) + b₂` and with `(twoLayerMlpANN L₁ L₂).realize relu`. -/
theorem twoLayerMlpGraph_eval {d₀ d₁ d₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin d₀))
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂) :
    let G := twoLayerMlpGraph x₀ L₁ L₂
    G.eval 0 = x₀ ∧ G.eval 1 = WithLp.toLp 2 (L₁.eval x₀.ofLp) ∧
      G.eval 2 = WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x₀.ofLp)) ∧
      G.eval 3 = WithLp.toLp 2
        (L₂.weight.mulVec (NeuralNetwork.relu ∘ (L₁.weight.mulVec x₀.ofLp + L₁.bias)) + L₂.bias) ∧
      G.eval 3 = WithLp.toLp 2 ((twoLayerMlpANN L₁ L₂).realize NeuralNetwork.relu x₀.ofLp) := by
  intro G
  have h0 : G.eval 0 = x₀ := by rw [CompGraph.eval_eq, twoLayerMlpGraph_op_zero]; rfl
  have h1 : G.eval 1 = WithLp.toLp 2 (L₁.eval x₀.ofLp) := by
    rw [CompGraph.eval_eq, twoLayerMlpGraph_op_one]
    change WithLp.toLp 2 (L₁.eval (G.eval 0).ofLp) = _; rw [h0]
  have h2 : G.eval 2 =
      WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x₀.ofLp)) := by
    rw [CompGraph.eval_eq, twoLayerMlpGraph_op_two]
    change WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (G.eval 1).ofLp) = _; rw [h1]
  have h3_ann : G.eval 3 =
      WithLp.toLp 2 ((twoLayerMlpANN L₁ L₂).realize NeuralNetwork.relu x₀.ofLp) := by
    rw [CompGraph.eval_eq, twoLayerMlpGraph_op_three]
    change WithLp.toLp 2 (L₂.eval (G.eval 2).ofLp) = _; rw [h2]; simp [twoLayerMlpANN]
  refine ⟨h0, h1, h2, ?_, h3_ann⟩
  rw [h3_ann]; simp only [twoLayerMlpANN, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_def]; congr 1

private lemma lipschitzWith_euclidAffine {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    LipschitzWith ‖L.weight‖₊
      (fun x : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (L.eval x.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
  rw [show WithLp.toLp 2 (L.eval x.ofLp) - WithLp.toLp 2 (L.eval y.ofLp) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (L.weight.mulVec (x - y).ofLp) by
    apply WithLp.ofLp_injective 2; ext i
    simp [NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec_sub]]
  exact L.weight.l2_opNorm_mulVec (x - y)

private lemma lipschitzWith_euclidRelu (d : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu x.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, NeuralNetwork.multidimAct_apply, Real.norm_eq_abs, sq_abs]
  have hlip := NeuralNetwork.lipschitzWith_relu.dist_le_mul (x.ofLp i) (y.ofLp i)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
  rw [← sq_abs (NeuralNetwork.relu (x.ofLp i) - NeuralNetwork.relu (y.ofLp i)),
    ← sq_abs (x.ofLp i - y.ofLp i)]
  exact pow_le_pow_left₀ (abs_nonneg _) hlip 2

/-- Downstream Lipschitz constants `(‖W₂‖₊ * ‖W₁‖₊, ‖W₂‖₊, ‖W₂‖₊, 1)` for `twoLayerMlpGraph`. -/
noncomputable def twoLayerMlpLip {d₀ d₁ d₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂) : Fin 4 → ℝ≥0 :=
  ![‖L₂.weight‖₊ * ‖L₁.weight‖₊, ‖L₂.weight‖₊, ‖L₂.weight‖₊, 1]

/-- Definitional expansion of `twoLayerMlpLip`. -/
theorem twoLayerMlpLip_def {d₀ d₁ d₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂) :
    twoLayerMlpLip L₁ L₂ =
      ![‖L₂.weight‖₊ * ‖L₁.weight‖₊, ‖L₂.weight‖₊, ‖L₂.weight‖₊, 1] := by rfl

/-- Global downstream Lipschitzness for `twoLayerMlpGraph` at every cut node `p : Fin 4` under
`Matrix.Norms.L2Operator`. -/
theorem lipschitzWith_twoLayerMlpGraph_downstream {d₀ d₁ d₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d₀)) (L₁ : NeuralNetwork.AffineLayer d₀ d₁)
    (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (opTilde) (P : Finset (Fin 4)) (p : Fin 4) :
    LipschitzWith (twoLayerMlpLip L₁ L₂ p)
      (fun z ↦ (twoLayerMlpGraph x₀ L₁ L₂).downstreamEval opTilde P p z 3) := by
  let G := twoLayerMlpGraph x₀ L₁ L₂
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by fin_cases p <;> simp
  rcases hp with rfl | rfl | rfl | rfl
  · have hd0 : ∀ z : EuclideanSpace ℝ (Fin d₀), G.downstreamEval opTilde P 0 z 3 =
        WithLp.toLp 2 (L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval z.ofLp))) :=
      fun z ↦ by
        have hz1 : G.downstreamEval opTilde P 0 z 1 = WithLp.toLp 2 (L₁.eval z.ofLp) := by
          rw [G.downstreamEval_of_gt opTilde P 0 z (by decide), twoLayerMlpGraph_op_one]
          change WithLp.toLp 2 (L₁.eval (G.downstreamEval opTilde P 0 z 0).ofLp) = _
          rw [G.downstreamEval_self opTilde P 0 z]
        have hz2 : G.downstreamEval opTilde P 0 z 2 =
            WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval z.ofLp)) := by
          rw [G.downstreamEval_of_gt opTilde P 0 z (by decide), twoLayerMlpGraph_op_two]
          change WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu
            (G.downstreamEval opTilde P 0 z 1).ofLp) = _; rw [hz1]
        rw [G.downstreamEval_of_gt opTilde P 0 z (by decide), twoLayerMlpGraph_op_three]
        change WithLp.toLp 2 (L₂.eval (G.downstreamEval opTilde P 0 z 2).ofLp) = _; rw [hz2]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hle := (((lipschitzWith_euclidAffine L₂).comp (lipschitzWith_euclidRelu d₁)).comp
      (lipschitzWith_euclidAffine L₁)).dist_le_mul (x : EuclideanSpace ℝ (Fin d₀)) y
    dsimp only [Function.comp_apply] at hle
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_one, mul_one] at hle
    change dist (G.downstreamEval opTilde P 0 x 3) (G.downstreamEval opTilde P 0 y 3) ≤ _
    rw [hd0 x, hd0 y, twoLayerMlpLip_def, Matrix.cons_val_zero, NNReal.coe_mul]; exact hle
  · have hd1 : ∀ z : EuclideanSpace ℝ (Fin d₁), G.downstreamEval opTilde P 1 z 3 =
        WithLp.toLp 2 (L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu z.ofLp)) := fun z ↦ by
      have hz2 : G.downstreamEval opTilde P 1 z 2 =
          WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu z.ofLp) := by
        rw [G.downstreamEval_of_gt opTilde P 1 z (by decide), twoLayerMlpGraph_op_two]
        change WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu
          (G.downstreamEval opTilde P 1 z 1).ofLp) = _; rw [G.downstreamEval_self opTilde P 1 z]
      rw [G.downstreamEval_of_gt opTilde P 1 z (by decide), twoLayerMlpGraph_op_three]
      change WithLp.toLp 2 (L₂.eval (G.downstreamEval opTilde P 1 z 2).ofLp) = _; rw [hz2]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hle := ((lipschitzWith_euclidAffine L₂).comp (lipschitzWith_euclidRelu d₁)).dist_le_mul
      (x : EuclideanSpace ℝ (Fin d₁)) y
    dsimp only [Function.comp_apply] at hle
    rw [NNReal.coe_mul, NNReal.coe_one, mul_one] at hle
    change dist (G.downstreamEval opTilde P 1 x 3) (G.downstreamEval opTilde P 1 y 3) ≤ _
    rw [hd1 x, hd1 y, twoLayerMlpLip_def, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hle
  · have hd2 : ∀ z : EuclideanSpace ℝ (Fin d₁),
        G.downstreamEval opTilde P 2 z 3 = WithLp.toLp 2 (L₂.eval z.ofLp) := fun z ↦ by
      rw [G.downstreamEval_of_gt opTilde P 2 z (by decide), twoLayerMlpGraph_op_three]
      change WithLp.toLp 2 (L₂.eval (G.downstreamEval opTilde P 2 z 2).ofLp) = _
      rw [G.downstreamEval_self opTilde P 2 z]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (G.downstreamEval opTilde P 2 x 3) (G.downstreamEval opTilde P 2 y 3) ≤ _
    rw [hd2 x, hd2 y, twoLayerMlpLip_def]
    exact (lipschitzWith_euclidAffine L₂).dist_le_mul (x : EuclideanSpace ℝ (Fin d₁)) y
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [G.downstreamEval_self opTilde P 3 x, G.downstreamEval_self opTilde P 3 y,
      twoLayerMlpLip_def]; simp

/-- Scalar-coordinate downstream Lipschitzness for `twoLayerMlpGraph` at any output coordinate
`k : Fin d₂` and cut node `p : Fin 4` under `Matrix.Norms.L2Operator`. -/
theorem lipschitzWith_coord_twoLayerMlpGraph_downstream {d₀ d₁ d₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d₀)) (L₁ : NeuralNetwork.AffineLayer d₀ d₁)
    (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (opTilde) (P : Finset (Fin 4))
    (p : Fin 4) (k : Fin d₂) :
    LipschitzWith (twoLayerMlpLip L₁ L₂ p)
      (fun z ↦ ((twoLayerMlpGraph x₀ L₁ L₂).downstreamEval opTilde P p z 3).ofLp k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let u : EuclideanSpace ℝ (Fin d₂) := (twoLayerMlpGraph x₀ L₁ L₂).downstreamEval opTilde P p x 3
  let v : EuclideanSpace ℝ (Fin d₂) := (twoLayerMlpGraph x₀ L₁ L₂).downstreamEval opTilde P p y 3
  have hcoord : dist (u.ofLp k) (v.ofLp k) ≤ ‖u - v‖ := by
    rw [Real.dist_eq, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (u - v) k
  have hvec := (lipschitzWith_twoLayerMlpGraph_downstream x₀ L₁ L₂ opTilde P p).dist_le_mul x y
  rw [dist_eq_norm] at hvec; exact hcoord.trans hvec

/-- Global perturbation bound for `twoLayerMlpGraph` over any perturbed vertex subset `P`. -/
theorem norm_perturbedEval_sub_eval_twoLayerMlpGraph_le {d₀ d₁ d₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d₀)) (L₁ : NeuralNetwork.AffineLayer d₀ d₁)
    (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (opTilde) (P : Finset (Fin 4)) :
    ‖(twoLayerMlpGraph x₀ L₁ L₂).perturbedEval opTilde P 3 -
        (twoLayerMlpGraph x₀ L₁ L₂).eval 3‖ ≤
      ∑ p ∈ P, (twoLayerMlpLip L₁ L₂ p : ℝ) *
        ‖(twoLayerMlpGraph x₀ L₁ L₂).stepJump opTilde P p‖ :=
  (twoLayerMlpGraph x₀ L₁ L₂).norm_perturbedEval_sub_eval_le_of_lipschitzWith opTilde P 3
    (twoLayerMlpLip L₁ L₂) fun p _ ↦
      lipschitzWith_twoLayerMlpGraph_downstream x₀ L₁ L₂ opTilde P p

/-- GEMM-layer perturbation specialization (`P = {1, 3}`) for `twoLayerMlpGraph`. -/
theorem norm_perturbedEval_gemm_twoLayerMlpGraph_le {d₀ d₁ d₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d₀)) (L₁ : NeuralNetwork.AffineLayer d₀ d₁)
    (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (opTilde) :
    let G := twoLayerMlpGraph x₀ L₁ L₂
    ‖G.perturbedEval opTilde {1, 3} 3 - G.eval 3‖ ≤
      ‖L₂.weight‖ * ‖G.stepJump opTilde {1, 3} 1‖ + ‖G.stepJump opTilde {1, 3} 3‖ := by
  intro G
  refine (norm_perturbedEval_sub_eval_twoLayerMlpGraph_le x₀ L₁ L₂ opTilde {1, 3}).trans_eq ?_
  dsimp only [G]; rw [Finset.sum_pair (by decide), twoLayerMlpLip_def]; simp

/-- Concrete non-vacuity and sharpness witness for `twoLayerMlpGraph` attaining equality `6 = 5 + 1`
in the Lipschitz-weighted bound while strictly exceeding the unweighted jump sum `2`. -/
theorem twoLayerMlpGraph_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let L₁ : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩
    let L₂ : NeuralNetwork.AffineLayer 2 1 := ⟨Matrix.of ![![5, 0]], 0⟩
    let G := twoLayerMlpGraph x₀ L₁ L₂
    let shift₁ : G.Space 1 := (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
    let shift₃ : G.Space 3 := (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))
    let opTilde :
        (v : Fin 4) → ((u : {u : Fin 4 // u < v}) → G.Space u.1) → G.State v → G.Space v :=
      fun
        | ⟨0, _⟩ => G.op 0 | ⟨1, _⟩ => fun u θ ↦ G.op 1 u θ + shift₁
        | ⟨2, _⟩ => G.op 2 | ⟨3, _⟩ => fun u θ ↦ G.op 3 u θ + shift₃
    ‖L₂.weight‖ = 5 ∧ ‖G.stepJump opTilde {1, 3} 1‖ = 1 ∧
      ‖G.stepJump opTilde {1, 3} 3‖ = 1 ∧
      ‖G.perturbedEval opTilde {1, 3} 3 - G.eval 3‖ = 6 ∧
      ‖G.perturbedEval opTilde {1, 3} 3 - G.eval 3‖ =
        ‖L₂.weight‖ * ‖G.stepJump opTilde {1, 3} 1‖ + ‖G.stepJump opTilde {1, 3} 3‖ ∧
      ∑ p ∈ ({1, 3} : Finset (Fin 4)), ‖G.stepJump opTilde {1, 3} p‖ <
        ‖G.perturbedEval opTilde {1, 3} 3 - G.eval 3‖ := by
  intro x₀ L₁ L₂ G shift₁ shift₃ opTilde
  have hns1 : ‖shift₁‖ = 1 := by
    change ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hns3 : ‖shift₃‖ = 1 := by
    change ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
  have hW2_norm : ‖L₂.weight‖ = 5 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hv0 : |v.ofLp 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      have hcoord :
          (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) L₂.weight) v).ofLp 0 =
            5 * v.ofLp 0 := by
        change L₂.weight.mulVec v.ofLp 0 = 5 * v.ofLp 0
        simp [L₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change ‖(((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) L₂.weight) v).ofLp
          0‖ ^ 2 ≤ (5 * ‖v‖) ^ 2
      rw [hcoord, Real.norm_eq_abs, sq_abs]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hv0 2, sq_abs (v.ofLp 0)]
    · have hle := L₂.weight.l2_opNorm_mulVec (WithLp.toLp 2 ![1, 0])
      have hval : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
          (L₂.weight.mulVec (WithLp.toLp 2 ![1, 0]).ofLp)‖ = 5 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [L₂]
      rw [show ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 from hns1,
        mul_one, hval] at hle; exact hle
  have hj1 : ‖G.stepJump opTilde {1, 3} 1‖ = 1 := by
    rw [CompGraph.stepJump_def, show opTilde 1
      (fun u ↦ G.hybridEval opTilde {1, 3} (1 : Fin 4).1 u.1) (G.theta 1) -
      G.op 1 (fun u ↦ G.hybridEval opTilde {1, 3} (1 : Fin 4).1 u.1) (G.theta 1) = shift₁ by
        change (G.op 1 _ _ + shift₁) - G.op 1 _ _ = shift₁; abel, hns1]
  have hj3 : ‖G.stepJump opTilde {1, 3} 3‖ = 1 := by
    rw [CompGraph.stepJump_def, show opTilde 3
      (fun u ↦ G.hybridEval opTilde {1, 3} (3 : Fin 4).1 u.1) (G.theta 3) -
      G.op 3 (fun u ↦ G.hybridEval opTilde {1, 3} (3 : Fin 4).1 u.1) (G.theta 3) = shift₃ by
        change (G.op 3 _ _ + shift₃) - G.op 3 _ _ = shift₃; abel, hns3]
  have heval3 : G.eval 3 = (WithLp.toLp 2 ![5] : G.Space 3) := by
    change (G.eval 3 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![5]
    rw [(twoLayerMlpGraph_eval x₀ L₁ L₂).2.2.2.1]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [x₀, L₁, L₂, dotProduct, Fin.sum_univ_two, NeuralNetwork.relu_eq_self_of_nonneg]
  have hp0 : G.perturbedEval opTilde {1, 3} 0 = x₀ := by
    rw [G.perturbedEval_of_not_mem opTilde (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)))]
    rfl
  have hp1 : G.perturbedEval opTilde {1, 3} 1 = (WithLp.toLp 2 ![2, 0] : G.Space 1) := by
    rw [G.perturbedEval_of_mem opTilde (by decide : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)))]
    change G.op 1 _ _ + shift₁ = _; rw [twoLayerMlpGraph_op_one, show G.perturbedEval opTilde
      {1, 3} (⟨0, Nat.zero_lt_succ 0⟩ : {u : Fin 4 // u < 1}).1 = x₀ from hp0]
    have hsum₁ : (WithLp.toLp 2 (L₁.eval x₀.ofLp) : EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 ![1, 0] = WithLp.toLp 2 ![2, 0] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · simp [x₀, L₁, NeuralNetwork.AffineLayer.eval_def]; norm_num
      · simp [x₀, L₁, NeuralNetwork.AffineLayer.eval_def]
    exact hsum₁
  have hp2 : G.perturbedEval opTilde {1, 3} 2 = (WithLp.toLp 2 ![2, 0] : G.Space 2) := by
    rw [G.perturbedEval_of_not_mem opTilde (by decide : (2 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      twoLayerMlpGraph_op_two, show G.perturbedEval opTilde {1, 3}
        (⟨1, Nat.lt_succ_self 1⟩ : {u : Fin 4 // u < 2}).1 = WithLp.toLp 2 ![2, 0] from hp1]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · simp [NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_eq_self_of_nonneg]
    · simp [NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_zero]
  have hp3 : G.perturbedEval opTilde {1, 3} 3 = (WithLp.toLp 2 ![11] : G.Space 3) := by
    rw [G.perturbedEval_of_mem opTilde (by decide : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)))]
    change G.op 3 _ _ + shift₃ = _; rw [twoLayerMlpGraph_op_three, show G.perturbedEval opTilde
      {1, 3} (⟨2, Nat.lt_succ_self 2⟩ : {u : Fin 4 // u < 3}).1 = WithLp.toLp 2 ![2, 0] from hp2]
    have hsum₃ : (WithLp.toLp 2 (L₂.eval (WithLp.toLp 2 ![2, 0]).ofLp) : EuclideanSpace ℝ (Fin 1)) +
        WithLp.toLp 2 ![1] = WithLp.toLp 2 ![11] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      simp [L₂, NeuralNetwork.AffineLayer.eval_def]; norm_num
    exact hsum₃
  have hdiff_norm : ‖G.perturbedEval opTilde {1, 3} 3 - G.eval 3‖ = 6 := by
    rw [hp3, heval3]
    have h6 : ‖(WithLp.toLp 2 ![11] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![5]‖ = 6 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]; norm_num
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h6
  refine ⟨hW2_norm, hj1, hj3, hdiff_norm, ?_, ?_⟩
  · rw [hdiff_norm, hW2_norm, hj1, hj3]; norm_num
  · rw [Finset.sum_pair (by decide), hj1, hj3, hdiff_norm]; norm_num

end TwoLayerMlpGraph

end Papers.arxiv_2607_25494
