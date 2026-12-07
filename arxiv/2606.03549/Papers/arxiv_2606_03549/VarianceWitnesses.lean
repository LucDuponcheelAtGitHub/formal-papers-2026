module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_03549.DeltaMethod
public import Papers.arxiv_2606_03549.EnsembleVariance
public import Papers.arxiv_2606_03549.FoldedNormalAsymptotics
public import Papers.arxiv_2606_03549.PowerLawLimit
public import Papers.arxiv_2606_03549.RademacherWalk
public import Papers.arxiv_2606_03549.VarianceAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_03549.GaussianCoupling
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Constructive Non-Gaussian Nested Random Forest Witnesses

This module constructs an explicit, genuinely non-Gaussian nested Random Forest sequence on the
infinite Rademacher product probability space `((ℕ → ℝ), rademacherProduct)` over
`TauCeti.Probability.rademacherMeasure` and proves that it satisfies all hypotheses and conclusions
of the asymptotic relative variance theorems from Section 3.3 and the Appendix of Porvatov,
Dukhovny, and Lange, *How Many Trees in a Random Forest? A Revisited Approach With Plateau Search
and Optuna Integration* (`arXiv:2606.03549v2`):

- Baseline forest `rademacherSB B` (`B + 1` trees) and enlarged forest `rademacherSR B`
  (`R(B) = 2 * (B + 1)` trees, `sf = 2`), with `S_∞ = 10`, `c = 1`, `γ = 1`, `v = 1`, `δ = 9`.
- `rademacher_not_gaussian`: `relDiff (rademacherSB B) (rademacherSR B)` is genuinely non-Gaussian
  for every `B : ℕ`.
- `rademacher_tendstoInDistribution_relDiff`: canonical distributional convergence
  (`MeasureTheory.TendstoInDistribution`) of the standardized signed relative error to `𝒩(0, 1)`.
- `rademacher_variance_relDiff_isEquivalent`: signed relative variance asymptotics
  `Var[(S_R - S_B) / S_B] ~ (1 / 10²) * ((1 - 2⁻¹) / B)`.
- `rademacher_variance_abs_relDiff_isEquivalent` and
  `rademacher_variance_abs_relDiff_isEquivalent_via_clt`: absolute relative variance asymptotics
  `Var[|(S_R - S_B) / S_B|] ~ (1 - 2 / π) * (1 / 10²) * ((1 - 2⁻¹) / B)` proved both via exact
  random-walk absolute moments + Stirling's formula and via canonical CLT distributional
  convergence.

## Main declarations

- `Papers.«arxiv-2606.03549».rademacherBaseTree`, `Papers.«arxiv-2606.03549».rademacherSB`,
  `Papers.«arxiv-2606.03549».rademacherR`, `Papers.«arxiv-2606.03549».rademacherSR`,
  `Papers.«arxiv-2606.03549».rademacherMeanCurve`: nested Rademacher Random Forest witness and
  its exact power-law mean trajectory.
- `Papers.«arxiv-2606.03549».ae_lb_rademacherSB`,
  `Papers.«arxiv-2606.03549».memLp_rademacherSB_four`,
  `Papers.«arxiv-2606.03549».memLp_rademacherSR_four`,
  `Papers.«arxiv-2606.03549».integral_rademacherSB`,
  `Papers.«arxiv-2606.03549».integral_rademacherSR`,
  `Papers.«arxiv-2606.03549».hasPowerLawTail_rademacherMeanCurve`,
  `Papers.«arxiv-2606.03549».isLittleO_fourth_moment_rademacherSB`,
  `Papers.«arxiv-2606.03549».isLittleO_fourth_moment_rademacherSR`,
  `Papers.«arxiv-2606.03549».rademacher_hasFirstOrderVarScalingNat`,
  `Papers.«arxiv-2606.03549».tendsto_rademacherR_div`: verification of all moment, tail, and
  scaling hypotheses.
- `Papers.«arxiv-2606.03549».rademacher_not_gaussian`: proof that the signed relative difference
  of the Rademacher nested forest is non-Gaussian for every `B : ℕ`.
- `Papers.«arxiv-2606.03549».rademacher_tendstoInDistribution_relDiff`: asymptotic normality
  (`TendstoInDistribution` to `𝒩(0, 1)`) of the standardized signed relative error.
- `Papers.«arxiv-2606.03549».rademacher_variance_relDiff_isEquivalent`,
  `Papers.«arxiv-2606.03549».rademacher_variance_abs_relDiff_isEquivalent`,
  `Papers.«arxiv-2606.03549».rademacher_variance_abs_relDiff_isEquivalent_via_clt`: full
  instantiations of the signed and absolute relative variance asymptotics on the non-Gaussian
  Rademacher nested forest witness.

## Source correspondence

- `main.tex`:
  - Section 3.3 (`\label{prop:delta_asymptotic}`, `\eqref{eq:prop2_signed}`,
    `\label{prop:absolute_variance}`, `\eqref{eq:prop3_main}`, lines 1093–1147) and Appendix
    (lines 1842–1930).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_03549

open TauCeti.Probability (rademacherMeasure)

/-- Base tree predictors on `(ℕ → ℝ)` with deterministic mean shift `11` on tree `0` and `10`
on trees `t ≥ 1`, perturbed by i.i.d. symmetric Rademacher noise `ω t`. -/
def rademacherBaseTree (t : ℕ) (ω : ℕ → ℝ) (_ : Unit) : ℝ :=
  (if t = 0 then 11 else 10) + ω t

/-- Unfolding formula for `rademacherBaseTree`. -/
theorem rademacherBaseTree_def (t : ℕ) (ω : ℕ → ℝ) (x : Unit) :
    rademacherBaseTree t ω x = (if t = 0 then 11 else 10) + ω t :=
  rfl

/-- Baseline nested Random Forest score `S_B(ω)` using `B + 1` Rademacher base trees. -/
def rademacherSB (B : ℕ) (ω : ℕ → ℝ) : ℝ :=
  rfPrediction (B + 1) (fun t ↦ rademacherBaseTree t.1 ω) ()

/-- Unfolding formula for `rademacherSB`. -/
theorem rademacherSB_def (B : ℕ) (ω : ℕ → ℝ) :
    rademacherSB B ω = rfPrediction (B + 1) (fun t ↦ rademacherBaseTree t.1 ω) () :=
  rfl

/-- Right ensemble size `R(B) = 2 * (B + 1)` with scale factor `sf = 2`. -/
def rademacherR (B : ℕ) : ℕ :=
  2 * (B + 1)

/-- Unfolding formula for `rademacherR`. -/
theorem rademacherR_def (B : ℕ) : rademacherR B = 2 * (B + 1) :=
  rfl

/-- Enlarged nested Random Forest score `S_R(ω)` using `R(B) = 2 * (B + 1)` Rademacher base
trees. -/
def rademacherSR (B : ℕ) (ω : ℕ → ℝ) : ℝ :=
  rfPrediction (rademacherR B) (fun t ↦ rademacherBaseTree t.1 ω) ()

/-- Unfolding formula for `rademacherSR`. -/
theorem rademacherSR_def (B : ℕ) (ω : ℕ → ℝ) :
    rademacherSR B ω = rfPrediction (rademacherR B) (fun t ↦ rademacherBaseTree t.1 ω) () :=
  rfl

/-- Exact continuous power-law mean trajectory `μ(T) = 10 + T⁻¹` for `T`-tree ensembles,
matching `𝔼[S_B] = μ(B + 1)` and `𝔼[S_R] = μ(R(B))` at all `B : ℕ`. -/
def rademacherMeanCurve (T : ℝ) : ℝ :=
  10 + T⁻¹

/-- Unfolding formula for `rademacherMeanCurve`. -/
theorem rademacherMeanCurve_def (T : ℝ) : rademacherMeanCurve T = 10 + T⁻¹ :=
  rfl

/-- Helper: power-law comparison `x^a = o(x^b)` as `x → ∞` for `a < b`. -/
private theorem rpow_isLittleO_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] (fun x : ℝ ↦ x ^ b) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx hb
    exact False.elim ((Real.rpow_pos_of_pos hx b).ne' hb)
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [neg_sub, Real.rpow_sub hx]

/-- Helper: any sequence `f : ℕ → ℝ` with `‖f B‖ ≤ 3 * (B + 1)^(-2)` satisfies
`f =o[atTop] (·⁻¹)`. -/
private theorem isLittleO_inv_of_norm_le_three_mul_succ_pow_neg_two {f : ℕ → ℝ}
    (hf : ∀ B : ℕ, ‖f B‖ ≤ 3 * ((B + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :
    f =o[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
  have hO1 : f =O[atTop] (fun B : ℕ ↦ ((B + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    refine isBigO_iff.mpr ⟨3, ?_⟩
    filter_upwards with B
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos B)) _).le]
    exact hf B
  have hO2 : (fun B : ℕ ↦ ((B + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-2 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have hB1_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hB1_pos _).le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hB1_pos.le,
      Real.rpow_neg hB_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (sq_pos_of_pos hB_pos) (by push_cast; nlinarith)
  have ho : (fun B : ℕ ↦ (B : ℝ) ^ (-2 : ℝ)) =o[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have h := (rpow_isLittleO_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)).comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_neg_one] using h
  exact (hO1.trans hO2).trans_isLittleO ho

/-- Helper: pointwise `[9, 12]` enclosure of `rfPrediction T` of `rademacherBaseTree` whenever
every coordinate takes values in `{1, -1}`. -/
private theorem rfPrediction_rademacherBaseTree_bounds {T : ℕ} (hT : 0 < T) {ω : ℕ → ℝ}
    (hω : ∀ k, ω k = 1 ∨ ω k = -1) :
    9 ≤ rfPrediction T (fun t ↦ rademacherBaseTree t.1 ω) () ∧
      rfPrediction T (fun t ↦ rademacherBaseTree t.1 ω) () ≤ 12 := by
  have hpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmem : ∀ t : Fin T,
      9 ≤ rademacherBaseTree t.1 ω () ∧ rademacherBaseTree t.1 ω () ≤ 12 := fun t ↦ by
    rw [rademacherBaseTree_def]
    rcases hω t.1 with ht | ht <;> split_ifs <;> constructor <;> linarith
  rw [rfPrediction_def, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · have hge : ∑ _ : Fin T, (9 : ℝ) ≤ ∑ t : Fin T, rademacherBaseTree t.1 ω () :=
      Finset.sum_le_sum fun t _ ↦ (hmem t).1
    simpa [mul_comm] using hge
  · have hle : ∑ t : Fin T, rademacherBaseTree t.1 ω () ≤ ∑ _ : Fin T, (12 : ℝ) :=
      Finset.sum_le_sum fun t _ ↦ (hmem t).2
    simpa [mul_comm] using hle

/-- Helper: algebraic decomposition of `rfPrediction T` of `rademacherBaseTree` for `T ≥ 1`
into `10 + 1 / T + rademacherWalk T ω / T`. -/
private theorem rfPrediction_rademacherBaseTree_eq {T : ℕ} (hT : 0 < T) (ω : ℕ → ℝ) :
    rfPrediction T (fun t ↦ rademacherBaseTree t.1 ω) () =
      10 + 1 / (T : ℝ) + rademacherWalk T ω / (T : ℝ) := by
  rw [rfPrediction_def, Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ rademacherBaseTree t ω ()) T]
  simp only [rademacherBaseTree_def, Finset.sum_add_distrib]
  have h0 : 0 ∈ Finset.range T := Finset.mem_range.mpr hT
  have hdet : (∑ t ∈ Finset.range T, (if t = 0 then (11 : ℝ) else 10)) = 10 * (T : ℝ) + 1 := by
    have hsplit : (∑ t ∈ Finset.range T, (if t = 0 then (11 : ℝ) else 10)) =
        ∑ t ∈ Finset.range T, ((10 : ℝ) + if t = 0 then 1 else 0) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> norm_num
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_ite_eq']
    simp only [h0, ↓reduceIte]
    ring
  rw [hdet, ← rademacherWalk_def]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  field_simp [hT_ne]

/-- Helper: measurability of `rfPrediction T` of `rademacherBaseTree` on `(ℕ → ℝ)`. -/
private theorem measurable_rfPrediction_rademacherBaseTree (T : ℕ) :
    Measurable (fun ω : ℕ → ℝ ↦ rfPrediction T (fun t ↦ rademacherBaseTree t.1 ω) ()) := by
  have heq : (fun ω : ℕ → ℝ ↦ rfPrediction T (fun t ↦ rademacherBaseTree t.1 ω) ()) =
      fun ω ↦ (∑ t : Fin T, ((if t.1 = 0 then (11 : ℝ) else 10) + ω t.1)) / (T : ℝ) := rfl
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun t _ ↦
    (measurable_const.add (measurable_pi_apply t.1))).div_const _

/-- Every base tree `rademacherBaseTree t` belongs to `Lᵖ(rademacherProduct)` for all
`p : ℝ≥0`. -/
private theorem memLp_rademacherBaseTree (t : ℕ) (p : ℝ≥0) :
    MemLp (fun ω ↦ rademacherBaseTree t ω ()) p rademacherProduct := by
  have hadd : (fun ω ↦ rademacherBaseTree t ω ()) =
      (fun _ : ℕ → ℝ ↦ if t = 0 then (11 : ℝ) else 10) + (fun ω ↦ ω t) := rfl
  rw [hadd]
  exact (memLp_const _).add (memLp_eval_rademacherProduct t p)

/-- Pairwise uncorrelatedness of `rademacherBaseTree` under `rademacherProduct`. -/
private theorem pairwise_cov_rademacherBaseTree :
    Pairwise (fun s t : ℕ ↦
      cov[fun ω ↦ rademacherBaseTree s ω (), fun ω ↦ rademacherBaseTree t ω ();
        rademacherProduct] = 0) := by
  intro s t hst
  have hind : IndepFun (fun ω : ℕ → ℝ ↦ rademacherBaseTree s ω ())
      (fun ω : ℕ → ℝ ↦ rademacherBaseTree t ω ()) rademacherProduct := by
    have hcoord := iIndepFun_eval_rademacherProduct.indepFun hst
    exact hcoord.comp (measurable_const_add _) (measurable_const_add _)
  exact hind.covariance_eq_zero (memLp_rademacherBaseTree s 2) (memLp_rademacherBaseTree t 2)

/-- Common variance `1` of `rademacherBaseTree` under `rademacherProduct`. -/
private theorem variance_rademacherBaseTree (t : ℕ) :
    Var[fun ω ↦ rademacherBaseTree t ω (); rademacherProduct] = 1 := by
  have heq : (fun ω ↦ rademacherBaseTree t ω ()) =
      fun ω ↦ (if t = 0 then (11 : ℝ) else 10) + ω t := rfl
  rw [heq, variance_const_add (memLp_eval_rademacherProduct t 2).aestronglyMeasurable,
    variance_rademacherProduct_eval t]

/-- Almost sure lower bound `9 ≤ rademacherSB B ω` for all `B : ℕ`. -/
theorem ae_lb_rademacherSB (B : ℕ) :
    ∀ᵐ ω ∂rademacherProduct, 9 ≤ rademacherSB B ω := by
  filter_upwards [ae_eq_one_or_neg_one_rademacherProduct] with ω hω
  rw [rademacherSB_def]
  exact (rfPrediction_rademacherBaseTree_bounds (by positivity : 0 < B + 1) hω).1

/-- Baseline nested forest `rademacherSB B` belongs to `L⁴(rademacherProduct)` for all `B : ℕ`. -/
theorem memLp_rademacherSB_four (B : ℕ) : MemLp (rademacherSB B) 4 rademacherProduct := by
  have hm : Measurable (rademacherSB B) := measurable_rfPrediction_rademacherBaseTree (B + 1)
  refine MemLp.of_bound hm.aestronglyMeasurable 12 ?_
  filter_upwards [ae_eq_one_or_neg_one_rademacherProduct] with ω hω
  obtain ⟨h9, h12⟩ := rfPrediction_rademacherBaseTree_bounds (by positivity : 0 < B + 1) hω
  rw [Real.norm_eq_abs, rademacherSB_def, abs_le]
  exact ⟨by linarith, h12⟩

/-- Enlarged nested forest `rademacherSR B` belongs to `L⁴(rademacherProduct)` for all `B : ℕ`. -/
theorem memLp_rademacherSR_four (B : ℕ) : MemLp (rademacherSR B) 4 rademacherProduct := by
  have hR_pos : 0 < rademacherR B := by
    rw [rademacherR_def]
    positivity
  have hm : Measurable (rademacherSR B) :=
    measurable_rfPrediction_rademacherBaseTree (rademacherR B)
  refine MemLp.of_bound hm.aestronglyMeasurable 12 ?_
  filter_upwards [ae_eq_one_or_neg_one_rademacherProduct] with ω hω
  obtain ⟨h9, h12⟩ := rfPrediction_rademacherBaseTree_bounds hR_pos hω
  rw [Real.norm_eq_abs, rademacherSR_def, abs_le]
  exact ⟨by linarith, h12⟩

/-- Exact conditional expectation `𝔼[S_B] = rademacherMeanCurve (B + 1)` for all `B : ℕ`. -/
theorem integral_rademacherSB (B : ℕ) :
    rademacherProduct[rademacherSB B] = rademacherMeanCurve ((B + 1 : ℕ) : ℝ) := by
  have heq : rademacherSB B =
      fun ω ↦ (10 + 1 / ((B + 1 : ℕ) : ℝ)) +
        ((B + 1 : ℕ) : ℝ)⁻¹ * rademacherWalk (B + 1) ω := by
    ext ω
    rw [rademacherSB_def, rfPrediction_rademacherBaseTree_eq (by positivity : 0 < B + 1) ω]
    ring
  rw [heq, integral_add (integrable_const _)
      (((memLp_rademacherWalk (B + 1) 2).integrable one_le_two).const_mul _),
    integral_const_mul, integral_rademacherWalk (B + 1), mul_zero, add_zero, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, rademacherMeanCurve_def]
  ring

/-- Exact conditional expectation `𝔼[S_R] = rademacherMeanCurve (R B)` for all `B : ℕ`. -/
theorem integral_rademacherSR (B : ℕ) :
    rademacherProduct[rademacherSR B] = rademacherMeanCurve (rademacherR B : ℝ) := by
  have hR_pos : 0 < rademacherR B := by
    rw [rademacherR_def]
    positivity
  have heq : rademacherSR B =
      fun ω ↦ (10 + 1 / ((rademacherR B : ℕ) : ℝ)) +
        ((rademacherR B : ℕ) : ℝ)⁻¹ * rademacherWalk (rademacherR B) ω := by
    ext ω
    rw [rademacherSR_def, rfPrediction_rademacherBaseTree_eq hR_pos ω]
    ring
  rw [heq, integral_add (integrable_const _)
      (((memLp_rademacherWalk (rademacherR B) 2).integrable one_le_two).const_mul _),
    integral_const_mul, integral_rademacherWalk (rademacherR B), mul_zero, add_zero, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, rademacherMeanCurve_def]
  ring

/-- `rademacherMeanCurve` satisfies `HasPowerLawTail rademacherMeanCurve 10 1 1`. -/
theorem hasPowerLawTail_rademacherMeanCurve :
    HasPowerLawTail rademacherMeanCurve 10 1 1 := by
  rw [hasPowerLawTail_def]
  have hev : (fun T : ℝ ↦ rademacherMeanCurve T - (10 + 1 * T ^ (-1 : ℝ))) =ᶠ[atTop]
      fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [rademacherMeanCurve_def, Real.rpow_neg_one]
    ring
  exact (isLittleO_zero (fun T : ℝ ↦ T ^ (-1 : ℝ)) atTop).congr' hev.symm EventuallyEq.rfl

/-- Fourth central moment of `rademacherSB B` decays as `o(B⁻¹)`. -/
theorem isLittleO_fourth_moment_rademacherSB :
    (fun B : ℕ ↦ rademacherProduct[fun ω ↦
        (rademacherSB B ω - rademacherProduct[rademacherSB B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
  refine isLittleO_inv_of_norm_le_three_mul_succ_pow_neg_two fun B ↦ ?_
  have hdiff : (fun ω ↦ (rademacherSB B ω - rademacherProduct[rademacherSB B]) ^ 4) =
      fun ω ↦ ((B + 1 : ℕ) : ℝ)⁻¹ ^ 4 * rademacherWalk (B + 1) ω ^ 4 := by
    ext ω
    rw [integral_rademacherSB B, rademacherSB_def,
      rfPrediction_rademacherBaseTree_eq (by positivity : 0 < B + 1) ω, rademacherMeanCurve_def]
    ring
  rw [hdiff, integral_const_mul]
  have hnonneg : 0 ≤ ((B + 1 : ℕ) : ℝ)⁻¹ ^ 4 *
      rademacherProduct[fun ω ↦ rademacherWalk (B + 1) ω ^ 4] :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  rw [Real.norm_of_nonneg hnonneg]
  have hW4 := integral_rademacherWalk_pow_four_le (B + 1)
  have hpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
  calc
    ((B + 1 : ℕ) : ℝ)⁻¹ ^ 4 * rademacherProduct[fun ω ↦ rademacherWalk (B + 1) ω ^ 4]
      ≤ ((B + 1 : ℕ) : ℝ)⁻¹ ^ 4 * (3 * ((B + 1 : ℕ) : ℝ) ^ 2) := by gcongr
    _ = 3 * ((B + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
          Real.rpow_natCast]
        field_simp [hpos.ne']

/-- Fourth central moment of `rademacherSR B` decays as `o(B⁻¹)`. -/
theorem isLittleO_fourth_moment_rademacherSR :
    (fun B : ℕ ↦ rademacherProduct[fun ω ↦
        (rademacherSR B ω - rademacherProduct[rademacherSR B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
  refine isLittleO_inv_of_norm_le_three_mul_succ_pow_neg_two fun B ↦ ?_
  have hR_pos : 0 < rademacherR B := by
    rw [rademacherR_def]
    positivity
  have hdiff : (fun ω ↦ (rademacherSR B ω - rademacherProduct[rademacherSR B]) ^ 4) =
      fun ω ↦ ((rademacherR B : ℕ) : ℝ)⁻¹ ^ 4 * rademacherWalk (rademacherR B) ω ^ 4 := by
    ext ω
    rw [integral_rademacherSR B, rademacherSR_def,
      rfPrediction_rademacherBaseTree_eq hR_pos ω, rademacherMeanCurve_def]
    ring
  rw [hdiff, integral_const_mul]
  have hnonneg : 0 ≤ ((rademacherR B : ℕ) : ℝ)⁻¹ ^ 4 *
      rademacherProduct[fun ω ↦ rademacherWalk (rademacherR B) ω ^ 4] :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  rw [Real.norm_of_nonneg hnonneg]
  have hW4 := integral_rademacherWalk_pow_four_le (rademacherR B)
  have hposR : (0 : ℝ) < ((rademacherR B : ℕ) : ℝ) := Nat.cast_pos.mpr hR_pos
  have hposB : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
  calc
    ((rademacherR B : ℕ) : ℝ)⁻¹ ^ 4 *
        rademacherProduct[fun ω ↦ rademacherWalk (rademacherR B) ω ^ 4]
      ≤ ((rademacherR B : ℕ) : ℝ)⁻¹ ^ 4 * (3 * ((rademacherR B : ℕ) : ℝ) ^ 2) := by gcongr
    _ ≤ 3 * ((B + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hposB.le,
          Real.rpow_natCast]
        have hR_val : ((rademacherR B : ℕ) : ℝ) = 2 * ((B + 1 : ℕ) : ℝ) := by
          rw [rademacherR_def]
          push_cast
          ring
        rw [hR_val]
        field_simp [hposB.ne']
        linarith

/-- First-order variance–covariance scaling for the Rademacher nested Random Forest witness with
`v = 1`. -/
theorem rademacher_hasFirstOrderVarScalingNat :
    HasFirstOrderVarScalingNat
      (fun B : ℕ ↦ Var[rademacherSB B; rademacherProduct])
      (fun B : ℕ ↦ Var[rademacherSR B; rademacherProduct])
      (fun B : ℕ ↦ cov[rademacherSB B, rademacherSR B; rademacherProduct])
      rademacherR 1 := by
  have hR_pos : ∀ B, 0 < rademacherR B := fun B ↦ by
    rw [rademacherR_def]
    positivity
  have hUncorrFin : ∀ T : ℕ,
      Pairwise (fun s t : Fin T ↦
        cov[fun ω ↦ rademacherBaseTree s.1 ω (), fun ω ↦ rademacherBaseTree t.1 ω ();
          rademacherProduct] = 0) :=
    fun T s t hst ↦ pairwise_cov_rademacherBaseTree (Fin.val_ne_of_ne hst)
  have hVarB : ∀ B : ℕ, Var[rademacherSB B; rademacherProduct] = 1 / ((B + 1 : ℕ) : ℝ) :=
    fun B ↦ by
      have hSB_eq : rademacherSB B =
          fun ω ↦ rfPrediction (B + 1) (fun t ↦ rademacherBaseTree t.1 ω) () := rfl
      rw [hSB_eq]
      exact variance_rfPrediction rademacherProduct (by positivity : 0 < B + 1)
        (fun t : Fin (B + 1) ↦ rademacherBaseTree t.1) () 1
        (fun t ↦ memLp_rademacherBaseTree t.1 2) (hUncorrFin (B + 1))
        (fun t ↦ variance_rademacherBaseTree t.1)
  have hVarR : ∀ B : ℕ,
      Var[rademacherSR B; rademacherProduct] = 1 / ((rademacherR B : ℕ) : ℝ) :=
    fun B ↦ by
      have hSR_eq : rademacherSR B =
          fun ω ↦ rfPrediction (rademacherR B) (fun t ↦ rademacherBaseTree t.1 ω) () := rfl
      rw [hSR_eq]
      exact variance_rfPrediction rademacherProduct (hR_pos B)
        (fun t : Fin (rademacherR B) ↦ rademacherBaseTree t.1) () 1
        (fun t ↦ memLp_rademacherBaseTree t.1 2) (hUncorrFin (rademacherR B))
        (fun t ↦ variance_rademacherBaseTree t.1)
  have hCov : ∀ B : ℕ,
      cov[rademacherSB B, rademacherSR B; rademacherProduct] = 1 / ((rademacherR B : ℕ) : ℝ) :=
    fun B ↦ by
      have hle : B + 1 ≤ rademacherR B := by
        rw [rademacherR_def]
        omega
      have hSB_eq : rademacherSB B =
          fun ω ↦ rfPrediction (B + 1) (fun t ↦ rademacherBaseTree t.1 ω) () := rfl
      have hSR_eq : rademacherSR B =
          fun ω ↦ rfPrediction (rademacherR B) (fun t ↦ rademacherBaseTree t.1 ω) () := rfl
      rw [hSB_eq, hSR_eq]
      exact covariance_rfPrediction_nested rademacherProduct (by positivity : 0 < B + 1) hle
        rademacherBaseTree () 1 (fun t ↦ memLp_rademacherBaseTree t 2)
        pairwise_cov_rademacherBaseTree variance_rademacherBaseTree
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun B : ℕ ↦ Var[rademacherSB B; rademacherProduct]) =
        fun B : ℕ ↦ 1 / ((B + 1 : ℕ) : ℝ) := funext hVarB
    rw [heq]
    refine isEquivalent_of_tendsto_one ?_
    have hlim : Tendsto (fun B : ℕ ↦ (B : ℝ) / ((B + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h1 : (fun B : ℕ ↦ (B : ℝ) / ((B + 1 : ℕ) : ℝ)) =ᶠ[atTop]
          fun B : ℕ ↦ (1 + (B : ℝ)⁻¹)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with B hB1
        have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
        push_cast
        field_simp [hB_pos.ne']
      refine Tendsto.congr' h1.symm ?_
      have hinv : Tendsto (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [add_zero, inv_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have hB1_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
    simp only [Pi.div_apply]
    field_simp [hB_pos.ne', hB1_pos.ne']
  · exact (IsEquivalent.refl (u := fun B : ℕ ↦ 1 / ((rademacherR B : ℕ) : ℝ))).congr_left
      (Eventually.of_forall fun B ↦ (hVarR B).symm)
  · exact (IsEquivalent.refl (u := fun B : ℕ ↦ 1 / ((rademacherR B : ℕ) : ℝ))).congr_left
      (Eventually.of_forall fun B ↦ (hCov B).symm)

/-- Ratio `rademacherR B / (2 * B)` converges to `1` as `B → ∞`. -/
theorem tendsto_rademacherR_div :
    Tendsto (fun B : ℕ ↦ (rademacherR B : ℝ) / (2 * (B : ℝ))) atTop (nhds 1) := by
  have heq : (fun B : ℕ ↦ (rademacherR B : ℝ) / (2 * (B : ℝ))) =ᶠ[atTop]
      fun B : ℕ ↦ 1 + (B : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    rw [rademacherR_def]
    push_cast
    field_simp [hB_pos.ne']
  refine Tendsto.congr' heq.symm ?_
  have hinv : Tendsto (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv

/-- Power-law mean tail verification for the baseline Rademacher forest `rademacherSB`. -/
private theorem isLittleO_integral_rademacherSB_sub :
    (fun B : ℕ ↦ rademacherProduct[rademacherSB B] - (10 + 1 * (B : ℝ) ^ (-1 : ℝ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-1 : ℝ)) := by
  have heq_rhs : (fun B : ℕ ↦ (B : ℝ) ^ (-1 : ℝ)) = fun B : ℕ ↦ (B : ℝ)⁻¹ := by
    ext B
    exact Real.rpow_neg_one (B : ℝ)
  rw [heq_rhs]
  refine isLittleO_inv_of_norm_le_three_mul_succ_pow_neg_two fun B ↦ ?_
  rw [integral_rademacherSB B, rademacherMeanCurve_def, Real.rpow_neg_one]
  cases B with
  | zero =>
    rw [Real.norm_eq_abs]
    norm_num
  | succ B' =>
    have h1_pos : (0 : ℝ) < ((B' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B')
    have h2_pos : (0 : ℝ) < ((B' + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (B' + 1))
    have h1_ne : (B' : ℝ) + 1 ≠ 0 := by positivity
    have h2_ne : (B' : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hdiff : (10 + ((B' + 1 + 1 : ℕ) : ℝ)⁻¹) - (10 + 1 * ((B' + 1 : ℕ) : ℝ)⁻¹) =
        -((((B' + 1 : ℕ) : ℝ) * ((B' + 1 + 1 : ℕ) : ℝ))⁻¹) := by
      push_cast
      field_simp [h1_ne, h2_ne]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos (mul_pos h1_pos h2_pos),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2_pos.le, Real.rpow_natCast]
    have hmul : (((B' + 1 : ℕ) : ℝ) * ((B' + 1 + 1 : ℕ) : ℝ))⁻¹ =
        3 * (3 * ((B' + 1 : ℕ) : ℝ) * ((B' + 1 + 1 : ℕ) : ℝ))⁻¹ := by
      field_simp [h1_pos.ne', h2_pos.ne']
    rw [hmul]
    refine mul_le_mul_of_nonneg_left
      (inv_anti₀ (sq_pos_of_pos h2_pos) (by push_cast; nlinarith)) (by norm_num)

/-- Power-law mean tail verification for the enlarged Rademacher forest `rademacherSR`. -/
private theorem isLittleO_integral_rademacherSR_sub :
    (fun B : ℕ ↦
        rademacherProduct[rademacherSR B] -
          (10 + 1 * (2 : ℝ) ^ (-1 : ℝ) * (B : ℝ) ^ (-1 : ℝ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-1 : ℝ)) := by
  have heq_rhs : (fun B : ℕ ↦ (B : ℝ) ^ (-1 : ℝ)) = fun B : ℕ ↦ (B : ℝ)⁻¹ := by
    ext B
    exact Real.rpow_neg_one (B : ℝ)
  rw [heq_rhs]
  refine isLittleO_inv_of_norm_le_three_mul_succ_pow_neg_two fun B ↦ ?_
  rw [integral_rademacherSR B, rademacherMeanCurve_def, rademacherR_def,
    Real.rpow_neg_one, Real.rpow_neg_one]
  cases B with
  | zero =>
    rw [Real.norm_eq_abs]
    norm_num
  | succ B' =>
    have h1_pos : (0 : ℝ) < ((B' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B')
    have h2_pos : (0 : ℝ) < ((B' + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (B' + 1))
    have h1_ne : (B' : ℝ) + 1 ≠ 0 := by positivity
    have h2_ne : (B' : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hdiff : (10 + ((2 * (B' + 1 + 1) : ℕ) : ℝ)⁻¹) -
          (10 + 1 * (2 : ℝ)⁻¹ * ((B' + 1 : ℕ) : ℝ)⁻¹) =
        -((2 * ((B' + 1 : ℕ) : ℝ) * ((B' + 1 + 1 : ℕ) : ℝ))⁻¹) := by
      push_cast
      field_simp [h1_ne, h2_ne]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_neg, abs_inv,
      abs_of_pos (mul_pos (mul_pos two_pos h1_pos) h2_pos),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2_pos.le, Real.rpow_natCast]
    have hmul : (2 * ((B' + 1 : ℕ) : ℝ) * ((B' + 1 + 1 : ℕ) : ℝ))⁻¹ =
        3 * (6 * ((B' + 1 : ℕ) : ℝ) * ((B' + 1 + 1 : ℕ) : ℝ))⁻¹ := by
      field_simp [h1_pos.ne', h2_pos.ne']
      ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left
      (inv_anti₀ (sq_pos_of_pos h2_pos) (by push_cast; nlinarith)) (by norm_num)

/-- Signed relative difference variance asymptotics instantiated on the Rademacher nested
Random Forest witness (`S_∞ = 10`, `v = 1`, `sf = 2`). -/
theorem rademacher_variance_relDiff_isEquivalent :
    (fun B : ℕ ↦
        Var[fun ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω); rademacherProduct]) ~[atTop]
      (fun B : ℕ ↦ ((1 : ℝ) / 10 ^ 2) * ((1 - (2 : ℝ)⁻¹) / (B : ℝ))) := by
  have hB_lim : Tendsto (fun B : ℕ ↦ rademacherProduct[rademacherSB B]) atTop (nhds 10) := by
    simp_rw [integral_rademacherSB, rademacherMeanCurve_def]
    have hinv : Tendsto (fun B : ℕ ↦ ((B + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hR_lim : Tendsto (fun B : ℕ ↦ rademacherProduct[rademacherSR B]) atTop (nhds 10) := by
    simp_rw [integral_rademacherSR, rademacherMeanCurve_def, rademacherR_def]
    have hinv : Tendsto (fun B : ℕ ↦ ((2 * (B + 1) : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩))
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  exact variance_relDiff_isEquivalent (fun _ ↦ rademacherProduct) rademacherSB rademacherSR
    rademacherR (S_inf := 10) (v := 1) (sf := 2) (δ := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun B ↦ (ae_lb_rademacherSB B).mono fun ω hω ↦ hω.trans (le_abs_self _))
    memLp_rademacherSB_four memLp_rademacherSR_four hB_lim hR_lim tendsto_rademacherR_div
    rademacher_hasFirstOrderVarScalingNat isLittleO_fourth_moment_rademacherSB
    isLittleO_fourth_moment_rademacherSR

/-- Helper: if `ω k = c` for all `k < M`, then `rademacherWalk M ω = M * c`. -/
private theorem rademacherWalk_eq_mul_const {M : ℕ} {ω : ℕ → ℝ} {c : ℝ}
    (hc : ∀ k < M, ω k = c) : rademacherWalk M ω = (M : ℝ) * c := by
  rw [rademacherWalk_def]
  calc
    ∑ k ∈ Finset.range M, ω k = ∑ _ ∈ Finset.range M, c :=
      Finset.sum_congr rfl fun k hk ↦ hc k (Finset.mem_range.mp hk)
    _ = (M : ℝ) * c := by simp

/-- Non-Gaussianity of the Rademacher nested Random Forest witness: for every `B : ℕ`,
`relDiff (rademacherSB B) (rademacherSR B)` does not have any Gaussian distribution
`gaussianReal μ v` (`μ : ℝ`, `v : ℝ≥0`). -/
theorem rademacher_not_gaussian (B : ℕ) (μ : ℝ) (v : ℝ≥0) :
    ¬ HasLaw (fun ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω))
        (gaussianReal μ v) rademacherProduct := by
  intro hLaw
  have hR_pos : 0 < rademacherR B := by
    rw [rademacherR_def]
    positivity
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var] at hLaw
    let N := B + 1
    let s : Finset ℕ := Finset.range (2 * N)
    let C1 : Set (ℕ → ℝ) := (s : Set ℕ).pi (fun _ ↦ {(1 : ℝ)})
    let C2 : Set (ℕ → ℝ) := (s : Set ℕ).pi (fun k ↦ {if k < N then (1 : ℝ) else -1})
    have hC1_val : rademacherProduct C1 = (1 / 2 : ℝ≥0∞) ^ (2 * N) := by
      simpa [s, C1] using rademacherProduct_pi_ite s (fun _ ↦ True)
    have hC2_val : rademacherProduct C2 = (1 / 2 : ℝ≥0∞) ^ (2 * N) := by
      simpa [s, C2] using rademacherProduct_pi_ite s (fun k ↦ k < N)
    let E_eq : Set (ℕ → ℝ) := {ω | relDiff (rademacherSB B ω) (rademacherSR B ω) = μ}
    have hae_const : (fun ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω)) =ᵐ[rademacherProduct]
        fun _ ↦ μ := by
      have hnull : rademacherProduct
          {ω | relDiff (rademacherSB B ω) (rademacherSR B ω) ≠ μ} = 0 := by
        have hset : {ω | relDiff (rademacherSB B ω) (rademacherSR B ω) ≠ μ} =
            (fun ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω)) ⁻¹' ({μ}ᶜ) := rfl
        rw [hset, ← Measure.map_apply_of_aemeasurable hLaw.aemeasurable
            (MeasurableSet.singleton μ).compl,
          hLaw.map_eq, Measure.dirac_apply' _ (MeasurableSet.singleton μ).compl,
          Set.indicator_of_notMem (by simp)]
      exact ae_iff.mpr hnull
    have hEc_zero : rademacherProduct (E_eqᶜ) = 0 := ae_iff.mp hae_const
    have hpos_pow : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (2 * N) :=
      ENNReal.pow_pos (by norm_num) _
    have hexists : ∀ C : Set (ℕ → ℝ),
        rademacherProduct C = (1 / 2 : ℝ≥0∞) ^ (2 * N) → (C ∩ E_eq).Nonempty := by
      intro C hC_val
      have hsub : C ⊆ (C ∩ E_eq) ∪ E_eqᶜ := fun ω hω ↦
        if hE : ω ∈ E_eq then Or.inl ⟨hω, hE⟩ else Or.inr hE
      have hle : rademacherProduct C ≤
          rademacherProduct (C ∩ E_eq) + rademacherProduct (E_eqᶜ) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      rw [hC_val, hEc_zero, add_zero] at hle
      exact MeasureTheory.nonempty_of_measure_ne_zero (ne_of_gt (lt_of_lt_of_le hpos_pow hle))
    obtain ⟨ω₁, hω₁C, hω₁μ⟩ := hexists C1 hC1_val
    obtain ⟨ω₂, hω₂C, hω₂μ⟩ := hexists C2 hC2_val
    have hSB1 : rademacherSB B ω₁ = 11 + 1 / (N : ℝ) := by
      have hw : rademacherWalk N ω₁ = (N : ℝ) := by
        simpa using rademacherWalk_eq_mul_const (c := (1 : ℝ))
          (fun k hk ↦ hω₁C k (Finset.mem_range.mpr (by omega)))
      rw [rademacherSB_def, rfPrediction_rademacherBaseTree_eq (by positivity : 0 < B + 1) ω₁]
      change 10 + 1 / (N : ℝ) + rademacherWalk N ω₁ / (N : ℝ) = 11 + 1 / (N : ℝ)
      rw [hw, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero B))]
      ring
    have hSR1 : rademacherSR B ω₁ = 11 + 1 / (2 * (N : ℝ)) := by
      have hw : rademacherWalk (2 * N) ω₁ = 2 * (N : ℝ) := by
        simpa using rademacherWalk_eq_mul_const (c := (1 : ℝ))
          (fun k hk ↦ hω₁C k (Finset.mem_range.mpr hk))
      rw [rademacherSR_def, rfPrediction_rademacherBaseTree_eq hR_pos ω₁]
      change 10 + 1 / ((2 * N : ℕ) : ℝ) + rademacherWalk (2 * N) ω₁ / ((2 * N : ℕ) : ℝ) =
        11 + 1 / (2 * (N : ℝ))
      rw [hw, Nat.cast_mul, Nat.cast_ofNat]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero B)
      field_simp [hN_ne]
      ring
    have hSB2 : rademacherSB B ω₂ = 11 + 1 / (N : ℝ) := by
      have hw : rademacherWalk N ω₂ = (N : ℝ) := by
        simpa using rademacherWalk_eq_mul_const (c := (1 : ℝ)) (fun k hk ↦ by
          have hmem := hω₂C k (Finset.mem_range.mpr (by omega))
          simpa [hk] using hmem)
      rw [rademacherSB_def, rfPrediction_rademacherBaseTree_eq (by positivity : 0 < B + 1) ω₂]
      change 10 + 1 / (N : ℝ) + rademacherWalk N ω₂ / (N : ℝ) = 11 + 1 / (N : ℝ)
      rw [hw, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero B))]
      ring
    have hSR2 : rademacherSR B ω₂ = 10 + 1 / (2 * (N : ℝ)) := by
      have hw : rademacherWalk (2 * N) ω₂ = 0 := by
        have hleft : rademacherWalk N ω₂ = (N : ℝ) := by
          simpa using rademacherWalk_eq_mul_const (c := (1 : ℝ)) (fun k hk ↦ by
            have hmem := hω₂C k (Finset.mem_range.mpr (by omega))
            simpa [hk] using hmem)
        rw [rademacherWalk_def, show 2 * N = N + N by ring, Finset.sum_range_add,
          ← rademacherWalk_def N ω₂, hleft]
        have hright : ∑ k ∈ Finset.range N, ω₂ (N + k) = -(N : ℝ) := by
          calc
            ∑ k ∈ Finset.range N, ω₂ (N + k) = ∑ _ ∈ Finset.range N, (-1 : ℝ) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkN : k < N := Finset.mem_range.mp hk
              have hnot : ¬ (N + k < N) := by omega
              have hmem := hω₂C (N + k) (Finset.mem_range.mpr (by omega))
              simpa [hnot] using hmem
            _ = -(N : ℝ) := by simp
        rw [hright, add_neg_cancel]
      rw [rademacherSR_def, rfPrediction_rademacherBaseTree_eq hR_pos ω₂]
      change 10 + 1 / ((2 * N : ℕ) : ℝ) + rademacherWalk (2 * N) ω₂ / ((2 * N : ℕ) : ℝ) =
        10 + 1 / (2 * (N : ℝ))
      rw [hw, zero_div, add_zero, Nat.cast_mul, Nat.cast_ofNat]
    have heq12 : relDiff (rademacherSB B ω₁) (rademacherSR B ω₁) =
        relDiff (rademacherSB B ω₂) (rademacherSR B ω₂) := by
      change relDiff (rademacherSB B ω₁) (rademacherSR B ω₁) = μ at hω₁μ
      change relDiff (rademacherSB B ω₂) (rademacherSR B ω₂) = μ at hω₂μ
      exact hω₁μ.trans hω₂μ.symm
    rw [relDiff_def, relDiff_def, hSB1, hSR1, hSB2, hSR2] at heq12
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
    have hdenom : (11 : ℝ) + 1 / (N : ℝ) ≠ 0 := by positivity
    have hnum := (div_left_inj₀ hdenom).mp heq12
    linarith
  · have hae_le : ∀ᵐ ω ∂rademacherProduct,
        |relDiff (rademacherSB B ω) (rademacherSR B ω)| ≤ 1 := by
      filter_upwards [ae_eq_one_or_neg_one_rademacherProduct] with ω hω
      rw [rademacherSB_def, rademacherSR_def, relDiff_def]
      obtain ⟨hSB_ge, hSB_le⟩ :=
        rfPrediction_rademacherBaseTree_bounds (by positivity : 0 < B + 1) hω
      obtain ⟨hSR_ge, hSR_le⟩ := rfPrediction_rademacherBaseTree_bounds hR_pos hω
      set SB := rfPrediction (B + 1) (fun t ↦ rademacherBaseTree t.1 ω) ()
      set SR := rfPrediction (rademacherR B) (fun t ↦ rademacherBaseTree t.1 ω) ()
      have hSB_pos : 0 < SB := by linarith
      rw [abs_div, abs_of_pos hSB_pos]
      have hdiff_abs : |SR - SB| ≤ 3 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact div_le_one_of_le₀ (by linarith) hSB_pos.le
    have hzero : (gaussianReal μ v) (Set.Ioi (1 : ℝ)) = 0 := by
      have hnull : rademacherProduct
          {ω | 1 < relDiff (rademacherSB B ω) (rademacherSR B ω)} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_le)
        simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
        exact lt_of_lt_of_le hω (le_abs_self _)
      rw [← hLaw.map_eq, Measure.map_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Ioi]
      exact hnull
    have hvol : volume (Set.Ioi (1 : ℝ)) = 0 := (gaussianReal_absolutelyContinuous' μ hv) hzero
    simp at hvol

/-- Sign-flip measure-preserving involution on the first `N` Rademacher coordinates. -/
private def signFlip (N : ℕ) (ω : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t < N then -ω t else ω t

private theorem measurePreserving_signFlip (N : ℕ) :
    MeasurePreserving (signFlip N) rademacherProduct rademacherProduct := by
  let f : ℕ → ℝ → ℝ := fun t x ↦ if t < N then -x else x
  have hf_meas : ∀ t, Measurable (f t) := fun t ↦ by
    by_cases ht : t < N
    · simp only [f, ht, ↓reduceIte]
      exact measurable_neg
    · simp only [f, ht, ↓reduceIte]
      exact measurable_id
  have hf_mp : ∀ t, MeasurePreserving (f t) rademacherMeasure rademacherMeasure := fun t ↦ by
    by_cases ht : t < N
    · have hft : f t = Neg.neg := by ext x; simp [f, ht]
      rw [hft]
      exact measurePreserving_neg_rademacherMeasure
    · have hft : f t = id := by ext x; simp [f, ht]
      rw [hft]
      exact MeasurePreserving.id rademacherMeasure
  have heq : signFlip N = fun (ω : ℕ → ℝ) t ↦ f t (ω t) := rfl
  rw [heq]
  exact measurePreserving_pi_rademacherProduct f hf_meas hf_mp

/-- Helper: under `signFlip (B + 1)`, the difference `S_R(B) - S_B(B)` becomes
`(-1 + W_{2(B+1)}) / (2 * (B + 1))`. -/
private theorem rademacherSR_sub_rademacherSB_signFlip (B : ℕ) (ω : ℕ → ℝ) :
    rademacherSR B (signFlip (B + 1) ω) - rademacherSB B (signFlip (B + 1) ω) =
      (-1 + rademacherWalk (2 * (B + 1)) ω) / (2 * ((B + 1 : ℕ) : ℝ)) := by
  set N := B + 1
  have hR_pos : 0 < rademacherR B := by
    rw [rademacherR_def]
    positivity
  rw [rademacherSR_def, rfPrediction_rademacherBaseTree_eq hR_pos (signFlip N ω),
    rademacherSB_def, rfPrediction_rademacherBaseTree_eq (by positivity : 0 < B + 1) (signFlip N ω)]
  have hW_split : rademacherWalk (rademacherR B) (signFlip N ω) -
      2 * rademacherWalk N (signFlip N ω) = rademacherWalk (2 * N) ω := by
    have h2N : rademacherR B = N + N := by
      rw [rademacherR_def]
      omega
    have h2N' : 2 * N = N + N := by omega
    simp only [rademacherWalk_def, h2N, h2N', Finset.sum_range_add]
    have hleft : ∑ k ∈ Finset.range N, signFlip N ω k = -∑ k ∈ Finset.range N, ω k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [signFlip, Finset.mem_range.mp hk]
    have hright : ∑ k ∈ Finset.range N, signFlip N ω (N + k) =
        ∑ k ∈ Finset.range N, ω (N + k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnot : ¬ (N + k < N) := by omega
      simp [signFlip, hnot]
    rw [hleft, hright]
    ring
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero B)
  have hR_val : ((rademacherR B : ℕ) : ℝ) = 2 * (N : ℝ) := by
    rw [rademacherR_def]
    change ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ)
    rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    (10 + 1 / ((rademacherR B : ℕ) : ℝ) +
        rademacherWalk (rademacherR B) (signFlip N ω) / ((rademacherR B : ℕ) : ℝ)) -
      (10 + 1 / ((B + 1 : ℕ) : ℝ) +
        rademacherWalk (B + 1) (signFlip N ω) / ((B + 1 : ℕ) : ℝ))
      = (-1 + (rademacherWalk (rademacherR B) (signFlip N ω) -
          2 * rademacherWalk N (signFlip N ω))) / (2 * (N : ℝ)) := by
        change (10 + 1 / ((rademacherR B : ℕ) : ℝ) +
            rademacherWalk (rademacherR B) (signFlip N ω) / ((rademacherR B : ℕ) : ℝ)) -
          (10 + 1 / (N : ℝ) + rademacherWalk N (signFlip N ω) / (N : ℝ)) = _
        rw [hR_val]
        field_simp [hN_ne]
        ring
    _ = (-1 + rademacherWalk (2 * N) ω) / (2 * (N : ℝ)) := by rw [hW_split]

/-- Helper: expectation of a quadratic function of `rademacherWalk M`. -/
private theorem integral_quad_rademacherWalk (a b c : ℝ) (M : ℕ) :
    rademacherProduct[fun ω ↦ a + b * rademacherWalk M ω + c * rademacherWalk M ω ^ 2] =
      a + c * (M : ℝ) := by
  have hW2 : MemLp (rademacherWalk M) 2 rademacherProduct := memLp_rademacherWalk M 2
  have h1 : Integrable (fun ω : ℕ → ℝ ↦ a + b * rademacherWalk M ω) rademacherProduct :=
    (integrable_const a).add ((hW2.integrable one_le_two).const_mul b)
  have h2 : Integrable (fun ω : ℕ → ℝ ↦ c * rademacherWalk M ω ^ 2) rademacherProduct :=
    hW2.integrable_sq.const_mul c
  rw [integral_add h1 h2,
    integral_add (integrable_const a) ((hW2.integrable one_le_two).const_mul b),
    integral_const_mul, integral_const_mul, integral_rademacherWalk M, mul_zero, add_zero,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_rademacherWalk_sq M]

/-- Helper: `L¹` bound `𝔼[|relDiff(S_B, S_R) - (S_R - S_B) / 10|] ≤ 1 / (60 * (B + 1))`. -/
private theorem integral_abs_relDiff_rademacher_sub_linear_le (B : ℕ) :
    rademacherProduct[fun ω ↦
      |relDiff (rademacherSB B ω) (rademacherSR B ω) -
        (rademacherSR B ω - rademacherSB B ω) / 10|] ≤
      1 / (60 * ((B + 1 : ℕ) : ℝ)) := by
  set N := B + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
  let G : (ℕ → ℝ) → ℝ := fun ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω)
  let Δ : (ℕ → ℝ) → ℝ := fun ω ↦ rademacherSR B ω - rademacherSB B ω
  let H : (ℕ → ℝ) → ℝ := fun ω ↦ Δ ω / 10
  have hG2 : MemLp G 2 rademacherProduct :=
    memLp_relDiff_of_lb rademacherProduct (δ := 9) (by norm_num)
      ((ae_lb_rademacherSB B).mono fun ω hω ↦ hω.trans (le_abs_self _))
      ((memLp_rademacherSB_four B).mono_exponent (by norm_num))
      ((memLp_rademacherSR_four B).mono_exponent (by norm_num))
  have hΔ2 : MemLp Δ 2 rademacherProduct :=
    ((memLp_rademacherSR_four B).mono_exponent (by norm_num)).sub
      ((memLp_rademacherSB_four B).mono_exponent (by norm_num))
  have hH2 : MemLp H 2 rademacherProduct := by
    simpa only [H, div_eq_inv_mul] using hΔ2.const_mul (10 : ℝ)⁻¹
  have hΔ_sq : rademacherProduct[fun ω ↦ Δ ω ^ 2] ≤ 1 / (N : ℝ) := by
    have hcomp : rademacherProduct[fun ω ↦ Δ ω ^ 2] =
        rademacherProduct[fun ω ↦ Δ (signFlip N ω) ^ 2] := by
      have hmp := measurePreserving_signFlip N
      have hg : AEStronglyMeasurable (fun y : ℕ → ℝ ↦ Δ y ^ 2) rademacherProduct :=
        hΔ2.aestronglyMeasurable.pow 2
      have hmap := integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hg)
      rwa [hmp.map_eq] at hmap
    have heq : (fun ω ↦ Δ (signFlip N ω) ^ 2) =
        fun ω ↦ (1 + (-2) * rademacherWalk (2 * N) ω + 1 * rademacherWalk (2 * N) ω ^ 2) /
          (4 * (N : ℝ) ^ 2) := by
      ext ω
      simp only [Δ]
      rw [rademacherSR_sub_rademacherSB_signFlip B ω]
      ring
    rw [hcomp, heq, integral_div, integral_quad_rademacherWalk 1 (-2) 1 (2 * N),
      Nat.cast_mul, Nat.cast_ofNat]
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le B)
    nlinarith
  have hSB_sq : rademacherProduct[fun ω ↦ (10 - rademacherSB B ω) ^ 2] ≤ 2 / (N : ℝ) := by
    have heq : (fun ω ↦ (10 - rademacherSB B ω) ^ 2) =
        fun ω ↦ (1 + 2 * rademacherWalk N ω + 1 * rademacherWalk N ω ^ 2) / (N : ℝ) ^ 2 := by
      ext ω
      rw [rademacherSB_def, rfPrediction_rademacherBaseTree_eq (by positivity : 0 < B + 1) ω]
      change (10 - (10 + 1 / (N : ℝ) + rademacherWalk N ω / (N : ℝ))) ^ 2 = _
      ring
    rw [heq, integral_div, integral_quad_rademacherWalk 1 2 1 N]
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le B)
    nlinarith
  have hSB_sub_int : Integrable (fun ω ↦ (10 - rademacherSB B ω) ^ 2) rademacherProduct := by
    simpa only [Pi.sub_apply] using
      ((memLp_const (10 : ℝ)).sub ((memLp_rademacherSB_four B).mono_exponent
        (by norm_num))).integrable_sq
  have hmaj_int : Integrable (fun ω ↦ (1 / 180 : ℝ) * (Δ ω ^ 2 + (10 - rademacherSB B ω) ^ 2))
      rademacherProduct :=
    (hΔ2.integrable_sq.add hSB_sub_int).const_mul _
  have hae : ∀ᵐ ω ∂rademacherProduct,
      |G ω - H ω| ≤ (1 / 180 : ℝ) * (Δ ω ^ 2 + (10 - rademacherSB B ω) ^ 2) := by
    filter_upwards [ae_lb_rademacherSB B] with ω hω
    have hSB_pos : 0 < rademacherSB B ω := by linarith
    have hmul_ge : 90 ≤ 10 * |rademacherSB B ω| := by
      rw [abs_of_pos hSB_pos]
      linarith
    have hdiff_eq : |G ω - H ω| =
        (|Δ ω| * |10 - rademacherSB B ω|) / (10 * |rademacherSB B ω|) := by
      have h1 : G ω - H ω = Δ ω * (10 - rademacherSB B ω) / (10 * rademacherSB B ω) := by
        simp only [G, H, Δ, relDiff_def]
        field_simp [hSB_pos.ne']
      rw [h1, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hsq : |Δ ω| * |10 - rademacherSB B ω| ≤
        (1 / 2 : ℝ) * (Δ ω ^ 2 + (10 - rademacherSB B ω) ^ 2) := by
      have h := two_mul_le_add_sq |Δ ω| |10 - rademacherSB B ω|
      rw [sq_abs, sq_abs] at h
      linarith
    calc
      |G ω - H ω| = (|Δ ω| * |10 - rademacherSB B ω|) / (10 * |rademacherSB B ω|) := hdiff_eq
      _ ≤ (|Δ ω| * |10 - rademacherSB B ω|) / 90 := by gcongr
      _ ≤ ((1 / 2 : ℝ) * (Δ ω ^ 2 + (10 - rademacherSB B ω) ^ 2)) / 90 := by gcongr
      _ = (1 / 180 : ℝ) * (Δ ω ^ 2 + (10 - rademacherSB B ω) ^ 2) := by ring
  have hGH_int : Integrable (fun ω ↦ |G ω - H ω|) rademacherProduct := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hG2.sub hH2).integrable one_le_two).abs
  refine (integral_mono_ae hGH_int hmaj_int hae).trans ?_
  calc
    rademacherProduct[fun ω ↦ (1 / 180 : ℝ) * (Δ ω ^ 2 + (10 - rademacherSB B ω) ^ 2)]
      = (1 / 180 : ℝ) * (rademacherProduct[fun ω ↦ Δ ω ^ 2] +
          rademacherProduct[fun ω ↦ (10 - rademacherSB B ω) ^ 2]) := by
        rw [integral_const_mul, integral_add hΔ2.integrable_sq hSB_sub_int]
    _ ≤ (1 / 180 : ℝ) * (1 / (N : ℝ) + 2 / (N : ℝ)) := by gcongr
    _ = 1 / (60 * (N : ℝ)) := by ring

/-- Helper: approximation of `𝔼[|relDiff (rademacherSB B) (rademacherSR B)|]` by
`(1 / 10) * (Nat.centralBinom (B + 1) / 4 ^ (B + 1))` up to `1 / (15 * (B + 1))`. -/
private theorem abs_integral_abs_relDiff_rademacher_sub_le (B : ℕ) :
    |rademacherProduct[fun ω ↦ |relDiff (rademacherSB B ω) (rademacherSR B ω)|] -
        (1 / 10 : ℝ) * ((Nat.centralBinom (B + 1) : ℝ) / 4 ^ (B + 1))| ≤
      1 / (15 * ((B + 1 : ℕ) : ℝ)) := by
  set N := B + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
  let G : (ℕ → ℝ) → ℝ := fun ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω)
  let Δ : (ℕ → ℝ) → ℝ := fun ω ↦ rademacherSR B ω - rademacherSB B ω
  let H : (ℕ → ℝ) → ℝ := fun ω ↦ Δ ω / 10
  have hG2 : MemLp G 2 rademacherProduct :=
    memLp_relDiff_of_lb rademacherProduct (δ := 9) (by norm_num)
      ((ae_lb_rademacherSB B).mono fun ω hω ↦ hω.trans (le_abs_self _))
      ((memLp_rademacherSB_four B).mono_exponent (by norm_num))
      ((memLp_rademacherSR_four B).mono_exponent (by norm_num))
  have hΔ2 : MemLp Δ 2 rademacherProduct :=
    ((memLp_rademacherSR_four B).mono_exponent (by norm_num)).sub
      ((memLp_rademacherSB_four B).mono_exponent (by norm_num))
  have hH2 : MemLp H 2 rademacherProduct := by
    simpa only [H, div_eq_inv_mul] using hΔ2.const_mul (10 : ℝ)⁻¹
  have h1 : |rademacherProduct[fun ω ↦ |G ω|] - rademacherProduct[fun ω ↦ |H ω|]| ≤
      1 / (60 * (N : ℝ)) := by
    have hsub : rademacherProduct[fun ω ↦ |G ω|] - rademacherProduct[fun ω ↦ |H ω|] =
        rademacherProduct[fun ω ↦ |G ω| - |H ω|] :=
      (integral_sub (hG2.abs.integrable one_le_two) (hH2.abs.integrable one_le_two)).symm
    rw [hsub]
    have habs_int : Integrable (fun ω ↦ |(|G ω| - |H ω|)|) rademacherProduct := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.abs_apply] using
        ((hG2.abs.sub hH2.abs).integrable one_le_two).abs
    have hGH_int : Integrable (fun ω ↦ |G ω - H ω|) rademacherProduct := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hG2.sub hH2).integrable one_le_two).abs
    have hs1 : |rademacherProduct[fun ω ↦ |G ω| - |H ω|]| ≤
        rademacherProduct[fun ω ↦ |(|G ω| - |H ω|)|] := abs_integral_le_integral_abs
    have hs2 : rademacherProduct[fun ω ↦ |(|G ω| - |H ω|)|] ≤
        rademacherProduct[fun ω ↦ |G ω - H ω|] :=
      integral_mono habs_int hGH_int fun ω ↦ abs_abs_sub_abs_le_abs_sub (G ω) (H ω)
    exact (hs1.trans hs2).trans (integral_abs_relDiff_rademacher_sub_linear_le B)
  have h2 : |rademacherProduct[fun ω ↦ |H ω|] -
        (1 / 10 : ℝ) * ((Nat.centralBinom N : ℝ) / 4 ^ N)| ≤
      1 / (20 * (N : ℝ)) := by
    have hH_eq : rademacherProduct[fun ω ↦ |H ω|] =
        (1 / 10 : ℝ) * rademacherProduct[fun ω ↦ |Δ ω|] := by
      have heq : (fun ω ↦ |H ω|) = fun ω ↦ (1 / 10 : ℝ) * |Δ ω| := by
        ext ω
        simp only [H, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        ring
      rw [heq, integral_const_mul]
    have hΔ_eq : rademacherProduct[fun ω ↦ |Δ ω|] =
        rademacherProduct[fun ω ↦ |(-1 + rademacherWalk (2 * N) ω) / (2 * (N : ℝ))|] := by
      have hmp := measurePreserving_signFlip N
      have hg : AEStronglyMeasurable (fun y : ℕ → ℝ ↦ |Δ y|) rademacherProduct :=
        hΔ2.abs.aestronglyMeasurable
      have hmap := integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hg)
      rw [hmp.map_eq] at hmap
      refine hmap.trans ?_
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [Δ]
      rw [rademacherSR_sub_rademacherSB_signFlip B ω]
    have hW_eq : rademacherProduct[fun ω ↦ |rademacherWalk (2 * N) ω / (2 * (N : ℝ))|] =
        (Nat.centralBinom N : ℝ) / 4 ^ N := by
      have heq : (fun ω ↦ |rademacherWalk (2 * N) ω / (2 * (N : ℝ))|) =
          fun ω ↦ (2 * (N : ℝ))⁻¹ * |rademacherWalk (2 * N) ω| := by
        ext ω
        rw [abs_div, abs_of_pos (mul_pos two_pos hN_pos), div_eq_inv_mul]
      rw [heq, integral_const_mul, integral_abs_rademacherWalk_two_mul N, one_div, inv_pow]
      have h4pow : (4 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [hN_pos.ne', h4pow]
    have hW2 : MemLp (rademacherWalk (2 * N)) 2 rademacherProduct := memLp_rademacherWalk (2 * N) 2
    have hIntA : Integrable (fun ω ↦ |(-1 + rademacherWalk (2 * N) ω) / (2 * (N : ℝ))|)
        rademacherProduct := by
      have hmem : MemLp (fun ω ↦ (2 * (N : ℝ))⁻¹ * (-1 + rademacherWalk (2 * N) ω)) 2
          rademacherProduct := ((memLp_const (-1 : ℝ)).add hW2).const_mul (2 * (N : ℝ))⁻¹
      simpa only [div_eq_inv_mul, Pi.abs_def] using hmem.abs.integrable one_le_two
    have hIntB : Integrable (fun ω ↦ |rademacherWalk (2 * N) ω / (2 * (N : ℝ))|)
        rademacherProduct := by
      have hmem : MemLp (fun ω ↦ (2 * (N : ℝ))⁻¹ * rademacherWalk (2 * N) ω) 2
          rademacherProduct := hW2.const_mul (2 * (N : ℝ))⁻¹
      simpa only [div_eq_inv_mul, Pi.abs_def] using hmem.abs.integrable one_le_two
    have hΔ_bound : |rademacherProduct[fun ω ↦ |Δ ω|] - (Nat.centralBinom N : ℝ) / 4 ^ N| ≤
        1 / (2 * (N : ℝ)) := by
      rw [hΔ_eq, ← hW_eq, ← integral_sub hIntA hIntB]
      have habs_ab : Integrable (fun ω ↦
          |(|(-1 + rademacherWalk (2 * N) ω) / (2 * (N : ℝ))| -
            |rademacherWalk (2 * N) ω / (2 * (N : ℝ))|)|) rademacherProduct := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.abs_apply] using
          (hIntA.sub hIntB).abs
      have ht1 : |rademacherProduct[fun ω ↦
          |(-1 + rademacherWalk (2 * N) ω) / (2 * (N : ℝ))| -
            |rademacherWalk (2 * N) ω / (2 * (N : ℝ))|]| ≤
          rademacherProduct[fun ω ↦
            |(|(-1 + rademacherWalk (2 * N) ω) / (2 * (N : ℝ))| -
              |rademacherWalk (2 * N) ω / (2 * (N : ℝ))|)|] := abs_integral_le_integral_abs
      have ht2 : rademacherProduct[fun ω ↦
          |(|(-1 + rademacherWalk (2 * N) ω) / (2 * (N : ℝ))| -
            |rademacherWalk (2 * N) ω / (2 * (N : ℝ))|)|] ≤
          rademacherProduct[fun _ ↦ 1 / (2 * (N : ℝ))] := by
        refine integral_mono habs_ab (integrable_const _) fun ω ↦ ?_
        have hsub : (-1 + rademacherWalk (2 * N) ω) / (2 * (N : ℝ)) -
            rademacherWalk (2 * N) ω / (2 * (N : ℝ)) = -(1 / (2 * (N : ℝ))) := by
          field_simp [hN_pos.ne']
          ring
        refine le_trans (abs_abs_sub_abs_le_abs_sub _ _) ?_
        rw [hsub, abs_neg, abs_of_pos (one_div_pos.mpr (mul_pos two_pos hN_pos))]
      have ht3 : rademacherProduct[fun _ ↦ 1 / (2 * (N : ℝ))] = 1 / (2 * (N : ℝ)) := by simp
      exact (ht1.trans ht2).trans_eq ht3
    rw [hH_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    calc
      (1 / 10 : ℝ) * |rademacherProduct[fun ω ↦ |Δ ω|] - (Nat.centralBinom N : ℝ) / 4 ^ N|
        ≤ (1 / 10 : ℝ) * (1 / (2 * (N : ℝ))) := by gcongr
      _ = 1 / (20 * (N : ℝ)) := by ring
  calc
    |rademacherProduct[fun ω ↦ |G ω|] - (1 / 10 : ℝ) * ((Nat.centralBinom N : ℝ) / 4 ^ N)|
      ≤ |rademacherProduct[fun ω ↦ |G ω|] - rademacherProduct[fun ω ↦ |H ω|]| +
          |rademacherProduct[fun ω ↦ |H ω|] -
            (1 / 10 : ℝ) * ((Nat.centralBinom N : ℝ) / 4 ^ N)| := abs_sub_le _ _ _
    _ ≤ 1 / (60 * (N : ℝ)) + 1 / (20 * (N : ℝ)) := add_le_add h1 h2
    _ = 1 / (15 * (N : ℝ)) := by ring

/-- Asymptotic Gaussian expectation matching for `|relDiff (rademacherSB B) (rademacherSR B)|`
at rate `o(B^(-1/2))`. -/
theorem isLittleO_abs_integral_rademacher_sub_gaussian :
    (fun B : ℕ ↦
        rademacherProduct[fun ω ↦ |relDiff (rademacherSB B ω) (rademacherSR B ω)|] -
          ∫ x : ℝ, |x| ∂gaussianReal
            (rademacherProduct[fun ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω)])
            (Var[fun ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω);
              rademacherProduct].toNNReal)) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let G : ℕ → (ℕ → ℝ) → ℝ := fun B ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω)
  let Φ : ℕ → ℝ := fun B ↦ (1 / 10 : ℝ) / √(π * (B : ℝ))
  have hΦ_O : Φ =O[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine isBigO_iff.mpr ⟨(1 / 10 : ℝ) / √π, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have hΦ_eq : Φ B = ((1 / 10 : ℝ) / √π) * (B : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simp only [Φ]
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (B : ℝ),
        Real.rpow_neg hB_pos.le, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [hΦ_eq, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le]
  have hB1_equiv : (fun B : ℕ ↦ (1 / 10 : ℝ) / √(π * ((B + 1 : ℕ) : ℝ))) ~[atTop] Φ := by
    refine isEquivalent_of_tendsto_one ?_
    have hlim : Tendsto (fun B : ℕ ↦ √((B : ℝ) / ((B + 1 : ℕ) : ℝ))) atTop (nhds √1) := by
      refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
      have heq : (fun B : ℕ ↦ (B : ℝ) / ((B + 1 : ℕ) : ℝ)) =ᶠ[atTop]
          fun B : ℕ ↦ (1 + (B : ℝ)⁻¹)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with B hB1
        have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
        push_cast
        field_simp [hB_pos.ne']
      refine Tendsto.congr' heq.symm ?_
      have hinv : Tendsto (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [add_zero, inv_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num)
    rw [Real.sqrt_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have hB1_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
    simp only [Φ, Pi.div_apply]
    rw [Real.sqrt_div hB_pos.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr hB_pos,
      Real.sqrt_ne_zero'.mpr hB1_pos]
  have hWalk_equiv : (fun B : ℕ ↦ (1 / 10 : ℝ) * ((Nat.centralBinom (B + 1) : ℝ) / 4 ^ (B + 1)))
      ~[atTop] Φ := by
    have hcb := (IsEquivalent.refl (u := fun _ : ℕ ↦ (1 / 10 : ℝ))).mul
      (centralBinom_div_four_pow_isEquivalent.comp_tendsto (tendsto_add_atTop_nat 1))
    refine (hcb.congr_right ?_).trans hB1_equiv
    filter_upwards with B
    simp only [Pi.mul_apply, Function.comp_apply]
    ring
  have hWalk_o : (fun B : ℕ ↦
      (1 / 10 : ℝ) * ((Nat.centralBinom (B + 1) : ℝ) / 4 ^ (B + 1)) - Φ B) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) :=
    hWalk_equiv.isLittleO.trans_isBigO hΦ_O
  have hG_walk_o : (fun B : ℕ ↦
      rademacherProduct[fun ω ↦ |G B ω|] -
        (1 / 10 : ℝ) * ((Nat.centralBinom (B + 1) : ℝ) / 4 ^ (B + 1))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hO : (fun B : ℕ ↦
        rademacherProduct[fun ω ↦ |G B ω|] -
          (1 / 10 : ℝ) * ((Nat.centralBinom (B + 1) : ℝ) / 4 ^ (B + 1))) =O[atTop]
        (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
      refine isBigO_iff.mpr ⟨1 / 15, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with B hB1
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)]
      refine le_trans (abs_integral_abs_relDiff_rademacher_sub_le B) ?_
      rw [show (1 / 15 : ℝ) * (B : ℝ)⁻¹ = 1 / (15 * (B : ℝ)) by ring]
      gcongr
      omega
    have ho : (fun B : ℕ ↦ (B : ℝ)⁻¹) =o[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have h := (rpow_isLittleO_rpow_of_lt (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_tendsto
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_neg_one] using h
    exact hO.trans_isLittleO ho
  have hG_Φ_o : (fun B : ℕ ↦ rademacherProduct[fun ω ↦ |G B ω|] - Φ B) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa only [sub_add_sub_cancel] using hG_walk_o.add hWalk_o
  have hVarG_equiv : (fun B : ℕ ↦ Var[G B; rademacherProduct]) ~[atTop]
      (fun B : ℕ ↦ (1 / 200 : ℝ) / (B : ℝ)) := by
    refine rademacher_variance_relDiff_isEquivalent.congr_right ?_
    filter_upwards with B
    ring
  have hSqrt_equiv : (fun B : ℕ ↦ √(2 / π) * √Var[G B; rademacherProduct]) ~[atTop] Φ := by
    have hs := (IsEquivalent.refl (u := fun _ : ℕ ↦ √(2 / π))).mul
      (isEquivalent_sqrt hVarG_equiv (by
        filter_upwards [eventually_ge_atTop 1] with B _
        positivity))
    refine hs.congr_right ?_
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    simp only [Φ, Pi.mul_apply]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1 / 200), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul Real.pi_pos.le,
      show (1 / 200 : ℝ) = (1 / 10 : ℝ) ^ 2 / 2 by norm_num,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [Real.sqrt_ne_zero'.mpr two_pos, Real.sqrt_ne_zero'.mpr Real.pi_pos,
      Real.sqrt_ne_zero'.mpr hB_pos]
  have hSqrt_o : (fun B : ℕ ↦ √(2 / π) * √Var[G B; rademacherProduct] - Φ B) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) :=
    hSqrt_equiv.isLittleO.trans_isBigO hΦ_O
  have hMean_O : (fun B : ℕ ↦ rademacherProduct[G B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    obtain ⟨hVarB, hVarR⟩ := isBigO_var_of_scalingNat (by norm_num : (0 : ℝ) < 2)
      tendsto_rademacherR_div rademacher_hasFirstOrderVarScalingNat
    have hM := isBigO_integral_relDiff_of_powerLaw (fun _ ↦ rademacherProduct)
      rademacherSB rademacherSR (S_inf := 10) (c := 1) (γ := 1) (sf := 2) (δ := 9)
      (by norm_num) (by norm_num) (by norm_num)
      (fun B ↦ (ae_lb_rademacherSB B).mono fun ω hω ↦ hω.trans (le_abs_self _))
      memLp_rademacherSB_four memLp_rademacherSR_four
      isLittleO_integral_rademacherSB_sub isLittleO_integral_rademacherSR_sub
      hVarB hVarR isLittleO_fourth_moment_rademacherSB
    simpa only [min_self, Real.rpow_neg_one] using hM
  have hGauss_sqrt_o : (fun B : ℕ ↦
      (∫ x : ℝ, |x| ∂gaussianReal (rademacherProduct[G B]) (Var[G B; rademacherProduct].toNNReal)) -
        √(2 / π) * √Var[G B; rademacherProduct]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hO : (fun B : ℕ ↦
        (∫ x : ℝ, |x| ∂gaussianReal (rademacherProduct[G B])
          (Var[G B; rademacherProduct].toNNReal)) -
          √(2 / π) * √Var[G B; rademacherProduct]) =O[atTop]
        (fun B : ℕ ↦ rademacherProduct[G B]) := by
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards with B
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
      have h := abs_integral_abs_gaussianReal_sub_le (rademacherProduct[G B])
        (Var[G B; rademacherProduct].toNNReal)
      simpa only [Real.coe_toNNReal _ (variance_nonneg _ _)] using h
    have ho : (fun B : ℕ ↦ (B : ℝ)⁻¹) =o[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have h := (rpow_isLittleO_rpow_of_lt (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_tendsto
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_neg_one] using h
    exact (hO.trans hMean_O).trans_isLittleO ho
  have hGauss_Φ_o : (fun B : ℕ ↦
      (∫ x : ℝ, |x| ∂gaussianReal (rademacherProduct[G B]) (Var[G B; rademacherProduct].toNNReal)) -
        Φ B) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa only [sub_add_sub_cancel] using hGauss_sqrt_o.add hSqrt_o
  simpa only [sub_sub_sub_cancel_right] using hG_Φ_o.sub hGauss_Φ_o

/-- Absolute relative difference variance asymptotics instantiated on the non-Gaussian
Rademacher nested Random Forest witness (`S_∞ = 10`, `c = 1`, `γ = 1`, `v = 1`, `sf = 2`). -/
theorem rademacher_variance_abs_relDiff_isEquivalent :
    (fun B : ℕ ↦
        Var[fun ω ↦ |relDiff (rademacherSB B ω) (rademacherSR B ω)|; rademacherProduct]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * ((1 : ℝ) / 10 ^ 2) * ((1 - (2 : ℝ)⁻¹) / (B : ℝ))) :=
  variance_abs_relDiff_isEquivalent (fun _ ↦ rademacherProduct)
    rademacherSB rademacherSR rademacherR (S_inf := 10) (c := 1) (γ := 1) (v := 1) (sf := 2)
    (δ := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun B ↦ (ae_lb_rademacherSB B).mono fun ω hω ↦ hω.trans (le_abs_self _))
    memLp_rademacherSB_four memLp_rademacherSR_four
    isLittleO_integral_rademacherSB_sub isLittleO_integral_rademacherSR_sub
    tendsto_rademacherR_div rademacher_hasFirstOrderVarScalingNat
    isLittleO_fourth_moment_rademacherSB isLittleO_fourth_moment_rademacherSR
    isLittleO_abs_integral_rademacher_sub_gaussian

private theorem signFlip_involutive (N : ℕ) (ω : ℕ → ℝ) :
    signFlip N (signFlip N ω) = ω := by
  ext t
  by_cases ht : t < N <;> simp [signFlip, ht]

/-- Central-limit distributional convergence (`TendstoInDistribution` to `𝒩(0, 1)`) of the
standardized signed relative error `(G_B - 𝔼[G_B]) / √Var[G_B]` on the non-Gaussian Rademacher
nested Random Forest witness. -/
theorem rademacher_tendstoInDistribution_relDiff
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun B ω ↦
        (relDiff (rademacherSB B ω) (rademacherSR B ω) -
            rademacherProduct[fun ω' ↦ relDiff (rademacherSB B ω') (rademacherSR B ω')]) /
          √Var[fun ω' ↦ relDiff (rademacherSB B ω') (rademacherSR B ω'); rademacherProduct])
      atTop Z (fun _ ↦ rademacherProduct) P' := by
  let coord : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let U : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, coord k ω
  let Y0 : ℕ → (ℕ → ℝ) → ℝ := fun B ω ↦
    (√((2 * (B + 1) : ℕ) : ℝ))⁻¹ * rademacherWalk (2 * (B + 1)) (signFlip (B + 1) ω)
  let G : ℕ → (ℕ → ℝ) → ℝ := fun B ω ↦ relDiff (rademacherSB B ω) (rademacherSR B ω)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun B ω ↦
    (G B ω - rademacherProduct[G B]) / √Var[G B; rademacherProduct]
  have hident : ∀ i : ℕ, IdentDistrib (coord i) (coord 0) rademacherProduct rademacherProduct :=
    fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        (hasLaw_eval_rademacherProduct i).map_eq.trans
          (hasLaw_eval_rademacherProduct 0).map_eq.symm⟩
  have hCLT : TendstoInDistribution U atTop Z (fun _ ↦ rademacherProduct) P' :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum hZ
      (integral_rademacherProduct_eval 0) (integral_rademacherProduct_eval_sq 0)
      iIndepFun_eval_rademacherProduct hident
  have hU_meas : ∀ n : ℕ, Measurable (U n) := fun n ↦
    (Finset.measurable_sum (Finset.range n) fun k _ ↦ measurable_pi_apply k).const_mul _
  have hY0_meas : ∀ B : ℕ, Measurable (Y0 B) := fun B ↦ by
    have heq : Y0 B = U (2 * (B + 1)) ∘ signFlip (B + 1) := rfl
    rw [heq]
    exact (hU_meas _).comp (measurePreserving_signFlip (B + 1)).measurable
  have hY0_dist : TendstoInDistribution Y0 atTop Z (fun _ ↦ rademacherProduct) P' := by
    refine ⟨fun B ↦ (hY0_meas B).aemeasurable, hCLT.aemeasurable_limit, ?_⟩
    have hidx : Tendsto (fun B : ℕ ↦ 2 * (B + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun B hB ↦ by omega⟩
    refine (hCLT.tendsto.comp hidx).congr fun B ↦ Subtype.ext ?_
    have heq : Y0 B = U (2 * (B + 1)) ∘ signFlip (B + 1) := rfl
    change Measure.map (U (2 * (B + 1))) rademacherProduct = Measure.map (Y0 B) rademacherProduct
    rw [heq, ← Measure.map_map (hU_meas _) (measurePreserving_signFlip (B + 1)).measurable,
      (measurePreserving_signFlip (B + 1)).map_eq]
  have hG2 : ∀ B : ℕ, MemLp (G B) 2 rademacherProduct := fun B ↦
    memLp_relDiff_of_lb rademacherProduct (δ := 9) (by norm_num)
      ((ae_lb_rademacherSB B).mono fun ω hω ↦ hω.trans (le_abs_self _))
      ((memLp_rademacherSB_four B).mono_exponent (by norm_num))
      ((memLp_rademacherSR_four B).mono_exponent (by norm_num))
  have hX2 : ∀ B : ℕ, MemLp (X B) 2 rademacherProduct := fun B ↦ by
    have hc := ((hG2 B).sub (memLp_const (rademacherProduct[G B]))).const_mul
      (√Var[G B; rademacherProduct])⁻¹
    simpa only [X, div_eq_inv_mul, Pi.sub_apply] using hc
  have hY0_lp : ∀ B : ℕ, MemLp (Y0 B) 2 rademacherProduct := fun B ↦ by
    have hmp := measurePreserving_signFlip (B + 1)
    have hW : MemLp (fun ω ↦ rademacherWalk (2 * (B + 1)) (signFlip (B + 1) ω)) 2
        rademacherProduct := by
      simpa only [Function.comp_def, ENNReal.coe_ofNat] using
        (memLp_rademacherWalk (2 * (B + 1)) 2).comp_measurePreserving hmp
    exact hW.const_mul _
  have hY0_abs_le : ∀ B : ℕ, rademacherProduct[fun ω ↦ |Y0 B ω|] ≤ 1 := fun B ↦ by
    set M := 2 * (B + 1)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hY0_sq : rademacherProduct[fun ω ↦ Y0 B ω ^ 2] = 1 := by
      have hmp := measurePreserving_signFlip (B + 1)
      have hg : AEStronglyMeasurable (fun y : ℕ → ℝ ↦ rademacherWalk M y ^ 2) rademacherProduct :=
        (memLp_rademacherWalk M 2).aestronglyMeasurable.pow 2
      have hmap := integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hg)
      rw [hmp.map_eq] at hmap
      have heq : (fun ω ↦ Y0 B ω ^ 2) =
          fun ω ↦ ((M : ℝ))⁻¹ * rademacherWalk M (signFlip (B + 1) ω) ^ 2 := by
        ext ω
        change ((√(M : ℝ))⁻¹ * rademacherWalk M (signFlip (B + 1) ω)) ^ 2 = _
        rw [mul_pow, inv_pow, Real.sq_sqrt hM_pos.le]
      rw [heq, integral_const_mul, ← hmap, integral_rademacherWalk_sq M, inv_mul_cancel₀ hM_pos.ne']
    have h1 : rademacherProduct[fun ω ↦ |Y0 B ω|] ≤
        rademacherProduct[fun ω ↦ (Y0 B ω ^ 2 + 1) / 2] := by
      refine integral_mono ((hY0_lp B).abs.integrable one_le_two)
        (((hY0_lp B).integrable_sq.add (integrable_const 1)).div_const 2) fun ω ↦ ?_
      nlinarith [sq_nonneg (|Y0 B ω| - 1), sq_abs (Y0 B ω)]
    have h2 : rademacherProduct[fun ω ↦ (Y0 B ω ^ 2 + 1) / 2] = 1 := by
      rw [integral_div, integral_add (hY0_lp B).integrable_sq (integrable_const 1), hY0_sq]
      simp
    exact h1.trans_eq h2
  let sSeq : ℕ → ℝ := fun B ↦ 1 / (10 * √((2 * (B + 1) : ℕ) : ℝ))
  have hVarG_equiv : (fun B : ℕ ↦ Var[G B; rademacherProduct]) ~[atTop]
      (fun B : ℕ ↦ sSeq B ^ 2) := by
    have h1 : (fun B : ℕ ↦ Var[G B; rademacherProduct]) ~[atTop]
        (fun B : ℕ ↦ (1 / 200 : ℝ) / (B : ℝ)) := by
      refine rademacher_variance_relDiff_isEquivalent.congr_right ?_
      filter_upwards with B
      ring
    refine h1.trans (isEquivalent_of_tendsto_one ?_)
    have heq : (fun B : ℕ ↦ ((1 / 200 : ℝ) / (B : ℝ)) / sSeq B ^ 2) =ᶠ[atTop]
        fun B : ℕ ↦ 1 + (B : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with B hB1
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
      have h2N_pos : (0 : ℝ) < ((2 * (B + 1) : ℕ) : ℝ) := by positivity
      simp only [sSeq, div_pow, mul_pow, one_pow, Real.sq_sqrt h2N_pos.le]
      push_cast
      field_simp [hB_pos.ne']
      ring
    refine Tendsto.congr' heq.symm ?_
    simpa only [Function.comp_def, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hVar_pos : ∀ᶠ B in atTop, 0 < Var[G B; rademacherProduct] := by
    obtain ⟨φ, hφ, heq⟩ := isEquivalent_iff_exists_eq_mul.mp hVarG_equiv
    filter_upwards [heq, hφ.eventually (lt_mem_nhds zero_lt_one)] with B hB hφB
    simp only [Pi.mul_apply] at hB
    rw [hB]
    have hs_pos : 0 < sSeq B := by simp only [sSeq]; positivity
    positivity
  have hRatio : Tendsto (fun B : ℕ ↦ sSeq B / √Var[G B; rademacherProduct]) atTop (nhds 1) := by
    have hsq := (isEquivalent_sqrt hVarG_equiv (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    obtain ⟨φ, hφ, hφ_eq⟩ := isEquivalent_iff_exists_eq_mul.mp hsq
    refine hφ.congr' ?_
    filter_upwards [hφ_eq, hVar_pos] with B hB hVB
    have hs_eq : √(sSeq B ^ 2) = sSeq B := Real.sqrt_sq (by simp only [sSeq]; positivity)
    have hσ_pos : 0 < √Var[G B; rademacherProduct] := Real.sqrt_pos.mpr hVB
    simp only [Pi.mul_apply, hs_eq] at hB
    rw [hB, mul_div_cancel_right₀ _ hσ_pos.ne']
  have hRem1 : Tendsto (fun B : ℕ ↦ (1 / (30 * ((B + 1 : ℕ) : ℝ))) / sSeq B) atTop (nhds 0) := by
    have heq : (fun B : ℕ ↦ (1 / (30 * ((B + 1 : ℕ) : ℝ))) / sSeq B) =
        fun B : ℕ ↦ (√2 / 3) * (√((B + 1 : ℕ) : ℝ))⁻¹ := by
      ext B
      have hN_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
      simp only [sSeq]
      rw [show ((2 * (B + 1) : ℕ) : ℝ) = 2 * ((B + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.sqrt_mul two_pos.le]
      field_simp [hN_pos.ne', Real.sqrt_ne_zero'.mpr hN_pos]
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [heq]
    have hsqrt_inv : Tendsto (fun B : ℕ ↦ (√((B + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    simpa only [mul_zero] using hsqrt_inv.const_mul (√2 / 3)
  have hUpper : Tendsto
      (fun B : ℕ ↦
        ((1 / (30 * ((B + 1 : ℕ) : ℝ))) / sSeq B) * (sSeq B / √Var[G B; rademacherProduct]) +
          |sSeq B / √Var[G B; rademacherProduct] - 1|)
      atTop (nhds 0) := by
    have hsub0 : Tendsto (fun B : ℕ ↦ sSeq B / √Var[G B; rademacherProduct] - 1) atTop (nhds 0) :=
      by simpa using hRatio.sub_const (1 : ℝ)
    have hsub : Tendsto (fun B : ℕ ↦ |sSeq B / √Var[G B; rademacherProduct] - 1|) atTop (nhds 0) :=
      by simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hsub0
    simpa using (hRem1.mul hRatio).add hsub
  have hL1 : Tendsto (fun B : ℕ ↦ rademacherProduct[fun ω ↦ |X B ω - Y0 B ω|]) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun B ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
      hUpper
    filter_upwards [hVar_pos] with B hVB
    have hσ_pos : 0 < √Var[G B; rademacherProduct] := Real.sqrt_pos.mpr hVB
    have hN_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
    let H : (ℕ → ℝ) → ℝ := fun ω ↦ (rademacherSR B ω - rademacherSB B ω) / 10
    have hH2 : MemLp H 2 rademacherProduct := by
      have hΔ2 : MemLp (fun ω ↦ rademacherSR B ω - rademacherSB B ω) 2 rademacherProduct :=
        ((memLp_rademacherSR_four B).mono_exponent (by norm_num)).sub
          ((memLp_rademacherSB_four B).mono_exponent (by norm_num))
      simpa only [H, div_eq_inv_mul] using hΔ2.const_mul (10 : ℝ)⁻¹
    have hH_decomp : ∀ ω, H ω = -1 / (20 * ((B + 1 : ℕ) : ℝ)) + sSeq B * Y0 B ω := fun ω ↦ by
      have hsf := rademacherSR_sub_rademacherSB_signFlip B (signFlip (B + 1) ω)
      rw [signFlip_involutive (B + 1) ω] at hsf
      have h2N_pos : (0 : ℝ) < ((2 * (B + 1) : ℕ) : ℝ) := by positivity
      simp only [H, sSeq, Y0]
      rw [hsf]
      field_simp [hN_pos.ne', Real.sqrt_ne_zero'.mpr h2N_pos]
      rw [Real.sq_sqrt h2N_pos.le, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hY0_mean : rademacherProduct[Y0 B] = 0 := by
      have hmp := measurePreserving_signFlip (B + 1)
      have hg : AEStronglyMeasurable (rademacherWalk (2 * (B + 1))) rademacherProduct :=
        (memLp_rademacherWalk (2 * (B + 1)) 2).aestronglyMeasurable
      have hmap := integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hg)
      rw [hmp.map_eq] at hmap
      simp only [Y0]
      rw [integral_const_mul, ← hmap, integral_rademacherWalk (2 * (B + 1)), mul_zero]
    have hH_mean : rademacherProduct[H] = -1 / (20 * ((B + 1 : ℕ) : ℝ)) := by
      have heq : H = fun ω ↦ -1 / (20 * ((B + 1 : ℕ) : ℝ)) + sSeq B * Y0 B ω := funext hH_decomp
      rw [heq, integral_add (integrable_const _) (((hY0_lp B).integrable one_le_two).const_mul _),
        integral_const_mul, hY0_mean, mul_zero, add_zero]
      simp
    set σ := √Var[G B; rademacherProduct]
    have hpt : ∀ ω, |X B ω - Y0 B ω| ≤
        (|G B ω - H ω| + |rademacherProduct[G B] - rademacherProduct[H]|) / σ +
          |sSeq B / σ - 1| * |Y0 B ω| := fun ω ↦ by
      have hid : X B ω - Y0 B ω =
          ((G B ω - H ω) - (rademacherProduct[G B] - rademacherProduct[H])) / σ +
            (sSeq B / σ - 1) * Y0 B ω := by
        have hHc : H ω - rademacherProduct[H] = sSeq B * Y0 B ω := by
          rw [hH_decomp ω, hH_mean]
          ring
        change (G B ω - rademacherProduct[G B]) / σ - Y0 B ω = _
        field_simp [hσ_pos.ne']
        linarith [hHc]
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hσ_pos, abs_mul]
      gcongr
      exact abs_sub _ _
    have hGH_int : Integrable (fun ω ↦ |G B ω - H ω|) rademacherProduct := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (((hG2 B).sub hH2).integrable one_le_two).abs
    have hIntL : Integrable (fun ω ↦ |X B ω - Y0 B ω|) rademacherProduct := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (((hX2 B).sub (hY0_lp B)).integrable one_le_two).abs
    let cMean : ℝ := |rademacherProduct[G B] - rademacherProduct[H]|
    have hInt1 : Integrable (fun ω ↦ (|G B ω - H ω| + cMean) / σ) rademacherProduct := by
      simpa only [Pi.add_apply] using (hGH_int.add (integrable_const cMean)).div_const σ
    have hInt2 : Integrable (fun ω ↦ |sSeq B / σ - 1| * |Y0 B ω|) rademacherProduct := by
      simpa only [Pi.abs_apply] using
        ((hY0_lp B).abs.integrable one_le_two).const_mul |sSeq B / σ - 1|
    have hIntR : Integrable
        (fun ω ↦ (|G B ω - H ω| + cMean) / σ + |sSeq B / σ - 1| * |Y0 B ω|)
        rademacherProduct := by
      simpa only [Pi.add_def] using hInt1.add hInt2
    have hmean_le : cMean ≤ rademacherProduct[fun ω ↦ |G B ω - H ω|] := by
      simp only [cMean]
      rw [← integral_sub ((hG2 B).integrable one_le_two) (hH2.integrable one_le_two)]
      simpa only [Real.norm_eq_abs] using
        (abs_integral_le_integral_abs (f := fun ω ↦ G B ω - H ω) (μ := rademacherProduct))
    have hGH_bound : rademacherProduct[fun ω ↦ |G B ω - H ω|] ≤ 1 / (60 * ((B + 1 : ℕ) : ℝ)) :=
      integral_abs_relDiff_rademacher_sub_linear_le B
    calc
      rademacherProduct[fun ω ↦ |X B ω - Y0 B ω|]
        ≤ rademacherProduct[fun ω ↦
            (|G B ω - H ω| + cMean) / σ + |sSeq B / σ - 1| * |Y0 B ω|] := by
          exact integral_mono hIntL hIntR hpt
      _ = (rademacherProduct[fun ω ↦ |G B ω - H ω|] + cMean) / σ +
          |sSeq B / σ - 1| * rademacherProduct[fun ω ↦ |Y0 B ω|] := by
        rw [integral_add hInt1 hInt2, integral_div, integral_add hGH_int (integrable_const cMean),
          integral_const_mul]
        simp
      _ ≤ (1 / (60 * ((B + 1 : ℕ) : ℝ)) + 1 / (60 * ((B + 1 : ℕ) : ℝ))) / σ +
          |sSeq B / σ - 1| * 1 := by
        gcongr
        · exact hmean_le.trans hGH_bound
        · exact hY0_abs_le B
      _ = ((1 / (30 * ((B + 1 : ℕ) : ℝ))) / sSeq B) * (sSeq B / σ) + |sSeq B / σ - 1| := by
        have hs_pos : 0 < sSeq B := by simp only [sSeq]; positivity
        field_simp [hσ_pos.ne', hs_pos.ne', hN_pos.ne']
        ring
  have heLp : Tendsto (fun B : ℕ ↦ eLpNorm ((X - Y0) B - 0) 1 rademacherProduct) atTop (nhds 0) :=
    by
    have hofReal : Tendsto
        (fun B : ℕ ↦ ENNReal.ofReal (rademacherProduct[fun ω ↦ |X B ω - Y0 B ω|]))
        atTop (nhds 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hL1
    refine hofReal.congr fun B ↦ ?_
    have hInt : Integrable ((X - Y0) B) rademacherProduct :=
      ((hX2 B).sub (hY0_lp B)).integrable one_le_two
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm hInt.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hInt]
    rfl
  have hInMeas : TendstoInMeasure rademacherProduct (X - Y0) atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp
  exact tendstoInDistribution_of_tendstoInMeasure_sub X Z hY0_dist hInMeas
    fun B ↦ (hX2 B).aemeasurable

/-- Absolute relative difference variance asymptotics on the non-Gaussian Rademacher nested Random
Forest witness deduced from `variance_abs_relDiff_isEquivalent_of_tendstoInDistribution` via
central-limit distributional convergence (`rademacher_tendstoInDistribution_relDiff`). -/
theorem rademacher_variance_abs_relDiff_isEquivalent_via_clt :
    (fun B : ℕ ↦
        Var[fun ω ↦ |relDiff (rademacherSB B ω) (rademacherSR B ω)|; rademacherProduct]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * ((1 : ℝ) / 10 ^ 2) * ((1 - (2 : ℝ)⁻¹) / (B : ℝ))) :=
  variance_abs_relDiff_isEquivalent_of_tendstoInDistribution
    (fun _ ↦ rademacherProduct) (gaussianReal 0 1) rademacherSB rademacherSR rademacherR id
    (S_inf := 10) (c := 1) (γ := 1) (v := 1) (sf := 2) (δ := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun B ↦ (ae_lb_rademacherSB B).mono fun ω hω ↦ hω.trans (le_abs_self _))
    memLp_rademacherSB_four memLp_rademacherSR_four
    isLittleO_integral_rademacherSB_sub isLittleO_integral_rademacherSR_sub
    tendsto_rademacherR_div rademacher_hasFirstOrderVarScalingNat
    isLittleO_fourth_moment_rademacherSB isLittleO_fourth_moment_rademacherSR
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
    (rademacher_tendstoInDistribution_relDiff (gaussianReal 0 1)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩)

end Papers.arxiv_2606_03549
