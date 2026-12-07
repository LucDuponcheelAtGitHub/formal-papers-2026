module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Karami, Dmitry Trukhachev, "An
   Approach to Asynchronous Unsourced Random Access", arXiv:2609.00236 (v1),
   https://arxiv.org/abs/2609.00236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_00236.SystemModel
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Preamble Correlator Moments, SINR, and Detection Tail Probabilities

Formalizes Section III (Lemma 1, Eqs. (5)–(8), (13)–(14)) and
Appendix A (Eqs. (20)–(24)) of Alireza Karami and Dmitry Trukhachev,
*"An Approach to Asynchronous Unsourced Random Access"*, `arXiv:2609.00236v1`.

## Main declarations

- `rademacherUniformMeasure`, `rademacherExpectation`, `rademacherVariance`, `rademacherChip_law`,
  `rademacher_auto_correlation`, `rademacherVariance_cross_correlation`: Rademacher moments.
- `awgnNoiseMeasure`, `awgn_correlation_variance_prob`, `correlatorJointMeasure`,
  `correlatorTotalOutput`, `integral_correlatorTotalOutput`, `variance_correlatorTotalOutput`,
  `exactCorrelatorSINR_eq_signal_sq_div_variance`, `paperLemma1SNRCor_lt_exactCorrelatorSINR`,
  `lemma1_chip_power_counterexample`, `lemma1_joint_measure_counterexample`:
  AWGN variance, joint SINR, and Lemma 1 counterexamples.
- `correlatorFalseAlarmProb`, `correlatorMissedDetectionProb`, `iterPositionMissedDetectionProb`,
  `iterPositionSuccessProb`: Gaussian tail detection probabilities (Eqs. (6)–(8), (13)–(14)).

## Source correspondence

- Section III, Lemma 1 (Eq. (5)),
  Eqs. (6)–(8), (13)–(14).
- Appendix A, Eqs. (20)–(24).

## Formalization Notes

- Lemma 1 (Eq. (5), lines 465–469) and Appendix A (Eq. (23), lines 686–693) omit a `1 / M`
  factor in the multi-user cross-correlation variance under chip power `1 / M` (see
  `lemma1_chip_power_counterexample`, `lemma1_joint_measure_counterexample`, and
  `README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2609_00236
open Finset MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Uniform Rademacher Signature Ensemble (Appendix A, lines 675–699) -/

/-- Sample space `{-1, +1}^{L × preLen}` of `L` random length-`preLen` signature sequences. -/
abbrev RademacherOmega (L preLen : ℕ) := Fin L → Fin preLen → Bool

/-- Chip `a_{i, k} ∈ {-1 / √M, 1 / √M}` of the `i`-th random signature sequence in `ω`. -/
noncomputable def rademacherChip (M : ℕ) {L preLen : ℕ} (ω : RademacherOmega L preLen)
    (i : Fin L) (k : Fin preLen) : ℝ :=
  if ω i k then 1 / √(M : ℝ) else -1 / √(M : ℝ)
lemma rademacherChip_def (M : ℕ) {L preLen : ℕ} (ω : RademacherOmega L preLen)
    (i : Fin L) (k : Fin preLen) : rademacherChip M ω i k =
      if ω i k then 1 / √(M : ℝ) else -1 / √(M : ℝ) := by unfold rademacherChip; rfl
@[simp] lemma rademacherChip_true (M : ℕ) {L preLen : ℕ} (ω : RademacherOmega L preLen)
    (i : Fin L) (k : Fin preLen) (h : ω i k = true) :
    rademacherChip M ω i k = 1 / √(M : ℝ) := by rw [rademacherChip_def, h]; rfl
@[simp] lemma rademacherChip_false (M : ℕ) {L preLen : ℕ} (ω : RademacherOmega L preLen)
    (i : Fin L) (k : Fin preLen) (h : ω i k = false) :
    rademacherChip M ω i k = -1 / √(M : ℝ) := by rw [rademacherChip_def, h]; rfl
/-- Every Rademacher chip belongs to `{-1 / √M, 1 / √M}`. -/
theorem isSignatureValue_rademacherChip (M : ℕ) {L preLen : ℕ} (ω : RademacherOmega L preLen)
    (i : Fin L) (k : Fin preLen) : IsSignatureValue M (rademacherChip M ω i k) := by
  rw [isSignatureValue_iff]; cases h : ω i k <;> simp [h]
/-- Every sequence `a⃗_i` in the Rademacher ensemble is a valid signature sequence. -/
theorem isSignatureSeq_rademacherChip (M : ℕ) {L preLen : ℕ} (ω : RademacherOmega L preLen)
    (i : Fin L) : IsSignatureSeq M (rademacherChip M ω i) :=
  (isSignatureSeq_iff M _).mpr fun k ↦ isSignatureValue_rademacherChip M ω i k
/-- Each Rademacher chip has squared amplitude `1 / M` when `0 < M`. -/
theorem rademacherChip_sq {M : ℕ} (hM : 0 < M) {L preLen : ℕ} (ω : RademacherOmega L preLen)
    (i : Fin L) (k : Fin preLen) : (rademacherChip M ω i k) ^ 2 = 1 / (M : ℝ) :=
  (isSignatureValue_rademacherChip M ω i k).sq_eq_one_div M hM

/-- Canonical uniform probability measure `uniformOn Set.univ` on `RademacherOmega L preLen`. -/
noncomputable def rademacherUniformMeasure (L preLen : ℕ) : Measure (RademacherOmega L preLen) :=
  ProbabilityTheory.uniformOn Set.univ
lemma rademacherUniformMeasure_def (L preLen : ℕ) : rademacherUniformMeasure L preLen =
    ProbabilityTheory.uniformOn Set.univ := by unfold rademacherUniformMeasure; rfl
/-- `rademacherUniformMeasure L preLen` is a probability measure. -/
instance instIsProbabilityMeasure_rademacherUniformMeasure (L preLen : ℕ) :
    IsProbabilityMeasure (rademacherUniformMeasure L preLen) := by
  rw [rademacherUniformMeasure_def]; infer_instance
private lemma measurable_rademacherOmega {L preLen : ℕ} {β : Type*} [MeasurableSpace β]
    (f : RademacherOmega L preLen → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet
private lemma memLp_rademacherOmega {L preLen : ℕ} (X : RademacherOmega L preLen → ℝ)
    (p : ℝ≥0∞) : MemLp X p (rademacherUniformMeasure L preLen) :=
  MemLp.of_bound (measurable_rademacherOmega X).aestronglyMeasurable (∑ ω, ‖X ω‖)
    (Filter.Eventually.of_forall fun ω ↦ single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ ω))

/-- Uniform expectation `𝔼[X]` over `rademacherUniformMeasure L preLen`. -/
noncomputable def rademacherExpectation {L preLen : ℕ} (X : RademacherOmega L preLen → ℝ) : ℝ :=
  ∫ ω, X ω ∂(rademacherUniformMeasure L preLen)
lemma rademacherExpectation_def {L preLen : ℕ} (X : RademacherOmega L preLen → ℝ) :
    rademacherExpectation X = ∫ ω, X ω ∂(rademacherUniformMeasure L preLen) := by
  unfold rademacherExpectation; rfl
/-- `rademacherExpectation` equals `(Fintype.card (RademacherOmega L preLen))⁻¹ * ∑ ω, X ω`. -/
theorem rademacherExpectation_eq_average {L preLen : ℕ} (X : RademacherOmega L preLen → ℝ) :
    rademacherExpectation X = ((Fintype.card (RademacherOmega L preLen) : ℝ))⁻¹ * ∑ ω, X ω := by
  rw [rademacherExpectation_def, rademacherUniformMeasure_def,
    TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
/-- Expectation of a constant on `RademacherOmega L preLen` equals that constant. -/
@[simp] theorem rademacherExpectation_const {L preLen : ℕ} (c : ℝ) :
    rademacherExpectation (fun _ : RademacherOmega L preLen ↦ c) = c := by
  rw [rademacherExpectation_eq_average, sum_const, card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos))]
/-- Additivity of `rademacherExpectation`. -/
theorem rademacherExpectation_add {L preLen : ℕ} (X Y : RademacherOmega L preLen → ℝ) :
    rademacherExpectation (fun ω ↦ X ω + Y ω) =
      rademacherExpectation X + rademacherExpectation Y := by
  simp only [rademacherExpectation_eq_average, sum_add_distrib]; ring
/-- Linearity of `rademacherExpectation` under subtraction. -/
theorem rademacherExpectation_sub {L preLen : ℕ} (X Y : RademacherOmega L preLen → ℝ) :
    rademacherExpectation (fun ω ↦ X ω - Y ω) =
      rademacherExpectation X - rademacherExpectation Y := by
  simp only [rademacherExpectation_eq_average, sum_sub_distrib]; ring
/-- Homogeneity of `rademacherExpectation`. -/
theorem rademacherExpectation_const_mul {L preLen : ℕ} (c : ℝ)
    (X : RademacherOmega L preLen → ℝ) :
    rademacherExpectation (fun ω ↦ c * X ω) = c * rademacherExpectation X := by
  simp only [rademacherExpectation_eq_average, ← mul_sum]; ring
/-- Linearity of `rademacherExpectation` across finite sums. -/
theorem rademacherExpectation_sum {ι : Type*} {L preLen : ℕ} (S : Finset ι)
    (f : ι → RademacherOmega L preLen → ℝ) :
    rademacherExpectation (fun ω ↦ ∑ s ∈ S, f s ω) = ∑ s ∈ S, rademacherExpectation (f s) := by
  simp only [rademacherExpectation_eq_average, sum_comm (s := S), mul_sum]

/-- Variance `ProbabilityTheory.variance X (rademacherUniformMeasure L preLen)`. -/
noncomputable def rademacherVariance {L preLen : ℕ} (X : RademacherOmega L preLen → ℝ) : ℝ :=
  ProbabilityTheory.variance X (rademacherUniformMeasure L preLen)
lemma rademacherVariance_def {L preLen : ℕ} (X : RademacherOmega L preLen → ℝ) :
    rademacherVariance X = ProbabilityTheory.variance X (rademacherUniformMeasure L preLen) := by
  unfold rademacherVariance; rfl
/-- Variance expansion `var(X) = 𝔼[X^2] - (𝔼[X])^2` (Appendix A, Eq. (20)). -/
theorem rademacherVariance_eq_expectation_sq_sub_sq {L preLen : ℕ}
    (X : RademacherOmega L preLen → ℝ) : rademacherVariance X =
      rademacherExpectation (fun ω ↦ (X ω) ^ 2) - (rademacherExpectation X) ^ 2 := by
  rw [rademacherVariance_def, ProbabilityTheory.variance_eq_sub (memLp_rademacherOmega X 2)]
  simp only [rademacherExpectation_def]; rfl
/-- When `𝔼[X] = 0`, `var(X) = 𝔼[X^2]` (Appendix A, line 680). -/
theorem rademacherVariance_eq_expectation_sq_of_expectation_eq_zero {L preLen : ℕ}
    {X : RademacherOmega L preLen → ℝ} (hzero : rademacherExpectation X = 0) :
    rademacherVariance X = rademacherExpectation (fun ω ↦ (X ω) ^ 2) := by
  rw [rademacherVariance_eq_expectation_sq_sub_sq, hzero]; ring

private def flipBit {L preLen : ℕ} (i₀ : Fin L) (k₀ : Fin preLen) :
    Equiv.Perm (RademacherOmega L preLen) where
  toFun ω i k := if i = i₀ ∧ k = k₀ then !ω i k else ω i k
  invFun ω i k := if i = i₀ ∧ k = k₀ then !ω i k else ω i k
  left_inv ω := by ext i k; dsimp only; split_ifs <;> simp
  right_inv ω := by ext i k; dsimp only; split_ifs <;> simp
private lemma card_filter_rademacherOmega_bit {L preLen : ℕ} (i : Fin L) (k : Fin preLen)
    (b : Bool) : 2 * (Finset.univ.filter fun ω : RademacherOmega L preLen ↦ ω i k = b).card =
      Fintype.card (RademacherOmega L preLen) := by
  let fB (v : Bool) := Finset.univ.filter fun ω : RademacherOmega L preLen ↦ ω i k = v
  have hcard : (fB true).card = (fB false).card := Finset.card_bij (fun ω _ ↦ flipBit i k ω)
    (fun ω hω ↦ mem_filter.mpr ⟨mem_univ _, by simp [flipBit, (mem_filter.mp hω).2]⟩)
    (fun _ _ _ _ h ↦ (flipBit i k).injective h) (fun ω hω ↦ ⟨flipBit i k ω, mem_filter.mpr
      ⟨mem_univ _, by simp [flipBit, (mem_filter.mp hω).2]⟩, (flipBit i k).apply_symm_apply ω⟩)
  have hpart : (fB true).card + (fB false).card = Fintype.card (RademacherOmega L preLen) := by
    rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun ω _ h1 h2 ↦ by simp [h1] at h2)]
    congr 1; ext ω; cases ω i k <;> simp
  cases b <;> dsimp only [fB] at hcard hpart <;> omega
private lemma rademacherUniformMeasure_bit_eq {L preLen : ℕ} (i : Fin L) (k : Fin preLen)
    (b : Bool) : rademacherUniformMeasure L preLen {ω | ω i k = b} = (1 / 2 : ℝ≥0∞) := by
  classical
  let t := Finset.univ.filter fun ω : RademacherOmega L preLen ↦ ω i k = b
  have hc : 2 * t.card = Fintype.card (RademacherOmega L preLen) :=
    card_filter_rademacherOmega_bit i k b
  have hpos : 0 < t.card := by have := Fintype.card_pos (α := RademacherOmega L preLen); omega
  rw [rademacherUniformMeasure_def, show {ω : RademacherOmega L preLen | ω i k = b} = (t : Set _)
      from by ext; simp [t], ← coe_univ, ProbabilityTheory.uniformOn_apply_finset,
    Finset.univ_inter, card_univ, ← hc]
  simpa [Nat.cast_mul, one_mul] using
    ENNReal.mul_div_mul_right (1 : ℝ≥0∞) 2 (Nat.cast_ne_zero.mpr hpos.ne') (by simp)
/-- For `0 < M`, `√M * rademacherChip M ω i k` has marginal law `rademacherMeasure`. -/
theorem rademacherChip_law {M : ℕ} (hM : 0 < M) {L preLen : ℕ} (i : Fin L) (k : Fin preLen) :
    ProbabilityTheory.HasLaw
      (fun ω : RademacherOmega L preLen ↦ √(M : ℝ) * rademacherChip M ω i k)
      TauCeti.Probability.rademacherMeasure (rademacherUniformMeasure L preLen) := by
  let X : RademacherOmega L preLen → ℝ := fun ω ↦ √(M : ℝ) * rademacherChip M ω i k
  have hsqrt : √(M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne'
  have hX : ∀ ω, X ω = if ω i k then 1 else -1 := fun ω ↦ by
    cases h : ω i k <;> dsimp only [X] <;> simp [h] <;> field_simp [hsqrt]
  refine ⟨(measurable_rademacherOmega X).aemeasurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_rademacherOmega X) hs,
    TauCeti.Probability.rademacherMeasure_eq]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hs]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s <;>
    [rw [show X ⁻¹' s = univ from by ext ω; cases h : ω i k <;> simp [hX, h, h1, hm1],
        measure_univ];
      rw [show X ⁻¹' s = {ω | ω i k = true} from by
        ext ω; cases h : ω i k <;> simp [hX, h, h1, hm1], rademacherUniformMeasure_bit_eq];
      rw [show X ⁻¹' s = {ω | ω i k = false} from by
        ext ω; cases h : ω i k <;> simp [hX, h, h1, hm1], rademacherUniformMeasure_bit_eq];
      rw [show X ⁻¹' s = ∅ from by ext ω; cases h : ω i k <;> simp [hX, h, h1, hm1],
        measure_empty]] <;>
    simp [h1, hm1, ENNReal.inv_two_add_inv_two]

/-! ### 2. Auto-Correlation, Bit-Flip Symmetry, and Cross-Correlation Moments (Appendix A) -/

/-- Deterministic auto-correlation `a⃗_j · a⃗_j = N_p` for `0 < M` (Appendix A, line 699). -/
theorem rademacher_auto_correlation {M N_p L : ℕ} (hM : 0 < M)
    (ω : RademacherOmega L (M * N_p)) (j : Fin L) :
    ∑ k : Fin (M * N_p), rademacherChip M ω j k * rademacherChip M ω j k = (N_p : ℝ) := by
  simp_rw [← sq, rademacherChip_sq hM, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)]
/-- Squared preamble auto-correlation `(a⃗_j · a⃗_j)^2 = N_p^2` (Appendix A, line 699). -/
theorem rademacher_auto_correlation_sq {M N_p L : ℕ} (hM : 0 < M)
    (ω : RademacherOmega L (M * N_p)) (j : Fin L) :
    (∑ k : Fin (M * N_p), rademacherChip M ω j k * rademacherChip M ω j k) ^ 2 =
      (N_p : ℝ) ^ 2 := by rw [rademacher_auto_correlation hM ω j]

private lemma rademacherChip_flipBit_self (M : ℕ) {L preLen : ℕ}
    (ω : RademacherOmega L preLen) (i₀ : Fin L) (k₀ : Fin preLen) :
    rademacherChip M (flipBit i₀ k₀ ω) i₀ k₀ = -rademacherChip M ω i₀ k₀ := by
  cases h : ω i₀ k₀ <;> simp [flipBit, h] <;> ring
private lemma rademacherChip_flipBit_of_ne (M : ℕ) {L preLen : ℕ}
    (ω : RademacherOmega L preLen) {i₀ i : Fin L} {k₀ k : Fin preLen} (hne : (i, k) ≠ (i₀, k₀)) :
    rademacherChip M (flipBit i₀ k₀ ω) i k = rademacherChip M ω i k := by
  rw [rademacherChip_def, rademacherChip_def]
  simp [flipBit, show ¬ (i = i₀ ∧ k = k₀) from fun h ↦ hne (Prod.ext h.1 h.2)]
private lemma rademacherExpectation_eq_zero_of_flip {L preLen : ℕ} (i₀ : Fin L) (k₀ : Fin preLen)
    (X : RademacherOmega L preLen → ℝ) (hodd : ∀ ω, X (flipBit i₀ k₀ ω) = -X ω) :
    rademacherExpectation X = 0 := by
  have hcomp := Equiv.sum_comp (flipBit i₀ k₀) X; simp only [hodd, sum_neg_distrib] at hcomp
  rw [rademacherExpectation_eq_average, show ∑ ω, X ω = 0 by linarith, mul_zero]

/-- Single-chip expectation vanishes: `𝔼[a_{i, k}] = 0`. -/
theorem rademacherExpectation_chip_eq_zero (M : ℕ) {L preLen : ℕ} (i : Fin L) (k : Fin preLen) :
    rademacherExpectation (fun ω : RademacherOmega L preLen ↦ rademacherChip M ω i k) = 0 :=
  rademacherExpectation_eq_zero_of_flip i k _ fun ω ↦ rademacherChip_flipBit_self M ω i k
/-- Distinct-user cross-chip expectation vanishes: `𝔼[a_{j, k} a_{i, k}] = 0` for `i ≠ j`. -/
theorem rademacherExpectation_cross_chip_eq_zero (M : ℕ) {L preLen : ℕ}
    {i j : Fin L} (hij : i ≠ j) (k : Fin preLen) :
    rademacherExpectation (fun ω : RademacherOmega L preLen ↦
      rademacherChip M ω j k * rademacherChip M ω i k) = 0 := by
  refine rademacherExpectation_eq_zero_of_flip i k _ fun ω ↦ ?_
  rw [rademacherChip_flipBit_of_ne M ω fun h ↦ hij (congrArg Prod.fst h).symm,
    rademacherChip_flipBit_self M ω i k]; ring
/-- Mean multi-user cross-correlation vanishes: `𝔼[∑_{i ≠ j} a⃗_j · a⃗_i] = 0` (Eq. (20)). -/
theorem rademacherExpectation_cross_correlation_eq_zero (M : ℕ) {L preLen : ℕ} (j : Fin L) :
    rademacherExpectation (fun ω : RademacherOmega L preLen ↦
      ∑ i ∈ Finset.univ.erase j, ∑ k : Fin preLen,
        rademacherChip M ω j k * rademacherChip M ω i k) = 0 := by
  rw [rademacherExpectation_sum]; refine sum_eq_zero fun i hi ↦ ?_; rw [rademacherExpectation_sum]
  exact sum_eq_zero fun k _ ↦ rademacherExpectation_cross_chip_eq_zero M (ne_of_mem_erase hi) k
/-- Four-chip cross moment vanishes for `(i₁, k₁) ≠ (i₂, k₂)` and `i₁ ≠ j` (line 684). -/
theorem rademacherExpectation_four_chip_eq_zero (M : ℕ) {L preLen : ℕ} {j i₁ i₂ : Fin L}
    {k₁ k₂ : Fin preLen} (hi₁ : i₁ ≠ j) (hne : (i₁, k₁) ≠ (i₂, k₂)) :
    rademacherExpectation (fun ω : RademacherOmega L preLen ↦ rademacherChip M ω j k₁ *
      rademacherChip M ω i₁ k₁ * rademacherChip M ω j k₂ * rademacherChip M ω i₂ k₂) = 0 := by
  refine rademacherExpectation_eq_zero_of_flip i₁ k₁ _ fun ω ↦ ?_
  have hne' : ∀ k, (j, k) ≠ (i₁, k₁) := fun _ h ↦ hi₁ (congrArg Prod.fst h).symm
  rw [rademacherChip_flipBit_of_ne M ω (hne' k₁), rademacherChip_flipBit_self M ω i₁ k₁,
    rademacherChip_flipBit_of_ne M ω (hne' k₂), rademacherChip_flipBit_of_ne M ω hne.symm]; ring

private noncomputable def crossTermChip (M : ℕ) {L preLen : ℕ} (j : Fin L)
    (ω : RademacherOmega L preLen) (p : Fin L × Fin preLen) : ℝ :=
  rademacherChip M ω j p.2 * rademacherChip M ω p.1 p.2
/-- Variance of the multi-user cross-correlation in terms of `(Finset.univ.erase j).card`. -/
theorem rademacherVariance_cross_correlation_card {M N_p L : ℕ} (hM : 0 < M) (j : Fin L) :
    rademacherVariance (fun ω : RademacherOmega L (M * N_p) ↦
        ∑ i ∈ Finset.univ.erase j, ∑ k : Fin (M * N_p),
          rademacherChip M ω j k * rademacherChip M ω i k) =
      (((Finset.univ.erase j).card : ℝ) * (N_p : ℝ)) / (M : ℝ) := by
  rw [rademacherVariance_eq_expectation_sq_of_expectation_eq_zero
    (rademacherExpectation_cross_correlation_eq_zero M j)]
  set P := (Finset.univ.erase j) ×ˢ (Finset.univ : Finset (Fin (M * N_p)))
  simp_rw [show ∀ ω, (∑ i ∈ Finset.univ.erase j, ∑ k : Fin (M * N_p),
      rademacherChip M ω j k * rademacherChip M ω i k) = ∑ p ∈ P, crossTermChip M j ω p from
    fun ω ↦ by rw [sum_product]; rfl, sq, sum_mul_sum]
  rw [rademacherExpectation_sum, sum_congr rfl (g := fun _ ↦ (1 / (M : ℝ)) ^ 2) fun p₁ hp₁ ↦ by
      rw [rademacherExpectation_sum, ← add_sum_erase P _ hp₁, sum_eq_zero fun p₂ hp₂ ↦ by
        simpa only [crossTermChip, ← mul_assoc] using rademacherExpectation_four_chip_eq_zero M
          (ne_of_mem_erase (mem_product.mp hp₁).1) (ne_of_mem_erase hp₂).symm,
        add_zero, show (fun ω ↦ crossTermChip M j ω p₁ * crossTermChip M j ω p₁) =
          fun _ ↦ (1 / (M : ℝ)) ^ 2 from funext fun ω ↦ by
            simp only [crossTermChip, ← sq, mul_pow, rademacherChip_sq hM, ← sq],
        rademacherExpectation_const],
    sum_const, nsmul_eq_mul, show (P.card : ℝ) = ((Finset.univ.erase j).card : ℝ) *
      ((M : ℝ) * (N_p : ℝ)) by simp [P, card_product, card_univ, Fintype.card_fin, Nat.cast_mul]]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)]
/-- Exact variance of the cross-correlation equals `((L - 1) * N_p) / M` (corrected Eq. (23)). -/
theorem rademacherVariance_cross_correlation {M N_p L : ℕ} (hM : 0 < M) (j : Fin L) :
    rademacherVariance (fun ω : RademacherOmega L (M * N_p) ↦
        ∑ i ∈ Finset.univ.erase j, ∑ k : Fin (M * N_p),
          rademacherChip M ω j k * rademacherChip M ω i k) =
      (((L : ℝ) - 1) * (N_p : ℝ)) / (M : ℝ) := by
  rw [rademacherVariance_cross_correlation_card hM j, card_erase_of_mem (mem_univ j), card_univ,
    Fintype.card_fin, Nat.cast_sub (Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)), Nat.cast_one]

/-! ### 3. AWGN Measure, Joint Correlator Variance, and SINR (Appendix A Eq. (24) & Lemma 1) -/

/-- Canonical i.i.d. AWGN product measure `∏_{k} 𝒩(0, σSq)` on `Fin preLen → ℝ`. -/
noncomputable def awgnNoiseMeasure (σSq : ℝ≥0) (preLen : ℕ) : Measure (Fin preLen → ℝ) :=
  Measure.pi (fun _ ↦ ProbabilityTheory.gaussianReal 0 σSq)
lemma awgnNoiseMeasure_def (σSq : ℝ≥0) (preLen : ℕ) : awgnNoiseMeasure σSq preLen =
    Measure.pi (fun _ ↦ ProbabilityTheory.gaussianReal 0 σSq) := by unfold awgnNoiseMeasure; rfl
/-- `awgnNoiseMeasure σSq preLen` is a probability measure. -/
instance instIsProbabilityMeasure_awgnNoiseMeasure (σSq : ℝ≥0) (preLen : ℕ) :
    IsProbabilityMeasure (awgnNoiseMeasure σSq preLen) := by
  rw [awgnNoiseMeasure_def]; infer_instance
/-- AWGN correlation variance `∑ a_k^2 σ^2 = N_p σ^2` for any signature sequence (Eq. (24)). -/
theorem awgn_correlation_variance_of_isSignatureSeq {M N_p : ℕ} (hM : 0 < M)
    {a : Fin (M * N_p) → ℝ} (ha : IsSignatureSeq M a) (σ : ℝ) :
    ∑ k : Fin (M * N_p), (a k) ^ 2 * σ ^ 2 = (N_p : ℝ) * σ ^ 2 := by
  simp_rw [fun k ↦ ((isSignatureSeq_iff M a).mp ha k).sq_eq_one_div M hM, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)]
/-- AWGN correlation variance instantiated on a Rademacher signature sequence (Eq. (24)). -/
theorem awgn_correlation_variance {M N_p L : ℕ} (hM : 0 < M)
    (ω : RademacherOmega L (M * N_p)) (j : Fin L) (σ : ℝ) :
    ∑ k : Fin (M * N_p), (rademacherChip M ω j k) ^ 2 * σ ^ 2 = (N_p : ℝ) * σ ^ 2 :=
  awgn_correlation_variance_of_isSignatureSeq hM (isSignatureSeq_rademacherChip M ω j) σ

private lemma awgn_eval_mp (σSq : ℝ≥0) {preLen : ℕ} (k : Fin preLen) :
    MeasurePreserving (Function.eval k) (awgnNoiseMeasure σSq preLen)
      (ProbabilityTheory.gaussianReal 0 σSq) := by
  rw [awgnNoiseMeasure_def]; exact MeasureTheory.measurePreserving_eval _ k
private lemma memLp_awgn_coord_mul (σSq : ℝ≥0) {preLen : ℕ} (k : Fin preLen) (c : ℝ) :
    MemLp (fun n : Fin preLen → ℝ ↦ c * n k) 2 (awgnNoiseMeasure σSq preLen) :=
  ((ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
    (awgn_eval_mp σSq k)).const_mul c
private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, MeasureTheory.integral_map hf.aemeasurable (hf.map_eq.symm ▸ hg)]

/-- Measure-theoretic AWGN correlation variance `Var[∑ k, a k * n k] = N_p * σSq` (Eq. (24)). -/
theorem awgn_correlation_variance_prob {M N_p : ℕ} (hM : 0 < M)
    {a : Fin (M * N_p) → ℝ} (ha : IsSignatureSeq M a) (σSq : ℝ≥0) :
    ProbabilityTheory.variance (fun n : Fin (M * N_p) → ℝ ↦ ∑ k, a k * n k)
        (awgnNoiseMeasure σSq (M * N_p)) = (N_p : ℝ) * (σSq : ℝ) := by
  let μ := awgnNoiseMeasure σSq (M * N_p)
  let X : Fin (M * N_p) → (Fin (M * N_p) → ℝ) → ℝ := fun k n ↦ a k * n k
  have hmem : ∀ k, MemLp (X k) 2 μ := fun k ↦ memLp_awgn_coord_mul σSq k (a k)
  have hindep : ProbabilityTheory.iIndepFun X μ := by
    dsimp only [μ]; rw [awgnNoiseMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi
      (fun k ↦ (continuous_const_mul (a k)).measurable.aemeasurable)
  have hvk (k) : ProbabilityTheory.variance (fun n : Fin (M * N_p) → ℝ ↦ n k) μ = σSq :=
    ((awgn_eval_mp σSq k).variance_fun_comp measurable_id.aemeasurable).trans
      ProbabilityTheory.variance_fun_id_gaussianReal
  rw [ProbabilityTheory.variance_fun_sum hmem, sum_congr rfl (g := fun k ↦ (a k) ^ 2 * σSq)
    fun k _ ↦ by
      rw [sum_eq_single k (fun j _ hjk ↦ (hindep.indepFun hjk.symm).covariance_eq_zero (hmem k)
          (hmem j)) (fun hk ↦ absurd (Finset.mem_univ k) hk),
        ProbabilityTheory.covariance_self (hmem k).aestronglyMeasurable.aemeasurable,
        ProbabilityTheory.variance_const_mul, hvk k]]
  simpa [Real.sq_sqrt σSq.coe_nonneg] using
    awgn_correlation_variance_of_isSignatureSeq hM ha (Real.sqrt (σSq : ℝ))

/-- Joint product probability measure `(rademacherUniformMeasure).prod (awgnNoiseMeasure)`. -/
noncomputable def correlatorJointMeasure (L M N_p : ℕ) (σSq : ℝ≥0) :
    Measure (RademacherOmega L (M * N_p) × (Fin (M * N_p) → ℝ)) :=
  (rademacherUniformMeasure L (M * N_p)).prod (awgnNoiseMeasure σSq (M * N_p))
lemma correlatorJointMeasure_def (L M N_p : ℕ) (σSq : ℝ≥0) : correlatorJointMeasure L M N_p σSq =
    (rademacherUniformMeasure L (M * N_p)).prod (awgnNoiseMeasure σSq (M * N_p)) := by
  unfold correlatorJointMeasure; rfl
/-- `correlatorJointMeasure L M N_p σSq` is a probability measure. -/
instance instIsProbabilityMeasure_correlatorJointMeasure (L M N_p : ℕ) (σSq : ℝ≥0) :
    IsProbabilityMeasure (correlatorJointMeasure L M N_p σSq) := by
  rw [correlatorJointMeasure_def]; infer_instance

/-- Total correlator output `a⃗_j · (∑_i a⃗_i + n⃗)` on the joint Rademacher-AWGN sample space. -/
noncomputable def correlatorTotalOutput (M N_p L : ℕ) (j : Fin L)
    (p : RademacherOmega L (M * N_p) × (Fin (M * N_p) → ℝ)) : ℝ :=
  ∑ k : Fin (M * N_p), rademacherChip M p.1 j k * (∑ i : Fin L, rademacherChip M p.1 i k + p.2 k)
lemma correlatorTotalOutput_def (M N_p L : ℕ) (j : Fin L)
    (p : RademacherOmega L (M * N_p) × (Fin (M * N_p) → ℝ)) :
    correlatorTotalOutput M N_p L j p = ∑ k : Fin (M * N_p),
      rademacherChip M p.1 j k * (∑ i : Fin L, rademacherChip M p.1 i k + p.2 k) := by
  unfold correlatorTotalOutput; rfl

private noncomputable def crossCorrTerm (M N_p L : ℕ) (j : Fin L)
    (ω : RademacherOmega L (M * N_p)) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, ∑ k : Fin (M * N_p), rademacherChip M ω j k * rademacherChip M ω i k
private noncomputable def crossCorrJoint (M N_p L : ℕ) (j : Fin L)
    (p : RademacherOmega L (M * N_p) × (Fin (M * N_p) → ℝ)) : ℝ := crossCorrTerm M N_p L j p.1
private noncomputable def awgnCorrTerm (M N_p L : ℕ) (j : Fin L)
    (p : RademacherOmega L (M * N_p) × (Fin (M * N_p) → ℝ)) : ℝ :=
  ∑ k : Fin (M * N_p), rademacherChip M p.1 j k * p.2 k

private lemma correlatorTotalOutput_eq_decomp {M N_p L : ℕ} (hM : 0 < M) (j : Fin L) :
    correlatorTotalOutput M N_p L j =
      fun p ↦ (N_p : ℝ) + (crossCorrJoint M N_p L j + awgnCorrTerm M N_p L j) p := by
  ext p; rw [correlatorTotalOutput_def]
  simp_rw [mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm, ← add_sum_erase univ _ (Finset.mem_univ j),
    rademacher_auto_correlation hM p.1 j, add_assoc]
  rfl

private lemma memLp_awgn_corr {M N_p L : ℕ} (j : Fin L) (ω : RademacherOmega L (M * N_p))
    (σSq : ℝ≥0) : MemLp (fun n : Fin (M * N_p) → ℝ ↦ awgnCorrTerm M N_p L j (ω, n)) 2
      (awgnNoiseMeasure σSq (M * N_p)) := by
  simp only [awgnCorrTerm]
  exact MeasureTheory.memLp_finsetSum _ fun k _ ↦ memLp_awgn_coord_mul σSq k _

private lemma integral_awgn_corr_eq_zero {M N_p L : ℕ} (j : Fin L)
    (ω : RademacherOmega L (M * N_p)) (σSq : ℝ≥0) :
    ∫ n : Fin (M * N_p) → ℝ, awgnCorrTerm M N_p L j (ω, n)
      ∂(awgnNoiseMeasure σSq (M * N_p)) = 0 := by
  simp only [awgnCorrTerm]
  rw [integral_finsetSum _ fun k _ ↦ (memLp_awgn_coord_mul σSq k _).integrable one_le_two]
  exact sum_eq_zero fun k _ ↦ by
    have hk : ∫ n : Fin (M * N_p) → ℝ, n k ∂(awgnNoiseMeasure σSq (M * N_p)) = 0 :=
      (mp_integral_comp (awgn_eval_mp σSq k) measurable_id.aestronglyMeasurable).trans
        ProbabilityTheory.integral_id_gaussianReal
    rw [integral_const_mul, hk, mul_zero]

private lemma memLp_joint_awgn_corr {M N_p L : ℕ} (j : Fin L) (σSq : ℝ≥0) :
    MemLp (awgnCorrTerm M N_p L j) 2 (correlatorJointMeasure L M N_p σSq) := by
  unfold awgnCorrTerm; refine MeasureTheory.memLp_finsetSum _ fun k _ ↦ ?_
  have hbound : MemLp (fun p : RademacherOmega L (M * N_p) × (Fin (M * N_p) → ℝ) ↦
      (1 / √(M : ℝ)) * p.2 k) 2 (correlatorJointMeasure L M N_p σSq) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
      ((awgn_eval_mp σSq k).comp (by
        rw [correlatorJointMeasure_def]; exact MeasureTheory.measurePreserving_snd))).const_mul _
  refine hbound.of_le ((((measurable_rademacherOmega (fun ω : RademacherOmega L (M * N_p) ↦
      rademacherChip M ω j k)).comp measurable_fst).mul
      ((measurable_pi_apply k).comp measurable_snd)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  cases h : p.1 j k <;> simp [Real.norm_eq_abs, h, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma joint_corr_stats {M N_p L : ℕ} (j : Fin L) (σSq : ℝ≥0) :
    MemLp (crossCorrJoint M N_p L j) 2 (correlatorJointMeasure L M N_p σSq) ∧
      ∫ p, crossCorrJoint M N_p L j p ∂(correlatorJointMeasure L M N_p σSq) = 0 ∧
      ∫ p, awgnCorrTerm M N_p L j p ∂(correlatorJointMeasure L M N_p σSq) = 0 := by
  have hfst : MeasurePreserving Prod.fst (correlatorJointMeasure L M N_p σSq)
      (rademacherUniformMeasure L (M * N_p)) := by
    rw [correlatorJointMeasure_def]; exact MeasureTheory.measurePreserving_fst
  have hint := (memLp_joint_awgn_corr (M := M) (N_p := N_p) j σSq).integrable one_le_two
  refine ⟨(memLp_rademacherOmega _ 2).comp_measurePreserving hfst, ?_, ?_⟩
  · change ∫ p, crossCorrTerm M N_p L j (Prod.fst p) ∂_ = 0
    rw [mp_integral_comp hfst (measurable_rademacherOmega _).aestronglyMeasurable,
      ← rademacherExpectation_def]; exact rademacherExpectation_cross_correlation_eq_zero M j
  · rw [correlatorJointMeasure_def] at hint ⊢
    simp_rw [integral_prod _ hint, integral_awgn_corr_eq_zero j _ σSq, integral_zero]

/-- Joint mean of the correlator output equals `N_p` (Section III, Lemma 1). -/
theorem integral_correlatorTotalOutput {M N_p L : ℕ} (hM : 0 < M) (j : Fin L) (σSq : ℝ≥0) :
    ∫ p, correlatorTotalOutput M N_p L j p ∂(correlatorJointMeasure L M N_p σSq) = (N_p : ℝ) := by
  obtain ⟨hI_mem, hI_int, hN_int⟩ := joint_corr_stats (M := M) (N_p := N_p) j σSq
  have hN_mem := memLp_joint_awgn_corr (M := M) (N_p := N_p) j σSq
  rw [correlatorTotalOutput_eq_decomp hM j, integral_add (integrable_const _)
      ((hI_mem.add hN_mem).integrable one_le_two), integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_add' (hI_mem.integrable one_le_two) (hN_mem.integrable one_le_two),
    hI_int, hN_int, add_zero, add_zero]

/-- Exact joint correlator variance `((L - 1) * N_p) / M + N_p * σSq` (Eqs. (23)–(24)). -/
theorem variance_correlatorTotalOutput {M N_p L : ℕ} (hM : 0 < M) (j : Fin L) (σSq : ℝ≥0) :
    ProbabilityTheory.variance (correlatorTotalOutput M N_p L j)
        (correlatorJointMeasure L M N_p σSq) =
      (((L : ℝ) - 1) * (N_p : ℝ)) / (M : ℝ) + (N_p : ℝ) * (σSq : ℝ) := by
  obtain ⟨hI_mem, hI_int, hN_int⟩ := joint_corr_stats (M := M) (N_p := N_p) j σSq
  have hN_mem := memLp_joint_awgn_corr (M := M) (N_p := N_p) j σSq
  have hIN_mem := hI_mem.add hN_mem
  rw [correlatorTotalOutput_eq_decomp hM j,
    ProbabilityTheory.variance_const_add hIN_mem.aestronglyMeasurable,
    ProbabilityTheory.variance_of_integral_eq_zero hIN_mem.aestronglyMeasurable.aemeasurable
      (by rw [integral_add' (hI_mem.integrable one_le_two) (hN_mem.integrable one_le_two),
            hI_int, hN_int, add_zero]),
    correlatorJointMeasure_def, integral_prod _ (by
      rw [← correlatorJointMeasure_def]; exact hIN_mem.integrable_sq)]
  have hinner (ω) : (∫ n, (crossCorrTerm M N_p L j ω + awgnCorrTerm M N_p L j (ω, n)) ^ 2
      ∂(awgnNoiseMeasure σSq (M * N_p))) =
      (crossCorrTerm M N_p L j ω) ^ 2 + (N_p : ℝ) * (σSq : ℝ) := by
    let c := crossCorrTerm M N_p L j ω
    let f : (Fin (M * N_p) → ℝ) → ℝ := fun n ↦ awgnCorrTerm M N_p L j (ω, n)
    have hmN := memLp_awgn_corr (M := M) (N_p := N_p) j ω σSq
    have hvar := (ProbabilityTheory.variance_const_add hmN.aestronglyMeasurable (c := c)).trans
      (by simpa only [awgnCorrTerm] using
        awgn_correlation_variance_prob hM (isSignatureSeq_rademacherChip M ω j) σSq)
    have hsub := ProbabilityTheory.variance_eq_sub ((memLp_const c).add hmN)
    simp only [Pi.add_apply, Pi.pow_apply] at hsub
    rw [integral_add (integrable_const _) (hmN.integrable one_le_two), integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_awgn_corr_eq_zero j ω σSq, add_zero] at hsub
    change ProbabilityTheory.variance (fun n ↦ c + f n) _ = _ at hsub
    rw [hvar] at hsub; linarith
  simp only [Pi.add_apply, crossCorrJoint]; simp_rw [hinner]
  rw [integral_add (memLp_rademacherOmega _ 2).integrable_sq (integrable_const _), integral_const,
    smul_eq_mul, probReal_univ, one_mul, ← rademacherExpectation_def]
  simp only [crossCorrTerm]
  rw [← rademacherVariance_eq_expectation_sq_of_expectation_eq_zero
      (rademacherExpectation_cross_correlation_eq_zero M j),
    rademacherVariance_cross_correlation hM j]

/-! ### 4. Exact Correlator SINR, Lemma 1 Discrepancy, and Counterexample (Eq. (5)) -/

/-- Exact preamble correlator SINR `(N_p)^2 / (((L - 1) * N_p) / M + σ^2 * N_p)`. -/
noncomputable def exactCorrelatorSINR (L N_p M : ℕ) (σ : ℝ) : ℝ :=
  (N_p : ℝ) ^ 2 / ((((L : ℝ) - 1) * (N_p : ℝ)) / (M : ℝ) + σ ^ 2 * (N_p : ℝ))
lemma exactCorrelatorSINR_def (L N_p M : ℕ) (σ : ℝ) : exactCorrelatorSINR L N_p M σ =
    (N_p : ℝ) ^ 2 / ((((L : ℝ) - 1) * (N_p : ℝ)) / (M : ℝ) + σ ^ 2 * (N_p : ℝ)) := by
  unfold exactCorrelatorSINR; rfl
/-- Ratio `(𝔼[Z])^2 / Var[Z]` under `correlatorJointMeasure` equals `exactCorrelatorSINR`. -/
theorem exactCorrelatorSINR_eq_signal_sq_div_variance {M N_p L : ℕ} (hM : 0 < M)
    (j : Fin L) (σSq : ℝ≥0) :
    (∫ p, correlatorTotalOutput M N_p L j p ∂(correlatorJointMeasure L M N_p σSq)) ^ 2 /
        ProbabilityTheory.variance (correlatorTotalOutput M N_p L j)
          (correlatorJointMeasure L M N_p σSq) =
      exactCorrelatorSINR L N_p M (Real.sqrt σSq) := by
  rw [integral_correlatorTotalOutput hM j σSq, variance_correlatorTotalOutput hM j σSq,
    exactCorrelatorSINR_def, Real.sq_sqrt σSq.coe_nonneg, mul_comm (σSq : ℝ) (N_p : ℝ)]

/-- Correlator SINR formula `(N_p)^2 / ((L - 1) * N_p + σ^2 * N_p)` in Lemma 1 Eq. (5). -/
noncomputable def paperLemma1SNRCor (L N_p : ℕ) (σ : ℝ) : ℝ :=
  (N_p : ℝ) ^ 2 / (((L : ℝ) - 1) * (N_p : ℝ) + σ ^ 2 * (N_p : ℝ))
lemma paperLemma1SNRCor_def (L N_p : ℕ) (σ : ℝ) : paperLemma1SNRCor L N_p σ =
    (N_p : ℝ) ^ 2 / (((L : ℝ) - 1) * (N_p : ℝ) + σ ^ 2 * (N_p : ℝ)) := by
  unfold paperLemma1SNRCor; rfl
/-- Cancellation of `N_p` in `exactCorrelatorSINR` when `0 < M` and `0 < N_p`. -/
theorem exactCorrelatorSINR_eq_simplified {L N_p M : ℕ} {σ : ℝ}
    (hM : 0 < M) (hNp : 0 < N_p) (hden : ((L : ℝ) - 1) / (M : ℝ) + σ ^ 2 ≠ 0) :
    exactCorrelatorSINR L N_p M σ = (N_p : ℝ) / (((L : ℝ) - 1) / (M : ℝ) + σ ^ 2) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [exactCorrelatorSINR_def, div_eq_div_iff (mul_ne_zero hden (Nat.cast_ne_zero.mpr hNp.ne') |>
    fun h ↦ by convert h using 1; field_simp [hMne]) hden]; field_simp [hMne]
/-- Cancellation of `N_p` in `paperLemma1SNRCor` (Section III, Lemma 1, Eq. (5)). -/
theorem paperLemma1SNRCor_eq_simplified {L N_p : ℕ} {σ : ℝ}
    (hNp : 0 < N_p) (hden : ((L : ℝ) - 1) + σ ^ 2 ≠ 0) :
    paperLemma1SNRCor L N_p σ = (N_p : ℝ) / (((L : ℝ) - 1) + σ ^ 2) := by
  rw [paperLemma1SNRCor_def, div_eq_div_iff (mul_ne_zero hden (Nat.cast_ne_zero.mpr hNp.ne') |>
    fun h ↦ by convert h using 1; ring) hden]; ring
/-- For `M = 1`, `exactCorrelatorSINR` agrees identically with `paperLemma1SNRCor`. -/
theorem exactCorrelatorSINR_one_eq_paperLemma1SNRCor (L N_p : ℕ) (σ : ℝ) :
    exactCorrelatorSINR L N_p 1 σ = paperLemma1SNRCor L N_p σ := by
  simp [exactCorrelatorSINR_def, paperLemma1SNRCor_def]
/-- For `2 ≤ L`, `2 ≤ M`, `0 < N_p`, and `0 ≤ σ`, `paperLemma1SNRCor < exactCorrelatorSINR`. -/
theorem paperLemma1SNRCor_lt_exactCorrelatorSINR {L M N_p : ℕ} {σ : ℝ}
    (hL : 2 ≤ L) (hM : 2 ≤ M) (hNp : 0 < N_p) (hσ : 0 ≤ σ) :
    paperLemma1SNRCor L N_p σ < exactCorrelatorSINR L N_p M σ := by
  have hLgt : (0 : ℝ) < (L : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < L))
  have hMgt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr hNp
  have hden : 0 < (((L : ℝ) - 1) * (N_p : ℝ)) / (M : ℝ) + σ ^ 2 * (N_p : ℝ) :=
    add_pos_of_pos_of_nonneg (div_pos (mul_pos hLgt hNp_pos) (by linarith))
      (mul_nonneg (pow_nonneg hσ 2) hNp_pos.le)
  rw [paperLemma1SNRCor_def, exactCorrelatorSINR_def]
  exact div_lt_div_of_pos_left (pow_pos hNp_pos 2) hden
    (by have := div_lt_self (mul_pos hLgt hNp_pos) hMgt; linarith)
/-- For `2 ≤ L`, `2 ≤ M`, `0 < N_p`, and `0 ≤ σ`, `paperLemma1SNRCor ≠ exactCorrelatorSINR`. -/
theorem paperLemma1SNRCor_ne_exactCorrelatorSINR {L M N_p : ℕ} {σ : ℝ}
    (hL : 2 ≤ L) (hM : 2 ≤ M) (hNp : 0 < N_p) (hσ : 0 ≤ σ) :
    paperLemma1SNRCor L N_p σ ≠ exactCorrelatorSINR L N_p M σ :=
  (paperLemma1SNRCor_lt_exactCorrelatorSINR hL hM hNp hσ).ne
/-- Explicit `M = 2` counterexample (`L = 2, N_p = 1, M = 2, σ = 1`) to Eq. (23) and Eq. (5). -/
theorem lemma1_chip_power_counterexample :
    rademacherVariance (fun ω : RademacherOmega 2 (2 * 1) ↦
        ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, ∑ k : Fin (2 * 1),
          rademacherChip 2 ω ⟨0, by omega⟩ k * rademacherChip 2 ω i k) = 1 / 2 ∧
      exactCorrelatorSINR 2 1 2 1 = 2 / 3 ∧ paperLemma1SNRCor 2 1 1 = 1 / 2 ∧
      exactCorrelatorSINR 2 1 2 1 ≠ paperLemma1SNRCor 2 1 1 :=
  ⟨by rw [rademacherVariance_cross_correlation (by omega : 0 < 2) ⟨0, by omega⟩]; norm_num,
    by rw [exactCorrelatorSINR_def]; norm_num, by rw [paperLemma1SNRCor_def]; norm_num,
    by rw [exactCorrelatorSINR_def, paperLemma1SNRCor_def]; norm_num⟩

/-- Direct joint-measure refutation of Lemma 1 Eq. (5) and Appendix A Eq. (23) at
`L = 2, N_p = 1, M = 2, σ^2 = 1`: cross-correlation variance is `1 / 2 ≠ (2 - 1) * 1` and
`(𝔼[Z])^2 / Var[Z]` under `correlatorJointMeasure` equals `2 / 3 ≠ paperLemma1SNRCor 2 1 1`. -/
theorem lemma1_joint_measure_counterexample :
    rademacherVariance (fun ω : RademacherOmega 2 (2 * 1) ↦
        ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, ∑ k : Fin (2 * 1),
          rademacherChip 2 ω ⟨0, by omega⟩ k * rademacherChip 2 ω i k) ≠
        (((2 : ℝ) - 1) * (1 : ℝ)) ∧
      (∫ p, correlatorTotalOutput 2 1 2 ⟨0, by omega⟩ p ∂(correlatorJointMeasure 2 2 1 1)) ^ 2 /
          ProbabilityTheory.variance (correlatorTotalOutput 2 1 2 ⟨0, by omega⟩)
            (correlatorJointMeasure 2 2 1 1) = 2 / 3 ∧
      (∫ p, correlatorTotalOutput 2 1 2 ⟨0, by omega⟩ p ∂(correlatorJointMeasure 2 2 1 1)) ^ 2 /
          ProbabilityTheory.variance (correlatorTotalOutput 2 1 2 ⟨0, by omega⟩)
            (correlatorJointMeasure 2 2 1 1) ≠
        paperLemma1SNRCor 2 1 1 := by
  have hvar := lemma1_chip_power_counterexample.1
  have hsinr := exactCorrelatorSINR_eq_signal_sq_div_variance (N_p := 1) (L := 2)
    (by omega : 0 < 2) ⟨0, by omega⟩ (1 : ℝ≥0)
  simp only [NNReal.coe_one, Real.sqrt_one] at hsinr
  refine ⟨by rw [hvar]; norm_num, ?_, ?_⟩
  · rw [hsinr, lemma1_chip_power_counterexample.2.1]
  · rw [hsinr, lemma1_chip_power_counterexample.2.1, lemma1_chip_power_counterexample.2.2.1]
    norm_num

/-! ### 5. Gaussian Tail False-Alarm and Missed-Detection Probabilities (Eqs. (6)–(14)) -/

/-- Preamble false-alarm probability `p_false = Q(Thr / √v)` (Section III, Eq. (6)). -/
noncomputable def correlatorFalseAlarmProb (Thr v : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ (Thr / Real.sqrt v)
lemma correlatorFalseAlarmProb_def (Thr v : ℝ) : correlatorFalseAlarmProb Thr v =
    ProbabilityTheory.gaussianQ (Thr / Real.sqrt v) := by unfold correlatorFalseAlarmProb; rfl
/-- Preamble missed-detection probability `p_miss = 1 - Q((Thr - N_p) / √v)` (Eq. (8)). -/
noncomputable def correlatorMissedDetectionProb (Thr N_p v : ℝ) : ℝ :=
  1 - ProbabilityTheory.gaussianQ ((Thr - N_p) / Real.sqrt v)
lemma correlatorMissedDetectionProb_def (Thr N_p v : ℝ) :
    correlatorMissedDetectionProb Thr N_p v =
      1 - ProbabilityTheory.gaussianQ ((Thr - N_p) / Real.sqrt v) := by
  unfold correlatorMissedDetectionProb; rfl
/-- Equivalent `Q`-function form `p_miss = Q((N_p - Thr) / √v)`. -/
theorem correlatorMissedDetectionProb_eq_gaussianQ (Thr N_p v : ℝ) :
    correlatorMissedDetectionProb Thr N_p v =
      ProbabilityTheory.gaussianQ ((N_p - Thr) / Real.sqrt v) := by
  rw [correlatorMissedDetectionProb_def, ← ProbabilityTheory.gaussianQ_neg]; congr 1; ring

/-- Gaussian upper-tail integral representation of `p_false` (Section III, Eq. (6)). -/
theorem correlatorFalseAlarmProb_eq_integral {v : ℝ} (hv : 0 < v) (Thr : ℝ) :
    (∫ x in Set.Ioi Thr, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-x ^ 2 / (2 * v))) =
      correlatorFalseAlarmProb Thr v := by
  let vNN : ℝ≥0 := ⟨v, le_of_lt hv⟩
  have hvNN : vNN ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  rw [show (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-x ^ 2 / (2 * v))) =
      ProbabilityTheory.gaussianPDFReal 0 vNN from funext fun x ↦ by
        rw [ProbabilityTheory.gaussianPDFReal_def, show (vNN : ℝ) = v from rfl]; simp,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 hvNN Thr,
    show (0 - Thr) / Real.sqrt (vNN : ℝ) = -(Thr / Real.sqrt v) by
      rw [show (vNN : ℝ) = v from rfl]; ring,
    ← ProbabilityTheory.gaussianQ_eq_cdf_neg, correlatorFalseAlarmProb_def]
/-- Gaussian lower-tail integral representation of `p_miss` (Section III, Eq. (8)). -/
theorem correlatorMissedDetectionProb_eq_integral {v : ℝ} (hv : 0 < v) (Thr N_p : ℝ) :
    (∫ x in Set.Iic Thr,
        (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - N_p) ^ 2 / (2 * v))) =
      correlatorMissedDetectionProb Thr N_p v := by
  let vNN : ℝ≥0 := ⟨v, le_of_lt hv⟩
  have hvNN : vNN ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  rw [show (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(x - N_p) ^ 2 / (2 * v))) = ProbabilityTheory.gaussianPDFReal N_p vNN from
      funext fun x ↦ by rw [ProbabilityTheory.gaussianPDFReal_def]; rfl,
    TauCeti.Probability.integral_Iic_gaussianPDFReal N_p hvNN Thr,
    correlatorMissedDetectionProb_def, ProbabilityTheory.gaussianQ_eq_erfc_div_two]
  rw [show (vNN : ℝ) = v from rfl, TauCeti.Real.erfc_def, div_div, mul_comm (Real.sqrt v),
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
/-- `(gaussianReal 0 v).real (Set.Ioi Thr) = correlatorFalseAlarmProb Thr v` for `v ≠ 0`. -/
theorem gaussianReal_Ioi_eq_correlatorFalseAlarmProb {v : ℝ≥0} (hv : v ≠ 0) (Thr : ℝ) :
    (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioi Thr) =
      correlatorFalseAlarmProb Thr (v : ℝ) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv Thr,
    show (0 - Thr) / Real.sqrt (v : ℝ) = -(Thr / Real.sqrt (v : ℝ)) by ring,
    ← ProbabilityTheory.gaussianQ_eq_cdf_neg, correlatorFalseAlarmProb_def]
/-- `(gaussianReal N_p v).real (Set.Iic Thr)` equals `correlatorMissedDetectionProb`. -/
theorem gaussianReal_Iic_eq_correlatorMissedDetectionProb {v : ℝ≥0} (hv : v ≠ 0) (Thr N_p : ℝ) :
    (ProbabilityTheory.gaussianReal N_p v).real (Set.Iic Thr) =
      correlatorMissedDetectionProb Thr N_p (v : ℝ) := by
  rw [← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one N_p hv Thr,
    correlatorMissedDetectionProb_def, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]; ring
/-- For `v > 0`, `correlatorFalseAlarmProb` is strictly decreasing in `Thr`. -/
theorem correlatorFalseAlarmProb_strictAnti_thr {v : ℝ} (hv : 0 < v) :
    StrictAnti (fun Thr ↦ correlatorFalseAlarmProb Thr v) := fun _ _ hThr ↦ by
  simp only [correlatorFalseAlarmProb_def]
  exact ProbabilityTheory.strictAnti_gaussianQ
    (div_lt_div_of_pos_right hThr (Real.sqrt_pos.mpr hv))
/-- For `v > 0`, `correlatorMissedDetectionProb` is strictly increasing in `Thr`. -/
theorem correlatorMissedDetectionProb_strictMono_thr (N_p : ℝ) {v : ℝ} (hv : 0 < v) :
    StrictMono (fun Thr ↦ correlatorMissedDetectionProb Thr N_p v) := fun _ _ hThr ↦ by
  simp only [correlatorMissedDetectionProb_def, sub_lt_sub_iff_left]
  exact ProbabilityTheory.strictAnti_gaussianQ
    (div_lt_div_of_pos_right (sub_lt_sub_right hThr N_p) (Real.sqrt_pos.mpr hv))
/-- Under `IsAdaptiveThresholdSchedule T`, later iterations/earlier segments bound tail probs. -/
theorem IsAdaptiveThresholdSchedule.correlatorProb_bounds
    {T : ℕ → ℕ → ℝ} (hT : IsAdaptiveThresholdSchedule T)
    {i₁ i₂ τ₁ τ₂ : ℕ} (hi : i₁ ≤ i₂) (hτ : τ₁ ≤ τ₂) (N_p : ℝ) {v : ℝ} (hv : 0 < v) :
    correlatorFalseAlarmProb (T i₁ τ₂) v ≤ correlatorFalseAlarmProb (T i₂ τ₁) v ∧
      correlatorMissedDetectionProb (T i₂ τ₁) N_p v ≤
        correlatorMissedDetectionProb (T i₁ τ₂) N_p v := by
  have h := hT.le_of_iteration_ge_of_segment_le hi hτ
  exact ⟨(correlatorFalseAlarmProb_strictAnti_thr hv).antitone h,
    (correlatorMissedDetectionProb_strictMono_thr N_p hv).monotone h⟩

/-- Paper-stated first-iteration variance `(L - 1) * N_p + σ^2 * N_p` (line 474, Eqs. (6)–(8)). -/
noncomputable def paperFirstIterInterferenceNoisePower (L N_p : ℕ) (σ : ℝ) : ℝ :=
  ((L : ℝ) - 1) * (N_p : ℝ) + σ ^ 2 * (N_p : ℝ)
lemma paperFirstIterInterferenceNoisePower_def (L N_p : ℕ) (σ : ℝ) :
    paperFirstIterInterferenceNoisePower L N_p σ =
      ((L : ℝ) - 1) * (N_p : ℝ) + σ ^ 2 * (N_p : ℝ) := by
  unfold paperFirstIterInterferenceNoisePower; rfl
lemma paperFirstIterInterferenceNoisePower_pos {L N_p : ℕ} {σ : ℝ} (hL : 1 ≤ L) (hNp : 0 < N_p)
    (hσ : σ ≠ 0) : 0 < paperFirstIterInterferenceNoisePower L N_p σ := by
  have : (0 : ℝ) ≤ (L : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hL)
  rw [paperFirstIterInterferenceNoisePower_def]; positivity
/-- Exact first-iteration variance `((L - 1) * N_p) / M + σ^2 * N_p` (Eqs. (23)–(24)). -/
noncomputable def exactFirstIterInterferenceNoisePower (L N_p M : ℕ) (σ : ℝ) : ℝ :=
  (((L : ℝ) - 1) * (N_p : ℝ)) / (M : ℝ) + σ ^ 2 * (N_p : ℝ)
lemma exactFirstIterInterferenceNoisePower_def (L N_p M : ℕ) (σ : ℝ) :
    exactFirstIterInterferenceNoisePower L N_p M σ =
      (((L : ℝ) - 1) * (N_p : ℝ)) / (M : ℝ) + σ ^ 2 * (N_p : ℝ) := by
  unfold exactFirstIterInterferenceNoisePower; rfl
lemma exactFirstIterInterferenceNoisePower_pos {L N_p M : ℕ} {σ : ℝ} (hL : 1 ≤ L) (hM : 0 < M)
    (hNp : 0 < N_p) (hσ : σ ≠ 0) : 0 < exactFirstIterInterferenceNoisePower L N_p M σ := by
  have : (0 : ℝ) ≤ (L : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hL)
  rw [exactFirstIterInterferenceNoisePower_def]; positivity
/-- Paper first-iteration false-alarm probability integral identity (Eq. (6)). -/
theorem paperFirstIterFalseAlarmProb_eq_integral {L N_p : ℕ} {σ : ℝ}
    (hL : 1 ≤ L) (hNp : 0 < N_p) (hσ : σ ≠ 0) (Thr : ℝ) : (∫ x in Set.Ioi Thr,
      (Real.sqrt (2 * Real.pi * paperFirstIterInterferenceNoisePower L N_p σ))⁻¹ *
        Real.exp (-x ^ 2 / (2 * paperFirstIterInterferenceNoisePower L N_p σ))) =
    correlatorFalseAlarmProb Thr (paperFirstIterInterferenceNoisePower L N_p σ) :=
  correlatorFalseAlarmProb_eq_integral (paperFirstIterInterferenceNoisePower_pos hL hNp hσ) Thr
/-- Paper first-iteration missed-detection probability integral identity (Eq. (8)). -/
theorem paperFirstIterMissedDetectionProb_eq_integral {L N_p : ℕ} {σ : ℝ}
    (hL : 1 ≤ L) (hNp : 0 < N_p) (hσ : σ ≠ 0) (Thr : ℝ) : (∫ x in Set.Iic Thr,
      (Real.sqrt (2 * Real.pi * paperFirstIterInterferenceNoisePower L N_p σ))⁻¹ *
        Real.exp (-(x - (N_p : ℝ)) ^ 2 / (2 * paperFirstIterInterferenceNoisePower L N_p σ))) =
    correlatorMissedDetectionProb Thr (N_p : ℝ) (paperFirstIterInterferenceNoisePower L N_p σ) :=
  correlatorMissedDetectionProb_eq_integral
    (paperFirstIterInterferenceNoisePower_pos hL hNp hσ) Thr (N_p : ℝ)
/-- Exact first-iteration false-alarm probability integral identity. -/
theorem exactFirstIterFalseAlarmProb_eq_integral {L N_p M : ℕ} {σ : ℝ}
    (hL : 1 ≤ L) (hM : 0 < M) (hNp : 0 < N_p) (hσ : σ ≠ 0) (Thr : ℝ) : (∫ x in Set.Ioi Thr,
      (Real.sqrt (2 * Real.pi * exactFirstIterInterferenceNoisePower L N_p M σ))⁻¹ *
        Real.exp (-x ^ 2 / (2 * exactFirstIterInterferenceNoisePower L N_p M σ))) =
    correlatorFalseAlarmProb Thr (exactFirstIterInterferenceNoisePower L N_p M σ) :=
  correlatorFalseAlarmProb_eq_integral (exactFirstIterInterferenceNoisePower_pos hL hM hNp hσ) Thr
/-- Exact first-iteration missed-detection probability integral identity. -/
theorem exactFirstIterMissedDetectionProb_eq_integral {L N_p M : ℕ} {σ : ℝ}
    (hL : 1 ≤ L) (hM : 0 < M) (hNp : 0 < N_p) (hσ : σ ≠ 0) (Thr : ℝ) : (∫ x in Set.Iic Thr,
      (Real.sqrt (2 * Real.pi * exactFirstIterInterferenceNoisePower L N_p M σ))⁻¹ *
        Real.exp (-(x - (N_p : ℝ)) ^ 2 / (2 * exactFirstIterInterferenceNoisePower L N_p M σ))) =
    correlatorMissedDetectionProb Thr (N_p : ℝ)
      (exactFirstIterInterferenceNoisePower L N_p M σ) :=
  correlatorMissedDetectionProb_eq_integral
    (exactFirstIterInterferenceNoisePower_pos hL hM hNp hσ) Thr (N_p : ℝ)
/-- Specialization of false-alarm and missed-detection probabilities to `0.85 * N_p`. -/
theorem correlatorProbs_at_eightyFivePercent_thr (N_p : ℕ) (v : ℝ) :
    correlatorFalseAlarmProb ((85 / 100 : ℝ) * (N_p : ℝ)) v =
        ProbabilityTheory.gaussianQ (((85 / 100 : ℝ) * (N_p : ℝ)) / Real.sqrt v) ∧
      correlatorMissedDetectionProb ((85 / 100 : ℝ) * (N_p : ℝ)) (N_p : ℝ) v =
        1 - ProbabilityTheory.gaussianQ (-((15 / 100 : ℝ) * (N_p : ℝ)) / Real.sqrt v) :=
  ⟨correlatorFalseAlarmProb_def _ _, by rw [correlatorMissedDetectionProb_def]; congr 2; ring⟩

/-- Iterative position-dependent missed-detection probability `p_{miss, τ}^{(i)}` (Eq. (14)). -/
noncomputable def iterPositionMissedDetectionProb (Thr_i N_p x_tau_i : ℝ) : ℝ :=
  correlatorMissedDetectionProb Thr_i N_p (N_p * x_tau_i)
lemma iterPositionMissedDetectionProb_def (Thr_i N_p x_tau_i : ℝ) :
    iterPositionMissedDetectionProb Thr_i N_p x_tau_i =
      correlatorMissedDetectionProb Thr_i N_p (N_p * x_tau_i) := by
  unfold iterPositionMissedDetectionProb; rfl
/-- Iterative position-dependent packet detection probability `p_{success, τ}^{(i)}` (Eq. 14). -/
noncomputable def iterPositionSuccessProb (Thr_i N_p x_tau_i : ℝ) : ℝ :=
  1 - iterPositionMissedDetectionProb Thr_i N_p x_tau_i
lemma iterPositionSuccessProb_def (Thr_i N_p x_tau_i : ℝ) :
    iterPositionSuccessProb Thr_i N_p x_tau_i =
      1 - iterPositionMissedDetectionProb Thr_i N_p x_tau_i := by
  unfold iterPositionSuccessProb; rfl
/-- `iterPositionSuccessProb Thr_i N_p x_tau_i = Q((Thr_i - N_p) / √(N_p x_tau_i))`. -/
@[simp] theorem iterPositionSuccessProb_eq_gaussianQ (Thr_i N_p x_tau_i : ℝ) :
    iterPositionSuccessProb Thr_i N_p x_tau_i =
      ProbabilityTheory.gaussianQ ((Thr_i - N_p) / Real.sqrt (N_p * x_tau_i)) := by
  rw [iterPositionSuccessProb_def, iterPositionMissedDetectionProb_def,
    correlatorMissedDetectionProb_def]; ring
/-- For `0 < N_p` and `0 < x_tau_i`, `iterPositionMissedDetectionProb` is strictly positive. -/
private lemma iterPositionMissedDetectionProb_pos {Thr N_p x_tau_i : ℝ}
    (hNp : 0 < N_p) (hx : 0 < x_tau_i) :
    0 < iterPositionMissedDetectionProb Thr N_p x_tau_i := by
  let v : ℝ≥0 := ⟨N_p * x_tau_i, (mul_pos hNp hx).le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos hNp hx).ne'
  rw [iterPositionMissedDetectionProb_def, show N_p * x_tau_i = (v : ℝ) from rfl,
    ← gaussianReal_Iic_eq_correlatorMissedDetectionProb hv Thr N_p, MeasureTheory.measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hzero
  have hvol : 0 < volume (Set.Iio Thr) := isOpen_Iio.measure_pos volume ⟨Thr - 1, by simp⟩
  exact hvol.ne' (ProbabilityTheory.gaussianReal_absolutelyContinuous' N_p hv
    (measure_mono_null Set.Iio_subset_Iic_self hzero))
/-- For `0 < N_p` and `0 < x_tau_i`, `0 < iterPositionSuccessProb` (Section III). -/
theorem iterPositionSuccessProb_pos {Thr N_p x_tau_i : ℝ}
    (hNp : 0 < N_p) (hx : 0 < x_tau_i) :
    0 < iterPositionSuccessProb Thr N_p x_tau_i := by
  let v : ℝ≥0 := ⟨N_p * x_tau_i, (mul_pos hNp hx).le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos hNp hx).ne'
  have hprob : iterPositionSuccessProb Thr N_p x_tau_i =
      (ProbabilityTheory.gaussianReal N_p v).real (Set.Ioi Thr) := by
    rw [iterPositionSuccessProb_def, iterPositionMissedDetectionProb_def,
      show N_p * x_tau_i = (v : ℝ) from rfl,
      ← gaussianReal_Iic_eq_correlatorMissedDetectionProb hv Thr N_p,
      ← Set.compl_Iic, MeasureTheory.measureReal_compl measurableSet_Iic,
      MeasureTheory.probReal_univ]
  rw [hprob, MeasureTheory.measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hzero
  have hvol : 0 < volume (Set.Ioi Thr) := isOpen_Ioi.measure_pos volume ⟨Thr + 1, by simp⟩
  exact hvol.ne' (ProbabilityTheory.gaussianReal_absolutelyContinuous' N_p hv hzero)
/-- For `0 < N_p` and `0 < x_tau_i`, `iterPositionSuccessProb < 1`. -/
theorem iterPositionSuccessProb_lt_one {Thr N_p x_tau_i : ℝ}
    (hNp : 0 < N_p) (hx : 0 < x_tau_i) :
    iterPositionSuccessProb Thr N_p x_tau_i < 1 := by
  rw [iterPositionSuccessProb_def]
  exact sub_lt_self 1 (iterPositionMissedDetectionProb_pos hNp hx)
/-- For `0 < N_p` and `0 < x_tau_i`, `iterPositionMissedDetectionProb ∈ (0, 1)`. -/
theorem iterPositionMissedDetectionProb_mem_Ioo {Thr N_p x_tau_i : ℝ}
    (hNp : 0 < N_p) (hx : 0 < x_tau_i) :
    0 < iterPositionMissedDetectionProb Thr N_p x_tau_i ∧
      iterPositionMissedDetectionProb Thr N_p x_tau_i < 1 := by
  refine ⟨iterPositionMissedDetectionProb_pos hNp hx, ?_⟩
  have hpos := iterPositionSuccessProb_pos (Thr := Thr) hNp hx
  rw [iterPositionSuccessProb_def] at hpos
  linarith
/-- Raising the threshold `Thr₁ ≤ Thr₂` decreases `iterPositionSuccessProb` for `0 < N_p, x`. -/
theorem iterPositionSuccessProb_anti_threshold {Thr₁ Thr₂ N_p x_tau_i : ℝ}
    (hThr : Thr₁ ≤ Thr₂) (hNp : 0 < N_p) (hx : 0 < x_tau_i) :
    iterPositionSuccessProb Thr₂ N_p x_tau_i ≤ iterPositionSuccessProb Thr₁ N_p x_tau_i := by
  simp only [iterPositionSuccessProb_eq_gaussianQ]
  exact ProbabilityTheory.antitone_gaussianQ
    ((div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (mul_pos hNp hx))).mpr
      (sub_le_sub_right hThr N_p))
/-- When `Thr ≤ N_p` and `0 < N_p`, higher interference `0 < x₁ ≤ x₂` decreases detection prob. -/
theorem iterPositionSuccessProb_anti_of_ge {Thr N_p x₁ x₂ : ℝ} (hNp : 0 < N_p)
    (hThr : Thr ≤ N_p) (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) :
    iterPositionSuccessProb Thr N_p x₂ ≤ iterPositionSuccessProb Thr N_p x₁ := by
  simp only [iterPositionSuccessProb_eq_gaussianQ, div_eq_mul_inv]
  exact ProbabilityTheory.antitone_gaussianQ (mul_le_mul_of_nonpos_left
    (inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hNp hx₁))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hNp.le))) (sub_nonpos.mpr hThr))
/-- When `N_p ≤ Thr` and `0 < N_p`, higher interference `0 < x₁ ≤ x₂` increases detection prob. -/
theorem iterPositionSuccessProb_mono_of_le {Thr N_p x₁ x₂ : ℝ} (hNp : 0 < N_p)
    (hThr : N_p ≤ Thr) (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) :
    iterPositionSuccessProb Thr N_p x₁ ≤ iterPositionSuccessProb Thr N_p x₂ := by
  simp only [iterPositionSuccessProb_eq_gaussianQ]
  exact ProbabilityTheory.antitone_gaussianQ (div_le_div_of_nonneg_left (sub_nonneg.mpr hThr)
    (Real.sqrt_pos.mpr (mul_pos hNp hx₁))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hNp.le)))

end Papers.arxiv_2609_00236
