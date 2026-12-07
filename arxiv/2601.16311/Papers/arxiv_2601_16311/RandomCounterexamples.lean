module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katelynn Huneycutt, Samantha
   Sandberg-Clark, Liz Vivas, "A Non-Autonomous Model for Parabolic Implosion",
   arXiv:2601.16311, https://arxiv.org/abs/2601.16311. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16311.RandomImplosion
public import Papers.arxiv_2601_16311.RandomMartingaleBounds
public import Papers.arxiv_2601_16311.MobiusComposition
import Papers.arxiv_2601_16311.AdditiveChebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform

/-!
# Symmetric Rademacher Counterexamples for Random Compositions (`0 < δ ≤ 1 / 2`)

This module constructs symmetric Rademacher perturbations (`±1`) on `ℕ → Bool` refuting the
literal concentration proposition `\label{prop:randombigO}` and almost-sure random implosion
theorem `\label{thm:random}` in Section 7 of `arXiv:2601.16311v1` for every `0 < δ ≤ 1 / 2`.
Repaired positive results for `δ > 1 / 2` live in `Papers.arxiv_2601_16311.RandomImplosion`.

## Main declarations

* `exists_counterexample_prop_randombigO_of_le_half`: Rademacher counterexample on `ℕ → Bool`
  establishing `E[q_N^2] ≥ c N^(1 - 2δ)` and refuting stretched-exponential concentration at scale
  `N^(-(1 + δ)/2)` for every `0 < δ ≤ 1/2`.
* `exists_counterexample_thm_random_of_le_half`: Rademacher counterexample on `ℕ → Bool` refuting
  both `q_N → 0` a.s. and compact uniform convergence `F_N → Id` a.s. for every `0 < δ ≤ 1/2`.

## Source correspondence

* `\label{prop:randombigO}`: disproved for `0 < δ ≤ 1 / 2` by
  `exists_counterexample_prop_randombigO_of_le_half`.
* `\label{thm:random}`: disproved for `0 < δ ≤ 1 / 2` by
  `exists_counterexample_thm_random_of_le_half`.

## Formalization Notes

* On symmetric Rademacher variables with `0 < δ ≤ 1 / 2`, second-moment growth `E[q_N^2] ≳ N^(1-2δ)`
  refutes literal `\label{prop:randombigO}`, while the uncentered `-η_k^2 / N^(2 + 2δ)` shift
  drives `E[q_N] ≲ -c N^(1 - 2δ)` and prevents almost-sure convergence `q_N → 0` and
  `parabolicCompMap → id` in literal `\label{thm:random}`.
-/

public section

namespace Papers.arxiv_2601_16311

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-! ### Section 4: Rademacher Counterexample to `\label{prop:randombigO}` (`0 < δ ≤ 1 / 2`) -/

private noncomputable def rademacherStepMeasure : Measure Bool :=
  Measure.uniformOfFinset (Finset.univ : Finset Bool)

private lemma isProbabilityMeasure_rademacherStepMeasure :
    IsProbabilityMeasure rademacherStepMeasure := by
  refine ⟨?_⟩
  rw [rademacherStepMeasure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_bool,
    Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ ↦ rademacherStepMeasure)

private lemma isProbabilityMeasure_rademacherMeasure :
    IsProbabilityMeasure rademacherMeasure := by
  have : IsProbabilityMeasure rademacherStepMeasure := isProbabilityMeasure_rademacherStepMeasure
  rw [rademacherMeasure]; infer_instance

private lemma rademacherMeasure_real_le_one (s : Set (ℕ → Bool)) :
    rademacherMeasure.real s ≤ 1 := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private def rademacherVal (b : Bool) : ℝ := if b then 1 else -1

private def rademacherRV (k : ℕ) (ω : ℕ → Bool) : ℝ := rademacherVal (ω k)

private lemma measurable_rademacherRV (k : ℕ) : Measurable (rademacherRV k) :=
  Measurable.of_discrete.comp (measurable_pi_apply k)

private lemma iIndepFun_rademacherRV : iIndepFun rademacherRV rademacherMeasure := by
  have : IsProbabilityMeasure rademacherStepMeasure := isProbabilityMeasure_rademacherStepMeasure
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) ↦ rademacherVal) fun _ ↦ Measurable.of_discrete

private lemma abs_rademacherRV (k : ℕ) (ω : ℕ → Bool) : |rademacherRV k ω| = 1 := by
  simp only [rademacherRV, rademacherVal]; cases ω k <;> norm_num

private lemma rademacherRV_sq (k : ℕ) (ω : ℕ → Bool) : rademacherRV k ω ^ 2 = 1 := by
  simp only [rademacherRV, rademacherVal]; cases ω k <;> norm_num

private lemma integral_rademacherRV (k : ℕ) :
    ∫ ω, rademacherRV k ω ∂rademacherMeasure = 0 := by
  have : IsProbabilityMeasure rademacherStepMeasure := isProbabilityMeasure_rademacherStepMeasure
  have hmap : rademacherMeasure.map (fun ω : ℕ → Bool ↦ ω k) = rademacherStepMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherStepMeasure) k
  have hstep : rademacherStepMeasure =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false := by
    rw [rademacherStepMeasure, Measure.uniformOfFinset]; simp
  change ∫ ω, rademacherVal ((fun ω : ℕ → Bool ↦ ω k) ω) ∂rademacherMeasure = 0
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hmap, hstep,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [rademacherVal]

private lemma abs_realPertQ_rademacher_bdd (x c : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω, |realPertQ x (fun j ↦ c * rademacherRV j ω) k| ≤ B := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨0, le_rfl, fun _ ↦ by simp⟩
  | one => exact ⟨1, zero_le_one, fun _ ↦ by simp⟩
  | more m ih0 ih1 =>
    obtain ⟨B0, _, hB0⟩ := ih0; obtain ⟨B1, _, hB1⟩ := ih1
    refine ⟨(|x| + |c|) * B1 + B0, by positivity, fun ω ↦ ?_⟩
    have hd : |c * rademacherRV (m + 1) ω| ≤ |c| := by rw [abs_mul, abs_rademacherRV, mul_one]
    have hmul : |(x + c * rademacherRV (m + 1) ω) *
          realPertQ x (fun j ↦ c * rademacherRV j ω) (m + 1)| ≤ (|x| + |c|) * B1 := by
      rw [abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl hd)) (hB1 ω)
        (abs_nonneg _) (by positivity)
    rw [realPertQ_add_two]
    exact (abs_sub _ _).trans (add_le_add hmul (hB0 ω))

private lemma integrable_realPertQ_rademacher (x c : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ realPertQ x (fun j ↦ c * rademacherRV j ω) k) rademacherMeasure := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  obtain ⟨B, _, hB⟩ := abs_realPertQ_rademacher_bdd x c k
  exact Integrable.of_bound (measurable_realPertQ x (fun j ω ↦ c * rademacherRV j ω)
    (fun j ↦ measurable_const.mul (measurable_rademacherRV j)) k).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB ω)

private lemma integrable_realPertQ_rademacher_sq (x c : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ realPertQ x (fun j ↦ c * rademacherRV j ω) k ^ 2) rademacherMeasure := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  obtain ⟨B, _, hB⟩ := abs_realPertQ_rademacher_bdd x c k
  exact Integrable.of_bound ((measurable_realPertQ x (fun j ω ↦ c * rademacherRV j ω)
      (fun j ↦ measurable_const.mul (measurable_rademacherRV j)) k).pow_const
      2).aestronglyMeasurable (B ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2)

private lemma integral_realPertQ_rademacher (x c : ℝ) (n : ℕ) :
    ∫ ω, realPertQ x (fun j ↦ c * rademacherRV j ω) n ∂rademacherMeasure = chebU x n := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  let q : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ realPertQ x (fun j ↦ c * rademacherRV j ω) k
  have hq_sm : ∀ k, StronglyMeasurable[genFiltration rademacherRV measurable_rademacherRV k]
      (q k) := fun k ↦ realPertQ_stronglyMeasurable_genFiltration rademacherRV
    measurable_rademacherRV x (fun _ y ↦ c * y) (fun _ ↦ measurable_const.mul measurable_id) k
  have hdiff : ∀ ω, q n ω - chebU x n =
      ∑ j ∈ Finset.Icc 1 (n - 1), rademacherRV j ω * (c * q j ω * chebU x (n - j)) := fun ω ↦ by
    rw [realPertQ_sub_chebU_eq_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm0 : ∀ j ∈ Finset.Icc 1 (n - 1),
      ∫ ω, rademacherRV j ω * (c * q j ω * chebU x (n - j)) ∂rademacherMeasure = 0 := fun j _ ↦ by
    obtain ⟨B, _, hB⟩ := abs_realPertQ_rademacher_bdd x c j
    exact iIndepFun.integral_mul_eq_zero_of_genFiltration iIndepFun_rademacherRV
      measurable_rademacherRV (Filter.Eventually.of_forall fun ω ↦ by rw [abs_rademacherRV])
      (integral_rademacherRV j) ((stronglyMeasurable_const.mul (hq_sm j)).mul
        stronglyMeasurable_const)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg c)) le_rfl
          (abs_nonneg _) (by positivity))
  have hint : ∀ j ∈ Finset.Icc 1 (n - 1),
      Integrable (fun ω ↦ rademacherRV j ω * (c * q j ω * chebU x (n - j)))
        rademacherMeasure := fun j _ ↦ by
    obtain ⟨B, _, hB⟩ := abs_realPertQ_rademacher_bdd x c j
    have hm : Measurable (fun ω ↦ rademacherRV j ω * (c * q j ω * chebU x (n - j))) :=
      (measurable_rademacherRV j).mul (((measurable_realPertQ x (fun j ω ↦ c * rademacherRV j ω)
        (fun k ↦ measurable_const.mul (measurable_rademacherRV k)) j).const_mul c).mul_const _)
    exact Integrable.of_bound hm.aestronglyMeasurable (|c| * B * |chebU x (n - j)|)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_rademacherRV, one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg c))
          (abs_nonneg _))
  have hzero : ∫ ω, (q n ω - chebU x n) ∂rademacherMeasure = 0 := by
    simp_rw [hdiff]; rw [integral_finsetSum _ hint]; exact Finset.sum_eq_zero hterm0
  rw [integral_sub (integrable_realPertQ_rademacher x c n) (integrable_const _),
    integral_const] at hzero
  simp only [probReal_univ, one_smul, sub_eq_zero] at hzero; exact hzero

private lemma integral_realPertQ_sub_chebU_sq_rademacher (x c : ℝ) (n : ℕ) :
    ∫ ω, (realPertQ x (fun j ↦ c * rademacherRV j ω) n - chebU x n) ^ 2 ∂rademacherMeasure =
      ∑ j ∈ Finset.Icc 1 (n - 1), (c * chebU x (n - j)) ^ 2 *
        ∫ ω, realPertQ x (fun j ↦ c * rademacherRV j ω) j ^ 2 ∂rademacherMeasure := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  let q : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ realPertQ x (fun j ↦ c * rademacherRV j ω) k
  let Y : ℕ → (ℕ → Bool) → ℝ := fun j ω ↦ c * rademacherRV j ω * q j ω * chebU x (n - j)
  have hq_sm : ∀ k, StronglyMeasurable[genFiltration rademacherRV measurable_rademacherRV k]
      (q k) := fun k ↦ realPertQ_stronglyMeasurable_genFiltration rademacherRV
    measurable_rademacherRV x (fun _ y ↦ c * y) (fun _ ↦ measurable_const.mul measurable_id) k
  have hY_sm : ∀ i j, i < j →
      StronglyMeasurable[genFiltration rademacherRV measurable_rademacherRV j] (Y i) :=
    fun i j hij ↦ ((stronglyMeasurable_const.mul (measurable_coord_genFiltration
      measurable_rademacherRV hij).stronglyMeasurable).mul
      ((hq_sm i).mono ((genFiltration rademacherRV measurable_rademacherRV).mono hij.le))).mul
      stronglyMeasurable_const
  have hY_bdd : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ ω, |Y j ω| ≤ B := fun j ↦ by
    obtain ⟨B, _, hB⟩ := abs_realPertQ_rademacher_bdd x c j
    refine ⟨|c| * B * |chebU x (n - j)|, by positivity, fun ω ↦ ?_⟩
    rw [show Y j ω = c * rademacherRV j ω * q j ω * chebU x (n - j) by rfl,
      abs_mul, abs_mul, abs_mul, abs_rademacherRV, mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg c))
      (abs_nonneg _)
  have hY_int : ∀ i j, Integrable (fun ω ↦ Y i ω * Y j ω) rademacherMeasure := fun i j ↦ by
    obtain ⟨Bi, _, hBi⟩ := hY_bdd i; obtain ⟨Bj, _, hBj⟩ := hY_bdd j
    have hm_y : ∀ k, Measurable (Y k) := fun k ↦
      (((measurable_const.mul (measurable_rademacherRV k)).mul (measurable_realPertQ x
        (fun j ω ↦ c * rademacherRV j ω)
        (fun m ↦ measurable_const.mul (measurable_rademacherRV m)) k)).mul_const _)
    exact Integrable.of_bound ((hm_y i).mul (hm_y j)).aestronglyMeasurable (Bi * Bj)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBi ω) (hBj ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hBi ω)))
  have horth_lt : ∀ i j, i < j → ∫ ω, Y i ω * Y j ω ∂rademacherMeasure = 0 := fun i j hij ↦ by
    obtain ⟨Bi, _, hBi⟩ := hY_bdd i; obtain ⟨Bj, _, hBj⟩ := abs_realPertQ_rademacher_bdd x c j
    rw [show (fun ω ↦ Y i ω * Y j ω) = fun ω ↦
        rademacherRV j ω * (c * q j ω * chebU x (n - j) * Y i ω) by ext ω; simp only [Y]; ring]
    exact iIndepFun.integral_mul_eq_zero_of_genFiltration iIndepFun_rademacherRV
      measurable_rademacherRV (Filter.Eventually.of_forall fun ω ↦ by rw [abs_rademacherRV])
      (integral_rademacherRV j) (((stronglyMeasurable_const.mul (hq_sm j)).mul
        stronglyMeasurable_const).mul (hY_sm i j hij))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hBj ω) (abs_nonneg c)) (abs_nonneg _))
          (hBi ω) (abs_nonneg _) (by positivity))
  have hsq_eq : ∀ ω, (q n ω - chebU x n) ^ 2 =
      ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (n - 1), Y i ω * Y j ω := fun ω ↦ by
    have hdiff : q n ω - chebU x n = ∑ j ∈ Finset.Icc 1 (n - 1), Y j ω := by
      rw [realPertQ_sub_chebU_eq_sum]
    rw [hdiff, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  change ∫ ω, (q n ω - chebU x n) ^ 2 ∂rademacherMeasure = _
  simp_rw [hsq_eq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hY_int i j]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hY_int i j, Finset.sum_eq_single i]
  · have hdiag : (fun ω ↦ Y i ω * Y i ω) = fun ω ↦ (c * chebU x (n - i)) ^ 2 * q i ω ^ 2 := by
      ext ω; calc Y i ω * Y i ω
          = (c * chebU x (n - i)) ^ 2 * (rademacherRV i ω ^ 2) * q i ω ^ 2 := by dsimp [Y]; ring
        _ = (c * chebU x (n - i)) ^ 2 * q i ω ^ 2 := by rw [rademacherRV_sq, mul_one]
    rw [hdiag, integral_const_mul]
  · intro j _ hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact horth_lt i j hlt
    · exact absurd rfl hij
    · rw [show (fun ω ↦ Y i ω * Y j ω) = fun ω ↦ Y j ω * Y i ω by ext ω; ring]
      exact horth_lt j i hgt
  · exact fun hi' ↦ absurd hi hi'

private lemma integral_sub_chebU_sq_rademacher_eq (x c : ℝ) (n : ℕ) :
    ∫ ω, (realPertQ x (fun j ↦ c * rademacherRV j ω) n - chebU x n) ^ 2 ∂rademacherMeasure =
      (∫ ω, realPertQ x (fun j ↦ c * rademacherRV j ω) n ^ 2 ∂rademacherMeasure) -
        chebU x n ^ 2 := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  let q : (ℕ → Bool) → ℝ := fun ω ↦ realPertQ x (fun j ↦ c * rademacherRV j ω) n
  have h1 := integrable_realPertQ_rademacher_sq x c n
  have h2 : Integrable (fun ω ↦ 2 * chebU x n * q ω) rademacherMeasure :=
    (integrable_realPertQ_rademacher x c n).const_mul _
  have heq : (fun ω ↦ (q ω - chebU x n) ^ 2) =
      (fun ω ↦ (q ω ^ 2 - 2 * chebU x n * q ω) + chebU x n ^ 2) := by
    ext ω; ring
  change ∫ ω, (q ω - chebU x n) ^ 2 ∂rademacherMeasure = _
  rw [heq, integral_add (f := fun ω ↦ q ω ^ 2 - 2 * chebU x n * q ω) (g := fun _ ↦ chebU x n ^ 2)
      (h1.sub h2) (integrable_const _),
    integral_sub (f := fun ω ↦ q ω ^ 2) (g := fun ω ↦ 2 * chebU x n * q ω) h1 h2,
    integral_const_mul, integral_const, integral_realPertQ_rademacher]
  simp only [probReal_univ, one_smul]; ring

private lemma chebU_sq_le_integral_realPertQ_sq_rademacher (x c : ℝ) (n : ℕ) :
    chebU x n ^ 2 ≤
      ∫ ω, realPertQ x (fun j ↦ c * rademacherRV j ω) n ^ 2 ∂rademacherMeasure := by
  have hnn : 0 ≤ ∫ ω, (realPertQ x (fun j ↦ c * rademacherRV j ω) n - chebU x n) ^ 2
      ∂rademacherMeasure := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sub_chebU_sq_rademacher_eq] at hnn; linarith

/-- Disproof of literal `\label{prop:randombigO}` for every `0 < δ ≤ 1 / 2`: on symmetric
Rademacher variables (`ξ N k ω = ±1`), all hypotheses hold, `E[q_N^2] ≥ c N^(1 - 2δ)` eventually,
and stretched-exponential concentration at scale `N^(-(1 + δ)/2)` fails for every exponent
`c' > 0` and constant `C > 0`. -/
theorem exists_counterexample_prop_randombigO_of_le_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : ℝ) (ξ : ℕ → ℕ → Ω → ℝ),
      0 ≤ M ∧
      (∀ N, iIndepFun (fun k : Set.Icc 1 N ↦ ξ N k) μ) ∧
      (∀ N, ∀ k ∈ Set.Icc 1 N, Measurable (ξ N k)) ∧
      (∀ N, ∀ k ∈ Set.Icc 1 N, ∀ᵐ ω ∂μ, |ξ N k ω| ≤ M) ∧
      (∀ N, ∀ k ∈ Set.Icc 1 N, ∫ ω, ξ N k ω ∂μ = 0) ∧
      (let q := fun (N : ℕ) (k : ℕ) (ω : Ω) ↦
          realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ ξ N j ω / (N : ℝ) ^ (2 + δ)) k;
        (∃ c > 0, ∀ᶠ N : ℕ in atTop,
          c * (N : ℝ) ^ (1 - 2 * δ) ≤ ∫ ω, (q N N ω) ^ 2 ∂μ) ∧
        (∀ c' > 0, ¬ ∃ C > 0, ∀ᶠ N : ℕ in atTop,
          1 - Real.exp (-c' * (N : ℝ) ^ δ) ≤
            μ.real {ω | |q N N ω| ≤ C * (N : ℝ) ^ (-(1 + δ) / 2)})) := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  refine ⟨ℕ → Bool, inferInstance, rademacherMeasure, this, 1, fun _ k ↦ rademacherRV k,
    zero_le_one, fun _ ↦ iIndepFun_rademacherRV.precomp Subtype.coe_injective,
    fun _ k _ ↦ measurable_rademacherRV k,
    fun _ k _ ↦ Filter.Eventually.of_forall fun ω ↦ by rw [abs_rademacherRV],
    fun _ k _ ↦ integral_rademacherRV k, ?_⟩
  dsimp only
  let q : ℕ → ℕ → (ℕ → Bool) → ℝ := fun (N : ℕ) k ω ↦
    realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ rademacherRV j ω / (N : ℝ) ^ (2 + δ)) k
  have hlb : ∃ c > 0, ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ) ^ (1 - 2 * δ) ≤ ∫ ω, (q N N ω) ^ 2 ∂rademacherMeasure := by
    refine ⟨1 / (32 * Real.pi ^ 4), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 8] with N hN8
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    let c : ℝ := ((N : ℝ) ^ (2 + δ))⁻¹
    have hq_eq : ∀ k ω, q N k ω = realPertQ (2 * Real.cos (Real.pi / N))
        (fun j ↦ c * rademacherRV j ω) k := fun k ω ↦ by simp only [q, c, div_eq_inv_mul]
    simp_rw [hq_eq]
    have hvar := integral_realPertQ_sub_chebU_sq_rademacher (2 * Real.cos (Real.pi / N)) c N
    rw [chebU_pi_div_N hN2] at hvar; simp only [sub_zero] at hvar
    have hsub_sum : ∑ j ∈ Finset.Icc (N / 4 + 1) (N / 2),
          (c * chebU (2 * Real.cos (Real.pi / N)) (N - j)) ^ 2 *
            ∫ ω, realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ c * rademacherRV j ω) j ^ 2
              ∂rademacherMeasure ≤
        ∑ j ∈ Finset.Icc 1 (N - 1),
          (c * chebU (2 * Real.cos (Real.pi / N)) (N - j)) ^ 2 *
            ∫ ω, realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ c * rademacherRV j ω) j ^ 2
              ∂rademacherMeasure :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
        fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hterm_lb : ∀ j ∈ Finset.Icc (N / 4 + 1) (N / 2),
        c ^ 2 * (((N : ℝ) / Real.pi) ^ 4 * (1 / 4 : ℝ)) ≤
          (c * chebU (2 * Real.cos (Real.pi / N)) (N - j)) ^ 2 *
            ∫ ω, realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ c * rademacherRV j ω) j ^ 2
              ∂rademacherMeasure := by
      intro j hj; rw [Finset.mem_Icc] at hj
      have hsin_pos := sin_pi_div_pos hN2
      have hinv_sin : (N : ℝ) / Real.pi ≤ 1 / Real.sin (Real.pi / N) := by
        rw [div_le_div_iff₀ Real.pi_pos hsin_pos, one_mul, mul_comm]
        exact (le_div_iff₀ hNpos).mp (Real.sin_le (by positivity))
      have harg_lo : Real.pi / 4 ≤ (j : ℝ) * (Real.pi / N) := by
        have h4 : (N : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * j)
        rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) hNpos]; nlinarith [Real.pi_pos]
      have harg_hi : (j : ℝ) * (Real.pi / N) ≤ Real.pi / 2 := by
        have h2 : 2 * (j : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * j ≤ N)
        rw [mul_div_assoc', div_le_div_iff₀ hNpos (by norm_num)]; nlinarith [Real.pi_pos]
      have hsin_j : Real.sqrt 2 / 2 ≤ Real.sin ((j : ℝ) * (Real.pi / N)) := by
        rw [← Real.sin_pi_div_four]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) harg_hi harg_lo
      have hU_abs : (N : ℝ) / Real.pi * (Real.sqrt 2 / 2) ≤
          |chebU (2 * Real.cos (Real.pi / N)) j| := by
        rw [chebU_two_mul_cos_eq_div hsin_pos.ne' j, abs_div, abs_of_pos hsin_pos,
          abs_of_nonneg (by linarith [hsin_j, Real.sqrt_nonneg 2])]
        exact (mul_le_mul hinv_sin hsin_j (by positivity) (by positivity)).trans_eq (by ring)
      have hU4 : ((N : ℝ) / Real.pi) ^ 4 * (1 / 4 : ℝ) ≤
          chebU (2 * Real.cos (Real.pi / N)) j ^ 4 := by
        have h4 := pow_le_pow_left₀ (by positivity) hU_abs 4
        have hsq2 : (Real.sqrt 2 / 2) ^ 4 = (1 / 4 : ℝ) := by
          calc (Real.sqrt 2 / 2) ^ 4 = ((Real.sqrt 2 ^ 2) ^ 2) / 16 := by ring
            _ = 1 / 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        have hUp : |chebU (2 * Real.cos (Real.pi / N)) j| ^ 4 =
            chebU (2 * Real.cos (Real.pi / N)) j ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rwa [mul_pow, hsq2, hUp] at h4
      rw [chebU_pi_div_sub hN2 (by omega)]
      calc c ^ 2 * (((N : ℝ) / Real.pi) ^ 4 * (1 / 4 : ℝ))
          ≤ c ^ 2 * chebU (2 * Real.cos (Real.pi / N)) j ^ 4 :=
              mul_le_mul_of_nonneg_left hU4 (sq_nonneg c)
        _ = (c * chebU (2 * Real.cos (Real.pi / N)) j) ^ 2 *
              chebU (2 * Real.cos (Real.pi / N)) j ^ 2 := by ring
        _ ≤ (c * chebU (2 * Real.cos (Real.pi / N)) j) ^ 2 *
              ∫ ω, realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ c * rademacherRV j ω) j ^ 2
                ∂rademacherMeasure :=
              mul_le_mul_of_nonneg_left
                (chebU_sq_le_integral_realPertQ_sq_rademacher _ c j) (sq_nonneg _)
    have hcard : (N : ℝ) / 8 ≤ ((Finset.Icc (N / 4 + 1) (N / 2)).card : ℝ) := by
      rw [Nat.card_Icc]
      have h8r : (N : ℝ) ≤ 8 * ((N / 2 + 1 - (N / 4 + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ 8 * (N / 2 + 1 - (N / 4 + 1)))
      linarith
    have hpow_eq : (N : ℝ) / 8 * (c ^ 2 * (((N : ℝ) / Real.pi) ^ 4 * (1 / 4 : ℝ))) =
        1 / (32 * Real.pi ^ 4) * (N : ℝ) ^ (1 - 2 * δ) := by
      have hc2 : c ^ 2 = (N : ℝ) ^ (-4 - 2 * δ) := by
        dsimp [c]; rw [← Real.rpow_neg hNpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        congr 1; ring
      rw [hc2]
      calc (N : ℝ) / 8 * ((N : ℝ) ^ (-4 - 2 * δ) * (((N : ℝ) / Real.pi) ^ 4 * (1 / 4 : ℝ)))
          = 1 / (32 * Real.pi ^ 4) *
              ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-4 - 2 * δ) * (N : ℝ) ^ (4 : ℝ)) := by
              rw [Real.rpow_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              ring
        _ = 1 / (32 * Real.pi ^ 4) * (N : ℝ) ^ (1 - 2 * δ) := by
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 2; ring
    calc 1 / (32 * Real.pi ^ 4) * (N : ℝ) ^ (1 - 2 * δ)
        = (N : ℝ) / 8 * (c ^ 2 * (((N : ℝ) / Real.pi) ^ 4 * (1 / 4 : ℝ))) := hpow_eq.symm
      _ ≤ ((Finset.Icc (N / 4 + 1) (N / 2)).card : ℝ) *
            (c ^ 2 * (((N : ℝ) / Real.pi) ^ 4 * (1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ j ∈ Finset.Icc (N / 4 + 1) (N / 2), c ^ 2 * (((N : ℝ) / Real.pi) ^ 4 * (1 / 4 : ℝ)) :=
            by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc (N / 4 + 1) (N / 2),
            (c * chebU (2 * Real.cos (Real.pi / N)) (N - j)) ^ 2 *
              ∫ ω, realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ c * rademacherRV j ω) j ^ 2
                ∂rademacherMeasure := Finset.sum_le_sum hterm_lb
      _ ≤ ∫ ω, realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ c * rademacherRV j ω) N ^ 2
            ∂rademacherMeasure := hsub_sum.trans hvar.symm.le
  refine ⟨hlb, fun c' hc' ⟨C, hC, htail⟩ ↦ ?_⟩
  obtain ⟨c0, hc0, hlb_ev⟩ := hlb
  have hap : ∀ᶠ N : ℕ in atTop, ∀ ω, |q N N ω| ≤ N := by
    filter_upwards [abs_realPertQ_le_N_of_rpow_bound (C := 1) hδ0, eventually_ge_atTop 1] with
      N hN _ ω
    refine hN (fun j ↦ rademacherRV j ω / (N : ℝ) ^ (2 + δ)) (fun j _ ↦ ?_) N (by omega)
    rw [abs_div, abs_rademacherRV, abs_of_nonneg (by positivity)]
  have hub_ev : ∀ᶠ N : ℕ in atTop, ∫ ω, q N N ω ^ 2 ∂rademacherMeasure ≤
      C ^ 2 * (N : ℝ) ^ (-(1 + δ)) + (N : ℝ) ^ (2 : ℝ) * Real.exp (-c' * (N : ℝ) ^ δ) := by
    filter_upwards [eventually_ge_atTop 1, hap, htail] with N hN1 hapN htailN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    let E : Set (ℕ → Bool) := {ω | |q N N ω| ≤ C * (N : ℝ) ^ (-(1 + δ) / 2)}
    have hE_meas : MeasurableSet E := measurableSet_le (continuous_abs.measurable.comp
      (measurable_realPertQ _ _ (fun j ↦ (measurable_rademacherRV j).div_const _) N))
      measurable_const
    have h_int : Integrable (fun ω ↦ q N N ω ^ 2) rademacherMeasure := by
      simpa only [q, div_eq_inv_mul] using
        integrable_realPertQ_rademacher_sq (2 * Real.cos (Real.pi / N)) ((N : ℝ) ^ (2 + δ))⁻¹ N
    have hsplit := integral_add_compl hE_meas h_int
    have h1 : ∫ ω in E, q N N ω ^ 2 ∂rademacherMeasure ≤ C ^ 2 * (N : ℝ) ^ (-(1 + δ)) := by
      have hmono : ∫ ω in E, q N N ω ^ 2 ∂rademacherMeasure ≤
          ∫ _ in E, (C ^ 2 * (N : ℝ) ^ (-(1 + δ))) ∂rademacherMeasure := by
        refine setIntegral_mono_on h_int.integrableOn (integrable_const _) hE_meas fun ω hω ↦ ?_
        change |q N N ω| ≤ C * (N : ℝ) ^ (-(1 + δ) / 2) at hω
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hω 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
          show -(1 + δ) / 2 * ((2 : ℕ) : ℝ) = -(1 + δ) by push_cast; ring] at hsq
        exact hsq
      rw [setIntegral_const, smul_eq_mul] at hmono
      exact hmono.trans (mul_le_of_le_one_left (by positivity) (rademacherMeasure_real_le_one E))
    have h2 : ∫ ω in Eᶜ, q N N ω ^ 2 ∂rademacherMeasure ≤
        (N : ℝ) ^ (2 : ℝ) * Real.exp (-c' * (N : ℝ) ^ δ) := by
      have hmono : ∫ ω in Eᶜ, q N N ω ^ 2 ∂rademacherMeasure ≤
          ∫ _ in Eᶜ, ((N : ℝ) ^ (2 : ℝ)) ∂rademacherMeasure := by
        refine setIntegral_mono_on h_int.integrableOn (integrable_const _) hE_meas.compl
          fun ω _ ↦ ?_
        rw [← sq_abs (q N N ω), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (abs_nonneg _) (hapN ω) 2
      rw [setIntegral_const, smul_eq_mul, measureReal_compl hE_meas, probReal_univ] at hmono
      have hprob_compl : 1 - rademacherMeasure.real E ≤ Real.exp (-c' * (N : ℝ) ^ δ) := by
        linarith
      exact hmono.trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hprob_compl (by positivity))
    linarith
  have hlim0 : Tendsto (fun N : ℕ ↦
      C ^ 2 * (N : ℝ) ^ (-(1 + δ)) + (N : ℝ) ^ (2 : ℝ) * Real.exp (-c' * (N : ℝ) ^ δ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ C ^ 2 * (N : ℝ) ^ (-(1 + δ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 + δ)).comp
        tendsto_natCast_atTop_atTop).const_mul (C ^ 2)
    simpa using h1.add (tendsto_nat_sq_mul_exp_neg_rpow hc' hδ0)
  obtain ⟨N, hN1, hlbN, hubN, hltN⟩ := (eventually_ge_atTop 1 |>.and (hlb_ev.and (hub_ev.and
    ((tendsto_order.mp hlim0).2 (c0 / 2) (half_pos hc0))))).exists
  have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * δ) :=
    Real.one_le_rpow (by exact_mod_cast hN1) (by linarith)
  nlinarith

/-! ### Section 5: Rademacher Counterexample to `\label{thm:random}` (`0 < δ ≤ 1 / 2`) -/

private noncomputable def rademacherPhi (δ : ℝ) (N : ℕ) : ℝ :=
  Real.arccos (1 - Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) - 1 / (2 * (N : ℝ) ^ (2 + 2 * δ)))

private lemma rademacher_phi_cos {δ : ℝ} (hδ0 : 0 < δ) {N : ℕ} (hN5 : 5 ≤ N) :
    2 * Real.cos (rademacherPhi δ N) =
      2 - Real.pi ^ 2 / (N : ℝ) ^ 2 - 1 / (N : ℝ) ^ (2 + 2 * δ) ∧
    0 < rademacherPhi δ N ∧ rademacherPhi δ N ≤ Real.pi / 4 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN5_r : (5 : ℝ) ≤ N := by exact_mod_cast hN5
  have hN25 : (25 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hN2δ : (25 : ℝ) ≤ (N : ℝ) ^ (2 + 2 * δ) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (2 : ℝ) ≤ 2 + 2 * δ)
    rw [Real.rpow_two] at hpow; exact hN25.trans hpow
  have hpi2 : Real.pi ^ 2 < 10 := by have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
  let y : ℝ := 1 - Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) - 1 / (2 * (N : ℝ) ^ (2 + 2 * δ))
  have hy_lt1 : y < 1 := by
    have : 0 < Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) := by positivity
    have : 0 < 1 / (2 * (N : ℝ) ^ (2 + 2 * δ)) := by positivity
    dsimp [y]; linarith
  have hy_lo : (39 / 50 : ℝ) < y := by
    have h1 : Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) < 1 / 5 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h2 : 1 / (2 * (N : ℝ) ^ (2 + 2 * δ)) ≤ 1 / 50 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [y]; linarith
  have hsq2 : Real.sqrt 2 / 2 < 39 / 50 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨?_, Real.arccos_pos.mpr hy_lt1, Real.arccos_le_pi_div_four.mpr (hsq2.trans hy_lo).le⟩
  rw [rademacherPhi, Real.cos_arccos (by linarith) hy_lt1.le]; dsimp [y]; ring

private lemma rademacher_polyQ_eq_realPertQ {δ : ℝ} (hδ0 : 0 < δ) {N : ℕ} (hN5 : 5 ≤ N)
    (k : ℕ) (ω : ℕ → Bool) :
    polyQ (fun _ ↦ 1) (fun j ↦ ((Real.pi / N + rademacherRV j ω / (N : ℝ) ^ (1 + δ) : ℝ) : ℂ)) k =
      (realPertQ (2 * Real.cos (rademacherPhi δ N))
        (fun j ↦ (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) * rademacherRV j ω) k : ℂ) := by
  have hcos := (rademacher_phi_cos hδ0 hN5).1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [polyQ_one_eq_realPertQ (rademacherPhi δ N)]; congr 1
  refine congrArg (fun d ↦ realPertQ (2 * Real.cos (rademacherPhi δ N)) d k) (funext fun j ↦ ?_)
  have hpow1 : (N : ℝ) * (N : ℝ) ^ (1 + δ) = (N : ℝ) ^ (2 + δ) := by
    conv_rhs => rw [show (2 + δ : ℝ) = 1 + (1 + δ) by ring, Real.rpow_add hNpos, Real.rpow_one]
  have hpow2 : ((N : ℝ) ^ (1 + δ)) ^ 2 = (N : ℝ) ^ (2 + 2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
  have hsq : (Real.pi / N + rademacherRV j ω / (N : ℝ) ^ (1 + δ)) ^ 2 =
      Real.pi ^ 2 / (N : ℝ) ^ 2 +
        2 * Real.pi * rademacherRV j ω / ((N : ℝ) * (N : ℝ) ^ (1 + δ)) +
        rademacherRV j ω ^ 2 / ((N : ℝ) ^ (1 + δ)) ^ 2 := by ring
  rw [hsq, hpow1, hpow2, rademacherRV_sq, hcos]; ring

private lemma rademacher_phi_var_le {δ : ℝ} (hδ0 : 0 < δ) {N : ℕ} (hN5 : 5 ≤ N)
    (hsin_φ_lb : (2 : ℝ) / N ≤ Real.sin (rademacherPhi δ N)) :
    ∫ ω, (realPertQ (2 * Real.cos (rademacherPhi δ N))
        (fun j ↦ (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) * rademacherRV j ω) N -
        chebU (2 * Real.cos (rademacherPhi δ N)) N) ^ 2 ∂rademacherMeasure ≤
      Real.pi ^ 2 * (Real.exp Real.pi / 2) ^ 2 * (N : ℝ) ^ (1 - 2 * δ) := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hsin_φ_pos : 0 < Real.sin (rademacherPhi δ N) := lt_of_lt_of_le (by positivity) hsin_φ_lb
  let φ : ℝ := rademacherPhi δ N
  let c : ℝ := -2 * Real.pi / (N : ℝ) ^ (2 + δ)
  rw [integral_realPertQ_sub_chebU_sq_rademacher]
  have hU_bd : ∀ k : ℕ, |chebU (2 * Real.cos φ) k| ≤ (N : ℝ) / 2 := fun k ↦ by
    rw [chebU_two_mul_cos_eq_div hsin_φ_pos.ne' k, abs_div, abs_of_pos hsin_φ_pos]
    calc |Real.sin ((k : ℝ) * φ)| / Real.sin φ ≤ 1 / ((2 : ℝ) / N) :=
          div_le_div₀ (by positivity) (Real.abs_sin_le_one _) (by positivity) hsin_φ_lb
      _ = (N : ℝ) / 2 := by field_simp [hNpos.ne']
  have hq_bd : ∀ j ≤ N, ∀ ω,
      |realPertQ (2 * Real.cos φ) (fun m ↦ c * rademacherRV m ω) j| ≤
        (Real.exp Real.pi / 2) * N := fun j hj ω ↦ by
    have hcast : (realPertQ (2 * Real.cos φ) (fun m ↦ c * rademacherRV m ω) j : ℂ) =
        addPertQ (2 * Real.cos φ) (fun m ↦ (c : ℂ) * (rademacherRV m ω : ℂ)) j := by
      have hx : ((2 * Real.cos φ : ℝ) : ℂ) = 2 * Real.cos φ := by push_cast; rfl
      rw [← hx, realPertQ_ofReal]; congr 1; ext m; push_cast; rfl
    have hsum : ∑ m ∈ Finset.Icc 1 (j - 1),
        ‖(c : ℂ) * (rademacherRV m ω : ℂ)‖ / Real.sin φ ≤ Real.pi := by
      have hc_abs : |c| = 2 * Real.pi / (N : ℝ) ^ (2 + δ) := by
        dsimp [c]; rw [abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
          abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
      calc ∑ m ∈ Finset.Icc 1 (j - 1), ‖(c : ℂ) * (rademacherRV m ω : ℂ)‖ / Real.sin φ
          ≤ ∑ _m ∈ Finset.Icc 1 (j - 1), (2 * Real.pi / (N : ℝ) ^ (2 + δ)) / ((2 : ℝ) / N) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_rademacherRV, mul_one, hc_abs]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsin_φ_lb
        _ = ((Finset.Icc 1 (j - 1)).card : ℝ) *
              ((2 * Real.pi / (N : ℝ) ^ (2 + δ)) / ((2 : ℝ) / N)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((2 * Real.pi / (N : ℝ) ^ (2 + δ)) / ((2 : ℝ) / N)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (j - 1)).card ≤ N)
        _ = Real.pi / (N : ℝ) ^ δ := by
            rw [show (N : ℝ) ^ (2 + δ) = (N : ℝ) ^ 2 * (N : ℝ) ^ δ by
              rw [Real.rpow_add hNpos, Real.rpow_two]]
            field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos δ).ne']
        _ ≤ Real.pi := by
            simpa using div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_one
              (Real.one_le_rpow hN1 hδ0.le)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
    calc ‖addPertQ (2 * Real.cos φ) (fun m ↦ (c : ℂ) * (rademacherRV m ω : ℂ)) j‖
        ≤ Real.exp (∑ m ∈ Finset.Icc 1 (j - 1),
              ‖(c : ℂ) * (rademacherRV m ω : ℂ)‖ / Real.sin φ) / Real.sin φ :=
            norm_addPertQ_le_exp_div_sin hsin_φ_pos _ j
      _ ≤ Real.exp Real.pi / ((2 : ℝ) / N) :=
            div_le_div₀ (by positivity) (Real.exp_le_exp.mpr hsum) (by positivity) hsin_φ_lb
      _ = (Real.exp Real.pi / 2) * N := by field_simp [hNpos.ne']
  have hterm_le : ∀ j ∈ Finset.Icc 1 (N - 1),
      (c * chebU (2 * Real.cos φ) (N - j)) ^ 2 *
        ∫ ω, realPertQ (2 * Real.cos φ) (fun m ↦ c * rademacherRV m ω) j ^ 2 ∂rademacherMeasure ≤
        (Real.pi ^ 2 * (Real.exp Real.pi / 2) ^ 2 / N) * (N : ℝ) ^ (1 - 2 * δ) := fun j hj ↦ by
    have hjN : j ≤ N := by have := (Finset.mem_Icc.mp hj).2; omega
    have hq2 : ∫ ω, realPertQ (2 * Real.cos φ) (fun m ↦ c * rademacherRV m ω) j ^ 2
          ∂rademacherMeasure ≤ ((Real.exp Real.pi / 2) * N) ^ 2 := by
      calc ∫ ω, realPertQ (2 * Real.cos φ) (fun m ↦ c * rademacherRV m ω) j ^ 2 ∂rademacherMeasure
          ≤ ∫ _ : ℕ → Bool, ((Real.exp Real.pi / 2) * N) ^ 2 ∂rademacherMeasure :=
            integral_mono (integrable_realPertQ_rademacher_sq _ c j) (integrable_const _)
              fun ω ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hq_bd j hjN ω) 2
        _ = ((Real.exp Real.pi / 2) * N) ^ 2 := by simp
    have hcU2 : (c * chebU (2 * Real.cos φ) (N - j)) ^ 2 ≤ Real.pi ^ 2 / (N : ℝ) ^ (2 + 2 * δ) := by
      have hc2 : c ^ 2 = 4 * Real.pi ^ 2 / (N : ℝ) ^ (4 + 2 * δ) := by
        dsimp [c]; rw [div_pow, show (-2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring,
          ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; congr 2; ring
      have hU2 : chebU (2 * Real.cos φ) (N - j) ^ 2 ≤ ((N : ℝ) / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hU_bd (N - j)) 2
      rw [mul_pow]
      calc c ^ 2 * chebU (2 * Real.cos φ) (N - j) ^ 2
          ≤ (4 * Real.pi ^ 2 / (N : ℝ) ^ (4 + 2 * δ)) * ((N : ℝ) / 2) ^ 2 :=
            mul_le_mul hc2.le hU2 (sq_nonneg _) (by positivity)
        _ = Real.pi ^ 2 / (N : ℝ) ^ (2 + 2 * δ) := by
            rw [show (N : ℝ) ^ (4 + 2 * δ) = (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (2 + 2 * δ) by
              rw [← Real.rpow_add hNpos]; congr 1; ring, Real.rpow_two]
            field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos (2 + 2 * δ)).ne']; norm_num
    calc (c * chebU (2 * Real.cos φ) (N - j)) ^ 2 *
          ∫ ω, realPertQ (2 * Real.cos φ) (fun m ↦ c * rademacherRV m ω) j ^ 2 ∂rademacherMeasure
        ≤ (Real.pi ^ 2 / (N : ℝ) ^ (2 + 2 * δ)) * ((Real.exp Real.pi / 2) * N) ^ 2 :=
          mul_le_mul hcU2 hq2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (Real.pi ^ 2 * (Real.exp Real.pi / 2) ^ 2 / N) * (N : ℝ) ^ (1 - 2 * δ) := by
          rw [show (N : ℝ) ^ (2 + 2 * δ) = (N : ℝ) ^ 3 * (N : ℝ) ^ (2 * δ - 1) by
            rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hNpos]; congr 1; ring,
            show (N : ℝ) ^ (1 - 2 * δ) = ((N : ℝ) ^ (2 * δ - 1))⁻¹ by
              rw [← Real.rpow_neg hNpos.le]; congr 1; ring]
          field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos (2 * δ - 1)).ne']
  calc ∑ j ∈ Finset.Icc 1 (N - 1), (c * chebU (2 * Real.cos φ) (N - j)) ^ 2 *
        ∫ ω, realPertQ (2 * Real.cos φ) (fun m ↦ c * rademacherRV m ω) j ^ 2 ∂rademacherMeasure
      ≤ ∑ _j ∈ Finset.Icc 1 (N - 1),
          (Real.pi ^ 2 * (Real.exp Real.pi / 2) ^ 2 / N) * (N : ℝ) ^ (1 - 2 * δ) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc 1 (N - 1)).card : ℝ) *
          ((Real.pi ^ 2 * (Real.exp Real.pi / 2) ^ 2 / N) * (N : ℝ) ^ (1 - 2 * δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * ((Real.pi ^ 2 * (Real.exp Real.pi / 2) ^ 2 / N) * (N : ℝ) ^ (1 - 2 * δ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (N - 1)).card ≤ N)
    _ = Real.pi ^ 2 * (Real.exp Real.pi / 2) ^ 2 * (N : ℝ) ^ (1 - 2 * δ) := by
        field_simp [hNpos.ne']

private lemma rademacher_phi_moment_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let c₁ : ℝ := 4 / (Real.pi * (Real.pi ^ 2 + 1) ^ 2);
    let C_hi : ℝ := Real.pi * (Real.pi ^ 4 / 24 + 1 / 2) / 4;
    let K_var : ℝ := Real.pi ^ 2 * (Real.exp Real.pi / 2) ^ 2;
    ∀ᶠ N : ℕ in atTop,
      5 ≤ N ∧
      chebU (2 * Real.cos (rademacherPhi δ N)) N ≤ -c₁ * (N : ℝ) ^ (1 - 2 * δ) ∧
      (δ = 1 / 2 → |chebU (2 * Real.cos (rademacherPhi δ N)) N| ≤ C_hi / 2) ∧
      ∫ ω, (realPertQ (2 * Real.cos (rademacherPhi δ N))
        (fun j ↦ (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) * rademacherRV j ω) N -
        chebU (2 * Real.cos (rademacherPhi δ N)) N) ^ 2 ∂rademacherMeasure ≤
        K_var * (N : ℝ) ^ (1 - 2 * δ) := by
  intro c₁ C_hi K_var
  have hpow2δ : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (2 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 2 * δ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 5,
    hpow2δ.eventually_ge_atTop (C_hi / (Real.pi / 2))] with N hN5 hN_phi
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨hcos2, hphi_pos, hphi_le⟩ := rademacher_phi_cos hδ0 hN5
  let θ : ℝ := Real.pi / N
  let φ : ℝ := rademacherPhi δ N
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hNpos
  have hθ2 : θ ^ 2 / 2 = Real.pi ^ 2 / (2 * (N : ℝ) ^ 2) := by dsimp [θ]; ring
  have hcos_eq : Real.cos φ = 1 - θ ^ 2 / 2 - 1 / (2 * (N : ℝ) ^ (2 + 2 * δ)) := by
    have hpi : Real.pi ^ 2 / (N : ℝ) ^ 2 = θ ^ 2 := by dsimp [θ]; ring
    have h2 : 1 / (N : ℝ) ^ (2 + 2 * δ) = 2 * (1 / (2 * (N : ℝ) ^ (2 + 2 * δ))) := by ring
    dsimp [φ]; linarith
  have hcos_sub_lo : 1 / (2 * (N : ℝ) ^ (2 + 2 * δ)) ≤ Real.cos θ - Real.cos φ := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hcos_sub_hi : Real.cos θ - Real.cos φ ≤
      (Real.pi ^ 4 / 24 + 1 / 2) / (N : ℝ) ^ (2 + 2 * δ) := by
    have htrig : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
      have h := neg_le_of_abs_le (abs_two_sub_sq_sub_two_cos_le θ); linarith
    have hN4 : (N : ℝ) ^ (2 + 2 * δ) ≤ (N : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast (N : ℝ) 4]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith : 2 + 2 * δ ≤ ((4 : ℕ) : ℝ))
    have hθ4 : θ ^ 4 / 24 ≤ (Real.pi ^ 4 / 24) / (N : ℝ) ^ (2 + 2 * δ) := by
      rw [show θ ^ 4 / 24 = (Real.pi ^ 4 / 24) / (N : ℝ) ^ 4 by dsimp [θ]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hN4
    have hsum : (Real.pi ^ 4 / 24) / (N : ℝ) ^ (2 + 2 * δ) + 1 / (2 * (N : ℝ) ^ (2 + 2 * δ)) =
        (Real.pi ^ 4 / 24 + 1 / 2) / (N : ℝ) ^ (2 + 2 * δ) := by ring
    linarith
  have hθ_lt_φ : θ < φ := (Real.strictAntiOn_cos.lt_iff_gt
    ⟨hphi_pos.le, by linarith [Real.pi_pos]⟩
    ⟨hθ_pos.le, div_le_self Real.pi_pos.le hN1⟩).mp <| by
    have : 0 < 1 / (2 * (N : ℝ) ^ (2 + 2 * δ)) := by positivity
    linarith
  have hsin_φ_lb : (2 : ℝ) / N ≤ Real.sin φ := (two_div_le_sin_pi_div hN2).trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hθ_lt_φ.le)
  have hsin_φ_pos : 0 < Real.sin φ := lt_of_lt_of_le (by positivity) hsin_φ_lb
  have hφ_ub : φ ≤ (Real.pi ^ 2 + 1) / (2 * N) := by
    have h2sin : 2 * Real.sin (φ / 2) ^ 2 = 1 - Real.cos φ := by
      have hc := Real.cos_two_mul (φ / 2); rw [show 2 * (φ / 2) = φ by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (φ / 2)]
    have hJ : φ / Real.pi ≤ Real.sin (φ / 2) := by
      have h := Real.mul_le_sin (by positivity) (by linarith [Real.pi_pos] : φ / 2 ≤ Real.pi / 2)
      have heq : (2 : ℝ) / Real.pi * (φ / 2) = φ / Real.pi := by field_simp [Real.pi_pos.ne']
      linarith
    have hN2_le := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (2 : ℝ) ≤ 2 + 2 * δ)
    rw [Real.rpow_two] at hN2_le
    have hinv : 1 / (2 * (N : ℝ) ^ (2 + 2 * δ)) ≤ 1 / (2 * (N : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsum : θ ^ 2 / 2 + 1 / (2 * (N : ℝ) ^ 2) = (Real.pi ^ 2 + 1) / (2 * (N : ℝ) ^ 2) := by
      rw [hθ2]; ring
    have h1cos : 1 - Real.cos φ ≤ (Real.pi ^ 2 + 1) / (2 * (N : ℝ) ^ 2) := by linarith
    have hsq : φ ^ 2 ≤ ((Real.pi ^ 2 + 1) / (2 * N)) ^ 2 := by
      have h2J : 2 * (φ / Real.pi) ^ 2 ≤ 2 * Real.sin (φ / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hJ 2) (by norm_num)
      calc φ ^ 2 = (Real.pi ^ 2 / 2) * (2 * (φ / Real.pi) ^ 2) := by field_simp [Real.pi_pos.ne']
        _ ≤ (Real.pi ^ 2 / 2) * ((Real.pi ^ 2 + 1) / (2 * (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (h2J.trans (by linarith)) (by positivity)
        _ ≤ ((Real.pi ^ 2 + 1) / 2) * ((Real.pi ^ 2 + 1) / (2 * (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((Real.pi ^ 2 + 1) / (2 * N)) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hcos_id : Real.cos θ - Real.cos φ =
      2 * Real.sin ((φ + θ) / 2) * Real.sin ((φ - θ) / 2) := by
    rw [Real.cos_sub_cos, add_comm θ φ, show (θ - φ) / 2 = -((φ - θ) / 2) by ring, Real.sin_neg]
    ring
  have hpow_sp : (N : ℝ) ^ (2 + 2 * δ) = (N : ℝ) * (N : ℝ) ^ (1 + 2 * δ) := by
    conv_lhs =>
      rw [show (2 + 2 * δ : ℝ) = 1 + (1 + 2 * δ) by ring, Real.rpow_add hNpos, Real.rpow_one]
  have hΔ_lo : 1 / ((Real.pi ^ 2 + 1) * (N : ℝ) ^ (1 + 2 * δ)) ≤ φ - θ := by
    have h1 : 2 * Real.sin ((φ + θ) / 2) * Real.sin ((φ - θ) / 2) ≤ φ * (φ - θ) := by
      have hs1 := Real.sin_le (by positivity : 0 ≤ (φ + θ) / 2)
      have hs2 := Real.sin_le (by linarith : 0 ≤ (φ - θ) / 2)
      have hsn : 0 ≤ Real.sin ((φ - θ) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      calc 2 * Real.sin ((φ + θ) / 2) * Real.sin ((φ - θ) / 2)
          ≤ 2 * (((φ + θ) / 2) * ((φ - θ) / 2)) := by
            nlinarith [mul_le_mul hs1 hs2 hsn (by positivity)]
        _ = ((φ + θ) / 2) * (φ - θ) := by ring
        _ ≤ φ * (φ - θ) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : 1 / (2 * ((N : ℝ) * (N : ℝ) ^ (1 + 2 * δ))) ≤
        ((Real.pi ^ 2 + 1) / (2 * N)) * (φ - θ) := by
      have h2 := mul_le_mul_of_nonneg_right hφ_ub (by linarith : 0 ≤ φ - θ)
      rw [← hpow_sp]; linarith [hcos_sub_lo, hcos_id, h1, h2]
    rw [div_le_iff₀ (by positivity)]
    have h3' := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ 2 * (N : ℝ) * (N : ℝ) ^ (1 + 2 * δ))
    have lhs_eq : 2 * (N : ℝ) * (N : ℝ) ^ (1 + 2 * δ) *
        (1 / (2 * ((N : ℝ) * (N : ℝ) ^ (1 + 2 * δ)))) = 1 := by
      field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos (1 + 2 * δ)).ne']
    have rhs_eq : 2 * (N : ℝ) * (N : ℝ) ^ (1 + 2 * δ) *
        ((Real.pi ^ 2 + 1) / (2 * N) * (φ - θ)) =
        ((Real.pi ^ 2 + 1) * (N : ℝ) ^ (1 + 2 * δ)) * (φ - θ) := by field_simp [hNpos.ne']
    linarith
  have hΔ_hi : φ - θ ≤ C_hi / (N : ℝ) ^ (1 + 2 * δ) := by
    have hs1 : (2 : ℝ) / N ≤ Real.sin ((φ + θ) / 2) := by
      have hJ := Real.mul_le_sin (by positivity : 0 ≤ (φ + θ) / 2) (by linarith [Real.pi_pos])
      have h2p : (2 : ℝ) / N = (2 : ℝ) / Real.pi * θ := by
        dsimp [θ]; field_simp [Real.pi_pos.ne']
      exact h2p ▸ (mul_le_mul_of_nonneg_left (by linarith : θ ≤ (φ + θ) / 2)
        (by positivity)).trans hJ
    have hs2 : (φ - θ) / Real.pi ≤ Real.sin ((φ - θ) / 2) := by
      have hJ := Real.mul_le_sin (by linarith : 0 ≤ (φ - θ) / 2) (by linarith [Real.pi_pos])
      have h2p : (φ - θ) / Real.pi = (2 : ℝ) / Real.pi * ((φ - θ) / 2) := by
        field_simp [Real.pi_pos.ne']
      exact h2p ▸ hJ
    have h4 : (4 * (φ - θ)) / (Real.pi * N) ≤
        (Real.pi ^ 4 / 24 + 1 / 2) / ((N : ℝ) * (N : ℝ) ^ (1 + 2 * δ)) := by
      rw [← hpow_sp]
      have hnn1 : 0 ≤ (φ - θ) / Real.pi := div_nonneg (sub_nonneg.mpr hθ_lt_φ.le) Real.pi_pos.le
      have hnn2 : 0 ≤ Real.sin ((φ + θ) / 2) := by
        exact le_trans (by positivity : (0 : ℝ) ≤ 2 / N) hs1
      have hp := mul_le_mul hs1 hs2 hnn1 hnn2
      have hmul : (4 * (φ - θ)) / (Real.pi * N) ≤ Real.cos θ - Real.cos φ := by
        rw [hcos_id, show (4 * (φ - θ)) / (Real.pi * N) =
          2 * ((2 / N) * ((φ - θ) / Real.pi)) by ring]
        linarith
      exact hmul.trans hcos_sub_hi
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ Real.pi * (N : ℝ) / 4)
    have lhs_eq : Real.pi * (N : ℝ) / 4 * ((4 * (φ - θ)) / (Real.pi * N)) = φ - θ := by
      field_simp [Real.pi_pos.ne', hNpos.ne']
    have rhs_eq : Real.pi * (N : ℝ) / 4 *
        ((Real.pi ^ 4 / 24 + 1 / 2) / ((N : ℝ) * (N : ℝ) ^ (1 + 2 * δ))) =
        C_hi / (N : ℝ) ^ (1 + 2 * δ) := by
      dsimp [C_hi]; field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos (1 + 2 * δ)).ne']
    linarith
  have hpow_sp2 : (N : ℝ) ^ (1 + 2 * δ) = (N : ℝ) * (N : ℝ) ^ (2 * δ) := by
    conv_lhs => rw [Real.rpow_add hNpos, Real.rpow_one]
  have hNΔ_pos : 0 < (N : ℝ) * (φ - θ) := mul_pos hNpos (by linarith)
  have hNΔ_hi : (N : ℝ) * (φ - θ) ≤ Real.pi / 2 := by
    have hC_le : C_hi ≤ (N : ℝ) ^ (2 * δ) * (Real.pi / 2) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi / 2)).mp hN_phi
    calc (N : ℝ) * (φ - θ) ≤ (N : ℝ) * (C_hi / (N : ℝ) ^ (1 + 2 * δ)) :=
          mul_le_mul_of_nonneg_left hΔ_hi hNpos.le
      _ = C_hi / (N : ℝ) ^ (2 * δ) := by
          rw [hpow_sp2]; field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos (2 * δ)).ne']
      _ ≤ Real.pi / 2 := (div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)).mpr (by linarith)
  have hNφ_sin : Real.sin ((N : ℝ) * φ) = -Real.sin ((N : ℝ) * (φ - θ)) := by
    have harg : (N : ℝ) * φ = (N : ℝ) * (φ - θ) + Real.pi := by
      dsimp [θ]; field_simp [hNpos.ne']; ring
    rw [harg, Real.sin_add_pi]
  have hU_le : chebU (2 * Real.cos φ) N ≤ -c₁ * (N : ℝ) ^ (1 - 2 * δ) := by
    rw [chebU_two_mul_cos_eq_div hsin_φ_pos.ne' N, hNφ_sin, neg_div]
    have hnum : (2 / (Real.pi * (Real.pi ^ 2 + 1))) * (N : ℝ) ^ (-2 * δ) ≤
        Real.sin ((N : ℝ) * (φ - θ)) := by
      have hlo' : (N : ℝ) ^ (-2 * δ) / (Real.pi ^ 2 + 1) ≤ (N : ℝ) * (φ - θ) := by
        calc (N : ℝ) ^ (-2 * δ) / (Real.pi ^ 2 + 1)
            = (N : ℝ) * (1 / ((Real.pi ^ 2 + 1) * (N : ℝ) ^ (1 + 2 * δ))) := by
              rw [hpow_sp2, show (-2 * δ : ℝ) = -(2 * δ) by ring, Real.rpow_neg hNpos.le]
              field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos (2 * δ)).ne']
          _ ≤ (N : ℝ) * (φ - θ) := mul_le_mul_of_nonneg_left hΔ_lo hNpos.le
      calc (2 / (Real.pi * (Real.pi ^ 2 + 1))) * (N : ℝ) ^ (-2 * δ)
          = (2 / Real.pi) * ((N : ℝ) ^ (-2 * δ) / (Real.pi ^ 2 + 1)) := by
            field_simp [Real.pi_pos.ne', (by positivity : Real.pi ^ 2 + 1 ≠ 0)]
        _ ≤ (2 / Real.pi) * ((N : ℝ) * (φ - θ)) := mul_le_mul_of_nonneg_left hlo' (by positivity)
        _ ≤ Real.sin ((N : ℝ) * (φ - θ)) := Real.mul_le_sin hNΔ_pos.le hNΔ_hi
    have hden : Real.sin φ ≤ (Real.pi ^ 2 + 1) / (2 * N) := (Real.sin_le hphi_pos.le).trans hφ_ub
    have hdiv : c₁ * (N : ℝ) ^ (1 - 2 * δ) ≤ Real.sin ((N : ℝ) * (φ - θ)) / Real.sin φ := by
      calc c₁ * (N : ℝ) ^ (1 - 2 * δ)
          = ((2 / (Real.pi * (Real.pi ^ 2 + 1))) * (N : ℝ) ^ (-2 * δ)) /
              ((Real.pi ^ 2 + 1) / (2 * N)) := by
            rw [show 1 - 2 * δ = 1 + (-2 * δ) by ring, Real.rpow_add hNpos, Real.rpow_one]
            dsimp [c₁]; field_simp [Real.pi_pos.ne', hNpos.ne']; norm_num
        _ ≤ Real.sin ((N : ℝ) * (φ - θ)) / Real.sin φ :=
            div_le_div₀ (le_trans (by positivity) hnum) hnum hsin_φ_pos hden
    linarith
  have h_half : δ = 1 / 2 → |chebU (2 * Real.cos φ) N| ≤ C_hi / 2 := fun hδ_eq ↦ by
    rw [chebU_two_mul_cos_eq_div hsin_φ_pos.ne' N, hNφ_sin, abs_div, abs_neg,
      abs_of_pos hsin_φ_pos]
    have hΔ' : φ - θ ≤ C_hi / (N : ℝ) ^ 2 := by
      rwa [show (N : ℝ) ^ (1 + 2 * δ) = (N : ℝ) ^ 2 by rw [hδ_eq]; norm_num] at hΔ_hi
    have hnum : |Real.sin ((N : ℝ) * (φ - θ))| ≤ C_hi / N := by
      calc |Real.sin ((N : ℝ) * (φ - θ))| ≤ (N : ℝ) * (φ - θ) :=
            Real.abs_sin_le_abs.trans_eq (abs_of_pos hNΔ_pos)
        _ ≤ (N : ℝ) * (C_hi / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hΔ' hNpos.le
        _ = C_hi / N := by field_simp [hNpos.ne']
    calc |Real.sin ((N : ℝ) * (φ - θ))| / Real.sin φ ≤ (C_hi / N) / (2 / N) :=
          div_le_div₀ (by positivity) hnum (by positivity) hsin_φ_lb
      _ = C_hi / 2 := by field_simp [hNpos.ne']
  exact ⟨hN5, hU_le, h_half, rademacher_phi_var_le hδ0 hN5 hsin_φ_lb⟩

private lemma rademacher_not_ae_tendsto_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ¬ (∀ᵐ ω ∂rademacherMeasure, Tendsto (fun N : ℕ ↦ polyQ (fun _ ↦ 1)
      (fun j ↦ ((Real.pi / N + rademacherRV j ω / (N : ℝ) ^ (1 + δ) : ℝ) : ℂ)) N)
      atTop (𝓝 0)) := by
  intro h_as
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  let c₁ : ℝ := 4 / (Real.pi * (Real.pi ^ 2 + 1) ^ 2)
  let C_hi : ℝ := Real.pi * (Real.pi ^ 4 / 24 + 1 / 2) / 4
  let K_var : ℝ := Real.pi ^ 2 * (Real.exp Real.pi / 2) ^ 2
  have hc₁ : 0 < c₁ := by positivity
  let q_real : ℕ → (ℕ → Bool) → ℝ := fun N ω ↦ realPertQ (2 * Real.cos (rademacherPhi δ N))
    (fun j ↦ (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) * rademacherRV j ω) N
  let A : ℕ → Set (ℕ → Bool) := fun N ↦ {ω | c₁ / 2 ≤ |q_real N ω|}
  have hq_meas : ∀ N, Measurable (q_real N) := fun N ↦ measurable_realPertQ _ _
    (fun j ↦ measurable_const.mul (measurable_rademacherRV j)) N
  have hA_meas : ∀ N, MeasurableSet (A N) := fun N ↦
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hq_meas N))
  let f : ℕ → (ℕ → Bool) → ℝ := fun N ω ↦ min |q_real N ω| (c₁ / 2)
  have hf_lim : ∀ᵐ ω ∂rademacherMeasure, Tendsto (fun N ↦ f N ω) atTop (𝓝 0) := by
    filter_upwards [h_as] with ω hω
    have hq_lim : Tendsto (fun N ↦ q_real N ω) atTop (𝓝 0) := by
      have hre : Tendsto (fun N : ℕ ↦ (polyQ (fun _ ↦ 1) (fun j ↦
          ((Real.pi / N + rademacherRV j ω / (N : ℝ) ^ (1 + δ) : ℝ) : ℂ)) N).re)
          atTop (𝓝 (0 : ℂ).re) := (Complex.continuous_re.tendsto 0).comp hω
      rw [Complex.zero_re] at hre
      refine hre.congr' ?_
      filter_upwards [eventually_ge_atTop 5] with N hN5
      rw [rademacher_polyQ_eq_realPertQ hδ0 hN5 N ω, Complex.ofReal_re]
    have hmin : Tendsto (fun N ↦ min |q_real N ω| (c₁ / 2)) atTop (𝓝 (min |(0 : ℝ)| (c₁ / 2))) :=
      hq_lim.abs.min tendsto_const_nhds
    simpa [f, (half_pos hc₁).le] using hmin
  have hint_f : Tendsto (fun N ↦ ∫ ω, f N ω ∂rademacherMeasure) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ c₁ / 2)
      (fun N ↦ ((continuous_abs.measurable.comp (hq_meas N)).min
        measurable_const).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (by positivity))]
        exact min_le_right _ _) hf_lim
  have hA_lim : Tendsto (fun N ↦ rademacherMeasure.real (A N)) atTop (𝓝 0) := by
    have hbound : ∀ N, (c₁ / 2) * rademacherMeasure.real (A N) ≤
        ∫ ω, f N ω ∂rademacherMeasure := fun N ↦ by
      have hf_int : Integrable (f N) rademacherMeasure :=
        Integrable.of_bound ((continuous_abs.measurable.comp (hq_meas N)).min
          measurable_const).aestronglyMeasurable (c₁ / 2) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (by positivity))]
            exact min_le_right _ _)
      calc (c₁ / 2) * rademacherMeasure.real (A N)
          = ∫ _ in A N, (c₁ / 2) ∂rademacherMeasure := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ = ∫ ω in A N, f N ω ∂rademacherMeasure :=
            setIntegral_congr_fun (hA_meas N) fun ω hω ↦ (min_eq_right hω).symm
        _ ≤ ∫ ω, f N ω ∂rademacherMeasure := setIntegral_le_integral hf_int
            (Eventually.of_forall fun _ ↦ le_min (abs_nonneg _) (by positivity))
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun N ↦ (le_div_iff₀' (by positivity : 0 < c₁ / 2)).mpr (hbound N))
      (by simpa using hint_f.div_const (c₁ / 2))
  have h_pos_lb : ∃ p₀ > 0, ∀ᶠ N : ℕ in atTop, p₀ ≤ rademacherMeasure.real (A N) := by
    by_cases hlt : δ < 1 / 2
    · refine ⟨1 / 2, by norm_num, ?_⟩
      have hpow_neg : Tendsto (fun N : ℕ ↦ (4 * K_var / c₁ ^ 2) * (N : ℝ) ^ (-(1 - 2 * δ)))
          atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * δ)).comp
          tendsto_natCast_atTop_atTop).const_mul (4 * K_var / c₁ ^ 2)
      filter_upwards [rademacher_phi_moment_bounds hδ0 hδ1,
        (tendsto_order.mp hpow_neg).2 (1 / 2) (by norm_num)] with N ⟨hN5, hU, _, hvar⟩ hhalf
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hpow_pos : 0 < (N : ℝ) ^ (1 - 2 * δ) := Real.rpow_pos_of_pos hNpos _
      have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * δ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      have h_int_var : Integrable (fun ω ↦
          (q_real N ω - chebU (2 * Real.cos (rademacherPhi δ N)) N) ^ 2) rademacherMeasure := by
        obtain ⟨B, _, hB⟩ := abs_realPertQ_rademacher_bdd (2 * Real.cos (rademacherPhi δ N))
          (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) N
        exact Integrable.of_bound (((hq_meas N).sub measurable_const).pow_const
            2).aestronglyMeasurable ((B + |chebU (2 * Real.cos (rademacherPhi δ N)) N|) ^ 2)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_sub _ _).trans (add_le_add (hB ω) le_rfl)) 2)
      have h_compl : (c₁ ^ 2 / 4) * (N : ℝ) ^ (2 * (1 - 2 * δ)) *
          rademacherMeasure.real (A N)ᶜ ≤ K_var * (N : ℝ) ^ (1 - 2 * δ) := by
        have hmono : ∫ _ in (A N)ᶜ, ((c₁ ^ 2 / 4) * (N : ℝ) ^ (2 * (1 - 2 * δ)))
            ∂rademacherMeasure ≤ ∫ ω in (A N)ᶜ,
            (q_real N ω - chebU (2 * Real.cos (rademacherPhi δ N)) N) ^ 2 ∂rademacherMeasure := by
          refine setIntegral_mono_on (integrable_const _) h_int_var.integrableOn (hA_meas N).compl
            fun ω hω ↦ ?_
          simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
          have hsub : (c₁ / 2) * (N : ℝ) ^ (1 - 2 * δ) ≤
              q_real N ω - chebU (2 * Real.cos (rademacherPhi δ N)) N := by
            have hq_lo : -(c₁ / 2) ≤ q_real N ω := neg_le_of_abs_le hω.le; nlinarith
          have hsq := pow_le_pow_left₀ (by positivity) hsub 2
          rwa [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
            show (c₁ / 2) ^ 2 = c₁ ^ 2 / 4 by ring,
            show (1 - 2 * δ) * ((2 : ℕ) : ℝ) = 2 * (1 - 2 * δ) by push_cast; ring] at hsq
        rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
        exact hmono.trans ((setIntegral_le_integral h_int_var
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans hvar)
      have h_compl_le : rademacherMeasure.real (A N)ᶜ ≤ 1 / 2 := by
        have h2pow : (N : ℝ) ^ (2 * (1 - 2 * δ)) =
            (N : ℝ) ^ (1 - 2 * δ) * (N : ℝ) ^ (1 - 2 * δ) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        rw [h2pow] at h_compl
        have hd := (le_div_iff₀' (by positivity : 0 < (c₁ ^ 2 / 4) *
          ((N : ℝ) ^ (1 - 2 * δ) * (N : ℝ) ^ (1 - 2 * δ)))).mpr h_compl
        have hdiv : rademacherMeasure.real (A N)ᶜ ≤
            (4 * K_var / c₁ ^ 2) * (N : ℝ) ^ (-(1 - 2 * δ)) := hd.trans_eq <| by
          rw [Real.rpow_neg hNpos.le]; field_simp [hc₁.ne', hpow_pos.ne']
        exact hdiv.trans hhalf.le
      rw [measureReal_compl (hA_meas N), probReal_univ] at h_compl_le; linarith
    · have hδ_eq : δ = 1 / 2 := le_antisymm hδ1 (not_lt.mp hlt)
      let B₂ : ℝ := K_var + (C_hi / 2) ^ 2 + 1
      have hB₂ : 0 < B₂ := by positivity
      refine ⟨(c₁ / 2) ^ 2 / B₂, by positivity, ?_⟩
      filter_upwards [rademacher_phi_moment_bounds hδ0 hδ1] with N ⟨_, hU, h_half, hvar⟩
      have h12 : (N : ℝ) ^ (1 - 2 * δ) = 1 := by rw [hδ_eq]; norm_num
      rw [h12, mul_one] at hU hvar
      change ∫ ω, (q_real N ω - chebU (2 * Real.cos (rademacherPhi δ N)) N) ^ 2
        ∂rademacherMeasure ≤ K_var at hvar
      have hE2 : ∫ ω, q_real N ω ^ 2 ∂rademacherMeasure ≤ B₂ := by
        have heq := integral_sub_chebU_sq_rademacher_eq (2 * Real.cos (rademacherPhi δ N))
          (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) N
        change ∫ ω, (q_real N ω - chebU (2 * Real.cos (rademacherPhi δ N)) N) ^ 2
          ∂rademacherMeasure = (∫ ω, q_real N ω ^ 2 ∂rademacherMeasure) -
          chebU (2 * Real.cos (rademacherPhi δ N)) N ^ 2 at heq
        have hU2 : chebU (2 * Real.cos (rademacherPhi δ N)) N ^ 2 ≤ (C_hi / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_half hδ_eq) 2
        dsimp [B₂]; linarith
      have h_int_q := integrable_realPertQ_rademacher (2 * Real.cos (rademacherPhi δ N))
        (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) N
      have h_int_q2 := integrable_realPertQ_rademacher_sq (2 * Real.cos (rademacherPhi δ N))
        (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) N
      have h_mean_neg : c₁ ≤ -(∫ ω, q_real N ω ∂rademacherMeasure) := by
        have hm := integral_realPertQ_rademacher (2 * Real.cos (rademacherPhi δ N))
          (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) N
        change ∫ ω, q_real N ω ∂rademacherMeasure = _ at hm; linarith
      have hc_int : -(∫ ω in (A N)ᶜ, q_real N ω ∂rademacherMeasure) ≤ c₁ / 2 := by
        have h1 : -(∫ ω in (A N)ᶜ, q_real N ω ∂rademacherMeasure) ≤
            ∫ ω in (A N)ᶜ, |q_real N ω| ∂rademacherMeasure := by
          rw [← integral_neg]; exact setIntegral_mono_on h_int_q.neg.integrableOn
            h_int_q.abs.integrableOn (hA_meas N).compl fun ω _ ↦ neg_le_abs _
        have h2 : ∫ ω in (A N)ᶜ, |q_real N ω| ∂rademacherMeasure ≤
            ∫ _ in (A N)ᶜ, (c₁ / 2) ∂rademacherMeasure :=
          setIntegral_mono_on h_int_q.abs.integrableOn (integrable_const _) (hA_meas N).compl
            fun ω hω ↦ by
              simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω; exact hω.le
        rw [setIntegral_const, smul_eq_mul] at h2
        exact h1.trans (h2.trans (mul_le_of_le_one_left (by positivity)
          (rademacherMeasure_real_le_one _)))
      have hsplit := integral_add_compl (hA_meas N) h_int_q
      let t : ℝ := ∫ ω in A N, |q_real N ω| ∂rademacherMeasure
      have ht_lb : c₁ / 2 ≤ t := by
        have h2 : -(∫ ω in A N, q_real N ω ∂rademacherMeasure) ≤ t := by
          rw [← integral_neg]; exact setIntegral_mono_on h_int_q.neg.integrableOn
            h_int_q.abs.integrableOn (hA_meas N) fun ω _ ↦ neg_le_abs _
        linarith
      let p : ℝ := rademacherMeasure.real (A N)
      have hp_pos : 0 < p := by
        by_contra hp0
        have hm0 : rademacherMeasure (A N) = 0 := (ENNReal.toReal_eq_zero_iff _).mp
          (le_antisymm (not_lt.mp hp0) measureReal_nonneg) |>.resolve_right (measure_ne_top _ _)
        have ht0 : t = 0 := by
          dsimp [t]; rw [Measure.restrict_eq_zero.mpr hm0, integral_zero_measure]
        linarith
      have hCS : 0 ≤ p * (p * (∫ ω in A N, q_real N ω ^ 2 ∂rademacherMeasure) - t ^ 2) := by
        have hnn : 0 ≤ ∫ ω in A N, (p * |q_real N ω| - t) ^ 2 ∂rademacherMeasure :=
          setIntegral_nonneg (μ := rademacherMeasure) (hA_meas N) fun ω _ ↦
            sq_nonneg (p * |q_real N ω| - t)
        have hexp : (fun ω ↦ (p * |q_real N ω| - t) ^ 2) =
            (fun ω ↦ (p ^ 2 * q_real N ω ^ 2 - 2 * p * t * |q_real N ω|) + t ^ 2) := by
          ext ω; rw [← sq_abs (q_real N ω)]; ring
        rw [hexp, integral_add (f := fun ω ↦ p ^ 2 * q_real N ω ^ 2 - 2 * p * t * |q_real N ω|)
            (g := fun _ ↦ t ^ 2) ((h_int_q2.integrableOn.const_mul _).sub
            (h_int_q.abs.integrableOn.const_mul _)) (integrable_const _),
          integral_sub (f := fun ω ↦ p ^ 2 * q_real N ω ^ 2) (g := fun ω ↦ 2 * p * t * |q_real N ω|)
            (h_int_q2.integrableOn.const_mul _) (h_int_q.abs.integrableOn.const_mul _),
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at hnn
        change 0 ≤ p ^ 2 * (∫ ω in A N, q_real N ω ^ 2 ∂rademacherMeasure) -
          2 * p * t * t + p * t ^ 2 at hnn; linarith
      have ht2_le := sub_nonneg.mp (nonneg_of_mul_nonneg_right hCS hp_pos)
      have h_int_A := (setIntegral_le_integral (s := A N) h_int_q2
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans hE2
      exact (div_le_iff₀ hB₂).mpr ((pow_le_pow_left₀ (by positivity) ht_lb 2).trans
        (ht2_le.trans (mul_le_mul_of_nonneg_left h_int_A hp_pos.le)))
  obtain ⟨p₀, hp₀, hp_ev⟩ := h_pos_lb
  obtain ⟨N, hpN, hltN⟩ := (hp_ev.and ((tendsto_order.mp hA_lim).2 p₀ hp₀)).exists
  linarith

/-- Disproof of literal `\label{thm:random}` for every `0 < δ ≤ 1 / 2`: on symmetric
Rademacher variables (`η N k ω = ±1`), all hypotheses hold while both `q_N → 0` a.s. and compact
uniform convergence `parabolicCompMap → id` fail. -/
theorem exists_counterexample_thm_random_of_le_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : ℝ) (η : ℕ → ℕ → Ω → ℝ),
      0 ≤ M ∧
      (∀ N, iIndepFun (fun k : Set.Icc 1 (N + 1) ↦ η N k) μ) ∧
      (∀ N, ∀ k ∈ Set.Icc 1 (N + 1), Measurable (η N k)) ∧
      (∀ N, ∀ k ∈ Set.Icc 1 (N + 1), ∀ᵐ ω ∂μ, |η N k ω| ≤ M) ∧
      (∀ N, ∀ k ∈ Set.Icc 1 (N + 1), ∫ ω, η N k ω ∂μ = 0) ∧
      (let ε : ℕ → ℕ → Ω → ℂ := fun N k ω ↦
          ((Real.pi / N + η N k ω / (N : ℝ) ^ (1 + δ) : ℝ) : ℂ);
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun N ↦ polyQ (fun _ ↦ 1) (fun k ↦ ε N k ω) N) atTop (𝓝 0)) ∧
        ¬ (∀ᵐ ω ∂μ, ∀ K : Set ℂ, IsCompact K →
          (∀ᶠ N in atTop, ∀ z ∈ K,
            parabolicCompMap (fun _ ↦ 1) (fun k ↦ ε N k ω)
              (fun _ ↦ one_ne_zero) N (z : OnePoint ℂ) ≠ OnePoint.infty) ∧
          TendstoUniformlyOn
            (fun N (z : ℂ) ↦ OnePoint.affineChart
              (parabolicCompMap (fun _ ↦ 1) (fun k ↦ ε N k ω)
                (fun _ ↦ one_ne_zero) N (z : OnePoint ℂ)))
            id atTop K)) := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  refine ⟨ℕ → Bool, inferInstance, rademacherMeasure, this, 1, fun _ k ↦ rademacherRV k,
    zero_le_one, fun _ ↦ iIndepFun_rademacherRV.precomp Subtype.coe_injective,
    fun _ k _ ↦ measurable_rademacherRV k,
    fun _ k _ ↦ Filter.Eventually.of_forall fun ω ↦ by rw [abs_rademacherRV],
    fun _ k _ ↦ integral_rademacherRV k, rademacher_not_ae_tendsto_zero hδ0 hδ1, fun h_unif ↦ ?_⟩
  apply rademacher_not_ae_tendsto_zero hδ0 hδ1
  filter_upwards [h_unif] with ω hω
  obtain ⟨hne, hunif⟩ := hω (Metric.closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
  let εω : ℕ → ℕ → ℂ :=
    fun N k ↦ ((Real.pi / N + rademacherRV k ω / (N : ℝ) ^ (1 + δ) : ℝ) : ℂ)
  let g : ℕ → GL (Fin 2) ℂ := fun N ↦ parabolicCompGL (fun _ ↦ 1) (εω N) (fun _ ↦ one_ne_zero) N
  have hdet : ∀ N, (g N : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := fun N ↦ by
    rw [(recursivePoly_composition (fun _ ↦ 1) (εω N) (fun _ ↦ one_ne_zero) N).1,
      Matrix.det_fin_two]
    simpa using det_polyQRMatrix (fun _ ↦ 1) (εω N) N
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h1_mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hm1_mem : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h10_lim := tendsto_one_zero_zero_of_det_one_of_tendsto_affineChart_three_pts g hdet
    (hne.mono fun _ h ↦ h 0 h0_mem)
    (hunif.tendsto_at h0_mem) (hunif.tendsto_at h1_mem) (hunif.tendsto_at hm1_mem)
  have hneg_q : (fun N : ℕ ↦ g N 1 0) = fun N : ℕ ↦ -polyQ (fun _ ↦ 1) (εω N) N := by
    ext N
    have hmat := (recursivePoly_composition (fun _ ↦ 1) (εω N) (fun _ ↦ one_ne_zero) N).1
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hmat
    exact h10.trans (by simp)
  rw [hneg_q] at h10_lim
  simpa [εω] using h10_lim.neg

end Papers.arxiv_2601_16311

end
