module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sacchit Kale, Piyushi Manupriya, Pierre
   Marion, Francis Bach, Anant Raj, "Exponential Convergence of (Stochastic) Gradient Descent
   for Separable Logistic Regression", arXiv:2602.18946 (v2), https://arxiv.org/abs/2602.18946v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18946.Preliminaries
public import Papers.arxiv_2602_18946.GD
public import Papers.arxiv_2602_18946.StochasticSetup
public import Papers.arxiv_2602_18946.SGD
public import Papers.arxiv_2602_18946.BlockSGD
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Concrete intended-domain witnesses demonstrating joint satisfiability of all hypotheses across
the deterministic GD, Adaptive SGD, and Block Adaptive SGD theorems on a non-degenerate `n = 2`,
`d = 2` linearly separable dataset and an infinite i.i.d. uniform product probability space,
together with formal counterexamples on genuine carriers for the source statement discrepancies
in `arXiv:2602.18946v2`.

## Main declarations

* `Papers.arxiv_2602_18946.witnessX`, `Papers.arxiv_2602_18946.witnessY`,
  `Papers.arxiv_2602_18946.witnessWStar`, `Papers.arxiv_2602_18946.witness_isSeparableMargin`:
  non-degenerate `n = 2, d = 2` dataset linearly separable with margin `\gamma = 1/\sqrt{2} < 1`.
* `Papers.arxiv_2602_18946.WitnessOmega`, `Papers.arxiv_2602_18946.witnessMeasure`,
  `Papers.arxiv_2602_18946.witnessIdx`, `Papers.arxiv_2602_18946.witness_all_main_theorems`:
  infinite i.i.d. uniform probability space and joint satisfiability check across all main
  convergence theorems.
* `Papers.arxiv_2602_18946.errX1`, `Papers.arxiv_2602_18946.errY1`,
  `Papers.arxiv_2602_18946.erratum_tau1_upper_false`,
  `Papers.arxiv_2602_18946.erratum_overshoot_upper_false`,
  `Papers.arxiv_2602_18946.erratum_tau_final_bound_false`: genuine-carrier counterexamples at
  `n = 2, d = 2, \gamma = 1` (`\tau_1 = 0, \tau_2 = 5`) disproving the unguarded upper bounds in
  Lemma A.3 (`main.tex:1041-1089`) and Eq. (59) (`main.tex:1309-1310`).
* `Papers.arxiv_2602_18946.errX2`, `Papers.arxiv_2602_18946.errY2`,
  `Papers.arxiv_2602_18946.erratum_tau_bound_formula_false`,
  `Papers.arxiv_2602_18946.erratum_tau2_strict_upper_false`: genuine-carrier counterexamples
  disproving the `S_t = S_0 b^t` formula (`n = 2, d = 2, \gamma = 1/4`) and the strict `<` upper
  bound (`\gamma \in [9/10, 1]`, `\tau_2 = 6`) in Lemma A.4 (`main.tex:1139-1158`).
* `Papers.arxiv_2602_18946.erratum_sgd_tail_at_4n_false`: genuine-carrier counterexample at
  `n = 2, d = 2, \gamma = 1/\sqrt{2}, \varepsilon = 4n = 8, \delta = 1/2` disproving the strict
  `<` tail bound in Theorem 3.4 (`main.tex:491-506`).

## Source correspondence

From `main.tex` (`arXiv:2602.18946v2`):
* Assumption 3.1 (`main.tex:302-310`): `witness_isLinearlySeparableWith`,
  `witness_isSeparableMargin`.
* Theorem 3.3 (`main.tex:381-397`), Theorem 3.4 (`main.tex:491-506`),
  Theorem 3.5 (`main.tex:557-593`): `witness_all_main_theorems`.
* Lemma A.3 (`main.tex:1041-1089`), Eq. (59) (`main.tex:1309-1310`):
  `erratum_tau1_upper_false`, `erratum_overshoot_upper_false`, `erratum_tau_final_bound_false`.
* Lemma A.4 (`main.tex:1139-1158`):
  `erratum_tau_bound_formula_false`, `erratum_tau2_strict_upper_false`.
* Theorem 3.4 (`\varepsilon = 4n` boundary, `main.tex:499-505`):
  `erratum_sgd_tail_at_4n_false`.

## Formalization Notes

* Lemma A.3 (`main.tex:1041-1089`) and Eq. (59) (`main.tex:1309-1310`): when `w_0 = 0` and
  `\gamma = 1`, `S_0 = (\ln 2)^{-1} > 1`, so `\tau_1 = 0`, violating the upper bounds in Eq. (42)
  (`main.tex:1072-1078`) and Eq. (59).
* Lemma A.4 (`main.tex:1139-1158`): states `S_t = S_0 b^t` instead of
  `S_t = S_{\tau_1} b^{t - \tau_1}` (failing at `t = 1, \gamma = 1/4`) and writes strict `<` in
  the `\tau_2` upper bound (failing when `\ln S_5 = \sqrt{2}`, `\tau_2 = 6` for
  `\gamma \in [9/10, 1]`).
* Theorem 3.4 (`main.tex:499-505`): at `\varepsilon = 4n`, `\ln(4n/\varepsilon) = 0`, so
  the strict event `\{\tau < 0\}` is empty and violates the `1 - \delta` lower bound.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2602_18946

/-! ### Non-Degenerate Intended-Domain Dataset & Product Probability Space -/

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := rfl

private lemma vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma sum_fin_two {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    (∑ i : Fin 2, f i) = f 0 + f 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

private lemma norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_fin_two]
  simp [vec2_apply_zero, vec2_apply_one, Real.norm_eq_abs, sq_abs]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, sum_fin_two]
  simp [vec2_apply_zero, vec2_apply_one, mul_comm]

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Non-degenerate `n = 2, d = 2` feature vectors `(1, 0)` and `(0, -1)`. -/
@[nolint defsWithUnderscore]
def witnessX : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 1 0
  | 1 => vec2 0 (-1)

/-- Binary labels `y_0 = 1, y_1 = -1` for `witnessX`. -/
@[nolint defsWithUnderscore]
def witnessY : Fin 2 → ℝ
  | 0 => 1
  | 1 => -1

/-- Unit separating direction `w^\star = (1/\sqrt{2}, 1/\sqrt{2})` for `(witnessX, witnessY)`. -/
@[nolint defsWithUnderscore]
def witnessWStar : EuclideanSpace ℝ (Fin 2) :=
  vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)

/-- `(witnessX, witnessY)` is linearly separable by `witnessWStar` with margin `1/\sqrt{2}`. -/
theorem witness_isLinearlySeparableWith :
    IsLinearlySeparableWith witnessX witnessY witnessWStar (1 / Real.sqrt 2) := by
  rw [isLinearlySeparableWith_iff]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have hnorm_sq : ‖witnessWStar‖ ^ 2 = 1 := by
      dsimp only [witnessWStar]
      rw [norm_vec2_sq]
      field_simp [hsqrt.ne']
      linarith
    exact (sq_eq_one_iff.1 hnorm_sq).resolve_right (by linarith [norm_nonneg witnessWStar])
  · intro i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [witnessY]
  · intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [witnessX, witnessY, witnessWStar, inner_vec2]; ring_nf; exact le_rfl
    · simp only [witnessX, witnessY, witnessWStar, inner_vec2]; ring_nf; exact le_rfl
  · intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · have hnorm_sq : ‖witnessX 0‖ ^ 2 = 1 := by
        dsimp only [witnessX]; rw [norm_vec2_sq]; norm_num
      exact ((sq_eq_one_iff.1 hnorm_sq).resolve_right (by linarith [norm_nonneg (witnessX 0)])).le
    · have hnorm_sq : ‖witnessX 1‖ ^ 2 = 1 := by
        dsimp only [witnessX]; rw [norm_vec2_sq]; norm_num
      exact ((sq_eq_one_iff.1 hnorm_sq).resolve_right (by linarith [norm_nonneg (witnessX 1)])).le

/-- `(witnessX, witnessY)` satisfies `IsSeparableMargin` with margin `\gamma = 1/\sqrt{2}`. -/
theorem witness_isSeparableMargin :
    IsSeparableMargin witnessX witnessY (1 / Real.sqrt 2) :=
  (isSeparableMargin_iff _ _ _).2 ⟨witnessWStar, witness_isLinearlySeparableWith⟩

/-- Canonical sample space `\Omega = \mathbb{N} \to \mathrm{Fin}\ 2` for i.i.d. uniform index
draws. -/
@[nolint defsWithUnderscore]
abbrev WitnessOmega : Type := ℕ → Fin 2

/-- Uniform probability mass function on `\mathrm{Fin}\ 2`. -/
@[nolint defsWithUnderscore]
def witnessPmf : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [sum_fin_two, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

/-- Infinite product probability measure of i.i.d. uniform draws on `\mathrm{Fin}\ 2`. -/
@[nolint defsWithUnderscore]
def witnessMeasure : Measure WitnessOmega :=
  Measure.infinitePi (fun _ : ℕ ↦ witnessPmf.toMeasure)

/-- `witnessMeasure` is a probability measure on `WitnessOmega`. -/
theorem witnessMeasure_isProbability : IsProbabilityMeasure witnessMeasure := by
  have : ∀ _ : ℕ, IsProbabilityMeasure witnessPmf.toMeasure :=
    fun _ ↦ PMF.toMeasure.isProbabilityMeasure witnessPmf
  unfold witnessMeasure
  infer_instance

/-- Coordinate projection `i_t(\omega) = \omega(t) \in \mathrm{Fin}\ 2`. -/
@[nolint defsWithUnderscore]
def witnessIdx (t : ℕ) (ω : WitnessOmega) : Fin 2 := ω t

/-- Each coordinate projection `witnessIdx t` is measurable. -/
theorem witnessIdx_measurable (t : ℕ) : Measurable (witnessIdx t) :=
  measurable_pi_apply t

/-- The coordinate draws `(witnessIdx t)_{t \ge 0}` are mutually independent under
`witnessMeasure`. -/
theorem witnessIdx_iIndepFun : iIndepFun witnessIdx witnessMeasure := by
  have : ∀ _ : ℕ, IsProbabilityMeasure witnessPmf.toMeasure :=
    fun _ ↦ PMF.toMeasure.isProbabilityMeasure witnessPmf
  unfold witnessMeasure
  change iIndepFun (fun i (ω : WitnessOmega) ↦ ω i)
    (Measure.infinitePi fun _ : ℕ ↦ witnessPmf.toMeasure)
  exact ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ witnessPmf.toMeasure) (X := fun _ (x : Fin 2) ↦ x)
    (fun _ ↦ measurable_id)

/-- Each coordinate draw `witnessIdx t` is uniformly distributed on `\mathrm{Fin}\ 2` under
`witnessMeasure`. -/
theorem witnessIdx_uniform (t : ℕ) (j : Fin 2) :
    witnessMeasure {ω | witnessIdx t ω = j} = (2 : ℝ≥0∞)⁻¹ := by
  have : ∀ _ : ℕ, IsProbabilityMeasure witnessPmf.toMeasure :=
    fun _ ↦ PMF.toMeasure.isProbabilityMeasure witnessPmf
  have hev : {ω : WitnessOmega | witnessIdx t ω = j} =
      (fun ω : WitnessOmega ↦ ω t) ⁻¹' {j} := rfl
  rw [hev, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton j)]
  have hmap : witnessMeasure.map (fun ω : WitnessOmega ↦ ω t) = witnessPmf.toMeasure := by
    unfold witnessMeasure
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ witnessPmf.toMeasure) t
  rw [hmap, PMF.toMeasure_apply_singleton witnessPmf j (measurableSet_singleton j)]
  dsimp only [witnessPmf]
  rw [PMF.ofFintype_apply]

/-- Joint intended-domain non-vacuity check: GD, Adaptive SGD, and Block Adaptive SGD theorems
all apply simultaneously to `(witnessX, witnessY, 1/\sqrt{2})` on
`(WitnessOmega, witnessMeasure)`. -/
theorem witness_all_main_theorems :
    let γ : ℝ := 1 / Real.sqrt 2
    (∀ t, logisticLoss witnessX witnessY (gdIterate witnessX witnessY 0 γ t) ≤
      (gdEta witnessX witnessY 0 γ t)⁻¹) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      logisticLoss witnessX witnessY (gdIterate witnessX witnessY 0 γ t) ≤
        C * (t : ℝ) ^ ((2 : ℝ) / 3) / Real.exp (c * (t : ℝ) ^ ((1 : ℝ) / 3))) ∧
    (∫ ω, (((sgdTau witnessX witnessY (1 / 4) witnessIdx 0 ω).untopD 0 : ℕ) : ℝ)
        ∂witnessMeasure ≤
      2 * (2 : ℝ) / γ ^ 2 * Real.log (4 * 2 / (1 / 4)) ^ 2) ∧
    (ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
      witnessMeasure {ω | ∃ k : ℕ,
        sgdTau witnessX witnessY (1 / 4) witnessIdx 0 ω = (k : WithTop ℕ) ∧
        (k : ℝ) < (1 / (1 / 2 : ℝ)) *
          (2 * (2 : ℝ) / γ ^ 2 * Real.log (4 * (2 : ℕ) / (1 / 4)) ^ 2)}) ∧
    (ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
      witnessMeasure
        {ω | ∃ t ≤ blockStart 2 γ (1 / 2) (1 / 2) (activatedBlock (1 / 2) (1 / 4) + 1),
          logisticLoss witnessX witnessY
            (blockSgdIterate witnessX witnessY γ (1 / 2) (1 / 2) witnessIdx t ω) ≤ 1 / 4}) ∧
    (∃ C > 0, ∀ᵐ ω ∂witnessMeasure,
      witnessMeasure[fun ω' ↦ ((min
          ((blockSgdTau witnessX witnessY γ (1 / 2) (1 / 2) (1 / 4) witnessIdx ω').untopD
            (blockStart 2 γ (1 / 2) (1 / 2) (activatedBlock (1 / 2) (1 / 4) + 1)) -
            blockStart 2 γ (1 / 2) (1 / 2) (activatedBlock (1 / 2) (1 / 4)))
          (blockLen 2 γ (1 / 2) (1 / 2) (activatedBlock (1 / 2) (1 / 4))) : ℕ) : ℝ) |
        shiftedFiltration witnessIdx witnessIdx_measurable
          (blockStart 2 γ (1 / 2) (1 / 2) (activatedBlock (1 / 2) (1 / 4)))] ω ≤
        C * ((2 : ℝ) / γ ^ 2 * Real.log ((2 : ℝ) / ((1 / 2) * (1 / 4))) ^ 2)) ∧
    (∃ C > 0, (blockStart 2 γ (1 / 2) (1 / 2) (activatedBlock (1 / 2) (1 / 4) + 1) : ℝ) ≤
      C * ((2 : ℝ) / ((1 / 2) * γ ^ 2) *
        Real.log ((2 : ℝ) / ((1 / 2) * (1 / 4))) ^ 3)) := by
  intro γ
  have hsep := witness_isSeparableMargin
  have hγ : 0 < γ := hsep.gamma_pos
  have hunif : ∀ t j, witnessMeasure {ω | witnessIdx t ω = j} = ((2 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun t j ↦ by simpa using witnessIdx_uniform t j
  refine ⟨fun t ↦ gd_loss_le_inv_eta two_pos witnessX witnessY hsep 0 t,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, C, hc, hC, hconv⟩ := gd_exponential_convergence hγ
    exact ⟨c, C, hc, hC, fun t ht ↦ hconv two_pos witnessX witnessY hsep t ht⟩
  · exact @sgd_stoppingTime_expectation_le WitnessOmega _ 2 2 two_pos witnessX witnessY γ
      hsep (1 / 4) (by norm_num) witnessIdx witnessIdx_measurable witnessMeasure
      witnessMeasure_isProbability witnessIdx_iIndepFun hunif
  · exact @sgd_stoppingTime_tail_prob_fin WitnessOmega _ 2 2 two_pos witnessX witnessY γ
      hsep (1 / 4) (by norm_num) (by norm_num) witnessIdx witnessIdx_measurable witnessMeasure
      witnessMeasure_isProbability witnessIdx_iIndepFun hunif (1 / 2) (by norm_num)
  · exact @block_sgd_prob_bound 2 2 WitnessOmega _ witnessMeasure
      witnessMeasure_isProbability two_pos witnessX witnessY γ hsep (1 / 2) (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) witnessIdx
      witnessIdx_measurable witnessIdx_iIndepFun hunif
  · obtain ⟨C, hC, hcond⟩ :=
      block_sgd_cond_expected_hitting (ε₀ := 1 / 2) (by norm_num) (by norm_num)
    exact ⟨C, hC, @hcond 2 2 two_pos witnessX witnessY γ hsep (1 / 2) (by norm_num) (by norm_num)
      (1 / 4) (by norm_num) (by norm_num) WitnessOmega _ witnessMeasure
      witnessMeasure_isProbability witnessIdx witnessIdx_measurable witnessIdx_iIndepFun hunif⟩
  · obtain ⟨C, hC, hcomp⟩ :=
      block_sgd_total_complexity (ε₀ := 1 / 2) (by norm_num) (by norm_num)
    exact ⟨C, hC, hcomp two_pos witnessX witnessY γ hsep (1 / 2) (by norm_num) (by norm_num)
      (1 / 4) (by norm_num) (by norm_num)⟩

/-! ### Genuine-Carrier Counterexamples for Source Discrepancies -/

/-- Counterexample dataset (`n = 2, d = 2, \gamma = 1`) with `x_0 = (1, 0), y_0 = 1` and
`x_1 = (-1, 0), y_1 = -1`. -/
@[nolint defsWithUnderscore]
def errX1 : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 1 0
  | 1 => vec2 (-1) 0

/-- Labels `y_0 = 1, y_1 = -1` for `errX1`. -/
@[nolint defsWithUnderscore]
def errY1 : Fin 2 → ℝ
  | 0 => 1
  | 1 => -1

/-- `errX1, errY1` is linearly separable with unit-norm features and margin `\gamma = 1`. -/
theorem err1_isSeparableMargin : IsSeparableMargin errX1 errY1 1 := by
  rw [isSeparableMargin_iff]
  refine ⟨vec2 1 0, ?_⟩
  rw [isLinearlySeparableWith_iff]
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
  · have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by rw [norm_vec2_sq]; norm_num
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (vec2 1 0)])
  · intro i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [errY1]
  · intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      (simp only [errX1, errY1, inner_vec2]; norm_num)
  · intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · have hsq : ‖errX1 0‖ ^ 2 = 1 := by dsimp only [errX1]; rw [norm_vec2_sq]; norm_num
      exact ((sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (errX1 0)])).le
    · have hsq : ‖errX1 1‖ ^ 2 = 1 := by dsimp only [errX1]; rw [norm_vec2_sq]; norm_num
      exact ((sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (errX1 1)])).le

private lemma log_S0_err1_gt_zero : 0 < Real.log (gdSum errX1 errY1 0 1 0) := by
  have hS0 : gdSum errX1 errY1 0 1 0 = (Real.log 2)⁻¹ := by
    rw [gdSum_zero, gdEta_zero, norm_zero, add_zero, one_pow, one_mul]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hgt1 : 1 < (Real.log 2)⁻¹ := (one_lt_inv₀ hlog2_pos).2 hlog2_lt
  rw [hS0]
  exact Real.log_pos hgt1

private lemma log_S0_err1_bounds :
    (346 / 1000 : ℝ) < Real.log (gdSum errX1 errY1 0 1 0) ∧
      Real.log (gdSum errX1 errY1 0 1 0) < 1 / 2 := by
  have hS0_eq : gdSum errX1 errY1 0 1 0 = (Real.log 2)⁻¹ := by
    rw [gdSum_zero, gdEta_zero, norm_zero, add_zero, one_pow, one_mul]
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (694 / 1000 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  refine ⟨?_, ?_⟩
  · have h1 : (144 / 100 : ℝ) ≤ gdSum errX1 errY1 0 1 0 := by
      rw [hS0_eq]
      exact (le_inv_comm₀ (by norm_num) (Real.log_pos one_lt_two)).2 (by linarith)
    have h2 : (144 / 100 : ℝ) = (11 / 10) * ((11 / 10) * ((11 / 10) * (1440 / 1331))) := by
      norm_num
    have hlog11 : (1 / 11 : ℝ) ≤ Real.log (11 / 10) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
      norm_num at h
      exact h
    have hlog_rem : (109 / 1440 : ℝ) ≤ Real.log (1440 / 1331) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1440 / 1331)
      norm_num at h
      exact h
    have hsum : (346 / 1000 : ℝ) < Real.log (144 / 100) := by
      rw [h2, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hsum.trans_le (Real.log_le_log (by norm_num) h1)
  · have h1 : gdSum errX1 errY1 0 1 0 < 3 / 2 := by
      rw [hS0_eq]
      exact (inv_lt_comm₀ (Real.log_pos one_lt_two) (by norm_num)).2 (by linarith)
    have h2 : Real.log (3 / 2) ≤ (3 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    exact (Real.log_lt_log (gdSum_pos two_pos errX1 errY1 0 zero_lt_one 0) h1).trans_le
      (by linarith)

/-- On `(errX1, errY1)` with `w_0 = 0` and `\gamma = 1`, `S_0 = (\ln 2)^{-1} > 1`, so
`\tau_1 = 0`. -/
theorem erratum_tau1_eq_zero : gdTau1 errX1 errY1 0 1 = 0 := by
  by_contra hne
  have hle := le_of_lt_gdTau1 errX1 errY1 0 1 (Nat.pos_of_ne_zero hne)
  linarith [Real.sqrt_nonneg (2 * expLoss errX1 errY1 0), log_S0_err1_gt_zero]

/-- Disproof of the `\tau_1` upper bound in Lemma A.3 (`main.tex:1041-1089`)
at `n = 2, d = 2, \gamma = 1, w_0 = 0`: `\tau_1 = 0`, whereas the stated RHS is negative. -/
theorem erratum_tau1_upper_false :
    let S0 := gdSum errX1 errY1 0 1 0
    let F0 := expLoss errX1 errY1 0
    let a := 1 + (1 : ℝ) ^ 2 / (2 * Real.log S0 ^ 2)
    ¬ ((gdTau1 errX1 errY1 0 1 : ℝ) ≤
      1 + (-Real.sqrt (2 * F0) - Real.log S0) / Real.log a) := by
  intro S0 F0 a hle
  rw [erratum_tau1_eq_zero, Nat.cast_zero] at hle
  have hF0 : F0 = 1 := expLoss_zero two_pos errX1 errY1
  have hlogS0_lb : (346 / 1000 : ℝ) < Real.log S0 := log_S0_err1_bounds.1
  have ha_gt : 1 < a := lt_add_of_pos_right 1 (by positivity)
  have ha_log_pos : 0 < Real.log a := Real.log_pos ha_gt
  have ha_lt : a < 26 / 5 := by
    dsimp only [a]; rw [one_pow]
    have hsq : (1197 / 10000 : ℝ) < Real.log S0 ^ 2 := by nlinarith
    have hdiv : 1 / (2 * Real.log S0 ^ 2) < 42 / 10 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have ha_log_ub : Real.log a < 1688 / 1000 := by
    have hlt : Real.log a < Real.log (26 / 5) := Real.log_lt_log (by positivity) ha_lt
    have h26 : (26 / 5 : ℝ) = 4 * (13 / 10) := by norm_num
    have hlog2_lt : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog4 : Real.log 4 < 1388 / 1000 := by rw [Real.log_four_eq]; linarith
    have hlog13 : Real.log (13 / 10) ≤ 3 / 10 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 13 / 10)
      norm_num at h
      exact h
    rw [h26, Real.log_mul (by norm_num) (by norm_num)] at hlt
    linarith
  have hsqrt2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hdiv_lt : (-Real.sqrt (2 * F0) - Real.log S0) / Real.log a < -1 := by
    rw [div_lt_iff₀ ha_log_pos, hF0, mul_one]
    linarith
  linarith

/-- Disproof of the `\ln(S_{\tau_1})` upper bound in Lemma A.3 (`main.tex:1041-1089`) at
`n = 2, d = 2, \gamma = 1, w_0 = 0`: `\ln(S_0) > 0`, whereas `-\sqrt{2 F(0)} + \ln(5/4) < 0`. -/
theorem erratum_overshoot_upper_false :
    let F0 := expLoss errX1 errY1 0
    let b := 1 + (1 : ℝ) ^ 2 / (4 * F0)
    ¬ (Real.log (gdSum errX1 errY1 0 1 (gdTau1 errX1 errY1 0 1)) ≤
      -Real.sqrt (2 * F0) + Real.log b) := by
  intro F0 b hle
  rw [erratum_tau1_eq_zero] at hle
  have hF0 : F0 = 1 := expLoss_zero two_pos errX1 errY1
  have hlogS0_pos : 0 < Real.log (gdSum errX1 errY1 0 1 0) := log_S0_err1_gt_zero
  have hb_eq : b = 5 / 4 := by dsimp only [b]; rw [hF0]; norm_num
  have hlogb : Real.log b ≤ 1 / 4 := by
    rw [hb_eq]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    norm_num at h
    exact h
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [hF0, mul_one] at hle
  linarith

private lemma gdZeroSum_succ_eq (γ : ℝ) (k : ℕ) :
    gdZeroSum γ (k + 1) = gdZeroSum γ k +
      γ ^ 2 * (gdZeroSum γ k / (2 * max 2 (Real.log (gdZeroSum γ k) ^ 2))) := by
  rw [gdZeroSum_succ, gdZeroEta_succ]

private lemma gdZeroSum_one_step_le {s : ℝ} (hs : 0 < s) :
    s + 1 ^ 2 * (s / (2 * max 2 (Real.log s ^ 2))) ≤ (5 / 4) * s := by
  have hmax : (2 : ℝ) ≤ max 2 (Real.log s ^ 2) := le_max_left _ _
  have hdiv : s / (2 * max 2 (Real.log s ^ 2)) ≤ s / 4 :=
    div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith)
  linarith

private lemma gdZeroSum_one_step_eq_of_le_four {s : ℝ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    s + 1 ^ 2 * (s / (2 * max 2 (Real.log s ^ 2))) = (5 / 4) * s := by
  have hlog4 : Real.log s ≤ 2 * Real.log 2 := by
    calc Real.log s ≤ Real.log 4 := Real.log_le_log (by linarith) hs4
      _ = 2 * Real.log 2 := Real.log_four_eq
  have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hsq : Real.log s ^ 2 ≤ 2 := by nlinarith
  rw [max_eq_left hsq]
  ring

private lemma gdZeroSum_one_four_le_four : gdZeroSum 1 4 ≤ 4 := by
  have h0_pos : 0 < gdZeroSum 1 0 := by
    rw [gdZeroSum_zero, gdZeroEta_zero, one_pow, one_mul]
    exact inv_pos.2 (Real.log_pos one_lt_two)
  have h0_le : gdZeroSum 1 0 ≤ 29 / 20 := by
    rw [gdZeroSum_zero, gdZeroEta_zero, one_pow, one_mul]
    exact (inv_le_comm₀ (Real.log_pos one_lt_two) (by norm_num)).2
      (lt_trans (by norm_num) Real.log_two_gt_d9).le
  have hstep : ∀ k, 0 < gdZeroSum 1 k → gdZeroSum 1 (k + 1) ≤ (5 / 4) * gdZeroSum 1 k :=
    fun k hk ↦ by rw [gdZeroSum_succ_eq]; exact gdZeroSum_one_step_le hk
  have hpos : ∀ k, 0 < gdZeroSum 1 k := fun k ↦ by
    have := gdSum_pos two_pos errX1 errY1 0 zero_lt_one k
    rwa [gdSum_zero_init_eq two_pos] at this
  have h1 := hstep 0 (hpos 0)
  have h2 := hstep 1 (hpos 1)
  have h3 := hstep 2 (hpos 2)
  have h4 := hstep 3 (hpos 3)
  linarith

private lemma gdZeroSum_one_five_eq : gdZeroSum 1 5 = (5 / 4) ^ 5 * gdZeroSum 1 0 := by
  have h0_ge : 1 ≤ gdZeroSum 1 0 := by
    rw [gdZeroSum_zero, gdZeroEta_zero, one_pow, one_mul]
    exact (one_le_inv₀ (Real.log_pos one_lt_two)).2
      (lt_trans Real.log_two_lt_d9 (by norm_num)).le
  have hmono : Monotone (gdZeroSum 1) := monotone_nat_of_le_succ fun k ↦ by
    rw [gdZeroSum_succ_eq]
    have hpos : 0 < gdZeroSum 1 k := by
      have := gdSum_pos two_pos errX1 errY1 0 zero_lt_one k
      rwa [gdSum_zero_init_eq two_pos] at this
    have : 0 < max 2 (Real.log (gdZeroSum 1 k) ^ 2) := lt_max_of_lt_left two_pos
    have hnn : 0 ≤ 1 ^ 2 * (gdZeroSum 1 k / (2 * max 2 (Real.log (gdZeroSum 1 k) ^ 2))) := by
      positivity
    linarith
  have h4 := gdZeroSum_one_four_le_four
  have hle4 : ∀ k ≤ 4, 1 ≤ gdZeroSum 1 k ∧ gdZeroSum 1 k ≤ 4 := fun k hk ↦
    ⟨h0_ge.trans (hmono (Nat.zero_le k)), (hmono hk).trans h4⟩
  have hs : ∀ k ≤ 4, gdZeroSum 1 (k + 1) = (5 / 4) * gdZeroSum 1 k := fun k hk ↦ by
    rw [gdZeroSum_succ_eq]
    exact gdZeroSum_one_step_eq_of_le_four (hle4 k hk).1 (hle4 k hk).2
  rw [hs 4 (by omega), hs 3 (by omega), hs 2 (by omega), hs 1 (by omega), hs 0 (by omega)]
  ring

private lemma gdTau2_err1_eq_five : gdTau2 errX1 errY1 0 1 = 5 := by
  have h5_gt : Real.sqrt (2 * expLoss errX1 errY1 0) < Real.log (gdSum errX1 errY1 0 1 5) := by
    rw [expLoss_zero two_pos, mul_one, gdSum_zero_init_eq two_pos]
    have h0_lb : (1442 / 1000 : ℝ) ≤ gdZeroSum 1 0 := by
      rw [gdZeroSum_zero, gdZeroEta_zero, one_pow, one_mul]
      exact (le_inv_comm₀ (by norm_num) (Real.log_pos one_lt_two)).2
        (lt_trans Real.log_two_lt_d9 (by norm_num)).le
    have h5_lb : (44 / 10 : ℝ) ≤ gdZeroSum 1 5 := by
      rw [gdZeroSum_one_five_eq]; linarith
    have hlog_44 : Real.sqrt 2 < Real.log (44 / 10) := by
      have h44 : (44 / 10 : ℝ) = 4 * (11 / 10) := by norm_num
      have hlog11 : (1 / 11 : ℝ) ≤ Real.log (11 / 10) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
        norm_num at h1
        exact h1
      have hlog4 : (1386 / 1000 : ℝ) < Real.log 4 := by
        rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
      have hsum : (1476 / 1000 : ℝ) < Real.log (44 / 10) := by
        rw [h44, Real.log_mul (by norm_num) (by norm_num)]; linarith
      have hsqrt_ub : Real.sqrt 2 < 1476 / 1000 :=
        (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      linarith
    exact hlog_44.trans_le (Real.log_le_log (by norm_num) h5_lb)
  have h4_le : Real.log (gdSum errX1 errY1 0 1 4) ≤ Real.sqrt (2 * expLoss errX1 errY1 0) := by
    rw [expLoss_zero two_pos, mul_one, gdSum_zero_init_eq two_pos]
    have hlog4_ub : Real.log (gdZeroSum 1 4) ≤ Real.log 4 := by
      have hpos : 0 < gdZeroSum 1 4 := by
        have := gdSum_pos two_pos errX1 errY1 0 zero_lt_one 4
        rwa [gdSum_zero_init_eq two_pos] at this
      exact Real.log_le_log hpos gdZeroSum_one_four_le_four
    have hlog4_lt : Real.log 4 < 14 / 10 := by
      rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
    have hsqrt_lb : (14 / 10 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have hle := le_of_lt_gdTau2 errX1 errY1 0 1 (not_le.1 hlt)
    linarith
  · by_contra hlt
    have hk4 : gdTau2 errX1 errY1 0 1 ≤ 4 := by omega
    have hspec := gdTau2_spec two_pos errX1 errY1 0 zero_lt_one
    have hpos := gdSum_pos two_pos errX1 errY1 0 zero_lt_one (gdTau2 errX1 errY1 0 1)
    have hle := Real.log_le_log hpos
      ((gdSum_strictMono two_pos errX1 errY1 0 zero_lt_one).monotone hk4)
    linarith

/-- Disproof of the `\tau_2` upper bound Eq. (59) (`main.tex:1309-1310`) at
`n = 2, d = 2, \gamma = 1, w_0 = 0`: `\tau_2 = 5`, whereas the stated RHS is `< 4`. -/
theorem erratum_tau_final_bound_false :
    let S0 := gdSum errX1 errY1 0 1 0
    ¬ ((gdTau2 errX1 errY1 0 1 : ℝ) <
      2 + (((1 : ℝ) ^ 2 + 2 * Real.log S0 ^ 2) / (1 : ℝ) ^ 2) *
        (Real.sqrt 2 - Real.log S0)) := by
  intro S0 hlt
  rw [gdTau2_err1_eq_five] at hlt
  have hlogS0_lb : (346 / 1000 : ℝ) < Real.log S0 := log_S0_err1_bounds.1
  have hlogS0_ub : Real.log S0 < 1 / 2 := log_S0_err1_bounds.2
  have hsqrt_ub : Real.sqrt 2 < 142 / 100 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsq : Real.log S0 ^ 2 < 1 / 4 := by nlinarith
  norm_num at hlt
  nlinarith

/-- Counterexample dataset (`n = 2, d = 2, \gamma = 1/4`) with `x_0 = (1/4, 0), y_0 = 1` and
`x_1 = (-1/4, 0), y_1 = -1`. -/
@[nolint defsWithUnderscore]
def errX2 : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 (1 / 4) 0
  | 1 => vec2 (-1 / 4) 0

/-- Labels `y_0 = 1, y_1 = -1` for `errX2`. -/
@[nolint defsWithUnderscore]
def errY2 : Fin 2 → ℝ
  | 0 => 1
  | 1 => -1

/-- `errX2, errY2` is linearly separable with unit-norm features and margin `\gamma = 1/4`. -/
theorem err2_isSeparableMargin : IsSeparableMargin errX2 errY2 (1 / 4) := by
  rw [isSeparableMargin_iff]
  refine ⟨vec2 1 0, ?_⟩
  rw [isLinearlySeparableWith_iff]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by rw [norm_vec2_sq]; norm_num
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (vec2 1 0)])
  · intro i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [errY2]
  · intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      (simp only [errX2, errY2, inner_vec2]; norm_num)
  · intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · have hsq : ‖errX2 0‖ ^ 2 = 1 / 16 := by dsimp only [errX2]; rw [norm_vec2_sq]; norm_num
      have hnorm : ‖errX2 0‖ = 1 / 4 := by nlinarith [norm_nonneg (errX2 0)]
      linarith
    · have hsq : ‖errX2 1‖ ^ 2 = 1 / 16 := by dsimp only [errX2]; rw [norm_vec2_sq]; norm_num
      have hnorm : ‖errX2 1‖ = 1 / 4 := by nlinarith [norm_nonneg (errX2 1)]
      linarith

/-- Disproof of the formula `S_t = S_0 b^t` in Lemma A.4 (`main.tex:1156`) at
`n = 2, d = 2, \gamma = 1/4, w_0 = 0, t = 1` (where `1 \le \tau_2` and `\tau_1 \ge 1`). -/
theorem erratum_tau_bound_formula_false :
    let S0 := gdSum errX2 errY2 0 (1 / 4) 0
    let F0 := expLoss errX2 errY2 0
    let b := 1 + (1 / 4 : ℝ) ^ 2 / (4 * F0)
    1 ≤ gdTau2 errX2 errY2 0 (1 / 4) ∧
      gdSum errX2 errY2 0 (1 / 4) 1 ≠ S0 * b ^ 1 := by
  intro S0 F0 b
  have hF0_val : expLoss errX2 errY2 0 = 1 := expLoss_zero two_pos errX2 errY2
  have hF0 : F0 = 1 := hF0_val
  have hS0_pos : 0 < S0 := gdSum_pos two_pos errX2 errY2 0 (by norm_num) 0
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (70 / 100 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hS0_eq : S0 = (1 / 16) * (Real.log 2)⁻¹ := by
    dsimp only [S0]; rw [gdSum_zero, gdEta_zero, norm_zero, add_zero]; ring
  have hS0_ub : S0 < 1 / 10 := by
    rw [hS0_eq]
    have hinv : (Real.log 2)⁻¹ < 100 / 69 :=
      (inv_lt_comm₀ (Real.log_pos one_lt_two) (by norm_num)).2 (by linarith)
    linarith
  have hlogS0_lt : Real.log S0 < -2 := by
    have h1 := Real.log_le_log hS0_pos hS0_ub.le
    have h2 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
      rw [one_div, Real.log_inv (10 : ℝ)]
    have h10 : (2 : ℝ) < Real.log 10 := by
      have hpow : (2 : ℝ) ^ 3 < 10 := by norm_num
      have h3 := Real.log_lt_log (by norm_num) hpow
      rw [Real.log_pow] at h3
      norm_num at h3
      linarith
    linarith
  have h0_le : Real.log (gdSum errX2 errY2 0 (1 / 4) 0) ≤
      Real.sqrt (2 * expLoss errX2 errY2 0) := by
    rw [hF0_val]
    exact (hlogS0_lt.trans (by norm_num : (-2 : ℝ) < 0)).le.trans (Real.sqrt_nonneg _)
  refine ⟨gdTau2_pos two_pos errX2 errY2 0 (by norm_num) h0_le, ?_⟩
  have hsq_gt : 2 * F0 < Real.log S0 ^ 2 := by
    rw [hF0]; nlinarith
  have hS1 : gdSum errX2 errY2 0 (1 / 4) 1 =
      S0 * (1 + (1 / 4 : ℝ) ^ 2 / (2 * Real.log S0 ^ 2)) := by
    have hrec := gdSum_succ_eq_mul errX2 errY2 0 (1 / 4) 0
    change gdSum errX2 errY2 0 (1 / 4) 1 =
      S0 * (1 + (1 / 4 : ℝ) ^ 2 / (2 * max (2 * F0) (Real.log S0 ^ 2))) at hrec
    rwa [max_eq_right hsq_gt.le] at hrec
  rw [hS1, pow_one]
  intro heq
  have hfac_eq : 1 + (1 / 4 : ℝ) ^ 2 / (2 * Real.log S0 ^ 2) = b :=
    mul_left_cancel₀ hS0_pos.ne' heq
  dsimp only [b] at hfac_eq
  have hden_eq : (1 / 4 : ℝ) ^ 2 / (2 * Real.log S0 ^ 2) = (1 / 4 : ℝ) ^ 2 / (4 * F0) := by
    linarith
  have hF0_pos : 0 < 4 * F0 := by rw [hF0]; norm_num
  have hlog_pos : 0 < 2 * Real.log S0 ^ 2 := by nlinarith
  have hmul := (div_eq_div_iff hlog_pos.ne' hF0_pos.ne').1 hden_eq
  linarith

/-- Disproof of the strict `<` tail bound in Theorem 3.4 (`main.tex:499-505`) at the
boundary `\varepsilon = 4n` (`n = 2, d = 2, \gamma = 1/\sqrt{2}, \delta = 1/2`): `\tau = 0`
everywhere, while `\ln(4n / \varepsilon) = 0`, so the strict event `\{\tau < 0\}` is empty and
has probability `0 < 1 - \delta = 1/2`. -/
theorem erratum_sgd_tail_at_4n_false :
    let γ : ℝ := 1 / Real.sqrt 2
    let ε : ℝ := 4 * (2 : ℕ)
    let δ : ℝ := 1 / 2
    (∀ ω, sgdTau witnessX witnessY ε witnessIdx 0 ω = 0) ∧
    ¬ (ENNReal.ofReal (1 - δ) ≤
      witnessMeasure {ω | (((sgdTau witnessX witnessY ε witnessIdx 0 ω).untopD 0 : ℕ) : ℝ) <
        (1 / δ) * (2 * (2 : ℝ) / γ ^ 2 * Real.log (4 * (2 : ℕ) / ε) ^ 2)}) := by
  intro γ ε δ
  have hloss : logisticLoss witnessX witnessY 0 ≤ ε := by
    rw [logisticLoss_zero two_pos witnessX witnessY]
    dsimp only [ε]
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    norm_num
    linarith
  refine ⟨fun ω ↦ sgdTau_eq_zero_of_logisticLoss_le witnessIdx hloss ω, ?_⟩
  intro hle
  have hlog : Real.log (4 * (2 : ℕ) / ε) = 0 := by
    dsimp only [ε]
    rw [div_self (by norm_num), Real.log_one]
  have hempty :
      {ω | (((sgdTau witnessX witnessY ε witnessIdx 0 ω).untopD 0 : ℕ) : ℝ) <
        (1 / δ) * (2 * (2 : ℝ) / γ ^ 2 * Real.log (4 * (2 : ℕ) / ε) ^ 2)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, hlog]
    norm_num
  rw [hempty, measure_empty, nonpos_iff_eq_zero] at hle
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - δ) := by
    dsimp only [δ]
    exact ENNReal.ofReal_pos.2 (by norm_num)
  exact hpos.ne' hle

private lemma err1_isSeparableMargin_of_Icc {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsSeparableMargin errX1 errY1 γ := by
  rw [isSeparableMargin_iff]
  refine ⟨vec2 1 0, ?_⟩
  rw [isLinearlySeparableWith_iff]
  refine ⟨hγ0, ?_, ?_, ?_, ?_⟩
  · have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by rw [norm_vec2_sq]; norm_num
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (vec2 1 0)])
  · intro i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [errY1]
  · intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      (simp only [errX1, errY1, inner_vec2]; linarith)
  · intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · have hsq : ‖errX1 0‖ ^ 2 = 1 := by dsimp only [errX1]; rw [norm_vec2_sq]; norm_num
      exact ((sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (errX1 0)])).le
    · have hsq : ‖errX1 1‖ ^ 2 = 1 := by dsimp only [errX1]; rw [norm_vec2_sq]; norm_num
      exact ((sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg (errX1 1)])).le

private lemma gdZeroSum_step_eq_of_le_four (γ : ℝ) {s : ℝ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    s + γ ^ 2 * (s / (2 * max 2 (Real.log s ^ 2))) = (1 + γ ^ 2 / 4) * s := by
  have hlog4 : Real.log s ≤ 2 * Real.log 2 := by
    calc Real.log s ≤ Real.log 4 := Real.log_le_log (by linarith) hs4
      _ = 2 * Real.log 2 := Real.log_four_eq
  have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hsq : Real.log s ^ 2 ≤ 2 := by nlinarith
  rw [max_eq_left hsq]
  ring

private lemma gdZeroSum_five_eq_on_Icc {γ : ℝ} (hlo : 9 / 10 ≤ γ) (hhi : γ ≤ 1) :
    gdZeroSum γ 5 = (1 + γ ^ 2 / 4) ^ 5 * (γ ^ 2 * (Real.log 2)⁻¹) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hγsq_lo : (81 / 100 : ℝ) ≤ γ ^ 2 := by nlinarith
  have hγsq_hi : γ ^ 2 ≤ 1 := by nlinarith
  have hs0_eq : gdZeroSum γ 0 = γ ^ 2 * (Real.log 2)⁻¹ := by
    rw [gdZeroSum_zero, gdZeroEta_zero]
  have hs0_ge : 1 ≤ gdZeroSum γ 0 := by
    rw [hs0_eq, ← div_eq_mul_inv, one_le_div hlog2_pos]; linarith
  have hs0_le : gdZeroSum γ 0 ≤ 29 / 20 := by
    rw [hs0_eq, ← div_eq_mul_inv, div_le_iff₀ hlog2_pos]; linarith
  have hb_lo : (1 : ℝ) ≤ 1 + γ ^ 2 / 4 := by linarith
  have hb_hi : 1 + γ ^ 2 / 4 ≤ 5 / 4 := by linarith
  have hstep : ∀ k, 1 ≤ gdZeroSum γ k → gdZeroSum γ k ≤ 4 →
      gdZeroSum γ (k + 1) = (1 + γ ^ 2 / 4) * gdZeroSum γ k := fun k h1 h4 ↦ by
    rw [gdZeroSum_succ_eq]; exact gdZeroSum_step_eq_of_le_four γ h1 h4
  have hs1 := hstep 0 hs0_ge (by linarith)
  have hs1_ge : 1 ≤ gdZeroSum γ 1 := by nlinarith
  have hs1_le : gdZeroSum γ 1 ≤ 29 / 16 := by nlinarith
  have hs2 := hstep 1 hs1_ge (by linarith)
  have hs2_ge : 1 ≤ gdZeroSum γ 2 := by nlinarith
  have hs2_le : gdZeroSum γ 2 ≤ 145 / 64 := by nlinarith
  have hs3 := hstep 2 hs2_ge (by linarith)
  have hs3_ge : 1 ≤ gdZeroSum γ 3 := by nlinarith
  have hs3_le : gdZeroSum γ 3 ≤ 725 / 256 := by nlinarith
  have hs4 := hstep 3 hs3_ge (by linarith)
  have hs4_ge : 1 ≤ gdZeroSum γ 4 := by nlinarith
  have hs4_le : gdZeroSum γ 4 ≤ 3625 / 1024 := by nlinarith
  have hs5 := hstep 4 hs4_ge (by linarith)
  rw [hs5, hs4, hs3, hs2, hs1, hs0_eq]
  ring

/-- Disproof of the strict `<` upper bound on `\tau_2` in Lemma A.4
(`main.tex:1144-1146`, Eq. (44)): there exists `\gamma \in [9/10, 1]` such that `(errX1, errY1)`
satisfies `IsSeparableMargin errX1 errY1 \gamma`, with `w_0 = 0`,
`\tau_1 = 0`, `\tau_2 = 6`, and
`\tau_2 = 1 + \tau_1 + (\sqrt{2 F(0)} - \ln S_{\tau_1}) / \ln b`, falsifying strict `<`. -/
theorem erratum_tau2_strict_upper_false :
    ∃ γ : ℝ, IsSeparableMargin errX1 errY1 γ ∧
      let F0 := expLoss errX1 errY1 0
      let b := 1 + γ ^ 2 / (4 * F0)
      let τ₁ := gdTau1 errX1 errY1 0 γ
      let τ₂ := gdTau2 errX1 errY1 0 γ
      ¬ ((τ₂ : ℝ) <
        1 + (τ₁ : ℝ) + (Real.sqrt (2 * F0) - Real.log (gdSum errX1 errY1 0 γ τ₁)) /
          Real.log b) := by
  let f : ℝ → ℝ := fun γ ↦ (1 + γ ^ 2 / 4) ^ 5 * (γ ^ 2 * (Real.log 2)⁻¹)
  have hcont : ContinuousOn f (Set.Icc (9 / 10 : ℝ) 1) := by
    dsimp only [f]
    fun_prop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (6932 / 10000 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hf_lo : f (9 / 10) ≤ Real.exp (Real.sqrt 2) := by
    have hpow : (1 + (9 / 10 : ℝ) ^ 2 / 4) ^ 5 ≤ 26 / 10 := by norm_num
    have hinv : (Real.log 2)⁻¹ ≤ 100 / 69 :=
      (inv_le_comm₀ hlog2_pos (by norm_num)).2 (by linarith)
    have hf_ub : f (9 / 10) ≤ 31 / 10 := by
      dsimp only [f]
      have h1 : (9 / 10 : ℝ) ^ 2 * (Real.log 2)⁻¹ ≤ (81 / 100) * (100 / 69) := by nlinarith
      nlinarith
    have hsqrt_lb : (14 / 10 : ℝ) ≤ Real.sqrt 2 := (Real.lt_sqrt_of_sq_lt (by norm_num)).le
    have hexp_step : (27 / 20 : ℝ) ≤ Real.exp (7 / 20) := by
      have h := Real.add_one_le_exp (7 / 20 : ℝ)
      linarith
    have hexp_lb : (31 / 10 : ℝ) ≤ Real.exp (Real.sqrt 2) := by
      calc (31 / 10 : ℝ) ≤ (27 / 20 : ℝ) ^ 4 := by norm_num
        _ ≤ Real.exp (7 / 20) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp_step 4
        _ = Real.exp (4 * (7 / 20)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp (14 / 10) := by norm_num
        _ ≤ Real.exp (Real.sqrt 2) := Real.exp_le_exp.2 hsqrt_lb
    exact hf_ub.trans hexp_lb
  have hf_hi : Real.exp (Real.sqrt 2) ≤ f 1 := by
    have hinv_lb : (1442 / 1000 : ℝ) ≤ (Real.log 2)⁻¹ :=
      (le_inv_comm₀ (by norm_num) hlog2_pos).2 (by linarith)
    have hf1_lb : (44 / 10 : ℝ) ≤ f 1 := by
      dsimp only [f]; norm_num; linarith
    have hlog_44 : Real.sqrt 2 < Real.log (44 / 10) := by
      have h44 : (44 / 10 : ℝ) = 4 * (11 / 10) := by norm_num
      have hlog11 : (1 / 11 : ℝ) ≤ Real.log (11 / 10) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
        norm_num at h1; exact h1
      have hlog4 : (1386 / 1000 : ℝ) < Real.log 4 := by
        rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
      have hsum : (1476 / 1000 : ℝ) < Real.log (44 / 10) := by
        rw [h44, Real.log_mul (by norm_num) (by norm_num)]; linarith
      have hsqrt_ub : Real.sqrt 2 < 1476 / 1000 :=
        (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      linarith
    calc Real.exp (Real.sqrt 2) ≤ Real.exp (Real.log (44 / 10)) := Real.exp_le_exp.2 hlog_44.le
      _ = 44 / 10 := Real.exp_log (by norm_num)
      _ ≤ f 1 := hf1_lb
  have hmem : Real.exp (Real.sqrt 2) ∈ Set.Icc (f (9 / 10)) (f 1) := ⟨hf_lo, hf_hi⟩
  obtain ⟨γ, ⟨hlo, hhi⟩, hfg⟩ := intermediate_value_Icc (by norm_num : (9 / 10 : ℝ) ≤ 1) hcont hmem
  have hγ_pos : 0 < γ := by linarith
  refine ⟨γ, err1_isSeparableMargin_of_Icc hγ_pos hhi, ?_⟩
  intro F0 b τ₁ τ₂ hlt
  have hF0 : F0 = 1 := expLoss_zero two_pos errX1 errY1
  have hS0_eq : gdSum errX1 errY1 0 γ 0 = γ ^ 2 * (Real.log 2)⁻¹ := by
    rw [gdSum_zero, gdEta_zero, norm_zero, add_zero]
  have hS0_gt1 : 1 < gdSum errX1 errY1 0 γ 0 := by
    rw [hS0_eq, ← div_eq_mul_inv, one_lt_div hlog2_pos]; nlinarith
  have hτ₁ : τ₁ = 0 := by
    by_contra hne
    have hle := le_of_lt_gdTau1 errX1 errY1 0 γ (Nat.pos_of_ne_zero hne)
    linarith [Real.sqrt_nonneg (2 * expLoss errX1 errY1 0), Real.log_pos hS0_gt1]
  have hS5_eq : gdSum errX1 errY1 0 γ 5 = Real.exp (Real.sqrt 2) := by
    rw [gdSum_zero_init_eq two_pos, gdZeroSum_five_eq_on_Icc hlo hhi]
    exact hfg
  have hlogS5 : Real.log (gdSum errX1 errY1 0 γ 5) = Real.sqrt (2 * F0) := by
    rw [hS5_eq, Real.log_exp, hF0, mul_one]
  have hτ₂ : τ₂ = 6 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hle := le_of_lt_gdTau2 errX1 errY1 0 γ (not_le.1 hgt)
      have hlt56 : gdSum errX1 errY1 0 γ 5 < gdSum errX1 errY1 0 γ 6 :=
        gdSum_strictMono two_pos errX1 errY1 0 hγ_pos (by omega : 5 < 6)
      have hlog_lt := Real.log_lt_log (gdSum_pos two_pos errX1 errY1 0 hγ_pos 5) hlt56
      change Real.log (gdSum errX1 errY1 0 γ 6) ≤ Real.sqrt (2 * F0) at hle
      linarith
    · by_contra hlt6
      have hk5 : τ₂ ≤ 5 := by omega
      have hspec : Real.sqrt (2 * F0) < Real.log (gdSum errX1 errY1 0 γ τ₂) :=
        gdTau2_spec two_pos errX1 errY1 0 hγ_pos
      have hle := Real.log_le_log (gdSum_pos two_pos errX1 errY1 0 hγ_pos τ₂)
        ((gdSum_strictMono two_pos errX1 errY1 0 hγ_pos).monotone hk5)
      linarith
  have hb_eq : b = 1 + γ ^ 2 / 4 := by dsimp only [b]; rw [hF0]; ring
  have hb_gt1 : 1 < b := by rw [hb_eq]; nlinarith
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb_gt1
  have hS5_prod : gdSum errX1 errY1 0 γ 5 = b ^ 5 * gdSum errX1 errY1 0 γ 0 := by
    rw [gdSum_zero_init_eq two_pos, gdZeroSum_five_eq_on_Icc hlo hhi, ← hb_eq, ← hS0_eq]
  have hlog_diff : Real.sqrt (2 * F0) - Real.log (gdSum errX1 errY1 0 γ 0) = 5 * Real.log b := by
    have hlog_prod : Real.log (gdSum errX1 errY1 0 γ 5) =
        5 * Real.log b + Real.log (gdSum errX1 errY1 0 γ 0) := by
      rw [hS5_prod, Real.log_mul (pow_pos (by linarith) 5).ne'
        (gdSum_pos two_pos errX1 errY1 0 hγ_pos 0).ne', Real.log_pow]
      norm_num
    linarith
  rw [hτ₁, hτ₂, Nat.cast_zero, hlog_diff, mul_div_cancel_right₀ _ hlogb_pos.ne'] at hlt
  norm_num at hlt

end Papers.arxiv_2602_18946

end
end
