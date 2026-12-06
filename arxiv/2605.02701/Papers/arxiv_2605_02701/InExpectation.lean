module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Nobile, Philipp Grohs, "Robust and
   Fast Training via Per-Sample Clipping", arXiv:2605.02701, https://arxiv.org/abs/2605.02701.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02701.Defs
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# In-Expectation Convergence of Per-Sample Clipped SGD

In-expectation mean-squared error analysis of the per-sample clipped mean estimator and
convergence rates for per-sample clipped stochastic gradient descent (`PS-Clip-SGD`) from Nobile
and Grohs (2026), Sections 3.1 and Appendix B.

## Main declarations

- `generic_clipped_mean_in_expectation`: `Lemma B.1`, the `8 α^2 n^{-2(p-1)/p}` MSE bound for
  clipped averages (`α ≥ σ`).
- `generic_clipped_mean_in_expectation_known_params`: `Corollary B.2`, specializing `Lemma B.1`
  to `α = σ`.
- `psClipEstimator_in_expectation_error`: `Corollary B.2` applied to `psClipEstimator gradF σ p x`.
- `in_expectation_convergence_sgd`: `Theorem 3.1`, weighted ergodic gradient-norm bound for
  `PS-Clip-SGD` under `0 < η_t < 1 / L`.
- `in_expectation_upper_bound`: `Corollary 3.2`,
  constant step size `η_t = 1 / (2 L)` and `n = ⌈max {1, (σ^2 T / (Δ_1 L))^{p / (2(p-1))}}⌉`.
- `in_expectation_sample_complexity`: `Corollary 3.2` sample-complexity bound
  `O(Δ₁ L / ε² + (Δ₁ L / ε²)(σ / ε)^{p/(p-1)})` to achieve average expected squared gradient
  norm `< ε²`.

## Source correspondence

- `neurips_2026.tex`:
  - `Lemma B.1`:
    `generic_clipped_mean_in_expectation`.
  - `Corollary B.2`:
    `generic_clipped_mean_in_expectation_known_params`, `psClipEstimator_in_expectation_error`.
  - `Theorem 3.1`:
    `in_expectation_convergence_sgd`.
  - `Corollary 3.2`:
    `in_expectation_upper_bound`, `in_expectation_sample_complexity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_02701

/-! ### 1. Riemann Sum Bounds for Adaptive Clipping Thresholds -/

private lemma sum_rpow_one_sub_p_div_p_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℝ) ^ ((1 - p) / p)) ≤ 2 * (n : ℝ) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.rpow_nonneg le_rfl _]
  · set r : ℝ := (1 - p) / p
    have hr_neg : r < 0 := div_neg_of_neg_of_pos (by linarith) hp_pos
    have hr1 : r + 1 = 1 / p := by dsimp [r]; field_simp; ring
    have hr1_gt : -1 < r := by
      have : 0 < r + 1 := hr1 ▸ one_div_pos.mpr hp_pos
      linarith
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ r) (Ioc 0 (0 + (n : ℝ))) := fun x hx _ _ hxy ↦
      Real.rpow_le_rpow_of_nonpos hx.1 hxy hr_neg.le
    have hioc : IntegrableOn (fun x : ℝ ↦ x ^ r) (Ioc 0 (0 + (n : ℝ))) := by
      have h0n : (0 : ℝ) ≤ 0 + (n : ℝ) := by positivity
      simpa [h0n] using (intervalIntegral.intervalIntegrable_rpow' hr1_gt).1
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ r) (Icc 0 (0 + (n : ℝ))) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hioc
    have hsum_le := AntitoneOn.sum_le_integral_of_integrableOn hanti hint
    simp only [zero_add] at hsum_le
    rw [integral_rpow (Or.inl hr1_gt), hr1, Real.zero_rpow (one_div_pos.mpr hp_pos).ne',
      sub_zero, one_div, div_inv_eq_mul, mul_comm] at hsum_le
    calc
      ∑ k ∈ Finset.range n, ((k + 1 : ℝ) ^ r) ≤ p * (n : ℝ) ^ (1 / p) := by
        simpa [one_div, Nat.cast_add, Nat.cast_one] using hsum_le
      _ ≤ 2 * (n : ℝ) ^ (1 / p) :=
        mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma sum_rpow_two_sub_p_div_p_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℝ) ^ ((2 - p) / p)) ≤ (n : ℝ) ^ (2 / p) := by
  have hp_pos : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.zero_rpow (by positivity : (2 / p) ≠ 0)]
  · have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hterm : ∀ k ∈ Finset.range n,
        ((k + 1 : ℝ) ^ ((2 - p) / p)) ≤ (n : ℝ) ^ ((2 - p) / p) := fun k hk ↦
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Finset.mem_range.mp hk)
        (div_nonneg (by linarith) hp_pos.le)
    have hsum : ∑ k ∈ Finset.range n, ((k + 1 : ℝ) ^ ((2 - p) / p)) ≤
        (n : ℝ) * (n : ℝ) ^ ((2 - p) / p) := by
      simpa using Finset.sum_le_sum hterm
    have hpow : (n : ℝ) * (n : ℝ) ^ ((2 - p) / p) = (n : ℝ) ^ (2 / p) := by
      calc
        (n : ℝ) * (n : ℝ) ^ ((2 - p) / p) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((2 - p) / p) := by
          rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + (2 - p) / p) := (Real.rpow_add hn_pos_r _ _).symm
        _ = (n : ℝ) ^ (2 / p) := by congr 1; field_simp; ring
    exact hsum.trans_eq hpow

/-! ### 2. Orthogonal Bias-Variance Decomposition for Independent Vectors -/

private lemma integrable_sum_of_mem {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    refine ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr (Eventually.of_forall fun x ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma integral_sum_of_mem {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ by simp [Finset.sum_insert ha]
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integrable_inner_const_right {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Ω → E} (hX : Integrable X P) (c : E) :
    Integrable (fun ω ↦ ⟪X ω, c⟫) P := by
  rw [show (fun ω ↦ ⟪X ω, c⟫) = (fun ω ↦ ⟪c, X ω⟫) from funext fun ω ↦ real_inner_comm _ _]
  simpa [innerSL_apply_apply] using (innerSL ℝ c).integrable_comp hX

private lemma integral_inner_const_right {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω → E} (hX : Integrable X P) (c : E) :
    ∫ ω, ⟪X ω, c⟫ ∂P = ⟪∫ ω, X ω ∂P, c⟫ := by
  rw [show (fun ω ↦ ⟪X ω, c⟫) = (fun ω ↦ ⟪c, X ω⟫) from funext fun ω ↦ real_inner_comm _ _,
    integral_inner hX c, real_inner_comm]

private lemma integral_norm_sum_centered_sq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {Z : Fin n → Ω → E}
    (hZ_indep : iIndepFun Z P) (hZ_int : ∀ k, Integrable (Z k) P)
    (hZ_sq : ∀ k, Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) P) :
    ∫ ω, ‖∑ k : Fin n, (Z k ω - ∫ ω', Z k ω' ∂P)‖ ^ 2 ∂P =
      ∑ k : Fin n, ∫ ω, ‖Z k ω - ∫ ω', Z k ω' ∂P‖ ^ 2 ∂P := by
  let m : Fin n → E := fun k ↦ ∫ ω', Z k ω' ∂P
  let W : Fin n → Ω → E := fun k ω ↦ Z k ω - m k
  have hW_int : ∀ k, Integrable (W k) P := fun k ↦ (hZ_int k).sub (integrable_const (m k))
  have hW_mean : ∀ k, ∫ ω, W k ω ∂P = 0 := fun k ↦ by
    simp [W, m, integral_sub (hZ_int k) (integrable_const (m k))]
  have hW_indep : ∀ {j k : Fin n}, j ≠ k → W j ⟂ᵢ[P] W k := fun hjk ↦
    (hZ_indep.indepFun hjk).comp (measurable_id.sub measurable_const)
      (measurable_id.sub measurable_const)
  have hW_sq : ∀ k, Integrable (fun ω ↦ ‖W k ω‖ ^ 2) P := fun k ↦
    (((hZ_sq k).const_mul 2).add (integrable_const (2 * ‖m k‖ ^ 2))).mono'
      ((hW_int k).aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖W k ω‖ ^ 2 ≤ (‖Z k ω‖ + ‖m k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖Z k ω‖ - ‖m k‖)])
  have hcross_int : ∀ j k : Fin n, Integrable (fun ω ↦ ⟪W j ω, W k ω⟫) P := fun j k ↦ by
    rcases eq_or_ne j k with rfl | hjk
    · simpa [real_inner_self_eq_norm_sq] using hW_sq j
    · exact (hW_indep hjk).integrable_bilin (hW_int j) (hW_int k) (innerSL ℝ)
  have hcross_zero : ∀ j k : Fin n, j ≠ k → ∫ ω, ⟪W j ω, W k ω⟫ ∂P = 0 := fun j k hjk ↦ by
    have hb := (hW_indep hjk).integral_bilin (hW_int j) (hW_int k) (innerSL ℝ)
    have heq : (fun ω ↦ ((innerSL ℝ) (W j ω)) (W k ω)) = (fun ω ↦ ⟪W j ω, W k ω⟫) :=
      funext fun ω ↦ innerSL_apply_apply ℝ (W j ω) (W k ω)
    rw [heq, hW_mean j, hW_mean k, innerSL_apply_apply, inner_zero_left] at hb
    exact hb
  have hexpand_fn : (fun ω ↦ ‖∑ k : Fin n, (Z k ω - ∫ ω', Z k ω' ∂P)‖ ^ 2) =
      (fun ω ↦ ∑ j : Fin n, ∑ k : Fin n, ⟪W j ω, W k ω⟫) := funext fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
  rw [hexpand_fn, integral_sum_of_mem Finset.univ fun j _ ↦
    integrable_sum_of_mem Finset.univ fun k _ ↦ hcross_int j k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_sum_of_mem Finset.univ fun k _ ↦ hcross_int j k,
    Finset.sum_eq_single j (fun k _ hkj ↦ hcross_zero j k hkj.symm)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq (W j ω))

private lemma integral_norm_sub_mean_sq_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Z : Ω → E} (hZ_int : Integrable Z P) (hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂P‖ ^ 2 ∂P ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
  set m : E := ∫ ω', Z ω' ∂P
  have hint_inner := integrable_inner_const_right hZ_int m
  simp_rw [fun ω ↦ norm_sub_sq_real (Z ω) m]
  rw [integral_add (f := fun ω ↦ ‖Z ω‖ ^ 2 - 2 * ⟪Z ω, m⟫) (g := fun _ ↦ ‖m‖ ^ 2)
    (hZ_sq.sub (hint_inner.const_mul 2)) (integrable_const _),
    integral_sub (f := fun ω ↦ ‖Z ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪Z ω, m⟫)
      hZ_sq (hint_inner.const_mul 2),
    integral_const_mul, integral_const, integral_inner_const_right hZ_int m,
    real_inner_self_eq_norm_sq]
  simp only [probReal_univ, one_smul]
  linarith [sq_nonneg ‖m‖]

private lemma integral_norm_add_const_of_integral_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : Ω → E} (hV_int : Integrable V P)
    (hV_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P) (hV_zero : ∫ ω, V ω ∂P = 0) (b : E) :
    ∫ ω, ‖V ω + b‖ ^ 2 ∂P = (∫ ω, ‖V ω‖ ^ 2 ∂P) + ‖b‖ ^ 2 := by
  have hint_inner := integrable_inner_const_right hV_int b
  simp_rw [fun ω ↦ norm_add_sq_real (V ω) b]
  rw [integral_add (f := fun ω ↦ ‖V ω‖ ^ 2 + 2 * ⟪V ω, b⟫) (g := fun _ ↦ ‖b‖ ^ 2)
    (hV_sq.add (hint_inner.const_mul 2)) (integrable_const _),
    integral_add (f := fun ω ↦ ‖V ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪V ω, b⟫)
      hV_sq (hint_inner.const_mul 2),
    integral_const_mul, integral_const, integral_inner_const_right hV_int b,
    hV_zero, inner_zero_left]
  simp

private lemma rpow_mul_rpow_one_div {α p q : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    (α * ((k + 1 : ℝ) ^ (1 / p))) ^ q = α ^ q * ((k + 1 : ℝ) ^ (q / p)) := by
  rw [Real.mul_rpow hα (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

/-! ### 3. Generic Clipped Mean Error in Expectation (Lemma B.1 and Corollary B.2) -/

private lemma generic_clipped_mean_in_expectation_five {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : ∀ k, AEMeasurable (Y k) P)
    (hY_indep : iIndepFun Y P)
    {p σ α : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ) (hα : σ ≤ α)
    (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = ∫ ω, Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ ω ∂P)
    (hY_int : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ p) P)
    (hY_mom : ∀ k, ∫ ω, ‖Y k ω‖ ^ p ∂P ≤ σ ^ p) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ k : Fin n,
      clipVec (α * ((k.val + 1 : ℝ) ^ (1 / p))) (Y k ω) -
      ∫ ω', Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ ω' ∂P‖ ^ 2 ∂P ≤
      5 * α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
  have hp_pos : 0 < p := by linarith
  have hα_pos : 0 < α := hσ.trans_le hα
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let k₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  let μ : EuclideanSpace ℝ (Fin d) := ∫ ω', Y k₀ ω' ∂P
  let R : Fin n → ℝ := fun k ↦ α * ((k.val + 1 : ℝ) ^ (1 / p))
  have hR_pos : ∀ k, 0 < R k := fun k ↦ mul_pos hα_pos (Real.rpow_pos_of_pos (by positivity) _)
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ clipVec (R k) (Y k ω)
  let m : Fin n → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, Z k ω ∂P
  have hZ_meas : ∀ k, AEStronglyMeasurable (Z k) P := fun k ↦
    ((measurable_clipVec (R k)).comp_aemeasurable (hY_meas k)).aestronglyMeasurable
  have hZ_indep : iIndepFun Z P :=
    hY_indep.comp₀ (fun k ↦ clipVec (R k)) hY_meas
      (fun k ↦ (measurable_clipVec (R k)).aemeasurable)
  have hZ_int : ∀ k, Integrable (Z k) P := fun k ↦
    (integrable_const (R k)).mono' (hZ_meas k)
      (Eventually.of_forall fun ω ↦ norm_clipVec_le (hR_pos k).le (Y k ω))
  have hZ_sq : ∀ k, Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) P := fun k ↦
    (integrable_const ((R k) ^ 2)).mono' ((hZ_meas k).norm.pow 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_clipVec_le (hR_pos k).le (Y k ω)) 2)
  let avg_m : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ k : Fin n, m k
  let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ((n : ℝ)⁻¹ • ∑ k : Fin n, Z k ω) - avg_m
  have hV_eq : ∀ ω, V ω = (n : ℝ)⁻¹ • ∑ k : Fin n, (Z k ω - m k) := fun ω ↦ by
    dsimp [V, avg_m]; rw [← smul_sub, Finset.sum_sub_distrib]
  have hV_int : Integrable V P :=
    ((integrable_sum_of_mem Finset.univ fun k _ ↦
      (hZ_int k).sub (integrable_const (m k))).smul (n : ℝ)⁻¹).congr
      (Eventually.of_forall fun ω ↦ (hV_eq ω).symm)
  have hV_zero : ∫ ω, V ω ∂P = 0 := by
    simp_rw [hV_eq]
    rw [integral_smul, integral_sum_of_mem Finset.univ (f := fun k ω ↦ Z k ω - m k) fun k _ ↦
      (hZ_int k).sub (integrable_const (m k))]
    simp [m, fun k ↦ integral_sub (hZ_int k) (integrable_const (m k))]
  have hV_norm_sq : ∀ ω, ‖V ω‖ ^ 2 = (n : ℝ)⁻¹ ^ 2 * ‖∑ k : Fin n, (Z k ω - m k)‖ ^ 2 :=
    fun ω ↦ by
      rw [hV_eq ω, norm_smul ((n : ℝ)⁻¹) _,
        Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
  have hV_sq_eq : ∫ ω, ‖V ω‖ ^ 2 ∂P =
      (n : ℝ)⁻¹ ^ 2 * ∑ k : Fin n, ∫ ω, ‖Z k ω - m k‖ ^ 2 ∂P := by
    simp_rw [hV_norm_sq]
    rw [integral_const_mul, integral_norm_sum_centered_sq hZ_indep hZ_int hZ_sq]
  have hV_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P := by
    simp_rw [hV_norm_sq]
    refine Integrable.const_mul ((integrable_const ((∑ k : Fin n, (R k + ‖m k‖)) ^ 2)).mono'
      ((integrable_sum_of_mem Finset.univ fun k _ ↦
        (hZ_int k).sub (integrable_const (m k))).aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun ω ↦ ?_)) _
    dsimp only [Pi.pow_apply, Pi.sub_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      (norm_sub_le _ _).trans (add_le_add (norm_clipVec_le (hR_pos k).le (Y k ω)) le_rfl))) 2
  have hdecomp : ∫ ω, ‖(n : ℝ)⁻¹ • ∑ k : Fin n, Z k ω - μ‖ ^ 2 ∂P =
      (∫ ω, ‖V ω‖ ^ 2 ∂P) + ‖avg_m - μ‖ ^ 2 := by
    simp_rw [fun ω ↦ show (n : ℝ)⁻¹ • ∑ k : Fin n, Z k ω - μ = V ω + (avg_m - μ) by
      dsimp [V]; abel]
    exact integral_norm_add_const_of_integral_eq_zero hV_int hV_sq hV_zero (avg_m - μ)
  have hnpow2 : ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) ^ (2 / p) = (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
    rw [← Real.rpow_natCast (n : ℝ)⁻¹ 2, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_add hn_pos]
    congr 1; field_simp; ring
  have hbias : ‖avg_m - μ‖ ^ 2 ≤ 4 * α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
    have hμ_avg : μ = (n : ℝ)⁻¹ • ∑ _k : Fin n, μ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n μ,
        smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    have hdiff : avg_m - μ = (n : ℝ)⁻¹ • ∑ k : Fin n, (m k - μ) := by
      conv_lhs => rw [hμ_avg]
      dsimp [avg_m]; rw [← smul_sub, Finset.sum_sub_distrib]
    have hterm_bias : ∀ k : Fin n,
        ‖m k - μ‖ ≤ σ ^ p * α ^ (1 - p) * ((k.val + 1 : ℝ) ^ ((1 - p) / p)) := fun k ↦ by
      have hk_mean : μ = ∫ ω, Y k ω ∂P := (hY_mean k).symm
      rw [hk_mean]
      have hb := norm_integral_clipVec_sub_le (hY_meas k).aestronglyMeasurable
        hp1 (hR_pos k) (hY_int k) (hY_mom k)
      rw [rpow_mul_rpow_one_div hα_pos.le k.val] at hb
      linarith [hb]
    have hsum_bias : ∑ k : Fin n, ‖m k - μ‖ ≤ σ ^ p * α ^ (1 - p) * (2 * (n : ℝ) ^ (1 / p)) :=
      (Finset.sum_le_sum fun k _ ↦ hterm_bias k).trans (by
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k + 1 : ℝ) ^ ((1 - p) / p))) n]
        exact mul_le_mul_of_nonneg_left (sum_rpow_one_sub_p_div_p_le hp1 hp2 n) (by positivity))
    have hnorm_bias : ‖avg_m - μ‖ ≤
        (n : ℝ)⁻¹ * (σ ^ p * α ^ (1 - p) * (2 * (n : ℝ) ^ (1 / p))) := by
      rw [hdiff, norm_smul ((n : ℝ)⁻¹) _, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum_bias) (inv_nonneg.mpr hn_pos.le)
    have hσα : (σ ^ p) ^ 2 * (α ^ (1 - p)) ^ 2 ≤ α ^ 2 := by
      rw [← Real.rpow_natCast (σ ^ p) 2, ← Real.rpow_mul hσ.le,
        ← Real.rpow_natCast (α ^ (1 - p)) 2, ← Real.rpow_mul hα_pos.le]
      calc
        σ ^ (p * 2) * α ^ ((1 - p) * 2) ≤ α ^ (p * 2) * α ^ ((1 - p) * 2) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hσ.le hα (by positivity))
            (Real.rpow_nonneg hα_pos.le _)
        _ = α ^ (p * 2 + (1 - p) * 2) := (Real.rpow_add hα_pos _ _).symm
        _ = α ^ (2 : ℝ) := by ring_nf
        _ = α ^ 2 := Real.rpow_natCast α 2
    have hnpow1 : ((n : ℝ) ^ (1 / p)) ^ 2 = (n : ℝ) ^ (2 / p) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / p)) 2, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    calc
      ‖avg_m - μ‖ ^ 2 ≤ ((n : ℝ)⁻¹ * (σ ^ p * α ^ (1 - p) * (2 * (n : ℝ) ^ (1 / p)))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_bias 2
      _ = 4 * ((σ ^ p) ^ 2 * (α ^ (1 - p)) ^ 2) * (((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) ^ (1 / p)) ^ 2) := by
        ring
      _ ≤ 4 * α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
        rw [hnpow1, hnpow2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσα (by norm_num))
          (Real.rpow_nonneg hn_pos.le _)
  have hvar : ∫ ω, ‖V ω‖ ^ 2 ∂P ≤ α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
    have hterm_var : ∀ k : Fin n,
        ∫ ω, ‖Z k ω - m k‖ ^ 2 ∂P ≤ σ ^ p * α ^ (2 - p) * ((k.val + 1 : ℝ) ^ ((2 - p) / p)) :=
      fun k ↦ by
        have h2 := integral_norm_clipVec_sq_le (hY_meas k).aestronglyMeasurable
          hp1 hp2 (hR_pos k) (hY_int k) (hY_mom k)
        rw [rpow_mul_rpow_one_div hα_pos.le k.val] at h2
        exact (integral_norm_sub_mean_sq_le (hZ_int k) (hZ_sq k)).trans (h2.trans_eq (by ring))
    have hsum_var : ∑ k : Fin n, ∫ ω, ‖Z k ω - m k‖ ^ 2 ∂P ≤
        σ ^ p * α ^ (2 - p) * (n : ℝ) ^ (2 / p) :=
      (Finset.sum_le_sum fun k _ ↦ hterm_var k).trans (by
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k + 1 : ℝ) ^ ((2 - p) / p))) n]
        exact mul_le_mul_of_nonneg_left (sum_rpow_two_sub_p_div_p_le hp1 hp2 n) (by positivity))
    have hσα : σ ^ p * α ^ (2 - p) ≤ α ^ 2 := by
      calc
        σ ^ p * α ^ (2 - p) ≤ α ^ p * α ^ (2 - p) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hσ.le hα hp_pos.le)
            (Real.rpow_nonneg hα_pos.le _)
        _ = α ^ (p + (2 - p)) := (Real.rpow_add hα_pos _ _).symm
        _ = α ^ (2 : ℝ) := by ring_nf
        _ = α ^ 2 := Real.rpow_natCast α 2
    calc
      ∫ ω, ‖V ω‖ ^ 2 ∂P = (n : ℝ)⁻¹ ^ 2 * ∑ k : Fin n, ∫ ω, ‖Z k ω - m k‖ ^ 2 ∂P := hV_sq_eq
      _ ≤ (σ ^ p * α ^ (2 - p)) * (((n : ℝ)⁻¹) ^ 2 * (n : ℝ) ^ (2 / p)) := by
        nlinarith [mul_le_mul_of_nonneg_left hsum_var (sq_nonneg (n : ℝ)⁻¹)]
      _ ≤ α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
        rw [hnpow2]
        exact mul_le_mul_of_nonneg_right hσα (Real.rpow_nonneg hn_pos.le _)
  calc
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ k : Fin n, clipVec (α * ((k.val + 1 : ℝ) ^ (1 / p))) (Y k ω) - μ‖ ^ 2 ∂P =
        (∫ ω, ‖V ω‖ ^ 2 ∂P) + ‖avg_m - μ‖ ^ 2 := hdecomp
    _ ≤ α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) +
        4 * α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := add_le_add hvar hbias
    _ = 5 * α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by ring

/-- **Generic in-expectation error bound for the per-sample clipped mean (`Lemma B.1`).** If
`Y_0, …, Y_{n-1}` are independent random
vectors in `ℝ^d` with common mean `μ` and `p`-th moment `𝔼[‖Y_k‖^p] ≤ σ^p` (`1 < p ≤ 2`), then
for any `α ≥ σ`, clipping each `Y_k` at threshold `α (k + 1)^{1/p}` yields mean-squared error at
most `8 α^2 n^{-2(p-1)/p}`. -/
theorem generic_clipped_mean_in_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : ∀ k, AEMeasurable (Y k) P)
    (hY_indep : iIndepFun Y P)
    {p σ α : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ) (hα : σ ≤ α)
    (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = ∫ ω, Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ ω ∂P)
    (hY_int : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ p) P)
    (hY_mom : ∀ k, ∫ ω, ‖Y k ω‖ ^ p ∂P ≤ σ ^ p) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ k : Fin n,
      clipVec (α * ((k.val + 1 : ℝ) ^ (1 / p))) (Y k ω) -
      ∫ ω', Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ ω' ∂P‖ ^ 2 ∂P ≤
      8 * α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
  refine (generic_clipped_mean_in_expectation_five hn hY_meas hY_indep hp1 hp2 hσ hα
    hY_mean hY_int hY_mom).trans ?_
  have hnonneg : 0 ≤ α ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by positivity
  linarith

/-- **In-expectation error bound with known moment parameter `α = σ` (`Corollary B.2`).** -/
theorem generic_clipped_mean_in_expectation_known_params {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : ∀ k, AEMeasurable (Y k) P) (hY_indep : iIndepFun Y P)
    {p σ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ)
    (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = ∫ ω, Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ ω ∂P)
    (hY_int : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ p) P)
    (hY_mom : ∀ k, ∫ ω, ‖Y k ω‖ ^ p ∂P ≤ σ ^ p) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ k : Fin n,
      clipVec (σ * ((k.val + 1 : ℝ) ^ (1 / p))) (Y k ω) -
      ∫ ω', Y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ ω' ∂P‖ ^ 2 ∂P ≤
      8 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) :=
  generic_clipped_mean_in_expectation hn hY_meas hY_indep hp1 hp2 hσ le_rfl hY_mean hY_int hY_mom

private lemma psClipEstimator_in_expectation_error_five {d n : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {𝒟 : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hn : 1 ≤ n) {samples : Fin n → Ω → Ξ}
    (hsamp_meas : ∀ k, Measurable (samples k))
    (hsamp_indep : iIndepFun samples P)
    (hsamp_law : ∀ k, Measure.map (samples k) P = 𝒟)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖psClipEstimator gradF σ p x (fun k ↦ samples k ω) - gradient F x‖ ^ 2 ∂P ≤
      5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
  let Y : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ gradF x (samples k ω)
  have hY_meas : ∀ k, AEMeasurable (Y k) P := fun k ↦
    ((hass.measurable_gradF_apply x).comp (hsamp_meas k)).aemeasurable
  have hY_indep : iIndepFun Y P :=
    hsamp_indep.comp (fun _ ↦ gradF x) (fun _ ↦ hass.measurable_gradF_apply x)
  have hY_mean_eq : ∀ k, ∫ ω, Y k ω ∂P = gradient F x := fun k ↦ by
    dsimp [Y]
    rw [← integral_map (hsamp_meas k).aemeasurable
      (hass.measurable_gradF_apply x).aestronglyMeasurable, hsamp_law k, hass.hgrad_unbiased x]
  have hmeas_norm : Measurable (fun z : Ξ ↦ ‖gradF x z‖ ^ p) :=
    ((hass.measurable_gradF_apply x).norm).pow_const p
  have hY_int : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ p) P := fun k ↦
    (integrable_map_measure hmeas_norm.aestronglyMeasurable
      (hsamp_meas k).aemeasurable).mp (by rw [hsamp_law k]; exact hass.hgrad_moment_int x)
  have hY_mom : ∀ k, ∫ ω, ‖Y k ω‖ ^ p ∂P ≤ σ ^ p := fun k ↦ by
    dsimp [Y]
    rw [← integral_map (hsamp_meas k).aemeasurable hmeas_norm.aestronglyMeasurable, hsamp_law k]
    exact hass.hgrad_moment x
  let k₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  have hcor := generic_clipped_mean_in_expectation_five hn hY_meas hY_indep
    hass.hp_gt hass.hp_le hass.hσ_pos le_rfl (fun k ↦ by rw [hY_mean_eq k, hY_mean_eq k₀])
    hY_int hY_mom
  simp_rw [fun ω ↦ psClipEstimator_def gradF σ p x (fun k ↦ samples k ω)]
  rwa [hY_mean_eq k₀] at hcor

/-- **Mean-squared error of `psClipEstimator` at a fixed point (`Corollary B.2` applied to
stochastic gradients).** Under `Assumptions 2.1`, for any fixed `x : EuclideanSpace ℝ (Fin d)` and
i.i.d. batch `samples : Fin n → Ω → Ξ` with marginal law `𝒟`,
`𝔼[‖G(x, σ, p) - ∇F(x)‖^2] ≤ 8 σ^2 n^{-2(p-1)/p}`. -/
theorem psClipEstimator_in_expectation_error {d n : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {𝒟 : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hn : 1 ≤ n) {samples : Fin n → Ω → Ξ}
    (hsamp_meas : ∀ k, Measurable (samples k))
    (hsamp_indep : iIndepFun samples P)
    (hsamp_law : ∀ k, Measure.map (samples k) P = 𝒟)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖psClipEstimator gradF σ p x (fun k ↦ samples k ω) - gradient F x‖ ^ 2 ∂P ≤
      8 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
  refine (psClipEstimator_in_expectation_error_five hass hn hsamp_meas hsamp_indep
    hsamp_law x).trans ?_
  have hnonneg : 0 ≤ σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by positivity
  linarith

/-! ### 4. In-Expectation Convergence of PS-Clip-SGD (Theorem 3.1 and Corollary 3.2) -/

private def psClipSGDIteratePast {d n : ℕ} {Ξ : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → ({tk : ℕ × Fin n // tk.1 < t} → Ξ) → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₁
  | t + 1, hist =>
    let xt := psClipSGDIteratePast gradF α β η x₁ t
      (fun tk ↦ hist ⟨tk.1, Nat.lt_succ_of_lt tk.2⟩)
    xt - η t • psClipEstimator gradF α β xt (fun k ↦ hist ⟨(t, k), Nat.lt_succ_self t⟩)

private lemma psClipSGDIteratePast_apply {d n : ℕ} {Ξ : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (samples : ℕ → Fin n → Ξ) (t : ℕ) :
    psClipSGDIteratePast gradF α β η x₁ t (fun tk ↦ samples tk.1.1 tk.1.2) =
      psClipSGDIterate gradF α β η x₁ samples t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [psClipSGDIteratePast, psClipSGDIterate_succ, ih]

private lemma measurable_psClipEstimator_prod {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : Measurable (Function.uncurry gradF)) (α β : ℝ) :
    Measurable (fun xb : EuclideanSpace ℝ (Fin d) × (Fin n → Ξ) ↦
      psClipEstimator gradF α β xb.1 xb.2) := by
  rw [show (fun xb : EuclideanSpace ℝ (Fin d) × (Fin n → Ξ) ↦
      psClipEstimator gradF α β xb.1 xb.2) =
      fun xb ↦ (n : ℝ)⁻¹ • ∑ k : Fin n,
        clipVec (α * ((k.val + 1 : ℝ) ^ (1 / β))) (gradF xb.1 (xb.2 k)) from
    funext fun xb ↦ psClipEstimator_def gradF α β xb.1 xb.2]
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).const_smul ((n : ℝ)⁻¹)
  exact (measurable_clipVec _).comp
    (hgrad_meas.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))

private lemma measurable_psClipSGDIteratePast {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : Measurable (Function.uncurry gradF))
    (α β : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (psClipSGDIteratePast (n := n) gradF α β η x₁ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [psClipSGDIteratePast]
    have hest_prod := measurable_psClipEstimator_prod (d := d) (n := n) hgrad_meas α β
    generalize hG : psClipEstimator gradF α β = G at hest_prod ⊢
    have hprev : Measurable (fun hist : {tk : ℕ × Fin n // tk.1 < t + 1} → Ξ ↦
        psClipSGDIteratePast gradF α β η x₁ t
          (fun tk ↦ hist ⟨tk.1, Nat.lt_succ_of_lt tk.2⟩)) :=
      ih.comp (Measurable.of_eval fun tk ↦ measurable_pi_apply _)
    have hbatch : Measurable (fun (hist : {tk : ℕ × Fin n // tk.1 < t + 1} → Ξ) (k : Fin n) ↦
        hist ⟨(t, k), Nat.lt_succ_self t⟩) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply _
    exact hprev.sub ((hest_prod.comp (hprev.prodMk hbatch)).const_smul (η t))

private lemma norm_psClipEstimator_le {d n : ℕ} {Ξ : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {α β : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin d)) (batch : Fin n → Ξ) :
    ‖psClipEstimator gradF α β x batch‖ ≤
      (n : ℝ)⁻¹ * ∑ k : Fin n, α * ((k.val + 1 : ℝ) ^ (1 / β)) := by
  rw [psClipEstimator_def, norm_smul ((n : ℝ)⁻¹) _,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦
    @norm_clipVec_le (EuclideanSpace ℝ (Fin d)) _ _
      (α * ((k.val + 1 : ℝ) ^ (1 / β)))
      (mul_nonneg hα (Real.rpow_nonneg (by positivity) _)) (gradF x (batch k))))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma norm_psClipSGDIterate_le {d n : ℕ} {Ξ : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {α β : ℝ} (hα : 0 ≤ α) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (samples : ℕ → Fin n → Ξ) (t : ℕ) :
    ‖psClipSGDIterate gradF α β η x₁ samples t‖ ≤
      ‖x₁‖ + (∑ s ∈ Finset.range t, |η s|) *
        ((n : ℝ)⁻¹ * ∑ k : Fin n, α * ((k.val + 1 : ℝ) ^ (1 / β))) := by
  set C : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, α * ((k.val + 1 : ℝ) ^ (1 / β))
  induction t with
  | zero => simp
  | succ t ih =>
    rw [psClipSGDIterate_succ, Finset.sum_range_succ, add_mul, ← add_assoc]
    have hstep := norm_sub_le (psClipSGDIterate gradF α β η x₁ samples t)
      (η t • psClipEstimator gradF α β (psClipSGDIterate gradF α β η x₁ samples t) (samples t))
    rw [norm_smul, Real.norm_eq_abs] at hstep
    exact hstep.trans (add_le_add ih (mul_le_mul_of_nonneg_left
      (norm_psClipEstimator_le gradF hα _ _) (abs_nonneg _)))

private lemma measurable_gradient_of_smooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hsmooth : ∀ x₁ x₂ : E, ‖gradient F x₁ - gradient F x₂‖ ≤ L * ‖x₁ - x₂‖) :
    Measurable (gradient F) := by
  have hlip : LipschitzWith ⟨L, hL⟩ (gradient F) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hsmooth x₁ x₂
  exact hlip.continuous.measurable

private lemma psClipEstimator_indep_error_le {d n : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {𝒟 : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hn : 1 ≤ n)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_sq : Integrable (fun ω ↦ ‖gradient F (X ω)‖ ^ 2) P)
    {B : Ω → Fin n → Ξ} (hB_meas : ∀ k, Measurable (fun ω ↦ B ω k))
    (hB_indep : iIndepFun (fun k ω ↦ B ω k) P)
    (hB_law : ∀ k, Measure.map (fun ω ↦ B ω k) P = 𝒟)
    (hXB_indep : X ⟂ᵢ[P] B) :
    ∫ ω, ‖gradient F (X ω) - psClipEstimator gradF σ p (X ω) (B ω)‖ ^ 2 ∂P ≤
      5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
  have hgradF_meas := measurable_gradient_of_smooth hass.hL_pos.le hass.hF_smooth
  have hB_pi_meas : Measurable B := Measurable.of_eval hB_meas
  let C_clip : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, σ * ((k.val + 1 : ℝ) ^ (1 / p))
  have hG_meas0 := measurable_psClipEstimator_prod (d := d) (n := n) hass.hgrad_meas σ p
  have hG_bdd0 : ∀ z batch, ‖psClipEstimator gradF σ p z batch‖ ≤ C_clip := fun z batch ↦
    norm_psClipEstimator_le gradF hass.hσ_pos.le z batch
  have hG_err0 : ∀ z, ∫ ω, ‖gradient F z - psClipEstimator gradF σ p z (B ω)‖ ^ 2 ∂P ≤
      5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := fun z ↦ by
    simp_rw [fun ω ↦ norm_sub_rev (gradient F z) (psClipEstimator gradF σ p z (B ω))]
    exact psClipEstimator_in_expectation_error_five hass hn hB_meas hB_indep hB_law z
  generalize hG_def : psClipEstimator gradF σ p = G at hG_meas0 hG_bdd0 hG_err0 ⊢
  let φ : EuclideanSpace ℝ (Fin d) × (Fin n → Ξ) → ℝ := fun xb ↦
    ‖gradient F xb.1 - G xb.1 xb.2‖ ^ 2
  have hφ_meas : Measurable φ :=
    (((hgradF_meas.comp measurable_fst).sub hG_meas0).norm).pow_const 2
  have hgrad_map_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖gradient F z‖ ^ 2)
      (Measure.map X P) :=
    (integrable_map_measure (hgradF_meas.norm.pow_const 2).aestronglyMeasurable
      hX_meas.aemeasurable).mpr hX_sq
  have hφ_prod_int : Integrable φ ((Measure.map X P).prod (Measure.map B P)) := by
    refine (((hgrad_map_int.const_mul 2).comp_fst (Measure.map B P)).add
      (integrable_const (2 * C_clip ^ 2))).mono' hφ_meas.aestronglyMeasurable
      (Eventually.of_forall fun xb ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq1 : ‖gradient F xb.1 - G xb.1 xb.2‖ ^ 2 ≤ (‖gradient F xb.1‖ + C_clip) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add le_rfl (hG_bdd0 xb.1 xb.2))) 2
    dsimp only [Pi.add_apply, φ]
    nlinarith [sq_nonneg (‖gradient F xb.1‖ - C_clip)]
  have hslice : ∀ z : EuclideanSpace ℝ (Fin d),
      ∫ batch, φ (z, batch) ∂(Measure.map B P) ≤
        5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := fun z ↦ by
    have hφz : Measurable (fun batch : Fin n → Ξ ↦ φ (z, batch)) :=
      hφ_meas.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hB_pi_meas.aemeasurable hφz.aestronglyMeasurable]
    exact hG_err0 z
  have hprob_x : IsProbabilityMeasure (Measure.map X P) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  calc
    ∫ ω, ‖gradient F (X ω) - G (X ω) (B ω)‖ ^ 2 ∂P =
        ∫ xb, φ xb ∂(Measure.map (fun ω ↦ (X ω, B ω)) P) :=
      (integral_map (hX_meas.prodMk hB_pi_meas).aemeasurable hφ_meas.aestronglyMeasurable).symm
    _ = ∫ xb, φ xb ∂((Measure.map X P).prod (Measure.map B P)) := by
      rw [hXB_indep.map_prod_eq_prod_map_map hX_meas.aemeasurable hB_pi_meas.aemeasurable]
    _ = ∫ z, (∫ batch, φ (z, batch) ∂(Measure.map B P)) ∂(Measure.map X P) :=
      integral_prod (fun xb ↦ φ xb) hφ_prod_int
    _ ≤ ∫ _z, (5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p))) ∂(Measure.map X P) :=
      integral_mono hφ_prod_int.integral_prod_left (integrable_const _) hslice
    _ = 5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by simp

private lemma in_expectation_convergence_sgd_five {d T n : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {𝒟 : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hT : 1 ≤ T) (hn : 1 ≤ n)
    {η : ℕ → ℝ} (hη_pos : ∀ t < T, 0 < η t) (hη_lt : ∀ t < T, η t < 1 / L)
    (x₁ : EuclideanSpace ℝ (Fin d))
    {samples : ℕ → Fin n → Ω → Ξ}
    (hsamp_meas : ∀ t k, Measurable (samples t k))
    (hsamp_indep : iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P)
    (hsamp_law : ∀ t k, Measure.map (samples t k) P = 𝒟) :
    (∑ t ∈ Finset.range T, η t *
      ∫ ω, ‖gradient F (psClipSGDIterate gradF σ p η x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2 ∂P) /
      (∑ t ∈ Finset.range T, η t) ≤
      2 * initGap F FStar x₁ / (∑ t ∈ Finset.range T, η t) +
        5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    psClipSGDIterate gradF σ p η x₁ (fun s k ↦ samples s k ω) t
  let B : ℕ → Ω → Fin n → Ξ := fun t ω k ↦ samples t k ω
  let err : ℕ → Ω → ℝ := fun t ω ↦
    ‖gradient F (x t ω) - psClipEstimator gradF σ p (x t ω) (B t ω)‖ ^ 2
  have hgradF_meas := measurable_gradient_of_smooth hass.hL_pos.le hass.hF_smooth
  have hest_prod_meas := measurable_psClipEstimator_prod (d := d) (n := n) hass.hgrad_meas σ p
  have hx_past : ∀ t, x t = psClipSGDIteratePast gradF σ p η x₁ t ∘
      fun ω (tk : {tk : ℕ × Fin n // tk.1 < t}) ↦ samples tk.1.1 tk.1.2 ω := fun t ↦
    funext fun ω ↦ (psClipSGDIteratePast_apply gradF σ p η x₁ (fun s k ↦ samples s k ω) t).symm
  have hx_meas : ∀ t, Measurable (x t) := fun t ↦ by
    rw [hx_past t]
    exact (measurable_psClipSGDIteratePast hass.hgrad_meas σ p η x₁ t).comp
      (Measurable.of_eval fun tk ↦ hsamp_meas tk.1.1 tk.1.2)
  have hB_meas : ∀ t, Measurable (B t) := fun t ↦ Measurable.of_eval fun k ↦ hsamp_meas t k
  have hx_indep_B : ∀ t, (x t) ⟂ᵢ[P] (B t) := fun t ↦ by
    have hset_indep := hsamp_indep.indepFun_set {tk : ℕ × Fin n | tk.1 < t}
      {tk : ℕ × Fin n | tk.1 = t}
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ Nat.ne_of_lt h1 h2) (fun tk ↦ hsamp_meas tk.1 tk.2)
    rw [hx_past t, show B t = (fun (batch : {tk : ℕ × Fin n | tk.1 = t} → Ξ) (k : Fin n) ↦
        batch ⟨(t, k), rfl⟩) ∘ fun ω (tk : {tk : ℕ × Fin n | tk.1 = t}) ↦
        samples tk.1.1 tk.1.2 ω from rfl]
    exact hset_indep.comp (measurable_psClipSGDIteratePast hass.hgrad_meas σ p η x₁ t)
      (Measurable.of_eval fun k ↦ measurable_pi_apply _)
  let C_clip : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, σ * ((k.val + 1 : ℝ) ^ (1 / p))
  have hC_clip : 0 ≤ C_clip := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg hass.hσ_pos.le (Real.rpow_nonneg (by positivity) _))
  have hx_bdd : ∀ t, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖x t ω‖ ≤ M := fun t ↦
    ⟨‖x₁‖ + (∑ s ∈ Finset.range t, |η s|) * C_clip, by positivity, fun ω ↦
      norm_psClipSGDIterate_le gradF hass.hσ_pos.le η x₁ (fun s k ↦ samples s k ω) t⟩
  have hgrad_bdd : ∀ t, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖gradient F (x t ω)‖ ≤ M := fun t ↦ by
    obtain ⟨Mx, _, hxM⟩ := hx_bdd t
    have hL_nonneg : 0 ≤ L := hass.hL_pos.le
    refine ⟨‖gradient F x₁‖ + L * (Mx + ‖x₁‖), by positivity, fun ω ↦ ?_⟩
    have hlip := hass.hF_smooth (x t ω) x₁
    have htri := norm_le_insert' (gradient F (x t ω)) (gradient F x₁)
    have hsub : ‖x t ω - x₁‖ ≤ Mx + ‖x₁‖ := (norm_sub_le _ _).trans (add_le_add (hxM ω) le_rfl)
    nlinarith [hass.hL_pos]
  have hgrad_sq_int : ∀ t, Integrable (fun ω ↦ ‖gradient F (x t ω)‖ ^ 2) P := fun t ↦ by
    obtain ⟨Mg, _, hgM⟩ := hgrad_bdd t
    refine (integrable_const (Mg ^ 2)).mono'
      (((hgradF_meas.comp (hx_meas t)).norm).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgM ω) 2
  have herr_int : ∀ t, Integrable (err t) P := fun t ↦ by
    obtain ⟨Mg, _, hgM⟩ := hgrad_bdd t
    refine (integrable_const ((Mg + C_clip) ^ 2)).mono'
      ((((hgradF_meas.comp (hx_meas t)).sub
        (hest_prod_meas.comp ((hx_meas t).prodMk (hB_meas t)))).norm).pow_const
        2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hgM ω) (norm_psClipEstimator_le gradF hass.hσ_pos.le _ _))) 2
  have herr_le : ∀ t, ∫ ω, err t ω ∂P ≤ 5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := fun t ↦
    psClipEstimator_indep_error_le hass hn (hx_meas t) (hgrad_sq_int t)
      (fun k ↦ hsamp_meas t k) (hsamp_indep.precomp fun _ _ h ↦ (Prod.mk.inj h).2)
      (fun k ↦ hsamp_law t k) (hx_indep_B t)
  have hdet_int : ∫ ω, (∑ t ∈ Finset.range T, η t * ‖gradient F (x t ω)‖ ^ 2) ∂P ≤
      ∫ ω, (2 * initGap F FStar x₁ + ∑ t ∈ Finset.range T, η t * err t ω) ∂P :=
    integral_mono
      (integrable_sum_of_mem (Finset.range T) fun t _ ↦ (hgrad_sq_int t).const_mul (η t))
      ((integrable_const _).add
        (integrable_sum_of_mem (Finset.range T) fun t _ ↦ (herr_int t).const_mul (η t)))
      fun ω ↦ sum_stepsize_norm_gradient_sq_le hass T
        (fun t ht ↦ (hη_pos t ht).le) (fun t ht ↦ (hη_lt t ht).le) x₁ (fun s k ↦ samples s k ω)
  rw [integral_sum_of_mem (Finset.range T) fun t _ ↦ (hgrad_sq_int t).const_mul (η t),
    integral_add (integrable_const _)
      (integrable_sum_of_mem (Finset.range T) fun t _ ↦ (herr_int t).const_mul (η t)),
    integral_sum_of_mem (Finset.range T) fun t _ ↦ (herr_int t).const_mul (η t),
    integral_const] at hdet_int
  simp only [probReal_univ, one_smul, integral_const_mul] at hdet_int
  have hrhs_bound : ∑ t ∈ Finset.range T, η t * ∫ ω, err t ω ∂P ≤
      (∑ t ∈ Finset.range T, η t) * (5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht ↦
      mul_le_mul_of_nonneg_left (herr_le t) (hη_pos t (Finset.mem_range.mp ht)).le
  have hsum_pos : 0 < ∑ t ∈ Finset.range T, η t := Finset.sum_pos
    (fun t ht ↦ hη_pos t (Finset.mem_range.mp ht)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hdiv := div_le_div_of_nonneg_right
    (hdet_int.trans (add_le_add le_rfl hrhs_bound)) hsum_pos.le
  rwa [add_div, mul_div_cancel_left₀ _ hsum_pos.ne'] at hdiv

/-- **In-expectation convergence of `PS-Clip-SGD` (`Theorem 3.1`).** Under `Assumptions 2.1`,
for any `1 ≤ T`, batch size `1 ≤ n`, and step
sizes `0 < η_t < 1 / L`, the iterates generated by `PS-Clip-SGD` with `α = σ` and `β = p` satisfy
`(∑_{t < T} η_t 𝔼[‖∇F(x_t)‖^2]) / (∑_{t < T} η_t) ≤ 2 Δ_1 / (∑_{t < T} η_t) +
8 σ^2 n^{-2(p-1)/p}`. -/
theorem in_expectation_convergence_sgd {d T n : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {𝒟 : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hT : 1 ≤ T) (hn : 1 ≤ n)
    {η : ℕ → ℝ} (hη_pos : ∀ t < T, 0 < η t) (hη_lt : ∀ t < T, η t < 1 / L)
    (x₁ : EuclideanSpace ℝ (Fin d))
    {samples : ℕ → Fin n → Ω → Ξ}
    (hsamp_meas : ∀ t k, Measurable (samples t k))
    (hsamp_indep : iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P)
    (hsamp_law : ∀ t k, Measure.map (samples t k) P = 𝒟) :
    (∑ t ∈ Finset.range T, η t *
      ∫ ω, ‖gradient F (psClipSGDIterate gradF σ p η x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2 ∂P) /
      (∑ t ∈ Finset.range T, η t) ≤
      2 * initGap F FStar x₁ / (∑ t ∈ Finset.range T, η t) +
        8 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by
  refine (in_expectation_convergence_sgd_five hass hT hn hη_pos hη_lt x₁
    hsamp_meas hsamp_indep hsamp_law).trans ?_
  have hnonneg : 0 ≤ σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) := by positivity
  linarith

/-- **In-expectation complexity upper bound for `PS-Clip-SGD` (`Corollary 3.2`).** With constant
step size `η_t = 1 / (2 L)` and
batch size `n = ⌈max {1, (σ^2 T / (Δ_1 L))^{p / (2(p-1))}}⌉`, the average expected squared
gradient norm satisfies `(1 / T) ∑_{t < T} 𝔼[‖∇F(x_t)‖^2] ≤ 9 Δ_1 L / T`. -/
theorem in_expectation_upper_bound {d T : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {𝒟 : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hT : 1 ≤ T) {x₁ : EuclideanSpace ℝ (Fin d)} (hΔ : 0 < initGap F FStar x₁)
    {samples : ℕ → Fin (Nat.ceil (max 1
      ((σ ^ 2 * (T : ℝ) / (initGap F FStar x₁ * L)) ^ (p / (2 * (p - 1)))))) → Ω → Ξ}
    (hsamp_meas : ∀ t k, Measurable (samples t k))
    (hsamp_indep : iIndepFun (fun (tk : ℕ × Fin _) ω ↦ samples tk.1 tk.2 ω) P)
    (hsamp_law : ∀ t k, Measure.map (samples t k) P = 𝒟) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F (psClipSGDIterate gradF σ p (fun _ ↦ 1 / (2 * L)) x₁
        (fun s k ↦ samples s k ω) t)‖ ^ 2 ∂P ≤
      9 * (initGap F FStar x₁ * L / (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hL_pos : 0 < L := hass.hL_pos
  have hp1 : 1 < p := hass.hp_gt
  have hσ_pos : 0 < σ := hass.hσ_pos
  let A : ℝ := σ ^ 2 * (T : ℝ) / (initGap F FStar x₁ * L)
  have hA_pos : 0 < A := div_pos (mul_pos (sq_pos_of_pos hσ_pos) hT_pos) (mul_pos hΔ hL_pos)
  let q : ℝ := p / (2 * (p - 1))
  have hq_pos : 0 < q := div_pos (by linarith) (mul_pos two_pos (sub_pos.mpr hp1))
  let n : ℕ := Nat.ceil (max 1 (A ^ q))
  have hn : 1 ≤ n := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  let η : ℕ → ℝ := fun _ ↦ 1 / (2 * L)
  have hthm := in_expectation_convergence_sgd_five (η := η) hass hT hn
    (fun _ _ ↦ by dsimp [η]; positivity)
    (fun _ _ ↦ one_div_lt_one_div_of_lt hL_pos (by linarith)) x₁
    hsamp_meas hsamp_indep hsamp_law
  have hsum_η : ∑ _t ∈ Finset.range T, η _t = (T : ℝ) / (2 * L) := by simp [η, div_eq_mul_inv]
  have hlhs : (∑ t ∈ Finset.range T, η t *
      ∫ ω, ‖gradient F (psClipSGDIterate gradF σ p η x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2 ∂P) /
      (∑ t ∈ Finset.range T, η t) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖gradient F (psClipSGDIterate gradF σ p η x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2 ∂P := by
    rw [← Finset.mul_sum, hsum_η]; dsimp [η]; field_simp
  have hterm1 : 2 * initGap F FStar x₁ / (∑ t ∈ Finset.range T, η t) =
      4 * (initGap F FStar x₁ * L / (T : ℝ)) := by rw [hsum_η]; field_simp; ring
  have hn_pow_le : (n : ℝ) ^ (-(2 * (p - 1) / p)) ≤ A⁻¹ := by
    have h1 : A ≤ (n : ℝ) ^ q⁻¹ :=
      ((Real.rpow_mul hA_pos.le q q⁻¹).symm.trans (by rw [mul_inv_cancel₀ hq_pos.ne',
        Real.rpow_one])).symm.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _)
          ((le_max_right 1 (A ^ q)).trans (Nat.le_ceil _)) (inv_nonneg.mpr hq_pos.le))
    rw [show 2 * (p - 1) / p = q⁻¹ by dsimp [q]; rw [inv_div], Real.rpow_neg (Nat.cast_nonneg n)]
    exact inv_anti₀ hA_pos h1
  have hterm2 : 5 * σ ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) ≤
      5 * (initGap F FStar x₁ * L / (T : ℝ)) :=
    (mul_le_mul_of_nonneg_left hn_pow_le (by positivity)).trans_eq (by
      dsimp [A]; rw [inv_div]; field_simp)
  rw [hlhs, hterm1] at hthm
  linarith

/-- **In-expectation sample complexity of `PS-Clip-SGD` (`Corollary 3.2`, lines 278–285).**
For any target accuracy `ε > 0` with `ε ^ 2 ≤ 9 * Δ₁ * L`, choosing
`T = ⌊9 Δ₁ L / ε^2⌋ + 1` and `n = ⌈max {1, (σ^2 T / (Δ₁ L))^{p / (2(p-1))}}⌉` achieves
`T⁻¹ ∑_{t < T} 𝔼[‖∇F(x_t)‖^2] < ε^2` with total sample complexity
`T * n ≤ C * (Δ₁ L / ε^2 + (Δ₁ L / ε^2) * (σ / ε)^{p / (p - 1)})` where
`C = 18 * 18 ^ (p / (2 * (p - 1)))` depends only on `p`. -/
theorem in_expectation_sample_complexity {d : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {𝒟 : Measure Ξ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hΔ : 0 < initGap F FStar x₁)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ^ 2 ≤ 9 * initGap F FStar x₁ * L) :
    let T : ℕ := Nat.floor (9 * initGap F FStar x₁ * L / ε ^ 2) + 1
    let n : ℕ := Nat.ceil (max 1
      ((σ ^ 2 * (T : ℝ) / (initGap F FStar x₁ * L)) ^ (p / (2 * (p - 1)))))
    let C : ℝ := 18 * (18 : ℝ) ^ (p / (2 * (p - 1)))
    1 ≤ T ∧ 1 ≤ n ∧
      (T : ℝ) * (n : ℝ) ≤ C * (initGap F FStar x₁ * L / ε ^ 2 +
        initGap F FStar x₁ * L / ε ^ 2 * (σ / ε) ^ (p / (p - 1))) ∧
      ∀ {samples : ℕ → Fin n → Ω → Ξ},
        (∀ t k, Measurable (samples t k)) →
        iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P →
        (∀ t k, Measure.map (samples t k) P = 𝒟) →
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient F (psClipSGDIterate gradF σ p (fun _ ↦ 1 / (2 * L)) x₁
            (fun s k ↦ samples s k ω) t)‖ ^ 2 ∂P < ε ^ 2 := by
  intro T n C
  have hT_ge : 1 ≤ T := Nat.le_add_left 1 _
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_ge
  have hn_ge : 1 ≤ n := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  refine ⟨hT_ge, hn_ge, ?_, ?_⟩
  · set X : ℝ := initGap F FStar x₁ * L / ε ^ 2
    have hX_pos : 0 < X := div_pos (mul_pos hΔ hass.hL_pos) (sq_pos_of_pos hε)
    have h9X_ge : 1 ≤ 9 * X := by
      have hX_def : 9 * X = 9 * initGap F FStar x₁ * L / ε ^ 2 := by
        change 9 * (initGap F FStar x₁ * L / ε ^ 2) = _; ring
      rw [hX_def, le_div_iff₀ (sq_pos_of_pos hε)]
      linarith
    have hT_le : (T : ℝ) ≤ 18 * X := by
      have h_arg : 9 * initGap F FStar x₁ * L / ε ^ 2 = 9 * X := by
        change _ = 9 * (initGap F FStar x₁ * L / ε ^ 2); ring
      have hT_eq : (T : ℝ) = (Nat.floor (9 * X) : ℝ) + 1 := by
        change ((Nat.floor (9 * initGap F FStar x₁ * L / ε ^ 2) + 1 : ℕ) : ℝ) = _
        rw [h_arg]; push_cast; rfl
      have hfl : (Nat.floor (9 * X) : ℝ) ≤ 9 * X := Nat.floor_le (by positivity)
      linarith
    set q : ℝ := p / (2 * (p - 1))
    have hq_pos : 0 < q :=
      div_pos (by linarith [hass.hp_gt]) (mul_pos two_pos (sub_pos.mpr hass.hp_gt))
    set A : ℝ := σ ^ 2 * (T : ℝ) / (initGap F FStar x₁ * L)
    have hA_le : A ≤ 18 * (σ / ε) ^ 2 := by
      have h_eq : A = (σ / ε) ^ 2 * ((T : ℝ) / X) := by
        have hΔL : initGap F FStar x₁ * L ≠ 0 := (mul_pos hΔ hass.hL_pos).ne'
        have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
        change σ ^ 2 * (T : ℝ) / (initGap F FStar x₁ * L) =
          (σ / ε) ^ 2 * ((T : ℝ) / (initGap F FStar x₁ * L / ε ^ 2))
        field_simp
      rw [h_eq]
      have hTX : (T : ℝ) / X ≤ 18 := (div_le_iff₀ hX_pos).mpr hT_le
      exact (mul_le_mul_of_nonneg_left hTX (sq_nonneg _)).trans_eq (mul_comm _ _)
    have hAq_le : A ^ q ≤ (18 : ℝ) ^ q * (σ / ε) ^ (p / (p - 1)) := by
      have hA_nonneg : 0 ≤ A := div_nonneg (mul_nonneg (sq_nonneg _) hT_pos.le)
        (mul_pos hΔ hass.hL_pos).le
      have h_rpow : A ^ q ≤ (18 * (σ / ε) ^ 2) ^ q :=
        Real.rpow_le_rpow hA_nonneg hA_le hq_pos.le
      refine h_rpow.trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (σ / ε) 2,
        ← Real.rpow_mul (div_nonneg hass.hσ_pos.le hε.le)]
      congr 2; change 2 * (p / (2 * (p - 1))) = p / (p - 1); field_simp
    have hn_le : (n : ℝ) ≤ 1 + (18 : ℝ) ^ q * (σ / ε) ^ (p / (p - 1)) := by
      have hn_ceil : (n : ℝ) < max 1 (A ^ q) + 1 := Nat.ceil_lt_add_one (by positivity)
      rcases le_or_gt (A ^ q) 1 with h_le1 | h_gt1
      · have hn1 : (n : ℝ) = 1 := by
          have h_max : max 1 (A ^ q) = 1 := max_eq_left h_le1
          change (Nat.ceil (max 1 (A ^ q)) : ℝ) = 1
          rw [h_max, Nat.ceil_one]; norm_num
        have h1 : 0 ≤ (18 : ℝ) ^ q * (σ / ε) ^ (p / (p - 1)) :=
          mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (div_nonneg hass.hσ_pos.le hε.le) _)
        linarith
      · have hn_lt : (n : ℝ) < A ^ q + 1 := by rwa [max_eq_right h_gt1.le] at hn_ceil
        linarith
    have h18_le_C : 18 ≤ C := by
      dsimp [C]
      exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (by norm_num) hq_pos.le)
    have h_prod : (T : ℝ) * (n : ℝ) ≤ (18 * X) * (1 + (18 : ℝ) ^ q * (σ / ε) ^ (p / (p - 1))) :=
      mul_le_mul hT_le hn_le (Nat.cast_nonneg _) (by positivity)
    refine h_prod.trans ?_
    have h_expand : (18 * X) * (1 + (18 : ℝ) ^ q * (σ / ε) ^ (p / (p - 1))) =
        18 * X + C * (X * (σ / ε) ^ (p / (p - 1))) := by
      dsimp [C]; ring
    rw [h_expand]
    have h_le1 : 18 * X ≤ C * X := mul_le_mul_of_nonneg_right h18_le_C hX_pos.le
    linarith [show C * (X + X * (σ / ε) ^ (p / (p - 1))) =
      C * X + C * (X * (σ / ε) ^ (p / (p - 1))) by ring]
  · intro samples hsamp_meas hsamp_indep hsamp_law
    have hub := in_expectation_upper_bound hass hT_ge hΔ hsamp_meas hsamp_indep hsamp_law
    have h_lt : 9 * initGap F FStar x₁ * L / ε ^ 2 < (T : ℝ) := by
      dsimp [T]; push_cast; exact Nat.lt_floor_add_one _
    have h_rate_lt : 9 * (initGap F FStar x₁ * L / (T : ℝ)) < ε ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hT_pos]
      have h1 : 9 * initGap F FStar x₁ * L < (T : ℝ) * ε ^ 2 := by
        rwa [div_lt_iff₀ (sq_pos_of_pos hε)] at h_lt
      linarith
    exact hub.trans_lt h_rate_lt

end Papers.arxiv_2605_02701

end

end
