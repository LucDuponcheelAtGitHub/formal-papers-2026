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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2605_02701.VectorBernstein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod

/-!
# High-Probability Convergence of Per-Sample Clipped SGD

This module formalizes the high-probability convergence guarantees for per-sample clipped SGD
(`PS-Clip-SGD`) from Nobile and Grohs (2026) under standard Lean axioms:

1. **Clipped mean concentration (`Lemma C.1`, `Corollary C.2`)**: combining the Kohler–Lucchi
   vector Bernstein inequality with single-sample clipped bias and second-moment bounds
   (`1 < p ≤ 2`).
2. **Unified `T`-step union bound**: conditional independence of iterates from fresh mini-batches,
   product-measure disintegration, and a union bound over `t < T` for
   `α ≥ σ / (log(1/δ) + log(T) + 1/4)^(1/p)`.
3. **High-probability convergence (`Theorem 3.3`, `Corollary 3.4`, `Remark 3.5`)**: both for
   `α = σ / (log(1/δ) + log(T) + 1/4)^(1/p)` (and `T = 1`) and `α = σ` when `δ ≤ exp(-3/4)`.

## Main declarations

- `measureReal_norm_psClip_average_sub_mean_gt_le`,
  `measureReal_norm_psClip_average_sub_mean_le_ge`: clipped empirical mean bounds (`Lemma C.1`).
- `measureReal_norm_psClip_average_sub_mean_gt_le_of_eq_sigma`,
  `measureReal_norm_psClip_average_sub_mean_le_ge_of_eq_sigma`: `α = σ` case (`Corollary C.2`).
- `measureReal_iUnion_psClipEstimator_sq_error_gt_le`,
  `measureReal_forall_psClipEstimator_sq_error_le_ge`: unified `T`-step union bound.
- `psClipSGD_high_prob_convergence`, `psClipSGD_high_prob_convergence_one_step`: `Theorem 3.3`.
- `psClipSGD_high_prob_convergence_const_step`: constant step-size and batch-size (`Corollary 3.4`).
- `psClipSGD_high_prob_convergence_delta_indep`,
  `psClipSGD_high_prob_convergence_delta_indep_const_step_tight`,
  `psClipSGD_high_prob_convergence_delta_indep_const_step`: `α = σ` (`Remark 3.5`).

## Source correspondence

- `neurips_2026.tex`: `Lemma C.1`, `Corollary C.2`, `Theorem 3.3`, `Corollary 3.4`, and `Remark
  3.5` (including `Eq. (5)` at line 340).

## Formalization Notes

- In `Theorem 3.3` and `Corollary 3.4`, the source statements write `α = σ / (log(1/δ) + 1/4)^(1/p)`
  while the Appendix C proof applies `Corollary C.2` with `log(T/δ) + 1/4 = log(1/δ) + log(T) + 1/4`
  across `T` steps; we prove the `T`-step result with `log(T)` included and provide the `T = 1`
  corollary where `log(T) = 0`.
- In `Corollary 3.4` (line 320), the literal displayed RHS `(3 + 49(log(δ⁻¹) + log(T)))^{2(p-1)/p}
  (Δ₁ L / T)` is false (see `ExamplesAndErrata.lean`) and is repaired to
  `(4 + 49(log(δ⁻¹) + log(T) + 1/4)^{2(p-1)/p}) (Δ₁ L / T)`.
- In `Remark 3.5` (`Eq. (5)`, line 340), the derived bound
  `(4 + 49(log(δ⁻¹) + log(T) + 1/4)^2) (Δ₁ L / T)`
  (`psClipSGD_high_prob_convergence_delta_indep_const_step_tight`) directly implies the literal
  displayed bound `(3 + 49(log(δ⁻¹) + log(T)))^2 (Δ₁ L / T)`
  (`psClipSGD_high_prob_convergence_delta_indep_const_step`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_02701

/-! ### 1. Analytic and Variance Helpers -/

section Helpers

private lemma sum_range_add_one_rpow_one_sub_div_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k + 1 : ℝ) ^ ((1 - p) / p) ≤ 2 * (n : ℝ) ^ (1 / p) := by
  have h_step : ∀ k : ℕ,
      (k + 1 : ℝ) ^ ((1 - p) / p) ≤ p * (((k + 1 : ℝ) ^ (1 / p)) - ((k : ℝ) ^ (1 / p))) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, zero_add, Real.one_rpow,
        Real.zero_rpow (by positivity : 1 / p ≠ 0), sub_zero, mul_one]; exact hp1.le
    · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / p))
        (fun t ↦ (1 / p) * t ^ ((1 - p) / p)) (by linarith : (k : ℝ) < (k : ℝ) + 1)
        (fun x hx ↦ (Real.continuousAt_rpow_const x (1 / p)
          (Or.inl (hk_pos.trans_le hx.1).ne')).continuousWithinAt)
        (fun x hx ↦ by
          have h1 := Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl (hk_pos.trans hx.1).ne')
          rwa [show (1 / p - 1 : ℝ) = (1 - p) / p by field_simp] at h1)
      have hrpow_le := Real.rpow_le_rpow_of_nonpos (hk_pos.trans hξ.1) hξ.2.le
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith) : (1 - p) / p ≤ 0)
      rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, div_one] at hslope
      linarith [show p * (((k : ℝ) + 1) ^ (1 / p) - (k : ℝ) ^ (1 / p)) = ξ ^ ((1 - p) / p) by
        rw [← hslope]; field_simp]
  have htel : ∑ k ∈ Finset.range n, p * (((k + 1 : ℝ) ^ (1 / p)) - ((k : ℝ) ^ (1 / p))) =
      p * ((n : ℝ) ^ (1 / p)) := by
    rw [← Finset.mul_sum, show (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (1 / p)) - ((k : ℝ) ^ (1 / p))) =
          (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (1 / p) - (k : ℝ) ^ (1 / p)) by
        ext k; rw [Nat.cast_add, Nat.cast_one],
      Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 / p)) n,
      Nat.cast_zero, Real.zero_rpow (by positivity : 1 / p ≠ 0), sub_zero]
  exact ((Finset.sum_le_sum fun k _ ↦ h_step k).trans_eq htel).trans
    (mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg (Nat.cast_nonneg n) _))

private lemma integral_norm_sub_integral_sq_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Z : Ω → E} (hZ_int : Integrable Z P) (hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂P‖ ^ 2 ∂P ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
  set m : E := ∫ ω', Z ω' ∂P
  have h_inner_int : Integrable (fun ω ↦ ⟪Z ω, m⟫) P := by
    simpa [real_inner_comm] using (innerSL ℝ m).integrable_comp hZ_int
  have h_int1 : ∫ ω, (‖Z ω‖ ^ 2 - 2 * ⟪Z ω, m⟫ + ‖m‖ ^ 2) ∂P =
      (∫ ω, (‖Z ω‖ ^ 2 - 2 * ⟪Z ω, m⟫) ∂P) + ∫ _ : Ω, ‖m‖ ^ 2 ∂P :=
    integral_add (hZ_sq.sub (h_inner_int.const_mul 2)) (integrable_const (‖m‖ ^ 2))
  simp_rw [norm_sub_sq_real]
  rw [h_int1, integral_sub hZ_sq (h_inner_int.const_mul 2), integral_const_mul,
    show ∫ ω, ⟪Z ω, m⟫ ∂P = ∫ ω, ⟪m, Z ω⟫ ∂P by simp_rw [real_inner_comm],
    integral_inner hZ_int m, real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul]
  linarith [sq_nonneg ‖m‖]

private lemma kohler_lucchi_clipped_threshold_lt {p σ α L nr : ℝ}
    (hp1 : 1 < p) (hσ : 0 < σ) (hσα : σ ≤ α) (hL : 0 < L) (hnr : 0 < nr) :
    (2 * α * (nr / L) ^ (1 / p)) * L / nr +
      Real.sqrt (8 * (σ ^ p * α ^ (2 - p) * (nr / L) ^ ((2 - p) / p)) * L / nr) <
      5 * α * (L / nr) ^ ((p - 1) / p) := by
  have hp_pos : 0 < p := by linarith
  have hα_pos : 0 < α := hσ.trans_le hσα
  set q : ℝ := nr / L; have hq_pos : 0 < q := div_pos hnr hL
  have h_pow_id : q ^ ((1 - p) / p) = (L / nr) ^ ((p - 1) / p) := by
    rw [show L / nr = q⁻¹ by dsimp [q]; rw [inv_div], ← Real.rpow_neg_one,
      ← Real.rpow_mul hq_pos.le]; congr 1; ring
  have h_first : (2 * α * q ^ (1 / p)) * L / nr = 2 * α * (L / nr) ^ ((p - 1) / p) := by
    rw [show (2 * α * q ^ (1 / p)) * L / nr = 2 * α * (q ^ (1 / p) * q⁻¹) by dsimp [q]; field_simp,
      ← h_pow_id, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; congr 2; field_simp; ring
  have h_rad : 8 * (σ ^ p * α ^ (2 - p) * q ^ ((2 - p) / p)) * L / nr <
      (3 * α * (L / nr) ^ ((p - 1) / p)) ^ 2 := by
    have h_q_sq : q ^ ((2 - p) / p) * q⁻¹ = ((L / nr) ^ ((p - 1) / p)) ^ 2 := by
      rw [← h_pow_id, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos, ← Real.rpow_two,
        ← Real.rpow_mul hq_pos.le]; congr 1; field_simp; ring
    have h_σα_sq : σ ^ p * α ^ (2 - p) ≤ α ^ 2 := (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hσ.le hσα hp_pos.le) (Real.rpow_nonneg hα_pos.le _)).trans_eq
      ((Real.rpow_add hα_pos _ _).symm.trans (by norm_num))
    rw [show 8 * (σ ^ p * α ^ (2 - p) * q ^ ((2 - p) / p)) * L / nr =
        8 * (σ ^ p * α ^ (2 - p)) * (q ^ ((2 - p) / p) * q⁻¹) by dsimp [q]; field_simp, h_q_sq]
    have h_pos_term : 0 < α ^ 2 * ((L / nr) ^ ((p - 1) / p)) ^ 2 := by positivity
    nlinarith [sq_nonneg ((L / nr) ^ ((p - 1) / p)), show (3 * α * (L / nr) ^ ((p - 1) / p)) ^ 2 =
      9 * α ^ 2 * ((L / nr) ^ ((p - 1) / p)) ^ 2 by ring]
  have h_second : Real.sqrt (8 * (σ ^ p * α ^ (2 - p) * q ^ ((2 - p) / p)) * L / nr) <
      3 * α * (L / nr) ^ ((p - 1) / p) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * α * (L / nr) ^ ((p - 1) / p))]
    exact Real.sqrt_lt_sqrt (by positivity) h_rad
  dsimp only [q] at h_first h_second; linarith

private lemma clipped_bias_bound_le {p σ α L nr : ℝ}
    (hp1 : 1 < p) (hσ : 0 < σ) (hσα : σ ≤ α) (hL : 0 < L) (hnr : 0 < nr) :
    σ ^ p * α ^ (1 - p) * L ^ ((p - 1) / p) * (2 * nr ^ (1 / p)) * nr⁻¹ ≤
      2 * α * (L / nr) ^ ((p - 1) / p) := by
  have hp_pos : 0 < p := by linarith
  have hα_pos : 0 < α := hσ.trans_le hσα
  have h_σα : σ ^ p * α ^ (1 - p) ≤ α := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hσ.le hσα hp_pos.le) (Real.rpow_nonneg hα_pos.le _)).trans_eq
    ((Real.rpow_add hα_pos _ _).symm.trans (by simp))
  rw [show σ ^ p * α ^ (1 - p) * L ^ ((p - 1) / p) * (2 * nr ^ (1 / p)) * nr⁻¹ =
      2 * (σ ^ p * α ^ (1 - p)) * (L ^ ((p - 1) / p) * (nr ^ (1 / p) * nr⁻¹)) by ring,
    show nr ^ (1 / p) * nr⁻¹ = (nr⁻¹) ^ ((p - 1) / p) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hnr, ← Real.rpow_mul hnr.le]
      congr 1; field_simp; ring,
    show L ^ ((p - 1) / p) * (nr⁻¹) ^ ((p - 1) / p) = (L / nr) ^ ((p - 1) / p) by
      rw [div_eq_mul_inv L nr, Real.mul_rpow hL.le (inv_nonneg.mpr hnr.le)]]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_σα zero_le_two)
    (Real.rpow_nonneg (div_nonneg hL.le hnr.le) _)

private lemma clipped_threshold_sq_eq {p α L nr : ℝ}
    (hp_pos : 0 < p) (hL : 0 < L) (hnr : 0 < nr) :
    (7 * (α * L ^ (1 / p)) * (L / nr) ^ ((p - 1) / p)) ^ 2 =
      49 * α ^ 2 * L ^ 2 * nr ^ (-(2 * (p - 1) / p)) := by
  have hL_pow : L ^ (1 / p) * L ^ ((p - 1) / p) = L := by
    rw [← Real.rpow_add hL, show 1 / p + (p - 1) / p = 1 by field_simp; ring, Real.rpow_one]
  rw [Real.div_rpow hL.le hnr.le, div_eq_mul_inv (L ^ ((p - 1) / p)), ← Real.rpow_neg hnr.le,
    show 7 * (α * L ^ (1 / p)) * (L ^ ((p - 1) / p) * nr ^ (-((p - 1) / p))) =
      7 * α * (L ^ (1 / p) * L ^ ((p - 1) / p)) * nr ^ (-((p - 1) / p)) by ring, hL_pow,
    mul_pow, mul_pow, mul_pow, ← Real.rpow_two (nr ^ (-((p - 1) / p))), ← Real.rpow_mul hnr.le]
  congr 1
  · norm_num
  · congr 1; ring

private lemma log_inv_add_log_add_quarter_pos {δ : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : 0 < Real.log (1 / δ) + Real.log T + 1 / 4 := by
  have := Real.log_pos (one_lt_one_div hδ₀ hδ₁)
  linarith [Real.log_nonneg (by exact_mod_cast hT : (1 : ℝ) ≤ (T : ℝ))]

private lemma measure_map_integral_eq {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace E] {P : Measure Ω} {𝒟 : Measure Ξ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [BorelSpace E]
    {X : Ω → Ξ} (hX : Measurable X) (h_dist : Measure.map X P = 𝒟) {g : Ξ → E} (hg : Measurable g) :
    ∫ ω, g (X ω) ∂P = ∫ z, g z ∂𝒟 := by
  rw [← integral_map hX.aemeasurable hg.aestronglyMeasurable, h_dist]

private lemma measure_map_integrable_pow {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {𝒟 : Measure Ξ} [NormedAddCommGroup E] {X : Ω → Ξ} (hX : Measurable X)
    (h_dist : Measure.map X P = 𝒟) {g : Ξ → E} {p : ℝ} (hint : Integrable (fun z ↦ ‖g z‖ ^ p) 𝒟) :
    Integrable (fun ω ↦ ‖g (X ω)‖ ^ p) P :=
  ((by rwa [h_dist] : Integrable (fun z ↦ ‖g z‖ ^ p) (P.map X))).comp_aemeasurable hX.aemeasurable

private lemma probReal_le_of_compl_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) {b ε : ℝ}
    (hgt : P.real {ω | b < f ω} ≤ ε) : 1 - ε ≤ P.real {ω | f ω ≤ b} := by
  have hSc : {ω | f ω ≤ b}ᶜ = {ω | b < f ω} := by ext ω; simp
  have h_compl := probReal_compl_eq_one_sub₀ (s := {ω | f ω ≤ b})
    (hf.nullMeasurable measurableSet_Iic)
  rw [hSc] at h_compl; linarith

end Helpers

/-! ### 2. Generic High-Probability Clipped Mean Bound (Lemma C.1 & Corollary C.2) -/

section ClippedMeanConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
  {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {p σ α δ : ℝ} {μ : EuclideanSpace ℝ (Fin d)}

/-- **High-probability error bound for the per-sample clipped empirical mean (`Lemma C.1`).**
For `n ≥ 1` mutually independent random vectors
`Y k` in `EuclideanSpace ℝ (Fin d)` with common mean `μ` and `p`-th moment `≤ σ ^ p`
(`1 < p ≤ 2`), clipping with radii `R k = α * ((k + 1) / log (1 / δ)) ^ (1 / p)` (`α ≥ σ`,
`0 < δ < 1`) deviates from `μ` by more than `7 * α * (log (1 / δ) / n) ^ ((p - 1) / p)` with
probability at most `δ * exp (1 / 4)`. -/
theorem measureReal_norm_psClip_average_sub_mean_gt_le
    (hn : 1 ≤ n) (h_indep : iIndepFun Y P) (h_meas : ∀ k, AEMeasurable (Y k) P)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ) (hσα : σ ≤ α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h_mean : ∀ k, ∫ ω, Y k ω ∂P = μ) (h_int : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ p) P)
    (h_mom : ∀ k, ∫ ω, ‖Y k ω‖ ^ p ∂P ≤ σ ^ p) :
    P.real {ω | 7 * α * (Real.log (1 / δ) / (n : ℝ)) ^ ((p - 1) / p) < ‖(n : ℝ)⁻¹ •
          ∑ k : Fin n, clipVec (α * ((k.val + 1 : ℝ) / Real.log (1 / δ)) ^ (1 / p)) (Y k ω) -
          μ‖} ≤ δ * Real.exp (1 / 4) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := hσ.trans_le hσα
  set L : ℝ := Real.log (1 / δ); have hL_pos : 0 < L := Real.log_pos (one_lt_one_div hδ₀ hδ₁)
  set R : Fin n → ℝ := fun k ↦ α * ((k.val + 1 : ℝ) / L) ^ (1 / p)
  have hR_pos : ∀ k : Fin n, 0 < R k := fun k ↦ by dsimp [R]; positivity
  have hR_le : ∀ k : Fin n, R k ≤ α * ((n : ℝ) / L) ^ (1 / p) := fun k ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt k.isLt) hL_pos.le)
      (by positivity)) hα_pos.le
  set Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ clipVec (R k) (Y k ω)
  set m : Fin n → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, Z k ω ∂P
  set X : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ Z k ω - m k
  have hZ_meas : ∀ k, AEMeasurable (Z k) P :=
    fun k ↦ (measurable_clipVec (R k)).comp_aemeasurable (h_meas k)
  have hZ_int : ∀ k, Integrable (Z k) P := fun k ↦ (integrable_const (R k)).mono'
    (hZ_meas k).aestronglyMeasurable (Eventually.of_forall fun ω ↦ norm_clipVec_le (hR_pos k).le _)
  have hZ_sq_int : ∀ k, Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) P := fun k ↦
    (integrable_const (R k ^ 2)).mono' (((hZ_meas k).norm.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_clipVec_le (hR_pos k).le (Y k ω)) 2)
  have hm_norm : ∀ k, ‖m k‖ ≤ R k := fun k ↦ (norm_integral_le_integral_norm _).trans
    ((integral_mono (hZ_int k).norm (integrable_const (R k))
      (fun ω ↦ norm_clipVec_le (hR_pos k).le (Y k ω))).trans_eq (by simp [integral_const]))
  set c : ℝ := 2 * α * ((n : ℝ) / L) ^ (1 / p)
  set v : ℝ := σ ^ p * α ^ (2 - p) * ((n : ℝ) / L) ^ ((2 - p) / p)
  have hv_pos : 0 < v := by positivity
  have hX_bound : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ c := fun k ↦ Eventually.of_forall fun ω ↦ by
    dsimp [X, c]
    linarith [norm_sub_le (Z k ω) (m k), norm_clipVec_le (hR_pos k).le (Y k ω), hm_norm k, hR_le k]
  have hX_sq : ∀ k, ∫ ω, ‖X k ω‖ ^ 2 ∂P ≤ (Real.sqrt v) ^ 2 := by
    intro k
    have hR_rpow : (R k) ^ (2 - p) ≤ α ^ (2 - p) * ((n : ℝ) / L) ^ ((2 - p) / p) :=
      (Real.rpow_le_rpow (hR_pos k).le (hR_le k) (sub_nonneg.mpr hp2)).trans_eq (by
        rw [Real.mul_rpow hα_pos.le (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity)]; congr 2; ring)
    rw [Real.sq_sqrt hv_pos.le]
    calc ∫ ω, ‖X k ω‖ ^ 2 ∂P ≤ ∫ ω, ‖Z k ω‖ ^ 2 ∂P :=
        integral_norm_sub_integral_sq_le (hZ_int k) (hZ_sq_int k)
      _ ≤ σ ^ p * (R k) ^ (2 - p) := integral_norm_clipVec_sq_le
        (h_meas k).aestronglyMeasurable hp1 hp2 (hR_pos k) (h_int k) (h_mom k)
      _ ≤ v := (mul_le_mul_of_nonneg_left hR_rpow (Real.rpow_nonneg hσ.le p)).trans_eq
        (by dsimp [v]; ring)
  have h_bern := measureReal_norm_average_ge_log_bound_le hn
    (h_indep.comp (fun k y ↦ clipVec (R k) y - m k)
      (fun k ↦ (measurable_clipVec (R k)).sub measurable_const))
    (fun k ↦ (hZ_meas k).sub aemeasurable_const) (by positivity) (Real.sqrt_pos.mpr hv_pos) hδ₀ hδ₁
    (fun k ↦ by
      dsimp [X, m]; rw [integral_sub (hZ_int k) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self])
    hX_bound hX_sq
  rw [Real.sq_sqrt hv_pos.le] at h_bern
  have h_thresh_lt := kohler_lucchi_clipped_threshold_lt hp1 hσ hσα hL_pos hn_pos
  have h_bias : ‖(n : ℝ)⁻¹ • ∑ k : Fin n, (m k - μ)‖ ≤ 2 * α * (L / (n : ℝ)) ^ ((p - 1) / p) := by
    have h_term : ∀ k : Fin n, ‖m k - μ‖ ≤
        σ ^ p * α ^ (1 - p) * L ^ ((p - 1) / p) * (k.val + 1 : ℝ) ^ ((1 - p) / p) := fun k ↦ by
      have hk_pos : 0 < (k.val + 1 : ℝ) := by positivity
      have h_sub := norm_integral_clipVec_sub_le
        (h_meas k).aestronglyMeasurable hp1 (hR_pos k) (h_int k) (h_mom k)
      rw [h_mean k] at h_sub
      exact h_sub.trans_eq (by
        dsimp [R]
        rw [Real.mul_rpow hα_pos.le (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity), Real.div_rpow hk_pos.le hL_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hL_pos.le, show 1 / p * (1 - p) = (1 - p) / p by ring,
          show -((1 - p) / p) = (p - 1) / p by ring]; ring)
    have h_sum_k : ∑ k : Fin n, (k.val + 1 : ℝ) ^ ((1 - p) / p) ≤ 2 * (n : ℝ) ^ (1 / p) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k + 1 : ℝ) ^ ((1 - p) / p)) n]
      exact sum_range_add_one_rpow_one_sub_div_le hp1 hp2 n
    calc
      ‖(n : ℝ)⁻¹ • ∑ k : Fin n, (m k - μ)‖ = (n : ℝ)⁻¹ * ‖∑ k : Fin n, (m k - μ)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, ‖m k - μ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ σ ^ p * α ^ (1 - p) * L ^ ((p - 1) / p) *
          (∑ k : Fin n, (k.val + 1 : ℝ) ^ ((1 - p) / p)) * (n : ℝ)⁻¹ :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ h_term k)
          (inv_nonneg.mpr hn_pos.le)).trans_eq (by rw [← Finset.mul_sum]; ring)
      _ ≤ σ ^ p * α ^ (1 - p) * L ^ ((p - 1) / p) * (2 * (n : ℝ) ^ (1 / p)) * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sum_k (by positivity))
          (inv_nonneg.mpr hn_pos.le)
      _ ≤ 2 * α * (L / (n : ℝ)) ^ ((p - 1) / p) := clipped_bias_bound_le hp1 hσ hσα hL_pos hn_pos
  have h_sub_subset :
      {ω | 7 * α * (L / (n : ℝ)) ^ ((p - 1) / p) < ‖(n : ℝ)⁻¹ • ∑ k : Fin n, Z k ω - μ‖} ⊆
      {ω | c * L / (n : ℝ) + Real.sqrt (8 * v * L / (n : ℝ)) ≤
        ‖(n : ℝ)⁻¹ • ∑ k : Fin n, X k ω‖} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
    have h_decomp : (n : ℝ)⁻¹ • ∑ k : Fin n, Z k ω - μ =
        ((n : ℝ)⁻¹ • ∑ k : Fin n, X k ω) + ((n : ℝ)⁻¹ • ∑ k : Fin n, (m k - μ)) := by
      conv_lhs => rw [show μ = (n : ℝ)⁻¹ • ∑ _ : Fin n, μ by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]]
      rw [← smul_sub, ← Finset.sum_sub_distrib, ← smul_add, ← Finset.sum_add_distrib]
      exact congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ by dsimp [X]; abel)
    linarith [h_decomp ▸ norm_add_le
      ((n : ℝ)⁻¹ • ∑ k : Fin n, X k ω) ((n : ℝ)⁻¹ • ∑ k : Fin n, (m k - μ))]
  exact (measureReal_mono (h₂ := measure_ne_top P _) h_sub_subset).trans h_bern

/-- **Complementary high-probability form of `Lemma C.1`.** -/
theorem measureReal_norm_psClip_average_sub_mean_le_ge
    (hn : 1 ≤ n) (h_indep : iIndepFun Y P) (h_meas : ∀ k, AEMeasurable (Y k) P)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ) (hσα : σ ≤ α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h_mean : ∀ k, ∫ ω, Y k ω ∂P = μ) (h_int : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ p) P)
    (h_mom : ∀ k, ∫ ω, ‖Y k ω‖ ^ p ∂P ≤ σ ^ p) :
    1 - δ * Real.exp (1 / 4) ≤ P.real {ω | ‖(n : ℝ)⁻¹ •
        ∑ k : Fin n, clipVec (α * ((k.val + 1 : ℝ) / Real.log (1 / δ)) ^ (1 / p)) (Y k ω) -
        μ‖ ≤ 7 * α * (Real.log (1 / δ) / (n : ℝ)) ^ ((p - 1) / p)} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact probReal_le_of_compl_gt_le ((((Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      (measurable_clipVec _).comp_aemeasurable (h_meas k)).const_smul
      ((n : ℝ)⁻¹)).sub aemeasurable_const).norm) (measureReal_norm_psClip_average_sub_mean_gt_le
    hn h_indep h_meas hp1 hp2 hσ hσα hδ₀ hδ₁ h_mean h_int h_mom)

/-- **High-probability bound for the per-sample clipped empirical mean with `α = σ`
(`Corollary C.2`).** -/
theorem measureReal_norm_psClip_average_sub_mean_gt_le_of_eq_sigma
    (hn : 1 ≤ n) (h_indep : iIndepFun Y P) (h_meas : ∀ k, AEMeasurable (Y k) P)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h_mean : ∀ k, ∫ ω, Y k ω ∂P = μ) (h_int : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ p) P)
    (h_mom : ∀ k, ∫ ω, ‖Y k ω‖ ^ p ∂P ≤ σ ^ p) :
    P.real {ω | 7 * σ * (Real.log (1 / δ) / (n : ℝ)) ^ ((p - 1) / p) < ‖(n : ℝ)⁻¹ •
          ∑ k : Fin n, clipVec (σ * ((k.val + 1 : ℝ) / Real.log (1 / δ)) ^ (1 / p)) (Y k ω) -
          μ‖} ≤ δ * Real.exp (1 / 4) :=
  measureReal_norm_psClip_average_sub_mean_gt_le
    hn h_indep h_meas hp1 hp2 hσ le_rfl hδ₀ hδ₁ h_mean h_int h_mom

/-- **Complementary high-probability form of `Corollary C.2`.** -/
theorem measureReal_norm_psClip_average_sub_mean_le_ge_of_eq_sigma
    (hn : 1 ≤ n) (h_indep : iIndepFun Y P) (h_meas : ∀ k, AEMeasurable (Y k) P)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 < σ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h_mean : ∀ k, ∫ ω, Y k ω ∂P = μ) (h_int : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ p) P)
    (h_mom : ∀ k, ∫ ω, ‖Y k ω‖ ^ p ∂P ≤ σ ^ p) :
    1 - δ * Real.exp (1 / 4) ≤ P.real {ω | ‖(n : ℝ)⁻¹ •
        ∑ k : Fin n, clipVec (σ * ((k.val + 1 : ℝ) / Real.log (1 / δ)) ^ (1 / p)) (Y k ω) -
        μ‖ ≤ 7 * σ * (Real.log (1 / δ) / (n : ℝ)) ^ ((p - 1) / p)} :=
  measureReal_norm_psClip_average_sub_mean_le_ge
    hn h_indep h_meas hp1 hp2 hσ le_rfl hδ₀ hδ₁ h_mean h_int h_mom

end ClippedMeanConcentration

/-! ### 3. Conditional Independence and Unified `T`-Step Union Bound -/

section UnionBound

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {d n T : ℕ}
  {𝒟 : Measure Ξ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {p σ L FStar α δ : ℝ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)} {samples : ℕ → Fin n → Ω → Ξ}

private lemma measurable_psClipEstimator_uncurry
    (hgrad_meas : Measurable (Function.uncurry gradF)) (α β : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin n → Ξ) ↦
      psClipEstimator gradF α β q.1 q.2) := by
  simp only [psClipEstimator_def]
  exact (Finset.measurable_fun_sum Finset.univ fun k _ ↦ (measurable_clipVec _).comp
    (hgrad_meas.comp (measurable_fst.prodMk
      ((measurable_pi_apply k).comp measurable_snd)))).const_smul ((n : ℝ)⁻¹)

private lemma measurable_psClipSGDIterate
    (hgrad_meas : Measurable (Function.uncurry gradF)) (α β : ℝ)
    (h_meas : ∀ t k, Measurable (samples t k)) (t : ℕ) :
    Measurable (fun ω ↦ psClipSGDIterate gradF α β η x₁ (fun s k ↦ samples s k ω) t) := by
  induction t with
  | zero => exact measurable_const
  | succ s ih =>
    simp only [psClipSGDIterate_succ]
    exact ih.sub (((measurable_psClipEstimator_uncurry hgrad_meas α β).comp
      (ih.prodMk (Measurable.of_eval fun k ↦ h_meas s k))).const_smul (η s))

private lemma indepFun_psClipSGDIterate_batch
    (hgrad_meas : Measurable (Function.uncurry gradF)) (α β : ℝ)
    (h_indep : iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P)
    (h_meas : ∀ t k, Measurable (samples t k)) (t : ℕ) :
    IndepFun (fun ω ↦ psClipSGDIterate gradF α β η x₁ (fun s k ↦ samples s k ω) t)
      (fun ω (k : Fin n) ↦ samples t k ω) P := by
  let S : Finset (ℕ × Fin n) := Finset.range t ×ˢ Finset.univ
  let T_set : Finset (ℕ × Fin n) := {t} ×ˢ Finset.univ
  have hST : Disjoint S T_set := Finset.disjoint_left.mpr fun tk h1 h2 ↦ by
    simp only [S, T_set, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Finset.mem_univ, and_true] at h1 h2; omega
  have h_past : ∀ s ≤ t, ∃ φ : (S → Ξ) → EuclideanSpace ℝ (Fin d), Measurable φ ∧
      ∀ ω, psClipSGDIterate gradF α β η x₁ (fun r k ↦ samples r k ω) s =
        φ (fun tk : S ↦ samples tk.1.1 tk.1.2 ω) := by
    intro s; induction s with
    | zero => intro _; exact ⟨fun _ ↦ x₁, measurable_const, fun _ ↦ rfl⟩
    | succ s ih =>
      intro hst; obtain ⟨φs, hφs_meas, hφs_eq⟩ := ih (Nat.le_of_succ_le hst)
      let idx : Fin n → S := fun k ↦ ⟨(s, k), by simp [S]; omega⟩
      exact ⟨fun z ↦ φs z - η s • psClipEstimator gradF α β (φs z) (fun k ↦ z (idx k)),
        hφs_meas.sub (((measurable_psClipEstimator_uncurry hgrad_meas α β).comp
          (hφs_meas.prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply (idx k)))).const_smul
          (η s)), fun ω ↦ by simp only [psClipSGDIterate_succ, hφs_eq ω]; rfl⟩
  obtain ⟨φ, hφ_meas, hφ_eq⟩ := h_past t le_rfl
  have h_comp := (h_indep.indepFun_finset S T_set hST (fun tk ↦ h_meas tk.1 tk.2)).comp
    hφ_meas (Measurable.of_eval fun k ↦ measurable_pi_apply (⟨(t, k), by simp [T_set]⟩ : T_set))
  rwa [show (fun ω ↦ psClipSGDIterate gradF α β η x₁ (fun s k ↦ samples s k ω) t) =
    φ ∘ fun ω (tk : S) ↦ samples tk.1.1 tk.1.2 ω from funext hφ_eq]

private lemma continuous_gradient_of_oracleAssumptions
    (hass : OracleAssumptions 𝒟 F gradF p σ L FStar) : Continuous (gradient F) := by
  have hL_pos := hass.hL_pos; rw [Metric.continuous_iff]
  refine fun x ε hε ↦ ⟨ε / (L + 1), by positivity, fun x' hx' ↦ ?_⟩
  calc dist (gradient F x') (gradient F x) = ‖gradient F x' - gradient F x‖ := dist_eq_norm _ _
    _ ≤ L * ‖x' - x‖ := hass.hF_smooth x' x
    _ = L * dist x' x := by rw [dist_eq_norm]
    _ < L * (ε / (L + 1)) := mul_lt_mul_of_pos_left hx' hL_pos
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

private def psClipStepErrSq (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (α p : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (samples : ℕ → Fin n → Ξ) (t : ℕ) : ℝ :=
  ‖gradient F (psClipSGDIterate gradF α p η x₁ samples t) -
    psClipEstimator gradF α p (psClipSGDIterate gradF α p η x₁ samples t) (samples t)‖ ^ 2

private lemma measurableSet_psClipStepErrSq_gt (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (α c : ℝ) (h_meas : ∀ t k, Measurable (samples t k)) (t : ℕ) :
    MeasurableSet {ω | c < psClipStepErrSq F gradF α p η x₁ (fun s k ↦ samples s k ω) t} := by
  have hxt := measurable_psClipSGDIterate (η := η) (x₁ := x₁) hass.hgrad_meas α p h_meas t
  have hest := (measurable_psClipEstimator_uncurry hass.hgrad_meas α p).comp
    (hxt.prodMk (Measurable.of_eval fun k ↦ h_meas t k)); exact measurableSet_lt measurable_const
    ((((continuous_gradient_of_oracleAssumptions hass).measurable.comp hxt).sub hest).norm.pow_const
      2)

private lemma measureReal_psClipEstimator_sq_error_gt_le_step
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hα : σ / (Real.log (1 / δ) + Real.log T + 1 / 4) ^ (1 / p) ≤ α)
    (h_indep : iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P)
    (h_meas : ∀ t k, Measurable (samples t k))
    (h_dist : ∀ t k, Measure.map (samples t k) P = 𝒟) {t : ℕ} (_ht : t < T) :
    P.real {ω | 49 * α ^ 2 * (Real.log (1 / δ) + Real.log T + 1 / 4) ^ 2 *
            (n : ℝ) ^ (-(2 * (p - 1) / p)) <
          psClipStepErrSq F gradF α p η x₁ (fun s k ↦ samples s k ω) t} ≤ δ / (T : ℝ) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith [hass.hp_gt]
  set L' : ℝ := Real.log (1 / δ) + Real.log T + 1 / 4
  have hL'_pos : 0 < L' := log_inv_add_log_add_quarter_pos hT hδ₀ hδ₁
  have hα_pos : 0 < α := (div_pos hass.hσ_pos (Real.rpow_pos_of_pos hL'_pos _)).trans_le hα
  set δ' : ℝ := (δ / (T : ℝ)) * Real.exp (-1 / 4)
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_lt_one : δ' < 1 := by
    have h1 := div_le_self hδ₀.le hT_ge_one
    have h2 : Real.exp (-1 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [δ']; nlinarith [Real.exp_pos (-1 / 4 : ℝ)]
  have hlog_δ' : Real.log (1 / δ') = L' := by
    rw [show 1 / δ' = (1 / δ) * (T : ℝ) * Real.exp (1 / 4) by
        dsimp [δ']; rw [show (-1 : ℝ) / 4 = -(1 / 4) by ring, Real.exp_neg]; field_simp,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
  set α_tilde : ℝ := α * L' ^ (1 / p)
  have hσα_tilde : σ ≤ α_tilde := by
    have h1 := mul_le_mul_of_nonneg_right hα (Real.rpow_nonneg hL'_pos.le (1 / p))
    rwa [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL'_pos _).ne'] at h1
  set B : Set (EuclideanSpace ℝ (Fin d) × (Fin n → Ξ)) :=
    {q | 49 * α ^ 2 * L' ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) <
      ‖gradient F q.1 - psClipEstimator gradF α p q.1 q.2‖ ^ 2}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const
    ((((continuous_gradient_of_oracleAssumptions hass).measurable.comp measurable_fst).sub
      (measurable_psClipEstimator_uncurry hass.hgrad_meas α p)).norm.pow_const 2)
  let xt : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ psClipSGDIterate gradF α p η x₁ (fun s k ↦ samples s k ω) t
  let St : Ω → (Fin n → Ξ) := fun ω k ↦ samples t k ω
  have hSt_meas : Measurable St := Measurable.of_eval fun k ↦ h_meas t k
  have hxt_meas : Measurable xt := measurable_psClipSGDIterate hass.hgrad_meas α p h_meas t
  have h_map_prod : P.map (fun ω ↦ (xt ω, St ω)) = (P.map xt).prod (P.map St) :=
    (indepFun_iff_map_prod_eq_prod_map_map hxt_meas.aemeasurable hSt_meas.aemeasurable).mp
      (indepFun_psClipSGDIterate_batch hass.hgrad_meas α p h_indep h_meas t)
  have h_slice : ∀ y : EuclideanSpace ℝ (Fin d),
      (P.map St) (Prod.mk y ⁻¹' B) ≤ ENNReal.ofReal (δ / (T : ℝ)) := by
    intro y; rw [Measure.map_apply hSt_meas (measurable_prodMk_left hB_meas)]
    have hC1 := measureReal_norm_psClip_average_sub_mean_gt_le hn
      ((h_indep.precomp (g := fun k : Fin n ↦ (t, k)) fun a b hab ↦ (Prod.mk.inj hab).2).comp
        (fun _ ↦ gradF y) (fun _ ↦ hass.measurable_gradF_apply y))
      (fun k ↦ ((hass.measurable_gradF_apply y).comp (h_meas t k)).aemeasurable)
      hass.hp_gt hass.hp_le hass.hσ_pos hσα_tilde hδ'_pos hδ'_lt_one
      (fun k ↦ (measure_map_integral_eq (h_meas t k) (h_dist t k)
        (hass.measurable_gradF_apply y)).trans (hass.hgrad_unbiased y))
      (fun k ↦ measure_map_integrable_pow (h_meas t k) (h_dist t k) (hass.hgrad_moment_int y))
      (fun k ↦ (measure_map_integral_eq (h_meas t k) (h_dist t k)
        ((hass.measurable_gradF_apply y).norm.pow_const p)).trans_le (hass.hgrad_moment y))
    have h_set_eq : St ⁻¹' (Prod.mk y ⁻¹' B) =
        {ω | 7 * α_tilde * (Real.log (1 / δ') / (n : ℝ)) ^ ((p - 1) / p) < ‖(n : ℝ)⁻¹ •
            ∑ k : Fin n, clipVec (α_tilde * ((k.val + 1 : ℝ) / Real.log (1 / δ')) ^ (1 / p))
                (gradF y (samples t k ω)) - gradient F y‖} := by
      ext ω; simp only [Set.mem_preimage, mem_ofPred_eq, B, St]
      have h_clip_eq : ∀ k : Fin n, α_tilde * ((k.val + 1 : ℝ) / Real.log (1 / δ')) ^ (1 / p) =
            α * ((k.val + 1 : ℝ) ^ (1 / p)) := fun k ↦ by
        rw [hlog_δ']; dsimp [α_tilde]; rw [Real.div_rpow (by positivity) hL'_pos.le, mul_assoc,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hL'_pos _).ne']
      rw [show (n : ℝ)⁻¹ • ∑ k : Fin n,
          clipVec (α_tilde * ((k.val + 1 : ℝ) / Real.log (1 / δ')) ^ (1 / p))
            (gradF y (samples t k ω)) = psClipEstimator gradF α p y (fun k ↦ samples t k ω) by
        rw [psClipEstimator_def]; simp_rw [h_clip_eq], norm_sub_rev,
        ← show (7 * α_tilde * (Real.log (1 / δ') / (n : ℝ)) ^ ((p - 1) / p)) ^ 2 =
            49 * α ^ 2 * L' ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) by
          rw [hlog_δ']; exact clipped_threshold_sq_eq hp_pos hL'_pos hn_pos]
      exact sq_lt_sq₀ (by rw [hlog_δ']; positivity) (norm_nonneg _)
    rw [h_set_eq, ← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hC1.trans_eq (by
      dsimp [δ']; rw [mul_assoc, ← Real.exp_add, show (-1 : ℝ) / 4 + 1 / 4 = 0 by ring,
        Real.exp_zero, mul_one]))
  have h_meas_E : P ((fun ω ↦ (xt ω, St ω)) ⁻¹' B) ≤ ENNReal.ofReal (δ / (T : ℝ)) := by
    rw [← Measure.map_apply (hxt_meas.prodMk hSt_meas) hB_meas, h_map_prod,
      Measure.prod_apply hB_meas]; exact (lintegral_mono h_slice).trans_eq (by
      rw [lintegral_const, Measure.map_apply hxt_meas MeasurableSet.univ,
        Set.preimage_univ, measure_univ, mul_one])
  rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_meas_E).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Unified `T`-step union-bound concentration for `PS-Clip-SGD` gradient estimators.** For any
clipping parameter `α ≥ σ / (log(1/δ) + log(T) + 1/4)^(1/p)`, the union of step-`t` squared
estimation error events over `t < T` has probability at most `δ`. -/
theorem measureReal_iUnion_psClipEstimator_sq_error_gt_le
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hα : σ / (Real.log (1 / δ) + Real.log T + 1 / 4) ^ (1 / p) ≤ α)
    (h_indep : iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P)
    (h_meas : ∀ t k, Measurable (samples t k)) (h_dist : ∀ t k, Measure.map (samples t k) P = 𝒟) :
    P.real (⋃ t ∈ Finset.range T, {ω | 49 * α ^ 2 * (Real.log (1 / δ) + Real.log T + 1 / 4) ^ 2 *
            (n : ℝ) ^ (-(2 * (p - 1) / p)) <
          ‖gradient F (psClipSGDIterate gradF α p η x₁ (fun s k ↦ samples s k ω) t) -
            psClipEstimator gradF α p
              (psClipSGDIterate gradF α p η x₁ (fun s k ↦ samples s k ω) t)
              (fun k ↦ samples t k ω)‖ ^ 2}) ≤ δ := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  calc P.real (⋃ t ∈ Finset.range T, {ω |
      49 * α ^ 2 * (Real.log (1 / δ) + Real.log T + 1 / 4) ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) <
        psClipStepErrSq F gradF α p η x₁ (fun s k ↦ samples s k ω) t})
    _ ≤ ∑ t ∈ Finset.range T, P.real _ := measureReal_biUnion_finset_le (Finset.range T) _
    _ ≤ ∑ _ ∈ Finset.range T, (δ / (T : ℝ)) := Finset.sum_le_sum fun t ht ↦
      measureReal_psClipEstimator_sq_error_gt_le_step
        hT hn hass hδ₀ hδ₁ hα h_indep h_meas h_dist (Finset.mem_range.mp ht)
    _ = δ := by simp [mul_div_cancel₀ δ hT_pos.ne']

/-- **Complementary simultaneous high-probability bound across all `T` iterations.** With
probability at least `1 - δ`, every step `t < T` satisfies
`‖∇F(x_t) - G(x_t, α, p)‖^2 ≤ 49 α^2 (log(1/δ) + log(T) + 1/4)^2 n^{-2(p-1)/p}`. -/
theorem measureReal_forall_psClipEstimator_sq_error_le_ge
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hα : σ / (Real.log (1 / δ) + Real.log T + 1 / 4) ^ (1 / p) ≤ α)
    (h_indep : iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P)
    (h_meas : ∀ t k, Measurable (samples t k)) (h_dist : ∀ t k, Measure.map (samples t k) P = 𝒟) :
    1 - δ ≤ P.real {ω | ∀ t < T,
        ‖gradient F (psClipSGDIterate gradF α p η x₁ (fun s k ↦ samples s k ω) t) -
          psClipEstimator gradF α p (psClipSGDIterate gradF α p η x₁ (fun s k ↦ samples s k ω) t)
            (fun k ↦ samples t k ω)‖ ^ 2 ≤
        49 * α ^ 2 * (Real.log (1 / δ) + Real.log T + 1 / 4) ^ 2 *
          (n : ℝ) ^ (-(2 * (p - 1) / p))} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set c : ℝ := 49 * α ^ 2 * (Real.log (1 / δ) + Real.log T + 1 / 4) ^ 2 *
    (n : ℝ) ^ (-(2 * (p - 1) / p))
  let E : ℕ → Set Ω :=
    fun t ↦ {ω | c < psClipStepErrSq F gradF α p η x₁ (fun s k ↦ samples s k ω) t}
  have hU_meas : MeasurableSet (⋃ t ∈ Finset.range T, E t) := Finset.measurableSet_biUnion _
    fun t _ ↦ measurableSet_psClipStepErrSq_gt (η := η) (x₁ := x₁) hass α c h_meas t
  have h_fail := measureReal_iUnion_psClipEstimator_sq_error_gt_le
    (η := η) (x₁ := x₁) hT hn hass hδ₀ hδ₁ hα h_indep h_meas h_dist
  have h_compl : 1 - δ ≤ P.real (⋃ t ∈ Finset.range T, E t)ᶜ := by
    rw [probReal_compl_eq_one_sub hU_meas]; exact sub_le_sub_left h_fail 1
  refine h_compl.trans_eq (congrArg P.real ?_)
  ext ω; simp only [Set.mem_compl_iff, mem_iUnion₂, Finset.mem_range, E, psClipStepErrSq,
    mem_ofPred_eq, not_exists, not_lt]

end UnionBound

/-! ### 4. High-Probability Convergence of PS-Clip-SGD (Theorem 3.3, Corollary 3.4, Remark 3.5) -/

section HighProbConvergence

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {d n T : ℕ}
  {𝒟 : Measure Ξ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {p σ L FStar α δ : ℝ} {η : ℕ → ℝ}

private abbrev psClipWeightedGradSq (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (α p : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (samples : ℕ → Fin n → Ξ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, η t * ‖gradient F (psClipSGDIterate gradF α p η x₁ samples t)‖ ^ 2) /
    (∑ t ∈ Finset.range T, η t)

private abbrev constStepBatchSize (p σ L Δ : ℝ) (T : ℕ) : ℕ :=
  Nat.ceil (max 1 ((σ ^ 2 * (T : ℝ) / (Δ * L)) ^ (p / (2 * (p - 1)))))

private lemma psClipSGD_weighted_bound_of_sq_error_le
    (hT : 1 ≤ T) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hη_pos : ∀ t < T, 0 < η t) (hη_lt : ∀ t < T, η t < 1 / L)
    (x₁ : EuclideanSpace ℝ (Fin d)) (samples : ℕ → Fin n → Ξ) {B : ℝ}
    (herr : ∀ t < T, psClipStepErrSq F gradF α p η x₁ samples t ≤ B) :
    psClipWeightedGradSq F gradF α p η x₁ samples T ≤
      2 * initGap F FStar x₁ / (∑ t ∈ Finset.range T, η t) + B := by
  have htel := sum_stepsize_norm_gradient_sq_le (α := α) (β := p) hass T
    (fun t ht ↦ (hη_pos t ht).le) (fun t ht ↦ (hη_lt t ht).le) x₁ samples
  have h_err_sum : ∑ t ∈ Finset.range T, η t * psClipStepErrSq F gradF α p η x₁ samples t ≤
      B * ∑ t ∈ Finset.range T, η t := (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
    (herr t (Finset.mem_range.mp ht)) (hη_pos t (Finset.mem_range.mp ht)).le).trans_eq
    (by rw [← Finset.sum_mul, mul_comm])
  have h_den_pos : 0 < ∑ t ∈ Finset.range T, η t := Finset.sum_pos
    (fun t ht ↦ hη_pos t (Finset.mem_range.mp ht)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [psClipWeightedGradSq, div_le_iff₀ h_den_pos, add_mul, div_mul_cancel₀ _ h_den_pos.ne']
  dsimp [psClipStepErrSq] at h_err_sum; linarith

/-- **High-probability convergence of `PS-Clip-SGD` (`Theorem 3.3`).** Under `Assumptions 2.1`,
step sizes `0 < η_t < 1 / L`, clipping exponent
`β = p`, and `α = σ / (log(1/δ) + log(T) + 1/4)^(1/p)`, with probability at least `1 - δ`,
`(∑_{t < T} η_t ‖∇F(x_t)‖^2) / (∑_{t < T} η_t) ≤ 2 Δ₁ / (∑_{t < T} η_t) +
49 σ^2 ((log(1/δ) + log(T) + 1/4) / n)^{2(p-1)/p}`. -/
theorem psClipSGD_high_prob_convergence
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hη_pos : ∀ t < T, 0 < η t) (hη_lt : ∀ t < T, η t < 1 / L)
    (x₁ : EuclideanSpace ℝ (Fin d)) {samples : ℕ → Fin n → Ω → Ξ}
    (h_indep : iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P)
    (h_meas : ∀ t k, Measurable (samples t k)) (h_dist : ∀ t k, Measure.map (samples t k) P = 𝒟) :
    let α := σ / (Real.log (1 / δ) + Real.log T + 1 / 4) ^ (1 / p)
    1 - δ ≤ P.real {ω | (∑ t ∈ Finset.range T, η t * ‖gradient F
              (psClipSGDIterate gradF α p η x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2) /
          (∑ t ∈ Finset.range T, η t) ≤
          2 * initGap F FStar x₁ / (∑ t ∈ Finset.range T, η t) + 49 * σ ^ 2 *
              ((Real.log (1 / δ) + Real.log T + 1 / 4) / (n : ℝ)) ^ (2 * (p - 1) / p)} := by
  intro α
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith [hass.hp_gt]
  set L' : ℝ := Real.log (1 / δ) + Real.log T + 1 / 4
  have hL'_pos : 0 < L' := log_inv_add_log_add_quarter_pos hT hδ₀ hδ₁
  have h_coeff : 49 * α ^ 2 * L' ^ 2 * (n : ℝ) ^ (-(2 * (p - 1) / p)) =
        49 * σ ^ 2 * (L' / (n : ℝ)) ^ (2 * (p - 1) / p) := by
    rw [← clipped_threshold_sq_eq hp_pos hL'_pos hn_pos,
      show α * L' ^ (1 / p) = σ by dsimp [α]; exact div_mul_cancel₀ _ (by positivity),
      mul_pow, mul_pow, ← Real.rpow_two ((L' / (n : ℝ)) ^ ((p - 1) / p)),
      ← Real.rpow_mul (by positivity)]
    congr 1; · norm_num
    · congr 1; ring
  refine (measureReal_forall_psClipEstimator_sq_error_le_ge hT hn hass hδ₀ hδ₁ (α := α) le_rfl
    (η := η) (x₁ := x₁) h_indep h_meas h_dist).trans
    (measureReal_mono (h₂ := measure_ne_top P _) fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq] at hω ⊢; rw [← h_coeff]
  exact psClipSGD_weighted_bound_of_sq_error_le hT hass hη_pos hη_lt x₁ (fun s k ↦ samples s k ω) hω

/-- **Explicit `T = 1` specialization of `Theorem 3.3`.** When `T = 1`, `log T = 0` so
`α = σ / (log(1/δ) + 1/4)^(1/p)` literally, and with probability at least `1 - δ`,
`‖∇F(x₁)‖^2 ≤ 2 Δ₁ / η₀ + 49 σ^2 ((log(1/δ) + 1/4) / n)^{2(p-1)/p}`. -/
theorem psClipSGD_high_prob_convergence_one_step
    (hn : 1 ≤ n) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hη₀_pos : 0 < η 0) (hη₀_lt : η 0 < 1 / L)
    (x₁ : EuclideanSpace ℝ (Fin d)) {samples : ℕ → Fin n → Ω → Ξ}
    (h_indep : iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P)
    (h_meas : ∀ t k, Measurable (samples t k)) (h_dist : ∀ t k, Measure.map (samples t k) P = 𝒟) :
    1 - δ ≤ P.real {_ω : Ω | ‖gradient F x₁‖ ^ 2 ≤ 2 * initGap F FStar x₁ / η 0 +
            49 * σ ^ 2 * ((Real.log (1 / δ) + 1 / 4) / (n : ℝ)) ^ (2 * (p - 1) / p)} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hT1 := psClipSGD_high_prob_convergence (T := 1) le_rfl hn hass hδ₀ hδ₁ (η := η)
    (fun t ht ↦ by obtain rfl : t = 0 := Nat.lt_one_iff.mp ht; exact hη₀_pos)
    (fun t ht ↦ by obtain rfl : t = 0 := Nat.lt_one_iff.mp ht; exact hη₀_lt)
    x₁ h_indep h_meas h_dist
  dsimp only at hT1; refine hT1.trans (measureReal_mono (h₂ := measure_ne_top P _) fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, Finset.range_one, Finset.sum_singleton, psClipSGDIterate_zero,
    Nat.cast_one, Real.log_one, add_zero] at hω ⊢; rwa [mul_div_cancel_left₀ _ hη₀_pos.ne'] at hω

private lemma const_step_batch_inv_le (hT : 1 ≤ T) (hp1 : 1 < p) (hσ : 0 < σ) (hL : 0 < L)
    {Δ : ℝ} (hΔ : 0 < Δ) : 1 ≤ constStepBatchSize p σ L Δ T ∧
      (constStepBatchSize p σ L Δ T : ℝ) ^ (-(2 * (p - 1) / p)) ≤ (Δ * L) / (σ ^ 2 * (T : ℝ)) := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp1
  have h_exp_pos : 0 < 2 * (p - 1) / p := by positivity
  refine ⟨Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  set M : ℝ := σ ^ 2 * (T : ℝ) / (Δ * L); have hM_pos : 0 < M := by dsimp [M]; positivity
  have hn_pow_ge : M ≤ (constStepBatchSize p σ L Δ T : ℝ) ^ (2 * (p - 1) / p) := by
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ = (M ^ (p / (2 * (p - 1)))) ^ (2 * (p - 1) / p) := by
        rw [← Real.rpow_mul hM_pos.le]; congr 1; field_simp
      _ ≤ (constStepBatchSize p σ L Δ T : ℝ) ^ (2 * (p - 1) / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _)
          ((le_max_right 1 _).trans (Nat.le_ceil _)) h_exp_pos.le
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  exact (inv_anti₀ hM_pos hn_pow_ge).trans_eq (by dsimp [M]; rw [inv_div])
private lemma const_step_bounds (hL : 0 < L) : (∀ t < T, 0 < (fun _ : ℕ ↦ 1 / (2 * L)) t) ∧
      (∀ t < T, (fun _ : ℕ ↦ 1 / (2 * L)) t < 1 / L) :=
  ⟨fun _ _ ↦ by positivity, fun _ _ ↦ one_div_lt_one_div_of_lt hL (by linarith)⟩
omit [MeasurableSpace Ξ] in
private lemma psClipSGD_const_step_of_weighted_bound [IsProbabilityMeasure P]
    (hT : 1 ≤ T) (hσ : 0 < σ) (hL : 0 < L) {K B : ℝ} (hK : 0 ≤ K)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hgap_pos : 0 < initGap F FStar x₁) (hp1 : 1 < p)
    (hB : B ≤ 49 * σ ^ 2 * K *
      (constStepBatchSize p σ L (initGap F FStar x₁) T : ℝ) ^ (-(2 * (p - 1) / p)))
    {samples : ℕ → Fin (constStepBatchSize p σ L (initGap F FStar x₁) T) → Ω → Ξ}
    (h_weighted : 1 - δ ≤ P.real {ω |
      psClipWeightedGradSq F gradF α p (fun _ ↦ 1 / (2 * L)) x₁ (fun s k ↦ samples s k ω) T ≤
        2 * initGap F FStar x₁ / (∑ t ∈ Finset.range T, (fun _ : ℕ ↦ 1 / (2 * L)) t) + B}) :
    1 - δ ≤ P.real {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F
        (psClipSGDIterate gradF α p (fun _ ↦ 1 / (2 * L)) x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2 ≤
      (4 + 49 * K) * (initGap F FStar x₁ * L / (T : ℝ))} := by
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : 0 < (T : ℝ)).ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have h2L_ne : 2 * L ≠ 0 := (by positivity : 0 < 2 * L).ne'
  have hσ2_ne : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
  obtain ⟨_, h_inv_le⟩ := const_step_batch_inv_le hT hp1 hσ hL hgap_pos
  refine h_weighted.trans (measureReal_mono (h₂ := measure_ne_top P _) fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, psClipWeightedGradSq, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at hω ⊢
  rw [show (1 / (2 * L) * ∑ t ∈ Finset.range T, ‖gradient F
        (psClipSGDIterate gradF α p (fun _ ↦ 1 / (2 * L)) x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2) /
      ((T : ℝ) * (1 / (2 * L))) = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F
        (psClipSGDIterate gradF α p (fun _ ↦ 1 / (2 * L)) x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2 by
      field_simp,
    show 2 * initGap F FStar x₁ / ((T : ℝ) * (1 / (2 * L))) =
      4 * (initGap F FStar x₁ * L / (T : ℝ)) by field_simp; ring] at hω
  have h_second :=
    (mul_le_mul_of_nonneg_left h_inv_le (by positivity : 0 ≤ 49 * σ ^ 2 * K)).trans_eq
      (by field_simp : 49 * σ ^ 2 * K * ((initGap F FStar x₁ * L) / (σ ^ 2 * (T : ℝ))) =
        49 * K * (initGap F FStar x₁ * L / (T : ℝ)))
  linarith [show 4 * (initGap F FStar x₁ * L / (T : ℝ)) +
    49 * K * (initGap F FStar x₁ * L / (T : ℝ)) =
    (4 + 49 * K) * (initGap F FStar x₁ * L / (T : ℝ)) by ring]

/-- **Constant step-size and batch-size high-probability convergence rate (`Corollary 3.4`).**
With `η_t = 1 / (2L)` and
`n = ⌈max {1, (σ^2 T / (Δ₁ L))^{p / (2(p-1))}}⌉`, with probability at least `1 - δ`,
`T⁻¹ ∑_{t < T} ‖∇F(x_t)‖^2 ≤ (4 + 49 (log(δ⁻¹) + log(T) + 1/4)^{2(p-1)/p}) (Δ₁ L / T)`. -/
theorem psClipSGD_high_prob_convergence_const_step
    (hT : 1 ≤ T) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {x₁ : EuclideanSpace ℝ (Fin d)} (hgap_pos : 0 < initGap F FStar x₁) :
    let η : ℕ → ℝ := fun _ ↦ 1 / (2 * L)
    let n : ℕ := Nat.ceil (max 1 ((σ ^ 2 * (T : ℝ) / (initGap F FStar x₁ * L)) ^
      (p / (2 * (p - 1)))))
    let α : ℝ := σ / (Real.log (1 / δ) + Real.log T + 1 / 4) ^ (1 / p)
    ∀ {samples : ℕ → Fin n → Ω → Ξ}, iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P →
      (∀ t k, Measurable (samples t k)) → (∀ t k, Measure.map (samples t k) P = 𝒟) →
      1 - δ ≤ P.real {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F
                (psClipSGDIterate gradF α p η x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2 ≤
            (4 + 49 * (Real.log δ⁻¹ + Real.log T + 1 / 4) ^ (2 * (p - 1) / p)) *
              (initGap F FStar x₁ * L / (T : ℝ))} := by
  intro η n α samples h_indep h_meas h_dist
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨hn, _⟩ := const_step_batch_inv_le hT hass.hp_gt hass.hσ_pos hass.hL_pos hgap_pos
  obtain ⟨hη_pos, hη_lt⟩ := const_step_bounds (T := T) hass.hL_pos
  set L' : ℝ := Real.log δ⁻¹ + Real.log T + 1 / 4
  have hL'_pos : 0 < L' := by
    dsimp [L']; rw [← one_div]; exact log_inv_add_log_add_quarter_pos hT hδ₀ hδ₁
  refine psClipSGD_const_step_of_weighted_bound hT hass.hσ_pos hass.hL_pos
    (Real.rpow_nonneg hL'_pos.le _) hgap_pos hass.hp_gt ?_
    (psClipSGD_high_prob_convergence hT hn hass hδ₀ hδ₁ hη_pos hη_lt x₁ h_indep h_meas h_dist)
  rw [show Real.log (1 / δ) + Real.log T + 1 / 4 = L' by dsimp [L']; rw [one_div],
    Real.div_rpow hL'_pos.le (Nat.cast_nonneg _),
    div_eq_mul_inv (L' ^ (2 * (p - 1) / p)), ← Real.rpow_neg (Nat.cast_nonneg _), ← mul_assoc]

/-- **`δ`-independent clipping scale `α = σ` (line 336 of `Remark 3.5`).** -/
theorem psClipSGD_high_prob_convergence_delta_indep
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hδ₀ : 0 < δ) (hδ_exp : δ ≤ Real.exp (-3 / 4))
    (hη_pos : ∀ t < T, 0 < η t) (hη_lt : ∀ t < T, η t < 1 / L)
    (x₁ : EuclideanSpace ℝ (Fin d)) {samples : ℕ → Fin n → Ω → Ξ}
    (h_indep : iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P)
    (h_meas : ∀ t k, Measurable (samples t k)) (h_dist : ∀ t k, Measure.map (samples t k) P = 𝒟) :
    1 - δ ≤ P.real {ω | (∑ t ∈ Finset.range T, η t * ‖gradient F
              (psClipSGDIterate gradF σ p η x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2) /
          (∑ t ∈ Finset.range T, η t) ≤ 2 * initGap F FStar x₁ / (∑ t ∈ Finset.range T, η t) +
            49 * σ ^ 2 * (Real.log (1 / δ) + Real.log T + 1 / 4) ^ 2 *
              (n : ℝ) ^ (-(2 * (p - 1) / p))} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hp_pos : 0 < p := by linarith [hass.hp_gt]
  have hδ₁ : δ < 1 := hδ_exp.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have h_inv_ge : Real.exp (3 / 4) ≤ 1 / δ := by
    have h1 := inv_anti₀ hδ₀ hδ_exp
    rwa [← Real.exp_neg, show -(-3 / 4 : ℝ) = 3 / 4 by ring, ← one_div] at h1
  have hL'_ge_one : 1 ≤ Real.log (1 / δ) + Real.log T + 1 / 4 := by
    have h_log := ((Real.log_exp (3 / 4)).symm).trans_le (Real.log_le_log (Real.exp_pos _) h_inv_ge)
    linarith [Real.log_nonneg (by exact_mod_cast hT : (1 : ℝ) ≤ (T : ℝ))]
  have hα_le : σ / (Real.log (1 / δ) + Real.log T + 1 / 4) ^ (1 / p) ≤ σ :=
    div_le_self hass.hσ_pos.le (Real.one_le_rpow hL'_ge_one (by positivity))
  refine (measureReal_forall_psClipEstimator_sq_error_le_ge hT hn hass hδ₀ hδ₁ hα_le (η := η)
    (x₁ := x₁) h_indep h_meas h_dist).trans
    (measureReal_mono (h₂ := measure_ne_top P _) fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq] at hω ⊢
  exact psClipSGD_weighted_bound_of_sq_error_le hT hass hη_pos hη_lt x₁ (fun s k ↦ samples s k ω) hω

/-- **Sharper `δ`-independent constant-step bound (`Remark 3.5`).** Gives
`(4 + 49 (log δ⁻¹ + log T + 1/4)^2) (Δ₁ L / T)`, strictly tighter than `Eq. (5)` at line 340. -/
theorem psClipSGD_high_prob_convergence_delta_indep_const_step_tight
    (hT : 1 ≤ T) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hδ₀ : 0 < δ) (hδ_exp : δ ≤ Real.exp (-3 / 4))
    {x₁ : EuclideanSpace ℝ (Fin d)} (hgap_pos : 0 < initGap F FStar x₁) :
    let η : ℕ → ℝ := fun _ ↦ 1 / (2 * L)
    let n : ℕ := Nat.ceil (max 1 ((σ ^ 2 * (T : ℝ) / (initGap F FStar x₁ * L)) ^
      (p / (2 * (p - 1)))))
    ∀ {samples : ℕ → Fin n → Ω → Ξ}, iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P →
      (∀ t k, Measurable (samples t k)) → (∀ t k, Measure.map (samples t k) P = 𝒟) →
      1 - δ ≤ P.real {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F
                (psClipSGDIterate gradF σ p η x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2 ≤
            (4 + 49 * (Real.log δ⁻¹ + Real.log T + 1 / 4) ^ 2) *
              (initGap F FStar x₁ * L / (T : ℝ))} := by
  intro η n samples h_indep h_meas h_dist
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨hn, _⟩ := const_step_batch_inv_le hT hass.hp_gt hass.hσ_pos hass.hL_pos hgap_pos
  obtain ⟨hη_pos, hη_lt⟩ := const_step_bounds (T := T) hass.hL_pos
  refine psClipSGD_const_step_of_weighted_bound hT hass.hσ_pos hass.hL_pos (sq_nonneg _)
    hgap_pos hass.hp_gt (by rw [show Real.log (1 / δ) = Real.log δ⁻¹ by rw [one_div]])
    (psClipSGD_high_prob_convergence_delta_indep
      hT hn hass hδ₀ hδ_exp hη_pos hη_lt x₁ h_indep h_meas h_dist)

/-- **`δ`-independent clipping scale `α = σ` with constant step and batch size (`Remark 3.5`,
`Eq. (5)`, line 340).** Matches the literal displayed bound
`(3 + 49 (log δ⁻¹ + log T))^2 (Δ₁ L / T)`. -/
theorem psClipSGD_high_prob_convergence_delta_indep_const_step
    (hT : 1 ≤ T) (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (hδ₀ : 0 < δ) (hδ_exp : δ ≤ Real.exp (-3 / 4))
    {x₁ : EuclideanSpace ℝ (Fin d)} (hgap_pos : 0 < initGap F FStar x₁) :
    let η : ℕ → ℝ := fun _ ↦ 1 / (2 * L)
    let n : ℕ := Nat.ceil (max 1 ((σ ^ 2 * (T : ℝ) / (initGap F FStar x₁ * L)) ^
      (p / (2 * (p - 1)))))
    ∀ {samples : ℕ → Fin n → Ω → Ξ}, iIndepFun (fun (tk : ℕ × Fin n) ω ↦ samples tk.1 tk.2 ω) P →
      (∀ t k, Measurable (samples t k)) → (∀ t k, Measure.map (samples t k) P = 𝒟) →
      1 - δ ≤ P.real {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F
                (psClipSGDIterate gradF σ p η x₁ (fun s k ↦ samples s k ω) t)‖ ^ 2 ≤
            (3 + 49 * (Real.log δ⁻¹ + Real.log T)) ^ 2 *
              (initGap F FStar x₁ * L / (T : ℝ))} := by
  intro η n samples h_indep h_meas h_dist
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hδ_lt_one : δ < 1 := hδ_exp.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlogδ_nonneg : 0 ≤ Real.log δ⁻¹ :=
    Real.log_nonneg (one_le_inv₀ hδ₀ |>.mpr hδ_lt_one.le)
  have hlogT_nonneg : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT : (1 : ℝ) ≤ T)
  have hX_nonneg : 0 ≤ Real.log δ⁻¹ + Real.log T := add_nonneg hlogδ_nonneg hlogT_nonneg
  have h_coeff : 4 + 49 * (Real.log δ⁻¹ + Real.log T + 1 / 4) ^ 2 ≤
      (3 + 49 * (Real.log δ⁻¹ + Real.log T)) ^ 2 := by nlinarith
  have h_rate_nonneg : 0 ≤ initGap F FStar x₁ * L / (T : ℝ) :=
    div_nonneg (mul_nonneg hgap_pos.le hass.hL_pos.le) (Nat.cast_nonneg _)
  have h_tight := psClipSGD_high_prob_convergence_delta_indep_const_step_tight
    hT hass hδ₀ hδ_exp hgap_pos h_indep h_meas h_dist
  refine h_tight.trans (measureReal_mono (h₂ := measure_ne_top P _) fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq] at hω ⊢
  exact hω.trans (mul_le_mul_of_nonneg_right h_coeff h_rate_nonneg)
end HighProbConvergence
end Papers.arxiv_2605_02701
end
end
