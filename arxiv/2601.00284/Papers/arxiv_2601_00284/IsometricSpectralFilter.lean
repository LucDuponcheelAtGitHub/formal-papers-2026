module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2601_00284.PeriodicSpectralEnvelope
import Papers.arxiv_2601_00284.SpectralClasses

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Isometric Spectral Filtering for Stationary Score Sequences

This module constructs strongly-approximating stationary latent score sequences $\xi_{m, t}$
with absolutely summable diagonal autocovariance matrices from arbitrary continuous-spectrum
uncorrelated dynamic FPC score sequences $Y_{m, t}$, preserving zero mean, mutual
uncorrelatedness across components, and real-valuedness when the spectral densities $\lambda_m$
are even and the scores $Y_{m, t}$ are real-valued.

## Main declarations

* `exists_filtered_score_mode`: spectral-envelope isometric filter for a single component
  stationary score sequence.
* `exists_filtered_scores_system`: joint $M$-component filtered score system satisfying the
  score axioms of `NeuralFieldProcess` (Assumption 3 / Assumption 3.2).

## Source correspondence

* `spectral_NN.tex` (Proposition C.1, lines 1591–1708;
  Remark 3.1, lines 616–628).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

private theorem neg_pi_le_pi_isf : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private theorem intervalIntegral_trig_cov_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {lam : ℝ → ℝ} (hlam_cont : Continuous lam)
    {y : ℤ → Lp ℂ 2 μ}
    (hy_cov : ∀ t s : ℤ, ⟪y s, y t⟫_ℂ =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam θ : ℂ))
    (s₁ s₂ : Finset ℤ) (a₁ a₂ : ℤ → ℂ) (t₁ t₂ : ℤ) :
    ⟪∑ j ∈ s₂, a₂ j • y (t₂ + j), ∑ j ∈ s₁, a₁ j • y (t₁ + j)⟫_ℂ =
      ∫ θ in (-Real.pi)..Real.pi,
        ((∑ j ∈ s₁, a₁ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) *
          star (∑ j ∈ s₂, a₂ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp (((t₁ - t₂ : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * (lam θ : ℂ) := by
  have hint (j k : ℤ) : IntervalIntegrable (fun θ : ℝ ↦
      a₁ j * star (a₂ k) *
        (Complex.exp (((t₁ + j - (t₂ + k) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam θ : ℂ)))
      volume (-Real.pi) Real.pi :=
    ((continuous_const.mul ((Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp hlam_cont))).intervalIntegrable _ _)
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← Complex.star_def, hy_cov]
  have hsum1 : ∑ x ∈ s₂, ∑ x_1 ∈ s₁,
      star (a₂ x) * (a₁ x_1 * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t₁ + x_1 - (t₂ + x) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam θ : ℂ)) =
      ∑ x ∈ s₂, ∑ x_1 ∈ s₁, ∫ θ in (-Real.pi)..Real.pi,
        a₁ x_1 * star (a₂ x) *
          (Complex.exp (((t₁ + x_1 - (t₂ + x) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
            (lam θ : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (star (a₂ k)) (a₁ j),
      ← intervalIntegral.integral_const_mul (a₁ j * star (a₂ k))]
  have hswap (x : ℤ) : ∑ i ∈ s₂, ∫ θ in (-Real.pi)..Real.pi,
      a₁ x * star (a₂ i) *
        (Complex.exp (((t₁ + x - (t₂ + i) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam θ : ℂ)) =
      ∫ θ in (-Real.pi)..Real.pi, ∑ i ∈ s₂, a₁ x * star (a₂ i) *
        (Complex.exp (((t₁ + x - (t₂ + i) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
          (lam θ : ℂ)) :=
    (intervalIntegral.integral_finsetSum (s := s₂) fun k _ ↦ hint x k).symm
  rw [hsum1, Finset.sum_comm]
  simp_rw [hswap]
  rw [← intervalIntegral.integral_finsetSum (s := s₁)
    (f := fun j θ ↦ ∑ i ∈ s₂, a₁ j * star (a₂ i) *
      (Complex.exp (((t₁ + j - (t₂ + i) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam θ : ℂ)))
    fun j _ ↦ (continuous_finsetSum s₂ fun _ _ ↦ continuous_const.mul
      ((Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp hlam_cont))).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul', RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_intCast]
  have hexp : Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) *
      Complex.exp ((k : ℂ) * (θ : ℂ) * -Complex.I) *
      Complex.exp (((t₁ - t₂ : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp (((t₁ + j - (t₂ + k) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc a₁ j * star (a₂ k) *
        (Complex.exp (((t₁ + j - (t₂ + k) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam θ : ℂ))
      = (a₁ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) *
          (star (a₂ k) * Complex.exp ((k : ℂ) * (θ : ℂ) * -Complex.I)) *
          Complex.exp (((t₁ - t₂ : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam θ : ℂ) := by
        rw [← hexp]; ring

/-- Isometric spectral filtering of a single stationary $L^2(\mu)$ score sequence `y` with
continuous $2\pi$-periodic nonnegative spectral density `lam`, producing a stationary filtered
sequence `z` within $\delta$ in mean square whose autocovariances are absolutely summable. -/
theorem exists_filtered_score_mode {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {lam : ℝ → ℝ} (hlam_cont : Continuous lam)
    (hlam_per : Function.Periodic lam (2 * Real.pi)) (hlam_nn : ∀ θ, 0 ≤ lam θ)
    {y : ℤ → Lp ℂ 2 μ} (hy_mean : ∀ t : ℤ, ∫ ω, y t ω ∂μ = 0)
    (hy_cov : ∀ t s : ℤ, ⟪y s, y t⟫_ℂ =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam θ : ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (z : ℤ → Lp ℂ 2 μ) (c : ℤ → ℂ),
      (∀ t, ∫ ω, z t ω ∂μ = 0) ∧
      (∀ t s, ⟪z s, z t⟫_ℂ = c (t - s)) ∧
      Summable (fun h : ℤ ↦ ‖c h‖) ∧
      (∀ t, ‖y t - z t‖ ^ 2 < δ) ∧
      (∀ v : Lp ℂ 2 μ, (∀ r : ℤ, ⟪v, y r⟫_ℂ = 0) → ∀ t : ℤ, ⟪v, z t⟫_ℂ = 0) ∧
      (((∀ θ, lam (-θ) = lam θ) ∧ (∀ t : ℤ, star (y t) = y t)) →
        ∀ t : ℤ, star (z t) = z t) := by
  obtain ⟨P, η, hη, hP_smooth, hP_per, hP_nn, hP_le, hP_zero, -, hint_err, hP_even⟩ :=
    exists_periodic_c2_lower_envelope hlam_cont hlam_per hlam_nn hδ
  let w : ℝ → ℝ := fun θ ↦ if lam θ ≤ η / 2 then 0 else Real.sqrt (P θ / lam θ)
  have hw_cont : Continuous w := by
    let U₁ : Set ℝ := lam ⁻¹' Set.Iio (η / 2)
    let U₂ : Set ℝ := lam ⁻¹' Set.Ioi (η / 4)
    have hU₁ : IsOpen U₁ := isOpen_Iio.preimage hlam_cont
    have hU₂ : IsOpen U₂ := isOpen_Ioi.preimage hlam_cont
    have hcov : U₁ ∪ U₂ = Set.univ := Set.eq_univ_iff_forall.mpr fun θ ↦ by
      rcases lt_or_ge (lam θ) (η / 2) with h | h
      · exact Or.inl h
      · exact Or.inr (show η / 4 < lam θ by linarith [hη])
    have hc1 : ContinuousOn w U₁ := continuousOn_const.congr fun θ hθ ↦ by
      dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (LT.lt.le hθ) h]
    have hc2 : ContinuousOn w U₂ := by
      have heq : Set.EqOn w (fun θ ↦ Real.sqrt (P θ / lam θ)) U₂ := fun θ hθ ↦ by
        dsimp only [w]; split_ifs with hle
        · rw [hP_zero θ hle, zero_div, Real.sqrt_zero]
        · rfl
      refine ContinuousOn.congr ?_ heq
      exact ContinuousOn.sqrt (hP_smooth.continuous.continuousOn.div hlam_cont.continuousOn
        fun θ hθ ↦ ne_of_gt (by change η / 4 < lam θ at hθ; linarith [hη]))
    exact continuousOn_univ.mp (hcov ▸ hc1.union_of_isOpen hc2 hU₁ hU₂)
  have hw_per : Function.Periodic w (2 * Real.pi) := fun θ ↦ by
    dsimp only [w]; rw [hlam_per θ, hP_per θ]
  have hw_bd (θ : ℝ) : 0 ≤ w θ ∧ w θ ≤ 1 := by
    dsimp only [w]; split_ifs with hle
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨Real.sqrt_nonneg _,
        Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr (hP_le θ))⟩
  have hw_sq_lam (θ : ℝ) : w θ ^ 2 * lam θ = P θ := by
    dsimp only [w]; split_ifs with hle
    · rw [sq, zero_mul, zero_mul, hP_zero θ hle]
    · have hlam_pos : 0 < lam θ := by linarith
      rw [Real.sq_sqrt (div_nonneg (hP_nn θ) hlam_pos.le), div_mul_cancel₀ _ hlam_pos.ne']
  have hw_err (θ : ℝ) : (1 - w θ) ^ 2 * lam θ ≤ lam θ - P θ := by
    have ⟨hw0, hw1⟩ := hw_bd θ
    have hsq : (1 - w θ) ^ 2 ≤ 1 - w θ ^ 2 := by nlinarith
    calc (1 - w θ) ^ 2 * lam θ ≤ (1 - w θ ^ 2) * lam θ :=
          mul_le_mul_of_nonneg_right hsq (hlam_nn θ)
      _ = lam θ - P θ := by rw [sub_mul, one_mul, hw_sq_lam θ]
  have htrig (k : ℕ) := exists_uniform_trigPoly_approx_periodic hw_cont hw_per
    (by positivity : 0 < 1 / ((k : ℝ) + 1))
  choose s a ha_real hT_unif using htrig
  let T (k : ℕ) (θ : ℝ) : ℂ :=
    ∑ j ∈ s k, a k j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)
  let S (k : ℕ) (t : ℤ) : Lp ℂ 2 μ := ∑ j ∈ s k, a k j • y (t + j)
  have hL_lam : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, lam θ :=
    intervalIntegral.integral_nonneg neg_pi_le_pi_isf fun θ _ ↦ hlam_nn θ
  let I_lam : ℝ := (∫ θ in (-Real.pi)..Real.pi, lam θ) + 1
  have hI_lam_pos : 0 < I_lam := by dsimp [I_lam]; linarith
  have hS_norm_sq (k₁ k₂ : ℕ) (t : ℤ) :
      ‖S k₁ t - S k₂ t‖ ^ 2 = ∫ θ in (-Real.pi)..Real.pi, ‖T k₁ θ - T k₂ θ‖ ^ 2 * lam θ := by
    let u := s k₁ ∪ s k₂
    let d₁ (j : ℤ) : ℂ := if j ∈ s k₁ then a k₁ j else 0
    let d₂ (j : ℤ) : ℂ := if j ∈ s k₂ then a k₂ j else 0
    have hSd : S k₁ t - S k₂ t = ∑ j ∈ u, (d₁ j - d₂ j) • y (t + j) := by
      have h1 : S k₁ t = ∑ j ∈ u, d₁ j • y (t + j) := by
        calc S k₁ t = ∑ j ∈ s k₁, a k₁ j • y (t + j) := rfl
          _ = ∑ j ∈ s k₁, d₁ j • y (t + j) := Finset.sum_congr rfl fun j hj ↦ by
                dsimp only [d₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          _ = ∑ j ∈ u, d₁ j • y (t + j) :=
                Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by
                  dsimp only [d₁]; simp [hj]
      have h2 : S k₂ t = ∑ j ∈ u, d₂ j • y (t + j) := by
        calc S k₂ t = ∑ j ∈ s k₂, a k₂ j • y (t + j) := rfl
          _ = ∑ j ∈ s k₂, d₂ j • y (t + j) := Finset.sum_congr rfl fun j hj ↦ by
                dsimp only [d₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          _ = ∑ j ∈ u, d₂ j • y (t + j) :=
                Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
                  dsimp only [d₂]; simp [hj]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    have hTd (θ : ℝ) : T k₁ θ - T k₂ θ =
        ∑ j ∈ u, (d₁ j - d₂ j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
      have h1 : T k₁ θ = ∑ j ∈ u, d₁ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
        calc T k₁ θ = ∑ j ∈ s k₁, a k₁ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := rfl
          _ = ∑ j ∈ s k₁, d₁ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
                Finset.sum_congr rfl fun j hj ↦ by
                  dsimp only [d₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          _ = ∑ j ∈ u, d₁ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
                Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by
                  dsimp only [d₁]; simp [hj]
      have h2 : T k₂ θ = ∑ j ∈ u, d₂ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
        calc T k₂ θ = ∑ j ∈ s k₂, a k₂ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := rfl
          _ = ∑ j ∈ s k₂, d₂ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
                Finset.sum_congr rfl fun j hj ↦ by
                  dsimp only [d₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          _ = ∑ j ∈ u, d₂ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
                Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
                  dsimp only [d₂]; simp [hj]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
    have hin := intervalIntegral_trig_cov_sq hlam_cont hy_cov u u (fun j ↦ d₁ j - d₂ j)
      (fun j ↦ d₁ j - d₂ j) t t
    rw [← hSd] at hin
    have hre := congrArg Complex.re hin
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hre
    rw [hre]
    have hcf : Continuous fun θ : ℝ ↦
        ∑ j ∈ u, (d₁ j - d₂ j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
      continuous_finsetSum u fun _ _ ↦
        continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
    have hint_c : IntervalIntegrable (fun θ : ℝ ↦
        ((∑ j ∈ u, (d₁ j - d₂ j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) *
          star (∑ j ∈ u, (d₁ j - d₂ j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp (((t - t : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * (lam θ : ℂ))
        volume (-Real.pi) Real.pi :=
      (((hcf.mul (continuous_star.comp hcf)).mul
        (Complex.continuous_exp.comp (by fun_prop))).mul
        (Complex.continuous_ofReal.comp hlam_cont)).intervalIntegrable _ _
    have hc := (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
    simp only [Complex.reCLM_apply] at hc
    rw [hc]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [← hTd θ, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hS_cauchy (t : ℤ) : CauchySeq (fun k ↦ S k t) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.sqrt I_lam / ε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hpt (θ : ℝ) : ‖T m θ - T n θ‖ ^ 2 * lam θ ≤
        (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) ^ 2 * lam θ := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hlam_nn θ)
      calc ‖T m θ - T n θ‖ = ‖(w θ - T n θ) - (w θ - T m θ)‖ := by congr 1; ring
        _ ≤ ‖(w θ : ℂ) - T n θ‖ + ‖(w θ : ℂ) - T m θ‖ := norm_sub_le _ _
        _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by linarith [hT_unif m θ, hT_unif n θ]
    have hint_l : IntervalIntegrable (fun θ ↦ ‖T m θ - T n θ‖ ^ 2 * lam θ)
        volume (-Real.pi) Real.pi :=
      (((continuous_finsetSum (s m) fun _ _ ↦ continuous_const.mul (Complex.continuous_exp.comp
        (by fun_prop))).sub (continuous_finsetSum (s n) fun _ _ ↦ continuous_const.mul
        (Complex.continuous_exp.comp (by fun_prop)))).norm.pow 2 |>.mul
        hlam_cont).intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on neg_pi_le_pi_isf hint_l
      (hlam_cont.intervalIntegrable _ _ |>.const_mul _) fun θ _ ↦ hpt θ
    rw [intervalIntegral.integral_const_mul, ← hS_norm_sq m n t] at hle
    have hsq_le :
        dist (S m t) (S n t) ^ 2 ≤ (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) ^ 2 * I_lam := by
      rw [dist_eq_norm]
      exact hle.trans (mul_le_mul_of_nonneg_left (by dsimp [I_lam]; linarith) (sq_nonneg _))
    have hdist_le :
        dist (S m t) (S n t) ≤ (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) * Real.sqrt I_lam := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt hI_lam_pos.le]; exact hsq_le
    have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le hK_pos (by exact_mod_cast Nat.succ_le_succ hm)
    have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le hK_pos (by exact_mod_cast Nat.succ_le_succ hn)
    have hlt_eps : (2 / ((K : ℝ) + 1)) * Real.sqrt I_lam < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK_pos]
      have hK_lt : 2 * Real.sqrt I_lam / ε < (K : ℝ) + 1 := hK.trans (by linarith)
      exact ((div_lt_iff₀ hε).mp hK_lt).trans_eq (mul_comm _ _)
    have hsum_le : 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) :=
      (add_le_add hm_le hn_le).trans_eq (by ring)
    exact hdist_le.trans_lt ((mul_le_mul_of_nonneg_right hsum_le
      (Real.sqrt_nonneg _)).trans_lt hlt_eps)
  let z : ℤ → Lp ℂ 2 μ := fun t ↦ limUnder atTop (fun k ↦ S k t)
  have hz_lim (t : ℤ) : Tendsto (fun k ↦ S k t) atTop (nhds (z t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hS_cauchy t))
  let c : ℤ → ℂ := fun h ↦
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) * (P θ : ℂ)
  refine ⟨z, c, fun t ↦ ?_, fun t' s' ↦ ?_, ?_, fun t ↦ ?_, fun v hv t ↦ ?_, ?_⟩
  · have hS_int (k : ℕ) : ∫ ω, S k t ω ∂μ = 0 := by
      have hm_coe : (⇑(S k t)) =ᵐ[μ] fun ω ↦ ∑ j ∈ s k, a k j * y (t + j) ω := by
        have hp := Lp.coeFn_finsetSum (s k) (fun j ↦ a k j • y (t + j))
        have hsm (j : ℤ) : (⇑(a k j • y (t + j))) =ᵐ[μ] fun ω ↦ a k j * y (t + j) ω :=
          (Lp.coeFn_smul (a k j) (y (t + j))).mono fun ω h ↦ by simpa [smul_eq_mul] using h
        filter_upwards [hp, (ae_ball_iff (Finset.countable_toSet (s k))).mpr fun j _ ↦ hsm j] with
          ω h1 h2
        rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl h2
      rw [integral_congr_ae hm_coe, integral_finsetSum _ fun j _ ↦
        ((Lp.memLp (y (t + j))).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hy_mean, mul_zero]
    have hmean_tendsto : Tendsto (fun k ↦ ∫ ω, S k t ω ∂μ) atTop (nhds (∫ ω, z t ω ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
        simpa using (tendsto_const_nhds (x := Real.sqrt (μ.real Set.univ))).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp (hz_lim t)))
      rw [← integral_sub ((Lp.memLp (S k t)).integrable one_le_two)
        ((Lp.memLp (z t)).integrable one_le_two)]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := μ)
        (memLp_const (1 : ℝ)) ((Lp.memLp (S k t - z t)).norm)
      simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at hcs
      have heq : (∫ ω, ‖S k t ω - z t ω‖ ∂μ) = ∫ ω, ‖(S k t - z t) ω‖ ∂μ :=
        integral_congr_ae ((Lp.coeFn_sub (S k t) (z t)).mono fun ω h ↦ by
          dsimp only; rw [h, Pi.sub_apply])
      have hsq_eq : (∫ ω, ‖(S k t - z t) ω‖ ^ 2 ∂μ) = ‖S k t - z t‖ ^ 2 :=
        MeasureTheory.Lp.integral_norm_sq_eq_norm_sq _
      rw [hsq_eq] at hcs
      rw [heq, ← Real.sqrt_sq (norm_nonneg (S k t - z t)),
        ← Real.sqrt_mul MeasureTheory.measureReal_nonneg]
      exact Real.le_sqrt_of_sq_le hcs
    exact tendsto_nhds_unique hmean_tendsto (tendsto_const_nhds.congr fun k ↦ (hS_int k).symm)
  · have hLHS := Filter.Tendsto.inner (𝕜 := ℂ) (hz_lim s') (hz_lim t')
    have hRHS_val (k : ℕ) : ⟪S k s', S k t'⟫_ℂ = ∫ θ in (-Real.pi)..Real.pi,
        (T k θ * star (T k θ) * Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
          (lam θ : ℂ) :=
      intervalIntegral_trig_cov_sq hlam_cont hy_cov (s k) (s k) (a k) (a k) t' s'
    have hRHS_lim : Tendsto (fun k ↦ ∫ θ in (-Real.pi)..Real.pi,
        (T k θ * star (T k θ) * Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
          (lam θ : ℂ)) atTop (nhds (c (t' - s'))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd (k : ℕ) (θ : ℝ) : ‖(T k θ * star (T k θ) *
            Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * (lam θ : ℂ) -
            Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (P θ : ℂ)‖ ≤
          (2 + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) * lam θ := by
        have hT_le : ‖T k θ‖ ≤ 1 + 1 / ((k : ℝ) + 1) := by
          have hw1 : ‖(w θ : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (hw_bd θ).1]; exact (hw_bd θ).2
          calc ‖T k θ‖ = ‖(w θ : ℂ) - ((w θ : ℂ) - T k θ)‖ := by congr 1; ring
            _ ≤ ‖(w θ : ℂ)‖ + ‖(w θ : ℂ) - T k θ‖ := norm_sub_le _ _
            _ ≤ 1 + 1 / ((k : ℝ) + 1) := add_le_add hw1 (hT_unif k θ).le
        have hsq_diff : ‖T k θ * star (T k θ) - ((w θ : ℝ) ^ 2 : ℂ)‖ ≤
            (2 + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) := by
          have hw2 : ((w θ : ℝ) ^ 2 : ℂ) = (w θ : ℂ) * star (w θ : ℂ) := by
            simp [sq]
          have hid : T k θ * star (T k θ) - ((w θ : ℝ) ^ 2 : ℂ) =
              T k θ * star (T k θ - (w θ : ℂ)) + (T k θ - (w θ : ℂ)) * star (w θ : ℂ) := by
            rw [hw2, star_sub, mul_sub, sub_mul]; ring
          rw [hid]
          calc ‖T k θ * star (T k θ - (w θ : ℂ)) + (T k θ - (w θ : ℂ)) * star (w θ : ℂ)‖
              ≤ ‖T k θ‖ * ‖star (T k θ - (w θ : ℂ))‖ +
                  ‖T k θ - (w θ : ℂ)‖ * ‖star (w θ : ℂ)‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
            _ ≤ (1 + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) + (1 / ((k : ℝ) + 1)) * 1 := by
                rw [norm_star, norm_star, norm_sub_rev (T k θ), Complex.norm_real,
                  Real.norm_of_nonneg (hw_bd θ).1]
                exact add_le_add
                  (mul_le_mul hT_le (hT_unif k θ).le (norm_nonneg _) (by positivity))
                  (mul_le_mul (hT_unif k θ).le (hw_bd θ).2 (hw_bd θ).1 (by positivity))
            _ = (2 + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) := by ring
        have hP_eq : Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (P θ : ℂ) =
            ((w θ : ℝ) ^ 2 : ℂ) * Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
              (lam θ : ℂ) := by
          rw [← hw_sq_lam θ, Complex.ofReal_mul]; push_cast; ring
        rw [hP_eq, show (T k θ * star (T k θ) * Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) *
              Complex.I)) * (lam θ : ℂ) -
            ((w θ : ℝ) ^ 2 : ℂ) * Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
              (lam θ : ℂ) =
            (T k θ * star (T k θ) - ((w θ : ℝ) ^ 2 : ℂ)) *
              Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam θ : ℂ) by ring]
        rw [norm_mul, norm_mul,
          show ‖Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 by
            rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im],
          mul_one, Complex.norm_real, Real.norm_of_nonneg (hlam_nn θ)]
        exact mul_le_mul_of_nonneg_right hsq_diff (hlam_nn θ)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
        have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1))) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using ((((tendsto_const_nhds (x := (2 : ℝ))).add h0).mul h0).mul_const
          (∫ θ in (-Real.pi)..Real.pi, lam θ)))
      have hTc : Continuous (T k) := continuous_finsetSum (s k) fun _ _ ↦
        continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
      have hi1 : IntervalIntegrable (fun θ : ℝ ↦
          (T k θ * star (T k θ) * Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
            (lam θ : ℂ)) volume (-Real.pi) Real.pi :=
        (((hTc.mul (continuous_star.comp hTc)).mul
          (Complex.continuous_exp.comp (by fun_prop))).mul
          (Complex.continuous_ofReal.comp hlam_cont)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ : ℝ ↦
          Complex.exp (((t' - s' : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (P θ : ℂ))
          volume (-Real.pi) Real.pi :=
        ((Complex.continuous_exp.comp (by fun_prop)).mul
          (Complex.continuous_ofReal.comp hP_smooth.continuous)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine (intervalIntegral.norm_integral_le_integral_norm neg_pi_le_pi_isf).trans ?_
      have hin := intervalIntegral.integral_mono_on neg_pi_le_pi_isf (hi1.sub hi2).norm
        ((hlam_cont.intervalIntegrable _ _).const_mul
          ((2 + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)))) fun θ _ ↦ hbd k θ
      rw [intervalIntegral.integral_const_mul] at hin
      simpa only [one_div] using hin
    exact tendsto_nhds_unique hLHS (hRHS_lim.congr fun k ↦ (hRHS_val k).symm)
  · exact summable_integral_exp_mul_of_smooth_periodic hP_smooth hP_per
  · have hlim_sq : Tendsto (fun k ↦ ‖y t - S k t‖ ^ 2) atTop (nhds (‖y t - z t‖ ^ 2)) :=
      (((tendsto_const_nhds (x := y t)).sub (hz_lim t)).norm.pow 2)
    have hnorm_S (k : ℕ) :
        ‖y t - S k t‖ ^ 2 = ∫ θ in (-Real.pi)..Real.pi, ‖(1 : ℂ) - T k θ‖ ^ 2 * lam θ := by
      let u := insert 0 (s k)
      have hu0 : (0 : ℤ) ∈ u := Finset.mem_insert_self 0 (s k)
      let e0 : ℤ → ℂ := fun j ↦ if j = 0 then 1 else 0
      let a' : ℤ → ℂ := fun j ↦ if j ∈ s k then a k j else 0
      have hy0 : y t = ∑ j ∈ u, e0 j • y (t + j) := by
        have hs : ∑ j ∈ u, e0 j • y (t + j) = ∑ j ∈ u, if j = 0 then y t else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [e0]; split_ifs with hj
            · subst hj; rw [add_zero, one_smul]
            · rw [zero_smul]
        rw [hs, Finset.sum_ite_eq' u 0]; simp only [hu0, ↓reduceIte]
      have hS' : S k t = ∑ j ∈ u, a' j • y (t + j) := by
        calc S k t = ∑ j ∈ s k, a k j • y (t + j) := rfl
          _ = ∑ j ∈ s k, a' j • y (t + j) := Finset.sum_congr rfl fun j hj ↦ by
                dsimp only [a']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          _ = ∑ j ∈ u, a' j • y (t + j) :=
                Finset.sum_subset (Finset.subset_insert _ _) fun j _ hj ↦ by
                  dsimp only [a']; simp [hj]
      have hsub : y t - S k t = ∑ j ∈ u, (e0 j - a' j) • y (t + j) := by
        rw [hy0, hS', ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
      have hTsub (θ : ℝ) : (1 : ℂ) - T k θ =
          ∑ j ∈ u, (e0 j - a' j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
        have h1 : (1 : ℂ) = ∑ j ∈ u, e0 j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
          have hs : ∑ j ∈ u, e0 j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) =
              ∑ j ∈ u, if j = 0 then (1 : ℂ) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [e0]; split_ifs with hj
              · subst hj; simp
              · simp
          rw [hs, Finset.sum_ite_eq' u 0]; simp only [hu0, ↓reduceIte]
        have h2 : T k θ = ∑ j ∈ u, a' j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
          calc T k θ = ∑ j ∈ s k, a k j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := rfl
            _ = ∑ j ∈ s k, a' j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
                  Finset.sum_congr rfl fun j hj ↦ by
                    dsimp only [a']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
            _ = ∑ j ∈ u, a' j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
                  Finset.sum_subset (Finset.subset_insert _ _) fun j _ hj ↦ by
                    dsimp only [a']; simp [hj]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
      have hin := intervalIntegral_trig_cov_sq hlam_cont hy_cov u u (fun j ↦ e0 j - a' j)
        (fun j ↦ e0 j - a' j) t t
      rw [← hsub] at hin
      have hre := congrArg Complex.re hin
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hre
      rw [hre]
      have hcf : Continuous fun θ : ℝ ↦
          ∑ j ∈ u, (e0 j - a' j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
        continuous_finsetSum u fun _ _ ↦
          continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
      have hint_c : IntervalIntegrable (fun θ : ℝ ↦
          ((∑ j ∈ u, (e0 j - a' j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) *
            star (∑ j ∈ u, (e0 j - a' j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) *
            Complex.exp (((t - t : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * (lam θ : ℂ))
          volume (-Real.pi) Real.pi :=
        (((hcf.mul (continuous_star.comp hcf)).mul
          (Complex.continuous_exp.comp (by fun_prop))).mul
          (Complex.continuous_ofReal.comp hlam_cont)).intervalIntegrable _ _
      have hc := (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
      simp only [Complex.reCLM_apply] at hc
      rw [hc]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [← hTsub θ, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hRHS_lim : Tendsto (fun k ↦ ∫ θ in (-Real.pi)..Real.pi, ‖(1 : ℂ) - T k θ‖ ^ 2 * lam θ)
        atTop (nhds (∫ θ in (-Real.pi)..Real.pi, (1 - w θ) ^ 2 * lam θ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
        have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using ((((tendsto_const_nhds (x := (2 : ℝ))).add h0).mul h0).mul_const
          (∫ θ in (-Real.pi)..Real.pi, lam θ)))
      have hi1 : IntervalIntegrable (fun θ : ℝ ↦ ‖(1 : ℂ) - T k θ‖ ^ 2 * lam θ)
          volume (-Real.pi) Real.pi :=
        (((continuous_const.sub (continuous_finsetSum (s k) fun _ _ ↦ continuous_const.mul
          (Complex.continuous_exp.comp (by fun_prop)))).norm.pow 2).mul
          hlam_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (1 - w θ) ^ 2 * lam θ)
          volume (-Real.pi) Real.pi :=
        (((continuous_const.sub hw_cont).pow 2).mul hlam_cont).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine (intervalIntegral.norm_integral_le_integral_norm neg_pi_le_pi_isf).trans ?_
      have hin := intervalIntegral.integral_mono_on neg_pi_le_pi_isf (hi1.sub hi2).norm
        ((hlam_cont.intervalIntegrable _ _).const_mul
          ((2 + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)))) fun θ _ ↦ by
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hlam_nn θ)]
          refine mul_le_mul_of_nonneg_right ?_ (hlam_nn θ)
          have hw1 : |1 - w θ| ≤ 1 := by
            have ⟨hw0, hw_le⟩ := hw_bd θ; exact abs_le.mpr ⟨by linarith, by linarith⟩
          have h1T : ‖(1 : ℂ) - T k θ‖ ≤ 1 + 1 / ((k : ℝ) + 1) := by
            have h1w : ‖(1 : ℂ) - (w θ : ℂ)‖ ≤ 1 := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact hw1
            calc ‖(1 : ℂ) - T k θ‖ = ‖((1 : ℂ) - (w θ : ℂ)) + ((w θ : ℂ) - T k θ)‖ := by
                  congr 1; ring
              _ ≤ ‖(1 : ℂ) - (w θ : ℂ)‖ + ‖(w θ : ℂ) - T k θ‖ := norm_add_le _ _
              _ ≤ 1 + 1 / ((k : ℝ) + 1) := add_le_add h1w (hT_unif k θ).le
          let b : ℝ := |1 - w θ|
          have hdiff : |‖(1 : ℂ) - T k θ‖ - b| ≤ 1 / ((k : ℝ) + 1) := by
            have heq : b = ‖(1 : ℂ) - (w θ : ℂ)‖ := by
              dsimp only [b]
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rw [heq]
            exact (abs_norm_sub_norm_le ((1 : ℂ) - T k θ) ((1 : ℂ) - (w θ : ℂ))).trans
              (by simpa [sub_sub_sub_cancel_left] using (hT_unif k θ).le)
          rw [show (1 - w θ) ^ 2 = b ^ 2 by dsimp only [b]; rw [sq_abs],
            show ‖(1 : ℂ) - T k θ‖ ^ 2 - b ^ 2 =
              (‖(1 : ℂ) - T k θ‖ + b) * (‖(1 : ℂ) - T k θ‖ - b) by ring,
            abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))]
          have hsum_bd : ‖(1 : ℂ) - T k θ‖ + b ≤ 2 + 1 / ((k : ℝ) + 1) := by
            dsimp only [b]; linarith
          exact mul_le_mul hsum_bd hdiff (abs_nonneg _) (by positivity)
      rw [intervalIntegral.integral_const_mul] at hin
      simpa only [one_div] using hin
    have hval := tendsto_nhds_unique hlim_sq (hRHS_lim.congr fun k ↦ (hnorm_S k).symm)
    have hint_err' : (∫ θ in (-Real.pi)..Real.pi, (1 - w θ) ^ 2 * lam θ) ≤
        ∫ θ in (-Real.pi)..Real.pi, (lam θ - P θ) :=
      intervalIntegral.integral_mono_on neg_pi_le_pi_isf
        ((((continuous_const.sub hw_cont).pow 2).mul hlam_cont).intervalIntegrable _ _)
        (hlam_cont.sub hP_smooth.continuous |>.intervalIntegrable _ _) fun θ _ ↦ hw_err θ
    linarith
  · have hlim := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v)) (hz_lim t)
    have h0 (k : ℕ) : ⟪v, S k t⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_right, hv (t + j), mul_zero]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (h0 k).symm)
  · rintro ⟨heven, hreal⟩ t
    have hw_even : ∀ θ, w (-θ) = w θ := fun θ ↦ by
      dsimp only [w]; rw [heven θ, hP_even heven θ]
    have har (k : ℕ) (j : ℤ) : star (a k j) = a k j := ha_real k hw_even j
    have hS_star (k : ℕ) : star (S k t) = S k t := by
      simp only [S, star_sum, star_smul, har, hreal]
    have hstar_lim : Tendsto (fun k ↦ star (S k t)) atTop (nhds (star (z t))) :=
      continuous_star.continuousAt.tendsto.comp (hz_lim t)
    exact tendsto_nhds_unique (hstar_lim.congr fun k ↦ hS_star k) (hz_lim t)

/-- Joint $M$-component filtered score system satisfying all score requirements of
`NeuralFieldProcess` (`mean_zero`, `uncorrelated`, `cov_eq`, `summable_hsNorm`), approximating
an orthogonal continuous-spectrum score array within $\delta$ in mean square and preserving
real-valuedness under `Remark 1`. -/
theorem exists_filtered_scores_system {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (M : ℕ) {lam : ℕ → ℝ → ℝ}
    (hlam_cont : ∀ m < M, Continuous (lam m))
    (hlam_per : ∀ m < M, Function.Periodic (lam m) (2 * Real.pi))
    (hlam_nn : ∀ m < M, ∀ θ, 0 ≤ lam m θ)
    {y : ℕ → ℤ → Lp ℂ 2 μ}
    (hy_mean : ∀ m < M, ∀ t : ℤ, ∫ ω, y m t ω ∂μ = 0)
    (hy_cov : ∀ m < M, ∀ m' < M, ∀ t s : ℤ, ⟪y m' s, y m t⟫_ℂ =
      if m = m' then ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (lam m θ : ℂ)
      else 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ξ : Fin M → ℤ → Ω → ℂ) (covDiag : Fin M → ℤ → ℂ),
      (∀ m t, MemLp (ξ m t) 2 μ) ∧
      (∀ m t, ∫ ω, ξ m t ω ∂μ = 0) ∧
      (∀ {m m' : Fin M}, m ≠ m' → ∀ t s : ℤ, ∫ ω, ξ m t ω * star (ξ m' s ω) ∂μ = 0) ∧
      (∀ m t h, ∫ ω, ξ m (t + h) ω * star (ξ m t ω) ∂μ = covDiag m h) ∧
      Summable (fun h : ℤ ↦ √(∑ m : Fin M, ‖covDiag m h‖ ^ 2)) ∧
      (∀ m : Fin M, ∀ t : ℤ, ∫ ω, ‖y m.1 t ω - ξ m t ω‖ ^ 2 ∂μ < δ) ∧
      (((∀ m < M, ∀ θ, lam m (-θ) = lam m θ) ∧
        (∀ m < M, ∀ t : ℤ, ∀ᵐ ω ∂μ, star (y m t ω) = y m t ω)) →
        ∀ m t ω, star (ξ m t ω) = ξ m t ω) := by
  have hy_mode (m : Fin M) := exists_filtered_score_mode (hlam_cont m.1 m.2) (hlam_per m.1 m.2)
    (hlam_nn m.1 m.2) (hy_mean m.1 m.2)
    (fun t s ↦ (hy_cov m.1 m.2 m.1 m.2 t s).trans (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)) hδ
  choose z c hz_mean hz_cov hz_sum hz_err hz_perp hz_real using hy_mode
  by_cases hreal_cond : (∀ m < M, ∀ θ, lam m (-θ) = lam m θ) ∧
      (∀ m < M, ∀ t : ℤ, ∀ᵐ ω ∂μ, star (y m t ω) = y m t ω)
  · have hy_star (m : Fin M) (t : ℤ) : star (y m.1 t) = y m.1 t := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_star (y m.1 t), hreal_cond.2 m.1 m.2 t] with ω h1 h2
      rw [h1, Pi.star_apply, h2]
    have hz_star_ae (m : Fin M) (t : ℤ) : ∀ᵐ ω ∂μ, star (z m t ω) = z m t ω := by
      have hz_lp := hz_real m ⟨hreal_cond.1 m.1 m.2, hy_star m⟩ t
      filter_upwards [Lp.coeFn_star (z m t)] with ω h1
      change (star ⇑(z m t)) ω = z m t ω
      rw [← h1, hz_lp]
    let ξ : Fin M → ℤ → Ω → ℂ := fun m t ω ↦ ((z m t ω).re : ℂ)
    have hξ_ae (m : Fin M) (t : ℤ) : ξ m t =ᵐ[μ] z m t :=
      (hz_star_ae m t).mono fun ω hω ↦ Complex.ext rfl (by
        have him := Complex.conj_eq_iff_im.mp hω
        rw [Complex.ofReal_im, him])
    have hξ_mem (m : Fin M) (t : ℤ) : MemLp (ξ m t) 2 μ :=
      (Lp.memLp (z m t)).ae_eq (hξ_ae m t).symm
    have hξ_unc {m m' : Fin M} (hmm' : m ≠ m') (t s : ℤ) :
        ∫ ω, ξ m t ω * star (ξ m' s ω) ∂μ = 0 := by
      have hae : (fun ω ↦ ξ m t ω * star (ξ m' s ω)) =ᵐ[μ]
          fun ω ↦ z m t ω * star (z m' s ω) := by
        filter_upwards [hξ_ae m t, hξ_ae m' s] with ω h1 h2
        rw [h1, h2]
      rw [integral_congr_ae hae]
      have h1 : ∀ r : ℤ, ⟪y m'.1 r, z m t⟫_ℂ = 0 := fun r ↦ hz_perp m (y m'.1 r) (fun s' ↦ by
        rw [hy_cov m.1 m.2 m'.1 m'.2 s' r,
          ite_eq_right_iff.mpr fun h ↦ (hmm' (Fin.ext h)).elim]) t
      have h2 : ⟪z m t, z m' s⟫_ℂ = 0 := hz_perp m' (z m t) (fun r ↦ by
        rw [← inner_conj_symm, h1 r, map_zero]) s
      have hin : ∫ ω, z m t ω * star (z m' s ω) ∂μ = ⟪z m' s, z m t⟫_ℂ := by
        rw [L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [RCLike.inner_apply, RCLike.star_def])
      rw [hin, ← inner_conj_symm, h2, map_zero]
    have hξ_cov (m : Fin M) (t h : ℤ) : ∫ ω, ξ m (t + h) ω * star (ξ m t ω) ∂μ = c m h := by
      have hae : (fun ω ↦ ξ m (t + h) ω * star (ξ m t ω)) =ᵐ[μ]
          fun ω ↦ z m (t + h) ω * star (z m t ω) := by
        filter_upwards [hξ_ae m (t + h), hξ_ae m t] with ω h1 h2
        rw [h1, h2]
      rw [integral_congr_ae hae]
      have hin : ∫ ω, z m (t + h) ω * star (z m t ω) ∂μ = ⟪z m t, z m (t + h)⟫_ℂ := by
        rw [L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [RCLike.inner_apply, RCLike.star_def])
      rw [hin, hz_cov m (t + h) t, add_sub_cancel_left]
    refine ⟨ξ, c, hξ_mem, fun m t ↦ (integral_congr_ae (hξ_ae m t)).trans (hz_mean m t),
      hξ_unc, hξ_cov, (NeuralFieldProcess.summable_hsNorm_iff_forall M c).mpr hz_sum,
      fun m t ↦ ?_, fun _ _ _ _ ↦ by simp [ξ]⟩
    have hsq : ∫ ω, ‖y m.1 t ω - ξ m t ω‖ ^ 2 ∂μ = ∫ ω, ‖(y m.1 t - z m t) ω‖ ^ 2 ∂μ :=
      integral_congr_ae (by
        filter_upwards [hξ_ae m t, Lp.coeFn_sub (y m.1 t) (z m t)] with ω h1 h2
        rw [h1, h2, Pi.sub_apply])
    rw [hsq, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    exact hz_err m t
  · let ξ : Fin M → ℤ → Ω → ℂ := fun m t ω ↦ z m t ω
    have hξ_unc {m m' : Fin M} (hmm' : m ≠ m') (t s : ℤ) :
        ∫ ω, ξ m t ω * star (ξ m' s ω) ∂μ = 0 := by
      have h1 : ∀ r : ℤ, ⟪y m'.1 r, z m t⟫_ℂ = 0 := fun r ↦ hz_perp m (y m'.1 r) (fun s' ↦ by
        rw [hy_cov m.1 m.2 m'.1 m'.2 s' r,
          ite_eq_right_iff.mpr fun h ↦ (hmm' (Fin.ext h)).elim]) t
      have h2 : ⟪z m t, z m' s⟫_ℂ = 0 := hz_perp m' (z m t) (fun r ↦ by
        rw [← inner_conj_symm, h1 r, map_zero]) s
      have hin : ∫ ω, z m t ω * star (z m' s ω) ∂μ = ⟪z m' s, z m t⟫_ℂ := by
        rw [L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [RCLike.inner_apply, RCLike.star_def])
      rw [show (fun ω ↦ ξ m t ω * star (ξ m' s ω)) = fun ω ↦ z m t ω * star (z m' s ω) from rfl,
        hin, ← inner_conj_symm, h2, map_zero]
    have hξ_cov (m : Fin M) (t h : ℤ) : ∫ ω, ξ m (t + h) ω * star (ξ m t ω) ∂μ = c m h := by
      have hin : ∫ ω, z m (t + h) ω * star (z m t ω) ∂μ = ⟪z m t, z m (t + h)⟫_ℂ := by
        rw [L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [RCLike.inner_apply, RCLike.star_def])
      rw [show (fun ω ↦ ξ m (t + h) ω * star (ξ m t ω)) =
          fun ω ↦ z m (t + h) ω * star (z m t ω) from rfl,
        hin, hz_cov m (t + h) t, add_sub_cancel_left]
    refine ⟨ξ, c, fun m t ↦ Lp.memLp _, hz_mean, hξ_unc, hξ_cov,
      (NeuralFieldProcess.summable_hsNorm_iff_forall M c).mpr hz_sum, fun m t ↦ ?_,
      fun h ↦ absurd h hreal_cond⟩
    have hsq : ∫ ω, ‖y m.1 t ω - ξ m t ω‖ ^ 2 ∂μ = ∫ ω, ‖(y m.1 t - z m t) ω‖ ^ 2 ∂μ :=
      integral_congr_ae ((Lp.coeFn_sub (y m.1 t) (z m t)).mono fun ω h ↦ by
        dsimp only [ξ]; rw [h, Pi.sub_apply])
    rw [hsq, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]; exact hz_err m t

end Papers.arxiv_2601_00284
