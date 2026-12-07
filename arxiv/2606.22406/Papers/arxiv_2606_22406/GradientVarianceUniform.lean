module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22406.Model

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2606_22406.Landscape
import Papers.arxiv_2606_22406.RotationalReduction
import Papers.arxiv_2606_22406.StochasticBounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Uniform-in-L Gradient Second-Moment Bound and Eq. (159) Refutation (Lemma 5)

Formalizes the sharp `L`-independent second-moment bound for Lemma 5 and refutes the false
`L`-independent max-norm claim Eq. (159) in the proof of Lemma 5 of Lan V. Truong,
*Asymptotic Signal Subspace Recovery in Softmax Attention Models* (`arXiv:2606.22406v2`).

## Main declarations

* `Papers.arxiv_2606_22406.IsTokenNoise.integral_norm_sq_empiricalGradient_le_uniform`:
  sharp `L`-independent Lemma 5 bound `𝔼[‖g(q, X)‖²] ≤ C(B, Θ) d⁴` for deterministic `‖q‖ ≤ 1`.
* `Papers.arxiv_2606_22406.IsTokenNoise.integral_norm_sq_empiricalGradient_le_of_indep`:
  sharp `L`-independent Lemma 5 bound `𝔼[‖g(q, X)‖²] ≤ C(B, Θ) d⁴` for measurable random `q`
  independent of `z` with `‖q‖ ≤ 1` a.s. (matching `q_k ∈ S^{d-1}` independent of `X_{k+1}`).
* `Papers.arxiv_2606_22406.counterexample_lemma5_max_noise_norm_pow_six_unbounded`:
  refutation of Eq. (159) (`AttentionLearningv6.tex:1128-1131`), proving that
  `𝔼[(max_{1 ≤ j ≤ L} ‖z_j‖)⁶]` grows past every constant `M : ℝ` as `L → ∞`.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 4.2 & Section 7.5 (Lemma 5, lines 246–251, 1077–1136; Eq. (159) at lines 1128–1131):
    `IsTokenNoise.integral_norm_sq_empiricalGradient_le_uniform`,
    `IsTokenNoise.integral_norm_sq_empiricalGradient_le_of_indep`,
    `counterexample_lemma5_max_noise_norm_pow_six_unbounded`.

## Formalization Notes

In `AttentionLearningv6.tex:1128-1131` (Eq. (159)), the proof of Lemma 5 bounds `‖g_k‖²` via
`max_{1 ≤ j ≤ L} ‖x_j‖⁶` and invokes `𝔼[max_{1 ≤ j ≤ L} ‖z_j‖⁶] ≤ C* d³` independently of `L`.
That intermediate bound is false (`counterexample_lemma5_max_noise_norm_pow_six_unbounded`).
However, Lemma 5's `L`-independent `O(d⁴)` statement holds whenever `‖q‖ ≤ 1` and `q` is
independent of `z`, proved here directly via weighted convexity, softmax shift bounds, and
AM–GM/Jensen over i.i.d. Gaussian coordinates.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2606_22406

section Lemma5Uniform

private lemma add_pow_six_le_local (a b : ℝ) :
    (a + b) ^ 6 ≤ 32 * (a ^ 6 + b ^ 6) := by
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h6a : ((a + b) ^ 2) ^ 3 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg _) h2 3
  have h3 : (a ^ 2 + b ^ 2) ^ 3 ≤ 4 * ((a ^ 2) ^ 3 + (b ^ 2) ^ 3) := by
    have hnonneg : 0 ≤ 3 * (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) ^ 2 := by positivity
    linarith [show 4 * ((a ^ 2) ^ 3 + (b ^ 2) ^ 3) - (a ^ 2 + b ^ 2) ^ 3 =
      3 * (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) ^ 2 by ring]
  calc (a + b) ^ 6 = ((a + b) ^ 2) ^ 3 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 := h6a
    _ = 8 * (a ^ 2 + b ^ 2) ^ 3 := by ring
    _ ≤ 8 * (4 * ((a ^ 2) ^ 3 + (b ^ 2) ^ 3)) := by linarith
    _ = 32 * (a ^ 6 + b ^ 6) := by ring

private lemma norm_tokenMatrix_pow_six_le_local {d L : ℕ} {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) {θ Θ : ℝ} (hθ : |θ| ≤ Θ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    (z : Fin L → EuclideanSpace ℝ (Fin d)) (j : Fin L) :
    ‖tokenMatrix v θ ξ z j‖ ^ 6 ≤ 32 * (Θ ^ 6 + ‖z j‖ ^ 6) := by
  have hv_abs : |v j| ≤ 1 := by rcases hv j with hj | hj <;> simp [hj]
  have hΘ : 0 ≤ Θ := (abs_nonneg θ).trans hθ
  have hnorm : ‖tokenMatrix v θ ξ z j‖ ≤ Θ + ‖z j‖ := by
    rw [tokenMatrix_apply]
    calc ‖(v j * θ) • ξ + z j‖ ≤ ‖(v j * θ) • ξ‖ + ‖z j‖ := norm_add_le _ _
      _ = |v j| * |θ| * ‖ξ‖ + ‖z j‖ := by rw [norm_smul, Real.norm_eq_abs, abs_mul]
      _ ≤ 1 * Θ * 1 + ‖z j‖ := by gcongr
      _ = Θ + ‖z j‖ := by ring
  calc ‖tokenMatrix v θ ξ z j‖ ^ 6 ≤ (Θ + ‖z j‖) ^ 6 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 6
    _ ≤ 32 * (Θ ^ 6 + ‖z j‖ ^ 6) := add_pow_six_le_local Θ ‖z j‖

private lemma continuous_maxTokenNorm_local {d L : ℕ} [NeZero L] :
    Continuous (maxTokenNorm : (Fin L → EuclideanSpace ℝ (Fin d)) → ℝ) := by
  rw [show (maxTokenNorm : (Fin L → EuclideanSpace ℝ (Fin d)) → ℝ) =
      fun X ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖X j‖) from
    funext fun X ↦ maxTokenNorm_def X]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
    continuous_norm.comp (continuous_apply j)

private lemma norm_sq_empiricalGradient_le_weighted_sum_pow_six {d L : ℕ} [NeZero L]
    (β : ℝ) (q : EuclideanSpace ℝ (Fin d)) (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    ‖empiricalGradient β q X‖ ^ 2 ≤
      16 * β ^ 2 * ∑ i : Fin L, attentionWeight β q X i * ‖X i‖ ^ 6 := by
  let a : Fin L → ℝ := fun i ↦ attentionWeight β q X i
  let r : Fin L → ℝ := fun i ↦ ‖X i‖
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ attentionWeight_nonneg β q X i
  have ha_sum : ∑ i : Fin L, a i = 1 := sum_attentionWeight_eq_one β q X
  have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ norm_nonneg (X i)
  let M1 : ℝ := ∑ i : Fin L, a i * r i
  let M2 : ℝ := ∑ i : Fin L, a i * r i ^ 2
  let M3 : ℝ := ∑ i : Fin L, a i * r i ^ 3
  let M6 : ℝ := ∑ i : Fin L, a i * r i ^ 6
  have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (hr_nn i)
  have hf_le : ‖pooledOutput β q X‖ ≤ M1 := by
    rw [pooledOutput_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (ha_nn i)]
  have hM12 : M1 * M2 ≤ M3 := by
    have hdiff : 0 ≤ ∑ i : Fin L, ∑ j : Fin L,
        a i * a j * (r i - r j) * (r i ^ 2 - r j ^ 2) := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      have hsq : 0 ≤ (r i - r j) ^ 2 * (r i + r j) :=
        mul_nonneg (sq_nonneg _) (add_nonneg (hr_nn i) (hr_nn j))
      have hfac : a i * a j * (r i - r j) * (r i ^ 2 - r j ^ 2) =
          a i * a j * ((r i - r j) ^ 2 * (r i + r j)) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (ha_nn i) (ha_nn j)) hsq
    have hid : ∑ i : Fin L, ∑ j : Fin L, a i * a j * (r i - r j) * (r i ^ 2 - r j ^ 2) =
        2 * (∑ i : Fin L, a i) * M3 - 2 * M1 * M2 := by
      simp_rw [show ∀ i j : Fin L, a i * a j * (r i - r j) * (r i ^ 2 - r j ^ 2) =
          (a i * r i ^ 3) * a j + a i * (a j * r j ^ 3) -
            (a i * r i) * (a j * r j ^ 2) - (a i * r i ^ 2) * (a j * r j) from
        fun i j ↦ by ring]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      dsimp only [M1, M2, M3]
      ring
    rw [hid, ha_sum] at hdiff
    linarith
  have hM1_sq : M1 ^ 2 ≤ M2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (a i) * r i)
    have hL_eq : ∑ i : Fin L, Real.sqrt (a i) * (Real.sqrt (a i) * r i) = M1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (ha_nn i)]
    have hR1 : ∑ i : Fin L, (Real.sqrt (a i)) ^ 2 = 1 := by
      rw [← ha_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (ha_nn i)
    have hR2 : ∑ i : Fin L, (Real.sqrt (a i) * r i) ^ 2 = M2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (ha_nn i)]
    rw [hL_eq, hR1, hR2, one_mul] at hcs
    exact hcs
  have hM1_cube : M1 ^ 3 ≤ M3 := by
    calc M1 ^ 3 = M1 * M1 ^ 2 := by ring
      _ ≤ M1 * M2 := mul_le_mul_of_nonneg_left hM1_sq hM1_nn
      _ ≤ M3 := hM12
  have hg_le : ‖empiricalGradient β q X‖ ≤ 4 * |β| * M3 := by
    rw [empiricalGradient_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have hsum_le : ‖∑ i : Fin L, (a i * inner ℝ (X i) (pooledOutput β q X)) •
        (X i - pooledOutput β q X)‖ ≤ 2 * M3 := by
      calc ‖∑ i : Fin L, (a i * inner ℝ (X i) (pooledOutput β q X)) •
              (X i - pooledOutput β q X)‖
          ≤ ∑ i : Fin L, ‖(a i * inner ℝ (X i) (pooledOutput β q X)) •
              (X i - pooledOutput β q X)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin L, a i * (r i * M1) * (r i + M1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn i)]
            have h1 : |inner ℝ (X i) (pooledOutput β q X)| ≤ r i * M1 :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left hf_le (hr_nn i))
            have h2 : ‖X i - pooledOutput β q X‖ ≤ r i + M1 :=
              (norm_sub_le _ _).trans (add_le_add_right hf_le _)
            calc a i * |inner ℝ (X i) (pooledOutput β q X)| * ‖X i - pooledOutput β q X‖
                = a i * (|inner ℝ (X i) (pooledOutput β q X)| *
                    ‖X i - pooledOutput β q X‖) := mul_assoc _ _ _
              _ ≤ a i * (r i * M1 * (r i + M1)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hr_nn i) hM1_nn)) (ha_nn i)
              _ = a i * (r i * M1) * (r i + M1) := by ring
        _ = M1 * M2 + M1 ^ 2 * M1 := by
            simp_rw [show ∀ i : Fin L, a i * (r i * M1) * (r i + M1) =
                M1 * (a i * r i ^ 2) + M1 ^ 2 * (a i * r i) from fun i ↦ by ring,
              Finset.sum_add_distrib, ← Finset.mul_sum]
            rfl
        _ = M1 * M2 + M1 ^ 3 := by ring
        _ ≤ M3 + M3 := add_le_add hM12 hM1_cube
        _ = 2 * M3 := by ring
    calc 2 * |β| * ‖∑ i : Fin L, (a i * inner ℝ (X i) (pooledOutput β q X)) •
            (X i - pooledOutput β q X)‖
        ≤ 2 * |β| * (2 * M3) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 * |β| * M3 := by ring
  have hM3_sq : M3 ^ 2 ≤ M6 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (a i) * r i ^ 3)
    have hL_eq : ∑ i : Fin L, Real.sqrt (a i) * (Real.sqrt (a i) * r i ^ 3) = M3 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (ha_nn i)]
    have hR1 : ∑ i : Fin L, (Real.sqrt (a i)) ^ 2 = 1 := by
      rw [← ha_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (ha_nn i)
    have hR2 : ∑ i : Fin L, (Real.sqrt (a i) * r i ^ 3) ^ 2 = M6 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (ha_nn i), show (r i ^ 3) ^ 2 = r i ^ 6 by ring]
    rw [hL_eq, hR1, hR2, one_mul] at hcs
    exact hcs
  calc ‖empiricalGradient β q X‖ ^ 2 ≤ (4 * |β| * M3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hg_le 2
    _ = 16 * β ^ 2 * M3 ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
    _ ≤ 16 * β ^ 2 * M6 := mul_le_mul_of_nonneg_left hM3_sq (by positivity)

private lemma hasLaw_coord_matrix_prod_of_isTokenNoise {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    HasLaw (fun ω (p : Fin L × Fin d) ↦ z ω p.1 p.2)
      (Measure.pi fun _ : Fin L × Fin d ↦ gaussianReal 0 1) P := by
  have hmat : HasLaw (fun ω (i : Fin L) (c : Fin d) ↦ z ω i c)
      (Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P :=
    (hz.2.comp (fun _ (u : EuclideanSpace ℝ (Fin d)) (c : Fin d) ↦ u c) fun _ ↦
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable).hasLaw_pi fun i ↦
      (hz.1 i).2.hasLaw_pi (hz.1 i).1
  have hunc_meas : Measurable (Function.uncurry : (Fin L → Fin d → ℝ) → Fin L × Fin d → ℝ) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hmap_eq : (Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
      Function.uncurry = Measure.pi fun _ : Fin L × Fin d ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hunc_meas (MeasurableSet.univ_pi hs)]
    have hpre : Function.uncurry ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i : Fin L ↦ Set.univ.pi fun c : Fin d ↦ s (i, c) := by
      ext M; simp [Function.uncurry]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin L × Fin d ↦ gaussianReal 0 1 (s p))).symm
  refine ⟨hunc_meas.aemeasurable.comp_aemeasurable hmat.aemeasurable, ?_⟩
  rw [show (fun ω (p : Fin L × Fin d) ↦ z ω p.1 p.2) =
      Function.uncurry ∘ (fun ω i c ↦ z ω i c) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hunc_meas.aemeasurable hmat.aemeasurable,
    hmat.map_eq, hmap_eq]

private lemma integrable_exp_mul_gaussianReal_local (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (s * x)) (gaussianReal 0 1) := by
  simpa [mgf] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s

private lemma pow_six_le_exp_local (x : ℝ) :
    x ^ 6 ≤ 720 * (Real.exp x + Real.exp (-x)) := by
  have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 6
  have h2 : x ^ 6 ≤ 720 * Real.exp |x| := by
    have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    have hx6 : |x| ^ 6 = x ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hfac, hx6] at h1
    linarith
  have hexp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  exact h2.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))

private lemma integrable_pow_six_gaussianReal_local :
    Integrable (fun x : ℝ ↦ x ^ 6) (gaussianReal 0 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 6) (gaussianReal 0 1) :=
    (measurable_id.pow_const 6).aestronglyMeasurable
  refine ((integrable_exp_mul_gaussianReal_local 1).add
    (integrable_exp_mul_gaussianReal_local (-1))).const_mul (720 : ℝ) |>.mono'
    hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simpa [one_mul, neg_one_mul] using pow_six_le_exp_local x

private lemma integrable_exp_mul_pow_six_gaussianReal_local (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x) * x ^ 6) (gaussianReal 0 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x) * x ^ 6)
      (gaussianReal 0 1) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (measurable_id.pow_const 6)).aestronglyMeasurable
  refine ((integrable_exp_mul_gaussianReal_local (t + 1)).add
    (integrable_exp_mul_gaussianReal_local (t - 1))).const_mul (720 : ℝ) |>.mono'
    hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))]
  have e1 : Real.exp (t * x) * Real.exp x = Real.exp ((t + 1) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (t * x) * Real.exp (-x) = Real.exp ((t - 1) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (t * x) * x ^ 6
      ≤ Real.exp (t * x) * (720 * (Real.exp x + Real.exp (-x))) :=
        mul_le_mul_of_nonneg_left (pow_six_le_exp_local x) (Real.exp_nonneg _)
    _ = 720 * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) := by
        calc Real.exp (t * x) * (720 * (Real.exp x + Real.exp (-x)))
            = 720 * (Real.exp (t * x) * Real.exp x + Real.exp (t * x) * Real.exp (-x)) := by ring
          _ = 720 * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) := by rw [e1, e2]

private lemma integral_exp_mul_pow_six_gaussianReal_le {t B : ℝ} (ht : |t| ≤ B) :
    ∫ x : ℝ, Real.exp (t * x) * x ^ 6 ∂(gaussianReal 0 1) ≤
      1440 * Real.exp ((B + 1) ^ 2 / 2) := by
  have hint_exp : ∀ s : ℝ, Integrable (fun x : ℝ ↦ Real.exp (s * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal_local
  have hpt : ∀ x : ℝ, Real.exp (t * x) * x ^ 6 ≤
      720 * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) := fun x ↦ by
    have e1 : Real.exp (t * x) * Real.exp x = Real.exp ((t + 1) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (t * x) * Real.exp (-x) = Real.exp ((t - 1) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (t * x) * x ^ 6
        ≤ Real.exp (t * x) * (720 * (Real.exp x + Real.exp (-x))) :=
          mul_le_mul_of_nonneg_left (pow_six_le_exp_local x) (Real.exp_nonneg _)
      _ = 720 * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) := by
          calc Real.exp (t * x) * (720 * (Real.exp x + Real.exp (-x)))
              = 720 * (Real.exp (t * x) * Real.exp x + Real.exp (t * x) * Real.exp (-x)) := by ring
            _ = 720 * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) := by rw [e1, e2]
  have hint_le : ∫ x : ℝ, Real.exp (t * x) * x ^ 6 ∂(gaussianReal 0 1) ≤
      720 * ∫ x : ℝ, (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) ∂(gaussianReal 0 1) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_exp_mul_pow_six_gaussianReal_local t)
      (((hint_exp (t + 1)).add (hint_exp (t - 1))).const_mul (720 : ℝ)) hpt
  rw [integral_add (hint_exp (t + 1)) (hint_exp (t - 1))] at hint_le
  have hmgf : ∀ s : ℝ, ∫ x : ℝ, Real.exp (s * x) ∂(gaussianReal 0 1) = Real.exp (s ^ 2 / 2) :=
    fun s ↦ by simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
  rw [hmgf (t + 1), hmgf (t - 1)] at hint_le
  have hle1 : |t + 1| ≤ B + 1 := (abs_add_le t 1).trans (by simpa using add_le_add_right ht 1)
  have hle2 : |t - 1| ≤ B + 1 :=
    (abs_sub_le t 0 1).trans (by simpa [sub_zero] using add_le_add_right ht 1)
  have hsq1 : (t + 1) ^ 2 ≤ (B + 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle1 2
  have hsq2 : (t - 1) ^ 2 ≤ (B + 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle2 2
  have hexp1 : Real.exp ((t + 1) ^ 2 / 2) ≤ Real.exp ((B + 1) ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp ((t - 1) ^ 2 / 2) ≤ Real.exp ((B + 1) ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma integral_weighted_sum_coord_pow_six_le {L : ℕ} [NeZero L] {t B : ℝ} (ht : |t| ≤ B) :
    ∫ g : Fin L → ℝ, ∑ i : Fin L,
        (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6
        ∂(Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) ≤
      2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) := by
  let μ : Measure (Fin L → ℝ) := Measure.pi fun _ : Fin L ↦ gaussianReal 0 1
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hB : 0 ≤ B := (abs_nonneg t).trans ht
  have hden_pos : ∀ g : Fin L → ℝ, 0 < ∑ j : Fin L, Real.exp (t * g j) :=
    fun g ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hcoord_law : ∀ j : Fin L,
      HasLaw (fun g : Fin L → ℝ ↦ g j) (gaussianReal 0 1) μ := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin L ↦ gaussianReal 0 1) j).map_eq⟩
  have hcoord_indep : iIndepFun (fun (j : Fin L) (g : Fin L → ℝ) ↦ g j) μ :=
    iIndepFun_pi (μ := fun _ : Fin L ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      fun _ ↦ aemeasurable_id
  have hmgf : ∀ s : ℝ, ∫ x : ℝ, Real.exp (s * x) ∂(gaussianReal 0 1) = Real.exp (s ^ 2 / 2) :=
    fun s ↦ by simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
  rcases Nat.lt_or_ge L 2 with hL1 | hL2
  · have hL_eq : L = 1 := by have := NeZero.pos L; omega
    subst hL_eq
    have hsum_eq : ∀ g : Fin 1 → ℝ, ∑ i : Fin 1,
        (Real.exp (t * g i) / ∑ j : Fin 1, Real.exp (t * g j)) * (g i) ^ 6 = (g 0) ^ 6 := by
      intro g
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [div_self (Real.exp_pos _).ne', one_mul]
    simp_rw [hsum_eq]
    have h6 : ∫ g : Fin 1 → ℝ, (g 0) ^ 6 ∂μ = 15 := by
      have hcomp : ∫ g : Fin 1 → ℝ, (g 0) ^ 6 ∂μ = ∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1) :=
        (hcoord_law 0).integral_comp (f := fun x : ℝ ↦ x ^ 6)
          (continuous_id.pow 6).aestronglyMeasurable
      rw [hcomp]
      have htau := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 3
      norm_num [Nat.doubleFactorial] at htau ⊢
      simpa using htau
    rw [h6]
    have hexp_ge : (1 : ℝ) ≤ Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) :=
      Real.one_le_exp (by positivity)
    linarith
  · let cL : ℝ := ((L - 1 : ℕ) : ℝ)
    have hcL_pos : 0 < cL := by
      have h1 : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - 1)
      linarith
    have hcL_inv_nn : 0 ≤ cL⁻¹ := inv_nonneg.mpr hcL_pos.le
    have hterm_le : ∀ (i : Fin L) (g : Fin L → ℝ),
        (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6 ≤
          cL⁻¹ * ((Real.exp (t * g i) * (g i) ^ 6) *
            ∏ j ∈ Finset.univ.erase i, Real.exp (-(cL⁻¹ * t) * g j)) := by
      intro i g
      have hjensen : Real.exp (∑ j ∈ Finset.univ.erase i, cL⁻¹ * (t * g j)) ≤
          ∑ j ∈ Finset.univ.erase i, cL⁻¹ * Real.exp (t * g j) := by
        refine convexOn_exp.map_sum_le (fun _ _ ↦ hcL_inv_nn) ?_ (fun _ _ ↦ Set.mem_univ _)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hcL_pos.ne'
      have hden_ge : cL * Real.exp (∑ j ∈ Finset.univ.erase i, cL⁻¹ * (t * g j)) ≤
          ∑ j : Fin L, Real.exp (t * g j) := by
        have h1 : cL * Real.exp (∑ j ∈ Finset.univ.erase i, cL⁻¹ * (t * g j)) ≤
            ∑ j ∈ Finset.univ.erase i, Real.exp (t * g j) := by
          calc cL * Real.exp (∑ j ∈ Finset.univ.erase i, cL⁻¹ * (t * g j))
              ≤ cL * ∑ j ∈ Finset.univ.erase i, cL⁻¹ * Real.exp (t * g j) :=
                mul_le_mul_of_nonneg_left hjensen hcL_pos.le
            _ = ∑ j ∈ Finset.univ.erase i, (cL * cL⁻¹) * Real.exp (t * g j) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ∑ j ∈ Finset.univ.erase i, Real.exp (t * g j) := by
                simp_rw [mul_inv_cancel₀ hcL_pos.ne', one_mul]
        exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun _ _ _ ↦ Real.exp_nonneg _)
      have hinv_le : (∑ j : Fin L, Real.exp (t * g j))⁻¹ ≤
          cL⁻¹ * Real.exp (-(∑ j ∈ Finset.univ.erase i, cL⁻¹ * (t * g j))) := by
        have hLHS_pos : 0 < cL * Real.exp (∑ j ∈ Finset.univ.erase i, cL⁻¹ * (t * g j)) :=
          mul_pos hcL_pos (Real.exp_pos _)
        have hinv := (inv_le_inv₀ (hden_pos g) hLHS_pos).mpr hden_ge
        exact hinv.trans_eq (by rw [mul_inv_rev, ← Real.exp_neg, mul_comm])
      have hprod_eq : Real.exp (-(∑ j ∈ Finset.univ.erase i, cL⁻¹ * (t * g j))) =
          ∏ j ∈ Finset.univ.erase i, Real.exp (-(cL⁻¹ * t) * g j) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ ↦ congrArg Real.exp (by ring)
      have hmul_nn : 0 ≤ Real.exp (t * g i) * (g i) ^ 6 :=
        mul_nonneg (Real.exp_nonneg _) (by positivity)
      calc (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6
          = (Real.exp (t * g i) * (g i) ^ 6) * (∑ j : Fin L, Real.exp (t * g j))⁻¹ := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (Real.exp (t * g i) * (g i) ^ 6) *
              (cL⁻¹ * Real.exp (-(∑ j ∈ Finset.univ.erase i, cL⁻¹ * (t * g j)))) :=
            mul_le_mul_of_nonneg_left hinv_le hmul_nn
        _ = cL⁻¹ * ((Real.exp (t * g i) * (g i) ^ 6) *
              ∏ j ∈ Finset.univ.erase i, Real.exp (-(cL⁻¹ * t) * g j)) := by
            rw [hprod_eq]; ring
    have hint_term_lhs : ∀ i : Fin L, Integrable (fun g : Fin L → ℝ ↦
        (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6) μ := fun i ↦ by
      have hcont : Continuous (fun g : Fin L → ℝ ↦
          (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6) :=
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))).div
          (continuous_finsetSum _ fun j _ ↦
            Real.continuous_exp.comp (continuous_const.mul (continuous_apply j)))
          fun g ↦ (hden_pos g).ne').mul ((continuous_apply i).pow 6))
      have hdom : Integrable (fun g : Fin L → ℝ ↦ (g i) ^ 6) μ :=
        (hcoord_law i).integrable_comp integrable_pow_six_gaussianReal_local
      refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
      have hnum_le : Real.exp (t * g i) ≤ ∑ j : Fin L, Real.exp (t * g j) :=
        Finset.single_le_sum (f := fun j ↦ Real.exp (t * g j))
          (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)
      have hw_le : Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j) ≤ 1 :=
        (div_le_one (hden_pos g)).mpr hnum_le
      have hw_nn : 0 ≤ Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j) :=
        div_nonneg (Real.exp_nonneg _) (hden_pos g).le
      rw [Real.norm_of_nonneg (mul_nonneg hw_nn (by positivity))]
      exact mul_le_of_le_one_left (by positivity) hw_le
    have hint_prod_rhs : ∀ i : Fin L, Integrable (fun g : Fin L → ℝ ↦
        (Real.exp (t * g i) * (g i) ^ 6) *
          ∏ j ∈ Finset.univ.erase i, Real.exp (-(cL⁻¹ * t) * g j)) μ := fun i ↦ by
      let f : Fin L → (Fin L → ℝ) → ℝ := fun j g ↦
        if j = i then Real.exp (t * g j) * (g j) ^ 6 else Real.exp (-(cL⁻¹ * t) * g j)
      have hf_meas : ∀ j, Measurable (f j) := fun j ↦ by
        by_cases hj : j = i
        · simp only [f, hj, ↓reduceIte]
          exact (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i))).mul
            ((measurable_pi_apply i).pow_const 6)
        · simp only [f, hj, ↓reduceIte]
          exact Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply j))
      have hf_ind : iIndepFun f μ :=
        hcoord_indep.comp (fun j x ↦ if j = i then Real.exp (t * x) * x ^ 6 else
          Real.exp (-(cL⁻¹ * t) * x)) fun j ↦ by
          by_cases hj : j = i
          · simp only [hj, ↓reduceIte]
            exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
              (measurable_id.pow_const 6)
          · simp only [hj, ↓reduceIte]
            exact Real.measurable_exp.comp (measurable_const.mul measurable_id)
      have hf_int : ∀ j, Integrable (f j) μ := fun j ↦ by
        by_cases hj : j = i
        · subst hj
          simp only [f, ↓reduceIte]
          exact (hcoord_law j).integrable_comp (integrable_exp_mul_pow_six_gaussianReal_local t)
        · simp only [f, hj, ↓reduceIte]
          exact (hcoord_law j).integrable_comp
            (integrable_exp_mul_gaussianReal_local (-(cL⁻¹ * t)))
      have hprod_int : ∀ s : Finset (Fin L), Integrable (∏ j ∈ s, f j) μ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty]
          exact integrable_const (1 : ℝ)
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact (hf_ind.indepFun_finsetProd_of_notMem hf_meas ha).symm.integrable_mul
            (hf_int a) ih
      have hprod_eq : (fun g : Fin L → ℝ ↦ (Real.exp (t * g i) * (g i) ^ 6) *
          ∏ j ∈ Finset.univ.erase i, Real.exp (-(cL⁻¹ * t) * g j)) = ∏ j : Fin L, f j := by
        ext g
        simp only [Finset.prod_apply]
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f j g) (Finset.mem_univ i)]
        simp only [f, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hji]
      rw [hprod_eq]
      exact hprod_int Finset.univ
    have hterm_int_le : ∀ i : Fin L,
        ∫ g : Fin L → ℝ, (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6 ∂μ ≤
          cL⁻¹ * (1440 * Real.exp ((B + 1) ^ 2 / 2) * Real.exp (B ^ 2 / 2)) := fun i ↦ by
      have hmono := integral_mono (hint_term_lhs i) ((hint_prod_rhs i).const_mul cL⁻¹) (hterm_le i)
      rw [integral_const_mul] at hmono
      let g_fn : Fin L → ℝ → ℝ := fun j x ↦
        if j = i then Real.exp (t * x) * x ^ 6 else Real.exp (-(cL⁻¹ * t) * x)
      have hprod_fn : (fun g : Fin L → ℝ ↦ (Real.exp (t * g i) * (g i) ^ 6) *
          ∏ j ∈ Finset.univ.erase i, Real.exp (-(cL⁻¹ * t) * g j)) =
          fun g ↦ ∏ j : Fin L, g_fn j (g j) := by
        ext g
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g_fn j (g j)) (Finset.mem_univ i)]
        simp only [g_fn, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [Finset.ne_of_mem_erase hj]
      have hfactor : ∫ g : Fin L → ℝ, (Real.exp (t * g i) * (g i) ^ 6) *
          ∏ j ∈ Finset.univ.erase i, Real.exp (-(cL⁻¹ * t) * g j) ∂μ =
          (∫ x : ℝ, Real.exp (t * x) * x ^ 6 ∂(gaussianReal 0 1)) *
            ∏ j ∈ Finset.univ.erase i, Real.exp ((cL⁻¹ * t) ^ 2 / 2) := by
        rw [hprod_fn]
        have hsplit := hcoord_indep.integral_fun_prod_comp (f := g_fn)
          (fun j ↦ (hcoord_law j).aemeasurable)
          (fun j ↦ by
            by_cases hj : j = i
            · rw [show g_fn j = fun x : ℝ ↦ Real.exp (t * x) * x ^ 6 from
                  funext fun x ↦ by simp [g_fn, hj]]
              exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                (continuous_id.pow 6)).aestronglyMeasurable
            · rw [show g_fn j = fun x : ℝ ↦ Real.exp (-(cL⁻¹ * t) * x) from
                  funext fun x ↦ by simp [g_fn, hj]]
              exact (Real.continuous_exp.comp
                (continuous_const.mul continuous_id)).aestronglyMeasurable)
        rw [hsplit, ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ ∫ g : Fin L → ℝ, g_fn j (g j) ∂μ) (Finset.mem_univ i)]
        have hfirst : ∫ g : Fin L → ℝ, g_fn i (g i) ∂μ =
            ∫ x : ℝ, Real.exp (t * x) * x ^ 6 ∂(gaussianReal 0 1) := by
          rw [show (fun g : Fin L → ℝ ↦ g_fn i (g i)) =
              (fun x : ℝ ↦ Real.exp (t * x) * x ^ 6) ∘ (fun g ↦ g i) from
            funext fun g ↦ by simp [g_fn]]
          exact (hcoord_law i).integral_comp
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              (continuous_id.pow 6)).aestronglyMeasurable
        have hrest : ∏ j ∈ Finset.univ.erase i, ∫ g : Fin L → ℝ, g_fn j (g j) ∂μ =
            ∏ j ∈ Finset.univ.erase i, Real.exp ((cL⁻¹ * t) ^ 2 / 2) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          have h1 : ∫ g : Fin L → ℝ, Real.exp (-(cL⁻¹ * t) * g j) ∂μ =
              ∫ x : ℝ, Real.exp (-(cL⁻¹ * t) * x) ∂(gaussianReal 0 1) :=
            (hcoord_law j).integral_comp (f := fun x : ℝ ↦ Real.exp (-(cL⁻¹ * t) * x))
              (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          rw [show (fun g : Fin L → ℝ ↦ g_fn j (g j)) =
              fun g : Fin L → ℝ ↦ Real.exp (-(cL⁻¹ * t) * g j) from
            funext fun g ↦ by simp [g_fn, hji]]
          rw [h1, hmgf (-(cL⁻¹ * t)), neg_sq]
        rw [hfirst, hrest]
      have hprod_bound : ∏ j ∈ Finset.univ.erase i, Real.exp ((cL⁻¹ * t) ^ 2 / 2) ≤
          Real.exp (B ^ 2 / 2) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have htsq : t ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
        have hcL1 : (1 : ℝ) ≤ cL := by dsimp [cL]; exact_mod_cast (by omega : 1 ≤ L - 1)
        have hdiv : cL⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcL1
        have hval : ((L - 1 : ℕ) : ℝ) * ((cL⁻¹ * t) ^ 2 / 2) = cL⁻¹ * (t ^ 2 / 2) := by
          change cL * ((cL⁻¹ * t) ^ 2 / 2) = cL⁻¹ * (t ^ 2 / 2)
          field_simp [hcL_pos.ne']
        rw [hval]
        calc cL⁻¹ * (t ^ 2 / 2) ≤ 1 * (t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = t ^ 2 / 2 := one_mul _
          _ ≤ B ^ 2 / 2 := by linarith
      have h6_bound := integral_exp_mul_pow_six_gaussianReal_le ht
      have hrhs_bound : ∫ g : Fin L → ℝ, (Real.exp (t * g i) * (g i) ^ 6) *
          ∏ j ∈ Finset.univ.erase i, Real.exp (-(cL⁻¹ * t) * g j) ∂μ ≤
          1440 * Real.exp ((B + 1) ^ 2 / 2) * Real.exp (B ^ 2 / 2) := by
        rw [hfactor]
        exact mul_le_mul h6_bound hprod_bound
          (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _) (by positivity)
      exact hmono.trans (mul_le_mul_of_nonneg_left hrhs_bound hcL_inv_nn)
    rw [integral_finsetSum _ fun i _ ↦ hint_term_lhs i]
    calc ∑ i : Fin L, ∫ g : Fin L → ℝ,
            (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6 ∂μ
        ≤ ∑ _i : Fin L, cL⁻¹ * (1440 * Real.exp ((B + 1) ^ 2 / 2) * Real.exp (B ^ 2 / 2)) :=
          Finset.sum_le_sum fun i _ ↦ hterm_int_le i
      _ = ((L : ℝ) * cL⁻¹) * (1440 * Real.exp ((B + 1) ^ 2 / 2) * Real.exp (B ^ 2 / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * (1440 * Real.exp ((B + 1) ^ 2 / 2) * Real.exp (B ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hL_le : (L : ℝ) ≤ 2 * cL := by
            dsimp [cL]; exact_mod_cast (by omega : L ≤ 2 * (L - 1))
          rw [← div_eq_mul_inv]
          exact (div_le_iff₀ hcL_pos).mpr hL_le
      _ = 2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) := by
          rw [Real.exp_add]; ring

private lemma integral_weighted_sum_perp_cube_le {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) (t : ℝ) :
    let c₀ : Fin d := ⟨0, hd⟩
    ∫ ω, ∑ i : Fin L,
        (Real.exp (t * z ω i c₀) / ∑ j : Fin L, Real.exp (t * z ω j c₀)) *
          (∑ c ∈ Finset.univ.erase c₀, (z ω i c) ^ 2) ^ 3 ∂P ≤
      15 * (d : ℝ) ^ 3 := by
  intro c₀
  let μ : Measure (Fin L × Fin d → ℝ) := Measure.pi fun _ : Fin L × Fin d ↦ gaussianReal 0 1
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hlaw := hasLaw_coord_matrix_prod_of_isTokenNoise hz
  have hcoord_ind : iIndepFun (fun (p : Fin L × Fin d) (M : Fin L × Fin d → ℝ) ↦ M p) μ :=
    iIndepFun_pi (μ := fun _ : Fin L × Fin d ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      fun _ ↦ aemeasurable_id
  have hden_pos : ∀ M : Fin L × Fin d → ℝ, 0 < ∑ j : Fin L, Real.exp (t * M (j, c₀)) :=
    fun M ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let w : Fin L → (Fin L × Fin d → ℝ) → ℝ := fun i M ↦
    Real.exp (t * M (i, c₀)) / ∑ j : Fin L, Real.exp (t * M (j, c₀))
  let R : Fin L → (Fin L × Fin d → ℝ) → ℝ := fun i M ↦
    (∑ c ∈ Finset.univ.erase c₀, (M (i, c)) ^ 2) ^ 3
  have hw_cont : ∀ i, Continuous (w i) := fun i ↦
    (Real.continuous_exp.comp (continuous_const.mul (continuous_apply (i, c₀)))).div
      (continuous_finsetSum _ fun j _ ↦
        Real.continuous_exp.comp (continuous_const.mul (continuous_apply (j, c₀))))
      fun M ↦ (hden_pos M).ne'
  have hR_cont : ∀ i, Continuous (R i) := fun i ↦
    (continuous_finsetSum _ fun c _ ↦ (continuous_apply (i, c)).pow 2).pow 3
  have hw_nn : ∀ i M, 0 ≤ w i M := fun i M ↦ div_nonneg (Real.exp_nonneg _) (hden_pos M).le
  have hw_le : ∀ i M, w i M ≤ 1 := fun i M ↦ by
    have hnum_le : Real.exp (t * M (i, c₀)) ≤ ∑ j : Fin L, Real.exp (t * M (j, c₀)) :=
      Finset.single_le_sum (f := fun j ↦ Real.exp (t * M (j, c₀)))
        (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)
    exact (div_le_one (hden_pos M)).mpr hnum_le
  have hw_sum : ∀ M, ∑ i : Fin L, w i M = 1 := fun M ↦ by
    dsimp [w]; rw [← Finset.sum_div, div_self (hden_pos M).ne']
  have hR_nn : ∀ i M, 0 ≤ R i M := fun i M ↦ by positivity
  have hw_int : ∀ i, Integrable (w i) μ := fun i ↦
    (integrable_const (1 : ℝ)).mono' (hw_cont i).aestronglyMeasurable
      (ae_of_all _ fun M ↦ by rw [Real.norm_of_nonneg (hw_nn i M)]; exact hw_le i M)
  have hR_le_norm : ∀ (i : Fin L) (M : Fin L × Fin d → ℝ),
      R i M ≤ ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun c ↦ M (i, c))‖ ^ 6 := fun i M ↦ by
    have hnorm_sq : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun c ↦ M (i, c))‖ ^ 2 =
        ∑ c : Fin d, (M (i, c)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hsum_le : ∑ c ∈ Finset.univ.erase c₀, (M (i, c)) ^ 2 ≤ ∑ c : Fin d, (M (i, c)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
    calc R i M = (∑ c ∈ Finset.univ.erase c₀, (M (i, c)) ^ 2) ^ 3 := rfl
      _ ≤ (∑ c : Fin d, (M (i, c)) ^ 2) ^ 3 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le 3
      _ = (‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun c ↦ M (i, c))‖ ^ 2) ^ 3 := by rw [hnorm_sq]
      _ = ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun c ↦ M (i, c))‖ ^ 6 := by ring
  have hz_std : ∀ i : Fin L, IsStdGaussianVec μ
      (fun M ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm (fun c ↦ M (i, c))) := fun i ↦ by
    refine ⟨fun c ↦ ⟨(measurable_pi_apply (i, c)).aemeasurable,
        (measurePreserving_eval (fun _ : Fin L × Fin d ↦ gaussianReal 0 1) (i, c)).map_eq⟩, ?_⟩
    exact (hcoord_ind.precomp (fun (c₁ c₂ : Fin d) h ↦ by simpa using h)).comp
      (fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hR_int : ∀ i, Integrable (R i) μ := fun i ↦
    (hz_std i).integrable_norm_pow_six.mono' (hR_cont i).aestronglyMeasurable
      (ae_of_all _ fun M ↦ by rw [Real.norm_of_nonneg (hR_nn i M)]; exact hR_le_norm i M)
  have hR_bound : ∀ i, ∫ M, R i M ∂μ ≤ 15 * (d : ℝ) ^ 3 := fun i ↦
    (integral_mono (hR_int i) (hz_std i).integrable_norm_pow_six (hR_le_norm i)).trans
      (hz_std i).integral_norm_pow_six_le
  have hwR_indep : ∀ i : Fin L, IndepFun (w i) (R i) μ := fun i ↦ by
    let S : Finset (Fin L × Fin d) := Finset.univ.image (fun j : Fin L ↦ (j, c₀))
    let T : Finset (Fin L × Fin d) := (Finset.univ.erase c₀).image (fun c : Fin d ↦ (i, c))
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      rintro ⟨j, c⟩ hjS hjT
      rcases Finset.mem_image.mp hjS with ⟨j', _, hjS_eq⟩
      rcases Finset.mem_image.mp hjT with ⟨c', hc', hjT_eq⟩
      have hc1 : c = c₀ := (Prod.ext_iff.mp hjS_eq).2.symm
      have hc2 : c' = c := (Prod.ext_iff.mp hjT_eq).2
      exact (Finset.ne_of_mem_erase hc') (hc2.trans hc1)
    have hind_sets := hcoord_ind.indepFun_finset S T hST (fun p ↦ measurable_pi_apply p)
    let φ₁ : (S → ℝ) → ℝ := fun u ↦
      Real.exp (t * u ⟨(i, c₀), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) /
        ∑ j : Fin L, Real.exp (t * u ⟨(j, c₀), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    let φ₂ : (T → ℝ) → ℝ := fun u ↦
      (∑ c : Finset.univ.erase c₀,
        (u ⟨(i, c.1), Finset.mem_image_of_mem _ c.2⟩) ^ 2) ^ 3
    have hφ₁_meas : Measurable φ₁ :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).div
        (continuous_finsetSum _ fun j _ ↦
          Real.continuous_exp.comp (continuous_const.mul (continuous_apply _)))
        fun u ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne').measurable
    have hφ₂_meas : Measurable φ₂ :=
      ((continuous_finsetSum Finset.univ fun (c : Finset.univ.erase c₀) _ ↦
        (continuous_apply (⟨(i, c.1), Finset.mem_image_of_mem _ c.2⟩ : T)).pow 2).pow
        3).measurable
    have h1 : w i = φ₁ ∘ (fun M (p : S) ↦ M p.1) := rfl
    have h2 : R i = φ₂ ∘ (fun M (p : T) ↦ M p.1) := by
      ext M
      dsimp only [R, Function.comp_apply, φ₂]
      congr 1
      exact (Finset.sum_attach (Finset.univ.erase c₀) fun c ↦ (M (i, c)) ^ 2).symm
    rw [h1, h2]
    exact hind_sets.comp hφ₁_meas hφ₂_meas
  have hwR_int : ∀ i, Integrable (fun M ↦ w i M * R i M) μ := fun i ↦
    (hR_int i).mono' ((hw_cont i).mul (hR_cont i)).aestronglyMeasurable
      (ae_of_all _ fun M ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nn i M) (hR_nn i M))]
        exact mul_le_of_le_one_left (hR_nn i M) (hw_le i M))
  have hcomp_eq : ∫ ω, ∑ i : Fin L,
      (Real.exp (t * z ω i c₀) / ∑ j : Fin L, Real.exp (t * z ω j c₀)) *
        (∑ c ∈ Finset.univ.erase c₀, (z ω i c) ^ 2) ^ 3 ∂P =
      ∫ M, ∑ i : Fin L, w i M * R i M ∂μ := by
    have hcont_tot : Continuous (fun M : Fin L × Fin d → ℝ ↦ ∑ i : Fin L, w i M * R i M) :=
      continuous_finsetSum _ fun i _ ↦ (hw_cont i).mul (hR_cont i)
    exact hlaw.integral_comp hcont_tot.aestronglyMeasurable
  rw [hcomp_eq, integral_finsetSum _ fun i _ ↦ hwR_int i]
  have hterm_eq : ∀ i, ∫ M, w i M * R i M ∂μ = (∫ M, w i M ∂μ) * ∫ M, R i M ∂μ := fun i ↦
    (hwR_indep i).integral_mul_eq_mul_integral (hw_cont i).aestronglyMeasurable
      (hR_cont i).aestronglyMeasurable
  simp_rw [hterm_eq]
  calc ∑ i : Fin L, (∫ M, w i M ∂μ) * ∫ M, R i M ∂μ
      ≤ ∑ i : Fin L, (∫ M, w i M ∂μ) * (15 * (d : ℝ) ^ 3) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hR_bound i)
          (integral_nonneg fun M ↦ hw_nn i M)
    _ = (∑ i : Fin L, ∫ M, w i M ∂μ) * (15 * (d : ℝ) ^ 3) := by rw [← Finset.sum_mul]
    _ = (∫ M, ∑ i : Fin L, w i M ∂μ) * (15 * (d : ℝ) ^ 3) := by
        rw [integral_finsetSum _ fun i _ ↦ hw_int i]
    _ = 15 * (d : ℝ) ^ 3 := by simp_rw [hw_sum, integral_const, probReal_univ, one_smul, one_mul]

/-- **Lemma 5 (sharp `L`-independent form for norm-bounded query `‖q‖ ≤ 1`)**: for fixed `d ≥ 1`,
`0 ≤ B`, `0 ≤ Θ`, `|β| ≤ B`, `|θ| ≤ Θ`, `‖ξ‖ ≤ 1`, and any deterministic query `q` with `‖q‖ ≤ 1`,
`𝔼[‖g(q, X)‖²] ≤ C(B, Θ) d⁴` holds **uniformly in `L ≥ 1`**, bypassing the false `L`-independent
`𝔼[max_j ‖z_j‖⁶]` step in `AttentionLearningv6.tex:1128-1131`. -/
theorem IsTokenNoise.integral_norm_sq_empiricalGradient_le_uniform {d L : ℕ} [NeZero L]
    (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) {β B θ Θ : ℝ} (hβ : |β| ≤ B)
    (hθ : |θ| ≤ Θ) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ ≤ 1) :
    ∫ ω, ‖empiricalGradient β q (tokenMatrix v θ ξ (z ω))‖ ^ 2 ∂P ≤
      512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) *
        (2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) + 15)) * (d : ℝ) ^ 4 := by
  have hB : 0 ≤ B := (abs_nonneg β).trans hβ
  have hΘ : 0 ≤ Θ := (abs_nonneg θ).trans hθ
  have hβ_sq : β ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg β) hβ 2
  have hv_abs : ∀ i : Fin L, |v i| ≤ 1 := fun i ↦ by rcases hv i with h | h <;> simp [h]
  let c₀ : Fin d := ⟨0, hd⟩
  have hweighted_bound : ∃ z' : Ω → Fin L → EuclideanSpace ℝ (Fin d), IsTokenNoise P z' ∧
      (∀ ω i, ‖z' ω i‖ = ‖z ω i‖) ∧ ∃ t : ℝ, |t| ≤ B ∧
      ∀ ω i, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i ≤
        Real.exp (2 * B * Θ) *
          (Real.exp (t * z' ω i c₀) / ∑ j : Fin L, Real.exp (t * z' ω j c₀)) := by
    have hshift : ∀ k : Fin L, |β * (v k * θ * inner ℝ ξ q)| ≤ B * Θ := fun k ↦ by
      rw [abs_mul, abs_mul, abs_mul]
      have h1 : |inner ℝ ξ q| ≤ 1 :=
        (abs_real_inner_le_norm ξ q).trans (by nlinarith [norm_nonneg ξ, norm_nonneg q])
      calc |β| * (|v k| * |θ| * |inner ℝ ξ q|)
          ≤ B * (1 * Θ * 1) := by gcongr; exact hv_abs k
        _ = B * Θ := by ring
    have hwt_shift : ∀ ω i, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i ≤
        Real.exp (2 * B * Θ) *
          (Real.exp (β * inner ℝ (z ω i) q) /
            ∑ j : Fin L, Real.exp (β * inner ℝ (z ω j) q)) := fun ω i ↦ by
      rw [attentionWeight_def, softmaxDenom_def]
      have hnum : Real.exp (β * inner ℝ (tokenMatrix v θ ξ (z ω) i) q) ≤
          Real.exp (B * Θ) * Real.exp (β * inner ℝ (z ω i) q) := by
        rw [tokenMatrix_apply, inner_add_left, inner_smul_left, mul_add, Real.exp_add]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr ((le_abs_self _).trans (hshift i))) (Real.exp_nonneg _)
      have hden_term : ∀ j : Fin L, Real.exp (-(B * Θ)) * Real.exp (β * inner ℝ (z ω j) q) ≤
          Real.exp (β * inner ℝ (tokenMatrix v θ ξ (z ω) j) q) := fun j ↦ by
        rw [tokenMatrix_apply, inner_add_left, inner_smul_left, mul_add, Real.exp_add]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (neg_le_of_abs_le (hshift j))) (Real.exp_nonneg _)
      have hden : Real.exp (-(B * Θ)) * ∑ j : Fin L, Real.exp (β * inner ℝ (z ω j) q) ≤
          ∑ j : Fin L, Real.exp (β * inner ℝ (tokenMatrix v θ ξ (z ω) j) q) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hden_term j
      have hden0_pos : 0 < ∑ j : Fin L, Real.exp (β * inner ℝ (z ω j) q) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
      have hden_pos : 0 < Real.exp (-(B * Θ)) *
          ∑ j : Fin L, Real.exp (β * inner ℝ (z ω j) q) :=
        mul_pos (Real.exp_pos _) hden0_pos
      calc Real.exp (β * inner ℝ (tokenMatrix v θ ξ (z ω) i) q) /
              ∑ j : Fin L, Real.exp (β * inner ℝ (tokenMatrix v θ ξ (z ω) j) q)
          ≤ (Real.exp (B * Θ) * Real.exp (β * inner ℝ (z ω i) q)) /
              (Real.exp (-(B * Θ)) * ∑ j : Fin L, Real.exp (β * inner ℝ (z ω j) q)) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = Real.exp (2 * B * Θ) * (Real.exp (β * inner ℝ (z ω i) q) /
              ∑ j : Fin L, Real.exp (β * inner ℝ (z ω j) q)) := by
            rw [show (2 * B * Θ : ℝ) = B * Θ - -(B * Θ) by ring, Real.exp_sub]
            ring
    by_cases hq0 : q = 0
    · refine ⟨z, hz, fun _ _ ↦ rfl, 0, by simpa using hB, fun ω i ↦ ?_⟩
      simpa [hq0] using hwt_shift ω i
    · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      let u : EuclideanSpace ℝ (Fin d) := (‖q‖)⁻¹ • q
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq_pos.le),
          inv_mul_cancel₀ hq_pos.ne']
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single c₀ 1
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        Submodule.reflection (ℝ ∙ (u - e₀))ᗮ
      have hUu : U u = e₀ := Submodule.reflection_sub (hu_norm.trans he₀_norm.symm)
      let z' : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω i ↦ U (z ω i)
      refine ⟨z', hz.map_linearIsometryEquiv U, fun ω i ↦ U.norm_map _, β * ‖q‖, ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg hq_pos.le]
        exact (mul_le_mul_of_nonneg_left hq (abs_nonneg β)).trans (by simpa using hβ)
      · intro ω i
        have he₀_inner : ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ x e₀ = x c₀ := fun x ↦ by
          rw [PiLp.inner_apply, Finset.sum_eq_single c₀]
          · simp [e₀]
          · intro c _ hc; simp [e₀, hc]
          · intro hc; exact absurd (Finset.mem_univ c₀) hc
        have hinner : ∀ k : Fin L, inner ℝ (z ω k) q = ‖q‖ * z' ω k c₀ := fun k ↦ by
          calc inner ℝ (z ω k) q = inner ℝ (z ω k) (‖q‖ • u) := by
                rw [smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
            _ = ‖q‖ * inner ℝ (z ω k) u := inner_smul_right _ _ _
            _ = ‖q‖ * inner ℝ (U (z ω k)) (U u) := by rw [U.inner_map_map]
            _ = ‖q‖ * z' ω k c₀ := by rw [hUu, he₀_inner]
        have hwt_eq : Real.exp (β * inner ℝ (z ω i) q) /
              ∑ j : Fin L, Real.exp (β * inner ℝ (z ω j) q) =
              Real.exp (β * ‖q‖ * z' ω i c₀) /
                ∑ j : Fin L, Real.exp (β * ‖q‖ * z' ω j c₀) := by
          simp_rw [hinner, mul_assoc]
        simpa [hwt_eq] using hwt_shift ω i
  rcases hweighted_bound with ⟨z', hz', hz'_norm, t, ht, hwt_le⟩
  let w : Ω → Fin L → ℝ := fun ω i ↦
    Real.exp (t * z' ω i c₀) / ∑ j : Fin L, Real.exp (t * z' ω j c₀)
  let G_sum : Ω → ℝ := fun ω ↦ ∑ i : Fin L, w ω i * (z' ω i c₀) ^ 6
  let R_sum : Ω → ℝ := fun ω ↦
    ∑ i : Fin L, w ω i * (∑ c ∈ Finset.univ.erase c₀, (z' ω i c) ^ 2) ^ 3
  have hG_law : HasLaw (fun ω i ↦ z' ω i c₀) (Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) P :=
    (hz'.2.comp (fun _ (x : EuclideanSpace ℝ (Fin d)) ↦ x c₀) fun _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c₀).measurable).hasLaw_pi fun i ↦ (hz'.1 i).1 c₀
  have hG_cont : Continuous (fun g : Fin L → ℝ ↦ ∑ i : Fin L,
      (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6) :=
    continuous_finsetSum _ fun i _ ↦
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))).div
        (continuous_finsetSum _ fun j _ ↦
          Real.continuous_exp.comp (continuous_const.mul (continuous_apply j)))
        fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne').mul
        ((continuous_apply i).pow 6)
  have hG_int_law : Integrable (fun g : Fin L → ℝ ↦ ∑ i : Fin L,
      (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6)
      (Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) := by
    have hdom : Integrable (fun g : Fin L → ℝ ↦ ∑ i : Fin L, (g i) ^ 6)
        (Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) := by
      refine integrable_finsetSum _ fun i _ ↦ ?_
      have hci : HasLaw (fun g : Fin L → ℝ ↦ g i) (gaussianReal 0 1)
          (Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) :=
        ⟨(measurable_pi_apply i).aemeasurable,
          (measurePreserving_eval (fun _ : Fin L ↦ gaussianReal 0 1) i).map_eq⟩
      exact hci.integrable_comp integrable_pow_six_gaussianReal_local
    refine hdom.mono' hG_cont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    have hden_pos : 0 < ∑ j : Fin L, Real.exp (t * g j) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (Real.exp_nonneg _) hden_pos.le) (by positivity))]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnum_le : Real.exp (t * g i) ≤ ∑ j : Fin L, Real.exp (t * g j) :=
      Finset.single_le_sum (f := fun j ↦ Real.exp (t * g j))
        (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hden_pos).mpr hnum_le)
  have hG_int : Integrable G_sum P := hG_law.integrable_comp hG_int_law
  have hG_bound : ∫ ω, G_sum ω ∂P ≤ 2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) := by
    have heq : ∫ ω, G_sum ω ∂P = ∫ g : Fin L → ℝ, ∑ i : Fin L,
        (Real.exp (t * g i) / ∑ j : Fin L, Real.exp (t * g j)) * (g i) ^ 6
        ∂(Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) :=
      hG_law.integral_comp hG_cont.aestronglyMeasurable
    rw [heq]
    exact integral_weighted_sum_coord_pow_six_le ht
  have hR_law := hasLaw_coord_matrix_prod_of_isTokenNoise hz'
  have hR_int : Integrable R_sum P := by
    have hdom : Integrable (fun ω ↦ ∑ i : Fin L, ‖z' ω i‖ ^ 6) P :=
      integrable_finsetSum _ fun i _ ↦ (hz'.1 i).integrable_norm_pow_six
    have hR_meas : AEStronglyMeasurable R_sum P := by
      let φ : (Fin L × Fin d → ℝ) → ℝ := fun M ↦ ∑ i : Fin L,
        (Real.exp (t * M (i, c₀)) / ∑ j : Fin L, Real.exp (t * M (j, c₀))) *
          (∑ c ∈ Finset.univ.erase c₀, (M (i, c)) ^ 2) ^ 3
      have hφ_cont : Continuous φ := continuous_finsetSum _ fun i _ ↦
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply (i, c₀)))).div
          (continuous_finsetSum _ fun j _ ↦
            Real.continuous_exp.comp (continuous_const.mul (continuous_apply (j, c₀))))
          fun M ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne').mul
          ((continuous_finsetSum _ fun c _ ↦ (continuous_apply (i, c)).pow 2).pow 3)
      exact (hφ_cont.measurable.comp_aemeasurable hR_law.aemeasurable).aestronglyMeasurable
    refine hdom.mono' hR_meas (ae_of_all _ fun ω ↦ ?_)
    have hden_pos : 0 < ∑ j : Fin L, Real.exp (t * z' ω j c₀) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (Real.exp_nonneg _) hden_pos.le) (by positivity))]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnum_le : Real.exp (t * z' ω i c₀) ≤ ∑ j : Fin L, Real.exp (t * z' ω j c₀) :=
      Finset.single_le_sum (f := fun j ↦ Real.exp (t * z' ω j c₀))
        (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)
    have hw_le : w ω i ≤ 1 := (div_le_one hden_pos).mpr hnum_le
    have hnorm_sq : ∑ c ∈ Finset.univ.erase c₀, (z' ω i c) ^ 2 ≤ ‖z' ω i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ ↦ sq_nonneg _).trans_eq ?_
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    calc w ω i * (∑ c ∈ Finset.univ.erase c₀, (z' ω i c) ^ 2) ^ 3
        ≤ 1 * (∑ c ∈ Finset.univ.erase c₀, (z' ω i c) ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_right hw_le (by positivity)
      _ ≤ (‖z' ω i‖ ^ 2) ^ 3 := by
          rw [one_mul]
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hnorm_sq 3
      _ = ‖z' ω i‖ ^ 6 := by ring
  have hR_bound : ∫ ω, R_sum ω ∂P ≤ 15 * (d : ℝ) ^ 3 :=
    integral_weighted_sum_perp_cube_le hd hz' t
  have hpt : ∀ ω, ‖empiricalGradient β q (tokenMatrix v θ ξ (z ω))‖ ^ 2 ≤
      512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) * (G_sum ω + R_sum ω)) := fun ω ↦ by
    have hgrad := norm_sq_empiricalGradient_le_weighted_sum_pow_six β q (tokenMatrix v θ ξ (z ω))
    have htok_sum : ∑ i : Fin L, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i *
          ‖tokenMatrix v θ ξ (z ω) i‖ ^ 6 ≤
        32 * (Θ ^ 6 + ∑ i : Fin L,
          attentionWeight β q (tokenMatrix v θ ξ (z ω)) i * ‖z ω i‖ ^ 6) := by
      have ha_nn : ∀ i, 0 ≤ attentionWeight β q (tokenMatrix v θ ξ (z ω)) i := fun i ↦
        attentionWeight_nonneg _ _ _ i
      have ha_sum : ∑ i : Fin L, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i = 1 :=
        sum_attentionWeight_eq_one _ _ _
      calc ∑ i : Fin L, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i *
              ‖tokenMatrix v θ ξ (z ω) i‖ ^ 6
          ≤ ∑ i : Fin L, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i *
              (32 * (Θ ^ 6 + ‖z ω i‖ ^ 6)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (norm_tokenMatrix_pow_six_le_local hv hθ hξ (z ω) i) (ha_nn i)
        _ = 32 * ((∑ i : Fin L, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i) * Θ ^ 6 +
              ∑ i : Fin L, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i * ‖z ω i‖ ^ 6) := by
            simp_rw [mul_left_comm _ (32 : ℝ), ← Finset.mul_sum, mul_add,
              Finset.sum_add_distrib, Finset.sum_mul]
            ring
        _ = 32 * (Θ ^ 6 + ∑ i : Fin L,
              attentionWeight β q (tokenMatrix v θ ξ (z ω)) i * ‖z ω i‖ ^ 6) := by
            rw [ha_sum, one_mul]
    have hz_split : ∀ i : Fin L, ‖z ω i‖ ^ 6 ≤
        4 * ((z' ω i c₀) ^ 6 + (∑ c ∈ Finset.univ.erase c₀, (z' ω i c) ^ 2) ^ 3) := fun i ↦ by
      have hsq_eq : ‖z ω i‖ ^ 2 =
          (z' ω i c₀) ^ 2 + ∑ c ∈ Finset.univ.erase c₀, (z' ω i c) ^ 2 := by
        rw [← hz'_norm ω i, EuclideanSpace.norm_sq_eq,
          ← Finset.add_sum_erase Finset.univ (fun c : Fin d ↦ ‖z' ω i c‖ ^ 2)
            (Finset.mem_univ c₀)]
        congr 1
        · simp [Real.norm_eq_abs, sq_abs]
        · refine Finset.sum_congr rfl fun c _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      let a := (z' ω i c₀) ^ 2
      let b := ∑ c ∈ Finset.univ.erase c₀, (z' ω i c) ^ 2
      have hcube : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
        have hnn : 0 ≤ 3 * (a + b) * (a - b) ^ 2 := by
          have : 0 ≤ a := sq_nonneg _
          have : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          positivity
        linarith [show 4 * (a ^ 3 + b ^ 3) - (a + b) ^ 3 = 3 * (a + b) * (a - b) ^ 2 by ring]
      calc ‖z ω i‖ ^ 6 = (‖z ω i‖ ^ 2) ^ 3 := by ring
        _ = (a + b) ^ 3 := by rw [hsq_eq]
        _ ≤ 4 * (a ^ 3 + b ^ 3) := hcube
        _ = 4 * ((z' ω i c₀) ^ 6 + (∑ c ∈ Finset.univ.erase c₀, (z' ω i c) ^ 2) ^ 3) := by
            dsimp [a, b]; ring
    have hw_sum_le : ∑ i : Fin L, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i * ‖z ω i‖ ^ 6 ≤
        4 * Real.exp (2 * B * Θ) * (G_sum ω + R_sum ω) := by
      calc ∑ i : Fin L, attentionWeight β q (tokenMatrix v θ ξ (z ω)) i * ‖z ω i‖ ^ 6
          ≤ ∑ i : Fin L, (Real.exp (2 * B * Θ) * w ω i) *
              (4 * ((z' ω i c₀) ^ 6 + (∑ c ∈ Finset.univ.erase c₀, (z' ω i c) ^ 2) ^ 3)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul (hwt_le ω i) (hz_split i)
              (pow_nonneg (norm_nonneg _) 6) (by positivity)
        _ = 4 * Real.exp (2 * B * Θ) * (G_sum ω + R_sum ω) := by
            dsimp only [G_sum, R_sum]
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc ‖empiricalGradient β q (tokenMatrix v θ ξ (z ω))‖ ^ 2
        ≤ 16 * β ^ 2 * ∑ i : Fin L,
            attentionWeight β q (tokenMatrix v θ ξ (z ω)) i *
              ‖tokenMatrix v θ ξ (z ω) i‖ ^ 6 := hgrad
      _ ≤ 16 * B ^ 2 * (32 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) * (G_sum ω + R_sum ω))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hβ_sq (by norm_num))
            (htok_sum.trans
              (mul_le_mul_of_nonneg_left (add_le_add_right hw_sum_le _) (by norm_num)))
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (attentionWeight_nonneg _ _ _ i)
              (pow_nonneg (norm_nonneg _) 6)) (by positivity)
      _ = 512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) * (G_sum ω + R_sum ω)) := by ring
  have hint_rhs : Integrable (fun ω ↦
      512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) * (G_sum ω + R_sum ω))) P :=
    ((integrable_const (Θ ^ 6)).add ((hG_int.add hR_int).const_mul _)).const_mul _
  have hint_le := integral_mono
    (hz.integrable_norm_sq_empiricalGradient hv θ hξ β (aestronglyMeasurable_const)) hint_rhs hpt
  have hint_eval : ∫ ω, 512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) *
        (G_sum ω + R_sum ω)) ∂P =
      512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) *
        (∫ ω, G_sum ω ∂P + ∫ ω, R_sum ω ∂P)) := by
    have hGR : Integrable (fun ω ↦ 4 * Real.exp (2 * B * Θ) * (G_sum ω + R_sum ω)) P :=
      (hG_int.add hR_int).const_mul _
    have hadd : ∫ ω, (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) * (G_sum ω + R_sum ω)) ∂P =
        Θ ^ 6 + 4 * Real.exp (2 * B * Θ) * (∫ ω, G_sum ω ∂P + ∫ ω, R_sum ω ∂P) := by
      rw [integral_add (integrable_const (Θ ^ 6)) hGR,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_add hG_int hR_int]
    rw [integral_const_mul, hadd]
  rw [hint_eval] at hint_le
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd3_le : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
    have : 0 ≤ (d : ℝ) ^ 3 * ((d : ℝ) - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hd_ge)
    linarith
  have hd4_ge : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd_ge
  have hexp_ge : (1 : ℝ) ≤ Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hΘ_le : Θ ^ 6 ≤ Θ ^ 6 * (d : ℝ) ^ 4 := le_mul_of_one_le_right (by positivity) hd4_ge
  have hE_le : 2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) ≤
      2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) * (d : ℝ) ^ 4 :=
    le_mul_of_one_le_right (by positivity) hd4_ge
  have hsum_le : ∫ ω, G_sum ω ∂P + ∫ ω, R_sum ω ∂P ≤
      (2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) + 15) * (d : ℝ) ^ 4 := by
    calc ∫ ω, G_sum ω ∂P + ∫ ω, R_sum ω ∂P
        ≤ 2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) + 15 * (d : ℝ) ^ 3 :=
          add_le_add hG_bound hR_bound
      _ ≤ 2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) * (d : ℝ) ^ 4 + 15 * (d : ℝ) ^ 4 := by
          gcongr
      _ = (2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) + 15) * (d : ℝ) ^ 4 := by ring
  calc ∫ ω, ‖empiricalGradient β q (tokenMatrix v θ ξ (z ω))‖ ^ 2 ∂P
      ≤ 512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) *
          (∫ ω, G_sum ω ∂P + ∫ ω, R_sum ω ∂P)) := hint_le
    _ ≤ 512 * B ^ 2 * (Θ ^ 6 * (d : ℝ) ^ 4 + 4 * Real.exp (2 * B * Θ) *
          ((2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) + 15) * (d : ℝ) ^ 4)) := by gcongr
    _ = 512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) *
          (2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) + 15)) * (d : ℝ) ^ 4 := by ring

private lemma map_map_aemeasurable_local {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {f : α → β} {g : β → γ}
    (hg : Measurable g) (hf : AEMeasurable f μ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hg hs, Measure.map_apply_of_aemeasurable hf (hg hs),
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hf) hs]
  rfl

/-- **Lemma 5 (sharp `L`-independent form for independent norm-bounded query `q`)**: for fixed
`d ≥ 1`, `0 ≤ B`, `0 ≤ Θ`, `|β| ≤ B`, `|θ| ≤ Θ`, `‖ξ‖ ≤ 1`, and any measurable query `q`
independent of `z` with `‖q‖ ≤ 1` almost surely (in particular `q_k ∈ S^{d-1}` independent of
`X_{k+1}`), `𝔼[‖g(q, X)‖²] ≤ C(B, Θ) d⁴` holds **uniformly in `L ≥ 1`**. -/
theorem IsTokenNoise.integral_norm_sq_empiricalGradient_le_of_indep {d L : ℕ} [NeZero L]
    (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) {β B θ Θ : ℝ} (hβ : |β| ≤ B)
    (hθ : |θ| ≤ Θ) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    {q : Ω → EuclideanSpace ℝ (Fin d)} (hq_meas : AEStronglyMeasurable q P)
    (hq_norm : ∀ᵐ ω ∂P, ‖q ω‖ ≤ 1) (hq_ind : IndepFun q z P) :
    ∫ ω, ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2 ∂P ≤
      512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) *
        (2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) + 15)) * (d : ℝ) ^ 4 := by
  let C : ℝ := 512 * B ^ 2 * (Θ ^ 6 + 4 * Real.exp (2 * B * Θ) *
    (2880 * Real.exp (B ^ 2 / 2 + (B + 1) ^ 2 / 2) + 15)) * (d : ℝ) ^ 4
  let μq : Measure (EuclideanSpace ℝ (Fin d)) := P.map q
  let μz : Measure (Fin L → EuclideanSpace ℝ (Fin d)) := P.map z
  have hμq_prob : IsProbabilityMeasure μq :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hq_meas.aemeasurable .univ, Set.preimage_univ,
      measure_univ]⟩
  have hμz_prob : IsProbabilityMeasure μz :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hz.aemeasurable .univ, Set.preimage_univ,
      measure_univ]⟩
  have hz_id : IsTokenNoise μz id := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hlaw : ∀ c : Fin d,
          HasLaw (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦ Z i c) (gaussianReal 0 1) μz := by
        intro c
        have hm : Measurable (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦ Z i c) :=
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c).measurable.comp (measurable_pi_apply i)
        refine ⟨hm.aemeasurable, ?_⟩
        rw [show μz = P.map z from rfl, map_map_aemeasurable_local hm hz.aemeasurable]
        exact ((hz.1 i).1 c).map_eq
      refine ⟨hlaw, (iIndepFun_iff_map_fun_eq_pi_map fun c ↦ (hlaw c).aemeasurable).mpr ?_⟩
      have hm_vec : Measurable (fun (Z : Fin L → EuclideanSpace ℝ (Fin d)) (c : Fin d) ↦ Z i c) :=
        measurable_pi_iff.mpr fun c ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c).measurable.comp (measurable_pi_apply i)
      rw [show μz = P.map z from rfl, map_map_aemeasurable_local hm_vec hz.aemeasurable]
      have hpi := (hz.1 i).2.map_fun_eq_pi_map (fun c ↦ ((hz.1 i).1 c).aemeasurable)
      change P.map (fun ω (c : Fin d) ↦ z ω i c) = _ at hpi
      rw [show (fun (Z : Fin L → EuclideanSpace ℝ (Fin d)) c ↦ Z i c) ∘ z =
          fun ω (c : Fin d) ↦ z ω i c from rfl, hpi]
      refine congrArg Measure.pi (funext fun c ↦ ?_)
      rw [((hz.1 i).1 c).map_eq, (hlaw c).map_eq]
    · refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦
          (measurable_pi_apply i).aemeasurable).mpr ?_
      rw [show (fun (Z : Fin L → EuclideanSpace ℝ (Fin d)) i ↦ Z i) = id from rfl,
        Measure.map_id]
      have hpi := hz.2.map_fun_eq_pi_map (fun i ↦ (hz.1 i).aemeasurable)
      change P.map z = _ at hpi
      change P.map z = Measure.pi fun i ↦ μz.map fun Z ↦ Z i
      rw [hpi]
      refine congrArg Measure.pi (funext fun i ↦ ?_)
      exact (map_map_aemeasurable_local (measurable_pi_apply i) hz.aemeasurable).symm
  let φ : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ ‖empiricalGradient β p.1 (tokenMatrix v θ ξ p.2)‖ ^ 2
  have hX_cont : Continuous (fun Z : Fin L → EuclideanSpace ℝ (Fin d) ↦ tokenMatrix v θ ξ Z) :=
    continuous_pi fun i ↦ continuous_const.add (continuous_apply i)
  have hφ_cont : Continuous φ :=
    ((continuous_empiricalGradient β).comp
      (continuous_fst.prodMk (hX_cont.comp continuous_snd))).norm.pow 2
  have hφ_int_P : Integrable (fun ω ↦ φ (q ω, z ω)) P :=
    hz.integrable_norm_sq_empiricalGradient hv θ hξ β hq_meas
  have h_map : P.map (fun ω ↦ (q ω, z ω)) = μq.prod μz :=
    hq_ind.map_prod_eq_prod_map_map hq_meas.aemeasurable hz.aemeasurable
  have hφ_int_prod : Integrable φ (μq.prod μz) := by
    rw [← h_map]
    exact (integrable_map_measure hφ_cont.aestronglyMeasurable
      (hq_meas.aemeasurable.prodMk hz.aemeasurable)).mpr hφ_int_P
  have hint_eq : ∫ ω, φ (q ω, z ω) ∂P = ∫ q₀, (∫ Z, φ (q₀, Z) ∂μz) ∂μq := by
    rw [← integral_map (hq_meas.aemeasurable.prodMk hz.aemeasurable) hφ_cont.aestronglyMeasurable,
      h_map, integral_prod φ hφ_int_prod]
  have hq₀_ae : ∀ᵐ q₀ ∂μq, ‖q₀‖ ≤ 1 := by
    have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} :=
      measurableSet_le continuous_norm.measurable measurable_const
    exact (ae_map_iff hq_meas.aemeasurable hs).mpr hq_norm
  have hbound_ae : ∀ᵐ q₀ ∂μq, ∫ Z, φ (q₀, Z) ∂μz ≤ C :=
    hq₀_ae.mono fun q₀ hq₀ ↦
      hz_id.integral_norm_sq_empiricalGradient_le_uniform hd hv hβ hθ hξ hq₀
  calc ∫ ω, ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2 ∂P
      = ∫ q₀, (∫ Z, φ (q₀, Z) ∂μz) ∂μq := hint_eq
    _ ≤ ∫ _q₀, C ∂μq :=
        integral_mono_ae hφ_int_prod.integral_prod_left (integrable_const C) hbound_ae
    _ = C := by rw [integral_const, probReal_univ, one_smul]

/-- **Refutation of the `L`-independent max-norm claim in Lemma 5's proof**
(`AttentionLearningv6.tex:1128-1131`, Eq. (159)): for every fixed dimension `d ≥ 1` and every
constant `M : ℝ` (in particular `M = C * d ^ 3`), for all sufficiently large token counts `L` and
every probability space carrying `IsTokenNoise P z`, `M < 𝔼[(max_{1 ≤ j ≤ L} ‖z_j‖)⁶]`. -/
theorem counterexample_lemma5_max_noise_norm_pow_six_unbounded {d : ℕ} (hd : 1 ≤ d) (M : ℝ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (z : Ω → Fin L → EuclideanSpace ℝ (Fin d)), IsTokenNoise P z →
        M < ∫ ω, (maxTokenNorm (z ω)) ^ 6 ∂P := by
  let K : ℝ := max 2 (|M| + 2)
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hK6_gt : 2 * M < K ^ 6 := by
    have hK_geM : |M| + 2 ≤ K := le_max_right _ _
    have hK5 : (32 : ℝ) ≤ K ^ 5 := by
      have : (2 : ℝ) ^ 5 ≤ K ^ 5 := pow_le_pow_left₀ (by norm_num) hK_ge2 5
      linarith
    calc 2 * M ≤ 2 * |M| := by linarith [le_abs_self M]
      _ < 32 * (|M| + 2) := by linarith [abs_nonneg M]
      _ ≤ K ^ 5 * K := mul_le_mul hK5 hK_geM (by positivity) (by positivity)
      _ = K ^ 6 := by ring
  let p : ℝ := (gaussianReal 0 1).real (Set.Ici K)
  have hp_pos : 0 < p := by
    by_contra hp_le
    have hp0 : p = 0 := le_antisymm (not_lt.mp hp_le) measureReal_nonneg
    have hmeas_zero : gaussianReal 0 1 (Set.Ici K) = 0 := by
      dsimp [p] at hp0
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hp0
      exact hp0.resolve_right (measure_ne_top _ _)
    have hvol : volume (Set.Ici K) = 0 :=
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero) hmeas_zero
    rw [Real.volume_Ici] at hvol
    exact ENNReal.top_ne_zero hvol
  have hp_le1 : p ≤ 1 := by
    dsimp [p]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h1mp_lt : 1 - p < 1 := by linarith
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have htend : Tendsto (fun L : ℕ ↦ (1 - p) ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1mp_nn h1mp_lt
  obtain ⟨L₀, hL₀⟩ :=
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  refine ⟨max 1 L₀, le_max_left _ _, fun L _ hL Ω _ P _ z hz ↦ ?_⟩
  let c₀ : Fin d := ⟨0, hd⟩
  let μ : Measure (Fin L × Fin d → ℝ) := Measure.pi fun _ : Fin L × Fin d ↦ gaussianReal 0 1
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hlaw : HasLaw (fun ω (p : Fin L × Fin d) ↦ z ω p.1 p.2) μ P :=
    hasLaw_coord_matrix_prod_of_isTokenNoise hz
  let vec : Fin L → (Fin L × Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun j M ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm (fun c ↦ M (j, c))
  have hvec_cont : ∀ j, Continuous (vec j) := fun j ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun c ↦ continuous_apply (j, c))
  let F : (Fin L × Fin d → ℝ) → ℝ := fun M ↦ (maxTokenNorm (fun j ↦ vec j M)) ^ 6
  have hF_cont : Continuous F :=
    (continuous_maxTokenNorm_local.comp (continuous_pi fun j ↦ hvec_cont j)).pow 6
  have hF_eq : (fun ω ↦ (maxTokenNorm (z ω)) ^ 6) =
      F ∘ (fun ω (p : Fin L × Fin d) ↦ z ω p.1 p.2) := by
    ext ω
    rfl
  have hint_eq : ∫ ω, (maxTokenNorm (z ω)) ^ 6 ∂P = ∫ M, F M ∂μ := by
    rw [hF_eq]
    exact hlaw.integral_comp hF_cont.aestronglyMeasurable
  have hcoord_ind : iIndepFun (fun (p : Fin L × Fin d) (M : Fin L × Fin d → ℝ) ↦ M p) μ :=
    iIndepFun_pi (μ := fun _ : Fin L × Fin d ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      fun _ ↦ aemeasurable_id
  have hz_std : ∀ j : Fin L, IsStdGaussianVec μ (vec j) := fun j ↦ by
    refine ⟨fun c ↦ ⟨(measurable_pi_apply (j, c)).aemeasurable,
        (measurePreserving_eval (fun _ : Fin L × Fin d ↦ gaussianReal 0 1) (j, c)).map_eq⟩, ?_⟩
    exact (hcoord_ind.precomp (fun (c₁ c₂ : Fin d) h ↦ by simpa using h)).comp
      (fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hF_int : Integrable F μ := by
    have hdom : Integrable (fun M ↦ ∑ j : Fin L, ‖vec j M‖ ^ 6) μ :=
      integrable_finsetSum _ fun j _ ↦ (hz_std j).integrable_norm_pow_six
    refine hdom.mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun M ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (maxTokenNorm_nonneg _) 6)]
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ‖vec j M‖)
    rw [maxTokenNorm_def, hj₀]
    exact Finset.single_le_sum (f := fun j ↦ ‖vec j M‖ ^ 6)
      (fun j _ ↦ pow_nonneg (norm_nonneg _) 6) (Finset.mem_univ j₀)
  let B : Set (Fin L × Fin d → ℝ) := ⋂ j : Fin L, {M | M (j, c₀) < K}
  let A : Set (Fin L × Fin d → ℝ) := {M | ∃ j : Fin L, K ≤ ‖vec j M‖}
  have hrow_ind : iIndepFun (fun (j : Fin L) (M : Fin L × Fin d → ℝ) ↦ M (j, c₀)) μ :=
    hcoord_ind.precomp fun j₁ j₂ h ↦ by simpa using h
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iInter fun j ↦ measurableSet_lt (measurable_pi_apply (j, c₀)) measurable_const
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋃ j : Fin L, {M | K ≤ ‖vec j M‖} from by ext M; simp [A]]
    exact MeasurableSet.iUnion fun j ↦
      measurableSet_le measurable_const (hvec_cont j).norm.measurable
  have hBc_sub : Bᶜ ⊆ A := by
    intro M hM
    simp only [B, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_lt] at hM
    rcases hM with ⟨j, hj⟩
    refine ⟨j, hj.trans ?_⟩
    have hle : |M (j, c₀)| ≤ ‖vec j M‖ := by
      simpa [vec] using PiLp.norm_apply_le (vec j M) c₀
    exact (le_abs_self _).trans hle
  have hB_meas_eq : μ B = ∏ j : Fin L, μ {M | M (j, c₀) < K} :=
    hrow_ind.meas_iInter fun j ↦ ⟨Set.Iio K, measurableSet_Iio, rfl⟩
  have hj_real : ∀ j : Fin L, μ.real {M | M (j, c₀) < K} = 1 - p := fun j ↦ by
    have hcompl : {M : Fin L × Fin d → ℝ | M (j, c₀) < K} = ({M | K ≤ M (j, c₀)})ᶜ := by
      ext M; simp
    have hm_ge : MeasurableSet {M : Fin L × Fin d → ℝ | K ≤ M (j, c₀)} :=
      measurableSet_le measurable_const (measurable_pi_apply (j, c₀))
    rw [hcompl, measureReal_compl hm_ge, probReal_univ]
    have hlaw_j : HasLaw (fun M : Fin L × Fin d → ℝ ↦ M (j, c₀)) (gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply (j, c₀)).aemeasurable,
        (measurePreserving_eval (fun _ : Fin L × Fin d ↦ gaussianReal 0 1) (j, c₀)).map_eq⟩
    have heval : μ.real {M : Fin L × Fin d → ℝ | K ≤ M (j, c₀)} = p := by
      rw [show {M : Fin L × Fin d → ℝ | K ≤ M (j, c₀)} =
          (fun M ↦ M (j, c₀)) ⁻¹' Set.Ici K from rfl]
      rw [Measure.real, ← Measure.map_apply (measurable_pi_apply (j, c₀)) measurableSet_Ici,
        hlaw_j.map_eq]
      rfl
    rw [heval]
  have hB_real : μ.real B = (1 - p) ^ L := by
    rw [Measure.real, hB_meas_eq, ENNReal.toReal_prod]
    simp_rw [← Measure.real_def, hj_real, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA_ge : 1 / 2 ≤ μ.real A := by
    have hBc_ge : 1 / 2 ≤ μ.real Bᶜ := by
      rw [measureReal_compl hB_meas, probReal_univ, hB_real]
      have hLp := hL₀ L (le_trans (le_max_right 1 L₀) hL)
      linarith
    exact hBc_ge.trans (measureReal_mono hBc_sub)
  have hF_ge_on : ∀ M ∈ A, K ^ 6 ≤ F M := fun M ⟨j, hj⟩ ↦ by
    dsimp only [F]
    have hle : ‖vec j M‖ ≤ maxTokenNorm (fun k ↦ vec k M) := by
      rw [maxTokenNorm_def]; exact Finset.le_sup' (fun k ↦ ‖vec k M‖) (Finset.mem_univ j)
    exact pow_le_pow_left₀ hK_pos.le (hj.trans hle) 6
  have hint_A : K ^ 6 * μ.real A ≤ ∫ M in A, F M ∂μ := by
    have h1 : ∫ _M in A, K ^ 6 ∂μ = K ^ 6 * μ.real A := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    exact setIntegral_mono_on ((integrableOn_const_iff).mpr (Or.inr (measure_lt_top μ A)))
      hF_int.integrableOn hA_meas hF_ge_on
  have hint_le : ∫ M in A, F M ∂μ ≤ ∫ M, F M ∂μ :=
    setIntegral_le_integral hF_int
      (ae_of_all _ fun M ↦ pow_nonneg (maxTokenNorm_nonneg _) 6)
  calc M < K ^ 6 / 2 := by linarith
    _ = K ^ 6 * (1 / 2) := by ring
    _ ≤ K ^ 6 * μ.real A := mul_le_mul_of_nonneg_left hA_ge (by positivity)
    _ ≤ ∫ M in A, F M ∂μ := hint_A
    _ ≤ ∫ M, F M ∂μ := hint_le
    _ = ∫ ω, (maxTokenNorm (z ω)) ^ 6 ∂P := hint_eq.symm

end Lemma5Uniform

end Papers.arxiv_2606_22406
