module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tehila Dahan, Bassel Hamoud, Roie Reshef,
   Martin Jaggi, Kfir Y. Levy, "Local MixVR: Breaking the Communication-Sample Dependence in
   Distributed Learning", arXiv:2606.01128v1, https://arxiv.org/abs/2606.01128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01128.AnytimeAndBound
public import Papers.arxiv_2606_01128.Convergence
public import Papers.arxiv_2606_01128.Defs
public import Papers.arxiv_2606_01128.ExpectationBounds
public import Papers.arxiv_2606_01128.Filtration
public import Papers.arxiv_2606_01128.Probability
import Papers.arxiv_2606_01128.Smoothness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic gradient-estimation error bounds (`arXiv:2606.01128v1`, Lemma 3.1)

This module proves the parameterized stochastic error bound engine (`lemma_error_bound_general`)
and its three concrete instantiations for repaired **Lemma 3.1 (`lem:error-bound`,
`main.tex:634-641`)**:

* `lemma_error_bound_exact_rhs`: exact stated RHS `(2 K_loc + 3 t / M) (2 σ² + 32 σ_L² D_1²)`
  under `η ≤ min(1 / (2 L t), 1 / (13 σ_L t √(2 K_loc + 3 t / M)))`,
* `lemma_error_bound_exact_coeff`: keeps the exact `1 / (8 σ_L t √(2 K_loc + 3 t / M))` branch
  (with repaired `1 / (2 L t)`) with bound `(2 K_loc + 3 t / M) (6 σ² + 96 σ_L² D_1²)`,
* `lemma_error_bound_for_main`: holds under Theorem 3.2's exact step size with bound
  `4 (σ² + 16 σ_L² D_1²) (2 K_loc + 3 t / M)`.
-/

public section

open MeasureTheory Finset InnerProductSpace Cslib.MachineLearning
open scoped RealInnerProductSpace NNReal Gradient

namespace Papers.arxiv_2606_01128

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Z]

/-! ### Step-2 iterate-difference bounds (`main.tex:1177-1206`) -/

section ErrorBoundEngine

/-- Bound on `(τ - 1)² (1 / M) ∑_i E‖evalPoint τ i - prevBxIter τ i‖²` at any non-sync step
`2 ≤ τ ≤ T` (`main.tex:1182-1186`, with the corrected constant `16` from `2 γ_{τ-1}² · 2 D_α`). -/
private theorem step_diff_nonSync_le {T M K_avg : ℕ} (hM : 0 < M) {D : Measure Z}
    [IsProbabilityMeasure D] {g : E → Z → E} {f : E → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hLipF : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η α : ℝ} (hη : 0 < η) (hα : 2 ≤ α)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    {τ t : ℕ} (hτ2 : 2 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (hsync : ¬ isSync K_loc τ) :
    ((τ - 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
              prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
          ∂sampleMeasure T M K_avg D) ≤
      16 * ((α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                ∂sampleMeasure T M K_avg D)) := by
  set μ := sampleMeasure T M K_avg D
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hα1 : 0 < α - 1 := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ τ)
  have hm1 : 1 ≤ m := by omega
  have hmT : m ≤ T := by omega
  set B : ℝ := (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
    (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
      ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
        (k : ℝ) ^ 2 *
          ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2 ∂μ)
  -- Pointwise identity: `evalPoint (m+1) i - prevBxIter (m+1) i = γ_m • (xIter (m+1) i - evalPoint
  -- m i)`
  have hpt : ∀ (S : SampleSpace T M K_avg Z) (i : Fin M),
      ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i -
          prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i‖ ^ 2 ≤
        2 * gammaSched m ^ 2 *
          (‖xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar‖ ^ 2 +
            ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar‖ ^ 2) := by
    intro S i
    conv_lhs => rw [evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync]
    rw [prevBxIter_succ g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S hm1 hmT i,
      bxIter_succ_eq_evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S hm1 hmT i]
    have hsub :
        gammaSched m • xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i +
            (1 - gammaSched m) •
              evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i -
            evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i =
          gammaSched m •
            ((xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar) -
              (evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar)) := by
      rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (gammaSched_nonneg m), mul_pow]
    have h2 := norm_sub_sq_le_two
      (xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar)
      (evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar)
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (gammaSched m))
    linarith
  -- Integrability
  have hrun_cur := memLp_localMixVRRun (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hg0 K_loc hKavg (etaSched η) betaSched gammaSched m
  have hrun_prev := memLp_localMixVRRun (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hg0 K_loc hKavg (etaSched η) betaSched gammaSched (m - 1)
  have hq_cur := fun i => memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hLipF hg0 K_loc hKavg (etaSched η) betaSched gammaSched (m + 1) i
  have hq_prev := fun i => memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hLipF hg0 K_loc hKavg (etaSched η) betaSched gammaSched m i
  -- Integrate `hpt` and average over `i`
  have havg_int :
      (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i -
                prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i‖ ^ 2 ∂μ ≤
        2 * gammaSched m ^ 2 *
          ((M : ℝ)⁻¹ * ∑ i : Fin M,
              ∫ S, ‖xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m +
                1) i - xStar‖ ^ 2
                ∂μ +
            (M : ℝ)⁻¹ * ∑ i : Fin M,
              ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar‖ ^ 2
                ∂μ) := by
    have hworker : ∀ i : Fin M,
        ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i -
              prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i‖ ^ 2 ∂μ ≤
          2 * gammaSched m ^ 2 *
            (∫ S, ‖xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar‖ ^ 2
                ∂μ +
              ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar‖ ^ 2
                ∂μ) := by
      intro i
      have hi_l : Integrable (fun S =>
          ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i -
            prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i‖ ^ 2) μ :=
        ((hq_cur i).1.sub (hrun_cur.2.2.1 i)).integrable_norm_pow (by norm_num)
      have hi_x : Integrable (fun S =>
          ‖xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar‖ ^ 2) μ :=
        ((hrun_cur.1 i).sub (memLp_const _)).integrable_norm_pow (by norm_num)
      have hi_e : Integrable (fun S =>
          ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar‖ ^ 2) μ :=
        ((hq_prev i).1.sub (memLp_const _)).integrable_norm_pow (by norm_num)
      have hi_sum : Integrable (fun S =>
          ‖xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar‖ ^ 2 +
            ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar‖ ^ 2) μ :=
        hi_x.add hi_e
      have hmono := integral_mono hi_l (hi_sum.const_mul (2 * gammaSched m ^ 2)) fun S => hpt S i
      rwa [integral_const_mul, integral_add hi_x hi_e] at hmono
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hworker i
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hMpos.le)
    linarith
  -- Bound both distance averages by `B` via `lemma_dist_alpha`
  have hmono_B : ∀ s : ℕ, s ≤ t →
      (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (s : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                ∂μ) ≤ B := by
    intro s hst
    have hsR : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 hst
    have hsum_le :
        ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                ∂μ) ≤
          (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                ∂μ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hst)
          fun _ _ _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
        (by positivity)
    have hsum_nn :
        0 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
          (k : ℝ) ^ 2 *
            ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    simp only [B]
    gcongr
  have hdx : (M : ℝ)⁻¹ * ∑ i : Fin M,
      ∫ S, ‖xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar‖ ^ 2 ∂μ ≤
        B :=
    (lemma_dist_alpha hM hL hconv hf hLipF hmin hg_meas hLip hg0 K_loc hKavg hη hα hηL betaSched
      (by omega) (by omega)).1.trans (hmono_B (m + 1) hτt)
  have hde : (M : ℝ)⁻¹ * ∑ i : Fin M,
      ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar‖ ^ 2 ∂μ ≤
        B := by
    have hbx_bd := (lemma_dist_alpha hM hL hconv hf hLipF hmin hg_meas hLip hg0 K_loc hKavg hη hα
      hηL betaSched hm1 hmT).2.trans (hmono_B m (by omega))
    by_cases hsync_m : isSync K_loc m
    · simp only [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync_m, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMr, one_mul]
      have hbx_int : ∀ i : Fin M, Integrable (fun S =>
          ‖bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar‖ ^ 2) μ :=
        fun i => ((hrun_prev.2.1 i).sub (memLp_const _)).integrable_norm_pow (by norm_num)
      have havg_lp : Integrable (fun S =>
          ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar‖ ^ 2) μ :=
        (((memLp_finsetSum Finset.univ fun i _ => hrun_prev.2.1 i).const_smul _).sub
          (memLp_const _)).integrable_norm_pow (by norm_num)
      have hjens : ∫ S, ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar‖ ^ 2
          ∂μ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ S, ‖bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i -
            xStar‖ ^ 2 ∂μ := by
        rw [← integral_finsetSum _ fun i _ => hbx_int i, ← integral_const_mul]
        refine integral_mono havg_lp
          ((integrable_finsetSum Finset.univ fun i _ => hbx_int i).const_mul _) fun S => ?_
        have hre : bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar =
            (M : ℝ)⁻¹ • ∑ i : Fin M,
              (bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar) := by
          rw [bxAvg_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M xStar, smul_sub, smul_smul,
            inv_mul_cancel₀ hMr, one_smul]
        rw [hre]
        exact norm_sq_avg_le hM _
      exact hjens.trans hbx_bd
    · simp only [evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync_m]
      exact hbx_bd
  -- Finally `(m : ℝ)² * (2 * gammaSched m² * (2 * B)) ≤ 16 * B` since `m * gammaSched m = 2m/(m+2)
  -- ≤ 2`
  have hB_nn : 0 ≤ B := add_nonneg (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))))
  have hmg : (m : ℝ) ^ 2 * gammaSched m ^ 2 ≤ 4 := by
    rw [gammaSched_eq_div]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have h1 : (m : ℝ) * (2 / ((m : ℝ) + 2)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hpos]; linarith
    have h2 : ((m : ℝ) * (2 / ((m : ℝ) + 2))) ^ 2 ≤ 2 ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) h1 2
    linarith [show ((m : ℝ) * (2 / ((m : ℝ) + 2))) ^ 2 = (m : ℝ) ^ 2 * (2 / ((m : ℝ) + 2)) ^ 2 by
      ring]
  rw [Nat.add_sub_cancel]
  have h1 := mul_le_mul_of_nonneg_left (havg_int.trans
    (mul_le_mul_of_nonneg_left (add_le_add hdx hde) (by positivity))) (sq_nonneg (m : ℝ))
  have h2 : (m : ℝ) ^ 2 * (2 * gammaSched m ^ 2 * (B + B)) =
      4 * ((m : ℝ) ^ 2 * gammaSched m ^ 2) * B := by ring
  rw [h2] at h1
  nlinarith

/-- Bound on `(τ - 1)² (1 / M) ∑_i E‖evalPoint τ i - prevBxIter τ i‖²` at a synchronization step
`2 ≤ τ ≤ T` (`main.tex:1188-1205`, combining `avg_norm_sq_sub_eq_add` and `lemma_diff_alpha`). -/
private theorem step_diff_isSync_le {T M K_avg : ℕ} (hM : 0 < M) {D : Measure Z}
    [IsProbabilityMeasure D] {g : E → Z → E} {f : E → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hLipF : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η α : ℝ} (hη : 0 < η) (hα : 2 ≤ α)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    {τ t : ℕ} (hτ2 : 2 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (hsync : isSync K_loc τ) :
    ((τ - 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
              prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
          ∂sampleMeasure T M K_avg D) ≤
      (16 + 4 * (K_loc : ℝ) ^ 2) * ((α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                ∂sampleMeasure T M K_avg D)) := by
  set μ := sampleMeasure T M K_avg D
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hα1 : 0 < α - 1 := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ τ)
  have hm1 : 1 ≤ m := by omega
  have hmT : m ≤ T := by omega
  set B : ℝ := (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
    (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
      ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
        (k : ℝ) ^ 2 *
          ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2 ∂μ)
  have hB_nn : 0 ≤ B := add_nonneg (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))))
  have hmono_B : ∀ s : ℕ, s ≤ t →
      (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (s : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                ∂μ) ≤ B := by
    intro s hst
    have hsR : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 hst
    have hsum_le :
        ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                ∂μ) ≤
          (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                ∂μ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hst)
          fun _ _ _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
        (by positivity)
    have hsum_nn :
        0 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
          (k : ℝ) ^ 2 *
            ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    simp only [B]
    gcongr
  -- Step A: bound `m² E‖bxAvg (m+1) - bxAvg m‖² ≤ 16 B`
  have hrun_cur := memLp_localMixVRRun (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hg0 K_loc hKavg (etaSched η) betaSched gammaSched m
  have hrun_prev := memLp_localMixVRRun (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hg0 K_loc hKavg (etaSched η) betaSched gammaSched (m - 1)
  have hbxAvg_cur_lp : MemLp (fun S =>
      bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1)) 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ => hrun_cur.2.1 i).const_smul _
  have hbxAvg_prev_lp : MemLp (fun S =>
      bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m) 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ => hrun_prev.2.1 i).const_smul _
  have hxAvg_cur_lp : MemLp (fun S =>
      xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1)) 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ => hrun_cur.1 i).const_smul _
  have havg_step :
      (m : ℝ) ^ 2 *
        ∫ S, ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
              bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2 ∂μ ≤ 16 * B := by
    have hpt : ∀ S : SampleSpace T M K_avg Z,
        ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
            bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2 ≤
          2 * gammaSched m ^ 2 *
            (‖xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) - xStar‖ ^ 2 +
              ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar‖ ^ 2) := by
      intro S
      rw [bxAvg_succ hM g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S hm1 hmT]
      have hsub :
          gammaSched m • xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) +
              (1 - gammaSched m) • bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m -
              bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m =
            gammaSched m •
              ((xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) - xStar) -
                (bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar)) := by
        rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (gammaSched_nonneg m), mul_pow]
      have h2 := norm_sub_sq_le_two
        (xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) - xStar)
        (bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar)
      have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (gammaSched m))
      linarith
    have hi_l : Integrable (fun S =>
        ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
          bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2) μ :=
      (hbxAvg_cur_lp.sub hbxAvg_prev_lp).integrable_norm_pow (by norm_num)
    have hi_x : Integrable (fun S =>
        ‖xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) - xStar‖ ^ 2) μ :=
      (hxAvg_cur_lp.sub (memLp_const _)).integrable_norm_pow (by norm_num)
    have hi_b : Integrable (fun S =>
        ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar‖ ^ 2) μ :=
      (hbxAvg_prev_lp.sub (memLp_const _)).integrable_norm_pow (by norm_num)
    have hi_sum : Integrable (fun S =>
        ‖xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) - xStar‖ ^ 2 +
          ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar‖ ^ 2) μ :=
      hi_x.add hi_b
    have hint := integral_mono hi_l (hi_sum.const_mul (2 * gammaSched m ^ 2)) hpt
    rw [integral_const_mul, integral_add hi_x hi_b] at hint
    -- Bound `E‖xAvg (m+1) - xStar‖² ≤ B` and `E‖bxAvg m - xStar‖² ≤ B`
    have hx_int : ∀ i : Fin M, Integrable (fun S =>
        ‖xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar‖ ^ 2) μ :=
      fun i => ((hrun_cur.1 i).sub (memLp_const _)).integrable_norm_pow (by norm_num)
    have hbx_int : ∀ i : Fin M, Integrable (fun S =>
        ‖bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar‖ ^ 2) μ :=
      fun i => ((hrun_prev.2.1 i).sub (memLp_const _)).integrable_norm_pow (by norm_num)
    have hx_le : ∫ S, ‖xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m +
      1) - xStar‖ ^ 2
        ∂μ ≤ B := by
      have hjens : ∫ S, ‖xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
          xStar‖ ^ 2 ∂μ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ S, ‖xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar‖ ^ 2
            ∂μ := by
        rw [← integral_finsetSum _ fun i _ => hx_int i, ← integral_const_mul]
        refine integral_mono hi_x
          ((integrable_finsetSum Finset.univ fun i _ => hx_int i).const_mul _) fun S => ?_
        have hre : xAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) - xStar =
            (M : ℝ)⁻¹ • ∑ i : Fin M,
              (xIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) i - xStar) := by
          rw [xAvg_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M xStar, smul_sub, smul_smul,
            inv_mul_cancel₀ hMr, one_smul]
        rw [hre]; exact norm_sq_avg_le hM _
      exact hjens.trans ((lemma_dist_alpha hM hL hconv hf hLipF hmin hg_meas hLip hg0 K_loc hKavg
        hη hα hηL betaSched (by omega) (by omega)).1.trans (hmono_B (m + 1) hτt))
    have hb_le : ∫ S, ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar‖ ^ 2
        ∂μ ≤ B := by
      have hjens : ∫ S, ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m -
          xStar‖ ^ 2 ∂μ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ S, ‖bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i -
            xStar‖ ^ 2 ∂μ := by
        rw [← integral_finsetSum _ fun i _ => hbx_int i, ← integral_const_mul]
        refine integral_mono hi_b
          ((integrable_finsetSum Finset.univ fun i _ => hbx_int i).const_mul _) fun S => ?_
        have hre : bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m - xStar =
            (M : ℝ)⁻¹ • ∑ i : Fin M,
              (bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i - xStar) := by
          rw [bxAvg_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M xStar, smul_sub, smul_smul,
            inv_mul_cancel₀ hMr, one_smul]
        rw [hre]; exact norm_sq_avg_le hM _
      exact hjens.trans ((lemma_dist_alpha hM hL hconv hf hLipF hmin hg_meas hLip hg0 K_loc hKavg
        hη hα hηL betaSched hm1 hmT).2.trans (hmono_B m (by omega)))
    have hmg : (m : ℝ) ^ 2 * gammaSched m ^ 2 ≤ 4 := by
      rw [gammaSched_eq_div]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
      have h1 : (m : ℝ) * (2 / ((m : ℝ) + 2)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hpos]; linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show ((m : ℝ) * (2 / ((m : ℝ) + 2))) ^ 2 =
        (m : ℝ) ^ 2 * (2 / ((m : ℝ) + 2)) ^ 2 by ring]
    have h1 := mul_le_mul_of_nonneg_left
      (hint.trans (mul_le_mul_of_nonneg_left (add_le_add hx_le hb_le) (by positivity)))
      (sq_nonneg (m : ℝ))
    have h2 : (m : ℝ) ^ 2 * (2 * gammaSched m ^ 2 * (B + B)) =
        4 * ((m : ℝ) ^ 2 * gammaSched m ^ 2) * B := by ring
    rw [h2] at h1
    nlinarith
  -- Step B: split `evalPoint (m+1) i - prevBxIter (m+1) i` into `bxAvg (m+1) - bxAvg m` + drift
  rw [Nat.add_sub_cancel]
  simp only [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync]
  simp_rw [prevBxIter_succ g K_loc hKavg (etaSched η) betaSched gammaSched x₀ _ hm1 hmT]
  by_cases hsync_m : isSync K_loc m
  · simp only [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync_m, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMr, one_mul]
    have hnn : 0 ≤ 4 * (K_loc : ℝ) ^ 2 * B := by positivity
    linarith
  · simp only [evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync_m]
    have hdecomp_pt : ∀ S : SampleSpace T M K_avg Z,
        (M : ℝ)⁻¹ * ∑ i : Fin M,
            ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
              bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i‖ ^ 2 =
          (M : ℝ)⁻¹ * ∑ i : Fin M,
              ‖bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i -
                bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2 +
            ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
              bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2 := by
      intro S
      have h1 := avg_norm_sq_sub_eq_add hM
        (fun i => bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i)
        (bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1))
      simp only [norm_sub_rev (bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1))]
      exact h1
    have hi_lhs : ∀ i : Fin M, Integrable (fun S =>
        ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
          bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i‖ ^ 2) μ := fun i =>
      (hbxAvg_cur_lp.sub (hrun_prev.2.1 i)).integrable_norm_pow (by norm_num)
    have hi_drift : ∀ i : Fin M, Integrable (fun S =>
        ‖bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i -
          bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2) μ := fun i =>
      ((hrun_prev.2.1 i).sub hbxAvg_prev_lp).integrable_norm_pow (by norm_num)
    have hi_step : Integrable (fun S =>
        ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
          bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2) μ :=
      (hbxAvg_cur_lp.sub hbxAvg_prev_lp).integrable_norm_pow (by norm_num)
    have hdecomp_int :
        (M : ℝ)⁻¹ * ∑ i : Fin M,
            ∫ S, ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
                  bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i‖ ^ 2 ∂μ =
          (M : ℝ)⁻¹ * ∑ i : Fin M,
              ∫ S, ‖bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i -
                    bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2 ∂μ +
            ∫ S, ‖bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S (m + 1) -
                  bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2 ∂μ := by
      rw [← integral_finsetSum _ fun i _ => hi_lhs i, ← integral_const_mul,
        ← integral_finsetSum _ fun i _ => hi_drift i, ← integral_const_mul,
        ← integral_add ((integrable_finsetSum Finset.univ fun i _ => hi_drift i).const_mul _)
          hi_step]
      exact integral_congr_ae (Filter.Eventually.of_forall hdecomp_pt)
    have hdrift_bd :
        (m : ℝ) ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
            ∫ S, ‖bxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m i -
                  bxAvg g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S m‖ ^ 2 ∂μ) ≤
          4 * (K_loc : ℝ) ^ 2 * B := by
      have hd := lemma_diff_alpha hM hL hconv hf hLipF hmin hg_meas hLip hg0 K_loc hKavg hη hα
        hηL betaSched hm1 hmT
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hmul := mul_le_mul_of_nonneg_left hd (sq_nonneg (m : ℝ))
      have hcancel : (m : ℝ) ^ 2 * (4 * (K_loc : ℝ) ^ 2 *
          ((α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
            (α ^ 2 / (α - 1)) * η ^ 2 * (m : ℝ) *
              ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 m,
                (k : ℝ) ^ 2 *
                  ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                    ∂μ)) / (m : ℝ) ^ 2) =
          4 * (K_loc : ℝ) ^ 2 *
            ((α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
              (α ^ 2 / (α - 1)) * η ^ 2 * (m : ℝ) *
                ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 m,
                  (k : ℝ) ^ 2 *
                  ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                      ∂μ)) := by field_simp
      rw [hcancel] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left (hmono_B m (by omega)) (by positivity))
    rw [hdecomp_int, mul_add]
    linarith

/-- Pure finite-sum aggregation helper for `lemma_error_bound_general`: given a per-step bound
`A τ ≤ (1 + c) σ² + (1 + c⁻¹) σ_L² D_alpha · coeff(τ)` on `1 ≤ τ ≤ s`, sums the synced prefix
`Icc 1 s0` (weighted by `M⁻¹`) and tail `Icc (s0 + 1) s` into the `W`-weighted bound. -/
private theorem xi_block_sum_bound_aux {M K_loc K_avg s t : ℕ} (hM : 0 < M)
    (hKavg_ge1 : (1 : ℝ) ≤ (K_avg : ℝ)) (hKloc_le : (K_loc : ℝ) ≤ (K_avg : ℝ))
    (hst : s ≤ t) {c σ σ_L D_alpha : ℝ} (hc : 0 < c) (hD_nn : 0 ≤ D_alpha)
    {A : ℕ → ℝ}
    (hA : ∀ τ ∈ Finset.Icc 1 s,
      A τ ≤ (1 + c) * σ ^ 2 + (1 + c⁻¹) * σ_L ^ 2 * D_alpha *
        (if isSync K_loc τ then (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) else 16)) :
    (M : ℝ)⁻¹ * ∑ τ ∈ Finset.Icc 1 (lastSync K_loc s), A τ +
        ∑ τ ∈ Finset.Icc (lastSync K_loc s + 1) s, A τ ≤
      (2 * (K_loc : ℝ) + 3 * (t : ℝ) / (M : ℝ)) * (((1 + c) / 2) * σ ^ 2) +
        8 * (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (2 * (K_loc : ℝ) + 3 * (t : ℝ) / (M : ℝ)) := by
  set s0 := lastSync K_loc s
  set W : ℝ := 2 * (K_loc : ℝ) + 3 * (t : ℝ) / (M : ℝ)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hs0_le : s0 ≤ s := lastSync_le K_loc s
  have hblock1 :
      (M : ℝ)⁻¹ * ∑ τ ∈ Finset.Icc 1 s0, A τ ≤
        (1 + c) * ((s0 : ℝ) / (M : ℝ)) * σ ^ 2 +
          (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (24 * (s0 : ℝ) / (M : ℝ)) := by
    have hsum1 := Finset.sum_le_sum fun τ (hτ : τ ∈ Finset.Icc 1 s0) =>
      hA τ (Finset.Icc_subset_Icc_right hs0_le hτ)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum1
    have hcoeff_sum :
        ∑ τ ∈ Finset.Icc 1 s0,
            (if isSync K_loc τ then (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) else 16) ≤
          24 * (s0 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 s0) (isSync K_loc)]
      have hsync_sum :
          ∑ τ ∈ (Finset.Icc 1 s0).filter (fun τ => isSync K_loc τ),
              (if isSync K_loc τ then (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) else 16) =
            (numSyncs K_loc s : ℝ) * ((16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ)) := by
        have hcongr : ∀ τ ∈ (Finset.Icc 1 s0).filter (fun τ => isSync K_loc τ),
            (if isSync K_loc τ then (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) else 16) =
              (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) := fun τ hτ => by
          simp [(Finset.mem_filter.1 hτ).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_filter_isSync_lastSync,
          nsmul_eq_mul]
      have hnonsync_sum :
          ∑ τ ∈ (Finset.Icc 1 s0).filter (fun τ => ¬ isSync K_loc τ),
              (if isSync K_loc τ then (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) else 16) =
            ((numSyncs K_loc s * K_loc : ℕ) : ℝ) * 16 := by
        have hcongr : ∀ τ ∈ (Finset.Icc 1 s0).filter (fun τ => ¬ isSync K_loc τ),
            (if isSync K_loc τ then (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) else 16) = 16 :=
          fun τ hτ => by simp [(Finset.mem_filter.1 hτ).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_filter_not_isSync_lastSync,
          nsmul_eq_mul]
      rw [hsync_sum, hnonsync_sum, Nat.cast_mul]
      have hfrac : (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) ≤ 16 + 4 * (K_loc : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < K_avg)]
        have hKloc0 : (0 : ℝ) ≤ K_loc := Nat.cast_nonneg K_loc
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg (numSyncs K_loc s))
      have hs0_cast : (s0 : ℝ) = (numSyncs K_loc s : ℝ) * ((K_loc : ℝ) + 1) := by
        simp only [s0, lastSync_eq]; push_cast; rfl
      rw [hs0_cast]
      have hns0 : (0 : ℝ) ≤ numSyncs K_loc s := Nat.cast_nonneg _
      have hkl0 : (0 : ℝ) ≤ K_loc := Nat.cast_nonneg _
      nlinarith
    have hsc := mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.2 hMpos.le)
    have hmul_D := mul_le_mul_of_nonneg_left hcoeff_sum (by positivity :
      0 ≤ (1 + c⁻¹) * σ_L ^ 2 * D_alpha)
    have hsc2 := mul_le_mul_of_nonneg_left hmul_D (inv_nonneg.2 hMpos.le)
    have hre1 : (M : ℝ)⁻¹ * ((s0 : ℝ) * ((1 + c) * σ ^ 2)) =
        (1 + c) * ((s0 : ℝ) / (M : ℝ)) * σ ^ 2 := by ring
    have hre2 : (M : ℝ)⁻¹ * ((1 + c⁻¹) * σ_L ^ 2 * D_alpha * (24 * (s0 : ℝ))) =
        (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (24 * (s0 : ℝ) / (M : ℝ)) := by ring
    rw [mul_add, hre1] at hsc
    linarith only [hsc, hsc2, hre2]
  have hblock2 :
      ∑ τ ∈ Finset.Icc (s0 + 1) s, A τ ≤
        (1 + c) * ((s - s0 : ℕ) : ℝ) * σ ^ 2 +
          (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (16 * ((s - s0 : ℕ) : ℝ)) := by
    have hsum2 : ∀ τ ∈ Finset.Icc (s0 + 1) s,
        A τ ≤ (1 + c) * σ ^ 2 + (1 + c⁻¹) * σ_L ^ 2 * D_alpha * 16 := by
      intro τ hτ
      have hns : ¬ isSync K_loc τ :=
        not_isSync_of_gt_lastSync (by have := (Finset.mem_Icc.1 hτ).1; omega)
          (Finset.mem_Icc.1 hτ).2
      have hb := hA τ (Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hτ).1; omega,
        (Finset.mem_Icc.1 hτ).2⟩)
      simpa [hns] using hb
    have hsum := Finset.sum_le_sum hsum2
    have hcard : (Finset.Icc (s0 + 1) s).card = s - s0 := by
      rw [Nat.card_Icc]; omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    have hring : ((s - s0 : ℕ) : ℝ) * ((1 + c) * σ ^ 2 + (1 + c⁻¹) * σ_L ^ 2 * D_alpha * 16) =
        (1 + c) * ((s - s0 : ℕ) : ℝ) * σ ^ 2 +
          (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (16 * ((s - s0 : ℕ) : ℝ)) := by ring
    linarith only [hsum, hring]
  have hss0 : ((s - s0 : ℕ) : ℝ) ≤ (K_loc : ℝ) := Nat.cast_le.2 (sub_lastSync_le K_loc s)
  have hs0t : (s0 : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 (hs0_le.trans hst)
  have hstep1_le : (1 + c) * ((s - s0 : ℕ) : ℝ) * σ ^ 2 +
      (1 + c) * ((s0 : ℝ) / (M : ℝ)) * σ ^ 2 ≤ W * (((1 + c) / 2) * σ ^ 2) := by
    have hW_ge : (s - s0 : ℕ) + (s0 : ℝ) / (M : ℝ) ≤ W / 2 := by
      simp only [W]
      have hdiv : (s0 : ℝ) / (M : ℝ) ≤ (t : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hs0t hMpos.le
      have htm0 : (0 : ℝ) ≤ (t : ℝ) / (M : ℝ) := by positivity
      have h3 : 3 * (t : ℝ) / (M : ℝ) = 3 * ((t : ℝ) / (M : ℝ)) := by ring
      linarith only [hss0, hdiv, htm0, h3]
    have hmul := mul_le_mul_of_nonneg_left hW_ge (by positivity : 0 ≤ (1 + c) * σ ^ 2)
    have hring1 : (1 + c) * σ ^ 2 * (((s - s0 : ℕ) : ℝ) + (s0 : ℝ) / (M : ℝ)) =
        (1 + c) * ((s - s0 : ℕ) : ℝ) * σ ^ 2 + (1 + c) * ((s0 : ℝ) / (M : ℝ)) * σ ^ 2 := by
      ring
    have hring2 : (1 + c) * σ ^ 2 * (W / 2) = W * (((1 + c) / 2) * σ ^ 2) := by ring
    linarith only [hmul, hring1, hring2]
  have hstep2_le :
      (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (16 * ((s - s0 : ℕ) : ℝ)) +
        (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (24 * (s0 : ℝ) / (M : ℝ)) ≤
      8 * (1 + c⁻¹) * σ_L ^ 2 * D_alpha * W := by
    have hW_ge : 16 * ((s - s0 : ℕ) : ℝ) + 24 * (s0 : ℝ) / (M : ℝ) ≤ 8 * W := by
      simp only [W]
      have hdiv : (s0 : ℝ) / (M : ℝ) ≤ (t : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hs0t hMpos.le
      have h3 : 3 * (t : ℝ) / (M : ℝ) = 3 * ((t : ℝ) / (M : ℝ)) := by ring
      have h24 : 24 * (s0 : ℝ) / (M : ℝ) = 24 * ((s0 : ℝ) / (M : ℝ)) := by ring
      linarith only [hss0, hdiv, h3, h24]
    have hmul := mul_le_mul_of_nonneg_left hW_ge
      (by positivity : 0 ≤ (1 + c⁻¹) * σ_L ^ 2 * D_alpha)
    have hring1 : (1 + c⁻¹) * σ_L ^ 2 * D_alpha *
          (16 * ((s - s0 : ℕ) : ℝ) + 24 * (s0 : ℝ) / (M : ℝ)) =
        (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (16 * ((s - s0 : ℕ) : ℝ)) +
          (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (24 * (s0 : ℝ) / (M : ℝ)) := by ring
    have hring2 : (1 + c⁻¹) * σ_L ^ 2 * D_alpha * (8 * W) =
        8 * (1 + c⁻¹) * σ_L ^ 2 * D_alpha * W := by ring
    linarith only [hmul, hring1, hring2]
  linarith only [hblock1, hblock2, hstep1_le, hstep2_le]

/-- Per-step bound on `(1/M) ∑_i E‖ξ_τ^(i)‖²` used inside `lemma_error_bound_general`. -/
private theorem xi_step_bound_aux {T M K_loc K_avg : ℕ} (hM : 0 < M) (hKavg : 0 < K_avg)
    {D : Measure Z} [IsProbabilityMeasure D] {g : E → Z → E} {f : E → ℝ} {L : ℝ≥0}
    {x₀ xStar : E} {σ σ_L : ℝ} (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hLipF : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (hg_meas : Measurable (Function.uncurry g)) (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D) (hunbiased : ∀ x, ∫ z, g x z ∂D = ∇ f x)
    (hvar : ∀ x, ∫ z, ‖g x z - ∇ f x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hsigL : ∀ x y, ∫ z, ‖(g x z - ∇ f x) - (g y z - ∇ f y)‖ ^ 2 ∂D ≤ σ_L ^ 2 * ‖x - y‖ ^ 2)
    {η c α : ℝ} (hη : 0 < η) (hc : 0 < c) (hα : 2 ≤ α)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    {τ t : ℕ} (hτ1 : 1 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) :
    let μ := sampleMeasure T M K_avg D
    let D_alpha : ℝ := (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
      (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
        ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
          (k : ℝ) ^ 2 *
            ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2 ∂μ)
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖xiIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ ≤
      (1 + c) * σ ^ 2 +
        (1 + c⁻¹) * σ_L ^ 2 * D_alpha *
          (if isSync K_loc τ then (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) else 16) := by
  intro μ D_alpha
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hKavg_ge1 : (1 : ℝ) ≤ (K_avg : ℝ) := by exact_mod_cast hKavg
  have hτT : τ ≤ T := hτt.trans htT
  have hα1 : 0 < α - 1 := by linarith
  have hD_nn : 0 ≤ D_alpha :=
    add_nonneg (by positivity)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))))
  have hworker_xi : ∀ i : Fin M,
      ∫ S, ‖xiIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ ≤
        (1 + c) * ∫ S,
          ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ +
          (1 + c⁻¹) * ((τ - 1 : ℕ) : ℝ) ^ 2 *
            ∫ S, ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                  vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
              ∂μ := by
    intro i
    have hq := memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
      hg_meas hLip hLipF hg0 K_loc hKavg (etaSched η) betaSched gammaSched τ i
    have hi_xi : Integrable (fun S =>
        ‖xiIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2) μ :=
      hq.2.2.2.2.integrable_norm_pow (by norm_num)
    have hi_v : Integrable (fun S =>
        ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2) μ :=
      hq.2.2.1.integrable_norm_pow (by norm_num)
    have hi_vd : Integrable (fun S =>
        ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
          vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2) μ :=
      (hq.2.2.1.sub hq.2.2.2.1).integrable_norm_pow (by norm_num)
    have hpt : ∀ S : SampleSpace T M K_avg Z,
        ‖xiIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ≤
          (1 + c) * ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 +
            (1 + c⁻¹) * ((τ - 1 : ℕ) : ℝ) ^ 2 *
              ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 := by
      intro S
      have hre : xiIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i =
          vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i +
            ((τ - 1 : ℕ) : ℝ) •
              (vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i) := by
        rw [xiIter_eq_sub]
        have hcast : (τ : ℝ) = 1 + ((τ - 1 : ℕ) : ℝ) := by
          have : τ = 1 + (τ - 1) := by omega
          exact_mod_cast this
        rw [hcast, add_smul, one_smul, smul_sub]; abel
      rw [hre]
      have hng := norm_add_sq_le_param hc
        (vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i)
        (((τ - 1 : ℕ) : ℝ) •
          (vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
            vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i))
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow] at hng
      linarith only [hng]
    have hi_rhs : Integrable (fun S =>
        (1 + c) * ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 +
          (1 + c⁻¹) * ((τ - 1 : ℕ) : ℝ) ^ 2 *
            ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
              vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2) μ :=
      (hi_v.const_mul _).add (hi_vd.const_mul _)
    have hmono := integral_mono hi_xi hi_rhs hpt
    rwa [integral_add (hi_v.const_mul _) (hi_vd.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
  have hv_bd : (M : ℝ)⁻¹ * ∑ i : Fin M,
      ∫ S, ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ ≤
        σ ^ 2 := by
    have h1 : ∀ i : Fin M,
        ∫ S, ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ ≤
          σ ^ 2 := fun i => by
      have hb := integral_norm_sq_vIter_le hg_meas hLip hLipF hg0 hunbiased hvar K_loc hKavg
        (etaSched η) betaSched gammaSched hτ1 hτT i
      refine hb.trans ?_
      split_ifs
      · exact div_le_self (sq_nonneg σ) hKavg_ge1
      · exact le_rfl
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hMpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hMr, one_mul] at hscaled
    exact hscaled
  have hvd_bd :
      ((τ - 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ S, ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
            ∂μ) ≤
        σ_L ^ 2 * D_alpha *
          (if isSync K_loc τ then (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) else 16) := by
    by_cases hτ_eq1 : τ = 1
    · subst hτ_eq1
      simp only [Nat.sub_self, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]
      split_ifs <;> positivity
    · have hτ2 : 2 ≤ τ := by omega
      have hsub : ∀ i : Fin M,
          ∫ S, ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
              ∂μ ≤
            (if isSync K_loc τ then σ_L ^ 2 / (K_avg : ℝ) else σ_L ^ 2) *
              ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                    prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
                ∂μ := fun i =>
        integral_norm_sq_vIter_sub_vTildeIter_le hg_meas hLip hLipF hg0 hunbiased hsigL
          K_loc hKavg (etaSched η) betaSched gammaSched hτ1 hτT i
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hsub i
      rw [← Finset.mul_sum] at hsum
      have hscaled := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hMpos.le)) (sq_nonneg ((τ - 1 : ℕ) : ℝ))
      by_cases hsync : isSync K_loc τ
      · simp only [hsync, ite_true] at hscaled ⊢
        have hstep := step_diff_isSync_le hM hL hconv hf_diff hLipF hmin hg_meas hLip hg0
          K_loc hKavg hη hα hηL hτ2 hτt htT hsync
        have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ σ_L ^ 2 / (K_avg : ℝ))
        have hre1 : ((τ - 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ)⁻¹ * (σ_L ^ 2 / (K_avg : ℝ) * ∑ i : Fin M,
            ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                  prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ)) =
            (σ_L ^ 2 / (K_avg : ℝ)) * (((τ - 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
              ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                    prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ)) :=
          by ring
        have hre2 : σ_L ^ 2 / (K_avg : ℝ) * ((16 + 4 * (K_loc : ℝ) ^ 2) * D_alpha) =
            σ_L ^ 2 * D_alpha * ((16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ)) := by ring
        linarith only [hscaled, hmul, hre1, hre2]
      · simp only [hsync, ite_false] at hscaled ⊢
        have hstep := step_diff_nonSync_le hM hL hconv hf_diff hLipF hmin hg_meas hLip hg0
          K_loc hKavg hη hα hηL hτ2 hτt htT hsync
        have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg σ_L)
        have hre1 : ((τ - 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ)⁻¹ * (σ_L ^ 2 * ∑ i : Fin M,
            ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                  prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ)) =
            σ_L ^ 2 * (((τ - 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
              ∫ S, ‖evalPoint g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
                    prevBxIter g K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ)) :=
          by ring
        have hre2 : σ_L ^ 2 * (16 * D_alpha) = σ_L ^ 2 * D_alpha * 16 := by ring
        linarith only [hscaled, hmul, hre1, hre2]
  have hsum_xi := Finset.sum_le_sum (s := Finset.univ) fun i _ => hworker_xi i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_xi
  have hsc := mul_le_mul_of_nonneg_left hsum_xi (inv_nonneg.2 hMpos.le)
  have h1 := mul_le_mul_of_nonneg_left hv_bd (by positivity : 0 ≤ 1 + c)
  have h2 := mul_le_mul_of_nonneg_left hvd_bd (by positivity : 0 ≤ 1 + c⁻¹)
  have hreA : (M : ℝ)⁻¹ * ((1 + c) * ∑ i : Fin M,
      ∫ S, ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ +
      (1 + c⁻¹) * ((τ - 1 : ℕ) : ℝ) ^ 2 * ∑ i : Fin M,
        ∫ S, ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
              vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ) =
      (1 + c) * ((M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ) +
      (1 + c⁻¹) * (((τ - 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖vIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i -
              vTildeIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ)) :=
    by ring
  linarith only [hsc, h1, h2, hreA]

/-- **Unified parameterized stochastic error bound** (generalizes repaired **Lemma 3.1**,
`lem:error-bound`): for `K_loc = kLoc (1/2) K`, `K_avg = kAvg (1/2) K` (`1 ≤ K`), any
`c > 0`, `α ≥ 2`, and `0 ≤ ρ < 1` satisfying
`8 (1 + c⁻¹) (α² / (α - 1)) σ_L² η² t² (2 K_loc + 3 t / M) ≤ ρ`,
and `0 < η` with `η ≤ 1 / (2 L k)` for all `1 ≤ k < T`, we have:
`(1 / M) ∑_i t² E‖ε_t^(i)‖² ≤
  ((2 K_loc + 3 t / M) / (1 - ρ)) · ((1 + c)/2 · σ² + 8(1 + c⁻¹)(α/(α-1)) σ_L² D_1²)`. -/
theorem lemma_error_bound_general {T M K : ℕ} (hM : 0 < M) (hK : 1 ≤ K) {D : Measure Z}
    [IsProbabilityMeasure D] {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ xStar : E} {σ σ_L : ℝ}
    (hL : 0 < (L : ℝ))
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D)
    (hconv : ConvexOn ℝ Set.univ (trueRisk f_stoch D))
    (hmin : ∀ y, trueRisk f_stoch D xStar ≤ trueRisk f_stoch D y)
    (hvar : ∀ x, ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hsigL : ∀ x y, ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
        (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
      σ_L ^ 2 * ‖x - y‖ ^ 2)
    {η c α ρ : ℝ} (hη : 0 < η) (hc : 0 < c) (hα : 2 ≤ α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hη_sig : 8 * (1 + c⁻¹) * (α ^ 2 / (α - 1)) * σ_L ^ 2 * η ^ 2 * (t : ℝ) ^ 2 *
      (2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ)) ≤ ρ) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        (t : ℝ) ^ 2 *
          ∫ S, ‖epsIter (fun x z => ∇ (fun u => f_stoch u z) x) (∇ (trueRisk f_stoch D))
              (kLoc (1 / 2 : ℝ) K) (kLoc_half_pos_kAvg hK) (etaSched η) betaSched gammaSched
              x₀ S t i‖ ^ 2
            ∂sampleMeasure T M (kAvg (1 / 2 : ℝ) K) D ≤
      ((2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ)) / (1 - ρ)) *
        (((1 + c) / 2) * σ ^ 2 + 8 * (1 + c⁻¹) * (α / (α - 1)) * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) := by
  set K_loc := kLoc (1 / 2 : ℝ) K
  set K_avg := kAvg (1 / 2 : ℝ) K
  have hKavg : 0 < K_avg := kLoc_half_pos_kAvg hK
  have hKavg_ge1 : (1 : ℝ) ≤ (K_avg : ℝ) := by exact_mod_cast hKavg
  have hKloc_le : (K_loc : ℝ) ≤ (K_avg : ℝ) := by exact_mod_cast kLoc_half_le_kAvg K
  set g : E → Z → E := fun x z => ∇ (fun u => f_stoch u z) x
  set f : E → ℝ := trueRisk f_stoch D
  have hf_diff : Differentiable ℝ f := differentiable_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0
  have hLipF : LipschitzWith L (∇ f) :=
    lipschitzWith_gradient_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0
  have hunbiased : ∀ x, ∫ z, g x z ∂D = ∇ f x := fun x =>
    (gradient_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0 x).symm
  set μ := sampleMeasure T M K_avg D
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hα1 : 0 < α - 1 := by linarith
  set W : ℝ := 2 * (K_loc : ℝ) + 3 * (t : ℝ) / (M : ℝ)
  set Eseq : ℕ → ℝ := fun s =>
    (M : ℝ)⁻¹ * ∑ i : Fin M,
      (s : ℝ) ^ 2 * ∫ S,
        ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S s i‖ ^ 2 ∂μ
  set D_alpha : ℝ := (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
    (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) * ∑ k ∈ Finset.Icc 1 t, Eseq k
  have hD_alpha_eq :
      D_alpha = (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S k i‖ ^ 2
                ∂μ) := by
    simp only [D_alpha, Eseq]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hD_nn : 0 ≤ D_alpha := by
    rw [hD_alpha_eq]
    exact add_nonneg (by positivity)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))))
  have hrec : ∀ s ∈ Finset.Icc 1 t,
      Eseq s ≤ W * (((1 + c) / 2) * σ ^ 2 +
          8 * (1 + c⁻¹) * (α / (α - 1)) * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) +
        (ρ / (t : ℝ)) * ∑ k ∈ Finset.Icc 1 t, Eseq k := by
    intro s hs
    have hst := (Finset.mem_Icc.1 hs).2
    have hsT : s ≤ T := hst.trans htT
    set s0 := lastSync K_loc s
    set A : ℕ → ℝ := fun τ => (M : ℝ)⁻¹ * ∑ i : Fin M,
      ∫ S, ‖xiIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2 ∂μ
    have hunroll :
        Eseq s = (M : ℝ)⁻¹ * ∑ τ ∈ Finset.Icc 1 s0, A τ + ∑ τ ∈ Finset.Icc (s0 + 1) s, A τ := by
      simp only [Eseq, A]
      have hunr : ∀ i : Fin M,
          (s : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S s i‖ ^ 2 ∂μ =
            ((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ τ ∈ Finset.Icc 1 s0,
                ∫ S, ‖xiIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ j‖ ^ 2
                  ∂μ +
              ∑ τ ∈ Finset.Icc (s0 + 1) s,
                ∫ S, ‖xiIter g (∇ f) K_loc hKavg (etaSched η) betaSched gammaSched x₀ S τ i‖ ^ 2
                  ∂μ := fun i =>
        lemma_unroll_error hM hg_meas hLip hLipF hg0 hunbiased K_loc hKavg
          (etaSched η) gammaSched hsT i
      simp_rw [hunr]
      rw [Finset.sum_add_distrib, mul_add]
      congr 1
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hMr, one_mul, Finset.sum_comm, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        ring
      · rw [Finset.sum_comm, Finset.mul_sum]
    have hA : ∀ τ ∈ Finset.Icc 1 s,
        A τ ≤ (1 + c) * σ ^ 2 + (1 + c⁻¹) * σ_L ^ 2 * D_alpha *
          (if isSync K_loc τ then (16 + 4 * (K_loc : ℝ) ^ 2) / (K_avg : ℝ) else 16) := by
      intro τ hτ
      have hstep := xi_step_bound_aux (K_loc := K_loc) hM hKavg hL hconv hf_diff hLipF hmin
        hg_meas hLip hg0 hunbiased hvar hsigL hη hc hα hηL (Finset.mem_Icc.1 hτ).1
        ((Finset.mem_Icc.1 hτ).2.trans hst) htT
      dsimp only at hstep
      rw [← hD_alpha_eq] at hstep
      exact hstep
    have hblocks := xi_block_sum_bound_aux hM hKavg_ge1 hKloc_le hst hc hD_nn hA
    have hE_sum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 t, Eseq k :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.2 hMpos.le)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _))
    have hcoef_le :
        8 * (1 + c⁻¹) * σ_L ^ 2 * ((α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ)) * W ≤ ρ / (t : ℝ) := by
      rw [le_div_iff₀ htpos]
      have hre : 8 * (1 + c⁻¹) * σ_L ^ 2 * (α ^ 2 / (α - 1) * η ^ 2 * (t : ℝ)) * W * (t : ℝ) =
          8 * (1 + c⁻¹) * (α ^ 2 / (α - 1)) * σ_L ^ 2 * η ^ 2 * (t : ℝ) ^ 2 * W := by ring
      rw [hre]
      exact hη_sig
    have hE_part := mul_le_mul_of_nonneg_right hcoef_le hE_sum_nn
    have hD_expand :
        8 * (1 + c⁻¹) * σ_L ^ 2 * D_alpha * W =
          W * (8 * (1 + c⁻¹) * (α / (α - 1)) * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) +
          (8 * (1 + c⁻¹) * σ_L ^ 2 * ((α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ)) * W) *
            ∑ k ∈ Finset.Icc 1 t, Eseq k := by
      simp only [D_alpha]; ring
    have hW_dist : W * (((1 + c) / 2) * σ ^ 2) +
        W * (8 * (1 + c⁻¹) * (α / (α - 1)) * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) =
        W * (((1 + c) / 2) * σ ^ 2 +
          8 * (1 + c⁻¹) * (α / (α - 1)) * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) := by ring
    linarith only [hunroll, hblocks, hD_expand, hE_part, hW_dist]
  have hfinal := lemma_generic_factor ht1 hρ0 hρ1 hrec (Finset.mem_Icc.2 ⟨ht1, le_rfl⟩)
  convert hfinal using 1
  ring

/-! ### Three concrete instantiations of repaired Lemma 3.1 (`lem:error-bound`) -/

/-- **Repaired Lemma 3.1 (`lem:error-bound`, `main.tex:634-641`) — exact stated RHS**:
under `η ≤ min(1 / (2 L t), 1 / (13 σ_L t √(2 K_loc + 3 t / M)))`, we obtain the exact
stated bound `(2 K_loc + 3 t / M) (2 σ² + 32 σ_L² D_1²)`. -/
theorem lemma_error_bound_exact_rhs {T M K : ℕ} (hM : 0 < M) (hK : 1 ≤ K) {D : Measure Z}
    [IsProbabilityMeasure D] {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ xStar : E} {σ σ_L : ℝ}
    (hL : 0 < (L : ℝ)) (hσL : 0 ≤ σ_L)
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D)
    (hconv : ConvexOn ℝ Set.univ (trueRisk f_stoch D))
    (hmin : ∀ y, trueRisk f_stoch D xStar ≤ trueRisk f_stoch D y)
    (hvar : ∀ x, ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hsigL : ∀ x y, ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
        (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
      σ_L ^ 2 * ‖x - y‖ ^ 2)
    {η : ℝ} (hη : 0 < η)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hη_sig : η * (13 * σ_L * (t : ℝ) *
      Real.sqrt (2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ))) ≤ 1) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        (t : ℝ) ^ 2 *
          ∫ S, ‖epsIter (fun x z => ∇ (fun u => f_stoch u z) x) (∇ (trueRisk f_stoch D))
              (kLoc (1 / 2 : ℝ) K) (kLoc_half_pos_kAvg hK) (etaSched η) betaSched gammaSched
              x₀ S t i‖ ^ 2
            ∂sampleMeasure T M (kAvg (1 / 2 : ℝ) K) D ≤
      2 * (kLoc (1 / 2 : ℝ) K : ℝ) * (2 * σ ^ 2 + 32 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) +
        3 * (t : ℝ) * (2 * σ ^ 2 + 32 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) / (M : ℝ) := by
  set W : ℝ := 2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ)
  have hW_nn : 0 ≤ W := by positivity
  have hsq : σ_L ^ 2 * η ^ 2 * (t : ℝ) ^ 2 * W ≤ 1 / 169 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ η * (13 * σ_L * (t : ℝ) * Real.sqrt W))
      hη_sig 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hW_nn] at h1
    linarith
  have hcond : 8 * (1 + ((3 / 2 : ℝ))⁻¹) * ((3 : ℝ) ^ 2 / ((3 : ℝ) - 1)) *
      σ_L ^ 2 * η ^ 2 * (t : ℝ) ^ 2 * W ≤ 60 / 169 := by
    have hcoef : 8 * (1 + ((3 / 2 : ℝ))⁻¹) * ((3 : ℝ) ^ 2 / ((3 : ℝ) - 1)) = 60 := by norm_num
    rw [hcoef]; linarith
  have hgen := lemma_error_bound_general hM hK hL hf_meas hg_meas hdiff hLip hf0 hg0 hconv hmin
    hvar hsigL hη (c := 3 / 2) (by norm_num) (α := 3) (by norm_num) (ρ := 60 / 169)
    (by norm_num) (by norm_num) hηL ht1 htT hcond
  refine hgen.trans ?_
  have h1 : (W / (1 - 60 / 169 : ℝ)) *
      (((1 + 3 / 2 : ℝ) / 2) * σ ^ 2 +
        8 * (1 + (3 / 2 : ℝ)⁻¹) * ((3 : ℝ) / (3 - 1)) * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) ≤
      W * (2 * σ ^ 2 + 32 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) := by
    have hsig_nn : 0 ≤ σ ^ 2 := sq_nonneg σ
    have hL_nn : 0 ≤ σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by positivity
    have hcalc : (W / (1 - 60 / 169 : ℝ)) *
        (((1 + 3 / 2 : ℝ) / 2) * σ ^ 2 +
          8 * (1 + (3 / 2 : ℝ)⁻¹) * ((3 : ℝ) / (3 - 1)) * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) =
        W * ((845 / 436 : ℝ) * σ ^ 2 + (3380 / 109 : ℝ) * (σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2)) := by
      ring
    rw [hcalc]
    refine mul_le_mul_of_nonneg_left ?_ hW_nn
    nlinarith
  have hre : W * (2 * σ ^ 2 + 32 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) =
      2 * (kLoc (1 / 2 : ℝ) K : ℝ) * (2 * σ ^ 2 + 32 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) +
        3 * (t : ℝ) * (2 * σ ^ 2 + 32 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) / (M : ℝ) := by
    simp only [W]; ring
  linarith

/-- **Repaired Lemma 3.1 (`lem:error-bound`) — exact `1 / (8 σ_L t √(...))` branch**:
keeping the paper's `1 / 8` noise step-size coefficient alongside the repaired `1 / (2 L t)`
smoothness step-size condition yields `(2 K_loc + 3 t / M) (6 σ² + 96 σ_L² D_1²)`. -/
theorem lemma_error_bound_exact_coeff {T M K : ℕ} (hM : 0 < M) (hK : 1 ≤ K) {D : Measure Z}
    [IsProbabilityMeasure D] {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ xStar : E} {σ σ_L : ℝ}
    (hL : 0 < (L : ℝ)) (hσL : 0 ≤ σ_L)
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D)
    (hconv : ConvexOn ℝ Set.univ (trueRisk f_stoch D))
    (hmin : ∀ y, trueRisk f_stoch D xStar ≤ trueRisk f_stoch D y)
    (hvar : ∀ x, ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hsigL : ∀ x y, ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
        (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
      σ_L ^ 2 * ‖x - y‖ ^ 2)
    {η : ℝ} (hη : 0 < η)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hη_sig : η * (8 * σ_L * (t : ℝ) *
      Real.sqrt (2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ))) ≤ 1) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        (t : ℝ) ^ 2 *
          ∫ S, ‖epsIter (fun x z => ∇ (fun u => f_stoch u z) x) (∇ (trueRisk f_stoch D))
              (kLoc (1 / 2 : ℝ) K) (kLoc_half_pos_kAvg hK) (etaSched η) betaSched gammaSched
              x₀ S t i‖ ^ 2
            ∂sampleMeasure T M (kAvg (1 / 2 : ℝ) K) D ≤
      (2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ)) *
        (6 * σ ^ 2 + 96 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) := by
  set W : ℝ := 2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ)
  have hW_nn : 0 ≤ W := by positivity
  have hsq : σ_L ^ 2 * η ^ 2 * (t : ℝ) ^ 2 * W ≤ 1 / 64 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ η * (8 * σ_L * (t : ℝ) * Real.sqrt W))
      hη_sig 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hW_nn] at h1
    linarith
  have hcond : 8 * (1 + (2 : ℝ)⁻¹) * ((2 : ℝ) ^ 2 / ((2 : ℝ) - 1)) *
      σ_L ^ 2 * η ^ 2 * (t : ℝ) ^ 2 * W ≤ 3 / 4 := by
    have hcoef : 8 * (1 + (2 : ℝ)⁻¹) * ((2 : ℝ) ^ 2 / ((2 : ℝ) - 1)) = 48 := by norm_num
    rw [hcoef]; linarith
  have hgen := lemma_error_bound_general hM hK hL hf_meas hg_meas hdiff hLip hf0 hg0 hconv hmin
    hvar hsigL hη (c := 2) (by norm_num) (α := 2) le_rfl (ρ := 3 / 4)
    (by norm_num) (by norm_num) hηL ht1 htT hcond
  refine hgen.trans ?_
  have heq : (W / (1 - 3 / 4 : ℝ)) *
      (((1 + 2 : ℝ) / 2) * σ ^ 2 +
        8 * (1 + (2 : ℝ)⁻¹) * ((2 : ℝ) / (2 - 1)) * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) =
      W * (6 * σ ^ 2 + 96 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) := by ring
  linarith

/-- Error bound tailored directly to **Theorem 3.2's exact step size** (`main.tex:651`):
under `η * (4 √6 σ_L t √(2 K_loc + 3 t / M)) ≤ 1` (automatically satisfied by Theorem 3.2's `η`),
`(1 / M) ∑_i t² E‖ε_t^(i)‖² ≤ 4 (σ² + 16 σ_L² D_1²) (2 K_loc + 3 t / M)`. -/
theorem lemma_error_bound_for_main {T M K : ℕ} (hM : 0 < M) (hK : 1 ≤ K) {D : Measure Z}
    [IsProbabilityMeasure D] {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ xStar : E} {σ σ_L : ℝ}
    (hL : 0 < (L : ℝ))
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D)
    (hconv : ConvexOn ℝ Set.univ (trueRisk f_stoch D))
    (hmin : ∀ y, trueRisk f_stoch D xStar ≤ trueRisk f_stoch D y)
    (hvar : ∀ x, ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hsigL : ∀ x y, ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
        (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
      σ_L ^ 2 * ‖x - y‖ ^ 2)
    {η : ℝ} (hη : 0 < η)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hη_sig : σ_L ^ 2 * η ^ 2 * (t : ℝ) ^ 2 *
      (2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ)) ≤ 1 / 96) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        (t : ℝ) ^ 2 *
          ∫ S, ‖epsIter (fun x z => ∇ (fun u => f_stoch u z) x) (∇ (trueRisk f_stoch D))
              (kLoc (1 / 2 : ℝ) K) (kLoc_half_pos_kAvg hK) (etaSched η) betaSched gammaSched
              x₀ S t i‖ ^ 2
            ∂sampleMeasure T M (kAvg (1 / 2 : ℝ) K) D ≤
      4 * (σ ^ 2 + 16 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) *
        (2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ)) := by
  set W : ℝ := 2 * (kLoc (1 / 2 : ℝ) K : ℝ) + 3 * (t : ℝ) / (M : ℝ)
  have hW_nn : 0 ≤ W := by positivity
  have hcond : 8 * (1 + (3 : ℝ)⁻¹) * ((2 : ℝ) ^ 2 / ((2 : ℝ) - 1)) *
      σ_L ^ 2 * η ^ 2 * (t : ℝ) ^ 2 * W ≤ 4 / 9 := by
    have hcoef : 8 * (1 + (3 : ℝ)⁻¹) * ((2 : ℝ) ^ 2 / ((2 : ℝ) - 1)) = 128 / 3 := by norm_num
    rw [hcoef]; linarith
  have hgen := lemma_error_bound_general hM hK hL hf_meas hg_meas hdiff hLip hf0 hg0 hconv hmin
    hvar hsigL hη (c := 3) (by norm_num) (α := 2) le_rfl (ρ := 4 / 9)
    (by norm_num) (by norm_num) hηL ht1 htT hcond
  refine hgen.trans ?_
  have hsig_nn : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hL_nn : 0 ≤ σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by positivity
  have hcalc : (W / (1 - 4 / 9 : ℝ)) *
      (((1 + 3 : ℝ) / 2) * σ ^ 2 +
        8 * (1 + (3 : ℝ)⁻¹) * ((2 : ℝ) / (2 - 1)) * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) =
      W * ((18 / 5 : ℝ) * σ ^ 2 + (192 / 5 : ℝ) * (σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2)) := by
    ring
  rw [hcalc]
  have h1 : (18 / 5 : ℝ) * σ ^ 2 + (192 / 5 : ℝ) * (σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) ≤
      4 * (σ ^ 2 + 16 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hW_nn
  linarith

end ErrorBoundEngine

end Papers.arxiv_2606_01128
