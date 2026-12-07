module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.LocalTaylorBounds

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Uniform Local Asymptotic Normality and Poisson Radon--Nikodym Ratio

Uniform LAN expansion on bounded local perturbations and tight `O_P(1)`
estimator sequences, together with exact absolute continuity and exponential log-likelihood
Radon--Nikodym density formulas for Poisson experiments under proportional exposure growth.

## Main declarations

* `Papers.arxiv_2610_03685.resid_norm_tight`: uniform tightness of centered `n^{-1/2}`-scaled
  Poisson count residuals.
* `Papers.arxiv_2610_03685.tendsto_uniform_lan_remainder`,
  `Papers.arxiv_2610_03685.tendsto_lan_at_tight_sequence`: uniform LAN and
  evaluation at tight `O_P(1)` sequences.
* `Papers.arxiv_2610_03685.poissonExperiment_eq_withDensity`,
  `Papers.arxiv_2610_03685.poissonExperiment_ac`,
  `Papers.arxiv_2610_03685.poissonExperiment_rnDeriv_eq_exp_logLik_sub`: exact Poisson
  absolute continuity and exponential log-likelihood Radon--Nikodym ratio.

## Source correspondence

* Appendix B.1 and Appendix B.3 in
  `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

section LANAndRadonNikodym

variable {m p : ℕ}

/-- Tightness of the `ℓ_1` norm of `n^{-1/2}`-scaled centered Poisson count residuals under `H_0`.
-/
lemma resid_norm_tight {M : MakehamModel m p} (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | K ≤ ∑ i : Fin m,
        |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|} < ε := by
  cases m with
  | zero =>
    refine ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
    have hempty : {d : Fin 0 → ℕ | (1 : ℝ) ≤ ∑ i : Fin 0,
        |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|} = ∅ := by
      ext d; simp
    rw [hempty, measureReal_empty]
    exact hε
  | succ m' =>
    let K : ℝ := (∑ i : Fin (m' + 1),
      Real.sqrt (M.eBar i * M.h i M.theta0 * (((m' + 1 : ℕ) : ℝ) / ε))) + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨K, hK_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let δ : Fin (m' + 1) → ℝ := fun i ↦
      Real.sqrt (M.eBar i * M.h i M.theta0 * (((m' + 1 : ℕ) : ℝ) / ε)) +
        1 / ((m' + 1 : ℕ) : ℝ)
    have hδ_pos (i : Fin (m' + 1)) : 0 < δ i := by positivity
    have hsum_δ : ∑ i : Fin (m' + 1), δ i = K := by
      simp only [δ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, K,
        mul_one_div, div_self (by positivity : ((m' + 1 : ℕ) : ℝ) ≠ 0)]
    have hsub : {d : Fin (m' + 1) → ℕ | K ≤ ∑ i : Fin (m' + 1),
          |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|} ⊆
        ⋃ i : Fin (m' + 1), {d : Fin (m' + 1) → ℕ | δ i ≤
          |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|} := by
      intro d hd
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hd ⊢
      by_contra hall
      push Not at hall
      have hlt : ∑ i : Fin (m' + 1),
          |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)| < K := by
        rw [← hsum_δ]
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall i
      linarith
    have heach (i : Fin (m' + 1)) : (poissonExperiment M n 0 M.theta0).real {d : Fin (m' + 1) → ℕ |
        δ i ≤ |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|} <
        ε / ((m' + 1 : ℕ) : ℝ) := by
      let r : ℝ≥0 := poissonRate M n 0 M.theta0 i
      have hr_coe : (r : ℝ) = (n : ℝ) * M.eBar i * M.h i M.theta0 := by
        rw [poissonRate_coe_of_nonneg M n 0 M.theta0 i
          (by rw [totalHazard_zero]; exact (hh_pos i).le), totalHazard_zero]
      have hmp : MeasurePreserving (fun d : Fin (m' + 1) → ℕ ↦ d i)
          (poissonExperiment M n 0 M.theta0) (poissonMeasure r) := by
        rw [poissonExperiment_def]
        exact measurePreserving_eval (fun j ↦ poissonMeasure (poissonRate M n 0 M.theta0 j)) i
      let X : ℕ → ℝ := fun k ↦ (k : ℝ) / Real.sqrt (n : ℝ)
      have hX_mem : MemLp X 2 (poissonMeasure r) := by
        have hm1 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure r) := by
          have hcast := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
          exact (memLp_map_measure_iff hcast.aestronglyMeasurable
            (by fun_prop : AEMeasurable (Nat.cast : ℕ → ℝ) (poissonMeasure r))).mp hcast
        simpa [X, div_eq_mul_inv, mul_comm] using hm1.const_mul ((Real.sqrt (n : ℝ))⁻¹)
      have hX_mean : (poissonMeasure r)[X] =
          (n : ℝ) * M.eBar i * M.h i M.theta0 / Real.sqrt (n : ℝ) := by
        change ∫ k : ℕ, (k : ℝ) / Real.sqrt (n : ℝ) ∂poissonMeasure r = _
        rw [integral_div, integral_natCast_poissonMeasure, hr_coe]
      have hX_var : variance X (poissonMeasure r) = M.eBar i * M.h i M.theta0 := by
        change variance (fun k : ℕ ↦ (k : ℝ) * (Real.sqrt (n : ℝ))⁻¹) (poissonMeasure r) = _
        rw [variance_mul_const, variance_natCast_poissonMeasure, hr_coe, inv_pow,
          Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne']
      have hcheb := meas_ge_le_variance_div_sq hX_mem (hδ_pos i)
      rw [hX_var] at hcheb
      have hpre : {d : Fin (m' + 1) → ℕ | δ i ≤
            |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|} =
          (fun d : Fin (m' + 1) → ℕ ↦ d i) ⁻¹' {k : ℕ | δ i ≤ |X k - (poissonMeasure r)[X]|} := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, hX_mean, X]
        rw [sub_div]
      rw [Measure.real, hpre, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      have hnn : 0 ≤ M.eBar i * M.h i M.theta0 / δ i ^ 2 :=
        div_nonneg (mul_nonneg (M.eBar_pos i).le (hh_pos i).le) (sq_nonneg _)
      rw [ENNReal.toReal_ofReal hnn] at htoReal
      refine htoReal.trans_lt ?_
      have hsq : M.eBar i * M.h i M.theta0 * (((m' + 1 : ℕ) : ℝ) / ε) < δ i ^ 2 := by
        have h0 : 0 ≤ Real.sqrt (M.eBar i * M.h i M.theta0 * (((m' + 1 : ℕ) : ℝ) / ε)) :=
          Real.sqrt_nonneg _
        have h1 : Real.sqrt (M.eBar i * M.h i M.theta0 * (((m' + 1 : ℕ) : ℝ) / ε)) < δ i := by
          dsimp only [δ]; linarith [show 0 < (1 : ℝ) / ((m' + 1 : ℕ) : ℝ) by positivity]
        calc M.eBar i * M.h i M.theta0 * (((m' + 1 : ℕ) : ℝ) / ε)
            = Real.sqrt (M.eBar i * M.h i M.theta0 * (((m' + 1 : ℕ) : ℝ) / ε)) ^ 2 :=
              (Real.sq_sqrt (mul_nonneg (mul_nonneg (M.eBar_pos i).le (hh_pos i).le)
                (div_nonneg (Nat.cast_nonneg _) hε.le))).symm
          _ < δ i ^ 2 := pow_lt_pow_left₀ h1 h0 two_ne_zero
      have hε_pos : 0 < ε / ((m' + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ (sq_pos_of_pos (hδ_pos i)), mul_comm (ε / ((m' + 1 : ℕ) : ℝ))]
      have hprod : M.eBar i * M.h i M.theta0 =
          (M.eBar i * M.h i M.theta0 * (((m' + 1 : ℕ) : ℝ) / ε)) *
            (ε / ((m' + 1 : ℕ) : ℝ)) := by
        field_simp
      rw [hprod]
      exact mul_lt_mul_of_pos_right hsq hε_pos
    calc (poissonExperiment M n 0 M.theta0).real {d : Fin (m' + 1) → ℕ | K ≤ ∑ i : Fin (m' + 1),
          |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|}
        ≤ (poissonExperiment M n 0 M.theta0).real (⋃ i : Fin (m' + 1),
            {d : Fin (m' + 1) → ℕ | δ i ≤ |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
              Real.sqrt (n : ℝ)|}) := measureReal_mono hsub
      _ ≤ ∑ i : Fin (m' + 1), (poissonExperiment M n 0 M.theta0).real {d : Fin (m' + 1) → ℕ |
            δ i ≤ |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|} :=
          measureReal_iUnion_fintype_le _
      _ < ∑ _ : Fin (m' + 1), ε / ((m' + 1 : ℕ) : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ heach i
      _ = ε := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (by positivity : ((m' + 1 : ℕ) : ℝ) ≠ 0)]

/-- **Uniform Local Asymptotic Normality**: uniformly over bounded local
displacements `‖w‖ ≤ K`, `ℓ_n(w_0 / √n, θ_0 + w_θ / √n) - ℓ_n(0, θ_0) = Q_n(w) + o_P(1)`. -/
theorem tendsto_uniform_lan_remainder (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U)
    {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ w : EuclideanSpace ℝ (Fin (p + 1)), ‖w‖ ≤ K ∧
        ε ≤ |logLik M n (w 0 / Real.sqrt (n : ℝ)) (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w) d -
          logLik M n 0 M.theta0 d - lanQuad M n d w|})
      atTop (𝓝 0) := by
  obtain ⟨r₀, _, C₂, C₃, hr₀_pos, _, hC₂_pos, hC₃_pos, hμ_pos, _, hlog_bound, hlim_bound⟩ :=
    exists_local_taylor_bounds M hh_pos hcont
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨R, hR_pos, hev_R⟩ := resid_norm_tight hh_pos hη
  rw [Filter.eventually_atTop] at hev_R
  obtain ⟨N₀, hN₀⟩ := hev_R
  have hlarge : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n ≥ N₁,
      K / Real.sqrt (n : ℝ) ≤ r₀ ∧
        (C₂ * K ^ 2 / Real.sqrt (n : ℝ)) * R + C₃ * K ^ 3 / Real.sqrt (n : ℝ) < ε := by
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv_tend : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_tend
    have h1 : ∀ᶠ n : ℕ in atTop, K * (Real.sqrt (n : ℝ))⁻¹ < r₀ := by
      have h0 : K * 0 < r₀ := by simpa using hr₀_pos
      exact (hinv_tend.const_mul K).eventually (gt_mem_nhds h0)
    have h2 : ∀ᶠ n : ℕ in atTop,
        (C₂ * K ^ 2 * R + C₃ * K ^ 3) * (Real.sqrt (n : ℝ))⁻¹ < ε := by
      have h0 : (C₂ * K ^ 2 * R + C₃ * K ^ 3) * 0 < ε := by simpa using hε
      exact (hinv_tend.const_mul (C₂ * K ^ 2 * R + C₃ * K ^ 3)).eventually (gt_mem_nhds h0)
    obtain ⟨N₁, hN₁⟩ := (eventually_ge_atTop 1 |>.and (h1.and h2)).exists_forall_of_atTop
    refine ⟨N₁, (hN₁ N₁ le_rfl).1, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have h1n := (hN₁ n hn).2.1
      rw [div_eq_mul_inv]
      exact h1n.le
    · have h2n := (hN₁ n hn).2.2
      linarith only [h2n, show (C₂ * K ^ 2 / Real.sqrt (n : ℝ)) * R +
        C₃ * K ^ 3 / Real.sqrt (n : ℝ) =
        (C₂ * K ^ 2 * R + C₃ * K ^ 3) * (Real.sqrt (n : ℝ))⁻¹ by ring]
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := hlarge
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hn1 : 1 ≤ n := hN₁_pos.trans ((le_max_right N₀ N₁).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have ⟨hK_rad, hbound_eps⟩ := hN₁ n ((le_max_right N₀ N₁).trans hn)
  have hsub : {d : Fin m → ℕ | ∃ w : EuclideanSpace ℝ (Fin (p + 1)), ‖w‖ ≤ K ∧
        ε ≤ |logLik M n (w 0 / Real.sqrt (n : ℝ))
          (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w) d -
          logLik M n 0 M.theta0 d - lanQuad M n d w|} ⊆
      {d : Fin m → ℕ | R ≤ ∑ i : Fin m,
        |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|} := by
    intro d ⟨w, hwK, hweps⟩
    let v : EuclideanSpace ℝ (Fin (p + 1)) := (Real.sqrt (n : ℝ))⁻¹ • w
    have hv_norm : ‖v‖ ≤ r₀ := by
      calc ‖v‖ = |(Real.sqrt (n : ℝ))⁻¹| * ‖w‖ := norm_smul _ _
        _ = (Real.sqrt (n : ℝ))⁻¹ * ‖w‖ := by rw [abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ * K := mul_le_mul_of_nonneg_left hwK (inv_nonneg.mpr hsqrt_pos.le)
        _ = K / Real.sqrt (n : ℝ) := by ring
        _ ≤ r₀ := hK_rad
    have hv0 : v 0 = w 0 / Real.sqrt (n : ℝ) := by
      simp [v, smul_eq_mul, div_eq_inv_mul]
    have hvtail : tailVec v = (Real.sqrt (n : ℝ))⁻¹ • tailVec w := by
      ext j; simp [v, tailVec_apply]
    have hμ_i : ∀ i : Fin m, 0 < totalHazard M (v 0) (M.theta0 + tailVec v) i :=
      fun i ↦ hμ_pos i v hv_norm
    have hdec := logLik_sub_null_eq M hn1 hh_pos hμ_i d
    rw [hv0, hvtail] at hdec
    have hscore_id : ∑ i : Fin m, ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) *
        (⟪scoreBasis M i, v⟫ / M.h i M.theta0) = ⟪w, normScore M n d⟫ := by
      rw [normScore_def, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [v]
      rw [inner_smul_right, inner_smul_right, real_inner_comm (scoreBasis M i) w]
      ring
    have hquad_id :
        (n : ℝ) * ((1 / 2) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫) =
        (1 / 2) * ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) w⟫ := by
      have hv_quad : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫ =
          (n : ℝ)⁻¹ * ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) w⟫ := by
        dsimp only [v]
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
          ← mul_inv, ← sq, Real.sq_sqrt hn_pos.le]
      rw [hv_quad]
      field_simp [hn_pos.ne']
    have hdiff_eq : logLik M n (w 0 / Real.sqrt (n : ℝ))
          (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w) d -
          logLik M n 0 M.theta0 d - lanQuad M n d w =
        ∑ i : Fin m, ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) *
          (Real.log (totalHazard M (v 0) (M.theta0 + tailVec v) i / M.h i M.theta0) -
            ⟪scoreBasis M i, v⟫ / M.h i M.theta0) +
        (n : ℝ) * (limitLogLik M (v 0) (M.theta0 + tailVec v) +
          (1 / 2) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫) := by
      rw [hdec, lanQuad_def, ← hv0, ← hvtail, ← hscore_id, ← hquad_id]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_add]
      ring
    have hv_norm_K : ‖v‖ ≤ K / Real.sqrt (n : ℝ) := by
      calc ‖v‖ = (Real.sqrt (n : ℝ))⁻¹ * ‖w‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ * K := mul_le_mul_of_nonneg_left hwK (inv_nonneg.mpr hsqrt_pos.le)
        _ = K / Real.sqrt (n : ℝ) := by ring
    have hv_sq : ‖v‖ ^ 2 ≤ K ^ 2 / (n : ℝ) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg v) hv_norm_K 2
      rw [div_pow, Real.sq_sqrt hn_pos.le] at h1
      exact h1
    have hv_cube : ‖v‖ ^ 3 ≤ K ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg v) hv_norm_K 3
      have hden : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
        calc Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by ring
          _ = (n : ℝ) * Real.sqrt (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
      rw [div_pow, hden] at h1
      exact h1
    have hsum_rem : |∑ i : Fin m, ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) *
          (Real.log (totalHazard M (v 0) (M.theta0 + tailVec v) i / M.h i M.theta0) -
            ⟪scoreBasis M i, v⟫ / M.h i M.theta0)| ≤
        (C₂ * K ^ 2 / Real.sqrt (n : ℝ)) * ∑ i : Fin m,
          |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)| := by
      calc |∑ i : Fin m, _|
          ≤ ∑ i : Fin m, |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) *
              (Real.log (totalHazard M (v 0) (M.theta0 + tailVec v) i / M.h i M.theta0) -
                ⟪scoreBasis M i, v⟫ / M.h i M.theta0)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, |(d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0| *
              |Real.log (totalHazard M (v 0) (M.theta0 + tailVec v) i / M.h i M.theta0) -
                ⟪scoreBasis M i, v⟫ / M.h i M.theta0| := by
            refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i : Fin m,
              |(d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0| * (C₂ * (K ^ 2 / (n : ℝ))) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              ((hlog_bound i v hv_norm).trans (mul_le_mul_of_nonneg_left hv_sq hC₂_pos.le))
              (abs_nonneg _)
        _ = (C₂ * K ^ 2 / Real.sqrt (n : ℝ)) * ∑ i : Fin m,
              |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_div, abs_of_pos hsqrt_pos]
            field_simp [hsqrt_pos.ne', hn_pos.ne']
            rw [Real.sq_sqrt hn_pos.le]
            ring
    have hdet_rem : |(n : ℝ) * (limitLogLik M (v 0) (M.theta0 + tailVec v) +
          (1 / 2) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫)| ≤
        C₃ * K ^ 3 / Real.sqrt (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg hn_pos.le]
      calc (n : ℝ) * |limitLogLik M (v 0) (M.theta0 + tailVec v) +
            (1 / 2) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫|
          ≤ (n : ℝ) * (C₃ * (K ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              ((hlim_bound v hv_norm).trans (mul_le_mul_of_nonneg_left hv_cube hC₃_pos.le))
              hn_pos.le
        _ = C₃ * K ^ 3 / Real.sqrt (n : ℝ) := by
            field_simp [hn_pos.ne', hsqrt_pos.ne']
    have htot := (congrArg abs hdiff_eq).le.trans ((abs_add_le _ _).trans
      (add_le_add hsum_rem hdet_rem))
    by_contra hlt_R
    have hlt_R' : ∑ i : Fin m,
        |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)| < R :=
      not_le.mp hlt_R
    have hprod_lt : (C₂ * K ^ 2 / Real.sqrt (n : ℝ)) * ∑ i : Fin m,
          |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)| ≤
        (C₂ * K ^ 2 / Real.sqrt (n : ℝ)) * R :=
      mul_le_mul_of_nonneg_left hlt_R'.le (by positivity)
    linarith [hweps, htot, hprod_lt, hbound_eps]
  exact (measureReal_mono hsub).trans_lt (hN₀ n ((le_max_left N₀ N₁).trans hn))

/-- Evaluation of the LAN expansion along any tight `O_P(1)` sequence of
scaled perturbations `w_hat n d`. -/
theorem tendsto_lan_at_tight_sequence (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U)
    {w_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin (p + 1))}
    (hw_tight : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (poissonExperiment M n 0 M.theta0).real {d : Fin m → ℕ | K ≤ ‖w_hat n d‖} < δ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ |logLik M n ((w_hat n d) 0 / Real.sqrt (n : ℝ))
          (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec (w_hat n d)) d -
        logLik M n 0 M.theta0 d - lanQuad M n d (w_hat n d)|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨K, hK_pos, hev_tight⟩ := hw_tight (η / 2) hη2
  have hev_unif := (tendsto_uniform_lan_remainder M hh_pos hcont hK_pos hε).eventually
    (gt_mem_nhds hη2)
  rw [Filter.eventually_atTop] at hev_tight hev_unif
  obtain ⟨N₁, hN₁⟩ := hev_tight
  obtain ⟨N₂, hN₂⟩ := hev_unif
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {d : Fin m → ℕ | ε ≤ |logLik M n ((w_hat n d) 0 / Real.sqrt (n : ℝ))
        (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec (w_hat n d)) d -
      logLik M n 0 M.theta0 d - lanQuad M n d (w_hat n d)|} ⊆
    {d : Fin m → ℕ | K ≤ ‖w_hat n d‖} ∪
      {d : Fin m → ℕ | ∃ w : EuclideanSpace ℝ (Fin (p + 1)), ‖w‖ ≤ K ∧
        ε ≤ |logLik M n (w 0 / Real.sqrt (n : ℝ)) (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w) d -
          logLik M n 0 M.theta0 d - lanQuad M n d w|} := by
    intro d hd
    by_cases hK : K ≤ ‖w_hat n d‖
    · exact Or.inl hK
    · exact Or.inr ⟨w_hat n d, (not_le.mp hK).le, hd⟩
  have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
  have h2 : (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ w : EuclideanSpace ℝ (Fin (p + 1)), ‖w‖ ≤ K ∧
        ε ≤ |logLik M n (w 0 / Real.sqrt (n : ℝ))
          (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec w) d -
          logLik M n 0 M.theta0 d - lanQuad M n d w|} < η / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using
      hN₂ n ((le_max_right N₁ N₂).trans hn)
  calc (poissonExperiment M n 0 M.theta0).real _
      ≤ (poissonExperiment M n 0 M.theta0).real ({d | K ≤ ‖w_hat n d‖} ∪ {d | _}) :=
        measureReal_mono hsub
    _ ≤ (poissonExperiment M n 0 M.theta0).real {d | K ≤ ‖w_hat n d‖} +
        (poissonExperiment M n 0 M.theta0).real {d | _} := measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

/-- Exact exponential log-likelihood Radon--Nikodym density representation of
`poissonExperiment M n κ θ` with respect to `poissonExperiment M n 0 M.theta0`. -/
theorem poissonExperiment_eq_withDensity (M : MakehamModel m p) {n : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hh0 : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hμ : ∀ i : Fin m, 0 < totalHazard M κ θ i) :
    poissonExperiment M n κ θ =
      (poissonExperiment M n 0 M.theta0).withDensity
        (fun d ↦ ENNReal.ofReal (Real.exp (logLik M n κ θ d - logLik M n 0 M.theta0 d))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Measure.ext_of_singleton fun d ↦ ?_
  have hs_pi (r : Fin m → ℝ≥0) : (Measure.pi fun i ↦ poissonMeasure (r i)) {d} =
      ∏ i : Fin m, poissonMeasure (r i) {d i} := by
    rw [show ({d} : Set (Fin m → ℕ)) = Set.pi Set.univ fun i ↦ {d i} by
      ext x; simp [funext_iff]]
    exact Measure.pi_pi _ _
  have hQ_sing : poissonExperiment M n κ θ {d} =
      ENNReal.ofReal (∏ i : Fin m,
        Real.exp (-((poissonRate M n κ θ i : ℝ))) *
          (poissonRate M n κ θ i : ℝ) ^ d i / (Nat.factorial (d i) : ℝ)) := by
    rw [poissonExperiment_def, hs_pi]
    simp_rw [poissonMeasure_singleton]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
  have hP_sing : poissonExperiment M n 0 M.theta0 {d} =
      ENNReal.ofReal (∏ i : Fin m,
        Real.exp (-((poissonRate M n 0 M.theta0 i : ℝ))) *
          (poissonRate M n 0 M.theta0 i : ℝ) ^ d i / (Nat.factorial (d i) : ℝ)) := by
    rw [poissonExperiment_def, hs_pi]
    simp_rw [poissonMeasure_singleton]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
  rw [withDensity_apply _ (measurableSet_singleton d), lintegral_singleton, hQ_sing, hP_sing,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [logLik_def, logLik_def, ← Finset.sum_sub_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hr1 : (poissonRate M n κ θ i : ℝ) = (n : ℝ) * M.eBar i * totalHazard M κ θ i :=
    poissonRate_coe_of_nonneg M n κ θ i (hμ i).le
  have hr0 : (poissonRate M n 0 M.theta0 i : ℝ) = (n : ℝ) * M.eBar i * M.h i M.theta0 := by
    rw [poissonRate_coe_of_nonneg M n 0 M.theta0 i
      (by rw [totalHazard_zero]; exact (hh0 i).le), totalHazard_zero]
  have hr0_pos : 0 < (poissonRate M n 0 M.theta0 i : ℝ) := by
    rw [hr0]; exact mul_pos (mul_pos hn_pos (M.eBar_pos i)) (hh0 i)
  have hfac_ne : (Nat.factorial (d i) : ℝ) ≠ 0 := by positivity
  rw [hr1, hr0, totalHazard_zero]
  have hdiv : ((d i : ℝ) * Real.log (totalHazard M κ θ i) -
        (n : ℝ) * M.eBar i * totalHazard M κ θ i) -
      ((d i : ℝ) * Real.log (M.h i M.theta0) -
        (n : ℝ) * M.eBar i * M.h i M.theta0) =
      (d i : ℝ) * Real.log (totalHazard M κ θ i / M.h i M.theta0) +
        (-(n : ℝ) * M.eBar i * totalHazard M κ θ i +
          (n : ℝ) * M.eBar i * M.h i M.theta0) := by
    rw [Real.log_div (hμ i).ne' (hh0 i).ne']
    ring
  rw [hdiv, Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos (hμ i) (hh0 i)), div_pow,
    Real.exp_add]
  have hcancel : Real.exp (-(n : ℝ) * M.eBar i * totalHazard M κ θ i) *
      Real.exp ((n : ℝ) * M.eBar i * M.h i M.theta0) *
      Real.exp (-((n : ℝ) * M.eBar i * M.h i M.theta0)) =
      Real.exp (-((n : ℝ) * M.eBar i * totalHazard M κ θ i)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    congr 1; ring
  have hpow : (totalHazard M κ θ i ^ d i / M.h i M.theta0 ^ d i) *
      ((n : ℝ) * M.eBar i * M.h i M.theta0) ^ d i =
      ((n : ℝ) * M.eBar i * totalHazard M κ θ i) ^ d i := by
    rw [mul_pow, mul_pow]
    field_simp [(hh0 i).ne']
    ring
  calc Real.exp (-((n : ℝ) * M.eBar i * totalHazard M κ θ i)) *
          ((n : ℝ) * M.eBar i * totalHazard M κ θ i) ^ d i / (Nat.factorial (d i) : ℝ)
      = (Real.exp (-(n : ℝ) * M.eBar i * totalHazard M κ θ i) *
          Real.exp ((n : ℝ) * M.eBar i * M.h i M.theta0) *
          Real.exp (-((n : ℝ) * M.eBar i * M.h i M.theta0))) *
          ((totalHazard M κ θ i ^ d i / M.h i M.theta0 ^ d i) *
          ((n : ℝ) * M.eBar i * M.h i M.theta0) ^ d i) / (Nat.factorial (d i) : ℝ) := by
        rw [hcancel, hpow]
    _ = _ := by ring

theorem poissonExperiment_ac (M : MakehamModel m p) {n : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hh0 : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hμ : ∀ i : Fin m, 0 < totalHazard M κ θ i) :
    poissonExperiment M n κ θ ≪ poissonExperiment M n 0 M.theta0 := by
  rw [poissonExperiment_eq_withDensity M hn hh0 hμ]
  exact withDensity_absolutelyContinuous _ _

theorem poissonExperiment_rnDeriv_eq_exp_logLik_sub (M : MakehamModel m p) {n : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hh0 : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hμ : ∀ i : Fin m, 0 < totalHazard M κ θ i) :
    (fun d ↦ ((poissonExperiment M n κ θ).rnDeriv
        (poissonExperiment M n 0 M.theta0) d).toReal) =ᵐ[poissonExperiment M n 0 M.theta0]
      fun d ↦ Real.exp (logLik M n κ θ d - logLik M n 0 M.theta0 d) := by
  rw [poissonExperiment_eq_withDensity M hn hh0 hμ]
  have hrn := Measure.rnDeriv_withDensity (poissonExperiment M n 0 M.theta0)
    (Measurable.of_discrete : Measurable fun d : Fin m → ℕ ↦
      ENNReal.ofReal (Real.exp (logLik M n κ θ d - logLik M n 0 M.theta0 d)))
  filter_upwards [hrn] with d hd
  rw [hd, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end LANAndRadonNikodym

end Papers.arxiv_2610_03685

end
