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

public import Papers.arxiv_2610_03685.LANAndRadonNikodym

import PaperLib.Statistics.Asymptotic.MEstimator
import PaperLib.Statistics.Asymptotic.UniformSLLN

/-!
# Local Quadratic Curvature and √n Convergence Rates

Local quadratic upper bound for the KL limit criterion `ℓ_∞` under positive definite Fisher
information, general consistency and `√n`-tightness of approximate maximizers over arbitrary
compact identifiable parameter subsets containing `(0, θ_0)`, and specialization to both
unrestricted and restricted estimators under `AssumptionsA1toA4`.

## Main declarations

* `Papers.arxiv_2610_03685.exists_limitLogLik_local_curvature`: local quadratic curvature
  `ℓ_∞(κ, θ) ≤ -c_curv * dist (κ, θ) (0, θ_0)^2` near `(0, θ_0)`.
* `Papers.arxiv_2610_03685.consistent_of_compact_subset`,
  `Papers.arxiv_2610_03685.sqrt_n_rate_of_compact_subset`: consistency and `√n`-rate tightness
  over arbitrary compact subsets `S ⊆ ℝ × ℝ^p`.
* `Papers.arxiv_2610_03685.full_hat_rate_sqrt_n`,
  `Papers.arxiv_2610_03685.theta0_hat_rate_sqrt_n`,
  `Papers.arxiv_2610_03685.full_hat_scaled_tight`,
  `Papers.arxiv_2610_03685.theta0_hat_scaled_tight`: `√n`-tightness of approximate MLEs and
  their scaled displacement vectors under `AssumptionsA1toA4`.

## Source correspondence

* Appendix B.1 and Appendix D in
  `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

section RateOfConvergence

variable {m p : ℕ}

/-- Local quadratic upper bound `ℓ_∞(κ, θ) ≤ -c * dist (κ, θ) (0, θ_0)^2` in a neighborhood
of `(0, θ_0)` when `I` is positive definite. -/
theorem exists_limitLogLik_local_curvature (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U)
    (hI : (fisherInfoMatrix M).PosDef) :
    ∃ c_curv δ₀ : ℝ, 0 < c_curv ∧ 0 < δ₀ ∧
      ∀ (κ : ℝ) (θ : EuclideanSpace ℝ (Fin p)),
        dist (κ, θ) (0, M.theta0) < δ₀ →
        limitLogLik M κ θ ≤ -c_curv * dist (κ, θ) (0, M.theta0) ^ 2 := by
  obtain ⟨r₀, _, _, C₃, hr₀_pos, _, _, hC₃_pos, _, _, _, hlim_bound⟩ :=
    exists_local_taylor_bounds M hh_pos hcont
  obtain ⟨c_I, hcI_pos, hI_low⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef hI
  let r₁ : ℝ := min r₀ (c_I / (4 * C₃))
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by positivity)
  let δ₀ : ℝ := r₁ / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨c_I / 4, δ₀, by positivity, hδ₀_pos, fun κ θ hdist ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin (p + 1)) := consVec κ (θ - M.theta0)
  have hdist_κ : |κ| < δ₀ := by
    have h1 := ((le_max_left (dist κ 0) (dist θ M.theta0)).trans_eq
      (Prod.dist_eq (x := (κ, θ)) (y := (0, M.theta0))).symm).trans_lt hdist
    simpa [Real.dist_eq] using h1
  have hdist_θ : ‖θ - M.theta0‖ < δ₀ := by
    have h1 := ((le_max_right (dist κ 0) (dist θ M.theta0)).trans_eq
      (Prod.dist_eq (x := (κ, θ)) (y := (0, M.theta0))).symm).trans_lt hdist
    simpa [dist_eq_norm] using h1
  have hv_sq : ‖v‖ ^ 2 = κ ^ 2 + ‖θ - M.theta0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, v, consVec_zero, consVec_succ]
  have hv_norm_le : ‖v‖ ≤ r₁ := by
    have hsq : ‖v‖ ^ 2 ≤ r₁ ^ 2 := by
      have h1 : κ ^ 2 ≤ δ₀ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg κ) hdist_κ.le 2
      have h2 : ‖θ - M.theta0‖ ^ 2 ≤ δ₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdist_θ.le 2
      have hsum : ‖v‖ ^ 2 ≤ 2 * δ₀ ^ 2 := by linarith [hv_sq]
      have hr : 2 * δ₀ ^ 2 ≤ r₁ ^ 2 := by dsimp only [δ₀]; nlinarith [hr₁_pos]
      exact hsum.trans hr
    exact (abs_le_of_sq_le_sq' hsq hr₁_pos.le).2
  have hrem := hlim_bound v (hv_norm_le.trans (min_le_left _ _))
  have hv_eq : M.theta0 + tailVec v = θ := by
    simp [v]
  have hv0_eq : v 0 = κ := consVec_zero _ _
  rw [hv0_eq, hv_eq] at hrem
  have hC₃_bnd : C₃ * ‖v‖ ^ 3 ≤ (c_I / 4) * ‖v‖ ^ 2 := by
    have hle : ‖v‖ ≤ c_I / (4 * C₃) := hv_norm_le.trans (min_le_right _ _)
    have hmul : C₃ * ‖v‖ ≤ c_I / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hle hC₃_pos.le
      rwa [show C₃ * (c_I / (4 * C₃)) = c_I / 4 by field_simp [hC₃_pos.ne']] at h1
    calc C₃ * ‖v‖ ^ 3 = (C₃ * ‖v‖) * ‖v‖ ^ 2 := by ring
      _ ≤ (c_I / 4) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  have hlim_v : limitLogLik M κ θ ≤ -(c_I / 4) * ‖v‖ ^ 2 := by
    have hquad := hI_low v
    have hab := (abs_le.mp hrem).2
    linarith [hquad, hC₃_bnd]
  have hdist_sq : dist (κ, θ) (0, M.theta0) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_eq_norm, hv_sq]
    cases le_total |κ| ‖θ - M.theta0‖ with
    | inl h =>
      rw [max_eq_right h]
      linarith [sq_nonneg κ]
    | inr h =>
      rw [max_eq_left h, sq_abs]
      linarith [norm_nonneg (θ - M.theta0), sq_nonneg ‖θ - M.theta0‖]
  calc limitLogLik M κ θ ≤ -(c_I / 4) * ‖v‖ ^ 2 := hlim_v
    _ ≤ -(c_I / 4) * dist (κ, θ) (0, M.theta0) ^ 2 := by
      nlinarith [hcI_pos, hdist_sq]

/-- General consistency in probability of any approximate maximizer on a compact identifiable
subset `S ⊆ ℝ × ℝ^p` containing `(0, θ_0)`. -/
theorem consistent_of_compact_subset (M : MakehamModel m p)
    {S : Set (ℝ × EuclideanSpace ℝ (Fin p))} (hS_comp : IsCompact S)
    (h0_mem : (0, M.theta0) ∈ S)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hμ_cont : ∀ i : Fin m, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ M.h i q.2) S)
    (hμ_pos : ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin m, ∀ q ∈ S, ε ≤ totalHazard M q.1 q.2 i)
    (hident : ∀ q ∈ S, (∀ i : Fin m, totalHazard M q.1 q.2 i = M.h i M.theta0) →
      q = (0, M.theta0))
    {q_hat : ℕ → (Fin m → ℕ) → ℝ × EuclideanSpace ℝ (Fin p)}
    (hq_mem : ∀ n d, q_hat n d ∈ S)
    (hq_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ q ∈ S,
        logLik M n (q_hat n d).1 (q_hat n d).2 d + ε ≤ logLik M n q.1 q.2 d})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ dist (q_hat n d) (0, M.theta0)}) atTop (𝓝 0) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_low⟩ := hμ_pos
  have hμ_total_pos : ∀ i : Fin m, ∀ q ∈ S, 0 < totalHazard M q.1 q.2 i :=
    fun i q hq ↦ hε₀_pos.trans_le (hε₀_low i q hq)
  have hcont_lim :
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ limitLogLik M q.1 q.2) S := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ limitLogLik M q.1 q.2) =
        fun q ↦ ∑ i : Fin m, M.eBar i *
          (M.h i M.theta0 * Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0) -
            (totalHazard M q.1 q.2 i - M.h i M.theta0)) := by
      ext q; simp only [limitLogLik_def]
    rw [hfun]
    have hsum_cont : ∀ s : Finset (Fin m), ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ ∑ i ∈ s, M.eBar i *
          (M.h i M.theta0 * Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0) -
            (totalHazard M q.1 q.2 i - M.h i M.theta0))) S := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert a s' ha ih =>
        have hsum : (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
            ∑ i ∈ insert a s', M.eBar i *
              (M.h i M.theta0 * Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0) -
                (totalHazard M q.1 q.2 i - M.h i M.theta0))) =
            fun q ↦ M.eBar a *
              (M.h a M.theta0 * Real.log (totalHazard M q.1 q.2 a / M.h a M.theta0) -
                (totalHazard M q.1 q.2 a - M.h a M.theta0)) +
              ∑ i ∈ s', M.eBar i *
                (M.h i M.theta0 * Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0) -
                  (totalHazard M q.1 q.2 i - M.h i M.theta0)) := by
          ext q; rw [Finset.sum_insert ha]
        rw [hsum]
        have hμa : ContinuousOn
            (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ totalHazard M q.1 q.2 a) S := by
          simpa only [totalHazard_def, Pi.add_def] using continuous_fst.continuousOn.add (hμ_cont a)
        have hloga : ContinuousOn
            (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
              Real.log (totalHazard M q.1 q.2 a / M.h a M.theta0)) S :=
          Real.continuousOn_log.comp (hμa.div_const _) fun q hq ↦
            (div_pos (hμ_total_pos a q hq) (hh_pos a)).ne'
        have hterma : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ M.eBar a *
            (M.h a M.theta0 * Real.log (totalHazard M q.1 q.2 a / M.h a M.theta0) -
              (totalHazard M q.1 q.2 a - M.h a M.theta0))) S :=
          continuousOn_const.mul ((continuousOn_const.mul hloga).sub (hμa.sub continuousOn_const))
        exact hterma.add ih
    exact hsum_cont Finset.univ
  have hlt_zero : ∀ q ∈ S, q ≠ (0, M.theta0) → limitLogLik M q.1 q.2 < 0 := by
    intro q hqS hne
    have hdiff : ∃ i : Fin m, totalHazard M q.1 q.2 i ≠ M.h i M.theta0 := by
      by_contra hall
      push Not at hall
      exact hne (hident q hqS hall)
    obtain ⟨i₀, hi₀⟩ := hdiff
    rw [limitLogLik_def]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        M.eBar i * (M.h i M.theta0 * Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0) -
          (totalHazard M q.1 q.2 i - M.h i M.theta0)) ≤ 0 := by
      intro i _
      have hkl := Real.log_sub_div_le_log_sub_one (hh_pos i) (hμ_total_pos i q hqS)
      rw [Real.log_div (hμ_total_pos i q hqS).ne' (hh_pos i).ne']
      have hdiv : M.h i M.theta0 * (totalHazard M q.1 q.2 i / M.h i M.theta0) =
          totalHazard M q.1 q.2 i := mul_div_cancel₀ _ (hh_pos i).ne'
      have h1 : M.h i M.theta0 *
          ((Real.log (totalHazard M q.1 q.2 i) - totalHazard M q.1 q.2 i / M.h i M.theta0) -
            (Real.log (M.h i M.theta0) - 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hh_pos i).le (sub_nonpos.mpr hkl)
      exact mul_nonpos_of_nonneg_of_nonpos (M.eBar_pos i).le (by linarith [h1, hdiv])
    have hlt : M.eBar i₀ *
        (M.h i₀ M.theta0 * Real.log (totalHazard M q.1 q.2 i₀ / M.h i₀ M.theta0) -
          (totalHazard M q.1 q.2 i₀ - M.h i₀ M.theta0)) < 0 := by
      have hkl := Real.log_sub_div_lt_log_sub_one (hh_pos i₀) (hμ_total_pos i₀ q hqS) hi₀.symm
      rw [Real.log_div (hμ_total_pos i₀ q hqS).ne' (hh_pos i₀).ne']
      have hdiv : M.h i₀ M.theta0 * (totalHazard M q.1 q.2 i₀ / M.h i₀ M.theta0) =
          totalHazard M q.1 q.2 i₀ := mul_div_cancel₀ _ (hh_pos i₀).ne'
      have h1 : M.h i₀ M.theta0 *
          ((Real.log (totalHazard M q.1 q.2 i₀) - totalHazard M q.1 q.2 i₀ / M.h i₀ M.theta0) -
            (Real.log (M.h i₀ M.theta0) - 1)) < 0 :=
        mul_neg_of_pos_of_neg (hh_pos i₀) (sub_neg.mpr hkl)
      exact mul_neg_of_pos_of_neg (M.eBar_pos i₀) (by linarith [h1, hdiv])
    simpa using Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩
  let q0 : S := ⟨(0, M.theta0), h0_mem⟩
  have hwell : IsWellSeparatedMaximizer (fun x : S ↦ limitLogLik M x.1.1 x.1.2) q0 := by
    refine isWellSeparatedMaximizer_subtype_of_isKLIdentifiableOn hS_comp hcont_lim ⟨h0_mem, ?_⟩
    intro q hq hne
    dsimp only
    rw [limitLogLik_zero_theta0 M hh_pos]
    exact hlt_zero q hq hne
  let M_crit : ℕ → (Fin m → ℕ) → S → ℝ := fun n d x ↦
    (n : ℝ)⁻¹ * (logLik M n x.1.1 x.1.2 d - logLik M n 0 M.theta0 d)
  let q_hat_sub : ℕ → (Fin m → ℕ) → S := fun n d ↦ ⟨q_hat n d, hq_mem n d⟩
  let η : ℕ → (Fin m → ℕ) → ℝ := fun n d ↦ max 0 (-M_crit n d (q_hat_sub n d))
  have hmax : IsApproxMaximizer atTop
      (fun n ↦ poissonExperiment M n 0 M.theta0) M_crit q0 q_hat_sub := by
    refine ⟨η, fun _ ↦ Measurable.of_discrete, fun _ _ ↦ le_max_left _ _, fun c hc ↦ ?_,
      fun n d ↦ ?_⟩
    · refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hq_approx c hc)
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine measureReal_mono fun d hd ↦ ?_
      simp only [η, M_crit, q_hat_sub, Set.mem_ofPred_eq] at hd ⊢
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hpos_val : c ≤
          (n : ℝ)⁻¹ * (logLik M n 0 M.theta0 d - logLik M n (q_hat n d).1 (q_hat n d).2 d) := by
        rcases le_max_iff.mp hd with hc0 | hcx
        · exact False.elim (hc.not_ge hc0)
        · linarith only [hcx]
      have hdiff : (n : ℝ) * c ≤
          logLik M n 0 M.theta0 d - logLik M n (q_hat n d).1 (q_hat n d).2 d := by
        have h1 := mul_le_mul_of_nonneg_left hpos_val hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
      have hnc : c ≤ (n : ℝ) * c := le_mul_of_one_le_left hc.le hn_ge
      exact ⟨(0, M.theta0), h0_mem, by linarith only [hdiff, hnc]⟩
    · have h0 : M_crit n d q0 = 0 := by simp [M_crit, q0]
      rw [h0]
      linarith [le_max_right (0 : ℝ) (-M_crit n d (q_hat_sub n d))]
  let f : ℝ × EuclideanSpace ℝ (Fin p) → ℝ := fun q ↦
    ∑ i : Fin m, |Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0)|
  have hf_cont : ContinuousOn f S := by
    have hsum_cont : ∀ s : Finset (Fin m), ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
          ∑ i ∈ s, |Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0)|) S := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert a s' ha ih =>
        have hsum : (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
            ∑ i ∈ insert a s', |Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0)|) =
            fun q ↦ |Real.log (totalHazard M q.1 q.2 a / M.h a M.theta0)| +
              ∑ i ∈ s', |Real.log (totalHazard M q.1 q.2 i / M.h i M.theta0)| := by
          ext q; rw [Finset.sum_insert ha]
        rw [hsum]
        have hμa : ContinuousOn
            (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ totalHazard M q.1 q.2 a) S := by
          simpa only [totalHazard_def, Pi.add_def] using continuous_fst.continuousOn.add (hμ_cont a)
        have hloga : ContinuousOn
            (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
              |Real.log (totalHazard M q.1 q.2 a / M.h a M.theta0)|) S :=
          ContinuousOn.abs <| Real.continuousOn_log.comp (hμa.div_const _) fun q hq ↦
            (div_pos (hμ_total_pos a q hq) (hh_pos a)).ne'
        exact hloga.add ih
    exact hsum_cont Finset.univ
  obtain ⟨q_max, _, hq_max⟩ := hS_comp.exists_isMaxOn ⟨(0, M.theta0), h0_mem⟩ hf_cont
  let C : ℝ := f q_max + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  obtain ⟨q_min, _, hq_min⟩ := hS_comp.exists_isMinOn ⟨(0, M.theta0), h0_mem⟩ hcont_lim
  let C0 : ℝ := |limitLogLik M q_min.1 q_min.2| + 1
  let U : ℕ → (Fin m → ℕ) → ℝ := fun n d ↦ (if n = 0 then C0 else 0) +
    C * ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|
  have hU_bound : ∀ n d (x : S), |M_crit n d x - limitLogLik M x.1.1 x.1.2| ≤ U n d := by
    intro n d x
    by_cases hn0 : n = 0
    · subst hn0
      have hmin_le : limitLogLik M q_min.1 q_min.2 ≤ limitLogLik M x.1.1 x.1.2 := hq_min x.2
      have hnonpos : limitLogLik M x.1.1 x.1.2 ≤ 0 := by
        by_cases hxeq : x.1 = (0, M.theta0)
        · rw [hxeq, limitLogLik_zero_theta0 M hh_pos]
        · exact (hlt_zero x.1 x.2 hxeq).le
      have hmin_nonpos : limitLogLik M q_min.1 q_min.2 ≤ 0 := by
        have h0 : limitLogLik M q_min.1 q_min.2 ≤ limitLogLik M 0 M.theta0 :=
          hq_min (a := (0, M.theta0)) h0_mem
        rw [limitLogLik_zero_theta0 M hh_pos] at h0
        exact h0
      have hsum_nn :
          0 ≤ C * ∑ i : Fin m, |(d i : ℝ) / ((0 : ℕ) : ℝ) - M.eBar i * M.h i M.theta0| :=
        mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have habs : |M_crit 0 d x - limitLogLik M x.1.1 x.1.2| = -limitLogLik M x.1.1 x.1.2 := by
        simp [M_crit, abs_of_nonpos hnonpos]
      have hU0 : U 0 d = -limitLogLik M q_min.1 q_min.2 + 1 +
          C * ∑ i : Fin m, |(d i : ℝ) / ((0 : ℕ) : ℝ) - M.eBar i * M.h i M.theta0| := by
        simp [U, C0, abs_of_nonpos hmin_nonpos]
      rw [habs, hU0]
      linarith
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hdiff_id : M_crit n d x - limitLogLik M x.1.1 x.1.2 =
          ∑ i : Fin m, ((d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0) *
            Real.log (totalHazard M x.1.1 x.1.2 i / M.h i M.theta0) := by
        have hdec := logLik_sub_null_eq M hn1 hh_pos (fun i ↦ hμ_total_pos i x.1 x.2) d
        dsimp only [M_crit]
        rw [hdec, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, add_sub_cancel_right,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hn_pos.ne']
      simp only [U, hn0, ↓reduceIte, zero_add]
      rw [hdiff_id]
      calc |∑ i : Fin m, _|
          ≤ ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| *
              |Real.log (totalHazard M x.1.1 x.1.2 i / M.h i M.theta0)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
        _ ≤ ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| * C := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hsingle := Finset.single_le_sum
              (f := fun j : Fin m ↦ |Real.log (totalHazard M x.1.1 x.1.2 j / M.h j M.theta0)|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
            exact hsingle.trans ((hq_max x.2).trans (le_add_of_nonneg_right zero_le_one))
        _ = C * ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | c ≤ U n d}) atTop (𝓝 0) := by
    intro c hc
    cases m with
    | zero =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      simp [U, hn0, hc.not_ge]
    | succ m' =>
      let δ : ℝ := c / (C * ((m' + 1 : ℕ) : ℝ))
      have hδ : 0 < δ := by positivity
      have hsum_tend : Tendsto (fun n : ℕ ↦ ∑ i : Fin (m' + 1),
          (poissonExperiment M n 0 M.theta0).real
            {d : Fin (m' + 1) → ℕ | δ ≤ |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|})
          atTop (𝓝 0) := by
        have heach (i : Fin (m' + 1)) : Tendsto (fun n : ℕ ↦
            (poissonExperiment M n 0 M.theta0).real
              {d : Fin (m' + 1) → ℕ | δ ≤ |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|})
            atTop (𝓝 0) := by
          have h1 := poissonCount_div_sub_rate_tendstoInMeasure M
            (fun j ↦ by rw [totalHazard_zero]; exact (hh_pos j).le) i hδ
          exact h1.congr fun n ↦ by simp only [totalHazard_zero]
        induction (Finset.univ : Finset (Fin (m' + 1))) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          simpa only [add_zero] using (heach a).add ih
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_tend
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      have hsub : {d : Fin (m' + 1) → ℕ | c ≤ U n d} ⊆ ⋃ i : Fin (m' + 1),
          {d : Fin (m' + 1) → ℕ | δ ≤ |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|} := by
        intro d hd
        simp only [U, hn0, ↓reduceIte, zero_add, Set.mem_ofPred_eq, Set.mem_iUnion] at hd ⊢
        by_contra hall
        push Not at hall
        have hsum_lt : ∑ i : Fin (m' + 1),
            |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| < ((m' + 1 : ℕ) : ℝ) * δ := by
          calc ∑ i : Fin (m' + 1), |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0|
              < ∑ _ : Fin (m' + 1), δ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
                  fun i _ ↦ hall i
            _ = ((m' + 1 : ℕ) : ℝ) * δ := by simp
        have hprod : C * ((m' + 1 : ℕ) : ℝ) * δ = c := by
          dsimp only [δ]; field_simp
        nlinarith [mul_lt_mul_of_pos_left hsum_lt hC_pos]
      exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  have hcons := tendsto_measureReal_dist_ge_of_isApproxMaximizer hwell hmax
    (fun _ ↦ Measurable.of_discrete) hU_bound hU_tend hε
  refine hcons.congr fun n ↦ ?_
  simp only [Subtype.dist_eq, q_hat_sub, q0]

/-- General `√n`-tightness of any consistent `o_P(1)` approximate maximizer `q_hat` over a subset
`S ⊆ ℝ × ℝ^p` containing `(0, θ_0)` when `I.PosDef` and `h_i` is `C^3` near `θ_0`. -/
theorem sqrt_n_rate_of_compact_subset (M : MakehamModel m p)
    {S : Set (ℝ × EuclideanSpace ℝ (Fin p))} (h0_mem : (0, M.theta0) ∈ S)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U)
    (hI : (fisherInfoMatrix M).PosDef)
    {q_hat : ℕ → (Fin m → ℕ) → ℝ × EuclideanSpace ℝ (Fin p)}
    (hq_mem : ∀ n d, q_hat n d ∈ S)
    (hq_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ dist (q_hat n d) (0, M.theta0)}) atTop (𝓝 0))
    (hq_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ q ∈ S,
        logLik M n (q_hat n d).1 (q_hat n d).2 d + ε ≤ logLik M n q.1 q.2 d})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | C ≤ Real.sqrt (n : ℝ) * dist (q_hat n d) (0, M.theta0)} < ε := by
  obtain ⟨r₀, C₁, _, _, hr₀_pos, hC₁_pos, _, _, hμ_pos, hlog_lip, _, _⟩ :=
    exists_local_taylor_bounds M hh_pos hcont
  obtain ⟨c_curv, δ₀, hc_curv_pos, hδ₀_pos, hcurv⟩ :=
    exists_limitLogLik_local_curvature M hh_pos hcont hI
  let δ₁ : ℝ := min δ₀ (r₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by positivity)
  let q0 : S := ⟨(0, M.theta0), h0_mem⟩
  let q_hat_sub : ℕ → (Fin m → ℕ) → S := fun n d ↦ ⟨q_hat n d, hq_mem n d⟩
  let M_lim : S → ℝ := fun x ↦ limitLogLik M x.1.1 x.1.2
  let M_crit : ℕ → (Fin m → ℕ) → S → ℝ := fun n d x ↦
    if n = 0 then M_lim x
    else (n : ℝ)⁻¹ * (logLik M n x.1.1 x.1.2 d - logLik M n 0 M.theta0 d)
  let η : ℕ → (Fin m → ℕ) → ℝ := fun n d ↦
    if n = 0 then max 0 (-M_lim (q_hat_sub 0 d))
    else (n : ℝ)⁻¹ * max 0 (logLik M n 0 M.theta0 d - logLik M n (q_hat n d).1 (q_hat n d).2 d)
  let L : ℝ := Real.sqrt 2 * C₁
  have hL_nn : 0 ≤ L := by positivity
  let G : ℕ → (Fin m → ℕ) → ℝ := fun n d ↦
    L * ∑ i : Fin m, |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|
  have hr : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hcurv_sub : ∀ x : S, dist x q0 < δ₁ → M_lim x - M_lim q0 ≤ -c_curv * dist x q0 ^ 2 := by
    intro x hx
    have h0 : M_lim q0 = 0 := limitLogLik_zero_theta0 M hh_pos
    rw [h0, sub_zero]
    exact hcurv x.1.1 x.1.2 (hx.trans_le (min_le_left _ _))
  have hη_nn : ∀ n d, 0 ≤ η n d := by
    intro n d
    by_cases hn0 : n = 0
    · simp [η, hn0]
    · simp only [η, hn0, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (le_max_left _ _)
  have hG_nn : ∀ n d, 0 ≤ G n d := fun n d ↦
    mul_nonneg hL_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hopt : ∀ n d, M_crit n d q0 - η n d ≤ M_crit n d (q_hat_sub n d) := by
    intro n d
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : M_lim q0 = 0 := limitLogLik_zero_theta0 M hh_pos
      simp only [M_crit, η, ↓reduceIte, h0]
      linarith [le_max_right (0 : ℝ) (-M_lim (q_hat_sub 0 d))]
    · simp only [M_crit, η, hn0, ↓reduceIte]
      have h0 : (n : ℝ)⁻¹ * (logLik M n q0.1.1 q0.1.2 d - logLik M n 0 M.theta0 d) = 0 := by
        simp [q0]
      rw [h0]
      have hq_sub : (q_hat_sub n d).1 = q_hat n d := rfl
      have hneg : -(n : ℝ)⁻¹ * (logLik M n 0 M.theta0 d -
          logLik M n (q_hat n d).1 (q_hat n d).2 d) =
          (n : ℝ)⁻¹ * (logLik M n (q_hat_sub n d).1.1 (q_hat_sub n d).1.2 d -
            logLik M n 0 M.theta0 d) := by
        rw [hq_sub]; ring
      have hle : (n : ℝ)⁻¹ * (logLik M n 0 M.theta0 d -
          logLik M n (q_hat n d).1 (q_hat n d).2 d) ≤
          (n : ℝ)⁻¹ * max 0 (logLik M n 0 M.theta0 d - logLik M n (q_hat n d).1 (q_hat n d).2 d) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
      linarith [hneg, hle]
  have hinc : ∀ n d, dist (q_hat_sub n d) q0 < δ₁ →
      (M_crit n d (q_hat_sub n d) - M_lim (q_hat_sub n d)) - (M_crit n d q0 - M_lim q0) ≤
        (Real.sqrt (n : ℝ))⁻¹ * G n d * dist (q_hat_sub n d) q0 +
          (c_curv / 2) * dist (q_hat_sub n d) q0 ^ 2 := by
    intro n d hdist
    by_cases hn0 : n = 0
    · subst hn0
      simp only [M_crit, ↓reduceIte, sub_self, Nat.cast_zero, Real.sqrt_zero, inv_zero,
        zero_mul]
      positivity
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      let v : EuclideanSpace ℝ (Fin (p + 1)) :=
        consVec (q_hat n d).1 ((q_hat n d).2 - M.theta0)
      have hv_sq : ‖v‖ ^ 2 = (q_hat n d).1 ^ 2 + ‖(q_hat n d).2 - M.theta0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, v, consVec_zero, consVec_succ]
      have hdist_κ : |(q_hat n d).1| ≤ dist (q_hat_sub n d) q0 := by
        have h1 := (le_max_left (dist (q_hat n d).1 0) (dist (q_hat n d).2 M.theta0)).trans_eq
          (Prod.dist_eq (x := q_hat n d) (y := (0, M.theta0))).symm
        simpa [Real.dist_eq, Subtype.dist_eq, q_hat_sub, q0] using h1
      have hdist_θ : ‖(q_hat n d).2 - M.theta0‖ ≤ dist (q_hat_sub n d) q0 := by
        have h1 := (le_max_right (dist (q_hat n d).1 0) (dist (q_hat n d).2 M.theta0)).trans_eq
          (Prod.dist_eq (x := q_hat n d) (y := (0, M.theta0))).symm
        simpa [dist_eq_norm, Subtype.dist_eq, q_hat_sub, q0] using h1
      have hv_le_dist : ‖v‖ ≤ Real.sqrt 2 * dist (q_hat_sub n d) q0 := by
        have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt 2 * dist (q_hat_sub n d) q0) ^ 2 := by
          have h1 : (q_hat n d).1 ^ 2 ≤ dist (q_hat_sub n d) q0 ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdist_κ 2
          have h2 : ‖(q_hat n d).2 - M.theta0‖ ^ 2 ≤ dist (q_hat_sub n d) q0 ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hdist_θ 2
          calc ‖v‖ ^ 2 = (q_hat n d).1 ^ 2 + ‖(q_hat n d).2 - M.theta0‖ ^ 2 := hv_sq
            _ ≤ 2 * dist (q_hat_sub n d) q0 ^ 2 := by linarith
            _ = (Real.sqrt 2 * dist (q_hat_sub n d) q0) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have hv_r₀ : ‖v‖ ≤ r₀ := by
        have h1 : dist (q_hat_sub n d) q0 ≤ r₀ / 2 := hdist.le.trans (min_le_right _ _)
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        calc ‖v‖ ≤ Real.sqrt 2 * dist (q_hat_sub n d) q0 := hv_le_dist
          _ ≤ Real.sqrt 2 * (r₀ / 2) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
          _ ≤ 2 * (r₀ / 2) := mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
          _ = r₀ := by ring
      have hv0 : v 0 = (q_hat n d).1 := consVec_zero _ _
      have hvtail : M.theta0 + tailVec v = (q_hat n d).2 := by simp [v]
      have hμ_i : ∀ i : Fin m, 0 < totalHazard M (q_hat n d).1 (q_hat n d).2 i := by
        intro i
        have hi := hμ_pos i v hv_r₀
        rwa [hv0, hvtail] at hi
      have hdec := logLik_sub_null_eq M hn1 hh_pos hμ_i d
      have h0 : M_crit n d q0 - M_lim q0 = 0 := by
        simp [M_crit, M_lim, q0, limitLogLik_zero_theta0 M hh_pos]
      have hcrit_sub : M_crit n d (q_hat_sub n d) - M_lim (q_hat_sub n d) =
          ∑ i : Fin m, ((d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0) *
            Real.log (totalHazard M (q_hat n d).1 (q_hat n d).2 i / M.h i M.theta0) := by
        simp only [M_crit, M_lim, hn0, ↓reduceIte, q_hat_sub]
        rw [hdec, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, add_sub_cancel_right,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hn_pos.ne']
      rw [h0, sub_zero, hcrit_sub]
      have hbound_sum : ∑ i : Fin m, ((d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0) *
            Real.log (totalHazard M (q_hat n d).1 (q_hat n d).2 i / M.h i M.theta0) ≤
          (Real.sqrt (n : ℝ))⁻¹ * G n d * dist (q_hat_sub n d) q0 := by
        calc ∑ i : Fin m, ((d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0) *
              Real.log (totalHazard M (q_hat n d).1 (q_hat n d).2 i / M.h i M.theta0)
            ≤ |∑ i : Fin m, _| := le_abs_self _
          _ ≤ ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| *
                |Real.log (totalHazard M (q_hat n d).1 (q_hat n d).2 i / M.h i M.theta0)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
          _ ≤ ∑ i : Fin m, |(d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0| *
                (L * dist (q_hat_sub n d) q0) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hli := hlog_lip i v hv_r₀
              rw [hv0, hvtail] at hli
              exact hli.trans (by
                calc C₁ * ‖v‖ ≤ C₁ * (Real.sqrt 2 * dist (q_hat_sub n d) q0) :=
                      mul_le_mul_of_nonneg_left hv_le_dist hC₁_pos.le
                  _ = L * dist (q_hat_sub n d) q0 := by dsimp only [L]; ring)
          _ = (Real.sqrt (n : ℝ))⁻¹ * G n d * dist (q_hat_sub n d) q0 := by
              dsimp only [G]
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hdiv_in : (d i : ℝ) / (n : ℝ) - M.eBar i * M.h i M.theta0 =
                  ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / (n : ℝ) := by
                field_simp [hn_pos.ne']
              rw [hdiv_in, abs_div, abs_div, abs_of_pos hn_pos, abs_of_pos hsqrt_pos]
              have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              field_simp [hsqrt_pos.ne', hn_pos.ne']
              rw [hsq]
              ring
      exact hbound_sum.trans (le_add_of_nonneg_right (by positivity))
  have hcons_sub : Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | δ₁ ≤ dist (q_hat_sub n d) q0}) atTop (𝓝 0) :=
    (hq_cons δ₁ hδ₁_pos).congr fun n ↦ by simp only [Subtype.dist_eq, q_hat_sub, q0]
  have hη_rate : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | c ≤ Real.sqrt (n : ℝ) ^ 2 * η n d}) atTop (𝓝 0) := by
    intro c hc
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hq_approx c hc)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    refine measureReal_mono fun d hd ↦ ?_
    simp only [η, hn0, ↓reduceIte, Set.mem_ofPred_eq] at hd ⊢
    rw [Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul] at hd
    have hpos : c ≤ logLik M n 0 M.theta0 d - logLik M n (q_hat n d).1 (q_hat n d).2 d := by
      rcases le_max_iff.mp hd with hc0 | hcx
      · exact False.elim (hc.not_ge hc0)
      · exact hcx
    exact ⟨(0, M.theta0), h0_mem, by linarith⟩
  have hG_tight : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (poissonExperiment M n 0 M.theta0).real {d : Fin m → ℕ | K ≤ G n d} < δ := by
    intro δ hδ
    obtain ⟨R, _, hev_R⟩ := resid_norm_tight hh_pos hδ
    refine ⟨L * R + 1, by positivity, ?_⟩
    filter_upwards [hev_R] with n hn
    have hsub : {d : Fin m → ℕ | L * R + 1 ≤ G n d} ⊆ {d : Fin m → ℕ | R ≤ ∑ i : Fin m,
        |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)|} := by
      intro d hd
      simp only [G, Set.mem_ofPred_eq] at hd ⊢
      by_contra! hlt
      have hmul : L * ∑ i : Fin m,
            |((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) / Real.sqrt (n : ℝ)| ≤ L * R :=
        mul_le_mul_of_nonneg_left hlt.le hL_nn
      linarith
    exact (measureReal_mono hsub).trans_lt hn
  obtain ⟨C, hC_pos, htight⟩ := uniformTight_mul_dist_of_quadratic_curvature
    hr hc_curv_pos hcurv_sub hη_nn hG_nn hopt hinc hcons_sub hη_rate hG_tight ε hε
  refine ⟨C, hC_pos, ?_⟩
  exact htight.mono fun n hn ↦ by simpa only [Subtype.dist_eq, q_hat_sub, q0] using hn

/-- `√n`-rate tightness of the unrestricted approximate MLE `(kappa_hat n, theta_hat n)` under
`H_0` and `AssumptionsA1toA4`. -/
theorem full_hat_rate_sqrt_n (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | C ≤ Real.sqrt (n : ℝ) * dist (kappa_hat n d, theta_hat n d) (0, M.theta0)}
      < ε := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin p)) := Set.Icc 0 M.kappaBar ×ˢ M.paramSet
  have h0 : (0, M.theta0) ∈ S := ⟨⟨le_rfl, M.kappaBar_pos.le⟩, hA.theta0_mem⟩
  obtain ⟨ε₀, hε₀, hlow⟩ := hA.hazard_pos_lower
  exact sqrt_n_rate_of_compact_subset M h0 hA.h_theta0_pos hA.h_contDiff hA.fisherInfo_posDef
    (fun n d ↦ ⟨hA.kappa_hat_mem n d, hA.theta_hat_mem n d⟩)
    (fun δ hδ ↦ full_hat_consistent hA hδ)
    (fun δ hδ ↦ by
      refine (hA.full_hat_approxMax δ hδ).congr fun n ↦ ?_
      congr 1; ext d
      simp only [S, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, Prod.exists]
      constructor
      · rintro ⟨κ, hκ, θ, hθ, hle⟩; exact ⟨κ, θ, ⟨hκ, hθ⟩, hle⟩
      · rintro ⟨κ, θ, ⟨hκ, hθ⟩, hle⟩; exact ⟨κ, hκ, θ, hθ, hle⟩)
    hε

/-- `√n`-rate tightness of the restricted approximate MLE `θ0_hat n` under `H_0` and
`AssumptionsA1toA4`. -/
theorem theta0_hat_rate_sqrt_n (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | C ≤ Real.sqrt (n : ℝ) * dist (θ0_hat n d) M.theta0} < ε := by
  let S₀ : Set (ℝ × EuclideanSpace ℝ (Fin p)) := {(0 : ℝ)} ×ˢ M.paramSet
  have h0 : (0, M.theta0) ∈ S₀ := ⟨Set.mem_singleton 0, hA.theta0_mem⟩
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | δ ≤ dist ((0 : ℝ), θ0_hat n d) (0, M.theta0)}) atTop (𝓝 0) := by
    intro δ hδ
    refine (theta0_hat_consistent hA hδ).congr fun n ↦ ?_
    congr 1; ext d
    simp [Prod.dist_eq]
  have happrox : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ q ∈ S₀,
        logLik M n 0 (θ0_hat n d) d + δ ≤ logLik M n q.1 q.2 d}) atTop (𝓝 0) := by
    intro δ hδ
    refine (hA.θ0_hat_approxMax δ hδ).congr fun n ↦ ?_
    congr 1; ext d
    simp only [S₀, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Prod.exists]
    constructor
    · rintro ⟨θ, hθ, hle⟩
      exact ⟨0, θ, ⟨rfl, hθ⟩, hle⟩
    · rintro ⟨κ, θ, ⟨rfl, hθ⟩, hle⟩
      exact ⟨θ, hθ, hle⟩
  obtain ⟨C, hC, htight⟩ := sqrt_n_rate_of_compact_subset M h0 hA.h_theta0_pos hA.h_contDiff
    hA.fisherInfo_posDef (fun n d ↦ ⟨Set.mem_singleton 0, hA.θ0_hat_mem n d⟩) hcons happrox hε
  refine ⟨C, hC, htight.mono fun n hn ↦ ?_⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] using hn

/-- Norm-tightness `‖consVec (√n * κ) (√n • (θ - θ_0))‖ = O_P(1)` deduced from `√n`-rate
tightness of `(κ_n, θ_n)`. -/
theorem scaled_consVec_tight_of_sqrt_n_rate (M : MakehamModel m p)
    {q_hat : ℕ → (Fin m → ℕ) → ℝ × EuclideanSpace ℝ (Fin p)}
    (hq_rate : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (poissonExperiment M n 0 M.theta0).real
        {d : Fin m → ℕ | C ≤ Real.sqrt (n : ℝ) * dist (q_hat n d) (0, M.theta0)} < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | K ≤ ‖consVec (Real.sqrt (n : ℝ) * (q_hat n d).1)
        (Real.sqrt (n : ℝ) • ((q_hat n d).2 - M.theta0))‖} < ε := by
  obtain ⟨C, hC, hev⟩ := hq_rate ε hε
  refine ⟨Real.sqrt 2 * C, by positivity, ?_⟩
  filter_upwards [hev] with n hn
  refine (measureReal_mono fun d hd ↦ ?_).trans_lt hn
  simp only [Set.mem_ofPred_eq] at hd ⊢
  let w := consVec (Real.sqrt (n : ℝ) * (q_hat n d).1)
    (Real.sqrt (n : ℝ) • ((q_hat n d).2 - M.theta0))
  have hw_sq : ‖w‖ ^ 2 = (Real.sqrt (n : ℝ) * (q_hat n d).1) ^ 2 +
      ‖Real.sqrt (n : ℝ) • ((q_hat n d).2 - M.theta0)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, w, consVec_zero, consVec_succ]
  have hdist_κ : |(q_hat n d).1| ≤ dist (q_hat n d) (0, M.theta0) := by
    have h1 := (le_max_left (dist (q_hat n d).1 0) (dist (q_hat n d).2 M.theta0)).trans_eq
      (Prod.dist_eq (x := q_hat n d) (y := (0, M.theta0))).symm
    simpa [Real.dist_eq] using h1
  have hdist_θ : ‖(q_hat n d).2 - M.theta0‖ ≤ dist (q_hat n d) (0, M.theta0) := by
    have h1 := (le_max_right (dist (q_hat n d).1 0) (dist (q_hat n d).2 M.theta0)).trans_eq
      (Prod.dist_eq (x := q_hat n d) (y := (0, M.theta0))).symm
    simpa [dist_eq_norm] using h1
  have hnorm_le : ‖w‖ ≤ Real.sqrt 2 * (Real.sqrt (n : ℝ) * dist (q_hat n d) (0, M.theta0)) := by
    have hsq : ‖w‖ ^ 2 ≤
        (Real.sqrt 2 * (Real.sqrt (n : ℝ) * dist (q_hat n d) (0, M.theta0))) ^ 2 := by
      have h1 : (Real.sqrt (n : ℝ) * (q_hat n d).1) ^ 2 ≤
          (Real.sqrt (n : ℝ) * dist (q_hat n d) (0, M.theta0)) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdist_κ 2) (sq_nonneg _)
      have h2 : ‖Real.sqrt (n : ℝ) • ((q_hat n d).2 - M.theta0)‖ ^ 2 ≤
          (Real.sqrt (n : ℝ) * dist (q_hat n d) (0, M.theta0)) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hdist_θ 2) (sq_nonneg _)
      calc ‖w‖ ^ 2 ≤ 2 * (Real.sqrt (n : ℝ) * dist (q_hat n d) (0, M.theta0)) ^ 2 := by
            linarith [hw_sq, h1, h2]
        _ = (Real.sqrt 2 * (Real.sqrt (n : ℝ) * dist (q_hat n d) (0, M.theta0))) ^ 2 := by
            rw [mul_pow (Real.sqrt 2), Real.sq_sqrt (x := 2) (by norm_num)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hprod :
      Real.sqrt 2 * C ≤ Real.sqrt 2 * (Real.sqrt (n : ℝ) * dist (q_hat n d) (0, M.theta0)) :=
    hd.trans hnorm_le
  exact le_of_mul_le_mul_left hprod (Real.sqrt_pos.mpr (by norm_num))

/-- Scaled unrestricted estimator displacement
`w_hat n d = (√n * kappa_hat n d, √n * (theta_hat n d - θ_0))` is `O_P(1)`. -/
theorem full_hat_scaled_tight (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | K ≤ ‖consVec (Real.sqrt (n : ℝ) * kappa_hat n d)
        (Real.sqrt (n : ℝ) • (theta_hat n d - M.theta0))‖} < ε :=
  scaled_consVec_tight_of_sqrt_n_rate M (fun _ hδ ↦ full_hat_rate_sqrt_n M hA hδ) hε

/-- Scaled restricted estimator displacement
`w0_hat n d = (0, √n * (θ0_hat n d - θ_0))` is `O_P(1)`. -/
theorem theta0_hat_scaled_tight (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | K ≤ ‖consVec (0 : ℝ)
        (Real.sqrt (n : ℝ) • (θ0_hat n d - M.theta0))‖} < ε := by
  obtain ⟨K, hK, hev⟩ := scaled_consVec_tight_of_sqrt_n_rate M
    (q_hat := fun n d ↦ ((0 : ℝ), θ0_hat n d))
    (fun δ hδ ↦ by
      obtain ⟨C, hC, hev⟩ := theta0_hat_rate_sqrt_n M hA hδ
      refine ⟨C, hC, hev.mono fun n hn ↦ ?_⟩
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hn)
    hε
  refine ⟨K, hK, hev.mono fun n hn ↦ ?_⟩
  have heq : {d : Fin m → ℕ | K ≤ ‖consVec (0 : ℝ)
        (Real.sqrt (n : ℝ) • (θ0_hat n d - M.theta0))‖} =
      {d : Fin m → ℕ | K ≤ ‖consVec (Real.sqrt (n : ℝ) * ((0 : ℝ), θ0_hat n d).1)
        (Real.sqrt (n : ℝ) • (((0 : ℝ), θ0_hat n d).2 - M.theta0))‖} := by
    ext d; dsimp only; rw [mul_zero]
  rwa [heq]

end RateOfConvergence

end Papers.arxiv_2610_03685

end
