module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24191.CaseStudyClaimII
public import Papers.arxiv_2610_24191.CaseStudyClaimIII

/-!
# Tightness of the Sign-Invariant Fréchet Mean SDP: Proposition 5.1

This file assembles Proposition 5.1 (`prop.bounds in figure of merit`, `CaseStudy.tex:58-87`)
of Mixon, Needham, and Willey, *Certifiably Correct Fréchet Means in Orbit Spaces*
(`arXiv:2610.24191v2`), together with the Fréchet mean optimality corollary, strict separation
regime, and explicit non-vacuity witness, under standard Lean axioms.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open MeasureTheory ProbabilityTheory

section Proposition51

/-- **Proposition 5.1** (`prop.bounds in figure of merit`, `CaseStudy.tex:58-87`): there exist
universal constants `C, c > 0` such that whenever `ε ∈ (0, 1/2)`, `C * log (n ^ 2 / ε) ≤ d ≤ n`,
and `‖x‖ = 1`:
1. `σ ^ 2 ≤ c / √(d * log (n ^ 2 / ε))` implies `P({x_i} aligned) > 1 - ε`;
2. `σ ^ 2 ≥ C / √d` implies `P({x_i} not aligned) > 1 - ε`;
3. `σ ^ 2 ≤ c / log (n ^ 2 / ε)` implies `P({x_i} SDP aligned) > 1 - ε`. -/
theorem prop_bounds_in_figure_of_merit :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∀ {d n : ℕ}, C * Real.log ((n : ℝ) ^ 2 / ε) ≤ (d : ℝ) → d ≤ n →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, ‖x‖ = 1 →
      ∀ {σ : ℝ},
        (σ ^ 2 ≤ c / √((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε)) →
          1 - ε < (gaussianSignSampleMeasure d n x σ).real
            {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω}) ∧
        (C / √(d : ℝ) ≤ σ ^ 2 →
          1 - ε < (gaussianSignSampleMeasure d n x σ).real
            {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω}) ∧
        (σ ^ 2 ≤ c / Real.log ((n : ℝ) ^ 2 / ε) →
          1 - ε < (gaussianSignSampleMeasure d n x σ).real
            {ω | IsSDPAligned ω}) :=
  ⟨1024, by norm_num, 1 / 256, by norm_num, fun {_} hε {_ _} hd hdn {_} hx {_} ↦
    ⟨claimI_aligned_prob_gt hε hd hdn hx,
     claimII_not_aligned_prob_gt hε hd hdn hx,
     claimIII_sdpAligned_prob_gt hε hd hdn hx⟩⟩

/-- **Fréchet mean optimality corollary** (`CaseStudy.tex:89-98`, via
`IsSDPAligned.isFrechetMeanMetric`): in the Claim III high-noise regime
`σ ^ 2 ≤ (1 / 256) / log (n ^ 2 / ε)`, the sign-invariant orbit of the Euclidean mean
`euclideanMean ω` is a global Fréchet mean in `ℝ^d / ±` with probability strictly greater than
`1 - ε`. -/
theorem isFrechetMeanMetric_euclideanMean_prob_gt_of_gaussian
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {d n : ℕ}
    (hd : 1024 * Real.log ((n : ℝ) ^ 2 / ε) ≤ (d : ℝ)) (hdn : d ≤ n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) {σ : ℝ}
    (hσ : σ ^ 2 ≤ (1 / 256 : ℝ) / Real.log ((n : ℝ) ^ 2 / ε)) :
    1 - ε < (gaussianSignSampleMeasure d n x σ).real
      {ω | IsFrechetMeanMetric
        (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin d))) (ω i))
        (orbitMk (signGroup (EuclideanSpace ℝ (Fin d))) (euclideanMean ω))} := by
  have hsdp := claimIII_sdpAligned_prob_gt hε hd hdn hx hσ
  have hmono : (gaussianSignSampleMeasure d n x σ).real {ω | IsSDPAligned ω} ≤
      (gaussianSignSampleMeasure d n x σ).real
        {ω | IsFrechetMeanMetric
          (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin d))) (ω i))
          (orbitMk (signGroup (EuclideanSpace ℝ (Fin d))) (euclideanMean ω))} :=
    measureReal_mono (fun _ h ↦ h.isFrechetMeanMetric) (measure_ne_top _ _)
  exact hsdp.trans_le hmono

/-- **Separation regime** (`CaseStudy.tex:89-98`): for any `ε ∈ (0, 1/2)`, there exist `d, n`,
a unit vector `x ∈ S^{d-1}`, and noise level `σ` in the gap `1 / √d ≲ σ^2 ≲ 1 / log (n^2 / ε)`
such that the Gaussian sample is simultaneously SDP aligned with probability `> 1 - ε`, not
sign-aligned with probability `> 1 - ε`, and both SDP aligned and not sign-aligned with probability
strictly greater than `1 - 2 * ε > 0`. -/
theorem exists_gaussian_sdpAligned_not_aligned_separation
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ),
      ‖x‖ = 1 ∧
      1024 * Real.log ((n : ℝ) ^ 2 / ε) ≤ (d : ℝ) ∧ d ≤ n ∧
      1024 / √(d : ℝ) ≤ σ ^ 2 ∧
      σ ^ 2 ≤ (1 / 256 : ℝ) / Real.log ((n : ℝ) ^ 2 / ε) ∧
      1 - ε < (gaussianSignSampleMeasure d n x σ).real {ω | IsSDPAligned ω} ∧
      1 - ε < (gaussianSignSampleMeasure d n x σ).real
        {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} ∧
      1 - 2 * ε < (gaussianSignSampleMeasure d n x σ).real
        {ω | IsSDPAligned ω ∧
          ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} := by
  have hε0 : 0 < ε := hε.1
  let E : ℕ := Nat.ceil (1 / ε)
  let M : ℕ := max E (9 * 262144 + 1)
  have hM_ge : 9 * 262144 + 1 ≤ M := le_max_right _ _
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let d : ℕ := M ^ 4
  have hd_pos_nat : 0 < d := pow_pos hM1 4
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos_nat
  have hsqrt_d : √(d : ℝ) = (M : ℝ) ^ 2 := by
    rw [show (d : ℝ) = ((M : ℝ) ^ 2) ^ 2 by push_cast [d]; ring, Real.sqrt_sq (by positivity)]
  have hlog_bound : Real.log ((d : ℝ) ^ 2 / ε) < 9 * (M : ℝ) := by
    have hE : 1 / ε ≤ (M : ℝ) := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_left E _)
    have hle1 : (d : ℝ) ^ 2 / ε ≤ (M : ℝ) ^ 9 := by
      calc (d : ℝ) ^ 2 / ε
          = (M : ℝ) ^ 8 * (1 / ε) := by push_cast [d]; ring
        _ ≤ (M : ℝ) ^ 8 * (M : ℝ) := mul_le_mul_of_nonneg_left hE (by positivity)
        _ = (M : ℝ) ^ 9 := by ring
    have hle2 : Real.log ((d : ℝ) ^ 2 / ε) ≤ Real.log ((M : ℝ) ^ 9) :=
      Real.log_le_log (by positivity) hle1
    have hle3 : Real.log ((M : ℝ) ^ 9) = 9 * Real.log (M : ℝ) := by
      rw [Real.log_pow]; norm_num
    have hle4 : Real.log (M : ℝ) ≤ (M : ℝ) - 1 := Real.log_le_sub_one_of_pos hMpos
    linarith
  have hlog_pos : 0 < Real.log ((d : ℝ) ^ 2 / ε) := by
    have hd2 : (2 : ℝ) < (d : ℝ) ^ 2 / ε := by
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
      have hd_ge : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
        have hM1_real : (1 : ℝ) ≤ M := by linarith
        calc (1 : ℝ) = (1 : ℝ) ^ 8 := by norm_num
          _ ≤ (M : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hM1_real 8
          _ = (d : ℝ) ^ 2 := by push_cast [d]; ring
      calc (2 : ℝ) = 1 / (1 / 2) := by norm_num
        _ < 1 / ε := div_lt_div_of_pos_left (by norm_num) hε0 hε.2
        _ ≤ (d : ℝ) ^ 2 / ε := div_le_div_of_nonneg_right hd_ge hε0.le
    exact Real.log_pos (by linarith)
  have hgap : 262144 * Real.log ((d : ℝ) ^ 2 / ε) ≤ √(d : ℝ) := by
    have hM_real : (9 * 262144 + 1 : ℝ) ≤ M := by exact_mod_cast hM_ge
    rw [hsqrt_d]; nlinarith
  have hd_cond : 1024 * Real.log ((d : ℝ) ^ 2 / ε) ≤ (d : ℝ) := by
    have h1 : √(d : ℝ) ≤ (d : ℝ) := by
      rw [hsqrt_d]
      have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      calc (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 := pow_le_pow_right₀ hM_ge1 (by norm_num)
        _ = (d : ℝ) := by push_cast [d]; rfl
    linarith
  let i₀ : Fin d := ⟨0, hd_pos_nat⟩
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ if i = i₀ then 1 else 0)
  have hx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [x, hi])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp [x]
    nlinarith [norm_nonneg x]
  let σ : ℝ := √(1024 / √(d : ℝ))
  have hσ2_eq : σ ^ 2 = 1024 / √(d : ℝ) := Real.sq_sqrt (by positivity)
  have hσ_low : 1024 / √(d : ℝ) ≤ σ ^ 2 := hσ2_eq.ge
  have hσ_high : σ ^ 2 ≤ (1 / 256 : ℝ) / Real.log ((d : ℝ) ^ 2 / ε) := by
    rw [hσ2_eq, div_le_div_iff₀ (Real.sqrt_pos.mpr hd_pos) hlog_pos]
    linarith
  have hIII := claimIII_sdpAligned_prob_gt hε hd_cond le_rfl hx hσ_high
  have hII := claimII_not_aligned_prob_gt hε hd_cond le_rfl hx hσ_low
  let μ := gaussianSignSampleMeasure d d x σ
  let A : Set (Fin d → EuclideanSpace ℝ (Fin d)) := {ω | IsSDPAligned ω}
  let B : Set (Fin d → EuclideanSpace ℝ (Fin d)) :=
    {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω}
  have hA : MeasurableSet A := measurableSet_isSDPAligned d d
  have hB : MeasurableSet B := (measurableSet_isAlignedFamily_signGroup d d).compl
  have hinter : 1 - 2 * ε < μ.real (A ∩ B) := by
    have h1 := measureReal_add_measureReal_compl (μ := μ) (hA.inter hB)
    have hcompl : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
    have hunion : μ.real (Aᶜ ∪ Bᶜ) ≤ μ.real Aᶜ + μ.real Bᶜ := measureReal_union_le _ _
    have hcompA := measureReal_add_measureReal_compl (μ := μ) hA
    have hcompB := measureReal_add_measureReal_compl (μ := μ) hB
    rw [probReal_univ] at h1 hcompA hcompB
    rw [hcompl] at h1
    linarith
  exact ⟨d, d, x, σ, hx, hd_cond, le_rfl, hσ_low, hσ_high, hIII, hII, hinter⟩

/-- **Non-vacuity witness for Proposition 5.1**: exhibits universal constants `C = 1024` and
`c = 1 / 256` satisfying Proposition 5.1 together with explicit parameters `(ε, d, n, x, σ₁, σ₂)`
inhabiting all three regimes (Claim I via `σ₁`, Claim II via `σ₂`, and Claim III via both `σ₁` and
`σ₂`). -/
theorem prop_bounds_in_figure_of_merit_nonvacuous :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      (∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        ∀ {d n : ℕ}, C * Real.log ((n : ℝ) ^ 2 / ε) ≤ (d : ℝ) → d ≤ n →
        ∀ {x : EuclideanSpace ℝ (Fin d)}, ‖x‖ = 1 →
        ∀ {σ : ℝ},
          (σ ^ 2 ≤ c / √((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε)) →
            1 - ε < (gaussianSignSampleMeasure d n x σ).real
              {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω}) ∧
          (C / √(d : ℝ) ≤ σ ^ 2 →
            1 - ε < (gaussianSignSampleMeasure d n x σ).real
              {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω}) ∧
          (σ ^ 2 ≤ c / Real.log ((n : ℝ) ^ 2 / ε) →
            1 - ε < (gaussianSignSampleMeasure d n x σ).real
              {ω | IsSDPAligned ω})) ∧
      (∃ (ε : ℝ) (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (σ₁ σ₂ : ℝ),
        ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        C * Real.log ((n : ℝ) ^ 2 / ε) ≤ (d : ℝ) ∧ d ≤ n ∧ ‖x‖ = 1 ∧
        σ₁ ^ 2 ≤ c / √((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε)) ∧
        C / √(d : ℝ) ≤ σ₂ ^ 2 ∧ σ₂ ^ 2 ≤ c / Real.log ((n : ℝ) ^ 2 / ε)) := by
  have hε : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨d, n, x, σ₂, hx, hd, hdn, hσ2_low, hσ2_high, _⟩ :=
    exists_gaussian_sdpAligned_not_aligned_separation hε
  refine ⟨1024, by norm_num, 1 / 256, by norm_num, ?_,
    ⟨1 / 4, d, n, x, 0, σ₂, hε, hd, hdn, hx, ?_, hσ2_low, hσ2_high⟩⟩
  · intro ε hε' d' n' hd' hdn' x' hx' σ'
    exact ⟨claimI_aligned_prob_gt hε' hd' hdn' hx',
      claimII_not_aligned_prob_gt hε' hd' hdn' hx',
      claimIII_sdpAligned_prob_gt hε' hd' hdn' hx'⟩
  · rw [zero_pow (by norm_num : 2 ≠ 0)]; positivity

end Proposition51

end Papers.arxiv_2610_24191
