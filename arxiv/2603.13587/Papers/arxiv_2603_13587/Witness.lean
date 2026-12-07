module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Non-Degenerate Domain Witness for `SSMProblem` and `SSMMainAssumption`

Explicit non-degenerate instantiation (`nontrivialSSMProblem`) jointly satisfying all clauses of
`SSMMainAssumption` (`main.tex:269-305`) on nontrivial dimensions (`2 ≤ n`, `n ≤ d'`), compact
convex `ΩSet` with open bounded `ΩTilde`, compact convex `U`, time/input/control-dependent `A, B`,
and full-column-rank readout `C`, proved under standard Lean axioms.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`, Section 2.2):
Assumption 2.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 5. Non-Degenerate Witness for `SSMProblem` and `SSMMainAssumption` -/

section NondegenerateWitness

private noncomputable def witnessIntegralAt (t : ℝ) :
    C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ω ↦ ∫ s in (0 : ℝ)..(Set.projIcc 0 1 zero_le_one t : ℝ),
        (ω (Set.projIcc 0 1 zero_le_one s)).ofLp 0
      map_add' := fun ω₁ ω₂ ↦ by
        have hi : ∀ ω : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)),
            IntervalIntegrable (fun s ↦ (ω (Set.projIcc 0 1 zero_le_one s)).ofLp 0)
              volume 0 (Set.projIcc 0 1 zero_le_one t : ℝ) := fun ω ↦
          ((PiLp.continuous_apply 2 _ 0).comp
            (ω.continuous.comp continuous_projIcc)).intervalIntegrable _ _
        simpa [ContinuousMap.add_apply] using intervalIntegral.integral_add (hi ω₁) (hi ω₂)
      map_smul' := fun c ω ↦ by
        simp only [ContinuousMap.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul c _ }
    1 (fun ω ↦ by
      rw [one_mul]; have htau := (Set.projIcc 0 1 zero_le_one t).2
      have hbd : ∀ s ∈ uIoc (0 : ℝ) (Set.projIcc 0 1 zero_le_one t : ℝ),
          ‖(ω (Set.projIcc 0 1 zero_le_one s)).ofLp 0‖ ≤ ‖ω‖ := fun s _ ↦
        (PiLp.norm_apply_le (ω (Set.projIcc 0 1 zero_le_one s)) 0).trans
          (ContinuousMap.norm_coe_le_norm ω _)
      calc ‖∫ s in (0 : ℝ)..(Set.projIcc 0 1 zero_le_one t : ℝ),
            (ω (Set.projIcc 0 1 zero_le_one s)).ofLp 0‖
          ≤ ‖ω‖ * |(Set.projIcc 0 1 zero_le_one t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ ≤ ‖ω‖ * 1 := by gcongr; rw [sub_zero, abs_of_nonneg htau.1]; exact htau.2
        _ = ‖ω‖ := mul_one _)

private lemma norm_witnessIntegralAt_le (t : ℝ) : ‖witnessIntegralAt t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma abs_witnessIntegralAt_le_two {t : ℝ}
    {ω : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))}
    (hω : ω ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) 2) :
    |witnessIntegralAt t ω| ≤ 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hω
  exact (((witnessIntegralAt t).le_opNorm ω).trans
    (mul_le_of_le_one_left (norm_nonneg ω) (norm_witnessIntegralAt_le t))).trans hω.le

private lemma norm_witnessIntegralAt_sub_le (t s : ℝ) :
    ‖witnessIntegralAt t - witnessIntegralAt s‖ ≤ |t - s| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun ω ↦ ?_
  rw [sub_apply, Real.norm_eq_abs]
  let f : ℝ → ℝ := fun r ↦ (ω (Set.projIcc 0 1 zero_le_one r)).ofLp 0
  have hf_cont : Continuous f :=
    (PiLp.continuous_apply 2 _ 0).comp (ω.continuous.comp continuous_projIcc)
  change |(∫ r in (0 : ℝ)..(Set.projIcc 0 1 zero_le_one t : ℝ), f r) -
      ∫ r in (0 : ℝ)..(Set.projIcc 0 1 zero_le_one s : ℝ), f r| ≤ |t - s| * ‖ω‖
  rw [intervalIntegral.integral_interval_sub_left (hf_cont.intervalIntegrable _ _)
    (hf_cont.intervalIntegrable _ _)]
  have hbd : ∀ r ∈ uIoc (Set.projIcc 0 1 zero_le_one s : ℝ)
      (Set.projIcc 0 1 zero_le_one t : ℝ), ‖f r‖ ≤ ‖ω‖ := fun r _ ↦
    (PiLp.norm_apply_le (ω (Set.projIcc 0 1 zero_le_one r)) 0).trans
      (ContinuousMap.norm_coe_le_norm ω _)
  calc ‖∫ r in (Set.projIcc 0 1 zero_le_one s : ℝ)..(Set.projIcc 0 1 zero_le_one t : ℝ), f r‖
      ≤ ‖ω‖ * |(Set.projIcc 0 1 zero_le_one t : ℝ) - (Set.projIcc 0 1 zero_le_one s : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ ≤ ‖ω‖ * |t - s| :=
        mul_le_mul_of_nonneg_left (Set.abs_projIcc_sub_projIcc zero_le_one) (norm_nonneg _)
    _ = |t - s| * ‖ω‖ := mul_comm _ _

private lemma continuous_witnessIntegralAt : Continuous witnessIntegralAt := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]; refine (norm_witnessIntegralAt_sub_le t t₀).trans_lt ?_
  rwa [Real.dist_eq] at ht

private lemma continuous_witnessIntegralAt_pair :
    Continuous (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ↦
      witnessIntegralAt p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, ω₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  let δ : ℝ := min 1 (ε / (2 * (‖ω₀‖ + 2)))
  refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun ⟨t, ω⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.norm_eq_abs, dist_eq_norm] at hdist
  dsimp only at hdist
  have hω_le : ‖ω‖ ≤ ‖ω₀‖ + 1 := by
    calc ‖ω‖ = ‖(ω - ω₀) + ω₀‖ := by simp
      _ ≤ ‖ω - ω₀‖ + ‖ω₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖ω₀‖ := add_le_add (hdist.2.le.trans (min_le_left _ _)) le_rfl
      _ = ‖ω₀‖ + 1 := add_comm _ _
  rw [Real.dist_eq]
  calc |witnessIntegralAt t ω - witnessIntegralAt t₀ ω₀|
      ≤ |witnessIntegralAt t ω - witnessIntegralAt t₀ ω| +
          |witnessIntegralAt t₀ ω - witnessIntegralAt t₀ ω₀| := abs_sub_le _ _ _
    _ ≤ ‖witnessIntegralAt t - witnessIntegralAt t₀‖ * ‖ω‖ +
          ‖witnessIntegralAt t₀‖ * ‖ω - ω₀‖ := add_le_add
        (by simpa [Real.norm_eq_abs] using (witnessIntegralAt t - witnessIntegralAt t₀).le_opNorm ω)
        (by simpa [Real.norm_eq_abs, ← map_sub] using (witnessIntegralAt t₀).le_opNorm (ω - ω₀))
    _ ≤ |t - t₀| * (‖ω₀‖ + 1) + 1 * ‖ω - ω₀‖ :=
        add_le_add (mul_le_mul (norm_witnessIntegralAt_sub_le t t₀) hω_le (norm_nonneg _)
          (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (norm_witnessIntegralAt_le t₀) (norm_nonneg _))
    _ < δ * (‖ω₀‖ + 1) + δ :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hdist.1.le (by positivity))
          (by simpa using hdist.2)
    _ = δ * (‖ω₀‖ + 2) := by ring
    _ ≤ (ε / (2 * (‖ω₀‖ + 2))) * (‖ω₀‖ + 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private noncomputable def witnessConstPath :
    ℝ →L[ℝ] C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ContinuousMap.const _ (WithLp.toLp 2 fun _ ↦ c)
      map_add' := fun _ _ ↦ by ext τ i; simp
      map_smul' := fun _ _ ↦ by ext τ i; simp }
    1 (fun c ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg c)]
      intro _; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs])

private noncomputable def witnessOmegaSet : Set C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
  witnessConstPath '' Icc (-1 : ℝ) 1

private noncomputable def witnessProbMeasure : Measure ↥witnessOmegaSet :=
  let ν₀ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)
  let φ : ℝ → ↥witnessOmegaSet := fun c ↦
    let c' := (Set.projIcc (-1 : ℝ) 1 (by norm_num) c : ℝ)
    ⟨witnessConstPath c', c', (Set.projIcc (-1 : ℝ) 1 (by norm_num) c).2, rfl⟩
  Measure.map φ ν₀

private lemma isProbabilityMeasure_witnessProbMeasure :
    IsProbabilityMeasure witnessProbMeasure := by
  let ν₀ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)
  have hν₀ : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩; simp only [ν₀, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_neg_eq_add]
    norm_num; rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hφ : Continuous (fun c : ℝ ↦
      (⟨witnessConstPath (Set.projIcc (-1 : ℝ) 1 (by norm_num) c),
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) c : ℝ),
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) c).2, rfl⟩ : ↥witnessOmegaSet)) :=
    (witnessConstPath.continuous.comp (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  refine ⟨?_⟩; change (Measure.map _ ν₀) univ = 1
  rw [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ]; exact hν₀.measure_univ

private noncomputable def witnessTargetCLM :
    C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mkContinuous
    { toFun := fun ω ↦
        ⟨fun τ ↦ WithLp.toLp 2 fun i : Fin 2 ↦
            if i = 0 then witnessIntegralAt 1 ω else τ.1 * witnessIntegralAt 1 ω,
          (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
            by_cases hi : i = 0
            · simp only [hi, ↓reduceIte]; exact continuous_const
            · simp only [hi, ↓reduceIte]; exact continuous_subtype_val.mul continuous_const)⟩
      map_add' := fun ω₁ ω₂ ↦ by
        ext τ i; by_cases hi : i = 0 <;> simp [hi, map_add, mul_add]
      map_smul' := fun c ω ↦ by
        ext τ i; by_cases hi : i = 0 <;> simp [hi, map_smul]; ring }
    2 (fun ω ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]; intro τ
      have h1 : |witnessIntegralAt 1 ω| ≤ ‖ω‖ :=
        ((witnessIntegralAt 1).le_opNorm ω).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_witnessIntegralAt_le 1))
      have habs : |τ.1 * witnessIntegralAt 1 ω| ≤ ‖ω‖ := by
        rw [abs_mul, abs_of_nonneg τ.2.1]
        exact (mul_le_mul τ.2.2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      have hsq1 : witnessIntegralAt 1 ω ^ 2 ≤ ‖ω‖ ^ 2 := by
        rw [← sq_abs (witnessIntegralAt 1 ω)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsq2 : (τ.1 * witnessIntegralAt 1 ω) ^ 2 ≤ ‖ω‖ ^ 2 := by
        rw [← sq_abs (τ.1 * witnessIntegralAt 1 ω)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc Real.sqrt (witnessIntegralAt 1 ω ^ 2 + (τ.1 * witnessIntegralAt 1 ω) ^ 2)
          ≤ Real.sqrt ((2 * ‖ω‖) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ω])
        _ = 2 * ‖ω‖ := Real.sqrt_sq (by positivity))

private noncomputable def witnessOutCurve (r : ℝ) :
    C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) where
  toFun τ := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then r else τ.1 * r
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact continuous_const
      · simp only [hi, ↓reduceIte]; exact continuous_subtype_val.mul continuous_const)

private lemma continuous_witnessOutCurve : Continuous witnessOutCurve :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact continuous_fst
      · simp only [hi, ↓reduceIte]; exact (continuous_subtype_val.comp continuous_snd).mul
          continuous_fst))

private noncomputable def witnessU0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private noncomputable def witnessE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable def witnessE1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
private def witnessE01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
private noncomputable def witnessLA : EuclideanSpace ℝ (Fin 1) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  witnessU0CLM.smulRight (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def witnessA (t : ℝ) (ω : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
    (u : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 2) (Fin 2) ℝ :=
  witnessLA u + witnessIntegralAt t ω • witnessE01

private noncomputable def witnessB (t : ℝ) (ω : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  (witnessU0CLM u * witnessIntegralAt t ω) • witnessE0 + witnessIntegralAt t ω • witnessE1

private noncomputable def witnessX0 (ω : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) :
    EuclideanSpace ℝ (Fin 2) := witnessIntegralAt 1 ω • witnessE0 + witnessE1

/-- Concrete non-degenerate `SSMProblem 2 1 1 2` (`T = 1`, `α = 1`, `β = 2`,
`U = closedBall 0 1`, compact convex `ΩSet`, open bounded `ΩTilde = ball 0 2`, time-, input-,
and control-dependent `A, B`, and full-rank `C = 1`). -/
noncomputable def nontrivialSSMProblem : SSMProblem 2 1 1 2 where
  T := 1; hT := zero_lt_one; α := 1; hα := zero_lt_one; β := 2; hβ := two_pos
  ΩTilde := Metric.ball 0 2; ΩSet := witnessOmegaSet
  hΩ_sub := by
    rintro ω ⟨c, hc, rfl⟩; rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖witnessConstPath c‖ ≤ |c| := by
      simpa [Real.norm_eq_abs] using (witnessConstPath.le_opNorm c).trans
        (mul_le_of_le_one_left (norm_nonneg c) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
    linarith [abs_le.mpr ⟨hc.1, hc.2⟩]
  μ := witnessProbMeasure; isProb := isProbabilityMeasure_witnessProbMeasure
  ΩOut := witnessOutCurve '' Icc (-2 : ℝ) 2; FTarget := witnessTargetCLM
  hF_maps := fun ω hω ↦ ⟨witnessIntegralAt 1 ω, abs_le.mp (abs_witnessIntegralAt_le_two hω),
    by ext τ i; rfl⟩
  x₀ := witnessX0
  hx₀_cont := (((witnessIntegralAt 1).continuous.smul continuous_const).add
    continuous_const).continuousOn
  U := Metric.closedBall 0 1; A := witnessA; B := witnessB; C := (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma witness_norm_u0CLM : ‖witnessU0CLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le u 0

private lemma witness_norm_e0 : ‖witnessE0‖ = 1 := by simp [witnessE0, PiLp.norm_single]

private lemma witness_smulRight_cont {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (v : F₀) :
    Continuous (fun L : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ ↦ L.smulRight v) :=
  ((ContinuousLinearMap.smulRightL ℝ _ _).flip v).continuous

private lemma witness_norm_smulRight_le {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] (c : E₀ →L[ℝ] ℝ) (v : F₀) :
    ‖c.smulRight v‖ ≤ ‖c‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (c.le_opNorm x) (norm_nonneg _)).trans_eq (by ring)

private lemma witness_bound_out : ∀ ω' ∈ witnessOutCurve '' Icc (-2 : ℝ) 2, ‖ω'‖ ≤ 4 := by
  rintro _ ⟨r, hr, rfl⟩; rw [ContinuousMap.norm_le _ (by norm_num)]; intro τ
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [witnessOutCurve, ContinuousMap.coe_mk, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
  have hτr2 : (τ.1 * r) ^ 2 ≤ 4 := by
    have : |τ.1 * r| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg τ.2.1]
      exact (mul_le_mul τ.2.2 (abs_le.mpr hr) (abs_nonneg r) zero_le_one).trans_eq (one_mul _)
    nlinarith [abs_le.mp this]
  exact (Real.sqrt_le_sqrt (show r ^ 2 + (τ.1 * r) ^ 2 ≤ (4 : ℝ) ^ 2 by linarith)).trans_eq
    (Real.sqrt_sq (by norm_num))

private lemma witness_fderiv_u_A (t : ℝ) (ω : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
    (u : EuclideanSpace ℝ (Fin 1)) : fderiv ℝ (fun v ↦ witnessA t ω v) u = witnessLA := by
  have heq : (fun v ↦ witnessA t ω v) =
      fun v ↦ witnessLA v + witnessIntegralAt t ω • witnessE01 := rfl
  rw [heq]; exact (witnessLA.hasFDerivAt.add_const _).fderiv

private lemma witness_fderiv_u_B (t : ℝ) (ω : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
    (u : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun v ↦ witnessB t ω v) u =
      (witnessIntegralAt t ω • witnessU0CLM).smulRight witnessE0 := by
  let L := (witnessIntegralAt t ω • witnessU0CLM).smulRight witnessE0
  have heq : (fun v ↦ witnessB t ω v) = fun v ↦ L v + witnessIntegralAt t ω • witnessE1 := by
    ext v i; simp [witnessB, L, mul_comm]
  rw [heq]; exact (L.hasFDerivAt.add_const _).fderiv

private lemma witness_d2_u_A (t : ℝ) (ω : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
    (u : EuclideanSpace ℝ (Fin 1)) : iteratedFDeriv ℝ 2 (fun v ↦ witnessA t ω v) u = 0 := by
  have h1 : iteratedFDeriv ℝ 1 (fun v ↦ witnessA t ω v) = fun _ ↦
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 1))
        (Matrix (Fin 2) (Fin 2) ℝ)).symm witnessLA := by
    ext v m; rw [iteratedFDeriv_one_apply, witness_fderiv_u_A]; simp
  rw [iteratedFDeriv_succ_eq_comp_left, h1]; simp only [Function.comp_apply, fderiv_const_apply]
  ext m; simp

private lemma witness_d2_u_B (t : ℝ) (ω : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
    (u : EuclideanSpace ℝ (Fin 1)) : iteratedFDeriv ℝ 2 (fun v ↦ witnessB t ω v) u = 0 := by
  have h1 : iteratedFDeriv ℝ 1 (fun v ↦ witnessB t ω v) = fun _ ↦
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))).symm
        ((witnessIntegralAt t ω • witnessU0CLM).smulRight witnessE0) := by
    ext v m; rw [iteratedFDeriv_one_apply, witness_fderiv_u_B]; simp
  rw [iteratedFDeriv_succ_eq_comp_left, h1]; simp only [Function.comp_apply, fderiv_const_apply]
  ext m; simp

private lemma witness_bound_A :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) 2,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖witnessA t ω u‖ ≤ 4 := by
  intro t _ ω hω u hu; rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hu0 : |u.ofLp 0| ≤ 1 := (PiLp.norm_apply_le u 0).trans hu
  have hwt : |witnessIntegralAt t ω| ≤ 2 := abs_witnessIntegralAt_le_two hω
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    rw [← matVecLI.norm_map]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, matVecLI_apply, show matVec (1 : Matrix (Fin 2) (Fin 2) ℝ) x = x by
      ext i; simp [matVec_apply]]
  have hE01 : ‖witnessE01‖ ≤ 1 := by
    rw [← matVecLI.norm_map]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, matVecLI_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [matVec_apply, witnessE01, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero, zero_add, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x.ofLp 0)])
  calc ‖witnessA t ω u‖
      ≤ ‖u.ofLp 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖witnessIntegralAt t ω • witnessE01‖ :=
        norm_add_le _ _
    _ = |u.ofLp 0| * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + |witnessIntegralAt t ω| * ‖witnessE01‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * 1 + 2 * 1 := add_le_add (mul_le_mul hu0 h1 (norm_nonneg _) zero_le_one)
        (mul_le_mul hwt hE01 (norm_nonneg _) (by positivity))
    _ ≤ 4 := by norm_num

private lemma witness_bound_B :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) 2,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖witnessB t ω u‖ ≤ 5 := by
  intro t _ ω hω u hu; rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hu0 : |witnessU0CLM u| ≤ 1 := (witnessU0CLM.le_opNorm u).trans
    ((mul_le_of_le_one_left (norm_nonneg u) witness_norm_u0CLM).trans hu)
  have hwt : |witnessIntegralAt t ω| ≤ 2 := abs_witnessIntegralAt_le_two hω
  have he1 : ‖witnessE1‖ = 1 := by simp [witnessE1, PiLp.norm_single]
  calc ‖witnessB t ω u‖
      ≤ ‖(witnessU0CLM u * witnessIntegralAt t ω) • witnessE0‖ +
          ‖witnessIntegralAt t ω • witnessE1‖ := norm_add_le _ _
    _ = |witnessU0CLM u * witnessIntegralAt t ω| * ‖witnessE0‖ +
          |witnessIntegralAt t ω| * ‖witnessE1‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ (1 * 2) * 1 + 2 * 1 := by rw [witness_norm_e0, he1, abs_mul]; gcongr
    _ ≤ 5 := by norm_num

private lemma witness_regularity_fields :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ witnessA p.1 p.2.1 p.2.2)
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1) ∧
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ witnessB p.1 p.2.1 p.2.2)
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1) ∧
    (∃ V_U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen V_U ∧ Metric.closedBall 0 1 ⊆ V_U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) 2,
        ContDiffOn ℝ 2 (fun u ↦ witnessA t ω u) V_U ∧
        ContDiffOn ℝ 2 (fun u ↦ witnessB t ω u) V_U) ∧
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (fun u ↦ witnessA p.1 p.2.1 u) p.2.2)
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1) ∧
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (fun u ↦ witnessB p.1 p.2.1 u) p.2.2)
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1) ∧
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ iteratedFDeriv ℝ 2 (fun u ↦ witnessA p.1 p.2.1 u) p.2.2)
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1) ∧
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ iteratedFDeriv ℝ 2 (fun u ↦ witnessB p.1 p.2.1 u) p.2.2)
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1) := by
  let P := ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)
  have hu : Continuous (fun p : P ↦ witnessU0CLM p.2.2) :=
    witnessU0CLM.continuous.comp (continuous_snd.comp continuous_snd)
  have hw : Continuous (fun p : P ↦ witnessIntegralAt p.1 p.2.1) :=
    continuous_witnessIntegralAt_pair.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  refine ⟨(witnessLA.continuous.comp (continuous_snd.comp continuous_snd) |>.add
        (hw.smul continuous_const)).continuousOn,
      (((hu.mul hw).smul continuous_const).add (hw.smul continuous_const)).continuousOn,
      ⟨univ, isOpen_univ, subset_univ _, fun t _ ω _ ↦
        ⟨((witnessLA.contDiff.add contDiff_const).of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffOn,
          ((((witnessU0CLM.contDiff.mul contDiff_const).smul contDiff_const).add
            contDiff_const).of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffOn⟩⟩,
      by simp_rw [witness_fderiv_u_A]; exact continuousOn_const, ?_,
      by simp_rw [witness_d2_u_A]; exact continuousOn_const,
      by simp_rw [witness_d2_u_B]; exact continuousOn_const⟩
  simp_rw [witness_fderiv_u_B]
  exact (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 2))).flip witnessE0).continuous.comp
      (hw.smul continuous_const)).continuousOn

private lemma witness_omega_and_bdd_fields :
    BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ ‖fderiv ℝ (fun v ↦ witnessA p.1 p.2.1 v) p.2.2‖) ''
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1)) ∧
    BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ ‖fderiv ℝ (fun v ↦ witnessB p.1 p.2.1 v) p.2.2‖) ''
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1)) ∧
    BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦
          ‖iteratedFDeriv ℝ 2 (fun v ↦ witnessA p.1 p.2.1 v) p.2.2‖) ''
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1)) ∧
    BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ ‖iteratedFDeriv ℝ 2 (fun v ↦ witnessB p.1 p.2.1 v) p.2.2‖) ''
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1)) ∧
    (∃ θ_A θ_B : ℝ → ℝ, IsModulusOfContinuity θ_A ∧ IsModulusOfContinuity θ_B ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ ω ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) 2,
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖fderiv ℝ (fun v ↦ witnessA t ω v) u - fderiv ℝ (fun v ↦ witnessA s ω v) u‖ ≤ θ_A |t - s|) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ ω ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) 2,
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖fderiv ℝ (fun v ↦ witnessB t ω v) u -
          fderiv ℝ (fun v ↦ witnessB s ω v) u‖ ≤ θ_B |t - s|)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) 2,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      DifferentiableAt ℝ (fun ω' ↦ witnessA t ω' u) ω) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ ω ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1))) 2,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      DifferentiableAt ℝ (fun ω' ↦ witnessB t ω' u) ω) ∧
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (fun ω' ↦ witnessA p.1 ω' p.2.2) p.2.1)
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1) ∧
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (fun ω' ↦ witnessB p.1 ω' p.2.2) p.2.1)
        (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1) := by
  have hdωA : ∀ t ω u, HasFDerivAt (fun ω' ↦ witnessA t ω' u)
      ((witnessIntegralAt t).smulRight witnessE01) ω := fun t ω u ↦ by
    let L := (witnessIntegralAt t).smulRight witnessE01
    have heq : (fun ω' ↦ witnessA t ω' u) = fun ω' ↦ witnessLA u + L ω' := by
      ext ω' i j; rw [ContinuousLinearMap.smulRight_apply]; rfl
    rw [heq]; exact L.hasFDerivAt.const_add (witnessLA u)
  have hdωB : ∀ t ω u, HasFDerivAt (fun ω' ↦ witnessB t ω' u)
      ((witnessU0CLM u • witnessIntegralAt t).smulRight witnessE0 +
        (witnessIntegralAt t).smulRight witnessE1) ω := fun t ω u ↦ by
    let L := (witnessU0CLM u • witnessIntegralAt t).smulRight witnessE0 +
      (witnessIntegralAt t).smulRight witnessE1
    have heq : (fun ω' ↦ witnessB t ω' u) = L := by
      ext ω' i; simp [witnessB, L, add_apply, smul_apply, mul_comm]
    rw [heq]; exact L.hasFDerivAt
  refine ⟨⟨‖witnessLA‖, by rintro _ ⟨⟨_, _, u⟩, _, rfl⟩; simp [witness_fderiv_u_A]⟩,
    ⟨2, by
      rintro _ ⟨⟨t, ω, u⟩, ⟨_, hω, _⟩, rfl⟩; dsimp only; rw [witness_fderiv_u_B]
      calc ‖(witnessIntegralAt t ω • witnessU0CLM).smulRight witnessE0‖
          ≤ ‖witnessIntegralAt t ω • witnessU0CLM‖ * ‖witnessE0‖ := witness_norm_smulRight_le _ _
        _ ≤ 2 * 1 * 1 := by
            rw [witness_norm_e0, norm_smul, Real.norm_eq_abs]
            gcongr
            · exact abs_witnessIntegralAt_le_two hω
            · exact witness_norm_u0CLM
        _ = 2 := by norm_num⟩,
    ⟨0, by rintro _ ⟨⟨_, _, u⟩, _, rfl⟩; simp [witness_d2_u_A]⟩,
    ⟨0, by rintro _ ⟨⟨_, _, u⟩, _, rfl⟩; simp [witness_d2_u_B]⟩,
    ⟨fun _ ↦ 0, fun r ↦ 2 * r,
      by simpa only [zero_mul] using isModulusOfContinuity_mul_left le_rfl,
      isModulusOfContinuity_mul_left (by norm_num),
      fun t _ s _ ω _ u _ ↦ by simp [witness_fderiv_u_A],
      fun t _ s _ ω hω u _ ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hω
        rw [witness_fderiv_u_B, witness_fderiv_u_B]
        have hsub : (witnessIntegralAt t ω • witnessU0CLM).smulRight witnessE0 -
              (witnessIntegralAt s ω • witnessU0CLM).smulRight witnessE0 =
            ((witnessIntegralAt t ω - witnessIntegralAt s ω) • witnessU0CLM).smulRight
              witnessE0 := by ext x; simp [sub_smul]
        rw [hsub]
        calc ‖((witnessIntegralAt t ω - witnessIntegralAt s ω) • witnessU0CLM).smulRight
                witnessE0‖
            ≤ ‖(witnessIntegralAt t ω - witnessIntegralAt s ω) • witnessU0CLM‖ * ‖witnessE0‖ :=
              witness_norm_smulRight_le _ _
          _ ≤ (‖witnessIntegralAt t - witnessIntegralAt s‖ * ‖ω‖ * 1) * 1 := by
              rw [witness_norm_e0, norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul ((witnessIntegralAt t - witnessIntegralAt s).le_opNorm ω)
                  witness_norm_u0CLM (norm_nonneg _) (by positivity))
                zero_le_one
          _ ≤ (|t - s| * 2 * 1) * 1 := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul (norm_witnessIntegralAt_sub_le t s) hω.le (norm_nonneg _)
                    (by positivity))
                  zero_le_one)
                zero_le_one
          _ = 2 * |t - s| := by ring⟩,
    fun t _ ω _ u _ ↦ (hdωA t ω u).differentiableAt,
    fun t _ ω _ u _ ↦ (hdωB t ω u).differentiableAt, ?_, ?_⟩
  · simp_rw [fun t ω u ↦ (hdωA t ω u).fderiv]
    exact ((witness_smulRight_cont witnessE01).comp
      (continuous_witnessIntegralAt.comp continuous_fst)).continuousOn
  · simp_rw [fun t ω u ↦ (hdωB t ω u).fderiv]
    let P := ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)
    have hu : Continuous (fun p : P ↦ witnessU0CLM p.2.2) :=
      witnessU0CLM.continuous.comp (continuous_snd.comp continuous_snd)
    have hw : Continuous (fun p : P ↦ witnessIntegralAt p.1) :=
      continuous_witnessIntegralAt.comp continuous_fst
    exact (((witness_smulRight_cont witnessE0).comp (hu.smul hw)).add
      ((witness_smulRight_cont witnessE1).comp hw)).continuousOn

/-- Verification that `SSMMainAssumption nontrivialSSMProblem 4 4 5` holds cleanly under
standard Lean axioms. -/
theorem nontrivialSSMProblem_mainAssumption : SSMMainAssumption nontrivialSSMProblem 4 4 5 := by
  obtain ⟨hcA, hcB, hcd, hduA, hduB, hd2A, hd2B⟩ := witness_regularity_fields
  obtain ⟨hbduA, hbduB, hbd2A, hbd2B, heqdu, hdoA, hdoB, hcdoA, hcdoB⟩ :=
    witness_omega_and_bdd_fields
  exact
    { isOpen_tilde := Metric.isOpen_ball, isBounded_tilde := Metric.isBounded_ball
      isCompact_omega := isCompact_Icc.image witnessConstPath.continuous
      convex_omega := (convex_Icc (-1 : ℝ) 1).linear_image witnessConstPath.toLinearMap
      isCompact_out := isCompact_Icc.image continuous_witnessOutCurve
      hM_out_pos := by norm_num, bound_out := witness_bound_out
      contDiff_F := (witnessTargetCLM.contDiff : ContDiff ℝ 1 witnessTargetCLM).contDiffOn
      contDiff_x0 := (((witnessIntegralAt 1).contDiff.smul_const witnessE0).add
        contDiff_const : ContDiff ℝ 1 witnessX0).contDiffOn
      nonempty_U := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      convex_U := convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
      isCompact_U := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
      continuous_A := hcA, continuous_B := hcB
      hM_A_pos := by norm_num, hM_B_pos := by norm_num
      bound_A := witness_bound_A, bound_B := witness_bound_B
      exists_open_contDiff_u := hcd
      continuous_duA := hduA, continuous_duB := hduB
      continuous_d2uA := hd2A, continuous_d2uB := hd2B
      bddAbove_duA := hbduA, bddAbove_duB := hbduB
      bddAbove_d2uA := hbd2A, bddAbove_d2uB := hbd2B
      equicont_du := heqdu
      differentiable_omega_A := hdoA, differentiable_omega_B := hdoB
      continuous_domega_A := hcdoA, continuous_domega_B := hcdoB
      dim_le_out := le_rfl
      injective_C := fun x y hxy ↦ by
        ext i; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hxy
        simpa [Matrix.toEuclideanLin, nontrivialSSMProblem] using this }

/-- **Non-vacuity theorem for `SSMMainAssumption`**: `nontrivialSSMProblem` jointly satisfies
`SSMMainAssumption` (`M_out = 4, M_A = 4, M_B = 5`) with non-degenerate dimensions (`2 ≤ n`,
`n ≤ d'`), nontrivial `U`, and distinct ensemble trajectories in `ΩSet`. -/
theorem exists_nondegenerate_ssmMainAssumption :
    ∃ (n m d d' : ℕ) (S : SSMProblem n m d d') (M_out M_A M_B : ℝ),
      2 ≤ n ∧ n ≤ d' ∧ SSMMainAssumption S M_out M_A M_B ∧
      (∃ u₁ u₂, u₁ ∈ S.U ∧ u₂ ∈ S.U ∧ u₁ ≠ u₂) ∧
      (∃ ω₁ ω₂, ω₁ ∈ S.ΩSet ∧ ω₂ ∈ S.ΩSet ∧ ω₁ ≠ ω₂ ∧
        S.FTarget ω₁ ≠ S.FTarget ω₂) := by
  let u₁ : EuclideanSpace ℝ (Fin 1) := 0
  let u₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ω₁ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) := witnessConstPath 0
  let ω₂ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) := witnessConstPath 1
  have hu₁ : u₁ ∈ nontrivialSSMProblem.U :=
    Metric.mem_closedBall_self (x := (0 : EuclideanSpace ℝ (Fin 1))) zero_le_one
  have hu₂ : u₂ ∈ nontrivialSSMProblem.U := by
    change dist u₂ 0 ≤ 1; rw [dist_zero_right]; simp [u₂, PiLp.norm_single]
  have hune : u₁ ≠ u₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h; simp [u₁, u₂] at this
  have hω₁ : ω₁ ∈ nontrivialSSMProblem.ΩSet := ⟨0, by norm_num, rfl⟩
  have hω₂ : ω₂ ∈ nontrivialSSMProblem.ΩSet := ⟨1, by norm_num, rfl⟩
  have hωne : ω₁ ≠ ω₂ := fun h ↦ by
    have := congrArg (fun w : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ↦
      (w ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 0) h
    simp [ω₁, ω₂, witnessConstPath] at this
  have hFne : nontrivialSSMProblem.FTarget ω₁ ≠ nontrivialSSMProblem.FTarget ω₂ := fun h ↦ by
    have := congrArg (fun w : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) ↦
      (w ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 0) h
    change witnessIntegralAt 1 ω₁ = witnessIntegralAt 1 ω₂ at this
    have h1 : witnessIntegralAt 1 ω₁ = 0 := by simp [witnessIntegralAt, ω₁]
    have h2 : witnessIntegralAt 1 ω₂ = 1 := by
      simp [witnessIntegralAt, ω₂, witnessConstPath]
    linarith
  exact ⟨2, 1, 1, 2, nontrivialSSMProblem, 4, 4, 5, le_rfl, le_rfl,
    nontrivialSSMProblem_mainAssumption, ⟨u₁, u₂, hu₁, hu₂, hune⟩, ⟨ω₁, ω₂, hω₁, hω₂, hωne, hFne⟩⟩

end NondegenerateWitness

end Papers.arxiv_2603_13587
