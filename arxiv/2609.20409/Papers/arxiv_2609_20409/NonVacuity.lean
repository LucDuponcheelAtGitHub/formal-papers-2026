module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry,
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20409.BiasRecursion
public import Papers.arxiv_2609_20409.Illustrations
public import Papers.arxiv_2609_20409.MSE
public import Papers.arxiv_2609_20409.PoissonBias

import Papers.arxiv_2609_20409.Bias
import Papers.arxiv_2609_20409.RiccatiSylvester
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Joint Non-Vacuity Witnesses for Theorems 1 and 3

This module establishes unconditional, non-degenerate joint non-vacuity witnesses for both headline
theorems of Djamel Rassem Lamouri, Dorian Baudry, and Nicolas Gast, *"The Bias of Nonlinear
Two-Time-scale Stochastic Approximation under Constant Step-Sizes"* (`arXiv:2609.20409v1`), under
standard Lean axioms:

- `Papers.arxiv_2609_20409.thm_mse_nonvacuity`: witnesses all hypotheses of Theorem 1
  (`Papers.arxiv_2609_20409.thm_mse`) simultaneously on the nonlinear 4-state Markovian TTSA
  model `illus1` from Appendix F.1 (`illustrations.tex:20-29`) with nontrivial equilibrium
  `y^* = e^{-y^*} ≠ 0` and instantiates the MSE upper bounds.
- `Papers.arxiv_2609_20409.thm_bias_nonvacuity`: witnesses all hypotheses of Theorem 3
  (`Papers.arxiv_2609_20409.thm_bias`, including `A.1`--`A.4`, `B.1`, and the strict step-size
  thresholds `α < α^*`, `β < β^*`, `β / α < ω^*`) simultaneously on `illus1` and instantiates the
  non-asymptotic bias bound.
-/

namespace Papers.arxiv_2609_20409

open MeasureTheory
open scoped Matrix.Norms.L2Operator

public section

private lemma measurable_illus1Noise (k : ℕ) : Measurable (illus1Noise k) := by
  have heq : illus1Noise k = fun ω : ℕ → Fin 2 × Fin 2 ↦ ω k :=
    funext fun ω ↦ illus1Noise_def k ω
  rw [heq]
  exact measurable_pi_apply k

private lemma measurable_illus1ExpNeg : Measurable illus1ExpNeg := by
  have heq : illus1ExpNeg = fun t : ℝ ↦
      if -2 ≤ t then Real.exp (-t)
      else Real.exp 2 * (1 / 2 - (3 / 2) * (t + 2) + 1 / (2 * (1 - (t + 2)))) :=
    funext illus1ExpNeg_def
  rw [heq]
  refine Measurable.ite (measurableSet_le measurable_const measurable_id)
    (Real.continuous_exp.measurable.comp measurable_neg) ?_
  have ht2 : Measurable (fun t : ℝ ↦ t + 2) := measurable_id.add measurable_const
  exact measurable_const.mul
    ((measurable_const.sub (measurable_const.mul ht2)).add
      (measurable_const.div (measurable_const.mul (measurable_const.sub ht2))))

private lemma measurable_illus1_iterates (α β : ℝ) (k : ℕ) :
    Measurable (illus1X α β k) ∧ Measurable (illus1Y α β k) := by
  induction k with
  | zero =>
    have hx0 : illus1X α β 0 = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) :=
      funext fun ω ↦ illus1X_zero α β ω
    have hy0 : illus1Y α β 0 = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) :=
      funext fun ω ↦ illus1Y_zero α β ω
    rw [hx0, hy0]
    exact ⟨measurable_const, measurable_const⟩
  | succ k ih =>
    rcases ih with ⟨hx, hy⟩
    have hξ : Measurable (illus1Noise (k + 1)) := measurable_illus1Noise (k + 1)
    have hξ1 : Measurable (fun ω ↦
        (if (illus1Noise (k + 1) ω).1 = 0 then (-1 : ℝ) else 1) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      (measurable_of_finite fun ξ : Fin 2 × Fin 2 ↦
        (if ξ.1 = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).comp hξ
    have hξ2 : Measurable (fun ω ↦
        (if (illus1Noise (k + 1) ω).2 = 0 then (-1 : ℝ) else 1) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      (measurable_of_finite fun ξ : Fin 2 × Fin 2 ↦
        (if ξ.2 = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).comp hξ
    have hfx : Measurable (illus1X α β (k + 1)) := by
      have heq : illus1X α β (k + 1) = fun ω ↦
          illus1X α β k ω - α • ((illus1X α β k ω - illus1Y α β k ω) +
            (if (illus1Noise (k + 1) ω).1 = 0 then (-1 : ℝ) else 1) •
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
        funext fun ω ↦ by rw [illus1X_succ, illus1F_def]
      rw [heq]
      exact hx.sub (((hx.sub hy).add hξ1).const_smul α)
    have hexp_meas : Measurable (fun ω ↦
        illus1ExpNeg ((illus1Y α β k ω).ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      (measurable_illus1ExpNeg.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp hy)).smul_const _
    have hgy : Measurable (illus1Y α β (k + 1)) := by
      have heq : illus1Y α β (k + 1) = fun ω ↦
          illus1Y α β k ω - β • (((2 : ℝ) • illus1Y α β k ω -
            illus1ExpNeg ((illus1Y α β k ω).ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
            illus1X α β k ω) +
            (if (illus1Noise (k + 1) ω).2 = 0 then (-1 : ℝ) else 1) •
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
        funext fun ω ↦ by rw [illus1Y_succ, illus1G_def]
      rw [heq]
      exact hy.sub (((((hy.const_smul (2 : ℝ)).sub hexp_meas).sub hx).add hξ2).const_smul β)
    exact ⟨hfx, hgy⟩

private instance instIsProbabilityMeasureIllus1ProbMeas
    (ν : Measure (Fin 2 × Fin 2)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (illus1ProbMeas ν) := by
  rw [illus1ProbMeas_def]
  infer_instance

/-- **Joint Non-Vacuity of Theorem 1** (`Papers.arxiv_2609_20409.thm_mse`): the nonlinear
4-state Markovian TTSA model `illus1` (`illustrations.tex:20-29`) with step-sizes
`α = 1 / 4`, `β = 1 / 8`, compact balls `𝒳 = 𝒴 = closedBall 0 12`, and nontrivial equilibrium
`illus1YStar ≠ 0` simultaneously satisfies all hypotheses of `thm_mse`, and the MSE bounds hold
for every `k : ℕ`. -/
theorem thm_mse_nonvacuity :
    let μ := illus1ProbMeas (Measure.dirac ((0 : Fin 2), (0 : Fin 2)))
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 12
    let 𝒴 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 12
    let α : ℝ := 1 / 4
    let β : ℝ := 1 / 8
    illus1YStar ≠ 0 ∧
    (∀ k, Measurable (illus1X α β k)) ∧
    (∀ k, Measurable (illus1Y α β k)) ∧
    (∀ k, Measurable (illus1Noise k)) ∧
    AssumptionA1 μ 𝒳 𝒴 (illus1X α β) (illus1Y α β) ∧
    AssumptionA2 μ (illus1X α β) (illus1Y α β) illus1Noise illus1K 0 ∧
    AssumptionA3 illus1F (avgFastField illus1F illus1K illus1K_isUnichain) 𝒳 𝒴 illus1H 2 1 ∧
    AssumptionA4 illus1G (avgSlowField illus1G illus1K illus1K_isUnichain) 𝒴 illus1H illus1YStar
      (2 + (3 / 2) * Real.exp 2) 1 ∧
    IsTTSARecursion illus1F illus1G α β (illus1X α β) (illus1Y α β) illus1Noise ∧
    ∀ k : ℕ,
      mseX μ illus1H (illus1X α β) (illus1Y α β) k ≤
        (1 - α * 1) ^ k * mseX μ illus1H (illus1X α β) (illus1Y α β) 0 +
          mseXInf illus1F illus1G illus1K 𝒳 𝒴 0 2 1 α β ∧
      mseY μ illus1YStar (illus1Y α β) k ≤
        (1 - β * 1) ^ k * mseY μ illus1YStar (illus1Y α β) 0 +
          mseConstD1 illus1K 𝒳 𝒴 illus1G 0 (2 + (3 / 2) * Real.exp 2) 1 * β * (k : ℝ) *
            (1 - min (α * 1) (β * 1)) ^ k * mseX μ illus1H (illus1X α β) (illus1Y α β) 0 +
          mseYInf illus1F illus1G illus1K 𝒳 𝒴 0 2 1 (2 + (3 / 2) * Real.exp 2) 1 α β := by
  dsimp only
  have hyStar_ne : illus1YStar ≠ 0 := by
    intro h0
    have heq := illus1YStar_eq_exp
    rw [h0, PiLp.zero_apply, neg_zero, Real.exp_zero] at heq
    norm_num at heq
  have hx : ∀ k, Measurable (illus1X (1 / 4) (1 / 8) k) :=
    fun k ↦ (measurable_illus1_iterates (1 / 4) (1 / 8) k).1
  have hy : ∀ k, Measurable (illus1Y (1 / 4) (1 / 8) k) :=
    fun k ↦ (measurable_illus1_iterates (1 / 4) (1 / 8) k).2
  have hξ : ∀ k, Measurable (illus1Noise k) := measurable_illus1Noise
  have hA1 := illus1_assumptionA1 (illus1ProbMeas (Measure.dirac ((0 : Fin 2), (0 : Fin 2))))
    (α := 1 / 4) (β := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA2 := illus1_assumptionA2 (Measure.dirac ((0 : Fin 2), (0 : Fin 2))) (1 / 4) (1 / 8)
  have hA3 := illus1_assumptionA3_on_closedBall 12
  have hA4 := illus1_assumptionA4_on_closedBall (R := 12) (by norm_num)
  have hRec := illus1_isTTSARecursion (1 / 4) (1 / 8)
  exact ⟨hyStar_ne, hx, hy, hξ, hA1, hA2, hA3, hA4, hRec, fun k ↦
    thm_mse hx hy hξ hA1 hA2 hA3 hA4 hRec (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) k⟩

/-- **Joint Non-Vacuity of Theorem 3** (`Papers.arxiv_2609_20409.thm_bias`): there exist strictly
positive step-sizes `α, β` below the thresholds `α^*`, `β^*`, `ω^*` such that the nonlinear 4-state
Markovian TTSA model `illus1` (`illustrations.tex:20-29`) simultaneously satisfies all
hypotheses of `thm_bias` (`A.1`--`A.4`, `B.1`, and step-size conditions), yielding valid Riccati
and Sylvester matrices and the non-asymptotic bias bound. -/
theorem thm_bias_nonvacuity :
    let μ := illus1ProbMeas (Measure.dirac ((0 : Fin 2), (0 : Fin 2)))
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 12
    let 𝒴 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 12
    let f_bar := avgFastField illus1F illus1K illus1K_isUnichain
    let g_bar := avgSlowField illus1G illus1K illus1K_isUnichain
    let J_xx := jacobianXX f_bar (illus1H illus1YStar) illus1YStar
    let J_xy := jacobianXY f_bar (illus1H illus1YStar) illus1YStar
    let J_yx := jacobianYX g_bar (illus1H illus1YStar) illus1YStar
    let J_yy := jacobianYY g_bar (illus1H illus1YStar) illus1YStar
    ∃ α β : ℝ,
      0 < α ∧ α < biasAlphaStar J_xx J_xy J_yx J_yy 1 ∧
      0 < β ∧ β < biasBetaStar J_xx J_xy J_yx J_yy 1 ∧
      β / α < biasOmegaStar J_xx J_xy J_yx J_yy ∧
      AssumptionA1 μ 𝒳 𝒴 (illus1X α β) (illus1Y α β) ∧
      AssumptionA2 μ (illus1X α β) (illus1Y α β) illus1Noise illus1K 0 ∧
      AssumptionA3 illus1F f_bar 𝒳 𝒴 illus1H 2 1 ∧
      AssumptionA4 illus1G g_bar 𝒴 illus1H illus1YStar (2 + (3 / 2) * Real.exp 2) 1 ∧
      AssumptionB1 f_bar g_bar illus1H illus1YStar 0 (Real.exp 2) ∧
      IsTTSARecursion illus1F illus1G α β (illus1X α β) (illus1Y α β) illus1Noise ∧
      ∃ U ∈ Metric.closedBall (riccatiInit J_xx J_xy) (biasRadiusU J_xx J_xy J_yx J_yy),
        ∃ X ∈ Metric.closedBall (0 : Matrix (Fin 1) (Fin 1) ℝ)
            ((β / α) * sylvesterRadius J_xx J_yx),
          IsRiccatiSolution (β / α) J_xx J_xy J_yx J_yy U ∧
          IsSylvesterSolution (β / α) J_xx J_yx J_yy U X ∧
          ∀ k : ℕ,
            max ‖biasX μ illus1H illus1YStar (illus1X α β) k‖
                ‖biasY μ illus1YStar (illus1Y α β) k‖ ≤
              ‖riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X‖ *
                (‖sylvesterBiasFast U μ illus1H illus1YStar (illus1X α β) (illus1Y α β) k‖ +
                  ‖sylvesterBiasSlow U X μ illus1H illus1YStar (illus1X α β) (illus1Y α β) k‖) := by
  dsimp only
  have hB1 := illus1_assumptionB1
  set f_bar := avgFastField illus1F illus1K illus1K_isUnichain
  set g_bar := avgSlowField illus1G illus1K illus1K_isUnichain
  set J_xx := jacobianXX f_bar (illus1H illus1YStar) illus1YStar
  set J_xy := jacobianXY f_bar (illus1H illus1YStar) illus1YStar
  set J_yx := jacobianYX g_bar (illus1H illus1YStar) illus1YStar
  set J_yy := jacobianYY g_bar (illus1H illus1YStar) illus1YStar
  have hJxx : (-J_xx).IsHurwitzStable := hB1.2.2.2.2.2.2.1
  have hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable := by
    simpa only [schurComplementDelta_def] using hB1.2.2.2.2.2.2.2
  have hαs := biasAlphaStar_pos hJxx J_xy J_yx J_yy zero_lt_one
  have hβs := biasBetaStar_pos J_xx J_xy J_yx J_yy hDelta zero_lt_one
  have hωs := biasOmegaStar_pos hJxx J_xy J_yx J_yy hDelta
  let α : ℝ := min 1 (biasAlphaStar J_xx J_xy J_yx J_yy 1 / 2)
  have hα0 : 0 < α := lt_min zero_lt_one (half_pos hαs)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hα_lt : α < biasAlphaStar J_xx J_xy J_yx J_yy 1 :=
    (min_le_right _ _).trans_lt (half_lt_self hαs)
  let β : ℝ := min (1 / 2) (min (biasBetaStar J_xx J_xy J_yx J_yy 1 / 2)
    (α * (biasOmegaStar J_xx J_xy J_yx J_yy / 2)))
  have hβ0 : 0 < β :=
    lt_min (by norm_num) (lt_min (half_pos hβs) (mul_pos hα0 (half_pos hωs)))
  have hβ1 : β ≤ 1 / 2 := min_le_left _ _
  have hβ_lt : β < biasBetaStar J_xx J_xy J_yx J_yy 1 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hβs)
  have hω_lt : β / α < biasOmegaStar J_xx J_xy J_yx J_yy := by
    rw [div_lt_iff₀ hα0]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
      (by nlinarith [hα0, hωs])
  have hx : ∀ k, Measurable (illus1X α β k) := fun k ↦ (measurable_illus1_iterates α β k).1
  have hy : ∀ k, Measurable (illus1Y α β k) := fun k ↦ (measurable_illus1_iterates α β k).2
  have hξ : ∀ k, Measurable (illus1Noise k) := measurable_illus1Noise
  have hA1 := illus1_assumptionA1 (illus1ProbMeas (Measure.dirac ((0 : Fin 2), (0 : Fin 2))))
    hα0 hα1 hβ0 hβ1
  have hA2 := illus1_assumptionA2 (Measure.dirac ((0 : Fin 2), (0 : Fin 2))) α β
  have hA3 := illus1_assumptionA3_on_closedBall 12
  have hA4 := illus1_assumptionA4_on_closedBall (R := 12) (by norm_num)
  have hRec := illus1_isTTSARecursion α β
  obtain ⟨U, hU_mem, X, hX_mem, hU_sol, hX_sol, hbound⟩ :=
    thm_bias hx hy hξ hA1 hA2 hA3 hA4 hB1 hRec hα0 hα_lt hβ0 hβ_lt hω_lt
  exact ⟨α, β, hα0, hα_lt, hβ0, hβ_lt, hω_lt, hA1, hA2, hA3, hA4, hB1, hRec,
    U, hU_mem, X, hX_mem, hU_sol, hX_sol, fun k ↦ (hbound k).1⟩

end

end Papers.arxiv_2609_20409
