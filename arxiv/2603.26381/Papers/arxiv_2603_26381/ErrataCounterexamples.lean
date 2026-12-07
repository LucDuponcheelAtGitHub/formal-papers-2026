module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_26381.OneStepEstimates

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Formalization Notes Counterexamples

This module provides explicit, machine-checked counterexamples on genuine Euclidean carriers
demonstrating why the repairs in `Parameters.lean`, `TangentialCone.lean`, and
`OneStepEstimates.lean` are necessary (complementing `counterexample_lemma_cy_third_ineq` and
`counterexample_lemma_as_odd` in `TangentialCone.lean` and
`exists_restrictRows_ker_strict_counterexample` in `MatrixBounds.lean`).

## Main declarations

- `Papers.arxiv_2603_26381.NonlinearKaczmarz.counterexample_lemma_estimate1_neg_beta`: refutes
  `Lemma 3.8` (`ex_article.tex:535–548`) when `β_k < 0` on the identity system in `ℝ²`.
- `Papers.arxiv_2603_26381.NonlinearKaczmarz.counterexample_paperEpsZero_gt_one`: refutes
  `\varepsilon_0 \in (0, 1)` on `ex_article.tex:628` (`paperEpsZero (1 / 4) > 3 / 2 > 1`).
- `Papers.arxiv_2603_26381.NonlinearKaczmarz.counterexample_paperBoundC4_b3_add_xi_ge_one`:
  refutes `b_3 + \xi < 1` under the literal bound `\beta_{\max} < C_4(\eta, \gamma)` of
  `Theorem 3.12` (`ex_article.tex:849–850, 874, 933–934`).
- `Papers.arxiv_2603_26381.NonlinearKaczmarz.counterexample_lemma_case2_submatrix_cond`:
  refutes the submatrix-conditioned contraction bound of `Lemma 3.11` (`ex_article.tex:819–835`)
  on a diagonal system in `ℝ²` satisfying `StandingAssumptions` and `ker F'(x_*) = ker F'(x)`.

## Source correspondence

- `ex_article.tex` (`arXiv:2603.26381v1`):
  - `Lemma 3.8` (`ex_article.tex:535–548`, proof lines 605–611).
  - Section 3.1 (`\varepsilon_0`, `ex_article.tex:627–628`) and Section 3.2 (`\varepsilon_1`,
    `ex_article.tex:842–844`).
  - Section 3.2 & `Theorem 3.12` (`C_4(\eta, \gamma)` and `b_3 + \xi < 1`,
    `ex_article.tex:848–850, 874, 933`).
  - `Lemma 3.11` (`ex_article.tex:819–835`).
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### 1. Counterexample to Lemma 3.8 (`ex_article.tex:535–548`) when `\beta_k < 0` -/

/-- On `ℝ²` with `F(x) = x`, `D = Metric.closedBall 0 2`, `x₀ = 0`, `δ₀ = 2`, `η = 1 / 4`,
`θ = 1`, `x_prev = (1, 1)`, and `x = (1 / 2, 0)`, all standing assumptions hold and
`abnkamDelta F 1 x_prev x = 1 / 4 ≠ 0` with `abnkamBeta F 1 x_prev x = -1 / 4 < 0`, yet the
upper bound of `Lemma 3.8` (`ex_article.tex:535–548`) fails (`RHS < 0 < 1 / 16 = LHS`). -/
theorem counterexample_lemma_estimate1_neg_beta :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x_star : EuclideanSpace ℝ (Fin 2) := 0
    let x_prev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let δ₀ : ℝ := 2
    let η : ℝ := 1 / 4
    let θ : ℝ := 1
    let J := greedyBlock F θ x
    let g := blockGrad F J x
    let β := abnkamBeta F θ x_prev x
    let θ_k := vecAngle g (x - x_prev)
    StandingAssumptions F D x₀ δ₀ η ∧
      x_prev ∈ Metric.ball x₀ δ₀ ∧
      x ∈ Metric.ball x₀ δ₀ ∧
      F x_star = 0 ∧
      abnkamDelta F θ x_prev x ≠ 0 ∧
      β < 0 ∧
      (1 + 3 * β + 2 * β ^ 2) * ‖x - x_star‖ ^ 2 +
        (2 * β ^ 2 + β) * ‖x_prev - x_star‖ ^ 2 -
        (1 - 2 * η + (Real.cos θ_k / Real.sin θ_k) ^ 2) *
          (blockResidualNormSq F J x /
            (‖restrictRows (jacobianMatrix F x) J‖ ^ 2 * Real.sin θ_k ^ 2)) <
        ‖abnkamIdealStep F θ x_prev x - x_star‖ ^ 2 := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z
  set D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  set x₀ : EuclideanSpace ℝ (Fin 2) := 0
  set x_prev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hfderiv : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ F z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun z ↦ (hasFDerivAt_id z).fderiv
  have h_sa : StandingAssumptions F D x₀ 2 (1 / 4) :=
    { isClosed_D := Metric.isClosed_closedBall
      isBounded_D := Metric.isBounded_closedBall
      x₀_mem_D := Metric.mem_closedBall_self (by norm_num)
      differentiableOn_D := differentiable_id.differentiableOn
      δ₀_pos := by norm_num
      ball_subset_D := Metric.ball_subset_closedBall
      η_nonneg := by norm_num
      η_lt_half := by norm_num
      tangentialCone := fun i ↦ ⟨0, le_rfl, by norm_num, fun u _ y _ ↦ by
        rw [hfderiv u]
        simp [F]⟩
      exists_zero := ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩
      exists_nonzero_grad := ⟨0, Metric.mem_ball_self (by norm_num), fun i hzero ↦ by
        have h1 := inner_compGrad_eq_fderiv F 0 i (EuclideanSpace.single i 1)
        rw [hzero, inner_zero_left, hfderiv 0] at h1
        simp at h1⟩ }
  have hxp_sq : ‖x_prev‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x_prev, Fin.sum_univ_two]
    norm_num
  have hx_sq : ‖x‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Fin.sum_univ_two]
    norm_num
  have hxp_ball : x_prev ∈ Metric.ball x₀ 2 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnn : 0 ≤ ‖x_prev‖ := norm_nonneg _
    nlinarith
  have hx_ball : x ∈ Metric.ball x₀ 2 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnn : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  have hJ : greedyBlock F 1 x = {0} := by
    ext i
    rw [mem_greedyBlock_iff, Finset.mem_singleton]
    fin_cases i
    · constructor
      · intro _; rfl
      · intro _ j
        fin_cases j <;> simp [F, x]
    · constructor
      · intro h
        have h0 := h 0
        simp [F, x] at h0
      · intro h
        exact absurd h (by decide)
  have hg_eq : blockGrad F (greedyBlock F 1 x) x = x := by
    rw [hJ, blockGrad_def, Finset.sum_singleton]
    apply ext_inner_right ℝ
    intro v
    rw [inner_smul_left, inner_compGrad_eq_fderiv, hfderiv x]
    simp only [F, x, ContinuousLinearMap.coe_id', id_eq, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    simp [Fin.isValue]
    ring
  have hR_eq : blockResidualNormSq F (greedyBlock F 1 x) x = 1 / 4 := by
    rw [hJ, blockResidualNormSq_def, Finset.sum_singleton]
    simp [F, x]
    norm_num
  have hv_sq : ‖x - x_prev‖ ^ 2 = 5 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, x_prev, Fin.sum_univ_two]
    norm_num
  have hinner_xv : ⟪x - x_prev, x⟫_ℝ = -1 / 4 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, x_prev, Fin.sum_univ_two, dotProduct]
    norm_num
  have hΔ_eq : abnkamDelta F 1 x_prev x = 1 / 4 := by
    rw [abnkamDelta_def, gramDet_def, hg_eq, real_inner_comm, hx_sq, hv_sq, hinner_xv]
    norm_num
  have hβ_eq : abnkamBeta F 1 x_prev x = -1 / 4 := by
    rw [abnkamBeta_def, hg_eq, hinner_xv, hR_eq, hΔ_eq]
    norm_num
  have hstep_eq : abnkamIdealStep F 1 x_prev x = WithLp.toLp 2 ![0, 1 / 4] := by
    rw [abnkamIdealStep_def, hg_eq, hR_eq, hΔ_eq, hβ_eq, hv_sq]
    ext i
    fin_cases i <;> simp [x, x_prev] <;> norm_num
  have hstep_sq : ‖abnkamIdealStep F 1 x_prev x - x₀‖ ^ 2 = 1 / 16 := by
    rw [sub_zero, hstep_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hΔ_gram : gramDet (blockGrad F (greedyBlock F 1 x) x) (x - x_prev) ≠ 0 := by
    rw [← abnkamDelta_def, hΔ_eq]
    norm_num
  have hsin_eq :
      Real.sin (vecAngle (blockGrad F (greedyBlock F 1 x) x) (x - x_prev)) ^ 2 = 4 / 5 := by
    rw [sin_sq_vecAngle hΔ_gram, ← abnkamDelta_def, hg_eq, hΔ_eq, hx_sq, hv_sq]
    norm_num
  have hcos_eq :
      Real.cos (vecAngle (blockGrad F (greedyBlock F 1 x) x) (x - x_prev)) ^ 2 = 1 / 5 := by
    have hpyth := Real.cos_sq_add_sin_sq
      (vecAngle (blockGrad F (greedyBlock F 1 x) x) (x - x_prev))
    linarith
  have hcot_eq :
      (Real.cos (vecAngle (blockGrad F (greedyBlock F 1 x) x) (x - x_prev)) /
        Real.sin (vecAngle (blockGrad F (greedyBlock F 1 x) x) (x - x_prev))) ^ 2 = 1 / 4 := by
    rw [div_pow, hcos_eq, hsin_eq]
    norm_num
  have hAJ_le : ‖restrictRows (jacobianMatrix F x) (greedyBlock F 1 x)‖ ^ 2 ≤ 1 := by
    have h1 :
        ‖restrictRows (jacobianMatrix F x) (greedyBlock F 1 x)‖ ≤ ‖jacobianMatrix F x‖ :=
      l2_opNorm_restrictRows_le _ _
    have h2 : ‖jacobianMatrix F x‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      change ‖(jacobianMatrix F x).toEuclideanLin v‖ ≤ 1 * ‖v‖
      rw [toEuclideanLin_jacobianMatrix, hfderiv x]
      simp
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (by norm_num))
  have hAJ_pos : 0 < ‖restrictRows (jacobianMatrix F x) (greedyBlock F 1 x)‖ ^ 2 := by
    have hg_ne : blockGrad F (greedyBlock F 1 x) x ≠ 0 := by
      rw [hg_eq]
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hx_sq
      norm_num at hx_sq
    exact sq_pos_of_pos (norm_pos_iff.mpr (blockFrobNormSq_pos_of_blockGrad_ne_zero hg_ne).2)
  have hdesc_ge : 15 / 64 ≤
      (1 - 2 * (1 / 4 : ℝ) +
        (Real.cos (vecAngle (blockGrad F (greedyBlock F 1 x) x) (x - x_prev)) /
          Real.sin (vecAngle (blockGrad F (greedyBlock F 1 x) x) (x - x_prev))) ^ 2) *
        (blockResidualNormSq F (greedyBlock F 1 x) x /
          (‖restrictRows (jacobianMatrix F x) (greedyBlock F 1 x)‖ ^ 2 *
            Real.sin (vecAngle (blockGrad F (greedyBlock F 1 x) x) (x - x_prev)) ^ 2)) := by
    rw [hcot_eq, hR_eq, hsin_eq]
    have hden_le :
        ‖restrictRows (jacobianMatrix F x) (greedyBlock F 1 x)‖ ^ 2 * (4 / 5) ≤ 4 / 5 := by
      nlinarith
    have hden_pos :
        0 < ‖restrictRows (jacobianMatrix F x) (greedyBlock F 1 x)‖ ^ 2 * (4 / 5) := by
      positivity
    have hdiv : (1 / 4 : ℝ) / (4 / 5) ≤ (1 / 4 : ℝ) /
        (‖restrictRows (jacobianMatrix F x) (greedyBlock F 1 x)‖ ^ 2 * (4 / 5)) :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    nlinarith
  refine ⟨h_sa, hxp_ball, hx_ball, rfl, by rw [hΔ_eq]; norm_num, by rw [hβ_eq]; norm_num, ?_⟩
  rw [hβ_eq, hstep_sq, sub_zero, sub_zero, hx_sq, hxp_sq]
  linarith

/-! ### 2. Counterexample to `\varepsilon_0 \in (0, 1)` (lines 627–628 of `ex_article.tex`) -/

/-- At `η = 1 / 4 ∈ (0, 1 / 2)`, the literal formula `paperEpsZero (1 / 4)` from line 627 of
`ex_article.tex` exceeds `3 / 2` (and hence `1`), refuting `\varepsilon_0 \in (0, 1)`. -/
theorem counterexample_paperEpsZero_gt_one :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      3 / 2 < paperEpsZero (1 / 4) ∧ 1 < paperEpsZero (1 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [paperEpsZero_def]
    have hsqrt : (61 / 64 : ℝ) <
        Real.sqrt ((1 / 4 : ℝ) ^ 2 * (1 + (1 / 4 : ℝ) ^ 2) ^ 2 +
          (1 + (1 / 4 : ℝ) ^ 2) * (1 - 2 * (1 / 4 : ℝ) ^ 2 - 4 * (1 / 4 : ℝ) ^ 3)) := by
      rw [show (61 / 64 : ℝ) = Real.sqrt ((61 / 64 : ℝ) ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [paperEpsZero_def]
    have hsqrt : (61 / 64 : ℝ) <
        Real.sqrt ((1 / 4 : ℝ) ^ 2 * (1 + (1 / 4 : ℝ) ^ 2) ^ 2 +
          (1 + (1 / 4 : ℝ) ^ 2) * (1 - 2 * (1 / 4 : ℝ) ^ 2 - 4 * (1 / 4 : ℝ) ^ 3)) := by
      rw [show (61 / 64 : ℝ) = Real.sqrt ((61 / 64 : ℝ) ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by norm_num)]
    linarith

/-! ### 3. Counterexample to `b_3 + \xi < 1` under `paperBoundC4` (`Theorem 3.12`) -/

/-- At `η = 1 / 10`, `γ = 3 / 5`, `K = 1`, and `β_max = 1 / 25`, all threshold inequalities of
`Theorem 3.12` (`ex_article.tex:849–850, 874, 933–934`) hold with the literal bound
`β_max < paperBoundC4 η γ K`, yet `1 ≤ b₃ + ξ` (in fact `3 / 2 ≤ b₃ + ξ`), refuting
`b_3 + \xi < 1`. -/
theorem counterexample_paperBoundC4_b3_add_xi_ge_one :
    let η : ℝ := 1 / 10
    let R : ℝ := 1 + η ^ 2
    let γ : ℝ := 3 / 5
    let K : ℝ := 1
    let β_max : ℝ := 1 / 25
    let b₁ := idealCoeffB1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max
    let b₃ := abnkContractionRate η R K
    let ξ := momentumAux b₁ b₂
    0 < η ∧ η < 1 / 2 ∧
      epsZero η R / 2 < γ ∧ γ < epsZero η R ∧
      1 ≤ K ∧ K < boundC1 η R γ ∧
      0 < β_max ∧ β_max < paperBoundC4 η γ K ∧
      3 / 2 ≤ b₃ + ξ ∧ 1 ≤ b₃ + ξ := by
  dsimp only
  set η : ℝ := 1 / 10
  set R : ℝ := 1 + η ^ 2
  set γ : ℝ := 3 / 5
  set K : ℝ := 1
  set β_max : ℝ := 1 / 25
  have hη₀ : 0 ≤ η := by norm_num [η]
  have hη : η < 1 / 2 := by norm_num [η]
  have hR : 1 ≤ R := by norm_num [R, η]
  have hstrict : 0 < η ∨ 1 < R := Or.inl (by norm_num [η])
  have he_gt : 1 / Real.sqrt 2 < epsZero η R := one_div_sqrt_two_lt_epsZero hη₀ hη hR
  have he_lt1 : epsZero η R < 1 := epsZero_lt_one hη₀ hη hR hstrict
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hγ_gt : epsZero η R / 2 < γ := by
    have hhalf : epsZero η R / 2 < 1 / 2 := div_lt_div_of_pos_right he_lt1 (by norm_num)
    have h35 : (1 / 2 : ℝ) < γ := by norm_num [γ]
    exact hhalf.trans h35
  have hγ_lt : γ < epsZero η R := by
    have h1 : (2 / 3 : ℝ) < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    calc
      (3 / 5 : ℝ) < 2 / 3 := by norm_num
      _ < 1 / Real.sqrt 2 := h1
      _ < epsZero η R := he_gt
  have hK_lt : K < boundC1 η R γ := by
    have h1 := one_lt_boundC1 hη₀ hη hR (by norm_num [γ]) hγ_lt
    simpa [K] using h1
  have hβ_lt_c4 : β_max < paperBoundC4 η γ K := by
    rw [paperBoundC4_def]
    rw [boundC2_def]
    refine lt_min (lt_min ?_ ?_) ?_
    · have h1 : (134 / 100 : ℝ) <
          Real.sqrt ((1 + 3 * abnkWorstRate η R ^ 2) ^ 2 +
            8 * (1 + abnkWorstRate η R ^ 2) *
              (abnkWorstRate η R ^ 4 + abnkWorstRate η R ^ 2 * momentumGain η R γ K -
                abnkWorstRate η R ^ 2)) := by
        rw [show (134 / 100 : ℝ) = Real.sqrt ((134 / 100 : ℝ) ^ 2) from
          (Real.sqrt_sq (by norm_num)).symm]
        refine Real.sqrt_lt_sqrt (by norm_num) ?_
        rw [abnkWorstRate_def, momentumGain_def]
        norm_num [η, R, γ, K]
      rw [lt_div_iff₀ (by rw [abnkWorstRate_def]; norm_num [η, R])]
      rw [abnkWorstRate_def] at h1 ⊢
      norm_num [η, R, β_max] at h1 ⊢
      linarith
    · have h2 : (184 / 100 : ℝ) < Real.sqrt (1 + momentumGain η R γ K) := by
        rw [show (184 / 100 : ℝ) = Real.sqrt ((184 / 100 : ℝ) ^ 2) from
          (Real.sqrt_sq (by norm_num)).symm]
        refine Real.sqrt_lt_sqrt (by norm_num) ?_
        rw [momentumGain_def]
        norm_num [η, R, γ, K]
      rw [lt_div_iff₀ (by norm_num)]
      norm_num [β_max]
      linarith
    · have h3 : (604 / 100 : ℝ) <
          Real.sqrt ((4 - 3 * (1 - (1 - 2 * η) / ((1 + η ^ 2) * K ^ 2))) ^ 2 +
            8 * (2 - (1 - (1 - 2 * η) / ((1 + η ^ 2) * K ^ 2))) *
              (1 - (1 - (1 - 2 * η) / ((1 + η ^ 2) * K ^ 2))) *
              (momentumGain η (1 + η ^ 2) γ K -
                (1 - (1 - 2 * η) / ((1 + η ^ 2) * K ^ 2)))) := by
        rw [show (604 / 100 : ℝ) = Real.sqrt ((604 / 100 : ℝ) ^ 2) from
          (Real.sqrt_sq (by norm_num)).symm]
        refine Real.sqrt_lt_sqrt (by norm_num) ?_
        rw [momentumGain_def]
        norm_num [η, γ, K]
      rw [lt_div_iff₀ (by norm_num [η, K])]
      norm_num [η, K, β_max] at h3 ⊢
      linarith
  have hb₂_nn : 0 ≤ idealCoeffB2 β_max := by
    rw [idealCoeffB2_def]
    norm_num [β_max]
  have hξ_ge : -idealCoeffB1 η R γ K β_max ≤
      momentumAux (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max) := by
    have hq_nn := momentumRate_nonneg (a₁ := idealCoeffB1 η R γ K β_max) hb₂_nn
    rw [momentumAux_def]
    linarith
  have hsum : 3 / 2 ≤
      abnkContractionRate η R K +
        momentumAux (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max) := by
    have hval : 3 / 2 ≤ abnkContractionRate η R K - idealCoeffB1 η R γ K β_max := by
      rw [abnkContractionRate_def, idealCoeffB1_def, momentumGain_def]
      norm_num [η, R, γ, K, β_max]
    calc
      (3 / 2 : ℝ) ≤ abnkContractionRate η R K - idealCoeffB1 η R γ K β_max := hval
      _ = abnkContractionRate η R K + -idealCoeffB1 η R γ K β_max := sub_eq_add_neg _ _
      _ ≤ abnkContractionRate η R K +
            momentumAux (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max) :=
          add_le_add_right hξ_ge _
  exact ⟨by norm_num [η], hη, hγ_gt, hγ_lt, le_rfl, hK_lt, by norm_num [β_max], hβ_lt_c4,
    hsum, hsum.trans' (by norm_num)⟩

/-! ### 4. Counterexample to submatrix-conditioned `Lemma 3.11` (`ex_article.tex:819–835`) -/

/-- On `ℝ²` with `F(x) = (x₀, x₁ / 10)`, `D = Metric.closedBall 0 10`, `x₀ = (1, 1)`,
`x_* = 0`, `δ₀ = 8`, `η = 1 / 10`, and `θ = 1`, all standing assumptions hold and
`ker(F'(x_*)) = ker(F'(x)) = ⊥` everywhere, `greedyBlock F 1 x₀ = {0}`, and
`κ(F'_{J₀}(x₀)) = 1`, yet the literal `Lemma 3.11` contraction bound (`ex_article.tex:833`)
with `κ(F'_{J₀}(x₀))` and `1 + η^2` fails
(`‖x₁ - x_*‖² = 1 > (1 - (1 - 2η) / (1 + η^2)) ‖x₀ - x_*‖²`). -/
theorem counterexample_lemma_case2_submatrix_cond :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0, (1 / 10 : ℝ) * z 1]
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x_star : EuclideanSpace ℝ (Fin 2) := 0
    let δ₀ : ℝ := 8
    let η : ℝ := 1 / 10
    let θ : ℝ := 1
    let J := greedyBlock F θ x₀
    let κ_J := rectCondNumber (restrictRows (jacobianMatrix F x₀) J)
    StandingAssumptions F D x₀ δ₀ η ∧
      x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      (∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        LinearMap.ker (fderiv ℝ F x_star).toLinearMap =
          LinearMap.ker (fderiv ℝ F x).toLinearMap) ∧
      F x₀ ≠ 0 ∧ κ_J = 1 ∧
      (1 - (1 - 2 * η) / ((1 + η ^ 2) * κ_J ^ 2)) * ‖x₀ - x_star‖ ^ 2 <
        ‖abnkStep F θ x₀ - x_star‖ ^ 2 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, (1 / 10 : ℝ)]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    A.toEuclideanLin.toContinuousLinearMap
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![z 0, (1 / 10 : ℝ) * z 1]
  have hFL : F = fun z ↦ L z := by
    ext z i
    fin_cases i <;> simp [F, L, A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hfderiv : ∀ z, fderiv ℝ F z = L := by
    intro z
    rw [hFL]
    exact L.hasFDerivAt.fderiv
  set D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx₀_sq : ‖x₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x₀, Fin.sum_univ_two]
    norm_num
  have hx₀_lt2 : ‖x₀‖ < 2 := by
    nlinarith [norm_nonneg x₀]
  have h_sa : StandingAssumptions F D x₀ 8 (1 / 10) :=
    { isClosed_D := Metric.isClosed_closedBall
      isBounded_D := Metric.isBounded_closedBall
      x₀_mem_D := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      differentiableOn_D := by
        rw [hFL]
        exact L.differentiable.differentiableOn
      δ₀_pos := by norm_num
      ball_subset_D := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖z‖ = ‖(z - x₀) + x₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ 10 := by linarith
      η_nonneg := by norm_num
      η_lt_half := by norm_num
      tangentialCone := fun i ↦ ⟨0, le_rfl, by norm_num, fun u _ y _ ↦ by
        rw [hfderiv u]
        have hlin : F u i - F y i - (L (u - y)) i = 0 := by
          have hu' : L u = F u := (congr_fun hFL u).symm
          have hy' : L y = F y := (congr_fun hFL y).symm
          rw [map_sub, PiLp.sub_apply, hu', hy']
          ring
        rw [hlin, abs_zero]
        positivity⟩
      exists_zero := ⟨0, by
        rw [Metric.mem_ball, dist_zero_left]
        linarith, by ext i; fin_cases i <;> simp [F]⟩
      exists_nonzero_grad := ⟨0, by rw [Metric.mem_ball, dist_zero_left]; linarith,
        fun i hzero ↦ by
          have h1 := inner_compGrad_eq_fderiv F 0 i (EuclideanSpace.single i 1)
          rw [hzero, inner_zero_left, hfderiv 0] at h1
          have h2 : L (EuclideanSpace.single i 1) i = if i = 0 then 1 else (1 / 10 : ℝ) := by
            rw [← congr_fun hFL (EuclideanSpace.single i 1)]
            fin_cases i <;> simp [F]
          fin_cases i <;> simp_all⟩ }
  have hker_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      LinearMap.ker (fderiv ℝ F 0).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap := by
    intro x
    rw [hfderiv 0, hfderiv x]
  have hFx₀_ne : F x₀ ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [F, x₀] at h1
  have hJ : greedyBlock F 1 x₀ = {0} := by
    ext i
    rw [mem_greedyBlock_iff, Finset.mem_singleton]
    fin_cases i
    · constructor
      · intro _; rfl
      · intro _ j
        fin_cases j
        · simp [F, x₀]
        · simp [F, x₀]; norm_num
    · constructor
      · intro h
        have h0 := h 0
        simp [F, x₀] at h0
        norm_num at h0
      · intro h
        exact absurd h (by decide)
  have hAJ_eq : restrictRows (jacobianMatrix F x₀) {0} ≠ 0 := by
    intro h0
    have h1 :
        restrictRows (jacobianMatrix F x₀) {0} ⟨0, Finset.mem_singleton_self 0⟩ 0 = 0 := by
      rw [h0]; rfl
    have h2 : restrictRows (jacobianMatrix F x₀) {0} ⟨0, Finset.mem_singleton_self 0⟩ 0 =
        (fderiv ℝ F x₀ (EuclideanSpace.single 0 1)) 0 := by
      rw [restrictRows_apply, ← toEuclideanLin_jacobianMatrix]
      simp [Matrix.toLpLin_apply]
    rw [h2, hfderiv x₀, ← congr_fun hFL (EuclideanSpace.single 0 1)] at h1
    simp [F] at h1
  have hrank : (restrictRows (jacobianMatrix F x₀) {0}).rank = 1 := by
    set AJ := restrictRows (jacobianMatrix F x₀) {0}
    have hpos : 0 < AJ.rank := by
      by_contra hle
      have h0 : AJ.rank = 0 := Nat.eq_zero_of_not_pos hle
      have hlin0 : AJ.toEuclideanLin = 0 := by
        rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at h0
        exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
      apply hAJ_eq
      ext i j
      have hv := congr_arg (fun w : EuclideanSpace ℝ ({0} : Finset (Fin 2)) ↦ w i)
        (congr_fun (congr_arg DFunLike.coe hlin0) (EuclideanSpace.single j 1))
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hv
    have hle : AJ.rank ≤ 1 := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      have hsub := Submodule.finrank_le (LinearMap.range AJ.toEuclideanLin)
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ ({0} : Finset (Fin 2))) = 1 := by
        simp [finrank_euclideanSpace]
      linarith
    omega
  have hκ : rectCondNumber (restrictRows (jacobianMatrix F x₀) (greedyBlock F 1 x₀)) = 1 := by
    rw [hJ, rectCondNumber_def, Matrix.minPosSingularValue_def, hrank, Nat.sub_self,
      ← Matrix.l2_opNorm_eq_singularValues_zero]
    exact div_self (norm_ne_zero_iff.mpr hAJ_eq)
  have hg_eq : blockGrad F {0} x₀ = WithLp.toLp 2 ![1, 0] := by
    rw [blockGrad_def, Finset.sum_singleton]
    apply ext_inner_right ℝ
    intro v
    rw [inner_smul_left, inner_compGrad_eq_fderiv, hfderiv x₀, ← congr_fun hFL v]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [F, x₀, Fin.sum_univ_two, dotProduct]
  have hR_eq : blockResidualNormSq F {0} x₀ = 1 := by
    rw [blockResidualNormSq_def, Finset.sum_singleton]
    simp [F, x₀]
  have hstep_eq : abnkStep F 1 x₀ = WithLp.toLp 2 ![0, 1] := by
    rw [abnkStep_def, hJ, hR_eq, hg_eq]
    have hgn : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [hgn, div_one, one_smul]
    ext i
    fin_cases i <;> simp [x₀]
  have hstep_sq : ‖abnkStep F 1 x₀ - 0‖ ^ 2 = 1 := by
    rw [sub_zero, hstep_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  refine ⟨h_sa, ?_, by ext i; fin_cases i <;> simp,
    fun z _ hz ↦ by
      have h0 : z 0 = 0 := by
        have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hz
        simpa [F] using h
      have h1 : z 1 = 0 := by
        have h : (F z) 1 = 0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hz
        have h1' : (1 / 10 : ℝ) * z 1 = 0 := h
        linarith
      have hz0 : z = 0 := by ext i; fin_cases i <;> [exact h0; exact h1]
      rw [hz0],
    hker_eq, hFx₀_ne, hκ, ?_⟩
  · rw [Metric.mem_ball, dist_zero_left]
    linarith
  · rw [hκ, sub_zero, hx₀_sq, hstep_sq]
    norm_num

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
