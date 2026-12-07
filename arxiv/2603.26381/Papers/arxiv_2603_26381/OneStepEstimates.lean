module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_26381.Algorithm
public import Papers.arxiv_2603_26381.Parameters

/-!
# One-Step Descent and Momentum Error Estimates for ABNKAm

This module defines the block-scale and recurrence coefficient combinations (`fullBlockScale`,
`idealCoeffB1`, `idealCoeffB2`, `abnkContractionRate`, `hybridCoeffA1`) and establishes the
one-step squared-error estimates for the ideal adaptive momentum update (`abnkamIdealStep`) and
the momentum-free ABNK update (`abnkStep`), together with global trajectory contraction bounds
for the momentum-free ABNK sequence (`abnkSeq`).

## Main declarations

- `NonlinearKaczmarz.fullBlockScale`, `NonlinearKaczmarz.idealCoeffB1`,
  `NonlinearKaczmarz.idealCoeffB2`, `NonlinearKaczmarz.abnkContractionRate`,
  `NonlinearKaczmarz.hybridCoeffA1`: block-selection scale factor and recurrence coefficients for
  the ideal and safeguarded hybrid momentum schemes.
- `NonlinearKaczmarz.abnkamIdealStep_norm_sq_sub_le`,
  `NonlinearKaczmarz.abnkamIdealStep_norm_sq_sub_le_sin`: one-step squared-error estimates for the
  adaptive momentum update under `0 ≤ β`.
- `NonlinearKaczmarz.abnkStep_norm_sq_sub_le_blockResidual`,
  `NonlinearKaczmarz.abnkStep_norm_sq_sub_le`,
  `NonlinearKaczmarz.abnkStep_norm_sq_sub_le_full`,
  `NonlinearKaczmarz.abnkStep_norm_sq_sub_le_blockKer`,
  `NonlinearKaczmarz.abnkSeq_converges`,
  `NonlinearKaczmarz.abnkSeq_converges_of_blockKer`: one-step and global trajectory contraction
  bounds for the momentum-free ABNK update.

## Source correspondence

- `ex_article.tex` (`arXiv:2603.26381v1`):
  - `Lemma 3.8` (`ex_article.tex:535–548`): `NonlinearKaczmarz.abnkamIdealStep_norm_sq_sub_le`,
    `NonlinearKaczmarz.abnkamIdealStep_norm_sq_sub_le_sin`.
  - `Lemma 3.11` (`ex_article.tex:819–835`): `NonlinearKaczmarz.abnkStep_norm_sq_sub_le_full`,
    `NonlinearKaczmarz.abnkStep_norm_sq_sub_le_blockKer`,
    `NonlinearKaczmarz.abnkSeq_converges`,
    `NonlinearKaczmarz.abnkSeq_converges_of_blockKer`.

## Formalization notes

- `Lemma 3.8` (`ex_article.tex:535–548`) omits the sign hypothesis `0 ≤ β_k` used when bounding
  `I_2 + I_{3,1}` (`ex_article.tex:608–610`); `abnkamIdealStep_norm_sq_sub_le` includes
  `0 ≤ abnkamBeta F θ x_prev x`.
- `Lemma 3.11` (`ex_article.tex:819–835`) applies the factor `1 / (1 + η^2)` from `Lemma 3.1`
  together with `κ(F'_{J_k}(x_k))` under `ker(F'(x_*)) ⊆ ker(F'(x))`. Full-Jacobian versions
  assume `ker(F'(x_*)) = ker(F'(x))` with block-scale factor `fullBlockScale m θ η`, while
  block-kernel versions assume `x_k - x_* ∈ (ker F'_{J_k}(x_k))ᗮ` with `(1 + η)^2`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### 1. Scale and Recurrence Coefficient Definitions -/

section RateCoefficients

/-- Full-Jacobian greedy-block scale factor $R = (1 + (m - 1)\theta)(1 + \eta)^2$. -/
noncomputable def fullBlockScale (m : ℕ) (θ η : ℝ) : ℝ :=
  (1 + ((m : ℝ) - 1) * θ) * (1 + η) ^ 2

theorem fullBlockScale_def (m : ℕ) (θ η : ℝ) :
    fullBlockScale m θ η = (1 + ((m : ℝ) - 1) * θ) * (1 + η) ^ 2 := by rfl

@[simp]
theorem fullBlockScale_one_left (θ η : ℝ) : fullBlockScale 1 θ η = (1 + η) ^ 2 := by
  rw [fullBlockScale_def]; norm_num

/-- Leading two-step recurrence coefficient $b_1 = 1 + 3\beta_{\max} + 2\beta_{\max}^2 - c$ for
the ideal adaptive momentum scheme, where $c$ is `momentumGain η R γ K`. -/
noncomputable def idealCoeffB1 (η R γ K β_max : ℝ) : ℝ :=
  1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K

theorem idealCoeffB1_def (η R γ K β_max : ℝ) :
    idealCoeffB1 η R γ K β_max = 1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K := by rfl

/-- Lagged two-step recurrence coefficient $b_2 = 2\beta_{\max}^2 + \beta_{\max}$. -/
noncomputable def idealCoeffB2 (β_max : ℝ) : ℝ := 2 * β_max ^ 2 + β_max

theorem idealCoeffB2_def (β_max : ℝ) : idealCoeffB2 β_max = 2 * β_max ^ 2 + β_max := by rfl

@[simp]
theorem idealCoeffB2_zero : idealCoeffB2 0 = 0 := by rw [idealCoeffB2_def]; norm_num

/-- Momentum-free one-step contraction factor $b_3 = 1 - \frac{1 - 2\eta}{R K^2}$ under condition
number bound $K$ and block-scale factor $R$. -/
noncomputable def abnkContractionRate (η R K : ℝ) : ℝ := 1 - (1 - 2 * η) / (R * K ^ 2)

theorem abnkContractionRate_def (η R K : ℝ) :
    abnkContractionRate η R K = 1 - (1 - 2 * η) / (R * K ^ 2) := by rfl

@[simp]
theorem abnkContractionRate_one (η R : ℝ) : abnkContractionRate η R 1 = abnkWorstRate η R := by
  rw [abnkContractionRate_def, abnkWorstRate_def, one_pow, mul_one]

/-- Repaired leading recurrence coefficient $a_1 = \max(b_1, d^2 + b_3 - 1)$ for the safeguarded
hybrid adaptive momentum scheme. -/
noncomputable def hybridCoeffA1 (η R γ K β_max : ℝ) : ℝ :=
  max (idealCoeffB1 η R γ K β_max) (abnkWorstRate η R ^ 2 + abnkContractionRate η R K - 1)

theorem hybridCoeffA1_def (η R γ K β_max : ℝ) :
    hybridCoeffA1 η R γ K β_max =
      max (idealCoeffB1 η R γ K β_max)
        (abnkWorstRate η R ^ 2 + abnkContractionRate η R K - 1) := by rfl

end RateCoefficients

/-! ### 2. One-Step Tangential-Cone and Adaptive Momentum Error Estimates -/

section OneStepEstimates

variable {n m : ℕ}

/-- Tangential-cone lower bound `⟪blockGrad F J x, x - x_*⟫ ≥ (1 - η) ‖F_J(x)‖^2`. -/
theorem inner_blockGrad_ge_of_tangentialCone
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (J : Finset (Fin m))
    {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0) :
    (1 - η) * blockResidualNormSq F J x ≤ ⟪blockGrad F J x, x - x_star⟫_ℝ := by
  rw [inner_blockGrad_eq, blockResidualNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs := h.abs_sub_fderiv_le i hx hxs; rw [hFxs] at habs
  simp only [PiLp.zero_apply, sub_zero] at habs
  set a : ℝ := F x i; set b : ℝ := (fderiv ℝ F x (x - x_star)) i
  have hmul1 : a * (a - b) ≤ |a| * |a - b| := by rw [← abs_mul]; exact le_abs_self _
  have hmul2 : |a| * |a - b| ≤ η * a ^ 2 := by
    calc |a| * |a - b| ≤ |a| * (η * |a|) := mul_le_mul_of_nonneg_left habs (abs_nonneg a)
      _ = η * |a| ^ 2 := by ring
      _ = η * a ^ 2 := by rw [sq_abs]
  nlinarith

/-- Nonvanishing of `abnkamDelta` implies `F x ≠ 0` and strictly positive greedy block residual. -/
theorem blockResidualNormSq_pos_of_abnkamDelta_ne_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {θ : ℝ}
    {x_prev x : EuclideanSpace ℝ (Fin n)} (hθ : θ ≤ 1) (hΔ : abnkamDelta F θ x_prev x ≠ 0) :
    F x ≠ 0 ∧ 0 < blockResidualNormSq F (greedyBlock F θ x) x := by
  have hg_ne : blockGrad F (greedyBlock F θ x) x ≠ 0 := by
    rw [abnkamDelta_def] at hΔ; exact ne_zero_left_of_gramDet_ne_zero hΔ
  have hFx : F x ≠ 0 := fun h0 ↦ hg_ne <| by
    rw [blockGrad_def]; exact Finset.sum_eq_zero fun i _ ↦ by simp [h0]
  rw [blockResidualNormSq_def]; exact ⟨hFx, sum_sq_greedyBlock_pos hθ hFx⟩

private lemma abnkamIdealStep_trig_identity
    {g v : EuclideanSpace ℝ (Fin n)} {R η : ℝ} (hΔ_gram : gramDet g v ≠ 0) :
    let Δ := gramDet g v; let c := ‖v‖ ^ 2 * R / Δ; let β := ⟪v, g⟫_ℝ * R / Δ
    let θ_k := vecAngle g v
    c ^ 2 * ‖g‖ ^ 2 - 2 * c * ((1 - η) * R) - 2 * (c * β * ⟪g, v⟫_ℝ) =
      -((1 - 2 * η + (Real.cos θ_k / Real.sin θ_k) ^ 2) *
        (R ^ 2 / (‖g‖ ^ 2 * Real.sin θ_k ^ 2))) := by
  dsimp only; set Δ := gramDet g v; set θ_k := vecAngle g v
  have hg_sq_pos : 0 < ‖g‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_left_of_gramDet_ne_zero hΔ_gram))
  have hv_sq_pos : 0 < ‖v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_right_of_gramDet_ne_zero hΔ_gram))
  have hsin_sq_pos : 0 < Real.sin θ_k ^ 2 := sin_sq_vecAngle_pos hΔ_gram
  have hsin_ne : Real.sin θ_k ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsin_sq_pos; exact lt_irrefl 0 hsin_sq_pos
  have hgv2 : ‖g‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 := mul_ne_zero hg_sq_pos.ne' hv_sq_pos.ne'
  have hΔ_val : Δ = ‖g‖ ^ 2 * ‖v‖ ^ 2 * Real.sin θ_k ^ 2 := by
    have hs := sin_sq_vecAngle hΔ_gram
    change Real.sin θ_k ^ 2 = Δ / (‖g‖ ^ 2 * ‖v‖ ^ 2) at hs; rw [hs, mul_div_cancel₀ _ hgv2]
  have hgv_val : ⟪g, v⟫_ℝ ^ 2 = ‖g‖ ^ 2 * ‖v‖ ^ 2 * Real.cos θ_k ^ 2 := by
    have hc := cos_vecAngle hΔ_gram; change Real.cos θ_k = ⟪g, v⟫_ℝ / (‖g‖ * ‖v‖) at hc
    rw [hc, div_pow, mul_pow, mul_div_cancel₀ _ hgv2]
  have hpyth : Real.cos θ_k ^ 2 + Real.sin θ_k ^ 2 = 1 := Real.cos_sq_add_sin_sq θ_k
  have hnum : ‖v‖ ^ 2 * ‖g‖ ^ 2 * (1 - Real.sin θ_k ^ 2 * 2 * (1 - η)) - 2 * ⟪v, g⟫_ℝ ^ 2 =
      -(‖v‖ ^ 2 * ‖g‖ ^ 2 * (Real.sin θ_k ^ 2 * (1 - 2 * η) + Real.cos θ_k ^ 2)) := by
    have hvg : ⟪v, g⟫_ℝ = ⟪g, v⟫_ℝ := real_inner_comm g v
    rw [hvg, hgv_val]; linear_combination -‖v‖ ^ 2 * ‖g‖ ^ 2 * hpyth
  rw [real_inner_comm v g, hΔ_val]; field_simp [hg_sq_pos.ne', hv_sq_pos.ne', hsin_ne]
  have hvv : ‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2 = 1 := by
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_right_of_gramDet_ne_zero hΔ_gram)
    rw [← mul_pow, mul_inv_cancel₀ hv0, one_pow]
  have hgg : ‖g‖ ^ 2 * ‖g‖⁻¹ ^ 4 = ‖g‖⁻¹ ^ 2 := by
    have hg0 : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_left_of_gramDet_ne_zero hΔ_gram)
    rw [show ‖g‖⁻¹ ^ 4 = ‖g‖⁻¹ ^ 2 * ‖g‖⁻¹ ^ 2 by ring, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hg0, one_pow, one_mul]
  rw [hnum]
  have hr : R ^ 2 * -(‖v‖ ^ 2 * ‖g‖ ^ 2 * (Real.sin θ_k ^ 2 * (1 - 2 * η) + Real.cos θ_k ^ 2)) /
      (‖v‖ ^ 2 * ‖g‖ ^ 4) = -(R ^ 2 * (Real.sin θ_k ^ 2 * (1 - 2 * η) + Real.cos θ_k ^ 2)) *
        (‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2) * (‖g‖ ^ 2 * ‖g‖⁻¹ ^ 4) := by ring
  rw [hr, hvv, hgg, mul_one]; ring

/-- One-step squared-error estimate for `abnkamIdealStep` under `abnkamDelta F θ x_prev x ≠ 0` and
`0 ≤ abnkamBeta F θ x_prev x`, exhibiting a negative block-residual descent term proportional to
`(1 - 2η + cot² θ_k) / sin² θ_k`. -/
theorem abnkamIdealStep_norm_sq_sub_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η θ : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (hθ : θ ≤ 1)
    {x_prev x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0)
    (hΔ : abnkamDelta F θ x_prev x ≠ 0) (hβ : 0 ≤ abnkamBeta F θ x_prev x) :
    let J := greedyBlock F θ x; let g := blockGrad F J x
    let β := abnkamBeta F θ x_prev x; let θ_k := vecAngle g (x - x_prev)
    ‖abnkamIdealStep F θ x_prev x - x_star‖ ^ 2 ≤
      (1 + 3 * β + 2 * β ^ 2) * ‖x - x_star‖ ^ 2 + (2 * β ^ 2 + β) * ‖x_prev - x_star‖ ^ 2 -
        (1 - 2 * η + (Real.cos θ_k / Real.sin θ_k) ^ 2) *
          (blockResidualNormSq F J x /
            (‖restrictRows (jacobianMatrix F x) J‖ ^ 2 * Real.sin θ_k ^ 2)) := by
  set J := greedyBlock F θ x; set g := blockGrad F J x; set v := x - x_prev
  set Δ := abnkamDelta F θ x_prev x; set R := blockResidualNormSq F J x
  set β := abnkamBeta F θ x_prev x; set θ_k := vecAngle g v
  set AJ := restrictRows (jacobianMatrix F x) J
  have hΔ_gram : gramDet g v ≠ 0 := by rwa [← abnkamDelta_def F θ x_prev x]
  have hΔ_pos : 0 < Δ := by
    rw [show Δ = abnkamDelta F θ x_prev x from rfl, abnkamDelta_def]
    exact gramDet_pos_of_ne_zero hΔ_gram
  have hg_sq_pos : 0 < ‖g‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_left_of_gramDet_ne_zero hΔ_gram))
  have hv_sq_pos : 0 < ‖v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_right_of_gramDet_ne_zero hΔ_gram))
  have hAJ_sq_pos : 0 < ‖AJ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
    (blockFrobNormSq_pos_of_blockGrad_ne_zero (ne_zero_left_of_gramDet_ne_zero hΔ_gram)).2)
  have hR_pos : 0 < R := (blockResidualNormSq_pos_of_abnkamDelta_ne_zero hθ hΔ).2
  have hsin_sq_pos : 0 < Real.sin θ_k ^ 2 := sin_sq_vecAngle_pos hΔ_gram
  have hinner := inner_blockGrad_ge_of_tangentialCone h J hx hxs hFxs
  set c : ℝ := ‖v‖ ^ 2 * R / Δ
  have hc_nonneg : 0 ≤ c := div_nonneg (mul_nonneg hv_sq_pos.le hR_pos.le) hΔ_pos.le
  have hsplit : abnkamIdealStep F θ x_prev x - x_star = ((x - x_star) - c • g) + β • v := by
    rw [abnkamIdealStep_def]; abel
  have hexpand : ‖abnkamIdealStep F θ x_prev x - x_star‖ ^ 2 =
      ‖(x - x_star) - c • g‖ ^ 2 + (β ^ 2 * ‖v‖ ^ 2 + 2 * β * ⟪x - x_star, v⟫_ℝ) -
        2 * (c * β * ⟪g, v⟫_ℝ) := by
    rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]; ring
  have hI1 : ‖(x - x_star) - c • g‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 + c ^ 2 * ‖g‖ ^ 2 - 2 * c * ((1 - η) * R) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm]; linarith [mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * c)]
  have hI231 : β ^ 2 * ‖v‖ ^ 2 + 2 * β * ⟪x - x_star, v⟫_ℝ ≤
      (2 * β ^ 2 + 3 * β) * ‖x - x_star‖ ^ 2 + (2 * β ^ 2 + β) * ‖x_prev - x_star‖ ^ 2 := by
    have hv_id : 2 * ⟪x - x_star, v⟫_ℝ = ‖x - x_star‖ ^ 2 + ‖v‖ ^ 2 - ‖x_prev - x_star‖ ^ 2 := by
      have hsub : x_prev - x_star = (x - x_star) - v := by dsimp [v]; abel
      have heq := norm_sub_sq_real (x - x_star) v; rw [← hsub] at heq; linarith
    have hv_tri : ‖v‖ ^ 2 ≤ 2 * ‖x - x_star‖ ^ 2 + 2 * ‖x_prev - x_star‖ ^ 2 := by
      have hsq : 0 ≤ ‖(x - x_star) + (x_prev - x_star)‖ ^ 2 := sq_nonneg _
      have hsub : v = (x - x_star) - (x_prev - x_star) := by dsimp [v]; abel
      rw [hsub, norm_sub_sq_real]; rw [norm_add_sq_real] at hsq; linarith
    have hrew : β ^ 2 * ‖v‖ ^ 2 + 2 * β * ⟪x - x_star, v⟫_ℝ =
        (β ^ 2 + β) * ‖v‖ ^ 2 + β * ‖x - x_star‖ ^ 2 - β * ‖x_prev - x_star‖ ^ 2 := by
      rw [show 2 * β * ⟪x - x_star, v⟫_ℝ = β * (2 * ⟪x - x_star, v⟫_ℝ) by ring, hv_id]; ring
    rw [hrew]; nlinarith [mul_le_mul_of_nonneg_left hv_tri (by nlinarith : 0 ≤ β ^ 2 + β)]
  have htrig_id := abnkamIdealStep_trig_identity (R := R) (η := η) hΔ_gram; dsimp only at htrig_id
  have hc_def' : c = ‖v‖ ^ 2 * R / gramDet g v := by dsimp [c, Δ]; rw [abnkamDelta_def]
  have hβ_def' : β = ⟪v, g⟫_ℝ * R / gramDet g v := by
    dsimp [β]; rw [abnkamBeta_def, abnkamDelta_def]
  rw [← hc_def', ← hβ_def'] at htrig_id
  have hcoef_pos : 0 < 1 - 2 * η + (Real.cos θ_k / Real.sin θ_k) ^ 2 :=
    add_pos_of_pos_of_nonneg (by linarith [h.η_lt_half]) (sq_nonneg _)
  have hgrad_bound : R / (‖AJ‖ ^ 2 * Real.sin θ_k ^ 2) ≤ R ^ 2 / (‖g‖ ^ 2 * Real.sin θ_k ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos hAJ_sq_pos hsin_sq_pos) (mul_pos hg_sq_pos hsin_sq_pos)]
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_blockGrad_sq_le F J x) hsin_sq_pos.le) hR_pos.le]
  have hdesc := mul_le_mul_of_nonneg_left hgrad_bound hcoef_pos.le; dsimp only; linarith

/-- Angle-bounded one-step squared-error estimate for `abnkamIdealStep` when `sin² θ_k ≤ γ ≤ 1`,
`abnkamDelta F θ x_prev x ≠ 0`, and `0 ≤ abnkamBeta F θ x_prev x`. -/
theorem abnkamIdealStep_norm_sq_sub_le_sin
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η θ γ : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (hθ : θ ≤ 1)
    {x_prev x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0)
    (hΔ : abnkamDelta F θ x_prev x ≠ 0) (hβ : 0 ≤ abnkamBeta F θ x_prev x)
    (hsin : Real.sin (vecAngle (blockGrad F (greedyBlock F θ x) x) (x - x_prev)) ^ 2 ≤ γ)
    (hγ : γ ≤ 1) :
    let J := greedyBlock F θ x; let β := abnkamBeta F θ x_prev x
    ‖abnkamIdealStep F θ x_prev x - x_star‖ ^ 2 ≤
      (1 + 3 * β + 2 * β ^ 2) * ‖x - x_star‖ ^ 2 + (2 * β ^ 2 + β) * ‖x_prev - x_star‖ ^ 2 -
        ((1 - 2 * η * γ) / γ ^ 2) *
          (blockResidualNormSq F J x / ‖restrictRows (jacobianMatrix F x) J‖ ^ 2) := by
  set J := greedyBlock F θ x; set g := blockGrad F J x
  set θ_k := vecAngle g (x - x_prev); set AJ := restrictRows (jacobianMatrix F x) J
  have hΔ_gram : gramDet g (x - x_prev) ≠ 0 := by rwa [← abnkamDelta_def F θ x_prev x]
  have hmono := div_one_sub_two_mul_le_of_le h.η_nonneg h.η_lt_half
    (sin_sq_vecAngle_pos hΔ_gram) hsin hγ
  have hest := abnkamIdealStep_norm_sq_sub_le h hθ hx hxs hFxs hΔ hβ; dsimp only at hest
  change ‖abnkamIdealStep F θ x_prev x - x_star‖ ^ 2 ≤
    (1 + 3 * abnkamBeta F θ x_prev x + 2 * abnkamBeta F θ x_prev x ^ 2) * ‖x - x_star‖ ^ 2 +
      (2 * abnkamBeta F θ x_prev x ^ 2 + abnkamBeta F θ x_prev x) * ‖x_prev - x_star‖ ^ 2 -
      (1 - 2 * η + (Real.cos θ_k / Real.sin θ_k) ^ 2) *
        (blockResidualNormSq F J x / (‖AJ‖ ^ 2 * Real.sin θ_k ^ 2)) at hest
  have hrew : (1 - 2 * η + (Real.cos θ_k / Real.sin θ_k) ^ 2) *
        (blockResidualNormSq F J x / (‖AJ‖ ^ 2 * Real.sin θ_k ^ 2)) =
      ((1 - 2 * η + (Real.cos θ_k / Real.sin θ_k) ^ 2) / Real.sin θ_k ^ 2) *
        (blockResidualNormSq F J x / ‖AJ‖ ^ 2) := by ring
  rw [hrew, one_sub_two_mul_add_cot_sq_div_sin_sq hΔ_gram η] at hest
  have hdesc_le := mul_le_mul_of_nonneg_right hmono
    (div_nonneg (blockResidualNormSq_nonneg F J x) (sq_nonneg ‖AJ‖)); dsimp only; linarith

/-- One-step squared-error decrease for `abnkStep` in terms of `blockResidualNormSq` and
`‖restrictRows (jacobianMatrix F x) J‖ ^ 2`. -/
theorem abnkStep_norm_sq_sub_le_blockResidual
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (θ : ℝ) {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0) :
    let J := greedyBlock F θ x
    ‖abnkStep F θ x - x_star‖ ^ 2 ≤ ‖x - x_star‖ ^ 2 -
      (1 - 2 * η) * (blockResidualNormSq F J x / ‖restrictRows (jacobianMatrix F x) J‖ ^ 2) := by
  set J := greedyBlock F θ x; set g := blockGrad F J x
  set R := blockResidualNormSq F J x; set AJ := restrictRows (jacobianMatrix F x) J
  by_cases hg0 : g = 0
  · have hR0 : R = 0 := by
      have hinner := inner_blockGrad_ge_of_tangentialCone h J hx hxs hFxs
      rw [show blockGrad F J x = g from rfl, hg0, inner_zero_left] at hinner
      have h1m : 0 < 1 - η := by linarith [h.η_lt_half]
      have hle : R ≤ 0 := by nlinarith
      exact le_antisymm hle (blockResidualNormSq_nonneg _ _ _)
    dsimp only; rw [abnkStep_def, show blockGrad F (greedyBlock F θ x) x = g from rfl, hg0,
      smul_zero, sub_zero, show blockResidualNormSq F J x = R from rfl, hR0, zero_div, mul_zero,
      sub_zero]
  · have hg_sq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
    have hAJ_sq_pos : 0 < ‖AJ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (blockFrobNormSq_pos_of_blockGrad_ne_zero hg0).2)
    have hinner := inner_blockGrad_ge_of_tangentialCone h J hx hxs hFxs
    have hstep : ‖abnkStep F θ x - x_star‖ ^ 2 =
        ‖x - x_star‖ ^ 2 + R ^ 2 / ‖g‖ ^ 2 - 2 * (R / ‖g‖ ^ 2) * ⟪g, x - x_star⟫_ℝ := by
      rw [show abnkStep F θ x - x_star = (x - x_star) - (R / ‖g‖ ^ 2) • g by
        rw [abnkStep_def]; abel]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm]; field_simp [hg_sq_pos.ne']; ring
    have hR_nn : 0 ≤ R := blockResidualNormSq_nonneg _ _ _
    have hmain : ‖abnkStep F θ x - x_star‖ ^ 2 ≤
        ‖x - x_star‖ ^ 2 - (1 - 2 * η) * (R ^ 2 / ‖g‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * (R / ‖g‖ ^ 2))
      linarith [show R ^ 2 / ‖g‖ ^ 2 - 2 * (R / ‖g‖ ^ 2) * ((1 - η) * R) =
        -(1 - 2 * η) * (R ^ 2 / ‖g‖ ^ 2) by ring]
    have h12η : 0 < 1 - 2 * η := by linarith [h.η_lt_half]
    have hfrac : R / ‖AJ‖ ^ 2 ≤ R ^ 2 / ‖g‖ ^ 2 := by
      rw [div_le_div_iff₀ hAJ_sq_pos hg_sq_pos]; nlinarith [norm_blockGrad_sq_le F J x]
    have hdesc := mul_le_mul_of_nonneg_left hfrac h12η.le; dsimp only; linarith

/-- Unconditional squared-distance monotonicity of `abnkStep` inside `B_{δ₀}(x₀)`. -/
theorem abnkStep_norm_sq_sub_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (θ : ℝ) {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0) :
    ‖abnkStep F θ x - x_star‖ ^ 2 ≤ ‖x - x_star‖ ^ 2 := by
  have hest := abnkStep_norm_sq_sub_le_blockResidual h θ hx hxs hFxs
  have h12η : 0 < 1 - 2 * η := by linarith [h.η_lt_half]
  have hnn := mul_nonneg h12η.le (div_nonneg (blockResidualNormSq_nonneg F (greedyBlock F θ x) x)
    (sq_nonneg ‖restrictRows (jacobianMatrix F x) (greedyBlock F θ x)‖))
  linarith

end OneStepEstimates

/-! ### 3. Block-Residual Coercivity and Momentum-Free ABNK Contraction -/

section CaseTwoContraction

variable {n m : ℕ}

/-- Full-Jacobian coercivity lower bound on `blockResidualNormSq / ‖A_J‖^2`. -/
theorem blockResidual_div_opNorm_sq_ge_full
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η θ K : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀)
    (hFx : F x ≠ 0) (hFxs : F x_star = 0)
    (horth : x - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ)
    (hker : LinearMap.ker (fderiv ℝ F x).toLinearMap ≤
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap)
    (hcond : rectCondNumber (jacobianMatrix F x) ≤ K) :
    (1 / (fullBlockScale m θ η * K ^ 2)) * ‖x - x_star‖ ^ 2 ≤
      blockResidualNormSq F (greedyBlock F θ x) x /
        ‖restrictRows (jacobianMatrix F x) (greedyBlock F θ x)‖ ^ 2 := by
  set J := greedyBlock F θ x; set A := jacobianMatrix F x; set AJ := restrictRows A J
  have hg_ne : blockGrad F J x ≠ 0 := fun hg0 ↦ by
    have hinner := inner_blockGrad_ge_of_tangentialCone h J hx hxs hFxs
    rw [show blockGrad F J x = 0 from hg0, inner_zero_left] at hinner
    have hR_pos : 0 < blockResidualNormSq F J x := by
      rw [blockResidualNormSq_def]; exact sum_sq_greedyBlock_pos hθ_le hFx
    linarith [mul_pos (show 0 < 1 - η by linarith [h.η_lt_half]) hR_pos]
  have hAJ_pos : 0 < ‖AJ‖ := norm_pos_iff.mpr (blockFrobNormSq_pos_of_blockGrad_ne_zero hg_ne).2
  have hAJ_le_A : ‖AJ‖ ≤ ‖A‖ := l2_opNorm_restrictRows_le A J
  have hκ_pos : 0 < rectCondNumber A :=
    rectCondNumber_pos (norm_pos_iff.mp (hAJ_pos.trans_le hAJ_le_A))
  have hgreedy : (1 / (1 + ((m : ℝ) - 1) * θ)) * ‖F x‖ ^ 2 ≤ blockResidualNormSq F J x := by
    rw [blockResidualNormSq_def]; exact greedyBlock_sum_sq_ge hθ_pos hθ_le hFx
  have hcone := tangentialCone_block_sq_lower_repaired h Finset.univ hx hxs
  have hFx_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)), (F x i - F x_star i) ^ 2 = ‖F x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by simp [hFxs, sq_abs]
  have hAx_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)), ((fderiv ℝ F x (x - x_star)) i) ^ 2 =
      ‖A.toEuclideanLin (x - x_star)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [toEuclideanLin_jacobianMatrix, Real.norm_eq_abs, sq_abs]
  rw [hFx_sum, hAx_sum] at hcone
  have horth_A : x - x_star ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [ker_toEuclideanLin_jacobianMatrix]; exact Submodule.orthogonal_le hker horth
  have hcoerc := A.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker horth_A
  obtain ⟨i₀, _⟩ := greedyBlock_nonempty_of_ne_zero hθ_le hFx
  have hm1 : 0 ≤ (m : ℝ) - 1 := by
    have hcard : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Fin.pos i₀
    linarith
  have hscale_pos : 0 < fullBlockScale m θ η := by
    rw [fullBlockScale_def]
    exact mul_pos (by linarith [mul_nonneg hm1 hθ_pos.le])
      (sq_pos_of_pos (by linarith [h.η_nonneg]))
  have hR_lower : (1 / fullBlockScale m θ η) *
      (A.minPosSingularValue ^ 2 * ‖x - x_star‖ ^ 2) ≤ blockResidualNormSq F J x := by
    have h1 : (1 / (1 + η) ^ 2) * (A.minPosSingularValue ^ 2 * ‖x - x_star‖ ^ 2) ≤ ‖F x‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hcoerc (by positivity)).trans hcone
    have h2 := (mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 1 / (1 + ((m : ℝ) - 1) * θ))).trans hgreedy
    have heq : (1 / fullBlockScale m θ η) * (A.minPosSingularValue ^ 2 * ‖x - x_star‖ ^ 2) =
        (1 / (1 + ((m : ℝ) - 1) * θ)) *
          ((1 / (1 + η) ^ 2) * (A.minPosSingularValue ^ 2 * ‖x - x_star‖ ^ 2)) := by
      rw [fullBlockScale_def]; field_simp
    exact heq ▸ h2
  have hκ_le : 1 / (fullBlockScale m θ η * K ^ 2) ≤
      1 / (fullBlockScale m θ η * rectCondNumber A ^ 2) :=
    one_div_le_one_div_of_le (mul_pos hscale_pos (sq_pos_of_pos hκ_pos))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_pos.le hcond 2) hscale_pos.le)
  have hcond_eq : (1 / (fullBlockScale m θ η * rectCondNumber A ^ 2)) * ‖x - x_star‖ ^ 2 =
      ((1 / fullBlockScale m θ η) * (A.minPosSingularValue ^ 2 * ‖x - x_star‖ ^ 2)) / ‖A‖ ^ 2 := by
    have hinv := sq_minPosSingularValue_div_opNorm_sq_eq_inv_rectCondNumber_sq A
    rw [div_eq_mul_inv, mul_inv, one_mul, mul_assoc, mul_comm (rectCondNumber A ^ 2)⁻¹ _,
      ← mul_assoc, ← hinv, div_eq_mul_inv, div_eq_mul_inv]; ring
  calc (1 / (fullBlockScale m θ η * K ^ 2)) * ‖x - x_star‖ ^ 2
      ≤ (1 / (fullBlockScale m θ η * rectCondNumber A ^ 2)) * ‖x - x_star‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hκ_le (sq_nonneg _)
    _ = ((1 / fullBlockScale m θ η) * (A.minPosSingularValue ^ 2 * ‖x - x_star‖ ^ 2)) / ‖A‖ ^ 2 :=
        hcond_eq
    _ ≤ blockResidualNormSq F J x / ‖A‖ ^ 2 := div_le_div_of_nonneg_right hR_lower (sq_nonneg _)
    _ ≤ blockResidualNormSq F J x / ‖AJ‖ ^ 2 :=
        div_le_div_of_nonneg_left (blockResidualNormSq_nonneg _ _ _) (sq_pos_of_pos hAJ_pos)
          (pow_le_pow_left₀ hAJ_pos.le hAJ_le_A 2)

/-- Block-kernel coercivity lower bound on `blockResidualNormSq / ‖A_J‖^2`. -/
theorem blockResidual_div_opNorm_sq_ge_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η K : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (θ : ℝ) {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0)
    (horth_J : x - x_star ∈
      (LinearMap.ker (restrictRows (jacobianMatrix F x) (greedyBlock F θ x)).toEuclideanLin)ᗮ)
    (hcond : rectCondNumber (restrictRows (jacobianMatrix F x) (greedyBlock F θ x)) ≤ K) :
    (1 / ((1 + η) ^ 2 * K ^ 2)) * ‖x - x_star‖ ^ 2 ≤
      blockResidualNormSq F (greedyBlock F θ x) x /
        ‖restrictRows (jacobianMatrix F x) (greedyBlock F θ x)‖ ^ 2 := by
  set J := greedyBlock F θ x; set AJ := restrictRows (jacobianMatrix F x) J
  by_cases hAJ0 : AJ = 0
  · have hzero : x - x_star = 0 := by
      have horth' : x - x_star ∈
          (LinearMap.ker (0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ J))ᗮ := by
        simpa [hAJ0] using horth_J
      have hself : ⟪x - x_star, x - x_star⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp horth' _ (by simp)
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself; exact hself
    rw [hzero, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact div_nonneg (blockResidualNormSq_nonneg _ _ _) (sq_nonneg _)
  · have hκ_pos : 0 < rectCondNumber AJ := rectCondNumber_pos hAJ0
    have h1p : 0 < (1 + η) ^ 2 := sq_pos_of_pos (by linarith [h.η_nonneg])
    have hcone := tangentialCone_block_sq_lower_repaired h J hx hxs
    have hFJ_sum : ∑ i ∈ J, (F x i - F x_star i) ^ 2 = blockResidualNormSq F J x := by
      rw [blockResidualNormSq_def]; exact Finset.sum_congr rfl fun i _ ↦ by simp [hFxs]
    have hAJx_sum : ∑ i ∈ J, ((fderiv ℝ F x (x - x_star)) i) ^ 2 =
        ‖AJ.toEuclideanLin (x - x_star)‖ ^ 2 := by
      rw [restrictRows_toEuclideanLin, norm_restrictVec_sq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [toEuclideanLin_jacobianMatrix]
    rw [hFJ_sum, hAJx_sum] at hcone
    have hcoerc := AJ.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker horth_J
    have hR_lower : (1 / (1 + η) ^ 2) * (AJ.minPosSingularValue ^ 2 * ‖x - x_star‖ ^ 2) ≤
        blockResidualNormSq F J x :=
      (mul_le_mul_of_nonneg_left hcoerc (by positivity)).trans hcone
    have hκ_le : 1 / ((1 + η) ^ 2 * K ^ 2) ≤ 1 / ((1 + η) ^ 2 * rectCondNumber AJ ^ 2) :=
      one_div_le_one_div_of_le (mul_pos h1p (sq_pos_of_pos hκ_pos))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_pos.le hcond 2) h1p.le)
    have hcond_eq : (1 / ((1 + η) ^ 2 * rectCondNumber AJ ^ 2)) * ‖x - x_star‖ ^ 2 =
        ((1 / (1 + η) ^ 2) * (AJ.minPosSingularValue ^ 2 * ‖x - x_star‖ ^ 2)) / ‖AJ‖ ^ 2 := by
      have hinv := sq_minPosSingularValue_div_opNorm_sq_eq_inv_rectCondNumber_sq AJ
      rw [div_eq_mul_inv, mul_inv, one_mul, mul_assoc, mul_comm (rectCondNumber AJ ^ 2)⁻¹ _,
        ← mul_assoc, ← hinv, div_eq_mul_inv, div_eq_mul_inv]; ring
    calc
      (1 / ((1 + η) ^ 2 * K ^ 2)) * ‖x - x_star‖ ^ 2
        ≤ (1 / ((1 + η) ^ 2 * rectCondNumber AJ ^ 2)) * ‖x - x_star‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hκ_le (sq_nonneg _)
      _ ≤ blockResidualNormSq F J x / ‖AJ‖ ^ 2 := by
          rw [hcond_eq]; exact div_le_div_of_nonneg_right hR_lower (sq_nonneg _)

/-- Contraction bound for `abnkStep` from a general lower ratio bound. -/
theorem abnkStep_norm_sq_sub_le_of_ratio
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ x x_star : EuclideanSpace ℝ (Fin n)}
    {δ₀ η θ R K : ℝ} (h : LocalTangentialCone F D x₀ δ₀ η)
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0)
    (hratio : (1 / (R * K ^ 2)) * ‖x - x_star‖ ^ 2 ≤
      blockResidualNormSq F (greedyBlock F θ x) x /
        ‖restrictRows (jacobianMatrix F x) (greedyBlock F θ x)‖ ^ 2) :
    ‖abnkStep F θ x - x_star‖ ^ 2 ≤ abnkContractionRate η R K * ‖x - x_star‖ ^ 2 := by
  have hest := abnkStep_norm_sq_sub_le_blockResidual h θ hx hxs hFxs
  have h12η : 0 < 1 - 2 * η := by linarith [h.η_lt_half]
  have hmul := mul_le_mul_of_nonneg_left hratio h12η.le
  dsimp only at hest; rw [abnkContractionRate_def]
  linarith [show (1 - 2 * η) * (1 / (R * K ^ 2) * ‖x - x_star‖ ^ 2) =
    (1 - 2 * η) / (R * K ^ 2) * ‖x - x_star‖ ^ 2 by ring]

/-- One-step full-Jacobian contraction bound for `abnkStep`: under `LocalTangentialCone`,
`0 < θ ≤ 1`, `x - x_* ∈ (ker F'(x_*))ᗮ`, `ker F'(x) ≤ ker F'(x_*)`, and `F x ≠ 0`, `abnkStep`
contracts by `1 - (1 - 2η) / ((1 + (m - 1)θ)(1 + η)^2 κ(F'(x))^2)`. -/
theorem abnkStep_norm_sq_sub_le_full
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η θ : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀)
    (hFx : F x ≠ 0) (hFxs : F x_star = 0)
    (horth : x - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ)
    (hker : LinearMap.ker (fderiv ℝ F x).toLinearMap ≤
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap) :
    ‖abnkStep F θ x - x_star‖ ^ 2 ≤
      (1 - (1 - 2 * η) /
        ((1 + ((m : ℝ) - 1) * θ) * (1 + η) ^ 2 *
          rectCondNumber (jacobianMatrix F x) ^ 2)) *
        ‖x - x_star‖ ^ 2 := by
  have hstep := abnkStep_norm_sq_sub_le_of_ratio h hx hxs hFxs
    (blockResidual_div_opNorm_sq_ge_full h hθ_pos hθ_le hx hxs hFx hFxs horth hker le_rfl)
  rwa [abnkContractionRate_def, fullBlockScale_def] at hstep

/-- One-step block-kernel contraction bound for `abnkStep`: when `x - x_*` lies in
`(ker F'_{J(x)}(x))ᗮ`, `abnkStep` contracts by `1 - (1 - 2η) / ((1 + η)^2 κ(F'_{J(x)}(x))^2)`. -/
theorem abnkStep_norm_sq_sub_le_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (θ : ℝ) {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0)
    (horth_J : x - x_star ∈
      (LinearMap.ker (restrictRows (jacobianMatrix F x) (greedyBlock F θ x)).toEuclideanLin)ᗮ) :
    ‖abnkStep F θ x - x_star‖ ^ 2 ≤
      (1 - (1 - 2 * η) /
        ((1 + η) ^ 2 *
          rectCondNumber (restrictRows (jacobianMatrix F x) (greedyBlock F θ x)) ^ 2)) *
        ‖x - x_star‖ ^ 2 := by
  have hstep := abnkStep_norm_sq_sub_le_of_ratio h hx hxs hFxs
    (blockResidual_div_opNorm_sq_ge_blockKer h θ hx hxs hFxs horth_J le_rfl)
  rwa [abnkContractionRate_def] at hstep

/-- Initialization ball inclusion and orthogonal-kernel invariance for `x₀` and
`abnkStep F θ x₀`. -/
theorem init_balls_and_abnkStep
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η) (θ : ℝ)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap) :
    x₀ ∈ Metric.ball x_star (δ₀ / 4) ∧ Metric.ball x_star (δ₀ / 2) ⊆ Metric.ball x₀ δ₀ ∧
      (x₀ ∈ Metric.ball x_star (δ₀ / 2) ∧ x₀ ∈ Metric.ball x₀ δ₀ ∧
        x₀ - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      ‖abnkStep F θ x₀ - x_star‖ ^ 2 ≤ ‖x₀ - x_star‖ ^ 2 ∧
      (abnkStep F θ x₀ ∈ Metric.ball x_star (δ₀ / 2) ∧ abnkStep F θ x₀ ∈ Metric.ball x₀ δ₀ ∧
        abnkStep F θ x₀ - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) := by
  have hprop := (existsUnique_minNorm_sol h.toLocalTangentialCone h.toHasNearZero).2
    x_star hxs.1 hxs.2.1 hxs.2.2
  have hx₀_q : x₀ ∈ Metric.ball x_star (δ₀ / 4) := by
    simpa [Metric.mem_ball, dist_comm] using hprop.1
  have hx₀_half : x₀ ∈ Metric.ball x_star (δ₀ / 2) :=
    Metric.ball_subset_ball (by linarith [h.δ₀_pos]) hx₀_q
  have hx₀_ball : x₀ ∈ Metric.ball x₀ δ₀ := hprop.2.2.2 hx₀_half
  have horth₀ : x₀ - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
    rw [show x₀ - x_star = -(x_star - x₀) by abel]; exact Submodule.neg_mem _ hprop.2.1
  have hstep_le := abnkStep_norm_sq_sub_le h.toLocalTangentialCone θ hx₀_ball hxs.1 hxs.2.1
  have hx₁_half : abnkStep F θ x₀ ∈ Metric.ball x_star (δ₀ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h0 : ‖x₀ - x_star‖ < δ₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀_half
    have h1 : ‖abnkStep F θ x₀ - x_star‖ ≤ ‖x₀ - x_star‖ := by
      nlinarith [norm_nonneg (abnkStep F θ x₀ - x_star), norm_nonneg (x₀ - x_star)]
    exact h1.trans_lt h0
  exact ⟨hx₀_q, hprop.2.2.2, ⟨hx₀_half, hx₀_ball, horth₀⟩, hstep_le,
    ⟨hx₁_half, hprop.2.2.2 hx₁_half, abnkStep_sub_mem_orthogonal_ker θ horth₀ (hker _ hx₀_half)⟩⟩

private lemma abnkSeq_invariant
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap) :
    ∀ k : ℕ, abnkSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
      abnkSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
      abnkSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
  obtain ⟨-, hsub_ball, hx₀_inv, -⟩ := init_balls_and_abnkStep h θ hxs hker
  intro k; induction k with
  | zero => rw [abnkSeq_zero]; exact hx₀_inv
  | succ k ih =>
    have hstep_norm := abnkStep_norm_sq_sub_le h.toLocalTangentialCone θ ih.2.1 hxs.1 hxs.2.1
    have hhalf : abnkSeq F θ x₀ (k + 1) ∈ Metric.ball x_star (δ₀ / 2) := by
      rw [abnkSeq_succ, Metric.mem_ball, dist_eq_norm]
      have h1 : ‖abnkSeq F θ x₀ k - x_star‖ < δ₀ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using ih.1
      have h2 : ‖abnkStep F θ (abnkSeq F θ x₀ k) - x_star‖ ≤ ‖abnkSeq F θ x₀ k - x_star‖ := by
        nlinarith [norm_nonneg (abnkStep F θ (abnkSeq F θ x₀ k) - x_star),
          norm_nonneg (abnkSeq F θ x₀ k - x_star)]
      exact h2.trans_lt h1
    refine ⟨hhalf, hsub_ball hhalf, ?_⟩
    rw [abnkSeq_succ]; exact abnkStep_sub_mem_orthogonal_ker θ ih.2.2 (hker _ ih.1)

/-- Global trajectory contraction for `abnkSeq` (full-Jacobian form): under `StandingAssumptions`,
`0 < θ ≤ 1`, and `ker F'(x_*) = ker F'(x)` on `B_{δ₀/2}(x_*)`, all iterates remain in
`B_{δ₀/2}(x_*) ⊆ B_{δ₀}(x₀)`, `x_{k+1} - x_* ∈ (ker F'(x_*))ᗮ`, and before convergence each step
contracts with rate `1 - (1 - 2η) / ((1 + (m - 1)θ)(1 + η)^2 κ(F'(x_k))^2)`. -/
theorem abnkSeq_converges
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap) :
    (∀ k : ℕ, abnkSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkSeq F θ x₀ k ∈ Metric.ball x₀ δ₀) ∧
      (∀ k : ℕ, abnkSeq F θ x₀ (k + 1) - x_star ∈
        (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ, F (abnkSeq F θ x₀ k) ≠ 0 →
        ‖abnkSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤
          (1 - (1 - 2 * η) / ((1 + ((m : ℝ) - 1) * θ) * (1 + η) ^ 2 *
            rectCondNumber (jacobianMatrix F (abnkSeq F θ x₀ k)) ^ 2)) *
            ‖abnkSeq F θ x₀ k - x_star‖ ^ 2) := by
  have hinv := abnkSeq_invariant (θ := θ) h hxs (fun x hx ↦ (hker x hx).le)
  refine ⟨fun k ↦ ⟨(hinv k).1, (hinv k).2.1⟩, fun k ↦ (hinv (k + 1)).2.2, fun k hFk ↦ ?_⟩
  rw [abnkSeq_succ]
  exact abnkStep_norm_sq_sub_le_full h.toLocalTangentialCone hθ_pos hθ_le (hinv k).2.1 hxs.1
    hFk hxs.2.1 (hinv k).2.2 (hker _ (hinv k).1).symm.le

/-- Global trajectory contraction for `abnkSeq` (block-kernel form): when additionally
`x_k - x_* ∈ (ker F'_{J_k}(x_k))ᗮ`, each step contracts with rate
`1 - (1 - 2η) / ((1 + η)^2 κ(F'_{J_k}(x_k))^2)`. -/
theorem abnkSeq_converges_of_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (horth_J : ∀ k : ℕ, abnkSeq F θ x₀ k - x_star ∈
      (LinearMap.ker (restrictRows (jacobianMatrix F (abnkSeq F θ x₀ k))
        (greedyBlock F θ (abnkSeq F θ x₀ k))).toEuclideanLin)ᗮ) :
    (∀ k : ℕ, abnkSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkSeq F θ x₀ k ∈ Metric.ball x₀ δ₀) ∧
      (∀ k : ℕ, abnkSeq F θ x₀ (k + 1) - x_star ∈
        (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ,
        ‖abnkSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤
          (1 - (1 - 2 * η) / ((1 + η) ^ 2 *
            rectCondNumber (restrictRows (jacobianMatrix F (abnkSeq F θ x₀ k))
              (greedyBlock F θ (abnkSeq F θ x₀ k))) ^ 2)) *
            ‖abnkSeq F θ x₀ k - x_star‖ ^ 2) := by
  have hinv := abnkSeq_invariant (θ := θ) h hxs hker
  refine ⟨fun k ↦ ⟨(hinv k).1, (hinv k).2.1⟩, fun k ↦ (hinv (k + 1)).2.2, fun k ↦ ?_⟩
  rw [abnkSeq_succ]
  exact abnkStep_norm_sq_sub_le_blockKer h.toLocalTangentialCone θ (hinv k).2.1 hxs.1
    hxs.2.1 (horth_J k)

end CaseTwoContraction

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
