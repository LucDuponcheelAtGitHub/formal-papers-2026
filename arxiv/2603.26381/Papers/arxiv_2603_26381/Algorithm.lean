module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_26381.MatrixBounds
public import Papers.arxiv_2603_26381.TangentialCone

/-!
# Average Block Nonlinear Kaczmarz Algorithms with Adaptive Momentum

This module formalizes the general weighted average block nonlinear Kaczmarz framework (ABNKm),
general-weight adaptive and fallback step parameters, natural gradient-norm weights, the
constant-parameter natural-weight update, the adaptive momentum variant (ABNKAm), the hybrid
safeguarded adaptive momentum variant, linearization-projection identities, computability
nonvanishing, and orthogonal-kernel subspace preservation. In `abnkamHybridStep`, momentum
activation uses the conjunctive test $|\Delta_k| \ge \varepsilon$ and
$\beta_k \in (0, \beta_{\max})$ matching `Eq. (2.16)` (`ex_article.tex:383`); in `abnkamIdealSeq`
and `abnkamHybridSeq`, step `k = 0` uses the 1D initialization `abnkStep F θ x₀` matching
`Eq. (2.7)` (`ex_article.tex:251`).

## Main declarations

- `NonlinearKaczmarz.avgBlockDir`, `NonlinearKaczmarz.naturalBlockWeights`,
  `NonlinearKaczmarz.blockFrobNormSq`, `NonlinearKaczmarz.blockResidualNormSq`,
  `NonlinearKaczmarz.abnkmWeightedStep`, `NonlinearKaczmarz.abnkmConstStep`: weighted average block
  direction, natural weights, block norms, general ABNKm step, and constant-parameter ABNKm step.
- `NonlinearKaczmarz.weightedBlockResidualTerm`, `NonlinearKaczmarz.weightedAdaptiveAlpha`,
  `NonlinearKaczmarz.weightedAdaptiveBeta`, `NonlinearKaczmarz.weightedFallbackAlpha`:
  general-weight linearized inner-product term, 2D adaptive parameters, and 1D fallback step size.
- `NonlinearKaczmarz.avgBlockDir_naturalBlockWeights`,
  `NonlinearKaczmarz.weightedBlockResidualTerm_naturalBlockWeights`,
  `NonlinearKaczmarz.weightedAdaptive_naturalBlockWeights`,
  `NonlinearKaczmarz.weightedFallbackStep_naturalBlockWeights`,
  `NonlinearKaczmarz.abnkmConstStep_eq_abnkmWeightedStep`: specialization under
  `naturalBlockWeights` of directions, adaptive parameters, fallback steps, and constant updates.
- `NonlinearKaczmarz.abnkStep`, `NonlinearKaczmarz.abnkamDelta`, `NonlinearKaczmarz.abnkamBeta`,
  `NonlinearKaczmarz.abnkamAlpha`, `NonlinearKaczmarz.abnkamIdealStep`,
  `NonlinearKaczmarz.isMomentumActive`, `NonlinearKaczmarz.abnkamHybridStep`,
  `NonlinearKaczmarz.abnkSeq`, `NonlinearKaczmarz.abnkamIdealSeq`,
  `NonlinearKaczmarz.abnkamHybridSeq`, `NonlinearKaczmarz.abnkamHybridIsFallback`: one-step maps
  and iterative sequences for ABNK, ideal ABNKAm, and hybrid safeguarded ABNKAm.
- `NonlinearKaczmarz.inner_avgBlockDir_eq_weightedBlockResidualTerm_of_linearized`,
  `NonlinearKaczmarz.weightedAdaptive_eq_optStep`,
  `NonlinearKaczmarz.weightedFallback_eq_optStepOne`,
  `NonlinearKaczmarz.abnkam_linearized_eq_optStep`,
  `NonlinearKaczmarz.abnk_linearized_eq_optStepOne`: correspondence with `optStepAlpha` and
  `optStepBeta`.
- `NonlinearKaczmarz.abnkamHybridStep_computable`,
  `NonlinearKaczmarz.abnkStep_sub_mem_orthogonal_ker`,
  `NonlinearKaczmarz.abnkamIdealStep_sub_mem_orthogonal_ker`,
  `NonlinearKaczmarz.abnkamHybridStep_sub_mem_orthogonal_ker`,
  `NonlinearKaczmarz.eq_minNorm_of_apply_eq_zero_of_mem_orthogonal_ker`: computability nonvanishing,
  invariance of `(ker F'(x_*))^\perp`, and root uniqueness in `x_* + (ker F'(x_*))^\perp`.

## Source correspondence

- `ex_article.tex` (`arXiv:2603.26381v1`):
  - Section 2.1 (`Eq. (2.1)`, `Remark 2`, `ex_article.tex:184–207`):
    `NonlinearKaczmarz.avgBlockDir`, `NonlinearKaczmarz.abnkmWeightedStep`,
    `NonlinearKaczmarz.abnkmWeightedStep_zero_beta`.
  - Section 2.2 (`Eqs. (2.3)–(2.5), (2.7)–(2.16)`, `Algorithms 2.1–2.2`,
    `ex_article.tex:217–392`): `NonlinearKaczmarz.weightedBlockResidualTerm`,
    `NonlinearKaczmarz.weightedBlockResidualTerm_nonneg`,
    `NonlinearKaczmarz.inner_avgBlockDir_eq_weightedBlockResidualTerm_of_linearized`,
    `NonlinearKaczmarz.weightedAdaptiveAlpha`, `NonlinearKaczmarz.weightedAdaptiveBeta`,
    `NonlinearKaczmarz.weightedAdaptive_eq_optStep`, `NonlinearKaczmarz.weightedFallbackAlpha`,
    `NonlinearKaczmarz.weightedFallback_eq_optStepOne`, `NonlinearKaczmarz.naturalBlockWeights`,
    `NonlinearKaczmarz.avgBlockDir_naturalBlockWeights`,
    `NonlinearKaczmarz.weightedBlockResidualTerm_naturalBlockWeights`,
    `NonlinearKaczmarz.weightedAdaptive_naturalBlockWeights`,
    `NonlinearKaczmarz.weightedFallbackStep_naturalBlockWeights`,
    `NonlinearKaczmarz.abnkmConstStep`, `NonlinearKaczmarz.abnkmConstStep_eq_abnkmWeightedStep`,
    `NonlinearKaczmarz.abnkStep`, `NonlinearKaczmarz.abnkamDelta`, `NonlinearKaczmarz.abnkamBeta`,
    `NonlinearKaczmarz.abnkamAlpha`, `NonlinearKaczmarz.abnkamIdealStep`,
    `NonlinearKaczmarz.abnkamHybridStep`, `NonlinearKaczmarz.abnkamIdealSeq`,
    `NonlinearKaczmarz.abnkamHybridSeq`, `NonlinearKaczmarz.abnkam_linearized_eq_optStep`,
    `NonlinearKaczmarz.abnk_linearized_eq_optStepOne`.
  - Section 3 (`Corollary 3.6`, `ex_article.tex:510–512`):
    `NonlinearKaczmarz.abnkamHybridStep_computable`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### 1. General Weighted Block Direction and Natural Weights -/

section WeightedAverageBlock

variable {n m : ℕ}

/-- Weighted average block Kaczmarz search direction
$\sum_{i \in J} \omega_i \frac{F_i(x)}{\|\nabla F_i(x)\|_2^2} \nabla F_i(x)$. -/
noncomputable def avgBlockDir
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ J, (ω i * (F x i / ‖compGrad F x i‖ ^ 2)) • compGrad F x i

theorem avgBlockDir_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    avgBlockDir F ω J x =
      ∑ i ∈ J, (ω i * (F x i / ‖compGrad F x i‖ ^ 2)) • compGrad F x i := by rfl

/-- Squared Frobenius norm $\sum_{i \in J} \|\nabla F_i(x)\|_2^2$ of the row-restricted Jacobian
$F'_J(x)$. -/
noncomputable def blockFrobNormSq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i ∈ J, ‖compGrad F x i‖ ^ 2

theorem blockFrobNormSq_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    blockFrobNormSq F J x = ∑ i ∈ J, ‖compGrad F x i‖ ^ 2 := by rfl

/-- `blockFrobNormSq F J x` is unconditionally nonnegative. -/
theorem blockFrobNormSq_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ blockFrobNormSq F J x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Entrywise Frobenius expansion: `blockFrobNormSq F J x` equals the sum of squared entries of
`restrictRows (jacobianMatrix F x) J`. -/
theorem blockFrobNormSq_eq_sum_entries
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    blockFrobNormSq F J x =
      ∑ i : J, ∑ j : Fin n, (restrictRows (jacobianMatrix F x) J i j) ^ 2 := by
  rw [blockFrobNormSq_def, ← Finset.sum_coe_sort J (fun i ↦ ‖compGrad F x i‖ ^ 2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, restrictRows_apply, compGrad_def]
  have hj : ((jacobianMatrix F x)ᵀ.toEuclideanLin (EuclideanSpace.single i.1 1)) j =
      jacobianMatrix F x i.1 j := by
    simp [Matrix.toLpLin_apply]
  rw [hj]

/-- Natural gradient-norm weights $\omega^{(i)} = \|\nabla F_i(x)\|_2^2 / \|F'_J(x)\|_F^2$. -/
noncomputable def naturalBlockWeights
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  ‖compGrad F x i‖ ^ 2 / blockFrobNormSq F J x

theorem naturalBlockWeights_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    naturalBlockWeights F J x i = ‖compGrad F x i‖ ^ 2 / blockFrobNormSq F J x := by rfl

/-- `naturalBlockWeights` is unconditionally nonnegative. -/
theorem naturalBlockWeights_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    0 ≤ naturalBlockWeights F J x i := by
  rw [naturalBlockWeights_def]
  exact div_nonneg (sq_nonneg _) (blockFrobNormSq_nonneg F J x)

/-- For `i ∈ J`, `naturalBlockWeights F J x i ≤ 1`. -/
theorem naturalBlockWeights_le_one
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {J : Finset (Fin m)} (x : EuclideanSpace ℝ (Fin n)) {i : Fin m} (hi : i ∈ J) :
    naturalBlockWeights F J x i ≤ 1 := by
  rw [naturalBlockWeights_def]
  exact div_le_one_of_le₀
    (blockFrobNormSq_def F J x ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖compGrad F x j‖) hi)
    (blockFrobNormSq_nonneg F J x)

/-- When `blockFrobNormSq F J x ≠ 0`, the natural weights sum to `1` over `J`. -/
theorem sum_naturalBlockWeights_eq_one
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {J : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hFrob : blockFrobNormSq F J x ≠ 0) :
    ∑ i ∈ J, naturalBlockWeights F J x i = 1 := by
  simp_rw [naturalBlockWeights_def]
  rw [← Finset.sum_div, ← blockFrobNormSq_def]
  exact div_self hFrob

/-- If `blockGrad F J x ≠ 0`, then `blockFrobNormSq F J x > 0` and the row-restricted Jacobian
`restrictRows (jacobianMatrix F x) J` is nonzero. -/
theorem blockFrobNormSq_pos_of_blockGrad_ne_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hg : blockGrad F J x ≠ 0) :
    0 < blockFrobNormSq F J x ∧ restrictRows (jacobianMatrix F x) J ≠ 0 := by
  obtain ⟨i₀, hi₀, hci₀⟩ : ∃ i ∈ J, compGrad F x i ≠ 0 := by
    by_contra hall; push Not at hall; apply hg; rw [blockGrad_def]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hall i hi, smul_zero]
  have hpos : 0 < blockFrobNormSq F J x := by
    rw [blockFrobNormSq_def]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, hi₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hci₀)⟩
  refine ⟨hpos, fun h0 ↦ hpos.ne' ?_⟩
  rw [blockFrobNormSq_eq_sum_entries]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hij : restrictRows (jacobianMatrix F x) J i j = 0 := by rw [h0]; rfl
  rw [hij, sq_eq_zero_iff]

/-- Under natural weights, when every `i ∈ J` has nonzero component gradient `compGrad F x i ≠ 0`,
the average block direction equals `(blockFrobNormSq F J x)⁻¹ • blockGrad F J x`. -/
theorem avgBlockDir_naturalBlockWeights
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {J : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hgrad : ∀ i ∈ J, compGrad F x i ≠ 0) :
    avgBlockDir F (naturalBlockWeights F J x) J x =
      (blockFrobNormSq F J x)⁻¹ • blockGrad F J x := by
  rw [avgBlockDir_def, blockGrad_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hni : ‖compGrad F x i‖ ≠ 0 := norm_ne_zero_iff.mpr (hgrad i hi)
  rw [naturalBlockWeights_def, smul_smul]
  congr 1; field_simp [hni]

/-- General ABNKm one-step update:
$x_{\mathrm{next}} = x - \alpha d + \beta (x - x_{\mathrm{prev}})$ where $d$ is
`avgBlockDir F ω J x`. -/
noncomputable def abnkmWeightedStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (α β : ℝ)
    (x_prev x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - α • avgBlockDir F ω J x + β • (x - x_prev)

theorem abnkmWeightedStep_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (α β : ℝ)
    (x_prev x : EuclideanSpace ℝ (Fin n)) :
    abnkmWeightedStep F ω J α β x_prev x =
      x - α • avgBlockDir F ω J x + β • (x - x_prev) := by rfl

/-- When `β = 0`, `abnkmWeightedStep` reduces to the momentum-free ABNK update. -/
@[simp]
theorem abnkmWeightedStep_zero_beta
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (α : ℝ)
    (x_prev x : EuclideanSpace ℝ (Fin n)) :
    abnkmWeightedStep F ω J α 0 x_prev x = x - α • avgBlockDir F ω J x := by
  rw [abnkmWeightedStep_def, zero_smul, add_zero]

end WeightedAverageBlock

/-! ### 2. Adaptive Momentum One-Step Maps and Iterative Sequences -/

section AdaptiveMethods

variable {n m : ℕ}

/-- Squared Euclidean norm $\sum_{i \in J} (F_i(x))^2$ of the block residual $F_J(x)$. -/
noncomputable def blockResidualNormSq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i ∈ J, (F x i) ^ 2

theorem blockResidualNormSq_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    blockResidualNormSq F J x = ∑ i ∈ J, (F x i) ^ 2 := by rfl

/-- `blockResidualNormSq` is unconditionally nonnegative. -/
theorem blockResidualNormSq_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ blockResidualNormSq F J x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `blockResidualNormSq F J x` equals `‖restrictVec (F x) J‖ ^ 2`. -/
theorem blockResidualNormSq_eq_norm_restrictVec_sq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    blockResidualNormSq F J x = ‖restrictVec (F x) J‖ ^ 2 := by
  rw [blockResidualNormSq_def, norm_restrictVec_sq]

/-- Weighted squared-residual-to-gradient-norm sum
$\sum_{i \in J} \omega_i \frac{(F_i(x))^2}{\|\nabla F_i(x)\|_2^2}$ approximating
$\langle d, x - x_* \rangle$ under linearization at $x$. -/
noncomputable def weightedBlockResidualTerm
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i ∈ J, ω i * ((F x i) ^ 2 / ‖compGrad F x i‖ ^ 2)

theorem weightedBlockResidualTerm_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedBlockResidualTerm F ω J x =
      ∑ i ∈ J, ω i * ((F x i) ^ 2 / ‖compGrad F x i‖ ^ 2) := by rfl

/-- When `0 ≤ ω i` for all `i ∈ J`, `weightedBlockResidualTerm F ω J x` is nonnegative. -/
theorem weightedBlockResidualTerm_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {ω : Fin m → ℝ} {J : Finset (Fin m)} (x : EuclideanSpace ℝ (Fin n))
    (hω : ∀ i ∈ J, 0 ≤ ω i) :
    0 ≤ weightedBlockResidualTerm F ω J x := by
  rw [weightedBlockResidualTerm_def]
  exact Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hω i hi) (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Under natural weights, when every `i ∈ J` has nonzero component gradient `compGrad F x i ≠ 0`,
`weightedBlockResidualTerm` simplifies to `blockResidualNormSq F J x / blockFrobNormSq F J x`. -/
theorem weightedBlockResidualTerm_naturalBlockWeights
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin n)} (hgrad : ∀ i ∈ J, compGrad F x i ≠ 0) :
    weightedBlockResidualTerm F (naturalBlockWeights F J x) J x =
      blockResidualNormSq F J x / blockFrobNormSq F J x := by
  rw [weightedBlockResidualTerm_def, blockResidualNormSq_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hni : ‖compGrad F x i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hgrad i hi))
  rw [naturalBlockWeights_def, div_mul_div_comm, mul_comm (‖compGrad F x i‖ ^ 2),
    mul_div_mul_right _ _ hni]

/-- General-weight adaptive step size `‖x - x_prev‖^2 * weightedBlockResidualTerm F ω J x / Δ`
for direction `d = avgBlockDir F ω J x` and Gram determinant `Δ = gramDet d (x - x_prev)`. -/
noncomputable def weightedAdaptiveAlpha
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x_prev x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖x - x_prev‖ ^ 2 * weightedBlockResidualTerm F ω J x) /
    gramDet (avgBlockDir F ω J x) (x - x_prev)

theorem weightedAdaptiveAlpha_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    weightedAdaptiveAlpha F ω J x_prev x =
      (‖x - x_prev‖ ^ 2 * weightedBlockResidualTerm F ω J x) /
        gramDet (avgBlockDir F ω J x) (x - x_prev) := by rfl

/-- General-weight adaptive momentum parameter
`⟪x - x_prev, d⟫ * weightedBlockResidualTerm F ω J x / Δ` for direction `d = avgBlockDir F ω J x`
and Gram determinant `Δ = gramDet d (x - x_prev)`. -/
noncomputable def weightedAdaptiveBeta
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x_prev x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⟪x - x_prev, avgBlockDir F ω J x⟫_ℝ * weightedBlockResidualTerm F ω J x) /
    gramDet (avgBlockDir F ω J x) (x - x_prev)

theorem weightedAdaptiveBeta_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    weightedAdaptiveBeta F ω J x_prev x =
      (⟪x - x_prev, avgBlockDir F ω J x⟫_ℝ * weightedBlockResidualTerm F ω J x) /
        gramDet (avgBlockDir F ω J x) (x - x_prev) := by rfl

/-- General-weight 1D fallback step size
`weightedBlockResidualTerm F ω J x / ‖avgBlockDir F ω J x‖^2`. -/
noncomputable def weightedFallbackAlpha
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  weightedBlockResidualTerm F ω J x / ‖avgBlockDir F ω J x‖ ^ 2

theorem weightedFallbackAlpha_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ω : Fin m → ℝ) (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedFallbackAlpha F ω J x =
      weightedBlockResidualTerm F ω J x / ‖avgBlockDir F ω J x‖ ^ 2 := by rfl

/-- Exact algebraic bridge between `blockGrad F J x` and `(restrictRows (jacobianMatrix F x) J)ᵀ`
applied to `restrictVec (F x) J`. -/
theorem blockGrad_eq_transpose_restrictRows_toEuclideanLin
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    blockGrad F J x =
      (restrictRows (jacobianMatrix F x) J)ᵀ.toEuclideanLin (restrictVec (F x) J) := by
  rw [transpose_restrictRows_toEuclideanLin_eq_sum, blockGrad_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [compGrad_def]

/-- Squared Euclidean norm of `blockGrad F J x` is bounded above by
`‖restrictRows (jacobianMatrix F x) J‖ ^ 2 * blockResidualNormSq F J x`. -/
theorem norm_blockGrad_sq_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖blockGrad F J x‖ ^ 2 ≤
      ‖restrictRows (jacobianMatrix F x) J‖ ^ 2 * blockResidualNormSq F J x := by
  rw [blockGrad_eq_transpose_restrictRows_toEuclideanLin,
    blockResidualNormSq_eq_norm_restrictVec_sq]
  exact norm_transpose_restrictRows_mul_sq_le (jacobianMatrix F x) J (restrictVec (F x) J)

/-- One-step momentum-free adaptive block update (ABNK2 / hybrid fallback):
$x - \frac{\|F_{\mathcal{J}(x)}(x)\|_2^2}{\|g\|_2^2} g$, where
$g = (F'_{\mathcal{J}(x)}(x))^\top F_{\mathcal{J}(x)}(x)$. -/
noncomputable def abnkStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let J := greedyBlock F θ x
  let g := blockGrad F J x
  x - (blockResidualNormSq F J x / ‖g‖ ^ 2) • g

theorem abnkStep_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    abnkStep F θ x =
      x - (blockResidualNormSq F (greedyBlock F θ x) x /
        ‖blockGrad F (greedyBlock F θ x) x‖ ^ 2) • blockGrad F (greedyBlock F θ x) x := by rfl

/-- At a root `F x = 0`, `abnkStep F θ x = x`. -/
@[simp]
theorem abnkStep_of_eq_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hFx : F x = 0) :
    abnkStep F θ x = x := by
  rw [abnkStep_def, blockResidualNormSq_def]
  simp [hFx]

/-- Gram determinant $\Delta(x_{\mathrm{prev}}, x) =
\|g\|_2^2 \|x - x_{\mathrm{prev}}\|_2^2 - \langle g, x - x_{\mathrm{prev}} \rangle^2$
for $g = (F'_{\mathcal{J}(x)}(x))^\top F_{\mathcal{J}(x)}(x)$. -/
noncomputable def abnkamDelta
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gramDet (blockGrad F (greedyBlock F θ x) x) (x - x_prev)

theorem abnkamDelta_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    abnkamDelta F θ x_prev x = gramDet (blockGrad F (greedyBlock F θ x) x) (x - x_prev) := by rfl

/-- `abnkamDelta` is unconditionally nonnegative. -/
theorem abnkamDelta_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ abnkamDelta F θ x_prev x :=
  gramDet_nonneg _ _

/-- At equal consecutive points `x_prev = x`, `abnkamDelta` vanishes. -/
@[simp]
theorem abnkamDelta_self
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    abnkamDelta F θ x x = 0 := by
  rw [abnkamDelta_def, gramDet_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    inner_zero_right, zero_pow two_ne_zero, sub_self]

/-- Adaptive momentum coefficient
$\beta = \langle x - x_{\mathrm{prev}}, g \rangle \|F_{\mathcal{J}(x)}(x)\|_2^2 / \Delta$. -/
noncomputable def abnkamBeta
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⟪x - x_prev, blockGrad F (greedyBlock F θ x) x⟫_ℝ *
    blockResidualNormSq F (greedyBlock F θ x) x) / abnkamDelta F θ x_prev x

theorem abnkamBeta_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    abnkamBeta F θ x_prev x =
      (⟪x - x_prev, blockGrad F (greedyBlock F θ x) x⟫_ℝ *
        blockResidualNormSq F (greedyBlock F θ x) x) / abnkamDelta F θ x_prev x := by rfl

/-- At equal consecutive points `x_prev = x`, `abnkamBeta` vanishes. -/
@[simp]
theorem abnkamBeta_self
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    abnkamBeta F θ x x = 0 := by
  rw [abnkamBeta_def, abnkamDelta_self, div_zero]

/-- Adaptive step size $\alpha =
\|x - x_{\mathrm{prev}}\|_2^2 \|F_{\mathcal{J}(x)}(x)\|_2^2
\|F'_{\mathcal{J}(x)}(x)\|_F^2 / \Delta$. -/
noncomputable def abnkamAlpha
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖x - x_prev‖ ^ 2 * blockResidualNormSq F (greedyBlock F θ x) x *
    blockFrobNormSq F (greedyBlock F θ x) x) / abnkamDelta F θ x_prev x

theorem abnkamAlpha_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    abnkamAlpha F θ x_prev x =
      (‖x - x_prev‖ ^ 2 * blockResidualNormSq F (greedyBlock F θ x) x *
        blockFrobNormSq F (greedyBlock F θ x) x) / abnkamDelta F θ x_prev x := by rfl

/-- Ideal adaptive momentum one-step update (ideal ABNKAm):
$x - \frac{\|x - x_{\mathrm{prev}}\|_2^2 \|F_{\mathcal{J}(x)}(x)\|_2^2}{\Delta} g +
\beta (x - x_{\mathrm{prev}})$. -/
noncomputable def abnkamIdealStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let J := greedyBlock F θ x
  let g := blockGrad F J x
  x - (‖x - x_prev‖ ^ 2 * blockResidualNormSq F J x / abnkamDelta F θ x_prev x) • g +
    abnkamBeta F θ x_prev x • (x - x_prev)

theorem abnkamIdealStep_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    abnkamIdealStep F θ x_prev x =
      x - (‖x - x_prev‖ ^ 2 * blockResidualNormSq F (greedyBlock F θ x) x /
        abnkamDelta F θ x_prev x) • blockGrad F (greedyBlock F θ x) x +
      abnkamBeta F θ x_prev x • (x - x_prev) := by rfl

private lemma blockFrobNormSq_pos_of_nonempty
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ i ∈ J, compGrad F x i ≠ 0) (hJ : J.Nonempty) :
    0 < blockFrobNormSq F J x := by
  obtain ⟨i₀, hi₀⟩ := hJ
  rw [blockFrobNormSq_def]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, hi₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hgrad i₀ hi₀))⟩

/-- Equivalence between `abnkamIdealStep` and the natural-weight ABNKm formula
`abnkmWeightedStep F (naturalBlockWeights F J x) J (abnkamAlpha ...) (abnkamBeta ...)`. -/
theorem abnkamIdealStep_eq_abnkmWeightedStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n))
    (hgrad : ∀ i ∈ greedyBlock F θ x, compGrad F x i ≠ 0)
    (hJ : (greedyBlock F θ x).Nonempty) :
    abnkamIdealStep F θ x_prev x =
      abnkmWeightedStep F (naturalBlockWeights F (greedyBlock F θ x) x)
        (greedyBlock F θ x) (abnkamAlpha F θ x_prev x) (abnkamBeta F θ x_prev x) x_prev x := by
  have hFrob_ne := (blockFrobNormSq_pos_of_nonempty hgrad hJ).ne'
  rw [abnkmWeightedStep_def, avgBlockDir_naturalBlockWeights F hgrad, smul_smul,
    abnkamAlpha_def, abnkamIdealStep_def]
  congr 3
  rcases eq_or_ne (abnkamDelta F θ x_prev x) 0 with hΔ0 | hΔ_ne
  · simp [hΔ0]
  · field_simp [hFrob_ne, hΔ_ne]

/-- Under natural weights on a nonempty greedy block `J = greedyBlock F θ x` with nonzero
component gradients, `(weightedAdaptiveAlpha, weightedAdaptiveBeta)` specializes to
`(abnkamAlpha, abnkamBeta)`. -/
theorem weightedAdaptive_naturalBlockWeights
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {θ : ℝ}
    (x_prev : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ i ∈ greedyBlock F θ x, compGrad F x i ≠ 0)
    (hJ : (greedyBlock F θ x).Nonempty) :
    let J := greedyBlock F θ x
    weightedAdaptiveAlpha F (naturalBlockWeights F J x) J x_prev x =
        abnkamAlpha F θ x_prev x ∧
      weightedAdaptiveBeta F (naturalBlockWeights F J x) J x_prev x =
        abnkamBeta F θ x_prev x := by
  dsimp only
  have hs_ne : blockFrobNormSq F (greedyBlock F θ x) x ≠ 0 :=
    (blockFrobNormSq_pos_of_nonempty hgrad hJ).ne'
  have hd := avgBlockDir_naturalBlockWeights F hgrad
  have hΔ : gramDet (avgBlockDir F (naturalBlockWeights F (greedyBlock F θ x) x)
        (greedyBlock F θ x) x) (x - x_prev) =
      (blockFrobNormSq F (greedyBlock F θ x) x)⁻¹ ^ 2 * abnkamDelta F θ x_prev x := by
    simp only [abnkamDelta_def, gramDet_def, hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  rw [weightedAdaptiveAlpha_def, weightedAdaptiveBeta_def, abnkamAlpha_def, abnkamBeta_def,
    weightedBlockResidualTerm_naturalBlockWeights hgrad, hΔ, hd, inner_smul_right]
  rcases eq_or_ne (abnkamDelta F θ x_prev x) 0 with hΔ0 | hΔ_ne
  · simp [hΔ0]
  · constructor <;> field_simp [hs_ne, hΔ_ne]

/-- Under natural weights on a nonempty greedy block `J = greedyBlock F θ x` with nonzero
component gradients, the momentum-free step with `weightedFallbackAlpha` coincides with
`abnkStep F θ x`. -/
theorem weightedFallbackStep_naturalBlockWeights
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {θ : ℝ}
    (x_prev : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ i ∈ greedyBlock F θ x, compGrad F x i ≠ 0)
    (hJ : (greedyBlock F θ x).Nonempty) :
    let J := greedyBlock F θ x
    abnkmWeightedStep F (naturalBlockWeights F J x) J
        (weightedFallbackAlpha F (naturalBlockWeights F J x) J x) 0 x_prev x =
      abnkStep F θ x := by
  dsimp only
  have hs_ne : blockFrobNormSq F (greedyBlock F θ x) x ≠ 0 :=
    (blockFrobNormSq_pos_of_nonempty hgrad hJ).ne'
  rw [abnkmWeightedStep_zero_beta, weightedFallbackAlpha_def,
    weightedBlockResidualTerm_naturalBlockWeights hgrad, avgBlockDir_naturalBlockWeights F hgrad,
    smul_smul, abnkStep_def]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 2
  rcases eq_or_ne (‖blockGrad F (greedyBlock F θ x) x‖ ^ 2) 0 with hg0 | hg_ne
  · rw [hg0, mul_zero, div_zero, zero_mul, div_zero]
  · field_simp [hs_ne, hg_ne]

/-- Constant-parameter natural-weight ABNKm one-step update:
$x - \frac{\alpha}{\|F'_{\mathcal{J}(x)}(x)\|_F^2} g + \beta (x - x_{\mathrm{prev}})$ for
$g = (F'_{\mathcal{J}(x)}(x))^\top F_{\mathcal{J}(x)}(x)$. -/
noncomputable def abnkmConstStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ α β : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (α / blockFrobNormSq F (greedyBlock F θ x) x) • blockGrad F (greedyBlock F θ x) x +
    β • (x - x_prev)

theorem abnkmConstStep_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ α β : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    abnkmConstStep F θ α β x_prev x =
      x - (α / blockFrobNormSq F (greedyBlock F θ x) x) • blockGrad F (greedyBlock F θ x) x +
        β • (x - x_prev) := by rfl

/-- Under natural weights, when every `i ∈ greedyBlock F θ x` has nonzero component gradient,
`abnkmConstStep` coincides with `abnkmWeightedStep` with constant parameters `α, β`. -/
theorem abnkmConstStep_eq_abnkmWeightedStep
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {θ : ℝ} (α β : ℝ) (x_prev : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ i ∈ greedyBlock F θ x, compGrad F x i ≠ 0) :
    abnkmConstStep F θ α β x_prev x =
      abnkmWeightedStep F (naturalBlockWeights F (greedyBlock F θ x) x)
        (greedyBlock F θ x) α β x_prev x := by
  rw [abnkmConstStep_def, abnkmWeightedStep_def, avgBlockDir_naturalBlockWeights F hgrad,
    smul_smul, div_eq_mul_inv]

/-- Activation condition for the safeguarded momentum branch:
$|\Delta| \ge \varepsilon$ and $\beta \in (0, \beta_{\max})$. -/
def isMomentumActive
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ε ≤ |abnkamDelta F θ x_prev x| ∧
    0 < abnkamBeta F θ x_prev x ∧ abnkamBeta F θ x_prev x < β_max

theorem isMomentumActive_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    isMomentumActive F θ ε β_max x_prev x ↔
      ε ≤ |abnkamDelta F θ x_prev x| ∧
        0 < abnkamBeta F θ x_prev x ∧ abnkamBeta F θ x_prev x < β_max := by rfl

/-- At equal consecutive points `x_prev = x`, `isMomentumActive` is false for any `ε, β_max`. -/
@[simp]
theorem not_isMomentumActive_self
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ¬ isMomentumActive F θ ε β_max x x :=
  fun h ↦ lt_irrefl 0 (abnkamBeta_self F θ x ▸ h.2.1)

/-- Active momentum implies strictly positive Gram determinant `0 < abnkamDelta`. -/
theorem abnkamDelta_pos_of_isMomentumActive
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {θ ε β_max : ℝ}
    {x_prev x : EuclideanSpace ℝ (Fin n)} (h : isMomentumActive F θ ε β_max x_prev x) :
    0 < abnkamDelta F θ x_prev x := by
  have hne : abnkamDelta F θ x_prev x ≠ 0 := fun h0 ↦ by
    have hβ := h.2.1; rw [abnkamBeta_def, h0, div_zero] at hβ; exact lt_irrefl 0 hβ
  rw [abnkamDelta_def] at hne ⊢
  exact gramDet_pos_of_ne_zero hne

/-- Hybrid safeguarded adaptive momentum step: selects `abnkamIdealStep` when `isMomentumActive`
holds and falls back to `abnkStep` otherwise. -/
noncomputable def abnkamHybridStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if isMomentumActive F θ ε β_max x_prev x then abnkamIdealStep F θ x_prev x
    else abnkStep F θ x

theorem abnkamHybridStep_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x_prev x : EuclideanSpace ℝ (Fin n)) :
    abnkamHybridStep F θ ε β_max x_prev x =
      @ite _ (isMomentumActive F θ ε β_max x_prev x) (Classical.propDecidable _)
        (abnkamIdealStep F θ x_prev x) (abnkStep F θ x) := by rfl

/-- When `isMomentumActive` holds, `abnkamHybridStep` equals `abnkamIdealStep`. -/
theorem abnkamHybridStep_of_pos
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {θ ε β_max : ℝ}
    {x_prev x : EuclideanSpace ℝ (Fin n)} (h : isMomentumActive F θ ε β_max x_prev x) :
    abnkamHybridStep F θ ε β_max x_prev x = abnkamIdealStep F θ x_prev x := by
  classical rw [abnkamHybridStep_def]; split_ifs; rfl

/-- When `isMomentumActive` fails, `abnkamHybridStep` equals `abnkStep`. -/
theorem abnkamHybridStep_of_neg
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {θ ε β_max : ℝ}
    {x_prev x : EuclideanSpace ℝ (Fin n)} (h : ¬ isMomentumActive F θ ε β_max x_prev x) :
    abnkamHybridStep F θ ε β_max x_prev x = abnkStep F θ x := by
  classical rw [abnkamHybridStep_def]; split_ifs; rfl

/-- Iterative sequence generated by the momentum-free ABNK scheme (`abnkStep`). -/
noncomputable def abnkSeq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => abnkStep F θ (abnkSeq F θ x₀ k)

@[simp]
theorem abnkSeq_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    abnkSeq F θ x₀ 0 = x₀ := by rfl

@[simp]
theorem abnkSeq_succ
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    abnkSeq F θ x₀ (k + 1) = abnkStep F θ (abnkSeq F θ x₀ k) := by rfl

private noncomputable def abnkamIdealPair
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := abnkamIdealPair F θ x₀ k
    (p.2, if k = 0 then abnkStep F θ p.2 else abnkamIdealStep F θ p.1 p.2)

/-- Iterative sequence generated by ideal ABNKAm: `x₀` at `k = 0`, 1D step `abnkStep F θ x₀` at
`k = 1`, and `abnkamIdealStep F θ x_k x_{k+1}` at `k + 2`. -/
noncomputable def abnkamIdealSeq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (abnkamIdealPair F θ x₀ k).2

@[simp]
theorem abnkamIdealSeq_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    abnkamIdealSeq F θ x₀ 0 = x₀ := by rfl

@[simp]
theorem abnkamIdealSeq_one
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    abnkamIdealSeq F θ x₀ 1 = abnkStep F θ x₀ := by rfl

@[simp]
theorem abnkamIdealSeq_add_two
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    abnkamIdealSeq F θ x₀ (k + 2) =
      abnkamIdealStep F θ (abnkamIdealSeq F θ x₀ k) (abnkamIdealSeq F θ x₀ (k + 1)) := by
  change (abnkamIdealPair F θ x₀ (k + 2)).2 = _
  simp only [abnkamIdealPair, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rfl

private noncomputable def abnkamHybridPair
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := abnkamHybridPair F θ ε β_max x₀ k
    (p.2, abnkamHybridStep F θ ε β_max p.1 p.2)

/-- Iterative sequence generated by hybrid safeguarded ABNKAm: `x₀` at `k = 0`, 1D step
`abnkStep F θ x₀` at `k = 1`, and `abnkamHybridStep F θ ε β_max x_k x_{k+1}` at `k + 2`. -/
noncomputable def abnkamHybridSeq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (abnkamHybridPair F θ ε β_max x₀ k).2

@[simp]
theorem abnkamHybridSeq_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    abnkamHybridSeq F θ ε β_max x₀ 0 = x₀ := by rfl

@[simp]
theorem abnkamHybridSeq_one
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    abnkamHybridSeq F θ ε β_max x₀ 1 = abnkStep F θ x₀ :=
  abnkamHybridStep_of_neg (not_isMomentumActive_self F θ ε β_max x₀)

@[simp]
theorem abnkamHybridSeq_add_two
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    abnkamHybridSeq F θ ε β_max x₀ (k + 2) =
      abnkamHybridStep F θ ε β_max (abnkamHybridSeq F θ ε β_max x₀ k)
        (abnkamHybridSeq F θ ε β_max x₀ (k + 1)) := by rfl

/-- Predicate recording whether step `k` of `abnkamHybridSeq` takes the 1D fallback branch. -/
def abnkamHybridIsFallback
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  ¬ isMomentumActive F θ ε β_max
    (abnkamHybridSeq F θ ε β_max x₀ (k - 1)) (abnkamHybridSeq F θ ε β_max x₀ k)

theorem abnkamHybridIsFallback_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε β_max : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    abnkamHybridIsFallback F θ ε β_max x₀ k ↔
      ¬ isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (k - 1)) (abnkamHybridSeq F θ ε β_max x₀ k) := by rfl

end AdaptiveMethods

/-! ### 3. Linearized Projection Equivalence, Computability, and Subspace Preservation -/

section LinearizationAndSubspace

variable {n m : ℕ}

/-- Linearization identity for the block gradient inner product: whenever `x_lin` solves the
linearized block equation `(fderiv ℝ F x (x - x_lin)) i = F x i` for all `i ∈ J`, we have
`⟪blockGrad F J x, x - x_lin⟫ = blockResidualNormSq F J x`. -/
theorem inner_blockGrad_eq_blockResidualNormSq_of_linearized
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : Finset (Fin m)} {x x_lin : EuclideanSpace ℝ (Fin n)}
    (hlin : ∀ i ∈ J, (fderiv ℝ F x (x - x_lin)) i = F x i) :
    ⟪blockGrad F J x, x - x_lin⟫_ℝ = blockResidualNormSq F J x := by
  rw [inner_blockGrad_eq, blockResidualNormSq_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hlin i hi, sq]

/-- Exact 1D projection equivalence: when `x_lin` solves the linearized block equation at `x`, the
step coefficient in `abnkStep` matches the 1D minimizer `⟪g, x - x_lin⟫ / ‖g‖^2` from
`isLeast_norm_sq_affine_one`. -/
theorem abnk_linearized_eq_optStepOne
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (θ : ℝ)
    {x x_lin : EuclideanSpace ℝ (Fin n)}
    (hlin : ∀ i ∈ greedyBlock F θ x, (fderiv ℝ F x (x - x_lin)) i = F x i) :
    abnkStep F θ x =
      x - (⟪blockGrad F (greedyBlock F θ x) x, x - x_lin⟫_ℝ /
        ‖blockGrad F (greedyBlock F θ x) x‖ ^ 2) • blockGrad F (greedyBlock F θ x) x := by
  rw [abnkStep_def, inner_blockGrad_eq_blockResidualNormSq_of_linearized hlin]

/-- Linearization identity for the weighted average block direction: whenever `x_lin` solves the
linearized block equation `(fderiv ℝ F x (x - x_lin)) i = F x i` for all `i ∈ J`, we have
`⟪avgBlockDir F ω J x, x - x_lin⟫ = weightedBlockResidualTerm F ω J x`. -/
theorem inner_avgBlockDir_eq_weightedBlockResidualTerm_of_linearized
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (ω : Fin m → ℝ) {J : Finset (Fin m)} {x x_lin : EuclideanSpace ℝ (Fin n)}
    (hlin : ∀ i ∈ J, (fderiv ℝ F x (x - x_lin)) i = F x i) :
    ⟪avgBlockDir F ω J x, x - x_lin⟫_ℝ = weightedBlockResidualTerm F ω J x := by
  rw [avgBlockDir_def, sum_inner, weightedBlockResidualTerm_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_smul_left, inner_compGrad_eq_fderiv, hlin i hi, starRingEnd_apply, star_trivial]
  ring

/-- Exact 1D projection equivalence for general weights: when `x_lin` solves the linearized block
equation `(fderiv ℝ F x (x - x_lin)) i = F x i` for all `i ∈ J`, `weightedFallbackAlpha` equals
the 1D projection step size `⟪avgBlockDir F ω J x, x - x_lin⟫ / ‖avgBlockDir F ω J x‖^2`. -/
theorem weightedFallback_eq_optStepOne
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (ω : Fin m → ℝ) {J : Finset (Fin m)} {x x_lin : EuclideanSpace ℝ (Fin n)}
    (hlin : ∀ i ∈ J, (fderiv ℝ F x (x - x_lin)) i = F x i) :
    weightedFallbackAlpha F ω J x =
      ⟪avgBlockDir F ω J x, x - x_lin⟫_ℝ / ‖avgBlockDir F ω J x‖ ^ 2 := by
  rw [weightedFallbackAlpha_def,
    inner_avgBlockDir_eq_weightedBlockResidualTerm_of_linearized ω hlin]

/-- Exact 2D projection equivalence for general weights: when `x_lin` solves the linearized block
equation `(fderiv ℝ F x (x - x_lin)) i = F x i` for all `i ∈ J` and `⟪x - x_prev, x - x_lin⟫ = 0`,
`(weightedAdaptiveAlpha, weightedAdaptiveBeta)` coincides with `(optStepAlpha, optStepBeta)` for
direction `avgBlockDir F ω J x` and momentum vector `x - x_prev`. -/
theorem weightedAdaptive_eq_optStep
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (ω : Fin m → ℝ) {J : Finset (Fin m)} {x_prev x x_lin : EuclideanSpace ℝ (Fin n)}
    (hlin : ∀ i ∈ J, (fderiv ℝ F x (x - x_lin)) i = F x i)
    (horth : ⟪x - x_prev, x - x_lin⟫_ℝ = 0) :
    let d := avgBlockDir F ω J x
    weightedAdaptiveAlpha F ω J x_prev x = optStepAlpha d (x - x_prev) x x_lin ∧
      weightedAdaptiveBeta F ω J x_prev x = optStepBeta d (x - x_prev) x x_lin := by
  dsimp only
  rw [weightedAdaptiveAlpha_def, weightedAdaptiveBeta_def, optStepAlpha_def, optStepBeta_def,
    inner_avgBlockDir_eq_weightedBlockResidualTerm_of_linearized ω hlin, horth]
  simp

/-- Exact 2D projection equivalence: when `x_lin` solves the linearized block equation at `x`,
`⟪x - x_prev, x - x_lin⟫ = 0`, and every component gradient on `J` is nonzero, the adaptive
parameters `(abnkamAlpha, abnkamBeta)` agree with `(optStepAlpha, optStepBeta)` applied to the
natural-weight direction `d = avgBlockDir F (naturalBlockWeights F J x) J x`. -/
theorem abnkam_linearized_eq_optStep
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (θ : ℝ)
    {x_prev x x_lin : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ i ∈ greedyBlock F θ x, compGrad F x i ≠ 0)
    (hJ : (greedyBlock F θ x).Nonempty)
    (hlin : ∀ i ∈ greedyBlock F θ x, (fderiv ℝ F x (x - x_lin)) i = F x i)
    (horth : ⟪x - x_prev, x - x_lin⟫_ℝ = 0) :
    let J := greedyBlock F θ x
    let d := avgBlockDir F (naturalBlockWeights F J x) J x
    abnkamAlpha F θ x_prev x = optStepAlpha d (x - x_prev) x x_lin ∧
      abnkamBeta F θ x_prev x = optStepBeta d (x - x_prev) x x_lin := by
  obtain ⟨hα, hβ⟩ := weightedAdaptive_naturalBlockWeights x_prev hgrad hJ
  obtain ⟨hα', hβ'⟩ :=
    weightedAdaptive_eq_optStep (naturalBlockWeights F (greedyBlock F θ x) x) hlin horth
  exact ⟨hα.symm.trans hα', hβ.symm.trans hβ'⟩

/-- **Computability corollary**: under `LocalTangentialCone` and `HasNearZero`, for any `θ ≤ 1`,
`x ∈ B_{δ₀}(x₀)` with `F x ≠ 0`, and any `x_prev`:
1. `blockGrad F (greedyBlock F θ x) x ≠ 0` and `‖blockGrad F (greedyBlock F θ x) x‖ ^ 2 ≠ 0`
   (so the fallback step `abnkStep` has a nonzero denominator).
2. `0 < blockFrobNormSq F (greedyBlock F θ x) x` (so `naturalBlockWeights` are valid convex
   weights in `[0, 1]` summing to `1`).
3. If `isMomentumActive F θ ε β_max x_prev x` holds, then `0 < abnkamDelta F θ x_prev x`
   (so the momentum step has a strictly positive denominator). -/
theorem abnkamHybridStep_computable
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε β_max : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η)
    (hz : HasNearZero F x₀ δ₀)
    (hθ : θ ≤ 1) {x_prev x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ δ₀) (hFx : F x ≠ 0) :
    blockGrad F (greedyBlock F θ x) x ≠ 0 ∧
      ‖blockGrad F (greedyBlock F θ x) x‖ ^ 2 ≠ 0 ∧
      0 < blockFrobNormSq F (greedyBlock F θ x) x ∧
      (isMomentumActive F θ ε β_max x_prev x → 0 < abnkamDelta F θ x_prev x) := by
  obtain ⟨hg_ne, hg_sq_ne⟩ := blockGrad_ne_zero_of_ne_zero h hz hθ hx hFx
  have hFrob := (blockFrobNormSq_pos_of_blockGrad_ne_zero hg_ne).1
  exact ⟨hg_ne, hg_sq_ne, hFrob, fun hact ↦ abnkamDelta_pos_of_isMomentumActive hact⟩

/-- If `ker F'(x_star) ≤ ker F'(x)`, then `blockGrad F J x ∈ (ker F'(x_star))ᗮ`. -/
theorem blockGrad_mem_orthogonal_ker_of_ker_subset
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (J : Finset (Fin m)) {x x_star : EuclideanSpace ℝ (Fin n)}
    (hker : LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤
      LinearMap.ker (fderiv ℝ F x).toLinearMap) :
    blockGrad F J x ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ :=
  Submodule.orthogonal_le hker (blockGrad_mem_orthogonal_ker F J x)

/-- Subspace preservation for `abnkStep`: if `x - x_* ∈ (ker F'(x_*))ᗮ` and
`ker F'(x_*) ≤ ker F'(x)`, then `abnkStep F θ x - x_* ∈ (ker F'(x_*))ᗮ`. -/
theorem abnkStep_sub_mem_orthogonal_ker
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (θ : ℝ)
    {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx : x - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ)
    (hker : LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤
      LinearMap.ker (fderiv ℝ F x).toLinearMap) :
    abnkStep F θ x - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
  set K := (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ
  have hrew : abnkStep F θ x - x_star = (x - x_star) -
      (blockResidualNormSq F (greedyBlock F θ x) x /
        ‖blockGrad F (greedyBlock F θ x) x‖ ^ 2) •
        blockGrad F (greedyBlock F θ x) x := by rw [abnkStep_def]; abel
  rw [hrew]
  exact K.sub_mem hx (K.smul_mem _ (blockGrad_mem_orthogonal_ker_of_ker_subset _ hker))

/-- Subspace preservation for `abnkamIdealStep`: if `x - x_* ∈ (ker F'(x_*))ᗮ`,
`x_prev - x_* ∈ (ker F'(x_*))ᗮ`, and `ker F'(x_*) ≤ ker F'(x)`, then
`abnkamIdealStep F θ x_prev x - x_* ∈ (ker F'(x_*))ᗮ`. -/
theorem abnkamIdealStep_sub_mem_orthogonal_ker
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (θ : ℝ)
    {x_prev x x_star : EuclideanSpace ℝ (Fin n)}
    (hxp : x_prev - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ)
    (hx : x - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ)
    (hker : LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤
      LinearMap.ker (fderiv ℝ F x).toLinearMap) :
    abnkamIdealStep F θ x_prev x - x_star ∈
      (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
  set K := (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ
  have hdiff_mem : x - x_prev ∈ K := by
    rw [show x - x_prev = (x - x_star) - (x_prev - x_star) by abel]
    exact K.sub_mem hx hxp
  have hrew : abnkamIdealStep F θ x_prev x - x_star = (x - x_star) -
      (‖x - x_prev‖ ^ 2 * blockResidualNormSq F (greedyBlock F θ x) x /
        abnkamDelta F θ x_prev x) • blockGrad F (greedyBlock F θ x) x +
      abnkamBeta F θ x_prev x • (x - x_prev) := by rw [abnkamIdealStep_def]; abel
  rw [hrew]
  exact K.add_mem (K.sub_mem hx (K.smul_mem _ (blockGrad_mem_orthogonal_ker_of_ker_subset _ hker)))
    (K.smul_mem _ hdiff_mem)

/-- Subspace preservation for `abnkamHybridStep`. -/
theorem abnkamHybridStep_sub_mem_orthogonal_ker
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (θ ε β_max : ℝ)
    {x_prev x x_star : EuclideanSpace ℝ (Fin n)}
    (hxp : x_prev - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ)
    (hx : x - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ)
    (hker : LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤
      LinearMap.ker (fderiv ℝ F x).toLinearMap) :
    abnkamHybridStep F θ ε β_max x_prev x - x_star ∈
      (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
  by_cases hact : isMomentumActive F θ ε β_max x_prev x
  · rw [abnkamHybridStep_of_pos hact]
    exact abnkamIdealStep_sub_mem_orthogonal_ker θ hxp hx hker
  · rw [abnkamHybridStep_of_neg hact]
    exact abnkStep_sub_mem_orthogonal_ker θ hx hker

/-- Any root `x ∈ B_{δ₀}(x₀)` satisfying `x - x_* ∈ (ker F'(x_*))ᗮ` coincides with `x_*`. -/
theorem eq_minNorm_of_apply_eq_zero_of_mem_orthogonal_ker
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {δ₀ η : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx_ball : x ∈ Metric.ball x₀ δ₀) (hxs_ball : x_star ∈ Metric.ball x₀ δ₀)
    (hFx : F x = 0) (hFxs : F x_star = 0)
    (horth : x - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) :
    x = x_star := by
  obtain ⟨hsub, heq⟩ := sub_mem_ker_and_ker_eq_of_eq h hx_ball hxs_ball (hFx.trans hFxs.symm)
  rw [heq] at hsub
  have hinner0 : ⟪x - x_star, x - x_star⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp horth _ hsub
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hinner0

end LinearizationAndSubspace

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
