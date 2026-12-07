module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kushal Raj Bhandari, Adarsh Singh, Jianxi
   Gao, Soham Dan, Vivek Gupta, "Improving Robustness of Tabular Retrieval via Representational
   Stability", arXiv:2604.24040 (v2), https://arxiv.org/abs/2604.24040v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24040.Defs
public import Papers.arxiv_2604_24040.CentroidTheory
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Residual Bottleneck Adapter and VICReg Transport Objective

This module formalizes the post-hoc adapter analysis and VICReg-inspired composite training
objective for *Improving Robustness of Tabular Retrieval via Representational Stability*
(`arXiv:2604.24040v2`) on `Papers.arxiv_2604_24040.Defs` and
`Papers.arxiv_2604_24040.CentroidTheory` under standard Lean axioms:

1. **GELU nonlinearity and residual bottleneck adapter** (`Paper/MainPaper/adapter.tex`,
   `Paper/Appendix/algorithm_and_implementation.tex`): sign preservation, `|gelu x| ≤ |x|`,
   derivative and continuity of `gelu`, zero-residual identity at `alpha = 0`, explicit weight-norm
   bounds (`norm_correction_le`, `norm_forward_sub_le`), continuity for `0 < lnEps`, unit-norm
   inference outputs, and centroid-ball preservation.
2. **VICReg-inspired composite transport loss** (`Paper/MainPaper/adapter.tex`,
   `Paper/Appendix/vicreg_loss.tex`, `Paper/Appendix/algorithm_and_implementation.tex`,
   `Paper/Appendix/detailed_recall_score.tex`): cosine similarity bounds, normalization
   invariance, and `InnerProductGeometry.angle` equivalence; `vicregIdLoss` bounds, unit-sphere
   identity, and left/right normalization invariance; `vicregInvLoss` parallel-axis identity and
   centroid optimality; `vicregVarLoss` collapse equality and collapse prevention; `vicregCovLoss`
   centering invariance and Cauchy–Schwarz bound; and `vicregTotalLoss` nonnegativity, zero
   characterization, and batch centroid optimality with normalized frozen embeddings.

## Main declarations

- **GELU & adapter** (`Papers.arxiv_2604_24040`): `gelu_zero`, `gelu_nonneg_of_nonneg`,
  `gelu_nonpos_of_nonpos`, `abs_gelu_le`, `hasDerivAt_gelu`, `continuous_gelu`,
  `ResidualBottleneckAdapter.forward_alpha_zero`, `ResidualBottleneckAdapter.norm_forward_sub_eq`,
  `ResidualBottleneckAdapter.norm_correction_le`, `ResidualBottleneckAdapter.norm_forward_sub_le`,
  `ResidualBottleneckAdapter.continuous_correction`, `ResidualBottleneckAdapter.continuous_forward`,
  `ResidualBottleneckAdapter.norm_infer_eq_one`,
  `ResidualBottleneckAdapter.infer_eq_zero_of_forward_eq_zero`,
  `ResidualBottleneckAdapter.norm_centroid_forward_sub_le`.
- **Cosine similarity & identity loss**: `cosineSimilarity_comm`, `abs_cosineSimilarity_le_one`,
  `cosineSimilarity_self`, `cosineSimilarity_eq_inner_of_norm_eq_one`,
  `cosineSimilarity_normalize_left`, `cosineSimilarity_normalize_right`,
  `cosineSimilarity_eq_cos_angle`, `vicregIdLoss_nonneg`, `vicregIdLoss_le_two`,
  `vicregIdLoss_unit_eq_half_mse`, `vicregIdLoss_unit_eq_zero_iff`,
  `vicregIdLoss_normalize_left`, `vicregIdLoss_normalize_right`.
- **Invariance, variance, covariance & total loss**: `vicregInvLoss_nonneg`,
  `vicregInvLoss_eq_zero_iff`, `vicregInvLoss_eq_centroid_add`, `vicregInvLoss_centroid_le`,
  `vicregVarLoss_nonneg`, `vicregVarLoss_le_sq`, `vicregVarLoss_of_forall_eq`,
  `vicregVarLoss_eq_zero_iff`, `exists_ne_of_vicregVarLoss_eq_zero`, `sampleCovariance_centerVec`,
  `vicregCovLoss_nonneg`, `vicregCovLoss_le_avg_prod_sampleVariance`, `vicregCovLoss_eq_zero_iff`,
  `vicregTotalLoss_nonneg`, `vicregTotalLoss_eq_zero_iff`, `vicregTotalLoss_batch_centroid_le`.

## Source correspondence

- Section 4 (`Paper/MainPaper/adapter.tex`) and Appendix G
  (`Paper/Appendix/algorithm_and_implementation.tex`, Table 6): GELU properties,
  `ResidualBottleneckAdapter` theorems, and batch objective optimality
  (`vicregTotalLoss_batch_centroid_le`, Steps 4–7).
- Appendix E (`Paper/Appendix/vicreg_loss.tex`, Table 5) and Appendix H
  (`Paper/Appendix/detailed_recall_score.tex` for `cosineSimilarity`): `cosineSimilarity_*`,
  `vicregIdLoss_*`, `vicregInvLoss_*`, `vicregVarLoss_*`, `exists_ne_of_vicregVarLoss_eq_zero`,
  `sampleCovariance_centerVec`, `vicregCovLoss_*`, `vicregTotalLoss_nonneg`,
  `vicregTotalLoss_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_24040

open scoped RealInnerProductSpace
open ProbabilityTheory

/-! ### Gaussian Error Linear Unit (GELU) and Residual Bottleneck Adapter -/

section GeluAndAdapter

@[simp, grind =]
lemma gelu_zero : gelu 0 = 0 := by simp [gelu_def]

/-- `gelu` preserves nonnegativity (`0 ≤ x → 0 ≤ gelu x`). -/
theorem gelu_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gelu x := by
  rw [gelu_def]; exact mul_nonneg hx (ProbabilityTheory.cdf_nonneg _ x)

/-- `gelu` preserves nonpositivity (`x ≤ 0 → gelu x ≤ 0`). -/
theorem gelu_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) : gelu x ≤ 0 := by
  rw [gelu_def]; exact mul_nonpos_of_nonpos_of_nonneg hx (ProbabilityTheory.cdf_nonneg _ x)

/-- Magnitude bound `|gelu x| ≤ |x|` for every `x : ℝ`. -/
theorem abs_gelu_le (x : ℝ) : |gelu x| ≤ |x| := by
  rw [gelu_def, abs_mul, abs_of_nonneg (ProbabilityTheory.cdf_nonneg _ x)]
  exact mul_le_of_le_one_right (abs_nonneg x) (ProbabilityTheory.cdf_le_one _ x)

/-- Exact derivative of `gelu` at `x`: `Φ(x) + x * φ(x)`. -/
theorem hasDerivAt_gelu (x : ℝ) :
    HasDerivAt gelu
      (1 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x +
        x * ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  rw [show gelu = fun t ↦ t * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t from
    funext gelu_def]
  exact (hasDerivAt_id x).mul (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)

/-- Continuity of `gelu` on `ℝ`. -/
theorem continuous_gelu : Continuous gelu :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gelu x).continuousAt

namespace ResidualBottleneckAdapter

variable {d r : ℕ} (A : ResidualBottleneckAdapter d r)

private lemma norm_toLp_two_le_sum_abs (w : Fin d → ℝ) :
    ‖WithLp.toLp 2 w‖ ≤ ∑ i : Fin d, |w i| := by
  rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs]
  exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
    abs_nonneg (w i))).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)))

/-- When the residual scale vanishes (`A.alpha = 0`), the adapter acts as the identity. -/
theorem forward_alpha_zero (hα : A.alpha = 0) (drop : Fin r → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    A.forward drop z = z := by rw [forward_def, hα, zero_smul, add_zero]

/-- Exact transport displacement norm `‖A.forward drop z - z‖ = |A.alpha| * ‖correction‖`. -/
theorem norm_forward_sub_eq (drop : Fin r → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖A.forward drop z - z‖ = |A.alpha| * ‖WithLp.toLp 2 (A.correction drop (WithLp.ofLp z))‖ := by
  rw [forward_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

/-- Explicit structural norm bound on `A.correction drop z` in terms of `upProj.bias`,
`upProj.weight`, `drop`, and post-layer-norm bottleneck activations. -/
theorem norm_correction_le (drop : Fin r → ℝ) (z : Fin d → ℝ) :
    ‖WithLp.toLp 2 (A.correction drop z)‖ ≤
      ‖WithLp.toLp 2 A.upProj.bias‖ +
        ∑ i : Fin d, ∑ j : Fin r,
          |A.upProj.weight i j| * |drop j| * |A.downProj.eval (A.ln.eval A.lnEps z) j| := by
  let hidden : Fin r → ℝ := fun j ↦
    drop j * NeuralNetwork.multidimAct gelu (A.downProj.eval (A.ln.eval A.lnEps z)) j
  have hcorr : WithLp.toLp 2 (A.correction drop z) =
      WithLp.toLp 2 A.upProj.bias + WithLp.toLp 2 (A.upProj.weight.mulVec hidden) := by
    rw [A.correction_def drop z, A.upProj.eval_def, add_comm]; rfl
  refine (hcorr ▸ norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_toLp_two_le_sum_abs _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Matrix.mulVec_apply, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  dsimp only [hidden]; rw [abs_mul, NeuralNetwork.multidimAct_apply]
  exact mul_le_mul_of_nonneg_left (abs_gelu_le _) (abs_nonneg _)

/-- Quantitative transport displacement bound in terms of `|A.alpha|` and the structural
weight-norm bound on `A.correction`. -/
theorem norm_forward_sub_le (drop : Fin r → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖A.forward drop z - z‖ ≤
      |A.alpha| *
        (‖WithLp.toLp 2 A.upProj.bias‖ +
          ∑ i : Fin d, ∑ j : Fin r,
            |A.upProj.weight i j| * |drop j| *
              |A.downProj.eval (A.ln.eval A.lnEps (WithLp.ofLp z)) j|) := by
  rw [A.norm_forward_sub_eq]
  exact mul_le_mul_of_nonneg_left (A.norm_correction_le drop (WithLp.ofLp z)) (abs_nonneg _)

/-- Continuity of the adapter correction on `Fin d → ℝ` whenever `0 < A.lnEps`. -/
theorem continuous_correction (hEps : 0 < A.lnEps) (drop : Fin r → ℝ) :
    Continuous (A.correction drop) := by
  rw [show A.correction drop = fun z ↦ A.upProj.eval fun j ↦
      drop j * NeuralNetwork.multidimAct gelu (A.downProj.eval (A.ln.eval A.lnEps z)) j from
    funext fun z ↦ A.correction_def drop z]
  have hact : Continuous (fun z : Fin d → ℝ ↦
      NeuralNetwork.multidimAct gelu (A.downProj.eval (A.ln.eval A.lnEps z))) :=
    (NeuralNetwork.continuous_multidimAct continuous_gelu).comp
      (A.downProj.continuous_eval.comp (A.ln.contDiff_eval hEps (r := 0)).continuous)
  exact A.upProj.continuous_eval.comp
    (continuous_pi fun j ↦ continuous_const.mul ((continuous_apply j).comp hact))

/-- Continuity of `A.forward drop` on `EuclideanSpace ℝ (Fin d)` whenever `0 < A.lnEps`. -/
theorem continuous_forward (hEps : 0 < A.lnEps) (drop : Fin r → ℝ) :
    Continuous (A.forward drop) := by
  rw [show A.forward drop = fun z ↦
      z + A.alpha • WithLp.toLp 2 (A.correction drop (WithLp.ofLp z)) from
    funext fun z ↦ A.forward_def drop z]
  have hcorr : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (A.correction drop (WithLp.ofLp z))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      ((A.continuous_correction hEps drop).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))
  exact continuous_id.add (hcorr.const_smul A.alpha)

/-- Every non-zero adapted embedding has unit `ℓ₂` norm after `infer` normalization. -/
theorem norm_infer_eq_one {z : EuclideanSpace ℝ (Fin d)} (hz : A.forward 1 z ≠ 0) :
    ‖A.infer z‖ = 1 := by rw [infer_def]; exact NormedSpace.norm_normalize hz

/-- At exact zero forward output, totalized `infer` returns `0`. -/
theorem infer_eq_zero_of_forward_eq_zero {z : EuclideanSpace ℝ (Fin d)}
    (hz : A.forward 1 z = 0) : A.infer z = 0 := by
  rw [infer_def, hz, NormedSpace.normalize_zero_eq_zero]

/-- Centroid-ball preservation: if the adapter maps every view `z s` (`s ∈ S`) within radius `ε` of
a target anchor `c`, then the centroid of the adapted views lies within `ε` of `c`. -/
theorem norm_centroid_forward_sub_le {Ser : Type*} {S : Finset Ser} (hS : S.Nonempty)
    (drop : Fin r → ℝ) (z : Ser → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : ∀ s ∈ S, ‖A.forward drop (z s) - c‖ ≤ ε) :
    ‖S.centroid ℝ (fun s ↦ A.forward drop (z s)) - c‖ ≤ ε := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hdiff : S.centroid ℝ (fun s ↦ A.forward drop (z s)) - c =
      (S.card : ℝ)⁻¹ • ∑ s ∈ S, (A.forward drop (z s) - c) := by
    rw [centroid_eq_inv_card_smul_sum hS, Finset.sum_sub_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hS_pos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc (S.card : ℝ)⁻¹ * ‖∑ s ∈ S, (A.forward drop (z s) - c)‖
      ≤ (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖A.forward drop (z s) - c‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le S _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (S.card : ℝ)⁻¹ * ∑ _s ∈ S, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hε) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ε := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]

end ResidualBottleneckAdapter

end GeluAndAdapter

/-! ### VICReg-Inspired Composite Transport Loss -/

section VicregLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetry of cosine similarity. -/
theorem cosineSimilarity_comm (u v : E) : cosineSimilarity u v = cosineSimilarity v u := by
  rw [cosineSimilarity_def, cosineSimilarity_def, real_inner_comm, mul_comm ‖u‖]

/-- Unconditional Cauchy–Schwarz bound `|cosineSimilarity u v| ≤ 1`. -/
theorem abs_cosineSimilarity_le_one (u v : E) : |cosineSimilarity u v| ≤ 1 := by
  rw [cosineSimilarity_def]
  set d : ℝ := ‖u‖ * ‖v‖
  rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg u) (norm_nonneg v)) with hd0 | hd
  · rw [show d = 0 from hd0.symm, div_zero, abs_zero]; exact zero_le_one
  · rw [abs_div, abs_of_pos hd, div_le_one hd]; exact abs_real_inner_le_norm u v

/-- Self-similarity equals `1` for every non-zero vector. -/
theorem cosineSimilarity_self {u : E} (hu : u ≠ 0) : cosineSimilarity u u = 1 := by
  rw [cosineSimilarity_def, real_inner_self_eq_norm_sq, sq]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hu))

/-- On unit vectors, cosine similarity equals the inner product. -/
theorem cosineSimilarity_eq_inner_of_norm_eq_one {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    cosineSimilarity u v = ⟪u, v⟫ := by rw [cosineSimilarity_def, hu, hv, mul_one, div_one]

/-- Positive scale invariance of cosine similarity in the left argument under
`NormedSpace.normalize`. -/
theorem cosineSimilarity_normalize_left (u v : E) :
    cosineSimilarity (NormedSpace.normalize u) v = cosineSimilarity u v := by
  by_cases hu : u = 0
  · simp [hu, cosineSimilarity_def]
  · rw [cosineSimilarity_def, cosineSimilarity_def, NormedSpace.norm_normalize hu, one_mul,
      NormedSpace.normalize, inner_smul_left, RCLike.conj_to_real]
    by_cases hv : v = 0
    · simp [hv]
    · field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]

/-- Positive scale invariance of cosine similarity in the right argument under
`NormedSpace.normalize`. -/
theorem cosineSimilarity_normalize_right (u v : E) :
    cosineSimilarity u (NormedSpace.normalize v) = cosineSimilarity u v := by
  rw [cosineSimilarity_comm, cosineSimilarity_normalize_left, cosineSimilarity_comm]

/-- Cosine similarity equals the cosine of `InnerProductGeometry.angle u v`. -/
theorem cosineSimilarity_eq_cos_angle (u v : E) :
    cosineSimilarity u v = Real.cos (InnerProductGeometry.angle u v) := by
  rw [cosineSimilarity_def, InnerProductGeometry.cos_angle]

/-- Unconditional lower bound `0 ≤ vicregIdLoss z e`. -/
theorem vicregIdLoss_nonneg {ι : Type*} [Fintype ι] (z e : ι → E) : 0 ≤ vicregIdLoss z e := by
  rw [vicregIdLoss_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  linarith [(abs_le.mp (abs_cosineSimilarity_le_one (z i) (e i))).2]

/-- Unconditional upper bound `vicregIdLoss z e ≤ 2`. -/
theorem vicregIdLoss_le_two {ι : Type*} [Fintype ι] (z e : ι → E) : vicregIdLoss z e ≤ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [vicregIdLoss_def]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [vicregIdLoss_def]
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (1 - cosineSimilarity (z i) (e i))
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            linarith [(abs_le.mp (abs_cosineSimilarity_le_one (z i) (e i))).1])
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]

/-- Exact quadratic representation of `vicregIdLoss` on unit vectors:
`vicregIdLoss z e = (2 * |ι|)⁻¹ * ∑ i, ‖z i - e i‖ ^ 2`. -/
theorem vicregIdLoss_unit_eq_half_mse {ι : Type*} [Fintype ι] {z e : ι → E}
    (hz : ∀ i, ‖z i‖ = 1) (he : ∀ i, ‖e i‖ = 1) :
    vicregIdLoss z e = (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ‖z i - e i‖ ^ 2 := by
  rw [vicregIdLoss_def]
  have hterm (i : ι) : 1 - cosineSimilarity (z i) (e i) = (2 : ℝ)⁻¹ * ‖z i - e i‖ ^ 2 := by
    rw [cosineSimilarity_eq_inner_of_norm_eq_one (hz i) (he i), norm_sub_sq_real, hz i, he i]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- On unit vectors with nonempty batch `ι`, `vicregIdLoss z e = 0 ↔ z = e`. -/
theorem vicregIdLoss_unit_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {z e : ι → E}
    (hz : ∀ i, ‖z i‖ = 1) (he : ∀ i, ‖e i‖ = 1) :
    vicregIdLoss z e = 0 ↔ z = e := by
  have hpos : 0 < 2 * (Fintype.card ι : ℝ) := mul_pos two_pos (Nat.cast_pos.mpr Fintype.card_pos)
  rw [vicregIdLoss_unit_eq_half_mse hz he, mul_eq_zero]
  simp only [inv_eq_zero, hpos.ne', false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by rw [h, sub_self, norm_zero, sq, mul_zero]⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))))

/-- Normalization invariance of `vicregIdLoss` in the left argument. -/
theorem vicregIdLoss_normalize_left {ι : Type*} [Fintype ι] (z e : ι → E) :
    vicregIdLoss (fun i ↦ NormedSpace.normalize (z i)) e = vicregIdLoss z e := by
  rw [vicregIdLoss_def, vicregIdLoss_def]; simp_rw [cosineSimilarity_normalize_left]

/-- Normalization invariance of `vicregIdLoss` in the right argument. -/
theorem vicregIdLoss_normalize_right {ι : Type*} [Fintype ι] (z e : ι → E) :
    vicregIdLoss z (fun i ↦ NormedSpace.normalize (e i)) = vicregIdLoss z e := by
  rw [vicregIdLoss_def, vicregIdLoss_def]; simp_rw [cosineSimilarity_normalize_right]

end VicregLoss

section VicregInvLoss

variable {E : Type*} [NormedAddCommGroup E]

/-- Nonnegativity of `vicregInvLoss`. -/
theorem vicregInvLoss_nonneg {TableT ι : Type*} (B : Finset TableT)
    (views : TableT → Finset ι) (z : ι → E) (c : TableT → E) :
    0 ≤ vicregInvLoss B views z c := by
  rw [vicregInvLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Zero characterization for `vicregInvLoss` when every table in `B` has a nonempty view set. -/
theorem vicregInvLoss_eq_zero_iff {TableT ι : Type*} {B : Finset TableT} (hB : B.Nonempty)
    {views : TableT → Finset ι} (hv : ∀ t ∈ B, (views t).Nonempty)
    (z : ι → E) (c : TableT → E) :
    vicregInvLoss B views z c = 0 ↔ ∀ t ∈ B, ∀ i ∈ views t, z i = c t := by
  have hB0 : (B.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hB.card_ne_zero)
  rw [vicregInvLoss_def, mul_eq_zero, or_iff_right hB0, Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h t ht i hi ↦ ?_, fun h t ht ↦ ?_⟩
  · have ht0 := h t ht
    rw [mul_eq_zero, or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr (hv t ht).card_ne_zero)),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at ht0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (ht0 i hi)))
  · rw [Finset.sum_eq_zero fun i hi ↦ by rw [h t ht i hi, sub_self, norm_zero, sq, mul_zero],
      mul_zero]

end VicregInvLoss

section VicregInvCentroid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parallel-axis batch excess identity for `vicregInvLoss`: evaluating `vicregInvLoss` at any
anchors `u t` equals the centroid-anchored invariance loss plus the mean squared distance from
`u t` to `(views t).centroid ℝ z`. -/
theorem vicregInvLoss_eq_centroid_add {TableT ι : Type*} (B : Finset TableT)
    {views : TableT → Finset ι} (hv : ∀ t ∈ B, (views t).Nonempty)
    (z : ι → E) (u : TableT → E) :
    vicregInvLoss B views z u =
      vicregInvLoss B views z (fun t ↦ (views t).centroid ℝ z) +
        (B.card : ℝ)⁻¹ * ∑ t ∈ B, ‖u t - (views t).centroid ℝ z‖ ^ 2 := by
  rw [vicregInvLoss_def, vicregInvLoss_def]
  have hterm (t : TableT) (ht : t ∈ B) :
      ((views t).card : ℝ)⁻¹ * ∑ i ∈ views t, ‖z i - u t‖ ^ 2 =
        ((views t).card : ℝ)⁻¹ * ∑ i ∈ views t, ‖z i - (views t).centroid ℝ z‖ ^ 2 +
          ‖u t - (views t).centroid ℝ z‖ ^ 2 := by
    have ht0 : ((views t).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hv t ht).card_ne_zero
    simp_rw [norm_sub_rev _ (u t)]
    rw [sum_norm_sub_sq_eq_centroid_add (hv t ht) z (u t), mul_add, ← mul_assoc,
      inv_mul_cancel₀ ht0, one_mul]
    simp_rw [norm_sub_rev _ (z _)]
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl hterm)

/-- Global centroid optimality for `vicregInvLoss`: the table view centroids
`t ↦ (views t).centroid ℝ z` globally minimize `vicregInvLoss B views z` over all anchors `u`. -/
theorem vicregInvLoss_centroid_le {TableT ι : Type*} (B : Finset TableT)
    {views : TableT → Finset ι} (hv : ∀ t ∈ B, (views t).Nonempty)
    (z : ι → E) (u : TableT → E) :
    vicregInvLoss B views z (fun t ↦ (views t).centroid ℝ z) ≤ vicregInvLoss B views z u := by
  rw [vicregInvLoss_eq_centroid_add B hv z u]; exact le_add_of_nonneg_right (by positivity)

end VicregInvCentroid

section VicregRegularizers

/-- Nonnegativity of `vicregVarLoss`. -/
theorem vicregVarLoss_nonneg {ι : Type*} [Fintype ι] {d : ℕ} (γ : ℝ)
    (z : ι → EuclideanSpace ℝ (Fin d)) : 0 ≤ vicregVarLoss γ z := by
  rw [vicregVarLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Upper bound `vicregVarLoss γ z ≤ γ ^ 2` whenever `0 ≤ γ`, attained upon complete batch
collapse. -/
theorem vicregVarLoss_le_sq {ι : Type*} [Fintype ι] {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (z : ι → EuclideanSpace ℝ (Fin d)) : vicregVarLoss γ z ≤ γ ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [vicregVarLoss_def, sq_nonneg]
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [vicregVarLoss_def]
    calc (d : ℝ)⁻¹ * ∑ j : Fin d, (max 0 (γ - ProbabilityTheory.sampleStdDev (fun i ↦ z i j))) ^ 2
        ≤ (d : ℝ)⁻¹ * ∑ _j : Fin d, γ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ sq_le_sq'
            (by linarith [le_max_left 0 (γ - ProbabilityTheory.sampleStdDev (fun i ↦ z i j))])
            (max_le hγ (sub_le_self γ (ProbabilityTheory.sampleStdDev_nonneg _))))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = γ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hd0, one_mul]

/-- Complete dimensional collapse witness: if all embeddings in the batch coincide
(`∀ i₁ i₂, z i₁ = z i₂`), then for `0 < d` and `0 ≤ γ`, `vicregVarLoss γ z = γ ^ 2`. -/
theorem vicregVarLoss_of_forall_eq {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d) {γ : ℝ}
    (hγ : 0 ≤ γ) {z : ι → EuclideanSpace ℝ (Fin d)} (hconst : ∀ i₁ i₂, z i₁ = z i₂) :
    vicregVarLoss γ z = γ ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [vicregVarLoss_def]
  have hterm (j : Fin d) :
      (max 0 (γ - ProbabilityTheory.sampleStdDev (fun i ↦ z i j))) ^ 2 = γ ^ 2 := by
    rw [(ProbabilityTheory.sampleStdDev_eq_zero_iff _).mpr fun i₁ i₂ ↦ by rw [hconst i₁ i₂],
      sub_zero, max_eq_right hγ]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hd0, one_mul]

/-- For positive embedding dimension `0 < d`, `vicregVarLoss γ z = 0` holds iff every coordinate's
batch standard deviation reaches at least `γ`. -/
theorem vicregVarLoss_eq_zero_iff {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d) (γ : ℝ)
    (z : ι → EuclideanSpace ℝ (Fin d)) :
    vicregVarLoss γ z = 0 ↔
      ∀ j : Fin d, γ ≤ ProbabilityTheory.sampleStdDev (fun i ↦ z i j) := by
  have hd0 : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  rw [vicregVarLoss_def, mul_eq_zero, or_iff_right hd0,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ by rw [sub_nonpos.mpr (h j) |> max_eq_left, sq, mul_zero]⟩
  have hmax0 : max 0 (γ - ProbabilityTheory.sampleStdDev (fun i ↦ z i j)) = 0 :=
    sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
  linarith [hmax0, le_max_right 0 (γ - ProbabilityTheory.sampleStdDev (fun i ↦ z i j))]

/-- Collapse-prevention theorem: if `0 < d`, `0 < γ`, and `vicregVarLoss γ z = 0`, then no feature
coordinate can be constant across the batch. -/
theorem exists_ne_of_vicregVarLoss_eq_zero {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d)
    {γ : ℝ} (hγ : 0 < γ) {z : ι → EuclideanSpace ℝ (Fin d)} (hloss : vicregVarLoss γ z = 0)
    (j : Fin d) : ∃ i₁ i₂ : ι, z i₁ j ≠ z i₂ j :=
  (ProbabilityTheory.sampleStdDev_pos_iff _).mp
    (lt_of_lt_of_le hγ ((vicregVarLoss_eq_zero_iff hd γ z).mp hloss j))

/-- Centering a vector does not alter empirical pairwise covariance:
`sampleCovariance (centerVec x) (centerVec y) = sampleCovariance x y`. -/
theorem sampleCovariance_centerVec {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ProbabilityTheory.sampleCovariance (ProbabilityTheory.centerVec x)
        (ProbabilityTheory.centerVec y) = ProbabilityTheory.sampleCovariance x y := by
  rw [ProbabilityTheory.sampleCovariance_def, ProbabilityTheory.sampleCovariance_eq_sum_centerVec]
  simp only [ProbabilityTheory.sampleMean_centerVec, sub_zero]

/-- Nonnegativity of `vicregCovLoss`. -/
theorem vicregCovLoss_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    (z : ι → EuclideanSpace ℝ (Fin d)) : 0 ≤ vicregCovLoss z := by
  rw [vicregCovLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- Cauchy–Schwarz upper bound: `vicregCovLoss z` is bounded by the average off-diagonal product
of coordinate variances. -/
theorem vicregCovLoss_le_avg_prod_sampleVariance {ι : Type*} [Fintype ι] {d : ℕ}
    (z : ι → EuclideanSpace ℝ (Fin d)) :
    vicregCovLoss z ≤
      ((d : ℝ) * ((d - 1 : ℕ) : ℝ))⁻¹ *
        ∑ p : Fin d, ∑ q : Fin d,
          if p = q then 0 else
            ProbabilityTheory.sampleVariance (fun i ↦ z i p) *
              ProbabilityTheory.sampleVariance (fun i ↦ z i q) := by
  rw [vicregCovLoss_def]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_)
    (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  split_ifs with hpq
  · exact le_rfl
  · have hcs := ProbabilityTheory.abs_sampleCovariance_le (fun i ↦ z i p) (fun i ↦ z i q)
    rw [← ProbabilityTheory.sampleStdDev_sq, ← ProbabilityTheory.sampleStdDev_sq, ← mul_pow,
      ← sq_abs (ProbabilityTheory.sampleCovariance _ _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-- For dimension `2 ≤ d`, `vicregCovLoss z = 0` holds iff all distinct feature coordinates are
empirically uncorrelated across the batch. -/
theorem vicregCovLoss_eq_zero_iff {ι : Type*} [Fintype ι] {d : ℕ} (hd : 2 ≤ d)
    (z : ι → EuclideanSpace ℝ (Fin d)) :
    vicregCovLoss z = 0 ↔
      ∀ p q : Fin d, p ≠ q →
        ProbabilityTheory.sampleCovariance (fun i ↦ z i p) (fun i ↦ z i q) = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : ((d : ℝ) * ((d - 1 : ℕ) : ℝ))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hd0 hd1)
  have hterm (p q : Fin d) :
      0 ≤ (if p = q then (0 : ℝ) else
        ProbabilityTheory.sampleCovariance (fun i ↦ z i p) (fun i ↦ z i q) ^ 2) := by
    split_ifs <;> positivity
  rw [vicregCovLoss_def, mul_eq_zero, or_iff_right hden,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hterm p q]
  refine ⟨fun h p q hpq ↦ ?_, fun h p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_⟩
  · have hp := h p (Finset.mem_univ p)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ hterm p q'] at hp
    have hq := hp q (Finset.mem_univ q); split_ifs at hq
    · contradiction
    · exact sq_eq_zero_iff.mp hq
  · split_ifs with hpq
    · rfl
    · rw [h p q hpq, zero_pow two_ne_zero]

/-- Nonnegativity of `vicregTotalLoss` under nonnegative loss weights. -/
theorem vicregTotalLoss_nonneg {TableT ι : Type*} [Fintype ι] {d : ℕ}
    {lamInv lamVar lamCov lamId : ℝ} (hInv : 0 ≤ lamInv) (hVar : 0 ≤ lamVar)
    (hCov : 0 ≤ lamCov) (hId : 0 ≤ lamId) (γ : ℝ) (B : Finset TableT)
    (views : TableT → Finset ι) (z e : ι → EuclideanSpace ℝ (Fin d))
    (c : TableT → EuclideanSpace ℝ (Fin d)) :
    0 ≤ vicregTotalLoss lamInv lamVar lamCov lamId γ B views z e c := by
  rw [vicregTotalLoss_def]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hInv (vicregInvLoss_nonneg _ _ _ _))
    (mul_nonneg hVar (vicregVarLoss_nonneg _ _))) (mul_nonneg hCov (vicregCovLoss_nonneg _)))
    (mul_nonneg hId (vicregIdLoss_nonneg _ _))

/-- Zero characterization of `vicregTotalLoss` under strictly positive weights, nonempty views,
and `2 ≤ d` on unit-normalized vectors: all views collapse to their table anchors, features stay
above threshold `γ` without dimensional collapse, distinct coordinates are uncorrelated, and
adapted embeddings match frozen embeddings `z = e`. -/
theorem vicregTotalLoss_eq_zero_iff {TableT ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (hd : 2 ≤ d) {lamInv lamVar lamCov lamId : ℝ} (hInv : 0 < lamInv) (hVar : 0 < lamVar)
    (hCov : 0 < lamCov) (hId : 0 < lamId) (γ : ℝ) {B : Finset TableT} (hB : B.Nonempty)
    {views : TableT → Finset ι} (hv : ∀ t ∈ B, (views t).Nonempty)
    {z e : ι → EuclideanSpace ℝ (Fin d)} (hz : ∀ i, ‖z i‖ = 1) (he : ∀ i, ‖e i‖ = 1)
    (c : TableT → EuclideanSpace ℝ (Fin d)) :
    vicregTotalLoss lamInv lamVar lamCov lamId γ B views z e c = 0 ↔
      (∀ t ∈ B, ∀ i ∈ views t, z i = c t) ∧
        (∀ j : Fin d, γ ≤ ProbabilityTheory.sampleStdDev (fun i ↦ z i j)) ∧
        (∀ p q : Fin d, p ≠ q →
          ProbabilityTheory.sampleCovariance (fun i ↦ z i p) (fun i ↦ z i q) = 0) ∧
        z = e := by
  have hd_pos : 0 < d := by omega
  have h1 := mul_nonneg hInv.le (vicregInvLoss_nonneg B views z c)
  have h2 := mul_nonneg hVar.le (vicregVarLoss_nonneg γ z)
  have h3 := mul_nonneg hCov.le (vicregCovLoss_nonneg z)
  have h4 := mul_nonneg hId.le (vicregIdLoss_nonneg z e)
  rw [vicregTotalLoss_def]
  constructor
  · intro h0
    exact ⟨(vicregInvLoss_eq_zero_iff hB hv z c).mp
        ((mul_eq_zero.mp (by linarith)).resolve_left hInv.ne'),
      (vicregVarLoss_eq_zero_iff hd_pos γ z).mp
        ((mul_eq_zero.mp (by linarith)).resolve_left hVar.ne'),
      (vicregCovLoss_eq_zero_iff hd z).mp
        ((mul_eq_zero.mp (by linarith)).resolve_left hCov.ne'),
      (vicregIdLoss_unit_eq_zero_iff hz he).mp
        ((mul_eq_zero.mp (by linarith)).resolve_left hId.ne')⟩
  · rintro ⟨hInv', hVar', hCov', rfl⟩
    rw [(vicregInvLoss_eq_zero_iff hB hv z c).mpr hInv',
      (vicregVarLoss_eq_zero_iff hd_pos γ z).mpr hVar',
      (vicregCovLoss_eq_zero_iff hd z).mpr hCov',
      (vicregIdLoss_unit_eq_zero_iff hz hz).mpr rfl]; ring

/-- Batch centroid optimality for `vicregTotalLoss`: normalizing original frozen embeddings via
`NormedSpace.normalize` preserves the composite loss while replacing arbitrary table anchors `u` by
the within-batch adapted centroids `t ↦ (views t).centroid ℝ z` minimizes `vicregTotalLoss` when
`0 ≤ lamInv` and every batch table has nonempty views. -/
theorem vicregTotalLoss_batch_centroid_le {TableT ι : Type*} [Fintype ι] {d : ℕ}
    {lamInv : ℝ} (hInv : 0 ≤ lamInv) (lamVar lamCov lamId γ : ℝ) (B : Finset TableT)
    {views : TableT → Finset ι} (hv : ∀ t ∈ B, (views t).Nonempty)
    (z e : ι → EuclideanSpace ℝ (Fin d)) (u : TableT → EuclideanSpace ℝ (Fin d)) :
    vicregTotalLoss lamInv lamVar lamCov lamId γ B views z
        (fun i ↦ NormedSpace.normalize (e i)) (fun t ↦ (views t).centroid ℝ z) ≤
      vicregTotalLoss lamInv lamVar lamCov lamId γ B views z e u := by
  rw [vicregTotalLoss_def, vicregTotalLoss_def, vicregIdLoss_normalize_right]
  have hinv := mul_le_mul_of_nonneg_left (vicregInvLoss_centroid_le B hv z u) hInv
  linarith

end VicregRegularizers

end Papers.arxiv_2604_24040
