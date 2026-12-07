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

public import Papers.arxiv_2610_24191.CaseStudy

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Tightness of the Sign-Invariant Fréchet Mean SDP: Claim III

This file proves Claim III of Section 5 (`CaseStudy.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms:

* **Claim III (`claimIII_sdpAligned_prob_gt`)**: SDP alignment high-noise threshold via
  Householder independence of sample mean and residuals, Gaussian Chernoff tails, and Gaussian
  spectral-norm concentration.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open Filter MeasureTheory ProbabilityTheory
open TauCeti.Probability (stdGaussianMatrix)
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

private lemma measurePreserving_singleGaussianSample (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    MeasurePreserving (fun g : Fin d → ℝ ↦ x + σ • WithLp.toLp 2 g)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let ν := multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  let γd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmap : γd.map (fun g : Fin d → ℝ ↦ x + σ • WithLp.toLp 2 g) = ν := by
    have h1 : γd.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
      map_pi_eq_stdGaussian
    have h2 : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ x + σ • z) = ν := by
      simpa [ν, multivariateGaussian_zero_one] using
        TauCeti.Probability.map_add_smul_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one x σ
    rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  exact ⟨by fun_prop, hmap⟩


private lemma continuous_withLp_reindex {d : ℕ} {ι : Type*} (f : Fin d → ι) :
    Continuous (fun u : ι → ℝ ↦ WithLp.toLp 2 (fun a : Fin d ↦ u (f a))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun a ↦ continuous_apply (f a))


private lemma one_le_dim_of_norm_eq_one' {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) : 1 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hd0 : d = 0 := by omega
  subst hd0
  have hx0 : x = 0 := Subsingleton.elim x 0
  rw [hx0, norm_zero] at hx
  norm_num at hx

private lemma log_two_gt_half' : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]


section ClaimIII

private lemma toEuclideanLin_apply' {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (a : Fin d) :
    (M.toEuclideanLin v).ofLp a = (M *ᵥ v.ofLp) a := rfl

private lemma dotProduct_signGramLaplacian_ge_of_sum_eq_zero {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin n))
    (hv_sum : ∑ i : Fin n, v.ofLp i = 0) (hv_norm : ‖v‖ = 1)
    {m : ℝ} (hm : ∀ i : Fin n, m ≤ ⟪x i - euclideanMean x, euclideanMean x⟫_ℝ) :
    (n : ℝ) * (‖euclideanMean x‖ ^ 2 + m) -
        ‖(Matrix.of fun a i ↦
          (x i - euclideanMean x).ofLp a).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      v.ofLp ⬝ᵥ (signGramLaplacian x *ᵥ v.ofLp) := by
  let μ := euclideanMean x
  let R : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun a i ↦ (x i - μ).ofLp a
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_x : ∑ j : Fin n, x j = (n : ℝ) • μ := by
    simp only [μ, euclideanMean_apply, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hv_sq : ∑ i : Fin n, v.ofLp i ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hv_norm
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hdiag : (n : ℝ) * (‖μ‖ ^ 2 + m) ≤
      v.ofLp ⬝ᵥ (Matrix.diagonal (signGramMatrix x *ᵥ fun _ ↦ 1) *ᵥ v.ofLp) := by
    have hterm : ∀ i : Fin n,
        (n : ℝ) * (‖μ‖ ^ 2 + m) * v.ofLp i ^ 2 ≤
          v.ofLp i * ((signGramMatrix x *ᵥ fun _ ↦ 1) i * v.ofLp i) := by
      intro i
      have hrow : (signGramMatrix x *ᵥ fun _ ↦ 1) i = (n : ℝ) * (‖μ‖ ^ 2 + ⟪x i - μ, μ⟫_ℝ) := by
        simp only [Matrix.mulVec, dotProduct, signGramMatrix_apply, mul_one]
        rw [← inner_sum, hsum_x, real_inner_smul_right]
        have hxi : x i = μ + (x i - μ) := by abel
        conv_lhs => rw [hxi]
        rw [inner_add_left, real_inner_self_eq_norm_sq]
      rw [hrow]
      have hnn : 0 ≤ (n : ℝ) * v.ofLp i ^ 2 := by positivity
      nlinarith [hm i]
    calc (n : ℝ) * (‖μ‖ ^ 2 + m)
        = ∑ i : Fin n, (n : ℝ) * (‖μ‖ ^ 2 + m) * v.ofLp i ^ 2 := by
          rw [← Finset.mul_sum, hv_sq, mul_one]
      _ ≤ ∑ i : Fin n, v.ofLp i * ((signGramMatrix x *ᵥ fun _ ↦ 1) i * v.ofLp i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = v.ofLp ⬝ᵥ (Matrix.diagonal (signGramMatrix x *ᵥ fun _ ↦ 1) *ᵥ v.ofLp) := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
  have hoff : v.ofLp ⬝ᵥ (signGramMatrix x *ᵥ v.ofLp) ≤
      ‖R.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    have hvec : ∑ i : Fin n, v.ofLp i • x i = R.toEuclideanLin.toContinuousLinearMap v := by
      ext a
      change (∑ i : Fin n, v.ofLp i • x i).ofLp a = (R *ᵥ v.ofLp) a
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        R, Matrix.of_apply]
      have hsub : ∀ i : Fin n,
          v.ofLp i * (x i).ofLp a = (x i - μ).ofLp a * v.ofLp i + v.ofLp i * μ.ofLp a :=
        fun i ↦ by simp only [PiLp.sub_apply]; ring
      simp_rw [hsub, Finset.sum_add_distrib, ← Finset.sum_mul, hv_sum, zero_mul, add_zero]
    have hnorm_eq : v.ofLp ⬝ᵥ (signGramMatrix x *ᵥ v.ofLp) =
        ‖R.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 := by
      rw [← hvec, ← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, signGramMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hnorm_eq]
    have hop := (R.toEuclideanLin.toContinuousLinearMap).le_opNorm v
    rw [hv_norm, mul_one] at hop
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [signGramLaplacian_def, Matrix.sub_mulVec, dotProduct_sub]
  linarith

private lemma isSDPAligned_of_mean_residual_lower {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {m : ℝ}
    (hm : ∀ i : Fin n, m ≤ ⟪x i - euclideanMean x, euclideanMean x⟫_ℝ)
    (h : 0 ≤ (n : ℝ) * (‖euclideanMean x‖ ^ 2 + m) -
      ‖(Matrix.of fun a i ↦
        (x i - euclideanMean x).ofLp a).toEuclideanLin.toContinuousLinearMap‖ ^ 2) :
    IsSDPAligned x := by
  rw [isSDPAligned_iff_forall_dotProduct_nonneg]
  intro w
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, w i
  let u : Fin n → ℝ := fun i ↦ w i - c
  have hu_sum : ∑ i : Fin n, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c]
    field_simp [hn0]; ring
  have hw_eq : w = u + c • (fun _ : Fin n ↦ (1 : ℝ)) := by ext i; simp [u]
  have hL1 : signGramLaplacian x *ᵥ (c • (fun _ : Fin n ↦ (1 : ℝ))) = 0 := by
    rw [Matrix.mulVec_smul, signGramLaplacian_mulVec_ones, smul_zero]
  have hcross : (c • (fun _ : Fin n ↦ (1 : ℝ))) ⬝ᵥ (signGramLaplacian x *ᵥ u) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_signGramLaplacian x).eq, hL1, zero_dotProduct]
  have hquad_eq : w ⬝ᵥ (signGramLaplacian x *ᵥ w) = u ⬝ᵥ (signGramLaplacian x *ᵥ u) := by
    rw [hw_eq, Matrix.mulVec_add, hL1, add_zero, add_dotProduct, hcross, add_zero]
  rw [hquad_eq]
  let uLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  rcases eq_or_ne uLp 0 with hu0 | hu0
  · have hu_zero : u = 0 := by
      ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hu0
    simp [hu_zero]
  · let v : EuclideanSpace ℝ (Fin n) := ‖uLp‖⁻¹ • uLp
    have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hu0
    have hnorm_ne : ‖uLp‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    have hv_sum : ∑ i : Fin n, v.ofLp i = 0 := by
      have h1 : (∑ i : Fin n, v.ofLp i) = ‖uLp‖⁻¹ * ∑ i : Fin n, u i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [v, uLp]
      rw [h1, hu_sum, mul_zero]
    have huv : u ⬝ᵥ (signGramLaplacian x *ᵥ u) =
        ‖uLp‖ ^ 2 * (v.ofLp ⬝ᵥ (signGramLaplacian x *ᵥ v.ofLp)) := by
      have hu_eq : u = ‖uLp‖ • v.ofLp := by
        ext i
        change u i = ‖uLp‖ * (‖uLp‖⁻¹ * u i)
        rw [← mul_assoc, mul_inv_cancel₀ hnorm_ne, one_mul]
      conv_lhs => rw [hu_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [huv]
    exact mul_nonneg (sq_nonneg _)
      (h.trans (dotProduct_signGramLaplacian_ge_of_sum_eq_zero hn x v hv_sum hv_norm hm))

/-- **Deterministic SDP alignment criterion** (`CaseStudy.tex:200-222`): for `n ≥ 1`, if
`0 ≤ n * (‖μ‖² + min_i ⟪r_i, μ⟫) - ‖R‖_{op}²`, then `x` is SDP aligned. -/
theorem isSDPAligned_of_mean_residual_opNorm {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (h : 0 ≤ (n : ℝ) * (‖euclideanMean x‖ ^ 2 +
        Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ ⟪x i - euclideanMean x, euclideanMean x⟫_ℝ)) -
      ‖(Matrix.of fun a i ↦
        (x i - euclideanMean x).ofLp a).toEuclideanLin.toContinuousLinearMap‖ ^ 2) :
    IsSDPAligned x :=
  isSDPAligned_of_mean_residual_lower hn x
    (fun i ↦ Finset.inf'_le (fun j ↦ ⟪x j - euclideanMean x, euclideanMean x⟫_ℝ)
      (Finset.mem_univ i)) h

private noncomputable def sampleFromMatrix (d n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (G : Matrix (Fin d) (Fin n) ℝ) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ x + σ • WithLp.toLp 2 (fun a : Fin d ↦ G a i)

private lemma measurePreserving_sampleFromMatrix (d n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    MeasurePreserving (sampleFromMatrix d n x σ)
      (stdGaussianMatrix d n) (gaussianSignSampleMeasure d n x σ) := by
  let γd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have h1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix d n
  let e : (Fin d × Fin n) ≃ (Σ _ : Fin n, Fin d) :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩
      invFun := fun s ↦ (s.2, s.1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h2a := measurePreserving_piCongrLeft (fun _ : Σ _ : Fin n, Fin d ↦ gaussianReal 0 1) e
  have h2b := TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin d) ↦ gaussianReal 0 1)
  have hsingle := measurePreserving_singleGaussianSample d x σ
  have hmap1 : Measure.map (fun z : Fin d → ℝ ↦ x + σ • WithLp.toLp 2 z) γd =
      multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := hsingle.map_eq
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ γd)
    (f := fun (_ : Fin n) (z : Fin d → ℝ) ↦ x + σ • WithLp.toLp 2 z)
    (fun _ ↦ hsingle.aemeasurable)
  simp_rw [hmap1, ← gaussianSignSampleMeasure_def] at hpi
  have h3 : MeasurePreserving
      (fun g : Fin n → Fin d → ℝ ↦ fun i ↦ x + σ • WithLp.toLp 2 (g i))
      (Measure.pi fun _ : Fin n ↦ γd) (gaussianSignSampleMeasure d n x σ) := ⟨by fun_prop, hpi⟩
  exact h3.comp (h2b.comp (h2a.comp h1))

private noncomputable def matrixSampleMean (d n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (G : Matrix (Fin d) (Fin n) ℝ) : EuclideanSpace ℝ (Fin d) :=
  x + (σ / (n : ℝ)) • WithLp.toLp 2 (fun a : Fin d ↦ ∑ i : Fin n, G a i)

private noncomputable def centerProjMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)

private lemma euclideanMean_sampleFromMatrix {d n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (G : Matrix (Fin d) (Fin n) ℝ) :
    euclideanMean (sampleFromMatrix d n x σ G) = matrixSampleMean d n x σ G := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext a
  simp only [euclideanMean_apply, sampleFromMatrix, matrixSampleMean, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  field_simp [hn0]

private lemma residualMatrix_sampleFromMatrix {d n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (G : Matrix (Fin d) (Fin n) ℝ) :
    (Matrix.of fun a i ↦
        (sampleFromMatrix d n x σ G i - euclideanMean (sampleFromMatrix d n x σ G)).ofLp a) =
      σ • (G * centerProjMatrix n) := by
  rw [euclideanMean_sampleFromMatrix hn]
  ext a i
  simp only [Matrix.of_apply, PiLp.sub_apply, sampleFromMatrix, matrixSampleMean, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.mul_apply,
    centerProjMatrix, Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_mul]
  ring

private lemma pi_gaussianReal_weighted_sum_ge_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real {u : ι → ℝ | ε ≤ ∑ p : ι, w p * u p} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ p : ι, w p ^ 2)) := by
  let γ := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hindep : iIndepFun (fun p (u : ι → ℝ) ↦ w p * u p) γ :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun p t ↦ w p * t)
      fun _ ↦ measurable_const.mul measurable_id
  have hlaw : ∀ p : ι, HasSubgaussianMGF (fun u : ι → ℝ ↦ w p * u p)
      (⟨w p ^ 2, sq_nonneg _⟩ * (1 : ℝ≥0)) γ := by
    intro p
    have hl : HasLaw (fun u : ι → ℝ ↦ u p) (gaussianReal 0 1) γ :=
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) p).hasLaw
    have hsg : HasSubgaussianMGF (fun u : ι → ℝ ↦ u p) 1 γ := by
      refine (HasSubgaussianMGF.id_map_iff hl.aemeasurable).mp ?_
      rw [hl.map_eq]
      exact ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
        fun t ↦ by simp [mgf_id_gaussianReal]⟩
    exact hsg.const_mul (w p)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep (s := Finset.univ)
    (fun p _ ↦ hlaw p) hε
  have hsum : ((∑ p ∈ Finset.univ, (⟨w p ^ 2, sq_nonneg _⟩ * (1 : ℝ≥0)) : ℝ≥0) : ℝ) =
      ∑ p : ι, w p ^ 2 := by
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by change w p ^ 2 * 1 = w p ^ 2; ring
  rwa [hsum] at htail

private lemma sampleMean_norm_lt_prob_le {d n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) {σ : ℝ} (hσ : σ ≠ 0) :
    (stdGaussianMatrix d n).real {G | ‖matrixSampleMean d n x σ G‖ < 1 / 2} ≤
      Real.exp (-(n : ℝ) / (8 * σ ^ 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let γ := Measure.pi fun _ : Fin d × Fin n ↦ gaussianReal 0 1
  let w : Fin d × Fin n → ℝ := fun p ↦ -(σ / (n : ℝ)) * x.ofLp p.1
  have hinner_eq : ∀ G : Matrix (Fin d) (Fin n) ℝ,
      1 - ⟪matrixSampleMean d n x σ G, x⟫_ℝ = ∑ p : Fin d × Fin n, w p * G p.1 p.2 := by
    intro G
    have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    rw [matrixSampleMean, inner_add_left, hxx, real_inner_smul_left,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Finset.mul_sum]
    rw [Fintype.sum_prod_type, sub_add_cancel_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [w]; ring
  have hsub : {G : Matrix (Fin d) (Fin n) ℝ | ‖matrixSampleMean d n x σ G‖ < 1 / 2} ⊆
      {G | (1 / 2 : ℝ) ≤ ∑ p : Fin d × Fin n, w p * G p.1 p.2} := by
    intro G hG
    dsimp only [Set.mem_ofPred_eq] at hG ⊢
    rw [← hinner_eq G]
    have hcs : ⟪matrixSampleMean d n x σ G, x⟫_ℝ ≤ ‖matrixSampleMean d n x σ G‖ * ‖x‖ :=
      real_inner_le_norm _ _
    rw [hx, mul_one] at hcs
    linarith
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix d n
  have hS : MeasurableSet {u : Fin d × Fin n → ℝ | (1 / 2 : ℝ) ≤ ∑ p : Fin d × Fin n, w p * u p} :=
    measurableSet_le measurable_const (by fun_prop)
  have hmap_eq : (stdGaussianMatrix d n).real
        {G | (1 / 2 : ℝ) ≤ ∑ p : Fin d × Fin n, w p * G p.1 p.2} =
      γ.real {u : Fin d × Fin n → ℝ | (1 / 2 : ℝ) ≤ ∑ p : Fin d × Fin n, w p * u p} := by
    rw [Measure.real, Measure.real, ← hmp.measure_preimage hS.nullMeasurableSet]; rfl
  have htail := pi_gaussianReal_weighted_sum_ge_le w (ε := (1 / 2 : ℝ)) (by norm_num)
  have hsum_w : ∑ p : Fin d × Fin n, w p ^ 2 = σ ^ 2 / (n : ℝ) := by
    have hnx : ∑ a : Fin d, x.ofLp a ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hx
      rw [EuclideanSpace.norm_sq_eq, one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rw [Fintype.sum_prod_type]
    calc ∑ a : Fin d, ∑ _i : Fin n, w (a, _i) ^ 2
        = ∑ a : Fin d, (n : ℝ) * ((-(σ / (n : ℝ)) * x.ofLp a) ^ 2) :=
          Finset.sum_congr rfl fun a _ ↦ by simp [w]
      _ = (n : ℝ) * (σ / (n : ℝ)) ^ 2 * ∑ a : Fin d, x.ofLp a ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = σ ^ 2 / (n : ℝ) := by rw [hnx, mul_one]; field_simp [hn0]
  have hexp_eq : -(1 / 2 : ℝ) ^ 2 / (2 * ∑ p : Fin d × Fin n, w p ^ 2) =
    -(n : ℝ) / (8 * σ ^ 2) := by
    rw [hsum_w]; field_simp [hσ, hn0]; ring
  rw [hexp_eq] at htail
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hmap_eq ▸ htail)

private noncomputable def householderFirstCol (k : ℕ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  let e₀ : Fin (k + 2) → ℝ := fun i ↦ if i = 0 then 1 else 0
  let q₀ : Fin (k + 2) → ℝ := fun _ ↦ 1 / √((k + 2 : ℕ) : ℝ)
  let u : Fin (k + 2) → ℝ := fun i ↦ e₀ i - q₀ i
  1 - (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u

private lemma householderFirstCol_symm (k : ℕ) :
    (householderFirstCol k)ᵀ = householderFirstCol k := by
  simp only [householderFirstCol, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec]

private lemma householderFirstCol_dot (k : ℕ) :
    let e₀ : Fin (k + 2) → ℝ := fun i ↦ if i = 0 then 1 else 0
    let q₀ : Fin (k + 2) → ℝ := fun _ ↦ 1 / √((k + 2 : ℕ) : ℝ)
    let u : Fin (k + 2) → ℝ := fun i ↦ e₀ i - q₀ i
    u ⬝ᵥ u = 2 * u 0 ∧ u ⬝ᵥ u ≠ 0 := by
  intro e₀ q₀ u
  let N : ℝ := ((k + 2 : ℕ) : ℝ)
  have hN1 : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
  have hNpos : 0 < N := by dsimp [N]; linarith
  have hsqrt1 : 1 < √N := (Real.lt_sqrt zero_le_one).mpr (by dsimp [N]; simpa using hN1)
  have hdot : u ⬝ᵥ u = 2 * u 0 := by
    have h1 : ∑ i : Fin (k + 2), e₀ i ^ 2 = 1 := by
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [e₀, hi])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]; simp [e₀]
    have h2 : ∑ i : Fin (k + 2), e₀ i * q₀ i = 1 / √N := by
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [e₀, hi])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]; simp [e₀, q₀, N]
    have h3 : ∑ i : Fin (k + 2), q₀ i ^ 2 = 1 := by
      simp only [q₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have hexp : u ⬝ᵥ u = (∑ i : Fin (k + 2), e₀ i ^ 2) -
        2 * (∑ i : Fin (k + 2), e₀ i * q₀ i) + ∑ i : Fin (k + 2), q₀ i ^ 2 := by
      simp only [dotProduct, u]
      have hterm : ∀ i : Fin (k + 2), (e₀ i - q₀ i) * (e₀ i - q₀ i) =
          e₀ i ^ 2 - 2 * (e₀ i * q₀ i) + q₀ i ^ 2 := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, h1, h2, h3, show u 0 = 1 - 1 / √N by simp [u, e₀, q₀, N]]; ring
  have hinv : 1 / √N < 1 := (div_lt_one (by linarith)).mpr hsqrt1
  have hu0 : u 0 = 1 - 1 / √N := by simp [u, e₀, q₀, N]
  exact ⟨hdot, by linarith⟩

private lemma householderFirstCol_orth (k : ℕ) :
    (householderFirstCol k)ᵀ * householderFirstCol k = 1 ∧
      householderFirstCol k * (householderFirstCol k)ᵀ = 1 := by
  have hsym := householderFirstCol_symm k
  let e₀ : Fin (k + 2) → ℝ := fun i ↦ if i = 0 then 1 else 0
  let q₀ : Fin (k + 2) → ℝ := fun _ ↦ 1 / √((k + 2 : ℕ) : ℝ)
  let u : Fin (k + 2) → ℝ := fun i ↦ e₀ i - q₀ i
  have hne := (householderFirstCol_dot k).2
  have hsq : householderFirstCol k * householderFirstCol k = 1 := by
    change (1 - (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u) *
      (1 - (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u) = 1
    have hvv : Matrix.vecMulVec u u * Matrix.vecMulVec u u =
        (u ⬝ᵥ u) • Matrix.vecMulVec u u := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct]
      calc ∑ r : Fin (k + 2), u i * u r * (u r * u j)
          = ∑ r : Fin (k + 2), u r * u r * (u i * u j) :=
            Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (∑ r : Fin (k + 2), u r * u r) * (u i * u j) := (Finset.sum_mul _ _ _).symm
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hvv]
    rw [show (2 / (u ⬝ᵥ u)) * ((2 / (u ⬝ᵥ u)) * (u ⬝ᵥ u)) = 2 * (2 / (u ⬝ᵥ u)) by field_simp [hne]]
    ext i j; simp [two_mul]; ring
  rw [hsym]; exact ⟨hsq, hsq⟩

private lemma householderFirstCol_col_zero (k : ℕ) (i : Fin (k + 2)) :
    householderFirstCol k i 0 = 1 / √((k + 2 : ℕ) : ℝ) := by
  let e₀ : Fin (k + 2) → ℝ := fun j ↦ if j = 0 then 1 else 0
  let q₀ : Fin (k + 2) → ℝ := fun _ ↦ 1 / √((k + 2 : ℕ) : ℝ)
  let u : Fin (k + 2) → ℝ := fun j ↦ e₀ j - q₀ j
  obtain ⟨hdot, hne⟩ := householderFirstCol_dot k
  change (1 - (2 / (u ⬝ᵥ u)) • Matrix.vecMulVec u u) i 0 = q₀ i
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  have h1 : (2 / (u ⬝ᵥ u)) * (u i * u 0) = u i := by
    have hdot' : u ⬝ᵥ u = 2 * u 0 := hdot
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hne (by change u ⬝ᵥ u = 0; rw [hdot', h0, mul_zero])
    rw [hdot']
    field_simp [hu0]
  rw [h1]
  change e₀ i - (e₀ i - q₀ i) = q₀ i
  ring

private lemma measurePreserving_splitCols_stdGaussianMatrix (d k : ℕ) :
    MeasurePreserving
      (fun p : Matrix (Fin 1) (Fin d) ℝ × Matrix (Fin (k + 1)) (Fin d) ℝ ↦
        Matrix.of fun a (j : Fin (k + 2)) ↦
          if _h : j.1 = 0 then p.1 0 a else p.2 ⟨j.1 - 1, by omega⟩ a)
      ((stdGaussianMatrix 1 d).prod (stdGaussianMatrix (k + 1) d))
      (stdGaussianMatrix d (k + 2)) := by
  let splitEquiv :
      Matrix (Fin (1 + (k + 1))) (Fin d) ℝ ≃ᵐ
        Matrix (Fin 1) (Fin d) ℝ × Matrix (Fin (k + 1)) (Fin d) ℝ :=
    { toFun := fun G ↦ (G.submatrix (Fin.castAdd (k + 1)) id, G.submatrix (Fin.natAdd 1) id)
      invFun := fun p ↦ Matrix.of fun i a ↦
        if h : i.1 = 0 then p.1 0 a else p.2 ⟨i.1 - 1, by omega⟩ a
      left_inv := fun G ↦ by
        ext i a
        simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
        rcases eq_or_ne i.1 0 with hi | hi
        · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by simp [hi])
        · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
      right_inv := fun ⟨M₁, M₂⟩ ↦ by
        refine Prod.ext ?_ ?_ <;> ext i a <;>
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
        · have hi0 : (Fin.castAdd (k + 1) i).1 = 0 := by fin_cases i; rfl
          simp only [hi0, ↓reduceDIte]; congr 1; exact Fin.ext (by fin_cases i; rfl)
        · have hin : (Fin.natAdd 1 i).1 ≠ 0 := by simp
          simp only [hin, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
      measurable_toFun := Measurable.prodMk
        (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
        (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
      measurable_invFun := Measurable.of_eval_matrix _ fun i a ↦ by
        change Measurable fun p : Matrix (Fin 1) (Fin d) ℝ × Matrix (Fin (k + 1)) (Fin d) ℝ ↦
          if h : i.1 = 0 then p.1 0 a else p.2 ⟨i.1 - 1, by omega⟩ a
        split_ifs
        · exact (Matrix.measurable_apply (i := (0 : Fin 1)) (j := a)).comp measurable_fst
        · exact (Matrix.measurable_apply (i := (⟨i.1 - 1, by omega⟩ : Fin (k + 1)))
            (j := a)).comp measurable_snd }
  have h1 : MeasurePreserving splitEquiv.symm
      ((stdGaussianMatrix 1 d).prod (stdGaussianMatrix (k + 1) d))
      (stdGaussianMatrix (1 + (k + 1)) d) :=
    (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 (k + 1) d).symm splitEquiv
  have h2 : MeasurePreserving Matrix.transpose
      (stdGaussianMatrix (1 + (k + 1)) d) (stdGaussianMatrix d (1 + (k + 1))) :=
    ⟨by fun_prop, TauCeti.Probability.map_transpose_stdGaussianMatrix (1 + (k + 1)) d⟩
  let e : Fin (1 + (k + 1)) ≃ Fin (k + 2) := finCongr (by omega)
  let P : Matrix (Fin (1 + (k + 1))) (Fin (k + 2)) ℝ := Matrix.of fun p q ↦ if e p = q then 1 else 0
  have hP : Pᵀ * P = 1 := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm q₁)]
    · simp
    · intro p _ hp
      simp [show e p ≠ q₁ from fun h ↦ hp (by rw [← h, Equiv.symm_apply_apply])]
    · intro h; exact absurd (Finset.mem_univ (e.symm q₁)) h
  have h3 := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := d) hP
  have hcomp := h3.comp (h2.comp h1)
  convert hcomp using 1
  funext ⟨M₁, M₂⟩
  ext a j
  simp only [Function.comp_apply, Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rcases eq_or_ne j.1 0 with hj0 | hj0
    · have hj : j = 0 := Fin.ext hj0
      simp [hj, splitEquiv, e]
    · have hj : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
      simp [hj, splitEquiv, e]
  · intro p _ hp
    simp [show e p ≠ j from fun h ↦ hp (by rw [← h, Equiv.symm_apply_apply])]
  · intro h; exact absurd (Finset.mem_univ (e.symm j)) h

private lemma pi_dirac_eq_dirac {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (f : ∀ i, α i) :
    Measure.pi (fun i ↦ Measure.dirac (f i)) = Measure.dirac f := by
  refine Measure.pi_eq fun s hs ↦ ?_
  classical
  rw [Measure.dirac_apply' f (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i, f i ∈ s i
  · have hmem : f ∈ Set.univ.pi s := fun i _ ↦ h i
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Measure.dirac_apply' (f i) (hs i), Set.indicator_of_mem (h i), Pi.one_apply]).symm
  · have hnot : f ∉ Set.univ.pi s := fun hm ↦ h fun i ↦ hm i (Set.mem_univ i)
    rw [Set.indicator_of_notMem hnot]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
      rw [Measure.dirac_apply' (f i₀) (hs i₀), Set.indicator_of_notMem hi₀])

private lemma measurable_sampleFromMatrix (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (i : Fin n) :
    Measurable (fun G : Matrix (Fin d) (Fin n) ℝ ↦ sampleFromMatrix d n x σ G i) := by
  unfold sampleFromMatrix
  have h1 : Measurable (fun (G : Matrix (Fin d) (Fin n) ℝ) (a : Fin d) ↦ G a i) :=
    Measurable.of_eval fun a ↦ (measurable_pi_apply i).comp (measurable_pi_apply a)
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp h1).const_smul
    σ).const_add x

private lemma measurable_matrixSampleMean (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measurable (matrixSampleMean d n x σ) := by
  unfold matrixSampleMean
  have h1 : Measurable (fun (G : Matrix (Fin d) (Fin n) ℝ) (a : Fin d) ↦ ∑ j : Fin n, G a j) :=
    Measurable.of_eval fun a ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).comp (measurable_pi_apply a)
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp h1).const_smul
    (σ / (n : ℝ))).const_add x

private lemma householderFirstCol_col_sum (d k : ℕ) (H : Matrix (Fin d) (Fin (k + 2)) ℝ)
    (a : Fin d) :
    (∑ j : Fin (k + 2), (H * (householderFirstCol k)ᵀ) a j) =
      H a 0 * √((k + 2 : ℕ) : ℝ) := by
  have hQTQ := (householderFirstCol_orth k).1
  have hNpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  calc ∑ j : Fin (k + 2), (H * (householderFirstCol k)ᵀ) a j
      = ∑ j : Fin (k + 2), ∑ r : Fin (k + 2), H a r * householderFirstCol k j r :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply]
    _ = ∑ r : Fin (k + 2), H a r * ∑ j : Fin (k + 2), householderFirstCol k j r := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ r : Fin (k + 2), H a r * (if r = 0 then √((k + 2 : ℕ) : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        have hq : ∑ j : Fin (k + 2), householderFirstCol k j r =
            √((k + 2 : ℕ) : ℝ) *
              ∑ j : Fin (k + 2), householderFirstCol k j r * householderFirstCol k j 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [householderFirstCol_col_zero k j]
            field_simp [Real.sqrt_ne_zero'.mpr hNpos]
        have horth : ∑ j : Fin (k + 2), householderFirstCol k j r * householderFirstCol k j 0 =
            if r = 0 then (1 : ℝ) else 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQTQ r) 0
        rw [hq, horth]
        split_ifs <;> ring
    _ = H a 0 * √((k + 2 : ℕ) : ℝ) := by
        rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr])
          (fun h ↦ absurd (Finset.mem_univ 0) h)]
        simp

private lemma residual_fiber_prob_le (d k : ℕ) {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (i : Fin (k + 2)) (v : EuclideanSpace ℝ (Fin d)) :
    (stdGaussianMatrix (k + 1) d).real
        {M₂ | ⟪σ • WithLp.toLp 2
            (fun a : Fin d ↦ ∑ j : Fin (k + 1), M₂ j a * householderFirstCol k i j.succ),
            v⟫_ℝ < -s * ‖v‖} ≤
      Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by
  let N : ℕ := k + 2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hQQT := (householderFirstCol_orth k).2
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [measureReal_empty, (Real.exp_pos _).le]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let γ₂ := Measure.pi fun _ : Fin (k + 1) × Fin d ↦ gaussianReal 0 1
    let w : Fin (k + 1) × Fin d → ℝ :=
      fun p ↦ -σ * householderFirstCol k i p.1.succ * v.ofLp p.2
    have hinner_eq : ∀ M₂ : Matrix (Fin (k + 1)) (Fin d) ℝ,
        -⟪σ • WithLp.toLp 2 (fun a : Fin d ↦
            ∑ j : Fin (k + 1), M₂ j a * householderFirstCol k i j.succ), v⟫_ℝ =
          ∑ p : Fin (k + 1) × Fin d, w p * M₂ p.1 p.2 := by
      intro M₂
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [w]; ring
    have hsub : {M₂ : Matrix (Fin (k + 1)) (Fin d) ℝ |
          ⟪σ • WithLp.toLp 2 (fun a : Fin d ↦
              ∑ j : Fin (k + 1), M₂ j a * householderFirstCol k i j.succ), v⟫_ℝ <
            -s * ‖v‖} ⊆
        {M₂ | s * ‖v‖ ≤ ∑ p : Fin (k + 1) × Fin d, w p * M₂ p.1 p.2} := by
      intro M₂ hM₂
      dsimp only [Set.mem_ofPred_eq] at hM₂ ⊢
      rw [← hinner_eq M₂]
      linarith
    have hmp2 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix (k + 1) d
    have hS_u : MeasurableSet {u : Fin (k + 1) × Fin d → ℝ |
        s * ‖v‖ ≤ ∑ p : Fin (k + 1) × Fin d, w p * u p} :=
      measurableSet_le measurable_const (by fun_prop)
    have hmap2 : (stdGaussianMatrix (k + 1) d).real
          {M₂ | s * ‖v‖ ≤ ∑ p : Fin (k + 1) × Fin d, w p * M₂ p.1 p.2} =
        γ₂.real {u | s * ‖v‖ ≤ ∑ p : Fin (k + 1) × Fin d, w p * u p} := by
      rw [Measure.real, Measure.real, ← hmp2.measure_preimage hS_u.nullMeasurableSet]; rfl
    have htail := pi_gaussianReal_weighted_sum_ge_le w
      (ε := s * ‖v‖) (mul_nonneg hs (norm_nonneg v))
    have hrow_Q : ∑ j : Fin (k + 1), householderFirstCol k i j.succ ^ 2 = 1 - 1 / (N : ℝ) := by
      have h1 : ∑ r : Fin N, householderFirstCol k i r ^ 2 = 1 := by
        simpa [Matrix.mul_apply, Matrix.one_apply, sq] using congrFun (congrFun hQQT i) i
      rw [Fin.sum_univ_succ] at h1
      have h0 : householderFirstCol k i 0 ^ 2 = 1 / (N : ℝ) := by
        rw [householderFirstCol_col_zero k i, div_pow, one_pow, Real.sq_sqrt hNpos.le]
      linarith
    have hrem_pos : 0 < 1 - 1 / (N : ℝ) := by
      have hinv : 1 / (N : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (by exact_mod_cast (by omega : 2 ≤ N))
      linarith
    have hrem_le : 1 - 1 / (N : ℝ) ≤ 1 := by
      have hinv : 0 ≤ 1 / (N : ℝ) := by positivity
      linarith
    have hsum_w : ∑ p : Fin (k + 1) × Fin d, w p ^ 2 =
        σ ^ 2 * (1 - 1 / (N : ℝ)) * ‖v‖ ^ 2 := by
      have hnv : ∑ a : Fin d, v.ofLp a ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [Fintype.sum_prod_type]
      calc ∑ j : Fin (k + 1), ∑ a : Fin d, w (j, a) ^ 2
          = ∑ j : Fin (k + 1),
              σ ^ 2 * householderFirstCol k i j.succ ^ 2 * ∑ a : Fin d, v.ofLp a ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp only [w]; ring
        _ = σ ^ 2 * (∑ j : Fin (k + 1), householderFirstCol k i j.succ ^ 2) * ‖v‖ ^ 2 := by
            rw [hnv, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = σ ^ 2 * (1 - 1 / (N : ℝ)) * ‖v‖ ^ 2 := by rw [hrow_Q]
    have hexp_le : -(s * ‖v‖) ^ 2 / (2 * ∑ p : Fin (k + 1) × Fin d, w p ^ 2) ≤
        -s ^ 2 / (2 * σ ^ 2) := by
      rw [hsum_w]
      have heq1 : -(s * ‖v‖) ^ 2 / (2 * (σ ^ 2 * (1 - 1 / (N : ℝ)) * ‖v‖ ^ 2)) =
          -(s ^ 2 / (2 * σ ^ 2 * (1 - 1 / (N : ℝ)))) := by
        field_simp [hv_pos.ne', hσ, hrem_pos.ne']
      have heq2 : -s ^ 2 / (2 * σ ^ 2) = -(s ^ 2 / (2 * σ ^ 2)) := by ring
      rw [heq1, heq2, neg_le_neg_iff]
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      have hden1 : 0 < 2 * σ ^ 2 * (1 - 1 / (N : ℝ)) := by positivity
      have hden_le : 2 * σ ^ 2 * (1 - 1 / (N : ℝ)) ≤ 2 * σ ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg s) hden1 hden_le
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((hmap2 ▸ htail).trans (Real.exp_le_exp.mpr hexp_le))

private lemma residual_inner_mean_lt_prob_le {d n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (stdGaussianMatrix d n).real
        {G | ∃ i : Fin n,
          ⟪sampleFromMatrix d n x σ G i - matrixSampleMean d n x σ G,
            matrixSampleMean d n x σ G⟫_ℝ < -s * ‖matrixSampleMean d n x σ G‖} ≤
      (n : ℝ) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by
  rcases n with _ | m
  · omega
  rcases m with _ | k
  · have hempty : {G : Matrix (Fin d) (Fin 1) ℝ | ∃ i : Fin 1,
        ⟪sampleFromMatrix d 1 x σ G i - matrixSampleMean d 1 x σ G,
          matrixSampleMean d 1 x σ G⟫_ℝ < -s * ‖matrixSampleMean d 1 x σ G‖} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro i
      rcases i with ⟨i, hi⟩
      have hi0 : (⟨i, hi⟩ : Fin 1) = 0 := Fin.ext (by omega)
      rw [hi0]
      have h0 : sampleFromMatrix d 1 x σ G 0 - matrixSampleMean d 1 x σ G = 0 := by
        ext a; simp [sampleFromMatrix, matrixSampleMean]
      rw [h0, inner_zero_left]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (norm_nonneg _)
    rw [hempty, measureReal_empty]; positivity
  · let N : ℕ := k + 2
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hsqrt_ne : √(N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hNpos
    let Q := householderFirstCol k
    obtain ⟨_, hQQT⟩ := householderFirstCol_orth k
    let P₁ := stdGaussianMatrix 1 d
    let P₂ := stdGaussianMatrix (k + 1) d
    let joinCols : Matrix (Fin 1) (Fin d) ℝ × Matrix (Fin (k + 1)) (Fin d) ℝ →
        Matrix (Fin d) (Fin N) ℝ :=
      fun p ↦ Matrix.of fun a (j : Fin N) ↦
        if h : j.1 = 0 then p.1 0 a else p.2 ⟨j.1 - 1, by omega⟩ a
    have hmp_Φ : MeasurePreserving
        (fun p ↦ joinCols p * Qᵀ) (P₁.prod P₂) (stdGaussianMatrix d N) :=
      (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix
        (by simpa [Matrix.transpose_transpose] using hQQT)).comp
        (measurePreserving_splitCols_stdGaussianMatrix d k)
    let Φ : Matrix (Fin 1) (Fin d) ℝ × Matrix (Fin (k + 1)) (Fin d) ℝ →
        Matrix (Fin d) (Fin N) ℝ := fun p ↦ joinCols p * Qᵀ
    let μ₁ : Matrix (Fin 1) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) :=
      fun M₁ ↦ x + (σ / √(N : ℝ)) • WithLp.toLp 2 (fun a : Fin d ↦ M₁ 0 a)
    let r₂ : Matrix (Fin (k + 1)) (Fin d) ℝ → Fin N → EuclideanSpace ℝ (Fin d) :=
      fun M₂ i ↦ σ • WithLp.toLp 2 (fun a : Fin d ↦ ∑ j : Fin (k + 1), M₂ j a * Q i j.succ)
    have hμ_eq : ∀ p : Matrix (Fin 1) (Fin d) ℝ × Matrix (Fin (k + 1)) (Fin d) ℝ,
        matrixSampleMean d N x σ (Φ p) = μ₁ p.1 := by
      intro ⟨M₁, M₂⟩; ext a
      simp only [matrixSampleMean, Φ, Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, μ₁]
      rw [householderFirstCol_col_sum d k (joinCols (M₁, M₂)) a]
      have hcol0 : joinCols (M₁, M₂) a 0 = M₁ 0 a := by simp [joinCols]
      rw [hcol0]
      congr 1
      calc (σ / (N : ℝ)) * (M₁ 0 a * √(N : ℝ))
          = (σ * √(N : ℝ) / (N : ℝ)) * M₁ 0 a := by ring
        _ = (σ / √(N : ℝ)) * M₁ 0 a := by
            congr 1
            rw [div_eq_div_iff hN_ne hsqrt_ne]
            calc σ * √(N : ℝ) * √(N : ℝ) = σ * (√(N : ℝ) ^ 2) := by ring
              _ = σ * (N : ℝ) := by rw [Real.sq_sqrt hNpos.le]
    have hr_eq : ∀ p : Matrix (Fin 1) (Fin d) ℝ × Matrix (Fin (k + 1)) (Fin d) ℝ, ∀ i : Fin N,
        sampleFromMatrix d N x σ (Φ p) i - matrixSampleMean d N x σ (Φ p) = r₂ p.2 i := by
      intro ⟨M₁, M₂⟩ i; ext a
      simp only [PiLp.sub_apply, sampleFromMatrix, matrixSampleMean, Φ, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, r₂]
      have hsum_col : (∑ j : Fin N, (joinCols (M₁, M₂) * Qᵀ) a j) = M₁ 0 a * √(N : ℝ) := by
        dsimp only [Q, N]
        rw [householderFirstCol_col_sum d k (joinCols (M₁, M₂)) a]
        simp [joinCols]
      have hrow : (joinCols (M₁, M₂) * Qᵀ) a i =
          M₁ 0 a * (1 / √(N : ℝ)) + ∑ j : Fin (k + 1), M₂ j a * Q i j.succ := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Fin.sum_univ_succ]
        congr 1
        dsimp only [Q, N, joinCols]; simp [householderFirstCol_col_zero k i]
      have hcancel : (σ / (N : ℝ)) * (M₁ 0 a * √(N : ℝ)) = σ * (M₁ 0 a * (1 / √(N : ℝ))) := by
        have hsq : √(N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
        field_simp [hN_ne, hsqrt_ne]
        rw [hsq]
        ring
      rw [hsum_col, hrow]
      linarith
    have hsingle_i : ∀ i : Fin N,
        (stdGaussianMatrix d N).real
          {G | ⟪sampleFromMatrix d N x σ G i - matrixSampleMean d N x σ G,
            matrixSampleMean d N x σ G⟫_ℝ < -s * ‖matrixSampleMean d N x σ G‖} ≤
        Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by
      intro i
      let S_G : Set (Matrix (Fin d) (Fin N) ℝ) :=
        {G | ⟪sampleFromMatrix d N x σ G i - matrixSampleMean d N x σ G,
          matrixSampleMean d N x σ G⟫_ℝ < -s * ‖matrixSampleMean d N x σ G‖}
      have hm_sample : Measurable (fun G : Matrix (Fin d) (Fin N) ℝ ↦
          sampleFromMatrix d N x σ G i) := measurable_sampleFromMatrix d N x σ i
      have hm_mean : Measurable (matrixSampleMean d N x σ) :=
        measurable_matrixSampleMean d N x σ
      have hS_G : MeasurableSet S_G :=
        measurableSet_lt
          (continuous_inner.measurable.comp ((hm_sample.sub hm_mean).prodMk hm_mean))
          (hm_mean.norm.const_mul (-s))
      let S_P : Set (Matrix (Fin 1) (Fin d) ℝ × Matrix (Fin (k + 1)) (Fin d) ℝ) :=
        {p | ⟪r₂ p.2 i, μ₁ p.1⟫_ℝ < -s * ‖μ₁ p.1‖}
      have hpre : Φ ⁻¹' S_G = S_P := by
        ext p
        rw [Set.mem_preimage]
        dsimp only [Set.mem_ofPred_eq, S_G, S_P]
        rw [hr_eq p i, hμ_eq p]
      have hS_P : MeasurableSet S_P := hpre ▸ hS_G.preimage hmp_Φ.measurable
      have hmap_eq : (stdGaussianMatrix d N).real S_G = (P₁.prod P₂).real S_P := by
        rw [Measure.real, Measure.real, ← hpre, hmp_Φ.measure_preimage hS_G.nullMeasurableSet]
      rw [hmap_eq]
      have hprod_le : (P₁.prod P₂) S_P ≤ ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * σ ^ 2))) := by
        rw [Measure.prod_apply hS_P]
        calc ∫⁻ M₁, P₂ (Prod.mk M₁ ⁻¹' S_P) ∂P₁
            ≤ ∫⁻ _M₁, ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * σ ^ 2))) ∂P₁ :=
              lintegral_mono fun M₁ ↦ (ENNReal.le_ofReal_iff_toReal_le
                (measure_ne_top P₂ _) (Real.exp_pos _).le).mpr
                (residual_fiber_prob_le d k hσ hs i (μ₁ M₁))
          _ = ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * σ ^ 2))) := by
              rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hprod_le
    have hunion : {G : Matrix (Fin d) (Fin N) ℝ | ∃ i : Fin N,
          ⟪sampleFromMatrix d N x σ G i - matrixSampleMean d N x σ G,
            matrixSampleMean d N x σ G⟫_ℝ < -s * ‖matrixSampleMean d N x σ G‖} =
        ⋃ i : Fin N, {G | ⟪sampleFromMatrix d N x σ G i - matrixSampleMean d N x σ G,
          matrixSampleMean d N x σ G⟫_ℝ < -s * ‖matrixSampleMean d N x σ G‖} := by
      ext G; simp
    rw [hunion]
    calc (stdGaussianMatrix d N).real (⋃ i : Fin N, _)
        ≤ ∑ i : Fin N, (stdGaussianMatrix d N).real
            {G | ⟪sampleFromMatrix d N x σ G i - matrixSampleMean d N x σ G,
              matrixSampleMean d N x σ G⟫_ℝ < -s * ‖matrixSampleMean d N x σ G‖} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin N, Real.exp (-s ^ 2 / (2 * σ ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hsingle_i i
      _ = ((N : ℕ) : ℝ) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by simp

private lemma opNorm_mul_centerProjMatrix_le {d n : ℕ} (hn : 1 ≤ n)
    (G : Matrix (Fin d) (Fin n) ℝ) :
    ‖(G * centerProjMatrix n).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hmul : ((G * centerProjMatrix n).toEuclideanLin.toContinuousLinearMap) v =
      G.toEuclideanLin.toContinuousLinearMap ((centerProjMatrix n).toEuclideanLin v) := by
    ext a
    change ((G * centerProjMatrix n) *ᵥ v.ofLp) a = (G *ᵥ ((centerProjMatrix n) *ᵥ v.ofLp)) a
    rw [Matrix.mulVec_mulVec]
  rw [hmul]
  have h1 := (G.toEuclideanLin.toContinuousLinearMap).le_opNorm
    ((centerProjMatrix n).toEuclideanLin v)
  have hP : ‖(centerProjMatrix n).toEuclideanLin v‖ ≤ ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let s : ℝ := ∑ j : Fin n, v.ofLp j
    have hterm : ∀ i : Fin n,
        ‖((centerProjMatrix n).toEuclideanLin v) i‖ ^ 2 =
          v.ofLp i ^ 2 - 2 * (n : ℝ)⁻¹ * s * v.ofLp i + ((n : ℝ)⁻¹ * s) ^ 2 := by
      intro i
      have hcoord : ((centerProjMatrix n).toEuclideanLin v).ofLp i = v.ofLp i - (n : ℝ)⁻¹ * s := by
        change ((centerProjMatrix n) *ᵥ v.ofLp) i = v.ofLp i - (n : ℝ)⁻¹ * s
        simp only [Matrix.mulVec, dotProduct, centerProjMatrix, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← Finset.mul_sum]
        simp [s]
      rw [Real.norm_eq_abs, sq_abs]
      change (((centerProjMatrix n).toEuclideanLin v).ofLp i) ^ 2 = _
      rw [hcoord]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsimp : (∑ i : Fin n, v.ofLp i ^ 2) - 2 * (n : ℝ)⁻¹ * s * s +
      (n : ℝ) * ((n : ℝ)⁻¹ * s) ^ 2 =
        (∑ i : Fin n, v.ofLp i ^ 2) - (n : ℝ)⁻¹ * s ^ 2 := by
      field_simp [hn0]; ring
    rw [hsimp]
    have hnn : 0 ≤ (n : ℝ)⁻¹ * s ^ 2 := by positivity
    have hnorm_v : ∑ i : Fin n, ‖v i‖ ^ 2 = ∑ i : Fin n, v.ofLp i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))

private lemma residualMatrix_opNorm_gt_prob_le {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) :
    (stdGaussianMatrix d n).real
        {G | 3 * |σ| * √(n : ℝ) <
          ‖(Matrix.of fun a i ↦ (sampleFromMatrix d n x σ G i -
            euclideanMean
              (sampleFromMatrix d n x σ G)).ofLp a).toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-(n : ℝ) / 2) := by
  have hn : 1 ≤ n := hd.trans hdn
  have hσabs : 0 < |σ| := abs_pos.mpr hσ
  have hsub : {G : Matrix (Fin d) (Fin n) ℝ | 3 * |σ| * √(n : ℝ) <
        ‖(Matrix.of fun a i ↦ (sampleFromMatrix d n x σ G i -
          euclideanMean
            (sampleFromMatrix d n x σ G)).ofLp a).toEuclideanLin.toContinuousLinearMap‖} ⊆
      {G | 3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖} := by
    intro G hG
    dsimp only [Set.mem_ofPred_eq] at hG ⊢
    rw [residualMatrix_sampleFromMatrix hn] at hG
    have hsmul : (σ • (G * centerProjMatrix n)).toEuclideanLin.toContinuousLinearMap =
        σ • (G * centerProjMatrix n).toEuclideanLin.toContinuousLinearMap := by
      ext v a
      change ((σ • (G * centerProjMatrix n)) *ᵥ v.ofLp) a =
        σ * ((G * centerProjMatrix n) *ᵥ v.ofLp) a
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_assoc]
    rw [hsmul, norm_smul, Real.norm_eq_abs] at hG
    have hle : |σ| * ‖(G * centerProjMatrix n).toEuclideanLin.toContinuousLinearMap‖ ≤
        |σ| * ‖G.toEuclideanLin.toContinuousLinearMap‖ :=
      mul_le_mul_of_nonneg_left (opNorm_mul_centerProjMatrix_le hn G) hσabs.le
    exact lt_of_mul_lt_mul_left (by linarith) hσabs.le
  let E := EuclideanSpace ℝ (Fin d × Fin n)
  let opNormFn : E → ℝ := fun u ↦
    ‖(Matrix.of fun a i ↦ u (a, i)).toEuclideanLin.toContinuousLinearMap‖
  have hop_lip : LipschitzWith 1 opNormFn := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    let A : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun a i ↦ u (a, i) - v (a, i)
    have hdiff : (Matrix.of fun a i ↦ u (a, i)).toEuclideanLin.toContinuousLinearMap -
        (Matrix.of fun a i ↦ v (a, i)).toEuclideanLin.toContinuousLinearMap =
        A.toEuclideanLin.toContinuousLinearMap := by
      ext w a
      rw [sub_apply]
      change ((Matrix.of fun a i ↦ u (a, i)) *ᵥ w.ofLp) a -
        ((Matrix.of fun a i ↦ v (a, i)) *ᵥ w.ofLp) a = (A *ᵥ w.ofLp) a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg dist_nonneg (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, dist_eq_norm,
      EuclideanSpace.norm_sq_eq]
    calc ∑ a : Fin d, ‖(A.toEuclideanLin w) a‖ ^ 2
        = ∑ a : Fin d, (∑ i : Fin n, (u (a, i) - v (a, i)) * w.ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change ‖(A *ᵥ w.ofLp) a‖ ^ 2 = _
          rw [Real.norm_eq_abs, sq_abs]
          simp [A, Matrix.mulVec, dotProduct]
      _ ≤ ∑ a : Fin d, (∑ i : Fin n, (u (a, i) - v (a, i)) ^ 2) * (∑ i : Fin n, w.ofLp i ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ a : Fin d, ∑ i : Fin n, (u (a, i) - v (a, i)) ^ 2) * (∑ i : Fin n, w.ofLp i ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ p : Fin d × Fin n, ‖(u - v) p‖ ^ 2) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          congr 1
          · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [Real.norm_eq_abs, sq_abs]; change (u (a, i) - v (a, i)) ^ 2 =
                ((u - v).ofLp (a, i)) ^ 2
              rw [PiLp.sub_apply]
          · exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix d n
  have hint_eq : ∫ u, opNormFn u ∂stdGaussian E =
      ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂stdGaussianMatrix d n := by
    rw [← hmp.map_eq, integral_map hmp.aemeasurable hop_lip.continuous.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
    have hG : (Matrix.of fun a i ↦ (WithLp.toLp 2 fun p : Fin d × Fin n ↦ G p.1 p.2) (a, i)) =
      G := by
      ext a i; rfl
    simp only [opNormFn, hG]
  have hint_le : ∫ u, opNormFn u ∂stdGaussian E ≤ 2 * √(n : ℝ) := by
    rw [hint_eq]
    have hgc := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
      (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
    simp_rw [Matrix.one_mul, Matrix.mul_one] at hgc
    simp only [Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin] at hgc
    have hone_d : ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      have hw : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w = w := by
        ext a; change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ w.ofLp) a = w.ofLp a; simp
      change ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w‖ ≤ 1 * ‖w‖
      rw [hw, one_mul]
    have hone_n : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      have hw : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin w = w := by
        ext a; change ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w.ofLp) a = w.ofLp a; simp
      change ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin w‖ ≤ 1 * ‖w‖
      rw [hw, one_mul]
    have hsqrt_le : √(d : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hdn)
    have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap‖ * √(n : ℝ) ≤
        1 * √(n : ℝ) := mul_le_mul_of_nonneg_right hone_d (Real.sqrt_nonneg _)
    have h2 : √(d : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤
        √(n : ℝ) * 1 := mul_le_mul hsqrt_le hone_n (norm_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hconc := ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    (E := E) hop_lip (Real.sqrt_nonneg n)
  rw [show -(√(n : ℝ)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -(n : ℝ) / 2 by
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num] at hconc
  have hsub_u : {G : Matrix (Fin d) (Fin n) ℝ |
        3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖} ⊆
      (fun G : Matrix (Fin d) (Fin n) ℝ ↦ WithLp.toLp 2 fun p : Fin d × Fin n ↦ G p.1 p.2) ⁻¹'
        {u : E | √(n : ℝ) ≤ opNormFn u - ∫ y, opNormFn y ∂stdGaussian E} := by
    intro G hG
    change 3 * √(n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖ at hG
    change √(n : ℝ) ≤ opNormFn (WithLp.toLp 2 fun p : Fin d × Fin n ↦ G p.1 p.2) -
      ∫ y, opNormFn y ∂stdGaussian E
    have hG_op : opNormFn (WithLp.toLp 2 fun p : Fin d × Fin n ↦ G p.1 p.2) =
        ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
      have hGeq : (Matrix.of fun a i ↦ (WithLp.toLp 2 fun p : Fin d × Fin n ↦ G p.1 p.2) (a, i)) =
          G := by ext a i; rfl
      simp only [opNormFn, hGeq]
    rw [hG_op]; linarith
  have hS_u : MeasurableSet {u : E | √(n : ℝ) ≤ opNormFn u - ∫ y, opNormFn y ∂stdGaussian E} :=
    (isClosed_le continuous_const (hop_lip.continuous.sub continuous_const)).measurableSet
  have hmap_u : (stdGaussianMatrix d n).real
        ((fun G : Matrix (Fin d) (Fin n) ℝ ↦ WithLp.toLp 2 fun p : Fin d × Fin n ↦ G p.1 p.2) ⁻¹'
          {u : E | √(n : ℝ) ≤ opNormFn u - ∫ y, opNormFn y ∂stdGaussian E}) =
      (stdGaussian E).real {u : E | √(n : ℝ) ≤ opNormFn u - ∫ y, opNormFn y ∂stdGaussian E} := by
    rw [Measure.real, hmp.measure_preimage hS_u.nullMeasurableSet]; rfl
  exact (measureReal_mono (hsub.trans hsub_u) (measure_ne_top _ _)).trans (hmap_u ▸ hconc)

/-- **Claim III** (`CaseStudy.tex:197-290`): when `1024 * log (n ^ 2 / ε) ≤ d ≤ n`, `ε ∈ (0, 1/2)`,
`‖x‖ = 1`, and `σ ^ 2 ≤ (1 / 256) / log (n ^ 2 / ε)`, the sample is SDP aligned with probability
strictly greater than `1 - ε`. -/
theorem claimIII_sdpAligned_prob_gt {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {d n : ℕ}
    (hd : 1024 * Real.log ((n : ℝ) ^ 2 / ε) ≤ (d : ℝ)) (hdn : d ≤ n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) {σ : ℝ}
    (hσ : σ ^ 2 ≤ (1 / 256 : ℝ) / Real.log ((n : ℝ) ^ 2 / ε)) :
    1 - ε < (gaussianSignSampleMeasure d n x σ).real {ω | IsSDPAligned ω} := by
  let μ := gaussianSignSampleMeasure d n x σ
  have hd1 : 1 ≤ d := one_le_dim_of_norm_eq_one' hx
  have hn1 : 1 ≤ n := hd1.trans hdn
  have hε0 : 0 < ε := hε.1
  have hε12 : ε < 1 / 2 := hε.2
  rcases eq_or_ne σ 0 with rfl | hσne
  · have hμ : μ = Measure.dirac (fun _ : Fin n ↦ x) := by
      simp only [μ, gaussianSignSampleMeasure_def, sq, mul_zero, zero_smul,
        TauCeti.Probability.multivariateGaussian_zero_right]
      exact pi_dirac_eq_dirac _
    have hal : IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) (fun _ : Fin n ↦ x) := by
      rw [isAlignedFamily_signGroup_iff]
      intro _ _; rw [real_inner_self_eq_norm_sq, hx, one_pow]; norm_num
    have hprob : μ.real {ω | IsSDPAligned ω} = 1 := by
      rw [hμ, Measure.real, Measure.dirac_apply' _ (measurableSet_isSDPAligned d n),
        Set.indicator_of_mem hal.isSDPAligned]
      simp
    linarith
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσne
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hratio : 2 < (n : ℝ) ^ 2 / ε := by
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]
      calc (2 : ℝ) = 1 / (1 / 2) := by norm_num
        _ < 1 / ε := div_lt_div_of_pos_left (by norm_num) hε0 hε12
        _ ≤ (n : ℝ) ^ 2 / ε := div_le_div_of_nonneg_right hn2 hε0.le
    have hL : (1 / 2 : ℝ) < Real.log ((n : ℝ) ^ 2 / ε) :=
      log_two_gt_half'.trans (Real.log_lt_log (by norm_num) hratio)
    have hLpos : 0 < Real.log ((n : ℝ) ^ 2 / ε) := by linarith
    have hn512 : (512 : ℝ) ≤ n := by
      calc (512 : ℝ) = 1024 * (1 / 2) := by norm_num
        _ ≤ 1024 * Real.log ((n : ℝ) ^ 2 / ε) := by linarith
        _ ≤ d := hd
        _ ≤ n := by exact_mod_cast hdn
    let B₁ : Set (Matrix (Fin d) (Fin n) ℝ) := {G | ‖matrixSampleMean d n x σ G‖ < 1 / 2}
    let B₂ : Set (Matrix (Fin d) (Fin n) ℝ) :=
      {G | ∃ i : Fin n,
        ⟪sampleFromMatrix d n x σ G i - matrixSampleMean d n x σ G,
          matrixSampleMean d n x σ G⟫_ℝ < -(1 / 4 : ℝ) * ‖matrixSampleMean d n x σ G‖}
    let B₃ : Set (Matrix (Fin d) (Fin n) ℝ) :=
      {G | 3 * |σ| * √(n : ℝ) <
        ‖(Matrix.of fun a i ↦ (sampleFromMatrix d n x σ G i -
          euclideanMean (sampleFromMatrix d n x σ G)).ofLp a).toEuclideanLin.toContinuousLinearMap‖}
    have hnot_sub : {G : Matrix (Fin d) (Fin n) ℝ |
          ¬ IsSDPAligned (sampleFromMatrix d n x σ G)} ⊆ B₁ ∪ B₂ ∪ B₃ := by
      intro G hG
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, B₁, B₂, B₃] at hnot
      push Not at hnot
      rcases hnot with ⟨⟨hμ_ge, hr_ge⟩, hR_le⟩
      have hμ_eq := euclideanMean_sampleFromMatrix hn1 x σ G
      have hquad_ge : (1 / 8 : ℝ) ≤
          ‖euclideanMean (sampleFromMatrix d n x σ G)‖ ^ 2 +
            -(1 / 4 : ℝ) * ‖euclideanMean (sampleFromMatrix d n x σ G)‖ := by
        rw [hμ_eq]; nlinarith
      have hσ_lt : σ ^ 2 < 1 / 128 := by
        calc σ ^ 2
            ≤ (1 / 256 : ℝ) / Real.log ((n : ℝ) ^ 2 / ε) := hσ
          _ < (1 / 256 : ℝ) / (1 / 2) :=
              div_lt_div_of_pos_left (by norm_num) (by norm_num) hL
          _ = 1 / 128 := by norm_num
      have hR_sq : ‖(Matrix.of fun a i ↦ (sampleFromMatrix d n x σ G i -
            euclideanMean (sampleFromMatrix d n x σ
              G)).ofLp a).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
          9 * σ ^ 2 * (n : ℝ) := by
        calc ‖(Matrix.of fun a i ↦ (sampleFromMatrix d n x σ G i -
              euclideanMean (sampleFromMatrix d n x σ
                G)).ofLp a).toEuclideanLin.toContinuousLinearMap‖ ^ 2
            ≤ (3 * |σ| * √(n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR_le 2
          _ = 9 * |σ| ^ 2 * (√(n : ℝ)) ^ 2 := by ring
          _ = 9 * σ ^ 2 * (n : ℝ) := by rw [sq_abs, Real.sq_sqrt hnpos.le]
      have hcond : 0 ≤ (n : ℝ) * (‖euclideanMean (sampleFromMatrix d n x σ G)‖ ^ 2 +
            -(1 / 4 : ℝ) * ‖euclideanMean (sampleFromMatrix d n x σ G)‖) -
          ‖(Matrix.of fun a i ↦ (sampleFromMatrix d n x σ G i -
            euclideanMean (sampleFromMatrix d n x σ
              G)).ofLp a).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
        nlinarith
      exact hG (isSDPAligned_of_mean_residual_lower hn1 (sampleFromMatrix d n x σ G)
        (fun i ↦ by rw [hμ_eq]; exact hr_ge i) hcond)
    have hB1 := sampleMean_norm_lt_prob_le hn1 x hx hσne
    have hB2 := residual_inner_mean_lt_prob_le hn1 x hσne (s := 1 / 4) (by norm_num)
    have hB3 := residualMatrix_opNorm_gt_prob_le hd1 hdn x hσne
    have hs2_ge : 256 * Real.log ((n : ℝ) ^ 2 / ε) ≤ 1 / σ ^ 2 := by
      rw [le_div_iff₀ hσ2]
      calc 256 * Real.log ((n : ℝ) ^ 2 / ε) * σ ^ 2
          ≤ 256 * Real.log ((n : ℝ) ^ 2 / ε) *
              ((1 / 256 : ℝ) / Real.log ((n : ℝ) ^ 2 / ε)) := by gcongr
        _ = 1 := by field_simp [hLpos.ne']
    have hexp_bound : Real.exp (-8 * Real.log ((n : ℝ) ^ 2 / ε)) = (ε / (n : ℝ) ^ 2) ^ 8 := by
      rw [show -8 * Real.log ((n : ℝ) ^ 2 / ε) =
        ((8 : ℕ) : ℝ) * (-Real.log ((n : ℝ) ^ 2 / ε)) by norm_num,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hB1_le : (stdGaussianMatrix d n).real B₁ ≤ (ε / (n : ℝ) ^ 2) ^ 8 := by
      refine hB1.trans (hexp_bound ▸ Real.exp_le_exp.mpr ?_)
      have h1 : 8 * Real.log ((n : ℝ) ^ 2 / ε) ≤ (n : ℝ) / (8 * σ ^ 2) := by
        calc 8 * Real.log ((n : ℝ) ^ 2 / ε)
            ≤ 64 * (256 * Real.log ((n : ℝ) ^ 2 / ε)) := by linarith
          _ ≤ 64 * (1 / σ ^ 2) := by gcongr
          _ = 512 / (8 * σ ^ 2) := by ring
          _ ≤ (n : ℝ) / (8 * σ ^ 2) := by gcongr
      rw [neg_div]
      linarith
    have hB2_le : (stdGaussianMatrix d n).real B₂ ≤ (n : ℝ) * (ε / (n : ℝ) ^ 2) ^ 8 := by
      refine hB2.trans (mul_le_mul_of_nonneg_left (hexp_bound ▸ Real.exp_le_exp.mpr ?_)
        hnpos.le)
      have h1 : 8 * Real.log ((n : ℝ) ^ 2 / ε) ≤ (1 / 4 : ℝ) ^ 2 / (2 * σ ^ 2) := by
        calc 8 * Real.log ((n : ℝ) ^ 2 / ε)
            = (1 / 32 : ℝ) * (256 * Real.log ((n : ℝ) ^ 2 / ε)) := by ring
          _ ≤ (1 / 32 : ℝ) * (1 / σ ^ 2) := by gcongr
          _ = (1 / 4 : ℝ) ^ 2 / (2 * σ ^ 2) := by ring
      rw [neg_div]
      linarith
    have hB3_le : (stdGaussianMatrix d n).real B₃ ≤ (ε / (n : ℝ) ^ 2) ^ 8 := by
      refine hB3.trans (hexp_bound ▸ Real.exp_le_exp.mpr ?_)
      have hdn_real : (d : ℝ) ≤ n := by exact_mod_cast hdn
      linarith
    have hnot_G : (stdGaussianMatrix d n).real
        {G | ¬ IsSDPAligned (sampleFromMatrix d n x σ G)} < ε := by
      calc (stdGaussianMatrix d n).real {G | ¬ IsSDPAligned (sampleFromMatrix d n x σ G)}
          ≤ (stdGaussianMatrix d n).real (B₁ ∪ B₂ ∪ B₃) :=
            measureReal_mono hnot_sub (measure_ne_top _ _)
        _ ≤ (stdGaussianMatrix d n).real (B₁ ∪ B₂) + (stdGaussianMatrix d n).real B₃ :=
            measureReal_union_le _ _
        _ ≤ ((stdGaussianMatrix d n).real B₁ + (stdGaussianMatrix d n).real B₂) +
              (stdGaussianMatrix d n).real B₃ := by gcongr; exact measureReal_union_le _ _
        _ ≤ (ε / (n : ℝ) ^ 2) ^ 8 + (n : ℝ) * (ε / (n : ℝ) ^ 2) ^ 8 + (ε / (n : ℝ) ^ 2) ^ 8 := by
            linarith
        _ ≤ (3 * (n : ℝ)) * (ε / (n : ℝ) ^ 2) ^ 8 := by
            have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            have hp_nn : 0 ≤ (ε / (n : ℝ) ^ 2) ^ 8 := by positivity
            nlinarith
        _ = 3 * ε ^ 7 / (n : ℝ) ^ 15 * ε := by field_simp [hnpos.ne']
        _ < 1 * ε := by
            refine mul_lt_mul_of_pos_right ?_ hε0
            have hn15 : (1 : ℝ) ≤ (n : ℝ) ^ 15 := one_le_pow₀ (by exact_mod_cast hn1)
            have hε7 : ε ^ 7 < 1 / 128 := by
              have hpow : ε ^ 7 < (1 / 2 : ℝ) ^ 7 :=
                pow_lt_pow_left₀ hε12 hε0.le (by norm_num)
              linarith
            calc 3 * ε ^ 7 / (n : ℝ) ^ 15
                ≤ 3 * ε ^ 7 / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hn15
              _ < 3 * (1 / 128) := by linarith
              _ < 1 := by norm_num
        _ = ε := one_mul ε
    have hmp := measurePreserving_sampleFromMatrix d n x σ
    have hnot_meas : MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin d) | ¬ IsSDPAligned ω} :=
      (measurableSet_isSDPAligned d n).compl
    have hnot_μ : μ.real {ω | ¬ IsSDPAligned ω} < ε := by
      have hpre_eq : μ {ω | ¬ IsSDPAligned ω} =
          (stdGaussianMatrix d n) {G | ¬ IsSDPAligned (sampleFromMatrix d n x σ G)} :=
        (hmp.measure_preimage hnot_meas.nullMeasurableSet).symm
      rw [Measure.real, hpre_eq]
      exact hnot_G
    have hcomp : μ.real {ω | IsSDPAligned ω} + μ.real {ω | ¬ IsSDPAligned ω} = 1 := by
      have hcompl : {ω : Fin n → EuclideanSpace ℝ (Fin d) | ¬ IsSDPAligned ω} =
          {ω : Fin n → EuclideanSpace ℝ (Fin d) | IsSDPAligned ω}ᶜ := rfl
      rw [hcompl, measureReal_add_measureReal_compl (measurableSet_isSDPAligned d n), probReal_univ]
    linarith

end ClaimIII

end Papers.arxiv_2610_24191
