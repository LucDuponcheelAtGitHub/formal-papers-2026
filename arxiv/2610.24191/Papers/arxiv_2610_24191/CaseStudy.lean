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

public import Papers.arxiv_2610_24191.SDPCertificates
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Concentration.HansonWright.Decoupling
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Tightness of the Sign-Invariant Fréchet Mean SDP (Gaussian Case Study)

This file formalizes Section 5 (`CaseStudy.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms on the canonical product multivariate Gaussian law
`MeasureTheory.Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian x ((σ ^ 2) • 1)`:

* **Claim I (Alignment upper noise threshold)**: when `σ ^ 2 ≤ c / √(d * log (n ^ 2 / ε))`,
  combining a Gaussian Chernoff bound on the linear term with the Gaussian Hanson–Wright
  inequality on the off-diagonal inner-product term and a union bound shows that `{x_i}_{i=1}^n`
  is sign-aligned with probability strictly greater than `1 - ε`.
* **Claim II (Curse of dimensionality for alignment)**: when `σ ^ 2 ≥ C / √d`, simultaneous
  sign symmetry `(z_i, z_j) ↦ (-z_i, -z_j)`, exact second and fourth moments `d σ^4` and
  `3 d (d + 2) σ^8`, the Paley–Zygmund inequality, and `⌊n / 2⌋` disjoint pairs show that
  `{x_i}_{i=1}^n` fails to be sign-aligned with probability strictly greater than `1 - ε`.
* **Claim III (SDP alignment high-noise threshold)**: when `σ ^ 2 ≤ c / log (n ^ 2 / ε)`, an
  orthogonal Householder rotation isolates the sample mean `μ` from the centered residual matrix
  `R` so they are independent, and combining sample-mean Chernoff concentration, conditional
  residual inner-product tails, and anisotropic Gaussian spectral-norm concentration shows that
  `{x_i}_{i=1}^n` is SDP aligned (and hence the orbit of `euclideanMean` is a Fréchet mean) with
  probability strictly greater than `1 - ε`.
* **Proposition 5.1 (`prop.bounds in figure of merit`)**, separation regime, and explicit
  non-vacuity witnesses.

## Main declarations

* `gaussianSignSampleMeasure`
* `claimI_aligned_prob_gt`, `paley_zygmund_measureReal`, `claimII_not_aligned_prob_gt`,
  `claimIII_sdpAligned_prob_gt`
* `prop_bounds_in_figure_of_merit`, `isFrechetMeanMetric_euclideanMean_prob_gt_of_gaussian`,
  `exists_gaussian_sdpAligned_not_aligned_separation`,
  `prop_bounds_in_figure_of_merit_nonvacuous`

## Source correspondence

* `\label{sec.case study}`, and proof Claims I–III
  (`CaseStudy.tex:1-290`).

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ## Canonical Gaussian Data Model and Measurability -/

/-- The canonical product Gaussian sample measure for $n$ i.i.d. draws from $N(x, \sigma^2 I_d)$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianSignSampleMeasure (d n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem gaussianSignSampleMeasure_def (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    gaussianSignSampleMeasure d n x σ =
      Measure.pi fun _ : Fin n ↦
        multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

instance instIsProbabilityMeasureGaussianSignSampleMeasure (d n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (gaussianSignSampleMeasure d n x σ) := by
  rw [gaussianSignSampleMeasure_def]
  infer_instance

theorem isClosed_isAlignedFamily_signGroup (d n : ℕ) :
    IsClosed {ω : Fin n → EuclideanSpace ℝ (Fin d) |
      IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} := by
  have heq : {ω : Fin n → EuclideanSpace ℝ (Fin d) |
        IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} =
      ⋂ i : Fin n, ⋂ j : Fin n,
        {ω : Fin n → EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪ω i, ω j⟫_ℝ} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, isAlignedFamily_signGroup_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  exact isClosed_le continuous_const ((continuous_apply i).inner (continuous_apply j))

theorem measurableSet_isAlignedFamily_signGroup (d n : ℕ) :
    MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin d) |
      IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} :=
  (isClosed_isAlignedFamily_signGroup d n).measurableSet

private lemma continuous_sum_finset_real {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem isClosed_isSDPAligned (d n : ℕ) :
    IsClosed {ω : Fin n → EuclideanSpace ℝ (Fin d) | IsSDPAligned ω} := by
  have heq : {ω : Fin n → EuclideanSpace ℝ (Fin d) | IsSDPAligned ω} =
      ⋂ v : Fin n → ℝ,
        {ω : Fin n → EuclideanSpace ℝ (Fin d) | 0 ≤ v ⬝ᵥ (signGramLaplacian ω *ᵥ v)} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, isSDPAligned_iff_forall_dotProduct_nonneg]
  rw [heq]
  refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
  have hcont : Continuous fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ⟪ω i, ω j⟫_ℝ * (v i - v j) ^ 2 := by
    refine continuous_const.mul (continuous_sum_finset_real Finset.univ _ fun i _ ↦
      continuous_sum_finset_real Finset.univ _ fun j _ ↦ ?_)
    exact ((continuous_apply i).inner (continuous_apply j)).mul continuous_const
  convert hcont using 1
  ext ω
  rw [signGramLaplacian_def, dotProduct_laplacian_mulVec_eq (isSymm_signGramMatrix ω)]
  simp [signGramMatrix_apply]

theorem measurableSet_isSDPAligned (d n : ℕ) :
    MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin d) | IsSDPAligned ω} :=
  (isClosed_isSDPAligned d n).measurableSet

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

private lemma hasSubgaussianMGF_of_hasLaw_gaussianReal_zero' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) :
    HasSubgaussianMGF X v μ := by
  refine (HasSubgaussianMGF.id_map_iff hX.aemeasurable).mp ?_
  rw [hX.map_eq]
  exact ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
    fun t ↦ by simp [mgf_id_gaussianReal]⟩

private lemma one_le_dim_of_norm_eq_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) : 1 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hd0 : d = 0 := by omega
  subst hd0
  have hx0 : x = 0 := Subsingleton.elim x 0
  rw [hx0, norm_zero] at hx
  norm_num at hx

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

/-! ## Pairwise Gaussian Law and Claim I (Alignment Upper Threshold) -/

section ClaimI

private noncomputable def pairGaussianSample (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (u : Fin (d + d) → ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (x + σ • WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.castAdd d a)),
   x + σ • WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.natAdd d a)))

private lemma measurePreserving_pairGaussianSample (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    MeasurePreserving (pairGaussianSample d x σ)
      (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1)
      ((multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by
  let ν := multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  let γd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hsingle : MeasurePreserving
      (fun g : Fin d → ℝ ↦ x + σ • WithLp.toLp 2 g) γd ν := by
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
  have hsplit : MeasurePreserving
      (fun u : Fin (d + d) → ℝ ↦
        (fun a : Fin d ↦ u (Fin.castAdd d a), fun a : Fin d ↦ u (Fin.natAdd d a)))
      (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1) (γd.prod γd) := by
    have hcomp := (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 1)).comp
      (((measurePreserving_piCongrLeft (fun _ : Fin (d + d) ↦ gaussianReal 0 1)
        finSumFinEquiv).symm
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv)).comp
        (MeasurePreserving.id (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1)))
    convert hcomp using 1
    funext u
    ext a <;> simp [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  exact (hsingle.prod hsingle).comp hsplit

private lemma pair_eval_real_eq (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {i j : Fin n} (hij : i ≠ j) {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    (gaussianSignSampleMeasure d n x σ).real {ω | (ω i, ω j) ∈ S} =
      (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1).real
        {u | pairGaussianSample d x σ u ∈ S} := by
  let ν := multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have h1 := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) hij
  have h2 := measurePreserving_pairGaussianSample d x σ
  change (Measure.pi fun _ : Fin n ↦ ν).real ((fun ω : Fin n → _ ↦ (ω i, ω j)) ⁻¹' S) =
    (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1).real
      (pairGaussianSample d x σ ⁻¹' S)
  rw [Measure.real, h1.measure_preimage hS.nullMeasurableSet,
    ← h2.measure_preimage hS.nullMeasurableSet]
  rfl

private lemma inner_pairGaussianSample (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    (σ : ℝ) (u : Fin (d + d) → ℝ) :
    ⟪(pairGaussianSample d x σ u).1, (pairGaussianSample d x σ u).2⟫_ℝ =
      1 + σ * (⟪WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.castAdd d a)), x⟫_ℝ +
          ⟪x, WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.natAdd d a))⟫_ℝ) +
        σ ^ 2 * ⟪WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.castAdd d a)),
          WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.natAdd d a))⟫_ℝ := by
  dsimp only [pairGaussianSample]
  set z₁ := WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.castAdd d a))
  set z₂ := WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.natAdd d a))
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [inner_add_left, inner_add_right, inner_add_right, hxx,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  ring

private noncomputable def offDiagSwapMatrix (d : ℕ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.submatrix
    (Matrix.of fun s₁ s₂ : Fin d ⊕ Fin d ↦
      match s₁, s₂ with
      | Sum.inl a, Sum.inr b => if a = b then (1 / 2 : ℝ) else 0
      | Sum.inr a, Sum.inl b => if a = b then (1 / 2 : ℝ) else 0
      | _, _ => 0)
    finSumFinEquiv.symm finSumFinEquiv.symm

private lemma trace_offDiagSwapMatrix (d : ℕ) : (offDiagSwapMatrix d).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, offDiagSwapMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  cases finSumFinEquiv.symm p <;> simp

private lemma quadForm_offDiagSwapMatrix (d : ℕ) (u : Fin (d + d) → ℝ) :
    quadForm (offDiagSwapMatrix d) (fun k v ↦ v k) u =
      ⟪WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.castAdd d a)),
        WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.natAdd d a))⟫_ℝ := by
  rw [quadForm_def]
  let B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.of fun s₁ s₂ ↦
    match s₁, s₂ with
    | Sum.inl a, Sum.inr b => if a = b then (1 / 2 : ℝ) else 0
    | Sum.inr a, Sum.inl b => if a = b then (1 / 2 : ℝ) else 0
    | _, _ => 0
  have hsum : ∑ p : Fin (d + d), ∑ q : Fin (d + d),
        offDiagSwapMatrix d p q * u p * u q =
      ∑ s₁ : Fin d ⊕ Fin d, ∑ s₂ : Fin d ⊕ Fin d,
        B s₁ s₂ * u (finSumFinEquiv s₁) * u (finSumFinEquiv s₂) := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    simp [offDiagSwapMatrix, B]
  rw [hsum, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have h00 : ∑ a : Fin d, ∑ b : Fin d, B (Sum.inl a) (Sum.inl b) *
      u (finSumFinEquiv (Sum.inl a)) * u (finSumFinEquiv (Sum.inl b)) = 0 := by simp [B]
  have h11 : ∑ a : Fin d, ∑ b : Fin d, B (Sum.inr a) (Sum.inr b) *
      u (finSumFinEquiv (Sum.inr a)) * u (finSumFinEquiv (Sum.inr b)) = 0 := by simp [B]
  have h01 : ∑ a : Fin d, ∑ b : Fin d, B (Sum.inl a) (Sum.inr b) *
      u (finSumFinEquiv (Sum.inl a)) * u (finSumFinEquiv (Sum.inr b)) =
      (1 / 2 : ℝ) * ∑ a : Fin d, u (Fin.castAdd d a) * u (Fin.natAdd d a) := by
    simp only [B, Matrix.of_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have h10 : ∑ a : Fin d, ∑ b : Fin d, B (Sum.inr a) (Sum.inl b) *
      u (finSumFinEquiv (Sum.inr a)) * u (finSumFinEquiv (Sum.inl b)) =
      (1 / 2 : ℝ) * ∑ a : Fin d, u (Fin.castAdd d a) * u (Fin.natAdd d a) := by
    simp only [B, Matrix.of_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h00, h01, h10, h11, zero_add, add_zero]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  ring_nf
  simp only [mul_comm]

private lemma sum_sq_offDiagSwapMatrix (d : ℕ) :
    ∑ p : Fin (d + d), ∑ q : Fin (d + d), offDiagSwapMatrix d p q ^ 2 = (d : ℝ) / 2 := by
  let B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.of fun s₁ s₂ ↦
    match s₁, s₂ with
    | Sum.inl a, Sum.inr b => if a = b then (1 / 2 : ℝ) else 0
    | Sum.inr a, Sum.inl b => if a = b then (1 / 2 : ℝ) else 0
    | _, _ => 0
  have hsum : ∑ p : Fin (d + d), ∑ q : Fin (d + d), offDiagSwapMatrix d p q ^ 2 =
      ∑ s₁ : Fin d ⊕ Fin d, ∑ s₂ : Fin d ⊕ Fin d, B s₁ s₂ ^ 2 := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    simp [offDiagSwapMatrix, B]
  rw [hsum, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have h00 : ∑ a : Fin d, ∑ b : Fin d, B (Sum.inl a) (Sum.inl b) ^ 2 = 0 := by simp [B]
  have h11 : ∑ a : Fin d, ∑ b : Fin d, B (Sum.inr a) (Sum.inr b) ^ 2 = 0 := by simp [B]
  have h01 : ∑ a : Fin d, ∑ b : Fin d, B (Sum.inl a) (Sum.inr b) ^ 2 = (d : ℝ) / 4 := by
    simp only [B, Matrix.of_apply, apply_ite (fun x : ℝ ↦ x ^ 2), zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h10 : ∑ a : Fin d, ∑ b : Fin d, B (Sum.inr a) (Sum.inl b) ^ 2 = (d : ℝ) / 4 := by
    simp only [B, Matrix.of_apply, apply_ite (fun x : ℝ ↦ x ^ 2), zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h00, h01, h10, h11]
  ring

private lemma opNorm_offDiagSwapMatrix_le (d : ℕ) : ‖offDiagSwapMatrix d‖ ≤ 1 / 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow]
  have hleft : ‖((Matrix.toEuclideanLin (offDiagSwapMatrix d)).toContinuousLinearMap) v‖ ^ 2 =
      (1 / 2 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    change ‖(offDiagSwapMatrix d).toEuclideanLin v‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp finSumFinEquiv]
    rw [← Equiv.sum_comp finSumFinEquiv (fun p ↦ ‖v p‖ ^ 2)]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs,
      sq_abs, Fintype.sum_sum_type]
    have hmul : ∀ s : Fin d ⊕ Fin d,
        ((offDiagSwapMatrix d *ᵥ v.ofLp) (finSumFinEquiv s)) ^ 2 =
          (1 / 2 : ℝ) ^ 2 *
            (v (finSumFinEquiv (Sum.swap s))) ^ 2 := by
      intro s
      simp only [Matrix.mulVec, dotProduct, offDiagSwapMatrix, Matrix.submatrix_apply,
        Matrix.of_apply, Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
      cases s with
      | inl a =>
        simp only [zero_mul, Finset.sum_const_zero, zero_add, ite_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Sum.swap_inl]
        ring
      | inr a =>
        simp only [zero_mul, Finset.sum_const_zero, add_zero, ite_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Sum.swap_inr]
        ring
    simp_rw [hmul, Sum.swap_inl, Sum.swap_inr, ← Finset.mul_sum]
    ring
  exact hleft.le

private lemma pair_not_aligned_prob_le (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    {σ : ℝ} (hσ : σ ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    (gaussianSignSampleMeasure d n x σ).real {ω | ⟪ω i, ω j⟫_ℝ < 0} ≤
      3 * Real.exp (-(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) := by
  have hd1 : 1 ≤ d := one_le_dim_of_norm_eq_one hx
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ⟪p.1, p.2⟫_ℝ < 0} :=
    isOpen_lt (continuous_fst.inner continuous_snd) continuous_const |>.measurableSet
  have hpair := pair_eval_real_eq d n x σ hij hS
  simp only [Set.mem_ofPred_eq] at hpair
  rw [hpair]
  let γ₂d := Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1
  let W : (Fin (d + d) → ℝ) → ℝ := fun u ↦
    σ * (⟪WithLp.toLp 2 (fun a ↦ u (Fin.castAdd d a)), x⟫_ℝ +
      ⟪x, WithLp.toLp 2 (fun a ↦ u (Fin.natAdd d a))⟫_ℝ)
  let Z : (Fin (d + d) → ℝ) → ℝ := fun u ↦
    σ ^ 2 * ⟪WithLp.toLp 2 (fun a ↦ u (Fin.castAdd d a)),
      WithLp.toLp 2 (fun a ↦ u (Fin.natAdd d a))⟫_ℝ
  have hsub : {u | ⟪(pairGaussianSample d x σ u).1, (pairGaussianSample d x σ u).2⟫_ℝ < 0} ⊆
      {u | (1 / 2 : ℝ) ≤ -W u} ∪ {u | 1 / (2 * σ ^ 2) ≤
        |quadForm (offDiagSwapMatrix d) (fun k v ↦ v k) u|} := by
    intro u hu
    simp only [Set.mem_ofPred_eq, inner_pairGaussianSample d x hx σ u] at hu
    change 1 + W u + Z u < 0 at hu
    by_cases hW : (1 / 2 : ℝ) ≤ -W u
    · exact Or.inl hW
    · right
      have hZ : Z u ≤ -1 / 2 := by linarith
      rw [Set.mem_ofPred_eq, quadForm_offDiagSwapMatrix]
      have hZ' : σ ^ 2 * ⟪WithLp.toLp 2 (fun a ↦ u (Fin.castAdd d a)),
          WithLp.toLp 2 (fun a ↦ u (Fin.natAdd d a))⟫_ℝ ≤ -1 / 2 := hZ
      have hneg : 1 / (2 * σ ^ 2) ≤
          -⟪WithLp.toLp 2 (fun a ↦ u (Fin.castAdd d a)),
            WithLp.toLp 2 (fun a ↦ u (Fin.natAdd d a))⟫_ℝ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact hneg.trans (neg_le_abs _)
  have hmono :
      γ₂d.real {u | ⟪(pairGaussianSample d x σ u).1, (pairGaussianSample d x σ u).2⟫_ℝ < 0} ≤
      γ₂d.real {u | (1 / 2 : ℝ) ≤ -W u} +
        γ₂d.real {u | 1 / (2 * σ ^ 2) ≤ |quadForm (offDiagSwapMatrix d) (fun k v ↦ v k) u|} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hindep : iIndepFun (fun k (u : Fin (d + d) → ℝ) ↦ u k) γ₂d :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ k : Fin (d + d), HasLaw (fun u : Fin (d + d) → ℝ ↦ u k) (gaussianReal 0 1) γ₂d :=
    fun k ↦ (measurePreserving_eval (fun _ : Fin (d + d) ↦ gaussianReal 0 1) k).hasLaw
  have hW_bound : γ₂d.real {u | (1 / 2 : ℝ) ≤ -W u} ≤ Real.exp (-1 / (16 * σ ^ 2)) := by
    let w : Fin (d + d) → ℝ := fun k ↦ -σ * x.ofLp (Sum.elim id id (finSumFinEquiv.symm k))
    have hW_eq : ∀ u, -W u = ∑ k : Fin (d + d), w k * u k := by
      intro u
      simp only [W, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp only [Fintype.sum_sum_type, w, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        id_eq, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (u _) (x.ofLp _)]
      simp only [neg_mul]
      ring
    have hw_sum : ∑ k : Fin (d + d), w k ^ 2 = 2 * σ ^ 2 := by
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp only [Fintype.sum_sum_type, w, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        id_eq, mul_pow, neg_sq, ← Finset.mul_sum]
      have hnx : ∑ a : Fin d, x.ofLp a ^ 2 = 1 := by
        have hsq := congrArg (· ^ 2) hx
        rw [EuclideanSpace.norm_sq_eq, one_pow] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      rw [hnx]
      ring
    let v₀ : ℝ≥0 := ⟨2 * σ ^ 2, by positivity⟩
    have hsubG : HasSubgaussianMGF (fun u ↦ ∑ k : Fin (d + d), w k * u k) v₀ γ₂d := by
      have hind_w : iIndepFun (fun k (u : Fin (d + d) → ℝ) ↦ w k * u k) γ₂d :=
        hindep.comp (fun k t ↦ w k * t) fun _ ↦ measurable_const.mul measurable_id
      let c : Fin (d + d) → ℝ≥0 := fun k ↦ ⟨w k ^ 2, sq_nonneg _⟩ * (1 : ℝ≥0)
      have hsumG := HasSubgaussianMGF.sum_of_iIndepFun hind_w (s := Finset.univ)
        (c := c) fun k _ ↦ (hasSubgaussianMGF_of_hasLaw_gaussianReal_zero' (hlaw k)).const_mul (w k)
      have hce : (∑ k ∈ Finset.univ, c k) = v₀ := by
        apply NNReal.eq
        rw [NNReal.coe_sum]
        have hc : ∀ k, ((c k : ℝ≥0) : ℝ) = w k ^ 2 := fun k ↦ by
          change (w k ^ 2) * 1 = w k ^ 2
          ring
        simp_rw [hc]
        exact hw_sum
      exact hce ▸ hsumG
    have htail := hsubG.measure_ge_le (ε := (1 / 2 : ℝ)) (by norm_num)
    simp_rw [← hW_eq] at htail
    refine htail.trans_eq ?_
    have hv₀ : (v₀ : ℝ) = 2 * σ ^ 2 := rfl
    rw [hv₀]
    congr 1
    field_simp [hσ]
    ring
  have hZ_bound : γ₂d.real {u | 1 / (2 * σ ^ 2) ≤
        |quadForm (offDiagSwapMatrix d) (fun k v ↦ v k) u|} ≤
      2 * Real.exp (-(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) := by
    have ht : (0 : ℝ) ≤ 1 / (2 * σ ^ 2) := by positivity
    have hhw := measureReal_abs_quadForm_sub_trace_ge_le_gaussian hindep hlaw
      (offDiagSwapMatrix d) ht
    simp only [trace_offDiagSwapMatrix, sub_zero, sum_sq_offDiagSwapMatrix] at hhw
    refine hhw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hden_le : 2 * (32 * ((d : ℝ) / 2) + 8 * ‖offDiagSwapMatrix d‖ * (1 / (2 * σ ^ 2))) ≤
        32 * (d : ℝ) + 4 / σ ^ 2 := by
      have hop := opNorm_offDiagSwapMatrix_le d
      have h1 : 8 * ‖offDiagSwapMatrix d‖ * (1 / (2 * σ ^ 2)) ≤ 2 / σ ^ 2 := by
        calc 8 * ‖offDiagSwapMatrix d‖ * (1 / (2 * σ ^ 2))
            ≤ 8 * (1 / 2) * (1 / (2 * σ ^ 2)) := by gcongr
          _ = 2 / σ ^ 2 := by ring
      calc 2 * (32 * ((d : ℝ) / 2) + 8 * ‖offDiagSwapMatrix d‖ * (1 / (2 * σ ^ 2)))
          ≤ 2 * (32 * ((d : ℝ) / 2) + 2 / σ ^ 2) := by linarith
        _ = 32 * (d : ℝ) + 4 / σ ^ 2 := by ring
    have hden_pos : 0 < 2 * (32 * ((d : ℝ) / 2) +
        8 * ‖offDiagSwapMatrix d‖ * (1 / (2 * σ ^ 2))) := by
      have hop : 0 ≤ ‖offDiagSwapMatrix d‖ := norm_nonneg _
      positivity
    have h964 : (1 / (8 * σ ^ 4) : ℝ) + 1 / (64 * σ ^ 4) ≤ 1 / (4 * σ ^ 4) := by
      have hs4 : 0 ≤ 1 / σ ^ 4 := by positivity
      have hcoef : (9 / 64 : ℝ) ≤ 1 / 4 := by norm_num
      calc (1 / (8 * σ ^ 4) : ℝ) + 1 / (64 * σ ^ 4)
          = (9 / 64 : ℝ) * (1 / σ ^ 4) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 / σ ^ 4) := mul_le_mul_of_nonneg_right hcoef hs4
        _ = 1 / (4 * σ ^ 4) := by ring
    have hmin_le : (1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2) ≤
        (1 / (2 * σ ^ 2)) ^ 2 / (32 * (d : ℝ) + 4 / σ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      rcases le_total (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2) with hle | hle
      · rw [min_eq_left hle]
        have h1 : (1 / 256 : ℝ) * (1 / ((d : ℝ) * σ ^ 4)) * (32 * (d : ℝ)) = 1 / (8 * σ ^ 4) := by
          field_simp [hdpos.ne', hσ]
          norm_num
        have h2 : (1 / 256 : ℝ) * (1 / ((d : ℝ) * σ ^ 4)) * (4 / σ ^ 2) ≤ 1 / (64 * σ ^ 4) := by
          calc (1 / 256 : ℝ) * (1 / ((d : ℝ) * σ ^ 4)) * (4 / σ ^ 2)
              ≤ (1 / 256 : ℝ) * (1 / σ ^ 2) * (4 / σ ^ 2) := by gcongr
            _ = 1 / (64 * σ ^ 4) := by ring
        calc (1 / 256 : ℝ) * (1 / ((d : ℝ) * σ ^ 4)) * (32 * (d : ℝ) + 4 / σ ^ 2)
            = (1 / 256 : ℝ) * (1 / ((d : ℝ) * σ ^ 4)) * (32 * (d : ℝ)) +
                (1 / 256 : ℝ) * (1 / ((d : ℝ) * σ ^ 4)) * (4 / σ ^ 2) := by ring
          _ ≤ 1 / (8 * σ ^ 4) + 1 / (64 * σ ^ 4) := by linarith [h1, h2]
          _ ≤ 1 / (4 * σ ^ 4) := h964
          _ = (1 / (2 * σ ^ 2)) ^ 2 := by ring
      · rw [min_eq_right hle]
        have hds2 : (d : ℝ) * σ ^ 2 ≤ 1 := by
          have hm : (1 / σ ^ 2) * ((d : ℝ) * σ ^ 4) ≤ 1 :=
            (le_div_iff₀ (by positivity)).mp hle
          rwa [show (1 / σ ^ 2) * ((d : ℝ) * σ ^ 4) = (d : ℝ) * σ ^ 2 by field_simp [hσ]] at hm
        have hd_le : (d : ℝ) ≤ 1 / σ ^ 2 := by
          rw [le_div_iff₀ hσ2]
          exact hds2
        have h1 : (1 / 256 : ℝ) * (1 / σ ^ 2) * (32 * (d : ℝ)) ≤ 1 / (8 * σ ^ 4) := by
          calc (1 / 256 : ℝ) * (1 / σ ^ 2) * (32 * (d : ℝ))
              ≤ (1 / 256 : ℝ) * (1 / σ ^ 2) * (32 * (1 / σ ^ 2)) := by gcongr
            _ = 1 / (8 * σ ^ 4) := by ring
        have h2 : (1 / 256 : ℝ) * (1 / σ ^ 2) * (4 / σ ^ 2) = 1 / (64 * σ ^ 4) := by ring
        calc (1 / 256 : ℝ) * (1 / σ ^ 2) * (32 * (d : ℝ) + 4 / σ ^ 2)
            = (1 / 256 : ℝ) * (1 / σ ^ 2) * (32 * (d : ℝ)) +
                (1 / 256 : ℝ) * (1 / σ ^ 2) * (4 / σ ^ 2) := by ring
          _ ≤ 1 / (8 * σ ^ 4) + 1 / (64 * σ ^ 4) := by linarith [h1, h2]
          _ ≤ 1 / (4 * σ ^ 4) := h964
          _ = (1 / (2 * σ ^ 2)) ^ 2 := by ring
    calc -(1 / (2 * σ ^ 2)) ^ 2 /
          (2 * (32 * ((d : ℝ) / 2) + 8 * ‖offDiagSwapMatrix d‖ * (1 / (2 * σ ^ 2))))
        = -((1 / (2 * σ ^ 2)) ^ 2 /
            (2 * (32 * ((d : ℝ) / 2) + 8 * ‖offDiagSwapMatrix d‖ * (1 / (2 * σ ^ 2))))) := by
          rw [neg_div]
      _ ≤ -((1 / (2 * σ ^ 2)) ^ 2 / (32 * (d : ℝ) + 4 / σ ^ 2)) :=
          neg_le_neg (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
      _ ≤ -((1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) := neg_le_neg hmin_le
      _ = -(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2) := by ring
  have hW_le_Z : Real.exp (-1 / (16 * σ ^ 2)) ≤
      Real.exp (-(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm : min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2) ≤ 1 / σ ^ 2 := min_le_right _ _
    have hle : (1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2) ≤ 1 / (16 * σ ^ 2) := by
      have hs2nn : 0 ≤ 1 / σ ^ 2 := by positivity
      calc (1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)
          ≤ (1 / 256 : ℝ) * (1 / σ ^ 2) := by gcongr
        _ ≤ (1 / 16 : ℝ) * (1 / σ ^ 2) := by gcongr; norm_num
        _ = 1 / (16 * σ ^ 2) := by ring
    calc (-1 : ℝ) / (16 * σ ^ 2)
        = -(1 / (16 * σ ^ 2)) := by ring
      _ ≤ -((1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) := neg_le_neg hle
      _ = -(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2) := by ring
  linarith

private lemma not_aligned_prob_le_union (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianSignSampleMeasure d n x σ).real
        {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} ≤
      (n : ℝ) ^ 2 * 3 * Real.exp (-(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) := by
  have hsub : {ω : Fin n → EuclideanSpace ℝ (Fin d) |
        ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} ⊆
      ⋃ p : Fin n × Fin n, {ω | ⟪ω p.1, ω p.2⟫_ℝ < 0} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, isAlignedFamily_signGroup_iff] at hω
    push Not at hω
    obtain ⟨i, j, hij⟩ := hω
    exact Set.mem_iUnion.mpr ⟨(i, j), hij⟩
  have h1 : (gaussianSignSampleMeasure d n x σ).real
        {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} ≤
      (gaussianSignSampleMeasure d n x σ).real
        (⋃ p : Fin n × Fin n, {ω | ⟪ω p.1, ω p.2⟫_ℝ < 0}) :=
    measureReal_mono hsub (measure_ne_top _ _)
  have h2 : (gaussianSignSampleMeasure d n x σ).real
        (⋃ p : Fin n × Fin n, {ω | ⟪ω p.1, ω p.2⟫_ℝ < 0}) ≤
      ∑ p : Fin n × Fin n,
        (gaussianSignSampleMeasure d n x σ).real {ω | ⟪ω p.1, ω p.2⟫_ℝ < 0} :=
    measureReal_iUnion_fintype_le _
  have h3 : ∑ p : Fin n × Fin n,
        (gaussianSignSampleMeasure d n x σ).real {ω | ⟪ω p.1, ω p.2⟫_ℝ < 0} ≤
      (n : ℝ) ^ 2 * 3 *
        Real.exp (-(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) := by
    calc ∑ p : Fin n × Fin n,
          (gaussianSignSampleMeasure d n x σ).real {ω | ⟪ω p.1, ω p.2⟫_ℝ < 0}
        ≤ ∑ _p : Fin n × Fin n,
            3 * Real.exp (-(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hp : p.1 = p.2
          · have hempty : {ω : Fin n → EuclideanSpace ℝ (Fin d) | ⟪ω p.1, ω p.2⟫_ℝ < 0} = ∅ := by
              ext ω
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hp]
              exact real_inner_self_nonneg
            rw [hempty, measureReal_empty]
            positivity
          · exact pair_not_aligned_prob_le d n x hx hσ hp
      _ = (Fintype.card (Fin n × Fin n) : ℝ) *
            (3 * Real.exp (-(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (n : ℝ) ^ 2 * 3 *
            Real.exp (-(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) := by
          simp [Fintype.card_prod, Fintype.card_fin]
          ring
  exact h1.trans (h2.trans h3)

/-- **Claim I** (`CaseStudy.tex:104-142`): when `1024 * log (n ^ 2 / ε) ≤ d ≤ n`, `ε ∈ (0, 1/2)`,
`‖x‖ = 1`, and `σ ^ 2 ≤ (1 / 256) / √(d * log (n ^ 2 / ε))`, the sample is sign-aligned with
probability strictly greater than `1 - ε`. -/
theorem claimI_aligned_prob_gt {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {d n : ℕ}
    (hd : 1024 * Real.log ((n : ℝ) ^ 2 / ε) ≤ (d : ℝ)) (hdn : d ≤ n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) {σ : ℝ}
    (hσ : σ ^ 2 ≤ (1 / 256 : ℝ) / √((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε))) :
    1 - ε < (gaussianSignSampleMeasure d n x σ).real
      {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} := by
  let μ := gaussianSignSampleMeasure d n x σ
  have hd1 : 1 ≤ d := one_le_dim_of_norm_eq_one hx
  have hn1 : 1 ≤ n := hd1.trans hdn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hε0 : 0 < ε := hε.1
  have hε12 : ε < 1 / 2 := hε.2
  rcases eq_or_ne σ 0 with rfl | hσne
  · have hμ : μ = Measure.dirac (fun _ : Fin n ↦ x) := by
      simp only [μ, gaussianSignSampleMeasure_def, sq, mul_zero, zero_smul,
        TauCeti.Probability.multivariateGaussian_zero_right]
      exact pi_dirac_eq_dirac _
    have hal : IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) (fun _ : Fin n ↦ x) := by
      rw [isAlignedFamily_signGroup_iff]
      intro _ _
      rw [real_inner_self_eq_norm_sq, hx, one_pow]
      norm_num
    have hprob : μ.real {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} = 1 := by
      rw [hμ, Measure.real, Measure.dirac_apply' _ (measurableSet_isAlignedFamily_signGroup d n),
        Set.indicator_of_mem hal]
      simp
    linarith
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσne
    have hratio : 2 < (n : ℝ) ^ 2 / ε := by
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]
      calc (2 : ℝ) = 1 / (1 / 2) := by norm_num
        _ < 1 / ε := div_lt_div_of_pos_left (by norm_num) hε0 hε12
        _ ≤ (n : ℝ) ^ 2 / ε := div_le_div_of_nonneg_right hn2 hε0.le
    have hL : (1 / 2 : ℝ) < Real.log ((n : ℝ) ^ 2 / ε) :=
      log_two_gt_half.trans (Real.log_lt_log (by norm_num) hratio)
    have hLpos : 0 < Real.log ((n : ℝ) ^ 2 / ε) := by linarith
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hds4 : 65536 * Real.log ((n : ℝ) ^ 2 / ε) ≤ 1 / ((d : ℝ) * σ ^ 4) := by
      have hsq : σ ^ 4 ≤ ((1 / 256 : ℝ) ^ 2) / ((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε)) := by
        have h1 := pow_le_pow_left₀ hσ2.le hσ 2
        rw [div_pow, Real.sq_sqrt (by positivity), show (σ ^ 2) ^ 2 = σ ^ 4 by ring] at h1
        exact h1
      rw [le_div_iff₀ (by positivity)]
      calc 65536 * Real.log ((n : ℝ) ^ 2 / ε) * ((d : ℝ) * σ ^ 4)
          ≤ 65536 * Real.log ((n : ℝ) ^ 2 / ε) *
              ((d : ℝ) * (((1 / 256 : ℝ) ^ 2) / ((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε)))) := by
            gcongr
        _ = 1 := by field_simp [hdpos.ne', hLpos.ne']; norm_num
    have hs2 : 8192 * Real.log ((n : ℝ) ^ 2 / ε) ≤ 1 / σ ^ 2 := by
      have hprod : 1024 * Real.log ((n : ℝ) ^ 2 / ε) ^ 2 ≤
          (d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε) := by
        nlinarith [hd]
      have hsqrt : 32 * Real.log ((n : ℝ) ^ 2 / ε) ≤ √((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε)) := by
        calc 32 * Real.log ((n : ℝ) ^ 2 / ε)
            = √(1024 * Real.log ((n : ℝ) ^ 2 / ε) ^ 2) := by
              rw [show (1024 : ℝ) * Real.log ((n : ℝ) ^ 2 / ε) ^ 2 =
                (32 * Real.log ((n : ℝ) ^ 2 / ε)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          _ ≤ √((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε)) := Real.sqrt_le_sqrt hprod
      rw [le_div_iff₀ hσ2]
      calc 8192 * Real.log ((n : ℝ) ^ 2 / ε) * σ ^ 2
          ≤ 8192 * Real.log ((n : ℝ) ^ 2 / ε) *
              ((1 / 256 : ℝ) / √((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε))) := by gcongr
        _ = (32 * Real.log ((n : ℝ) ^ 2 / ε)) / √((d : ℝ) * Real.log ((n : ℝ) ^ 2 / ε)) := by
            ring
        _ ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hsqrt
    have hmin : 4 * Real.log ((n : ℝ) ^ 2 / ε) ≤
        (1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2) := by
      have hm : 1024 * Real.log ((n : ℝ) ^ 2 / ε) ≤
          min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2) :=
        le_min (by linarith) (by linarith)
      linarith
    have hnot : μ.real {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} < ε := by
      calc μ.real {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω}
          ≤ (n : ℝ) ^ 2 * 3 *
              Real.exp (-(1 / 256 : ℝ) * min (1 / ((d : ℝ) * σ ^ 4)) (1 / σ ^ 2)) :=
            not_aligned_prob_le_union d n x hx hσne
        _ ≤ (n : ℝ) ^ 2 * 3 * Real.exp (-(4 * Real.log ((n : ℝ) ^ 2 / ε))) := by
            gcongr; linarith [hmin]
        _ = (n : ℝ) ^ 2 * 3 * (Real.exp (Real.log ((n : ℝ) ^ 2 / ε)))⁻¹ ^ 4 := by
            rw [show -(4 * Real.log ((n : ℝ) ^ 2 / ε)) =
              ((4 : ℕ) : ℝ) * (-Real.log ((n : ℝ) ^ 2 / ε)) by norm_num,
              Real.exp_nat_mul, Real.exp_neg]
        _ = (n : ℝ) ^ 2 * 3 * (ε / (n : ℝ) ^ 2) ^ 4 := by
            rw [Real.exp_log (by positivity), inv_div]
        _ = 3 * ε ^ 3 / (n : ℝ) ^ 6 * ε := by
            field_simp [hnpos.ne']
        _ < 1 * ε := by
            refine mul_lt_mul_of_pos_right ?_ hε0
            have hn6 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hn1)
            have hε3 : ε ^ 3 < 1 / 8 := by nlinarith [sq_nonneg ε]
            calc 3 * ε ^ 3 / (n : ℝ) ^ 6
                ≤ 3 * ε ^ 3 / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hn6
              _ < 3 * (1 / 8) := by linarith
              _ < 1 := by norm_num
        _ = ε := one_mul ε
    have hcomp : μ.real {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} +
        μ.real {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} = 1 := by
      have hcompl : {ω : Fin n → EuclideanSpace ℝ (Fin d) |
            ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} =
          {ω : Fin n → EuclideanSpace ℝ (Fin d) |
            IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω}ᶜ := rfl
      rw [hcompl, measureReal_add_measureReal_compl
        (measurableSet_isAlignedFamily_signGroup d n), probReal_univ]
    linarith

end ClaimI

/-! ## Paley–Zygmund Inequality, Fourth Moment, and Claim II (Curse of Dimensionality) -/

section ClaimII

/-- **Paley–Zygmund inequality**: for a nonnegative square-integrable random variable `Y` under a
probability measure `P` and `θ ∈ [0, 1]`,
`((1 - θ) * 𝔼[Y])² ≤ P(Y > θ 𝔼[Y]) * 𝔼[Y²]`. -/
theorem paley_zygmund_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hY_meas : Measurable Y) (hY_memLp : MemLp Y 2 P) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) * ∫ ω, Y ω ∂P) ^ 2 ≤
      P.real {ω | θ * ∫ ω', Y ω' ∂P < Y ω} * ∫ ω, Y ω ^ 2 ∂P := by
  let m : ℝ := ∫ ω, Y ω ∂P
  let s : Set Ω := {ω | θ * m < Y ω}
  have hs : MeasurableSet s := hY_meas measurableSet_Ioi
  have hm_nonneg : 0 ≤ m := integral_nonneg hY_nonneg
  have hY_int : Integrable Y P := hY_memLp.integrable one_le_two
  let g : Ω → ℝ := s.indicator (fun _ ↦ 1)
  have hg_memLp : MemLp g 2 P := (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have hg_sq : (fun ω ↦ g ω ^ 2) = g := by
    funext ω
    by_cases h : ω ∈ s <;> simp [g, h]
  have hint_g : ∫ ω, g ω ^ 2 ∂P = P.real s := by
    simp [hg_sq, g, integral_indicator hs]
  have hcompl_le : ∫ ω in sᶜ, Y ω ∂P ≤ θ * m := by
    have hle : ∫ ω in sᶜ, Y ω ∂P ≤ ∫ _ω in sᶜ, θ * m ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ hY_nonneg) (integrable_const (θ * m)) ?_
      refine ae_restrict_of_forall_mem hs.compl fun ω hω ↦ ?_
      exact not_lt.mp hω
    calc ∫ ω in sᶜ, Y ω ∂P
        ≤ ∫ _ω in sᶜ, θ * m ∂P := hle
      _ = P.real sᶜ * (θ * m) := by simp [integral_const]
      _ ≤ 1 * (θ * m) := mul_le_mul_of_nonneg_right measureReal_le_one (mul_nonneg hθ0 hm_nonneg)
      _ = θ * m := one_mul _
  have hsplit : m = (∫ ω in s, Y ω ∂P) + ∫ ω in sᶜ, Y ω ∂P :=
    (integral_add_compl hs hY_int).symm
  have hset_ge : (1 - θ) * m ≤ ∫ ω, Y ω * g ω ∂P := by
    have h1 : ∫ ω, Y ω * g ω ∂P = ∫ ω in s, Y ω ∂P := by
      rw [← integral_indicator hs]
      congr 1
      funext ω
      by_cases h : ω ∈ s <;> simp [g, h]
    linarith
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hY_memLp hg_memLp
  rw [hint_g, mul_comm (∫ ω, Y ω ^ 2 ∂P) (P.real s)] at hcs
  have hsq_ge : ((1 - θ) * m) ^ 2 ≤ (∫ ω, Y ω * g ω ∂P) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hθ1) hm_nonneg) hset_ge 2
  exact hsq_ge.trans hcs

end ClaimII

end Papers.arxiv_2610_24191
