module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. T. Korley, "A Bayesian Longitudinal
   Spatial Normative Model for Individualized Brain Deviation Mapping", arXiv:2605.14565 (v2),
   https://arxiv.org/abs/2605.14565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2605_14565.SpatialModel

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Marginal Moments, Nested Submodels, and Concrete Realizations

This module formalizes the marginal mean and covariance structure (Proposition 1), the four nested
submodel reductions (Supplementary Proposition S1), properties of the deviation burden and
deviation-map mean squared error summaries, and a concrete four-region cycle graph realization of
the hierarchical longitudinal spatial normative model of J. T. Korley, *A Bayesian Longitudinal
Spatial Normative Model for Individualized Brain Deviation Mapping* (`arXiv:2605.14565v2`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.14565».marginalMean_vector`,
  `Papers.«arxiv-2605.14565».marginalMean_scalar`,
  `Papers.«arxiv-2605.14565».marginalCovariance`,
  `Papers.«arxiv-2605.14565».marginalCovariance_same_subject`,
  `Papers.«arxiv-2605.14565».marginalCovariance_ne_subject`,
  `Papers.«arxiv-2605.14565».marginalVariance`: Proposition 1 marginal mean, covariance, and
  variance formulas.
- `Papers.«arxiv-2605.14565».deviation_ae_eq_zero_of_tau_eq_zero`,
  `Papers.«arxiv-2605.14565».response_ae_eq_of_tau_eq_zero`,
  `Papers.«arxiv-2605.14565».marginalCovariance_of_tau_eq_zero`,
  `Papers.«arxiv-2605.14565».intercept_ae_eq_zero_of_sigma_b_eq_zero`,
  `Papers.«arxiv-2605.14565».response_ae_eq_of_sigma_b_eq_zero`,
  `Papers.«arxiv-2605.14565».marginalCovariance_of_sigma_b_eq_zero`,
  `Papers.«arxiv-2605.14565».response_ae_eq_of_tau_sigma_b_eq_zero`,
  `Papers.«arxiv-2605.14565».hasLaw_response_coord_of_tau_sigma_b_eq_zero`,
  `Papers.«arxiv-2605.14565».marginalCovariance_of_crossSectional`,
  `Papers.«arxiv-2605.14565».iIndepFun_response_of_crossSectional`,
  `Papers.«arxiv-2605.14565».nonparametricResponse`,
  `Papers.«arxiv-2605.14565».hasLaw_nonparametricResponse`,
  `Papers.«arxiv-2605.14565».iIndepFun_nonparametricResponse`: Supplementary Proposition S1
  parts (1)–(4).
- `Papers.«arxiv-2605.14565».abnormalityBurden_nonneg`,
  `Papers.«arxiv-2605.14565».abnormalityBurden_zero`,
  `Papers.«arxiv-2605.14565».abnormalityBurden_le_sup`,
  `Papers.«arxiv-2605.14565».mapMSE_nonneg`,
  `Papers.«arxiv-2605.14565».mapMSE_eq_zero_iff`: summary metric bounds and vanishing criteria.
- `Papers.«arxiv-2605.14565».cycle4Graph`,
  `Papers.«arxiv-2605.14565».mem_admissibleRho_cycle4`,
  `Papers.«arxiv-2605.14565».exists_normativeHierarchy_cycle4_witness`: four-region cycle graph
  non-vacuity witness for `NormativeHierarchy`.

## Source correspondence

From `main.tex` (`arXiv:2605.14565v2`):

- Proposition 1 (`\label{prop:moments}`, `\label{eq:cov_general}`, `main.tex:397-418`):
  `marginalMean_scalar`, `marginalMean_vector`, `marginalCovariance`,
  `marginalCovariance_same_subject`, `marginalCovariance_ne_subject`, `marginalVariance`.
- Supplementary Proposition S1 (`main.tex:1130-1200`): parts (1)–(4) formalized by
  `*_of_tau_eq_zero`, `*_of_sigma_b_eq_zero`, `*_of_crossSectional`, and `nonparametricResponse*`.
- Section 2.2 (`main.tex:371-376`) and Section 3.5 (`main.tex:658-669`):
  `abnormalityBurden_*`, `mapMSE_*`.
-/

public section

namespace Papers.arxiv_2605_14565

open MeasureTheory ProbabilityTheory Matrix BigOperators
open scoped ENNReal NNReal

/-! ### Private moment, independence, and distributional helpers -/

section PrivateHelpers

universe uI uR uT

variable {I : Type uI} {P_cov : Type*} {R : Type uR} {Ω : Type*} {T : I → Type uT}
variable [Fintype P_cov] [Fintype R] [DecidableEq R] [MeasurableSpace Ω]
variable {P : Measure Ω} {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
variable {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
variable {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
variable {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}

private theorem memLp_intercept (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) :
    MemLp (b i) 2 P :=
  (h.hasLaw_intercept i).memLp (ProbabilityTheory.memLp_id_gaussianReal 2)

private theorem memLp_deviation (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) :
    MemLp (u i) 2 P :=
  (h.hasLaw_deviation i).memLp ProbabilityTheory.IsGaussian.memLp_two_id

private theorem memLp_deviation_coord (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (i : I) (r : R) : MemLp (fun ω ↦ u i ω r) 2 P :=
  (memLp_deviation h i).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) r)

private theorem memLp_residual (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (i : I) (t : T i) : MemLp (ε i t) 2 P :=
  (h.hasLaw_residual i t).memLp ProbabilityTheory.IsGaussian.memLp_two_id

private theorem memLp_residual_coord (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (i : I) (t : T i) (r : R) : MemLp (fun ω ↦ ε i t ω r) 2 P :=
  (memLp_residual h i t).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) r)

private theorem integral_intercept (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) :
    ∫ ω, b i ω ∂P = 0 := by
  rw [(h.hasLaw_intercept i).integral_eq]
  exact ProbabilityTheory.integral_id_gaussianReal

private theorem integral_deviation_coord (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (i : I) (r : R) : ∫ ω, u i ω r ∂P = 0 := by
  have hc := (h.hasLaw_deviation i).integral_comp (f := fun x : EuclideanSpace ℝ R ↦ x r)
    (EuclideanSpace.proj r).continuous.aestronglyMeasurable
  simpa [Function.comp_def] using hc.trans
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹) r)

private theorem integral_residual_coord (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (i : I) (t : T i) (r : R) : ∫ ω, ε i t ω r ∂P = 0 := by
  have hc := (h.hasLaw_residual i t).integral_comp (f := fun x : EuclideanSpace ℝ R ↦ x r)
    (EuclideanSpace.proj r).continuous.aestronglyMeasurable
  simpa [Function.comp_def] using hc.trans
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 (σ ^ 2 • 1) r)

private theorem indepFun_intercept_of_ne (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    {i j : I} (hij : i ≠ j) : IndepFun (b i) (b j) P := by
  have hind := h.indep_latent.indepFun (i := Sum.inl i) (j := Sum.inl j) (by simp [hij])
  exact hind.comp MeasurableEquiv.ulift.measurable MeasurableEquiv.ulift.measurable

private theorem indepFun_deviation_coord_of_ne
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) {i j : I} (hij : i ≠ j) (r l : R) :
    IndepFun (fun ω ↦ u i ω r) (fun ω ↦ u j ω l) P := by
  have hind := h.indep_latent.indepFun
    (i := Sum.inr (Sum.inl i)) (j := Sum.inr (Sum.inl j)) (by simp [hij])
  simpa [latentFamily_inr_inl, Function.comp_def] using
    hind.comp (EuclideanSpace.proj r).continuous.measurable
      (EuclideanSpace.proj l).continuous.measurable

private theorem indepFun_residual_coord_of_ne
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) {i j : I} {t : T i} {s : T j}
    (hne : (⟨i, t⟩ : Σ k : I, T k) ≠ ⟨j, s⟩) (r l : R) :
    IndepFun (fun ω ↦ ε i t ω r) (fun ω ↦ ε j s ω l) P := by
  have hind := h.indep_latent.indepFun
    (i := Sum.inr (Sum.inr ⟨i, t⟩)) (j := Sum.inr (Sum.inr ⟨j, s⟩)) (by simp [hne])
  simpa [latentFamily_inr_inr, Function.comp_def] using
    hind.comp (EuclideanSpace.proj r).continuous.measurable
      (EuclideanSpace.proj l).continuous.measurable

private theorem indepFun_intercept_deviation_coord
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i j : I) (l : R) :
    IndepFun (b i) (fun ω ↦ u j ω l) P := by
  have hind := h.indep_latent.indepFun (i := Sum.inl i) (j := Sum.inr (Sum.inl j)) (by simp)
  exact hind.comp MeasurableEquiv.ulift.measurable
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable

private theorem indepFun_intercept_residual_coord
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i j : I) (s : T j) (l : R) :
    IndepFun (b i) (fun ω ↦ ε j s ω l) P := by
  have hind := h.indep_latent.indepFun
    (i := Sum.inl i) (j := Sum.inr (Sum.inr ⟨j, s⟩)) (by simp)
  exact hind.comp MeasurableEquiv.ulift.measurable
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable

private theorem indepFun_deviation_coord_residual_coord
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i j : I) (s : T j) (r l : R) :
    IndepFun (fun ω ↦ u i ω r) (fun ω ↦ ε j s ω l) P := by
  have hind := h.indep_latent.indepFun
    (i := Sum.inr (Sum.inl i)) (j := Sum.inr (Sum.inr ⟨j, s⟩)) (by simp)
  simpa [latentFamily_inr_inl, latentFamily_inr_inr, Function.comp_def] using
    hind.comp (EuclideanSpace.proj r).continuous.measurable
      (EuclideanSpace.proj l).continuous.measurable

private theorem covariance_intercept [DecidableEq I]
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i j : I) :
    cov[b i, b j; P] = if i = j then σ_b ^ 2 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [covariance_self (h.hasLaw_intercept i).aemeasurable, (h.hasLaw_intercept i).variance_eq]
    exact ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ))
      (v := NNReal.mk (σ_b ^ 2) (sq_nonneg σ_b))
  · simp only [hij, ↓reduceIte]
    exact (indepFun_intercept_of_ne h hij).covariance_eq_zero
      (memLp_intercept h i) (memLp_intercept h j)

private theorem covariance_deviation_coord [DecidableEq I]
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i j : I) (r l : R) :
    cov[fun ω ↦ u i ω r, fun ω ↦ u j ω l; P] =
      if i = j then τ_u ^ 2 * (carPrecision W ρ)⁻¹ r l else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hS : (τ_u ^ 2 • (carPrecision W ρ)⁻¹).PosSemidef :=
      h.posDef_precision.inv.posSemidef.smul (sq_nonneg τ_u)
    have hcov := (h.hasLaw_deviation i).covariance_fun_comp
      (f := fun x : EuclideanSpace ℝ R ↦ x r) (g := fun x : EuclideanSpace ℝ R ↦ x l)
      (EuclideanSpace.proj r).continuous.aemeasurable
      (EuclideanSpace.proj l).continuous.aemeasurable
    rw [hcov, covariance_eval_multivariateGaussian hS r l]
    rfl
  · simp only [hij, ↓reduceIte]
    exact (indepFun_deviation_coord_of_ne h hij r l).covariance_eq_zero
      (memLp_deviation_coord h i r) (memLp_deviation_coord h j l)

private theorem covariance_residual_coord [DecidableEq I] [∀ k, DecidableEq (T k)]
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i j : I) (t : T i) (s : T j)
    (r l : R) :
    cov[fun ω ↦ ε i t ω r, fun ω ↦ ε j s ω l; P] =
      if hij : i = j then if (hij ▸ t) = s ∧ r = l then σ ^ 2 else 0 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [dite_true]
    by_cases hts : t = s
    · subst hts
      have hS : (σ ^ 2 • (1 : Matrix R R ℝ)).PosSemidef :=
        Matrix.PosDef.one.posSemidef.smul (sq_nonneg σ)
      have hcov := (h.hasLaw_residual i t).covariance_fun_comp
        (f := fun x : EuclideanSpace ℝ R ↦ x r) (g := fun x : EuclideanSpace ℝ R ↦ x l)
        (EuclideanSpace.proj r).continuous.aemeasurable
        (EuclideanSpace.proj l).continuous.aemeasurable
      rw [hcov, covariance_eval_multivariateGaussian hS r l]
      by_cases hrl : r = l <;> simp [hrl]
    · simp only [hts, false_and, ↓reduceIte]
      have hne : (⟨i, t⟩ : Σ k : I, T k) ≠ ⟨i, s⟩ :=
        fun heq ↦ hts (eq_of_heq (Sigma.mk.inj heq).2)
      exact (indepFun_residual_coord_of_ne h hne r l).covariance_eq_zero
        (memLp_residual_coord h i t r) (memLp_residual_coord h i s l)
  · simp only [hij, ↓reduceDIte]
    have hne : (⟨i, t⟩ : Σ k : I, T k) ≠ ⟨j, s⟩ := fun heq ↦ hij (Sigma.mk.inj heq).1
    exact (indepFun_residual_coord_of_ne h hne r l).covariance_eq_zero
      (memLp_residual_coord h i t r) (memLp_residual_coord h j s l)

private theorem ae_eq_const_of_hasLaw_dirac {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {Z : Ω → E} {c : E} (hZ : HasLaw Z (Measure.dirac c) P) :
    Z =ᵐ[P] fun _ ↦ c := by
  rw [Filter.EventuallyEq, ae_iff]
  have hset : {ω : Ω | ¬ Z ω = c} = Z ⁻¹' ({c}ᶜ) := rfl
  rw [hset, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_singleton c).compl,
    hZ.map_eq, Measure.dirac_apply' _ (measurableSet_singleton c).compl]
  simp

private theorem multivariateGaussian_smul_one_eq_map_pi (c : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ R) (c ^ 2 • (1 : Matrix R R ℝ)) =
      (Measure.pi fun _ : R ↦ gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c))).map
        (WithLp.toLp 2) := by
  have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ R) Matrix.PosDef.one.posSemidef 0 c
  simp only [smul_zero, add_zero, zero_add] at h1
  rw [← h1, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (continuous_const_smul c).measurable (WithLp.measurable_toLp 2 (R → ℝ))]
  have hcomp : (fun z : EuclideanSpace ℝ R ↦ c • z) ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ (fun x : R → ℝ ↦ fun r ↦ c * x r) := by
    funext x; ext r; rfl
  rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 (R → ℝ))
    (Measurable.of_eval fun r ↦ (measurable_pi_apply r).const_mul c)]
  congr 1
  have hpi : (Measure.pi fun _ : R ↦ gaussianReal 0 1).map (fun x : R → ℝ ↦ fun r ↦ c * x r) =
      Measure.pi fun _ : R ↦ (gaussianReal 0 1).map (fun x : ℝ ↦ c * x) :=
    MeasureTheory.Measure.pi_map_pi (μ := fun _ : R ↦ gaussianReal 0 1)
      (f := fun (_ : R) (x : ℝ) ↦ c * x)
      (fun _ ↦ (measurable_id.const_mul c).aemeasurable)
  have h0 : (fun i : R ↦ gaussianReal ((0 : EuclideanSpace ℝ R) i) 1) =
      fun _ : R ↦ gaussianReal 0 1 := rfl
  rw [h0, hpi]
  congr 1
  funext r
  have hg := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 c
  simpa using hg

private theorem iIndepFun_coords_of_hasLaw_isoGaussian
    {Z : Ω → EuclideanSpace ℝ R} {c : ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 (c ^ 2 • 1)) P) :
    iIndepFun (fun r ω ↦ Z ω r) P := by
  let v : ℝ≥0 := NNReal.mk (c ^ 2) (sq_nonneg c)
  have hpi_indep : iIndepFun (fun r (x : R → ℝ) ↦ x r)
      (Measure.pi fun _ : R ↦ gaussianReal 0 v) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : R ↦ gaussianReal 0 v)
      fun _ ↦ aemeasurable_id
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi_indep ⊢
  intro S sets hsets
  have hmap : P.map Z =
      (Measure.pi fun _ : R ↦ gaussianReal 0 v).map (WithLp.toLp 2) := by
    rw [hZ.map_eq, multivariateGaussian_smul_one_eq_map_pi]
  have hpre : ∀ (A : Set (EuclideanSpace ℝ R)), MeasurableSet A →
      P (Z ⁻¹' A) =
        (Measure.pi fun _ : R ↦ gaussianReal 0 v) ((WithLp.toLp 2) ⁻¹' A) :=
    fun A hA ↦ by
      rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable hA, hmap,
        Measure.map_apply (WithLp.measurable_toLp 2 (R → ℝ)) hA]
  have hmeas_inter : MeasurableSet (⋂ r ∈ S, (fun v : EuclideanSpace ℝ R ↦ v r) ⁻¹' sets r) :=
    Finset.measurableSet_biInter S fun r hr ↦
      (EuclideanSpace.proj r).continuous.measurable (hsets r hr)
  have hLHS : (⋂ r ∈ S, (fun ω ↦ Z ω r) ⁻¹' sets r) =
      Z ⁻¹' (⋂ r ∈ S, (fun v : EuclideanSpace ℝ R ↦ v r) ⁻¹' sets r) := by
    ext ω; simp
  rw [hLHS, hpre _ hmeas_inter]
  have hRHS : ∀ r ∈ S, P ((fun ω ↦ Z ω r) ⁻¹' sets r) =
      (Measure.pi fun _ : R ↦ gaussianReal 0 v)
        ((fun x : R → ℝ ↦ x r) ⁻¹' sets r) := fun r hr ↦ by
    have hA : MeasurableSet ((fun v : EuclideanSpace ℝ R ↦ v r) ⁻¹' sets r) :=
      (EuclideanSpace.proj r).continuous.measurable (hsets r hr)
    exact hpre ((fun v : EuclideanSpace ℝ R ↦ v r) ⁻¹' sets r) hA
  rw [Finset.prod_congr rfl hRHS]
  simpa [Set.preimage_iInter, Set.preimage_preimage, WithLp.ofLp_toLp] using hpi_indep S hsets

private theorem iIndepFun_residual_coords
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (t₀ : ∀ i : I, T i) :
    iIndepFun (fun p : I × R ↦ fun ω ↦ ε p.1 (t₀ p.1) ω p.2) P := by
  classical
  have hvec : iIndepFun (fun i : I ↦ ε i (t₀ i)) P := by
    have hinj : Function.Injective
        (fun i : I ↦ (Sum.inr (Sum.inr ⟨i, t₀ i⟩) : LatentIndex I T)) := fun i j hij ↦
      (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj hij))).1
    have hpre := h.indep_latent.precomp hinj
    have hfun : (fun i : I ↦ latentFamily b u ε (Sum.inr (Sum.inr ⟨i, t₀ i⟩))) =
        fun i : I ↦ ε i (t₀ i) := by
      funext i
      exact latentFamily_inr_inr b u ε ⟨i, t₀ i⟩
    exact hfun ▸ hpre
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hvec ⊢
  intro S sets hsets
  let S₁ : Finset I := S.image Prod.fst
  let slice : I → Finset R := fun i ↦ (S.filter fun p ↦ p.1 = i).image Prod.snd
  let A : I → Set (EuclideanSpace ℝ R) :=
    fun i ↦ ⋂ r ∈ slice i, (fun v : EuclideanSpace ℝ R ↦ v r) ⁻¹' sets (i, r)
  have hA_meas : ∀ i ∈ S₁, MeasurableSet (A i) := fun i _ ↦
    Finset.measurableSet_biInter (slice i) fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨⟨i', r'⟩, hp, hr'⟩
      rcases Finset.mem_filter.mp hp with ⟨hpS, hi'⟩
      simp only at hi' hr'
      subst hi'; subst hr'
      exact (EuclideanSpace.proj r').continuous.measurable (hsets (i', r') hpS)
  have hgroup : (⋂ p ∈ S, (fun ω ↦ ε p.1 (t₀ p.1) ω p.2) ⁻¹' sets p) =
      ⋂ i ∈ S₁, (ε i (t₀ i)) ⁻¹' A i := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, A, S₁, slice, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hω i _ r ⟨⟨i', r'⟩, ⟨hpS, hi'⟩, hr'⟩
      simp only at hi' hr'
      subst hi'; subst hr'
      exact hω (i', r') hpS
    · intro hω ⟨i, r⟩ hpS
      exact hω i ⟨(i, r), hpS, rfl⟩ r ⟨(i, r), ⟨hpS, rfl⟩, rfl⟩
  rw [hgroup, hvec S₁ hA_meas]
  have hinner : ∀ i ∈ S₁, P ((ε i (t₀ i)) ⁻¹' A i) =
      ∏ r ∈ slice i, P ((fun ω ↦ ε i (t₀ i) ω r) ⁻¹' sets (i, r)) := fun i _ ↦ by
    have hcoord := iIndepFun_coords_of_hasLaw_isoGaussian (h.hasLaw_residual i (t₀ i))
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hcoord
    have heq : (ε i (t₀ i)) ⁻¹' A i =
        ⋂ r ∈ slice i, (fun ω ↦ ε i (t₀ i) ω r) ⁻¹' sets (i, r) := by
      ext ω; simp [A]
    rw [heq]
    refine hcoord (slice i) (sets := fun r ↦ sets (i, r)) fun r hr ↦ ?_
    rcases Finset.mem_image.mp hr with ⟨⟨i', r'⟩, hp, hr'⟩
    rcases Finset.mem_filter.mp hp with ⟨hpS, hi'⟩
    simp only at hi' hr'
    subst hi'; subst hr'
    exact hsets (i', r') hpS
  rw [Finset.prod_congr rfl hinner,
    (Finset.prod_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem Prod.fst hp) _).symm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  symm
  refine Finset.prod_bij (fun p _ ↦ p.2) (fun p hp ↦ Finset.mem_image_of_mem Prod.snd hp)
    (fun p₁ hp₁ p₂ hp₂ h2 ↦
      Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2)
    (fun r hr ↦ by rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
    (fun ⟨i', r'⟩ hp ↦ by have h1 := (Finset.mem_filter.mp hp).2; simp only at h1; subst h1; rfl)

private theorem iIndepFun_congr_ae {ι : Type*} {β : ι → Type*} {m : ∀ i, MeasurableSpace (β i)}
    {f g : ∀ i, Ω → β i} (hf : iIndepFun f P) (hfg : ∀ i, f i =ᵐ[P] g i) :
    iIndepFun g P := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hsets
  have hcomp : ∀ i ∈ S, P (g i ⁻¹' sets i) = P (f i ⁻¹' sets i) := fun i _ ↦
    measure_congr (by
      filter_upwards [hfg i] with ω hω
      simp only [Set.mem_preimage, hω])
  have hinter : P (⋂ i ∈ S, g i ⁻¹' sets i) = P (⋂ i ∈ S, f i ⁻¹' sets i) := by
    refine measure_congr ?_
    filter_upwards [(ae_ball_iff S.countable_toSet).mpr fun i _ ↦ hfg i] with ω hω
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun hg i hi ↦ (hω i hi).symm ▸ hg i hi, fun hf' i hi ↦ (hω i hi) ▸ hf' i hi⟩
  rw [hinter, Finset.prod_congr rfl hcomp]
  exact hf S hsets

private theorem hasLaw_const_add_residual_coord
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (c : ℝ) (i : I) (t : T i) (r : R) :
    HasLaw (fun ω ↦ c + ε i t ω r) (gaussianReal c (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P := by
  have hS : (σ ^ 2 • (1 : Matrix R R ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (sq_nonneg σ)
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ R)) hS (i := r)
  have hvar : ((σ ^ 2 • (1 : Matrix R R ℝ)) r r).toNNReal = NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
    ext; simp [sq_nonneg σ]
  have heval : HasLaw (fun x : EuclideanSpace ℝ R ↦ x r)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) (multivariateGaussian 0 (σ ^ 2 • 1)) :=
    { aemeasurable := (EuclideanSpace.proj r).continuous.aemeasurable
      map_eq := by rw [← hvar]; exact hmp.map_eq }
  have hshift : HasLaw (fun x : ℝ ↦ c + x) (gaussianReal c (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    { aemeasurable := (measurable_const_add c).aemeasurable
      map_eq := by
        have hg := TauCeti.Probability.gaussianReal_map_const_add_const_mul
          0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) c 1
        have h1 : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg (1 : ℝ)) = 1 := by ext; norm_num
        simpa [h1] using hg }
  simpa [Function.comp_def] using hshift.comp (heval.comp (h.hasLaw_residual i t))

end PrivateHelpers

/-! ### Proposition 1: Marginal mean and covariance structure -/

section Proposition1

universe uI uR uT

variable {I : Type uI} {P_cov : Type*} {R : Type uR} {Ω : Type*} {T : I → Type uT}
variable [Fintype P_cov] [Fintype R] [DecidableEq R] [MeasurableSpace Ω]
variable {P : Measure Ω} {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
variable {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
variable {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
variable {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}

/-- Vector marginal mean of the hierarchical longitudinal spatial normative model:
$\mathbb{E}[\bm{Y}_{it} \mid \bm{X}_{it}] = \bm{B}^\top \bm{X}_{it}$. -/
theorem marginalMean_vector [IsProbabilityMeasure P]
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) (t : T i) :
    ∫ ω, Y i t ω ∂P = normativeVectorMean B (X i t) := by
  have hb : Integrable (fun ω ↦ b i ω • onesVec R) P :=
    ((memLp_intercept h i).integrable one_le_two).smul_const (onesVec R)
  have hu : Integrable (u i) P := (memLp_deviation h i).integrable one_le_two
  have hε : Integrable (ε i t) P := (memLp_residual h i t).integrable one_le_two
  have hc : Integrable (fun _ : Ω ↦ normativeVectorMean B (X i t)) P := integrable_const _
  have h1 : ∫ ω, Y i t ω ∂P =
      ∫ ω, (normativeVectorMean B (X i t) + b i ω • onesVec R + u i ω) + ε i t ω ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ h.response_eq i t ω)
  rw [h1, integral_add ((hc.fun_add hb).fun_add hu) hε, integral_add (hc.fun_add hb) hu,
    integral_add hc hb, integral_const, probReal_univ, one_smul, integral_smul_const,
    integral_intercept h i, zero_smul,
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian (h.hasLaw_deviation i),
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian (h.hasLaw_residual i t)]
  simp

/-- Scalar marginal mean of the hierarchical longitudinal spatial normative model:
$\mathbb{E}[Y_{itr} \mid \bm{X}_{it}] = \bm{X}_{it}^\top \bm{\beta}_r$. -/
theorem marginalMean_scalar [IsProbabilityMeasure P]
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) (t : T i) (r : R) :
    ∫ ω, Y i t ω r ∂P = normativeScalarMean (fun k ↦ B k r) (X i t) := by
  have hb : Integrable (b i) P := (memLp_intercept h i).integrable one_le_two
  have hu : Integrable (fun ω ↦ u i ω r) P := (memLp_deviation_coord h i r).integrable one_le_two
  have hε : Integrable (fun ω ↦ ε i t ω r) P :=
    (memLp_residual_coord h i t r).integrable one_le_two
  have hc : Integrable (fun _ : Ω ↦ normativeScalarMean (fun k ↦ B k r) (X i t)) P :=
    integrable_const _
  have h1 : ∫ ω, Y i t ω r ∂P =
      ∫ ω, (normativeScalarMean (fun k ↦ B k r) (X i t) + b i ω + u i ω r) + ε i t ω r ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [h.response_eq i t ω, normativeVectorResponse_apply, normativeScalarResponse_def])
  rw [h1, integral_add ((hc.fun_add hb).fun_add hu) hε, integral_add (hc.fun_add hb) hu,
    integral_add hc hb, integral_const, probReal_univ, one_smul, integral_intercept h i,
    integral_deviation_coord h i r, integral_residual_coord h i t r]
  ring

/-- General marginal covariance formula of the hierarchical longitudinal spatial normative model
for any two observations $(i, t, r)$ and $(j, s, \ell)$:
$\mathrm{Cov}(Y_{itr}, Y_{js\ell} \mid \bm{X}) = \mathbf{1}(i = j)\sigma_b^2
+ \mathbf{1}(i = j)\tau_u^2 [\bm{Q}(\rho)^{-1}]_{r\ell}
+ \mathbf{1}(i = j, t = s, r = \ell)\sigma^2$. -/
theorem marginalCovariance [IsProbabilityMeasure P] [DecidableEq I] [∀ k, DecidableEq (T k)]
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i j : I) (t : T i) (s : T j)
    (r l : R) :
    cov[fun ω ↦ Y i t ω r, fun ω ↦ Y j s ω l; P] =
      (if i = j then σ_b ^ 2 else 0) +
      (if i = j then τ_u ^ 2 * (carPrecision W ρ)⁻¹ r l else 0) +
      (if hij : i = j then if (hij ▸ t) = s ∧ r = l then σ ^ 2 else 0 else 0) := by
  have hYi : (fun ω ↦ Y i t ω r) =
      (fun _ : Ω ↦ normativeScalarMean (fun k ↦ B k r) (X i t)) +
        ((b i + fun ω ↦ u i ω r) + fun ω ↦ ε i t ω r) := by
    funext ω
    rw [h.response_eq i t ω, normativeVectorResponse_apply, normativeScalarResponse_def]
    simp only [Pi.add_apply]; ring
  have hYj : (fun ω ↦ Y j s ω l) =
      (fun _ : Ω ↦ normativeScalarMean (fun k ↦ B k l) (X j s)) +
        ((b j + fun ω ↦ u j ω l) + fun ω ↦ ε j s ω l) := by
    funext ω
    rw [h.response_eq j s ω, normativeVectorResponse_apply, normativeScalarResponse_def]
    simp only [Pi.add_apply]; ring
  have hbi := memLp_intercept h i; have hbj := memLp_intercept h j
  have hui := memLp_deviation_coord h i r; have huj := memLp_deviation_coord h j l
  have hεi := memLp_residual_coord h i t r; have hεj := memLp_residual_coord h j s l
  have hci : MemLp (fun _ : Ω ↦ normativeScalarMean (fun k ↦ B k r) (X i t)) 2 P := memLp_const _
  have hcj : MemLp (fun _ : Ω ↦ normativeScalarMean (fun k ↦ B k l) (X j s)) 2 P := memLp_const _
  have hYim := (hbi.add hui).add hεi; have hYjm := (hbj.add huj).add hεj
  have hbu : cov[b i, fun ω ↦ u j ω l; P] = 0 :=
    (indepFun_intercept_deviation_coord h i j l).covariance_eq_zero hbi huj
  have hub : cov[fun ω ↦ u i ω r, b j; P] = 0 := by
    rw [covariance_comm]
    exact (indepFun_intercept_deviation_coord h j i r).covariance_eq_zero hbj hui
  have hbε : cov[b i, fun ω ↦ ε j s ω l; P] = 0 :=
    (indepFun_intercept_residual_coord h i j s l).covariance_eq_zero hbi hεj
  have hεb : cov[fun ω ↦ ε i t ω r, b j; P] = 0 := by
    rw [covariance_comm]
    exact (indepFun_intercept_residual_coord h j i t r).covariance_eq_zero hbj hεi
  have huε : cov[fun ω ↦ u i ω r, fun ω ↦ ε j s ω l; P] = 0 :=
    (indepFun_deviation_coord_residual_coord h i j s r l).covariance_eq_zero hui hεj
  have hεu : cov[fun ω ↦ ε i t ω r, fun ω ↦ u j ω l; P] = 0 := by
    rw [covariance_comm]
    exact (indepFun_deviation_coord_residual_coord h j i t l r).covariance_eq_zero huj hεi
  rw [hYi, hYj, covariance_add_left hci hYim (hcj.add hYjm), covariance_const_left, zero_add,
    covariance_add_right hYim hcj hYjm, covariance_const_right, zero_add,
    covariance_add_left (hbi.add hui) hεi hYjm, covariance_add_left hbi hui hYjm,
    covariance_add_right hbi (hbj.add huj) hεj, covariance_add_right hbi hbj huj,
    covariance_add_right hui (hbj.add huj) hεj, covariance_add_right hui hbj huj,
    covariance_add_right hεi (hbj.add huj) hεj, covariance_add_right hεi hbj huj,
    hbu, hub, hbε, hεb, huε, hεu,
    covariance_intercept h i j, covariance_deviation_coord h i j r l,
    covariance_residual_coord h i j t s r l]
  ring

/-- Same-subject marginal covariance decomposition across visits $t, s$ and regions $r, \ell$. -/
theorem marginalCovariance_same_subject [IsProbabilityMeasure P]
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) [DecidableEq (T i)]
    (t s : T i) (r l : R) :
    cov[fun ω ↦ Y i t ω r, fun ω ↦ Y i s ω l; P] =
      σ_b ^ 2 + τ_u ^ 2 * (carPrecision W ρ)⁻¹ r l + (if t = s ∧ r = l then σ ^ 2 else 0) := by
  classical
  rw [marginalCovariance h i i t s r l]
  by_cases hts : t = s <;> by_cases hrl : r = l <;> simp [hts, hrl]

/-- Cross-subject marginal covariance vanishes for distinct subjects $i \ne j$. -/
theorem marginalCovariance_ne_subject [IsProbabilityMeasure P]
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) {i j : I} (hij : i ≠ j)
    (t : T i) (s : T j) (r l : R) :
    cov[fun ω ↦ Y i t ω r, fun ω ↦ Y j s ω l; P] = 0 := by
  classical
  simpa [hij] using marginalCovariance h i j t s r l

/-- Marginal variance of a single regional observation $Y_{itr}$:
$\mathrm{Var}(Y_{itr} \mid \bm{X}_{it}) = \sigma_b^2 + \tau_u^2 [\bm{Q}(\rho)^{-1}]_{rr}
+ \sigma^2$. -/
theorem marginalVariance [IsProbabilityMeasure P]
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (i : I) (t : T i) (r : R) :
    Var[fun ω ↦ Y i t ω r; P] = σ_b ^ 2 + τ_u ^ 2 * (carPrecision W ρ)⁻¹ r r + σ ^ 2 := by
  classical
  have hae : AEMeasurable (fun ω ↦ Y i t ω r) P := by
    have hresp : (fun ω ↦ Y i t ω r) = fun ω ↦
        normativeScalarMean (fun k ↦ B k r) (X i t) + b i ω + u i ω r + ε i t ω r := by
      funext ω
      rw [h.response_eq i t ω, normativeVectorResponse_apply, normativeScalarResponse_def]
    rw [hresp]
    exact ((aemeasurable_const.add (h.hasLaw_intercept i).aemeasurable).add
      ((EuclideanSpace.proj r).continuous.measurable.comp_aemeasurable
        (h.hasLaw_deviation i).aemeasurable)).add
      ((EuclideanSpace.proj r).continuous.measurable.comp_aemeasurable
        (h.hasLaw_residual i t).aemeasurable)
  rw [← covariance_self hae]
  simpa using marginalCovariance_same_subject h i t t r r

end Proposition1

/-! ### Supplementary Proposition S1: Nested submodel reductions -/

section NonparametricDef

/-- Nonparametric cross-sectional regional normative response obtained by replacing the linear
regional mean $\bm{X}_{it}^\top \bm{\beta}_r$ with an arbitrary region-specific mean function
$f_r(\bm{X}_{i, t_0(i)})$ plus independent visit residual $\varepsilon_{i, t_0(i), r}$. -/
def nonparametricResponse {I P_cov R Ω : Type*} {T : I → Type*} (f : R → (P_cov → ℝ) → ℝ)
    (X : (i : I) → T i → P_cov → ℝ) (t₀ : ∀ i : I, T i)
    (ε : (i : I) → T i → Ω → EuclideanSpace ℝ R) (i : I) (r : R) (ω : Ω) : ℝ :=
  f r (X i (t₀ i)) + ε i (t₀ i) ω r

theorem nonparametricResponse_def {I P_cov R Ω : Type*} {T : I → Type*} (f : R → (P_cov → ℝ) → ℝ)
    (X : (i : I) → T i → P_cov → ℝ) (t₀ : ∀ i : I, T i)
    (ε : (i : I) → T i → Ω → EuclideanSpace ℝ R) (i : I) (r : R) :
    nonparametricResponse f X t₀ ε i r = fun ω ↦ f r (X i (t₀ i)) + ε i (t₀ i) ω r := by
  funext ω
  rw [nonparametricResponse]

@[simp]
theorem nonparametricResponse_apply {I P_cov R Ω : Type*} {T : I → Type*}
    (f : R → (P_cov → ℝ) → ℝ) (X : (i : I) → T i → P_cov → ℝ) (t₀ : ∀ i : I, T i)
    (ε : (i : I) → T i → Ω → EuclideanSpace ℝ R) (i : I) (r : R) (ω : Ω) :
    nonparametricResponse f X t₀ ε i r ω = f r (X i (t₀ i)) + ε i (t₀ i) ω r := by
  rw [nonparametricResponse]

end NonparametricDef

section NestedSubmodels

universe uI uR uT

variable {I : Type uI} {P_cov : Type*} {R : Type uR} {Ω : Type*} {T : I → Type uT}
variable [Fintype P_cov] [Fintype R] [DecidableEq R] [MeasurableSpace Ω]
variable {P : Measure Ω} {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
variable {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
variable {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
variable {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}

/-- When $\tau_u = 0$, every subject's latent spatial deviation vector $\bm{u}_i$ vanishes almost
surely. -/
theorem deviation_ae_eq_zero_of_tau_eq_zero
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hτ : τ_u = 0) (i : I) :
    u i =ᵐ[P] 0 := by
  have hu := h.hasLaw_deviation i
  rw [hτ, zero_pow two_ne_zero, zero_smul,
    TauCeti.Probability.multivariateGaussian_zero_right] at hu
  exact ae_eq_const_of_hasLaw_dirac hu

/-- When $\tau_u = 0$, every regional spatial deviation coordinate $u_{ir}$ vanishes almost
surely. -/
theorem deviation_coord_ae_eq_zero_of_tau_eq_zero
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hτ : τ_u = 0) (i : I) (r : R) :
    (fun ω ↦ u i ω r) =ᵐ[P] 0 := by
  filter_upwards [deviation_ae_eq_zero_of_tau_eq_zero h hτ i] with ω hω
  simp [hω]

/-- Longitudinal non-spatial vector reduction: when $\tau_u = 0$,
$\bm{Y}_{it} = \bm{B}^\top \bm{X}_{it} + b_i \bm{1}_R + \bm{\varepsilon}_{it}$ almost surely. -/
theorem response_ae_eq_of_tau_eq_zero
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hτ : τ_u = 0) (i : I) (t : T i) :
    Y i t =ᵐ[P] fun ω ↦ normativeVectorMean B (X i t) + b i ω • onesVec R + ε i t ω := by
  filter_upwards [deviation_ae_eq_zero_of_tau_eq_zero h hτ i] with ω hω
  rw [h.response_eq i t ω, normativeVectorResponse_def]
  simp [hω]

/-- Longitudinal non-spatial scalar reduction: when $\tau_u = 0$,
$Y_{itr} = \bm{X}_{it}^\top \bm{\beta}_r + b_i + \varepsilon_{itr}$ almost surely. -/
theorem response_scalar_ae_eq_of_tau_eq_zero
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hτ : τ_u = 0) (i : I) (t : T i)
    (r : R) :
    (fun ω ↦ Y i t ω r) =ᵐ[P]
      fun ω ↦ normativeScalarMean (fun k ↦ B k r) (X i t) + b i ω + ε i t ω r := by
  filter_upwards [deviation_coord_ae_eq_zero_of_tau_eq_zero h hτ i r] with ω hω
  rw [h.response_eq i t ω, normativeVectorResponse_apply, normativeScalarResponse_def]
  simp only [Pi.zero_apply] at hω
  rw [hω, add_zero]

/-- Marginal covariance under the longitudinal non-spatial reduction ($\tau_u = 0$), retaining only
subject-intercept and residual variance components. -/
theorem marginalCovariance_of_tau_eq_zero [IsProbabilityMeasure P] [DecidableEq I]
    [∀ k, DecidableEq (T k)] (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hτ : τ_u = 0)
    (i j : I) (t : T i) (s : T j) (r l : R) :
    cov[fun ω ↦ Y i t ω r, fun ω ↦ Y j s ω l; P] =
      (if i = j then σ_b ^ 2 else 0) +
      (if hij : i = j then if (hij ▸ t) = s ∧ r = l then σ ^ 2 else 0 else 0) := by
  rw [marginalCovariance h i j t s r l, hτ]; simp

/-- When $\sigma_b = 0$, every subject's random intercept $b_i$ vanishes almost surely. -/
theorem intercept_ae_eq_zero_of_sigma_b_eq_zero
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hσb : σ_b = 0) (i : I) :
    b i =ᵐ[P] 0 := by
  have hzero : NNReal.mk (σ_b ^ 2) (sq_nonneg σ_b) = 0 := by ext; simp [hσb]
  have hb : HasLaw (b i) (Measure.dirac (0 : ℝ)) P := by
    have h1 := h.hasLaw_intercept i
    have h2 : gaussianReal (0 : ℝ) (NNReal.mk (σ_b ^ 2) (sq_nonneg σ_b)) = Measure.dirac 0 := by
      rw [hzero, gaussianReal_zero_var]
    exact h2 ▸ h1
  exact ae_eq_const_of_hasLaw_dirac hb

/-- Spatial-only vector reduction: when $\sigma_b = 0$,
$\bm{Y}_{it} = \bm{B}^\top \bm{X}_{it} + \bm{u}_i + \bm{\varepsilon}_{it}$ almost surely. -/
theorem response_ae_eq_of_sigma_b_eq_zero
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hσb : σ_b = 0) (i : I) (t : T i) :
    Y i t =ᵐ[P] fun ω ↦ normativeVectorMean B (X i t) + u i ω + ε i t ω := by
  filter_upwards [intercept_ae_eq_zero_of_sigma_b_eq_zero h hσb i] with ω hω
  rw [h.response_eq i t ω, normativeVectorResponse_def]
  simp only [Pi.zero_apply] at hω
  simp [hω]

/-- Spatial-only scalar reduction: when $\sigma_b = 0$,
$Y_{itr} = \bm{X}_{it}^\top \bm{\beta}_r + u_{ir} + \varepsilon_{itr}$ almost surely. -/
theorem response_scalar_ae_eq_of_sigma_b_eq_zero
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hσb : σ_b = 0) (i : I) (t : T i)
    (r : R) :
    (fun ω ↦ Y i t ω r) =ᵐ[P]
      fun ω ↦ normativeScalarMean (fun k ↦ B k r) (X i t) + u i ω r + ε i t ω r := by
  filter_upwards [intercept_ae_eq_zero_of_sigma_b_eq_zero h hσb i] with ω hω
  rw [h.response_eq i t ω, normativeVectorResponse_apply, normativeScalarResponse_def]
  simp only [Pi.zero_apply] at hω
  rw [hω, add_zero]

/-- Marginal covariance under the spatial-only reduction ($\sigma_b = 0$), where dependence across
regions is induced solely by the CAR spatial deviation process $\bm{u}_i$. -/
theorem marginalCovariance_of_sigma_b_eq_zero [IsProbabilityMeasure P] [DecidableEq I]
    [∀ k, DecidableEq (T k)] (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hσb : σ_b = 0)
    (i j : I) (t : T i) (s : T j) (r l : R) :
    cov[fun ω ↦ Y i t ω r, fun ω ↦ Y j s ω l; P] =
      (if i = j then τ_u ^ 2 * (carPrecision W ρ)⁻¹ r l else 0) +
      (if hij : i = j then if (hij ▸ t) = s ∧ r = l then σ ^ 2 else 0 else 0) := by
  rw [marginalCovariance h i j t s r l, hσb]; simp

/-- Cross-sectional vector reduction: when $\tau_u = 0$ and $\sigma_b = 0$,
$\bm{Y}_{it} = \bm{B}^\top \bm{X}_{it} + \bm{\varepsilon}_{it}$ almost surely. -/
theorem response_ae_eq_of_tau_sigma_b_eq_zero
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hτ : τ_u = 0) (hσb : σ_b = 0)
    (i : I) (t : T i) :
    Y i t =ᵐ[P] fun ω ↦ normativeVectorMean B (X i t) + ε i t ω := by
  filter_upwards [deviation_ae_eq_zero_of_tau_eq_zero h hτ i,
    intercept_ae_eq_zero_of_sigma_b_eq_zero h hσb i] with ω hu hb
  rw [h.response_eq i t ω, normativeVectorResponse_def]
  simp only [Pi.zero_apply] at hu hb
  simp [hu, hb]

/-- Marginal Gaussian law of each regional response $Y_{itr}$ when $\tau_u = 0$ and
$\sigma_b = 0$: $Y_{itr} \sim \mathcal{N}(\bm{X}_{it}^\top \bm{\beta}_r, \sigma^2)$. -/
theorem hasLaw_response_coord_of_tau_sigma_b_eq_zero
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hτ : τ_u = 0) (hσb : σ_b = 0)
    (i : I) (t : T i) (r : R) :
    HasLaw (fun ω ↦ Y i t ω r)
      (gaussianReal (normativeScalarMean (fun k ↦ B k r) (X i t)) ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  have hae : (fun ω ↦ Y i t ω r) =ᵐ[P]
      fun ω ↦ normativeScalarMean (fun k ↦ B k r) (X i t) + ε i t ω r := by
    filter_upwards [response_ae_eq_of_tau_sigma_b_eq_zero h hτ hσb i t] with ω hω
    simpa [normativeVectorMean_apply] using congr_arg (fun v : EuclideanSpace ℝ R ↦ v r) hω
  exact (hasLaw_const_add_residual_coord h
    (normativeScalarMean (fun k ↦ B k r) (X i t)) i t r).congr hae

/-- Marginal covariance under the independent cross-sectional regional reduction
($\tau_u = \sigma_b = 0$ and single visit per subject): only identical subject–region pairs have
nonzero covariance $\sigma^2$. -/
theorem marginalCovariance_of_crossSectional [IsProbabilityMeasure P] [DecidableEq I]
    [∀ k, Subsingleton (T k)] (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u = 0) (hσb : σ_b = 0) (i j : I) (t : T i) (s : T j) (r l : R) :
    cov[fun ω ↦ Y i t ω r, fun ω ↦ Y j s ω l; P] = if i = j ∧ r = l then σ ^ 2 else 0 := by
  classical
  rw [marginalCovariance h i j t s r l, hτ, hσb]
  by_cases hij : i = j
  · subst hij
    have hts : t = s := Subsingleton.elim t s
    by_cases hrl : r = l <;> simp [hts, hrl]
  · simp [hij]

/-- Under $\tau_u = 0$ and $\sigma_b = 0$, the single-visit regional responses $Y_{i, t_0(i), r}$
are mutually independent across all subjects $i$ and regions $r$. -/
theorem iIndepFun_response_of_crossSectional
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (hτ : τ_u = 0) (hσb : σ_b = 0)
    (t₀ : ∀ i : I, T i) :
    iIndepFun (fun p : I × R ↦ fun ω ↦ Y p.1 (t₀ p.1) ω p.2) P := by
  have hind_shift :
      iIndepFun (fun p : I × R ↦ fun ω ↦
        normativeScalarMean (fun k ↦ B k p.2) (X p.1 (t₀ p.1)) + ε p.1 (t₀ p.1) ω p.2) P :=
    (iIndepFun_residual_coords h t₀).comp
      (fun p x ↦ normativeScalarMean (fun k ↦ B k p.2) (X p.1 (t₀ p.1)) + x)
      (fun _ ↦ measurable_const_add _)
  refine iIndepFun_congr_ae hind_shift fun p ↦ ?_
  filter_upwards [response_ae_eq_of_tau_sigma_b_eq_zero h hτ hσb p.1 (t₀ p.1)] with ω hω
  simpa [normativeVectorMean_apply] using
    (congr_arg (fun v : EuclideanSpace ℝ R ↦ v p.2) hω).symm

/-- Marginal Gaussian law of each nonparametric regional normative response:
$Y^{\mathrm{np}}_{ir} \sim \mathcal{N}(f_r(\bm{X}_{i, t_0(i)}), \sigma^2)$. -/
theorem hasLaw_nonparametricResponse (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (f : R → (P_cov → ℝ) → ℝ) (t₀ : ∀ i : I, T i) (i : I) (r : R) :
    HasLaw (nonparametricResponse f X t₀ ε i r)
      (gaussianReal (f r (X i (t₀ i))) ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  rw [nonparametricResponse_def]
  exact hasLaw_const_add_residual_coord h (f r (X i (t₀ i))) i (t₀ i) r

/-- Mutual independence across all subjects and regions of the nonparametric cross-sectional
regional normative responses. -/
theorem iIndepFun_nonparametricResponse
    (h : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y) (f : R → (P_cov → ℝ) → ℝ)
    (t₀ : ∀ i : I, T i) :
    iIndepFun (fun p : I × R ↦ nonparametricResponse f X t₀ ε p.1 p.2) P := by
  have hcomp := (iIndepFun_residual_coords h t₀).comp
    (fun p x ↦ f p.2 (X p.1 (t₀ p.1)) + x) (fun _ ↦ measurable_const_add _)
  simpa only [nonparametricResponse_def, Function.comp_def] using hcomp

end NestedSubmodels

/-! ### Summary metric properties -/

section SummaryMetrics

/-- Subject-level deviation burden $A_i^{(m)}$ is always nonnegative. -/
theorem abnormalityBurden_nonneg {L : Type*} [Fintype L] (Z : L → ℝ) (m : ℕ) :
    0 ≤ abnormalityBurden Z m := by
  rw [abnormalityBurden_def]
  refine div_nonneg (List.sum_nonneg fun x hx ↦ ?_) (Nat.cast_nonneg m)
  have hx' := List.mem_of_mem_take hx
  rw [Multiset.mem_sort] at hx'
  rcases Multiset.mem_map.mp hx' with ⟨l, _, rfl⟩
  exact abs_nonneg (Z l)

/-- Subject-level deviation burden vanishes identically when all standardized scores are zero. -/
theorem abnormalityBurden_zero {L : Type*} [Fintype L] (m : ℕ) :
    abnormalityBurden (fun _ : L ↦ (0 : ℝ)) m = 0 := by
  rw [abnormalityBurden_def]
  have hsum : (((Finset.univ.val.map fun _ : L ↦ |(0 : ℝ)|).sort (· ≥ ·)).take m).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    have hx' := List.mem_of_mem_take hx
    rw [Multiset.mem_sort] at hx'
    rcases Multiset.mem_map.mp hx' with ⟨_, _, rfl⟩
    simp
  rw [hsum, zero_div]

private theorem list_sum_le_length_mul {xs : List ℝ} {M : ℝ} (h : ∀ x ∈ xs, x ≤ M) :
    xs.sum ≤ (xs.length : ℝ) * M := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : a ≤ M := h a List.mem_cons_self
    have htl : tl.sum ≤ (tl.length : ℝ) * M := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    linarith

/-- Subject-level deviation burden is bounded above by any nonnegative uniform bound $M$ on the
absolute standardized scores $|Z_\ell|$. -/
theorem abnormalityBurden_le_of_forall_abs_le {L : Type*} [Fintype L] (Z : L → ℝ) (m : ℕ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ l : L, |Z l| ≤ M) :
    abnormalityBurden Z m ≤ M := by
  rw [abnormalityBurden_def]
  by_cases hm : m = 0
  · subst hm; simpa using hM0
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [div_le_iff₀ hm_pos, mul_comm]
    let xs : List ℝ := ((Finset.univ.val.map fun l ↦ |Z l|).sort (· ≥ ·)).take m
    have hlen : (xs.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast List.length_take_le m _
    have hsum_le : xs.sum ≤ (xs.length : ℝ) * M := by
      refine list_sum_le_length_mul fun x hx ↦ ?_
      have hx' := List.mem_of_mem_take hx
      rw [Multiset.mem_sort] at hx'
      rcases Multiset.mem_map.mp hx' with ⟨l, _, rfl⟩
      exact hM l
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hlen hM0)

/-- Subject-level deviation burden is bounded above by the maximum absolute standardized deviation
score $\max_\ell |Z_\ell|$. -/
theorem abnormalityBurden_le_sup {L : Type*} [Fintype L] [Nonempty L] (Z : L → ℝ) (m : ℕ) :
    abnormalityBurden Z m ≤ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ |Z l|) := by
  obtain ⟨l₀⟩ := ‹Nonempty L›
  have hM0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ |Z l|) :=
    (abs_nonneg (Z l₀)).trans (Finset.le_sup' (f := fun l ↦ |Z l|) (Finset.mem_univ l₀))
  exact abnormalityBurden_le_of_forall_abs_le Z m hM0 fun l ↦
    Finset.le_sup' (f := fun l ↦ |Z l|) (Finset.mem_univ l)

/-- Deviation-map mean squared error is always nonnegative. -/
theorem mapMSE_nonneg {I R : Type*} [Fintype I] [Fintype R]
    (u_hat u_true : I → EuclideanSpace ℝ R) :
    0 ≤ mapMSE u_hat u_true := by
  rw [mapMSE_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- For nonempty subject and region sets, deviation-map mean squared error vanishes if and only if
the estimated deviation maps match the true deviation maps identically. -/
theorem mapMSE_eq_zero_iff {I R : Type*} [Fintype I] [Fintype R] [Nonempty I] [Nonempty R]
    (u_hat u_true : I → EuclideanSpace ℝ R) :
    mapMSE u_hat u_true = 0 ↔ u_hat = u_true := by
  rw [mapMSE_def]
  have hden : (0 : ℝ) < (Fintype.card I : ℝ) * (Fintype.card R : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [div_eq_zero_iff, or_iff_left hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))))
  · intro h i _
    simp [h]

end SummaryMetrics

/-! ### Concrete 4-region cycle graph and non-vacuity witness -/

section ConcreteWitness

/-- Four-region cycle graph $C_4$ on `Fin 4`, in which every region has exactly two adjacent
neighbors and no region is isolated. -/
@[expose] def cycle4Graph : SimpleGraph (Fin 4) where
  Adj a b := a + 1 = b ∨ b + 1 = a
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> revert h <;> decide⟩

instance instDecidableRelCycle4GraphAdj : DecidableRel cycle4Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a + 1 = b ∨ b + 1 = a))

theorem cycle4Graph_adj_iff (a b : Fin 4) :
    cycle4Graph.Adj a b ↔ a + 1 = b ∨ b + 1 = a :=
  Iff.rfl

/-- Every vertex in the four-region cycle graph $C_4$ has row-sum degree $2$. -/
theorem cycle4Graph_adjMatrix_row_sum (r : Fin 4) :
    ∑ s : Fin 4, cycle4Graph.adjMatrix ℝ r s = 2 := by
  fin_cases r <;>
    (rw [Fin.sum_univ_four]
     simp [SimpleGraph.adjMatrix, cycle4Graph_adj_iff]
     norm_num)

/-- The spatial dependence parameter $\rho = 1/2$ lies in the admissible CAR parameter space of
the four-region cycle graph $C_4$. -/
theorem mem_admissibleRho_cycle4 :
    (1 / 2 : ℝ) ∈ admissibleRho (cycle4Graph.adjMatrix ℝ) := by
  refine mem_admissibleRho_of_abs_lt_one (SimpleGraph.isSymm_adjMatrix cycle4Graph)
    (fun r s ↦ by by_cases h : cycle4Graph.Adj r s <;> simp [SimpleGraph.adjMatrix, h])
    (fun r ↦ by rw [cycle4Graph_adjMatrix_row_sum r]; norm_num) (by norm_num)

/-- Explicit nonzero regression coefficient matrix $\bm{B} \in \mathbb{R}^{2 \times 4}$ for the
four-region witness. -/
def witnessBeta : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, -1, 2], ![0, 1, 1, -1]]

theorem witnessBeta_ne_zero : witnessBeta ≠ 0 := by
  intro h
  have h00 : witnessBeta 0 0 = 0 := congr_fun (congr_fun h 0) 0
  simp [witnessBeta] at h00

/-- Explicit nonzero longitudinal covariate design $\bm{X}_{it} \in \mathbb{R}^2$ for two subjects
and three visits. -/
def witnessCovariates : (i : Fin 2) → Fin 3 → Fin 2 → ℝ :=
  fun i t k ↦ (i.val + 1 : ℝ) + (t.val : ℝ) * (k.val + 1 : ℝ)

theorem witnessCovariates_ne_zero : witnessCovariates ≠ 0 := by
  intro h
  have h000 : witnessCovariates 0 0 0 = 0 := congr_fun (congr_fun (congr_fun h 0) 0) 0
  simp [witnessCovariates] at h000

/-- Unconditional non-vacuity witness: there exists a probability space realizing
`NormativeHierarchy` on the four-region cycle graph $C_4$ with $2$ subjects, $3$ visits per
subject, $2$ covariates, $\rho = 1/2$, $\sigma_b = 1$, $\tau_u = 2$, $\sigma = 1/2$, and explicit
nonzero regression coefficients and covariates. -/
theorem exists_normativeHierarchy_cycle4_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (b : Fin 2 → Ω → ℝ) (u : Fin 2 → Ω → EuclideanSpace ℝ (Fin 4))
      (ε Y : (i : Fin 2) → Fin 3 → Ω → EuclideanSpace ℝ (Fin 4)),
      NormativeHierarchy P (cycle4Graph.adjMatrix ℝ) (1 / 2) witnessBeta witnessCovariates
        1 2 (1 / 2) b u ε Y :=
  exists_normativeHierarchy (T := fun _ : Fin 2 ↦ Fin 3) mem_admissibleRho_cycle4
    witnessBeta witnessCovariates 1 2 (1 / 2)

end ConcreteWitness

end Papers.arxiv_2605_14565
