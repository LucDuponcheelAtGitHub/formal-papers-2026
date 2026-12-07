module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kawano, Paul A. Parker, and
   Zehang Richard Li, "On Data Thinning for Model Validation in Small Area Estimation",
   arXiv:2604.04141 (v3), https://arxiv.org/abs/2604.04141. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04141.FayHerriotThinning

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# The Fay--Herriot Thinning Gap and Monotonicity

Formalization of Section 3.3, Appendix C,
and Appendix D of Sho Kawano, Paul A. Parker, and
Zehang Richard Li, *On Data Thinning for Model Validation in Small Area Estimation*
(`arXiv:2604.04141v3`), proving under standard Lean axioms:

- Gaussian prediction-error law, cross-area independence, and Prasad--Rao `g_{1i}` MSE formulas
  for known-parameter Fay--Herriot estimators under both full and thinned data;
- Proposition `\label{prop:thinning_gap}` and its diagnostic shrinkage-squared upper bound;
- Direct Prasad--Rao `g_{1i} + g_{2i}` MSE decomposition for the estimated-`\beta`
  (known-`\sigma^2`) BLUP estimator, Proposition `\label{prop:thinning_gap2}`, and its
  intercept-only simplification;
- Corollary `\label{cor:thinning_gap_monotone}`: strict monotonic decrease of the thinning gap in
  `\epsilon` via Loewner comparison of weighted precision matrices and shrinkage monotonicity;
- A concrete two-area joint non-vacuity check instantiating all main results together.

## Main declarations

- `Papers.arxiv_2604_04141.fhKnownTrainEstimator`,
  `Papers.arxiv_2604_04141.hasLaw_fhKnownTrain_sub_fhTrueTheta`,
  `Papers.arxiv_2604_04141.iIndepFun_fhKnownTrain_sub_fhTrueTheta`,
  `Papers.arxiv_2604_04141.fhKnownAreaGap`,
  `Papers.arxiv_2604_04141.fhKnownThinnedMSE_sub_fhFullMSE`: known-parameter prediction error
  distribution, cross-area independence, and Proposition `\label{prop:thinning_gap}`.
- `Papers.arxiv_2604_04141.fhBlupTrainEstimator`,
  `Papers.arxiv_2604_04141.integral_fhBlupTrain_sub_sq`,
  `Papers.arxiv_2604_04141.fhBlupThinnedMSE_sub_fhFullMSE`,
  `Papers.arxiv_2604_04141.fhBlupThinnedMSE_sub_fhFullMSE_intercept`: BLUP Prasad--Rao MSE
  decomposition, Proposition `\label{prop:thinning_gap2}`, and intercept-only simplification.
- `Papers.arxiv_2604_04141.fhPrasadRaoG1_strictAntiOn`,
  `Papers.arxiv_2604_04141.fhPrasadRaoG2_antitoneOn`,
  `Papers.arxiv_2604_04141.fhPrasadRaoG2_strictAntiOn`,
  `Papers.arxiv_2604_04141.fhBlupThinnedMSE_sub_fhFullMSE_strictAntiOn`: monotonicity of
  Prasad--Rao MSE terms and Corollary `\label{cor:thinning_gap_monotone}`.
- `Papers.arxiv_2604_04141.thinningGap_twoArea_joint_nonvacuity`: concrete two-area joint
  instantiation.

## Source correspondence

From `main_v2.tex`:

- Section 3.3 (`\label{sec:thinning_gap}`, lines 389--447): `fhKnownTrainEstimator`,
  `hasLaw_fhKnownTrain_sub_fhTrueTheta`, `iIndepFun_fhKnownTrain_sub_fhTrueTheta`,
  `fhKnownAreaGap`, `fhKnownThinnedMSE_sub_fhFullMSE`, `fhKnownAreaGap_lt_shrinkage_sq_bound`.
- Section 3.3 & Appendix C (`\label{app:thinning_gap2}`, lines 468--481, 1012--1054):
  `fhBlupTrainEstimator`, `integral_fhBlupTrain_sub_sq`, `fhThinnedMSE_fhBlupTrainEstimator`,
  `fhFullMSE_fhBlupEstimate`, `fhBlupThinnedMSE_sub_fhFullMSE`,
  `fhBlupThinnedMSE_sub_fhFullMSE_intercept`.
- Section 3.3 & Appendix D (`\label{app:thinning_gap_monotone}`, lines 483--486, 1058--1129):
  `fhPrasadRaoG1_strictAntiOn`, `fhKnownAreaGap_strictAntiOn`, `fhPrasadRaoG2_antitoneOn`,
  `fhPrasadRaoG2_strictAntiOn`, `fhBlupThinnedMSE_sub_fhFullMSE_strictAntiOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real ProbabilityTheory.DataThinning TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder

namespace Papers.arxiv_2604_04141

/-! ### Part 1: Known-Parameter Fay--Herriot Prediction Error and `prop:thinning_gap` -/

section KnownParameterThinningGap

/-- Known-parameter Fay--Herriot training estimator evaluated on raw thinned counts `y^{(1)}`,
rescaling each area to `y_i^{(1)} / ε` before applying `fhKnownPosteriorMean`. -/
def fhKnownTrainEstimator {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) : (Fin m → ℝ) → Fin m → ℝ :=
  fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε)

lemma fhKnownTrainEstimator_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    fhKnownTrainEstimator X β σsq d ε =
      fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε) := by rfl

@[simp, grind =]
lemma fhKnownTrainEstimator_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (y1 : Fin m → ℝ) (i : Fin m) :
    fhKnownTrainEstimator X β σsq d ε y1 i =
      fhKnownPosteriorMean X β σsq d ε (fun j ↦ y1 j / ε) i := by rfl

@[simp]
lemma fhKnownTrainEstimator_one {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) :
    fhKnownTrainEstimator X β σsq d 1 = fhKnownPosteriorMean X β σsq d 1 := by
  ext y1 i
  simp [fhKnownTrainEstimator_apply]

@[fun_prop]
lemma measurable_fhKnownTrainEstimator {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    Measurable (fhKnownTrainEstimator X β σsq d ε) := by
  rw [fhKnownTrainEstimator_def]
  exact (measurable_fhKnownPosteriorMean X β σsq d ε).comp
    (measurable_pi_iff.mpr fun i ↦ by fun_prop)

private lemma hasLaw_thinningTrain_div_le_one (θ : ℝ) {d ε : ℝ}
    (hd : 0 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HasLaw (fun p ↦ thinningTrain ε p / ε) (gaussianReal θ (d / ε).toNNReal)
      (thinningBaseMeasure θ d d ε) := by
  have htr := hasLaw_thinningTrain θ hd hε0.le hε1
  have haff : HasLaw (fun x : ℝ ↦ 0 + ε⁻¹ * x)
      (gaussianReal (0 + ε⁻¹ * (ε * θ))
        (NNReal.mk ((ε⁻¹) ^ 2) (sq_nonneg _) * (ε * d).toNNReal))
      (gaussianReal (ε * θ) (ε * d).toNNReal) :=
    ⟨by fun_prop, gaussianReal_map_const_add_const_mul (ε * θ) (ε * d).toNNReal 0 ε⁻¹⟩
  have hcomp := haff.comp htr
  have hfn : (fun x : ℝ ↦ 0 + ε⁻¹ * x) ∘ thinningTrain ε = fun p ↦ thinningTrain ε p / ε := by
    ext p
    simp [div_eq_inv_mul]
  rw [hfn] at hcomp
  convert hcomp using 2
  · rw [zero_add]
    field_simp [hε0.ne']
  · apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (mul_nonneg hε0.le hd),
      Real.coe_toNNReal _ (div_nonneg hd hε0.le)]
    field_simp [hε0.ne']

private lemma hasLaw_fhZeroThinning_train_div {m : ℕ} (σsq : ℝ) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin m) :
    HasLaw (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ thinningTrain ε (ω i).2 / ε)
      (gaussianReal 0 (d i / ε).toNNReal) (fhThinningMeasure σsq d ε) :=
  (hasLaw_thinningTrain_div_le_one 0 (hd i) hε0 hε1).comp
    (hasLaw_fhZeroThinning_coord σsq d ε i)

private lemma hasLaw_const_mul_sub_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {vX vY : ℝ≥0} (hX : HasLaw X (gaussianReal 0 vX) P)
    (hY : HasLaw Y (gaussianReal 0 vY) P) (hind : IndepFun X Y P) (a b : ℝ) :
    HasLaw (fun ω ↦ a * X ω - b * Y ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * vX +
        NNReal.mk (b ^ 2) (sq_nonneg b) * vY)) P := by
  have hX_law : HasLaw (fun ω ↦ a * X ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * vX)) P := by
    have haff : HasLaw (fun x : ℝ ↦ 0 + a * x)
        (gaussianReal (0 + a * 0) (NNReal.mk (a ^ 2) (sq_nonneg a) * vX)) (gaussianReal 0 vX) :=
      ⟨by fun_prop, gaussianReal_map_const_add_const_mul 0 vX 0 a⟩
    simpa [Function.comp_def] using haff.comp hX
  have hY_law : HasLaw (fun ω ↦ (-b) * Y ω)
      (gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b) * vY)) P := by
    have haff : HasLaw (fun x : ℝ ↦ 0 + (-b) * x)
        (gaussianReal (0 + (-b) * 0) (NNReal.mk ((-b) ^ 2) (sq_nonneg _) * vY))
        (gaussianReal 0 vY) :=
      ⟨by fun_prop, gaussianReal_map_const_add_const_mul 0 vY 0 (-b)⟩
    have hcomp := haff.comp hY
    have hsq : NNReal.mk ((-b) ^ 2) (sq_nonneg _) = NNReal.mk (b ^ 2) (sq_nonneg b) := by
      ext
      ring
    simpa [Function.comp_def, hsq] using hcomp
  have hind' : IndepFun (fun ω ↦ a * X ω) (fun ω ↦ (-b) * Y ω) P :=
    hind.comp (by fun_prop) (by fun_prop)
  have hadd := hind'.hasLaw_add hX_law hY_law
  rw [gaussianReal_conv_gaussianReal, add_zero] at hadd
  have heq : (fun ω ↦ a * X ω - b * Y ω) = (fun ω ↦ a * X ω) + fun ω ↦ (-b) * Y ω := by
    ext ω
    simp [sub_eq_add_neg]
  rwa [heq]

/-- Known-parameter Fay--Herriot prediction error identity for rescaled thinned observations. -/
theorem fhKnownPosteriorMean_train_sub_fhTrueTheta {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhKnownPosteriorMean X β σsq d ε (fun j ↦ fhTrainObs X β ε ω j / ε) i -
        fhTrueTheta X β ω i =
      fhThinShrinkage σsq d ε i * (thinningTrain ε (ω i).2 / ε) -
        (1 - fhThinShrinkage σsq d ε i) * (ω i).1 := by
  rw [fhKnownPosteriorMean_def, fhTrueTheta_apply, fhTrainObs_apply, thinningTrain_apply]
  field_simp [hε]
  ring

/-- Known-parameter Fay--Herriot prediction error identity written with `fhKnownTrainEstimator`. -/
theorem fhKnownTrainEstimator_train_sub_fhTrueTheta {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i =
      fhThinShrinkage σsq d ε i * (thinningTrain ε (ω i).2 / ε) -
        (1 - fhThinShrinkage σsq d ε i) * (ω i).1 :=
  fhKnownPosteriorMean_train_sub_fhTrueTheta X β σsq d hε ω i

/-- Known-parameter Fay--Herriot prediction error identity for full direct observations. -/
theorem fhKnownPosteriorMean_full_sub_fhTrueTheta {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhKnownPosteriorMean X β σsq d 1 (fhFullObs X β ω) i - fhTrueTheta X β ω i =
      fhShrinkage σsq d i * (ω i).2.1 - (1 - fhShrinkage σsq d i) * (ω i).1 := by
  rw [fhKnownPosteriorMean_def, fhThinShrinkage_one, fhFullObs_apply, fhTrueTheta_apply]
  ring

/-- Marginal Gaussian law `N(0, g_{1i}(ε))` of area `i`'s known-parameter prediction error
under `fhThinningMeasure σsq d ε` for `0 < ε ≤ 1`. -/
theorem hasLaw_fhKnownTrain_sub_fhTrueTheta {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin m) :
    HasLaw (fun ω ↦ fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i -
        fhTrueTheta X β ω i)
      (gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal) (fhThinningMeasure σsq d ε) := by
  have hind : IndepFun (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ thinningTrain ε (ω i).2 / ε)
      (fun ω ↦ fhRandomEffect ω i) (fhThinningMeasure σsq d ε) := by
    have hcomp₁ : (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ thinningTrain ε (ω i).2 / ε) =
        (fun q : ℝ × ℝ ↦ thinningTrain ε q / ε) ∘ (fun ω ↦ (ω i).2) := rfl
    have hcomp₂ : (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ fhRandomEffect ω i) =
        id ∘ (fun ω ↦ fhRandomEffect ω i) := rfl
    rw [hcomp₁, hcomp₂]
    exact (indepFun_fhRandomEffect_zeroThinning_coord σsq d ε i).symm.comp
      (by fun_prop) measurable_id
  have hcomb := hasLaw_const_mul_sub_const_mul (hasLaw_fhZeroThinning_train_div σsq hd hε0 hε1 i)
    (hasLaw_fhRandomEffect_coord σsq d ε i) hind
    (fhThinShrinkage σsq d ε i) (1 - fhThinShrinkage σsq d ε i)
  have heq : (fun ω ↦ fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i -
      fhTrueTheta X β ω i) =
      fun ω ↦ fhThinShrinkage σsq d ε i * (thinningTrain ε (ω i).2 / ε) -
        (1 - fhThinShrinkage σsq d ε i) * fhRandomEffect ω i := by
    ext ω
    rw [fhKnownTrainEstimator_train_sub_fhTrueTheta X β σsq d hε0.ne' ω i, fhRandomEffect_apply]
  rw [heq]
  convert hcomb using 2
  apply NNReal.coe_injective
  have hg1_nn : 0 ≤ fhPrasadRaoG1 σsq d ε i := by
    rw [fhPrasadRaoG1_def]
    exact mul_nonneg (fhThinShrinkage_pos hσ hd hε0 i).le (div_nonneg (hd i) hε0.le)
  rw [Real.coe_toNNReal _ hg1_nn, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mk, NNReal.coe_mk, Real.coe_toNNReal _ (div_nonneg (hd i) hε0.le),
    Real.coe_toNNReal _ hσ.le]
  exact (fhPrasadRaoG1_eq_var_comb hσ hd hε0 i).symm

/-- Marginal Gaussian law `N(0, g_{1i}(1))` of area `i`'s full-data known-parameter prediction
error under `fhThinningMeasure σsq d ε`. -/
theorem hasLaw_fhKnownFull_sub_fhTrueTheta {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) (ε : ℝ) (i : Fin m) :
    HasLaw (fun ω ↦ fhKnownPosteriorMean X β σsq d 1 (fhFullObs X β ω) i -
        fhTrueTheta X β ω i)
      (gaussianReal 0 (fhPrasadRaoG1 σsq d 1 i).toNNReal) (fhThinningMeasure σsq d ε) := by
  have hf₁_raw : HasLaw (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ (ω i).2.1)
      (gaussianReal 0 (d i).toNNReal) (fhThinningMeasure σsq d ε) :=
    (hasLaw_thinningFull 0 (d i) (d i) ε).comp (hasLaw_fhZeroThinning_coord σsq d ε i)
  have hind : IndepFun (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ (ω i).2.1)
      (fun ω ↦ fhRandomEffect ω i) (fhThinningMeasure σsq d ε) := by
    have hcomp₁ : (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ (ω i).2.1) =
        Prod.fst ∘ (fun ω ↦ (ω i).2) := rfl
    have hcomp₂ : (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ fhRandomEffect ω i) =
        id ∘ (fun ω ↦ fhRandomEffect ω i) := rfl
    rw [hcomp₁, hcomp₂]
    exact (indepFun_fhRandomEffect_zeroThinning_coord σsq d ε i).symm.comp
      measurable_fst measurable_id
  have hcomb := hasLaw_const_mul_sub_const_mul hf₁_raw (hasLaw_fhRandomEffect_coord σsq d ε i)
    hind (fhShrinkage σsq d i) (1 - fhShrinkage σsq d i)
  have heq : (fun ω ↦ fhKnownPosteriorMean X β σsq d 1 (fhFullObs X β ω) i -
      fhTrueTheta X β ω i) =
      fun ω ↦ fhShrinkage σsq d i * (ω i).2.1 -
        (1 - fhShrinkage σsq d i) * fhRandomEffect ω i := by
    ext ω
    rw [fhKnownPosteriorMean_full_sub_fhTrueTheta X β σsq d ω i, fhRandomEffect_apply]
  rw [heq]
  convert hcomb using 2
  apply NNReal.coe_injective
  have hg1_nn : 0 ≤ fhPrasadRaoG1 σsq d 1 i := by
    rw [fhPrasadRaoG1_def]
    exact mul_nonneg (fhThinShrinkage_pos hσ hd one_pos i).le (div_nonneg (hd i) zero_le_one)
  rw [Real.coe_toNNReal _ hg1_nn, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mk, NNReal.coe_mk, Real.coe_toNNReal _ (hd i), Real.coe_toNNReal _ hσ.le]
  have hvar := fhPrasadRaoG1_eq_var_comb hσ hd one_pos i
  rw [fhThinShrinkage_one, div_one] at hvar
  exact hvar.symm

/-- Mutual independence across areas `i : Fin m` of the known-parameter prediction errors
`thetaTilde_i^{(1)} - θ_i` under `fhThinningMeasure σsq d ε`. -/
theorem iIndepFun_fhKnownTrain_sub_fhTrueTheta {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    iIndepFun (fun i ω ↦
        fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i)
      (fhThinningMeasure σsq d ε) := by
  let g : Fin m → ℝ × (ℝ × ℝ) → ℝ := fun i q ↦
    fhThinShrinkage σsq d ε i * ((ε * ((X *ᵥ β) i + q.1 + q.2.1) + q.2.2) / ε) +
      (1 - fhThinShrinkage σsq d ε i) * (X *ᵥ β) i - ((X *ᵥ β) i + q.1)
  have hg_meas : ∀ i : Fin m, Measurable (g i) := fun i ↦ by
    dsimp [g]
    fun_prop
  have heq : (fun i ω ↦
      fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) =
      fun i ω ↦ g i (ω i) := by
    ext i ω
    simp [g, fhKnownTrainEstimator_apply, fhKnownPosteriorMean_def, fhTrainObs_apply,
      fhTrueTheta_apply]
  rw [heq, fhThinningMeasure_def]
  exact iIndepFun_pi fun i ↦ (hg_meas i).aemeasurable

/-- Per-area known-parameter thinned MSE equals Prasad--Rao `g_{1i}(ε)`. -/
theorem integral_fhKnownTrain_sub_sq {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin m) :
    ∫ ω, (fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i -
        fhTrueTheta X β ω i) ^ 2 ∂(fhThinningMeasure σsq d ε) =
      fhPrasadRaoG1 σsq d ε i := by
  have hlaw := hasLaw_fhKnownTrain_sub_fhTrueTheta X β hσ hd hε0 hε1 i
  have hg1_nn : 0 ≤ fhPrasadRaoG1 σsq d ε i := by
    rw [fhPrasadRaoG1_def]
    exact mul_nonneg (fhThinShrinkage_pos hσ hd hε0 i).le (div_nonneg (hd i) hε0.le)
  have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  change ∫ ω, (fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i -
      fhTrueTheta X β ω i) ^ 2 ∂(fhThinningMeasure σsq d ε) =
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal) at hcomp
  rw [hcomp, sq_gaussianReal_mean hg1_nn]

/-- Per-area known-parameter full-data MSE equals Prasad--Rao `g_{1i}(1) = γ_i d_i`. -/
theorem integral_fhKnownFull_sub_sq {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) (i : Fin m) :
    ∫ ω, (fhKnownPosteriorMean X β σsq d 1 (fhFullObs X β ω) i - fhTrueTheta X β ω i) ^ 2
        ∂(fhThinningMeasure σsq d 1) =
      fhPrasadRaoG1 σsq d 1 i := by
  have hlaw := hasLaw_fhKnownFull_sub_fhTrueTheta X β hσ hd 1 i
  have hg1_nn : 0 ≤ fhPrasadRaoG1 σsq d 1 i := by
    rw [fhPrasadRaoG1_def]
    exact mul_nonneg (fhThinShrinkage_pos hσ hd one_pos i).le (div_nonneg (hd i) zero_le_one)
  have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  change ∫ ω, (fhKnownPosteriorMean X β σsq d 1 (fhFullObs X β ω) i -
      fhTrueTheta X β ω i) ^ 2 ∂(fhThinningMeasure σsq d 1) =
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (fhPrasadRaoG1 σsq d 1 i).toNNReal) at hcomp
  rw [hcomp, sq_gaussianReal_mean hg1_nn]

/-- Averaged known-parameter thinned MSE across `m` areas equals `m⁻¹ ∑_i g_{1i}(ε)`. -/
theorem fhThinnedMSE_fhKnownTrainEstimator {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    fhThinnedMSE X β σsq d ε (fhKnownTrainEstimator X β σsq d ε) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, fhPrasadRaoG1 σsq d ε i := by
  rw [fhThinnedMSE_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_fhKnownTrain_sub_sq X β hσ hd hε0 hε1 i

/-- Averaged known-parameter full-data MSE across `m` areas equals `m⁻¹ ∑_i g_{1i}(1)`. -/
theorem fhFullMSE_fhKnownPosteriorMean {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) :
    fhFullMSE X β σsq d (fhKnownPosteriorMean X β σsq d 1) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, fhPrasadRaoG1 σsq d 1 i := by
  rw [← fhThinnedMSE_one_eq_fhFullMSE X β σsq d (measurable_fhKnownPosteriorMean X β σsq d 1),
    ← fhKnownTrainEstimator_one X β σsq d]
  exact fhThinnedMSE_fhKnownTrainEstimator X β hσ hd one_pos le_rfl

/-- Averaged known-parameter full-data MSE written directly as `m⁻¹ ∑_i γ_i d_i`. -/
theorem fhFullMSE_fhKnownPosteriorMean_eq_shrinkage {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) :
    fhFullMSE X β σsq d (fhKnownPosteriorMean X β σsq d 1) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, fhShrinkage σsq d i * d i := by
  rw [fhFullMSE_fhKnownPosteriorMean X β hσ hd]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fhPrasadRaoG1_def, fhThinShrinkage_one, div_one]

/-- Per-area known-parameter thinning gap `Δ_i(ε) = ((1 - ε) / ε) * γ_i(ε) * γ_i * d_i`. -/
def fhKnownAreaGap {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) : ℝ :=
  ((1 - ε) / ε) * fhThinShrinkage σsq d ε i * fhShrinkage σsq d i * d i

lemma fhKnownAreaGap_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) :
    fhKnownAreaGap σsq d ε i =
      ((1 - ε) / ε) * fhThinShrinkage σsq d ε i * fhShrinkage σsq d i * d i := by rfl

/-- Exact algebraic identity `g_{1i}(ε) - g_{1i}(1) = Δ_i(ε)`. -/
theorem fhPrasadRaoG1_sub_one {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    {i : Fin m} (hdi : 0 ≤ d i) {ε : ℝ} (hε : 0 < ε) :
    fhPrasadRaoG1 σsq d ε i - fhPrasadRaoG1 σsq d 1 i = fhKnownAreaGap σsq d ε i := by
  rw [fhPrasadRaoG1_eq_div hσ d hε i, fhPrasadRaoG1_eq_div hσ d one_pos i, one_mul,
    fhKnownAreaGap_def, fhThinShrinkage_eq_mul σsq d hε.ne' i, fhShrinkage_def]
  have hden1 : σsq + d i ≠ 0 := (add_pos_of_pos_of_nonneg hσ hdi).ne'
  have hdenε : ε * σsq + d i ≠ 0 := (add_pos_of_pos_of_nonneg (mul_pos hε hσ) hdi).ne'
  field_simp [hden1, hdenε, hε.ne']
  ring

/-- Nonnegativity of `fhKnownAreaGap` for `ε ∈ (0, 1]` and `0 ≤ d_i`. -/
lemma fhKnownAreaGap_nonneg {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin m) :
    0 ≤ fhKnownAreaGap σsq d ε i := by
  rw [fhKnownAreaGap_def]
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (hd i)
  · exact div_nonneg (sub_nonneg.mpr hε1) hε0.le
  · exact (fhThinShrinkage_pos hσ hd hε0 i).le
  · exact (fhShrinkage_pos hσ hd i).le

/-- Strict positivity of `fhKnownAreaGap` for `ε ∈ (0, 1)` and `0 < d_i`. -/
theorem fhKnownAreaGap_pos {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    {i : Fin m} (hdi : 0 < d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < fhKnownAreaGap σsq d ε i := by
  rw [fhKnownAreaGap_def]
  have hγ_pos : 0 < fhShrinkage σsq d i := by
    rw [fhShrinkage_def]
    exact div_pos hσ (add_pos hσ hdi)
  have hγε_pos : 0 < fhThinShrinkage σsq d ε i := by
    rw [fhThinShrinkage_def]
    exact div_pos hσ (add_pos hσ (div_pos hdi hε0))
  exact mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr hε1) hε0) hγε_pos) hγ_pos) hdi

/-- **Proposition:** Under the Fay--Herriot model with known
parameters `(β, σ^2)`, the MSE thinning gap equals `m⁻¹ ∑_i Δ_i(ε)`. -/
theorem fhKnownThinnedMSE_sub_fhFullMSE {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    fhThinnedMSE X β σsq d ε (fhKnownTrainEstimator X β σsq d ε) -
        fhFullMSE X β σsq d (fhKnownPosteriorMean X β σsq d 1) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, fhKnownAreaGap σsq d ε i := by
  rw [fhThinnedMSE_fhKnownTrainEstimator X β hσ hd hε0 hε1,
    fhFullMSE_fhKnownPosteriorMean X β hσ hd, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ fhPrasadRaoG1_sub_one hσ (hd i) hε0

/-- Positivity part of **Proposition:** when `m > 0`, `d_i > 0`,
and `ε ∈ (0, 1)`, the known-parameter thinning gap is strictly positive. -/
theorem fhKnownThinnedMSE_sub_fhFullMSE_pos {m p : ℕ} (hm : 0 < m)
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < fhThinnedMSE X β σsq d ε (fhKnownTrainEstimator X β σsq d ε) -
      fhFullMSE X β σsq d (fhKnownPosteriorMean X β σsq d 1) := by
  rw [fhKnownThinnedMSE_sub_fhFullMSE X β hσ (fun j ↦ (hd j).le) hε0 hε1.le]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) ?_
  exact Finset.sum_pos (fun i _ ↦ fhKnownAreaGap_pos hσ (hd i) hε0 hε1)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- **Remark (Section 3.3):** Since `γ_i(ε) < γ_i` for `ε ∈ (0, 1)`, the per-area known-parameter
gap satisfies the diagnostic upper bound `Δ_i(ε) < ((1 - ε) / ε) * γ_i^2 * d_i`. -/
theorem fhKnownAreaGap_lt_shrinkage_sq_bound {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin m) :
    fhKnownAreaGap σsq d ε i < ((1 - ε) / ε) * fhShrinkage σsq d i ^ 2 * d i := by
  have hlt := fhThinShrinkage_lt_fhShrinkage hσ hd hε0 hε1 i
  have hcoef : 0 < (1 - ε) / ε := div_pos (sub_pos.mpr hε1) hε0
  have hγ : 0 < fhShrinkage σsq d i := fhShrinkage_pos hσ (fun j ↦ (hd j).le) i
  rw [fhKnownAreaGap_def]
  calc
    ((1 - ε) / ε) * fhThinShrinkage σsq d ε i * fhShrinkage σsq d i * d i
      < ((1 - ε) / ε) * fhShrinkage σsq d i * fhShrinkage σsq d i * d i := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ?_ hγ) (hd i)
          exact mul_lt_mul_of_pos_left hlt hcoef
    _ = ((1 - ε) / ε) * fhShrinkage σsq d i ^ 2 * d i := by ring

end KnownParameterThinningGap

/-! ### Part 2: Estimated-`β` BLUP Prasad--Rao Decomposition and `prop:thinning_gap2` -/

section BlupThinningGap

/-- Estimated-`β` (known-`σ^2`) Fay--Herriot BLUP training estimator evaluated on raw thinned
counts `y^{(1)}`, rescaling each area to `y_i^{(1)} / ε` before applying `fhBlupEstimate`. -/
def fhBlupTrainEstimator {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) : (Fin m → ℝ) → Fin m → ℝ :=
  fun y1 ↦ fhBlupEstimate X σsq d ε (fun i ↦ y1 i / ε)

lemma fhBlupTrainEstimator_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) :
    fhBlupTrainEstimator X σsq d ε =
      fun y1 ↦ fhBlupEstimate X σsq d ε (fun i ↦ y1 i / ε) := by rfl

@[simp, grind =]
lemma fhBlupTrainEstimator_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (y1 : Fin m → ℝ) (i : Fin m) :
    fhBlupTrainEstimator X σsq d ε y1 i =
      fhBlupEstimate X σsq d ε (fun j ↦ y1 j / ε) i := by rfl

@[simp]
lemma fhBlupTrainEstimator_one {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) :
    fhBlupTrainEstimator X σsq d 1 = fhBlupEstimate X σsq d 1 := by
  ext y1 i
  simp [fhBlupTrainEstimator_apply]

@[fun_prop]
lemma measurable_fhBlupTrainEstimator {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    Measurable (fhBlupTrainEstimator X σsq d ε) := by
  rw [fhBlupTrainEstimator_def]
  exact (measurable_fhBlupEstimate X σsq d ε).comp
    (measurable_pi_iff.mpr fun i ↦ by fun_prop)

private def fhMarginalNoise {m : ℕ} (ε : ℝ) (ω : Fin m → ℝ × (ℝ × ℝ)) (j : Fin m) : ℝ :=
  (ω j).1 + thinningTrain ε (ω j).2 / ε

private lemma measurable_fhMarginalNoise_coord {m : ℕ} (ε : ℝ) (j : Fin m) :
    Measurable (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ fhMarginalNoise ε ω j) := by
  change Measurable fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ (ω j).1 + thinningTrain ε (ω j).2 / ε
  fun_prop

private lemma hasLaw_fhMarginalNoise_coord {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (j : Fin m) :
    HasLaw (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ fhMarginalNoise ε ω j)
      (gaussianReal 0 (σsq + d j / ε).toNNReal) (fhThinningMeasure σsq d ε) := by
  let P := fhThinningMeasure σsq d ε
  have hu := hasLaw_fhRandomEffect_coord σsq d ε j
  have hv := hasLaw_fhZeroThinning_train_div σsq hd hε0 hε1 j
  have hind : IndepFun (fun ω ↦ fhRandomEffect ω j)
      (fun ω ↦ thinningTrain ε (ω j).2 / ε) P := by
    have hcomp₁ : (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ fhRandomEffect ω j) =
        id ∘ (fun ω ↦ fhRandomEffect ω j) := rfl
    have hcomp₂ : (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ thinningTrain ε (ω j).2 / ε) =
        (fun q : ℝ × ℝ ↦ thinningTrain ε q / ε) ∘ (fun ω ↦ (ω j).2) := rfl
    rw [hcomp₁, hcomp₂]
    exact (indepFun_fhRandomEffect_zeroThinning_coord σsq d ε j).comp measurable_id (by fun_prop)
  have hadd := hind.hasLaw_add hu hv
  rw [gaussianReal_conv_gaussianReal, add_zero] at hadd
  have heq : (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ fhMarginalNoise ε ω j) =
      (fun ω ↦ fhRandomEffect ω j) + (fun ω ↦ thinningTrain ε (ω j).2 / ε) := by
    ext ω
    simp [fhMarginalNoise, fhRandomEffect_apply]
  rw [heq]
  convert hadd using 2
  apply NNReal.coe_injective
  have hv_nn : 0 ≤ σsq + d j / ε := add_nonneg hσ.le (div_nonneg (hd j) hε0.le)
  rw [Real.coe_toNNReal _ hv_nn, NNReal.coe_add, Real.coe_toNNReal _ hσ.le,
    Real.coe_toNNReal _ (div_nonneg (hd j) hε0.le)]

private lemma iIndepFun_fhMarginalNoise {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    iIndepFun (fun (j : Fin m) (ω : Fin m → ℝ × (ℝ × ℝ)) ↦ fhMarginalNoise ε ω j)
      (fhThinningMeasure σsq d ε) := by
  let g : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ q.1 + thinningTrain ε q.2 / ε
  have hg_meas : Measurable g := by
    dsimp [g]
    fun_prop
  have heq : (fun (j : Fin m) (ω : Fin m → ℝ × (ℝ × ℝ)) ↦ fhMarginalNoise ε ω j) =
      fun j ω ↦ g (ω j) := rfl
  rw [heq, fhThinningMeasure_def]
  exact iIndepFun_pi fun _ ↦ hg_meas.aemeasurable

private lemma integral_fhMarginalNoise_coord {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (j : Fin m) :
    ∫ ω, fhMarginalNoise ε ω j ∂(fhThinningMeasure σsq d ε) = 0 := by
  rw [(hasLaw_fhMarginalNoise_coord hσ hd hε0 hε1 j).integral_eq]
  simp

private lemma integral_sq_fhMarginalNoise_coord {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (j : Fin m) :
    ∫ ω, fhMarginalNoise ε ω j ^ 2 ∂(fhThinningMeasure σsq d ε) = σsq + d j / ε := by
  have hlaw := hasLaw_fhMarginalNoise_coord hσ hd hε0 hε1 j
  have hv_nn : 0 ≤ σsq + d j / ε := add_nonneg hσ.le (div_nonneg (hd j) hε0.le)
  have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  change ∫ ω, fhMarginalNoise ε ω j ^ 2 ∂(fhThinningMeasure σsq d ε) =
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (σsq + d j / ε).toNNReal) at hcomp
  rw [hcomp, sq_gaussianReal_mean hv_nn]

private lemma fhTrainObs_div_eq_mulVec_add_marginalNoise {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (ω : Fin m → ℝ × (ℝ × ℝ)) :
    (fun j ↦ fhTrainObs X β ε ω j / ε) = X *ᵥ β + fhMarginalNoise ε ω := by
  ext j
  simp only [Pi.add_apply, fhTrainObs_apply, fhMarginalNoise, thinningTrain_apply]
  field_simp [hε]
  ring

private lemma fhBlupTrain_sub_fhTrueTheta_eq {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {ε : ℝ} (hε : 0 < ε) (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhBlupTrainEstimator X σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i =
      (fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) +
        (1 - fhThinShrinkage σsq d ε i) *
          (X *ᵥ fhWlsEstimate X σsq d ε (fhMarginalNoise ε ω)) i := by
  rw [fhBlupTrainEstimator_apply, fhBlupEstimate_def, fhKnownTrainEstimator_apply,
    fhKnownPosteriorMean_def, fhTrainObs_div_eq_mulVec_add_marginalNoise X β hε.ne' ω,
    fhWlsEstimate_add_mulVec hX hσ hd hε β (fhMarginalNoise ε ω), Matrix.mulVec_add,
    Pi.add_apply]
  ring

private lemma integral_knownErr_mul_fhMarginalNoise {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (i j : Fin m) :
    ∫ ω, (fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) *
        fhMarginalNoise ε ω j ∂(fhThinningMeasure σsq d ε) = 0 := by
  let P := fhThinningMeasure σsq d ε
  by_cases hij : i = j
  · subst hij
    let γ := fhThinShrinkage σsq d ε i
    let u : (Fin m → ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ fhRandomEffect ω i
    let v : (Fin m → ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ thinningTrain ε (ω i).2 / ε
    have hu_law := hasLaw_fhRandomEffect_coord σsq d ε i
    have hv_law := hasLaw_fhZeroThinning_train_div σsq hd hε0 hε1 i
    have hu_mem : MemLp u 2 P :=
      hu_law.memLp (memLp_id_gaussianReal' (μ := 0) (v := σsq.toNNReal) 2 ENNReal.ofNat_ne_top)
    have hv_mem : MemLp v 2 P :=
      hv_law.memLp (memLp_id_gaussianReal' (μ := 0) (v := (d i / ε).toNNReal)
        2 ENNReal.ofNat_ne_top)
    have hind_uv : IndepFun u v P := by
      have hcomp₁ : u = id ∘ (fun ω ↦ fhRandomEffect ω i) := rfl
      have hcomp₂ : v = (fun q : ℝ × ℝ ↦ thinningTrain ε q / ε) ∘ (fun ω ↦ (ω i).2) := rfl
      rw [hcomp₁, hcomp₂]
      exact (indepFun_fhRandomEffect_zeroThinning_coord σsq d ε i).comp measurable_id
        (by fun_prop)
    have hu_int2 : Integrable (fun ω ↦ u ω ^ 2) P := hu_mem.integrable_sq
    have hv_int2 : Integrable (fun ω ↦ v ω ^ 2) P := hv_mem.integrable_sq
    have huv_int : Integrable (fun ω ↦ u ω * v ω) P :=
      memLp_one_iff_integrable.mp (hu_mem.mul hv_mem)
    have hu2_val : ∫ ω, u ω ^ 2 ∂P = σsq := by
      have hcomp := hu_law.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      change ∫ ω, u ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 σsq.toNNReal) at hcomp
      rw [hcomp, sq_gaussianReal_mean hσ.le]
    have hv2_val : ∫ ω, v ω ^ 2 ∂P = d i / ε := by
      have hcomp := hv_law.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      change ∫ ω, v ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (d i / ε).toNNReal) at hcomp
      rw [hcomp, sq_gaussianReal_mean (div_nonneg (hd i) hε0.le)]
    have huv_val : ∫ ω, u ω * v ω ∂P = 0 := by
      rw [hind_uv.integral_fun_mul_eq_mul_integral hu_mem.aestronglyMeasurable
        hv_mem.aestronglyMeasurable]
      have hu_mean : ∫ ω, u ω ∂P = 0 := by
        rw [hu_law.integral_eq]
        simp
      rw [hu_mean, zero_mul]
    have hexp : ∀ ω, (fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i -
        fhTrueTheta X β ω i) * fhMarginalNoise ε ω i =
        γ * v ω ^ 2 + (-(1 - γ) * u ω ^ 2 + (2 * γ - 1) * (u ω * v ω)) := by
      intro ω
      rw [fhKnownTrainEstimator_train_sub_fhTrueTheta X β σsq d hε0.ne' ω i]
      simp only [fhMarginalNoise, u, v, γ, fhRandomEffect_apply]
      ring
    simp_rw [hexp]
    rw [integral_add (hv_int2.const_mul γ)
        ((hu_int2.const_mul (-(1 - γ))).fun_add (huv_int.const_mul (2 * γ - 1))),
      integral_add (hu_int2.const_mul (-(1 - γ))) (huv_int.const_mul (2 * γ - 1)),
      integral_const_mul, integral_const_mul, integral_const_mul, hv2_val, hu2_val, huv_val]
    have hrel : γ * (d i / ε) - (1 - γ) * σsq = 0 := by
      dsimp [γ]
      rw [one_sub_fhThinShrinkage_eq_div hσ hd hε0 i, fhThinShrinkage_eq_mul σsq d hε0.ne' i]
      have hden : ε * σsq + d i ≠ 0 := (add_pos_of_pos_of_nonneg (mul_pos hε0 hσ) (hd i)).ne'
      field_simp [hden, hε0.ne']
      ring
    linarith
  · have hcoord_ind : IndepFun (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω i) (fun ω ↦ ω j) P :=
      (iIndepFun_fhAreaCoords σsq d ε).indepFun hij
    let g_err : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
      fhThinShrinkage σsq d ε i * (thinningTrain ε q.2 / ε) -
        (1 - fhThinShrinkage σsq d ε i) * q.1
    let g_xi : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ q.1 + thinningTrain ε q.2 / ε
    have hg_err_meas : Measurable g_err := by
      dsimp [g_err]
      fun_prop
    have hg_xi_meas : Measurable g_xi := by
      dsimp [g_xi]
      fun_prop
    have hind_ij : IndepFun
        (fun ω ↦ fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i)
        (fun ω ↦ fhMarginalNoise ε ω j) P := by
      have hcomp₁ : (fun ω ↦ fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i -
          fhTrueTheta X β ω i) = g_err ∘ (fun ω ↦ ω i) := by
        ext ω
        exact fhKnownTrainEstimator_train_sub_fhTrueTheta X β σsq d hε0.ne' ω i
      have hcomp₂ : (fun ω ↦ fhMarginalNoise ε ω j) = g_xi ∘ (fun ω ↦ ω j) := rfl
      rw [hcomp₁, hcomp₂]
      exact hcoord_ind.comp hg_err_meas hg_xi_meas
    have herr_meas : AEStronglyMeasurable
        (fun ω ↦ fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i)
        P :=
      (hasLaw_fhKnownTrain_sub_fhTrueTheta X β hσ hd hε0 hε1 i).aemeasurable.aestronglyMeasurable
    have hxi_meas : AEStronglyMeasurable (fun ω ↦ fhMarginalNoise ε ω j) P :=
      (measurable_fhMarginalNoise_coord ε j).aestronglyMeasurable
    rw [hind_ij.integral_fun_mul_eq_mul_integral herr_meas hxi_meas,
      integral_fhMarginalNoise_coord hσ hd hε0 hε1 j, mul_zero]

private lemma mulVec_dotProduct_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (w : κ → ℝ) (y : ι → ℝ) :
    (X *ᵥ w) ⬝ᵥ y = w ⬝ᵥ (Xᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma x_mulVec_fhWlsEstimate_eq_sum {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ)
    (z : Fin m → ℝ) (i : Fin m) :
    (X *ᵥ fhWlsEstimate X σsq d ε z) i =
      ∑ j : Fin m, ((X * (fhPrecisionMatrix X σsq d ε)⁻¹ * Xᵀ) i j * (σsq + d j / ε)⁻¹) * z j := by
  have hmul : (X *ᵥ fhWlsEstimate X σsq d ε z) i =
      ((X * (fhPrecisionMatrix X σsq d ε)⁻¹ * Xᵀ * fhWeightMatrix σsq d ε) *ᵥ z) i := by
    rw [fhWlsEstimate_def]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hmul]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [Matrix.mul_apply, fhWeightMatrix_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

private lemma integral_knownErr_mul_wlsErr {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (i : Fin m) :
    ∫ ω, (fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) *
        ((1 - fhThinShrinkage σsq d ε i) *
          (X *ᵥ fhWlsEstimate X σsq d ε (fhMarginalNoise ε ω)) i)
        ∂(fhThinningMeasure σsq d ε) = 0 := by
  let P := fhThinningMeasure σsq d ε
  let c : Fin m → ℝ := fun j ↦
    (1 - fhThinShrinkage σsq d ε i) *
      ((X * (fhPrecisionMatrix X σsq d ε)⁻¹ * Xᵀ) i j * (σsq + d j / ε)⁻¹)
  let err : (Fin m → ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦
    fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i
  have herr_mem : MemLp err 2 P :=
    (hasLaw_fhKnownTrain_sub_fhTrueTheta X β hσ hd hε0 hε1 i).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := (fhPrasadRaoG1 σsq d ε i).toNNReal)
        2 ENNReal.ofNat_ne_top)
  have hxi_mem : ∀ j : Fin m, MemLp (fun ω ↦ fhMarginalNoise ε ω j) 2 P := fun j ↦
    (hasLaw_fhMarginalNoise_coord hσ hd hε0 hε1 j).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := (σsq + d j / ε).toNNReal)
        2 ENNReal.ofNat_ne_top)
  have hint_j : ∀ j : Fin m, Integrable (fun ω ↦ c j * (err ω * fhMarginalNoise ε ω j)) P :=
    fun j ↦ (memLp_one_iff_integrable.mp (herr_mem.mul (hxi_mem j))).const_mul (c j)
  have hexp : (fun ω ↦ err ω * ((1 - fhThinShrinkage σsq d ε i) *
      (X *ᵥ fhWlsEstimate X σsq d ε (fhMarginalNoise ε ω)) i)) =
      fun ω ↦ ∑ j : Fin m, c j * (err ω * fhMarginalNoise ε ω j) := by
    ext ω
    rw [x_mulVec_fhWlsEstimate_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [c]
    ring
  change ∫ ω, err ω * ((1 - fhThinShrinkage σsq d ε i) *
    (X *ᵥ fhWlsEstimate X σsq d ε (fhMarginalNoise ε ω)) i) ∂P = 0
  rw [hexp, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul]
  change c j * ∫ ω, (fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i -
    fhTrueTheta X β ω i) * fhMarginalNoise ε ω j ∂P = 0
  rw [integral_knownErr_mul_fhMarginalNoise X β hσ hd hε0 hε1 i j, mul_zero]

private lemma integral_x_mulVec_fhWlsEstimate_sq {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin m) :
    ∫ ω, ((X *ᵥ fhWlsEstimate X σsq d ε (fhMarginalNoise ε ω)) i) ^ 2
        ∂(fhThinningMeasure σsq d ε) =
      (X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε)⁻¹ *ᵥ X i) := by
  let P := fhThinningMeasure σsq d ε
  let M := fhPrecisionMatrix X σsq d ε
  let D := fhWeightMatrix σsq d ε
  let c : Fin m → ℝ := fun j ↦ (X * M⁻¹ * Xᵀ) i j * (σsq + d j / ε)⁻¹
  have hxi_mem : ∀ j : Fin m, MemLp (fun ω ↦ fhMarginalNoise ε ω j) 2 P := fun j ↦
    (hasLaw_fhMarginalNoise_coord hσ hd hε0 hε1 j).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := (σsq + d j / ε).toNNReal)
        2 ENNReal.ofNat_ne_top)
  have hint_jk : ∀ j k : Fin m,
      Integrable (fun ω ↦ (c j * c k) * (fhMarginalNoise ε ω j * fhMarginalNoise ε ω k)) P :=
    fun j k ↦ (memLp_one_iff_integrable.mp ((hxi_mem j).mul (hxi_mem k))).const_mul (c j * c k)
  have hint_inner : ∀ j : Fin m,
      Integrable (fun ω ↦ ∑ k : Fin m,
        (c j * c k) * (fhMarginalNoise ε ω j * fhMarginalNoise ε ω k)) P :=
    fun j ↦ integrable_finsetSum Finset.univ fun k _ ↦ hint_jk j k
  have hsq_exp : ∀ ω, ((X *ᵥ fhWlsEstimate X σsq d ε (fhMarginalNoise ε ω)) i) ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m,
        (c j * c k) * (fhMarginalNoise ε ω j * fhMarginalNoise ε ω k) := by
    intro ω
    rw [x_mulVec_fhWlsEstimate_eq_sum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [c, M]
    ring
  simp_rw [hsq_exp]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_inner j]
  have hdiag : ∀ j k : Fin m,
      ∫ ω, (c j * c k) * (fhMarginalNoise ε ω j * fhMarginalNoise ε ω k) ∂P =
        if j = k then c j ^ 2 * (σsq + d j / ε) else 0 := by
    intro j k
    rw [integral_const_mul]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, ← sq]
      rw [integral_sq_fhMarginalNoise_coord hσ hd hε0 hε1 j]
    · simp only [hjk, ↓reduceIte]
      have hind := (iIndepFun_fhMarginalNoise σsq d ε).indepFun hjk
      rw [hind.integral_fun_mul_eq_mul_integral
        (measurable_fhMarginalNoise_coord ε j).aestronglyMeasurable
        (measurable_fhMarginalNoise_coord ε k).aestronglyMeasurable,
        integral_fhMarginalNoise_coord hσ hd hε0 hε1 j, zero_mul, mul_zero]
  have hsum_eq : (∑ j : Fin m, ∫ ω, ∑ k : Fin m,
      (c j * c k) * (fhMarginalNoise ε ω j * fhMarginalNoise ε ω k) ∂P) =
      ∑ j : Fin m, c j ^ 2 * (σsq + d j / ε) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
    simp_rw [hdiag]
    simp
  rw [hsum_eq]
  have hM_sym : Mᵀ = M := fhPrecisionMatrix_isSymm X σsq d ε
  have hMinv_sym : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hM_sym]
  let v : Fin p → ℝ := M⁻¹ *ᵥ X i
  have hc_eq : ∀ j : Fin m, c j = (X *ᵥ v) j * (σsq + d j / ε)⁻¹ := by
    intro j
    dsimp [c]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, v]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hsym_lk : M⁻¹ l k = M⁻¹ k l := congr_fun (congr_fun hMinv_sym k) l
    rw [hsym_lk]
    ring
  have hquad : ∑ j : Fin m, c j ^ 2 * (σsq + d j / ε) = (X *ᵥ v) ⬝ᵥ (D *ᵥ (X *ᵥ v)) := by
    simp_rw [hc_eq]
    rw [dotProduct, show D *ᵥ (X *ᵥ v) = fun j ↦ (σsq + d j / ε)⁻¹ * (X *ᵥ v) j from by
      ext j
      rw [show D = Matrix.diagonal fun k ↦ (σsq + d k / ε)⁻¹ from fhWeightMatrix_def σsq d ε,
        Matrix.mulVec_diagonal]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : σsq + d j / ε ≠ 0 := (add_pos_of_pos_of_nonneg hσ (div_nonneg (hd j) hε0.le)).ne'
    field_simp [hden]
  have hM_pos : M.PosDef := fhPrecisionMatrix_posDef hX hσ hd hε0
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_pos.det_pos.ne'
  rw [hquad, mulVec_dotProduct_right]
  have hMv : Xᵀ *ᵥ (D *ᵥ (X *ᵥ v)) = X i := by
    calc
      Xᵀ *ᵥ (D *ᵥ (X *ᵥ v)) = M *ᵥ v := by
        simp only [M, D, fhPrecisionMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = X i := by
        dsimp [v]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  rw [hMv, dotProduct_comm]

/-- Direct Prasad--Rao BLUP per-area MSE decomposition under `fhThinningMeasure`:
`E[(thetaTilde_i^{(1),BLUP} - θ_i)^2] = g_{1i}(ε) + g_{2i}(ε)`. -/
theorem integral_fhBlupTrain_sub_sq {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin m) :
    ∫ ω, (fhBlupTrainEstimator X σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) ^ 2
        ∂(fhThinningMeasure σsq d ε) =
      fhPrasadRaoG1 σsq d ε i + fhPrasadRaoG2 X σsq d ε i := by
  let P := fhThinningMeasure σsq d ε
  let err : (Fin m → ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦
    fhKnownTrainEstimator X β σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i
  let wls : (Fin m → ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦
    (1 - fhThinShrinkage σsq d ε i) * (X *ᵥ fhWlsEstimate X σsq d ε (fhMarginalNoise ε ω)) i
  have herr_mem : MemLp err 2 P :=
    (hasLaw_fhKnownTrain_sub_fhTrueTheta X β hσ hd hε0 hε1 i).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := (fhPrasadRaoG1 σsq d ε i).toNNReal)
        2 ENNReal.ofNat_ne_top)
  have hxi_mem : ∀ j : Fin m, MemLp (fun ω ↦ fhMarginalNoise ε ω j) 2 P := fun j ↦
    (hasLaw_fhMarginalNoise_coord hσ hd hε0 hε1 j).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := (σsq + d j / ε).toNNReal)
        2 ENNReal.ofNat_ne_top)
  have hwls_eq : wls = ∑ j : Fin m, fun ω ↦
      ((1 - fhThinShrinkage σsq d ε i) *
        ((X * (fhPrecisionMatrix X σsq d ε)⁻¹ * Xᵀ) i j * (σsq + d j / ε)⁻¹)) *
        fhMarginalNoise ε ω j := by
    ext ω
    simp only [wls, Finset.sum_apply]
    rw [x_mulVec_fhWlsEstimate_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hwls_mem : MemLp wls 2 P := by
    rw [hwls_eq]
    exact memLp_finsetSum' Finset.univ fun j _ ↦ (hxi_mem j).const_mul _
  have hint_e2 : Integrable (fun ω ↦ err ω ^ 2) P := herr_mem.integrable_sq
  have hint_w2 : Integrable (fun ω ↦ wls ω ^ 2) P := hwls_mem.integrable_sq
  have hint_cross : Integrable (fun ω ↦ 2 * (err ω * wls ω)) P :=
    (memLp_one_iff_integrable.mp (herr_mem.mul hwls_mem)).const_mul 2
  have hexp : (fun ω ↦
      (fhBlupTrainEstimator X σsq d ε (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) ^ 2) =
      fun ω ↦ err ω ^ 2 + (2 * (err ω * wls ω) + wls ω ^ 2) := by
    ext ω
    rw [fhBlupTrain_sub_fhTrueTheta_eq hX β hσ hd hε0 ω i]
    dsimp [err, wls]
    ring
  rw [hexp, integral_add hint_e2 (hint_cross.fun_add hint_w2),
    integral_add hint_cross hint_w2, integral_const_mul]
  have h1 : ∫ ω, err ω ^ 2 ∂P = fhPrasadRaoG1 σsq d ε i :=
    integral_fhKnownTrain_sub_sq X β hσ hd hε0 hε1 i
  have h2 : ∫ ω, err ω * wls ω ∂P = 0 :=
    integral_knownErr_mul_wlsErr X β hσ hd hε0 hε1 i
  have h3 : ∫ ω, wls ω ^ 2 ∂P = fhPrasadRaoG2 X σsq d ε i := by
    have hsq : (fun ω ↦ wls ω ^ 2) = fun ω ↦ (1 - fhThinShrinkage σsq d ε i) ^ 2 *
        ((X *ᵥ fhWlsEstimate X σsq d ε (fhMarginalNoise ε ω)) i) ^ 2 := by
      ext ω
      dsimp [wls]
      ring
    rw [hsq, integral_const_mul, integral_x_mulVec_fhWlsEstimate_sq hX hσ hd hε0 hε1 i,
      fhPrasadRaoG2_def]
  rw [h1, h2, h3, mul_zero, zero_add]

/-- Averaged BLUP thinned MSE across `m` areas equals `m⁻¹ ∑_i (g_{1i}(ε) + g_{2i}(ε))`. -/
theorem fhThinnedMSE_fhBlupTrainEstimator {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    fhThinnedMSE X β σsq d ε (fhBlupTrainEstimator X σsq d ε) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (fhPrasadRaoG1 σsq d ε i + fhPrasadRaoG2 X σsq d ε i) := by
  rw [fhThinnedMSE_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_fhBlupTrain_sub_sq hX β hσ hd hε0 hε1 i

/-- Averaged BLUP full-data MSE across `m` areas equals `m⁻¹ ∑_i (g_{1i}(1) + g_{2i}(1))`. -/
theorem fhFullMSE_fhBlupEstimate {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) :
    fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (fhPrasadRaoG1 σsq d 1 i + fhPrasadRaoG2 X σsq d 1 i) := by
  rw [← fhThinnedMSE_one_eq_fhFullMSE X β σsq d (measurable_fhBlupEstimate X σsq d 1),
    ← fhBlupTrainEstimator_one X σsq d]
  exact fhThinnedMSE_fhBlupTrainEstimator hX β hσ hd one_pos le_rfl

/-- **Proposition:** Under the Fay--Herriot model with known
`\sigma^2` and estimated `\beta`, the BLUP MSE thinning gap decomposes as
`m⁻¹ ∑_i (Δ_i^{known}(ε) + (g_{2i}(ε) - g_{2i}(1)))`. -/
theorem fhBlupThinnedMSE_sub_fhFullMSE {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    fhThinnedMSE X β σsq d ε (fhBlupTrainEstimator X σsq d ε) -
        fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1) =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        (fhKnownAreaGap σsq d ε i +
          (fhPrasadRaoG2 X σsq d ε i - fhPrasadRaoG2 X σsq d 1 i)) := by
  rw [fhThinnedMSE_fhBlupTrainEstimator hX β hσ hd hε0 hε1,
    fhFullMSE_fhBlupEstimate hX β hσ hd, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← fhPrasadRaoG1_sub_one hσ (hd i) hε0]
  ring

/-- **Proposition, Intercept-Only Simplification:**
When `X = 1_m` (`m ≥ 1`), `g_{2i}(ε) = (1 - γ_i(ε))^2 / w(ε)`. -/
theorem fhBlupThinnedMSE_sub_fhFullMSE_intercept {m : ℕ} (hm : 0 < m) (β : Fin 1 → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let X : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun (_ : Fin m) (_ : Fin 1) ↦ (1 : ℝ)
    fhThinnedMSE X β σsq d ε (fhBlupTrainEstimator X σsq d ε) -
        fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (fhKnownAreaGap σsq d ε i +
        ((1 - fhThinShrinkage σsq d ε i) ^ 2 / fhScalarWeightSum σsq d ε -
          (1 - fhShrinkage σsq d i) ^ 2 / fhScalarWeightSum σsq d 1)) := by
  intro X
  have hX : Function.Injective X.mulVec := by
    intro v₁ v₂ hv
    ext k
    fin_cases k
    have hv0 := congr_fun hv ⟨0, hm⟩
    simpa [X, Matrix.mulVec, dotProduct] using hv0
  rw [fhBlupThinnedMSE_sub_fhFullMSE hX β hσ hd hε0 hε1]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fhPrasadRaoG2_intercept hm hσ hd hε0 i, fhPrasadRaoG2_intercept hm hσ hd one_pos i,
    fhThinShrinkage_one]

end BlupThinningGap

/-! ### Part 3: Monotonicity of `g_{1i}`, `g_{2i}`, and Corollary `cor:thinning_gap_monotone` -/

section ThinningGapMonotonicity

/-- Strict antitone monotonicity of Prasad--Rao `g_{1i}(ε)` on `(0, ∞)` when `d_i > 0`. -/
theorem fhPrasadRaoG1_strictAntiOn {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} {i : Fin m} (hdi : 0 < d i) :
    StrictAntiOn (fun ε ↦ fhPrasadRaoG1 σsq d ε i) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  have hε₁_pos : 0 < ε₁ := hε₁
  have hε₂_pos : 0 < ε₂ := hε₂
  rw [fhPrasadRaoG1_eq_div hσ d hε₂_pos i, fhPrasadRaoG1_eq_div hσ d hε₁_pos i]
  have hnum : 0 < σsq * d i := mul_pos hσ hdi
  have hden₁ : 0 < ε₁ * σsq + d i := add_pos (mul_pos hε₁_pos hσ) hdi
  have hden_lt : ε₁ * σsq + d i < ε₂ * σsq + d i := by nlinarith
  exact div_lt_div_of_pos_left hnum hden₁ hden_lt

/-- Strict antitone monotonicity of the known-parameter area gap `Δ_i(ε)` on `(0, ∞)`. -/
theorem fhKnownAreaGap_strictAntiOn {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} {i : Fin m} (hdi : 0 < d i) :
    StrictAntiOn (fun ε ↦ fhKnownAreaGap σsq d ε i) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  have hε₁_pos : 0 < ε₁ := hε₁
  have hε₂_pos : 0 < ε₂ := hε₂
  rw [← fhPrasadRaoG1_sub_one hσ hdi.le hε₂_pos, ← fhPrasadRaoG1_sub_one hσ hdi.le hε₁_pos]
  exact sub_lt_sub_right (fhPrasadRaoG1_strictAntiOn hσ hdi hε₁ hε₂ hlt) _

/-- Non-strict antitone monotonicity of Prasad--Rao `g_{2i}(ε)` on `(0, ∞)`. -/
theorem fhPrasadRaoG2_antitoneOn {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) (i : Fin m) :
    AntitoneOn (fun ε ↦ fhPrasadRaoG2 X σsq d ε i) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  dsimp only
  have hε₁_pos : 0 < ε₁ := hε₁
  have hε₂_pos : 0 < ε₂ := hε₂
  rw [fhPrasadRaoG2_def, fhPrasadRaoG2_def]
  have hsub_le : 1 - fhThinShrinkage σsq d ε₂ i ≤ 1 - fhThinShrinkage σsq d ε₁ i := by
    rw [one_sub_fhThinShrinkage_eq_div hσ hd hε₂_pos i,
      one_sub_fhThinShrinkage_eq_div hσ hd hε₁_pos i]
    have hden₁ : 0 < ε₁ * σsq + d i := add_pos_of_pos_of_nonneg (mul_pos hε₁_pos hσ) (hd i)
    exact div_le_div_of_nonneg_left (hd i) hden₁ (by nlinarith)
  have hsub_nn : 0 ≤ 1 - fhThinShrinkage σsq d ε₂ i := by
    rw [one_sub_fhThinShrinkage_eq_div hσ hd hε₂_pos i]
    exact div_nonneg (hd i) (add_pos_of_pos_of_nonneg (mul_pos hε₂_pos hσ) (hd i)).le
  have hsq_le : (1 - fhThinShrinkage σsq d ε₂ i) ^ 2 ≤
      (1 - fhThinShrinkage σsq d ε₁ i) ^ 2 :=
    sq_le_sq' (by linarith) hsub_le
  have hquad_le : (X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε₂)⁻¹ *ᵥ X i) ≤
      (X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε₁)⁻¹ *ᵥ X i) :=
    dotProduct_inv_mulVec_le_of_posSemidef_sub
      (fhPrecisionMatrix_posDef hX hσ hd hε₁_pos)
      (fhPrecisionMatrix_posDef hX hσ hd hε₂_pos)
      (fhPrecisionMatrix_sub_posSemidef X hσ hd hε₁_pos hle) (X i)
  have hquad_nn : 0 ≤ (X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε₂)⁻¹ *ᵥ X i) := by
    simpa using (fhPrecisionMatrix_posDef hX hσ hd hε₂_pos).inv.posSemidef.dotProduct_mulVec_nonneg
      (X i)
  exact mul_le_mul hsq_le hquad_le hquad_nn (sq_nonneg _)

/-- Strict antitone monotonicity of Prasad--Rao `g_{2i}(ε)` on `(0, ∞)` when `X_i ≠ 0` and
`d_j > 0`. -/
theorem fhPrasadRaoG2_strictAntiOn {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 < d j)
    {i : Fin m} (hxi : X i ≠ 0) :
    StrictAntiOn (fun ε ↦ fhPrasadRaoG2 X σsq d ε i) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  have hε₁_pos : 0 < ε₁ := hε₁
  have hε₂_pos : 0 < ε₂ := hε₂
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ (hd j).le
  rw [fhPrasadRaoG2_def, fhPrasadRaoG2_def]
  have hγ_lt : fhThinShrinkage σsq d ε₁ i < fhThinShrinkage σsq d ε₂ i :=
    fhThinShrinkage_strictMonoOn hσ hd i hε₁ hε₂ hlt
  have hsub_lt : 1 - fhThinShrinkage σsq d ε₂ i < 1 - fhThinShrinkage σsq d ε₁ i := by linarith
  have hsub_pos : 0 < 1 - fhThinShrinkage σsq d ε₂ i :=
    sub_pos.mpr (fhThinShrinkage_lt_one hσ hd hε₂_pos i)
  have hsq_lt : (1 - fhThinShrinkage σsq d ε₂ i) ^ 2 <
      (1 - fhThinShrinkage σsq d ε₁ i) ^ 2 := by
    nlinarith
  have hquad_le : (X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε₂)⁻¹ *ᵥ X i) ≤
      (X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε₁)⁻¹ *ᵥ X i) :=
    dotProduct_inv_mulVec_le_of_posSemidef_sub
      (fhPrecisionMatrix_posDef hX hσ hd_nn hε₁_pos)
      (fhPrecisionMatrix_posDef hX hσ hd_nn hε₂_pos)
      (fhPrecisionMatrix_sub_posSemidef X hσ hd_nn hε₁_pos hlt.le) (X i)
  have hquad_pos : 0 < (X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε₂)⁻¹ *ᵥ X i) := by
    simpa using (fhPrecisionMatrix_posDef hX hσ hd_nn hε₂_pos).inv.dotProduct_mulVec_pos hxi
  calc
    (1 - fhThinShrinkage σsq d ε₂ i) ^ 2 *
        ((X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε₂)⁻¹ *ᵥ X i))
      < (1 - fhThinShrinkage σsq d ε₁ i) ^ 2 *
          ((X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε₂)⁻¹ *ᵥ X i)) :=
        mul_lt_mul_of_pos_right hsq_lt hquad_pos
    _ ≤ (1 - fhThinShrinkage σsq d ε₁ i) ^ 2 *
          ((X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε₁)⁻¹ *ᵥ X i)) :=
        mul_le_mul_of_nonneg_left hquad_le (sq_nonneg _)

/-- Parameter-uncertainty comparison in **Proposition:**
`g_{2i}(1) ≤ g_{2i}(ε)` for `ε ∈ (0, 1]`. -/
theorem fhPrasadRaoG2_one_le {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin m) :
    fhPrasadRaoG2 X σsq d 1 i ≤ fhPrasadRaoG2 X σsq d ε i :=
  fhPrasadRaoG2_antitoneOn hX hσ hd i hε0 one_pos hε1

/-- Strict parameter-uncertainty increase in **Proposition:**
`g_{2i}(1) < g_{2i}(ε)` whenever `X_i ≠ 0`, `d_j > 0`, and `ε ∈ (0, 1)`. -/
theorem fhPrasadRaoG2_one_lt {m p : ℕ}
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 < d j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {i : Fin m} (hxi : X i ≠ 0) :
    fhPrasadRaoG2 X σsq d 1 i < fhPrasadRaoG2 X σsq d ε i :=
  fhPrasadRaoG2_strictAntiOn hX hσ hd hxi hε0 one_pos hε1

/-- Strict monotonic decrease of the known-parameter MSE thinning gap in `ε ∈ (0, 1]`. -/
theorem fhKnownThinnedMSE_sub_fhFullMSE_strictAntiOn {m p : ℕ} (hm : 0 < m)
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) :
    StrictAntiOn (fun ε ↦ fhThinnedMSE X β σsq d ε (fhKnownTrainEstimator X β σsq d ε) -
        fhFullMSE X β σsq d (fhKnownPosteriorMean X β σsq d 1))
      (Set.Ioc 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ (hd j).le
  rw [fhKnownThinnedMSE_sub_fhFullMSE X β hσ hd_nn hε₁.1 hε₁.2,
    fhKnownThinnedMSE_sub_fhFullMSE X β hσ hd_nn hε₂.1 hε₂.2]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (Nat.cast_pos.mpr hm))
  exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦
    fhKnownAreaGap_strictAntiOn hσ (hd i) hε₁.1 hε₂.1 hlt

/-- **Corollary:** For a full-rank design matrix `X` with
`m > 0`, `σ^2 > 0`, and `d_j > 0`, the BLUP MSE thinning gap is strictly decreasing in `ε` on
`(0, 1]`. -/
theorem fhBlupThinnedMSE_sub_fhFullMSE_strictAntiOn {m p : ℕ} (hm : 0 < m)
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) :
    StrictAntiOn (fun ε ↦ fhThinnedMSE X β σsq d ε (fhBlupTrainEstimator X σsq d ε) -
        fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1))
      (Set.Ioc 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ (hd j).le
  rw [fhBlupThinnedMSE_sub_fhFullMSE hX β hσ hd_nn hε₁.1 hε₁.2,
    fhBlupThinnedMSE_sub_fhFullMSE hX β hσ hd_nn hε₂.1 hε₂.2]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (Nat.cast_pos.mpr hm))
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
  have h1 : fhKnownAreaGap σsq d ε₂ i < fhKnownAreaGap σsq d ε₁ i :=
    fhKnownAreaGap_strictAntiOn hσ (hd i) hε₁.1 hε₂.1 hlt
  have h2 : fhPrasadRaoG2 X σsq d ε₂ i ≤ fhPrasadRaoG2 X σsq d ε₁ i :=
    fhPrasadRaoG2_antitoneOn hX hσ hd_nn i hε₁.1 hε₂.1 hlt.le
  linarith

/-- **Corollary** restricted to the open interval `(0, 1)`. -/
theorem fhBlupThinnedMSE_sub_fhFullMSE_strictAntiOn_Ioo {m p : ℕ} (hm : 0 < m)
    {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) :
    StrictAntiOn (fun ε ↦ fhThinnedMSE X β σsq d ε (fhBlupTrainEstimator X σsq d ε) -
        fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1))
      (Set.Ioo 0 1) :=
  (fhBlupThinnedMSE_sub_fhFullMSE_strictAntiOn hm hX β hσ hd).mono Set.Ioo_subset_Ioc_self

end ThinningGapMonotonicity

/-! ### Part 4: Concrete Two-Area Joint Non-Vacuity Instantiation -/

section NonVacuityExample

/-- Joint non-vacuity check instantiating `prop:thinning_gap`, `prop:thinning_gap2` (intercept-only
form), and `cor:thinning_gap_monotone` on a concrete two-area Fay--Herriot model
(`m = 2`, `p = 1`, `X = 1_2`, `σ^2 = 4`, `d = ![1, 2]`, `ε = 1/3`, `ε' = 2/3`). -/
theorem thinningGap_twoArea_joint_nonvacuity (β : Fin 1 → ℝ) :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)
    let σsq : ℝ := 4
    let d : Fin 2 → ℝ := ![1, 2]
    let ε : ℝ := 1 / 3
    let ε' : ℝ := 2 / 3
    fhThinnedMSE X β σsq d ε (fhKnownTrainEstimator X β σsq d ε) -
        fhFullMSE X β σsq d (fhKnownPosteriorMean X β σsq d 1) = (104 : ℝ) / 105 ∧
      fhThinnedMSE X β σsq d ε (fhBlupTrainEstimator X σsq d ε) -
          fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1) = (356 : ℝ) / 187 ∧
      fhThinnedMSE X β σsq d ε' (fhBlupTrainEstimator X σsq d ε') -
          fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1) <
        fhThinnedMSE X β σsq d ε (fhBlupTrainEstimator X σsq d ε) -
          fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1) := by
  intro X σsq d ε ε'
  have hσ : 0 < σsq := by norm_num [σsq]
  have hd_pos : ∀ j : Fin 2, 0 < d j := fun j ↦ by fin_cases j <;> norm_num [d]
  have hd_nn : ∀ j : Fin 2, 0 ≤ d j := fun j ↦ (hd_pos j).le
  have hX : Function.Injective X.mulVec := by
    intro v₁ v₂ hv
    ext k
    fin_cases k
    simpa [X, Matrix.mulVec, dotProduct] using congr_fun hv 0
  have hknown :
      fhThinnedMSE X β σsq d ε (fhKnownTrainEstimator X β σsq d ε) -
        fhFullMSE X β σsq d (fhKnownPosteriorMean X β σsq d 1) = (104 : ℝ) / 105 := by
    rw [fhKnownThinnedMSE_sub_fhFullMSE X β hσ hd_nn (by norm_num [ε]) (by norm_num [ε]),
      Fin.sum_univ_two]
    simp [fhKnownAreaGap_def, fhThinShrinkage_def, fhShrinkage_def, σsq, d, ε]
    norm_num
  have hblup :
      fhThinnedMSE X β σsq d ε (fhBlupTrainEstimator X σsq d ε) -
        fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1) = (356 : ℝ) / 187 := by
    have h := fhBlupThinnedMSE_sub_fhFullMSE_intercept (by decide : 0 < 2) β hσ hd_nn
      (ε := ε) (by norm_num [ε]) (by norm_num [ε])
    change fhThinnedMSE X β σsq d ε (fhBlupTrainEstimator X σsq d ε) -
        fhFullMSE X β σsq d (fhBlupEstimate X σsq d 1) = _ at h
    rw [h, Fin.sum_univ_two]
    simp [fhKnownAreaGap_def, fhThinShrinkage_def, fhShrinkage_def, fhScalarWeightSum_def,
      Fin.sum_univ_two, σsq, d, ε]
    norm_num
  have hmono := fhBlupThinnedMSE_sub_fhFullMSE_strictAntiOn (by decide : 0 < 2) hX β hσ hd_pos
    (a := ε) (b := ε') (by constructor <;> norm_num [ε]) (by constructor <;> norm_num [ε'])
    (by norm_num [ε, ε'])
  exact ⟨hknown, hblup, hmono⟩

end NonVacuityExample

end Papers.arxiv_2604_04141
