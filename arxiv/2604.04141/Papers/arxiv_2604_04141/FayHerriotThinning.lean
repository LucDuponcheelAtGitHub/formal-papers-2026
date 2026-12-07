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

public import Papers.arxiv_2604_04141.MseValidation
public import Papers.arxiv_2604_04141.FayHerriotModel

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Joint Fay--Herriot Random-Effects and Data-Thinning Probability Space

Joint hierarchical probability space coupling the Fay--Herriot area-level random-effects model
`θ_i = x_iᵀ β + u_i` (`u_i ∼^{iid} N(0, σ^2)`) with Gaussian sampling
`y_i | θ_i ∼^{ind} N(θ_i, d_i)` and Gaussian data thinning `(y_i^{(1)}, y_i^{(2)})` across `m`
small areas, together with disintegration identities connecting the hierarchical model
expectations to the finite-population oracle MSEs `fullOracleMSE`, `thinnedOracleMSE`, and
`thinnedMSEEstimator` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_04141.fhThinningMeasure`: joint product probability measure across `m`
  areas generating random effects `u_i ∼ N(0, σ^2)` and independent centered sampling/thinning
  pairs `(e_i, w_i) ∼ thinningBaseMeasure 0 d_i d_i ε`.
- `Papers.arxiv_2604_04141.fhRandomEffect`,
  `Papers.arxiv_2604_04141.fhTrueTheta`,
  `Papers.arxiv_2604_04141.fhThinningSample`,
  `Papers.arxiv_2604_04141.fhFullObs`,
  `Papers.arxiv_2604_04141.fhTestObs`,
  `Papers.arxiv_2604_04141.fhTrainObs`,
  `Papers.arxiv_2604_04141.fhMSEEstimator`: canonical random-effect, true small-area mean,
  coupled thinning sample, full/training/test direct observations, and single-split MSE estimator
  under the Fay--Herriot model.
- `Papers.arxiv_2604_04141.fhFullMSE`,
  `Papers.arxiv_2604_04141.fhThinnedMSE`,
  `Papers.arxiv_2604_04141.fhFullMSE_eq_integral_fullOracleMSE`,
  `Papers.arxiv_2604_04141.fhThinnedMSE_eq_integral_thinnedOracleMSE`,
  `Papers.arxiv_2604_04141.fhThinnedMSE_one_eq_fhFullMSE`: joint Fay--Herriot full-data and
  thinned-data MSEs and their exact Fubini identities with `fullOracleMSE` and `thinnedOracleMSE`.

## Source correspondence

From `main_v2.tex` (`arXiv:2604.04141v3`):

- Section 3.3 (`\label{sec:thinning_gap}`, lines 391--408): hierarchical Fay--Herriot data
  generation `y_i ∼ N(θ_i, d_i)`, `θ_i = x_iᵀ β + u_i`, `u_i ∼^{iid} N(0, σ^2)` coupled with
  Gaussian data thinning.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real ProbabilityTheory.DataThinning
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2604_04141

section FayHerriotThinningSpace

/-- Joint hierarchical probability measure across `m` areas generating independent random effects
`u_i ∼ N(0, σ^2)` and centered Gaussian sampling-and-thinning pairs
`(e_i, w_i) ∼ thinningBaseMeasure 0 d_i d_i ε`. -/
def fhThinningMeasure {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    Measure (Fin m → ℝ × (ℝ × ℝ)) :=
  Measure.pi fun i ↦
    (gaussianReal 0 σsq.toNNReal).prod (thinningBaseMeasure 0 (d i) (d i) ε)

lemma fhThinningMeasure_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    fhThinningMeasure σsq d ε = Measure.pi fun i ↦
      (gaussianReal 0 σsq.toNNReal).prod (thinningBaseMeasure 0 (d i) (d i) ε) := by rfl

instance isProbabilityMeasure_fhThinningMeasure {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    IsProbabilityMeasure (fhThinningMeasure σsq d ε) := by
  rw [fhThinningMeasure]
  infer_instance

/-- Area-level random effect vector `u_i = (ω i).1` on the Fay--Herriot sample space. -/
def fhRandomEffect {m : ℕ} (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) : ℝ :=
  (ω i).1

lemma fhRandomEffect_def {m : ℕ} :
    fhRandomEffect (m := m) = fun ω i ↦ (ω i).1 := by rfl

@[simp, grind =]
lemma fhRandomEffect_apply {m : ℕ} (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhRandomEffect ω i = (ω i).1 := by rfl

@[fun_prop]
lemma measurable_fhRandomEffect {m : ℕ} : Measurable (fhRandomEffect (m := m)) := by
  rw [fhRandomEffect_def, measurable_pi_iff]
  exact fun i ↦ measurable_fst.comp (measurable_pi_apply i)

/-- True small-area mean vector `θ_i = x_iᵀ β + u_i` under the Fay--Herriot model. -/
def fhTrueTheta {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) : ℝ :=
  (X *ᵥ β) i + (ω i).1

lemma fhTrueTheta_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) :
    fhTrueTheta X β = fun ω i ↦ (X *ᵥ β) i + (ω i).1 := by rfl

@[simp, grind =]
lemma fhTrueTheta_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhTrueTheta X β ω i = (X *ᵥ β) i + (ω i).1 := by rfl

@[fun_prop]
lemma measurable_fhTrueTheta {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) :
    Measurable (fhTrueTheta X β) := by
  rw [fhTrueTheta_def, measurable_pi_iff]
  exact fun i ↦ measurable_const.add (measurable_fst.comp (measurable_pi_apply i))

/-- Coupled multi-area thinning sample `(y_i, w_i) = (θ_i + e_i, w_i)` on `Fin m → ℝ × ℝ`. -/
def fhThinningSample {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) : ℝ × ℝ :=
  (fhTrueTheta X β ω i + (ω i).2.1, (ω i).2.2)

lemma fhThinningSample_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) :
    fhThinningSample X β = fun ω i ↦ (fhTrueTheta X β ω i + (ω i).2.1, (ω i).2.2) := by rfl

@[simp, grind =]
lemma fhThinningSample_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhThinningSample X β ω i = ((X *ᵥ β) i + (ω i).1 + (ω i).2.1, (ω i).2.2) := by rfl

@[fun_prop]
lemma measurable_fhThinningSample {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) :
    Measurable (fhThinningSample X β) := by
  rw [fhThinningSample_def, measurable_pi_iff]
  intro i
  have hu : Measurable fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ fhTrueTheta X β ω i :=
    (measurable_pi_apply i).comp (measurable_fhTrueTheta X β)
  have he : Measurable fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ (ω i).2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
  have hw : Measurable fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ (ω i).2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))
  exact (hu.add he).prodMk hw

/-- Full direct observation vector `y_i = θ_i + e_i` under the Fay--Herriot model. -/
def fhFullObs {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) : Fin m → ℝ :=
  multiAreaFull (fhThinningSample X β ω)

lemma fhFullObs_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) :
    fhFullObs X β = fun ω ↦ multiAreaFull (fhThinningSample X β ω) := by rfl

@[simp, grind =]
lemma fhFullObs_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhFullObs X β ω i = (X *ᵥ β) i + (ω i).1 + (ω i).2.1 := by rfl

@[fun_prop]
lemma measurable_fhFullObs {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) :
    Measurable (fhFullObs X β) := by
  rw [fhFullObs_def, measurable_pi_iff]
  exact fun i ↦ measurable_thinningFull.comp
    ((measurable_pi_apply i).comp (measurable_fhThinningSample X β))

/-- Thinned training observation vector `y^{(1)}` under the Fay--Herriot model. -/
def fhTrainObs {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (ε : ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) : Fin m → ℝ :=
  multiAreaTrain ε (fhThinningSample X β ω)

lemma fhTrainObs_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (ε : ℝ) :
    fhTrainObs X β ε = fun ω ↦ multiAreaTrain ε (fhThinningSample X β ω) := by rfl

@[simp, grind =]
lemma fhTrainObs_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (ε : ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhTrainObs X β ε ω i = ε * ((X *ᵥ β) i + (ω i).1 + (ω i).2.1) + (ω i).2.2 := by rfl

@[fun_prop]
lemma measurable_fhTrainObs {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (ε : ℝ) :
    Measurable (fhTrainObs X β ε) := by
  rw [fhTrainObs_def, measurable_pi_iff]
  exact fun i ↦ (measurable_thinningTrain ε).comp
    ((measurable_pi_apply i).comp (measurable_fhThinningSample X β))

/-- Thinned test observation vector `y^{(2)}` under the Fay--Herriot model. -/
def fhTestObs {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (ε : ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) : Fin m → ℝ :=
  multiAreaTest ε (fhThinningSample X β ω)

lemma fhTestObs_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (ε : ℝ) :
    fhTestObs X β ε = fun ω ↦ multiAreaTest ε (fhThinningSample X β ω) := by rfl

@[simp, grind =]
lemma fhTestObs_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (ε : ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) :
    fhTestObs X β ε ω i = (1 - ε) * ((X *ᵥ β) i + (ω i).1 + (ω i).2.1) - (ω i).2.2 := by rfl

@[fun_prop]
lemma measurable_fhTestObs {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) (ε : ℝ) :
    Measurable (fhTestObs X β ε) := by
  rw [fhTestObs_def, measurable_pi_iff]
  exact fun i ↦ (measurable_thinningTest ε).comp
    ((measurable_pi_apply i).comp (measurable_fhThinningSample X β))

/-- Single-split data-thinning MSE estimator evaluated on the coupled Fay--Herriot sample. -/
def fhMSEEstimator {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) : ℝ :=
  thinnedMSEEstimator d ε thetaHat1 (fhThinningSample X β ω)

lemma fhMSEEstimator_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) :
    fhMSEEstimator X β d ε thetaHat1 =
      fun ω ↦ thinnedMSEEstimator d ε thetaHat1 (fhThinningSample X β ω) := by rfl

@[simp, grind =]
lemma fhMSEEstimator_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ)
    (ω : Fin m → ℝ × (ℝ × ℝ)) :
    fhMSEEstimator X β d ε thetaHat1 ω =
      thinnedMSEEstimator d ε thetaHat1 (fhThinningSample X β ω) := by rfl

/-- Mutual independence across areas `i : Fin m` of the area-level coordinates `ω i` under
`fhThinningMeasure`. -/
theorem iIndepFun_fhAreaCoords {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    iIndepFun (fun (i : Fin m) (ω : Fin m → ℝ × (ℝ × ℝ)) ↦ ω i)
      (fhThinningMeasure σsq d ε) := by
  rw [fhThinningMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Marginal Gaussian law `u_i ∼ N(0, σ^2)` of area `i`'s random effect under
`fhThinningMeasure`. -/
theorem hasLaw_fhRandomEffect_coord {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) :
    HasLaw (fun ω ↦ fhRandomEffect ω i) (gaussianReal 0 σsq.toNNReal)
      (fhThinningMeasure σsq d ε) := by
  have heval : HasLaw (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω i)
      ((gaussianReal 0 σsq.toNNReal).prod (thinningBaseMeasure 0 (d i) (d i) ε))
      (fhThinningMeasure σsq d ε) :=
    ⟨(measurable_pi_apply i).aemeasurable, by
      rw [fhThinningMeasure_def]
      exact (measurePreserving_eval _ i).map_eq⟩
  have hfst : HasLaw (fun q : ℝ × (ℝ × ℝ) ↦ q.1) (gaussianReal 0 σsq.toNNReal)
      ((gaussianReal 0 σsq.toNNReal).prod (thinningBaseMeasure 0 (d i) (d i) ε)) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod]; simp⟩
  exact hfst.comp heval

/-- Marginal law `(e_i, w_i) ∼ thinningBaseMeasure 0 d_i d_i ε` of area `i`'s centered
sampling-and-thinning pair under `fhThinningMeasure`. -/
theorem hasLaw_fhZeroThinning_coord {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) :
    HasLaw (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ (ω i).2) (thinningBaseMeasure 0 (d i) (d i) ε)
      (fhThinningMeasure σsq d ε) := by
  have heval : HasLaw (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω i)
      ((gaussianReal 0 σsq.toNNReal).prod (thinningBaseMeasure 0 (d i) (d i) ε))
      (fhThinningMeasure σsq d ε) :=
    ⟨(measurable_pi_apply i).aemeasurable, by
      rw [fhThinningMeasure_def]
      exact (measurePreserving_eval _ i).map_eq⟩
  have hsnd : HasLaw (fun q : ℝ × (ℝ × ℝ) ↦ q.2) (thinningBaseMeasure 0 (d i) (d i) ε)
      ((gaussianReal 0 σsq.toNNReal).prod (thinningBaseMeasure 0 (d i) (d i) ε)) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod]; simp⟩
  exact hsnd.comp heval

/-- Independence between area `i`'s random effect `u_i` and its centered sampling/thinning pair
`(e_i, w_i)` under `fhThinningMeasure`. -/
theorem indepFun_fhRandomEffect_zeroThinning_coord {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ)
    (ε : ℝ) (i : Fin m) :
    IndepFun (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ fhRandomEffect ω i) (fun ω ↦ (ω i).2)
      (fhThinningMeasure σsq d ε) := by
  have heval : HasLaw (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ (fhRandomEffect ω i, (ω i).2))
      ((gaussianReal 0 σsq.toNNReal).prod (thinningBaseMeasure 0 (d i) (d i) ε))
      (fhThinningMeasure σsq d ε) :=
    ⟨(measurable_pi_apply i).aemeasurable, by
      change (fhThinningMeasure σsq d ε).map (fun ω ↦ ω i) = _
      rw [fhThinningMeasure_def]
      exact (measurePreserving_eval _ i).map_eq⟩
  exact (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_fhRandomEffect_coord σsq d ε i)
    (hasLaw_fhZeroThinning_coord σsq d ε i)).mpr heval

private lemma map_shift_multiAreaThinningMeasure {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ) :
    (multiAreaThinningMeasure 0 d ε).map
        (fun (ew : Fin m → ℝ × ℝ) (i : Fin m) ↦ (θ i + (ew i).1, (ew i).2)) =
      multiAreaThinningMeasure θ d ε := by
  let shift : Fin m → ℝ × ℝ → ℝ × ℝ := fun i p ↦ (θ i + p.1, p.2)
  have hshift_meas : ∀ i, Measurable (shift i) :=
    fun i ↦ ((measurable_const_add (θ i)).comp measurable_fst).prodMk measurable_snd
  change (Measure.pi fun i : Fin m ↦ thinningBaseMeasure 0 (d i) (d i) ε).map
    (fun ew i ↦ shift i (ew i)) = _
  rw [Measure.pi_map_pi fun i ↦ (hshift_meas i).aemeasurable, multiAreaThinningMeasure_def]
  congr 1
  ext i : 1
  rw [thinningBaseMeasure_def, thinningBaseMeasure_def]
  have hshift_eq : shift i = Prod.map (fun x : ℝ ↦ θ i + x) id := rfl
  rw [hshift_eq, ← Measure.map_prod_map _ _ (measurable_const_add (θ i)) measurable_id,
    gaussianReal_map_const_add, zero_add, Measure.map_id]

/-- Joint product law of `(fhRandomEffect, fun ω i ↦ (ω i).2)` under `fhThinningMeasure`. -/
theorem hasLaw_fhRandomEffect_prod_zeroThinning {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    HasLaw (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ (fhRandomEffect ω, fun i ↦ (ω i).2))
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 σsq.toNNReal).prod
        (multiAreaThinningMeasure 0 d ε))
      (fhThinningMeasure σsq d ε) := by
  have hp := measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin m)
    (fun _ ↦ gaussianReal 0 σsq.toNNReal) (fun i ↦ thinningBaseMeasure 0 (d i) (d i) ε)
  exact ⟨(measurable_fhRandomEffect.prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))).aemeasurable,
    by
      change (fhThinningMeasure σsq d ε).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin m)) = _
      rw [fhThinningMeasure_def, multiAreaThinningMeasure_def]
      exact hp.map_eq⟩

/-- Joint Fay--Herriot full-data MSE averaged across `m` areas over random effects and sampling
noise. -/
def fhFullMSE {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (thetaHat : (Fin m → ℝ) → Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, (thetaHat (fhFullObs X β ω) i - fhTrueTheta X β ω i) ^ 2
      ∂(fhThinningMeasure σsq d 1)

lemma fhFullMSE_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (thetaHat : (Fin m → ℝ) → Fin m → ℝ) :
    fhFullMSE X β σsq d thetaHat = (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, (thetaHat (fhFullObs X β ω) i - fhTrueTheta X β ω i) ^ 2
        ∂(fhThinningMeasure σsq d 1) := by rfl

/-- Joint Fay--Herriot thinned-data MSE averaged across `m` areas over random effects, sampling
noise, and data thinning with parameter `ε`. -/
def fhThinnedMSE {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, (thetaHat1 (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) ^ 2
      ∂(fhThinningMeasure σsq d ε)

lemma fhThinnedMSE_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) :
    fhThinnedMSE X β σsq d ε thetaHat1 = (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, (thetaHat1 (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) ^ 2
        ∂(fhThinningMeasure σsq d ε) := by rfl

/-- Under `fhThinningMeasure σsq d ε`, the full-data observation and true parameter pair
`(fhFullObs X β ω, fhTrueTheta X β ω)` has a distribution independent of `ε`. -/
theorem hasLaw_fhFullObs_prod_fhTrueTheta {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    HasLaw (fun ω ↦ (fhFullObs X β ω, fhTrueTheta X β ω))
      ((Measure.pi fun i : Fin m ↦
          (gaussianReal 0 σsq.toNNReal).prod (gaussianReal 0 (d i).toNNReal)).map
        fun ue ↦ (fun i ↦ (X *ᵥ β) i + (ue i).1 + (ue i).2, fun i ↦ (X *ᵥ β) i + (ue i).1))
      (fhThinningMeasure σsq d ε) := by
  let dropW : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.1, q.2.1)
  have hdrop_meas : Measurable dropW :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hdrop_pi_meas : Measurable (fun (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) ↦ dropW (ω i)) :=
    measurable_pi_iff.mpr fun i ↦ hdrop_meas.comp (measurable_pi_apply i)
  have hpi_map : (fhThinningMeasure σsq d ε).map (fun ω i ↦ dropW (ω i)) =
      Measure.pi fun i : Fin m ↦
        (gaussianReal 0 σsq.toNNReal).prod (gaussianReal 0 (d i).toNNReal) := by
    rw [fhThinningMeasure_def, Measure.pi_map_pi fun _ ↦ hdrop_meas.aemeasurable]
    congr 1
    ext i : 1
    have hfst_snd : dropW = Prod.map id Prod.fst := rfl
    rw [hfst_snd, thinningBaseMeasure_def,
      ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod]
    simp
  let Φ : (Fin m → ℝ × ℝ) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun ue ↦ (fun i ↦ (X *ᵥ β) i + (ue i).1 + (ue i).2, fun i ↦ (X *ᵥ β) i + (ue i).1)
  have hΦ_meas : Measurable Φ := by
    refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
    · exact (measurable_const.add (measurable_fst.comp (measurable_pi_apply i))).add
        (measurable_snd.comp (measurable_pi_apply i))
    · exact measurable_const.add (measurable_fst.comp (measurable_pi_apply i))
  refine ⟨((measurable_fhFullObs X β).prodMk (measurable_fhTrueTheta X β)).aemeasurable, ?_⟩
  rw [← hpi_map, Measure.map_map hΦ_meas hdrop_pi_meas]
  refine congrArg (Measure.map · (fhThinningMeasure σsq d ε)) ?_
  ext ω i
  · simp [Φ, dropW]
  · simp [Φ, dropW]

/-- `fhFullMSE` equals the expectation across `fhThinningMeasure σsq d ε` for any `ε : ℝ`. -/
theorem fhFullMSE_eq_integral_eps {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) {thetaHat : (Fin m → ℝ) → Fin m → ℝ}
    (htheta : Measurable thetaHat) :
    fhFullMSE X β σsq d thetaHat = (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, (thetaHat (fhFullObs X β ω) i - fhTrueTheta X β ω i) ^ 2
        ∂(fhThinningMeasure σsq d ε) := by
  rw [fhFullMSE_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let g : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ (thetaHat p.1 i - p.2 i) ^ 2
  have hg : Measurable g :=
    (((measurable_pi_apply i).comp (htheta.comp measurable_fst)).sub
      ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  have h1 := (hasLaw_fhFullObs_prod_fhTrueTheta X β σsq d 1).integral_comp hg.aestronglyMeasurable
  have hε := (hasLaw_fhFullObs_prod_fhTrueTheta X β σsq d ε).integral_comp hg.aestronglyMeasurable
  exact h1.trans hε.symm

/-- Marginal i.i.d. Gaussian law of `fhRandomEffect` under `fhThinningMeasure`. -/
theorem hasLaw_fhRandomEffect {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    HasLaw (fhRandomEffect (m := m))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 σsq.toNNReal)
      (fhThinningMeasure σsq d ε) := by
  refine ⟨measurable_fhRandomEffect.aemeasurable, ?_⟩
  rw [fhThinningMeasure_def, fhRandomEffect_def,
    Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
  congr 1
  ext i : 1
  rw [Measure.map_fst_prod]
  simp

/-- Exact Fubini identity connecting `fhThinnedMSE` to the finite-population `thinnedOracleMSE`
averaged over the Fay--Herriot random-effects distribution. -/
theorem fhThinnedMSE_eq_integral_thinnedOracleMSE {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1)
    (hint : ∀ i, Integrable
      (fun ω ↦ (thetaHat1 (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) ^ 2)
      (fhThinningMeasure σsq d ε)) :
    fhThinnedMSE X β σsq d ε thetaHat1 =
      ∫ ω, thinnedOracleMSE (fhTrueTheta X β ω) d ε thetaHat1
        ∂(fhThinningMeasure σsq d ε) := by
  let μU := Measure.pi fun _ : Fin m ↦ gaussianReal 0 σsq.toNNReal
  let μEW := multiAreaThinningMeasure 0 d ε
  have hprod_law := hasLaw_fhRandomEffect_prod_zeroThinning σsq d ε
  have hU_law : HasLaw (fhRandomEffect (m := m)) μU (fhThinningMeasure σsq d ε) :=
    hasLaw_fhRandomEffect σsq d ε
  have hslice_eq : ∀ (u : Fin m → ℝ) (i : Fin m),
      ∫ ew, (thetaHat1 (multiAreaTrain ε (fun j ↦ ((X *ᵥ β) j + u j + (ew j).1, (ew j).2))) i -
          ((X *ᵥ β) i + u i)) ^ 2 ∂μEW =
        ∫ z, (thetaHat1 (multiAreaTrain ε z) i - ((X *ᵥ β) i + u i)) ^ 2
          ∂(multiAreaThinningMeasure (fun j ↦ (X *ᵥ β) j + u j) d ε) := by
    intro u i
    rw [← map_shift_multiAreaThinningMeasure (fun j ↦ (X *ᵥ β) j + u j) d ε]
    have hf_meas : Measurable (fun z : Fin m → ℝ × ℝ ↦
        (thetaHat1 (multiAreaTrain ε z) i - ((X *ᵥ β) i + u i)) ^ 2) := by
      have htr : Measurable (multiAreaTrain (ι := Fin m) ε) :=
        measurable_pi_iff.mpr fun j ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply j)
      exact (((measurable_pi_apply i).comp (htheta.comp htr)).sub_const _).pow_const 2
    have hsh_meas : Measurable (fun (ew : Fin m → ℝ × ℝ) (j : Fin m) ↦
        ((X *ᵥ β) j + u j + (ew j).1, (ew j).2)) :=
      measurable_pi_iff.mpr fun j ↦
        ((measurable_const.add (measurable_fst.comp (measurable_pi_apply j))).prodMk
          (measurable_snd.comp (measurable_pi_apply j)))
    exact (integral_map hsh_meas.aemeasurable hf_meas.aestronglyMeasurable).symm
  have hterm : ∀ i : Fin m,
      ∫ ω, (thetaHat1 (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) ^ 2
          ∂(fhThinningMeasure σsq d ε) =
        ∫ ω, (∫ z, (thetaHat1 (multiAreaTrain ε z) i - fhTrueTheta X β ω i) ^ 2
          ∂(multiAreaThinningMeasure (fhTrueTheta X β ω) d ε)) ∂(fhThinningMeasure σsq d ε) := by
    intro i
    let g : (Fin m → ℝ) × (Fin m → ℝ × ℝ) → ℝ := fun q ↦
      (thetaHat1 (multiAreaTrain ε (fun j ↦ ((X *ᵥ β) j + q.1 j + (q.2 j).1, (q.2 j).2))) i -
        ((X *ᵥ β) i + q.1 i)) ^ 2
    have hg_meas : Measurable g := by
      have hsh : Measurable fun q : (Fin m → ℝ) × (Fin m → ℝ × ℝ) ↦
          fun j : Fin m ↦ ((X *ᵥ β) j + q.1 j + (q.2 j).1, (q.2 j).2) := by
        rw [measurable_pi_iff]
        intro j
        have h1 : Measurable fun q : (Fin m → ℝ) × (Fin m → ℝ × ℝ) ↦ q.1 j :=
          (measurable_pi_apply j).comp measurable_fst
        have h21 : Measurable fun q : (Fin m → ℝ) × (Fin m → ℝ × ℝ) ↦ (q.2 j).1 :=
          measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
        have h22 : Measurable fun q : (Fin m → ℝ) × (Fin m → ℝ × ℝ) ↦ (q.2 j).2 :=
          measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)
        exact ((measurable_const.add h1).add h21).prodMk h22
      have htr : Measurable (multiAreaTrain (ι := Fin m) ε) :=
        measurable_pi_iff.mpr fun j ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply j)
      exact (((measurable_pi_apply i).comp (htheta.comp (htr.comp hsh))).sub
        (measurable_const.add ((measurable_pi_apply i).comp measurable_fst))).pow_const 2
    have hcomp_g : g ∘ (fun ω ↦ (fhRandomEffect ω, fun j ↦ (ω j).2)) =
        fun ω ↦ (thetaHat1 (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) ^ 2 := rfl
    have hg_int : Integrable g (μU.prod μEW) := by
      rw [← hprod_law.map_eq]
      exact (integrable_map_measure hg_meas.aestronglyMeasurable hprod_law.aemeasurable).mpr
        (hcomp_g.symm ▸ hint i)
    have hL : ∫ ω, (thetaHat1 (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) ^ 2
          ∂(fhThinningMeasure σsq d ε) = ∫ q, g q ∂(μU.prod μEW) := by
      change ∫ ω, g (fhRandomEffect ω, fun j ↦ (ω j).2) ∂(fhThinningMeasure σsq d ε) = _
      exact hprod_law.integral_comp hg_meas.aestronglyMeasurable
    rw [hL, integral_prod g hg_int]
    dsimp only [g]
    simp_rw [hslice_eq]
    have hslice_sm : StronglyMeasurable (fun u : Fin m → ℝ ↦
        ∫ ew, g (u, ew) ∂μEW) := hg_meas.stronglyMeasurable.integral_prod_right'
    have hslice_sm' : StronglyMeasurable (fun u : Fin m → ℝ ↦
        ∫ z, (thetaHat1 (multiAreaTrain ε z) i - ((X *ᵥ β) i + u i)) ^ 2
          ∂(multiAreaThinningMeasure (fun j ↦ (X *ᵥ β) j + u j) d ε)) := by
      have heq : (fun u : Fin m → ℝ ↦
          ∫ z, (thetaHat1 (multiAreaTrain ε z) i - ((X *ᵥ β) i + u i)) ^ 2
            ∂(multiAreaThinningMeasure (fun j ↦ (X *ᵥ β) j + u j) d ε)) =
          fun u ↦ ∫ ew, g (u, ew) ∂μEW := by
        ext u
        exact (hslice_eq u i).symm
      rwa [heq]
    have hU_comp := (hU_law.integral_comp hslice_sm'.aestronglyMeasurable).symm
    exact hU_comp
  have hint_inner : ∀ i : Fin m,
      Integrable (fun ω ↦ ∫ z, (thetaHat1 (multiAreaTrain ε z) i - fhTrueTheta X β ω i) ^ 2
        ∂(multiAreaThinningMeasure (fhTrueTheta X β ω) d ε)) (fhThinningMeasure σsq d ε) := by
    intro i
    let g : (Fin m → ℝ) × (Fin m → ℝ × ℝ) → ℝ := fun q ↦
      (thetaHat1 (multiAreaTrain ε (fun j ↦ ((X *ᵥ β) j + q.1 j + (q.2 j).1, (q.2 j).2))) i -
        ((X *ᵥ β) i + q.1 i)) ^ 2
    have hg_meas : Measurable g := by
      have hsh : Measurable fun q : (Fin m → ℝ) × (Fin m → ℝ × ℝ) ↦
          fun j : Fin m ↦ ((X *ᵥ β) j + q.1 j + (q.2 j).1, (q.2 j).2) :=
        measurable_pi_iff.mpr fun j ↦
          (((measurable_const.add ((measurable_pi_apply j).comp measurable_fst)).add
            (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))).prodMk
            (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))
      have htr : Measurable (multiAreaTrain (ι := Fin m) ε) :=
        measurable_pi_iff.mpr fun j ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply j)
      exact (((measurable_pi_apply i).comp (htheta.comp (htr.comp hsh))).sub
        (measurable_const.add ((measurable_pi_apply i).comp measurable_fst))).pow_const 2
    have hcomp_g : g ∘ (fun ω ↦ (fhRandomEffect ω, fun j ↦ (ω j).2)) =
        fun ω ↦ (thetaHat1 (fhTrainObs X β ε ω) i - fhTrueTheta X β ω i) ^ 2 := rfl
    have hg_int : Integrable g (μU.prod μEW) := by
      rw [← hprod_law.map_eq]
      exact (integrable_map_measure hg_meas.aestronglyMeasurable hprod_law.aemeasurable).mpr
        (hcomp_g.symm ▸ hint i)
    have h1 := hU_law.integrable_fun_comp hg_int.integral_prod_left
    exact h1.congr (Filter.Eventually.of_forall fun ω ↦ hslice_eq (fhRandomEffect ω) i)
  rw [fhThinnedMSE_def]
  simp_rw [hterm, thinnedOracleMSE_def]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_inner i, ← integral_const_mul]

/-- At `ε = 1`, `fhThinnedMSE` coincides with `fhFullMSE`. -/
theorem fhThinnedMSE_one_eq_fhFullMSE {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ)
    {thetaHat : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat) :
    fhThinnedMSE X β σsq d 1 thetaHat = fhFullMSE X β σsq d thetaHat := by
  rw [fhThinnedMSE_def, fhFullMSE_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlaw_eq :
      (fhThinningMeasure σsq d 1).map (fun ω ↦ (fhTrainObs X β 1 ω, fhTrueTheta X β ω)) =
        (fhThinningMeasure σsq d 1).map (fun ω ↦ (fhFullObs X β ω, fhTrueTheta X β ω)) := by
    have hw0 : ∀ j : Fin m, ((1 : ℝ) * (1 - 1) * d j).toNNReal = 0 := fun _ ↦ by simp
    have hpi_eq : fhThinningMeasure σsq d 1 = Measure.pi fun j : Fin m ↦
        (gaussianReal 0 σsq.toNNReal).prod
          ((gaussianReal 0 (d j).toNNReal).prod (Measure.dirac 0)) := by
      rw [fhThinningMeasure_def]
      congr 1
      ext j : 1
      rw [thinningBaseMeasure_def, hw0 j, gaussianReal_zero_var]
    rw [hpi_eq]
    refine Measure.map_congr ?_
    have hae_coord : ∀ j : Fin m, ∀ᵐ ω ∂(Measure.pi fun k : Fin m ↦
        (gaussianReal 0 σsq.toNNReal).prod
          ((gaussianReal 0 (d k).toNNReal).prod (Measure.dirac (0 : ℝ)))),
        (ω j).2.2 = 0 := by
      intro j
      have h1j : HasLaw (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω j)
          ((gaussianReal 0 σsq.toNNReal).prod
            ((gaussianReal 0 (d j).toNNReal).prod (Measure.dirac 0)))
          (Measure.pi fun k : Fin m ↦
            (gaussianReal 0 σsq.toNNReal).prod
              ((gaussianReal 0 (d k).toNNReal).prod (Measure.dirac 0))) :=
        ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
      have h2j : HasLaw (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) (Measure.dirac 0)
          ((gaussianReal 0 σsq.toNNReal).prod
            ((gaussianReal 0 (d j).toNNReal).prod (Measure.dirac 0))) :=
        ⟨(measurable_snd.comp measurable_snd).aemeasurable, by
          have hcomp : (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) = Prod.snd ∘ Prod.snd := rfl
          rw [hcomp, ← Measure.map_map measurable_snd measurable_snd,
            Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ,
            one_smul]⟩
      have hev := h2j.comp h1j
      have hae0 : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), x = 0 := ae_iff.mpr (by simp)
      rw [← hev.map_eq] at hae0
      exact ae_of_ae_map hev.aemeasurable hae0
    filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
    ext j
    · simp [fhTrainObs_apply, fhFullObs_apply, hω j]
    · rfl
  let g : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ (thetaHat p.1 i - p.2 i) ^ 2
  have hg : Measurable g :=
    (((measurable_pi_apply i).comp (htheta.comp measurable_fst)).sub
      ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  have hi1 : ∫ ω, g (fhTrainObs X β 1 ω, fhTrueTheta X β ω) ∂(fhThinningMeasure σsq d 1) =
      ∫ p, g p ∂((fhThinningMeasure σsq d 1).map
        fun ω ↦ (fhTrainObs X β 1 ω, fhTrueTheta X β ω)) :=
    (integral_map ((measurable_fhTrainObs X β 1).prodMk (measurable_fhTrueTheta X β)).aemeasurable
      hg.aestronglyMeasurable).symm
  have hi2 : ∫ ω, g (fhFullObs X β ω, fhTrueTheta X β ω) ∂(fhThinningMeasure σsq d 1) =
      ∫ p, g p ∂((fhThinningMeasure σsq d 1).map fun ω ↦ (fhFullObs X β ω, fhTrueTheta X β ω)) :=
    (integral_map ((measurable_fhFullObs X β).prodMk (measurable_fhTrueTheta X β)).aemeasurable
      hg.aestronglyMeasurable).symm
  exact hi1.trans ((congrArg (fun ν ↦ ∫ p, g p ∂ν) hlaw_eq).trans hi2.symm)

/-- Exact Fubini identity connecting `fhFullMSE` to the finite-population `fullOracleMSE` averaged
over the Fay--Herriot random-effects distribution for any `ε : ℝ`. -/
theorem fhFullMSE_eq_integral_fullOracleMSE {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ)
    {thetaHat : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat)
    (hint1 : ∀ i, Integrable
      (fun ω ↦ (thetaHat (fhTrainObs X β 1 ω) i - fhTrueTheta X β ω i) ^ 2)
      (fhThinningMeasure σsq d 1)) :
    fhFullMSE X β σsq d thetaHat =
      ∫ ω, fullOracleMSE (fhTrueTheta X β ω) d thetaHat
        ∂(fhThinningMeasure σsq d ε) := by
  rw [← fhThinnedMSE_one_eq_fhFullMSE X β σsq d htheta,
    fhThinnedMSE_eq_integral_thinnedOracleMSE X β σsq d 1 htheta hint1]
  simp_rw [thinnedOracleMSE_one_eq_fullOracleMSE _ d htheta]
  have hU1 := hasLaw_fhRandomEffect σsq d 1
  have hUε := hasLaw_fhRandomEffect σsq d ε
  let f : (Fin m → ℝ) → ℝ := fun u ↦ fullOracleMSE (fun i ↦ (X *ᵥ β) i + u i) d thetaHat
  have hf_sm : StronglyMeasurable f := by
    have hf_eq : f = fun u ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ e, (thetaHat (fun j ↦ (X *ᵥ β) j + u j + e j) i - ((X *ᵥ β) i + u i)) ^ 2
          ∂(multiAreaSamplingMeasure 0 d) := by
      ext u
      simp only [f, fullOracleMSE_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmap : (multiAreaSamplingMeasure 0 d).map
          (fun (e : Fin m → ℝ) (j : Fin m) ↦ (X *ᵥ β) j + u j + e j) =
          multiAreaSamplingMeasure (fun j ↦ (X *ᵥ β) j + u j) d := by
        rw [multiAreaSamplingMeasure_def, multiAreaSamplingMeasure_def,
          Measure.pi_map_pi fun _ ↦ (measurable_const_add _).aemeasurable]
        congr 1
        ext j : 1
        rw [gaussianReal_map_const_add, Pi.zero_apply, zero_add]
      have hsh_meas : Measurable (fun (e : Fin m → ℝ) (j : Fin m) ↦ (X *ᵥ β) j + u j + e j) :=
        measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
      have hfn_meas : Measurable (fun y : Fin m → ℝ ↦ (thetaHat y i - ((X *ᵥ β) i + u i)) ^ 2) :=
        (((measurable_pi_apply i).comp htheta).sub_const _).pow_const 2
      rw [← hmap]
      exact integral_map hsh_meas.aemeasurable hfn_meas.aestronglyMeasurable
    rw [hf_eq]
    refine StronglyMeasurable.const_mul ?_ (m : ℝ)⁻¹
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have h2 : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        (thetaHat (fun j ↦ (X *ᵥ β) j + p.1 j + p.2 j) i - ((X *ᵥ β) i + p.1 i)) ^ 2) := by
      have hsum : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
          fun j : Fin m ↦ (X *ᵥ β) j + p.1 j + p.2 j) :=
        measurable_pi_iff.mpr fun j ↦
          (measurable_const.add ((measurable_pi_apply j).comp measurable_fst)).add
            ((measurable_pi_apply j).comp measurable_snd)
      exact (((measurable_pi_apply i).comp (htheta.comp hsum)).sub
        (measurable_const.add ((measurable_pi_apply i).comp measurable_fst))).pow_const 2
    exact h2.stronglyMeasurable.integral_prod_right'
  have h1 := hU1.integral_comp hf_sm.aestronglyMeasurable
  have hε := hUε.integral_comp hf_sm.aestronglyMeasurable
  exact h1.trans hε.symm

end FayHerriotThinningSpace

end Papers.arxiv_2604_04141
