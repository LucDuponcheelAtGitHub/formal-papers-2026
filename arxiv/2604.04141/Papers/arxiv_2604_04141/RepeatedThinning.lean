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

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Repeated Single-Fold Data Thinning and Reducible Variance Scaling

Formalization of Section 4 (repeated single-fold Gaussian data thinning, unbiasedness across `R`
repeats, irreducible plus reducible total variance decomposition, and exact `1 / R` conditional
variance scaling) of Sho Kawano, Paul A. Parker, and Zehang Richard Li, *On Data Thinning for
Model Validation in Small Area Estimation* (`arXiv:2604.04141v3`).

## Main declarations

- `Papers.arxiv_2604_04141.repeatedThinningMeasure`,
  `Papers.arxiv_2604_04141.repeatedFull`,
  `Papers.arxiv_2604_04141.repeatedTrain`,
  `Papers.arxiv_2604_04141.repeatedTest`,
  `Papers.arxiv_2604_04141.repeatedSplitMSEEstimator`,
  `Papers.arxiv_2604_04141.repeatedAvgMSEEstimator`: joint `R`-repeat single-fold Gaussian data
  thinning probability space, full/training/test observables, and per-repeat and `R`-averaged MSE
  estimators.
- `Papers.arxiv_2604_04141.hasLaw_repeatedFull`,
  `Papers.arxiv_2604_04141.hasLaw_repeatedSplit`,
  `Papers.arxiv_2604_04141.integral_repeatedAvgMSEEstimator_eq_thinnedOracleMSE`: marginal laws
  and unbiasedness of the `R`-repeat averaged MSE estimator for `thinnedOracleMSE`.
- `Papers.arxiv_2604_04141.variance_repeatedAvgMSEEstimator_decomp`: law-of-total-variance
  decomposition into irreducible sampling variance and reducible thinning variance.
- `Papers.arxiv_2604_04141.singleCondNoiseMeasure`,
  `Papers.arxiv_2604_04141.repeatedCondNoiseMeasure`,
  `Papers.arxiv_2604_04141.singleCondMSE`,
  `Papers.arxiv_2604_04141.repeatedCondAvgMSE`,
  `Papers.arxiv_2604_04141.variance_repeatedCondAvgMSE`,
  `Papers.arxiv_2604_04141.variance_repeatedAvgMSEEstimator_eq_irreducible_add_inv_mul_reducible`:
  conditional `1 / R` variance scaling given realized full data `y` and the total variance
  decomposition under `repeatedThinningMeasure`.

## Source correspondence

From `main_v2.tex`:

- Section 4 (`\label{sec:repeated}`, lines 575--594):
  `repeatedThinningMeasure`, `repeatedAvgMSEEstimator`,
  `integral_repeatedAvgMSEEstimator_eq_thinnedOracleMSE`,
  `variance_repeatedAvgMSEEstimator_decomp`, `variance_repeatedCondAvgMSE`,
  `variance_repeatedAvgMSEEstimator_eq_irreducible_add_inv_mul_reducible`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real ProbabilityTheory.DataThinning TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_04141

/-! ### Internal Measure-Theoretic and Moment Helpers -/

section PrivateHelpers

private lemma measurePreserving_uncurry_pi {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : ι → κ → Measure α) [∀ i r, SigmaFinite (μ i r)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α).symm
      (Measure.pi fun i ↦ Measure.pi fun r ↦ μ i r)
      (Measure.pi fun p : ι × κ ↦ μ p.1 p.2) where
  measurable := (MeasurableEquiv.curry ι κ α).symm.measurable
  map_eq := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (MeasurableEquiv.curry ι κ α).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.curry ι κ α).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i ↦ Set.univ.pi fun r ↦ s (i, r) := by
      ext f
      simp [MeasurableEquiv.curry, Function.uncurry, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : ι × κ ↦ μ p.1 p.2 (s p)).symm

private lemma measurePreserving_swap_pi {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : ι → κ → Measure α) [∀ i r, SigmaFinite (μ i r)] :
    MeasurePreserving (Function.swap : (ι → κ → α) → κ → ι → α)
      (Measure.pi fun i ↦ Measure.pi fun r ↦ μ i r)
      (Measure.pi fun r ↦ Measure.pi fun i ↦ μ i r) := by
  let e₁ := (MeasurableEquiv.curry ι κ α).symm
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : κ × ι ↦ α) (Equiv.prodComm ι κ)
  let e₃ := MeasurableEquiv.curry κ ι α
  have hp₁ := measurePreserving_uncurry_pi μ
  have hp₂ : MeasurePreserving e₂
      (Measure.pi fun p : ι × κ ↦ μ p.1 p.2)
      (Measure.pi fun q : κ × ι ↦ μ q.2 q.1) :=
    measurePreserving_piCongrLeft (fun q : κ × ι ↦ μ q.2 q.1) (Equiv.prodComm ι κ)
  have hp₃ : MeasurePreserving e₃
      (Measure.pi fun q : κ × ι ↦ μ q.2 q.1)
      (Measure.pi fun r ↦ Measure.pi fun i ↦ μ i r) :=
    (measurePreserving_uncurry_pi fun r i ↦ μ i r).symm e₃.symm
  have hcomp := hp₃.comp (hp₂.comp hp₁)
  have hfun : (e₃ ∘ e₂ ∘ e₁ : (ι → κ → α) → κ → ι → α) = Function.swap := by
    ext f r i
    simp [e₁, e₂, e₃, MeasurableEquiv.curry, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, Function.uncurry, Function.curry]
  rw [← hfun]
  exact hcomp

private lemma variance_comp_of_hasLaw' {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {Q : Measure Ω} {μ : Measure α} {Y : Ω → α} (hY : HasLaw Y μ Q)
    {f : α → ℝ} (hf : Measurable f) :
    Var[fun ω ↦ f (Y ω); Q] = Var[f; μ] := by
  have hfY : AEMeasurable (fun ω ↦ f (Y ω)) Q := hf.aemeasurable.comp_aemeasurable hY.aemeasurable
  rw [variance_eq_integral hfY, variance_eq_integral hf.aemeasurable]
  have hm : ∫ ω', f (Y ω') ∂Q = ∫ x', f x' ∂μ :=
    hY.integral_comp hf.aestronglyMeasurable
  rw [hm]
  exact hY.integral_comp ((hf.sub_const (∫ x', f x' ∂μ)).pow_const 2).aestronglyMeasurable

private lemma memLp_two_left_of_indepFun_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (hsum : MemLp (fun ω ↦ X ω + Y ω) 2 P) : MemLp X 2 P := by
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y)) P :=
    ⟨(hX.prodMk hY).aemeasurable,
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind⟩
  have hg_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) := by fun_prop
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) ((P.map X).prod (P.map Y)) := by
    rw [← hpair.map_eq]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hpair.aemeasurable).mpr
      hsum.integrable_sq
  let _ : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae : ∀ᵐ z ∂(P.map Y), Integrable (fun x : ℝ ↦ (x + z) ^ 2) (P.map X) :=
    hint_prod.prod_left_ae
  rcases hae.exists with ⟨z₀, hz₀⟩
  have hmem_shift : MemLp (fun ω ↦ X ω + z₀) 2 P := by
    refine (memLp_two_iff_integrable_sq (hX.add_const z₀).aestronglyMeasurable).mpr ?_
    have hlawX : HasLaw X (P.map X) P := ⟨hX.aemeasurable, rfl⟩
    exact hlawX.integrable_fun_comp hz₀
  have hsub := hmem_shift.sub (memLp_const z₀)
  exact hsub.ae_eq (Filter.Eventually.of_forall fun ω ↦ by simp)

end PrivateHelpers

/-! ### Section 4: Repeated Single-Fold Data Thinning -/

section RepeatedSingleFold

/-- Joint probability measure for `R` conditionally independent single-fold Gaussian data-thinning
repeats at split fraction `ε` across `m` areas: for each area `i`, `y_i ∼ N(θ_i, d_i)` is paired
independently with `R` i.i.d. auxiliary draws `w_{i,r} ∼ N(0, ε(1 - ε) d_i)`. -/
def repeatedThinningMeasure {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ) (R : ℕ) :
    Measure (Fin m → ℝ × (Fin R → ℝ)) :=
  Measure.pi fun i ↦
    (gaussianReal (θ i) (d i).toNNReal).prod
      (Measure.pi fun _ : Fin R ↦ gaussianReal 0 (ε * (1 - ε) * d i).toNNReal)

lemma repeatedThinningMeasure_def {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ) (R : ℕ) :
    repeatedThinningMeasure θ d ε R = Measure.pi fun i ↦
      (gaussianReal (θ i) (d i).toNNReal).prod
        (Measure.pi fun _ : Fin R ↦ gaussianReal 0 (ε * (1 - ε) * d i).toNNReal) := by rfl

instance isProbabilityMeasure_repeatedThinningMeasure {m : ℕ} (θ d : Fin m → ℝ) (ε : ℝ) (R : ℕ) :
    IsProbabilityMeasure (repeatedThinningMeasure θ d ε R) := by
  rw [repeatedThinningMeasure]
  infer_instance

/-- Realized full-data direct estimate vector `y` on the `R`-repeat sample space. -/
def repeatedFull {m R : ℕ} (ω : Fin m → ℝ × (Fin R → ℝ)) (i : Fin m) : ℝ :=
  (ω i).1

lemma repeatedFull_def {m R : ℕ} :
    repeatedFull (m := m) (R := R) = fun ω i ↦ (ω i).1 := by rfl

@[simp, grind =]
lemma repeatedFull_apply {m R : ℕ} (ω : Fin m → ℝ × (Fin R → ℝ)) (i : Fin m) :
    repeatedFull ω i = (ω i).1 := by rfl

@[fun_prop]
lemma measurable_repeatedFull {m R : ℕ} :
    Measurable (repeatedFull (m := m) (R := R)) := by
  rw [repeatedFull_def, measurable_pi_iff]
  exact fun i ↦ measurable_fst.comp (measurable_pi_apply i)

/-- Training vector `y^{(1, r)}` in repeat `r : Fin R` under repeated single-fold thinning. -/
def repeatedTrain {m R : ℕ} (ε : ℝ) (r : Fin R)
    (ω : Fin m → ℝ × (Fin R → ℝ)) (i : Fin m) : ℝ :=
  ε * (ω i).1 + (ω i).2 r

lemma repeatedTrain_def {m R : ℕ} (ε : ℝ) (r : Fin R) :
    repeatedTrain (m := m) (R := R) ε r = fun ω i ↦ ε * (ω i).1 + (ω i).2 r := by rfl

@[simp, grind =]
lemma repeatedTrain_apply {m R : ℕ} (ε : ℝ) (r : Fin R)
    (ω : Fin m → ℝ × (Fin R → ℝ)) (i : Fin m) :
    repeatedTrain ε r ω i = ε * (ω i).1 + (ω i).2 r := by rfl

/-- Test vector `y^{(2, r)}` in repeat `r : Fin R` under repeated single-fold thinning. -/
def repeatedTest {m R : ℕ} (ε : ℝ) (r : Fin R)
    (ω : Fin m → ℝ × (Fin R → ℝ)) (i : Fin m) : ℝ :=
  (1 - ε) * (ω i).1 - (ω i).2 r

lemma repeatedTest_def {m R : ℕ} (ε : ℝ) (r : Fin R) :
    repeatedTest (m := m) (R := R) ε r = fun ω i ↦ (1 - ε) * (ω i).1 - (ω i).2 r := by rfl

@[simp, grind =]
lemma repeatedTest_apply {m R : ℕ} (ε : ℝ) (r : Fin R)
    (ω : Fin m → ℝ × (Fin R → ℝ)) (i : Fin m) :
    repeatedTest ε r ω i = (1 - ε) * (ω i).1 - (ω i).2 r := by rfl

/-- Single-repeat MSE estimator `MSEHat^{(r)}` computed from repeat `r : Fin R`. -/
def repeatedSplitMSEEstimator {m R : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (r : Fin R)
    (ω : Fin m → ℝ × (Fin R → ℝ)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ((thetaHat1 (repeatedTrain ε r ω) i - repeatedTest ε r ω i / (1 - ε)) ^ 2 - d i / (1 - ε))

lemma repeatedSplitMSEEstimator_def {m R : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (r : Fin R) :
    repeatedSplitMSEEstimator (R := R) d ε thetaHat1 r = fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      ((thetaHat1 (repeatedTrain ε r ω) i - repeatedTest ε r ω i / (1 - ε)) ^ 2 -
        d i / (1 - ε)) := by rfl

@[simp, grind =]
lemma repeatedSplitMSEEstimator_apply {m R : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (r : Fin R) (ω : Fin m → ℝ × (Fin R → ℝ)) :
    repeatedSplitMSEEstimator d ε thetaHat1 r ω = (m : ℝ)⁻¹ * ∑ i : Fin m,
      ((thetaHat1 (repeatedTrain ε r ω) i - repeatedTest ε r ω i / (1 - ε)) ^ 2 -
        d i / (1 - ε)) := by rfl

/-- Repeated-thinning averaged MSE estimator `MSEBar_repeat = R⁻¹ ∑_{r=1}^R MSEHat^{(r)}`. -/
def repeatedAvgMSEEstimator {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (ω : Fin m → ℝ × (Fin R → ℝ)) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, repeatedSplitMSEEstimator d ε thetaHat1 r ω

lemma repeatedAvgMSEEstimator_def {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) :
    repeatedAvgMSEEstimator d ε R thetaHat1 = fun ω ↦
      (R : ℝ)⁻¹ * ∑ r : Fin R, repeatedSplitMSEEstimator d ε thetaHat1 r ω := by rfl

@[simp, grind =]
lemma repeatedAvgMSEEstimator_apply {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (ω : Fin m → ℝ × (Fin R → ℝ)) :
    repeatedAvgMSEEstimator d ε R thetaHat1 ω =
      (R : ℝ)⁻¹ * ∑ r : Fin R, repeatedSplitMSEEstimator d ε thetaHat1 r ω := by rfl

/-- Full-data projection `repeatedFull` has law `multiAreaSamplingMeasure θ d`. -/
theorem hasLaw_repeatedFull {m R : ℕ} (θ d : Fin m → ℝ) (ε : ℝ) :
    HasLaw (repeatedFull (m := m) (R := R)) (multiAreaSamplingMeasure θ d)
      (repeatedThinningMeasure θ d ε R) where
  aemeasurable := measurable_repeatedFull.aemeasurable
  map_eq := by
    rw [repeatedThinningMeasure_def, repeatedFull_def, multiAreaSamplingMeasure_def,
      Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
    congr 1
    ext i : 1
    rw [Measure.map_fst_prod]
    simp

/-- Each repeat `r : Fin R` under `repeatedThinningMeasure θ d ε R` has the exact single-split
marginal law `multiAreaThinningMeasure θ d ε`. -/
theorem hasLaw_repeatedSplit {m R : ℕ} (θ d : Fin m → ℝ) (ε : ℝ) (r : Fin R) :
    HasLaw (fun (ω : Fin m → ℝ × (Fin R → ℝ)) (i : Fin m) ↦ (repeatedFull ω i, (ω i).2 r))
      (multiAreaThinningMeasure θ d ε) (repeatedThinningMeasure θ d ε R) where
  aemeasurable := by
    refine Measurable.aemeasurable ?_
    rw [measurable_pi_iff]
    exact fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)).prodMk
        ((measurable_pi_apply r).comp (measurable_snd.comp (measurable_pi_apply i)))
  map_eq := by
    let proj : ℝ × (Fin R → ℝ) → ℝ × ℝ := Prod.map id fun w ↦ w r
    have hproj : Measurable proj := measurable_id.prodMap (measurable_pi_apply r)
    change (repeatedThinningMeasure θ d ε R).map (fun ω i ↦ proj (ω i)) = _
    rw [repeatedThinningMeasure_def, multiAreaThinningMeasure_def,
      Measure.pi_map_pi fun _ ↦ hproj.aemeasurable]
    congr 1
    ext i : 1
    rw [thinningBaseMeasure_def, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply r),
      Measure.map_id, (measurePreserving_eval _ r).map_eq]

private lemma repeatedSplitMSEEstimator_eq_comp {m R : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (r : Fin R) :
    repeatedSplitMSEEstimator (R := R) d ε thetaHat1 r =
      fun ω ↦ thinnedMSEEstimator d ε thetaHat1 (fun i ↦ (repeatedFull ω i, (ω i).2 r)) := by
  ext ω
  have htr : repeatedTrain ε r ω =
      multiAreaTrain ε (fun i ↦ (repeatedFull ω i, (ω i).2 r)) := by
    ext j
    simp [repeatedTrain_apply, multiAreaTrain_apply, repeatedFull_apply]
  simp only [repeatedSplitMSEEstimator_apply, thinnedMSEEstimator_apply, htr,
    repeatedTest_apply, multiAreaTest_apply, repeatedFull_apply]

/-- Unbiasedness of `repeatedAvgMSEEstimator` for `thinnedOracleMSE`: averaging across `R ≥ 1`
repeats leaves the mean (and hence the thinning gap `MSE_ε - MSE_full`) unchanged. -/
theorem integral_repeatedAvgMSEEstimator_eq_thinnedOracleMSE {m : ℕ} {R : ℕ} (hR : 1 ≤ R)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 2
      (multiAreaThinningMeasure θ d ε)) :
    ∫ ω, repeatedAvgMSEEstimator d ε R thetaHat1 ω ∂(repeatedThinningMeasure θ d ε R) =
      thinnedOracleMSE θ d ε thetaHat1 := by
  have hint_single := integrable_thinnedMSEEstimator θ hd hε0 hε1 htheta_mem
  have hint_r : ∀ r : Fin R, Integrable (repeatedSplitMSEEstimator d ε thetaHat1 r)
      (repeatedThinningMeasure θ d ε R) := fun r ↦ by
    rw [repeatedSplitMSEEstimator_eq_comp]
    exact (hasLaw_repeatedSplit θ d ε r).integrable_fun_comp hint_single
  have hmean_r : ∀ r : Fin R,
      ∫ ω, repeatedSplitMSEEstimator d ε thetaHat1 r ω ∂(repeatedThinningMeasure θ d ε R) =
        thinnedOracleMSE θ d ε thetaHat1 := fun r ↦ by
    have hcomp := (hasLaw_repeatedSplit θ d ε r).integral_comp
      (measurable_thinnedMSEEstimator d ε htheta_meas).aestronglyMeasurable
    change ∫ ω, thinnedMSEEstimator d ε thetaHat1 (fun i ↦ (repeatedFull ω i, (ω i).2 r))
        ∂(repeatedThinningMeasure θ d ε R) = _ at hcomp
    rw [repeatedSplitMSEEstimator_eq_comp, hcomp]
    exact integral_thinnedMSEEstimator_eq_thinnedOracleMSE θ hd hε0 hε1 htheta_meas htheta_mem
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [repeatedAvgMSEEstimator_def, integral_const_mul,
    integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
  simp_rw [hmean_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma memLp_two_repeatedAvgMSEEstimator {m R : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 4
      (multiAreaThinningMeasure θ d ε)) :
    MemLp (repeatedAvgMSEEstimator d ε R thetaHat1) 2 (repeatedThinningMeasure θ d ε R) := by
  have hsingle := memLp_two_thinnedMSEEstimator θ hd hε0 hε1 htheta_meas htheta_mem4
  have hr : ∀ r : Fin R, MemLp (repeatedSplitMSEEstimator d ε thetaHat1 r) 2
      (repeatedThinningMeasure θ d ε R) := fun r ↦ by
    rw [repeatedSplitMSEEstimator_eq_comp]
    exact (hasLaw_repeatedSplit θ d ε r).memLp_fun_comp hsingle
  have hsum : MemLp (∑ r : Fin R, repeatedSplitMSEEstimator d ε thetaHat1 r) 2
      (repeatedThinningMeasure θ d ε R) :=
    memLp_finsetSum' Finset.univ fun r _ ↦ hr r
  have hsum' : MemLp (fun ω ↦ ∑ r : Fin R, repeatedSplitMSEEstimator d ε thetaHat1 r ω) 2
      (repeatedThinningMeasure θ d ε R) :=
    hsum.ae_eq (Filter.Eventually.of_forall fun ω ↦ by simp)
  simpa [repeatedAvgMSEEstimator_def] using hsum'.const_mul (R : ℝ)⁻¹

/-- **Irreducible + Reducible Variance Decomposition (Section 4):**
`Var[MSEBar] = Var_y(E[MSEBar | y]) + E_y[Var(MSEBar | y)]`. -/
theorem variance_repeatedAvgMSEEstimator_decomp {m R : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 4
      (multiAreaThinningMeasure θ d ε)) :
    Var[repeatedAvgMSEEstimator d ε R thetaHat1; repeatedThinningMeasure θ d ε R] =
      Var[(repeatedThinningMeasure θ d ε R)[repeatedAvgMSEEstimator d ε R thetaHat1 |
          MeasurableSpace.comap repeatedFull inferInstance];
          repeatedThinningMeasure θ d ε R] +
        ∫ ω, Var[repeatedAvgMSEEstimator d ε R thetaHat1; repeatedThinningMeasure θ d ε R |
          MeasurableSpace.comap repeatedFull inferInstance] ω
          ∂(repeatedThinningMeasure θ d ε R) := by
  have hmem := memLp_two_repeatedAvgMSEEstimator (R := R) θ hd hε0 hε1 htheta_meas htheta_mem4
  rw [add_comm]
  exact (integral_condVar_add_variance_condExp measurable_repeatedFull.comap_le hmem).symm

/-- Conditional thinning-noise distribution `w_i ∼ N(0, ε(1 - ε) d_i)` for a single split given
realized full data `y`. -/
def singleCondNoiseMeasure {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0 (ε * (1 - ε) * d i).toNNReal

lemma singleCondNoiseMeasure_def {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) :
    singleCondNoiseMeasure d ε =
      Measure.pi fun i ↦ gaussianReal 0 (ε * (1 - ε) * d i).toNNReal := by rfl

instance isProbabilityMeasure_singleCondNoiseMeasure {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) :
    IsProbabilityMeasure (singleCondNoiseMeasure d ε) := by
  rw [singleCondNoiseMeasure]
  infer_instance

/-- Joint conditional thinning-noise distribution for `R` independent single-fold splits given
realized full data `y`. -/
def repeatedCondNoiseMeasure {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ) :
    Measure (Fin R → Fin m → ℝ) :=
  Measure.pi fun _ : Fin R ↦ singleCondNoiseMeasure d ε

lemma repeatedCondNoiseMeasure_def {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ) :
    repeatedCondNoiseMeasure d ε R = Measure.pi fun _ : Fin R ↦ singleCondNoiseMeasure d ε := by
  rfl

instance isProbabilityMeasure_repeatedCondNoiseMeasure {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ) :
    IsProbabilityMeasure (repeatedCondNoiseMeasure d ε R) := by
  rw [repeatedCondNoiseMeasure]
  infer_instance

/-- Conditional single-split MSE estimator at fixed full data `y` as a function of auxiliary
noise `w : Fin m → ℝ`. -/
def singleCondMSE {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y w : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ((thetaHat1 (fun j ↦ ε * y j + w j) i - ((1 - ε) * y i - w i) / (1 - ε)) ^ 2 - d i / (1 - ε))

lemma singleCondMSE_def {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y : Fin m → ℝ) :
    singleCondMSE d ε thetaHat1 y = fun w ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      ((thetaHat1 (fun j ↦ ε * y j + w j) i - ((1 - ε) * y i - w i) / (1 - ε)) ^ 2 -
        d i / (1 - ε)) := by rfl

@[simp, grind =]
lemma singleCondMSE_apply {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y w : Fin m → ℝ) :
    singleCondMSE d ε thetaHat1 y w = (m : ℝ)⁻¹ * ∑ i : Fin m,
      ((thetaHat1 (fun j ↦ ε * y j + w j) i - ((1 - ε) * y i - w i) / (1 - ε)) ^ 2 -
        d i / (1 - ε)) := by rfl

/-- Conditional `R`-repeat averaged MSE estimator at fixed full data `y` as a function of
`w : Fin R → Fin m → ℝ`. -/
def repeatedCondAvgMSE {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y : Fin m → ℝ) (w : Fin R → Fin m → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, singleCondMSE d ε thetaHat1 y (w r)

lemma repeatedCondAvgMSE_def {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y : Fin m → ℝ) :
    repeatedCondAvgMSE d ε R thetaHat1 y =
      fun w ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, singleCondMSE d ε thetaHat1 y (w r) := by rfl

@[simp, grind =]
lemma repeatedCondAvgMSE_apply {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (y : Fin m → ℝ) (w : Fin R → Fin m → ℝ) :
    repeatedCondAvgMSE d ε R thetaHat1 y w =
      (R : ℝ)⁻¹ * ∑ r : Fin R, singleCondMSE d ε thetaHat1 y (w r) := by rfl

lemma measurable_singleCondMSE_uncurry {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1) :
    Measurable (Function.uncurry (singleCondMSE d ε thetaHat1)) := by
  have heq : Function.uncurry (singleCondMSE d ε thetaHat1) =
      fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        thinnedMSEEstimator d ε thetaHat1 (fun i ↦ (p.1 i, p.2 i)) := by
    ext p
    have htr : (fun j ↦ ε * p.1 j + p.2 j) = multiAreaTrain ε (fun i ↦ (p.1 i, p.2 i)) := by
      ext j
      simp [multiAreaTrain_apply]
    simp only [Function.uncurry, singleCondMSE_apply, thinnedMSEEstimator_apply, htr,
      multiAreaTest_apply]
  rw [heq]
  refine (measurable_thinnedMSEEstimator d ε htheta).comp ?_
  rw [measurable_pi_iff]
  exact fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

lemma measurable_singleCondMSE {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1) (y : Fin m → ℝ) :
    Measurable (singleCondMSE d ε thetaHat1 y) := by
  have heq : singleCondMSE d ε thetaHat1 y =
      Function.uncurry (singleCondMSE d ε thetaHat1) ∘ fun w ↦ (y, w) := rfl
  rw [heq]
  exact (measurable_singleCondMSE_uncurry d ε htheta).comp (measurable_const.prodMk measurable_id)

lemma measurable_repeatedCondAvgMSE {m : ℕ} (d : Fin m → ℝ) (ε : ℝ) (R : ℕ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1) (y : Fin m → ℝ) :
    Measurable (repeatedCondAvgMSE d ε R thetaHat1 y) := by
  rw [repeatedCondAvgMSE_def]
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_) (R : ℝ)⁻¹
  have heq : (fun w : Fin R → Fin m → ℝ ↦ singleCondMSE d ε thetaHat1 y (w r)) =
      singleCondMSE d ε thetaHat1 y ∘ fun w ↦ w r := rfl
  rw [heq]
  exact (measurable_singleCondMSE d ε htheta y).comp (measurable_pi_apply r)

private lemma variance_avg_pi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {R : ℕ} (hR : 1 ≤ R) {f : α → ℝ} (hf_meas : Measurable f) :
    Var[fun w : Fin R → α ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, f (w r); Measure.pi fun _ : Fin R ↦ ν] =
      (R : ℝ)⁻¹ * Var[f; ν] := by
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hind_pi : iIndepFun (fun (r : Fin R) (w : Fin R → α) ↦ w r)
      (Measure.pi fun _ : Fin R ↦ ν) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  by_cases hmem : MemLp f 2 ν
  · have hZ_mem : ∀ r : Fin R,
        MemLp (fun w : Fin R → α ↦ f (w r)) 2 (Measure.pi fun _ : Fin R ↦ ν) := fun r ↦
      (⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩ :
        HasLaw (fun w : Fin R → α ↦ w r) ν (Measure.pi fun _ : Fin R ↦ ν)).memLp_fun_comp hmem
    have hind_Z : Pairwise fun r s ↦
        IndepFun (fun w : Fin R → α ↦ f (w r)) (fun w ↦ f (w s))
          (Measure.pi fun _ : Fin R ↦ ν) :=
      fun r s hrs ↦ (hind_pi.indepFun hrs).comp hf_meas hf_meas
    have heq : (fun w : Fin R → α ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, f (w r)) =
        (R : ℝ)⁻¹ • ∑ r : Fin R, fun w : Fin R → α ↦ f (w r) := by
      ext w
      simp
    have hvar_r : ∀ r : Fin R,
        Var[fun w : Fin R → α ↦ f (w r); Measure.pi fun _ : Fin R ↦ ν] = Var[f; ν] := fun r ↦
      variance_comp_of_hasLaw'
        ⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩ hf_meas
    rw [heq, variance_smul, IndepFun.variance_sum (fun r _ ↦ hZ_mem r)
      (fun r _ s _ hrs ↦ hind_Z hrs)]
    simp_rw [hvar_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have havg_meas : Measurable (fun w : Fin R → α ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, f (w r)) :=
      Measurable.const_mul
        (Finset.measurable_sum Finset.univ fun r _ ↦ hf_meas.comp (measurable_pi_apply r))
        (R : ℝ)⁻¹
    have hnot_avg : ¬ MemLp (fun w : Fin R → α ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, f (w r)) 2
        (Measure.pi fun _ : Fin R ↦ ν) := by
      intro havg
      have hsum_mem : MemLp (fun w : Fin R → α ↦ ∑ r : Fin R, f (w r)) 2
          (Measure.pi fun _ : Fin R ↦ ν) := by
        have hmul := havg.const_mul (R : ℝ)
        refine hmul.ae_eq (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only
        field_simp
      let r₀ : Fin R := ⟨0, by omega⟩
      have hX_meas : Measurable (fun w : Fin R → α ↦ f (w r₀)) :=
        hf_meas.comp (measurable_pi_apply r₀)
      have hY_meas : Measurable (fun w : Fin R → α ↦ ∑ r ∈ Finset.univ.erase r₀, f (w r)) :=
        Finset.measurable_sum _ fun r _ ↦ hf_meas.comp (measurable_pi_apply r)
      have hdisj : Disjoint ({r₀} : Finset (Fin R)) (Finset.univ.erase r₀) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase r₀ Finset.univ)
      have hind_sub := hind_pi.indepFun_finset ({r₀} : Finset (Fin R)) (Finset.univ.erase r₀)
        hdisj fun r ↦ measurable_pi_apply r
      have hind_XY : IndepFun (fun w : Fin R → α ↦ f (w r₀))
          (fun w : Fin R → α ↦ ∑ r ∈ Finset.univ.erase r₀, f (w r))
          (Measure.pi fun _ : Fin R ↦ ν) := by
        have hX_eq : (fun w : Fin R → α ↦ f (w r₀)) =
            (fun g : ({r₀} : Finset (Fin R)) → α ↦
              f (g ⟨r₀, Finset.mem_singleton_self r₀⟩)) ∘ fun w i ↦ w ↑i := rfl
        have hY_eq : (fun w : Fin R → α ↦ ∑ r ∈ Finset.univ.erase r₀, f (w r)) =
            (fun g : (Finset.univ.erase r₀) → α ↦
              ∑ i : Finset.univ.erase r₀, f (g i)) ∘ fun w i ↦ w ↑i := by
          ext w
          simp only [Function.comp_apply]
          exact (Finset.sum_attach (Finset.univ.erase r₀) fun r ↦ f (w r)).symm
        rw [hX_eq, hY_eq]
        exact hind_sub.comp (hf_meas.comp (measurable_pi_apply _))
          (Finset.measurable_sum _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i))
      have hXY_mem : MemLp (fun w : Fin R → α ↦
          f (w r₀) + ∑ r ∈ Finset.univ.erase r₀, f (w r)) 2
          (Measure.pi fun _ : Fin R ↦ ν) :=
        hsum_mem.ae_eq (Filter.Eventually.of_forall fun w ↦
          (Finset.add_sum_erase Finset.univ (fun r ↦ f (w r)) (Finset.mem_univ r₀)).symm)
      have hX_mem := memLp_two_left_of_indepFun_add hX_meas hY_meas hind_XY hXY_mem
      have hlaw_r₀ : HasLaw (fun w : Fin R → α ↦ w r₀) ν (Measure.pi fun _ : Fin R ↦ ν) :=
        ⟨(measurable_pi_apply r₀).aemeasurable, (measurePreserving_eval _ r₀).map_eq⟩
      apply hmem
      rw [← hlaw_r₀.map_eq]
      exact (memLp_map_measure_iff hf_meas.aestronglyMeasurable hlaw_r₀.aemeasurable).mpr hX_mem
    rw [variance_of_not_memLp havg_meas.aestronglyMeasurable hnot_avg,
      variance_of_not_memLp hf_meas.aestronglyMeasurable hmem, mul_zero]

/-- **Conditional Variance Scaling under Repeated Thinning (Section 4):**
`Var[MSEBar_repeat | y] = R⁻¹ * Var[MSEHat | y]` for `1 ≤ R`. -/
theorem variance_repeatedCondAvgMSE {m R : ℕ} (hR : 1 ≤ R) (d : Fin m → ℝ) (ε : ℝ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1) (y : Fin m → ℝ) :
    Var[repeatedCondAvgMSE d ε R thetaHat1 y; repeatedCondNoiseMeasure d ε R] =
      (R : ℝ)⁻¹ * Var[singleCondMSE d ε thetaHat1 y; singleCondNoiseMeasure d ε] := by
  rw [repeatedCondAvgMSE_def, repeatedCondNoiseMeasure_def]
  exact variance_avg_pi (singleCondNoiseMeasure d ε) hR (measurable_singleCondMSE d ε htheta y)

private lemma variance_avg_indep_pi {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μY : Measure α} {ν : Measure β} [IsProbabilityMeasure μY] [IsProbabilityMeasure ν]
    {R : ℕ} (hR : 1 ≤ R) {Y : Ω → α} (hY_meas : Measurable Y)
    {W : Ω → Fin R → β} (hW_meas : Measurable W)
    (hYW_law : HasLaw (fun ω ↦ (Y ω, W ω)) (μY.prod (Measure.pi fun _ : Fin R ↦ ν)) P)
    {h : α → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_int : Integrable (Function.uncurry h) (μY.prod ν))
    (havg_mem : MemLp (fun ω ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, h (Y ω) (W ω r)) 2 P) :
    Var[fun ω ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, h (Y ω) (W ω r); P] =
      Var[fun y ↦ ∫ w, h y w ∂ν; μY] +
        (R : ℝ)⁻¹ * ∫ y, Var[h y; ν] ∂μY := by
  have hY_law : HasLaw Y μY P :=
    ⟨hY_meas.aemeasurable, by
      have h1 := (Measure.map_fst_prod (μ := μY) (ν := Measure.pi fun _ : Fin R ↦ ν)).symm
      rw [measure_univ, one_smul] at h1
      rw [h1, ← hYW_law.map_eq, Measure.map_map measurable_fst (hY_meas.prodMk hW_meas)]
      rfl⟩
  have hW_law : P.map W = Measure.pi fun _ : Fin R ↦ ν := by
    have h1 := (Measure.map_snd_prod (μ := μY) (ν := Measure.pi fun _ : Fin R ↦ ν)).symm
    rw [measure_univ, one_smul] at h1
    rw [h1, ← hYW_law.map_eq, Measure.map_map measurable_snd (hY_meas.prodMk hW_meas)]
    rfl
  have hind_YW : IndepFun Y W P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      hY_meas.aemeasurable hW_meas.aemeasurable).mpr ?_
    rw [hY_law.map_eq, hW_law]
    exact hYW_law.map_eq
  let g : α → (Fin R → β) → ℝ := fun y w ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, h y (w r)
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable fun p : α × (Fin R → β) ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, h p.1 (p.2 r)
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_) (R : ℝ)⁻¹
    exact hh_meas.comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
  have hg_mem2 : MemLp (Function.uncurry g) 2 ((P.map Y).prod (P.map W)) := by
    rw [hY_law.map_eq, hW_law, ← hYW_law.map_eq]
    exact (memLp_map_measure_iff hg_meas.aestronglyMeasurable hYW_law.aemeasurable).mpr havg_mem
  have hae_int1 : ∀ᵐ y ∂μY, Integrable (h y) ν := hh_int.prod_right_ae
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy_meas : ∀ y : α, Measurable (h y) :=
    fun y ↦ hh_meas.comp (measurable_const.prodMk measurable_id)
  have hce_ae : P[fun ω ↦ g (Y ω) (W ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ ∫ w₀, h (Y ω) w₀ ∂ν := by
    have hae_P : ∀ᵐ ω ∂P, Integrable (h (Y ω)) ν :=
      ae_of_ae_map hY_meas.aemeasurable (hY_law.map_eq.symm ▸ hae_int1)
    filter_upwards [condExp_comp_of_indepFun hY_meas hW_meas hind_YW
      (hg_mem2.integrable one_le_two), hae_P] with ω hce hint_y
    rw [hce, hW_law]
    dsimp [g]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun r _ ↦
        (⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩ :
          HasLaw (fun w : Fin R → β ↦ w r) ν
            (Measure.pi fun _ : Fin R ↦ ν)).integrable_fun_comp hint_y]
    have hr_int : ∀ r : Fin R, ∫ w : Fin R → β, h (Y ω) (w r) ∂(Measure.pi fun _ : Fin R ↦ ν) =
        ∫ w₀, h (Y ω) w₀ ∂ν := fun r ↦
      (⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩ :
        HasLaw (fun w : Fin R → β ↦ w r) ν (Measure.pi fun _ : Fin R ↦ ν)).integral_comp
        (hy_meas (Y ω)).aestronglyMeasurable
    simp_rw [hr_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hcv_ae : Var[fun ω ↦ g (Y ω) (W ω); P | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ (R : ℝ)⁻¹ * Var[h (Y ω); ν] := by
    filter_upwards [condVar_comp_of_indepFun hY_meas hW_meas hind_YW hg_mem2] with ω hcv
    rw [hcv, hW_law]
    exact variance_avg_pi ν hR (hy_meas (Y ω))
  have hlotv : Var[fun ω ↦ g (Y ω) (W ω); P] =
      Var[P[fun ω ↦ g (Y ω) (W ω) | MeasurableSpace.comap Y inferInstance]; P] +
        ∫ ω, Var[fun ω ↦ g (Y ω) (W ω); P | MeasurableSpace.comap Y inferInstance] ω ∂P := by
    rw [add_comm]
    exact (integral_condVar_add_variance_condExp hY_meas.comap_le havg_mem).symm
  rw [hlotv, variance_congr hce_ae, integral_congr_ae hcv_ae, integral_const_mul]
  congr 1
  · have hmean_sm : StronglyMeasurable (fun y : α ↦ ∫ w₀, h y w₀ ∂ν) :=
      hh_meas.stronglyMeasurable.integral_prod_right'
    exact variance_comp_of_hasLaw' hY_law hmean_sm.measurable
  · congr 1
    have hvar_meas : Measurable (fun y : α ↦ Var[h y; ν]) := by
      have heq_v : (fun y : α ↦ Var[h y; ν]) =
          fun y ↦ ∫ w₀, (h y w₀ - ∫ w₁, h y w₁ ∂ν) ^ 2 ∂ν := by
        ext y
        exact variance_eq_integral (hy_meas y).aemeasurable
      rw [heq_v]
      have hm1 : StronglyMeasurable (fun y : α ↦ ∫ w₁, h y w₁ ∂ν) :=
        hh_meas.stronglyMeasurable.integral_prod_right'
      have hm2 : StronglyMeasurable (fun p : α × β ↦ (h p.1 p.2 - ∫ w₁, h p.1 w₁ ∂ν) ^ 2) :=
        (hh_meas.stronglyMeasurable.sub (hm1.comp_measurable measurable_fst)).pow 2
      exact hm2.integral_prod_right'.measurable
    exact hY_law.integral_comp hvar_meas.aestronglyMeasurable

/-- **Total Variance of Repeated Thinning (`1 / R` Reducible Scaling):**
Connects the conditional noise formulation directly to `repeatedThinningMeasure`:
`Var[MSEBar_repeat] = Var_y[E_w[MSEHat | y]] + R⁻¹ * E_y[Var_w[MSEHat | y]]`. -/
theorem variance_repeatedAvgMSEEstimator_eq_irreducible_add_inv_mul_reducible {m R : ℕ}
    (hR : 1 ≤ R) (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain ε ω) i) 4
      (multiAreaThinningMeasure θ d ε)) :
    Var[repeatedAvgMSEEstimator d ε R thetaHat1; repeatedThinningMeasure θ d ε R] =
      Var[fun y ↦ ∫ w, singleCondMSE d ε thetaHat1 y w ∂(singleCondNoiseMeasure d ε);
          multiAreaSamplingMeasure θ d] +
        (R : ℝ)⁻¹ * ∫ y, Var[singleCondMSE d ε thetaHat1 y; singleCondNoiseMeasure d ε]
          ∂(multiAreaSamplingMeasure θ d) := by
  let W : (Fin m → ℝ × (Fin R → ℝ)) → Fin R → Fin m → ℝ := fun ω r i ↦ (ω i).2 r
  have hW_meas : Measurable W := by
    rw [measurable_pi_iff]
    intro r
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_pi_apply r).comp (measurable_snd.comp (measurable_pi_apply i))
  have hYW_law : HasLaw (fun ω ↦ (repeatedFull ω, W ω))
      ((multiAreaSamplingMeasure θ d).prod
        (Measure.pi fun _ : Fin R ↦ singleCondNoiseMeasure d ε))
      (repeatedThinningMeasure θ d ε R) := by
    let μ_i : Fin m → Measure ℝ := fun i ↦ gaussianReal (θ i) (d i).toNNReal
    let ν_ir : Fin m → Fin R → Measure ℝ :=
      fun i _ ↦ gaussianReal 0 (ε * (1 - ε) * d i).toNNReal
    have hp_prod := measurePreserving_arrowProdEquivProdArrow ℝ (Fin R → ℝ) (Fin m)
      μ_i (fun i ↦ Measure.pi fun r ↦ ν_ir i r)
    have hp_swap := (MeasurePreserving.id (Measure.pi μ_i)).prod (measurePreserving_swap_pi ν_ir)
    have hp := hp_swap.comp hp_prod
    have hμY : multiAreaSamplingMeasure θ d = Measure.pi μ_i := multiAreaSamplingMeasure_def θ d
    have hμR : (Measure.pi fun _ : Fin R ↦ singleCondNoiseMeasure d ε) =
        Measure.pi fun r ↦ Measure.pi fun i ↦ ν_ir i r := by
      simp [singleCondNoiseMeasure_def, ν_ir]
    have hP : repeatedThinningMeasure θ d ε R =
        Measure.pi fun i ↦ (μ_i i).prod (Measure.pi fun r ↦ ν_ir i r) :=
      repeatedThinningMeasure_def θ d ε R
    refine ⟨(measurable_repeatedFull.prodMk hW_meas).aemeasurable, ?_⟩
    rw [hP, hμY, hμR, ← hp.map_eq]
    rfl
  have hprod_int : Integrable (Function.uncurry (singleCondMSE d ε thetaHat1))
      ((multiAreaSamplingMeasure θ d).prod (singleCondNoiseMeasure d ε)) := by
    have hp1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
      (fun i ↦ gaussianReal (θ i) (d i).toNNReal)
      (fun i ↦ gaussianReal 0 (ε * (1 - ε) * d i).toNNReal)
    have h1_int := integrable_thinnedMSEEstimator θ hd hε0 hε1
      (fun i ↦ (htheta_mem4 i).mono_exponent (by norm_num))
    have heq : (Function.uncurry (singleCondMSE d ε thetaHat1)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)) =
        thinnedMSEEstimator d ε thetaHat1 := by
      ext z
      have htr : (fun j ↦ ε * (z j).1 + (z j).2) = multiAreaTrain ε z := by
        ext j
        simp [multiAreaTrain_apply]
      simp only [Function.comp_apply, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Function.uncurry, singleCondMSE_apply, thinnedMSEEstimator_apply, htr,
        multiAreaTest_apply]
    have hmap : (multiAreaSamplingMeasure θ d).prod (singleCondNoiseMeasure d ε) =
        (multiAreaThinningMeasure θ d ε).map
          (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)) := by
      rw [multiAreaSamplingMeasure_def, singleCondNoiseMeasure_def, multiAreaThinningMeasure_def]
      exact hp1.map_eq.symm
    rw [hmap]
    exact (integrable_map_measure
      (measurable_singleCondMSE_uncurry d ε htheta_meas).aestronglyMeasurable
      hp1.measurable.aemeasurable).mpr (heq ▸ h1_int)
  have havg_eq : repeatedAvgMSEEstimator d ε R thetaHat1 =
      fun ω ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, singleCondMSE d ε thetaHat1 (repeatedFull ω) (W ω r) := rfl
  have hmem2 := memLp_two_repeatedAvgMSEEstimator (R := R) θ hd hε0 hε1 htheta_meas htheta_mem4
  rw [havg_eq] at hmem2 ⊢
  exact variance_avg_indep_pi hR measurable_repeatedFull hW_meas hYW_law
    (measurable_singleCondMSE_uncurry d ε htheta_meas) hprod_int hmem2

end RepeatedSingleFold

end Papers.arxiv_2604_04141
