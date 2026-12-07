module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, John S. Baras, Calin
   Belta, "FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synthesis",
   arXiv:2607.25049 (v2), https://arxiv.org/abs/2607.25049. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25049.QualityAndTheory
public import Papers.arxiv_2607_25049.GraspWitnesses

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Errata Counterexamples, Margin Incomparability, and Joint Robustness Separation

This module packages the formal errata counterexamples, strict margin-incomparability witnesses,
and joint synthesis separation results for Enwerem–Baras–Belta (`arXiv:2607.25049v2`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `erratum_linearscaling_not_affine_diameter`: refutes zero-friction diameter vanishing and
  Minkowski-affinity $\mathcal{W}(\mu) = \mathcal{W}_n + \mu \mathcal{W}_t$ on
  `twoContactSegmentGrasp`.
* `atomPrior`, `atomDerivative`, `qBeta_atomPrior_atomCounterexampleGrasp`,
  `erratum_diff_atom_counterexample`: concrete discrete-atom counterexample refuting the unguarded
  CVaR envelope derivative formula when a probability atom sits at $\mathrm{VaR}_\beta$.
* `erratum_epsmu_curve_not_piecewise_linear`: proves `ferrariCannyMargin nonlinearMarginGrasp`
  is affine on no nondegenerate subinterval of $[0, 1 / 2]$.
* `qBeta_lt_riskAdjustedMargin_nonlinearMarginGrasp`, `exists_qBeta_lt_riskAdjustedMargin`,
  `riskAdjustedMargin_lt_qBeta_elbowGrasp`, `exists_riskAdjustedMargin_lt_qBeta`: strict ordering
  separation between $Q_\beta$ and $\varepsilon^{(\beta)}$ in both directions.
* `pos_minWeightMargin_of_isForceClosed`, `tiltedGrasp4_nominal_closed_adverse_failed`,
  `cubeGrasp6_joint_robustness_certificate`, `synth_selects_cubeGrasp6_over_tiltedGrasp4`: joint
  non-vacuity and sample-certify-score synthesis separation under `adverseFrictionPrior`.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2607.25049v2`):

* `\label{lem:linearscaling}` (`preprint.tex:338-353`):
  `erratum_linearscaling_not_affine_diameter`.
* `\label{thm:diff}` and `\label{eq:cvargrad}` (`preprint.tex:586-607`):
  `atomPrior`, `atomDerivative`, `qBeta_atomPrior_atomCounterexampleGrasp`,
  `erratum_diff_atom_counterexample`.
* `\label{rem:epsmu_curve}` (`preprint.tex:1074-1076`):
  `erratum_epsmu_curve_not_piecewise_linear`.
* `\label{prop:ordering}` (`preprint.tex:622-624`):
  `qBeta_lt_riskAdjustedMargin_nonlinearMarginGrasp`, `exists_qBeta_lt_riskAdjustedMargin`,
  `riskAdjustedMargin_lt_qBeta_elbowGrasp`, `exists_riskAdjustedMargin_lt_qBeta`.
* `\label{alg:synth}` (`preprint.tex:652-676`) and `\label{ssec:friction}`
  (`preprint.tex:748-756`): `tiltedGrasp4_nominal_closed_adverse_failed`,
  `cubeGrasp6_joint_robustness_certificate`, `synth_selects_cubeGrasp6_over_tiltedGrasp4`.

## Formalization Notes

Formalizes counterexamples to the three unguarded source statements documented in
`README.md#formalization-notes`: `lem:linearscaling` (diameter formula at $\mu = 0$ and
Minkowski-affinity), `thm:diff` (omitted atom-free hypothesis at $\mathrm{VaR}_\beta$), and
`rem:epsmu_curve` (global piecewise linearity of $\mu \mapsto \varepsilon(g, \mu)$).
-/

public section

namespace Papers.arxiv_2607_25049

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Private two-point probability measure helpers -/

private lemma twoPoint_isProb {w₁ w₂ : ℝ≥0∞} (hw : w₁ + w₂ = 1) (a b : ℝ) :
    IsProbabilityMeasure (w₁ • Measure.dirac a + w₂ • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, hw]

private lemma twoPoint_measure_eq_zero {w₁ w₂ : ℝ≥0∞} {a b : ℝ} {s : Set ℝ}
    (ha : a ∉ s) (hb : b ∉ s) :
    (w₁ • Measure.dirac a + w₂ • Measure.dirac b) s = 0 := by
  rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply, Measure.dirac_apply,
    Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
  simp

private lemma twoPoint_ne_zero_of_mem_right {w₁ w₂ : ℝ≥0∞} {μ : Measure ℝ} {a b : ℝ}
    (hμ : μ = w₁ • Measure.dirac a + w₂ • Measure.dirac b) (hw₂ : 0 < w₂)
    {s : Set ℝ} (hb : b ∈ s) : μ s ≠ 0 := by
  subst hμ
  have hge : w₂ ≤ (w₁ • Measure.dirac a + w₂ • Measure.dirac b) s := by
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply b s,
      Set.indicator_of_mem hb, Pi.one_apply]
    simp only [smul_eq_mul, mul_one, le_add_self]
  exact ne_of_gt (lt_of_lt_of_le hw₂ hge)

private lemma twoPoint_ae_nonneg {w₁ w₂ : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ᵐ[w₁ • Measure.dirac a + w₂ • Measure.dirac b] id := by
  rw [Filter.EventuallyLE, ae_iff]
  exact twoPoint_measure_eq_zero (fun (h : ¬ 0 ≤ a) ↦ h ha) (fun (h : ¬ 0 ≤ b) ↦ h hb)

private lemma integrable_twoPoint {w₁ w₂ : ℝ≥0∞} (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤) (a b : ℝ)
    (f : ℝ → ℝ) :
    Integrable f (w₁ • Measure.dirac a + w₂ • Measure.dirac b) :=
  ((integrable_dirac eNorm_lt_top).smul_measure hw₁).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure hw₂)

private lemma map_twoPoint {w₁ w₂ : ℝ≥0∞} (a b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (w₁ • Measure.dirac a + w₂ • Measure.dirac b).map f =
      w₁ • Measure.dirac (f a) + w₂ • Measure.dirac (f b) := by
  ext s hs
  rw [Measure.map_apply hf hs, add_apply, smul_apply, smul_apply,
    add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (hs.preimage hf), Measure.dirac_apply' _ (hs.preimage hf),
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  rfl

private lemma cdf_twoPoint {w₁ w₂ : ℝ≥0∞} (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤) (hw : w₁ + w₂ = 1)
    {a b : ℝ} (hab : a < b) (x : ℝ) :
    cdf (w₁ • Measure.dirac a + w₂ • Measure.dirac b) x =
      if x < a then 0 else if x < b then w₁.toReal else 1 := by
  have _ := twoPoint_isProb hw a b
  have hsum : w₁.toReal + w₂.toReal = 1 := by
    rw [← ENNReal.toReal_add hw₁ hw₂, hw, ENNReal.toReal_one]
  rw [cdf_eq_real, measureReal_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top hw₁ (measure_ne_top _ _))
      (ENNReal.mul_ne_top hw₂ (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, Measure.dirac_apply' _ measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs with hxa hxb
  · rw [Set.indicator_of_notMem (by simp [hxa]), Set.indicator_of_notMem
      (by simp [hxa.trans hab]), ENNReal.toReal_zero, mul_zero, mul_zero, add_zero]
  · have hax : a ≤ x := not_lt.mp hxa
    rw [Set.indicator_of_mem (by simp [hax]), Set.indicator_of_notMem (by simp [hxb]),
      Pi.one_apply, ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero, add_zero]
  · have hbx : b ≤ x := not_lt.mp hxb
    have hax : a ≤ x := hab.le.trans hbx
    rw [Set.indicator_of_mem (by simp [hax]), Set.indicator_of_mem (by simp [hbx])]
    simp only [Pi.one_apply, ENNReal.toReal_one, mul_one, hsum]

private lemma quantile_twoPoint_left {w₁ w₂ : ℝ≥0∞} (hw₁ : w₁ ≠ ⊤)
    (hw₂ : w₂ ≠ ⊤) (hw : w₁ + w₂ = 1) {a b : ℝ} (hab : a < b) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) (hup : u ≤ w₁.toReal) :
    (w₁ • Measure.dirac a + w₂ • Measure.dirac b).quantile u = a := by
  let ν := w₁ • Measure.dirac a + w₂ • Measure.dirac b
  have _ := twoPoint_isProb hw a b
  have hcdf_a : u ≤ cdf ν a := by
    rw [cdf_twoPoint hw₁ hw₂ hw hab a,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl a),
      ite_eq_left_iff.mpr fun h ↦ absurd hab h]
    exact hup
  refine le_antisymm ((Measure.quantile_le_iff ν hu0 hu1).mpr hcdf_a) ?_
  by_contra hlt
  push Not at hlt
  have hle_cdf := Measure.le_cdf_quantile ν hu1
  rw [cdf_twoPoint hw₁ hw₂ hw hab _, ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hle_cdf
  exact hu0.not_ge hle_cdf

private lemma quantile_twoPoint_right {w₁ w₂ : ℝ≥0∞} (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤)
    (hw : w₁ + w₂ = 1) {a b : ℝ} (hab : a < b) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hpu : w₁.toReal < u) :
    (w₁ • Measure.dirac a + w₂ • Measure.dirac b).quantile u = b := by
  let ν := w₁ • Measure.dirac a + w₂ • Measure.dirac b
  have _ := twoPoint_isProb hw a b
  have hcdf_b : u ≤ cdf ν b := by
    rw [cdf_twoPoint hw₁ hw₂ hw hab b,
      ite_eq_right_iff.mpr fun h ↦ absurd h hab.not_gt,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl b)]
    exact hu1.le
  refine le_antisymm ((Measure.quantile_le_iff ν hu0 hu1).mpr hcdf_b) ?_
  by_contra hlt
  push Not at hlt
  have hle_cdf := Measure.le_cdf_quantile ν hu1
  rw [cdf_twoPoint hw₁ hw₂ hw hab _] at hle_cdf
  by_cases hra : ν.quantile u < a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hra h] at hle_cdf
    exact hu0.not_ge hle_cdf
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hra,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hle_cdf
    exact hpu.not_ge hle_cdf

private lemma lowerVaR_twoPoint {w₁ w₂ : ℝ≥0∞} (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤) (hw : w₁ + w₂ = 1)
    {a b : ℝ} (hab : a < b) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hp : w₁.toReal < 1 - β) :
    lowerVaR (w₁ • Measure.dirac a + w₂ • Measure.dirac b) β = b := by
  rw [lowerVaR_apply]
  exact quantile_twoPoint_right hw₁ hw₂ hw hab (sub_pos.mpr hβ.2) (sub_lt_self _ hβ.1) hp

private lemma lowerCVaR_twoPoint {w₁ w₂ : ℝ≥0∞} (hw₁0 : 0 < w₁) (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤)
    (hw : w₁ + w₂ = 1) {a b : ℝ} (hab : a < b) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (hp : w₁.toReal < 1 - β) :
    lowerCVaR (w₁ • Measure.dirac a + w₂ • Measure.dirac b) β =
      (w₁.toReal / (1 - β)) * a + ((1 - β - w₁.toReal) / (1 - β)) * b := by
  let ν := w₁ • Measure.dirac a + w₂ • Measure.dirac b
  have hp_pos : 0 < w₁.toReal := ENNReal.toReal_pos hw₁0.ne' hw₁
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  have hq1 : ∀ u ∈ Set.Ioc (0 : ℝ) w₁.toReal, ν.quantile u = a := fun u hu ↦
    quantile_twoPoint_left hw₁ hw₂ hw hab hu.1
      (hu.2.trans_lt (hp.trans (sub_lt_self _ hβ.1))) hu.2
  have hq2 : ∀ u ∈ Set.Ioo w₁.toReal (1 - β), ν.quantile u = b := fun u hu ↦
    quantile_twoPoint_right hw₁ hw₂ hw hab (hp_pos.trans hu.1)
      (hu.2.trans (sub_lt_self _ hβ.1)) hu.1
  have hint_split : ∫ u in Set.Ioo (0 : ℝ) (1 - β), ν.quantile u =
      (∫ u in Set.Ioc (0 : ℝ) w₁.toReal, ν.quantile u) +
        ∫ u in Set.Ioo w₁.toReal (1 - β), ν.quantile u := by
    rw [← Set.Ioc_union_Ioo_eq_Ioo hp_pos.le hp]
    refine setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc 0 w₁.toReal)
      (h2 : _ ∈ Set.Ioo w₁.toReal (1 - β)) ↦ h1.2.not_gt h2.1) measurableSet_Ioo ?_ ?_
    · exact (integrableOn_const (by simp)).congr_fun (fun u hu ↦ (hq1 u hu).symm)
        measurableSet_Ioc
    · exact (integrableOn_const (by simp)).congr_fun (fun u hu ↦ (hq2 u hu).symm)
        measurableSet_Ioo
  rw [lowerCVaR_apply, hint_split, setIntegral_congr_fun measurableSet_Ioc hq1,
    setIntegral_congr_fun measurableSet_Ioo hq2, setIntegral_const, setIntegral_const,
    Measure.real, Measure.real, Real.volume_Ioc, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.le),
    smul_eq_mul, smul_eq_mul]
  field_simp [h1β_pos.ne']

/-! ### 1. Erratum 1: Failure of zero-friction diameter vanishing and Minkowski-affinity -/

/-- Counterexample to the unguarded linear-scaling claim on `twoContactSegmentGrasp`: at
$\mu = 0$, $\mathrm{diam}(\mathcal{W}(0)) = 2 \ne 0$, and at $\mu = 1$,
$\mathcal{W}(1) \ne \mathcal{W}_n + 1 \cdot \mathcal{W}_t$. -/
theorem erratum_linearscaling_not_affine_diameter :
    Metric.diam (gwsBody twoContactSegmentGrasp 0 : Set (EuclideanSpace ℝ (Fin 6))) = 2 ∧
      Metric.diam (gwsBody twoContactSegmentGrasp 0 : Set (EuclideanSpace ℝ (Fin 6))) ≠ 0 ∧
      gwsBody twoContactSegmentGrasp 1 ≠
        normalWrenchBody twoContactSegmentGrasp +
          (1 : ℝ) • tangentialWrenchBody twoContactSegmentGrasp :=
  ⟨diam_gwsBody_twoContactSegmentGrasp_zero,
    diam_gwsBody_twoContactSegmentGrasp_zero_ne_zero,
    gwsBody_twoContactSegmentGrasp_one_ne⟩

/-! ### 2. Erratum 2: Atom-at-VaR counterexample to the unguarded CVaR envelope gradient -/

/-- Two-point uniform friction prior $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on $\mathbb{R}$
used to refute the unguarded CVaR differentiability formula when an atom sits at
$\mathrm{VaR}_\beta$. -/
noncomputable def atomPrior : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional unfolding of `atomPrior`. -/
theorem atomPrior_def :
    atomPrior = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by rfl

/-- `atomPrior` is a probability measure. -/
instance isProbabilityMeasure_atomPrior : IsProbabilityMeasure atomPrior := by
  rw [atomPrior_def]
  exact twoPoint_isProb (ENNReal.add_halves 1) 0 1

/-- Friction is almost everywhere nonnegative under `atomPrior`. -/
theorem atomPrior_ae_nonneg : 0 ≤ᵐ[atomPrior] id := by
  rw [atomPrior_def]
  exact twoPoint_ae_nonneg le_rfl zero_le_one

/-- The identity friction map is integrable under `atomPrior`. -/
theorem integrable_id_atomPrior : Integrable id atomPrior := by
  rw [atomPrior_def]
  exact integrable_twoPoint (by simp) (by simp) 0 1 id

/-- Pointwise $\theta$-derivative of `θ ↦ ferrariCannyMargin (atomCounterexampleGrasp θ) μ` at
$\theta = 1$: vanishes at $\mu \ne 1$ and equals $-(\sqrt{5 / 3})^{-1} / 9$ at $\mu = 1$. -/
noncomputable def atomDerivative (μ : ℝ) : ℝ :=
  if μ = 1 then -((Real.sqrt (5 / 3))⁻¹ * (1 / 9)) else 0

/-- Definitional unfolding of `atomDerivative`. -/
theorem atomDerivative_def :
    atomDerivative = fun μ : ℝ ↦ if μ = 1 then -((Real.sqrt (5 / 3))⁻¹ * (1 / 9)) else 0 := by
  rfl

/-- At $\mu = 0$, `atomDerivative 0 = 0`. -/
@[simp, grind =]
theorem atomDerivative_zero : atomDerivative 0 = 0 := by
  rw [atomDerivative_def]
  simp

/-- At $\mu = 1$, `atomDerivative 1 = -((Real.sqrt (5 / 3))⁻¹ * (1 / 9))`. -/
@[simp, grind =]
theorem atomDerivative_one :
    atomDerivative 1 = -((Real.sqrt (5 / 3))⁻¹ * (1 / 9)) := by
  rw [atomDerivative_def]
  simp

private lemma ferrariCannyMargin_atomCounterexample_zero_lt_one (θ : ℝ) :
    ferrariCannyMargin (atomCounterexampleGrasp θ) 0 <
      ferrariCannyMargin (atomCounterexampleGrasp θ) 1 := by
  rw [ferrariCannyMargin_atomCounterexampleGrasp_zero,
    ferrariCannyMargin_atomCounterexampleGrasp_one, neg_lt_neg_iff]
  have h2θ : (0 : ℝ) < 2 + θ ^ 2 := by linarith [sq_nonneg θ]
  have hinv_pos : 0 < (2 + θ ^ 2)⁻¹ := inv_pos.mpr h2θ
  have hinv_le : (2 + θ ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ h2θ (by norm_num)]
    linarith [sq_nonneg θ]
  refine Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- Exact closed-form evaluation of `qBeta atomPrior (1 / 4) id (atomCounterexampleGrasp θ)` for
every $\theta \in \mathbb{R}$. -/
theorem qBeta_atomPrior_atomCounterexampleGrasp (θ : ℝ) :
    qBeta atomPrior (1 / 4) id (atomCounterexampleGrasp θ) =
      (2 / 3) * (-Real.sqrt 2) + (1 / 3) * ferrariCannyMargin (atomCounterexampleGrasp θ) 1 := by
  have hmeas : Measurable (fun μ ↦ ferrariCannyMargin (atomCounterexampleGrasp θ) μ) :=
    (continuous_ferrariCannyMargin (atomCounterexampleGrasp θ)).measurable
  rw [qBeta_apply, rvLowerCVaR_apply,
    show (fun ω ↦ ferrariCannyMargin (atomCounterexampleGrasp θ) (id ω)) =
      fun μ ↦ ferrariCannyMargin (atomCounterexampleGrasp θ) μ from rfl,
    atomPrior_def, map_twoPoint 0 1 hmeas]
  have hlt := ferrariCannyMargin_atomCounterexample_zero_lt_one θ
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal < 1 - (1 / 4 : ℝ) := by norm_num
  rw [lowerCVaR_twoPoint (by simp) (by simp) (by simp) (ENNReal.add_halves 1) hlt
      ⟨by norm_num, by norm_num⟩ hhalf,
    ferrariCannyMargin_atomCounterexampleGrasp_zero]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring_nf

private lemma atomPrior_condTailDeriv_eq :
    let S : Set ℝ :=
      {μ | ferrariCannyMargin (atomCounterexampleGrasp 1) μ ≤
        ProbabilityTheory.rvLowerVaR atomPrior (1 / 4)
          (fun μ ↦ ferrariCannyMargin (atomCounterexampleGrasp 1) μ)}
    (atomPrior.real S)⁻¹ * ∫ μ in S, atomDerivative μ ∂atomPrior =
      (1 / 2 : ℝ) * (-((Real.sqrt (5 / 3))⁻¹ * (1 / 9))) := by
  intro S
  have hmeas : Measurable (fun μ ↦ ferrariCannyMargin (atomCounterexampleGrasp 1) μ) :=
    (continuous_ferrariCannyMargin (atomCounterexampleGrasp 1)).measurable
  have hlt := ferrariCannyMargin_atomCounterexample_zero_lt_one 1
  have hvar : ProbabilityTheory.rvLowerVaR atomPrior (1 / 4)
      (fun μ ↦ ferrariCannyMargin (atomCounterexampleGrasp 1) μ) =
      ferrariCannyMargin (atomCounterexampleGrasp 1) 1 := by
    rw [rvLowerVaR_apply, atomPrior_def, map_twoPoint 0 1 hmeas]
    exact lowerVaR_twoPoint (by simp) (by simp) (ENNReal.add_halves 1) hlt
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h0S : (0 : ℝ) ∈ S := by
    change ferrariCannyMargin (atomCounterexampleGrasp 1) 0 ≤ _
    rw [hvar]
    exact hlt.le
  have h1S : (1 : ℝ) ∈ S := by
    change ferrariCannyMargin (atomCounterexampleGrasp 1) 1 ≤ _
    rw [hvar]
  have hS_ae : (S : Set ℝ) =ᵐ[atomPrior] Set.univ := by
    rw [ae_eq_univ, atomPrior_def]
    exact twoPoint_measure_eq_zero (by simp [h0S]) (by simp [h1S])
  have hrealS : atomPrior.real S = 1 := by
    rw [measureReal_congr hS_ae, probReal_univ]
  have hint : ∫ μ in S, atomDerivative μ ∂atomPrior =
      (1 / 2 : ℝ) * (-((Real.sqrt (5 / 3))⁻¹ * (1 / 9))) := by
    rw [Measure.restrict_congr_set hS_ae, Measure.restrict_univ, atomPrior_def,
      integral_add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
        ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure,
      integral_dirac atomDerivative 0, integral_dirac atomDerivative 1,
      atomDerivative_zero, atomDerivative_one]
    simp
  rw [hrealS, inv_one, one_mul, hint]

/-- Concrete counterexample refuting the unguarded envelope-derivative formula when an atom sits
at $\mathrm{VaR}_\beta$: `atomPrior` admits pointwise derivatives everywhere on its support, yet
both the naive conditional tail expectation (`= (1 / 2) * d₁`) and the `(1 - β)⁻¹`-scaled tail
integral (`= (2 / 3) * d₁`) differ from the true derivative `(1 / 3) * d₁` of `qBeta` at
`θ = 1`. -/
theorem erratum_diff_atom_counterexample :
    let g := atomCounterexampleGrasp
    let d₁ : ℝ := -((Real.sqrt (5 / 3))⁻¹ * (1 / 9))
    let S : Set ℝ :=
      {μ | ferrariCannyMargin (g 1) μ ≤
        ProbabilityTheory.rvLowerVaR atomPrior (1 / 4)
          (fun μ ↦ ferrariCannyMargin (g 1) μ)}
    (∀ᵐ μ ∂atomPrior,
      HasDerivAt (fun θ ↦ ferrariCannyMargin (g θ) μ) (atomDerivative μ) 1) ∧
    HasDerivAt (fun θ ↦ qBeta atomPrior (1 / 4) id (g θ)) ((1 / 3) * d₁) 1 ∧
    atomPrior {μ | ferrariCannyMargin (g 1) μ =
      ProbabilityTheory.rvLowerVaR atomPrior (1 / 4)
        (fun μ ↦ ferrariCannyMargin (g 1) μ)} ≠ 0 ∧
    (1 / 3 : ℝ) * d₁ ≠ (atomPrior.real S)⁻¹ * ∫ μ in S, atomDerivative μ ∂atomPrior ∧
    (1 / 3 : ℝ) * d₁ ≠ (1 - (1 / 4 : ℝ))⁻¹ * ∫ μ in S, atomDerivative μ ∂atomPrior := by
  intro g d₁ S
  have hmeas : Measurable (fun μ ↦ ferrariCannyMargin (g 1) μ) :=
    (continuous_ferrariCannyMargin (g 1)).measurable
  have hlt := ferrariCannyMargin_atomCounterexample_zero_lt_one 1
  have hvar :
      ProbabilityTheory.rvLowerVaR atomPrior (1 / 4) (fun μ ↦ ferrariCannyMargin (g 1) μ) =
      ferrariCannyMargin (g 1) 1 := by
    rw [rvLowerVaR_apply, atomPrior_def, map_twoPoint 0 1 hmeas]
    exact lowerVaR_twoPoint (by simp) (by simp) (ENNReal.add_halves 1) hlt
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h0_deriv : HasDerivAt (fun θ ↦ ferrariCannyMargin (g θ) 0) (atomDerivative 0) 1 := by
    rw [atomDerivative_zero]
    have hconst : (fun θ ↦ ferrariCannyMargin (g θ) 0) = fun _ ↦ -Real.sqrt 2 :=
      funext ferrariCannyMargin_atomCounterexampleGrasp_zero
    rw [hconst]
    exact hasDerivAt_const (1 : ℝ) (-Real.sqrt 2)
  have h1_deriv : HasDerivAt (fun θ ↦ ferrariCannyMargin (g θ) 1) (atomDerivative 1) 1 := by
    rw [atomDerivative_one]
    exact hasDerivAt_ferrariCannyMargin_atomCounterexampleGrasp_one
  have hae_deriv : ∀ᵐ μ ∂atomPrior,
      HasDerivAt (fun θ ↦ ferrariCannyMargin (g θ) μ) (atomDerivative μ) 1 := by
    rw [ae_iff]
    change atomPrior
      {μ | ¬ HasDerivAt (fun θ ↦ ferrariCannyMargin (g θ) μ) (atomDerivative μ) 1} = 0
    rw [atomPrior_def]
    exact twoPoint_measure_eq_zero (fun h ↦ h h0_deriv) (fun h ↦ h h1_deriv)
  have hq_deriv : HasDerivAt (fun θ ↦ qBeta atomPrior (1 / 4) id (g θ)) ((1 / 3) * d₁) 1 := by
    have hfun : (fun θ ↦ qBeta atomPrior (1 / 4) id (g θ)) =
        fun θ ↦ (2 / 3 : ℝ) * (-Real.sqrt 2) + (1 / 3 : ℝ) * ferrariCannyMargin (g θ) 1 :=
      funext qBeta_atomPrior_atomCounterexampleGrasp
    rw [hfun]
    exact (hasDerivAt_ferrariCannyMargin_atomCounterexampleGrasp_one.const_mul
      (1 / 3 : ℝ)).const_add ((2 / 3 : ℝ) * (-Real.sqrt 2))
  have hatom : atomPrior {μ | ferrariCannyMargin (g 1) μ =
      ProbabilityTheory.rvLowerVaR atomPrior (1 / 4)
        (fun μ ↦ ferrariCannyMargin (g 1) μ)} ≠ 0 := by
    have h1_mem : (1 : ℝ) ∈ {μ | ferrariCannyMargin (g 1) μ =
        ProbabilityTheory.rvLowerVaR atomPrior (1 / 4) (fun μ ↦ ferrariCannyMargin (g 1) μ)} := by
      change ferrariCannyMargin (g 1) 1 = _
      exact hvar.symm
    exact twoPoint_ne_zero_of_mem_right atomPrior_def (by norm_num) h1_mem
  have hcond : (atomPrior.real S)⁻¹ * ∫ μ in S, atomDerivative μ ∂atomPrior = (1 / 2 : ℝ) * d₁ :=
    atomPrior_condTailDeriv_eq
  have h0S : (0 : ℝ) ∈ S := by
    change ferrariCannyMargin (g 1) 0 ≤ _
    rw [hvar]
    exact hlt.le
  have h1S : (1 : ℝ) ∈ S := by
    change ferrariCannyMargin (g 1) 1 ≤ _
    rw [hvar]
  have hS_ae : (S : Set ℝ) =ᵐ[atomPrior] Set.univ := by
    rw [ae_eq_univ, atomPrior_def]
    exact twoPoint_measure_eq_zero (by simp [h0S]) (by simp [h1S])
  have hint_S : ∫ μ in S, atomDerivative μ ∂atomPrior = (1 / 2 : ℝ) * d₁ := by
    rw [← hcond, measureReal_congr hS_ae, probReal_univ, inv_one, one_mul]
  have hd₁_ne : d₁ ≠ 0 := by
    dsimp [d₁]
    have hs : 0 < Real.sqrt (5 / 3) := Real.sqrt_pos.mpr (by norm_num)
    exact neg_ne_zero.mpr (by positivity)
  refine ⟨hae_deriv, hq_deriv, hatom, ?_, ?_⟩
  · rw [hcond]
    intro heq
    have : d₁ = 0 := by linarith
    exact hd₁_ne this
  · rw [hint_S]
    intro heq
    have : d₁ = 0 := by linarith
    exact hd₁_ne this

/-! ### 3. Erratum 3: Failure of global piecewise linearity of `μ ↦ ε(g, μ)` -/

/-- Counterexample to global piecewise linearity of $\mu \mapsto \varepsilon(g, \mu)$: on every
nondegenerate subinterval $[a, b] \subseteq [0, 1 / 2]$, `ferrariCannyMargin nonlinearMarginGrasp`
is strictly concave and therefore not affine. -/
theorem erratum_epsmu_curve_not_piecewise_linear :
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ 1 / 2 →
      ¬ ∃ m c : ℝ, ∀ μ ∈ Set.Icc a b,
        ferrariCannyMargin nonlinearMarginGrasp μ = m * μ + c :=
  fun _ _ ha hab hb ↦ nonlinearMarginGrasp_not_affineOn ha hab hb

/-! ### 4. Margin incomparability in both directions -/

/-- Under $P = \frac{1}{3}\delta_0 + \frac{2}{3}\delta_{1 / 2}$ and $\beta = 1 / 3$,
$Q_\beta < \varepsilon^{(\beta)}$ strictly for `nonlinearMarginGrasp`. -/
theorem qBeta_lt_riskAdjustedMargin_nonlinearMarginGrasp :
    let P : Measure ℝ :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac (1 / 2)
    IsProbabilityMeasure P ∧ 0 ≤ᵐ[P] id ∧ Integrable id P ∧
      qBeta P (1 / 3) id nonlinearMarginGrasp <
        riskAdjustedMargin P (1 / 3) id nonlinearMarginGrasp := by
  intro P
  have hsum : (1 / 3 : ℝ≥0∞) + (2 / 3 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (1 + 2 : ℝ≥0∞) = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hp1_top : (1 / 3 : ℝ≥0∞) ≠ ⊤ := by simp
  have hp2_top : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hp1_pos : (0 : ℝ≥0∞) < 1 / 3 := by simp
  have hp1_real : ((1 / 3 : ℝ≥0∞)).toReal = 1 / 3 := by simp
  have hprob : IsProbabilityMeasure P := twoPoint_isProb hsum 0 (1 / 2)
  have hae : 0 ≤ᵐ[P] id := twoPoint_ae_nonneg le_rfl (by norm_num)
  have hint : Integrable id P := integrable_twoPoint hp1_top hp2_top 0 (1 / 2) id
  have hfric : riskAdjustedFriction P (1 / 3) id = 1 / 4 := by
    rw [riskAdjustedFriction_apply, rvLowerCVaR_apply, Measure.map_id,
      lowerCVaR_twoPoint hp1_pos hp1_top hp2_top hsum (by norm_num : (0 : ℝ) < 1 / 2)
        ⟨by norm_num, by norm_num⟩ (by rw [hp1_real]; norm_num),
      hp1_real]
    norm_num
  have hmeas : Measurable (fun μ ↦ ferrariCannyMargin nonlinearMarginGrasp μ) :=
    (continuous_ferrariCannyMargin nonlinearMarginGrasp).measurable
  have hfc_lt : ferrariCannyMargin nonlinearMarginGrasp 0 <
      ferrariCannyMargin nonlinearMarginGrasp (1 / 2) := by
    rw [ferrariCannyMargin_nonlinearMarginGrasp ⟨le_rfl, by norm_num⟩,
      ferrariCannyMargin_nonlinearMarginGrasp ⟨by norm_num, le_rfl⟩, neg_lt_neg_iff]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq : qBeta P (1 / 3) id nonlinearMarginGrasp =
      (ferrariCannyMargin nonlinearMarginGrasp 0 +
        ferrariCannyMargin nonlinearMarginGrasp (1 / 2)) / 2 := by
    rw [qBeta_apply, rvLowerCVaR_apply,
      show (fun ω ↦ ferrariCannyMargin nonlinearMarginGrasp (id ω)) =
        fun μ ↦ ferrariCannyMargin nonlinearMarginGrasp μ from rfl,
      map_twoPoint 0 (1 / 2) hmeas,
      lowerCVaR_twoPoint hp1_pos hp1_top hp2_top hsum hfc_lt ⟨by norm_num, by norm_num⟩
        (by rw [hp1_real]; norm_num),
      hp1_real]
    ring
  refine ⟨hprob, hae, hint, ?_⟩
  rw [hq, riskAdjustedMargin_apply, hfric]
  simpa only [zero_add, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
    nonlinearMarginGrasp_strict_concave ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      (by norm_num : (0 : ℝ) < 1 / 2)

/-- Existence witness for $Q_\beta < \varepsilon^{(\beta)}$. -/
theorem exists_qBeta_lt_riskAdjustedMargin :
    ∃ (P : Measure ℝ) (β : ℝ) (g : HardFingerGrasp 1),
      IsProbabilityMeasure P ∧ β ∈ Set.Ioo 0 1 ∧ 0 ≤ᵐ[P] id ∧ Integrable id P ∧
        qBeta P β id g < riskAdjustedMargin P β id g := by
  refine ⟨(1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac (1 / 2),
    1 / 3, nonlinearMarginGrasp, ?_⟩
  have h := qBeta_lt_riskAdjustedMargin_nonlinearMarginGrasp
  exact ⟨h.1, ⟨by norm_num, by norm_num⟩, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Under $P = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ (`atomPrior`) and $\beta = 1 / 4$,
$\varepsilon^{(\beta)} < Q_\beta$ strictly for `elbowGrasp`. -/
theorem riskAdjustedMargin_lt_qBeta_elbowGrasp :
    let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    IsProbabilityMeasure P ∧ 0 ≤ᵐ[P] id ∧ Integrable id P ∧
      riskAdjustedMargin P (1 / 4) id elbowGrasp < qBeta P (1 / 4) id elbowGrasp := by
  intro P
  have hp_pos : (0 : ℝ≥0∞) < 1 / 2 := by simp
  have hp_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hp_real : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  have hprob : IsProbabilityMeasure P := twoPoint_isProb (ENNReal.add_halves 1) 0 1
  have hae : 0 ≤ᵐ[P] id := twoPoint_ae_nonneg le_rfl zero_le_one
  have hint : Integrable id P := integrable_twoPoint hp_top hp_top 0 1 id
  have hfric : riskAdjustedFriction P (1 / 4) id = 1 / 3 := by
    rw [riskAdjustedFriction_apply, rvLowerCVaR_apply, Measure.map_id,
      lowerCVaR_twoPoint hp_pos hp_top hp_top (ENNReal.add_halves 1) zero_lt_one
        ⟨by norm_num, by norm_num⟩ (by rw [hp_real]; norm_num),
      hp_real]
    norm_num
  have hradj : riskAdjustedMargin P (1 / 4) id elbowGrasp = -Real.sqrt 5 := by
    rw [riskAdjustedMargin_apply, hfric]
    exact ferrariCannyMargin_elbowGrasp_le ⟨by norm_num, le_rfl⟩
  have h0 : ferrariCannyMargin elbowGrasp 0 = -Real.sqrt 5 :=
    ferrariCannyMargin_elbowGrasp_le ⟨le_rfl, by norm_num⟩
  have h1_ge : -Real.sqrt 2 ≤ ferrariCannyMargin elbowGrasp 1 :=
    ferrariCannyMargin_elbowGrasp_one_gt
  have hlt_sqrt : -Real.sqrt 5 < -Real.sqrt 2 := by
    rw [neg_lt_neg_iff]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h01 : ferrariCannyMargin elbowGrasp 0 < ferrariCannyMargin elbowGrasp 1 := by
    rw [h0]
    exact hlt_sqrt.trans_le h1_ge
  have hmeas : Measurable (fun μ ↦ ferrariCannyMargin elbowGrasp μ) :=
    (continuous_ferrariCannyMargin elbowGrasp).measurable
  have hq : qBeta P (1 / 4) id elbowGrasp =
      (2 / 3 : ℝ) * (-Real.sqrt 5) + (1 / 3 : ℝ) * ferrariCannyMargin elbowGrasp 1 := by
    rw [qBeta_apply, rvLowerCVaR_apply,
      show (fun ω ↦ ferrariCannyMargin elbowGrasp (id ω)) =
        fun μ ↦ ferrariCannyMargin elbowGrasp μ from rfl,
      map_twoPoint 0 1 hmeas,
      lowerCVaR_twoPoint hp_pos hp_top hp_top (ENNReal.add_halves 1) h01
        ⟨by norm_num, by norm_num⟩ (by rw [hp_real]; norm_num),
      hp_real, h0]
    ring_nf
  refine ⟨hprob, hae, hint, ?_⟩
  rw [hradj, hq]
  linarith [hlt_sqrt, h1_ge]

/-- Existence witness for $\varepsilon^{(\beta)} < Q_\beta$. -/
theorem exists_riskAdjustedMargin_lt_qBeta :
    ∃ (P : Measure ℝ) (β : ℝ) (g : HardFingerGrasp 1),
      IsProbabilityMeasure P ∧ β ∈ Set.Ioo 0 1 ∧ 0 ≤ᵐ[P] id ∧ Integrable id P ∧
        riskAdjustedMargin P β id g < qBeta P β id g := by
  refine ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1,
    1 / 4, elbowGrasp, ?_⟩
  have h := riskAdjustedMargin_lt_qBeta_elbowGrasp
  exact ⟨h.1, ⟨by norm_num, by norm_num⟩, h.2.1, h.2.2.1, h.2.2.2⟩

/-! ### 5. Joint non-vacuity and synthesis separation under `adverseFrictionPrior` -/

/-- Any force-closed grasp has full-dimensional primitive wrench span and strictly positive
FRoGGeR min-weight margin. -/
theorem pos_minWeightMargin_of_isForceClosed {nh : ℕ}
    {g : HardFingerGrasp nh} {μ : ℝ} (hfc : IsForceClosed g μ) :
    0 < minWeightMargin g μ := by
  have hmem : (0 : EuclideanSpace ℝ (Fin 6)) ∈
      interior (convexHull ℝ (Set.range (primitiveWrench g μ))) := by
    rw [← ConvexBody.coe_finRangeHullBody, ← gwsBody_def]
    exact (isForceClosed_iff g μ).mp hfc
  have hspan : affineSpan ℝ (Set.range (primitiveWrench g μ)) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp ⟨0, hmem⟩
  exact (isForceClosed_iff_pos_minWeightMargin g μ hspan).mp hfc

/-- Nominal-vs-adverse separation on `tiltedGrasp4`: nominally force-closed with strictly positive
min-weight margin at $\mu_{\mathrm{nom}} = 7 / 10$, yet failing closure under
`adverseFrictionPrior` at confidence $\beta = 9 / 10$. -/
theorem tiltedGrasp4_nominal_closed_adverse_failed :
    IsForceClosed tiltedGrasp4 (7 / 10) ∧
      riskAdjustedMargin adverseFrictionPrior (9 / 10) id tiltedGrasp4 < 0 ∧
      ¬ IsForceClosed tiltedGrasp4 (riskAdjustedFriction adverseFrictionPrior (9 / 10) id) ∧
      0 < minWeightMargin tiltedGrasp4 (7 / 10) := by
  have hfc_nom : IsForceClosed tiltedGrasp4 (7 / 10) := isForceClosed_tiltedGrasp4_seven_tenths
  have hv_lt : riskAdjustedFriction adverseFrictionPrior (9 / 10) id < 1 / Real.sqrt 3 := by
    rw [riskAdjustedFriction_adverseFrictionPrior_nine_tenths]
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ hs3_pos]
    have hsq : ((3 / 25 : ℝ) * Real.sqrt 3) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 25) hs3_pos]
  have hv_nn : 0 ≤ riskAdjustedFriction adverseFrictionPrior (9 / 10) id := by
    rw [riskAdjustedFriction_adverseFrictionPrior_nine_tenths]
    norm_num
  have hmargin_neg : riskAdjustedMargin adverseFrictionPrior (9 / 10) id tiltedGrasp4 < 0 := by
    rw [riskAdjustedMargin_apply]
    exact ferrariCannyMargin_tiltedGrasp4_lt_zero hv_nn hv_lt
  have hnot_fc :
      ¬ IsForceClosed tiltedGrasp4 (riskAdjustedFriction adverseFrictionPrior (9 / 10) id) :=
    not_isForceClosed_tiltedGrasp4_of_lt hv_nn hv_lt
  exact ⟨hfc_nom, hmargin_neg, hnot_fc, pos_minWeightMargin_of_isForceClosed hfc_nom⟩

private lemma adverseFrictionPrior_ae_ge_one_tenth :
    (fun _ : ℝ ↦ (1 / 10 : ℝ)) ≤ᵐ[adverseFrictionPrior] id := by
  have h1 : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (7 / 10) 1, (1 / 10 : ℝ) ≤ x :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦
      le_trans (by norm_num) hx.1.le
  have h2 : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (1 / 10) (3 / 10), (1 / 10 : ℝ) ≤ x :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ hx.1.le
  rw [Filter.EventuallyLE, ae_iff]
  change adverseFrictionPrior {x | ¬ (1 / 10 : ℝ) ≤ x} = 0
  rw [adverseFrictionPrior_def, add_apply, smul_apply, smul_apply,
    ae_iff.mp h1, ae_iff.mp h2]
  simp

/-- Joint non-vacuity and robustness certificate for `cubeGrasp6`: realized by `cubeKinematics`,
strictly positive under both nominal margins (`minWeightMargin` and `ferrariCannyMargin` at
$\mu_{\mathrm{nom}} = 7 / 10$) and both adverse-prior risk margins (`riskAdjustedMargin` and
`qBeta` at $\beta = 9 / 10$), with force-closure probability at least $9 / 10$. -/
theorem cubeGrasp6_joint_robustness_certificate :
    cubeKinematics.Realizes cubeGrasp6 ∧
      0 < minWeightMargin cubeGrasp6 (7 / 10) ∧
      0 < ferrariCannyMargin cubeGrasp6 (7 / 10) ∧
      0 < riskAdjustedMargin adverseFrictionPrior (9 / 10) id cubeGrasp6 ∧
      IsProbabilisticallyClosed adverseFrictionPrior (9 / 10) id cubeGrasp6 ∧
      (9 / 10 : ℝ) ≤ adverseFrictionPrior.real {μ | IsForceClosed cubeGrasp6 μ} := by
  have hreal : cubeKinematics.Realizes cubeGrasp6 := cubeKinematics_realizes_cubeGrasp6
  have hfc_nom : IsForceClosed cubeGrasp6 (7 / 10) := isForceClosed_cubeGrasp6 (by norm_num)
  have hmin : 0 < minWeightMargin cubeGrasp6 (7 / 10) :=
    pos_minWeightMargin_of_isForceClosed hfc_nom
  have hfc_margin : 0 < ferrariCannyMargin cubeGrasp6 (7 / 10) :=
    (ferrariCannyMargin_pos_iff_isForceClosed cubeGrasp6 (7 / 10)).mpr hfc_nom
  have hradj : 0 < riskAdjustedMargin adverseFrictionPrior (9 / 10) id cubeGrasp6 := by
    rw [riskAdjustedMargin_apply, riskAdjustedFriction_adverseFrictionPrior_nine_tenths,
      ferrariCannyMargin_pos_iff_isForceClosed]
    exact isForceClosed_cubeGrasp6 (by norm_num)
  have hbase_pos : 0 < ferrariCannyMargin cubeGrasp6 (1 / 10) :=
    (ferrariCannyMargin_pos_iff_isForceClosed cubeGrasp6 (1 / 10)).mpr
      (isForceClosed_cubeGrasp6 (by norm_num))
  have hmono_ae : (fun _ : ℝ ↦ ferrariCannyMargin cubeGrasp6 (1 / 10)) ≤ᵐ[adverseFrictionPrior]
      fun μ ↦ ferrariCannyMargin cubeGrasp6 μ :=
    adverseFrictionPrior_ae_ge_one_tenth.mono fun μ hμ ↦
      ferrariCannyMargin_mono_of_le cubeGrasp6 (by norm_num) hμ
  have hq_ge : ferrariCannyMargin cubeGrasp6 (1 / 10) ≤
      qBeta adverseFrictionPrior (9 / 10) id cubeGrasp6 := by
    rw [qBeta_apply]
    calc ferrariCannyMargin cubeGrasp6 (1 / 10)
        = rvLowerCVaR adverseFrictionPrior (9 / 10)
            (fun _ ↦ ferrariCannyMargin cubeGrasp6 (1 / 10)) :=
          (rvLowerCVaR_const adverseFrictionPrior ⟨by norm_num, by norm_num⟩
            (ferrariCannyMargin cubeGrasp6 (1 / 10))).symm
      _ ≤ rvLowerCVaR adverseFrictionPrior (9 / 10) (fun μ ↦ ferrariCannyMargin cubeGrasp6 μ) :=
          rvLowerCVaR_mono_ae ⟨by norm_num, by norm_num⟩ (integrable_const _)
            (integrable_ferrariCannyMargin integrable_id_adverseFrictionPrior cubeGrasp6) hmono_ae
  have hpclosed : IsProbabilisticallyClosed adverseFrictionPrior (9 / 10) id cubeGrasp6 :=
    (isProbabilisticallyClosed_iff _ _ _ _).mpr (hbase_pos.trans_le hq_ge)
  have hprob : (9 / 10 : ℝ) ≤ adverseFrictionPrior.real {μ | IsForceClosed cubeGrasp6 μ} :=
    prob_isForceClosed_ge_of_pos_riskAdjustedMargin ⟨by norm_num, by norm_num⟩
      integrable_id_adverseFrictionPrior adverseFrictionPrior_ae_nonneg hradj
  exact ⟨hreal, hmin, hfc_margin, hradj, hpclosed, hprob⟩

/-- Synthesis certification and risk-adjusted separation under `adverseFrictionPrior`: both
`cubeGrasp6` and `tiltedGrasp4` pass nominal min-weight certification at $\mu_{\mathrm{nom}} =
7 / 10$, yet `riskAdjustedMargin` strictly separates `cubeGrasp6` (`> 0`) from `tiltedGrasp4`
(`< 0`) and `synthSelectBest` selects `cubeGrasp6`. -/
theorem synth_selects_cubeGrasp6_over_tiltedGrasp4 :
    cubeGrasp6 ∈ synthCertifyPool (![cubeGrasp6, tiltedGrasp4] : Fin 2 → HardFingerGrasp 1)
        id (7 / 10) ∧
      tiltedGrasp4 ∈ synthCertifyPool (![cubeGrasp6, tiltedGrasp4] : Fin 2 → HardFingerGrasp 1)
        id (7 / 10) ∧
      riskAdjustedMargin adverseFrictionPrior (9 / 10) id tiltedGrasp4 < 0 ∧
      0 < riskAdjustedMargin adverseFrictionPrior (9 / 10) id cubeGrasp6 ∧
      riskAdjustedMargin adverseFrictionPrior (9 / 10) id tiltedGrasp4 <
        riskAdjustedMargin adverseFrictionPrior (9 / 10) id cubeGrasp6 ∧
      synthSelectBest adverseFrictionPrior (9 / 10) id
        (![cubeGrasp6, tiltedGrasp4] : Fin 2 → HardFingerGrasp 1) id (7 / 10) =
        some cubeGrasp6 := by
  let seeds : Fin 2 → HardFingerGrasp 1 := ![cubeGrasp6, tiltedGrasp4]
  have hcube := cubeGrasp6_joint_robustness_certificate
  have htilted := tiltedGrasp4_nominal_closed_adverse_failed
  have hsep : riskAdjustedMargin adverseFrictionPrior (9 / 10) id tiltedGrasp4 <
      riskAdjustedMargin adverseFrictionPrior (9 / 10) id cubeGrasp6 :=
    htilted.2.1.trans hcube.2.2.2.1
  have hcube_mem : cubeGrasp6 ∈ synthCertifyPool seeds id (7 / 10) :=
    mem_synthCertifyPool.mpr ⟨⟨0, rfl⟩, hcube.2.1⟩
  have htilted_mem : tiltedGrasp4 ∈ synthCertifyPool seeds id (7 / 10) :=
    mem_synthCertifyPool.mpr ⟨⟨1, rfl⟩, htilted.2.2.2⟩
  have hbest : synthSelectBest adverseFrictionPrior (9 / 10) id seeds id (7 / 10) =
      some cubeGrasp6 := by
    obtain ⟨gStar, hgStar_eq, hgStar_mem, _, hgStar_max⟩ :=
      synthSelectBest_spec_of_nonempty adverseFrictionPrior (9 / 10) id seeds id (7 / 10)
        ⟨cubeGrasp6, hcube_mem⟩
    obtain ⟨⟨s, hs⟩, _⟩ := mem_synthCertifyPool.mp hgStar_mem
    fin_cases s
    · rw [hgStar_eq, ← hs]
      rfl
    · have hmax := hgStar_max cubeGrasp6 hcube_mem
      change riskAdjustedMargin adverseFrictionPrior (9 / 10) id cubeGrasp6 ≤
        riskAdjustedMargin adverseFrictionPrior (9 / 10) id gStar at hmax
      simp only [Fin.reduceFinMk, Fin.isValue, id_eq, seeds, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hs
      rw [← hs] at hmax
      exact absurd hmax hsep.not_ge
  exact ⟨hcube_mem, htilted_mem, htilted.2.1, hcube.2.2.2.1, hsep, hbest⟩

end Papers.arxiv_2607_25049

end
