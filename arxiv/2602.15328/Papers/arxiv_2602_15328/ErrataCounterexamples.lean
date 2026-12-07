module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_15328.NetworkWitnesses
public import Papers.arxiv_2602_15328.NonstationaryCovariance

import Papers.arxiv_2602_15328.GaussianConvolution

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

Constructs explicit counterexamples on planar `LinearNetwork`s in `ℝ²` satisfying all standing and
local hypotheses of the source paper (`a, b > 0`, `η > 0`, probability mixing measures on `(0, ∞)`,
and almost-surely positive density `0 < g(Z)` so that zero totalization defaults enter).

## Main declarations

* `segmentLeftVertex`, `segmentLeftEndpoint`, `segmentRightEndpoint`, `unitSegmentNet`,
  `fourSegmentNet`, `segmentEndpoints_ne`, `resistanceMetric_segmentEndpoints`.
* `printedExampleErfcOffDiag`, `printedExampleErfcOffDiag_segmentFour_eq_two_mul`,
  `counterexample_example_erfc_missing_resistanceMetric`.
* `printedExampleHypergOffDiag`, `printedExampleHypergOffDiag_segmentFour_eval`,
  `counterexample_example_hyperg_missing_resistanceMetric`,
  `counterexample_example_hyperg_outside_unit_disk`.
* `unifZeroOneDensity`, `UnifStochSpace`, `unifStochMeasure`, `UnifStochCodomain`,
  `unifStochIngredients`, `iIndepFun_unifStochIngredients`, `unifStochField`,
  `memLp_unifStochField`, `integral_unifStochField`, `covariance_unifStochField_lt`,
  `counterexample_proposition_stochastic_omitted_support`.

## Source correspondence

Section 3.1 (`\label{erfc}`, lines 378–402), Section 4.1
(`\label{prop:stochastic}`, `\eqref{stochastic}`, lines 472–480), and Appendix B (`\label{app2}`,
`\eqref{eq3}`, lines 724–735) of Alfredo Alegría, *Non-Stationary Covariance Functions for Spatial
Data on Linear Networks* (`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

Verifies on genuine planar `LinearNetwork` carriers the three statement discrepancies documented in
`README.md#formalization-notes`: the omitted `d_R(s, t)` factor inside the leading square root
of `\label{erfc}` and `\label{hyperg}`, analytic continuation of `₂F₁(1, 1/2; 3/2; z)` to `z ≤ -1`
in `\label{hyperg}`, and the omitted full-support hypothesis `∀ᵐ z, 0 < g z` in
`\label{prop:stochastic}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_15328

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped ENNReal NNReal Topology

/-! ### 1. Segment Network Endpoint API -/

/-- Left vertex `(0, 0)` of `LinearNetwork.segmentNetwork len hlen`. -/
abbrev segmentLeftVertex (len : ℝ) (hlen : 0 < len) :
    (LinearNetwork.segmentNetwork len hlen).vertices :=
  ⟨LinearNetwork.pt2 0 0, by simp [LinearNetwork.segmentNetwork_vertices]⟩

/-- Left endpoint `(0, 0)` in `(LinearNetwork.segmentNetwork len hlen).Point`. -/
abbrev segmentLeftEndpoint (len : ℝ) (hlen : 0 < len) :
    (LinearNetwork.segmentNetwork len hlen).Point :=
  (LinearNetwork.segmentNetwork len hlen).vertex (segmentLeftVertex len hlen)

/-- Right endpoint `(len, 0)` in `(LinearNetwork.segmentNetwork len hlen).Point`. -/
abbrev segmentRightEndpoint (len : ℝ) (hlen : 0 < len) :
    (LinearNetwork.segmentNetwork len hlen).Point :=
  (LinearNetwork.segmentNetwork len hlen).vertex
    ⟨LinearNetwork.pt2 len 0, by simp [LinearNetwork.segmentNetwork_vertices]⟩

/-- Unit planar segment network joining `(0, 0)` and `(1, 0)` in `ℝ²`. -/
abbrev unitSegmentNet : LinearNetwork := LinearNetwork.segmentNetwork 1 one_pos

/-- Length-`4` planar segment network joining `(0, 0)` and `(4, 0)` in `ℝ²`. -/
abbrev fourSegmentNet : LinearNetwork := LinearNetwork.segmentNetwork 4 (by norm_num)

/-- Distinctness of the left and right endpoints of `LinearNetwork.segmentNetwork len hlen`. -/
theorem segmentEndpoints_ne {len : ℝ} (hlen : 0 < len) :
    segmentLeftEndpoint len hlen ≠ segmentRightEndpoint len hlen := fun h ↦
  hlen.ne (LinearNetwork.pt2_inj.mp (congrArg Subtype.val h)).1

/-- On `LinearNetwork.segmentNetwork len hlen`, the endpoint resistance distance equals `len`. -/
theorem resistanceMetric_segmentEndpoints {len : ℝ} (hlen : 0 < len) :
    (LinearNetwork.segmentNetwork len hlen).resistanceMetric
      (segmentLeftEndpoint len hlen) (segmentRightEndpoint len hlen) = len :=
  (LinearNetwork.resistanceMetric_vertex _ _ _).trans
    (LinearNetwork.segmentNetwork_effectiveResistance hlen)

/-! ### 2. Complementary-Error-Function Prefactor Counterexample -/

/-- Off-diagonal complementary-error-function expression omitting `L.resistanceMetric s t` inside
the leading square root `√(π b(s) b(t) / η)`. -/
def printedExampleErfcOffDiag (L : LinearNetwork) (a b : L.Point → ℝ) (η : ℝ) (s t : L.Point) : ℝ :=
  Real.sqrt (Real.pi * b s * b t / η) * Real.exp (scaleAvg a s t / (η * L.resistanceMetric s t)) *
    TauCeti.Real.erfc (Real.sqrt (scaleAvg a s t / (η * L.resistanceMetric s t)))

/-- Definitional expansion of `printedExampleErfcOffDiag`. -/
theorem printedExampleErfcOffDiag_def (L : LinearNetwork) (a b : L.Point → ℝ) (η : ℝ)
    (s t : L.Point) :
    printedExampleErfcOffDiag L a b η s t = Real.sqrt (Real.pi * b s * b t / η) *
      Real.exp (scaleAvg a s t / (η * L.resistanceMetric s t)) *
      TauCeti.Real.erfc (Real.sqrt (scaleAvg a s t / (η * L.resistanceMetric s t))) := by rfl

/-- On `fourSegmentNet` (`d_R(s, t) = 4`) with `a = 1`, `b = 1`, `η = 1`, the `expMixingMeasure 1`
kernel at the endpoints is positive and `printedExampleErfcOffDiag` equals twice the kernel. -/
theorem printedExampleErfcOffDiag_segmentFour_eq_two_mul :
    let s := segmentLeftEndpoint 4 (by norm_num); let t := segmentRightEndpoint 4 (by norm_num)
    0 < nonstationaryKernel fourSegmentNet (fun _ ↦ 1) (fun _ ↦ 1) (expMixingMeasure 1) s t ∧
      printedExampleErfcOffDiag fourSegmentNet (fun _ ↦ 1) (fun _ ↦ 1) 1 s t =
        2 * nonstationaryKernel fourSegmentNet
          (fun _ ↦ 1) (fun _ ↦ 1) (expMixingMeasure 1) s t := by
  intro s t; rw [printedExampleErfcOffDiag_def, nonstationaryKernel_expMixingMeasure_of_ne _
    one_pos one_pos one_pos zero_le_one zero_le_one (segmentEndpoints_ne (by norm_num)),
    resistanceMetric_segmentEndpoints (by norm_num), scaleAvg_const]
  refine ⟨by have := TauCeti.Real.erfc_pos (Real.sqrt ((1 : ℝ) / (1 * 4))); positivity, ?_⟩
  have hsqrt : Real.sqrt (Real.pi * 1 * 1 / 1) = 2 * Real.sqrt (Real.pi * 1 * 1 / (1 * 4)) := by
    rw [show Real.pi * 1 * 1 / (1 * (4 : ℝ)) = Real.pi / 2 ^ 2 by ring,
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq zero_le_two,
      show Real.pi * 1 * 1 / (1 : ℝ) = Real.pi by ring]; ring
  rw [hsqrt]; ring

/-- Disproof of equality between `nonstationaryKernel` under `expMixingMeasure 1` and
`printedExampleErfcOffDiag` on `fourSegmentNet` with `a = 1`, `b = 1`, `η = 1`. -/
theorem counterexample_example_erfc_missing_resistanceMetric :
    nonstationaryKernel fourSegmentNet (fun _ ↦ 1) (fun _ ↦ 1) (expMixingMeasure 1)
      (segmentLeftEndpoint 4 (by norm_num)) (segmentRightEndpoint 4 (by norm_num)) ≠
    printedExampleErfcOffDiag fourSegmentNet (fun _ ↦ 1) (fun _ ↦ 1) 1
      (segmentLeftEndpoint 4 (by norm_num)) (segmentRightEndpoint 4 (by norm_num)) := by
  obtain ⟨hpos, heq⟩ := printedExampleErfcOffDiag_segmentFour_eq_two_mul; rw [heq]; linarith

/-! ### 3. Beta-Prime Hypergeometric Prefactor and Analytic-Continuation Counterexamples -/

/-- Off-diagonal Gauss-hypergeometric expression omitting `L.resistanceMetric s t` inside the
leading square root `√(b(s) b(t) / η)`. -/
def printedExampleHypergOffDiag (L : LinearNetwork) (a b : L.Point → ℝ) (η : ℝ)
    (s t : L.Point) : ℝ :=
  (2 / Real.pi) * Real.sqrt (b s * b t / η) *
    ordinaryHypergeometric (1 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ)
      (1 - scaleAvg a s t / (η * L.resistanceMetric s t))

/-- Definitional expansion of `printedExampleHypergOffDiag`. -/
theorem printedExampleHypergOffDiag_def (L : LinearNetwork) (a b : L.Point → ℝ) (η : ℝ)
    (s t : L.Point) :
    printedExampleHypergOffDiag L a b η s t = (2 / Real.pi) * Real.sqrt (b s * b t / η) *
      ordinaryHypergeometric (1 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ)
        (1 - scaleAvg a s t / (η * L.resistanceMetric s t)) := by rfl

/-- On `fourSegmentNet` (`d_R(s, t) = 4`) with `a = 4`, `b = 1`, `η = 1` (hypergeometric argument
`z = 0 ∈ (-1, 1)`), `nonstationaryKernel` under `betaPrimeMixingMeasure 1` equals `1 / π` whereas
`printedExampleHypergOffDiag` equals `2 / π`. -/
theorem printedExampleHypergOffDiag_segmentFour_eval :
    let s := segmentLeftEndpoint 4 (by norm_num); let t := segmentRightEndpoint 4 (by norm_num)
    nonstationaryKernel fourSegmentNet (fun _ ↦ 4) (fun _ ↦ 1) (betaPrimeMixingMeasure 1) s t =
      1 / Real.pi ∧
    printedExampleHypergOffDiag fourSegmentNet (fun _ ↦ 4) (fun _ ↦ 1) 1 s t = 2 / Real.pi := by
  intro s t; refine ⟨?_, ?_⟩
  · rw [nonstationaryKernel_betaPrimeMixingMeasure_of_ne _ one_pos (by norm_num) (by norm_num)
      zero_le_one zero_le_one (segmentEndpoints_ne (by norm_num)),
      resistanceMetric_segmentEndpoints (by norm_num), scaleAvg_const,
      show (1 : ℝ) - 4 / (1 * 4) = 0 by norm_num, hypergHalfAnalytic_zero,
      show (1 : ℝ) * 1 / (1 * 4) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  · rw [printedExampleHypergOffDiag_def, resistanceMetric_segmentEndpoints (by norm_num),
      scaleAvg_const, show (1 : ℝ) - 4 / (1 * 4) = 0 by norm_num, ordinaryHypergeometric_zero,
      show (1 : ℝ) * 1 / 1 = 1 by norm_num, Real.sqrt_one]; ring

/-- Disproof of equality between `nonstationaryKernel` under `betaPrimeMixingMeasure 1` and
`printedExampleHypergOffDiag` on `fourSegmentNet` with `a = 4`, `b = 1`, `η = 1`. -/
theorem counterexample_example_hyperg_missing_resistanceMetric :
    nonstationaryKernel fourSegmentNet (fun _ ↦ 4) (fun _ ↦ 1) (betaPrimeMixingMeasure 1)
      (segmentLeftEndpoint 4 (by norm_num)) (segmentRightEndpoint 4 (by norm_num)) ≠
    printedExampleHypergOffDiag fourSegmentNet (fun _ ↦ 4) (fun _ ↦ 1) 1
      (segmentLeftEndpoint 4 (by norm_num)) (segmentRightEndpoint 4 (by norm_num)) := by
  obtain ⟨h1, h2⟩ := printedExampleHypergOffDiag_segmentFour_eval
  rw [h1, h2]; intro h; have hmul := congrArg (· * Real.pi) h
  field_simp [Real.pi_ne_zero] at hmul; norm_num at hmul

private lemma not_summable_hyperg_series_neg_two :
    ¬ Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (1 : ℝ) (1 / 2) (3 / 2) n * (-2 : ℝ) ^ n) := by
  have hcoeff : ∀ n : ℕ,
      ordinaryHypergeometricCoefficient (1 : ℝ) (1 / 2) (3 / 2) n = 1 / (2 * (n : ℝ) + 1) := by
    intro n
    have h1 : ∀ m : ℕ, (ascPochhammer ℝ m).eval 1 = (m.factorial : ℝ) ∧
        (2 * (m : ℝ) + 1) * (ascPochhammer ℝ m).eval (1 / 2) = (ascPochhammer ℝ m).eval (3 / 2) ∧
        0 < (ascPochhammer ℝ m).eval (3 / 2) := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        refine ⟨by rw [ascPochhammer_succ_eval, ih.1, Nat.factorial_succ]; push_cast; ring,
          by rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← ih.2.1]; push_cast; ring, ?_⟩
        rw [ascPochhammer_succ_eval]
        exact mul_pos ih.2.2 (add_pos_of_pos_of_nonneg (by norm_num) (Nat.cast_nonneg k))
    dsimp only [ordinaryHypergeometricCoefficient]
    rw [(h1 n).1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
    field_simp [(h1 n).2.2.ne', (by positivity : (2 * (n : ℝ) + 1) ≠ 0)]; linarith [(h1 n).2.1]
  have hbound : ∀ n : ℕ, 2 * (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hk : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ one_le_two (by omega)
      rw [pow_one] at hk; push_cast; rw [pow_succ]; linarith
  intro hsum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (1 / 2) one_half_pos
  have hlt := hN N le_rfl
  rw [Real.dist_0_eq_abs, hcoeff, abs_mul, abs_pow, abs_neg,
    abs_of_pos (by positivity : 0 < 1 / (2 * (N : ℝ) + 1)), abs_of_pos two_pos,
    one_div_mul_eq_div] at hlt
  have h1 : (2 : ℝ) ^ (N + 1) < 2 * (N : ℝ) + 1 := by
    have h2 := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1) two_pos).mp hlt
    rw [pow_succ]; linarith
  linarith [hbound N]

/-- On `unitSegmentNet` with `a = 3`, `b = 1`, `η = 1`, the endpoint hypergeometric argument
`z = 1 - α(s, t) / (η d_R(s, t)) = -2` satisfies `¬ |z| < 1` and the Gauss power series diverges,
whereas `nonstationaryKernel` under `betaPrimeMixingMeasure 1` is strictly positive. -/
theorem counterexample_example_hyperg_outside_unit_disk :
    let s := segmentLeftEndpoint 1 one_pos; let t := segmentRightEndpoint 1 one_pos
    let z := 1 - scaleAvg (fun _ : unitSegmentNet.Point ↦ (3 : ℝ)) s t /
      (1 * unitSegmentNet.resistanceMetric s t)
    s ≠ t ∧ z = -2 ∧ ¬ |z| < 1 ∧
      ¬ Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (1 : ℝ) (1 / 2) (3 / 2) n * z ^ n) ∧
      nonstationaryKernel unitSegmentNet (fun _ ↦ 3) (fun _ ↦ 1) (betaPrimeMixingMeasure 1) s t =
        (2 / Real.pi) * hypergHalfAnalytic (-2) ∧
      0 < nonstationaryKernel unitSegmentNet (fun _ ↦ 3) (fun _ ↦ 1)
        (betaPrimeMixingMeasure 1) s t := by
  intro s t z; have hst : s ≠ t := segmentEndpoints_ne one_pos
  have hz : z = -2 := by
    dsimp [z, s, t]; rw [resistanceMetric_segmentEndpoints one_pos, scaleAvg_const]; norm_num
  have hker : nonstationaryKernel unitSegmentNet (fun _ ↦ 3) (fun _ ↦ 1)
      (betaPrimeMixingMeasure 1) s t = (2 / Real.pi) * hypergHalfAnalytic (-2) := by
    rw [nonstationaryKernel_betaPrimeMixingMeasure_of_ne unitSegmentNet one_pos (by norm_num)
      (by norm_num) zero_le_one zero_le_one hst,
      show 1 - scaleAvg (fun _ : unitSegmentNet.Point ↦ (3 : ℝ)) s t /
        (1 * unitSegmentNet.resistanceMetric s t) = z from rfl, hz]
    dsimp [s, t]; rw [resistanceMetric_segmentEndpoints one_pos]; norm_num
  refine ⟨hst, hz, by rw [hz]; norm_num, hz ▸ not_summable_hyperg_series_neg_two, hker, ?_⟩
  rw [hker]; exact mul_pos (div_pos two_pos Real.pi_pos) (hypergHalfAnalytic_pos (by norm_num))

/-! ### 4. Stochastic Representation Support-Condition Counterexample -/

/-- Probability density function `1_{(0, 1)}` of the continuous uniform distribution on `(0, 1)`. -/
def unifZeroOneDensity : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1)

/-- Definitional expansion of `unifZeroOneDensity`. -/
theorem unifZeroOneDensity_def :
    unifZeroOneDensity = (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) := by rfl

private lemma withDensity_unifZeroOneDensity :
    volume.withDensity (fun z ↦ ENNReal.ofReal (unifZeroOneDensity z)) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [show (fun z : ℝ ↦ ENNReal.ofReal (unifZeroOneDensity z)) =
      (Set.Ioo (0 : ℝ) 1).indicator 1 from funext fun z ↦ by
      rw [unifZeroOneDensity_def]; by_cases hz : z ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hz],
    withDensity_indicator measurableSet_Ioo, withDensity_one]

private lemma isProb_withDensity_unifZeroOneDensity :
    IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (unifZeroOneDensity z))) := by
  refine ⟨?_⟩; rw [withDensity_unifZeroOneDensity, Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

/-- Product sample space `ℝ × (0, ∞) × ℝ × AuxSpace unitSegmentNet` carrying independent random
ingredients `(Z, W, ε, A)`. -/
abbrev UnifStochSpace : Type := ℝ × Set.Ioi (0 : ℝ) × ℝ × AuxSpace unitSegmentNet

/-- Product probability measure on `UnifStochSpace` with marginals `Uniform(0, 1)`,
`diracMixingMeasure 1`, `gaussianReal 0 1`, and `auxMeasure unitSegmentNet vStar`. -/
def unifStochMeasure : Measure UnifStochSpace :=
  (volume.withDensity (fun z ↦ ENNReal.ofReal (unifZeroOneDensity z))).prod
    ((diracMixingMeasure 1 one_pos).prod ((gaussianReal 0 1).prod
      (auxMeasure unitSegmentNet (segmentLeftVertex 1 one_pos))))

/-- Definitional expansion of `unifStochMeasure`. -/
theorem unifStochMeasure_def :
    unifStochMeasure = (volume.withDensity (fun z ↦ ENNReal.ofReal (unifZeroOneDensity z))).prod
      ((diracMixingMeasure 1 one_pos).prod ((gaussianReal 0 1).prod
        (auxMeasure unitSegmentNet (segmentLeftVertex 1 one_pos)))) := by rfl

/-- Probability-measure instance on `unifStochMeasure`. -/
scoped instance instIsProbabilityMeasureUnifStochMeasure :
    IsProbabilityMeasure unifStochMeasure := by
  let _ := isProb_withDensity_unifZeroOneDensity; rw [unifStochMeasure_def]; infer_instance

/-- First coordinate projection `Z(ω) = ω.1` on `UnifStochSpace`. -/
abbrev unifStochZ (ω : UnifStochSpace) : ℝ := ω.1
/-- Second coordinate projection `W(ω) = ω.2.1` on `UnifStochSpace`. -/
abbrev unifStochW (ω : UnifStochSpace) : Set.Ioi (0 : ℝ) := ω.2.1
/-- Third coordinate projection `ε(ω) = ω.2.2.1` on `UnifStochSpace`. -/
abbrev unifStochEps (ω : UnifStochSpace) : ℝ := ω.2.2.1
/-- Fourth coordinate projection `α(ω) = ω.2.2.2` on `UnifStochSpace`. -/
abbrev unifStochAux (ω : UnifStochSpace) : AuxSpace unitSegmentNet := ω.2.2.2

private lemma map_snd_unifStochMeasure :
    unifStochMeasure.map Prod.snd = (diracMixingMeasure 1 one_pos).prod ((gaussianReal 0 1).prod
      (auxMeasure unitSegmentNet (segmentLeftVertex 1 one_pos))) ∧
    unifStochMeasure.map (Prod.snd ∘ Prod.snd) = (gaussianReal 0 1).prod
      (auxMeasure unitSegmentNet (segmentLeftVertex 1 one_pos)) := by
  let _ := isProb_withDensity_unifZeroOneDensity
  have h1 : unifStochMeasure.map Prod.snd = (diracMixingMeasure 1 one_pos).prod
      ((gaussianReal 0 1).prod (auxMeasure unitSegmentNet (segmentLeftVertex 1 one_pos))) := by
    rw [unifStochMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  exact ⟨h1, by rw [← Measure.map_map measurable_snd measurable_snd, h1, Measure.map_snd_prod,
    measure_univ, one_smul]⟩

/-- Under `unifStochMeasure`, `unifStochZ` has law `volume.withDensity (ofReal ∘ g)`. -/
theorem hasLaw_unifStochZ :
    HasLaw unifStochZ (volume.withDensity (fun z ↦ ENNReal.ofReal (unifZeroOneDensity z)))
      unifStochMeasure :=
  ⟨measurable_fst.aemeasurable, by
    rw [unifStochMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩

/-- Almost surely under `unifStochMeasure`, `unifZeroOneDensity (unifStochZ ω) = 1`. -/
theorem ae_unifZeroOneDensity_unifStochZ :
    ∀ᵐ ω ∂unifStochMeasure, unifZeroOneDensity (unifStochZ ω) = 1 := by
  have hm : MeasurePreserving unifStochZ unifStochMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨measurable_fst, by rw [hasLaw_unifStochZ.map_eq, withDensity_unifZeroOneDensity]⟩
  have hae : ∀ᵐ z : ℝ ∂volume.restrict (Set.Ioo (0 : ℝ) 1), unifZeroOneDensity z = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [unifZeroOneDensity_def, Set.indicator_of_mem hz]
  exact hm.quasiMeasurePreserving.ae hae

/-- Under `unifStochMeasure`, `unifStochW` has law `diracMixingMeasure 1 one_pos`. -/
theorem hasLaw_unifStochW : HasLaw unifStochW (diracMixingMeasure 1 one_pos) unifStochMeasure :=
  ⟨(measurable_fst.comp measurable_snd).aemeasurable, by
    rw [show unifStochW = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, map_snd_unifStochMeasure.1,
      Measure.map_fst_prod, measure_univ, one_smul]⟩

/-- Under `unifStochMeasure`, `unifStochEps` has standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_unifStochEps : HasLaw unifStochEps (gaussianReal 0 1) unifStochMeasure :=
  ⟨(by fun_prop : Measurable unifStochEps).aemeasurable, by
    rw [show unifStochEps = Prod.fst ∘ (Prod.snd ∘ Prod.snd) from rfl,
      ← Measure.map_map measurable_fst (by fun_prop), map_snd_unifStochMeasure.2,
      Measure.map_fst_prod, measure_univ, one_smul]⟩

/-- Under `unifStochMeasure`, `unifStochAux` has law `auxMeasure unitSegmentNet vStar`. -/
theorem hasLaw_unifStochAux :
    HasLaw unifStochAux (auxMeasure unitSegmentNet (segmentLeftVertex 1 one_pos))
      unifStochMeasure :=
  ⟨(by fun_prop : Measurable unifStochAux).aemeasurable, by
    rw [show unifStochAux = Prod.snd ∘ (Prod.snd ∘ Prod.snd) from rfl,
      ← Measure.map_map measurable_snd (by fun_prop), map_snd_unifStochMeasure.2,
      Measure.map_snd_prod, measure_univ, one_smul]⟩

private lemma memLp_unifStochEps : MemLp unifStochEps 2 unifStochMeasure := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  rw [← hasLaw_unifStochEps.map_eq] at h
  exact (memLp_map_measure_iff h.aestronglyMeasurable hasLaw_unifStochEps.aemeasurable).mp h

/-- Codomain family `(ℝ, (0, ∞), ℝ, AuxSpace unitSegmentNet)` of `(Z, W, ε, A)` on `Fin 4`. -/
abbrev UnifStochCodomain : Fin 4 → Type
  | ⟨0, _⟩ => ℝ | ⟨1, _⟩ => Set.Ioi (0 : ℝ) | ⟨2, _⟩ => ℝ | ⟨3, _⟩ => AuxSpace unitSegmentNet

/-- Canonical measurable-space structure on `UnifStochCodomain i`. -/
scoped instance instMeasurableSpaceUnifStochCodomain :
    ∀ i : Fin 4, MeasurableSpace (UnifStochCodomain i)
  | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance | ⟨3, _⟩ => inferInstance

/-- Indexed family `(unifStochZ, unifStochW, unifStochEps, unifStochAux)` on `UnifStochSpace`. -/
abbrev unifStochIngredients (i : Fin 4) (ω : UnifStochSpace) : UnifStochCodomain i :=
  match i with
  | ⟨0, _⟩ => unifStochZ ω | ⟨1, _⟩ => unifStochW ω
  | ⟨2, _⟩ => unifStochEps ω | ⟨3, _⟩ => unifStochAux ω

/-- Mutual independence (`ProbabilityTheory.iIndepFun`) of `(Z, W, ε, A)` under
`unifStochMeasure`. -/
theorem iIndepFun_unifStochIngredients :
    ProbabilityTheory.iIndepFun unifStochIngredients unifStochMeasure := by
  have hm : ∀ i : Fin 4, Measurable (unifStochIngredients i) := fun i ↦ by
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩ <;> first | fun_prop | omega
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr hm) (MeasurableSet.univ_pi hs)]
  have hpre : (fun (ω : UnifStochSpace) (i : Fin 4) ↦ unifStochIngredients i ω) ⁻¹'
      Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ (s 2 ×ˢ s 3)) := by
    ext ⟨z, w, e, α⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨hz, hw, he, hα⟩ i ↦ by
      rcases i with ⟨_ | _ | _ | _ | n, hi⟩ <;> first | assumption | omega⟩
  rw [hpre, Fin.prod_univ_four, mul_assoc, mul_assoc]
  change _ = (unifStochMeasure.map unifStochZ) (s 0) * ((unifStochMeasure.map unifStochW) (s 1) *
      ((unifStochMeasure.map unifStochEps) (s 2) * (unifStochMeasure.map unifStochAux) (s 3)))
  rw [hasLaw_unifStochZ.map_eq, hasLaw_unifStochW.map_eq, hasLaw_unifStochEps.map_eq,
    hasLaw_unifStochAux.map_eq, unifStochMeasure_def, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod]

/-- Elementary random field `ε √(b(s) / g(Z)) (π / W)^{1/4} φ(Z; A(s)/√2, max(0, a(s))/(4W))` on
`UnifStochSpace` at `s = segmentLeftEndpoint 1 one_pos` with `a = 1`, `b = 1`. -/
def unifStochField (ω : UnifStochSpace) : ℝ :=
  let s := segmentLeftEndpoint 1 one_pos
  let a : unitSegmentNet.Point → ℝ := fun _ ↦ 1; let b : unitSegmentNet.Point → ℝ := fun _ ↦ 1
  unifStochEps ω * Real.sqrt (b s / unifZeroOneDensity (unifStochZ ω)) *
    (Real.pi / (unifStochW ω).1) ^ (1 / 4 : ℝ) *
    gaussianPDFReal (auxGRF unitSegmentNet s (unifStochAux ω) / Real.sqrt 2)
      (NNReal.mk (max 0 (a s) / (4 * (unifStochW ω).1))
        (div_nonneg (le_max_left 0 (a s)) (mul_nonneg four_pos.le (unifStochW ω).2.le)))
      (unifStochZ ω)

/-- Definitional expansion of `unifStochField`. -/
theorem unifStochField_def (ω : UnifStochSpace) :
    unifStochField ω = unifStochEps ω * Real.sqrt ((1 : ℝ) / unifZeroOneDensity (unifStochZ ω)) *
      (Real.pi / (unifStochW ω).1) ^ (1 / 4 : ℝ) *
      gaussianPDFReal
        (auxGRF unitSegmentNet (segmentLeftEndpoint 1 one_pos) (unifStochAux ω) / Real.sqrt 2)
        (NNReal.mk (max 0 (1 : ℝ) / (4 * (unifStochW ω).1))
          (div_nonneg (le_max_left 0 (1 : ℝ)) (mul_nonneg four_pos.le (unifStochW ω).2.le)))
        (unifStochZ ω) := by rfl

/-- Because `0 < (1 : ℝ)`, `unifStochField` equals the unguarded variance-ratio expression without
`max 0`. -/
theorem unifStochField_eq_printed (ω : UnifStochSpace) :
    unifStochField ω = unifStochEps ω * Real.sqrt ((1 : ℝ) / unifZeroOneDensity (unifStochZ ω)) *
      (Real.pi / (unifStochW ω).1) ^ (1 / 4 : ℝ) *
      gaussianPDFReal
        (auxGRF unitSegmentNet (segmentLeftEndpoint 1 one_pos) (unifStochAux ω) / Real.sqrt 2)
        (NNReal.mk ((1 : ℝ) / (4 * (unifStochW ω).1))
          (div_nonneg zero_le_one (mul_nonneg four_pos.le (unifStochW ω).2.le)))
        (unifStochZ ω) := by
  rw [unifStochField_def]; congr 2; exact NNReal.coe_injective (by simp)

private abbrev vQuarter : ℝ≥0 := NNReal.mk (1 / 4) (by norm_num)

private lemma gaussianPDFReal_vQuarter_le (μ z : ℝ) :
    gaussianPDFReal μ vQuarter z ≤ (Real.sqrt (Real.pi / 2))⁻¹ := by
  rw [gaussianPDFReal_def]
  have hv : (vQuarter : ℝ) = 1 / 4 := rfl
  rw [hv, show (2 : ℝ) * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by norm_num)))

private lemma measurable_unifStochField : Measurable unifStochField := by
  have hw : Measurable (fun ω : UnifStochSpace ↦ (unifStochW ω).1) := by fun_prop
  have hα := (measurable_auxGRF unitSegmentNet (segmentLeftEndpoint 1 one_pos)).comp
    (by fun_prop : Measurable unifStochAux)
  have hgz : Measurable (fun ω : UnifStochSpace ↦ unifZeroOneDensity (unifStochZ ω)) := by
    rw [unifZeroOneDensity_def]
    exact (measurable_const.indicator measurableSet_Ioo).comp measurable_fst
  have h1 : Measurable (fun ω : UnifStochSpace ↦
      unifStochEps ω * Real.sqrt ((1 : ℝ) / unifZeroOneDensity (unifStochZ ω)) *
        (Real.pi / (unifStochW ω).1) ^ (1 / 4 : ℝ)) := by fun_prop
  have hm : Measurable (fun ω : UnifStochSpace ↦
      (auxGRF unitSegmentNet (segmentLeftEndpoint 1 one_pos) (unifStochAux ω) / Real.sqrt 2,
        (NNReal.mk (max 0 (1 : ℝ) / (4 * (unifStochW ω).1))
          (div_nonneg (le_max_left 0 (1 : ℝ)) (mul_nonneg four_pos.le (unifStochW ω).2.le)),
            unifStochZ ω))) :=
    (hα.div_const _).prodMk ((Measurable.subtype_mk
      (measurable_const.div (measurable_const.mul hw))).prodMk measurable_fst)
  rw [funext unifStochField_def]
  exact Measurable.mul h1 (measurable_uncurry_gaussianPDFReal.comp hm)

private lemma ae_unifStochW_eq_one : ∀ᵐ ω ∂unifStochMeasure, unifStochW ω = ⟨1, one_pos⟩ := by
  have hm : MeasurePreserving unifStochW unifStochMeasure
      (Measure.dirac (⟨1, one_pos⟩ : Set.Ioi (0 : ℝ))) :=
    ⟨by fun_prop, by rw [hasLaw_unifStochW.map_eq, diracMixingMeasure_def]⟩
  refine hm.quasiMeasurePreserving.ae (p := fun w : Set.Ioi (0 : ℝ) ↦ w = ⟨1, one_pos⟩)
    (ae_iff.mpr ?_)
  change (Measure.dirac (⟨1, one_pos⟩ : Set.Ioi (0 : ℝ)))
    ({(⟨1, one_pos⟩ : Set.Ioi (0 : ℝ))}ᶜ) = 0
  rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  simp

private lemma ae_unifStochField_eq : ∀ᵐ ω ∂unifStochMeasure, unifStochField ω =
    unifStochEps ω * Real.pi ^ (1 / 4 : ℝ) * gaussianPDFReal
      (auxGRF unitSegmentNet (segmentLeftEndpoint 1 one_pos) (unifStochAux ω) / Real.sqrt 2)
      vQuarter (unifStochZ ω) := by
  filter_upwards [ae_unifZeroOneDensity_unifStochZ, ae_unifStochW_eq_one] with ω hgz hw
  have hv : NNReal.mk ((1 : ℝ) / (4 * (unifStochW ω).1))
      (div_nonneg zero_le_one (mul_nonneg four_pos.le (unifStochW ω).2.le)) = vQuarter :=
    NNReal.coe_injective (by change (1 : ℝ) / (4 * (unifStochW ω).1) = 1 / 4; rw [hw]; norm_num)
  have hpi4 : (Real.pi / (⟨1, one_pos⟩ : Set.Ioi (0 : ℝ)).1) ^ (1 / 4 : ℝ) =
      Real.pi ^ (1 / 4 : ℝ) := by simp
  rw [unifStochField_eq_printed, hgz, hv, hw, hpi4, div_one, Real.sqrt_one, mul_one]

/-- `unifStochField` is square-integrable (`MemLp · 2`) under `unifStochMeasure`. -/
theorem memLp_unifStochField : MemLp unifStochField 2 unifStochMeasure := by
  refine (memLp_unifStochEps.norm.const_mul
      (Real.pi ^ (1 / 4 : ℝ) * (Real.sqrt (Real.pi / 2))⁻¹)).mono'
    measurable_unifStochField.aestronglyMeasurable ?_
  filter_upwards [ae_unifStochField_eq] with ω hω
  have hpdf := gaussianPDFReal_vQuarter_le
    (auxGRF unitSegmentNet (segmentLeftEndpoint 1 one_pos) (unifStochAux ω) / Real.sqrt 2)
    (unifStochZ ω)
  have hnn := gaussianPDFReal_nonneg
    (auxGRF unitSegmentNet (segmentLeftEndpoint 1 one_pos) (unifStochAux ω) / Real.sqrt 2)
    vQuarter (unifStochZ ω)
  rw [hω, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _), abs_of_nonneg hnn]
  have hprod := mul_le_mul_of_nonneg_left hpdf (Real.rpow_nonneg Real.pi_pos.le (1 / 4 : ℝ))
  nlinarith [abs_nonneg (unifStochEps ω)]

/-- `unifStochField` has expectation `0` under `unifStochMeasure`. -/
theorem integral_unifStochField : ∫ ω, unifStochField ω ∂unifStochMeasure = 0 := by
  rw [integral_congr_ae ae_unifStochField_eq, unifStochMeasure_def,
    integral_prod _ ((memLp_unifStochField.integrable one_le_two).congr ae_unifStochField_eq)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_); dsimp only [Pi.zero_apply]
  let g : AuxSpace unitSegmentNet → ℝ := fun α ↦ Real.pi ^ (1 / 4 : ℝ) *
    gaussianPDFReal (auxGRF unitSegmentNet (segmentLeftEndpoint 1 one_pos) α / Real.sqrt 2)
      vQuarter z
  let fEA : ℝ × AuxSpace unitSegmentNet → ℝ := fun r ↦ (fun e : ℝ ↦ e) r.1 * g r.2
  have h1 : (fun q : Set.Ioi (0 : ℝ) × ℝ × AuxSpace unitSegmentNet ↦
      q.2.1 * Real.pi ^ (1 / 4 : ℝ) *
        gaussianPDFReal (auxGRF unitSegmentNet (segmentLeftEndpoint 1 one_pos) q.2.2 / Real.sqrt 2)
          vQuarter z) = fun q ↦ (fun _ : Set.Ioi (0 : ℝ) ↦ (1 : ℝ)) q.1 * fEA q.2 :=
    funext fun _ ↦ by dsimp only [fEA, g]; ring
  rw [h1, integral_prod_mul (fun _ : Set.Ioi (0 : ℝ) ↦ (1 : ℝ)) fEA,
    integral_prod_mul (fun e : ℝ ↦ e) g, integral_id_gaussianReal, zero_mul, mul_zero]

/-- On `UnifStochSpace`, `cov[unifStochField, unifStochField]` is strictly smaller than the diagonal
kernel value `nonstationaryKernel unitSegmentNet 1 1 (diracMixingMeasure 1) s s = 1`. -/
theorem covariance_unifStochField_lt :
    cov[unifStochField, unifStochField; unifStochMeasure] <
      nonstationaryKernel unitSegmentNet (fun _ ↦ 1) (fun _ ↦ 1) (diracMixingMeasure 1 one_pos)
        (segmentLeftEndpoint 1 one_pos) (segmentLeftEndpoint 1 one_pos) := by
  let vStar := segmentLeftVertex 1 one_pos; let s := segmentLeftEndpoint 1 one_pos
  let _ := isProb_withDensity_unifZeroOneDensity
  let φ : AuxSpace unitSegmentNet → ℝ → ℝ := fun α z ↦
    gaussianPDFReal (auxGRF unitSegmentNet s α / Real.sqrt 2) vQuarter z
  have hm_φ : Measurable (fun p : ℝ × AuxSpace unitSegmentNet ↦ (φ p.2 p.1) ^ 2) :=
    (measurable_uncurry_gaussianPDFReal.comp
      ((((measurable_auxGRF unitSegmentNet s).comp measurable_snd).div_const _).prodMk
        (measurable_const.prodMk measurable_fst))).pow_const 2
  have hφ_le : ∀ α z, (φ α z) ^ 2 ≤ ((Real.sqrt (Real.pi / 2))⁻¹) ^ 2 := fun α z ↦
    pow_le_pow_left₀ (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_vQuarter_le _ _) 2
  have hint_zα : Integrable (fun p : ℝ × AuxSpace unitSegmentNet ↦ (φ p.2 p.1) ^ 2)
      ((volume.withDensity (fun z ↦ ENNReal.ofReal (unifZeroOneDensity z))).prod
        (auxMeasure unitSegmentNet vStar)) :=
    (integrable_const _).mono' hm_φ.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hφ_le p.2 p.1)
  have hae : ∀ᵐ ω ∂unifStochMeasure, unifStochField ω ^ 2 =
      unifStochEps ω ^ 2 * Real.sqrt Real.pi * (φ (unifStochAux ω) (unifStochZ ω)) ^ 2 := by
    have hpi_sq : (Real.pi ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Real.pi := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    filter_upwards [ae_unifStochField_eq] with ω hω
    rw [hω, mul_pow, mul_pow, hpi_sq]
  have he_sq : ∫ e : ℝ, e ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hvar
    simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hvar
  have hcov : cov[unifStochField, unifStochField; unifStochMeasure] = Real.sqrt Real.pi *
      ∫ α, (∫ z in Set.Ioo (0 : ℝ) 1, (φ α z) ^ 2) ∂auxMeasure unitSegmentNet vStar := by
    rw [covariance_self measurable_unifStochField.aemeasurable,
      variance_eq_integral measurable_unifStochField.aemeasurable]
    simp_rw [integral_unifStochField, sub_zero]
    rw [integral_congr_ae hae, unifStochMeasure_def,
      integral_prod _ (memLp_unifStochField.integrable_sq.congr hae)]
    have hstep_z : ∀ z : ℝ,
        ∫ q, (q.2.1 ^ 2 * Real.sqrt Real.pi * (φ q.2.2 z) ^ 2)
          ∂((diracMixingMeasure 1 one_pos).prod ((gaussianReal 0 1).prod
            (auxMeasure unitSegmentNet vStar))) =
        Real.sqrt Real.pi * ∫ α, (φ α z) ^ 2 ∂auxMeasure unitSegmentNet vStar := fun z ↦ by
      let fEA : ℝ × AuxSpace unitSegmentNet → ℝ := fun r ↦
        r.1 ^ 2 * (Real.sqrt Real.pi * φ r.2 z ^ 2)
      have h1 : (fun q : Set.Ioi (0 : ℝ) × ℝ × AuxSpace unitSegmentNet ↦
          q.2.1 ^ 2 * Real.sqrt Real.pi * (φ q.2.2 z) ^ 2) =
          fun q ↦ (fun _ : Set.Ioi (0 : ℝ) ↦ (1 : ℝ)) q.1 * fEA q.2 :=
        funext fun _ ↦ by dsimp only [fEA]; ring
      rw [h1, integral_prod_mul (fun _ : Set.Ioi (0 : ℝ) ↦ (1 : ℝ)) fEA, integral_const,
        probReal_univ, one_smul, one_mul, integral_prod_mul (fun e : ℝ ↦ e ^ 2)
          (fun α : AuxSpace unitSegmentNet ↦ Real.sqrt Real.pi * φ α z ^ 2),
        he_sq, one_mul, integral_const_mul]
    rw [integral_congr_ae (ae_of_all _ hstep_z), integral_const_mul, integral_integral_swap hint_zα]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [withDensity_unifZeroOneDensity])
  rw [hcov, nonstationaryKernel_diag unitSegmentNet (fun _ ↦ 1) (diracMixingMeasure 1 one_pos)
    zero_le_one, probReal_univ, Real.sqrt_one, div_one, mul_one]
  have hfull : ∀ α : AuxSpace unitSegmentNet, ∫ z : ℝ, (φ α z) ^ 2 = (Real.sqrt Real.pi)⁻¹ :=
    fun α ↦ by
      have hconv := integral_gaussianPDFReal_half_div_four_mul
        (auxGRF unitSegmentNet s α) (auxGRF unitSegmentNet s α) one_pos one_pos one_pos
      have hv : NNReal.mk ((1 : ℝ) / (4 * 1)) (by positivity) = vQuarter :=
        NNReal.coe_injective (by change (1 : ℝ) / (4 * 1) = 1 / 4; ring)
      rw [hv] at hconv
      simp only [← sq, sub_self, sq_eq_zero_iff.mpr rfl, mul_zero, zero_div, neg_zero,
        Real.exp_zero, mul_one, Real.sqrt_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at hconv
      simpa [φ, one_div] using hconv
  have hv₀_ne : vQuarter ≠ 0 := NNReal.coe_ne_zero.mp (by change (1 / 4 : ℝ) ≠ 0; norm_num)
  have hlt_pt : ∀ α : AuxSpace unitSegmentNet,
      ∫ z in Set.Ioo (0 : ℝ) 1, (φ α z) ^ 2 < (Real.sqrt Real.pi)⁻¹ := fun α ↦ by
    have hint : Integrable (fun z : ℝ ↦ (φ α z) ^ 2) := by
      simpa only [sq] using integrable_gaussianPDFReal_mul _ _ vQuarter vQuarter
    have hpos_z : ∀ z : ℝ, 0 < (φ α z) ^ 2 := fun z ↦
      sq_pos_of_pos (gaussianPDFReal_pos _ vQuarter z hv₀_ne)
    have hpos_12 : 0 < ∫ z in Set.Ioo (1 : ℝ) 2, (φ α z) ^ 2 := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ (hpos_z z).le)
        hint.integrableOn, Set.inter_eq_right.mpr fun z _ ↦ (hpos_z z).ne', Real.volume_Ioo]
      norm_num
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioo (1 : ℝ) 2) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    have hunion := (setIntegral_union hdisj measurableSet_Ioo hint.integrableOn
      hint.integrableOn).symm.trans_le (setIntegral_le_integral hint
        (ae_of_all _ fun z ↦ (hpos_z z).le))
    rw [hfull α] at hunion; linarith
  have hm_int : Integrable (fun α ↦ ∫ z in Set.Ioo (0 : ℝ) 1, (φ α z) ^ 2)
      (auxMeasure unitSegmentNet vStar) := by
    simpa only [withDensity_unifZeroOneDensity] using hint_zα.integral_prod_right
  have hsupp : Function.support (fun α ↦
      (Real.sqrt Real.pi)⁻¹ - ∫ z in Set.Ioo (0 : ℝ) 1, (φ α z) ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun α ↦ (sub_pos.mpr (hlt_pt α)).ne'
  have hdiff_pos : 0 < ∫ α, ((Real.sqrt Real.pi)⁻¹ - ∫ z in Set.Ioo (0 : ℝ) 1, (φ α z) ^ 2)
      ∂auxMeasure unitSegmentNet vStar := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun α ↦ sub_nonneg.mpr (hlt_pt α).le)
      ((integrable_const _).sub hm_int), hsupp, measure_univ]; exact one_pos
  rw [integral_sub (integrable_const _) hm_int, integral_const, probReal_univ,
    one_smul] at hdiff_pos
  calc Real.sqrt Real.pi * ∫ α, (∫ z in Set.Ioo (0 : ℝ) 1, (φ α z) ^ 2)
          ∂auxMeasure unitSegmentNet vStar
      < Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹ :=
        mul_lt_mul_of_pos_left (sub_pos.mp hdiff_pos) (Real.sqrt_pos.mpr Real.pi_pos)
    _ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- Complete counterexample witness on `unitSegmentNet` (`a = 1`, `b = 1`,
`F = diracMixingMeasure 1`, `Z ~ Uniform(0, 1)`): all non-support hypotheses of the stochastic
representation hold jointly with `0 < g(Z)` almost surely, yet `cov[X(s), X(s)] < K(s, s)`. -/
theorem counterexample_proposition_stochastic_omitted_support :
    let vStar := segmentLeftVertex 1 one_pos; let s := segmentLeftEndpoint 1 one_pos
    let F := diracMixingMeasure 1 one_pos
    IsProbabilityMeasure unifStochMeasure ∧ Measurable unifZeroOneDensity ∧
      (∀ z : ℝ, 0 ≤ unifZeroOneDensity z) ∧ (∫ z : ℝ, unifZeroOneDensity z = 1) ∧
      HasLaw unifStochZ (volume.withDensity (fun z ↦ ENNReal.ofReal (unifZeroOneDensity z)))
        unifStochMeasure ∧
      (∀ᵐ ω ∂unifStochMeasure, 0 < unifZeroOneDensity (unifStochZ ω)) ∧
      HasLaw unifStochW F unifStochMeasure ∧ MemLp unifStochEps 2 unifStochMeasure ∧
      (∫ ω, unifStochEps ω ∂unifStochMeasure = 0) ∧ Var[unifStochEps; unifStochMeasure] = 1 ∧
      HasLaw unifStochAux (auxMeasure unitSegmentNet vStar) unifStochMeasure ∧
      ProbabilityTheory.iIndepFun unifStochIngredients unifStochMeasure ∧
      MemLp unifStochField 2 unifStochMeasure ∧ (∫ ω, unifStochField ω ∂unifStochMeasure = 0) ∧
      cov[unifStochField, unifStochField; unifStochMeasure] <
        nonstationaryKernel unitSegmentNet (fun _ ↦ 1) (fun _ ↦ 1) F s s ∧
      cov[unifStochField, unifStochField; unifStochMeasure] ≠
        nonstationaryKernel unitSegmentNet (fun _ ↦ 1) (fun _ ↦ 1) F s s := by
  have hmean : ∫ ω, unifStochEps ω ∂unifStochMeasure = 0 := by
    have h := integral_map hasLaw_unifStochEps.aemeasurable
      (aestronglyMeasurable_id (μ := unifStochMeasure.map unifStochEps))
    simpa only [id_eq, hasLaw_unifStochEps.map_eq, integral_id_gaussianReal] using h.symm
  have hvar : Var[unifStochEps; unifStochMeasure] = 1 := by
    rw [← variance_id_map hasLaw_unifStochEps.aemeasurable, hasLaw_unifStochEps.map_eq,
      variance_id_gaussianReal, NNReal.coe_one]
  refine ⟨inferInstance, measurable_const.indicator measurableSet_Ioo,
    fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z, ?_, hasLaw_unifStochZ,
    ae_unifZeroOneDensity_unifStochZ.mono fun _ hω ↦ by rw [hω]; exact one_pos,
    hasLaw_unifStochW, memLp_unifStochEps, hmean, hvar, hasLaw_unifStochAux,
    iIndepFun_unifStochIngredients, memLp_unifStochField, integral_unifStochField,
    covariance_unifStochField_lt, covariance_unifStochField_lt.ne⟩
  rw [unifZeroOneDensity_def, integral_indicator measurableSet_Ioo, setIntegral_const,
    smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le zero_le_one, sub_zero]

end Papers.arxiv_2602_15328
end
