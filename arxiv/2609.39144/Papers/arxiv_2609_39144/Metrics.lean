module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.Setup
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Wasserstein Metrics, Scaling, and Joint Law Separation (`arxiv-2609.39144`)

Basic metric properties, weak duality, Kantorovich–Rubinstein bridge to
`TauCeti.wassersteinEDist`, affine scaling laws (`wOne_map_scale_add`,
`map_scale_add_multivariateGaussian`), and product-space law separation (`eq_of_wJoint_eq_zero`)
for `wOne` and `wJoint` in Junghoon Seo, *Sharp Stationary Gaussian Approximation for
Constant-Stepsize SGD* (`arXiv:2609.39144v2`).

## Source correspondence

- Section 2 (`sec:setup`, `main.tex` L84--88, L157--160): `wOne` weak duality (`L88`) and
  affine scaling (`L157--160`).
- Section 3 (`main.tex` L207--214): `wJoint` metric properties and weak duality (`L214`).
- Appendix E.2--E.3 (`app:joint-proof`, `main.tex` L1242--1244, L1272): separation of laws by
  `wJoint` and coordinate projection `wOne_map_fst_le_wJoint`.

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_39144

/-! ### 1. Kantorovich–Rubinstein 1-Wasserstein Metric `wOne` -/

section WOne

/-- Nonnegativity of `wOne`. -/
theorem wOne_nonneg {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (μ ν : Measure E) :
    0 ≤ wOne μ ν := by
  rw [wOne_def]; exact Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Vanishing of `wOne` on identical measures. -/
@[simp]
theorem wOne_self {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (μ : Measure E) :
    wOne μ μ = 0 := by
  refine le_antisymm ?_ (wOne_nonneg μ μ)
  rw [wOne_def]; exact Real.sSup_nonpos fun r ⟨_, _, hr⟩ ↦ by simp [hr]

/-- Symmetry of `wOne`. -/
theorem wOne_symm {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (μ ν : Measure E) :
    wOne μ ν = wOne ν μ := by
  rw [wOne_def, wOne_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h, hh, rfl⟩ <;> exact ⟨h, hh, abs_sub_comm _ _⟩

private lemma bddAbove_wOne_set {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) :
    BddAbove {r : ℝ | ∃ h : E → ℝ, LipschitzWith 1 h ∧ r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} := by
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  refine ⟨(∫ x, dist x₀ x ∂μ) + (∫ x, dist x₀ x ∂ν), ?_⟩
  rintro r ⟨h, hh, rfl⟩
  have hle (ρ : Measure E) [IsProbabilityMeasure ρ] (hρ : TauCeti.HasFiniteMoment 1 ρ) :
      |∫ x, h x ∂ρ - h x₀| ≤ ∫ x, dist x₀ x ∂ρ := by
    have hhρ := hρ.integrable_of_lipschitzWith hh
    rw [show ∫ x, h x ∂ρ - h x₀ = ∫ x, (h x - h x₀) ∂ρ by
      rw [integral_sub hhρ (integrable_const _), integral_const, probReal_univ, one_smul]]
    refine abs_integral_le_integral_abs.trans (integral_mono (hhρ.sub (integrable_const _)).abs
      (hρ.integrable_of_lipschitzWith (LipschitzWith.dist_right x₀)) fun x ↦ ?_)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm x x₀] using hh.dist_le_mul x x₀
  rw [show ∫ x, h x ∂μ - ∫ x, h x ∂ν = (∫ x, h x ∂μ - h x₀) - (∫ x, h x ∂ν - h x₀) by ring]
  exact (abs_sub_le _ 0 _).trans (by
    simpa only [sub_zero, zero_sub, abs_neg] using add_le_add (hle μ hμ) (hle ν hν))

/-- Every 1-Lipschitz test function bounds `|∫ h dμ - ∫ h dν|` by `wOne μ ν`. -/
theorem abs_integral_sub_le_wOne {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) {h : E → ℝ} (hh : LipschitzWith 1 h) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ wOne μ ν := by
  rw [wOne_def]; exact le_csSup (bddAbove_wOne_set hμ hν) ⟨h, hh, rfl⟩

/-- Triangle inequality for `wOne` on probability measures with finite first moments. -/
theorem wOne_triangle {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ ν ρ : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    (hρ : TauCeti.HasFiniteMoment 1 ρ) :
    wOne μ ρ ≤ wOne μ ν + wOne ν ρ := by
  rw [wOne_def]; refine Real.sSup_le ?_ (add_nonneg (wOne_nonneg μ ν) (wOne_nonneg ν ρ))
  rintro r ⟨h, hh, rfl⟩
  exact (abs_sub_le _ (∫ x, h x ∂ν) _).trans
    (add_le_add (abs_integral_sub_le_wOne hμ hν hh) (abs_integral_sub_le_wOne hν hρ hh))

/-- Weak duality for `wOne`: any coupling `(U, V)` bounds `wOne (Law U) (Law V)` by
`𝔼‖U - V‖`. -/
theorem wOne_le_integral_norm_sub {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {U V : Ω → E} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hU_mom : TauCeti.HasFiniteMoment 1 (P.map U))
    (hV_mom : TauCeti.HasFiniteMoment 1 (P.map V))
    (hint : Integrable (fun ω ↦ ‖U ω - V ω‖) P) :
    wOne (P.map U) (P.map V) ≤ ∫ ω, ‖U ω - V ω‖ ∂P := by
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU).mpr ‹_›
  have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV).mpr ‹_›
  rw [wOne_def]; refine Real.sSup_le ?_ (integral_nonneg fun _ ↦ norm_nonneg _)
  rintro r ⟨h, hh, rfl⟩
  have hh_U : Integrable (fun ω ↦ h (U ω)) P :=
    (integrable_map_measure hh.continuous.aestronglyMeasurable hU).1
      (hU_mom.integrable_of_lipschitzWith hh)
  have hh_V : Integrable (fun ω ↦ h (V ω)) P :=
    (integrable_map_measure hh.continuous.aestronglyMeasurable hV).1
      (hV_mom.integrable_of_lipschitzWith hh)
  rw [integral_map hU hh.continuous.aestronglyMeasurable,
    integral_map hV hh.continuous.aestronglyMeasurable, ← integral_sub hh_U hh_V]
  refine abs_integral_le_integral_abs.trans (integral_mono (hh_U.sub hh_V).abs hint fun ω ↦ ?_)
  simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm, NNReal.coe_one, one_mul] using
    hh.dist_le_mul (U ω) (V ω)

/-- Identification of `wOne` with `(TauCeti.wassersteinEDist 1 μ ν).toReal` via
Kantorovich–Rubinstein duality (`TauCeti.wassersteinEDist_one_eq_iSup`). -/
theorem wOne_eq_toReal_wassersteinEDist {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    wOne μ ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hne : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).mp hν
  refine le_antisymm ?_ ?_
  · rw [wOne_def]; refine Real.sSup_le ?_ ENNReal.toReal_nonneg
    rintro r ⟨h, hh, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hne]
    have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hh
      (hμ.integrable_of_lipschitzWith hh) (hν.integrable_of_lipschitzWith hh)
    have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hh.neg
      (hμ.integrable_of_lipschitzWith hh.neg) (hν.integrable_of_lipschitzWith hh.neg)
    simp only [Pi.neg_apply, integral_neg, neg_sub_neg] at hneg
    rcases le_or_gt 0 (∫ x, h x ∂μ - ∫ x, h x ∂ν) with h0 | h0
    · simpa [abs_of_nonneg h0] using hpos
    · simpa [abs_of_neg h0, neg_sub] using hneg
  · have hkr : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (wOne μ ν) := by
      rw [TauCeti.wassersteinEDist_one_eq_iSup hμ hν]
      exact iSup₂_le fun h hh ↦
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_integral_sub_le_wOne hμ hν hh))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkr).trans_eq
      (ENNReal.toReal_ofReal (wOne_nonneg μ ν))

/-- Affine scaling of `wOne` under `y ↦ x₀ + c • y` for `c ≥ 0`. -/
theorem wOne_map_scale_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (x₀ : E) {c : ℝ} (hc : 0 ≤ c) :
    wOne (μ.map (fun y ↦ x₀ + c • y)) (ν.map (fun y ↦ x₀ + c • y)) = c * wOne μ ν := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Measure.map_const]
  · let T : E → E := fun y ↦ x₀ + c • y
    have hT_meas : Measurable T := (measurable_const_add x₀).comp (measurable_const_smul c)
    have hscale_lip {a : ℝ} (ha : 0 < a) {T' : E → E}
        (hT' : ∀ x x', ‖T' x - T' x'‖ = a⁻¹ * ‖x - x'‖) {g : E → ℝ} (hg : LipschitzWith 1 g) :
        LipschitzWith 1 (fun x ↦ a * g (T' x)) := LipschitzWith.of_le_add fun x x' ↦ by
      have h1 : |g (T' x) - g (T' x')| ≤ ‖T' x - T' x'‖ := by
        simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm, NNReal.coe_one,
          one_mul] using hg.dist_le_mul (T' x) (T' x')
      have hle : a * g (T' x) - a * g (T' x') ≤ ‖x - x'‖ := calc
        a * g (T' x) - a * g (T' x') ≤ a * |g (T' x) - g (T' x')| := by
          rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
        _ ≤ a * (a⁻¹ * ‖x - x'‖) := mul_le_mul_of_nonneg_left (h1.trans_eq (hT' x x')) ha.le
        _ = ‖x - x'‖ := by field_simp [ha.ne']
      rw [dist_eq_norm]; linarith [hle]
    have hdiff {f₁ f₂ : E → ℝ} (hf₁ : Continuous f₁) (heq : ∀ y, f₁ (T y) = c * f₂ y) :
        |∫ x, f₁ x ∂(μ.map T) - ∫ x, f₁ x ∂(ν.map T)| = c * |∫ y, f₂ y ∂μ - ∫ y, f₂ y ∂ν| := by
      have hi (ρ : Measure E) : ∫ x, f₁ x ∂(ρ.map T) = c * ∫ y, f₂ y ∂ρ := by
        rw [integral_map hT_meas.aemeasurable hf₁.aestronglyMeasurable,
          show (fun y ↦ f₁ (T y)) = fun y ↦ c * f₂ y from funext heq, integral_const_mul]
      rw [hi μ, hi ν, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    let S₁ := {r : ℝ | ∃ h : E → ℝ, LipschitzWith 1 h ∧
      r = |∫ x, h x ∂(μ.map T) - ∫ x, h x ∂(ν.map T)|}
    let S₀ := {r : ℝ | ∃ g : E → ℝ, LipschitzWith 1 g ∧ r = |∫ y, g y ∂μ - ∫ y, g y ∂ν|}
    have hS_eq : S₁ = c • S₀ := by
      ext r; simp only [S₁, S₀, Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨_, ⟨fun y ↦ c⁻¹ * h (T y), hscale_lip (inv_pos.mpr hc_pos) (fun y y' ↦ by
          simp only [T, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hc_pos.le, inv_inv]) hh, rfl⟩, ?_⟩
        exact (hdiff hh.continuous fun y ↦ by simp [hc_pos.ne']).symm
      · rintro ⟨r₀, ⟨g, hg, rfl⟩, rfl⟩
        have hh_lip : LipschitzWith 1 (fun x ↦ c * g (c⁻¹ • (x - x₀))) :=
          hscale_lip hc_pos (fun x x' ↦ by
            rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]) hg
        refine ⟨_, hh_lip, ?_⟩
        exact (hdiff (f₂ := g) hh_lip.continuous fun y ↦ by simp [T, hc_pos.ne']).symm
    rw [wOne_def, wOne_def]; change sSup S₁ = c * sSup S₀
    rw [hS_eq, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- Affine pushforward of a centered multivariate Gaussian:
`(𝒩(0, S)).map (y ↦ x₀ + c • y) = 𝒩(x₀, c² S)`. -/
theorem map_scale_add_multivariateGaussian {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (c : ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (ProbabilityTheory.multivariateGaussian 0 S).map (fun y ↦ x₀ + c • y) =
      ProbabilityTheory.multivariateGaussian x₀ ((c ^ 2) • S) := by
  apply Measure.ext_of_charFun; ext t
  have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ x₀ + c • y) = (x₀ + ·) ∘ (c • ·) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul c),
    charFun_map_const_add, charFun_map_smul, charFun_multivariateGaussian hS,
    charFun_multivariateGaussian (hS.smul (sq_nonneg c)), ← Complex.exp_add]
  congr 1
  have hquad : (c • t).ofLp ⬝ᵥ S *ᵥ (c • t).ofLp = t.ofLp ⬝ᵥ ((c ^ 2) • S) *ᵥ t.ofLp := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [real_inner_comm x₀ t, hquad]; ring

end WOne

/-! ### 2. Joint Transportation Cost `jointCost` and Distance `wJoint` -/

section JointMetric

/-- Nonnegativity of `jointCost` for `κ ≥ 0`. -/
theorem jointCost_nonneg {d : ℕ} {Z : Type*} {α κ : ℝ} (hκ : 0 ≤ κ)
    (p p' : EuclideanSpace ℝ (Fin d) × Z) : 0 ≤ jointCost α κ p p' := by
  rw [jointCost_def]
  exact add_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg hκ (Real.sqrt_nonneg α)) (by split_ifs <;> norm_num))

/-- `jointCost` vanishes on the diagonal. -/
@[simp]
theorem jointCost_self {d : ℕ} {Z : Type*} (α κ : ℝ) (p : EuclideanSpace ℝ (Fin d) × Z) :
    jointCost α κ p p = 0 := by rw [jointCost_def]; simp

/-- Symmetry of `jointCost`. -/
theorem jointCost_symm {d : ℕ} {Z : Type*} (α κ : ℝ) (p p' : EuclideanSpace ℝ (Fin d) × Z) :
    jointCost α κ p p' = jointCost α κ p' p := by
  rw [jointCost_def, jointCost_def, norm_sub_rev]; congr 2
  by_cases h : p.2 = p'.2 <;> simp [h, Ne.symm]

/-- Triangle inequality for `jointCost` when `κ ≥ 0`. -/
theorem jointCost_triangle {d : ℕ} {Z : Type*} {α κ : ℝ} (hκ : 0 ≤ κ)
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin d) × Z) :
    jointCost α κ p₁ p₃ ≤ jointCost α κ p₁ p₂ + jointCost α κ p₂ p₃ := by
  rw [jointCost_def, jointCost_def, jointCost_def]
  have hdisc : (by classical exact if p₁.2 = p₃.2 then (0 : ℝ) else 1) ≤
      (by classical exact if p₁.2 = p₂.2 then (0 : ℝ) else 1) +
        (by classical exact if p₂.2 = p₃.2 then (0 : ℝ) else 1) := by
    split_ifs <;> simp_all
  linarith [norm_sub_le_norm_sub_add_norm_sub p₁.1 p₂.1 p₃.1,
    mul_le_mul_of_nonneg_left hdisc (mul_nonneg hκ (Real.sqrt_nonneg α))]

/-- A finite measure with a.e. bounded `Y`-norm has finite first `Y`-moment. -/
theorem hasFiniteFirstYMoment_of_ae_norm_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ p ∂μ, ‖p.1‖ ≤ R) : HasFiniteFirstYMoment μ := by
  rw [hasFiniteFirstYMoment_iff]
  refine Integrable.of_bound
    (continuous_norm.measurable.comp measurable_fst).aestronglyMeasurable R ?_
  filter_upwards [hR] with p hp
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hp

/-- A product of a finite first-moment measure on `ℝ^d` and a finite measure on `Z` has finite
first `Y`-moment. -/
theorem hasFiniteFirstYMoment_prod {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {ν : Measure Z}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ) :
    HasFiniteFirstYMoment (μ.prod ν) := by
  rw [hasFiniteFirstYMoment_iff]
  have hsmul : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      ((μ.prod ν).map Prod.fst) := by
    rw [Measure.map_fst_prod]
    exact (memLp_one_iff_integrable.mp hμ.memLp_id).norm.smul_measure (measure_ne_top ν univ)
  exact (integrable_map_measure continuous_norm.aestronglyMeasurable
    measurable_fst.aemeasurable).1 hsmul

/-- Pushing forward a finite first-`Y`-moment measure onto its first coordinate yields finite
first moment. -/
theorem hasFiniteMoment_map_fst_of_hasFiniteFirstYMoment {d : ℕ} {Z : Type*}
    [MeasurableSpace Z] {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)}
    (hμ : HasFiniteFirstYMoment μ) : TauCeti.HasFiniteMoment 1 (μ.map Prod.fst) := by
  rw [hasFiniteFirstYMoment_iff] at hμ; rw [TauCeti.hasFiniteMoment_def]; refine ⟨0, ?_⟩
  rw [memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable
    measurable_fst.aemeasurable]
  refine (memLp_congr_eNorm (measurable_edist_right.comp measurable_fst).aestronglyMeasurable
    (continuous_norm.measurable.comp measurable_fst).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)).2 (memLp_one_iff_integrable.mpr hμ)
  simp [eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal (norm_nonneg _)]

/-- Nonnegativity of `wJoint`. -/
theorem wJoint_nonneg {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (α κ : ℝ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z)) :
    0 ≤ wJoint α κ μ₁ μ₂ := by
  rw [wJoint_def]; exact Real.sSup_nonneg fun r ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Vanishing of `wJoint` on identical measures. -/
@[simp]
theorem wJoint_self {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (α κ : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × Z)) : wJoint α κ μ μ = 0 := by
  refine le_antisymm ?_ (wJoint_nonneg α κ μ μ)
  rw [wJoint_def]; exact Real.sSup_nonpos fun r ⟨_, _, _, hr⟩ ↦ by simp [hr]

/-- Symmetry of `wJoint`. -/
theorem wJoint_symm {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (α κ : ℝ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z)) :
    wJoint α κ μ₁ μ₂ = wJoint α κ μ₂ μ₁ := by
  rw [wJoint_def, wJoint_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h, hm, hlip, rfl⟩ <;> exact ⟨h, hm, hlip, abs_sub_comm _ _⟩

private lemma jointCost_bound_base {d : ℕ} {Z : Type*} {α κ : ℝ}
    (p p₀ : EuclideanSpace ℝ (Fin d) × Z) :
    jointCost α κ p p₀ ≤ ‖p.1‖ + (‖p₀.1‖ + max (κ * Real.sqrt α) 0) := by
  rw [jointCost_def]
  have hite : κ * Real.sqrt α * (by classical exact if p.2 = p₀.2 then (0 : ℝ) else 1) ≤
      max (κ * Real.sqrt α) 0 := by split_ifs <;> simp
  linarith [norm_sub_le p.1 p₀.1]

private lemma integrable_of_jointCost_lip {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {α κ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d) × Z)} [IsProbabilityMeasure μ]
    (hμ : HasFiniteFirstYMoment μ) {h : EuclideanSpace ℝ (Fin d) × Z → ℝ}
    (hh_meas : Measurable h) (hh_lip : ∀ p p', |h p - h p'| ≤ jointCost α κ p p') :
    Integrable h μ := by
  obtain ⟨p₀⟩ := μ.nonempty_of_neZero
  rw [hasFiniteFirstYMoment_iff] at hμ
  let C : ℝ := ‖p₀.1‖ + max (κ * Real.sqrt α) 0 + |h p₀|
  refine (hμ.add (integrable_const C)).mono' hh_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  simpa only [Real.norm_eq_abs, Pi.add_apply] using
    show |h p| ≤ ‖p.1‖ + C by
      linarith [hh_lip p p₀, jointCost_bound_base (α := α) (κ := κ) p p₀,
        abs_sub_abs_le_abs_sub (h p) (h p₀)]

private lemma bddAbove_wJoint_set {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {α κ : ℝ} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : HasFiniteFirstYMoment μ₁) (hμ₂ : HasFiniteFirstYMoment μ₂) :
    BddAbove {r : ℝ | ∃ h : EuclideanSpace ℝ (Fin d) × Z → ℝ,
      Measurable h ∧ (∀ p p', |h p - h p'| ≤ jointCost α κ p p') ∧
        r = |∫ p, h p ∂μ₁ - ∫ p, h p ∂μ₂|} := by
  obtain ⟨p₀⟩ := μ₁.nonempty_of_neZero
  let C₀ : ℝ := ‖p₀.1‖ + max (κ * Real.sqrt α) 0
  refine ⟨(∫ p, (‖p.1‖ + C₀) ∂μ₁) + (∫ p, (‖p.1‖ + C₀) ∂μ₂), ?_⟩
  rintro r ⟨h, hm, hlip, rfl⟩
  have hsub_le (ρ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure ρ]
      (hρ : HasFiniteFirstYMoment ρ) : |∫ p, h p ∂ρ - h p₀| ≤ ∫ p, (‖p.1‖ + C₀) ∂ρ := by
    have hh := integrable_of_jointCost_lip hρ hm hlip
    rw [show ∫ p, h p ∂ρ - h p₀ = ∫ p, (h p - h p₀) ∂ρ by
      rw [integral_sub hh (integrable_const _), integral_const, probReal_univ, one_smul]]
    exact abs_integral_le_integral_abs.trans (integral_mono (hh.sub (integrable_const _)).abs
      ((hasFiniteFirstYMoment_iff ρ |>.mp hρ).add (integrable_const C₀))
      fun p ↦ (hlip p p₀).trans (jointCost_bound_base p p₀))
  rw [show ∫ p, h p ∂μ₁ - ∫ p, h p ∂μ₂ = (∫ p, h p ∂μ₁ - h p₀) - (∫ p, h p ∂μ₂ - h p₀) by ring]
  exact (abs_sub_le _ 0 _).trans (by
    simpa only [sub_zero, zero_sub, abs_neg] using add_le_add (hsub_le μ₁ hμ₁) (hsub_le μ₂ hμ₂))

/-- Every admissible joint test function bounds `|∫ h dμ₁ - ∫ h dμ₂|` by `wJoint α κ μ₁ μ₂`. -/
theorem abs_integral_sub_le_wJoint {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {α κ : ℝ} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : HasFiniteFirstYMoment μ₁) (hμ₂ : HasFiniteFirstYMoment μ₂)
    {h : EuclideanSpace ℝ (Fin d) × Z → ℝ} (hh_meas : Measurable h)
    (hh_lip : ∀ p p', |h p - h p'| ≤ jointCost α κ p p') :
    |∫ p, h p ∂μ₁ - ∫ p, h p ∂μ₂| ≤ wJoint α κ μ₁ μ₂ := by
  rw [wJoint_def]; exact le_csSup (bddAbove_wJoint_set hμ₁ hμ₂) ⟨h, hh_meas, hh_lip, rfl⟩

/-- Triangle inequality for `wJoint` on probability measures with finite first `Y`-moments. -/
theorem wJoint_triangle {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (α κ : ℝ) (μ₁ μ₂ μ₃ : Measure (EuclideanSpace ℝ (Fin d) × Z))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    (hμ₁ : HasFiniteFirstYMoment μ₁) (hμ₂ : HasFiniteFirstYMoment μ₂)
    (hμ₃ : HasFiniteFirstYMoment μ₃) :
    wJoint α κ μ₁ μ₃ ≤ wJoint α κ μ₁ μ₂ + wJoint α κ μ₂ μ₃ := by
  rw [wJoint_def]
  refine Real.sSup_le ?_ (add_nonneg (wJoint_nonneg α κ μ₁ μ₂) (wJoint_nonneg α κ μ₂ μ₃))
  rintro r ⟨h, hm, hlip, rfl⟩
  exact (abs_sub_le _ (∫ p, h p ∂μ₂) _).trans
    (add_le_add (abs_integral_sub_le_wJoint hμ₁ hμ₂ hm hlip)
      (abs_integral_sub_le_wJoint hμ₂ hμ₃ hm hlip))

/-- Weak duality for `wJoint`: every coupling `(U, V)` bounds `wJoint α κ (Law U) (Law V)` by
`𝔼[d_{α,κ}(U, V)]`. -/
theorem wJoint_le_integral_jointCost {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α κ : ℝ} (hκ : 0 ≤ κ) {U V : Ω → EuclideanSpace ℝ (Fin d) × Z}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hU_mom : HasFiniteFirstYMoment (P.map U))
    (hV_mom : HasFiniteFirstYMoment (P.map V))
    (hint : Integrable (fun ω ↦ jointCost α κ (U ω) (V ω)) P) :
    wJoint α κ (P.map U) (P.map V) ≤ ∫ ω, jointCost α κ (U ω) (V ω) ∂P := by
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU).mpr ‹_›
  have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV).mpr ‹_›
  rw [wJoint_def]
  refine Real.sSup_le ?_ (integral_nonneg fun ω ↦ jointCost_nonneg hκ (U ω) (V ω))
  rintro r ⟨h, hm, hlip, rfl⟩
  have hh_U : Integrable (fun ω ↦ h (U ω)) P :=
    (integrable_map_measure hm.aestronglyMeasurable hU).1
      (integrable_of_jointCost_lip hU_mom hm hlip)
  have hh_V : Integrable (fun ω ↦ h (V ω)) P :=
    (integrable_map_measure hm.aestronglyMeasurable hV).1
      (integrable_of_jointCost_lip hV_mom hm hlip)
  rw [integral_map hU hm.aestronglyMeasurable, integral_map hV hm.aestronglyMeasurable,
    ← integral_sub hh_U hh_V]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (hh_U.sub hh_V).abs hint fun ω ↦ hlip (U ω) (V ω))

/-- Projection onto the first coordinate contracts `wJoint` to `wOne`. -/
theorem wOne_map_fst_le_wJoint {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {α κ : ℝ} (hκ : 0 ≤ κ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : HasFiniteFirstYMoment μ₁) (hμ₂ : HasFiniteFirstYMoment μ₂) :
    wOne (μ₁.map Prod.fst) (μ₂.map Prod.fst) ≤ wJoint α κ μ₁ μ₂ := by
  rw [wOne_def]; refine Real.sSup_le ?_ (wJoint_nonneg α κ μ₁ μ₂)
  rintro r ⟨h, hh, rfl⟩
  let H : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun p ↦ h p.1
  have hH_lip : ∀ p p', |H p - H p'| ≤ jointCost α κ p p' := fun p p' ↦ by
    have h1 : |h p.1 - h p'.1| ≤ ‖p.1 - p'.1‖ := by
      simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm, NNReal.coe_one, one_mul] using
        hh.dist_le_mul p.1 p'.1
    rw [jointCost_def]
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hκ (Real.sqrt_nonneg α))
      (by split_ifs <;> norm_num)))
  have h_eq (μ : Measure (EuclideanSpace ℝ (Fin d) × Z)) :
      ∫ x, h x ∂(μ.map Prod.fst) = ∫ p, H p ∂μ :=
    integral_map measurable_fst.aemeasurable hh.continuous.aestronglyMeasurable
  rw [h_eq μ₁, h_eq μ₂]
  exact abs_integral_sub_le_wJoint hμ₁ hμ₂ (hh.continuous.measurable.comp measurable_fst) hH_lip

/-- Separation of product-space laws by `wJoint` when `α > 0` and `κ > 0`:
`wJoint α κ μ₁ μ₂ = 0` implies `μ₁ = μ₂`. -/
theorem eq_of_wJoint_eq_zero {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : HasFiniteFirstYMoment μ₁) (hμ₂ : HasFiniteFirstYMoment μ₂)
    (hw : wJoint α κ μ₁ μ₂ = 0) : μ₁ = μ₂ := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set (Set (E × Z)) :=
    Set.image2 (· ×ˢ ·) {F : Set E | IsClosed F} {s : Set Z | MeasurableSet s}
  have hpi : IsPiSystem C := by
    rintro _ ⟨F₁, hF₁, s₁, hs₁, rfl⟩ _ ⟨F₂, hF₂, s₂, hs₂, rfl⟩ _
    exact ⟨F₁ ∩ F₂, hF₁.inter hF₂, s₁ ∩ s₂, hs₁.inter hs₂, Set.prod_inter_prod.symm⟩
  have hgen : (inferInstance : MeasurableSpace (E × Z)) = MeasurableSpace.generateFrom C :=
    (generateFrom_eq_prod (C := {F : Set E | IsClosed F}) (D := {s : Set Z | MeasurableSet s})
      (by rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed])
      MeasurableSpace.generateFrom_measurableSet
      ⟨fun _ ↦ univ, fun _ ↦ isClosed_univ, iUnion_const _⟩
      ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, iUnion_const _⟩).symm
  refine ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro _ ⟨F, hF, s, hs, rfl⟩
  by_cases hFe : F = ∅
  · subst hFe; simp
  have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hFe
  have hcoef_pos : 0 < κ * Real.sqrt α := mul_pos hκ (Real.sqrt_pos.mpr hα)
  let φ : ℕ → E → ℝ := fun n y ↦ max 0 (1 - (n : ℝ) * Metric.infDist y F)
  let hseq : ℕ → E × Z → ℝ := fun n p ↦ φ n p.1 * s.indicator (1 : Z → ℝ) p.2
  have hφ_lip (n : ℕ) (y y' : E) : |φ n y - φ n y'| ≤ (n : ℝ) * ‖y - y'‖ := by
    have hinf : |Metric.infDist y' F - Metric.infDist y F| ≤ ‖y - y'‖ := by
      rw [abs_le, ← dist_eq_norm]
      have hd (a b : E) := Metric.infDist_le_infDist_add_dist (x := a) (y := b) (s := F)
      exact ⟨by linarith [hd y y', dist_comm y y'], by linarith [hd y' y, dist_comm y y']⟩
    calc |φ n y - φ n y'|
        ≤ |(1 - (n : ℝ) * Metric.infDist y F) - (1 - (n : ℝ) * Metric.infDist y' F)| :=
          (abs_max_sub_max_le_max 0 _ 0 _).trans
            (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
      _ = (n : ℝ) * |Metric.infDist y' F - Metric.infDist y F| := by
          rw [show (1 - (n : ℝ) * Metric.infDist y F) - (1 - (n : ℝ) * Metric.infDist y' F) =
            (n : ℝ) * (Metric.infDist y' F - Metric.infDist y F) by ring, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) * ‖y - y'‖ := mul_le_mul_of_nonneg_left hinf (Nat.cast_nonneg n)
  have hind_nn (z : Z) : 0 ≤ s.indicator (1 : Z → ℝ) z := by by_cases hz : z ∈ s <;> simp [hz]
  have hind_le (z : Z) : s.indicator (1 : Z → ℝ) z ≤ 1 := by by_cases hz : z ∈ s <;> simp [hz]
  have hh_nn (n : ℕ) (p : E × Z) : 0 ≤ hseq n p := mul_nonneg (le_max_left 0 _) (hind_nn p.2)
  have hh_le (n : ℕ) (p : E × Z) : hseq n p ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (max_le zero_le_one ?_) (hind_nn p.2)).trans
      (by simpa using hind_le p.2)
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Metric.infDist_nonneg (x := p.1) (s := F)]
  have hh_meas (n : ℕ) : Measurable (hseq n) :=
    ((measurable_const.max (measurable_const.sub (measurable_const.mul
      measurable_id.infDist))).comp measurable_fst).mul
      ((measurable_const.indicator hs).comp measurable_snd)
  have hint_eq (n : ℕ) : ∫ p, hseq n p ∂μ₁ = ∫ p, hseq n p ∂μ₂ := by
    let c : ℝ := max (n : ℝ) (κ * Real.sqrt α)⁻¹
    have hc_pos : 0 < c := lt_of_lt_of_le (inv_pos.mpr hcoef_pos) (le_max_right _ _)
    have hg_lip : ∀ p p', |c⁻¹ * hseq n p - c⁻¹ * hseq n p'| ≤ jointCost α κ p p' := fun p p' ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_le_iff₀ hc_pos]
      by_cases hz : p.2 = p'.2
      · have hdiff : |hseq n p - hseq n p'| ≤ (n : ℝ) * ‖p.1 - p'.1‖ := by
          dsimp only [hseq]; rw [hz, ← sub_mul, abs_mul, abs_of_nonneg (hind_nn p'.2)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hind_le p'.2)).trans (hφ_lip n p.1 p'.1)
        have hcost : ‖p.1 - p'.1‖ ≤ jointCost α κ p p' := by rw [jointCost_def]; simp [hz]
        exact hdiff.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hcost hc_pos.le))
      · have hdiff : |hseq n p - hseq n p'| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hh_nn n p, hh_le n p'], by linarith [hh_le n p, hh_nn n p']⟩
        have hcost : κ * Real.sqrt α ≤ jointCost α κ p p' := by rw [jointCost_def]; simp [hz]
        calc |hseq n p - hseq n p'| ≤ 1 := hdiff
          _ = (κ * Real.sqrt α)⁻¹ * (κ * Real.sqrt α) := (inv_mul_cancel₀ hcoef_pos.ne').symm
          _ ≤ c * (κ * Real.sqrt α) := mul_le_mul_of_nonneg_right (le_max_right _ _) hcoef_pos.le
          _ ≤ c * jointCost α κ p p' := mul_le_mul_of_nonneg_left hcost hc_pos.le
    have h0 := abs_integral_sub_le_wJoint hμ₁ hμ₂ (measurable_const.mul (hh_meas n)) hg_lip
    rw [hw] at h0
    simpa [← integral_const_mul, hc_pos.ne'] using
      congrArg (c * ·) (sub_eq_zero.mp (abs_nonpos_iff.mp h0))
  have htend_pt (p : E × Z) :
      Tendsto (fun n ↦ hseq n p) atTop (𝓝 ((F ×ˢ s).indicator (1 : E × Z → ℝ) p)) := by
    have hφ_lim : Tendsto (fun n ↦ φ n p.1) atTop (𝓝 (F.indicator (1 : E → ℝ) p.1)) := by
      by_cases hpF : p.1 ∈ F
      · simp only [φ, Metric.infDist_zero_of_mem hpF, mul_zero, sub_zero, zero_le_one,
          max_eq_right, Set.indicator_of_mem hpF, Pi.one_apply]
        exact tendsto_const_nhds
      · have hpos : 0 < Metric.infDist p.1 F := by
          rw [← hF.closure_eq] at hpF; exact (Metric.infDist_pos_iff_notMem_closure hFne).mp hpF
        obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist p.1 F)⁻¹
        rw [Set.indicator_of_notMem hpF]
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hprod : 1 ≤ (n : ℝ) * Metric.infDist p.1 F := by
          rw [← inv_mul_cancel₀ hpos.ne']
          exact mul_le_mul_of_nonneg_right (hN.trans_le (Nat.cast_le.mpr hn)).le hpos.le
        simp [φ, sub_nonpos.mpr hprod]
    have hprod_ind : F.indicator (1 : E → ℝ) p.1 * s.indicator (1 : Z → ℝ) p.2 =
        (F ×ˢ s).indicator (1 : E × Z → ℝ) p := by
      by_cases hpF : p.1 ∈ F <;> by_cases hps : p.2 ∈ s <;> simp [Set.mem_prod, hpF, hps]
    exact hprod_ind ▸ hφ_lim.mul tendsto_const_nhds
  have htend (μ : Measure (E × Z)) [IsProbabilityMeasure μ] : Tendsto (fun n ↦ ∫ p, hseq n p ∂μ)
      atTop (𝓝 (∫ p, (F ×ˢ s).indicator (1 : E × Z → ℝ) p ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hh_meas n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ .of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hh_nn n p)] using hh_le n p)
      (.of_forall htend_pt)
  have htend₁ := htend μ₁
  rw [show (fun n ↦ ∫ p, hseq n p ∂μ₁) = fun n ↦ ∫ p, hseq n p ∂μ₂ from
    funext hint_eq] at htend₁
  have hind_eq := tendsto_nhds_unique htend₁ (htend μ₂)
  rw [integral_indicator_one (hF.measurableSet.prod hs),
    integral_indicator_one (hF.measurableSet.prod hs)] at hind_eq
  exact (measureReal_eq_measureReal_iff).mp hind_eq

end JointMetric

end Papers.arxiv_2609_39144
