module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Esteban G. Tabak, "Constrained
   Density Estimation via Optimal Transport", arXiv:2601.06830 (v2),
   https://arxiv.org/abs/2601.06830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2601_06830.Formulation
public import Papers.arxiv_2601_06830.MultiRelu
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Multi-ReLU Dual Attainment, Differentiability, and Optimal Transport Existence

Unconditional existence of global $K$-ReLU optimal transport maps and couplings via concave
Lagrangian duality on canonical `Mathlib` and `TauCeti` carriers, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2601_06830.dualFunctional`,
  `Papers.arxiv_2601_06830.dualFunctional_le_transportCost`,
  `Papers.arxiv_2601_06830.concaveOn_dualFunctional`,
  `Papers.arxiv_2601_06830.continuous_dualFunctional`: concave Lagrangian dual functional, weak
  duality, concavity, and continuity.
* `Papers.arxiv_2601_06830.IsSlaterReluTarget`,
  `Papers.arxiv_2601_06830.IsStrictNoArbitragePrices`,
  `Papers.arxiv_2601_06830.isSlaterReluTarget_of_strictNoArbitrage`,
  `Papers.arxiv_2601_06830.isStrictNoArbitragePrices_of_open_support`: uniform Slater interior
  feasibility and explicit Dirac realization from strict no-arbitrage call prices.
* `Papers.arxiv_2601_06830.dualFunctional_le_of_slater`,
  `Papers.arxiv_2601_06830.exists_isMaxOn_dualFunctional`: anti-coercivity and dual attainment.
* `Papers.arxiv_2601_06830.hasDerivAt_dualFunctional_update`,
  `Papers.arxiv_2601_06830.expectationConstrained_dualOptimalMap_of_isMaxOn`,
  `Papers.arxiv_2601_06830.exists_kRelu_optimalMap`,
  `Papers.arxiv_2601_06830.exists_kRelu_optimalMap_of_strictNoArbitrage`,
  `Papers.arxiv_2601_06830.dualFunctional_eq_constrainedCost_of_isMaxOn`: coordinate
  differentiability of the dual functional, existence of the exact piecewise clamped-shift optimal
  transport map, and strong duality.

## Source correspondence

* `Paper_Yinan.tex` (`arXiv:2601.06830v2`):
  * Section 3.3 and Appendix C, Proposition 3 (`prop:relu_K`, lines 395–451, 1092–1482): global
    existence, piecewise clamped-shift structure, and strong duality proved via concave Lagrangian
    duality (`exists_kRelu_optimalMap`, `exists_kRelu_optimalMap_of_strictNoArbitrage`,
    `dualFunctional_eq_constrainedCost_of_isMaxOn`), replacing the flawed backward dynamic
    programming reduction.

## Formalization Notes

* See `MultiRelu.lean` and `Counterexamples.lean` for the backward dynamic programming
  discrepancies in Proposition 3 (`prop:relu_K`). This module proves the sharp global solution
  unconditionally via concave duality under uniform Slater / strict no-arbitrage feasibility.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_06830

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

/-! ### 1. Concave dual functional, integrability, weak duality, and regularity -/

section DualFunctional
variable {K : ℕ}

/-- Concave Lagrangian dual functional `∫ x, pointwiseInf ω lam x ∂ρ + ∑ k, lam k * fBar k`. -/
def dualFunctional (ρ : Measure ℝ) (ω fBar lam : Fin K → ℝ) : ℝ :=
  ∫ x, pointwiseInf ω lam x ∂ρ + ∑ k : Fin K, lam k * fBar k

/-- Defining identity for `dualFunctional`. -/
theorem dualFunctional_def (ρ : Measure ℝ) (ω fBar lam : Fin K → ℝ) :
    dualFunctional ρ ω fBar lam =
      ∫ x, pointwiseInf ω lam x ∂ρ + ∑ k : Fin K, lam k * fBar k := by rfl

private lemma integrable_id_of_moment2 {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) : Integrable id μ :=
  hμ.memLp_id.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Every `multiRelu ω k` is integrable against any finite measure with finite second moment. -/
theorem integrable_multiRelu_of_moment2 {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (ω : Fin K → ℝ) (k : Fin K) :
    Integrable (multiRelu ω k) μ := by
  refine ((integrable_id_of_moment2 hμ).norm.add (integrable_const |ω k|)).mono'
    (measurable_multiRelu ω k).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ multiRelu ω k x := by rw [multiRelu_def]; exact le_max_right _ _
  rw [Real.norm_of_nonneg hnn]
  have hle : multiRelu ω k x ≤ |x - ω k| := by
    rw [multiRelu_def]; exact max_le (le_abs_self _) (abs_nonneg _)
  exact hle.trans (abs_sub x (ω k))

private lemma pointwiseInf_eq_comp_dualOptimalMap (ω lam : Fin K → ℝ) :
    pointwiseInf ω lam = fun x ↦ pointwiseObj ω lam x (dualOptimalMap ω lam x) :=
  funext fun x ↦ (dualOptimalMap_eq_pointwiseInf ω lam x).symm

private lemma measurable_pointwiseInf (ω lam : Fin K → ℝ) : Measurable (pointwiseInf ω lam) := by
  rw [pointwiseInf_eq_comp_dualOptimalMap ω lam]; simp_rw [pointwiseObj_def]
  exact (((measurable_dualOptimalMap ω lam).sub measurable_id).pow_const 2).div_const 2 |>.sub
    ((continuous_lagrangianPot ω lam).measurable.comp (measurable_dualOptimalMap ω lam))

private lemma multiRelu_dualOptimalMap_le (ω lam : Fin K → ℝ) (k : Fin K) (x : ℝ) :
    multiRelu ω k (dualOptimalMap ω lam x) ≤ |x| + 2 * ∑ j : Fin K, |lam j| + |ω k| := by
  set y := dualOptimalMap ω lam x
  have hyx := abs_dualOptimalMap_sub_le ω lam x
  have hmr : multiRelu ω k y ≤ |y - ω k| := by
    rw [multiRelu_def]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hy0 : |y| ≤ |x| + 2 * ∑ j : Fin K, |lam j| := by
    linarith [abs_sub_abs_le_abs_sub y x]
  exact hmr.trans ((abs_sub y (ω k)).trans (by linarith))

private lemma integrable_multiRelu_dualOptimalMap {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω lam : Fin K → ℝ) (k : Fin K) :
    Integrable (fun x ↦ multiRelu ω k (dualOptimalMap ω lam x)) ρ := by
  set C : ℝ := 2 * ∑ j : Fin K, |lam j| + |ω k|
  refine ((integrable_id_of_moment2 hρ).norm.add (integrable_const C)).mono'
    ((measurable_multiRelu ω k).comp (measurable_dualOptimalMap ω lam)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ multiRelu ω k (dualOptimalMap ω lam x) := by
    rw [multiRelu_def]; exact le_max_right _ _
  rw [Real.norm_of_nonneg hnn]
  simp only [Pi.add_apply, id_eq, Real.norm_eq_abs, C]
  exact (multiRelu_dualOptimalMap_le ω lam k x).trans (by linarith)

/-- `pointwiseInf ω lam` is integrable against any finite measure with finite second moment. -/
theorem integrable_pointwiseInf {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω lam : Fin K → ℝ) :
    Integrable (pointwiseInf ω lam) ρ := by
  set L : ℝ := ∑ k : Fin K, |lam k|
  refine ((((integrable_id_of_moment2 hρ).norm.const_mul L).add
    (integrable_const (|lagrangianPot ω lam 0| + L ^ 2 / 2))).mono'
    (measurable_pointwiseInf ω lam).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  have hup : pointwiseInf ω lam x ≤ -lagrangianPot ω lam x := by
    have hle := pointwiseInf_le ω lam x x
    rwa [pointwiseObj_def, sub_self, zero_pow two_ne_zero, zero_div, zero_sub] at hle
  have hlo : -lagrangianPot ω lam x - L ^ 2 / 2 ≤ pointwiseInf ω lam x := by
    rw [← dualOptimalMap_eq_pointwiseInf ω lam x, pointwiseObj_def]
    have hpot := (le_abs_self _).trans (abs_lagrangianPot_sub_le ω lam (dualOptimalMap ω lam x) x)
    have hsq : 0 ≤ (|dualOptimalMap ω lam x - x| - L) ^ 2 / 2 := by positivity
    rw [sub_sq, sq_abs] at hsq; linarith
  have hpot0 : |lagrangianPot ω lam x| ≤ L * |x| + |lagrangianPot ω lam 0| := by
    have h1 := abs_lagrangianPot_sub_le ω lam x 0
    rw [sub_zero] at h1
    linarith [abs_sub_abs_le_abs_sub (lagrangianPot ω lam x) (lagrangianPot ω lam 0)]
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply, id_eq, Real.norm_eq_abs]
  constructor
  · linarith [neg_le_abs (lagrangianPot ω lam x), le_abs_self (lagrangianPot ω lam x)]
  · linarith [neg_le_abs (lagrangianPot ω lam x), show 0 ≤ L ^ 2 / 2 by positivity]

/-- **Weak duality (coupling level)**: for any feasible `ν`, any coupling `π` of `ρ` and `ν`,
and any `lam`, `dualFunctional ρ ω fBar lam` never exceeds the half-squared coupling cost. -/
theorem dualFunctional_le_couplingCost {ρ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ρ] (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar lam : Fin K → ℝ}
    (hν : ExpectationConstrained (multiRelu ω) fBar ν) (hπ : TauCeti.IsCoupling π ρ ν) :
    ENNReal.ofReal (dualFunctional ρ ω fBar lam) ≤
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2) ∂π := by
  by_cases htop : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2) ∂π = ⊤
  · simp [htop]
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hπ_cost : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2 / 2) π :=
    ⟨(((measurable_fst.sub measurable_snd).pow_const 2).div_const 2).aestronglyMeasurable,
      (lt_top_iff_ne_top.mpr htop).trans_le' (le_of_eq <| lintegral_congr fun z ↦ by
        rw [Real.eNorm_eq_ofReal (by positivity)])⟩
  have hπ_inf : Integrable (fun z : ℝ × ℝ ↦ pointwiseInf ω lam z.1) π :=
    hπ.measurePreserving_fst.integrable_comp_of_integrable (integrable_pointwiseInf hρ ω lam)
  have hterm : ∀ k : Fin K, Integrable (fun z : ℝ × ℝ ↦ lam k * multiRelu ω k z.2) π := fun k ↦
    hπ.measurePreserving_snd.integrable_comp_of_integrable ((hν.integrable k).const_mul (lam k))
  have hπ_pot : Integrable (fun z : ℝ × ℝ ↦ lagrangianPot ω lam z.2) π := by
    simp_rw [lagrangianPot_def]; exact integrable_finsetSum _ fun k _ ↦ hterm k
  have hmono : ∫ z : ℝ × ℝ, pointwiseInf ω lam z.1 ∂π ≤
      ∫ z : ℝ × ℝ, ((z.1 - z.2) ^ 2 / 2 - lagrangianPot ω lam z.2) ∂π :=
    integral_mono hπ_inf (hπ_cost.sub hπ_pot) fun z ↦ by
      have hle := pointwiseInf_le ω lam z.1 z.2
      rwa [pointwiseObj_def, sub_sq_comm z.2 z.1] at hle
  have hfst_int : ∫ z : ℝ × ℝ, pointwiseInf ω lam z.1 ∂π = ∫ x, pointwiseInf ω lam x ∂ρ := by
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_pointwiseInf ω lam).aestronglyMeasurable]
    exact congrArg (integral · (pointwiseInf ω lam)) hπ.fst_eq
  have hpot_int : ∫ z : ℝ × ℝ, lagrangianPot ω lam z.2 ∂π = ∑ k : Fin K, lam k * fBar k := by
    simp_rw [lagrangianPot_def]
    rw [integral_finsetSum _ fun k _ ↦ hterm k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← integral_map measurable_snd.aemeasurable
      (measurable_multiRelu ω k).aestronglyMeasurable]
    change lam k * ∫ y, multiRelu ω k y ∂π.snd = _
    rw [hπ.snd_eq, hν.integral_eq k]
  rw [hfst_int, integral_sub hπ_cost hπ_pot, hpot_int] at hmono
  rw [dualFunctional_def]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hπ_cost (.of_forall fun _ ↦ by positivity))

/-- **Weak duality (Kantorovich transport cost level)**. -/
theorem dualFunctional_le_transportCost {ρ ν : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar lam : Fin K → ℝ}
    (hν : ExpectationConstrained (multiRelu ω) fBar ν) :
    ENNReal.ofReal (dualFunctional ρ ω fBar lam) ≤
      TauCeti.transportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2)) ρ ν :=
  TauCeti.le_transportCost fun _ hπ ↦ dualFunctional_le_couplingCost hρ hν hπ

/-- Concavity of `dualFunctional ρ ω fBar` on `Fin K → ℝ`. -/
theorem concaveOn_dualFunctional {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω fBar : Fin K → ℝ) :
    ConcaveOn ℝ (Set.univ : Set (Fin K → ℝ)) (dualFunctional ρ ω fBar) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  set lam : Fin K → ℝ := a • lam₁ + b • lam₂
  have hpt : ∀ x : ℝ, a * pointwiseInf ω lam₁ x + b * pointwiseInf ω lam₂ x ≤
      pointwiseInf ω lam x := fun x ↦ by
    set y : ℝ := dualOptimalMap ω lam x
    have h1 := pointwiseInf_le ω lam₁ x y
    have h2 := pointwiseInf_le ω lam₂ x y
    have haff : a * pointwiseObj ω lam₁ x y + b * pointwiseObj ω lam₂ x y =
        pointwiseObj ω lam x y := by
      simp only [pointwiseObj_def, lagrangianPot_def, lam, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mul_sub, Finset.mul_sum]
      have hsum : ∑ k : Fin K, a * (lam₁ k * multiRelu ω k y) +
          ∑ k : Fin K, b * (lam₂ k * multiRelu ω k y) =
          ∑ k : Fin K, (a * lam₁ k + b * lam₂ k) * multiRelu ω k y := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith [show (a + b) * ((y - x) ^ 2 / 2) = (y - x) ^ 2 / 2 by rw [hab, one_mul]]
    rw [← dualOptimalMap_eq_pointwiseInf ω lam x]; nlinarith
  have hi1 := (integrable_pointwiseInf hρ ω lam₁).const_mul a
  have hi2 := (integrable_pointwiseInf hρ ω lam₂).const_mul b
  have hint : a * ∫ x, pointwiseInf ω lam₁ x ∂ρ + b * ∫ x, pointwiseInf ω lam₂ x ∂ρ ≤
      ∫ x, pointwiseInf ω lam x ∂ρ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    exact integral_mono (hi1.add hi2) (integrable_pointwiseInf hρ ω lam) hpt
  have hlin : a * ∑ k : Fin K, lam₁ k * fBar k + b * ∑ k : Fin K, lam₂ k * fBar k =
      ∑ k : Fin K, lam k * fBar k := by
    simp only [lam, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [smul_eq_mul, dualFunctional_def]; linarith

/-- Continuity of `dualFunctional ρ ω fBar` on `Fin K → ℝ`. -/
theorem continuous_dualFunctional {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω fBar : Fin K → ℝ) :
    Continuous (dualFunctional ρ ω fBar) := by
  have hcont_int : Continuous fun lam : Fin K → ℝ ↦ ∫ x, pointwiseInf ω lam x ∂ρ := by
    rw [continuous_iff_continuousAt]; intro lam₀
    set C₀ : ℝ := 2 * ∑ j : Fin K, (|lam₀ j| + 1)
    let bound : ℝ → ℝ := fun x ↦ ∑ k : Fin K, (|x| + C₀ + |ω k|)
    have hbound_int : Integrable bound ρ := integrable_finsetSum _ fun k _ ↦
      ((integrable_id_of_moment2 hρ).norm.add (integrable_const (C₀ + |ω k|))).congr
        (.of_forall fun x ↦ by simp [add_assoc])
    have hdiff_le : ∀ (a b : Fin K → ℝ), (∀ j, |b j| ≤ |lam₀ j| + 1) → ∀ x : ℝ,
        pointwiseInf ω a x - pointwiseInf ω b x ≤ ‖a - b‖ * bound x := fun a b hb x ↦ by
      set y := dualOptimalMap ω b x
      have h1 := pointwiseInf_le ω a x y
      have hb_eq : pointwiseInf ω b x = pointwiseObj ω b x y :=
        (dualOptimalMap_eq_pointwiseInf ω b x).symm
      rw [hb_eq]
      rw [pointwiseObj_def, lagrangianPot_def] at h1 ⊢
      have hsum : ∑ k : Fin K, (b k - a k) * multiRelu ω k y ≤ ‖a - b‖ * bound x := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        have hmk_nn : 0 ≤ multiRelu ω k y := by rw [multiRelu_def]; exact le_max_right _ _
        have hab_k : b k - a k ≤ ‖a - b‖ := by
          have := norm_le_pi_norm (a - b) k; rw [Pi.sub_apply, Real.norm_eq_abs] at this
          linarith [neg_le_abs (a k - b k)]
        have hy_bd : multiRelu ω k y ≤ |x| + C₀ + |ω k| :=
          (multiRelu_dualOptimalMap_le ω b k x).trans (by
            have : ∑ j : Fin K, |b j| ≤ ∑ j : Fin K, (|lam₀ j| + 1) :=
              Finset.sum_le_sum fun j _ ↦ hb j
            dsimp [C₀]; linarith)
        exact (mul_le_mul_of_nonneg_right hab_k hmk_nn).trans
          (mul_le_mul_of_nonneg_left hy_bd (norm_nonneg _))
      linarith [show ∑ k : Fin K, b k * multiRelu ω k y - ∑ k : Fin K, a k * multiRelu ω k y =
          ∑ k : Fin K, (b k - a k) * multiRelu ω k y by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [Metric.continuousAt_iff]; intro ε hε
    set I : ℝ := ∫ x, bound x ∂ρ
    have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ Finset.sum_nonneg fun k _ ↦ by positivity
    refine ⟨min 1 (ε / (I + 1)), lt_min one_pos (div_pos hε (by positivity)), fun {lam} hlt ↦ ?_⟩
    have hle1 : ∀ j : Fin K, |lam j| ≤ |lam₀ j| + 1 := fun j ↦ by
      have h1 : |lam j - lam₀ j| ≤ 1 := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using
          (norm_le_pi_norm (lam - lam₀) j).trans (hlt.le.trans (min_le_left _ _))
      linarith [abs_sub_abs_le_abs_sub (lam j) (lam₀ j)]
    have hpt : ∀ x : ℝ, |pointwiseInf ω lam x - pointwiseInf ω lam₀ x| ≤ ‖lam - lam₀‖ * bound x :=
      fun x ↦ abs_le.mpr ⟨by
        have hs := hdiff_le lam₀ lam hle1 x; rw [norm_sub_rev] at hs; linarith,
        hdiff_le lam lam₀ (fun j ↦ by linarith [abs_nonneg (lam₀ j)]) x⟩
    have hlip : |(∫ x, pointwiseInf ω lam x ∂ρ) - (∫ x, pointwiseInf ω lam₀ x ∂ρ)| ≤
        ‖lam - lam₀‖ * I := by
      rw [← integral_sub (integrable_pointwiseInf hρ ω lam) (integrable_pointwiseInf hρ ω lam₀)]
      exact abs_integral_le_integral_abs.trans ((integral_mono
        ((integrable_pointwiseInf hρ ω lam).sub (integrable_pointwiseInf hρ ω lam₀)).abs
        (hbound_int.const_mul _) hpt).trans_eq (integral_const_mul _ _))
    rw [Real.dist_eq]
    have hnorm : ‖lam - lam₀‖ < ε / (I + 1) := by
      rw [← dist_eq_norm]; exact hlt.trans_le (min_le_right _ _)
    calc |(∫ x, pointwiseInf ω lam x ∂ρ) - (∫ x, pointwiseInf ω lam₀ x ∂ρ)|
      _ ≤ ‖lam - lam₀‖ * (I + 1) :=
          hlip.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
      _ < (ε / (I + 1)) * (I + 1) := mul_lt_mul_of_pos_right hnorm (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  rw [show dualFunctional ρ ω fBar = fun lam ↦ ∫ x, pointwiseInf ω lam x ∂ρ +
      ∑ k : Fin K, lam k * fBar k from funext (dualFunctional_def ρ ω fBar)]
  exact hcont_int.add (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul continuous_const)

end DualFunctional

/-! ### 2. Uniform Slater condition and strict no-arbitrage realization -/

section SlaterAndNoArbitrage
variable {K : ℕ}

/-- Uniform Slater interior feasibility for $K$-ReLU targets: some `r > 0` allows every
perturbation `fBar ± r e_k` to be realized by a probability law with finite second moment. -/
def IsSlaterReluTarget (ω fBar : Fin K → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ (k : Fin K) (s : Bool), ∃ μ : Measure ℝ,
    TauCeti.HasFiniteMoment 2 μ ∧
    ExpectationConstrained (multiRelu ω)
      (Function.update fBar k (fBar k + if s then r else -r)) μ

/-- Defining identity for `IsSlaterReluTarget`. -/
theorem isSlaterReluTarget_def (ω fBar : Fin K → ℝ) :
    IsSlaterReluTarget ω fBar = (∃ r : ℝ, 0 < r ∧ ∀ (k : Fin K) (s : Bool), ∃ μ : Measure ℝ,
      TauCeti.HasFiniteMoment 2 μ ∧ ExpectationConstrained (multiRelu ω)
        (Function.update fBar k (fBar k + if s then r else -r)) μ) := by rfl

/-- Characterization of `IsSlaterReluTarget`. -/
theorem isSlaterReluTarget_iff (ω fBar : Fin K → ℝ) :
    IsSlaterReluTarget ω fBar ↔ ∃ r : ℝ, 0 < r ∧ ∀ (k : Fin K) (s : Bool), ∃ μ : Measure ℝ,
      TauCeti.HasFiniteMoment 2 μ ∧ ExpectationConstrained (multiRelu ω)
        (Function.update fBar k (fBar k + if s then r else -r)) μ := Iff.rfl

/-- Strict no-arbitrage conditions for call-option targets `fBar` at strikes `ω`: positive tail
`0 < fBar (K - 1)`, call-spread slopes in `(0, 1)`, and strictly decreasing consecutive slopes. -/
def IsStrictNoArbitragePrices (ω fBar : Fin K → ℝ) : Prop :=
  ∃ hK : 0 < K, 0 < fBar ⟨K - 1, Nat.sub_lt hK one_pos⟩ ∧
    (∀ (k : ℕ) (hk : k + 1 < K),
      0 < (fBar ⟨k, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 1, hk⟩) /
          (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
      (fBar ⟨k, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 1, hk⟩) /
          (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) < 1) ∧
    (∀ (k : ℕ) (hk : k + 2 < K),
      (fBar ⟨k + 1, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 2, hk⟩) /
          (ω ⟨k + 2, hk⟩ - ω ⟨k + 1, Nat.lt_of_succ_lt hk⟩) <
      (fBar ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩ - fBar ⟨k + 1, Nat.lt_of_succ_lt hk⟩) /
          (ω ⟨k + 1, Nat.lt_of_succ_lt hk⟩ -
            ω ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩))

/-- Defining identity for `IsStrictNoArbitragePrices`. -/
theorem isStrictNoArbitragePrices_def (ω fBar : Fin K → ℝ) :
    IsStrictNoArbitragePrices ω fBar = (∃ hK : 0 < K, 0 < fBar ⟨K - 1, Nat.sub_lt hK one_pos⟩ ∧
      (∀ (k : ℕ) (hk : k + 1 < K),
        0 < (fBar ⟨k, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 1, hk⟩) /
            (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
        (fBar ⟨k, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 1, hk⟩) /
            (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) < 1) ∧
      (∀ (k : ℕ) (hk : k + 2 < K),
        (fBar ⟨k + 1, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 2, hk⟩) /
            (ω ⟨k + 2, hk⟩ - ω ⟨k + 1, Nat.lt_of_succ_lt hk⟩) <
        (fBar ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩ -
            fBar ⟨k + 1, Nat.lt_of_succ_lt hk⟩) /
          (ω ⟨k + 1, Nat.lt_of_succ_lt hk⟩ -
            ω ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩))) := by rfl

/-- Characterization of `IsStrictNoArbitragePrices`. -/
theorem isStrictNoArbitragePrices_iff (ω fBar : Fin K → ℝ) :
    IsStrictNoArbitragePrices ω fBar ↔ (∃ hK : 0 < K, 0 < fBar ⟨K - 1, Nat.sub_lt hK one_pos⟩ ∧
      (∀ (k : ℕ) (hk : k + 1 < K),
        0 < (fBar ⟨k, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 1, hk⟩) /
            (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
        (fBar ⟨k, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 1, hk⟩) /
            (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) < 1) ∧
      (∀ (k : ℕ) (hk : k + 2 < K),
        (fBar ⟨k + 1, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 2, hk⟩) /
            (ω ⟨k + 2, hk⟩ - ω ⟨k + 1, Nat.lt_of_succ_lt hk⟩) <
        (fBar ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩ -
            fBar ⟨k + 1, Nat.lt_of_succ_lt hk⟩) /
          (ω ⟨k + 1, Nat.lt_of_succ_lt hk⟩ -
            ω ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩))) := Iff.rfl

private lemma sum_Ico_sub_pred {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) (v : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico a (b + 1), (v (j - 1) - v j) = v (a - 1) - v b := by
  induction b with
  | zero =>
    have : a = 1 := by omega
    subst this
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt),
        Nat.add_sub_cancel]; ring

private lemma abel_sum_multiRelu (hK : 0 < K) {ω : Fin K → ℝ} (hω : Monotone ω)
    {M : ℝ} {ωExt : ℕ → ℝ} (hωExt : ∀ (j : ℕ) (hj : j < K), ωExt j = ω ⟨j, hj⟩)
    (hωExtK : ωExt K = M) (hM : ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ ≤ M)
    {u : ℕ → ℝ} (huK : u (K + 1) = 0) (m : Fin K) :
    ∑ j : Fin (K + 1), (u j.1 - u (j.1 + 1)) * multiRelu ω m (ωExt j.1) =
      ∑ j ∈ Finset.Ico (m.1 + 1) (K + 1), u j * (ωExt j - ωExt (j - 1)) := by
  have hmK : m.1 < K := m.isLt
  let g : ℕ → ℝ := fun j ↦ multiRelu ω m (ωExt j)
  have hg0 : g 0 = 0 := by
    simp only [g, hωExt 0 hK]
    exact multiRelu_eq_zero_of_le (hω (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hωExt_mono : MonotoneOn ωExt (Set.Iic K) := by
    intro a ha b hb hab; rw [Set.mem_Iic] at ha hb
    by_cases haK : a < K <;> by_cases hbK : b < K
    · rw [hωExt a haK, hωExt b hbK]; exact hω (Fin.mk_le_mk.mpr hab)
    · have hb_eq : b = K := by omega
      rw [hωExt a haK, hb_eq, hωExtK]; exact (hω (Fin.mk_le_mk.mpr (by omega))).trans hM
    · exfalso; omega
    · have ha_eq : a = K := by omega
      have hb_eq : b = K := by omega
      rw [ha_eq, hb_eq]
  have hsplit : ∑ j : Fin (K + 1), (u j.1 - u (j.1 + 1)) * g j.1 =
      ∑ j ∈ Finset.Ico 1 (K + 1), u j * (g j - g (j - 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (u j - u (j + 1)) * g j)]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ j ∈ Finset.range (K + 1), u j * g j =
        u 0 * g 0 + ∑ j ∈ Finset.Ico 1 (K + 1), u j * g j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K)]
    have h2 : ∑ j ∈ Finset.range (K + 1), u (j + 1) * g j =
        ∑ j ∈ Finset.Ico 1 (K + 1), u j * g (j - 1) + u (K + 1) * g K := by
      have hshift : ∑ j ∈ Finset.range (K + 1), u (j + 1) * g j =
          ∑ j ∈ Finset.Ico 1 (K + 2), u j * g (j - 1) := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_add' (fun j ↦ u j * g (j - 1)) 0 (K + 1) 1]
        simp
      rw [hshift, Finset.sum_Ico_succ_top (by omega), Nat.add_sub_cancel]
    rw [h1, h2, hg0, mul_zero, zero_add, huK, zero_mul, add_zero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, ← Finset.sum_Ico_consecutive (f := fun j ↦ u j * (g j - g (j - 1)))
    (m := 1) (n := m.1 + 1) (k := K + 1) (by omega) (by omega)]
  have hzero : ∑ j ∈ Finset.Ico 1 (m.1 + 1), u j * (g j - g (j - 1)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
    have hj_le : ωExt j ≤ ω m := by
      rw [hωExt j (by omega)]; exact hω (Fin.mk_le_mk.mpr (by omega))
    have hjm_le : ωExt (j - 1) ≤ ω m :=
      (hωExt_mono (show j - 1 ≤ K by omega) (show j ≤ K by omega) (Nat.sub_le j 1)).trans hj_le
    simp [g, multiRelu_eq_zero_of_le hj_le, multiRelu_eq_zero_of_le hjm_le]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Ico] at hj
  have hm_le : ω m ≤ ωExt (j - 1) := by
    rw [hωExt (j - 1) (by omega)]; exact hω (Fin.mk_le_mk.mpr (by omega))
  have hm_le' : ω m ≤ ωExt j :=
    hm_le.trans (hωExt_mono (show j - 1 ≤ K by omega) (show j ≤ K by omega) (Nat.sub_le j 1))
  simp only [g, multiRelu_eq_sub_of_le hm_le', multiRelu_eq_sub_of_le hm_le]; ring

/-- **Strict no-arbitrage implies uniform Slater feasibility**, realized explicitly by finite
convex combinations of Dirac measures supported on `{ω 0, ..., ω (K - 1), M}`. -/
theorem isSlaterReluTarget_of_strictNoArbitrage {ω fBar : Fin K → ℝ}
    (hω : StrictMono ω) (hna : IsStrictNoArbitragePrices ω fBar) :
    IsSlaterReluTarget ω fBar := by
  rcases hna with ⟨hK, hfK, hslope, hdec⟩
  let qLast : ℝ := if h1 : 1 < K then
    (fBar ⟨K - 2, by omega⟩ - fBar ⟨K - 1, Nat.sub_lt hK one_pos⟩) /
      (ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ - ω ⟨K - 2, by omega⟩) else 1
  have hqLast_pos : 0 < qLast := by
    by_cases h1 : 1 < K
    · simp only [qLast, h1, ↓reduceDIte]
      have hidx2 : (⟨K - 1, Nat.sub_lt hK one_pos⟩ : Fin K) = ⟨K - 2 + 1, by omega⟩ := by
        ext; dsimp; omega
      simpa [hidx2] using (hslope (K - 2) (by omega)).1
    · simp [qLast, h1]
  let ωK := ω ⟨K - 1, Nat.sub_lt hK one_pos⟩
  let fK := fBar ⟨K - 1, Nat.sub_lt hK one_pos⟩
  let M : ℝ := ωK + 2 * fK / qLast
  have hM_gt : ωK < M := lt_add_of_pos_right _ (by positivity)
  let ωExt : ℕ → ℝ := fun j ↦ if hj : j < K then ω ⟨j, hj⟩ else M
  have hωExt : ∀ (j : ℕ) (hj : j < K), ωExt j = ω ⟨j, hj⟩ := fun j hj ↦ by simp [ωExt, hj]
  have hωExtK : ωExt K = M := by simp [ωExt]
  have hΔpos : ∀ j, 1 ≤ j → j ≤ K → 0 < ωExt j - ωExt (j - 1) := fun j hj1 hjK ↦ by
    by_cases hjlt : j < K
    · rw [hωExt j hjlt, hωExt (j - 1) (by omega)]
      exact sub_pos.mpr (hω (Fin.mk_lt_mk.mpr (by omega)))
    · have hj_eq : j = K := by omega
      rw [hj_eq, hωExtK, hωExt (K - 1) (Nat.sub_lt hK one_pos)]; exact sub_pos.mpr hM_gt
  let uBase : ℕ → ℝ := fun j ↦ if j = 0 then 1
    else if hj : j < K then
      (fBar ⟨j - 1, by omega⟩ - fBar ⟨j, hj⟩) / (ω ⟨j, hj⟩ - ω ⟨j - 1, by omega⟩)
    else if j = K then fK / (M - ωK) else 0
  have huBaseK_eq : uBase K = qLast / 2 := by
    simp only [uBase, Nat.ne_of_gt hK, ↓reduceIte, lt_irrefl K, ↓reduceDIte]
    rw [show M - ωK = 2 * fK / qLast by simp [M]]
    field_simp [hfK.ne', hqLast_pos.ne']
    rw [div_self hfK.ne']
  let p : ℕ → ℝ := fun j ↦ uBase j - uBase (j + 1)
  have hp_pos : ∀ j : Fin (K + 1), 0 < p j.1 := fun ⟨j, hj⟩ ↦ by
    dsimp only [p]
    by_cases hj0 : j = 0
    · subst hj0; by_cases h1 : 1 < K
      · simp only [uBase, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, h1,
          ↓reduceDIte, Nat.sub_self]; exact sub_pos.mpr (hslope 0 h1).2
      · have hK1 : K = 1 := by omega
        have hu1 : uBase 1 = qLast / 2 := by simpa [hK1] using huBaseK_eq
        have hq1 : qLast = 1 := by simp [qLast, h1]
        have hu0 : uBase 0 = 1 := by simp [uBase]
        rw [zero_add, hu0, hu1, hq1]; norm_num
    · by_cases hjlt : j + 1 < K
      · simp only [uBase, hj0, ↓reduceIte, Nat.lt_of_succ_lt hjlt, ↓reduceDIte,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, hjlt, Nat.add_sub_cancel]
        have h1 : (⟨j - 1 + 1, by omega⟩ : Fin K) = ⟨j, Nat.lt_of_succ_lt hjlt⟩ := by
          ext; dsimp; omega
        have h2 : (⟨j - 1 + 2, by omega⟩ : Fin K) = ⟨j + 1, hjlt⟩ := by ext; dsimp; omega
        simpa [h1, h2] using hdec (j - 1) (by omega)
      · by_cases hjK : j = K
        · rw [hjK, huBaseK_eq, show uBase (K + 1) = 0 by
            simp [uBase, show ¬K + 1 < K by omega], sub_zero]
          positivity
        · have hj_eq : j = K - 1 := by omega
          have h1 : 1 < K := by omega
          have hu_jm : uBase (K - 1) = qLast := by
            simp only [uBase, show K - 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_lt hK one_pos,
              ↓reduceDIte, qLast, h1]
            rw [show (⟨K - 1 - 1, by omega⟩ : Fin K) = ⟨K - 2, by omega⟩ by ext; dsimp; omega]
          rw [hj_eq, show K - 1 + 1 = K by omega, hu_jm, huBaseK_eq]; linarith
  let uPert : Fin K → ℕ → ℝ := fun k j ↦ if j = 0 then 0 else if j ≤ K then
    ((if j - 1 = k.1 then (1 : ℝ) else 0) - (if j = k.1 then (1 : ℝ) else 0)) /
      (ωExt j - ωExt (j - 1)) else 0
  let d : Fin K → ℕ → ℝ := fun k j ↦ uPert k j - uPert k (j + 1)
  let fExt : ℕ → ℝ := fun j ↦ if hj : j < K then fBar ⟨j, hj⟩ else 0
  have huK1_base : uBase (K + 1) = 0 := by simp [uBase, show ¬K + 1 < K by omega]
  have hp_sum : ∑ j : Fin (K + 1), p j.1 = 1 := by
    rw [Fin.sum_univ_eq_sum_range]
    simpa [p, show uBase 0 = 1 by simp [uBase], huK1_base] using
      Finset.sum_range_sub' uBase (K + 1)
  have hd_sum : ∀ k : Fin K, ∑ j : Fin (K + 1), d k j.1 = 0 := fun k ↦ by
    rw [Fin.sum_univ_eq_sum_range]
    simpa [d, show uPert k 0 = 0 by simp [uPert],
      show uPert k (K + 1) = 0 by simp [uPert, show ¬K + 1 ≤ K by omega]] using
      Finset.sum_range_sub' (uPert k) (K + 1)
  have hp_eval : ∀ m : Fin K, ∑ j : Fin (K + 1), p j.1 * multiRelu ω m (ωExt j.1) = fBar m :=
    fun m ↦ by
      rw [abel_sum_multiRelu hK hω.monotone hωExt hωExtK hM_gt.le huK1_base m]
      have hterm : ∀ j ∈ Finset.Ico (m.1 + 1) (K + 1),
          uBase j * (ωExt j - ωExt (j - 1)) = fExt (j - 1) - fExt j := fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        by_cases hjlt : j < K
        · have hj1 : j - 1 < K := by omega
          simp only [uBase, show j ≠ 0 by omega, ↓reduceIte, hjlt, ↓reduceDIte, fExt, hj1]
          rw [hωExt j hjlt, hωExt (j - 1) hj1,
            div_mul_cancel₀ _ (sub_ne_zero.mpr (hω (Fin.mk_lt_mk.mpr (by omega))).ne')]
        · have hj_eq : j = K := by omega
          rw [hj_eq, show uBase K = fK / (M - ωK) by simp [uBase, Nat.ne_of_gt hK],
            hωExtK, hωExt (K - 1) (Nat.sub_lt hK one_pos),
            div_mul_cancel₀ _ (sub_pos.mpr hM_gt).ne']
          simp [fExt, Nat.sub_lt hK one_pos, fK]
      rw [Finset.sum_congr rfl hterm, sum_Ico_sub_pred (by omega) (by omega)]
      simp [fExt, m.isLt]
  have hd_eval : ∀ k m : Fin K, ∑ j : Fin (K + 1), d k j.1 * multiRelu ω m (ωExt j.1) =
      if m = k then 1 else 0 := fun k m ↦ by
    have huK1 : uPert k (K + 1) = 0 := by simp [uPert, show ¬K + 1 ≤ K by omega]
    rw [abel_sum_multiRelu hK hω.monotone hωExt hωExtK hM_gt.le huK1 m]
    have hterm : ∀ j ∈ Finset.Ico (m.1 + 1) (K + 1), uPert k j * (ωExt j - ωExt (j - 1)) =
        (if j - 1 = k.1 then (1 : ℝ) else 0) - (if j = k.1 then (1 : ℝ) else 0) := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      simp only [uPert, show j ≠ 0 by omega, ↓reduceIte, show j ≤ K by omega]
      exact div_mul_cancel₀ _ (hΔpos j (by omega) (by omega)).ne'
    rw [Finset.sum_congr rfl hterm,
      sum_Ico_sub_pred (by omega) (by omega) (fun i ↦ if i = k.1 then (1 : ℝ) else 0)]
    simp [k.isLt.ne', Fin.ext_iff]
  let pMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (K + 1) ↦ p j.1
  have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hp_pos j
  let D : ℝ := 1 + ∑ k : Fin K, ∑ j : Fin (K + 1), |d k j.1|
  have hD_pos : 0 < D := by
    have hnn : 0 ≤ ∑ k : Fin K, ∑ j : Fin (K + 1), |d k j.1| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let r : ℝ := pMin / (2 * D)
  refine ⟨r, by positivity, fun k s ↦ ?_⟩
  let sgn : ℝ := if s then r else -r
  let w : Fin (K + 1) → ℝ := fun j ↦ p j.1 + sgn * d k j.1
  have hw_pos : ∀ j : Fin (K + 1), 0 < w j := fun j ↦ by
    have hpj : pMin ≤ p j.1 := Finset.inf'_le _ (Finset.mem_univ j)
    have hdk : |d k j.1| ≤ D := by
      have h1 : |d k j.1| ≤ ∑ j' : Fin (K + 1), |d k j'.1| :=
        Finset.single_le_sum (fun j' _ ↦ abs_nonneg (d k j'.1)) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin (K + 1), |d k j'.1| ≤ ∑ k' : Fin K, ∑ j' : Fin (K + 1), |d k' j'.1| :=
        Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin (K + 1), |d k' j'.1|)
          (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _) (Finset.mem_univ k)
      linarith
    have hsgn : |sgn| = r := by
      by_cases hs : s <;> simp [sgn, hs, abs_of_pos (by positivity : 0 < r)]
    have hbd : |sgn * d k j.1| ≤ pMin / 2 := by
      rw [abs_mul, hsgn]
      calc r * |d k j.1| ≤ r * D := mul_le_mul_of_nonneg_left hdk (by positivity)
        _ = pMin / 2 := by dsimp [r]; field_simp [hD_pos.ne']
    linarith [neg_le_abs (sgn * d k j.1)]
  have hw_sum : ∑ j : Fin (K + 1), w j = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hd_sum, mul_zero, add_zero]
  let μ : Measure ℝ :=
    Measure.sum fun j : Fin (K + 1) ↦ ENNReal.ofReal (w j) • Measure.dirac (ωExt j.1)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hw_pos j).le, hw_sum, ENNReal.ofReal_one]
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ := by
    let S : Finset ℝ := Finset.univ.image fun j : Fin (K + 1) ↦ ωExt j.1
    refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) 0 (ae_iff.mpr ?_)
    rw [show {a : ℝ | a ∉ S} = (S : Set ℝ)ᶜ from rfl,
      Measure.sum_apply _ S.measurableSet.compl, tsum_fintype]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmem : ωExt j.1 ∈ (S : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hnotmem : ωExt j.1 ∉ (S : Set ℝ)ᶜ := Set.notMem_compl_iff.mpr hmem
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ S.measurableSet.compl,
      Set.indicator_of_notMem hnotmem, mul_zero]
  refine ⟨μ, hμ_mom, hμ_prob, fun m ↦ integrable_multiRelu_of_moment2 hμ_mom ω m, fun m ↦ ?_⟩
  rw [integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  simp_rw [ENNReal.toReal_ofReal (hw_pos _).le, smul_eq_mul]
  dsimp only [w]
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hp_eval, hd_eval]
  by_cases hmk : m = k
  · subst hmk; simp [sgn]
  · simp [hmk]

/-- Any probability measure satisfying `ExpectationConstrained (multiRelu ω) fBar ν` whose
open support hits `(-∞, ω 0)`, each `(ω k, ω (k+1))`, and `(ω (K-1), ∞)` yields strict
no-arbitrage prices. -/
theorem isStrictNoArbitragePrices_of_open_support (hK : 0 < K) {ω fBar : Fin K → ℝ}
    (hω : StrictMono ω) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ExpectationConstrained (multiRelu ω) fBar ν)
    (hlo : 0 < ν (Set.Iio (ω ⟨0, hK⟩)))
    (hmid : ∀ (k : ℕ) (hk : k + 1 < K),
      0 < ν (Set.Ioo (ω ⟨k, Nat.lt_of_succ_lt hk⟩) (ω ⟨k + 1, hk⟩)))
    (hhi : 0 < ν (Set.Ioi (ω ⟨K - 1, Nat.sub_lt hK one_pos⟩))) :
    IsStrictNoArbitragePrices ω fBar := by
  have hpos_int : ∀ {g₁ g₂ : ℝ → ℝ}, Integrable g₁ ν → Integrable g₂ ν →
      (∀ y, g₁ y ≤ g₂ y) → ∀ {U : Set ℝ}, 0 < ν U → (∀ y ∈ U, g₁ y < g₂ y) →
      ∫ y, g₁ y ∂ν < ∫ y, g₂ y ∂ν :=
    fun {g₁ g₂} hg₁ hg₂ hle {U} hUpos hlt ↦ by
      have hdiff := hg₂.sub hg₁
      have hnn : ∀ y, 0 ≤ g₂ y - g₁ y := fun y ↦ sub_nonneg.mpr (hle y)
      have hposU : 0 < ∫ y in U, (g₂ y - g₁ y) ∂ν :=
        (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hnn) hdiff.integrableOn).mpr <|
          hUpos.trans_le (measure_mono fun y hy ↦ ⟨ne_of_gt (sub_pos.mpr (hlt y hy)), hy⟩)
      linarith [hposU.trans_le (setIntegral_le_integral hdiff (.of_forall hnn)),
        integral_sub hg₂ hg₁]
  let g : ∀ (k : ℕ) (_ : k + 1 < K), ℝ → ℝ := fun k hk y ↦
    (multiRelu ω ⟨k, Nat.lt_of_succ_lt hk⟩ y - multiRelu ω ⟨k + 1, hk⟩ y) /
      (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩)
  have hg_eq : ∀ (k : ℕ) (hk : k + 1 < K), ∫ y, g k hk y ∂ν =
      (fBar ⟨k, Nat.lt_of_succ_lt hk⟩ - fBar ⟨k + 1, hk⟩) /
        (ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩) := fun k hk ↦ by
    simp only [g]
    rw [integral_div, integral_sub (hν.integrable _) (hν.integrable _), hν.integral_eq,
      hν.integral_eq]
  have hg_int : ∀ (k : ℕ) (hk : k + 1 < K), Integrable (g k hk) ν := fun k hk ↦
    ((hν.integrable _).sub (hν.integrable _)).div_const _
  have hΔ : ∀ (k : ℕ) (hk : k + 1 < K), 0 < ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩ :=
    fun k hk ↦ sub_pos.mpr (hω (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
  have hg_nn : ∀ (k : ℕ) (hk : k + 1 < K) (y : ℝ), 0 ≤ g k hk y := fun k hk y ↦ by
    dsimp only [g]; rw [multiRelu_sub_multiRelu hω.monotone hk y]
    exact div_nonneg (le_min (le_max_right _ _) (hΔ k hk).le) (hΔ k hk).le
  have hg_le1 : ∀ (k : ℕ) (hk : k + 1 < K) (y : ℝ), g k hk y ≤ 1 := fun k hk y ↦ by
    dsimp only [g]; rw [multiRelu_sub_multiRelu hω.monotone hk y]
    exact (div_le_one (hΔ k hk)).mpr (min_le_right _ _)
  have hg_ge1 : ∀ (k : ℕ) (hk : k + 1 < K) {y : ℝ}, ω ⟨k + 1, hk⟩ ≤ y → g k hk y = 1 :=
    fun k hk y hy ↦ by
      dsimp only [g]
      rw [multiRelu_sub_multiRelu hω.monotone hk y,
        max_eq_left (sub_nonneg.mpr ((hω.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))).trans hy)),
        min_eq_right (sub_le_sub_right hy _), div_self (hΔ k hk).ne']
  refine ⟨hK, ?_, fun k hk ↦ ⟨?_, ?_⟩, fun k hk ↦ ?_⟩
  · rw [← hν.integral_eq ⟨K - 1, Nat.sub_lt hK one_pos⟩, ← integral_zero (G := ℝ) (μ := ν)]
    exact hpos_int (integrable_zero _ _ _) (hν.integrable _)
      (fun y ↦ by rw [multiRelu_def]; exact le_max_right _ _) hhi fun y hy ↦ by
        rw [multiRelu_eq_sub_of_le (Set.mem_Ioi.mp hy).le]; exact sub_pos.mpr hy
  · rw [← hg_eq k hk, ← integral_zero (G := ℝ) (μ := ν)]
    refine hpos_int (integrable_zero _ _ _) (hg_int k hk) (hg_nn k hk) hhi fun y hy ↦ ?_
    rw [hg_ge1 k hk ((hω.monotone (Fin.mk_le_mk.mpr (by omega))).trans (Set.mem_Ioi.mp hy).le)]
    exact zero_lt_one
  · rw [← hg_eq k hk, show (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂ν by simp]
    refine hpos_int (hg_int k hk) (integrable_const 1) (hg_le1 k hk) hlo fun y hy ↦ ?_
    have hy0 : y ≤ ω ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      (Set.mem_Iio.mp hy).le.trans (hω.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k)))
    have hy1 : y ≤ ω ⟨k + 1, hk⟩ := hy0.trans (hω.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k)))
    simp only [g, multiRelu_eq_zero_of_le hy0, multiRelu_eq_zero_of_le hy1, sub_self, zero_div]
    exact zero_lt_one
  · rw [← hg_eq (k + 1) hk, ← hg_eq k (Nat.lt_of_succ_lt hk)]
    refine hpos_int (hg_int (k + 1) hk) (hg_int k (Nat.lt_of_succ_lt hk)) (fun y ↦ ?_)
      (hmid (k + 1) hk) fun y ⟨hy1, hy2⟩ ↦ ?_
    · rcases le_total y (ω ⟨k + 1, Nat.lt_of_succ_lt hk⟩) with hy | hy
      · have h0 : g (k + 1) hk y = 0 := by
          dsimp only [g]; rw [multiRelu_sub_multiRelu hω.monotone hk y,
            max_eq_right (sub_nonpos.mpr hy), min_eq_left (hΔ (k + 1) hk).le, zero_div]
        linarith [hg_nn k (Nat.lt_of_succ_lt hk) y]
      · rw [hg_ge1 k (Nat.lt_of_succ_lt hk) hy]; exact hg_le1 (k + 1) hk y
    · rw [hg_ge1 k (Nat.lt_of_succ_lt hk) hy1.le]
      dsimp only [g]; rw [multiRelu_sub_multiRelu hω.monotone hk y, div_lt_one (hΔ (k + 1) hk)]
      exact (min_le_left _ _).trans_lt (max_lt (sub_lt_sub_right hy2 _) (hΔ (k + 1) hk))

/-- Corollary for full-support probability measures (`ν.support = Set.univ`). -/
theorem isStrictNoArbitragePrices_of_support_eq_univ (hK : 0 < K) {ω fBar : Fin K → ℝ}
    (hω : StrictMono ω) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ν.support = Set.univ)
    (hν : ExpectationConstrained (multiRelu ω) fBar ν) :
    IsStrictNoArbitragePrices ω fBar := by
  refine isStrictNoArbitragePrices_of_open_support hK hω hν ?_ (fun k hk ↦ ?_) ?_
  · exact (Measure.mem_support_iff_forall _).mp (hsupp ▸ Set.mem_univ (ω ⟨0, hK⟩ - 1))
      _ (isOpen_Iio.mem_nhds (sub_lt_self _ zero_lt_one))
  · have hlt : ω ⟨k, Nat.lt_of_succ_lt hk⟩ < ω ⟨k + 1, hk⟩ :=
      hω (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact (Measure.mem_support_iff_forall _).mp
      (hsupp ▸ Set.mem_univ ((ω ⟨k, Nat.lt_of_succ_lt hk⟩ + ω ⟨k + 1, hk⟩) / 2))
      _ (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  · exact (Measure.mem_support_iff_forall _).mp
      (hsupp ▸ Set.mem_univ (ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ + 1))
      _ (isOpen_Ioi.mem_nhds (lt_add_one _))

end SlaterAndNoArbitrage

/-! ### 3. Anti-coercivity and dual maximizer attainment -/

section DualAttainment
variable {K : ℕ}

private lemma sum_update_mul (a b : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    ∑ j : Fin K, Function.update a k t j * b j = ∑ j : Fin K, a j * b j + (t - a k) * b k := by
  have h1 : ∀ j : Fin K, Function.update a k t j * b j =
      a j * b j + if j = k then (t - a k) * b k else 0 := fun j ↦ by
    by_cases hj : j = k
    · subst hj; simp; ring
    · simp [hj]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ k) h]

/-- **Anti-coercivity upper bound**: under `IsSlaterReluTarget ω fBar`, there exist `r > 0` and
`M` independent of `lam` with `dualFunctional ρ ω fBar lam ≤ M - r * (⨆ k : Fin K, |lam k|)`. -/
theorem dualFunctional_le_of_slater {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar : Fin K → ℝ}
    (hSlater : IsSlaterReluTarget ω fBar) :
    ∃ (r : ℝ) (M : ℝ), 0 < r ∧ ∀ lam : Fin K → ℝ,
      dualFunctional ρ ω fBar lam ≤ M - r * (⨆ k : Fin K, |lam k|) := by
  rcases hSlater with ⟨r, hr, hpert⟩
  choose μ hμ_mom hμ_feas using hpert
  let C : Fin K → Bool → ℝ := fun k s ↦ ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 / 2 ∂(ρ.prod (μ k s))
  let M : ℝ := ∑ p : Fin K × Bool, C p.1 p.2
  have hC_nn : ∀ k s, 0 ≤ C k s := fun k s ↦ integral_nonneg fun _ ↦ by positivity
  refine ⟨r, M, hr, fun lam ↦ ?_⟩
  have hk_bound : ∀ k : Fin K, r * |lam k| ≤ M - dualFunctional ρ ω fBar lam := fun k ↦ by
    have hs : ∀ s : Bool, dualFunctional ρ ω fBar lam + (if s then r * lam k else -(r * lam k)) ≤
        C k s := fun s ↦ by
      have : IsProbabilityMeasure (μ k s) := (hμ_feas k s).isProbabilityMeasure
      have hsq : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2 / 2) (ρ.prod (μ k s)) := by
        rw [show (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2 / 2) = fun z ↦ ‖z.1 - z.2‖ ^ 2 / 2 by
          ext z; rw [Real.norm_eq_abs, sq_abs]]
        exact (TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
          (by rw [Measure.fst_prod]; exact hρ)
          (by rw [Measure.snd_prod]; exact hμ_mom k s)).div_const 2
      have hweak := dualFunctional_le_couplingCost (lam := lam) hρ (hμ_feas k s)
        (TauCeti.isCoupling_prod ρ (μ k s))
      rw [← ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ by positivity)] at hweak
      have hle : dualFunctional ρ ω
          (Function.update fBar k (fBar k + if s then r else -r)) lam ≤ C k s := by
        by_contra hlt
        have hlt' : C k s < dualFunctional ρ ω
            (Function.update fBar k (fBar k + if s then r else -r)) lam := lt_of_not_ge hlt
        exact absurd hweak (not_le_of_gt
          ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hC_nn k s) hlt')).mpr hlt'))
      have hshift : dualFunctional ρ ω
          (Function.update fBar k (fBar k + if s then r else -r)) lam =
          dualFunctional ρ ω fBar lam + (if s then r * lam k else -(r * lam k)) := by
        simp only [dualFunctional_def]
        have hcomm :
            ∑ j : Fin K, lam j * Function.update fBar k (fBar k + if s then r else -r) j =
            ∑ j : Fin K, Function.update fBar k (fBar k + if s then r else -r) j * lam j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hcomm, sum_update_mul]
        have hcomm2 : ∑ j : Fin K, fBar j * lam j = ∑ j : Fin K, lam j * fBar j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hcomm2]; by_cases hsb : s <;> simp [hsb] <;> ring
      linarith
    have hpos := (hs true).trans
      (Finset.single_le_sum (f := fun p : Fin K × Bool ↦ C p.1 p.2)
        (fun p _ ↦ hC_nn p.1 p.2) (Finset.mem_univ (k, true)))
    have hneg := (hs false).trans
      (Finset.single_le_sum (f := fun p : Fin K × Bool ↦ C p.1 p.2)
        (fun p _ ↦ hC_nn p.1 p.2) (Finset.mem_univ (k, false)))
    simp only [↓reduceIte, Bool.false_eq_true] at hpos hneg
    rcases le_or_gt 0 (lam k) with hl | hl
    · rw [abs_of_nonneg hl]; linarith
    · rw [abs_of_neg hl]; linarith
  by_cases hK : 0 < K
  · have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    have hsup_le : ⨆ k : Fin K, |lam k| ≤ (M - dualFunctional ρ ω fBar lam) / r :=
      ciSup_le fun k ↦ (le_div_iff₀ hr).mpr (by linarith [hk_bound k])
    linarith [(le_div_iff₀ hr).mp hsup_le]
  · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK
    subst hK0
    have hM0 : M = 0 := by simp [M]
    have hsup0 : (⨆ k : Fin 0, |lam k|) = 0 := by simp [Real.sSup_empty]
    have hpt0 : ∀ x : ℝ, pointwiseInf ω lam x ≤ 0 := fun x ↦ by
      have hle := pointwiseInf_le ω lam x x
      rwa [pointwiseObj_def, lagrangianPot_def, Finset.univ_eq_empty, Finset.sum_empty,
        sub_self, zero_pow two_ne_zero, zero_div, zero_sub, neg_zero] at hle
    have hint0 : ∫ x, pointwiseInf ω lam x ∂ρ ≤ 0 :=
      (integral_mono (integrable_pointwiseInf hρ ω lam) (integrable_zero _ _ _) hpt0).trans_eq
        (integral_zero (G := ℝ) (μ := ρ))
    rw [hM0, hsup0, mul_zero, sub_zero, dualFunctional_def, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    exact hint0

/-- **Anti-coercivity at infinity**: `-dualFunctional ρ ω fBar → +∞` along `cocompact`. -/
theorem tendsto_dualFunctional_neg_atTop_cocompact {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar : Fin K → ℝ}
    (hSlater : IsSlaterReluTarget ω fBar) :
    Tendsto (fun lam : Fin K → ℝ ↦ -dualFunctional ρ ω fBar lam)
      (cocompact (Fin K → ℝ)) atTop := by
  obtain ⟨r, M, hr, hbd⟩ := dualFunctional_le_of_slater hρ hSlater
  have hnorm_bd : ∀ lam : Fin K → ℝ, r * ‖lam‖ - M ≤ -dualFunctional ρ ω fBar lam := fun lam ↦ by
    have hsup : ‖lam‖ ≤ ⨆ k : Fin K, |lam k| := by
      have hnn : 0 ≤ ⨆ k : Fin K, |lam k| := by
        by_cases hK : 0 < K
        · exact (abs_nonneg _).trans
            (le_ciSup (Set.finite_range (fun k : Fin K ↦ |lam k|)).bddAbove ⟨0, hK⟩)
        · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK; subst hK0; simp [Real.sSup_empty]
      exact (pi_norm_le_iff_of_nonneg hnn).mpr fun k ↦
        (Real.norm_eq_abs _).le.trans
          (le_ciSup (Set.finite_range (fun k : Fin K ↦ |lam k|)).bddAbove k)
    linarith [hbd lam, mul_le_mul_of_nonneg_left hsup hr.le]
  exact tendsto_atTop_mono hnorm_bd
    (((tendsto_norm_cocompact_atTop).const_mul_atTop hr).atTop_add tendsto_const_nhds)

/-- **Global dual maximizer attainment**: `dualFunctional` attains a global maximum on
`Fin K → ℝ`. -/
theorem exists_isMaxOn_dualFunctional {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar : Fin K → ℝ}
    (hSlater : IsSlaterReluTarget ω fBar) :
    ∃ lamStar : Fin K → ℝ, IsMaxOn (dualFunctional ρ ω fBar) Set.univ lamStar := by
  have hbot : Tendsto (dualFunctional ρ ω fBar) (cocompact (Fin K → ℝ)) atBot :=
    tendsto_neg_atTop_iff.mp (tendsto_dualFunctional_neg_atTop_cocompact hρ hSlater)
  obtain ⟨lamStar, hmax⟩ := (continuous_dualFunctional hρ ω fBar).exists_forall_ge hbot
  exact ⟨lamStar, fun lam _ ↦ hmax lam⟩

end DualAttainment

/-! ### 4. Coordinate differentiability and global K-ReLU optimal transport solution -/

section DualDifferentiabilityAndExistence
variable {K : ℕ}

private lemma lagrangianPot_update (ω lam : Fin K → ℝ) (k : Fin K) (t y : ℝ) :
    lagrangianPot ω (Function.update lam k t) y =
      lagrangianPot ω lam y + (t - lam k) * multiRelu ω k y := by
  simp only [lagrangianPot_def]; exact sum_update_mul lam (fun j ↦ multiRelu ω j y) k t

private lemma sum_abs_update_le (lam : Fin K → ℝ) (k : Fin K) {t : ℝ} (ht : |t - lam k| ≤ 1) :
    ∑ j : Fin K, |Function.update lam k t j| ≤ ∑ j : Fin K, |lam j| + 1 := by
  have hle : ∀ j : Fin K, |Function.update lam k t j| ≤ |lam j| + (if j = k then 1 else 0) :=
    fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self, ↓reduceIte]
        linarith [abs_sub_abs_le_abs_sub t (lam j)]
      · simp [hj]
  refine (Finset.sum_le_sum fun j _ ↦ hle j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ k) h]

/-- **Pointwise stability of `dualOptimalMap`**: at any `x` where `pointwiseObj ω lam x` has a
unique global minimizer, `t ↦ dualOptimalMap ω (Function.update lam k t) x` is continuous at
`lam k`. -/
theorem tendsto_dualOptimalMap_update (ω lam : Fin K → ℝ) (k : Fin K) (x : ℝ)
    (huniq : ∀ y : ℝ, IsMinOn (pointwiseObj ω lam x) Set.univ y → y = dualOptimalMap ω lam x) :
    Tendsto (fun t : ℝ ↦ dualOptimalMap ω (Function.update lam k t) x)
      (𝓝 (lam k)) (𝓝 (dualOptimalMap ω lam x)) := by
  set y₀ : ℝ := dualOptimalMap ω lam x
  set R : ℝ := 2 * (∑ j : Fin K, |lam j| + 1)
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ ∑ j : Fin K, |lam j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have hy₀_mem : y₀ ∈ Set.Icc (x - R) (x + R) := by
    have hbd : |y₀ - x| ≤ R :=
      (abs_dualOptimalMap_sub_le ω lam x).trans (by dsimp [R]; linarith)
    rw [abs_le] at hbd; exact ⟨by linarith, by linarith⟩
  have hy_mem : ∀ t : ℝ, |t - lam k| ≤ 1 →
      dualOptimalMap ω (Function.update lam k t) x ∈ Set.Icc (x - R) (x + R) := fun t ht ↦ by
    have hbd := (abs_dualOptimalMap_sub_le ω (Function.update lam k t) x).trans
      (mul_le_mul_of_nonneg_left (sum_abs_update_le lam k ht) zero_le_two)
    rw [abs_le] at hbd; exact ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let Kset : Set ℝ := Set.Icc (x - R) (x + R) \ Metric.ball y₀ ε
  by_cases hKempty : Kset = ∅
  · refine Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢; by_contra hnot
    have hne : dualOptimalMap ω (Function.update lam k t) x ∈ Kset :=
      ⟨hy_mem t ht.le, fun hb ↦ hnot (Metric.mem_ball.mp hb)⟩
    rw [hKempty] at hne; exact hne
  · obtain ⟨y₁, hy₁_mem⟩ := Set.nonempty_iff_ne_empty.mpr hKempty
    obtain ⟨y₁, hy₁, hy₁_min⟩ := (isCompact_Icc.diff Metric.isOpen_ball).exists_isMinOn
      ⟨y₁, hy₁_mem⟩ (continuous_pointwiseObj ω lam x).continuousOn
    have hnotmin : ¬IsMinOn (pointwiseObj ω lam x) Set.univ y₁ := fun h ↦
      hy₁.2 (by rw [huniq y₁ h]; exact Metric.mem_ball_self hε)
    have hδ : 0 < pointwiseObj ω lam x y₁ - pointwiseInf ω lam x := by
      rw [← dualOptimalMap_eq_pointwiseInf ω lam x]
      refine sub_pos.mpr (lt_of_le_of_ne (dualOptimalMap_isMinOn ω lam x (Set.mem_univ y₁)) ?_)
      intro heq; exact hnotmin ((isMinOn_pointwiseObj_iff ω lam x y₁).mpr
        (heq.symm.trans (dualOptimalMap_eq_pointwiseInf ω lam x)))
    set δ : ℝ := pointwiseObj ω lam x y₁ - pointwiseInf ω lam x
    refine Metric.eventually_nhds_iff.mpr
      ⟨min 1 (δ / (2 * R + 1)), lt_min one_pos (div_pos hδ (by positivity)), fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq] at ht
    set yt : ℝ := dualOptimalMap ω (Function.update lam k t) x
    have hyt_mem := hy_mem t (ht.le.trans (min_le_left _ _))
    have hobj_lt : pointwiseObj ω lam x yt < pointwiseObj ω lam x y₁ := by
      have h1 : pointwiseObj ω (Function.update lam k t) x yt ≤
          pointwiseObj ω (Function.update lam k t) x y₀ :=
        dualOptimalMap_isMinOn ω (Function.update lam k t) x (Set.mem_univ y₀)
      have hupd : ∀ y : ℝ, pointwiseObj ω (Function.update lam k t) x y =
          pointwiseObj ω lam x y - (t - lam k) * multiRelu ω k y := fun y ↦ by
        simp only [pointwiseObj_def, lagrangianPot_update]; ring
      rw [hupd yt, hupd y₀, dualOptimalMap_eq_pointwiseInf ω lam x] at h1
      have hmr : |multiRelu ω k yt - multiRelu ω k y₀| ≤ 2 * R :=
        (abs_multiRelu_sub_le ω k yt y₀).trans (by
          have h1' : |yt - x| ≤ R := abs_le.mpr ⟨by linarith [hyt_mem.1], by linarith [hyt_mem.2]⟩
          have h2' : |y₀ - x| ≤ R := abs_le.mpr ⟨by linarith [hy₀_mem.1], by linarith [hy₀_mem.2]⟩
          calc |yt - y₀| = |(yt - x) - (y₀ - x)| := by ring_nf
            _ ≤ |yt - x| + |y₀ - x| := abs_sub _ _
            _ ≤ R + R := add_le_add h1' h2'
            _ = 2 * R := by ring)
      have hgap : (t - lam k) * (multiRelu ω k yt - multiRelu ω k y₀) ≤ |t - lam k| * (2 * R) :=
        (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hmr (abs_nonneg _))
      have ht_lt : |t - lam k| * (2 * R) < δ := calc
        |t - lam k| * (2 * R) ≤ |t - lam k| * (2 * R + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
        _ < (δ / (2 * R + 1)) * (2 * R + 1) :=
            mul_lt_mul_of_pos_right (ht.trans_le (min_le_right _ _)) (by positivity)
        _ = δ := div_mul_cancel₀ δ (by positivity)
      linarith
    by_contra hnot
    exact (hy₁_min ⟨hyt_mem, fun hb ↦ hnot (Metric.mem_ball.mp hb)⟩).not_gt hobj_lt

/-- **Coordinate differentiability of the dual functional**: for an atomless probability prior `ρ`
with finite second moment, `dualFunctional ρ ω fBar` is differentiable along each coordinate `k`
with derivative `fBar k - ∫ x, multiRelu ω k (dualOptimalMap ω lam x) ∂ρ`. -/
theorem hasDerivAt_dualFunctional_update {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] (hρ : TauCeti.HasFiniteMoment 2 ρ) (ω fBar lam : Fin K → ℝ)
    (k : Fin K) :
    HasDerivAt (fun t : ℝ ↦ dualFunctional ρ ω fBar (Function.update lam k t))
      (fBar k - ∫ x, multiRelu ω k (dualOptimalMap ω lam x) ∂ρ) (lam k) := by
  let φ : ℝ → ℝ := fun t ↦ ∫ x, pointwiseInf ω (Function.update lam k t) x ∂ρ
  let d₀ : ℝ := ∫ x, multiRelu ω k (dualOptimalMap ω lam x) ∂ρ
  let ψ : ℝ → ℝ := fun t ↦ dualFunctional ρ ω fBar (Function.update lam k t)
  change HasDerivAt ψ (fBar k - d₀) (lam k)
  rw [hasDerivAt_iff_tendsto_slope]
  set R : ℝ := 2 * (∑ j : Fin K, |lam j| + 1)
  let F : ℝ → ℝ → ℝ := fun t x ↦ multiRelu ω k (dualOptimalMap ω (Function.update lam k t) x)
  have hF_dom : ∀ᶠ t in 𝓝 (lam k), ∀ᵐ x ∂ρ, ‖F t x‖ ≤ |x| + R + |ω k| := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (lam k) one_pos) fun t ht ↦
      .of_forall fun x ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hnn : 0 ≤ F t x := by dsimp [F]; rw [multiRelu_def]; exact le_max_right _ _
    rw [Real.norm_of_nonneg hnn]
    exact (multiRelu_dualOptimalMap_le ω (Function.update lam k t) k x).trans (by
      linarith [mul_le_mul_of_nonneg_left (sum_abs_update_le lam k ht.le) zero_le_two])
  have hbound_int : Integrable (fun x : ℝ ↦ |x| + R + |ω k|) ρ :=
    ((integrable_id_of_moment2 hρ).norm.add (integrable_const (R + |ω k|))).congr
      (.of_forall fun x ↦ by simp [add_assoc])
  have hF_lim : ∀ᵐ x ∂ρ, Tendsto (fun t ↦ F t x) (𝓝 (lam k))
      (𝓝 (multiRelu ω k (dualOptimalMap ω lam x))) := by
    have hzero : ρ {x : ℝ | ∃ y : ℝ, IsMinOn (pointwiseObj ω lam x) Set.univ y ∧
        y ≠ dualOptimalMap ω lam x} = 0 :=
      (countable_nonunique_pointwiseObj ω lam).measure_zero ρ
    have hae : ∀ᵐ x ∂ρ, ¬ ∃ y : ℝ, IsMinOn (pointwiseObj ω lam x) Set.univ y ∧
        y ≠ dualOptimalMap ω lam x := by
      rw [ae_iff]; simpa using hzero
    exact hae.mono fun x hx ↦
      (continuous_multiRelu ω k).continuousAt.tendsto.comp
        (tendsto_dualOptimalMap_update ω lam k x fun y hy ↦ by
          by_contra hne; exact hx ⟨y, hy, hne⟩)
  have htend_int : Tendsto (fun t ↦ ∫ x, F t x ∂ρ) (𝓝 (lam k)) (𝓝 d₀) :=
    tendsto_integral_filter_of_dominated_convergence (fun x ↦ |x| + R + |ω k|)
      (.of_forall fun t ↦ ((measurable_multiRelu ω k).comp
        (measurable_dualOptimalMap ω (Function.update lam k t))).aestronglyMeasurable)
      hF_dom hbound_int hF_lim
  have hslope_bd : ∀ t ≠ lam k, |slope φ (lam k) t - (-d₀)| ≤ |∫ x, F t x ∂ρ - d₀| :=
    fun t hne ↦ by
      have hint_up : φ t - φ (lam k) ≤ -(t - lam k) * d₀ := by
        have h1 := integral_mono
          ((integrable_pointwiseInf hρ ω (Function.update lam k t)).sub
            (integrable_pointwiseInf hρ ω lam))
          ((integrable_multiRelu_dualOptimalMap hρ ω lam k).const_mul (-(t - lam k)))
          fun x ↦ by
            dsimp only [Pi.sub_apply]
            have hle := pointwiseInf_le ω (Function.update lam k t) x (dualOptimalMap ω lam x)
            rw [← dualOptimalMap_eq_pointwiseInf ω lam x]
            rw [pointwiseObj_def] at hle ⊢
            rw [lagrangianPot_update] at hle
            linarith
        simp_rw [Pi.sub_apply] at h1
        rw [integral_sub (integrable_pointwiseInf hρ ω (Function.update lam k t))
          (integrable_pointwiseInf hρ ω lam), integral_const_mul] at h1
        simpa [φ, d₀] using h1
      have hint_lo : -(t - lam k) * ∫ x, F t x ∂ρ ≤ φ t - φ (lam k) := by
        have h1 := integral_mono ((integrable_multiRelu_dualOptimalMap hρ ω
            (Function.update lam k t) k).const_mul (-(t - lam k)))
          ((integrable_pointwiseInf hρ ω (Function.update lam k t)).sub
            (integrable_pointwiseInf hρ ω lam))
          fun x ↦ by
            dsimp only [Pi.sub_apply, F]
            have hle := pointwiseInf_le ω lam x (dualOptimalMap ω (Function.update lam k t) x)
            rw [← dualOptimalMap_eq_pointwiseInf ω (Function.update lam k t) x]
            rw [pointwiseObj_def] at hle ⊢
            rw [lagrangianPot_update]
            linarith
        simp_rw [Pi.sub_apply] at h1
        rw [integral_sub (integrable_pointwiseInf hρ ω (Function.update lam k t))
          (integrable_pointwiseInf hρ ω lam), integral_const_mul] at h1
        simpa [φ, F] using h1
      rw [slope_def_field]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hneg : t - lam k < 0 := sub_neg.mpr hlt
        have h1 : -d₀ ≤ (φ t - φ (lam k)) / (t - lam k) :=
          (le_div_iff_of_neg hneg).mpr (by linarith)
        have h2 : (φ t - φ (lam k)) / (t - lam k) ≤ -∫ x, F t x ∂ρ :=
          (div_le_iff_of_neg hneg).mpr (by linarith)
        rw [abs_le]; constructor <;>
          linarith [neg_le_abs (∫ x, F t x ∂ρ - d₀), le_abs_self (∫ x, F t x ∂ρ - d₀)]
      · have hpos : 0 < t - lam k := sub_pos.mpr hgt
        have h1 : -∫ x, F t x ∂ρ ≤ (φ t - φ (lam k)) / (t - lam k) :=
          (le_div_iff₀ hpos).mpr (by linarith)
        have h2 : (φ t - φ (lam k)) / (t - lam k) ≤ -d₀ :=
          (div_le_iff₀ hpos).mpr (by linarith)
        rw [abs_le]; constructor <;>
          linarith [neg_le_abs (∫ x, F t x ∂ρ - d₀), le_abs_self (∫ x, F t x ∂ρ - d₀)]
  have htend0 : Tendsto (fun t ↦ |∫ x, F t x ∂ρ - d₀|) (𝓝[≠] (lam k)) (𝓝 0) := by
    have h1 := (htend_int.sub (tendsto_const_nhds (x := d₀))).abs
    rw [sub_self, abs_zero] at h1; exact h1.mono_left nhdsWithin_le_nhds
  have hslope_eq : ∀ t ≠ lam k,
      slope ψ (lam k) t - (fBar k - d₀) = slope φ (lam k) t - (-d₀) := fun t hne ↦ by
    have hψt : ψ t = φ t + (∑ j : Fin K, lam j * fBar j + (t - lam k) * fBar k) := by
      simp only [ψ, dualFunctional_def, φ, sum_update_mul]
    have hψ0 : ψ (lam k) = φ (lam k) + ∑ j : Fin K, lam j * fBar j := by
      simp only [ψ, dualFunctional_def, φ, Function.update_eq_self]
    rw [slope_def_field, slope_def_field, hψt, hψ0]
    have hne' : t - lam k ≠ 0 := sub_ne_zero.mpr hne
    calc (φ t + (∑ j : Fin K, lam j * fBar j + (t - lam k) * fBar k) -
            (φ (lam k) + ∑ j : Fin K, lam j * fBar j)) / (t - lam k) - (fBar k - d₀)
      _ = ((φ t - φ (lam k)) + (t - lam k) * fBar k) / (t - lam k) - (fBar k - d₀) := by ring
      _ = (φ t - φ (lam k)) / (t - lam k) + (t - lam k) * fBar k / (t - lam k) -
            (fBar k - d₀) := by rw [add_div]
      _ = (φ t - φ (lam k)) / (t - lam k) + fBar k - (fBar k - d₀) := by
            rw [mul_div_cancel_left₀ _ hne']
      _ = (φ t - φ (lam k)) / (t - lam k) - (-d₀) := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs, hslope_eq t ht]
      exact hslope_bd t ht)
    htend0

/-- At any global maximizer `lamStar` of `dualFunctional ρ ω fBar`,
`ρ.map (dualOptimalMap ω lamStar)` satisfies the $K$-ReLU expectation constraints. -/
theorem expectationConstrained_dualOptimalMap_of_isMaxOn {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] [NullSingletonClass ρ] (hρ : TauCeti.HasFiniteMoment 2 ρ)
    {ω fBar lamStar : Fin K → ℝ} (hmax : IsMaxOn (dualFunctional ρ ω fBar) Set.univ lamStar) :
    ExpectationConstrained (multiRelu ω) fBar (ρ.map (dualOptimalMap ω lamStar)) := by
  refine (expectationConstrained_map_iff (measurable_dualOptimalMap ω lamStar).aemeasurable
    (measurable_multiRelu ω)).mpr fun k ↦ ⟨integrable_multiRelu_dualOptimalMap hρ ω lamStar k, ?_⟩
  have hloc : IsLocalMax (fun t : ℝ ↦ dualFunctional ρ ω fBar (Function.update lamStar k t))
      (lamStar k) := Filter.Eventually.of_forall fun t ↦ by
    change dualFunctional ρ ω fBar (Function.update lamStar k t) ≤
      dualFunctional ρ ω fBar (Function.update lamStar k (lamStar k))
    rw [Function.update_eq_self]; exact hmax (Set.mem_univ _)
  have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_dualFunctional_update hρ ω fBar lamStar k)
  linarith

/-- **Existence of exact $K$-ReLU optimal transport solution**: for any atomless probability prior
`ρ` with finite second moment, `0 < K`, strictly increasing strikes `ω`, and any Slater-interior
target `fBar`, there exists `lamStar` such that `dualOptimalMap ω lamStar` and its pushforward are
constrained Monge and Kantorovich minimizers for both `edist ^ 2` and `(x - y)^2 / 2`, with the
exact piecewise clamped-shift structure. -/
theorem exists_kRelu_optimalMap (hK : 0 < K) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar : Fin K → ℝ}
    (hω : StrictMono ω) (hSlater : IsSlaterReluTarget ω fBar) :
    ∃ lamStar : Fin K → ℝ,
      let T := dualOptimalMap ω lamStar
      IsMaxOn (dualFunctional ρ ω fBar) Set.univ lamStar ∧
      ExpectationConstrained (multiRelu ω) fBar (ρ.map T) ∧
      (IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
          ρ (multiRelu ω) fBar T ∧
        IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
          ρ (multiRelu ω) fBar (ρ.map T)) ∧
      (IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
          ρ (multiRelu ω) fBar T ∧
        IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
          ρ (multiRelu ω) fBar (ρ.map T)) ∧
      Monotone T ∧
      (∀ x, T x ≤ ω ⟨0, hK⟩ → T x = min x (ω ⟨0, hK⟩)) ∧
      (∀ (k : ℕ) (hk : k + 1 < K) (x : ℝ),
        T x ∈ Set.Icc (ω ⟨k, Nat.lt_of_succ_lt hk⟩) (ω ⟨k + 1, hk⟩) →
        T x = clampedShift (ω ⟨k, Nat.lt_of_succ_lt hk⟩) (ω ⟨k + 1, hk⟩)
          (cumSlope lamStar (k + 1)) x) ∧
      (∀ x, ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ ≤ T x →
        T x = max (x + cumSlope lamStar K) (ω ⟨K - 1, Nat.sub_lt hK one_pos⟩)) := by
  obtain ⟨lamStar, hmax⟩ := exists_isMaxOn_dualFunctional hρ hSlater
  have hfeas := expectationConstrained_dualOptimalMap_of_isMaxOn hρ hmax
  have hopt := dualOptimalMap_isConstrainedMinimizers hρ ω lamStar fBar hfeas
  exact ⟨lamStar, hmax, hfeas, hopt.1, hopt.2, monotone_dualOptimalMap ω lamStar,
    fun _ hx ↦ dualOptimalMap_le_strike_eq hK hω.monotone lamStar hx,
    fun _ hk _ hx ↦ dualOptimalMap_mem_Icc_eq_clampedShift hω.monotone lamStar hk hx,
    fun _ hx ↦ dualOptimalMap_ge_strike_eq hK hω.monotone lamStar hx⟩

/-- Specialization of `exists_kRelu_optimalMap` to strict no-arbitrage call-option targets. -/
theorem exists_kRelu_optimalMap_of_strictNoArbitrage {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar : Fin K → ℝ}
    (hω : StrictMono ω) (hna : IsStrictNoArbitragePrices ω fBar) :
    ∃ lamStar : Fin K → ℝ,
      let T := dualOptimalMap ω lamStar
      IsMaxOn (dualFunctional ρ ω fBar) Set.univ lamStar ∧
      ExpectationConstrained (multiRelu ω) fBar (ρ.map T) ∧
      (IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
          ρ (multiRelu ω) fBar T ∧
        IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
          ρ (multiRelu ω) fBar (ρ.map T)) ∧
      Monotone T := by
  have hK : 0 < K := hna.1
  obtain ⟨lamStar, hmax, hfeas, _, hopt, hmono, _⟩ :=
    exists_kRelu_optimalMap hK hρ hω (isSlaterReluTarget_of_strictNoArbitrage hω hna)
  exact ⟨lamStar, hmax, hfeas, hopt, hmono⟩

/-- **Strong duality**: at any global maximizer `lamStar` of `dualFunctional ρ ω fBar`, the dual
value equals both the constrained Kantorovich cost and constrained Monge cost. -/
theorem dualFunctional_eq_constrainedCost_of_isMaxOn {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] (hρ : TauCeti.HasFiniteMoment 2 ρ) {ω fBar lamStar : Fin K → ℝ}
    (hmax : IsMaxOn (dualFunctional ρ ω fBar) Set.univ lamStar) :
    let cHalf : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2)
    ENNReal.ofReal (dualFunctional ρ ω fBar lamStar) =
        constrainedKantorovichCost cHalf ρ (multiRelu ω) fBar ∧
      ENNReal.ofReal (dualFunctional ρ ω fBar lamStar) =
        constrainedMongeCost cHalf ρ (multiRelu ω) fBar := by
  intro cHalf
  set T : ℝ → ℝ := dualOptimalMap ω lamStar
  have hfeas := expectationConstrained_dualOptimalMap_of_isMaxOn hρ hmax
  have hT_meas := measurable_dualOptimalMap ω lamStar
  have hK_le_M := constrainedKantorovichCost_le_constrainedMongeCost
    (c := cHalf) (ρ := ρ) (f := multiRelu ω) (fBar := fBar)
  have hM_le_T := constrainedMongeCost_le_transportMapCost (c := cHalf) hT_meas.aemeasurable hfeas
  have hdual_le_K : ENNReal.ofReal (dualFunctional ρ ω fBar lamStar) ≤
      constrainedKantorovichCost cHalf ρ (multiRelu ω) fBar := by
    rw [constrainedKantorovichCost_def]
    exact le_iInf₂ fun _ hν ↦ dualFunctional_le_transportCost hρ hν
  have hT_sq_int : Integrable (fun x ↦ (T x - x) ^ 2 / 2) ρ := by
    refine (integrable_const (2 * (∑ k : Fin K, |lamStar k|) ^ 2)).mono'
      (((hT_meas.sub measurable_id).pow_const 2).div_const 2).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (T x - x)]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_dualOptimalMap_sub_le ω lamStar x) 2]
  have hmap_k :=
    (expectationConstrained_map_iff hT_meas.aemeasurable (measurable_multiRelu ω)).mp hfeas
  have hT_pot_int : Integrable (fun x ↦ lagrangianPot ω lamStar (T x)) ρ := by
    simp_rw [lagrangianPot_def]; exact integrable_finsetSum _ fun k _ ↦ (hmap_k k).1.const_mul _
  have hT_pot_eq : ∫ x, lagrangianPot ω lamStar (T x) ∂ρ = ∑ k : Fin K, lamStar k * fBar k := by
    simp_rw [lagrangianPot_def]
    rw [integral_finsetSum _ fun k _ ↦ (hmap_k k).1.const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, (hmap_k k).2]
  have hdual_eq_T : ENNReal.ofReal (dualFunctional ρ ω fBar lamStar) =
      TauCeti.transportMapCost cHalf ρ T := by
    rw [dualFunctional_def, pointwiseInf_eq_comp_dualOptimalMap]
    simp_rw [pointwiseObj_def]
    rw [integral_sub hT_sq_int hT_pot_int, hT_pot_eq, sub_add_cancel,
      TauCeti.transportMapCost_def,
      ofReal_integral_eq_lintegral_ofReal hT_sq_int (.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun x ↦ by simp only [cHalf, sub_sq_comm]
  exact ⟨le_antisymm hdual_le_K (hK_le_M.trans (hM_le_T.trans hdual_eq_T.symm.le)),
    le_antisymm (hdual_le_K.trans hK_le_M) (hM_le_T.trans hdual_eq_T.symm.le)⟩

end DualDifferentiabilityAndExistence

end Papers.arxiv_2601_06830
