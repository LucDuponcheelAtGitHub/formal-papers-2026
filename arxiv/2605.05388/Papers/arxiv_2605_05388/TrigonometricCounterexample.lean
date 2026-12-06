module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05388.HybridSequence

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Trigonometric Sharpness Counterexample for Identically Distributed Pairs

Formalizes Proposition 3 and Equation (1) from
Jnaneshwar Baslingker and Bálint Virág, *The Efron-Stein inequality for identically distributed
pairs* (`arXiv:2605.05388`, `Efron-Stein.tex`, lines 105--133):
for independent $X_1, \dots, X_n$ uniform on $[0, 2\pi]$ and
$Y_i = (X_i + 2\varepsilon) \bmod 2\pi$, the pairs $(X_i, Y_i)$ are independent across $i$ and
identically distributed within each coordinate, yet non-exchangeable for $\sin(2\varepsilon) \ne 0$,
and for $f(x) = \sin(x_1 + \dots + x_n)$ the ratio
$E(Z_n - Z_0)^2 / \sum_{i=1}^n E(Z_i - Z_{i-1})^2$ converges to $n$ as $\varepsilon \to 0$.

## Main declarations

* **Uniform measure on $[0, 2\pi]$ and modulo-$2\pi$ reduction**:
  - `Papers.arxiv_2605_05388.uniformTwoPiMeasure`,
    `Papers.arxiv_2605_05388.uniformTwoPiMeasure_def`,
    `Papers.arxiv_2605_05388.isProbabilityMeasure_uniformTwoPiMeasure`,
    `Papers.arxiv_2605_05388.uniformTwoPiMeasure_singleton`,
    `Papers.arxiv_2605_05388.aemeasurable_of_map_eq_uniformTwoPiMeasure`.
  - `Papers.arxiv_2605_05388.modTwoPi`, `Papers.arxiv_2605_05388.modTwoPi_def`,
    `Papers.arxiv_2605_05388.modTwoPi_nonneg`, `Papers.arxiv_2605_05388.modTwoPi_lt`,
    `Papers.arxiv_2605_05388.modTwoPi_mem_Ico`, `Papers.arxiv_2605_05388.sin_modTwoPi`,
    `Papers.arxiv_2605_05388.cos_modTwoPi`, `Papers.arxiv_2605_05388.sin_add_modTwoPi`,
    `Papers.arxiv_2605_05388.sin_sum_modTwoPi`,
    `Papers.arxiv_2605_05388.measurable_modTwoPi`,
    `Papers.arxiv_2605_05388.measurePreserving_modTwoPi_add`,
    `Papers.arxiv_2605_05388.integral_cos_add_sq_uniformTwoPiMeasure`.
* **Trigonometric counterexample (Proposition 3, Equation (1))**:
  - `Papers.arxiv_2605_05388.sumSin`, `Papers.arxiv_2605_05388.sumSin_def`,
    `Papers.arxiv_2605_05388.sumSin_zero`, `Papers.arxiv_2605_05388.measurable_sumSin`.
  - `Papers.arxiv_2605_05388.identDistrib_modTwoPi`,
    `Papers.arxiv_2605_05388.not_isExchangeablePair_modTwoPi`,
    `Papers.arxiv_2605_05388.iIndepFun_pair_modTwoPi`.
  - `Papers.arxiv_2605_05388.integral_trigonometric_last_sub_zero_sq`,
    `Papers.arxiv_2605_05388.integral_trigonometric_step_sq`,
    `Papers.arxiv_2605_05388.tendsto_trigonometric_efronStein_ratio`,
    `Papers.arxiv_2605_05388.exists_trigonometric_sharpness_witness`.

## Source correspondence

* `Efron-Stein.tex`:
  - Proposition 3 and Equation (1) (lines 105--133):
    `Papers.arxiv_2605_05388.identDistrib_modTwoPi`,
    `Papers.arxiv_2605_05388.not_isExchangeablePair_modTwoPi`,
    `Papers.arxiv_2605_05388.iIndepFun_pair_modTwoPi`,
    `Papers.arxiv_2605_05388.integral_trigonometric_last_sub_zero_sq`,
    `Papers.arxiv_2605_05388.integral_trigonometric_step_sq`,
    `Papers.arxiv_2605_05388.tendsto_trigonometric_efronStein_ratio`,
    `Papers.arxiv_2605_05388.exists_trigonometric_sharpness_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open MeasureTheory ProbabilityTheory

/-! ### 1. Uniform Measure on `[0, 2π]` and `mod 2π` Shift -/

section UniformTwoPi

/-- The uniform probability measure on the closed interval `[0, 2 * π]`, defined by conditioning
Lebesgue measure on `Set.Icc 0 (2 * Real.pi)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformTwoPiMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc 0 (2 * Real.pi))

/-- Definitional expansion of `Papers.arxiv_2605_05388.uniformTwoPiMeasure`. -/
theorem uniformTwoPiMeasure_def :
    uniformTwoPiMeasure = ProbabilityTheory.cond volume (Set.Icc 0 (2 * Real.pi)) :=
  rfl

/-- `Papers.arxiv_2605_05388.uniformTwoPiMeasure` is a probability measure. -/
instance isProbabilityMeasure_uniformTwoPiMeasure : IsProbabilityMeasure uniformTwoPiMeasure := by
  rw [uniformTwoPiMeasure_def]
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc]
    simpa [sub_zero] using Real.two_pi_pos
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

private lemma uniformTwoPiMeasure_eq_uniformMeasure :
    uniformTwoPiMeasure = TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) := by
  ext s hs
  rw [uniformTwoPiMeasure_def, cond_apply measurableSet_Icc,
    TauCeti.Probability.uniformMeasure_apply, Real.volume_Icc, Set.inter_comm]
  congr 1
  rw [← Measure.restrict_apply' measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    Measure.restrict_apply' measurableSet_Ioc]

/-- Every singleton has measure zero under `Papers.arxiv_2605_05388.uniformTwoPiMeasure`. -/
@[simp]
theorem uniformTwoPiMeasure_singleton (x : ℝ) : uniformTwoPiMeasure {x} = 0 := by
  rw [uniformTwoPiMeasure_def, cond_apply measurableSet_Icc]
  have hzero : volume (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {x}) = 0 :=
    measure_mono_null Set.inter_subset_right Real.volume_singleton
  simp [hzero]

/-- Any random variable on a nonzero measure space whose pushforward is
`Papers.arxiv_2605_05388.uniformTwoPiMeasure` is almost everywhere measurable. -/
theorem aemeasurable_of_map_eq_uniformTwoPiMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NeZero P] {X : Ω → ℝ} (hX : P.map X = uniformTwoPiMeasure) :
    AEMeasurable X P := by
  by_contra hnot
  have hP : P ≠ 0 := NeZero.ne P
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot hP] at hX
  have hsing := congrArg (fun μ : Measure ℝ ↦ μ {Classical.ofNonempty}) hX
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)] at hsing

/-- Reduction modulo `2 * π` onto `[0, 2 * π)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def modTwoPi (x : ℝ) : ℝ :=
  x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋

/-- Definitional expansion of `Papers.arxiv_2605_05388.modTwoPi`. -/
theorem modTwoPi_def (x : ℝ) :
    modTwoPi x = x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ :=
  rfl

/-- `Papers.arxiv_2605_05388.modTwoPi` always takes nonnegative values. -/
theorem modTwoPi_nonneg (x : ℝ) : 0 ≤ modTwoPi x := by
  rw [modTwoPi_def, mul_comm (2 * Real.pi)]
  exact Int.sub_floor_div_mul_nonneg x Real.two_pi_pos

/-- `Papers.arxiv_2605_05388.modTwoPi` always takes values strictly less than `2 * π`. -/
theorem modTwoPi_lt (x : ℝ) : modTwoPi x < 2 * Real.pi := by
  rw [modTwoPi_def, mul_comm (2 * Real.pi)]
  exact Int.sub_floor_div_mul_lt x Real.two_pi_pos

/-- `Papers.arxiv_2605_05388.modTwoPi x` lies in `Set.Ico 0 (2 * Real.pi)`. -/
theorem modTwoPi_mem_Ico (x : ℝ) : modTwoPi x ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨modTwoPi_nonneg x, modTwoPi_lt x⟩

private lemma modTwoPi_eq_sub_int_mul (x : ℝ) :
    modTwoPi x = x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
  rw [modTwoPi_def, mul_comm]

/-- `Real.sin` is invariant under `Papers.arxiv_2605_05388.modTwoPi`. -/
@[simp, grind =]
theorem sin_modTwoPi (x : ℝ) : Real.sin (modTwoPi x) = Real.sin x := by
  rw [modTwoPi_eq_sub_int_mul, Real.sin_sub_int_mul_two_pi]

/-- `Real.cos` is invariant under `Papers.arxiv_2605_05388.modTwoPi`. -/
@[simp, grind =]
theorem cos_modTwoPi (x : ℝ) : Real.cos (modTwoPi x) = Real.cos x := by
  rw [modTwoPi_eq_sub_int_mul, Real.cos_sub_int_mul_two_pi]

/-- Shifting an angle by `Papers.arxiv_2605_05388.modTwoPi x` does not change `Real.sin`. -/
@[simp]
theorem sin_add_modTwoPi (a x : ℝ) : Real.sin (a + modTwoPi x) = Real.sin (a + x) := by
  rw [modTwoPi_eq_sub_int_mul, ← add_sub_assoc, Real.sin_sub_int_mul_two_pi]

/-- Summing `Papers.arxiv_2605_05388.modTwoPi` over a finite set leaves `Real.sin` unchanged. -/
theorem sin_sum_modTwoPi {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    Real.sin (∑ i ∈ s, modTwoPi (g i)) = Real.sin (∑ i ∈ s, g i) := by
  have hsum : ∑ i ∈ s, modTwoPi (g i) =
      (∑ i ∈ s, g i) - ((∑ i ∈ s, ⌊g i / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
    simp_rw [modTwoPi_eq_sub_int_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, Int.cast_sum]
  rw [hsum, Real.sin_sub_int_mul_two_pi]

/-- Measurability of `Papers.arxiv_2605_05388.modTwoPi`. -/
@[fun_prop]
theorem measurable_modTwoPi : Measurable modTwoPi := by
  have hfn : modTwoPi = fun x : ℝ ↦ x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ :=
    funext modTwoPi_def
  rw [hfn]
  have hfl : Measurable (fun x : ℝ ↦ (⌊x / (2 * Real.pi)⌋ : ℝ)) :=
    (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.div_const (2 * Real.pi)))
  exact measurable_id.sub (measurable_const.mul hfl)

private lemma coe_equivIco_eq_modTwoPi (x : ℝ) :
    let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    (AddCircle.equivIco (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi)) : ℝ) = modTwoPi x := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  change (QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 (x : AddCircle (2 * Real.pi)) : ℝ) =
    modTwoPi x
  rw [QuotientAddGroup.equivIcoMod_coe]
  symm
  rw [eq_comm, toIcoMod_eq_iff]
  refine ⟨by simpa only [zero_add] using modTwoPi_mem_Ico x, ⌊x / (2 * Real.pi)⌋, ?_⟩
  rw [modTwoPi_eq_sub_int_mul, zsmul_eq_mul]
  ring

/-- Shifting by `c` and reducing modulo `2 * π` preserves
`Papers.arxiv_2605_05388.uniformTwoPiMeasure`. -/
theorem measurePreserving_modTwoPi_add (c : ℝ) :
    MeasurePreserving (fun x ↦ modTwoPi (x + c)) uniformTwoPiMeasure uniformTwoPiMeasure := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmeas : Measurable (fun x ↦ modTwoPi (x + c)) :=
    measurable_modTwoPi.comp (measurable_id.add measurable_const)
  have h1 : MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      uniformTwoPiMeasure AddCircle.haarAddCircle := by
    refine ⟨AddCircle.measurable_mk', ?_⟩
    rw [uniformTwoPiMeasure_eq_uniformMeasure]
    simpa only [zero_add] using TauCeti.Probability.map_coe_uniformMeasure (T := 2 * Real.pi) 0
  have h2 : MeasurePreserving (fun θ : AddCircle (2 * Real.pi) ↦ θ + (c : AddCircle (2 * Real.pi)))
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    measurePreserving_add_right AddCircle.haarAddCircle (c : AddCircle (2 * Real.pi))
  have h3 : MeasurePreserving
      (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ))
      AddCircle.haarAddCircle uniformTwoPiMeasure := by
    refine ⟨measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable,
      ?_⟩
    rw [uniformTwoPiMeasure_eq_uniformMeasure]
    simpa only [zero_add] using
      TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := 2 * Real.pi) 0
  have hcomp := (h3.comp (h2.comp h1))
  have hfun : ((fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) ∘
      ((fun θ : AddCircle (2 * Real.pi) ↦ θ + (c : AddCircle (2 * Real.pi))) ∘
      ((↑) : ℝ → AddCircle (2 * Real.pi)))) = fun x ↦ modTwoPi (x + c) := by
    ext x
    simp only [Function.comp_apply, ← QuotientAddGroup.mk_add]
    exact coe_equivIco_eq_modTwoPi (x + c)
  refine ⟨hmeas, ?_⟩
  rw [← hfun]
  exact hcomp.map_eq

/-- For every phase shift `θ`, the expectation of `Real.cos (x + θ) ^ 2` under
`Papers.arxiv_2605_05388.uniformTwoPiMeasure` equals `1 / 2`. -/
theorem integral_cos_add_sq_uniformTwoPiMeasure (θ : ℝ) :
    ∫ x, Real.cos (x + θ) ^ 2 ∂uniformTwoPiMeasure = 1 / 2 := by
  rw [uniformTwoPiMeasure_eq_uniformMeasure,
    TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le,
    intervalIntegral.integral_comp_add_right (fun x ↦ Real.cos x ^ 2) θ,
    zero_add, add_comm (2 * Real.pi) θ, integral_cos_sq,
    Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hnum :
      (Real.cos θ * Real.sin θ - Real.cos θ * Real.sin θ + (θ + 2 * Real.pi) - θ) / 2 =
        Real.pi := by
    ring
  rw [hnum, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

end UniformTwoPi

/-! ### 2. Trigonometric Counterexample (Proposition 3, Equation (1)) -/

section TrigonometricCounterexample

/-- The sine-of-sum test function `f(x_1, ..., x_n) = sin(x_1 + ... + x_n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sumSin {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sin (∑ i : Fin n, x i)

/-- Definitional expansion of `Papers.arxiv_2605_05388.sumSin`. -/
theorem sumSin_def {n : ℕ} (x : Fin n → ℝ) :
    sumSin x = Real.sin (∑ i : Fin n, x i) :=
  rfl

/-- Evaluating `Papers.arxiv_2605_05388.sumSin` on `Fin 0` gives `0`. -/
@[simp, grind =]
theorem sumSin_zero (x : Fin 0 → ℝ) : sumSin x = 0 := by
  simp [sumSin_def]

/-- Measurability of `Papers.arxiv_2605_05388.sumSin`. -/
@[fun_prop]
theorem measurable_sumSin {n : ℕ} : Measurable (sumSin (n := n)) := by
  have hfn : (sumSin (n := n)) = fun x : Fin n → ℝ ↦ Real.sin (∑ i : Fin n, x i) :=
    funext sumSin_def
  rw [hfn]
  exact Real.continuous_sin.measurable.comp
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)

/-- Shifting a `Papers.arxiv_2605_05388.uniformTwoPiMeasure`-distributed random variable by
`2 * ε` modulo `2 * π` preserves its distribution. -/
theorem identDistrib_modTwoPi {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_law : ∀ i, P.map (X i) = uniformTwoPiMeasure) (ε : ℝ) :
    ∀ i, IdentDistrib (X i) (fun ω ↦ modTwoPi (X i ω + 2 * ε)) P P := by
  intro i
  have hX_ae : AEMeasurable (X i) P := aemeasurable_of_map_eq_uniformTwoPiMeasure (hX_law i)
  have hshift_meas : Measurable (fun x : ℝ ↦ modTwoPi (x + 2 * ε)) :=
    measurable_modTwoPi.comp (measurable_id.add measurable_const)
  refine ⟨hX_ae, hshift_meas.comp_aemeasurable hX_ae, ?_⟩
  rw [show (fun ω ↦ modTwoPi (X i ω + 2 * ε)) = (fun x ↦ modTwoPi (x + 2 * ε)) ∘ X i from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hshift_meas.aemeasurable hX_ae, hX_law i,
    (measurePreserving_modTwoPi_add (2 * ε)).map_eq]

/-- When `Real.sin (2 * ε) ≠ 0`, the pair `(X, modTwoPi (X + 2 * ε))` is never exchangeable. -/
theorem not_isExchangeablePair_modTwoPi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {ε : ℝ}
    (hsin : Real.sin (2 * ε) ≠ 0) :
    ¬ IsExchangeablePair X (fun ω ↦ modTwoPi (X ω + 2 * ε)) P := by
  intro hexch
  let Y : Ω → ℝ := fun ω ↦ modTwoPi (X ω + 2 * ε)
  have hY : AEMeasurable Y P :=
    (measurable_modTwoPi.comp (measurable_id.add measurable_const)).comp_aemeasurable hX
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.sin (p.2 - p.1)
  have hg_aem : AEStronglyMeasurable g (P.map (fun ω ↦ (X ω, Y ω))) :=
    (Real.continuous_sin.comp (continuous_snd.sub continuous_fst)).measurable.aestronglyMeasurable
  have hg_aem' : AEStronglyMeasurable g (P.map (fun ω ↦ (Y ω, X ω))) :=
    (Real.continuous_sin.comp (continuous_snd.sub continuous_fst)).measurable.aestronglyMeasurable
  have hmap : ∫ p, g p ∂(P.map (fun ω ↦ (X ω, Y ω))) =
      ∫ p, g p ∂(P.map (fun ω ↦ (Y ω, X ω))) := by
    rw [hexch.map_eq]
  rw [integral_map (hX.prodMk hY) hg_aem, integral_map (hY.prodMk hX) hg_aem'] at hmap
  have hL : ∀ ω, g (X ω, Y ω) = Real.sin (2 * ε) := by
    intro ω
    dsimp [g, Y]
    rw [modTwoPi_eq_sub_int_mul]
    have hdiff : X ω + 2 * ε - ↑⌊(X ω + 2 * ε) / (2 * Real.pi)⌋ * (2 * Real.pi) - X ω =
        2 * ε - ↑⌊(X ω + 2 * ε) / (2 * Real.pi)⌋ * (2 * Real.pi) := by ring
    rw [hdiff, Real.sin_sub_int_mul_two_pi]
  have hR : ∀ ω, g (Y ω, X ω) = -Real.sin (2 * ε) := by
    intro ω
    have hneg : g (Y ω, X ω) = -g (X ω, Y ω) := by
      dsimp [g]
      rw [← Real.sin_neg, neg_sub]
    rw [hneg, hL ω]
  simp_rw [hL, hR] at hmap
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at hmap
  exact hsin (by linarith)

/-- Mutually independent coordinate variables `X i` with law `uniformTwoPiMeasure` yield mutually
independent pairs `(X i, modTwoPi (X i + 2 * ε))`. -/
theorem iIndepFun_pair_modTwoPi {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = uniformTwoPiMeasure) (ε : ℝ) :
    iIndepFun (fun i ω ↦ (X i ω, modTwoPi (X i ω + 2 * ε))) P := by
  have hX_ae : ∀ i, AEMeasurable (X i) P := fun i ↦
    aemeasurable_of_map_eq_uniformTwoPiMeasure (hX_law i)
  have hpair_meas : ∀ _ : ι, Measurable (fun x : ℝ ↦ (x, modTwoPi (x + 2 * ε))) := fun _ ↦
    measurable_id.prodMk (measurable_modTwoPi.comp (measurable_id.add measurable_const))
  exact hX_ind.comp₀ (fun _ x ↦ (x, modTwoPi (x + 2 * ε))) hX_ae
    (fun i ↦ (hpair_meas i).aemeasurable)

private lemma integral_cos_add_sq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hUV : IndepFun U V P)
    (hU_law : P.map U = uniformTwoPiMeasure) (hV_ae : AEMeasurable V P) (θ : ℝ) :
    ∫ ω, Real.cos (U ω + V ω + θ) ^ 2 ∂P = 1 / 2 := by
  have hU_ae : AEMeasurable U P := aemeasurable_of_map_eq_uniformTwoPiMeasure hU_law
  have hprod : P.map (fun ω ↦ (U ω, V ω)) = uniformTwoPiMeasure.prod (P.map V) := by
    rw [hUV.map_prod_eq_prod_map_map hU_ae hV_ae, hU_law]
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.cos (p.1 + p.2 + θ) ^ 2
  have hg_cont : Continuous g := (Real.continuous_cos.comp
    ((continuous_fst.add continuous_snd).add continuous_const)).pow 2
  have hg_aem : AEStronglyMeasurable g (P.map (fun ω ↦ (U ω, V ω))) :=
    hg_cont.measurable.aestronglyMeasurable
  have hg_int : Integrable g (uniformTwoPiMeasure.prod (P.map V)) := by
    refine Integrable.of_bound hg_cont.measurable.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_cos_le_one _)
  calc
    ∫ ω, Real.cos (U ω + V ω + θ) ^ 2 ∂P
        = ∫ p, g p ∂(P.map (fun ω ↦ (U ω, V ω))) :=
          (integral_map (hU_ae.prodMk hV_ae) hg_aem).symm
    _ = ∫ p, g p ∂(uniformTwoPiMeasure.prod (P.map V)) := by rw [hprod]
    _ = ∫ v, ∫ u, Real.cos (u + (v + θ)) ^ 2 ∂uniformTwoPiMeasure ∂(P.map V) := by
          rw [integral_prod_symm g hg_int]
          simp_rw [g, add_assoc]
    _ = ∫ _v, (1 / 2 : ℝ) ∂(P.map V) := by
          simp_rw [integral_cos_add_sq_uniformTwoPiMeasure]
    _ = 1 / 2 := by simp

/-- Global squared discrepancy `E[(Z_n - Z_0)^2] = 2 sin^2(n ε)` for the trigonometric
counterexample of Proposition 3. -/
theorem integral_trigonometric_last_sub_zero_sq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX_ind : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = uniformTwoPiMeasure) (ε : ℝ) :
    ∫ ω, (hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) (Fin.last n) ω -
      hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) 0 ω) ^ 2 ∂P =
        2 * Real.sin ((n : ℝ) * ε) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  have hX_ae : ∀ i, AEMeasurable (X i) P := fun i ↦
    aemeasurable_of_map_eq_uniformTwoPiMeasure (hX_law i)
  have hdiff_eq : ∀ ω, (hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) (Fin.last n) ω -
      hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) 0 ω) ^ 2 =
      4 * Real.sin ((n : ℝ) * ε) ^ 2 *
        Real.cos (X 0 ω + (∑ j ∈ Finset.univ.erase 0, X j ω) + (n : ℝ) * ε) ^ 2 := by
    intro ω
    rw [hybridInterp_last, hybridInterp_zero]
    dsimp only
    rw [sumSin_def, sumSin_def, sin_sum_modTwoPi]
    have hsum_add : ∑ i : Fin n, (X i ω + 2 * ε) =
        (∑ i : Fin n, X i ω) + 2 * ((n : ℝ) * ε) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hsplit : ∑ i : Fin n, X i ω = X 0 ω + ∑ j ∈ Finset.univ.erase 0, X j ω :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ X i ω) (Finset.mem_univ 0)).symm
    rw [hsum_add, Real.sin_sub_sin]
    have htrig :
        2 * Real.sin ((∑ i : Fin n, X i ω - (∑ i : Fin n, X i ω + 2 * ((n : ℝ) * ε))) / 2) *
          Real.cos ((∑ i : Fin n, X i ω + (∑ i : Fin n, X i ω + 2 * ((n : ℝ) * ε))) / 2) =
        -2 * Real.sin ((n : ℝ) * ε) *
          Real.cos (X 0 ω + (∑ j ∈ Finset.univ.erase 0, X j ω) + (n : ℝ) * ε) := by
      have ha : (∑ i : Fin n, X i ω - (∑ i : Fin n, X i ω + 2 * ((n : ℝ) * ε))) / 2 =
          -((n : ℝ) * ε) := by ring
      have hb : (∑ i : Fin n, X i ω + (∑ i : Fin n, X i ω + 2 * ((n : ℝ) * ε))) / 2 =
          X 0 ω + (∑ j ∈ Finset.univ.erase 0, X j ω) + (n : ℝ) * ε := by
        rw [← hsplit]; ring
      rw [ha, hb, Real.sin_neg]
      ring
    rw [htrig]
    ring
  simp_rw [hdiff_eq, integral_const_mul]
  have hind0 : IndepFun (X 0) (fun ω ↦ ∑ j ∈ Finset.univ.erase 0, X j ω) P := by
    have h0 := (hX_ind.indepFun_finsetSum_of_notMem₀ hX_ae (Finset.notMem_erase 0 Finset.univ)).symm
    have hsum_fn : (fun ω ↦ ∑ j ∈ Finset.univ.erase 0, X j ω) =
        ∑ j ∈ Finset.univ.erase 0, X j := by
      ext ω
      simp
    rwa [hsum_fn]
  have hV_ae : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.univ.erase 0, X j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ hX_ae j
  rw [integral_cos_add_sq_of_indepFun hind0 (hX_law 0) hV_ae ((n : ℝ) * ε)]
  ring

/-- Local step squared discrepancy `E[(Z_i - Z_{i-1})^2] = 2 sin^2(ε)` for each coordinate `i`
in Proposition 3. -/
theorem integral_trigonometric_step_sq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = uniformTwoPiMeasure) (ε : ℝ) (i : Fin n) :
    ∫ ω, (hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) i.succ ω -
      hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) i.castSucc ω) ^ 2 ∂P =
        2 * Real.sin ε ^ 2 := by
  let Y : Fin n → Ω → ℝ := fun j ω ↦ modTwoPi (X j ω + 2 * ε)
  change ∫ ω, (hybridInterp sumSin X Y i.succ ω -
      hybridInterp sumSin X Y i.castSucc ω) ^ 2 ∂P = 2 * Real.sin ε ^ 2
  have hX_ae : ∀ j, AEMeasurable (X j) P := fun j ↦
    aemeasurable_of_map_eq_uniformTwoPiMeasure (hX_law j)
  let T : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase i, hybridCoord X Y i.castSucc ω j
  have hdiff_eq : ∀ ω, (hybridInterp sumSin X Y i.succ ω -
      hybridInterp sumSin X Y i.castSucc ω) ^ 2 =
      4 * Real.sin ε ^ 2 * Real.cos (X i ω + T ω + ε) ^ 2 := by
    intro ω
    have hsplit : ∑ x ∈ Finset.univ, hybridCoord X Y i.castSucc ω x =
        hybridCoord X Y i.castSucc ω i + T ω :=
      (Finset.add_sum_erase Finset.univ (hybridCoord X Y i.castSucc ω) (Finset.mem_univ i)).symm
    have hupd : ∑ x ∈ Finset.univ, Function.update (hybridCoord X Y i.castSucc ω) i (X i ω) x =
        X i ω + T ω := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, add_comm]
    have hi_val : hybridCoord X Y i.castSucc ω i = modTwoPi (X i ω + 2 * ε) := by
      rw [hybridCoord_apply, Fin.val_castSucc, ite_eq_right (lt_irrefl _)]
    rw [hybridInterp_apply, hybridInterp_apply, sumSin_def, sumSin_def,
      hybridCoord_succ_eq_update, hupd, hsplit, hi_val,
      add_comm (X i ω) (T ω), add_comm (modTwoPi (X i ω + 2 * ε)) (T ω),
      sin_add_modTwoPi, ← add_assoc (T ω) (X i ω) (2 * ε), Real.sin_sub_sin]
    have htrig : 2 * Real.sin ((T ω + X i ω - (T ω + X i ω + 2 * ε)) / 2) *
        Real.cos ((T ω + X i ω + (T ω + X i ω + 2 * ε)) / 2) =
        -2 * Real.sin ε * Real.cos (T ω + X i ω + ε) := by
      have ha : (T ω + X i ω - (T ω + X i ω + 2 * ε)) / 2 = -ε := by ring
      have hb : (T ω + X i ω + (T ω + X i ω + 2 * ε)) / 2 = T ω + X i ω + ε := by ring
      rw [ha, hb, Real.sin_neg]
      ring
    rw [htrig, add_comm (T ω) (X i ω)]
    ring
  simp_rw [hdiff_eq, integral_const_mul]
  let g : Fin n → ℝ → ℝ := fun j x ↦
    if j = i then x else if (j : ℕ) < (i : ℕ) then x else modTwoPi (x + 2 * ε)
  have hg_meas : ∀ j, Measurable (g j) := by
    intro j
    dsimp [g]
    split_ifs
    · exact measurable_id
    · exact measurable_id
    · exact measurable_modTwoPi.comp (measurable_id.add measurable_const)
  have hind_g : iIndepFun (fun j ω ↦ g j (X j ω)) P :=
    hX_ind.comp₀ g hX_ae fun j ↦ (hg_meas j).aemeasurable
  have hind_sum : IndepFun (fun ω ↦ ∑ j ∈ Finset.univ.erase i, g j (X j ω))
      (fun ω ↦ g i (X i ω)) P := by
    have h0 := hind_g.indepFun_finsetSum_of_notMem₀
      (fun j ↦ (hg_meas j).comp_aemeasurable (hX_ae j)) (Finset.notMem_erase i Finset.univ)
    have hsum_fn : (fun ω ↦ ∑ j ∈ Finset.univ.erase i, g j (X j ω)) =
        ∑ j ∈ Finset.univ.erase i, fun ω ↦ g j (X j ω) := by
      ext ω
      simp
    rwa [hsum_fn]
  have hTi : (fun ω ↦ ∑ j ∈ Finset.univ.erase i, g j (X j ω)) = T := by
    ext ω
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [g, hne, ↓reduceIte, hybridCoord_apply, Fin.val_castSucc, Y]
  have hXi : (fun ω ↦ g i (X i ω)) = X i := by
    ext ω
    simp [g]
  rw [hTi, hXi] at hind_sum
  have hT_ae : AEMeasurable T P := by
    refine Finset.aemeasurable_fun_sum _ fun j _ ↦ ?_
    simp only [hybridCoord_apply, Fin.val_castSucc, Y]
    split_ifs
    · exact hX_ae j
    · exact (measurable_modTwoPi.comp (measurable_id.add measurable_const)).comp_aemeasurable
        (hX_ae j)
  rw [integral_cos_add_sq_of_indepFun hind_sum.symm (hX_law i) hT_ae ε]
  ring

/-- **Proposition 3, Equation (1)**: as `ε → 0`, the Efron--Stein ratio converges to
`n`, showing the Cauchy--Schwarz factor `n` is sharp for independent identically distributed
(non-exchangeable) pairs. -/
theorem tendsto_trigonometric_efronStein_ratio {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX_ind : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = uniformTwoPiMeasure) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        (∫ ω, (hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) (Fin.last n) ω -
          hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) 0 ω) ^ 2 ∂P) /
          ∑ i : Fin n, ∫ ω,
            (hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) i.succ ω -
              hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) i.castSucc ω) ^ 2 ∂P)
      (nhdsWithin 0 {0}ᶜ) (nhds (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h_id_lim : Filter.Tendsto (fun ε : ℝ ↦ Real.sin ε / ε) (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
    Real.tendsto_sin_div_nhdsNE_zero
  have h_mul_map : Filter.Tendsto (fun ε : ℝ ↦ (n : ℝ) * ε)
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun ε : ℝ ↦ (n : ℝ) * ε) := continuous_const.mul continuous_id
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_ne_zero hn_ne hε
  have h_n_lim : Filter.Tendsto (fun ε : ℝ ↦ Real.sin ((n : ℝ) * ε) / ((n : ℝ) * ε))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp h_mul_map
  have h_lim : Filter.Tendsto
      (fun ε : ℝ ↦ (n : ℝ) * (Real.sin ((n : ℝ) * ε) / ((n : ℝ) * ε)) ^ 2 /
        (Real.sin ε / ε) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (n : ℝ)) := by
    have hnum : Filter.Tendsto
        (fun ε : ℝ ↦ (n : ℝ) * (Real.sin ((n : ℝ) * ε) / ((n : ℝ) * ε)) ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds ((n : ℝ) * 1 ^ 2)) :=
      tendsto_const_nhds.mul (h_n_lim.pow 2)
    have hden : Filter.Tendsto (fun ε : ℝ ↦ (Real.sin ε / ε) ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds (1 ^ 2)) :=
      h_id_lim.pow 2
    simpa only [one_pow, mul_one, div_one] using
      (hnum.div hden (by norm_num)).congr (fun ε ↦ Pi.div_apply _ _ ε)
  refine h_lim.congr' ?_
  have hIoo : Set.Ioo (-Real.pi) Real.pi ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with ε hεIoo hε0
  have hε_ne : ε ≠ 0 := hε0
  have hsin_ne : Real.sin ε ≠ 0 := by
    rcases lt_or_gt_of_ne hε_ne with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hεIoo.1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos hεIoo.2).ne'
  rw [integral_trigonometric_last_sub_zero_sq hX_ind hX_law ε]
  simp_rw [integral_trigonometric_step_sq hX_ind hX_law ε, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne, hε_ne, hsin_ne]

/-- Concrete product-space witness for Proposition 3 on `Fin n → ℝ` equipped with the
product of `Papers.arxiv_2605_05388.uniformTwoPiMeasure`. -/
theorem exists_trigonometric_sharpness_witness (n : ℕ) [NeZero n] :
    ∃ (P : Measure (Fin n → ℝ)) (X : Fin n → (Fin n → ℝ) → ℝ),
      P = (Measure.pi fun _ : Fin n ↦ uniformTwoPiMeasure) ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧
      (∀ i, P.map (X i) = uniformTwoPiMeasure) ∧
      (∀ ε i, IdentDistrib (X i) (fun ω ↦ modTwoPi (X i ω + 2 * ε)) P P) ∧
      (∀ ε, Real.sin (2 * ε) ≠ 0 →
        ∀ i, ¬ IsExchangeablePair (X i) (fun ω ↦ modTwoPi (X i ω + 2 * ε)) P) ∧
      (∀ ε, iIndepFun (fun i ω ↦ (X i ω, modTwoPi (X i ω + 2 * ε))) P) ∧
      (∀ ε, ∫ ω, (hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) (Fin.last n) ω -
        hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) 0 ω) ^ 2 ∂P =
          2 * Real.sin ((n : ℝ) * ε) ^ 2) ∧
      (∀ ε (i : Fin n), ∫ ω, (hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε))
          i.succ ω -
        hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) i.castSucc ω) ^ 2 ∂P =
          2 * Real.sin ε ^ 2) ∧
      Filter.Tendsto
        (fun ε : ℝ ↦
          (∫ ω, (hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) (Fin.last n) ω -
            hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) 0 ω) ^ 2 ∂P) /
            ∑ i : Fin n, ∫ ω,
              (hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) i.succ ω -
                hybridInterp sumSin X (fun i ω ↦ modTwoPi (X i ω + 2 * ε)) i.castSucc ω) ^ 2 ∂P)
        (nhdsWithin 0 {0}ᶜ) (nhds (n : ℝ)) := by
  let μ : Fin n → Measure ℝ := fun _ ↦ uniformTwoPiMeasure
  let P : Measure (Fin n → ℝ) := Measure.pi μ
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_ind : iIndepFun X P :=
    iIndepFun_pi (X := fun (_ : Fin n) (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hX_law : ∀ i, P.map (X i) = uniformTwoPiMeasure := fun i ↦
    (measurePreserving_eval μ i).map_eq
  refine ⟨P, X, rfl, inferInstance, hX_meas, hX_ind, hX_law, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ε ↦ identDistrib_modTwoPi hX_law ε
  · exact fun ε hsin i ↦ not_isExchangeablePair_modTwoPi (hX_meas i).aemeasurable hsin
  · exact fun ε ↦ iIndepFun_pair_modTwoPi hX_ind hX_law ε
  · exact fun ε ↦ integral_trigonometric_last_sub_zero_sq hX_ind hX_law ε
  · exact fun ε i ↦ integral_trigonometric_step_sq hX_ind hX_law ε i
  · exact tendsto_trigonometric_efronStein_ratio hX_ind hX_law

end TrigonometricCounterexample

end Papers.arxiv_2605_05388
