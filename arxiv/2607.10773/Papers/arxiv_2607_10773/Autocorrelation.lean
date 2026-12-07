module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Autocorrelation, Distribution Uniqueness, and Expectation Limit

This module formalizes the first half of Section 3 of Tang and Zhou (`arXiv:2607.10773v2`),
proved under standard Lean axioms:

- **Circle lift of an $L^2([0, 1])$ density**: lifts $g : \mathbb{R} \to \mathbb{R}$ via
  `AddCircle.equivIco 1 0` to `circleLiftDensity g : UnitAddCircle → ℝ`, proving nonnegativity,
  a.e. strong measurability, and $L^2(\mathbb{T})$ membership (`memLp_circleLiftDensity`).
- **Autocorrelation function**: defines `circleAutocorr g t` ($f(t) = \int_{\mathbb{T}}
  g_{\mathbb{T}}(x) g_{\mathbb{T}}(x + t)\,dx$), proves nonnegativity, evaluation at
  $(\gamma : \mathrm{UnitAddCircle})$ as $\int_0^1 g(x) g(\{x + \gamma\})\,dx$
  (`circleAutocorr_coe`), and continuity on $\mathbb{T}$ (`continuous_circleAutocorr`).
- **Law uniqueness and circle pushforward**: defines `unitDensityMeasure g`, proves it is a
  probability measure when `IsAbsContDistFunWithDensity G g`, shows any random variable with
  distribution function $G$ on $[0, 1]$ has law `unitDensityMeasure g`, and identifies its
  pushforward to `UnitAddCircle` (`map_coe_unitDensityMeasure`).
- **Difference law and expectation limit**: computes $\mathbb{P}(x_m - x_n \in B(\gamma, r))$
  (`measureReal_sub_mem_closedBall`), proves the exact expectation identity
  `integral_weakPairCorrFn_eq`, and establishes
  $\lim_{N \to \infty} \mathbb{E}[R_N(\gamma, s, \delta)] = 2 s \int_0^1 g(x) g(\{x + \gamma\})\,dx$
  (`tendsto_integral_weakPairCorrFn`).

## Main declarations

- `Papers.«arxiv-2607.10773».circleLiftDensity`
- `Papers.«arxiv-2607.10773».memLp_circleLiftDensity`
- `Papers.«arxiv-2607.10773».circleAutocorr`
- `Papers.«arxiv-2607.10773».circleAutocorr_coe`
- `Papers.«arxiv-2607.10773».continuous_circleAutocorr`
- `Papers.«arxiv-2607.10773».unitDensityMeasure`
- `Papers.«arxiv-2607.10773».map_eq_unitDensityMeasure_of_hasDistFunOnUnit`
- `Papers.«arxiv-2607.10773».map_coe_unitDensityMeasure`
- `Papers.«arxiv-2607.10773».measureReal_sub_mem_closedBall`
- `Papers.«arxiv-2607.10773».integral_weakPairCorrFn_eq`
- `Papers.«arxiv-2607.10773».tendsto_integral_weakPairCorrFn`

## Source correspondence

- Section 3 (density lift and autocorrelation continuity): `circleLiftDensity`,
  `memLp_circleLiftDensity`, `circleAutocorr`, `circleAutocorr_coe`, `continuous_circleAutocorr`.
- Section 3 (`\eqref{density function of Xi-Xj}` and `\eqref{epc}`):
  `unitDensityMeasure`, `map_eq_unitDensityMeasure_of_hasDistFunOnUnit`,
  `map_coe_unitDensityMeasure`, `measureReal_sub_mem_closedBall`,
  `integral_weakPairCorrFn_eq`, `tendsto_integral_weakPairCorrFn`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2607_10773

/-! ### Circle Lift of a Density on `[0, 1]` -/

/-- The canonical lift of a density $g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ to the unit
circle $\mathbb{T} = \mathrm{UnitAddCircle}$ via `AddCircle.equivIco 1 0`. -/
noncomputable def circleLiftDensity (g : ℝ → ℝ) (t : UnitAddCircle) : ℝ :=
  g (AddCircle.equivIco 1 0 t : ℝ)

/-- Definitional unfolding of `circleLiftDensity`. -/
theorem circleLiftDensity_def (g : ℝ → ℝ) (t : UnitAddCircle) :
    circleLiftDensity g t = g (AddCircle.equivIco 1 0 t : ℝ) := by
  rfl

/-- On $[0, 1)$, `circleLiftDensity g` agrees with `g`. -/
theorem circleLiftDensity_coe_of_mem_Ico (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    circleLiftDensity g (x : UnitAddCircle) = g x := by
  rw [circleLiftDensity_def, AddCircle.equivIco_coe_eq (by simpa only [zero_add] using hx)]

/-- For every real $x$, evaluating `circleLiftDensity g` at `(x : UnitAddCircle)` yields
`periodicUnitExt g x`, i.e. $g(\{x\})$. -/
theorem circleLiftDensity_coe_eq_periodicUnitExt (g : ℝ → ℝ) (x : ℝ) :
    circleLiftDensity g (x : UnitAddCircle) = periodicUnitExt g x := by
  have hz : ((⌊x⌋ : ℝ) : UnitAddCircle) = 0 := by
    rw [← mul_one (⌊x⌋ : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero]
  have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    conv_lhs => rw [← Int.fract_add_floor x, QuotientAddGroup.mk_add, hz, add_zero]
  rw [hcoe, circleLiftDensity_coe_of_mem_Ico g ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩,
    periodicUnitExt_def]

/-- If $g \ge 0$ on $[0, 1]$, then `circleLiftDensity g` is nonnegative everywhere on
`UnitAddCircle`. -/
theorem circleLiftDensity_nonneg {g : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (t : UnitAddCircle) :
    0 ≤ circleLiftDensity g t := by
  rw [circleLiftDensity_def]
  have ht : (AddCircle.equivIco (1 : ℝ) 0 t : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 t).2
  exact hg _ (Set.Ico_subset_Icc_self ht)

private lemma ae_ne_zero_unitAddCircle : ∀ᵐ t : UnitAddCircle, t ≠ 0 := by
  rw [ae_iff]
  have h0 : volume ({(0 : UnitAddCircle)} : Set UnitAddCircle) = 0 := by
    rw [← Metric.closedBall_zero (x := (0 : UnitAddCircle)), AddCircle.volume_closedBall]
    simp
  simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using h0

private lemma circleLiftDensity_ae_eq_liftIoc (g : ℝ → ℝ) :
    circleLiftDensity g =ᵐ[volume] AddCircle.liftIoc (1 : ℝ) 0 g := by
  filter_upwards [ae_ne_zero_unitAddCircle] with t ht
  exact (AddCircle.liftIoc_eq_liftIco_of_ne (x := (t : UnitAddCircle)) ht).symm

private lemma measurePreserving_coe_equivIoc :
    MeasurePreserving (fun t : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 t : ℝ))
      (volume : Measure UnitAddCircle) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hcomp := (measurePreserving_subtype_coe
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 0 + 1))).comp
    (AddCircle.measurePreserving_equivIoc 1)
  simpa only [zero_add, Function.comp_def] using hcomp

/-- If $g$ is a.e. strongly measurable on $[0, 1]$, then `circleLiftDensity g` is a.e. strongly
measurable on `UnitAddCircle`. -/
theorem aestronglyMeasurable_circleLiftDensity {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    AEStronglyMeasurable (circleLiftDensity g) (volume : Measure UnitAddCircle) :=
  ((hg.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self
    le_rfl)).comp_quasiMeasurePreserving
    measurePreserving_coe_equivIoc.quasiMeasurePreserving).congr
    (circleLiftDensity_ae_eq_liftIoc g).symm

/-- If $g \in L^2([0, 1])$, then `circleLiftDensity g` belongs to $L^2(\mathbb{T})$. -/
theorem memLp_circleLiftDensity {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MemLp (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) :=
  ((hg.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self
    le_rfl)).comp_measurePreserving measurePreserving_coe_equivIoc).ae_eq
    (circleLiftDensity_ae_eq_liftIoc g).symm

/-! ### Autocorrelation Function on `UnitAddCircle` -/

/-- The autocorrelation function
$f(t) = \int_{\mathbb{T}} g_{\mathbb{T}}(x) g_{\mathbb{T}}(x + t)\,dx$ associated to a density
$g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$. -/
noncomputable def circleAutocorr (g : ℝ → ℝ) (t : UnitAddCircle) : ℝ :=
  ∫ x : UnitAddCircle, circleLiftDensity g x * circleLiftDensity g (x + t)

/-- Definitional unfolding of `circleAutocorr`. -/
theorem circleAutocorr_def (g : ℝ → ℝ) (t : UnitAddCircle) :
    circleAutocorr g t =
      ∫ x : UnitAddCircle, circleLiftDensity g x * circleLiftDensity g (x + t) := by
  rfl

/-- If $g \ge 0$ on $[0, 1]$, then `circleAutocorr g` is nonnegative everywhere. -/
theorem circleAutocorr_nonneg {g : ℝ → ℝ} (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x)
    (t : UnitAddCircle) :
    0 ≤ circleAutocorr g t := by
  rw [circleAutocorr_def]
  exact integral_nonneg fun x ↦
    mul_nonneg (circleLiftDensity_nonneg hg x) (circleLiftDensity_nonneg hg (x + t))

/-- Evaluating `circleAutocorr g` at $(\gamma : \mathrm{UnitAddCircle})$ gives the periodic
autocorrelation integral $\int_0^1 g(x) g(\{x + \gamma\})\,dx$. -/
theorem circleAutocorr_coe (g : ℝ → ℝ) (γ : ℝ) :
    circleAutocorr g (γ : UnitAddCircle) =
      ∫ x in (0 : ℝ)..1, g x * g (Int.fract (x + γ)) := by
  rw [circleAutocorr_def, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  have heq : (fun x : ℝ ↦
      circleLiftDensity g (x : UnitAddCircle) *
        circleLiftDensity g ((x : UnitAddCircle) + (γ : UnitAddCircle))) =
      fun x : ℝ ↦ periodicUnitExt g x * periodicUnitExt g (x + γ) := by
    funext x
    rw [← QuotientAddGroup.mk_add, circleLiftDensity_coe_eq_periodicUnitExt,
      circleLiftDensity_coe_eq_periodicUnitExt]
  rw [heq, integral_periodicUnitExt_mul]

private lemma integrable_circleLiftDensity_mul_shift {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (t : UnitAddCircle) :
    Integrable (fun x : UnitAddCircle ↦ circleLiftDensity g x * circleLiftDensity g (x + t))
      (volume : Measure UnitAddCircle) :=
  (memLp_circleLiftDensity hg).integrable_mul
    ((memLp_circleLiftDensity hg).comp_measurePreserving (measurePreserving_add_right volume t))

/-- If $g \in L^2([0, 1])$, then `circleAutocorr g` is continuous on `UnitAddCircle`. -/
theorem continuous_circleAutocorr {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Continuous (circleAutocorr g) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hG : MemLp (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) :=
    memLp_circleLiftDensity hg
  have htend_shift : Tendsto (fun h : UnitAddCircle ↦
      eLpNorm (fun y : UnitAddCircle ↦
        circleLiftDensity g (y + h) - circleLiftDensity g y) 2
        (volume : Measure UnitAddCircle)) (nhds 0) (nhds 0) :=
    hG.tendsto_eLpNorm_comp_add_sub (by norm_num) (by norm_num)
  have htend_sub : Tendsto (fun t : UnitAddCircle ↦ t - t₀) (nhds t₀) (nhds 0) := by
    simpa only [sub_self] using
      (Continuous.continuousAt (continuous_sub_right t₀) (x := t₀)).tendsto
  have htend_diff : Tendsto (fun t : UnitAddCircle ↦
      eLpNorm (fun x : UnitAddCircle ↦
        circleLiftDensity g (x + t) - circleLiftDensity g (x + t₀)) 2
        (volume : Measure UnitAddCircle)) (nhds t₀) (nhds 0) := by
    refine (htend_shift.comp htend_sub).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]
    have hcomp : (fun x : UnitAddCircle ↦
        circleLiftDensity g (x + t) - circleLiftDensity g (x + t₀)) =
        (fun y : UnitAddCircle ↦
          circleLiftDensity g (y + (t - t₀)) - circleLiftDensity g y) ∘ (· + t₀) := by
      funext x
      simp only [Function.comp_apply, add_assoc, add_sub_cancel]
    have hmeas : AEStronglyMeasurable
        (fun y : UnitAddCircle ↦ circleLiftDensity g (y + (t - t₀)) - circleLiftDensity g y)
        (volume : Measure UnitAddCircle) :=
      (hG.comp_measurePreserving
        (measurePreserving_add_right volume (t - t₀))).aestronglyMeasurable.sub
        hG.aestronglyMeasurable
    rw [hcomp]
    exact (eLpNorm_comp_measurePreserving hmeas (measurePreserving_add_right volume t₀)).symm
  have htend_mul : Tendsto (fun t : UnitAddCircle ↦
      eLpNorm (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) *
        eLpNorm (fun x : UnitAddCircle ↦
          circleLiftDensity g (x + t) - circleLiftDensity g (x + t₀)) 2
          (volume : Measure UnitAddCircle)) (nhds t₀) (nhds 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul htend_diff (Or.inr hG.eLpNorm_ne_top)
  refine tendsto_iff_eNorm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_mul
      (fun _ ↦ bot_le) fun t ↦ ?_)
  have hsub : circleAutocorr g t - circleAutocorr g t₀ =
      ∫ x : UnitAddCircle, circleLiftDensity g x *
        (circleLiftDensity g (x + t) - circleLiftDensity g (x + t₀)) := by
    rw [circleAutocorr_def, circleAutocorr_def,
      ← integral_sub (integrable_circleLiftDensity_mul_shift hg t)
        (integrable_circleLiftDensity_mul_shift hg t₀)]
    congr 1 with x
    ring
  rw [hsub]
  calc
    ‖∫ x : UnitAddCircle, circleLiftDensity g x *
        (circleLiftDensity g (x + t) - circleLiftDensity g (x + t₀))‖ₑ
        ≤ eLpNorm (fun x : UnitAddCircle ↦ circleLiftDensity g x *
            (circleLiftDensity g (x + t) - circleLiftDensity g (x + t₀))) 1
            (volume : Measure UnitAddCircle) :=
          (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) *
          eLpNorm (fun x : UnitAddCircle ↦
            circleLiftDensity g (x + t) - circleLiftDensity g (x + t₀)) 2
            (volume : Measure UnitAddCircle) := by
          have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (· * ·) (1 : NNReal)
            continuous_mul (μ := (volume : Measure UnitAddCircle))
            (ae_of_all (volume : Measure UnitAddCircle) fun x ↦ by
              simpa only [NNReal.coe_one, one_mul] using norm_mul_le _ _)
            (r := 1) zero_lt_one (f := circleLiftDensity g)
            (g := fun x : UnitAddCircle ↦
              circleLiftDensity g (x + t) - circleLiftDensity g (x + t₀)) (p := 2) (q := 2)
          simpa only [ENNReal.coe_one, one_mul] using hle

/-! ### Distribution Function Uniqueness and Circle Pushforward -/

/-- The probability measure on $\mathbb{R}$ supported on $[0, 1)$ with density $g$. -/
noncomputable def unitDensityMeasure (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (g x)

/-- Definitional unfolding of `unitDensityMeasure`. -/
theorem unitDensityMeasure_def (g : ℝ → ℝ) :
    unitDensityMeasure g =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (g x) := by
  rfl

private lemma unitDensityMeasure_Iio_of_le_zero (g : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    unitDensityMeasure g (Set.Iio u) = 0 := by
  rw [unitDensityMeasure_def, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have hempty : Set.Iio u ∩ Set.Ico (0 : ℝ) 1 = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦
      (Set.mem_Iio.mp hx.1).not_ge (hu.trans (Set.mem_Ico.mp hx.2).1)
  rw [hempty, Measure.restrict_empty, lintegral_zero_measure]

private lemma unitDensityMeasure_Iio_of_mem_Icc {G g : ℝ → ℝ}
    (hg : IsAbsContDistFunWithDensity G g) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    unitDensityMeasure g (Set.Iio u) = ENNReal.ofReal (G u) := by
  have hinter : Set.Iio u ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) u := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le hu1⟩⟩
  rw [unitDensityMeasure_def, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, hinter, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hint : Integrable g (volume.restrict (Set.Ioc (0 : ℝ) u)) :=
    hg.2.1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hu1))
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) u)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      hg.1 x (Set.Icc_subset_Icc_right hu1 (Set.Ioc_subset_Icc_self hx))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hu0,
    ← hg.2.2.2 u ⟨hu0, hu1⟩]

private lemma unitDensityMeasure_univ {G g : ℝ → ℝ}
    (hg : IsAbsContDistFunWithDensity G g) :
    unitDensityMeasure g Set.univ = 1 := by
  rw [unitDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hint : Integrable g (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hg.2.1.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hg.1 x (Set.Ioc_subset_Icc_self hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le zero_le_one,
    hg.2.2.1, ENNReal.ofReal_one]

/-- When `IsAbsContDistFunWithDensity G g`, `unitDensityMeasure g` is a probability measure. -/
theorem isProbabilityMeasure_unitDensityMeasure {G g : ℝ → ℝ}
    (hg : IsAbsContDistFunWithDensity G g) :
    IsProbabilityMeasure (unitDensityMeasure g) :=
  ⟨unitDensityMeasure_univ hg⟩

/-- Any real random variable with distribution function $G$ on $[0, 1]$ has law
`unitDensityMeasure g`. -/
theorem map_eq_unitDensityMeasure_of_hasDistFunOnUnit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {G g : ℝ → ℝ}
    (hXm : Measurable X) (hXG : HasDistFunOnUnit X P G)
    (hg : IsAbsContDistFunWithDensity G g) :
    P.map X = unitDensityMeasure g := by
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iio)
    (fun n : ℕ ↦ Set.Iio ((n : ℝ) + 1))
    ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iio (α := ℝ)))
    isPiSystem_Iio ?_ (fun n ↦ ⟨(n : ℝ) + 1, rfl⟩) (fun n ↦ measure_ne_top _ _) ?_
  · ext x; simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, by linarith⟩
  · rintro _ ⟨u, rfl⟩
    rw [Measure.map_apply hXm measurableSet_Iio]
    change P {ω | X ω < u} = unitDensityMeasure g (Set.Iio u)
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [unitDensityMeasure_Iio_of_le_zero g hu0]
      have h0 : P {ω | X ω < 0} = 0 := by
        have hG0 : G 0 = 0 := by
          rw [hg.2.2.2 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same]
        rw [← ofReal_measureReal, hXG 0 le_rfl zero_le_one, hG0, ENNReal.ofReal_zero]
      have hsub : {ω | X ω < u} ⊆ {ω | X ω < 0} := fun ω hω ↦ lt_of_lt_of_le hω hu0
      exact le_antisymm ((measure_mono hsub).trans h0.le) bot_le
    · rcases le_or_gt u 1 with hu1 | hu1
      · rw [unitDensityMeasure_Iio_of_mem_Icc hg hu0.le hu1,
          ← ofReal_measureReal (s := {ω | X ω < u}), hXG u hu0.le hu1]
      · have hinter : Set.Iio u ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
          exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hx.2.trans hu1, hx⟩⟩
        have hU : unitDensityMeasure g (Set.Iio u) = 1 := by
          rw [unitDensityMeasure_def, withDensity_apply _ measurableSet_Iio,
            Measure.restrict_restrict measurableSet_Iio, hinter,
            ← Measure.restrict_univ (μ := volume.restrict (Set.Ico (0 : ℝ) 1)),
            ← withDensity_apply _ MeasurableSet.univ, ← unitDensityMeasure_def]
          exact unitDensityMeasure_univ hg
        have h1 : P {ω | X ω < 1} = 1 := by
          have hG1 : G 1 = 1 := by rw [hg.2.2.2 1 ⟨zero_le_one, le_rfl⟩, hg.2.2.1]
          rw [← ofReal_measureReal, hXG 1 zero_le_one le_rfl, hG1, ENNReal.ofReal_one]
        have hsub : {ω | X ω < 1} ⊆ {ω | X ω < u} := fun ω hω ↦ lt_trans hω hu1
        rw [hU]
        exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
          (h1.symm.le.trans (measure_mono hsub))

/-- Pushing `unitDensityMeasure g` forward along the quotient map $\mathbb{R} \to \mathbb{T}$
yields the measure with density `circleLiftDensity g` on `UnitAddCircle`. -/
theorem map_coe_unitDensityMeasure (g : ℝ → ℝ) :
    (unitDensityMeasure g).map ((↑) : ℝ → UnitAddCircle) =
      (volume : Measure UnitAddCircle).withDensity
        fun t ↦ ENNReal.ofReal (circleLiftDensity g t) := by
  ext S hS
  rw [Measure.map_apply AddCircle.measurable_mk' hS, unitDensityMeasure_def,
    withDensity_apply _ (AddCircle.measurable_mk' hS),
    Measure.restrict_restrict (AddCircle.measurable_mk' hS), withDensity_apply _ hS]
  have heq : ∫⁻ x in ((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Ico (0 : ℝ) 1,
      ENNReal.ofReal (g x) =
      ∫⁻ x in ((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Ico (0 : ℝ) 1,
        ENNReal.ofReal (circleLiftDensity g (x : UnitAddCircle)) :=
    setLIntegral_congr_fun ((AddCircle.measurable_mk' hS).inter measurableSet_Ico)
      fun x hx ↦ by rw [circleLiftDensity_coe_of_mem_Ico g hx.2]
  have hae : ((((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Ico (0 : ℝ) 1 : Set ℝ)) =ᵐ[volume]
      (((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Ioc (0 : ℝ) 1 : Set ℝ) := by
    filter_upwards [Ico_ae_eq_Ioc] with x hx
    simp only [Set.mem_inter_iff]
    rw [show (x ∈ Set.Ico (0 : ℝ) 1) = (x ∈ Set.Ioc (0 : ℝ) 1) from propext hx]
  rw [heq, Measure.restrict_congr_set hae,
    ← setLIntegral_indicator (t := Set.Ioc (0 : ℝ) 1) (AddCircle.measurable_mk' hS)]
  have hind : (fun x : ℝ ↦ (((↑) : ℝ → UnitAddCircle) ⁻¹' S).indicator
      (fun x ↦ ENNReal.ofReal (circleLiftDensity g (x : UnitAddCircle))) x) =
      fun x : ℝ ↦ S.indicator (fun t ↦ ENNReal.ofReal (circleLiftDensity g t))
        (x : UnitAddCircle) := by
    funext x; by_cases hx : (x : UnitAddCircle) ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mpr hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hx)]
  rw [show ∫⁻ x in Set.Ioc (0 : ℝ) 1, (((↑) : ℝ → UnitAddCircle) ⁻¹' S).indicator
        (fun x ↦ ENNReal.ofReal (circleLiftDensity g (x : UnitAddCircle))) x =
      ∫⁻ x in Set.Ioc (0 : ℝ) (0 + 1),
        S.indicator (fun t ↦ ENNReal.ofReal (circleLiftDensity g t)) (x : UnitAddCircle) by
      rw [zero_add, hind], UnitAddCircle.lintegral_preimage 0, lintegral_indicator hS]

/-! ### Difference Distribution and Expectation Limit -/

private lemma map_coe_eq_withDensity_of_hasDistFunOnUnit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {G g : ℝ → ℝ}
    (hXm : Measurable X) (hXG : HasDistFunOnUnit X P G)
    (hg : IsAbsContDistFunWithDensity G g) :
    P.map (fun ω ↦ (X ω : UnitAddCircle)) =
      (volume : Measure UnitAddCircle).withDensity
        fun t ↦ ENNReal.ofReal (circleLiftDensity g t) := by
  rw [← map_coe_unitDensityMeasure g,
    ← map_eq_unitDensityMeasure_of_hasDistFunOnUnit hXm hXG hg,
    Measure.map_map AddCircle.measurable_mk' hXm]
  rfl

private lemma integrable_circleAutocorr {g : ℝ → ℝ}
    (hg_mem : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Integrable (circleAutocorr g) (volume : Measure UnitAddCircle) :=
  (continuous_circleAutocorr hg_mem).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma prod_withDensity_sub_mem {g : ℝ → ℝ}
    (hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x)
    (hg_mem : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {f₀ : UnitAddCircle → ℝ≥0∞} (hf₀_m : Measurable f₀)
    (hf₀_ae : (fun t ↦ ENNReal.ofReal (circleLiftDensity g t)) =ᵐ[volume] f₀)
    (B : Set UnitAddCircle) (hB : MeasurableSet B) :
    (((volume : Measure UnitAddCircle).withDensity f₀).prod
      ((volume : Measure UnitAddCircle).withDensity f₀)) {p | p.1 - p.2 ∈ B} =
      ∫⁻ t in B, ENNReal.ofReal (circleAutocorr g t) := by
  let S : Set (UnitAddCircle × UnitAddCircle) := {p | p.1 - p.2 ∈ B}
  have hS_meas : MeasurableSet S := hB.preimage (continuous_fst.sub continuous_snd).measurable
  rw [Measure.prod_apply hS_meas]
  have hinner : ∀ x : UnitAddCircle,
      ((volume : Measure UnitAddCircle).withDensity f₀) (Prod.mk x ⁻¹' S) =
        ∫⁻ t in B, f₀ (x - t) := by
    intro x
    have hslice_m : MeasurableSet (Prod.mk x ⁻¹' S) := hS_meas.preimage measurable_prodMk_left
    rw [withDensity_apply _ hslice_m, ← lintegral_indicator hslice_m,
      ← (Measure.measurePreserving_sub_left volume x).lintegral_comp_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding]
    have hind_sub : (fun t : UnitAddCircle ↦ (Prod.mk x ⁻¹' S).indicator f₀ (x - t)) =
        B.indicator (fun t ↦ f₀ (x - t)) := by
      funext t; by_cases ht : t ∈ B
      · rw [Set.indicator_of_mem (show x - t ∈ Prod.mk x ⁻¹' S by
          change x - (x - t) ∈ B; simpa only [sub_sub_cancel] using ht), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem (show x - t ∉ Prod.mk x ⁻¹' S by
          change ¬ (x - (x - t) ∈ B); simpa only [sub_sub_cancel] using ht),
          Set.indicator_of_notMem ht]
    rw [hind_sub, lintegral_indicator hB]
  have hm_slice : Measurable fun x : UnitAddCircle ↦
      ((volume : Measure UnitAddCircle).withDensity f₀) (Prod.mk x ⁻¹' S) :=
    measurable_measure_prodMk_left hS_meas
  rw [lintegral_withDensity_eq_lintegral_mul (volume : Measure UnitAddCircle) hf₀_m hm_slice]
  have h_eq2 : ∫⁻ x : UnitAddCircle,
        (f₀ * fun x ↦
          ((volume : Measure UnitAddCircle).withDensity f₀) (Prod.mk x ⁻¹' S)) x =
      ∫⁻ x : UnitAddCircle, ∫⁻ t : UnitAddCircle,
        B.indicator (fun t ↦ f₀ x * f₀ (x - t)) t := by
    refine lintegral_congr fun x ↦ ?_
    dsimp only [Pi.mul_apply]
    have hm_ind : Measurable fun t : UnitAddCircle ↦ B.indicator (fun t ↦ f₀ (x - t)) t :=
      (hf₀_m.comp (measurable_const.sub measurable_id)).indicator hB
    rw [hinner x, ← lintegral_indicator hB, ← lintegral_const_mul _ hm_ind]
    exact lintegral_congr fun t ↦ by by_cases ht : t ∈ B <;> simp [ht]
  have hm_2d : Measurable fun p : UnitAddCircle × UnitAddCircle ↦
      B.indicator (fun t ↦ f₀ p.1 * f₀ (p.1 - t)) p.2 := by
    have hfun : (fun p : UnitAddCircle × UnitAddCircle ↦
        B.indicator (fun t ↦ f₀ p.1 * f₀ (p.1 - t)) p.2) =
        (Set.univ ×ˢ B).indicator
          fun p : UnitAddCircle × UnitAddCircle ↦ f₀ p.1 * f₀ (p.1 - p.2) := by
      funext ⟨x, t⟩; by_cases ht : t ∈ B
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ x, ht⟩)]
      · rw [Set.indicator_of_notMem ht,
          Set.indicator_of_notMem (fun h ↦ ht (Set.mem_prod.mp h).2)]
    rw [hfun]
    exact ((hf₀_m.comp measurable_fst).mul
      (hf₀_m.comp (measurable_fst.sub measurable_snd))).indicator (MeasurableSet.univ.prod hB)
  rw [h_eq2, ← lintegral_prod _ hm_2d.aemeasurable, lintegral_prod_symm' _ hm_2d]
  have hin_swap : (fun t : UnitAddCircle ↦ ∫⁻ x : UnitAddCircle,
      B.indicator (fun t ↦ f₀ x * f₀ (x - t)) t) =
      B.indicator fun t ↦ ENNReal.ofReal (circleAutocorr g t) := by
    funext t; by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht]; simp_rw [Set.indicator_of_mem ht]
      have hshift : ∫⁻ x : UnitAddCircle, f₀ x * f₀ (x - t) =
          ∫⁻ y : UnitAddCircle, f₀ (y + t) * f₀ y := by
        simpa only [add_sub_cancel_right] using
          (lintegral_add_right_eq_self (fun x ↦ f₀ x * f₀ (x - t)) t).symm
      have h2 : f₀ ∘ (· + t) =ᵐ[(volume : Measure UnitAddCircle)]
          (fun u ↦ ENNReal.ofReal (circleLiftDensity g u)) ∘ (· + t) :=
        (measurePreserving_add_right (volume : Measure UnitAddCircle)
          t).quasiMeasurePreserving.ae_eq_comp hf₀_ae.symm
      have hae_mul : (fun y : UnitAddCircle ↦ f₀ (y + t) * f₀ y) =ᵐ[volume]
          fun y : UnitAddCircle ↦
            ENNReal.ofReal (circleLiftDensity g y * circleLiftDensity g (y + t)) := by
        filter_upwards [hf₀_ae.symm, h2] with y hy1 hy2
        change f₀ (y + t) = ENNReal.ofReal (circleLiftDensity g (y + t)) at hy2
        rw [hy1, hy2, mul_comm]
        exact (ENNReal.ofReal_mul (circleLiftDensity_nonneg hg0 y)).symm
      have hnn_y : 0 ≤ᵐ[(volume : Measure UnitAddCircle)] fun y : UnitAddCircle ↦
          circleLiftDensity g y * circleLiftDensity g (y + t) :=
        ae_of_all _ fun y ↦ mul_nonneg (circleLiftDensity_nonneg hg0 y)
          (circleLiftDensity_nonneg hg0 (y + t))
      rw [hshift, lintegral_congr_ae hae_mul,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_circleLiftDensity_mul_shift hg_mem t)
          hnn_y,
        circleAutocorr_def]
    · rw [Set.indicator_of_notMem ht]; simp_rw [Set.indicator_of_notMem ht]; rw [lintegral_zero]
  dsimp only
  rw [hin_swap, lintegral_indicator hB]

private lemma measureReal_sub_mem_closedBall_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {G g : ℝ → ℝ}
    (hXm : Measurable X) (hYm : Measurable Y) (hIndep : IndepFun X Y P)
    (hXG : HasDistFunOnUnit X P G) (hYG : HasDistFunOnUnit Y P G)
    (hg : IsAbsContDistFunWithDensity G g)
    (hg_mem : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (γ : UnitAddCircle) (r : ℝ) :
    P.real {ω | ((X ω - Y ω : ℝ) : UnitAddCircle) ∈ Metric.closedBall γ r} =
      ∫ t in Metric.closedBall γ r, circleAutocorr g t := by
  let fT : UnitAddCircle → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (circleLiftDensity g t)
  have hfT_aem : AEMeasurable fT (volume : Measure UnitAddCircle) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (aestronglyMeasurable_circleLiftDensity hg_mem.aestronglyMeasurable).aemeasurable
  let f₀ : UnitAddCircle → ℝ≥0∞ := hfT_aem.mk fT
  let μ : Measure UnitAddCircle := (volume : Measure UnitAddCircle).withDensity f₀
  let Y₁ : Ω → UnitAddCircle := fun ω ↦ (X ω : UnitAddCircle)
  let Y₂ : Ω → UnitAddCircle := fun ω ↦ (Y ω : UnitAddCircle)
  have hY₁m : Measurable Y₁ := AddCircle.measurable_mk'.comp hXm
  have hY₂m : Measurable Y₂ := AddCircle.measurable_mk'.comp hYm
  have hμ_eq : (volume : Measure UnitAddCircle).withDensity fT = μ :=
    withDensity_congr_ae hfT_aem.ae_eq_mk
  let S : Set (UnitAddCircle × UnitAddCircle) := {p | p.1 - p.2 ∈ Metric.closedBall γ r}
  have hS_meas : MeasurableSet S :=
    measurableSet_closedBall.preimage (continuous_fst.sub continuous_snd).measurable
  have hprod_map : P.map (fun ω ↦ (Y₁ ω, Y₂ ω)) = μ.prod μ := by
    rw [(hIndep.comp AddCircle.measurable_mk' AddCircle.measurable_mk').map_prod_eq_prod_map_map
        hY₁m.aemeasurable hY₂m.aemeasurable,
      (map_coe_eq_withDensity_of_hasDistFunOnUnit hXm hXG hg).trans hμ_eq,
      (map_coe_eq_withDensity_of_hasDistFunOnUnit hYm hYG hg).trans hμ_eq]
  have hpre_eq : {ω | ((X ω - Y ω : ℝ) : UnitAddCircle) ∈ Metric.closedBall γ r} =
      (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' S := by
    ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, QuotientAddGroup.mk_sub, Y₁, Y₂]
  have hP_eq : P {ω | ((X ω - Y ω : ℝ) : UnitAddCircle) ∈ Metric.closedBall γ r} =
      ∫⁻ t in Metric.closedBall γ r, ENNReal.ofReal (circleAutocorr g t) := by
    rw [hpre_eq, ← Measure.map_apply (hY₁m.prodMk hY₂m) hS_meas, hprod_map]
    exact prod_withDensity_sub_mem hg.1 hg_mem hfT_aem.measurable_mk hfT_aem.ae_eq_mk
      (Metric.closedBall γ r) measurableSet_closedBall
  have h_ofReal : P {ω | ((X ω - Y ω : ℝ) : UnitAddCircle) ∈ Metric.closedBall γ r} =
      ENNReal.ofReal (∫ t in Metric.closedBall γ r, circleAutocorr g t) := by
    rw [hP_eq, ← ofReal_integral_eq_lintegral_ofReal (integrable_circleAutocorr hg_mem).integrableOn
      (ae_of_all _ fun t ↦ circleAutocorr_nonneg hg.1 t)]
  rw [Measure.real, h_ofReal, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_closedBall fun t _ ↦ circleAutocorr_nonneg hg.1 t)]

/-- For independent random variables $X_n$ with common density $g \in L^2([0, 1])$ and
distinct indices $m \neq n$, the difference $X_m - X_n \bmod 1$ has probability density
`circleAutocorr g` on `UnitAddCircle`. -/
theorem measureReal_sub_mem_closedBall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {G g : ℝ → ℝ}
    (hXm : ∀ k, Measurable (X k)) (hXind : ProbabilityTheory.iIndepFun X P)
    (hXG : ∀ k, HasDistFunOnUnit (X k) P G) (hg : IsAbsContDistFunWithDensity G g)
    (hg_mem : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {m n : ℕ} (hmn : m ≠ n) (γ : UnitAddCircle) (r : ℝ) :
    P.real {ω | ((X m ω - X n ω : ℝ) : UnitAddCircle) ∈ Metric.closedBall γ r} =
      ∫ t in Metric.closedBall γ r, circleAutocorr g t :=
  measureReal_sub_mem_closedBall_of_indepFun (hXm m) (hXm n) (hXind.indepFun hmn)
    (hXG m) (hXG n) hg hg_mem γ r

/-- Exact expectation formula $\mathbb{E}[R_N(\gamma, s, \delta)] =
\frac{N - 1}{N^{1 - \delta}} \int_{B(\gamma, s / N^\delta)} f(t)\,dt$ (`\eqref{epc}`) for
$N \ge 1$. -/
theorem integral_weakPairCorrFn_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {G g : ℝ → ℝ}
    (hXm : ∀ k, Measurable (X k)) (hXind : ProbabilityTheory.iIndepFun X P)
    (hXG : ∀ k, HasDistFunOnUnit (X k) P G) (hg : IsAbsContDistFunWithDensity G g)
    (hg_mem : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (γ s δ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, weakPairCorrFn (fun n ↦ X n ω) γ s δ N ∂P =
      ((N : ℝ) - 1) / (N : ℝ) ^ ((1 : ℝ) - δ) *
        ∫ t in Metric.closedBall (γ : UnitAddCircle) (s / (N : ℝ) ^ δ), circleAutocorr g t := by
  classical
  let E : ℕ × ℕ → Set Ω := fun p ↦
    {ω' : Ω | ((X p.1 ω' - X p.2 ω' : ℝ) : UnitAddCircle) ∈
      Metric.closedBall (γ : UnitAddCircle) (s / (N : ℝ) ^ δ)}
  have hEm : ∀ p : ℕ × ℕ, MeasurableSet (E p) := fun p ↦
    measurableSet_closedBall.preimage (AddCircle.measurable_mk'.comp ((hXm p.1).sub (hXm p.2)))
  have heq : (fun ω : Ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ s δ N) =
      fun ω ↦ ((N : ℝ) ^ ((2 : ℝ) - δ))⁻¹ *
        ∑ p ∈ (Finset.Icc 1 N).offDiag, (E p).indicator 1 ω := by
    funext ω; rw [weakPairCorrFn_def, div_eq_inv_mul]; congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [E, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, Metric.mem_closedBall,
      dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, Real.distInt_def,
      apply_ite ((↑) : ℕ → ℝ), Nat.cast_one, Nat.cast_zero]
  have hterm : ∀ p ∈ (Finset.Icc 1 N).offDiag,
      ∫ ω, (E p).indicator 1 ω ∂P =
        ∫ t in Metric.closedBall (γ : UnitAddCircle) (s / (N : ℝ) ^ δ), circleAutocorr g t := by
    intro p hp; rw [integral_indicator_one (hEm p)]
    exact measureReal_sub_mem_closedBall hXm hXind hXG hg hg_mem (Finset.mem_offDiag.mp hp).2.2
      γ (s / (N : ℝ) ^ δ)
  have hint_ind : ∀ p ∈ (Finset.Icc 1 N).offDiag,
      Integrable (fun ω ↦ (E p).indicator 1 ω) P :=
    fun p _ ↦ (integrable_const (1 : ℝ)).indicator (hEm p)
  rw [heq, integral_const_mul, integral_finsetSum _ hint_ind,
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hcard : ((Finset.Icc 1 N).offDiag.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub (Nat.le_mul_self N),
      Nat.cast_mul]
    ring
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrpow : (N : ℝ) ^ ((2 : ℝ) - δ) = (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) - δ) := by
    rw [show (2 : ℝ) - δ = 1 + ((1 : ℝ) - δ) by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [hcard, hrpow]
  field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos ((1 : ℝ) - δ)).ne']

/-- Expectation limit for the weak inhomogeneous pair correlation function: for every
$\gamma \in \mathbb{R}$, $s > 0$, and $\delta > 0$,
$\lim_{N \to \infty} \mathbb{E}[R_N(\gamma, s, \delta)] =
2s \int_0^1 g(x) g(\{x + \gamma\})\,dx$. -/
theorem tendsto_integral_weakPairCorrFn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {G g : ℝ → ℝ}
    (hXm : ∀ k, Measurable (X k)) (hXind : ProbabilityTheory.iIndepFun X P)
    (hXG : ∀ k, HasDistFunOnUnit (X k) P G) (hg : IsAbsContDistFunWithDensity G g)
    (hg_mem : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (γ : ℝ) {s δ : ℝ} (hs0 : 0 < s) (hδ0 : 0 < δ) :
    Tendsto (fun N ↦ ∫ ω, weakPairCorrFn (fun n ↦ X n ω) γ s δ N ∂P)
      atTop (nhds (2 * s * ∫ x in (0 : ℝ)..1, g x * g (Int.fract (x + γ)))) := by
  have hr_tendsto : Tendsto (fun N : ℕ ↦ s / (N : ℝ) ^ δ) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop)
  have havg : Tendsto (fun N : ℕ ↦
      (2 * (s / (N : ℝ) ^ δ))⁻¹ *
        ∫ t in Metric.closedBall (γ : UnitAddCircle) (s / (N : ℝ) ^ δ), circleAutocorr g t)
      atTop (nhds (circleAutocorr g (γ : UnitAddCircle))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt (circleAutocorr g) (γ : UnitAddCircle) :=
      (continuous_circleAutocorr hg_mem).continuousAt
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    have h2r_tendsto : Tendsto (fun N : ℕ ↦ 2 * (s / (N : ℝ) ^ δ)) atTop (nhds 0) := by
      simpa only [mul_zero] using hr_tendsto.const_mul 2
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and
      ((hr_tendsto.eventually (Iio_mem_nhds hη)).and
        (h2r_tendsto.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hN1, hrη, h2r1⟩ := hN₀ N hN
    let r : ℝ := s / (N : ℝ) ^ δ
    let B : Set UnitAddCircle := Metric.closedBall (γ : UnitAddCircle) r
    have hr_pos : 0 < r := div_pos hs0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) δ)
    have h2r_pos : 0 < 2 * r := by positivity
    have hvol : volume.real B = 2 * r := by
      rw [Measure.real, AddCircle.volume_closedBall, min_eq_right h2r1,
        ENNReal.toReal_ofReal h2r_pos.le]
    have hint_B : IntegrableOn (circleAutocorr g) B (volume : Measure UnitAddCircle) :=
      (integrable_circleAutocorr hg_mem).integrableOn
    have hint_c : IntegrableOn (fun _ : UnitAddCircle ↦ circleAutocorr g (γ : UnitAddCircle))
        B (volume : Measure UnitAddCircle) := integrableOn_const
    have hdiff_eq : (2 * r)⁻¹ * (∫ t in B, circleAutocorr g t) -
          circleAutocorr g (γ : UnitAddCircle) =
        (2 * r)⁻¹ * ∫ t in B, (circleAutocorr g t - circleAutocorr g (γ : UnitAddCircle)) := by
      rw [integral_sub hint_B hint_c, setIntegral_const, hvol, smul_eq_mul]
      field_simp [h2r_pos.ne']
    have hpt : ∀ t ∈ B,
        ‖circleAutocorr g t - circleAutocorr g (γ : UnitAddCircle)‖ ≤ ε / 2 :=
      fun t ht ↦ (hη_ball (lt_of_le_of_lt ht hrη)).le
    have hint_norm : ∫ t in B, ‖circleAutocorr g t - circleAutocorr g (γ : UnitAddCircle)‖ ≤
        (2 * r) * (ε / 2) := by
      have h1 : ∫ t in B, ‖circleAutocorr g t - circleAutocorr g (γ : UnitAddCircle)‖ ≤
          ∫ _ in B, (ε / 2) :=
        setIntegral_mono_on (hint_B.sub hint_c).norm integrableOn_const
          measurableSet_closedBall hpt
      simpa only [setIntegral_const, hvol, smul_eq_mul] using h1
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr h2r_pos)]
    have hle : (2 * r)⁻¹ * |∫ t in B, (circleAutocorr g t - circleAutocorr g (γ : UnitAddCircle))| ≤
        (2 * r)⁻¹ * ((2 * r) * (ε / 2)) :=
      mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hint_norm)
        (inv_nonneg.mpr h2r_pos.le)
    have hsimp : (2 * r)⁻¹ * ((2 * r) * (ε / 2)) = ε / 2 := by field_simp [h2r_pos.ne']
    linarith
  have hinv0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ ↦ 1 - (N : ℝ)⁻¹) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv0
  have hpre : Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹) * (2 * s)) atTop (nhds (2 * s)) := by
    simpa only [one_mul] using hinv.mul tendsto_const_nhds
  rw [← circleAutocorr_coe g γ]
  refine (hpre.mul havg).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [integral_weakPairCorrFn_eq hXm hXind hXG hg hg_mem γ s δ hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrpow : (N : ℝ) ^ ((1 : ℝ) - δ) = (N : ℝ) / (N : ℝ) ^ δ := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
  rw [hrpow, ← mul_assoc]
  congr 1
  field_simp [hNpos.ne', hs0.ne', (Real.rpow_pos_of_pos hNpos δ).ne']

end Papers.arxiv_2607_10773
