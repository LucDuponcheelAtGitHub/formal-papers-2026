module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12713.BirthAndFlux

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Standing Death Profile, Characteristics, and Damped Characteristic Shift

Formalization of the standing death profile assumption `(H2)` (`ass:basic`), the characteristic
curves $X_P, X_W$ and integrating factors $\Lambda_P, \Lambda_W$
(`subsec:wellposedness_setting`, `app:picard`), and the damped characteristic shift semigroup
on $L^1([0, \infty))$ for `arXiv:2603.12713`, inside `namespace Papers.arxiv_2603_12713`.

## Main declarations

* `IsStandingDeathProfile`, `IsStandingDeathProfile.ae_norm_le`, `isStandingDeathProfile_const`,
  `isStandingDeathProfile_step`, `deathZeroExt`: standing bounded nonnegative death profile `(H2)`
  and its zero-extension to `ℝ`.
* `charPos`, `intFactorP`, `intFactorR`, `intFactorDeath`, `intFactorW`: characteristics
  $X_P, X_W$ and integrating factors $\Lambda_P, \Lambda_W$, with change-of-variables,
  additivity, time-Lipschitz, spatial continuity, and constant-death identities.
* `dampedCharShiftCLM`, `dampedCharShift`: damped characteristic shift semigroup on
  $L^1([0, \infty))$ with a.e. formula, semigroup laws, contractivity, cone invariance, joint
  continuity, and constant-death specialization.

## Source correspondence

* `ass:basic` (`H2`): `IsStandingDeathProfile`, `isStandingDeathProfile_const`,
  `isStandingDeathProfile_step`.
* `subsec:wellposedness_setting`, `app:picard`: `charPos`, `intFactorP`, `intFactorR`,
  `intFactorDeath`, `intFactorW`, `intFactorW_eq_integral_of_ge`, `dampedCharShift`.
-/

public section

namespace Papers.arxiv_2603_12713

open MeasureTheory Set Filter
open scoped NNReal Topology

/-! ### Standing Death Profile `(H2)` -/

/-- Standing assumption `(H2)` (`ass:basic`): the TD death profile $\delta$ is measurable,
nonnegative, and essentially bounded on $[0, \infty)$. -/
class IsStandingDeathProfile (δ : ℝ → ℝ) : Prop where
  /-- Strong a.e. measurability of `δ` with respect to `damageMeasure`. -/
  aestronglyMeasurable : AEStronglyMeasurable δ damageMeasure
  /-- Almost-everywhere nonnegativity of `δ` on `[0, ∞)`. -/
  ae_nonneg : ∀ᵐ x ∂damageMeasure, 0 ≤ δ x
  /-- Almost-everywhere upper bound for `δ` on `[0, ∞)`. -/
  ae_bdd : ∃ M_δ : ℝ, ∀ᵐ x ∂damageMeasure, δ x ≤ M_δ

/-- Extract a nonnegative essential supremum bound `‖δ x‖ ≤ M_δ` from `IsStandingDeathProfile`. -/
theorem IsStandingDeathProfile.ae_norm_le {δ : ℝ → ℝ} [hδ : IsStandingDeathProfile δ] :
    ∃ M_δ : ℝ, 0 ≤ M_δ ∧ ∀ᵐ x ∂damageMeasure, ‖δ x‖ ≤ M_δ := by
  obtain ⟨M, hM⟩ := hδ.ae_bdd
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  filter_upwards [hδ.ae_nonneg, hM] with x h0 hle
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact hle.trans (le_max_left _ _)

/-- Every nonnegative constant death rate `fun _ ↦ c` satisfies `IsStandingDeathProfile`. -/
theorem isStandingDeathProfile_const {c : ℝ} (hc : 0 ≤ c) :
    IsStandingDeathProfile (fun _ : ℝ ↦ c) where
  aestronglyMeasurable := aestronglyMeasurable_const
  ae_nonneg := Eventually.of_forall fun _ ↦ hc
  ae_bdd := ⟨c, Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Every nonnegative two-level step death rate satisfies `IsStandingDeathProfile`. -/
theorem isStandingDeathProfile_step {a c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    IsStandingDeathProfile (fun x : ℝ ↦ if x < a then c₁ else c₂) where
  aestronglyMeasurable :=
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  ae_nonneg := Eventually.of_forall fun x ↦ by split_ifs <;> assumption
  ae_bdd := ⟨max c₁ c₂, Eventually.of_forall fun x ↦ by
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]⟩

/-- The reference constant death profile `fun _ ↦ refDelta` satisfies `IsStandingDeathProfile`. -/
instance instIsStandingDeathProfileRefDelta : IsStandingDeathProfile (fun _ : ℝ ↦ refDelta) :=
  isStandingDeathProfile_const refDelta_pos.le

/-- The crypt constant death profile `fun _ ↦ cryptDelta` satisfies `IsStandingDeathProfile`. -/
instance instIsStandingDeathProfileCryptDelta : IsStandingDeathProfile (fun _ : ℝ ↦ cryptDelta) :=
  isStandingDeathProfile_const cryptDelta_pos.le

/-- Zero-extension of a damage death profile `δ` from `[0, ∞)` to `ℝ`. -/
@[expose]
noncomputable def deathZeroExt (δ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Set.Ici (0 : ℝ)).indicator δ x

/-- Definitional unfolding of `deathZeroExt`. -/
theorem deathZeroExt_def (δ : ℝ → ℝ) (x : ℝ) :
    deathZeroExt δ x = (Set.Ici (0 : ℝ)).indicator δ x := rfl

/-- Evaluation lemma for `deathZeroExt`. -/
@[simp, grind =]
theorem deathZeroExt_apply (δ : ℝ → ℝ) (x : ℝ) :
    deathZeroExt δ x = (Set.Ici (0 : ℝ)).indicator δ x := rfl

/-- On `[0, ∞)`, `deathZeroExt δ` agrees with `δ`. -/
theorem deathZeroExt_of_nonneg (δ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    deathZeroExt δ x = δ x := Set.indicator_of_mem hx δ

/-- On `(-∞, 0)`, `deathZeroExt δ` vanishes. -/
theorem deathZeroExt_of_neg (δ : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    deathZeroExt δ x = 0 := Set.indicator_of_notMem (not_le.mpr hx) δ

private lemma aestronglyMeasurable_deathZeroExt (δ : ℝ → ℝ) [hδ : IsStandingDeathProfile δ] :
    AEStronglyMeasurable (deathZeroExt δ) volume :=
  (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr hδ.aestronglyMeasurable

private lemma ae_nonneg_deathZeroExt (δ : ℝ → ℝ) [hδ : IsStandingDeathProfile δ] :
    0 ≤ᵐ[volume] deathZeroExt δ := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hδ.ae_nonneg] with x hx
  by_cases h0 : x ∈ Set.Ici (0 : ℝ)
  · rw [Pi.zero_apply, deathZeroExt_of_nonneg δ h0]; exact hx h0
  · rw [Pi.zero_apply, deathZeroExt_of_neg δ (lt_of_not_ge h0)]

private lemma ae_norm_le_deathZeroExt {δ : ℝ → ℝ} {M_δ : ℝ} (hM0 : 0 ≤ M_δ)
    (hM : ∀ᵐ x ∂damageMeasure, ‖δ x‖ ≤ M_δ) :
    ∀ᵐ x ∂volume, ‖deathZeroExt δ x‖ ≤ M_δ := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hM] with x hx
  by_cases h0 : x ∈ Set.Ici (0 : ℝ)
  · rw [deathZeroExt_of_nonneg δ h0]; exact hx h0
  · rw [deathZeroExt_of_neg δ (lt_of_not_ge h0), norm_zero]; exact hM0

private lemma intervalIntegrable_deathZeroExt (δ : ℝ → ℝ) [IsStandingDeathProfile δ] (a b : ℝ) :
    IntervalIntegrable (deathZeroExt δ) volume a b := by
  obtain ⟨M_δ, hM0, hM⟩ := IsStandingDeathProfile.ae_norm_le (δ := δ)
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := M_δ) (hs := measure_Ioc_lt_top.ne)).mono'
    (aestronglyMeasurable_deathZeroExt δ).restrict
    (ae_restrict_of_ae (ae_norm_le_deathZeroExt hM0 hM))

/-! ### Characteristics and Integrating Factors -/

/-- Characteristic coordinate $X(s; t, x) = x - v(t - s)$ along transport velocity `v`. -/
@[expose]
def charPos (v s t x : ℝ) : ℝ := x - v * (t - s)

/-- Definitional unfolding of `charPos`. -/
theorem charPos_def (v s t x : ℝ) : charPos v s t x = x - v * (t - s) := rfl

/-- Evaluation lemma for `charPos`. -/
@[simp, grind =]
theorem charPos_apply (v s t x : ℝ) : charPos v s t x = x - v * (t - s) := rfl

/-- Stem division integrating factor $\Lambda_P(s; t) = \int_s^t \lambda_P(\bar W(\tau))\,d\tau$. -/
@[expose]
noncomputable def intFactorP (F : LineageFeedback) (W : ℝ → DamageDensity) (s t : ℝ) : ℝ :=
  ∫ τ in s..t, F.«λP» (totalMass (W τ))

/-- Definitional unfolding of `intFactorP`. -/
theorem intFactorP_def (F : LineageFeedback) (W : ℝ → DamageDensity) (s t : ℝ) :
    intFactorP F W s t = ∫ τ in s..t, F.«λP» (totalMass (W τ)) := rfl

/-- Evaluation lemma for `intFactorP`. -/
@[simp, grind =]
theorem intFactorP_apply (F : LineageFeedback) (W : ℝ → DamageDensity) (s t : ℝ) :
    intFactorP F W s t = ∫ τ in s..t, F.«λP» (totalMass (W τ)) := rfl

/-- Dedifferentiation integrating factor
$\Lambda_R(s; t) = \int_s^t \lambda_R(\bar P(\tau))\,d\tau$. -/
@[expose]
noncomputable def intFactorR (F : LineageFeedback) (P : ℝ → DamageDensity) (s t : ℝ) : ℝ :=
  ∫ τ in s..t, F.«λR» (totalMass (P τ))

/-- Definitional unfolding of `intFactorR`. -/
theorem intFactorR_def (F : LineageFeedback) (P : ℝ → DamageDensity) (s t : ℝ) :
    intFactorR F P s t = ∫ τ in s..t, F.«λR» (totalMass (P τ)) := rfl

/-- Evaluation lemma for `intFactorR`. -/
@[simp, grind =]
theorem intFactorR_apply (F : LineageFeedback) (P : ℝ → DamageDensity) (s t : ℝ) :
    intFactorR F P s t = ∫ τ in s..t, F.«λR» (totalMass (P τ)) := rfl

/-- Integrated death hazard along a TD characteristic, using `deathZeroExt δ`. -/
@[expose]
noncomputable def intFactorDeath (δ : ℝ → ℝ) (vW s t x : ℝ) : ℝ :=
  ∫ τ in s..t, deathZeroExt δ (charPos vW τ t x)

/-- Definitional unfolding of `intFactorDeath`. -/
theorem intFactorDeath_def (δ : ℝ → ℝ) (vW s t x : ℝ) :
    intFactorDeath δ vW s t x = ∫ τ in s..t, deathZeroExt δ (charPos vW τ t x) := rfl

/-- Evaluation lemma for `intFactorDeath`. -/
@[simp, grind =]
theorem intFactorDeath_apply (δ : ℝ → ℝ) (vW s t x : ℝ) :
    intFactorDeath δ vW s t x = ∫ τ in s..t, deathZeroExt δ (charPos vW τ t x) := rfl

/-- Total TD integrating factor
$\Lambda_W(s; t, x) = \int_s^t \delta_0(X_W(\tau; t, x))\,d\tau + \Lambda_R(s; t)$. -/
@[expose]
noncomputable def intFactorW (F : LineageFeedback) (δ : ℝ → ℝ) (vW : ℝ)
    (P : ℝ → DamageDensity) (s t x : ℝ) : ℝ :=
  intFactorDeath δ vW s t x + intFactorR F P s t

/-- Definitional unfolding of `intFactorW`. -/
theorem intFactorW_def (F : LineageFeedback) (δ : ℝ → ℝ) (vW : ℝ)
    (P : ℝ → DamageDensity) (s t x : ℝ) :
    intFactorW F δ vW P s t x = intFactorDeath δ vW s t x + intFactorR F P s t := rfl

/-- Evaluation lemma for `intFactorW`. -/
@[simp, grind =]
theorem intFactorW_apply (F : LineageFeedback) (δ : ℝ → ℝ) (vW : ℝ)
    (P : ℝ → DamageDensity) (s t x : ℝ) :
    intFactorW F δ vW P s t x = intFactorDeath δ vW s t x + intFactorR F P s t := rfl

/-- Change-of-variables formula rewriting `intFactorDeath` as a spatial integral along
`[x - vW * (t - s), x]`. -/
theorem intFactorDeath_eq_div_integral (δ : ℝ → ℝ) {vW : ℝ} (hvW : 0 < vW) (s t x : ℝ) :
    intFactorDeath δ vW s t x =
      (1 / vW) * ∫ y in (x - vW * (t - s))..x, deathZeroExt δ y := by
  have hchar : ∀ τ : ℝ, charPos vW τ t x = vW * τ + (x - vW * t) := fun τ ↦ by
    simp only [charPos_apply]; ring
  rw [intFactorDeath_def]
  simp_rw [hchar]
  rw [intervalIntegral.integral_comp_mul_add (deathZeroExt δ) hvW.ne' (x - vW * t), smul_eq_mul,
    one_div, show vW * s + (x - vW * t) = x - vW * (t - s) by ring,
    show vW * t + (x - vW * t) = x by ring]

/-- Translation invariance of `intFactorDeath` in time: it depends only on `t - s`. -/
theorem intFactorDeath_eq_zero_sub (δ : ℝ → ℝ) (vW s t x : ℝ) :
    intFactorDeath δ vW s t x = intFactorDeath δ vW 0 (t - s) x := by
  rw [intFactorDeath_def, intFactorDeath_def]
  have hshift : (∫ τ in (0 : ℝ)..(t - s), deathZeroExt δ (charPos vW τ (t - s) x)) =
      ∫ τ in (0 : ℝ)..(t - s), deathZeroExt δ (charPos vW (τ + s) t x) :=
    intervalIntegral.integral_congr fun τ _ ↦ by congr 1; simp only [charPos_apply]; ring
  rw [hshift,
    intervalIntegral.integral_comp_add_right (fun τ ↦ deathZeroExt δ (charPos vW τ t x)) s,
    zero_add, sub_add_cancel]

/-- Nonnegativity of `intFactorDeath` for `0 < vW`, `s ≤ t`, and a standing death profile. -/
theorem intFactorDeath_nonneg (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW)
    {s t : ℝ} (hst : s ≤ t) (x : ℝ) : 0 ≤ intFactorDeath δ vW s t x := by
  rw [intFactorDeath_eq_div_integral δ hvW s t x]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg_of_ae (by nlinarith) (ae_nonneg_deathZeroExt δ))

/-- Cocycle additivity of `intFactorDeath` along characteristics. -/
theorem intFactorDeath_add (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW)
    (a b x : ℝ) :
    intFactorDeath δ vW 0 (a + b) x =
      intFactorDeath δ vW 0 a x + intFactorDeath δ vW 0 b (x - vW * a) := by
  rw [intFactorDeath_eq_div_integral δ hvW 0 (a + b) x,
    intFactorDeath_eq_div_integral δ hvW 0 a x,
    intFactorDeath_eq_div_integral δ hvW 0 b (x - vW * a)]
  simp only [sub_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_deathZeroExt δ (x - vW * (a + b)) (x - vW * a))
    (intervalIntegrable_deathZeroExt δ (x - vW * a) x)
  rw [show x - vW * a - vW * b = x - vW * (a + b) by ring, ← hsplit]
  ring

/-- Uniform time-Lipschitz bound for `intFactorDeath` with respect to elapsed time. -/
theorem intFactorDeath_lipschitz_time {δ : ℝ → ℝ} [IsStandingDeathProfile δ]
    {vW M_δ : ℝ} (hvW : 0 < vW) (hM0 : 0 ≤ M_δ)
    (hM : ∀ᵐ y ∂damageMeasure, ‖δ y‖ ≤ M_δ) (a₁ a₂ x : ℝ) :
    |intFactorDeath δ vW 0 a₁ x - intFactorDeath δ vW 0 a₂ x| ≤ M_δ * |a₁ - a₂| := by
  rw [intFactorDeath_eq_div_integral δ hvW 0 a₁ x, intFactorDeath_eq_div_integral δ hvW 0 a₂ x]
  simp only [sub_zero]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_deathZeroExt δ (x - vW * a₁) (x - vW * a₂))
    (intervalIntegrable_deathZeroExt δ (x - vW * a₂) x)
  have hsub : (1 / vW) * (∫ y in (x - vW * a₁)..x, deathZeroExt δ y) -
      (1 / vW) * (∫ y in (x - vW * a₂)..x, deathZeroExt δ y) =
      (1 / vW) * ∫ y in (x - vW * a₁)..(x - vW * a₂), deathZeroExt δ y := by
    rw [← mul_sub]; congr 1; linarith
  rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr hvW)]
  have hnorm : |∫ y in (x - vW * a₁)..(x - vW * a₂), deathZeroExt δ y| ≤
      M_δ * (vW * |a₁ - a₂|) := by
    have habs : |(x - vW * a₂) - (x - vW * a₁)| = vW * |a₁ - a₂| := by
      rw [show (x - vW * a₂) - (x - vW * a₁) = vW * (a₁ - a₂) by ring, abs_mul, abs_of_pos hvW]
    rw [← Real.norm_eq_abs, ← habs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [ae_norm_le_deathZeroExt hM0 hM] with y hy _
    exact hy
  calc
    1 / vW * |∫ y in (x - vW * a₁)..(x - vW * a₂), deathZeroExt δ y|
        ≤ 1 / vW * (M_δ * (vW * |a₁ - a₂|)) := by gcongr
    _ = M_δ * |a₁ - a₂| := by field_simp [hvW.ne']

/-- Spatial continuity of `x ↦ intFactorDeath δ vW s t x` for every standing death profile. -/
theorem continuous_intFactorDeath_space (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (s t : ℝ) :
    Continuous (fun x : ℝ ↦ intFactorDeath δ vW s t x) := by
  have hprim := intervalIntegral.continuous_primitive (intervalIntegrable_deathZeroExt δ) 0
  have heq : (fun x : ℝ ↦ intFactorDeath δ vW s t x) = fun x : ℝ ↦
      (1 / vW) * ((∫ y in (0 : ℝ)..x, deathZeroExt δ y) -
        ∫ y in (0 : ℝ)..(x - vW * (t - s)), deathZeroExt δ y) := funext fun x ↦ by
    rw [intFactorDeath_eq_div_integral δ hvW s t x]
    congr 1
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_deathZeroExt δ 0 (x - vW * (t - s)))
      (intervalIntegrable_deathZeroExt δ (x - vW * (t - s)) x)
    linarith
  rw [heq]
  exact continuous_const.mul (hprim.sub (hprim.comp (continuous_id.sub continuous_const)))

/-- Evaluation of `intFactorDeath` for a constant death rate along characteristics staying inside
`[0, ∞)`. -/
theorem intFactorDeath_const (c : ℝ) {vW : ℝ} (hvW : 0 < vW) {a x : ℝ}
    (ha : 0 ≤ a) (hax : vW * a ≤ x) :
    intFactorDeath (fun _ ↦ c) vW 0 a x = c * a := by
  rw [intFactorDeath_def]
  have hcongr : (∫ τ in (0 : ℝ)..a, deathZeroExt (fun _ ↦ c) (charPos vW τ a x)) =
      ∫ _ in (0 : ℝ)..a, c := intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [Set.uIcc_of_le ha] at hτ
    exact deathZeroExt_of_nonneg (fun _ ↦ c) (by simp only [charPos_apply]; nlinarith [hτ.1, hvW])
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Exact single-integral representation of `intFactorW` matching `subsec:wellposedness_setting`
and `app:picard` whenever the characteristic stays in `[0, ∞)`. -/
theorem intFactorW_eq_integral_of_ge {F : LineageFeedback} [IsStandingFeedback F]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW)
    {P : ℝ → DamageDensity} {s t x : ℝ} (hst : s ≤ t) (hx : vW * (t - s) ≤ x)
    (hP_cont : ContinuousOn P (Set.Icc s t))
    (hP_nn : ∀ τ ∈ Set.Icc s t, IsNonnegDensity (P τ)) :
    intFactorW F δ vW P s t x =
      ∫ τ in s..t, (δ (charPos vW τ t x) + F.«λR» (totalMass (P τ))) := by
  have hdeath_int : IntervalIntegrable (fun τ ↦ deathZeroExt δ (charPos vW τ t x)) volume s t := by
    have h0 := intervalIntegrable_deathZeroExt δ (vW * s + (x - vW * t)) (vW * t + (x - vW * t))
    have h1 := (IntervalIntegrable.comp_add_right_iff (c := x - vW * t)).mpr h0
    have h2 : IntervalIntegrable (fun τ ↦ deathZeroExt δ (vW * τ + (x - vW * t))) volume s t := by
      simpa only [mul_div_cancel_left₀ _ hvW.ne'] using
        (IntervalIntegrable.comp_mul_left_iff (c := vW) hvW.ne').mpr h1
    refine h2.congr_ae (Eventually.of_forall fun τ ↦ ?_)
    dsimp only; rw [charPos_apply]; congr 1; ring
  have hdeath_eq : Set.EqOn (fun τ ↦ deathZeroExt δ (charPos vW τ t x))
      (fun τ ↦ δ (charPos vW τ t x)) (Set.uIcc s t) := fun τ hτ ↦ by
    rw [Set.uIcc_of_le hst] at hτ
    exact deathZeroExt_of_nonneg δ (by simp only [charPos_apply]; nlinarith [hτ.1, hvW])
  have hδ_int := hdeath_int.congr fun τ hτ ↦ hdeath_eq (Set.uIoc_subset_uIcc hτ)
  have hR_int : IntervalIntegrable (fun τ ↦ F.«λR» (totalMass (P τ))) volume s t :=
    ((IsStandingFeedback.«continuousOn_λR» (F := F)).comp
      (continuous_totalMass.comp_continuousOn hP_cont)
      fun τ hτ ↦ totalMass_nonneg_of_isNonnegDensity (hP_nn τ hτ)).intervalIntegrable_of_Icc hst
  rw [intFactorW_def, intFactorDeath_def, intFactorR_def,
    intervalIntegral.integral_congr hdeath_eq, ← intervalIntegral.integral_add hδ_int hR_int]

/-! ### Damped Characteristic Shift Semigroup -/

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]; exact this hb ha (le_of_not_ge hle)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hle)
  have h3 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have h5 : 0 ≤ 1 - Real.exp (a - b) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hle))
  have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (a - b)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr hle), hfac]
  exact (mul_le_mul h4 h3 h5 zero_le_one).trans (by linarith)

private lemma continuous_dampedDecay (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) :
    Continuous (fun x : ℝ ↦ Real.exp (-intFactorDeath δ vW 0 (max a 0) x)) :=
  Real.continuous_exp.comp (continuous_intFactorDeath_space δ hvW 0 (max a 0)).neg

private lemma norm_dampedDecay_le_one (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a x : ℝ) :
    ‖Real.exp (-intFactorDeath δ vW 0 (max a 0) x)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact intFactorDeath_nonneg δ hvW (le_max_right a 0) x

private noncomputable def dampedDecayMulCLM (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) : DamageDensity →L[ℝ] DamageDensity :=
  mulBoundedCLM (fun x ↦ Real.exp (-intFactorDeath δ vW 0 (max a 0) x))
    (continuous_dampedDecay δ hvW a).aestronglyMeasurable
    1 (Eventually.of_forall fun x ↦ norm_dampedDecay_le_one δ hvW a x)

private lemma dampedDecayMulCLM_ae_eq (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) (f : DamageDensity) :
    (dampedDecayMulCLM δ hvW a f : ℝ → ℝ) =ᵐ[damageMeasure]
      fun x ↦ Real.exp (-intFactorDeath δ vW 0 (max a 0) x) * (f : ℝ → ℝ) x :=
  mulBoundedCLM_ae_eq _ _ f

private lemma norm_dampedDecayMulCLM_le (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) (f : DamageDensity) :
    ‖dampedDecayMulCLM δ hvW a f‖ ≤ ‖f‖ := by
  dsimp only [dampedDecayMulCLM]
  simpa only [one_mul] using norm_mulBoundedCLM_le
    (continuous_dampedDecay δ hvW a).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ norm_dampedDecay_le_one δ hvW a x) f

/-- Damped characteristic shift operator
$[\mathcal{S}_a^\delta f](x) = e^{-\int_0^a \delta_0(x - v_W(a-\tau))\,d\tau}
f(x - v_W a)\mathbf{1}_{x \ge v_W a}$ for $a \ge 0$ (extended by the identity for $a \le 0$),
bundled as a continuous linear operator on $L^1([0, \infty))$. -/
noncomputable def dampedCharShiftCLM (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) : DamageDensity →L[ℝ] DamageDensity :=
  (dampedDecayMulCLM δ hvW a).comp (charShiftCLM (vW * max a 0))

/-- Damped characteristic shift applied to a damage density $f \in L^1([0, \infty))$. -/
@[expose]
noncomputable def dampedCharShift (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) (f : DamageDensity) : DamageDensity :=
  dampedCharShiftCLM δ hvW a f

/-- Evaluating `dampedCharShiftCLM` recovers `dampedCharShift`. -/
@[simp, grind =]
theorem dampedCharShiftCLM_apply (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) (f : DamageDensity) :
    dampedCharShiftCLM δ hvW a f = dampedCharShift δ hvW a f := by rfl

private lemma dampedCharShift_eq (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) (f : DamageDensity) :
    dampedCharShift δ hvW a f = dampedDecayMulCLM δ hvW a (charShift (vW * max a 0) f) := by
  rw [← dampedCharShiftCLM_apply, dampedCharShiftCLM, ContinuousLinearMap.comp_apply,
    charShiftCLM_apply]

/-- Almost-everywhere formula for `dampedCharShift δ hvW a f` when `0 ≤ a`. -/
theorem dampedCharShift_ae_eq (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) {a : ℝ} (ha : 0 ≤ a) (f : DamageDensity) :
    (dampedCharShift δ hvW a f : ℝ → ℝ) =ᵐ[damageMeasure]
      fun x ↦ if vW * a ≤ x then
        Real.exp (-intFactorDeath δ vW 0 a x) * (f : ℝ → ℝ) (x - vW * a)
      else 0 := by
  rw [dampedCharShift_eq]
  filter_upwards [dampedDecayMulCLM_ae_eq δ hvW a (charShift (vW * max a 0) f),
    charShift_ae_eq (vW * max a 0) f] with x hx1 hx2
  rw [hx1, hx2, max_eq_left ha]; split_ifs <;> simp

/-- At elapsed time `0`, `dampedCharShift` acts as the identity. -/
@[simp, grind =]
theorem dampedCharShift_zero (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (f : DamageDensity) :
    dampedCharShift δ hvW 0 f = f := by
  ext1
  filter_upwards [dampedCharShift_ae_eq δ hvW le_rfl f,
    ae_restrict_mem measurableSet_Ici] with x hx1 hx2
  have h0 : intFactorDeath δ vW 0 0 x = 0 := by simp
  rw [hx1]
  simp only [mul_zero, Set.mem_Ici.mp hx2, ↓reduceIte, h0, neg_zero, Real.exp_zero, one_mul,
    sub_zero]

/-- Semigroup law for `dampedCharShift` at nonnegative elapsed times `a, b ≥ 0`. -/
theorem dampedCharShift_add (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : DamageDensity) :
    dampedCharShift δ hvW (a + b) f =
      dampedCharShift δ hvW a (dampedCharShift δ hvW b f) := by
  ext1
  have hb_ae := (ae_restrict_iff' measurableSet_Ici).mp (dampedCharShift_ae_eq δ hvW hb f)
  have hshift := (measurePreserving_add_left volume (-(vW * a))).quasiMeasurePreserving.ae hb_ae
  filter_upwards [dampedCharShift_ae_eq δ hvW (add_nonneg ha hb) f,
    dampedCharShift_ae_eq δ hvW ha (dampedCharShift δ hvW b f),
    ae_restrict_of_ae hshift] with x h1 h2 h3
  rw [h1, h2]
  by_cases hax : vW * a ≤ x
  · have hsub := h3 (show 0 ≤ -(vW * a) + x by linarith)
    rw [show -(vW * a) + x = x - vW * a by ring] at hsub
    simp only [hax, ↓reduceIte, hsub]
    by_cases habx : vW * (a + b) ≤ x
    · have hbx : vW * b ≤ x - vW * a := by linarith
      simp only [habx, hbx, ↓reduceIte]
      rw [← mul_assoc, ← Real.exp_add, show -(intFactorDeath δ vW 0 a x) +
        -(intFactorDeath δ vW 0 b (x - vW * a)) = -intFactorDeath δ vW 0 (a + b) x by
          rw [intFactorDeath_add δ hvW a b x]; ring,
        show x - vW * a - vW * b = x - vW * (a + b) by ring]
    · simp [habx, show ¬ vW * b ≤ x - vW * a from fun h ↦ habx (by linarith)]
  · simp [hax, show ¬ vW * (a + b) ≤ x from fun h ↦ hax (by nlinarith [hvW, hb])]

/-- `dampedCharShift` is a contraction on $L^1([0, \infty))$. -/
theorem norm_dampedCharShift_le (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) (f : DamageDensity) :
    ‖dampedCharShift δ hvW a f‖ ≤ ‖f‖ := by
  rw [dampedCharShift_eq]
  exact (norm_dampedDecayMulCLM_le δ hvW a _).trans (norm_charShift_le _ _)

/-- `dampedCharShift` preserves the nonnegative cone $L^1_+([0, \infty))$. -/
theorem isNonnegDensity_dampedCharShift (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (a : ℝ) {f : DamageDensity} (hf : IsNonnegDensity f) :
    IsNonnegDensity (dampedCharShift δ hvW a f) := by
  rw [dampedCharShift_eq, dampedDecayMulCLM]
  exact isNonnegDensity_mulBoundedCLM _ _
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (isNonnegDensity_charShift _ hf)

private lemma norm_dampedDecayMulCLM_sub_le {δ : ℝ → ℝ} [IsStandingDeathProfile δ]
    {vW M_δ : ℝ} (hvW : 0 < vW) (hM0 : 0 ≤ M_δ)
    (hM : ∀ᵐ y ∂damageMeasure, ‖δ y‖ ≤ M_δ) (a a₀ : ℝ) (g : DamageDensity) :
    ‖dampedDecayMulCLM δ hvW a g - dampedDecayMulCLM δ hvW a₀ g‖ ≤ M_δ * |a - a₀| * ‖g‖ := by
  set d : DamageDensity := dampedDecayMulCLM δ hvW a g - dampedDecayMulCLM δ hvW a₀ g
  rw [L1.norm_eq_integral_norm]
  have hcoeff : ∀ x : ℝ, |Real.exp (-intFactorDeath δ vW 0 (max a 0) x) -
      Real.exp (-intFactorDeath δ vW 0 (max a₀ 0) x)| ≤ M_δ * |a - a₀| := fun x ↦
    (abs_exp_neg_sub_le (intFactorDeath_nonneg δ hvW (le_max_right a 0) x)
      (intFactorDeath_nonneg δ hvW (le_max_right a₀ 0) x)).trans
      ((intFactorDeath_lipschitz_time hvW hM0 hM (max a 0) (max a₀ 0) x).trans
        (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs a a₀ 0) hM0))
  have hsub_ae : (d : ℝ → ℝ) =ᵐ[damageMeasure] fun x ↦
      (Real.exp (-intFactorDeath δ vW 0 (max a 0) x) -
        Real.exp (-intFactorDeath δ vW 0 (max a₀ 0) x)) * (g : ℝ → ℝ) x := by
    filter_upwards [Lp.coeFn_sub (dampedDecayMulCLM δ hvW a g) (dampedDecayMulCLM δ hvW a₀ g),
      dampedDecayMulCLM_ae_eq δ hvW a g, dampedDecayMulCLM_ae_eq δ hvW a₀ g] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, sub_mul]
  have hnorm_ae : (fun x ↦ ‖(d : ℝ → ℝ) x‖) =ᵐ[damageMeasure] fun x ↦
      |Real.exp (-intFactorDeath δ vW 0 (max a 0) x) -
        Real.exp (-intFactorDeath δ vW 0 (max a₀ 0) x)| * ‖(g : ℝ → ℝ) x‖ := by
    filter_upwards [hsub_ae] with x hx; rw [hx, norm_mul, Real.norm_eq_abs]
  calc
    ∫ x, ‖(d : ℝ → ℝ) x‖ ∂damageMeasure
        = ∫ x, |Real.exp (-intFactorDeath δ vW 0 (max a 0) x) -
            Real.exp (-intFactorDeath δ vW 0 (max a₀ 0) x)| * ‖(g : ℝ → ℝ) x‖ ∂damageMeasure :=
      integral_congr_ae hnorm_ae
    _ ≤ ∫ x, (M_δ * |a - a₀|) * ‖(g : ℝ → ℝ) x‖ ∂damageMeasure :=
      integral_mono_ae ((L1.integrable_coeFn d).norm.congr hnorm_ae)
        ((L1.integrable_coeFn g).norm.const_mul (M_δ * |a - a₀|))
        (Eventually.of_forall fun x ↦ mul_le_mul_of_nonneg_right (hcoeff x) (norm_nonneg _))
    _ = M_δ * |a - a₀| * ‖g‖ := by rw [integral_const_mul, ← L1.norm_eq_integral_norm]

/-- Joint continuity of `(a, f) ↦ dampedCharShift δ hvW a f` on `ℝ × DamageDensity`. -/
@[continuity]
theorem continuous_dampedCharShift (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) :
    Continuous (fun p : ℝ × DamageDensity ↦ dampedCharShift δ hvW p.1 p.2) := by
  obtain ⟨M_δ, hM0, hM⟩ := IsStandingDeathProfile.ae_norm_le (δ := δ)
  rw [continuous_iff_continuousAt]
  intro ⟨a₀, f₀⟩
  change Tendsto (fun p : ℝ × DamageDensity ↦ dampedCharShift δ hvW p.1 p.2)
    (𝓝 (a₀, f₀)) (𝓝 (dampedCharShift δ hvW a₀ f₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set g₀ : DamageDensity := charShift (vW * max a₀ 0) f₀
  have hshift_cont : Continuous (fun p : ℝ × DamageDensity ↦ charShift (vW * max p.1 0) p.2) :=
    Continuous.comp (g := fun q : ℝ × DamageDensity ↦ charShift q.1 q.2)
      (f := fun p : ℝ × DamageDensity ↦ (vW * max p.1 0, p.2))
      continuous_charShift
      ((continuous_const.mul (continuous_id.max continuous_const)).prodMap continuous_id)
  have h1 : Tendsto (fun p : ℝ × DamageDensity ↦ ‖charShift (vW * max p.1 0) p.2 - g₀‖)
      (𝓝 (a₀, f₀)) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hshift_cont.continuousAt (x := (a₀, f₀)))
  have h2 : Tendsto (fun p : ℝ × DamageDensity ↦ M_δ * |p.1 - a₀| * ‖f₀‖)
      (𝓝 (a₀, f₀)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × DamageDensity ↦ M_δ * |p.1 - a₀| * ‖f₀‖) :=
      (continuous_const.mul ((continuous_fst.sub continuous_const).abs)).mul continuous_const
    simpa only [sub_self, abs_zero, mul_zero, zero_mul] using hc.tendsto (a₀, f₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (by simpa only [add_zero] using h1.add h2)
  have hdecomp : dampedCharShift δ hvW p.1 p.2 - dampedCharShift δ hvW a₀ f₀ =
      dampedDecayMulCLM δ hvW p.1 (charShift (vW * max p.1 0) p.2 - g₀) +
        (dampedDecayMulCLM δ hvW p.1 g₀ - dampedDecayMulCLM δ hvW a₀ g₀) := by
    rw [dampedCharShift_eq, dampedCharShift_eq, map_sub]
    dsimp [g₀]
    abel
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add (norm_dampedDecayMulCLM_le δ hvW p.1 _) ?_)
  exact (norm_dampedDecayMulCLM_sub_le hvW hM0 hM p.1 a₀ g₀).trans
    (mul_le_mul_of_nonneg_left (norm_charShift_le _ _) (mul_nonneg hM0 (abs_nonneg _)))

/-- Under a uniform constant death rate `fun _ ↦ c`, `dampedCharShift` reduces to scalar
exponential damping composed with `charShift`. -/
theorem dampedCharShift_const {c : ℝ} [IsStandingDeathProfile (fun _ : ℝ ↦ c)]
    {vW : ℝ} (hvW : 0 < vW) {a : ℝ} (ha : 0 ≤ a) (f : DamageDensity) :
    dampedCharShift (fun _ ↦ c) hvW a f = Real.exp (-c * a) • charShift (vW * a) f := by
  ext1
  filter_upwards [dampedCharShift_ae_eq (fun _ ↦ c) hvW ha f,
    Lp.coeFn_smul (Real.exp (-c * a)) (charShift (vW * a) f),
    charShift_ae_eq (vW * a) f] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
  by_cases hax : vW * a ≤ x
  · simp only [hax, ↓reduceIte]; rw [intFactorDeath_const c hvW ha hax, neg_mul]
  · simp [hax]

attribute [nolint defsWithUnderscore]
  deathZeroExt charPos intFactorP intFactorR intFactorDeath intFactorW
  dampedCharShiftCLM dampedCharShift

end Papers.arxiv_2603_12713
