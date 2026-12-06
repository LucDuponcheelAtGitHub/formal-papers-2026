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

public import Papers.arxiv_2603_12713.MildPicard

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mortality Flux, Exact Balance Laws, and A Priori Mass Bounds

Formalization of the damage-weighted mortality flux and effective mortality diagnostic
(`eq:delta_eff`), the exact mass-dissipation identity for the damped characteristic shift
semigroup under general standing death profiles `(H2)`, the exact finite-horizon compartment
balance laws (`eq:balance_laws_general`), and the a priori Grönwall $L^1$-mass estimate
(`lem:mass_bound`, `app:eq:mass_bound`) for `arXiv:2603.12713`, inside
`namespace Papers.arxiv_2603_12713`.

## Main declarations

* `mortalityFlux`, `mortalityFluxCLM`, `effectiveMortality`: mortality flux functional
  $\int_0^\infty \delta(x) W(x)\,dx$ and effective mortality diagnostic
  $\delta_{\mathrm{eff}}(W) = (\int_0^\infty \delta(x) W(x)\,dx) / \bar W$ (`eq:delta_eff`).
* `totalMass_dampedCharShift_eq`: exact mass-dissipation identity for the damped characteristic
  shift semigroup under any standing death profile `(H2)`.
* `isMildSolOn_hasDerivWithinAt_totalMass_P`, `isMildSolOn_hasDerivWithinAt_totalMass_W`:
  exact finite-horizon stem and TD compartment mass balance laws (`eq:balance_laws_general`).
* `mildSol_mass_bound`, `mildSol_mass_bound_of_antitone`: a priori $L^1$-mass estimate
  (`lem:mass_bound`, `app:eq:mass_bound`).

## Source correspondence

* `subsubsec:identifiability_delta` (`eq:delta_eff`): `mortalityFlux`, `mortalityFluxCLM`,
  `effectiveMortality`, `effectiveMortality_const`, `effectiveMortality_mem_Icc`.
* `subsec:balance_general_delta` (`eq:balance_laws_general`): `totalMass_dampedCharShift_eq`,
  `isMildSolOn_hasDerivWithinAt_totalMass_P`, `isMildSolOn_hasDerivWithinAt_totalMass_W`.
* `app:mass_est` (`lem:mass_bound`, `app:eq:mass_bound`): `mildSol_mass_bound`,
  `mildSol_mass_bound_of_antitone`.
-/

public section

namespace Papers.arxiv_2603_12713

open MeasureTheory Set Filter
open scoped NNReal Topology

/-! ### Mortality Flux and Effective Mortality Diagnostic -/

/-- Damage-weighted TD mortality flux $\int_0^\infty \delta(x) W(x)\,dx$ appearing in the general
balance law (`eq:balance_laws_general`). -/
noncomputable def mortalityFlux (δ : ℝ → ℝ) (W : DamageDensity) : ℝ :=
  ∫ x, δ x * (W : ℝ → ℝ) x ∂damageMeasure

/-- Definitional unfolding of `mortalityFlux`. -/
theorem mortalityFlux_def (δ : ℝ → ℝ) (W : DamageDensity) :
    mortalityFlux δ W = ∫ x, δ x * (W : ℝ → ℝ) x ∂damageMeasure := by rfl

/-- Evaluation lemma for `mortalityFlux`. -/
@[simp, grind =]
theorem mortalityFlux_apply (δ : ℝ → ℝ) (W : DamageDensity) :
    mortalityFlux δ W = ∫ x, δ x * (W : ℝ → ℝ) x ∂damageMeasure := by rfl

/-- Continuous linear functional representing `mortalityFlux δ` for any standing death profile
`δ`. -/
noncomputable def mortalityFluxCLM (δ : ℝ → ℝ) [hδ : IsStandingDeathProfile δ] :
    DamageDensity →L[ℝ] ℝ :=
  totalMassCLM.comp (mulBoundedCLM δ hδ.aestronglyMeasurable
    (IsStandingDeathProfile.ae_norm_le (δ := δ)).choose
    (IsStandingDeathProfile.ae_norm_le (δ := δ)).choose_spec.2)

/-- Evaluating `mortalityFluxCLM δ` recovers `mortalityFlux δ`. -/
@[simp, grind =]
theorem mortalityFluxCLM_apply (δ : ℝ → ℝ) [hδ : IsStandingDeathProfile δ] (W : DamageDensity) :
    mortalityFluxCLM δ W = mortalityFlux δ W := by
  dsimp only [mortalityFluxCLM, ContinuousLinearMap.comp_apply]
  rw [totalMassCLM_apply, totalMass_mulBoundedCLM, mortalityFlux_def]

/-- Continuity of `mortalityFlux δ` on `DamageDensity` for any standing death profile `δ`. -/
@[continuity]
theorem continuous_mortalityFlux (δ : ℝ → ℝ) [IsStandingDeathProfile δ] :
    Continuous (mortalityFlux δ) := by
  simpa only [show mortalityFlux δ = fun W ↦ mortalityFluxCLM δ W from
    funext fun W ↦ (mortalityFluxCLM_apply δ W).symm] using (mortalityFluxCLM δ).continuous

/-- `mortalityFlux δ` commutes with Bochner interval integrals of `DamageDensity`-valued curves. -/
theorem mortalityFlux_intervalIntegral (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {G : ℝ → DamageDensity} {a b : ℝ} (hG : IntervalIntegrable G volume a b) :
    mortalityFlux δ (∫ s in a..b, G s) = ∫ s in a..b, mortalityFlux δ (G s) := by
  simpa only [mortalityFluxCLM_apply] using
    ((mortalityFluxCLM δ).intervalIntegral_comp_comm hG).symm

/-- Nonnegativity of `mortalityFlux δ W` for a standing death profile `δ` and nonnegative density
`W`. -/
theorem mortalityFlux_nonneg {δ : ℝ → ℝ} [hδ : IsStandingDeathProfile δ] {W : DamageDensity}
    (hW : IsNonnegDensity W) : 0 ≤ mortalityFlux δ W := by
  rw [mortalityFlux_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hδ.ae_nonneg, (isNonnegDensity_iff_ae W).mp hW] with x hxδ hxW
  exact mul_nonneg hxδ hxW

/-- For a constant death rate `fun _ ↦ c`, the mortality flux reduces exactly to `c * totalMass W`.
-/
theorem mortalityFlux_const (c : ℝ) (W : DamageDensity) :
    mortalityFlux (fun _ ↦ c) W = c * totalMass W := by
  rw [mortalityFlux_def, integral_const_mul, totalMass_def]

/-- Effective mortality diagnostic $\delta_{\mathrm{eff}}(W) = (\int_0^\infty \delta(x) W(x)\,dx) /
\bar W$ (`eq:delta_eff`). Meaningful when `totalMass W > 0`. -/
noncomputable def effectiveMortality (δ : ℝ → ℝ) (W : DamageDensity) : ℝ :=
  mortalityFlux δ W / totalMass W

/-- Definitional unfolding of `effectiveMortality`. -/
theorem effectiveMortality_def (δ : ℝ → ℝ) (W : DamageDensity) :
    effectiveMortality δ W = mortalityFlux δ W / totalMass W := by rfl

/-- Evaluation lemma for `effectiveMortality`. -/
@[simp, grind =]
theorem effectiveMortality_apply (δ : ℝ → ℝ) (W : DamageDensity) :
    effectiveMortality δ W = mortalityFlux δ W / totalMass W := by rfl

/-- Under a uniform constant death rate `fun _ ↦ c`, `effectiveMortality` equals `c` identically
whenever `totalMass W ≠ 0`. -/
theorem effectiveMortality_const {c : ℝ} {W : DamageDensity} (hW : totalMass W ≠ 0) :
    effectiveMortality (fun _ ↦ c) W = c := by
  rw [effectiveMortality_def, mortalityFlux_const, mul_div_cancel_right₀ c hW]

/-- Factorization $\int_0^\infty \delta(x) W(x)\,dx = \delta_{\mathrm{eff}}(W) \bar W$ whenever
`totalMass W ≠ 0`. -/
theorem mortalityFlux_eq_effectiveMortality_mul (δ : ℝ → ℝ) {W : DamageDensity}
    (hW : totalMass W ≠ 0) :
    mortalityFlux δ W = effectiveMortality δ W * totalMass W := by
  rw [effectiveMortality_def, div_mul_cancel₀ _ hW]

/-- When `c₁ ≤ δ(x) ≤ c₂` a.e. on `[0, ∞)` and `W` is a nonnegative density with positive mass,
the effective mortality lies in `[c₁, c₂]`. -/
theorem effectiveMortality_mem_Icc {δ : ℝ → ℝ} [hδ : IsStandingDeathProfile δ]
    {c₁ c₂ : ℝ} (h1 : ∀ᵐ x ∂damageMeasure, c₁ ≤ δ x) (h2 : ∀ᵐ x ∂damageMeasure, δ x ≤ c₂)
    {W : DamageDensity} (hW : IsNonnegDensity W) (hpos : 0 < totalMass W) :
    effectiveMortality δ W ∈ Set.Icc c₁ c₂ := by
  obtain ⟨M_δ, _, hM⟩ := IsStandingDeathProfile.ae_norm_le (δ := δ)
  have hint : Integrable (fun x ↦ δ x * (W : ℝ → ℝ) x) damageMeasure :=
    (L1.integrable_coeFn _).congr (mulBoundedCLM_ae_eq hδ.aestronglyMeasurable hM W)
  have hW_int : Integrable (fun x ↦ (W : ℝ → ℝ) x) damageMeasure := L1.integrable_coeFn W
  have hlo : c₁ * totalMass W ≤ mortalityFlux δ W := by
    rw [mortalityFlux_def, totalMass_def, ← integral_const_mul]
    refine integral_mono_ae (hW_int.const_mul c₁) hint ?_
    filter_upwards [h1, (isNonnegDensity_iff_ae W).mp hW] with x hx1 hxW
    exact mul_le_mul_of_nonneg_right hx1 hxW
  have hhi : mortalityFlux δ W ≤ c₂ * totalMass W := by
    rw [mortalityFlux_def, totalMass_def, ← integral_const_mul]
    refine integral_mono_ae hint (hW_int.const_mul c₂) ?_
    filter_upwards [h2, (isNonnegDensity_iff_ae W).mp hW] with x hx2 hxW
    exact mul_le_mul_of_nonneg_right hx2 hxW
  rw [Set.mem_Icc, effectiveMortality_def, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨hlo, hhi⟩

/-! ### Exact Mass-Dissipation Identity for the Damped Characteristic Shift -/

private lemma abs_exp_neg_sub_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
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

private lemma one_sub_exp_neg_integral {g : ℝ → ℝ} {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable g volume)
    (hnn : ∀ᵐ τ ∂volume, 0 ≤ g τ) (hbdd : ∀ᵐ τ ∂volume, ‖g τ‖ ≤ M) :
    1 - Real.exp (-∫ τ in (0 : ℝ)..a, g τ) =
      ∫ u in (0 : ℝ)..a, g u * Real.exp (-∫ τ in (0 : ℝ)..u, g τ) := by
  have hint : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d ↦
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M)) hmeas.restrict
      (ae_restrict_of_ae hbdd)
  set G : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, g τ
  set F : ℝ → ℝ := fun u ↦ Real.exp (-G u)
  have hG_nn : ∀ u ∈ Set.uIcc (0 : ℝ) a, 0 ≤ G u := fun u hu ↦ by
    rw [Set.uIcc_of_le ha] at hu
    exact intervalIntegral.integral_nonneg_of_ae hu.1 hnn
  have hF_lip : LipschitzOnWith M.toNNReal F (Set.uIcc 0 a) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hM]
    have hG_sub : G u - G v = ∫ τ in v..u, g τ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 v) (hint v u)
      linarith
    have hnorm : |G u - G v| ≤ M * |u - v| := by
      rw [hG_sub, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (by filter_upwards [hbdd] with τ hτ _; exact hτ)
    exact (abs_exp_neg_sub_le' (hG_nn u hu) (hG_nn v hv)).trans hnorm
  have hF_ac : AbsolutelyContinuousOnInterval F 0 a := hF_lip.absolutelyContinuousOnInterval
  have hG_ae : ∀ᵐ u ∂volume, u ∈ Set.uIcc (0 : ℝ) a → HasDerivAt G (g u) u := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral (hint 0 a)] with u hu hmem
    exact hu hmem 0 Set.left_mem_uIcc
  have hderiv_ae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) a →
      deriv F u = -(g u * Real.exp (-G u)) := by
    filter_upwards [hG_ae] with u hu hmem
    have hhd : HasDerivAt F (-(g u * Real.exp (-G u))) u := by
      have h1 := ((hu (Set.uIoc_subset_uIcc hmem)).neg).exp
      simpa only [Pi.neg_apply, mul_neg, neg_mul, mul_comm] using h1
    exact hhd.deriv
  have hftc := hF_ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hderiv_ae, intervalIntegral.integral_neg] at hftc
  have hF0 : F 0 = 1 := by simp [F, G]
  linarith

private lemma aestronglyMeasurable_deathZeroExt' (δ : ℝ → ℝ) [hδ : IsStandingDeathProfile δ] :
    AEStronglyMeasurable (deathZeroExt δ) volume :=
  (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr hδ.aestronglyMeasurable

private lemma ae_nonneg_deathZeroExt' (δ : ℝ → ℝ) [hδ : IsStandingDeathProfile δ] :
    ∀ᵐ x ∂volume, 0 ≤ deathZeroExt δ x := by
  have h1 := (ae_restrict_iff' measurableSet_Ici).mp hδ.ae_nonneg
  filter_upwards [h1] with x hx
  by_cases hx0 : 0 ≤ x
  · rw [deathZeroExt_of_nonneg δ hx0]; exact hx hx0
  · rw [deathZeroExt_of_neg δ (lt_of_not_ge hx0)]

private lemma ae_norm_le_deathZeroExt' {δ : ℝ → ℝ} {M_δ : ℝ} (hM0 : 0 ≤ M_δ)
    (hM : ∀ᵐ x ∂damageMeasure, ‖δ x‖ ≤ M_δ) :
    ∀ᵐ x ∂volume, ‖deathZeroExt δ x‖ ≤ M_δ := by
  have h1 := (ae_restrict_iff' measurableSet_Ici).mp hM
  filter_upwards [h1] with x hx
  by_cases hx0 : 0 ≤ x
  · rw [deathZeroExt_of_nonneg δ hx0]; exact hx hx0
  · rw [deathZeroExt_of_neg δ (lt_of_not_ge hx0), norm_zero]; exact hM0

private lemma integral_shift_Ici (c : ℝ) (g : ℝ → ℝ) :
    ∫ x in Set.Ici c, g x = ∫ y in Set.Ici (0 : ℝ), g (y + c) := by
  have hmp : MeasurePreserving (fun y : ℝ ↦ y + c) volume volume :=
    measurePreserving_add_right volume c
  have hpre : (fun y : ℝ ↦ y + c) ⁻¹' Set.Ici c = Set.Ici (0 : ℝ) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ici]; constructor <;> intro h <;> linarith
  rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight c) g (Set.Ici c)]

private lemma intFactorDeath_zero_shift (δ : ℝ → ℝ) (vW u y : ℝ) :
    intFactorDeath δ vW 0 u (y + vW * u) = ∫ τ in (0 : ℝ)..u, deathZeroExt δ (y + vW * τ) := by
  rw [intFactorDeath_def]
  exact intervalIntegral.integral_congr fun τ _ ↦ by
    congr 1; simp only [charPos_apply]; ring

private lemma quasiMeasurePreserving_snd_add_mul (vW a : ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 + vW * p.1)
      ((volume.restrict (Set.uIoc 0 a)).prod damageMeasure) volume := by
  have hg : Measurable (fun p : ℝ × ℝ ↦ p.2 + vW * p.1) :=
    measurable_snd.add (measurable_const.mul measurable_fst)
  have hsub : ((volume.restrict (Set.uIoc 0 a)).prod damageMeasure) ≪ volume.prod volume :=
    Measure.AbsolutelyContinuous.prod Measure.restrict_le_self.absolutelyContinuous
      Measure.restrict_le_self.absolutelyContinuous
  have hfull : ∀ {s : Set ℝ}, MeasurableSet s → volume s = 0 →
      (volume.prod volume) ((fun p : ℝ × ℝ ↦ p.2 + vW * p.1) ⁻¹' s) = 0 := fun {s} hs hs0 ↦ by
    rw [Measure.prod_apply (hg hs)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hg hs))).mpr
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hpre : Prod.mk u ⁻¹' ((fun p : ℝ × ℝ ↦ p.2 + vW * p.1) ⁻¹' s) =
        (fun y : ℝ ↦ y + vW * u) ⁻¹' s := rfl
    rw [hpre, (measurePreserving_add_right volume (vW * u)).measure_preimage hs.nullMeasurableSet,
      hs0]
  refine ⟨hg.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hg hs]
  exact hsub (hfull hs hs0)

/-- **Exact mass dissipation of `dampedCharShift`**: for any standing death profile `δ`,
transport speed `vW > 0`, elapsed time `a ≥ 0`, and density `f ∈ L¹([0, ∞))`,
`totalMass (dampedCharShift δ hvW a f) = totalMass f - ∫_0^a mortalityFlux δ (...) du`. -/
theorem totalMass_dampedCharShift_eq (δ : ℝ → ℝ) [hδ : IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) {a : ℝ} (ha : 0 ≤ a) (f : DamageDensity) :
    totalMass (dampedCharShift δ hvW a f) =
      totalMass f - ∫ u in (0 : ℝ)..a, mortalityFlux δ (dampedCharShift δ hvW u f) := by
  obtain ⟨M_δ, hM0, hM⟩ := IsStandingDeathProfile.ae_norm_le (δ := δ)
  have hmeas_dz : AEStronglyMeasurable (deathZeroExt δ) volume :=
    aestronglyMeasurable_deathZeroExt' δ
  have hnn_dz : ∀ᵐ x ∂volume, 0 ≤ deathZeroExt δ x := ae_nonneg_deathZeroExt' δ
  have hbdd_dz : ∀ᵐ x ∂volume, ‖deathZeroExt δ x‖ ≤ M_δ := ae_norm_le_deathZeroExt' hM0 hM
  have hmap_qmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 + vW * p.1)
      ((volume.restrict (Set.uIoc 0 a)).prod damageMeasure) volume :=
    quasiMeasurePreserving_snd_add_mul vW a
  -- Step 1: Rewrite totalMass (dampedCharShift δ hvW a f) via y = x - vW * a.
  have htm_shift : totalMass (dampedCharShift δ hvW a f) =
      ∫ y, Real.exp (-intFactorDeath δ vW 0 a (y + vW * a)) * (f : ℝ → ℝ) y ∂damageMeasure := by
    rw [totalMass_def, integral_congr_ae (dampedCharShift_ae_eq δ hvW ha f)]
    have hind : (fun x ↦ if vW * a ≤ x then
        Real.exp (-intFactorDeath δ vW 0 a x) * (f : ℝ → ℝ) (x - vW * a) else 0) =
        Set.indicator (Set.Ici (vW * a))
          (fun x ↦ Real.exp (-intFactorDeath δ vW 0 a x) * (f : ℝ → ℝ) (x - vW * a)) := by
      ext x; simp only [Set.indicator, Set.mem_Ici]
    rw [hind]
    change (∫ x in Set.Ici (0 : ℝ), Set.indicator (Set.Ici (vW * a))
        (fun x ↦ Real.exp (-intFactorDeath δ vW 0 a x) * (f : ℝ → ℝ) (x - vW * a)) x) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.Ici_inter_Ici, max_eq_left (mul_nonneg hvW.le ha), integral_shift_Ici]
    simp only [add_sub_cancel_right]
  -- Step 2: For u ≥ 0, rewrite mortalityFlux δ (dampedCharShift δ hvW u f) via y = x - vW * u.
  have hflux_shift : ∀ {u : ℝ}, 0 ≤ u →
      mortalityFlux δ (dampedCharShift δ hvW u f) =
        ∫ y, (deathZeroExt δ (y + vW * u) *
          Real.exp (-intFactorDeath δ vW 0 u (y + vW * u))) * (f : ℝ → ℝ) y ∂damageMeasure := by
    intro u hu
    rw [mortalityFlux_def]
    have hae : (fun x ↦ δ x * (dampedCharShift δ hvW u f : ℝ → ℝ) x) =ᵐ[damageMeasure]
        fun x ↦ if vW * u ≤ x then
          (deathZeroExt δ x * Real.exp (-intFactorDeath δ vW 0 u x)) *
            (f : ℝ → ℝ) (x - vW * u) else 0 := by
      filter_upwards [dampedCharShift_ae_eq δ hvW hu f,
        ae_restrict_mem measurableSet_Ici] with x hx1 hx0
      rw [hx1, deathZeroExt_of_nonneg δ hx0]
      split_ifs <;> ring
    rw [integral_congr_ae hae]
    have hind : (fun x ↦ if vW * u ≤ x then
        (deathZeroExt δ x * Real.exp (-intFactorDeath δ vW 0 u x)) *
          (f : ℝ → ℝ) (x - vW * u) else 0) =
        Set.indicator (Set.Ici (vW * u))
          (fun x ↦ (deathZeroExt δ x * Real.exp (-intFactorDeath δ vW 0 u x)) *
            (f : ℝ → ℝ) (x - vW * u)) := by
      ext x; simp only [Set.indicator, Set.mem_Ici]
    rw [hind]
    change (∫ x in Set.Ici (0 : ℝ), Set.indicator (Set.Ici (vW * u))
        (fun x ↦ (deathZeroExt δ x * Real.exp (-intFactorDeath δ vW 0 u x)) *
          (f : ℝ → ℝ) (x - vW * u)) x) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.Ici_inter_Ici, max_eq_left (mul_nonneg hvW.le hu), integral_shift_Ici]
    simp only [add_sub_cancel_right]
  -- Step 3: Product integrability for Fubini swap on (uIoc 0 a) × damageMeasure.
  let K : ℝ → ℝ → ℝ := fun u y ↦
    (deathZeroExt δ (y + vW * u) * Real.exp (-intFactorDeath δ vW 0 u (y + vW * u))) *
      (f : ℝ → ℝ) y
  have hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.uIoc 0 a)).prod damageMeasure) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deathZeroExt δ (p.2 + vW * p.1))
        ((volume.restrict (Set.uIoc 0 a)).prod damageMeasure) :=
      hmeas_dz.comp_quasiMeasurePreserving hmap_qmp
    have h2 : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (-intFactorDeath δ vW 0 p.1 (p.2 + vW * p.1))) := by
      have hprim : Continuous (fun z : ℝ ↦ ∫ x in (0 : ℝ)..z, deathZeroExt δ x) :=
        intervalIntegral.continuous_primitive (fun c d ↦
          IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M_δ)) hmeas_dz.restrict
            (ae_restrict_of_ae hbdd_dz)) 0
      have heq : (fun p : ℝ × ℝ ↦ Real.exp (-intFactorDeath δ vW 0 p.1 (p.2 + vW * p.1))) =
          fun p : ℝ × ℝ ↦ Real.exp (-((1 / vW) *
            ((∫ x in (0 : ℝ)..(p.2 + vW * p.1), deathZeroExt δ x) -
              ∫ x in (0 : ℝ)..p.2, deathZeroExt δ x))) := funext fun p ↦ by
        congr 2
        rw [intFactorDeath_eq_div_integral δ hvW 0 p.1 (p.2 + vW * p.1)]
        simp only [sub_zero, add_sub_cancel_right]
        congr 1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M_δ)) hmeas_dz.restrict
            (ae_restrict_of_ae hbdd_dz) : IntervalIntegrable (deathZeroExt δ) volume 0 p.2)
          (IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M_δ)) hmeas_dz.restrict
            (ae_restrict_of_ae hbdd_dz) :
              IntervalIntegrable (deathZeroExt δ) volume p.2 (p.2 + vW * p.1))
        linarith
      rw [heq]
      exact Real.continuous_exp.comp
        (continuous_const.mul
          ((hprim.comp (continuous_snd.add (continuous_const.mul continuous_fst))).sub
            (hprim.comp continuous_snd))).neg
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (f : ℝ → ℝ) p.2)
        ((volume.restrict (Set.uIoc 0 a)).prod damageMeasure) :=
      (Lp.aestronglyMeasurable f).comp_snd (μ := volume.restrict (Set.uIoc 0 a))
    exact (h1.mul h2.aestronglyMeasurable).mul h3
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.uIoc 0 a)).prod damageMeasure) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) a)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hdom : Integrable (fun p : ℝ × ℝ ↦ M_δ * ‖(f : ℝ → ℝ) p.2‖)
        ((volume.restrict (Set.uIoc 0 a)).prod damageMeasure) :=
      ((L1.integrable_coeFn f).norm.const_mul M_δ).comp_snd (volume.restrict (Set.uIoc 0 a))
    refine hdom.mono' hK_meas ?_
    have hfst_mem : ∀ᵐ p ∂((volume.restrict (Set.uIoc 0 a)).prod damageMeasure),
        p.1 ∈ Set.uIoc 0 a :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.uIoc 0 a))
        (ν := damageMeasure)).ae (ae_restrict_mem measurableSet_uIoc)
    filter_upwards [hmap_qmp.ae hbdd_dz, hfst_mem] with p hdz hp1
    have hu0 : 0 ≤ p.1 := (Set.uIoc_of_le ha ▸ hp1).1.le
    have hexp_le : Real.exp (-intFactorDeath δ vW 0 p.1 (p.2 + vW * p.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intFactorDeath_nonneg δ hvW hu0 _))
    dsimp only [Function.uncurry, K]
    rw [norm_mul, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos (-intFactorDeath δ vW 0 p.1 (p.2 + vW * p.1))).le]
    calc
      ‖deathZeroExt δ (p.2 + vW * p.1)‖ * Real.exp (-intFactorDeath δ vW 0 p.1 (p.2 + vW * p.1)) *
          ‖(f : ℝ → ℝ) p.2‖
          ≤ M_δ * 1 * ‖(f : ℝ → ℝ) p.2‖ := by gcongr
      _ = M_δ * ‖(f : ℝ → ℝ) p.2‖ := by rw [mul_one]
  -- Step 4: Swap integrals and apply `one_sub_exp_neg_integral` pointwise in `y`.
  have hflux_int : (∫ u in (0 : ℝ)..a, mortalityFlux δ (dampedCharShift δ hvW u f)) =
      ∫ u in (0 : ℝ)..a, ∫ y, K u y ∂damageMeasure :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le ha] at hu; exact hflux_shift hu.1
  rw [hflux_int, intervalIntegral_integral_swap hK_int]
  have hinner : ∀ y : ℝ, (∫ u in (0 : ℝ)..a, K u y) =
      (1 - Real.exp (-intFactorDeath δ vW 0 a (y + vW * a))) * (f : ℝ → ℝ) y := fun y ↦ by
    have hqmp_mul : QuasiMeasurePreserving (fun τ : ℝ ↦ vW * τ) volume volume :=
      ⟨(measurable_const.mul measurable_id).aemeasurable, by
        rw [Real.map_volume_mul_left hvW.ne']
        exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
    have hqmp_y : QuasiMeasurePreserving (fun τ : ℝ ↦ y + vW * τ) volume volume :=
      (measurePreserving_add_left volume y).quasiMeasurePreserving.comp hqmp_mul
    have hcongr : (∫ u in (0 : ℝ)..a, K u y) =
        (∫ u in (0 : ℝ)..a, deathZeroExt δ (y + vW * u) *
          Real.exp (-∫ τ in (0 : ℝ)..u, deathZeroExt δ (y + vW * τ))) * (f : ℝ → ℝ) y := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        dsimp only [K]; rw [intFactorDeath_zero_shift]
    have h1 := one_sub_exp_neg_integral ha hM0 (hmeas_dz.comp_quasiMeasurePreserving hqmp_y)
      (hqmp_y.ae hnn_dz) (hqmp_y.ae hbdd_dz)
    simp only [Function.comp_apply] at h1
    rw [hcongr, ← h1, ← intFactorDeath_zero_shift]
  simp_rw [hinner]
  have hint_exp : Integrable
      (fun y ↦ Real.exp (-intFactorDeath δ vW 0 a (y + vW * a)) * (f : ℝ → ℝ) y)
      damageMeasure := by
    refine (L1.integrable_coeFn f).norm.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((Real.continuous_exp.comp
        ((continuous_intFactorDeath_space δ hvW 0 a).comp
          (continuous_id.add continuous_const)).neg).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable f)
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intFactorDeath_nonneg δ hvW ha _)))
        (norm_nonneg _)).trans (by rw [one_mul])
  have hsub : (∫ y, (1 - Real.exp (-intFactorDeath δ vW 0 a (y + vW * a))) * (f : ℝ → ℝ) y
      ∂damageMeasure) =
      (∫ y, (f : ℝ → ℝ) y ∂damageMeasure) -
        ∫ y, Real.exp (-intFactorDeath δ vW 0 a (y + vW * a)) * (f : ℝ → ℝ) y ∂damageMeasure := by
    rw [← integral_sub (L1.integrable_coeFn f) hint_exp]
    congr 1; ext y; ring
  rw [hsub, ← totalMass_def, ← htm_shift]; ring

/-! ### Exact Balance Laws on Finite Horizons and A Priori Mass Bound -/

private lemma continuousOn_birthComb_curve {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {p q lam : ℝ → ℝ} (hp : ContinuousOn p (Set.Ici 0)) (hq : ContinuousOn q (Set.Ici 0))
    (hlam : ContinuousOn lam (Set.Ici 0)) {P W : ℝ → DamageDensity} {s : Set ℝ}
    (hP : ContinuousOn P s) (hW : ContinuousOn W s)
    (hW_nn : ∀ t ∈ s, IsNonnegDensity (W t)) :
    ContinuousOn (fun t ↦ (p (totalMass (W t)) * lam (totalMass (W t))) •
        (dilationCLM ha (P t) + dilationCLM hb (P t)) +
      (q (totalMass (W t)) * lam (totalMass (W t))) • dilationCLM hc (P t)) s := by
  have hmW := continuous_totalMass.comp_continuousOn hW
  have hm : Set.MapsTo (fun t ↦ totalMass (W t)) s (Set.Ici 0) :=
    fun t ht ↦ totalMass_nonneg_of_isNonnegDensity (hW_nn t ht)
  exact (((hp.comp hmW hm).mul (hlam.comp hmW hm)).smul
      (((dilationCLM ha).continuous.comp_continuousOn hP).add
        ((dilationCLM hb).continuous.comp_continuousOn hP))).add
    (((hq.comp hmW hm).mul (hlam.comp hmW hm)).smul
      ((dilationCLM hc).continuous.comp_continuousOn hP))

private lemma continuousOn_birthP_curve {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K] {P W : ℝ → DamageDensity} {s : Set ℝ}
    (hP : ContinuousOn P s) (hW : ContinuousOn W s)
    (hnn : ∀ t ∈ s, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) :
    ContinuousOn (fun t ↦ birthP F K (P t) (W t)) s := by
  rw [show (fun t ↦ birthP F K (P t) (W t)) = _ from funext fun t ↦ birthP_def F K (P t) (W t)]
  exact continuousOn_birthComb_curve hK.α₁_pos hK.α₂_pos hK.γ₁_pos
    (IsStandingFeedback.continuousOn_p₁ (F := F)) (IsStandingFeedback.continuousOn_p₃ (F := F))
    (IsStandingFeedback.«continuousOn_λP» (F := F)) hP hW fun t ht ↦ (hnn t ht).2

private lemma continuousOn_birthW_curve {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K] {P W : ℝ → DamageDensity} {s : Set ℝ}
    (hP : ContinuousOn P s) (hW : ContinuousOn W s)
    (hnn : ∀ t ∈ s, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) :
    ContinuousOn (fun t ↦ birthW F K (P t) (W t)) s := by
  rw [show (fun t ↦ birthW F K (P t) (W t)) = _ from funext fun t ↦ birthW_def F K (P t) (W t)]
  exact continuousOn_birthComb_curve hK.β₁_pos hK.β₂_pos hK.γ₂_pos
    (IsStandingFeedback.continuousOn_p₂ (F := F)) (IsStandingFeedback.continuousOn_p₃ (F := F))
    (IsStandingFeedback.«continuousOn_λP» (F := F)) hP hW fun t ht ↦ (hnn t ht).2

private lemma triangle_intervalIntegral_swap {t : ℝ} (ht : 0 ≤ t) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc 0 t ×ˢ Set.Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, ∫ r in s..t, G s r) =
      ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, G s r := by
  let H : ℝ → ℝ → ℝ := fun s r ↦ if s ≤ r then G s r else 0
  have hH_int : Integrable (Function.uncurry H)
      ((volume.restrict (Set.uIoc 0 t)).prod (volume.restrict (Set.uIoc 0 t))) := by
    rw [Measure.prod_restrict]
    have hG_int : IntegrableOn (Function.uncurry G) (Set.Icc 0 t ×ˢ Set.Icc 0 t)
        (volume.prod volume) :=
      hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsub : Set.uIoc 0 t ×ˢ Set.uIoc 0 t ⊆ Set.Icc 0 t ×ˢ Set.Icc 0 t := by
      rw [Set.uIoc_of_le ht]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hind : Function.uncurry H =
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (Function.uncurry G) := by
      ext ⟨s, r⟩; simp [H, Set.indicator]
    rw [← IntegrableOn, hind]
    exact (hG_int.mono_set hsub).indicator (isClosed_le continuous_fst continuous_snd).measurableSet
  have hlhs : (∫ s in (0 : ℝ)..t, ∫ r in s..t, G s r) =
      ∫ s in (0 : ℝ)..t, ∫ r, H s r ∂(volume.restrict (Set.uIoc 0 t)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [intervalIntegral.integral_of_le hs.2, Set.uIoc_of_le ht]
    have hind : (fun r ↦ H s r) = Set.indicator (Set.Ici s) (fun r ↦ G s r) := by
      ext r; simp [H, Set.indicator]
    rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hset : Set.Ici s ∩ Set.Ioc 0 t =ᵐ[volume] Set.Ioc s t := by
      have h1 : Set.Ici s ∩ Set.Ioc 0 t =
          if s = 0 then Set.Ioc 0 t else Set.Icc s t := by
        ext r; by_cases hs0 : s = 0
        · subst hs0; simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.le, h⟩⟩
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          simp only [hs0, ↓reduceIte, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
          exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs_pos.trans_le h.1, h.2⟩⟩
      rw [h1]
      split_ifs with hs0
      · subst hs0; rfl
      · exact Ioc_ae_eq_Icc.symm
    rw [Measure.restrict_congr_set hset]
  have hrhs : (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, G s r) =
      ∫ r, (∫ s in (0 : ℝ)..t, H s r) ∂(volume.restrict (Set.uIoc 0 t)) := by
    rw [intervalIntegral.integral_of_le ht, Set.uIoc_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le ht]
    have hind : (fun s ↦ H s r) = Set.indicator (Set.Iic r) (fun s ↦ G s r) := by
      ext s; simp [H, Set.indicator]
    have hinter : Set.Iic r ∩ Set.Ioc 0 t = Set.Ioc 0 r := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hr.2⟩⟩
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      hinter]
  rw [hlhs, hrhs, intervalIntegral_integral_swap hH_int]

private lemma isMildSolOn_intFactorP_integral {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) {vP : ℝ} (hvP : 0 ≤ vP)
    {P₀ W₀ : DamageDensity} {T : ℝ} {P W : ℝ → DamageDensity}
    (hsol : IsMildSolOn F K δ hvW vP P₀ W₀ T P W) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Real.exp (intFactorP F W 0 t) * totalMass (P t) =
      totalMass P₀ +
        ∫ s in (0 : ℝ)..t, Real.exp (intFactorP F W 0 s) * totalMass (mildSourceP F K P W s) := by
  obtain ⟨hP_T, hW_T, hnn_T, hfix_T⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ T P W).mp hsol
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right ht.2
  have hP_cont : ContinuousOn P (Set.Icc 0 t) := hP_T.mono hsub
  have hW_cont : ContinuousOn W (Set.Icc 0 t) := hW_T.mono hsub
  have hnn : ∀ s ∈ Set.Icc (0 : ℝ) t, IsNonnegDensity (P s) ∧ IsNonnegDensity (W s) :=
    fun s hs ↦ hnn_T s (hsub hs)
  have hlamP_cont : ContinuousOn (fun τ ↦ F.«λP» (totalMass (W τ))) (Set.Icc 0 t) :=
    (IsStandingFeedback.«continuousOn_λP» (F := F)).comp
      (continuous_totalMass.comp_continuousOn hW_cont)
      fun τ hτ ↦ totalMass_nonneg_of_isNonnegDensity (hnn τ hτ).2
  have hlamP_int : ∀ a ∈ Set.Icc (0 : ℝ) t, ∀ b ∈ Set.Icc (0 : ℝ) t,
      IntervalIntegrable (fun τ ↦ F.«λP» (totalMass (W τ))) volume a b := fun a ha b hb ↦
    (hlamP_cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hint_src : IntervalIntegrable
      (fun s ↦ Real.exp (-intFactorP F W s t) • charShift (vP * (t - s)) (mildSourceP F K P W s))
      volume 0 t := by
    have h1 : ContinuousOn (fun s ↦ Real.exp (-intFactorP F W s t)) (Set.Icc 0 t) := by
      have hprim : ContinuousOn (fun s ↦ intFactorP F W 0 s) (Set.Icc 0 t) := by
        have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc (0 : ℝ) t ht.1 τ : ℝ)) :=
          continuous_subtype_val.comp continuous_projIcc
        have hgc : Continuous (fun τ ↦ F.«λP» (totalMass (W (Set.projIcc 0 t ht.1 τ)))) :=
          hlamP_cont.comp_continuous hproj fun _ ↦ Subtype.prop _
        have hp := intervalIntegral.continuous_primitive
          (fun a b ↦ hgc.intervalIntegrable (μ := volume) a b) 0
        refine hp.continuousOn.congr fun s hs ↦ ?_
        rw [intFactorP_def]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hs.1] at hτ
        rw [Set.projIcc_of_mem ht.1 ⟨hτ.1, hτ.2.trans hs.2⟩]
      have hdiff : ContinuousOn (fun s ↦ intFactorP F W s t) (Set.Icc 0 t) := by
        refine (continuousOn_const (c := intFactorP F W 0 t) |>.sub hprim).congr fun s hs ↦ ?_
        dsimp only [Pi.sub_apply]
        rw [intFactorP_def, intFactorP_def, intFactorP_def]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hlamP_int 0 ⟨le_rfl, ht.1⟩ s hs) (hlamP_int s hs t ⟨ht.1, le_rfl⟩)
        linarith
      exact Real.continuous_exp.comp_continuousOn hdiff.neg
    have h2 : ContinuousOn (fun s ↦ mildSourceP F K P W s) (Set.Icc 0 t) := by
      rw [show (fun s ↦ mildSourceP F K P W s) =
          fun s ↦ birthP F K (P s) (W s) + F.«λR» (totalMass (P s)) • W s from
        funext fun s ↦ mildSourceP_def F K P W s]
      exact (continuousOn_birthP_curve hP_cont hW_cont hnn).add
        (((IsStandingFeedback.«continuousOn_λR» (F := F)).comp
          (continuous_totalMass.comp_continuousOn hP_cont)
          fun s hs ↦ totalMass_nonneg_of_isNonnegDensity (hnn s hs).1).smul hW_cont)
    have h3 : ContinuousOn
        (fun s ↦ charShift (vP * (t - s)) (mildSourceP F K P W s)) (Set.Icc 0 t) :=
      Continuous.comp_continuousOn (g := fun q : ℝ × DamageDensity ↦ charShift q.1 q.2)
        (f := fun s ↦ (vP * (t - s), mildSourceP F K P W s))
        continuous_charShift
        ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.prodMk h2)
    exact (h1.smul h3).intervalIntegrable_of_Icc ht.1
  have hPt := (hfix_T t ht).1
  rw [hPt, mildRHS_P_def, totalMass_add, totalMass_smul,
    totalMass_charShift_of_nonneg (mul_nonneg hvP ht.1), totalMass_intervalIntegral hint_src,
    mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  rw [totalMass_smul, totalMass_charShift_of_nonneg (mul_nonneg hvP (sub_nonneg.mpr hs.2)),
    ← mul_assoc, ← Real.exp_add]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hlamP_int 0 ⟨le_rfl, ht.1⟩ s hs) (hlamP_int s hs t ⟨ht.1, le_rfl⟩)
  have hexp : intFactorP F W 0 t + -intFactorP F W s t = intFactorP F W 0 s := by
    rw [intFactorP_def, intFactorP_def, intFactorP_def]; linarith
  rw [hexp]

private lemma isMildSolOn_intFactorR_integral {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) {vP : ℝ}
    {P₀ W₀ : DamageDensity} {T : ℝ} {P W : ℝ → DamageDensity}
    (hsol : IsMildSolOn F K δ hvW vP P₀ W₀ T P W) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Real.exp (intFactorR F P 0 t) * totalMass (W t) =
      totalMass W₀ +
        ∫ r in (0 : ℝ)..t, Real.exp (intFactorR F P 0 r) *
          (totalMass (birthW F K (P r) (W r)) - mortalityFlux δ (W r)) := by
  obtain ⟨hP_T, hW_T, hnn_T, hfix_T⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ T P W).mp hsol
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right ht.2
  have hP_cont : ContinuousOn P (Set.Icc 0 t) := hP_T.mono hsub
  have hW_cont : ContinuousOn W (Set.Icc 0 t) := hW_T.mono hsub
  have hnn : ∀ s ∈ Set.Icc (0 : ℝ) t, IsNonnegDensity (P s) ∧ IsNonnegDensity (W s) :=
    fun s hs ↦ hnn_T s (hsub hs)
  have hlamR_cont : ContinuousOn (fun τ ↦ F.«λR» (totalMass (P τ))) (Set.Icc 0 t) :=
    (IsStandingFeedback.«continuousOn_λR» (F := F)).comp
      (continuous_totalMass.comp_continuousOn hP_cont)
      fun τ hτ ↦ totalMass_nonneg_of_isNonnegDensity (hnn τ hτ).1
  have hlamR_int : ∀ a ∈ Set.Icc (0 : ℝ) t, ∀ b ∈ Set.Icc (0 : ℝ) t,
      IntervalIntegrable (fun τ ↦ F.«λR» (totalMass (P τ))) volume a b := fun a ha b hb ↦
    (hlamR_cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hprimR : ContinuousOn (fun s ↦ intFactorR F P 0 s) (Set.Icc 0 t) := by
    have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc (0 : ℝ) t ht.1 τ : ℝ)) :=
      continuous_subtype_val.comp continuous_projIcc
    have hgc : Continuous (fun τ ↦ F.«λR» (totalMass (P (Set.projIcc 0 t ht.1 τ)))) :=
      hlamR_cont.comp_continuous hproj fun _ ↦ Subtype.prop _
    have hp := intervalIntegral.continuous_primitive
      (fun a b ↦ hgc.intervalIntegrable (μ := volume) a b) 0
    refine hp.continuousOn.congr fun s hs ↦ ?_
    rw [intFactorR_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hτ
    rw [Set.projIcc_of_mem ht.1 ⟨hτ.1, hτ.2.trans hs.2⟩]
  have hER_cont : ContinuousOn (fun s ↦ Real.exp (intFactorR F P 0 s)) (Set.Icc 0 t) :=
    Real.continuous_exp.comp_continuousOn hprimR
  have hBW_cont : ContinuousOn (fun s ↦ birthW F K (P s) (W s)) (Set.Icc 0 t) :=
    continuousOn_birthW_curve hP_cont hW_cont hnn
  have hER_add : ∀ {s r : ℝ}, s ∈ Set.Icc (0 : ℝ) t → r ∈ Set.Icc (0 : ℝ) t →
      intFactorR F P 0 r + -intFactorR F P s r = intFactorR F P 0 s := fun {s r} hs hr ↦ by
    rw [intFactorR_def, intFactorR_def, intFactorR_def]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hlamR_int 0 ⟨le_rfl, ht.1⟩ s hs) (hlamR_int s hs r hr)
    linarith
  have hint_W : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) t → IntervalIntegrable
      (fun s ↦ Real.exp (-intFactorR F P s r) •
        dampedCharShift δ hvW (r - s) (birthW F K (P s) (W s))) volume 0 r := fun {r} hr ↦ by
    have hsubr : Set.Icc (0 : ℝ) r ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc_right hr.2
    have h1 : ContinuousOn (fun s ↦ Real.exp (-intFactorR F P s r)) (Set.Icc 0 r) := by
      have hdiff : ContinuousOn (fun s ↦ intFactorR F P s r) (Set.Icc 0 r) := by
        refine (continuousOn_const (c := intFactorR F P 0 r) |>.sub (hprimR.mono hsubr)).congr
          fun s hs ↦ ?_
        dsimp only [Pi.sub_apply]
        linarith [hER_add (hsubr hs) hr]
      exact Real.continuous_exp.comp_continuousOn hdiff.neg
    have h2 : ContinuousOn
        (fun s ↦ dampedCharShift δ hvW (r - s) (birthW F K (P s) (W s))) (Set.Icc 0 r) :=
      Continuous.comp_continuousOn
        (g := fun q : ℝ × DamageDensity ↦ dampedCharShift δ hvW q.1 q.2)
        (f := fun s ↦ (r - s, birthW F K (P s) (W s)))
        (continuous_dampedCharShift δ hvW)
        ((continuous_const.sub continuous_id).continuousOn.prodMk (hBW_cont.mono hsubr))
    exact (h1.smul h2).intervalIntegrable_of_Icc hr.1
  -- Express E_R(t) * totalMass (W t) using dampedCharShift mass dissipation.
  have hstep1 : Real.exp (intFactorR F P 0 t) * totalMass (W t) =
      totalMass (dampedCharShift δ hvW t W₀) +
        ∫ s in (0 : ℝ)..t, Real.exp (intFactorR F P 0 s) *
          totalMass (dampedCharShift δ hvW (t - s) (birthW F K (P s) (W s))) := by
    have hWt := (hfix_T t ht).2
    rw [hWt, mildRHS_W_def, totalMass_add, totalMass_smul,
      totalMass_intervalIntegral (hint_W ⟨ht.1, le_rfl⟩),
      mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [totalMass_smul, ← mul_assoc, ← Real.exp_add, hER_add hs ⟨ht.1, le_rfl⟩]
  -- Apply `totalMass_dampedCharShift_eq` inside both terms.
  have hterm0 : totalMass (dampedCharShift δ hvW t W₀) =
      totalMass W₀ - ∫ r in (0 : ℝ)..t, mortalityFlux δ (dampedCharShift δ hvW r W₀) :=
    totalMass_dampedCharShift_eq δ hvW ht.1 W₀
  let G : ℝ → ℝ → ℝ := fun s r ↦
    Real.exp (intFactorR F P 0 s) *
      mortalityFlux δ (dampedCharShift δ hvW (r - s) (birthW F K (P s) (W s)))
  have hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 t ×ˢ Set.Icc 0 t) := by
    have hfst_maps : Set.MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Set.Icc 0 t ×ˢ Set.Icc 0 t) (Set.Icc 0 t) :=
      fun _ hp ↦ hp.1
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (intFactorR F P 0 p.1))
        (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
      hER_cont.comp continuous_fst.continuousOn hfst_maps
    have hBW_fst : ContinuousOn (fun p : ℝ × ℝ ↦ birthW F K (P p.1) (W p.1))
        (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
      hBW_cont.comp continuous_fst.continuousOn hfst_maps
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ dampedCharShift δ hvW (p.2 - p.1) (birthW F K (P p.1) (W p.1)))
        (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
      Continuous.comp_continuousOn
        (g := fun q : ℝ × DamageDensity ↦ dampedCharShift δ hvW q.1 q.2)
        (f := fun p : ℝ × ℝ ↦ (p.2 - p.1, birthW F K (P p.1) (W p.1)))
        (continuous_dampedCharShift δ hvW)
        ((continuous_snd.sub continuous_fst).continuousOn.prodMk hBW_fst)
    exact h1.mul ((continuous_mortalityFlux δ).comp_continuousOn h2)
  have hterm1 : (∫ s in (0 : ℝ)..t, Real.exp (intFactorR F P 0 s) *
        totalMass (dampedCharShift δ hvW (t - s) (birthW F K (P s) (W s)))) =
      (∫ s in (0 : ℝ)..t, Real.exp (intFactorR F P 0 s) * totalMass (birthW F K (P s) (W s))) -
        ∫ s in (0 : ℝ)..t, ∫ r in s..t, G s r := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        Real.exp (intFactorR F P 0 s) *
          totalMass (dampedCharShift δ hvW (t - s) (birthW F K (P s) (W s))) =
        Real.exp (intFactorR F P 0 s) * totalMass (birthW F K (P s) (W s)) -
          ∫ r in s..t, G s r := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      rw [totalMass_dampedCharShift_eq δ hvW (sub_nonneg.mpr hs.2), mul_sub,
        ← intervalIntegral.integral_const_mul]
      congr 1
      have hsh := intervalIntegral.integral_comp_sub_right
        (fun u ↦ Real.exp (intFactorR F P 0 s) *
          mortalityFlux δ (dampedCharShift δ hvW u (birthW F K (P s) (W s)))) s (a := s) (b := t)
      simpa only [sub_self] using hsh.symm
    have hint_a : IntervalIntegrable
        (fun s ↦ Real.exp (intFactorR F P 0 s) * totalMass (birthW F K (P s) (W s)))
        volume 0 t :=
      (hER_cont.mul (continuous_totalMass.comp_continuousOn hBW_cont)).intervalIntegrable_of_Icc
        ht.1
    have hint_b : IntervalIntegrable (fun s ↦ ∫ r in s..t, G s r) volume 0 t := by
      have hcont_b : ContinuousOn (fun s ↦ ∫ r in s..t, G s r) (Set.Icc 0 t) := by
        have hcont_diff : ContinuousOn
            (fun s ↦ Real.exp (intFactorR F P 0 s) *
              totalMass (dampedCharShift δ hvW (t - s) (birthW F K (P s) (W s))))
            (Set.Icc 0 t) :=
          hER_cont.mul (continuous_totalMass.comp_continuousOn
            (Continuous.comp_continuousOn
              (g := fun q : ℝ × DamageDensity ↦ dampedCharShift δ hvW q.1 q.2)
              (continuous_dampedCharShift δ hvW)
              ((continuousOn_const.sub continuousOn_id).prodMk hBW_cont)))
        refine ((hER_cont.mul (continuous_totalMass.comp_continuousOn hBW_cont)).sub
          hcont_diff).congr fun s hs ↦ ?_
        dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
        have h := hcongr s (Set.uIcc_of_le ht.1 ▸ hs)
        linarith
      exact hcont_b.intervalIntegrable_of_Icc ht.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hint_a hint_b]
  -- Combine the two mortality integrals after swapping (s, r) on the triangle 0 ≤ s ≤ r ≤ t.
  have hflux_comb : ∀ r ∈ Set.uIcc (0 : ℝ) t,
      mortalityFlux δ (dampedCharShift δ hvW r W₀) + (∫ s in (0 : ℝ)..r, G s r) =
        Real.exp (intFactorR F P 0 r) * mortalityFlux δ (W r) := fun r hr ↦ by
    rw [Set.uIcc_of_le ht.1] at hr
    have hWr := (hfix_T r (hsub hr)).2
    have hW_scaled : Real.exp (intFactorR F P 0 r) • W r =
        dampedCharShift δ hvW r W₀ +
          ∫ s in (0 : ℝ)..r,
            Real.exp (intFactorR F P 0 s) •
              dampedCharShift δ hvW (r - s) (birthW F K (P s) (W s)) := by
      rw [hWr, mildRHS_W_def, smul_add, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_smul, ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hs
      rw [smul_smul, ← Real.exp_add, hER_add ⟨hs.1, hs.2.trans hr.2⟩ hr]
    have hint_r : IntervalIntegrable
        (fun s ↦ Real.exp (intFactorR F P 0 s) •
          dampedCharShift δ hvW (r - s) (birthW F K (P s) (W s))) volume 0 r := by
      have hsubr : Set.Icc (0 : ℝ) r ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc_right hr.2
      exact ((hER_cont.mono hsubr).smul
        (Continuous.comp_continuousOn
          (g := fun q : ℝ × DamageDensity ↦ dampedCharShift δ hvW q.1 q.2)
          (continuous_dampedCharShift δ hvW)
          ((continuousOn_const.sub continuousOn_id).prodMk
            (hBW_cont.mono hsubr)))).intervalIntegrable_of_Icc hr.1
    have happly := congrArg (mortalityFluxCLM δ) hW_scaled
    rw [map_smul, map_add, smul_eq_mul, mortalityFluxCLM_apply, mortalityFluxCLM_apply,
      mortalityFluxCLM_apply, mortalityFlux_intervalIntegral δ hint_r] at happly
    rw [happly]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [G]
    rw [← mortalityFluxCLM_apply δ (_ • _), map_smul, smul_eq_mul, mortalityFluxCLM_apply]
  have hshift_W0_cont : Continuous (fun r : ℝ ↦ dampedCharShift δ hvW r W₀) :=
    Continuous.comp (g := fun q : ℝ × DamageDensity ↦ dampedCharShift δ hvW q.1 q.2)
      (continuous_dampedCharShift δ hvW) (continuous_id.prodMk continuous_const)
  have hint_m0 : IntervalIntegrable
      (fun r ↦ mortalityFlux δ (dampedCharShift δ hvW r W₀)) volume 0 t :=
    ((continuous_mortalityFlux δ).comp hshift_W0_cont).intervalIntegrable 0 t
  have hint_m1 : IntervalIntegrable (fun r ↦ ∫ s in (0 : ℝ)..r, G s r) volume 0 t := by
    have hcont_r : ContinuousOn
        (fun r ↦ Real.exp (intFactorR F P 0 r) * mortalityFlux δ (W r) -
          mortalityFlux δ (dampedCharShift δ hvW r W₀)) (Set.Icc 0 t) :=
      (hER_cont.mul ((continuous_mortalityFlux δ).comp_continuousOn hW_cont)).sub
        ((continuous_mortalityFlux δ).comp hshift_W0_cont).continuousOn
    refine (hcont_r.congr fun r hr ↦ ?_).intervalIntegrable_of_Icc ht.1
    linarith [hflux_comb r (Set.uIcc_of_le ht.1 ▸ hr)]
  have hint_bw : IntervalIntegrable
      (fun r ↦ Real.exp (intFactorR F P 0 r) * totalMass (birthW F K (P r) (W r))) volume 0 t :=
    (hER_cont.mul (continuous_totalMass.comp_continuousOn hBW_cont)).intervalIntegrable_of_Icc ht.1
  have hint_mw : IntervalIntegrable
      (fun r ↦ Real.exp (intFactorR F P 0 r) * mortalityFlux δ (W r)) volume 0 t :=
    (hER_cont.mul
      ((continuous_mortalityFlux δ).comp_continuousOn hW_cont)).intervalIntegrable_of_Icc ht.1
  rw [hstep1, hterm0, hterm1, triangle_intervalIntegral_swap ht.1 hG_cont]
  have hsum : (∫ r in (0 : ℝ)..t, mortalityFlux δ (dampedCharShift δ hvW r W₀)) +
      (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, G s r) =
      ∫ r in (0 : ℝ)..t, Real.exp (intFactorR F P 0 r) * mortalityFlux δ (W r) := by
    rw [← intervalIntegral.integral_add hint_m0 hint_m1]
    exact intervalIntegral.integral_congr hflux_comb
  have hsub_fin : (∫ r in (0 : ℝ)..t,
        Real.exp (intFactorR F P 0 r) *
          (totalMass (birthW F K (P r) (W r)) - mortalityFlux δ (W r))) =
      (∫ r in (0 : ℝ)..t, Real.exp (intFactorR F P 0 r) * totalMass (birthW F K (P r) (W r))) -
        ∫ r in (0 : ℝ)..t, Real.exp (intFactorR F P 0 r) * mortalityFlux δ (W r) := by
    rw [← intervalIntegral.integral_sub hint_bw hint_mw]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [hsub_fin]; linarith

/-- **Exact stem-mass balance law on `[0, T]`** (`eq:balance_laws_general`): every finite-horizon
mild solution with `0 ≤ vP` satisfies the stem balance ODE at every `t ∈ [0, T]`. -/
theorem isMildSolOn_hasDerivWithinAt_totalMass_P {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) {vP : ℝ} (hvP : 0 ≤ vP)
    {P₀ W₀ : DamageDensity} {T : ℝ} {P W : ℝ → DamageDensity}
    (hsol : IsMildSolOn F K δ hvW vP P₀ W₀ T P W) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ totalMass (P s))
      ((F.p₁ (totalMass (W t)) - F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
        totalMass (P t) + F.«λR» (totalMass (P t)) * totalMass (W t)) (Set.Icc 0 T) t := by
  obtain ⟨hP_T, hW_T, hnn_T, _⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ T P W).mp hsol
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc (0 : ℝ) T hT τ : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  let P_ext : ℝ → DamageDensity := fun s ↦ P (Set.projIcc 0 T hT s)
  let W_ext : ℝ → DamageDensity := fun s ↦ W (Set.projIcc 0 T hT s)
  have hP_ext_cont : Continuous P_ext := hP_T.comp_continuous hproj fun _ ↦ Subtype.prop _
  have hW_ext_cont : Continuous W_ext := hW_T.comp_continuous hproj fun _ ↦ Subtype.prop _
  have hnn_ext : ∀ s : ℝ, IsNonnegDensity (P_ext s) ∧ IsNonnegDensity (W_ext s) :=
    fun s ↦ hnn_T _ (Subtype.prop _)
  let gP : ℝ → ℝ := fun s ↦ F.«λP» (totalMass (W_ext s))
  have hgP_cont : Continuous gP :=
    (IsStandingFeedback.«continuousOn_λP» (F := F)).comp_continuous
      (continuous_totalMass.comp hW_ext_cont)
      fun s ↦ totalMass_nonneg_of_isNonnegDensity (hnn_ext s).2
  let E_P : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, gP τ)
  have hEP_deriv : ∀ s : ℝ, HasDerivAt E_P (gP s * E_P s) s := fun s ↦ by
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hgP_cont.intervalIntegrable 0 s)
      (hgP_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hgP_cont.continuousAt).exp
    convert h1 using 1; ring
  let qP : ℝ → ℝ := fun s ↦ E_P s * totalMass (mildSourceP F K P_ext W_ext s)
  have hqP_cont : Continuous qP := by
    have hsrc : Continuous (fun s ↦ mildSourceP F K P_ext W_ext s) := by
      rw [show (fun s ↦ mildSourceP F K P_ext W_ext s) =
          fun s ↦ birthP F K (P_ext s) (W_ext s) + F.«λR» (totalMass (P_ext s)) • W_ext s from
        funext fun s ↦ mildSourceP_def F K P_ext W_ext s]
      have hbp : Continuous (fun s ↦ birthP F K (P_ext s) (W_ext s)) :=
        continuousOn_univ.mp (continuousOn_birthP_curve hP_ext_cont.continuousOn
          hW_ext_cont.continuousOn fun s _ ↦ hnn_ext s)
      exact hbp.add (((IsStandingFeedback.«continuousOn_λR» (F := F)).comp_continuous
        (continuous_totalMass.comp hP_ext_cont)
        fun s ↦ totalMass_nonneg_of_isNonnegDensity (hnn_ext s).1).smul hW_ext_cont)
    exact (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hgP_cont.intervalIntegrable a b) 0)).mul
      (continuous_totalMass.comp hsrc)
  let Z : ℝ → ℝ := fun s ↦ totalMass P₀ + ∫ r in (0 : ℝ)..s, qP r
  have hZ_deriv : HasDerivAt Z (qP t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hqP_cont.intervalIntegrable 0 t)
      (hqP_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hqP_cont.continuousAt).const_add
      (totalMass P₀)
  have hEP_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, E_P s = Real.exp (intFactorP F W 0 s) := fun s hs ↦ by
    dsimp only [E_P]; rw [intFactorP_def]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hτ
    simp only [gP, W_ext, Set.projIcc_of_mem hT ⟨hτ.1, hτ.2.trans hs.2⟩]
  have hZ_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, Z s = E_P s * totalMass (P s) := fun s hs ↦ by
    rw [hEP_eq s hs, isMildSolOn_intFactorP_integral hvW hvP hsol hs]
    dsimp only [Z]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hr
    have hrT : r ∈ Set.Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans hs.2⟩
    dsimp only [qP]
    rw [hEP_eq r hrT, mildSourceP_apply, mildSourceP_apply]
    simp only [P_ext, W_ext, Set.projIcc_of_mem hT hrT]
  have hquot : HasDerivAt (fun s ↦ Z s / E_P s)
      ((qP t * E_P t - Z t * (gP t * E_P t)) / (E_P t) ^ 2) t :=
    hZ_deriv.div (hEP_deriv t) (Real.exp_pos _).ne'
  have hcongr : Set.EqOn (fun s ↦ totalMass (P s)) (fun s ↦ Z s / E_P s) (Set.Icc 0 T) :=
    fun s hs ↦ by
      dsimp only
      rw [hZ_eq s hs, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have hval : (qP t * E_P t - Z t * (gP t * E_P t)) / (E_P t) ^ 2 =
      (F.p₁ (totalMass (W t)) - F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
        totalMass (P t) + F.«λR» (totalMass (P t)) * totalMass (W t) := by
    have hEne : E_P t ≠ 0 := (Real.exp_pos _).ne'
    rw [hZ_eq t ht]
    dsimp only [qP, gP]
    have hPt_ext : P_ext t = P t := by dsimp only [P_ext]; rw [Set.projIcc_of_mem hT ht]
    have hWt_ext : W_ext t = W t := by dsimp only [W_ext]; rw [Set.projIcc_of_mem hT ht]
    rw [mildSourceP_apply, hPt_ext, hWt_ext, totalMass_add, totalMass_smul,
      totalMass_birthP_eq_sub]
    field_simp [hEne]; ring
  rw [← hval]
  exact hquot.hasDerivWithinAt.congr hcongr (hcongr ht)

/-- **Exact TD-mass balance law on `[0, T]`** (`eq:balance_laws_general`): every finite-horizon
mild solution satisfies the TD balance ODE at every `t ∈ [0, T]`. -/
theorem isMildSolOn_hasDerivWithinAt_totalMass_W {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) {vP : ℝ}
    {P₀ W₀ : DamageDensity} {T : ℝ} {P W : ℝ → DamageDensity}
    (hsol : IsMildSolOn F K δ hvW vP P₀ W₀ T P W) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ totalMass (W s))
      ((1 - F.p₁ (totalMass (W t)) + F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
        totalMass (P t) - F.«λR» (totalMass (P t)) * totalMass (W t) - mortalityFlux δ (W t))
      (Set.Icc 0 T) t := by
  obtain ⟨hP_T, hW_T, hnn_T, _⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ T P W).mp hsol
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc (0 : ℝ) T hT τ : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  let P_ext : ℝ → DamageDensity := fun s ↦ P (Set.projIcc 0 T hT s)
  let W_ext : ℝ → DamageDensity := fun s ↦ W (Set.projIcc 0 T hT s)
  have hP_ext_cont : Continuous P_ext := hP_T.comp_continuous hproj fun _ ↦ Subtype.prop _
  have hW_ext_cont : Continuous W_ext := hW_T.comp_continuous hproj fun _ ↦ Subtype.prop _
  have hnn_ext : ∀ s : ℝ, IsNonnegDensity (P_ext s) ∧ IsNonnegDensity (W_ext s) :=
    fun s ↦ hnn_T _ (Subtype.prop _)
  let gR : ℝ → ℝ := fun s ↦ F.«λR» (totalMass (P_ext s))
  have hgR_cont : Continuous gR :=
    (IsStandingFeedback.«continuousOn_λR» (F := F)).comp_continuous
      (continuous_totalMass.comp hP_ext_cont)
      fun s ↦ totalMass_nonneg_of_isNonnegDensity (hnn_ext s).1
  let E_R : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, gR τ)
  have hER_deriv : ∀ s : ℝ, HasDerivAt E_R (gR s * E_R s) s := fun s ↦ by
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hgR_cont.intervalIntegrable 0 s)
      (hgR_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hgR_cont.continuousAt).exp
    convert h1 using 1; ring
  let qW : ℝ → ℝ := fun s ↦
    E_R s * (totalMass (birthW F K (P_ext s) (W_ext s)) - mortalityFlux δ (W_ext s))
  have hqW_cont : Continuous qW := by
    have hbw : Continuous (fun s ↦ birthW F K (P_ext s) (W_ext s)) :=
      continuousOn_univ.mp (continuousOn_birthW_curve hP_ext_cont.continuousOn
        hW_ext_cont.continuousOn fun s _ ↦ hnn_ext s)
    exact (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hgR_cont.intervalIntegrable a b) 0)).mul
      ((continuous_totalMass.comp hbw).sub ((continuous_mortalityFlux δ).comp hW_ext_cont))
  let Z : ℝ → ℝ := fun s ↦ totalMass W₀ + ∫ r in (0 : ℝ)..s, qW r
  have hZ_deriv : HasDerivAt Z (qW t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hqW_cont.intervalIntegrable 0 t)
      (hqW_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hqW_cont.continuousAt).const_add
      (totalMass W₀)
  have hER_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, E_R s = Real.exp (intFactorR F P 0 s) := fun s hs ↦ by
    dsimp only [E_R]; rw [intFactorR_def]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hτ
    simp only [gR, P_ext, Set.projIcc_of_mem hT ⟨hτ.1, hτ.2.trans hs.2⟩]
  have hZ_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, Z s = E_R s * totalMass (W s) := fun s hs ↦ by
    rw [hER_eq s hs, isMildSolOn_intFactorR_integral hvW hsol hs]
    dsimp only [Z]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hr
    have hrT : r ∈ Set.Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans hs.2⟩
    dsimp only [qW]
    rw [hER_eq r hrT]
    simp only [P_ext, W_ext, Set.projIcc_of_mem hT hrT]
  have hquot : HasDerivAt (fun s ↦ Z s / E_R s)
      ((qW t * E_R t - Z t * (gR t * E_R t)) / (E_R t) ^ 2) t :=
    hZ_deriv.div (hER_deriv t) (Real.exp_pos _).ne'
  have hcongr : Set.EqOn (fun s ↦ totalMass (W s)) (fun s ↦ Z s / E_R s) (Set.Icc 0 T) :=
    fun s hs ↦ by
      dsimp only
      rw [hZ_eq s hs, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have hval : (qW t * E_R t - Z t * (gR t * E_R t)) / (E_R t) ^ 2 =
      (1 - F.p₁ (totalMass (W t)) + F.p₂ (totalMass (W t))) * F.«λP» (totalMass (W t)) *
        totalMass (P t) - F.«λR» (totalMass (P t)) * totalMass (W t) - mortalityFlux δ (W t) := by
    have hEne : E_R t ≠ 0 := (Real.exp_pos _).ne'
    rw [hZ_eq t ht]
    dsimp only [qW, gR]
    have hPt_ext : P_ext t = P t := by dsimp only [P_ext]; rw [Set.projIcc_of_mem hT ht]
    have hWt_ext : W_ext t = W t := by dsimp only [W_ext]; rw [Set.projIcc_of_mem hT ht]
    rw [hPt_ext, hWt_ext, totalMass_birthW_eq_sub]
    field_simp [hEne]; ring
  rw [← hval]
  exact hquot.hasDerivWithinAt.congr hcongr (hcongr ht)

/-- **A priori $L^1$-mass estimate (`lem:mass_bound`, `app:eq:mass_bound`)**: for any nonnegative
mild solution `(P, W)` on `[0, T]` with `0 ≤ vP` and any upper bound `M_P` on `F.«λP»` over
`[0, ∞)`, `‖P t‖ + ‖W t‖ ≤ (‖P₀‖ + ‖W₀‖) * exp(M_P * t)` for all `t ∈ [0, T]`. -/
theorem mildSol_mass_bound {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) {vP : ℝ} (hvP : 0 ≤ vP)
    {P₀ W₀ : DamageDensity} {M_P T : ℝ} {P W : ℝ → DamageDensity}
    (hM_P : ∀ w ∈ Set.Ici (0 : ℝ), F.«λP» w ≤ M_P)
    (hsol : IsMildSolOn F K δ hvW vP P₀ W₀ T P W) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖P t‖ + ‖W t‖ ≤ (‖P₀‖ + ‖W₀‖) * Real.exp (M_P * t) := by
  obtain ⟨_, _, hnn_T, _⟩ := (isMildSolOn_iff F K δ hvW vP P₀ W₀ T P W).mp hsol
  let M : ℝ → ℝ := fun s ↦ totalMass (P s) + totalMass (W s)
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (-M_P * s) * M s
  let Φ' : ℝ → ℝ := fun s ↦ Real.exp (-M_P * s) *
    (F.«λP» (totalMass (W s)) * totalMass (P s) - mortalityFlux δ (W s) - M_P * M s)
  have hΦ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt Φ (Φ' s) (Set.Icc 0 T) s :=
    fun s hs ↦ by
      have hM_d : HasDerivWithinAt M
          (F.«λP» (totalMass (W s)) * totalMass (P s) - mortalityFlux δ (W s)) (Set.Icc 0 T) s := by
        have hsum := (isMildSolOn_hasDerivWithinAt_totalMass_P hvW hvP hsol hs).add
          (isMildSolOn_hasDerivWithinAt_totalMass_W hvW hsol hs)
        convert hsum using 1; ring
      have hexp_d : HasDerivWithinAt (fun r ↦ Real.exp (-M_P * r))
          (-M_P * Real.exp (-M_P * s)) (Set.Icc 0 T) s := by
        have h1 := ((hasDerivAt_id' s).const_mul (-M_P)).exp.hasDerivWithinAt (s := Set.Icc 0 T)
        convert h1 using 1; ring
      have hprod := hexp_d.mul hM_d
      convert hprod using 1; dsimp only [Φ']; ring
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hΦ_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).mono interior_subset)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc (0 : ℝ) T := interior_subset hs
    have hPnn := (hnn_T s hs_mem).1
    have hWnn := (hnn_T s hs_mem).2
    have hPt0 : 0 ≤ totalMass (P s) := totalMass_nonneg_of_isNonnegDensity hPnn
    have hWt0 : 0 ≤ totalMass (W s) := totalMass_nonneg_of_isNonnegDensity hWnn
    have hMP0 : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
    have hfl0 : 0 ≤ mortalityFlux δ (W s) := mortalityFlux_nonneg hWnn
    have hlam_le : F.«λP» (totalMass (W s)) ≤ M_P := hM_P _ hWt0
    have hbr : F.«λP» (totalMass (W s)) * totalMass (P s) - mortalityFlux δ (W s) - M_P * M s ≤
        0 := by
      dsimp only [M]
      nlinarith [mul_le_mul_of_nonneg_right hlam_le hPt0, mul_nonneg hMP0 hWt0]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbr
  have hle : Φ t ≤ Φ 0 := hΦ_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have h0 := hsol.at_zero (ht.1.trans ht.2)
  have hPt_eq : ‖P t‖ = totalMass (P t) :=
    (totalMass_eq_norm_of_isNonnegDensity (hnn_T t ht).1).symm
  have hWt_eq : ‖W t‖ = totalMass (W t) :=
    (totalMass_eq_norm_of_isNonnegDensity (hnn_T t ht).2).symm
  have hP0_eq : ‖P₀‖ = totalMass P₀ := by
    rw [← h0.1]; exact (totalMass_eq_norm_of_isNonnegDensity
      (hnn_T 0 ⟨le_rfl, ht.1.trans ht.2⟩).1).symm
  have hW0_eq : ‖W₀‖ = totalMass W₀ := by
    rw [← h0.2]; exact (totalMass_eq_norm_of_isNonnegDensity
      (hnn_T 0 ⟨le_rfl, ht.1.trans ht.2⟩).2).symm
  dsimp only [Φ, M] at hle
  rw [mul_zero, Real.exp_zero, one_mul, h0.1, h0.2] at hle
  rw [hPt_eq, hWt_eq, hP0_eq, hW0_eq]
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (M_P * t)).le
  rw [← mul_assoc, ← Real.exp_add, show M_P * t + -M_P * t = 0 by ring, Real.exp_zero,
    one_mul, mul_comm] at hmul
  exact hmul

/-- **Literal `lem:mass_bound` (`app:eq:mass_bound`) for decreasing division rate**: when
`AntitoneOn F.«λP» (Set.Ici 0)` (in particular for Hill feedback), the a priori mass bound holds
with the baseline rate $\hat\lambda_P = \lambda_P(0)$. -/
theorem mildSol_mass_bound_of_antitone {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) {vP : ℝ} (hvP : 0 ≤ vP)
    {P₀ W₀ : DamageDensity} {T : ℝ} {P W : ℝ → DamageDensity}
    (hanti : AntitoneOn F.«λP» (Set.Ici 0))
    (hsol : IsMildSolOn F K δ hvW vP P₀ W₀ T P W) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖P t‖ + ‖W t‖ ≤ (‖P₀‖ + ‖W₀‖) * Real.exp (F.«λP» 0 * t) :=
  mildSol_mass_bound hvW hvP (fun _ hw ↦ hanti le_rfl hw hw) hsol ht

attribute [nolint defsWithUnderscore]
  mortalityFlux mortalityFluxCLM effectiveMortality

end Papers.arxiv_2603_12713
