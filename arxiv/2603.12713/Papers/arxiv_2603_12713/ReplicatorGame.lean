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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_12713.Feedback

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Replicator Mapping, Nash Homeostasis Equivalence, and Equilibrium Laws

Formalization of the induced two-strategy replicator game, per-capita net growth payoffs, Nash
equilibrium characterization of homeostasis, and closed-form Equalization and Ratio laws under
uniform terminally differentiated (TD) mortality (`arXiv:2603.12713`), inside
`namespace Papers.«arxiv-2603.12713»`.

## Main declarations

* `payoffP`, `payoffW`: per-capita net growth rates $F_P(\bar P, \bar W) = \dot{\bar P} / \bar P$
  and $F_W(\bar P, \bar W) = \dot{\bar W} / \bar W$, with `_def`, `_apply`, `_eq`, and
  `_mul_fst`/`_mul_snd` APIs.
* `stemFrequency`: stem cell fraction $s = \bar P / (\bar P + \bar W)$ with interval bounds
  `stemFrequency_mem_Ioo` on $(0, \infty)^2$ and `one_sub_stemFrequency`.
* `hasDerivWithinAt_stemFrequency`, `hasDerivAt_stemFrequency`: exact two-strategy replicator
  derivative law $\dot s = s(1 - s)(F_P - F_W)$ along differentiable planar trajectories of
  `reducedField`.
* `isInteriorEquilibrium_iff_payoff_eq_zero`, `payoff_eq_iff_replicator_zero`,
  `hasDerivAt_stemFrequency_zero_iff`, `payoff_eq_iff_exists_proportional`: interior equilibrium
  equivalence $F_P = F_W = 0$, proportionality characterization of $F_P = F_W$, and replicator
  rest-point equivalence.
* `SatisfiesEqualizationLaw`, `SatisfiesRatioLaw`,
  `isInteriorEquilibrium_iff_equalization_ratio_laws`, `isInteriorEquilibrium_iff_satisfiesLaws`,
  `payoff_eq_and_replicator_zero_of_isInteriorEquilibrium`,
  `isInteriorEquilibrium_iff_ratioCurve_slopeReductionR`: closed-form Equalization and Ratio laws
  for interior equilibria and 1D `ratioCurve` / `slopeReductionR` equivalence.
* `payoffP_ref_two_two`, `payoffW_ref_two_two`, `satisfiesRatioLaw_ref_two_two`,
  `not_satisfiesEqualizationLaw_ref_two_two`, `payoffP_crypt_one_one`, `payoffW_crypt_one_one`,
  `propPayoffCoeffs`, `eqLawCoeffs`: concrete rational and admissible-Hill parameter checks on
  `refHillCoeffs`, `cryptHillCoeffs`, equilibrium, and non-equilibrium proportional states.

## Source correspondence

* `sec:replicator_game` (`subsec:frequency_dynamics`, `eq:percap_payoffs`, `eq:stem_frequency`,
  `eq:replicator_form`, `arXiv:2603.12713`): `payoffP`, `payoffW`, `stemFrequency`,
  `hasDerivWithinAt_stemFrequency`, `hasDerivAt_stemFrequency`.
* `subsec:nash_homeostasis` (`thm:nash_equiv`, `arXiv:2603.12713`):
  `isInteriorEquilibrium_iff_payoff_eq_zero` (strictly generalizes part (i) from `δ > 0` to
  arbitrary `δ : ℝ`), `payoff_eq_iff_replicator_zero`, `hasDerivAt_stemFrequency_zero_iff`, and
  `payoff_eq_iff_exists_proportional` (the proportionality remark).
* `subsec:closed_form_laws` (`thm:equalization_ratio_laws`, `eq:equalization_law`, `eq:ratio_law`,
  `subsubsec:nash_cert`, `arXiv:2603.12713`): `SatisfiesEqualizationLaw`, `SatisfiesRatioLaw`,
  `isInteriorEquilibrium_iff_equalization_ratio_laws`, `isInteriorEquilibrium_iff_satisfiesLaws`,
  `payoff_eq_and_replicator_zero_of_isInteriorEquilibrium`,
  `isInteriorEquilibrium_iff_ratioCurve_slopeReductionR`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_12713

/-! ### Per-Capita Growth Payoffs -/

/-- Per-capita net growth rate (payoff) $F_P(\bar P, \bar W) = \dot{\bar P} / \bar P$ of the stem
compartment under `reducedField F δ`. -/
noncomputable def payoffP (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (reducedField F δ z).1 / z.1

/-- Definitional unfolding of `payoffP`. -/
theorem payoffP_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    payoffP F δ z = (reducedField F δ z).1 / z.1 := by
  rfl

/-- Evaluation lemma for `payoffP`. -/
@[simp, grind =]
theorem payoffP_apply (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    payoffP F δ z = (reducedField F δ z).1 / z.1 := by
  rfl

/-- Per-capita net growth rate (payoff) $F_W(\bar P, \bar W) = \dot{\bar W} / \bar W$ of the
terminally differentiated compartment under `reducedField F δ`. -/
noncomputable def payoffW (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (reducedField F δ z).2 / z.2

/-- Definitional unfolding of `payoffW`. -/
theorem payoffW_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    payoffW F δ z = (reducedField F δ z).2 / z.2 := by
  rfl

/-- Evaluation lemma for `payoffW`. -/
@[simp, grind =]
theorem payoffW_apply (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    payoffW F δ z = (reducedField F δ z).2 / z.2 := by
  rfl

/-- Explicit formula for `payoffP F δ z` when `z.1 ≠ 0`. -/
theorem payoffP_eq (F : LineageFeedback) (δ : ℝ) {z : ℝ × ℝ} (hz₁ : z.1 ≠ 0) :
    payoffP F δ z =
      (F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 + F.«λR» z.1 * (z.2 / z.1) := by
  rw [payoffP_apply, reducedField_fst]
  field_simp

/-- Explicit formula for `payoffW F δ z` when `z.2 ≠ 0`. -/
theorem payoffW_eq (F : LineageFeedback) (δ : ℝ) {z : ℝ × ℝ} (hz₂ : z.2 ≠ 0) :
    payoffW F δ z =
      (1 - F.p₁ z.2 + F.p₂ z.2) * F.«λP» z.2 * (z.1 / z.2) - (δ + F.«λR» z.1) := by
  rw [payoffW_apply, reducedField_snd]
  field_simp

/-- Recovering the stem coordinate of `reducedField` from `payoffP` when `z.1 ≠ 0`. -/
theorem payoffP_mul_fst (F : LineageFeedback) (δ : ℝ) {z : ℝ × ℝ} (hz₁ : z.1 ≠ 0) :
    payoffP F δ z * z.1 = (reducedField F δ z).1 := by
  rw [payoffP_apply, div_mul_cancel₀ _ hz₁]

/-- Recovering the TD coordinate of `reducedField` from `payoffW` when `z.2 ≠ 0`. -/
theorem payoffW_mul_snd (F : LineageFeedback) (δ : ℝ) {z : ℝ × ℝ} (hz₂ : z.2 ≠ 0) :
    payoffW F δ z * z.2 = (reducedField F δ z).2 := by
  rw [payoffW_apply, div_mul_cancel₀ _ hz₂]

/-! ### Stem Frequency and Replicator Equation -/

/-- Stem cell frequency $s(\bar P, \bar W) = \bar P / (\bar P + \bar W)$. -/
noncomputable def stemFrequency (z : ℝ × ℝ) : ℝ :=
  z.1 / (z.1 + z.2)

/-- Definitional unfolding of `stemFrequency`. -/
theorem stemFrequency_def (z : ℝ × ℝ) : stemFrequency z = z.1 / (z.1 + z.2) := by
  rfl

/-- Evaluation lemma for `stemFrequency`. -/
@[simp, grind =]
theorem stemFrequency_apply (z : ℝ × ℝ) : stemFrequency z = z.1 / (z.1 + z.2) := by
  rfl

/-- Positivity of `stemFrequency z` when `0 < z.1` and `0 ≤ z.2`. -/
theorem stemFrequency_pos {z : ℝ × ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 ≤ z.2) :
    0 < stemFrequency z := by
  rw [stemFrequency_apply]
  exact div_pos hz₁ (add_pos_of_pos_of_nonneg hz₁ hz₂)

/-- Strict upper bound `stemFrequency z < 1` when `0 ≤ z.1` and `0 < z.2`. -/
theorem stemFrequency_lt_one {z : ℝ × ℝ} (hz₁ : 0 ≤ z.1) (hz₂ : 0 < z.2) :
    stemFrequency z < 1 := by
  rw [stemFrequency_apply, div_lt_one (add_pos_of_nonneg_of_pos hz₁ hz₂)]
  exact lt_add_of_pos_right z.1 hz₂

/-- Complementary TD frequency identity `1 - s = W̄ / (P̄ + W̄)` whenever `P̄ + W̄ ≠ 0`. -/
theorem one_sub_stemFrequency {z : ℝ × ℝ} (hsum : z.1 + z.2 ≠ 0) :
    1 - stemFrequency z = z.2 / (z.1 + z.2) := by
  rw [stemFrequency_apply]
  field_simp
  ring

/-- Interior stem frequency lies in the open unit interval `(0, 1)`. -/
theorem stemFrequency_mem_Ioo {z : ℝ × ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    stemFrequency z ∈ Set.Ioo 0 1 :=
  ⟨stemFrequency_pos hz₁ hz₂.le, stemFrequency_lt_one hz₁.le hz₂⟩

private lemma hasDerivWithinAt_fst {z : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {D : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z v D t) :
    HasDerivWithinAt (fun r ↦ (z r).1) v.1 D t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hz

private lemma hasDerivWithinAt_snd {z : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {D : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z v D t) :
    HasDerivWithinAt (fun r ↦ (z r).2) v.2 D t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hz

/-- Two-strategy replicator equation along any `HasDerivWithinAt` trajectory of `reducedField`
on an arbitrary subset `D : Set ℝ` (such as `ℝ` or `Set.Ici 0`). -/
theorem hasDerivWithinAt_stemFrequency {F : LineageFeedback} {δ : ℝ}
    {z : ℝ → ℝ × ℝ} {D : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (reducedField F δ (z t)) D t)
    (hz₁ : 0 < (z t).1) (hz₂ : 0 < (z t).2) :
    HasDerivWithinAt (fun r ↦ stemFrequency (z r))
      (stemFrequency (z t) * (1 - stemFrequency (z t)) *
        (payoffP F δ (z t) - payoffW F δ (z t))) D t := by
  have hp : HasDerivWithinAt (fun r ↦ (z r).1) (reducedField F δ (z t)).1 D t :=
    hasDerivWithinAt_fst hz
  have hw : HasDerivWithinAt (fun r ↦ (z r).2) (reducedField F δ (z t)).2 D t :=
    hasDerivWithinAt_snd hz
  have hm : HasDerivWithinAt (fun r ↦ (z r).1 + (z r).2)
      ((reducedField F δ (z t)).1 + (reducedField F δ (z t)).2) D t :=
    hp.add hw
  have hsum_ne : (z t).1 + (z t).2 ≠ 0 := (add_pos hz₁ hz₂).ne'
  have hdiv := hp.fun_div hm hsum_ne
  have hfun : (fun r ↦ (z r).1 / ((z r).1 + (z r).2)) = fun r ↦ stemFrequency (z r) := by
    ext r
    rw [stemFrequency_apply]
  have hval :
      ((reducedField F δ (z t)).1 * ((z t).1 + (z t).2) -
          (z t).1 * ((reducedField F δ (z t)).1 + (reducedField F δ (z t)).2)) /
        ((z t).1 + (z t).2) ^ 2 =
      stemFrequency (z t) * (1 - stemFrequency (z t)) *
        (payoffP F δ (z t) - payoffW F δ (z t)) := by
    rw [one_sub_stemFrequency hsum_ne, stemFrequency_apply, payoffP_apply, payoffW_apply]
    have hp_ne : (z t).1 ≠ 0 := hz₁.ne'
    have hw_ne : (z t).2 ≠ 0 := hz₂.ne'
    field_simp
    ring
  rw [hfun, hval] at hdiv
  exact hdiv

/-- Unconstrained two-strategy replicator equation along any `HasDerivAt` trajectory of
`reducedField`. -/
theorem hasDerivAt_stemFrequency {F : LineageFeedback} {δ : ℝ}
    {z : ℝ → ℝ × ℝ} {t : ℝ}
    (hz : HasDerivAt z (reducedField F δ (z t)) t)
    (hz₁ : 0 < (z t).1) (hz₂ : 0 < (z t).2) :
    HasDerivAt (fun r ↦ stemFrequency (z r))
      (stemFrequency (z t) * (1 - stemFrequency (z t)) *
        (payoffP F δ (z t) - payoffW F δ (z t))) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_stemFrequency hz.hasDerivWithinAt hz₁ hz₂

/-! ### Nash / Homeostasis Equivalence -/

/-- An interior state `(P̄, W̄) ∈ (0, ∞)²` is an equilibrium of `reducedField F δ` if and only if
both per-capita payoffs vanish (`F_P = 0` and `F_W = 0`). -/
theorem isInteriorEquilibrium_iff_payoff_eq_zero (F : LineageFeedback) (δ : ℝ)
    {z : ℝ × ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    IsInteriorEquilibrium F δ z ↔ payoffP F δ z = 0 ∧ payoffW F δ z = 0 := by
  rw [isInteriorEquilibrium_iff]
  constructor
  · rintro ⟨_, _, h0⟩
    rw [payoffP_apply, payoffW_apply, h0]
    simp
  · rintro ⟨hp, hw⟩
    refine ⟨hz₁, hz₂, Prod.ext ?_ ?_⟩
    · rw [← payoffP_mul_fst F δ hz₁.ne', hp, zero_mul, Prod.fst_zero]
    · rw [← payoffW_mul_snd F δ hz₂.ne', hw, zero_mul, Prod.snd_zero]

/-- On an interior state `z ∈ (0, ∞)²`, payoff equalization `F_P = F_W` is equivalent to vanishing
of the two-strategy replicator right-hand side `s * (1 - s) * (F_P - F_W)`. -/
theorem payoff_eq_iff_replicator_zero (F : LineageFeedback) (δ : ℝ)
    {z : ℝ × ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    payoffP F δ z = payoffW F δ z ↔
      stemFrequency z * (1 - stemFrequency z) * (payoffP F δ z - payoffW F δ z) = 0 := by
  have hs := stemFrequency_mem_Ioo hz₁ hz₂
  have hfac_ne : stemFrequency z * (1 - stemFrequency z) ≠ 0 :=
    (mul_pos hs.1 (sub_pos.mpr hs.2)).ne'
  rw [mul_eq_zero, or_iff_right hfac_ne, sub_eq_zero]

/-- Along any differentiable trajectory of `reducedField` through an interior point, `s` has zero
derivative at `t` if and only if `payoffP F δ (z t) = payoffW F δ (z t)`. -/
theorem hasDerivAt_stemFrequency_zero_iff (F : LineageFeedback) (δ : ℝ)
    {z : ℝ → ℝ × ℝ} {t : ℝ}
    (hz : HasDerivAt z (reducedField F δ (z t)) t)
    (hz₁ : 0 < (z t).1) (hz₂ : 0 < (z t).2) :
    HasDerivAt (fun r ↦ stemFrequency (z r)) 0 t ↔
      payoffP F δ (z t) = payoffW F δ (z t) := by
  have hrep := hasDerivAt_stemFrequency hz hz₁ hz₂
  constructor
  · intro h0
    rw [payoff_eq_iff_replicator_zero F δ hz₁ hz₂]
    exact hrep.unique h0
  · intro heq
    have hrhs :
        stemFrequency (z t) * (1 - stemFrequency (z t)) *
          (payoffP F δ (z t) - payoffW F δ (z t)) = 0 :=
      (payoff_eq_iff_replicator_zero F δ hz₁ hz₂).mp heq
    rw [hrhs] at hrep
    exact hrep

/-- Payoff equalization `F_P = F_W` at a nonzero state `(P̄, W̄)` characterizes proportionality of
`reducedField F δ z` to `z` with common per-capita rate `c = F_P = F_W`. -/
theorem payoff_eq_iff_exists_proportional (F : LineageFeedback) (δ : ℝ)
    {z : ℝ × ℝ} (hz₁ : z.1 ≠ 0) (hz₂ : z.2 ≠ 0) :
    payoffP F δ z = payoffW F δ z ↔
      ∃ c : ℝ, (reducedField F δ z).1 = c * z.1 ∧ (reducedField F δ z).2 = c * z.2 := by
  constructor
  · intro heq
    refine ⟨payoffP F δ z, ?_, ?_⟩
    · exact (payoffP_mul_fst F δ hz₁).symm
    · rw [heq]
      exact (payoffW_mul_snd F δ hz₂).symm
  · rintro ⟨c, h1, h2⟩
    rw [payoffP_apply, payoffW_apply, h1, h2, mul_div_cancel_right₀ _ hz₁,
      mul_div_cancel_right₀ _ hz₂]

/-- Equilibrium strictly adds `c = 0` to the proportionality condition characterizing `F_P = F_W`
on `(0, ∞)²`. -/
theorem isInteriorEquilibrium_iff_proportional_zero (F : LineageFeedback) (δ : ℝ)
    {z : ℝ × ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    IsInteriorEquilibrium F δ z ↔
      ∃ c : ℝ, (reducedField F δ z).1 = c * z.1 ∧ (reducedField F δ z).2 = c * z.2 ∧ c = 0 := by
  rw [isInteriorEquilibrium_iff]
  constructor
  · rintro ⟨_, _, h0⟩
    refine ⟨0, ?_, ?_, rfl⟩
    · rw [h0, Prod.fst_zero, zero_mul]
    · rw [h0, Prod.snd_zero, zero_mul]
  · rintro ⟨c, h1, h2, rfl⟩
    refine ⟨hz₁, hz₂, Prod.ext ?_ ?_⟩
    · simpa using h1
    · simpa using h2

/-! ### Equalization and Ratio Laws -/

/-- Equalization law predicate `(p₂(W̄) - p₁(W̄)) * δ = λ_R(P̄)` relating net differentiation gap to
dedifferentiation flux at homeostasis. -/
def SatisfiesEqualizationLaw (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) : Prop :=
  (F.p₂ z.2 - F.p₁ z.2) * δ = F.«λR» z.1

/-- Definitional unfolding of `SatisfiesEqualizationLaw`. -/
theorem satisfiesEqualizationLaw_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    SatisfiesEqualizationLaw F δ z ↔ (F.p₂ z.2 - F.p₁ z.2) * δ = F.«λR» z.1 :=
  Iff.rfl

/-- Characterization of `SatisfiesEqualizationLaw`. -/
@[simp, grind =]
theorem satisfiesEqualizationLaw_iff (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    SatisfiesEqualizationLaw F δ z ↔ (F.p₂ z.2 - F.p₁ z.2) * δ = F.«λR» z.1 :=
  Iff.rfl

/-- Expressing `SatisfiesEqualizationLaw` via `LineageFeedback.diffGap`. -/
theorem satisfiesEqualizationLaw_iff_diffGap (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    SatisfiesEqualizationLaw F δ z ↔ F.diffGap z.2 * δ = F.«λR» z.1 := by
  rw [satisfiesEqualizationLaw_iff, LineageFeedback.diffGap_apply]

/-- Ratio law predicate `P̄ / W̄ = δ / λ_P(W̄)` relating the steady-state compartment ratio to TD
mortality and stem division rate. -/
def SatisfiesRatioLaw (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) : Prop :=
  z.1 / z.2 = δ / F.«λP» z.2

/-- Definitional unfolding of `SatisfiesRatioLaw`. -/
theorem satisfiesRatioLaw_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    SatisfiesRatioLaw F δ z ↔ z.1 / z.2 = δ / F.«λP» z.2 :=
  Iff.rfl

/-- Characterization of `SatisfiesRatioLaw`. -/
@[simp, grind =]
theorem satisfiesRatioLaw_iff (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    SatisfiesRatioLaw F δ z ↔ z.1 / z.2 = δ / F.«λP» z.2 :=
  Iff.rfl

/-- For `δ > 0`, an interior state `(P̄, W̄) ∈ (0, ∞)²` is an equilibrium of `reducedField F δ`
if and only if both the Equalization law and the Ratio law hold. -/
theorem isInteriorEquilibrium_iff_equalization_ratio_laws (F : LineageFeedback) (δ : ℝ)
    {z : ℝ × ℝ} (hδ : 0 < δ) (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    IsInteriorEquilibrium F δ z ↔
      (F.p₂ z.2 - F.p₁ z.2) * δ = F.«λR» z.1 ∧ z.1 / z.2 = δ / F.«λP» z.2 := by
  rw [isInteriorEquilibrium_iff]
  constructor
  · rintro ⟨_, _, h0⟩
    have h1 : (reducedField F δ z).1 = 0 := by rw [h0, Prod.fst_zero]
    have h2 : (reducedField F δ z).2 = 0 := by rw [h0, Prod.snd_zero]
    rw [reducedField_fst] at h1
    rw [reducedField_snd] at h2
    have hbal : F.«λP» z.2 * z.1 = δ * z.2 := by linarith
    have hlP_ne : F.«λP» z.2 ≠ 0 := by
      intro hlam
      rw [hlam, zero_mul] at hbal
      exact (mul_pos hδ hz₂).ne' hbal.symm
    have hrat : z.1 / z.2 = δ / F.«λP» z.2 := by
      rw [div_eq_div_iff hz₂.ne' hlP_ne]
      linarith
    have heq_mul : (F.p₂ z.2 - F.p₁ z.2) * δ * z.2 = F.«λR» z.1 * z.2 := by
      calc (F.p₂ z.2 - F.p₁ z.2) * δ * z.2
          = (F.p₂ z.2 - F.p₁ z.2) * (δ * z.2) := by ring
        _ = (F.p₂ z.2 - F.p₁ z.2) * (F.«λP» z.2 * z.1) := by rw [← hbal]
        _ = -(F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 * z.1 := by ring
        _ = F.«λR» z.1 * z.2 := by linarith
    exact ⟨mul_right_cancel₀ hz₂.ne' heq_mul, hrat⟩
  · rintro ⟨heq, hrat⟩
    have hdiv_pos : 0 < z.1 / z.2 := div_pos hz₁ hz₂
    have hlP_ne : F.«λP» z.2 ≠ 0 := by
      intro hlam
      rw [hlam, div_zero] at hrat
      linarith
    have hbal : F.«λP» z.2 * z.1 = δ * z.2 := by
      rw [div_eq_div_iff hz₂.ne' hlP_ne] at hrat
      linarith
    refine ⟨hz₁, hz₂, Prod.ext ?_ ?_⟩
    · rw [reducedField_fst, Prod.fst_zero]
      calc (F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 * z.1 + F.«λR» z.1 * z.2
          = -(F.p₂ z.2 - F.p₁ z.2) * (F.«λP» z.2 * z.1) + F.«λR» z.1 * z.2 := by ring
        _ = -(F.p₂ z.2 - F.p₁ z.2) * (δ * z.2) + ((F.p₂ z.2 - F.p₁ z.2) * δ) * z.2 := by
            rw [hbal, heq]
        _ = 0 := by ring
    · rw [reducedField_snd, Prod.snd_zero]
      calc (1 - F.p₁ z.2 + F.p₂ z.2) * F.«λP» z.2 * z.1 - (δ + F.«λR» z.1) * z.2
          = F.«λP» z.2 * z.1 + (F.p₂ z.2 - F.p₁ z.2) * (F.«λP» z.2 * z.1) -
              δ * z.2 - F.«λR» z.1 * z.2 := by ring
        _ = δ * z.2 + (F.p₂ z.2 - F.p₁ z.2) * (δ * z.2) -
              δ * z.2 - ((F.p₂ z.2 - F.p₁ z.2) * δ) * z.2 := by
            rw [hbal, heq]
        _ = 0 := by ring

/-- Predicate form of `isInteriorEquilibrium_iff_equalization_ratio_laws`. -/
theorem isInteriorEquilibrium_iff_satisfiesLaws (F : LineageFeedback) (δ : ℝ)
    {z : ℝ × ℝ} (hδ : 0 < δ) (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    IsInteriorEquilibrium F δ z ↔
      SatisfiesEqualizationLaw F δ z ∧ SatisfiesRatioLaw F δ z := by
  rw [satisfiesEqualizationLaw_iff, satisfiesRatioLaw_iff]
  exact isInteriorEquilibrium_iff_equalization_ratio_laws F δ hδ hz₁ hz₂

/-- At any interior equilibrium, the per-capita payoffs equalize to zero and the replicator
right-hand side vanishes. -/
theorem payoff_eq_and_replicator_zero_of_isInteriorEquilibrium
    {F : LineageFeedback} {δ : ℝ} {z : ℝ × ℝ}
    (hz : IsInteriorEquilibrium F δ z) :
    payoffP F δ z = payoffW F δ z ∧
      payoffP F δ z = 0 ∧
      stemFrequency z * (1 - stemFrequency z) * (payoffP F δ z - payoffW F δ z) = 0 := by
  have hpos := (isInteriorEquilibrium_iff F δ z).mp hz
  have hzero := (isInteriorEquilibrium_iff_payoff_eq_zero F δ hpos.1 hpos.2.1).mp hz
  have heq : payoffP F δ z = payoffW F δ z := by rw [hzero.1, hzero.2]
  have hrep := (payoff_eq_iff_replicator_zero F δ hpos.1 hpos.2.1).mp heq
  exact ⟨heq, hzero.1, hrep⟩

/-- Whenever `δ > 0` and an interior state `(P̄, W̄) ∈ (0, ∞)²` satisfies the Equalization and
Ratio laws, payoffs equalize (`F_P = F_W = 0`) and the replicator right-hand side vanishes. -/
theorem payoff_eq_and_replicator_zero_of_laws (F : LineageFeedback) (δ : ℝ)
    {z : ℝ × ℝ} (hδ : 0 < δ) (hz₁ : 0 < z.1) (hz₂ : 0 < z.2)
    (heq : SatisfiesEqualizationLaw F δ z) (hrat : SatisfiesRatioLaw F δ z) :
    payoffP F δ z = payoffW F δ z ∧
      payoffP F δ z = 0 ∧
      stemFrequency z * (1 - stemFrequency z) * (payoffP F δ z - payoffW F δ z) = 0 :=
  payoff_eq_and_replicator_zero_of_isInteriorEquilibrium
    ((isInteriorEquilibrium_iff_satisfiesLaws F δ hδ hz₁ hz₂).mpr ⟨heq, hrat⟩)

/-- A point `(ratioCurve F δ w, w)` on the Ratio law curve with `δ > 0`, `λ_P(w) > 0`, and `w > 0`
is an interior equilibrium if and only if the 1D reduction residual `slopeReductionR F δ w`
vanishes. -/
theorem isInteriorEquilibrium_iff_ratioCurve_slopeReductionR (F : LineageFeedback)
    {δ w : ℝ} (hδ : 0 < δ) (hlP : 0 < F.«λP» w) (hw : 0 < w) :
    IsInteriorEquilibrium F δ (ratioCurve F δ w, w) ↔ slopeReductionR F δ w = 0 := by
  have hp_pos : 0 < ratioCurve F δ w := by
    rw [ratioCurve_apply]
    exact div_pos (mul_pos hδ hw) hlP
  rw [isInteriorEquilibrium_iff_equalization_ratio_laws F δ hδ hp_pos hw]
  have hrat : ratioCurve F δ w / w = δ / F.«λP» w := by
    rw [ratioCurve_apply]
    field_simp [hw.ne', hlP.ne']
  rw [and_iff_left hrat, slopeReductionR_apply, LineageFeedback.diffGap_apply, sub_eq_zero]
  constructor
  · intro heq
    linarith
  · intro hsr
    linarith

/-- Reduction of interior equilibria to `ratioCurve` and `slopeReductionR` for any `z` with
`0 < z.2` when `0 < δ`. -/
theorem isInteriorEquilibrium_iff_eq_ratioCurve_and_slopeReductionR (F : LineageFeedback)
    {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ} (hz₂ : 0 < z.2) :
    IsInteriorEquilibrium F δ z ↔
      0 < F.«λP» z.2 ∧ z.1 = ratioCurve F δ z.2 ∧ slopeReductionR F δ z.2 = 0 := by
  constructor
  · intro hz
    have hz₁ : 0 < z.1 := ((isInteriorEquilibrium_iff F δ z).mp hz).1
    obtain ⟨_, hrat⟩ :=
      (isInteriorEquilibrium_iff_equalization_ratio_laws F δ hδ hz₁ hz₂).mp hz
    have hlP : 0 < F.«λP» z.2 := by
      have hdiv_pos : 0 < δ / F.«λP» z.2 := hrat ▸ div_pos hz₁ hz₂
      by_contra hle
      have hle' : F.«λP» z.2 ≤ 0 := le_of_not_gt hle
      have hdiv_nonpos : δ / F.«λP» z.2 ≤ 0 := div_nonpos_of_nonneg_of_nonpos hδ.le hle'
      linarith
    have hp : z.1 = ratioCurve F δ z.2 := by
      rw [div_eq_iff hz₂.ne'] at hrat
      rw [ratioCurve_apply, hrat]
      ring
    have hz_pair : (ratioCurve F δ z.2, z.2) = z := Prod.ext hp.symm rfl
    have hsr : slopeReductionR F δ z.2 = 0 :=
      (isInteriorEquilibrium_iff_ratioCurve_slopeReductionR F hδ hlP hz₂).mp
        (hz_pair.symm ▸ hz)
    exact ⟨hlP, hp, hsr⟩
  · rintro ⟨hlP, hp, hsr⟩
    have hz_pair : z = (ratioCurve F δ z.2, z.2) := Prod.ext hp rfl
    rw [hz_pair]
    exact (isInteriorEquilibrium_iff_ratioCurve_slopeReductionR F hδ hlP hz₂).mpr hsr

/-! ### Nontrivial Sanity Checks on Paper and Admissible Hill Families -/

private lemma refDelta_eq : refDelta = 1 / 2 := rfl

private lemma ref_p₁_eq : refHillCoeffs.toFeedback.p₁ = hillMap (1 / 5) (1 / 2) 2 := rfl
private lemma ref_p₂_eq : refHillCoeffs.toFeedback.p₂ = hillMap (2 / 5) (1 / 2) 2 := rfl
private lemma ref_lP_eq : refHillCoeffs.toFeedback.«λP» = hillMap 1 (1 / 2) 2 := rfl
private lemma ref_lR_eq : refHillCoeffs.toFeedback.«λR» = hillMap (3 / 10) (1 / 2) 2 := rfl

private lemma cryptDelta_eq : cryptDelta = 1 / 4 := rfl

private lemma crypt_p₁_eq :
    cryptHillCoeffs.toFeedback.p₁ = hillMap (76603 / 1000000) (4260 / 1000000) 2 := rfl
private lemma crypt_p₂_eq :
    cryptHillCoeffs.toFeedback.p₂ = hillMap (222652 / 1000000) (4260 / 1000000) 2 := rfl
private lemma crypt_lP_eq :
    cryptHillCoeffs.toFeedback.«λP» = hillMap (5884502 / 1000000) (1549 / 1000000) 2 := rfl
private lemma crypt_lR_eq :
    cryptHillCoeffs.toFeedback.«λR» = hillMap (39233 / 1000000) (89821 / 1000000) 2 := rfl

/-- Exact stem frequency `1/2` at `(2, 2)`. -/
theorem stemFrequency_two_two : stemFrequency (2, 2) = 1 / 2 := by
  rw [stemFrequency_apply]
  norm_num

/-- Nonzero stem per-capita payoff `F_P(2, 2) = 1/10` on the reference Hill model. -/
theorem payoffP_ref_two_two :
    payoffP refHillCoeffs.toFeedback refDelta (2, 2) = 1 / 10 := by
  rw [payoffP_eq _ _ (by norm_num), ref_p₁_eq, ref_p₂_eq, ref_lP_eq, ref_lR_eq,
    hillMap_def, hillMap_def, hillMap_def, hillMap_def]
  norm_num

/-- Nonzero TD per-capita payoff `F_W(2, 2) = -1/10` on the reference Hill model. -/
theorem payoffW_ref_two_two :
    payoffW refHillCoeffs.toFeedback refDelta (2, 2) = -(1 / 10) := by
  rw [payoffW_eq _ _ (by norm_num), ref_p₁_eq, ref_p₂_eq, ref_lP_eq, ref_lR_eq, refDelta_eq,
    hillMap_def, hillMap_def, hillMap_def, hillMap_def]
  norm_num

/-- On the reference Hill model, `(2, 2)` satisfies the Ratio law while lying off equilibrium. -/
theorem satisfiesRatioLaw_ref_two_two :
    SatisfiesRatioLaw refHillCoeffs.toFeedback refDelta (2, 2) := by
  rw [satisfiesRatioLaw_iff, ref_lP_eq, refDelta_eq, hillMap_def]
  norm_num

/-- On the reference Hill model, `(2, 2)` fails the Equalization law and is not an interior
equilibrium. -/
theorem not_satisfiesEqualizationLaw_ref_two_two :
    ¬ SatisfiesEqualizationLaw refHillCoeffs.toFeedback refDelta (2, 2) ∧
      ¬ IsInteriorEquilibrium refHillCoeffs.toFeedback refDelta (2, 2) := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesEqualizationLaw_iff, ref_p₁_eq, ref_p₂_eq, ref_lR_eq, refDelta_eq,
      hillMap_def, hillMap_def, hillMap_def]
    norm_num
  · intro heq
    have h0 := (isInteriorEquilibrium_iff_payoff_eq_zero _ _ (by norm_num) (by norm_num)).mp heq
    linarith [payoffP_ref_two_two, h0.1]

/-- Strictly negative stem per-capita payoff at `(1, 1)` on the calibrated crypt Hill model. -/
theorem payoffP_crypt_one_one :
    payoffP cryptHillCoeffs.toFeedback cryptDelta (1, 1) < 0 := by
  rw [payoffP_eq _ _ (by norm_num), crypt_p₁_eq, crypt_p₂_eq, crypt_lP_eq, crypt_lR_eq,
    hillMap_def, hillMap_def, hillMap_def, hillMap_def]
  norm_num

/-- Strictly positive TD per-capita payoff at `(1, 1)` on the calibrated crypt Hill model. -/
theorem payoffW_crypt_one_one :
    0 < payoffW cryptHillCoeffs.toFeedback cryptDelta (1, 1) := by
  rw [payoffW_eq _ _ (by norm_num), crypt_p₁_eq, crypt_p₂_eq, crypt_lP_eq, crypt_lR_eq,
    cryptDelta_eq, hillMap_def, hillMap_def, hillMap_def, hillMap_def]
  norm_num

/-- Admissible Hill parameter set witnessing an exact rational interior equilibrium at `(2, 1)`
with `δ = 1`. -/
noncomputable def eqLawCoeffs : HillCoeffs where
  pHat₁ := 1 / 5
  pHat₂ := 3 / 5
  «λHatP» := 1
  «λHatR» := 1
  k₁ := 1
  k₂ := 1
  k₃ := 1
  k₄ := 1
  m₁ := 2
  m₂ := 2
  m₃ := 2
  m₄ := 2

/-- Admissibility of `eqLawCoeffs`. -/
instance instIsAdmissibleHillEqLawCoeffs : IsAdmissibleHill eqLawCoeffs where
  pHat₁_nonneg := by dsimp [eqLawCoeffs]; norm_num
  pHat₂_nonneg := by dsimp [eqLawCoeffs]; norm_num
  pHat₁_add_pHat₂_le_one := by dsimp [eqLawCoeffs]; norm_num
  «λHatP_nonneg» := by dsimp [eqLawCoeffs]; norm_num
  «λHatR_nonneg» := by dsimp [eqLawCoeffs]; norm_num
  k₁_pos := by dsimp [eqLawCoeffs]; norm_num
  k₂_pos := by dsimp [eqLawCoeffs]; norm_num
  k₃_pos := by dsimp [eqLawCoeffs]; norm_num
  k₄_pos := by dsimp [eqLawCoeffs]; norm_num
  one_le_m₁ := by dsimp [eqLawCoeffs]; norm_num
  one_le_m₂ := by dsimp [eqLawCoeffs]; norm_num
  one_le_m₃ := by dsimp [eqLawCoeffs]; norm_num
  one_le_m₄ := by dsimp [eqLawCoeffs]; norm_num

/-- Verification that `(2, 1)` satisfies the Equalization and Ratio laws and is an interior
equilibrium for `eqLawCoeffs.toFeedback` with `δ = 1`. -/
theorem eqLawCoeffs_isInteriorEquilibrium :
    SatisfiesEqualizationLaw eqLawCoeffs.toFeedback 1 (2, 1) ∧
      SatisfiesRatioLaw eqLawCoeffs.toFeedback 1 (2, 1) ∧
      IsInteriorEquilibrium eqLawCoeffs.toFeedback 1 (2, 1) := by
  have heq : SatisfiesEqualizationLaw eqLawCoeffs.toFeedback 1 (2, 1) := by
    rw [satisfiesEqualizationLaw_iff, HillCoeffs.toFeedback_p₁, HillCoeffs.toFeedback_p₂,
      HillCoeffs.«toFeedback_λR», hillMap_def, hillMap_def, hillMap_def]
    dsimp [eqLawCoeffs]
    norm_num
  have hrat : SatisfiesRatioLaw eqLawCoeffs.toFeedback 1 (2, 1) := by
    rw [satisfiesRatioLaw_iff, HillCoeffs.«toFeedback_λP», hillMap_def]
    dsimp [eqLawCoeffs]
    norm_num
  have hieq : IsInteriorEquilibrium eqLawCoeffs.toFeedback 1 (2, 1) :=
    (isInteriorEquilibrium_iff_satisfiesLaws eqLawCoeffs.toFeedback 1
      one_pos (by norm_num) (by norm_num)).mpr ⟨heq, hrat⟩
  exact ⟨heq, hrat, hieq⟩

/-- Admissible Hill parameter set witnessing strict non-equivalence of `payoffP = payoffW` and
`IsInteriorEquilibrium` (`F_P = F_W = 3/5 ≠ 0` at `(4, 1)` with `δ = 1`). -/
noncomputable def propPayoffCoeffs : HillCoeffs where
  pHat₁ := 1
  pHat₂ := 0
  «λHatP» := 2
  «λHatR» := 34 / 5
  k₁ := 1
  k₂ := 1
  k₃ := 1
  k₄ := 1
  m₁ := 2
  m₂ := 2
  m₃ := 2
  m₄ := 2

/-- Admissibility of `propPayoffCoeffs`. -/
instance instIsAdmissibleHillPropPayoffCoeffs : IsAdmissibleHill propPayoffCoeffs where
  pHat₁_nonneg := by dsimp [propPayoffCoeffs]; norm_num
  pHat₂_nonneg := by dsimp [propPayoffCoeffs]; norm_num
  pHat₁_add_pHat₂_le_one := by dsimp [propPayoffCoeffs]; norm_num
  «λHatP_nonneg» := by dsimp [propPayoffCoeffs]; norm_num
  «λHatR_nonneg» := by dsimp [propPayoffCoeffs]; norm_num
  k₁_pos := by dsimp [propPayoffCoeffs]; norm_num
  k₂_pos := by dsimp [propPayoffCoeffs]; norm_num
  k₃_pos := by dsimp [propPayoffCoeffs]; norm_num
  k₄_pos := by dsimp [propPayoffCoeffs]; norm_num
  one_le_m₁ := by dsimp [propPayoffCoeffs]; norm_num
  one_le_m₂ := by dsimp [propPayoffCoeffs]; norm_num
  one_le_m₃ := by dsimp [propPayoffCoeffs]; norm_num
  one_le_m₄ := by dsimp [propPayoffCoeffs]; norm_num

/-- At `(4, 1)` with `δ = 1`, `propPayoffCoeffs.toFeedback` equalizes `payoffP` and `payoffW`
at `3/5 ≠ 0`, so the replicator RHS vanishes without being an equilibrium. -/
theorem propPayoffCoeffs_equal_nonzero_payoffs :
    payoffP propPayoffCoeffs.toFeedback 1 (4, 1) = 3 / 5 ∧
      payoffW propPayoffCoeffs.toFeedback 1 (4, 1) = 3 / 5 ∧
      ¬ IsInteriorEquilibrium propPayoffCoeffs.toFeedback 1 (4, 1) := by
  have hp : payoffP propPayoffCoeffs.toFeedback 1 (4, 1) = 3 / 5 := by
    rw [payoffP_eq _ _ (by norm_num), HillCoeffs.toFeedback_p₁, HillCoeffs.toFeedback_p₂,
      HillCoeffs.«toFeedback_λP», HillCoeffs.«toFeedback_λR»,
      hillMap_def, hillMap_def, hillMap_def, hillMap_def]
    dsimp [propPayoffCoeffs]
    norm_num
  have hw : payoffW propPayoffCoeffs.toFeedback 1 (4, 1) = 3 / 5 := by
    rw [payoffW_eq _ _ (by norm_num), HillCoeffs.toFeedback_p₁, HillCoeffs.toFeedback_p₂,
      HillCoeffs.«toFeedback_λP», HillCoeffs.«toFeedback_λR»,
      hillMap_def, hillMap_def, hillMap_def, hillMap_def]
    dsimp [propPayoffCoeffs]
    norm_num
  refine ⟨hp, hw, ?_⟩
  intro heq
  have h0 := (isInteriorEquilibrium_iff_payoff_eq_zero _ _ (by norm_num) (by norm_num)).mp heq
  linarith [hp, h0.1]

attribute [nolint defsWithUnderscore]
  payoffP payoffW stemFrequency SatisfiesEqualizationLaw SatisfiesRatioLaw
  eqLawCoeffs propPayoffCoeffs

end Papers.arxiv_2603_12713
