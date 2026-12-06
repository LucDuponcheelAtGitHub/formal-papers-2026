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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Feedback Maps, Hill Families, and Reduced Two-Compartment Vector Field

Formalization of the feedback maps, standing regularity/probability hypotheses, Hill-type
regulation families, concrete parameterizations, and reduced two-compartment ODE vector field for
stem cell homeostasis (`arXiv:2603.12713`), inside `namespace Papers.arxiv_2603_12713`.

## Main declarations

* `LineageFeedback`: bundle of feedback maps `(p₁, p₂, λP, λR)` with asymmetric division
  probability `p₃`, differentiation gap `diffGap`, and open-loop renewal bias `renewalBias`.
* `IsStandingFeedback`: standing boundedness, probability, and Lipschitz assumptions on `[0, ∞)`,
  with derived bounds, Lipschitz constant for `p₃`, continuity, and positivity under strict
  antitonicity.
* `hillMap`, `HillCoeffs`, `IsAdmissibleHill`, `HillCoeffs.toFeedback`: Hill-type decreasing
  feedback maps, exact derivatives on `(0, ∞)` and `[0, ∞)` at `0`, `C^∞` regularity on `(0, ∞)`,
  uniform MVT Lipschitz bound `|a| * k * m` on `[0, ∞)`, and canonical `IsStandingFeedback`
  instance.
* `refHillCoeffs`, `refDelta`, `cryptHillCoeffs`, `cryptDelta`: concrete reference and murine
  intestinal crypt parameterizations with `IsAdmissibleHill` instances.
* `reducedField`, `IsInteriorEquilibrium`, `ratioCurve`, `slopeReductionR`: reduced planar
  total-mass vector field, interior equilibria, ratio curve, and 1D equilibrium reduction.

## Source correspondence

* `subsec:feedback_assumptions` (`eq:Hill_maps`, `ass:basic`, `H1`): `LineageFeedback`,
  `IsStandingFeedback`, `hillMap`, `HillCoeffs`, `IsAdmissibleHill`, `HillCoeffs.toFeedback`,
  `HillCoeffs.instIsStandingFeedback`.
* `app:notation_bounds` (`app:eq:bounds`, `app:eq:Lipschitz_constants`):
  `IsStandingFeedback.p₃_nonneg`, `IsStandingFeedback.p₃_le_one`, `IsStandingFeedback.lip_p₃`,
  `lipschitzOnWith_Ici_hillMap`.
* `subsec:closure_uniform_delta` (`eq:reduced_balance`), `subsec:threshold_origin`,
  `subsec:uniqueness_1d` (`eq:P_of_W`, `eq:r_def`): `LineageFeedback.diffGap`,
  `LineageFeedback.renewalBias`, `reducedField`, `IsInteriorEquilibrium`, `ratioCurve`,
  `slopeReductionR`.
* `tab:params`: `refHillCoeffs`, `refDelta`.
* `sec:case_study` (`subsec:crypt_mapping`, `subsec:crypt_calibration`): `cryptHillCoeffs`,
  `cryptDelta`.
-/

public section

namespace Papers.arxiv_2603_12713

open scoped NNReal

/-! ### Lineage Feedback Maps and Standing Assumptions -/

/-- Bundle of lineage-regulation feedback maps `(p₁, p₂, λ_P, λ_R)` depending on compartment
total masses. -/
@[ext]
structure LineageFeedback where
  /-- Probability `p₁(W̄)` that a stem division produces two stem daughters. -/
  p₁ : ℝ → ℝ
  /-- Probability `p₂(W̄)` that a stem division produces two terminally differentiated daughters. -/
  p₂ : ℝ → ℝ
  /-- Feedback-regulated stem-cell division rate `λ_P(W̄)`. -/
  «λP» : ℝ → ℝ
  /-- Feedback-regulated dedifferentiation rate `λ_R(P̄)` from TD to stem cells. -/
  «λR» : ℝ → ℝ

namespace LineageFeedback

/-- Asymmetric stem division probability `p₃(W̄) = 1 - p₁(W̄) - p₂(W̄)`. -/
@[expose]
noncomputable def p₃ (F : LineageFeedback) (w : ℝ) : ℝ :=
  1 - F.p₁ w - F.p₂ w

/-- Definitional unfolding of `LineageFeedback.p₃`. -/
theorem p₃_def (F : LineageFeedback) (w : ℝ) : F.p₃ w = 1 - F.p₁ w - F.p₂ w :=
  rfl

/-- Evaluation lemma for `LineageFeedback.p₃`. -/
@[simp, grind =]
theorem p₃_apply (F : LineageFeedback) (w : ℝ) : F.p₃ w = 1 - F.p₁ w - F.p₂ w :=
  rfl

/-- Differentiation gap `Δ(W̄) = p₂(W̄) - p₁(W̄)`. -/
@[expose]
noncomputable def diffGap (F : LineageFeedback) (w : ℝ) : ℝ :=
  F.p₂ w - F.p₁ w

/-- Definitional unfolding of `LineageFeedback.diffGap`. -/
theorem diffGap_def (F : LineageFeedback) (w : ℝ) : F.diffGap w = F.p₂ w - F.p₁ w :=
  rfl

/-- Evaluation lemma for `LineageFeedback.diffGap`. -/
@[simp, grind =]
theorem diffGap_apply (F : LineageFeedback) (w : ℝ) : F.diffGap w = F.p₂ w - F.p₁ w :=
  rfl

/-- Open-loop renewal bias `Δp = p₁(0) - p₂(0)`. -/
@[expose]
noncomputable def renewalBias (F : LineageFeedback) : ℝ :=
  F.p₁ 0 - F.p₂ 0

/-- Definitional unfolding of `LineageFeedback.renewalBias`. -/
theorem renewalBias_def (F : LineageFeedback) : F.renewalBias = F.p₁ 0 - F.p₂ 0 :=
  rfl

/-- Total division fate probabilities sum identically to `1`. -/
theorem p₁_add_p₂_add_p₃ (F : LineageFeedback) (w : ℝ) :
    F.p₁ w + F.p₂ w + F.p₃ w = 1 := by
  simp only [p₃_apply]
  ring

/-- At `W̄ = 0`, the differentiation gap equals the negated open-loop renewal bias. -/
theorem diffGap_zero (F : LineageFeedback) : F.diffGap 0 = -F.renewalBias := by
  simp only [diffGap_apply, renewalBias_def]
  ring

/-- A nonnegative map `λ_P` that is strictly decreasing on `[0, ∞)` is strictly positive on
`[0, ∞)`. -/
theorem «λP_pos_of_strictAntiOn» (F : LineageFeedback)
    (hanti : StrictAntiOn F.«λP» (Set.Ici 0)) (hnn : ∀ w ≥ 0, 0 ≤ F.«λP» w) :
    ∀ w ≥ 0, 0 < F.«λP» w := by
  intro w hw
  have h1 : w + 1 ∈ Set.Ici (0 : ℝ) := by dsimp [Set.Ici]; linarith
  have hlt : F.«λP» (w + 1) < F.«λP» w := hanti hw h1 (by linarith)
  exact lt_of_le_of_lt (hnn (w + 1) (by linarith)) hlt

/-- A nonnegative dedifferentiation rate map `λ_R` that is strictly decreasing on `[0, ∞)` is
strictly positive on `[0, ∞)`. -/
theorem «λR_pos_of_strictAntiOn» (F : LineageFeedback)
    (hanti : StrictAntiOn F.«λR» (Set.Ici 0)) (hnn : ∀ p ≥ 0, 0 ≤ F.«λR» p) :
    ∀ p ≥ 0, 0 < F.«λR» p := by
  intro p hp
  have h1 : p + 1 ∈ Set.Ici (0 : ℝ) := by dsimp [Set.Ici]; linarith
  have hlt : F.«λR» (p + 1) < F.«λR» p := hanti hp h1 (by linarith)
  exact lt_of_le_of_lt (hnn (p + 1) (by linarith)) hlt

end LineageFeedback

/-- Standing probability, nonnegativity, upper boundedness, and global Lipschitz assumptions on
`[0, ∞)` for a `LineageFeedback` family. -/
class IsStandingFeedback (F : LineageFeedback) : Prop where
  /-- Nonnegativity of `p₁` on `[0, ∞)`. -/
  p₁_nonneg : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ F.p₁ w
  /-- Nonnegativity of `p₂` on `[0, ∞)`. -/
  p₂_nonneg : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ F.p₂ w
  /-- Sub-stochastic constraint `p₁(W̄) + p₂(W̄) ≤ 1` on `[0, ∞)`. -/
  p₁_add_p₂_le_one : ∀ w ∈ Set.Ici (0 : ℝ), F.p₁ w + F.p₂ w ≤ 1
  /-- Nonnegativity of the stem division rate `λ_P` on `[0, ∞)`. -/
  «λP_nonneg» : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ F.«λP» w
  /-- Nonnegativity of the dedifferentiation rate `λ_R` on `[0, ∞)`. -/
  «λR_nonneg» : ∀ p ∈ Set.Ici (0 : ℝ), 0 ≤ F.«λR» p
  /-- Uniform upper bound for `λ_P` on `[0, ∞)`. -/
  «bdd_λP» : ∃ M_P : ℝ, ∀ w ∈ Set.Ici (0 : ℝ), F.«λP» w ≤ M_P
  /-- Uniform upper bound for `λ_R` on `[0, ∞)`. -/
  «bdd_λR» : ∃ M_R : ℝ, ∀ p ∈ Set.Ici (0 : ℝ), F.«λR» p ≤ M_R
  /-- Global Lipschitz continuity of `p₁` on `[0, ∞)`. -/
  lip_p₁ : ∃ L₁ : ℝ≥0, LipschitzOnWith L₁ F.p₁ (Set.Ici 0)
  /-- Global Lipschitz continuity of `p₂` on `[0, ∞)`. -/
  lip_p₂ : ∃ L₂ : ℝ≥0, LipschitzOnWith L₂ F.p₂ (Set.Ici 0)
  /-- Global Lipschitz continuity of `λ_P` on `[0, ∞)`. -/
  «lip_λP» : ∃ L_P : ℝ≥0, LipschitzOnWith L_P F.«λP» (Set.Ici 0)
  /-- Global Lipschitz continuity of `λ_R` on `[0, ∞)`. -/
  «lip_λR» : ∃ L_R : ℝ≥0, LipschitzOnWith L_R F.«λR» (Set.Ici 0)

namespace IsStandingFeedback

variable {F : LineageFeedback} [IsStandingFeedback F]

/-- Nonnegativity of asymmetric division probability `p₃` on `[0, ∞)`. -/
theorem p₃_nonneg : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ F.p₃ w := by
  intro w hw
  rw [LineageFeedback.p₃_apply]
  linarith [p₁_add_p₂_le_one (F := F) w hw]

/-- Upper bound `p₃(W̄) ≤ 1` on `[0, ∞)`. -/
theorem p₃_le_one : ∀ w ∈ Set.Ici (0 : ℝ), F.p₃ w ≤ 1 := by
  intro w hw
  rw [LineageFeedback.p₃_apply]
  linarith [p₁_nonneg (F := F) w hw, p₂_nonneg (F := F) w hw]

/-- Upper bound `p₁(W̄) ≤ 1` on `[0, ∞)`. -/
theorem p₁_le_one : ∀ w ∈ Set.Ici (0 : ℝ), F.p₁ w ≤ 1 := by
  intro w hw
  linarith [p₂_nonneg (F := F) w hw, p₁_add_p₂_le_one (F := F) w hw]

/-- Upper bound `p₂(W̄) ≤ 1` on `[0, ∞)`. -/
theorem p₂_le_one : ∀ w ∈ Set.Ici (0 : ℝ), F.p₂ w ≤ 1 := by
  intro w hw
  linarith [p₁_nonneg (F := F) w hw, p₁_add_p₂_le_one (F := F) w hw]

/-- Global Lipschitz continuity of `p₃` on `[0, ∞)`. -/
theorem lip_p₃ : ∃ L₃ : ℝ≥0, LipschitzOnWith L₃ F.p₃ (Set.Ici 0) := by
  obtain ⟨L₁, hL₁⟩ := lip_p₁ (F := F)
  obtain ⟨L₂, hL₂⟩ := lip_p₂ (F := F)
  refine ⟨L₁ + L₂, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have h1 := hL₁.dist_le_mul x hx y hy
  have h2 := hL₂.dist_le_mul x hx y hy
  simp only [LineageFeedback.p₃_apply, Real.dist_eq, NNReal.coe_add] at h1 h2 ⊢
  have heq : 1 - F.p₁ x - F.p₂ x - (1 - F.p₁ y - F.p₂ y) =
      -(F.p₁ x - F.p₁ y) - (F.p₂ x - F.p₂ y) := by ring
  rw [heq]
  calc |-(F.p₁ x - F.p₁ y) - (F.p₂ x - F.p₂ y)|
      ≤ |-(F.p₁ x - F.p₁ y)| + |F.p₂ x - F.p₂ y| := abs_sub _ _
    _ = |F.p₁ x - F.p₁ y| + |F.p₂ x - F.p₂ y| := by rw [abs_neg]
    _ ≤ (L₁ : ℝ) * |x - y| + (L₂ : ℝ) * |x - y| := add_le_add h1 h2
    _ = ((L₁ : ℝ) + (L₂ : ℝ)) * |x - y| := by ring

/-- Continuity of `p₁` on `[0, ∞)`. -/
theorem continuousOn_p₁ : ContinuousOn F.p₁ (Set.Ici 0) :=
  (lip_p₁ (F := F)).choose_spec.continuousOn

/-- Continuity of `p₂` on `[0, ∞)`. -/
theorem continuousOn_p₂ : ContinuousOn F.p₂ (Set.Ici 0) :=
  (lip_p₂ (F := F)).choose_spec.continuousOn

/-- Continuity of `p₃` on `[0, ∞)`. -/
theorem continuousOn_p₃ : ContinuousOn F.p₃ (Set.Ici 0) :=
  (lip_p₃ (F := F)).choose_spec.continuousOn

/-- Continuity of `λ_P` on `[0, ∞)`. -/
theorem «continuousOn_λP» : ContinuousOn F.«λP» (Set.Ici 0) :=
  («lip_λP» (F := F)).choose_spec.continuousOn

/-- Continuity of `λ_R` on `[0, ∞)`. -/
theorem «continuousOn_λR» : ContinuousOn F.«λR» (Set.Ici 0) :=
  («lip_λR» (F := F)).choose_spec.continuousOn

/-- Bound `|Δ(W̄)| ≤ 1` for all `W̄ ≥ 0`. -/
theorem abs_diffGap_le_one : ∀ w ∈ Set.Ici (0 : ℝ), |F.diffGap w| ≤ 1 := by
  intro w hw
  rw [LineageFeedback.diffGap_apply, abs_le]
  have hp₁0 := p₁_nonneg (F := F) w hw
  have hp₂0 := p₂_nonneg (F := F) w hw
  have hsum := p₁_add_p₂_le_one (F := F) w hw
  constructor <;> linarith

/-- Bound `|p₁(W̄) - p₂(W̄)| ≤ 1` for all `W̄ ≥ 0`. -/
theorem abs_p₁_sub_p₂_le_one : ∀ w ∈ Set.Ici (0 : ℝ), |F.p₁ w - F.p₂ w| ≤ 1 := by
  intro w hw
  rw [abs_le]
  have hp₁0 := p₁_nonneg (F := F) w hw
  have hp₂0 := p₂_nonneg (F := F) w hw
  have hsum := p₁_add_p₂_le_one (F := F) w hw
  constructor <;> linarith

end IsStandingFeedback

/-! ### Hill-Type Feedback Maps and Admissible Parameterizations -/

/-- Decreasing Hill-type feedback map `x ↦ a / (1 + (k * x) ^ m)`. -/
@[expose]
noncomputable def hillMap (a k m x : ℝ) : ℝ :=
  a / (1 + (k * x) ^ m)

/-- Definitional unfolding of `hillMap`. -/
theorem hillMap_def (a k m x : ℝ) : hillMap a k m x = a / (1 + (k * x) ^ m) :=
  rfl

/-- At `x = 0`, `hillMap a k m 0 = a` whenever `m ≠ 0`. -/
@[simp, grind =]
theorem hillMap_at_zero {a k m : ℝ} (hm : m ≠ 0) : hillMap a k m 0 = a := by
  simp [hillMap, Real.zero_rpow hm]

/-- Nonnegativity of `hillMap a k m x` for `0 ≤ a`, `0 ≤ k`, `0 ≤ x`. -/
theorem hillMap_nonneg {a k m x : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    0 ≤ hillMap a k m x := by
  unfold hillMap
  have hpow : 0 ≤ (k * x) ^ m := Real.rpow_nonneg (mul_nonneg hk hx) m
  positivity

/-- Upper bound `hillMap a k m x ≤ a` for `0 ≤ a`, `0 ≤ k`, `0 ≤ x`. -/
theorem hillMap_le {a k m x : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    hillMap a k m x ≤ a := by
  unfold hillMap
  have hpow : 0 ≤ (k * x) ^ m := Real.rpow_nonneg (mul_nonneg hk hx) m
  exact div_le_self ha (by linarith)

/-- Strict positivity of `hillMap a k m x` for `0 < a`, `0 ≤ k`, `0 ≤ x`. -/
theorem hillMap_pos {a k m x : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    0 < hillMap a k m x := by
  unfold hillMap
  have hpow : 0 ≤ (k * x) ^ m := Real.rpow_nonneg (mul_nonneg hk hx) m
  positivity

/-- Strict antitonicity of `hillMap a k m` on `[0, ∞)` when `0 < a`, `0 < k`, `0 < m`. -/
theorem hillMap_strictAntiOn {a k m : ℝ} (ha : 0 < a) (hk : 0 < k) (hm : 0 < m) :
    StrictAntiOn (hillMap a k m) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold hillMap
  have hkx : 0 ≤ k * x := mul_nonneg hk.le hx
  have hkxy : k * x < k * y := mul_lt_mul_of_pos_left hxy hk
  have hpow : (k * x) ^ m < (k * y) ^ m := Real.rpow_lt_rpow hkx hkxy hm
  have hden : 0 < 1 + (k * x) ^ m := by
    have h0 : 0 ≤ (k * x) ^ m := Real.rpow_nonneg hkx m
    linarith
  exact div_lt_div_of_pos_left ha hden (by linarith)

/-- Antitonicity of `hillMap a k m` on `[0, ∞)` when `0 ≤ a`, `0 ≤ k`, `0 ≤ m`. -/
theorem hillMap_antitoneOn {a k m : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    AntitoneOn (hillMap a k m) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold hillMap
  have hkx : 0 ≤ k * x := mul_nonneg hk hx
  have hkxy : k * x ≤ k * y := mul_le_mul_of_nonneg_left hxy hk
  have hpow : (k * x) ^ m ≤ (k * y) ^ m := Real.rpow_le_rpow hkx hkxy hm
  have hden : 0 < 1 + (k * x) ^ m := by
    have h0 : 0 ≤ (k * x) ^ m := Real.rpow_nonneg hkx m
    linarith
  exact div_le_div_of_nonneg_left ha hden (by linarith)

/-- Exact derivative of `hillMap a k m` at any `x > 0` for `k > 0`. -/
theorem hasDerivAt_hillMap {a k m x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (hillMap a k m)
      (-a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2) x := by
  have hkx : k * x ≠ 0 := mul_ne_zero hk.ne' hx.ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hrpow : HasDerivAt (fun t : ℝ ↦ (k * t) ^ m) (m * (k * x) ^ (m - 1) * k) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hkx)).comp x hlin
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + (k * t) ^ m) (m * (k * x) ^ (m - 1) * k) x := by
    simpa using hrpow.const_add 1
  have hne : 1 + (k * x) ^ m ≠ 0 := by
    have h0 : 0 ≤ (k * x) ^ m := Real.rpow_nonneg (mul_nonneg hk.le hx.le) m
    linarith
  have hinv := hden.inv hne
  have hfull := hinv.const_mul a
  simp only [Pi.inv_apply] at hfull
  have hrhs : a * (-(m * (k * x) ^ (m - 1) * k) / (1 + (k * x) ^ m) ^ 2) =
      -a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2 := by
    have hmul : (k * x) ^ (m - 1) = k ^ (m - 1) * x ^ (m - 1) :=
      Real.mul_rpow hk.le hx.le
    have hkpow : k ^ (m - 1) * k = k ^ m := by
      calc k ^ (m - 1) * k
          = k ^ (m - 1) * k ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = k ^ (m - 1 + 1) := (Real.rpow_add hk (m - 1) 1).symm
        _ = k ^ m := by ring_nf
    rw [hmul]
    calc a * (-(m * (k ^ (m - 1) * x ^ (m - 1)) * k) / (1 + (k * x) ^ m) ^ 2)
        = -a * m * (k ^ (m - 1) * k) * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2 := by ring
      _ = -a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2 := by rw [hkpow]
  have hfun : (fun t : ℝ ↦ a * (1 + (k * t) ^ m)⁻¹) = hillMap a k m := by
    ext t
    simp [hillMap, div_eq_mul_inv]
  rw [hfun, hrhs] at hfull
  exact hfull

/-- Right-hand derivative of `hillMap a k m` on `[0, ∞)` at `0` for `1 ≤ m`, handling both
`m = 1` (slope `-a * k`) and `1 < m` (slope `0`). -/
theorem hasDerivWithinAt_hillMap_zero {a k m : ℝ} (hm : 1 ≤ m) :
    HasDerivWithinAt (hillMap a k m) (if m = 1 then -a * k else 0) (Set.Ici 0) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
  have hrpow : HasDerivAt (fun t : ℝ ↦ (k * t) ^ m) (m * (k * 0) ^ (m - 1) * k) 0 :=
    (Real.hasDerivAt_rpow_const (Or.inr hm)).comp 0 hlin
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + (k * t) ^ m) (m * (k * 0) ^ (m - 1) * k) 0 := by
    simpa using hrpow.const_add 1
  have hm0 : m ≠ 0 := by linarith
  have hne : 1 + (k * 0) ^ m ≠ 0 := by
    simp [Real.zero_rpow hm0]
  have hfull := (hden.inv hne).const_mul a
  simp only [Pi.inv_apply] at hfull
  have hfun : (fun t : ℝ ↦ a * (1 + (k * t) ^ m)⁻¹) = hillMap a k m := by
    ext t
    simp [hillMap, div_eq_mul_inv]
  have hrhs : a * (-(m * (k * 0) ^ (m - 1) * k) / (1 + (k * 0) ^ m) ^ 2) =
      if m = 1 then -a * k else 0 := by
    rw [mul_zero, Real.zero_rpow hm0, add_zero, one_pow, div_one]
    by_cases hm1 : m = 1
    · subst hm1
      simp
    · have hm1_sub : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
      simp [hm1, Real.zero_rpow hm1_sub]
  rw [hfun, hrhs] at hfull
  exact hfull.hasDerivWithinAt

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `hillMap a k m` on `(0, ∞)` whenever `0 ≤ k`. -/
theorem contDiffOn_Ioi_hillMap {a k m : ℝ} (hk : 0 ≤ k) :
    ContDiffOn ℝ ⊤ (hillMap a k m) (Set.Ioi 0) := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · have hconst : Set.EqOn (hillMap a 0 m) (fun _ ↦ a / (1 + (0 : ℝ) ^ m)) (Set.Ioi 0) := by
      intro x _
      simp [hillMap]
    exact contDiffOn_const.congr hconst
  · have hlin : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ k * x) (Set.Ioi 0) :=
      contDiffOn_const.mul contDiffOn_id
    have hrpow : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (k * x) ^ m) (Set.Ioi 0) :=
      hlin.rpow_const_of_ne fun x hx ↦ mul_ne_zero hk_pos.ne' (Set.mem_Ioi.mp hx).ne'
    have hden : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 1 + (k * x) ^ m) (Set.Ioi 0) :=
      contDiffOn_const.add hrpow
    have hden_ne : ∀ x ∈ Set.Ioi (0 : ℝ), 1 + (k * x) ^ m ≠ 0 := by
      intro x hx
      have h0 : 0 ≤ (k * x) ^ m := Real.rpow_nonneg (mul_nonneg hk_pos.le (Set.mem_Ioi.mp hx).le) m
      linarith
    exact contDiffOn_const.div hden hden_ne

/-- Uniform Lipschitz bound `|a| * k * m` for `hillMap a k m` on `[0, ∞)` via the Mean Value
Theorem whenever `0 ≤ k` and `1 ≤ m`. -/
theorem lipschitzOnWith_Ici_hillMap {a k m : ℝ} (hk : 0 ≤ k) (hm : 1 ≤ m) :
    LipschitzOnWith
      ⟨|a| * k * m, mul_nonneg (mul_nonneg (abs_nonneg a) hk) (zero_le_one.trans hm)⟩
      (hillMap a k m) (Set.Ici 0) := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    have hm0 : m ≠ 0 := by linarith
    simp only [hillMap, zero_mul, Real.zero_rpow hm0, add_zero, div_one, dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  · let C : ℝ≥0 :=
      ⟨|a| * k * m, mul_nonneg (mul_nonneg (abs_nonneg a) hk_pos.le) (zero_le_one.trans hm)⟩
    let f' : ℝ → ℝ := fun x ↦
      if x = 0 then (if m = 1 then -a * k else 0)
      else -a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2
    refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := f') (C := C) ?_ ?_
    · intro x hx
      rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
      · simpa [f'] using hasDerivWithinAt_hillMap_zero (a := a) (k := k) hm
      · have hx0 : x ≠ 0 := hx_pos.ne'
        simpa [f', hx0] using (hasDerivAt_hillMap (a := a) hk_pos hx_pos).hasDerivWithinAt
    · intro x hx
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      change |f' x| ≤ |a| * k * m
      rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
      · simp only [f', ↓reduceIte]
        split_ifs with hm1
        · subst hm1
          simp [abs_mul, abs_of_pos hk_pos]
        · simpa using mul_nonneg (mul_nonneg (abs_nonneg a) hk_pos.le) (zero_le_one.trans hm)
      · have hx0 : x ≠ 0 := hx_pos.ne'
        simp only [f', hx0, ↓reduceIte]
        have hu_pos : 0 < k * x := mul_pos hk_pos hx_pos
        have hden_ge : 1 ≤ 1 + (k * x) ^ m := by
          have h0 : 0 ≤ (k * x) ^ m := Real.rpow_nonneg hu_pos.le m
          linarith
        have hden_sq_pos : 0 < (1 + (k * x) ^ m) ^ 2 := by positivity
        have hratio_le : (k * x) ^ (m - 1) / (1 + (k * x) ^ m) ^ 2 ≤ 1 := by
          rw [div_le_one hden_sq_pos]
          rcases le_or_gt (k * x) 1 with hu1 | hu1
          · have h1 : (k * x) ^ (m - 1) ≤ 1 :=
              Real.rpow_le_one hu_pos.le hu1 (sub_nonneg.mpr hm)
            have h2 : 1 ≤ (1 + (k * x) ^ m) ^ 2 := by nlinarith
            exact h1.trans h2
          · have h1 : (k * x) ^ (m - 1) ≤ (k * x) ^ m :=
              Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
            have h2 : (k * x) ^ m ≤ 1 + (k * x) ^ m := by linarith
            have h3 : 1 + (k * x) ^ m ≤ (1 + (k * x) ^ m) ^ 2 := by nlinarith
            exact h1.trans (h2.trans h3)
        have hkm : k ^ m * x ^ (m - 1) = k * (k * x) ^ (m - 1) := by
          have hmul : (k * x) ^ (m - 1) = k ^ (m - 1) * x ^ (m - 1) :=
            Real.mul_rpow hk_pos.le hx_pos.le
          have hkpow : k ^ m = k * k ^ (m - 1) := by
            calc k ^ m
                = k ^ (1 + (m - 1)) := by ring_nf
              _ = k ^ (1 : ℝ) * k ^ (m - 1) := Real.rpow_add hk_pos 1 (m - 1)
              _ = k * k ^ (m - 1) := by rw [Real.rpow_one]
          rw [hmul, hkpow]
          ring
        have hm0 : 0 ≤ m := zero_le_one.trans hm
        have hkx_pow_nn : 0 ≤ (k * x) ^ (m - 1) := Real.rpow_nonneg hu_pos.le (m - 1)
        have hfact : -a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2 =
            (-a) * (k * m) * ((k * x) ^ (m - 1) / (1 + (k * x) ^ m) ^ 2) := by
          calc -a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2
              = -a * m * (k ^ m * x ^ (m - 1)) / (1 + (k * x) ^ m) ^ 2 := by ring
            _ = -a * m * (k * (k * x) ^ (m - 1)) / (1 + (k * x) ^ m) ^ 2 := by rw [hkm]
            _ = (-a) * (k * m) * ((k * x) ^ (m - 1) / (1 + (k * x) ^ m) ^ 2) := by ring
        rw [hfact, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (mul_nonneg hk_pos.le hm0),
          abs_of_nonneg (div_nonneg hkx_pow_nn hden_sq_pos.le)]
        calc |a| * (k * m) * ((k * x) ^ (m - 1) / (1 + (k * x) ^ m) ^ 2)
            ≤ |a| * (k * m) * 1 := by
              exact mul_le_mul_of_nonneg_left hratio_le
                (mul_nonneg (abs_nonneg a) (mul_nonneg hk_pos.le hm0))
          _ = |a| * k * m := by ring

/-- Parameter record for the four Hill-type feedback maps `(p₁, p₂, λ_P, λ_R)`. -/
@[ext]
structure HillCoeffs where
  /-- Open-loop self-renewal probability `p̂₁ = p₁(0)`. -/
  pHat₁ : ℝ
  /-- Open-loop symmetric differentiation probability `p̂₂ = p₂(0)`. -/
  pHat₂ : ℝ
  /-- Open-loop stem-cell division rate `λ̂_P = λ_P(0)`. -/
  «λHatP» : ℝ
  /-- Open-loop dedifferentiation rate `λ̂_R = λ_R(0)`. -/
  «λHatR» : ℝ
  /-- Hill gain `k₁` for `p₁`. -/
  k₁ : ℝ
  /-- Hill gain `k₂` for `p₂`. -/
  k₂ : ℝ
  /-- Hill gain `k₃` for `λ_P`. -/
  k₃ : ℝ
  /-- Hill gain `k₄` for `λ_R`. -/
  k₄ : ℝ
  /-- Hill exponent `m₁` for `p₁`. -/
  m₁ : ℝ
  /-- Hill exponent `m₂` for `p₂`. -/
  m₂ : ℝ
  /-- Hill exponent `m₃` for `λ_P`. -/
  m₃ : ℝ
  /-- Hill exponent `m₄` for `λ_R`. -/
  m₄ : ℝ

/-- Admissibility conditions on `HillCoeffs`: probability simplex constraints, nonnegative baseline
rates, positive Hill gains `kᵢ > 0`, and Hill exponents `mᵢ ≥ 1`. -/
class IsAdmissibleHill (c : HillCoeffs) : Prop where
  /-- Nonnegativity of `p̂₁`. -/
  pHat₁_nonneg : 0 ≤ c.pHat₁
  /-- Nonnegativity of `p̂₂`. -/
  pHat₂_nonneg : 0 ≤ c.pHat₂
  /-- Open-loop probability bound `p̂₁ + p̂₂ ≤ 1`. -/
  pHat₁_add_pHat₂_le_one : c.pHat₁ + c.pHat₂ ≤ 1
  /-- Nonnegativity of `λ̂_P`. -/
  «λHatP_nonneg» : 0 ≤ c.«λHatP»
  /-- Nonnegativity of `λ̂_R`. -/
  «λHatR_nonneg» : 0 ≤ c.«λHatR»
  /-- Positivity of gain `k₁`. -/
  k₁_pos : 0 < c.k₁
  /-- Positivity of gain `k₂`. -/
  k₂_pos : 0 < c.k₂
  /-- Positivity of gain `k₃`. -/
  k₃_pos : 0 < c.k₃
  /-- Positivity of gain `k₄`. -/
  k₄_pos : 0 < c.k₄
  /-- Exponent lower bound `1 ≤ m₁`. -/
  one_le_m₁ : 1 ≤ c.m₁
  /-- Exponent lower bound `1 ≤ m₂`. -/
  one_le_m₂ : 1 ≤ c.m₂
  /-- Exponent lower bound `1 ≤ m₃`. -/
  one_le_m₃ : 1 ≤ c.m₃
  /-- Exponent lower bound `1 ≤ m₄`. -/
  one_le_m₄ : 1 ≤ c.m₄

namespace HillCoeffs

/-- Converts Hill parameter coefficients `c` into a `LineageFeedback` family. -/
@[expose]
noncomputable def toFeedback (c : HillCoeffs) : LineageFeedback where
  p₁ := hillMap c.pHat₁ c.k₁ c.m₁
  p₂ := hillMap c.pHat₂ c.k₂ c.m₂
  «λP» := hillMap c.«λHatP» c.k₃ c.m₃
  «λR» := hillMap c.«λHatR» c.k₄ c.m₄

/-- Definitional unfolding of `HillCoeffs.toFeedback`. -/
theorem toFeedback_def (c : HillCoeffs) :
    c.toFeedback =
      ⟨hillMap c.pHat₁ c.k₁ c.m₁, hillMap c.pHat₂ c.k₂ c.m₂,
        hillMap c.«λHatP» c.k₃ c.m₃, hillMap c.«λHatR» c.k₄ c.m₄⟩ :=
  rfl

/-- Component `p₁` of `c.toFeedback`. -/
@[simp, grind =]
theorem toFeedback_p₁ (c : HillCoeffs) : c.toFeedback.p₁ = hillMap c.pHat₁ c.k₁ c.m₁ :=
  rfl

/-- Component `p₂` of `c.toFeedback`. -/
@[simp, grind =]
theorem toFeedback_p₂ (c : HillCoeffs) : c.toFeedback.p₂ = hillMap c.pHat₂ c.k₂ c.m₂ :=
  rfl

/-- Component `λ_P` of `c.toFeedback`. -/
@[simp, grind =]
theorem «toFeedback_λP» (c : HillCoeffs) :
    c.toFeedback.«λP» = hillMap c.«λHatP» c.k₃ c.m₃ :=
  rfl

/-- Component `λ_R` of `c.toFeedback`. -/
@[simp, grind =]
theorem «toFeedback_λR» (c : HillCoeffs) :
    c.toFeedback.«λR» = hillMap c.«λHatR» c.k₄ c.m₄ :=
  rfl

/-- Every admissible Hill coefficient family induces a `LineageFeedback` satisfying
`IsStandingFeedback`. -/
instance instIsStandingFeedback (c : HillCoeffs) [hc : IsAdmissibleHill c] :
    IsStandingFeedback c.toFeedback where
  p₁_nonneg _ hw := hillMap_nonneg hc.pHat₁_nonneg hc.k₁_pos.le hw
  p₂_nonneg _ hw := hillMap_nonneg hc.pHat₂_nonneg hc.k₂_pos.le hw
  p₁_add_p₂_le_one w hw := by
    simp only [toFeedback_p₁, toFeedback_p₂]
    have h1 := hillMap_le (m := c.m₁) hc.pHat₁_nonneg hc.k₁_pos.le hw
    have h2 := hillMap_le (m := c.m₂) hc.pHat₂_nonneg hc.k₂_pos.le hw
    linarith [hc.pHat₁_add_pHat₂_le_one]
  «λP_nonneg» _ hw := hillMap_nonneg hc.«λHatP_nonneg» hc.k₃_pos.le hw
  «λR_nonneg» _ hp := hillMap_nonneg hc.«λHatR_nonneg» hc.k₄_pos.le hp
  «bdd_λP» := ⟨c.«λHatP», fun _ hw ↦ hillMap_le hc.«λHatP_nonneg» hc.k₃_pos.le hw⟩
  «bdd_λR» := ⟨c.«λHatR», fun _ hp ↦ hillMap_le hc.«λHatR_nonneg» hc.k₄_pos.le hp⟩
  lip_p₁ := ⟨_, lipschitzOnWith_Ici_hillMap hc.k₁_pos.le hc.one_le_m₁⟩
  lip_p₂ := ⟨_, lipschitzOnWith_Ici_hillMap hc.k₂_pos.le hc.one_le_m₂⟩
  «lip_λP» := ⟨_, lipschitzOnWith_Ici_hillMap hc.k₃_pos.le hc.one_le_m₃⟩
  «lip_λR» := ⟨_, lipschitzOnWith_Ici_hillMap hc.k₄_pos.le hc.one_le_m₄⟩

/-- Open-loop value `c.toFeedback.p₁ 0 = c.pHat₁` for admissible Hill coefficients. -/
theorem toFeedback_p₁_zero (c : HillCoeffs) [hc : IsAdmissibleHill c] :
    c.toFeedback.p₁ 0 = c.pHat₁ := by
  have hm : c.m₁ ≠ 0 := by linarith [hc.one_le_m₁]
  simp [hillMap_at_zero hm]

/-- Open-loop value `c.toFeedback.p₂ 0 = c.pHat₂` for admissible Hill coefficients. -/
theorem toFeedback_p₂_zero (c : HillCoeffs) [hc : IsAdmissibleHill c] :
    c.toFeedback.p₂ 0 = c.pHat₂ := by
  have hm : c.m₂ ≠ 0 := by linarith [hc.one_le_m₂]
  simp [hillMap_at_zero hm]

/-- Open-loop value `c.toFeedback.λP 0 = c.λHatP` for admissible Hill coefficients. -/
theorem «toFeedback_λP_zero» (c : HillCoeffs) [hc : IsAdmissibleHill c] :
    c.toFeedback.«λP» 0 = c.«λHatP» := by
  have hm : c.m₃ ≠ 0 := by linarith [hc.one_le_m₃]
  simp [hillMap_at_zero hm]

/-- Open-loop value `c.toFeedback.λR 0 = c.λHatR` for admissible Hill coefficients. -/
theorem «toFeedback_λR_zero» (c : HillCoeffs) [hc : IsAdmissibleHill c] :
    c.toFeedback.«λR» 0 = c.«λHatR» := by
  have hm : c.m₄ ≠ 0 := by linarith [hc.one_le_m₄]
  simp [hillMap_at_zero hm]

/-- Open-loop renewal bias `Δp = p̂₁ - p̂₂` for admissible Hill coefficients. -/
theorem toFeedback_renewalBias (c : HillCoeffs) [IsAdmissibleHill c] :
    c.toFeedback.renewalBias = c.pHat₁ - c.pHat₂ := by
  rw [LineageFeedback.renewalBias_def, toFeedback_p₁_zero, toFeedback_p₂_zero]

/-- Strict antitonicity of `c.toFeedback.λP` on `[0, ∞)` when `0 < c.λHatP`. -/
theorem «strictAntiOn_toFeedback_λP» (c : HillCoeffs) [hc : IsAdmissibleHill c]
    (hpos : 0 < c.«λHatP») : StrictAntiOn c.toFeedback.«λP» (Set.Ici 0) := by
  rw [«toFeedback_λP»]
  exact hillMap_strictAntiOn hpos hc.k₃_pos (by linarith [hc.one_le_m₃])

/-- Strict antitonicity of `c.toFeedback.λR` on `[0, ∞)` when `0 < c.λHatR`. -/
theorem «strictAntiOn_toFeedback_λR» (c : HillCoeffs) [hc : IsAdmissibleHill c]
    (hpos : 0 < c.«λHatR») : StrictAntiOn c.toFeedback.«λR» (Set.Ici 0) := by
  rw [«toFeedback_λR»]
  exact hillMap_strictAntiOn hpos hc.k₄_pos (by linarith [hc.one_le_m₄])

end HillCoeffs

/-! ### Concrete Paper Parameterizations -/

/-- Reference Hill coefficient set used in numerical verification experiments:
`p̂₁ = 1/5`, `p̂₂ = 2/5`, `λ̂_P = 1`, `λ̂_R = 3/10`, `kᵢ = 1/2`, `mᵢ = 2`. -/
@[expose]
noncomputable def refHillCoeffs : HillCoeffs where
  pHat₁ := 1 / 5
  pHat₂ := 2 / 5
  «λHatP» := 1
  «λHatR» := 3 / 10
  k₁ := 1 / 2
  k₂ := 1 / 2
  k₃ := 1 / 2
  k₄ := 1 / 2
  m₁ := 2
  m₂ := 2
  m₃ := 2
  m₄ := 2

/-- Admissibility proof for the reference parameter set `refHillCoeffs`. -/
instance instIsAdmissibleHillRefHillCoeffs : IsAdmissibleHill refHillCoeffs where
  pHat₁_nonneg := by unfold refHillCoeffs; norm_num
  pHat₂_nonneg := by unfold refHillCoeffs; norm_num
  pHat₁_add_pHat₂_le_one := by unfold refHillCoeffs; norm_num
  «λHatP_nonneg» := by unfold refHillCoeffs; norm_num
  «λHatR_nonneg» := by unfold refHillCoeffs; norm_num
  k₁_pos := by unfold refHillCoeffs; norm_num
  k₂_pos := by unfold refHillCoeffs; norm_num
  k₃_pos := by unfold refHillCoeffs; norm_num
  k₄_pos := by unfold refHillCoeffs; norm_num
  one_le_m₁ := by unfold refHillCoeffs; norm_num
  one_le_m₂ := by unfold refHillCoeffs; norm_num
  one_le_m₃ := by unfold refHillCoeffs; norm_num
  one_le_m₄ := by unfold refHillCoeffs; norm_num

/-- Reference uniform TD death rate `δ = 1/2`. -/
@[expose]
noncomputable def refDelta : ℝ := 1 / 2

/-- Positivity of `refDelta`. -/
theorem refDelta_pos : 0 < refDelta := by
  unfold refDelta
  norm_num

/-- Open-loop renewal bias `Δp = -1/5` (`-0.20`) for the reference parameter set. -/
theorem refHillCoeffs_renewalBias : refHillCoeffs.toFeedback.renewalBias = -(1 / 5) := by
  rw [HillCoeffs.toFeedback_renewalBias]
  unfold refHillCoeffs
  norm_num

/-- Calibrated Hill coefficient set for the murine small-intestinal crypt case study. -/
@[expose]
noncomputable def cryptHillCoeffs : HillCoeffs where
  pHat₁ := 76603 / 1000000
  pHat₂ := 222652 / 1000000
  «λHatP» := 5884502 / 1000000
  «λHatR» := 39233 / 1000000
  k₁ := 4260 / 1000000
  k₂ := 4260 / 1000000
  k₃ := 1549 / 1000000
  k₄ := 89821 / 1000000
  m₁ := 2
  m₂ := 2
  m₃ := 2
  m₄ := 2

/-- Admissibility proof for the murine intestinal crypt parameter set `cryptHillCoeffs`. -/
instance instIsAdmissibleHillCryptHillCoeffs : IsAdmissibleHill cryptHillCoeffs where
  pHat₁_nonneg := by unfold cryptHillCoeffs; norm_num
  pHat₂_nonneg := by unfold cryptHillCoeffs; norm_num
  pHat₁_add_pHat₂_le_one := by unfold cryptHillCoeffs; norm_num
  «λHatP_nonneg» := by unfold cryptHillCoeffs; norm_num
  «λHatR_nonneg» := by unfold cryptHillCoeffs; norm_num
  k₁_pos := by unfold cryptHillCoeffs; norm_num
  k₂_pos := by unfold cryptHillCoeffs; norm_num
  k₃_pos := by unfold cryptHillCoeffs; norm_num
  k₄_pos := by unfold cryptHillCoeffs; norm_num
  one_le_m₁ := by unfold cryptHillCoeffs; norm_num
  one_le_m₂ := by unfold cryptHillCoeffs; norm_num
  one_le_m₃ := by unfold cryptHillCoeffs; norm_num
  one_le_m₄ := by unfold cryptHillCoeffs; norm_num

/-- Uniform TD death rate `δ = 1/4` (day⁻¹) for the murine intestinal crypt case study. -/
@[expose]
noncomputable def cryptDelta : ℝ := 1 / 4

/-- Positivity of `cryptDelta`. -/
theorem cryptDelta_pos : 0 < cryptDelta := by
  unfold cryptDelta
  norm_num

/-- Open-loop renewal bias `Δp = -146049/1000000` for the calibrated crypt parameter set. -/
theorem cryptHillCoeffs_renewalBias :
    cryptHillCoeffs.toFeedback.renewalBias = -(146049 / 1000000) := by
  rw [HillCoeffs.toFeedback_renewalBias]
  unfold cryptHillCoeffs
  norm_num

/-! ### Reduced Planar Vector Field and Scalar Reduction -/

/-- Exact two-dimensional ODE vector field for total stem mass `z.1 = P̄` and total TD mass
`z.2 = W̄` under uniform TD death rate `δ`. -/
@[expose]
noncomputable def reducedField (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 * z.1 + F.«λR» z.1 * z.2,
    (1 - F.p₁ z.2 + F.p₂ z.2) * F.«λP» z.2 * z.1 - (δ + F.«λR» z.1) * z.2)

/-- Definitional unfolding of `reducedField`. -/
theorem reducedField_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    reducedField F δ z =
      ((F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 * z.1 + F.«λR» z.1 * z.2,
        (1 - F.p₁ z.2 + F.p₂ z.2) * F.«λP» z.2 * z.1 - (δ + F.«λR» z.1) * z.2) :=
  rfl

/-- Evaluation lemma for `reducedField`. -/
@[simp, grind =]
theorem reducedField_apply (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    reducedField F δ z =
      ((F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 * z.1 + F.«λR» z.1 * z.2,
        (1 - F.p₁ z.2 + F.p₂ z.2) * F.«λP» z.2 * z.1 - (δ + F.«λR» z.1) * z.2) :=
  rfl

/-- First coordinate (`dP̄/dt`) of `reducedField`. -/
theorem reducedField_fst (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    (reducedField F δ z).1 = (F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 * z.1 + F.«λR» z.1 * z.2 :=
  rfl

/-- Second coordinate (`dW̄/dt`) of `reducedField`. -/
theorem reducedField_snd (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    (reducedField F δ z).2 =
      (1 - F.p₁ z.2 + F.p₂ z.2) * F.«λP» z.2 * z.1 - (δ + F.«λR» z.1) * z.2 :=
  rfl

/-- The extinction state `(0, 0)` is always an equilibrium of `reducedField`. -/
theorem reducedField_zero (F : LineageFeedback) (δ : ℝ) :
    reducedField F δ (0, 0) = 0 := by
  simp [reducedField_apply]

/-- Predicate characterizing an interior equilibrium `z ∈ (0, ∞)²` of the reduced planar ODE
system. -/
@[expose]
def IsInteriorEquilibrium (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ reducedField F δ z = 0

/-- Definitional unfolding of `IsInteriorEquilibrium`. -/
theorem isInteriorEquilibrium_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    IsInteriorEquilibrium F δ z ↔ 0 < z.1 ∧ 0 < z.2 ∧ reducedField F δ z = 0 :=
  Iff.rfl

/-- Characterization of `IsInteriorEquilibrium`. -/
@[simp, grind =]
theorem isInteriorEquilibrium_iff (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    IsInteriorEquilibrium F δ z ↔ 0 < z.1 ∧ 0 < z.2 ∧ reducedField F δ z = 0 :=
  Iff.rfl

/-- Ratio curve `P̄(W̄) = δ * W̄ / λ_P(W̄)` expressing stem mass in terms of TD mass along the
Ratio law. -/
@[expose]
noncomputable def ratioCurve (F : LineageFeedback) (δ w : ℝ) : ℝ :=
  δ * w / F.«λP» w

/-- Definitional unfolding of `ratioCurve`. -/
theorem ratioCurve_def (F : LineageFeedback) (δ w : ℝ) :
    ratioCurve F δ w = δ * w / F.«λP» w :=
  rfl

/-- Evaluation lemma for `ratioCurve`. -/
@[simp, grind =]
theorem ratioCurve_apply (F : LineageFeedback) (δ w : ℝ) :
    ratioCurve F δ w = δ * w / F.«λP» w :=
  rfl

/-- The ratio curve vanishes at `W̄ = 0`. -/
theorem ratioCurve_zero (F : LineageFeedback) (δ : ℝ) :
    ratioCurve F δ 0 = 0 := by
  simp [ratioCurve_apply]

/-- One-dimensional equilibrium reduction residual `r(W̄) = δ * Δ(W̄) - λ_R(P̄(W̄))`. -/
@[expose]
noncomputable def slopeReductionR (F : LineageFeedback) (δ w : ℝ) : ℝ :=
  δ * F.diffGap w - F.«λR» (ratioCurve F δ w)

/-- Definitional unfolding of `slopeReductionR`. -/
theorem slopeReductionR_def (F : LineageFeedback) (δ w : ℝ) :
    slopeReductionR F δ w = δ * F.diffGap w - F.«λR» (ratioCurve F δ w) :=
  rfl

/-- Evaluation lemma for `slopeReductionR`. -/
@[simp, grind =]
theorem slopeReductionR_apply (F : LineageFeedback) (δ w : ℝ) :
    slopeReductionR F δ w = δ * F.diffGap w - F.«λR» (ratioCurve F δ w) :=
  rfl

/-- Value of the 1D reduction residual `r(W̄)` at `W̄ = 0`. -/
theorem slopeReductionR_zero (F : LineageFeedback) (δ : ℝ) :
    slopeReductionR F δ 0 = δ * F.diffGap 0 - F.«λR» 0 := by
  rw [slopeReductionR_apply, ratioCurve_zero]

/-- Value of `r(0)` expressed via the open-loop renewal bias `Δp`. -/
theorem slopeReductionR_zero_eq_neg_renewalBias (F : LineageFeedback) (δ : ℝ) :
    slopeReductionR F δ 0 = -δ * F.renewalBias - F.«λR» 0 := by
  rw [slopeReductionR_zero, LineageFeedback.diffGap_zero]
  ring

attribute [nolint defsWithUnderscore]
  LineageFeedback.p₁ LineageFeedback.p₂ LineageFeedback.p₃
  LineageFeedback.diffGap LineageFeedback.renewalBias
  hillMap HillCoeffs.pHat₁ HillCoeffs.pHat₂
  HillCoeffs.k₁ HillCoeffs.k₂ HillCoeffs.k₃ HillCoeffs.k₄
  HillCoeffs.m₁ HillCoeffs.m₂ HillCoeffs.m₃ HillCoeffs.m₄
  HillCoeffs.toFeedback refHillCoeffs refDelta cryptHillCoeffs cryptDelta
  reducedField IsInteriorEquilibrium ratioCurve slopeReductionR

end Papers.arxiv_2603_12713
