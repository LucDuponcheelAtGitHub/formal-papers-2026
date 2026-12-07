module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyin Ma, Xinxin Zhang, "Optimal Savings
   under Transition Uncertainty and Learning Dynamics", arXiv:2603.08663 (v1),
   https://arxiv.org/abs/2603.08663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Order.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight

/-!
# Utility Functions, Extended Reals, and Bayesian Belief Updating

Formalizes the period utility function (`UtilityFn`, Assumption 2.1, `ifp_bayes.tex:364–367`),
including its extended-real value at zero, extended marginal utility `u'_+`, right-inverse
`(u'_+)⁻¹`, concavity inequalities, and concrete CRRA and CARA instances, together with monotone
transition matrices, first-order stochastic dominance, and Bayesian posterior belief updating on
`Convexity.StdSimplex`.

## Main declarations

* `Papers.arxiv_2603_08663.UtilityFn`: twice differentiable utility function
  `u : [0, ∞) → ℝ ∪ {-∞}` with `u' > 0`, `u'' < 0`, and `u'(c) < 1` eventually as `c → ∞`.
* `Papers.arxiv_2603_08663.crraUtility` and `Papers.arxiv_2603_08663.caraUtility`:
  concrete CRRA and CARA period utility instances.
* `Papers.arxiv_2603_08663.erealPosPart` and `Papers.arxiv_2603_08663.erealNegPart`:
  extended-real positive and negative parts with measurability.
* `Papers.arxiv_2603_08663.IsMonotoneMatrix` and `Papers.arxiv_2603_08663.FOSD`:
  monotone transition matrices and first-order stochastic dominance.
* `Papers.arxiv_2603_08663.subjectiveTransition` and `Papers.arxiv_2603_08663.bayesUpdate`:
  mixture transition law `P_θ` and Bayesian belief update on `StdSimplex ℝ (Fin N)`.
-/

public section

open Convexity Filter MeasureTheory Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2603_08663

/-! ## Utility Functions and Extended Marginal Utility -/

/-- A period utility function `u : [0, ∞) → ℝ ∪ {-∞}` that is continuous from the right at `0`,
twice differentiable on `(0, ∞)` with `u' > 0` and `u'' < 0`, and satisfies `u'(c) < 1`
eventually as `c → ∞`. -/
structure UtilityFn where
  /-- Utility value `u(c)` on `(0, ∞)`. -/
  toFun : ℝ → ℝ
  /-- Value `u(0) ∈ ℝ ∪ {-∞}` at zero consumption. -/
  atZero : EReal
  /-- Right-continuity of `u` at `0` in `EReal`. -/
  continuousWithinAt_zero :
    Tendsto (fun c : ℝ ↦ (toFun c : EReal)) (𝓝[>] 0) (𝓝 atZero)
  /-- First differentiability on `(0, ∞)`. -/
  differentiableOn_pos : DifferentiableOn ℝ toFun (Set.Ioi 0)
  /-- Second differentiability on `(0, ∞)`. -/
  deriv_differentiableOn_pos : DifferentiableOn ℝ (deriv toFun) (Set.Ioi 0)
  /-- Strictly positive marginal utility on `(0, ∞)`. -/
  deriv_pos : ∀ ⦃c : ℝ⦄, 0 < c → 0 < deriv toFun c
  /-- Strictly negative second derivative on `(0, ∞)`. -/
  secondDeriv_neg : ∀ ⦃c : ℝ⦄, 0 < c → deriv (deriv toFun) c < 0
  /-- Eventual bound `u'(c) < 1` as `c → ∞`. -/
  deriv_lt_one_eventually : ∀ᶠ c in atTop, deriv toFun c < 1

instance : CoeFun UtilityFn (fun _ ↦ ℝ → ℝ) := ⟨UtilityFn.toFun⟩

namespace UtilityFn

/-- Extended utility `u(c) ∈ ℝ ∪ {-∞}` for `c ≥ 0`. -/
@[expose] noncomputable def eval (u : UtilityFn) (c : ℝ) : EReal :=
  if 0 < c then (u c : EReal) else u.atZero

lemma eval_def (u : UtilityFn) (c : ℝ) :
    u.eval c = if 0 < c then (u c : EReal) else u.atZero := rfl

@[simp]
lemma eval_of_pos (u : UtilityFn) {c : ℝ} (hc : 0 < c) : u.eval c = (u c : EReal) := by
  simp [u.eval_def, hc]

@[simp]
lemma eval_zero (u : UtilityFn) : u.eval 0 = u.atZero := by
  simp [u.eval_def]

/-- Extended marginal utility at zero `u'_+(0) = sup_{c > 0} u'(c) ∈ (0, ∞]`. -/
@[expose] noncomputable def marginalAtZero (u : UtilityFn) : ℝ≥0∞ :=
  ⨆ c : Set.Ioi (0 : ℝ), ENNReal.ofReal (deriv u c.1)

lemma marginalAtZero_def (u : UtilityFn) :
    u.marginalAtZero = ⨆ c : Set.Ioi (0 : ℝ), ENNReal.ofReal (deriv u c.1) := rfl

/-- Extended marginal utility `u'_+ : ℝ → ℝ≥0∞`, coinciding with `ENNReal.ofReal (deriv u c)` for
`c > 0` and with `u.marginalAtZero` for `c ≤ 0`. -/
@[expose] noncomputable def marginal (u : UtilityFn) (c : ℝ) : ℝ≥0∞ :=
  if 0 < c then ENNReal.ofReal (deriv u c) else u.marginalAtZero

lemma marginal_def (u : UtilityFn) (c : ℝ) :
    u.marginal c = if 0 < c then ENNReal.ofReal (deriv u c) else u.marginalAtZero := rfl

@[simp]
lemma marginal_of_pos (u : UtilityFn) {c : ℝ} (hc : 0 < c) :
    u.marginal c = ENNReal.ofReal (deriv u c) := by
  simp [u.marginal_def, hc]

@[simp]
lemma marginal_of_nonpos (u : UtilityFn) {c : ℝ} (hc : c ≤ 0) :
    u.marginal c = u.marginalAtZero := by
  simp [u.marginal_def, hc]

lemma marginal_zero (u : UtilityFn) : u.marginal 0 = u.marginalAtZero :=
  u.marginal_of_nonpos le_rfl

/-- Infimum of marginal utility `inf_{c > 0} u'(c) ∈ [0, 1)`. -/
@[expose] noncomputable def marginalInf (u : UtilityFn) : ℝ≥0∞ :=
  ⨅ c : Set.Ioi (0 : ℝ), ENNReal.ofReal (deriv u c.1)

lemma marginalInf_def (u : UtilityFn) :
    u.marginalInf = ⨅ c : Set.Ioi (0 : ℝ), ENNReal.ofReal (deriv u c.1) := rfl

/-- Strict antitonicity of `deriv u` on `(0, ∞)`. -/
theorem deriv_strictAntiOn (u : UtilityFn) : StrictAntiOn (deriv u) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) u.deriv_differentiableOn_pos.continuousOn
    (by simpa [interior_Ioi] using fun x hx ↦ u.secondDeriv_neg hx)

/-- Strict concavity of `u` on `(0, ∞)`. -/
theorem strictConcaveOn (u : UtilityFn) : StrictConcaveOn ℝ (Set.Ioi 0) u := by
  have hanti : StrictAntiOn (deriv u) (interior (Set.Ioi 0)) := by
    simpa using u.deriv_strictAntiOn
  exact hanti.strictConcaveOn_of_deriv (convex_Ioi 0) u.differentiableOn_pos.continuousOn

/-- Concavity of `u` on `(0, ∞)`. -/
theorem concaveOn (u : UtilityFn) : ConcaveOn ℝ (Set.Ioi 0) u :=
  u.strictConcaveOn.concaveOn

/-- Existence of `c₀ > 0` with `deriv u c₀ < 1`. -/
theorem exists_deriv_lt_one (u : UtilityFn) : ∃ c₀ : ℝ, 0 < c₀ ∧ deriv u c₀ < 1 :=
  (eventually_gt_atTop (0 : ℝ) |>.and u.deriv_lt_one_eventually).exists

/-- Strict upper bound `marginalInf < 1`. -/
theorem marginalInf_lt_one (u : UtilityFn) : u.marginalInf < 1 := by
  obtain ⟨c₀, hc₀, hc₁⟩ := u.exists_deriv_lt_one
  refine lt_of_le_of_lt (iInf_le _ ⟨c₀, hc₀⟩) ?_
  exact ENNReal.ofReal_lt_one.mpr hc₁

/-- Strict inequality `marginalInf < marginal c` for `c > 0`. -/
theorem marginalInf_lt_marginal (u : UtilityFn) {c : ℝ} (hc : 0 < c) :
    u.marginalInf < u.marginal c := by
  rw [u.marginal_of_pos hc]
  refine lt_of_le_of_lt (iInf_le _ ⟨c + 1, add_pos hc zero_lt_one⟩) ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (u.deriv_pos hc)).2
    (u.deriv_strictAntiOn hc (add_pos hc zero_lt_one) (lt_add_one c))

/-- Strict antitonicity of `marginal` on `(0, ∞)`. -/
theorem marginal_strictAntiOn (u : UtilityFn) : StrictAntiOn u.marginal (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [u.marginal_of_pos ha, u.marginal_of_pos hb]
  exact (ENNReal.ofReal_lt_ofReal_iff (u.deriv_pos ha)).2 (u.deriv_strictAntiOn ha hb hab)

/-- Antitonicity of `marginal` on `ℝ`. -/
theorem marginal_antitone (u : UtilityFn) : Antitone u.marginal := by
  intro a b hab
  rcases le_or_gt a 0 with ha | ha
  · rw [u.marginal_of_nonpos ha]
    rcases le_or_gt b 0 with hb | hb
    · rw [u.marginal_of_nonpos hb]
    · rw [u.marginal_of_pos hb]
      exact le_iSup (fun x : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv u x.1)) ⟨b, hb⟩
  · have hb : 0 < b := lt_of_lt_of_le ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (u.marginal_strictAntiOn ha hb hlt).le

@[simp]
lemma marginal_pos (u : UtilityFn) (c : ℝ) : 0 < u.marginal c := by
  rcases le_or_gt c 0 with hc | hc
  · rw [u.marginal_of_nonpos hc]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (u.deriv_pos zero_lt_one))
      (le_iSup (fun x : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv u x.1)) ⟨1, zero_lt_one⟩)
  · rw [u.marginal_of_pos hc]
    exact ENNReal.ofReal_pos.mpr (u.deriv_pos hc)

lemma marginal_lt_top_of_pos (u : UtilityFn) {c : ℝ} (hc : 0 < c) : u.marginal c < ⊤ := by
  rw [u.marginal_of_pos hc]
  exact ENNReal.ofReal_lt_top

@[simp]
lemma marginalAtZero_pos (u : UtilityFn) : 0 < u.marginalAtZero := by
  simpa using u.marginal_pos 0

/-- Continuity of `deriv u` on `(0, ∞)`. -/
theorem continuousOn_deriv_pos (u : UtilityFn) : ContinuousOn (deriv u) (Set.Ioi 0) :=
  u.deriv_differentiableOn_pos.continuousOn

/-- Continuity of `marginal` on `(0, ∞)`. -/
theorem continuousOn_marginal_pos (u : UtilityFn) : ContinuousOn u.marginal (Set.Ioi 0) := by
  intro x hx
  have hcont : ContinuousWithinAt (fun y : ℝ ↦ ENNReal.ofReal (deriv u y)) (Set.Ioi 0) x :=
    ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (u.continuousOn_deriv_pos x hx)
  refine hcont.congr_of_eventuallyEq ?_ (u.marginal_of_pos hx)
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hy ↦ hy] with y hy
  exact u.marginal_of_pos hy

/-- Intermediate value existence for `u.marginal c = κ` when `marginalInf < κ < marginalAtZero`. -/
theorem exists_marginal_eq (u : UtilityFn) {κ : ℝ≥0∞}
    (hinf : u.marginalInf < κ) (hzero : κ < u.marginalAtZero) :
    ∃ c : ℝ, 0 < c ∧ u.marginal c = κ := by
  obtain ⟨⟨a, ha⟩, haκ⟩ := lt_iSup_iff.mp hzero
  obtain ⟨⟨b, hb⟩, hκb⟩ := iInf_lt_iff.mp hinf
  have hab : a ≤ b := by
    by_contra! hba
    have h1 : ENNReal.ofReal (deriv u b) ≤ κ := hκb.le
    have h2 : κ ≤ ENNReal.ofReal (deriv u a) := haκ.le
    have h3 : ENNReal.ofReal (deriv u a) < ENNReal.ofReal (deriv u b) :=
      (ENNReal.ofReal_lt_ofReal_iff (u.deriv_pos hb)).2 (u.deriv_strictAntiOn hb ha hba)
    exact (lt_of_le_of_lt (h1.trans h2) h3).false
  have hIcc : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hcont : ContinuousOn u.marginal (Set.Icc a b) := u.continuousOn_marginal_pos.mono hIcc
  have hmem : κ ∈ Set.Icc (u.marginal b) (u.marginal a) := by
    rw [u.marginal_of_pos ha, u.marginal_of_pos hb]
    exact ⟨hκb.le, haκ.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hab hcont hmem
  exact ⟨c, hIcc hc_mem, hc_eq⟩

/-- Right-inverse of extended marginal utility `u'_+` on `ℝ≥0∞`, returning `0` when
`u.marginalAtZero ≤ κ` or `κ ≤ u.marginalInf`. -/
@[expose] noncomputable def invMarginal (u : UtilityFn) (κ : ℝ≥0∞) : ℝ :=
  if hzero : u.marginalAtZero ≤ κ then 0
  else if hinf : κ ≤ u.marginalInf then 0
  else Classical.choose (u.exists_marginal_eq (lt_of_not_ge hinf) (lt_of_not_ge hzero))

lemma invMarginal_def (u : UtilityFn) (κ : ℝ≥0∞) :
    u.invMarginal κ =
      if hzero : u.marginalAtZero ≤ κ then 0
      else if hinf : κ ≤ u.marginalInf then 0
      else Classical.choose (u.exists_marginal_eq (lt_of_not_ge hinf) (lt_of_not_ge hzero)) := rfl

/-- Nonnegativity of `invMarginal`. -/
theorem invMarginal_nonneg (u : UtilityFn) (κ : ℝ≥0∞) : 0 ≤ u.invMarginal κ := by
  rw [invMarginal_def]
  split_ifs with hzero hinf
  · exact le_rfl
  · exact le_rfl
  · exact (Classical.choose_spec
      (u.exists_marginal_eq (lt_of_not_ge hinf) (lt_of_not_ge hzero))).1.le

/-- Positivity of `invMarginal κ` on `(marginalInf, marginalAtZero)`. -/
theorem invMarginal_pos_of_lt {u : UtilityFn} {κ : ℝ≥0∞}
    (hinf : u.marginalInf < κ) (hzero : κ < u.marginalAtZero) :
    0 < u.invMarginal κ := by
  rw [invMarginal_def]
  split_ifs with h0 hi
  · exact absurd h0 (not_le.mpr hzero)
  · exact absurd hi (not_le.mpr hinf)
  · exact (Classical.choose_spec (u.exists_marginal_eq hinf hzero)).1

/-- Right-inverse property `marginal (invMarginal κ) = κ` on `(marginalInf, marginalAtZero)`. -/
theorem marginal_invMarginal_of_lt {u : UtilityFn} {κ : ℝ≥0∞}
    (hinf : u.marginalInf < κ) (hzero : κ < u.marginalAtZero) :
    u.marginal (u.invMarginal κ) = κ := by
  rw [invMarginal_def]
  split_ifs with h0 hi
  · exact absurd h0 (not_le.mpr hzero)
  · exact absurd hi (not_le.mpr hinf)
  · exact (Classical.choose_spec (u.exists_marginal_eq hinf hzero)).2

/-- Right-inverse property `marginal (invMarginal κ) = κ` on `(marginalInf, marginalAtZero]`. -/
theorem marginal_invMarginal_of_le {u : UtilityFn} {κ : ℝ≥0∞}
    (hinf : u.marginalInf < κ) (hzero : κ ≤ u.marginalAtZero) :
    u.marginal (u.invMarginal κ) = κ := by
  rcases eq_or_lt_of_le hzero with rfl | hlt
  · simp [invMarginal_def]
  · exact u.marginal_invMarginal_of_lt hinf hlt

/-- Left-inverse property `invMarginal (marginal c) = c` for `c > 0`. -/
theorem invMarginal_marginal_of_pos (u : UtilityFn) {c : ℝ} (hc : 0 < c) :
    u.invMarginal (u.marginal c) = c := by
  have hlt : u.marginal (u.invMarginal (u.marginal c)) = u.marginal c := by
    refine u.marginal_invMarginal_of_le (u.marginalInf_lt_marginal hc) ?_
    exact (u.marginal_antitone hc.le).trans_eq u.marginal_zero
  rcases eq_or_lt_of_le (u.invMarginal_nonneg (u.marginal c)) with h0 | hpos
  · exfalso
    rw [← h0, u.marginal_zero] at hlt
    have hgt : u.marginal c < u.marginalAtZero := by
      have h1 : u.marginal c < u.marginal (c / 2) :=
        u.marginal_strictAntiOn (half_pos hc) hc (half_lt_self hc)
      exact h1.trans_le ((u.marginal_antitone (half_pos hc).le).trans_eq u.marginal_zero)
    exact hgt.ne hlt.symm
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact (u.marginal_strictAntiOn hpos hc hlt').ne hlt.symm
    · exact (u.marginal_strictAntiOn hc hpos hgt').ne hlt

@[simp]
theorem invMarginal_ofReal_deriv_of_pos (u : UtilityFn) {c : ℝ} (hc : 0 < c) :
    u.invMarginal (ENNReal.ofReal (deriv u c)) = c := by
  rw [← u.marginal_of_pos hc, u.invMarginal_marginal_of_pos hc]

@[simp]
theorem invMarginal_marginalAtZero (u : UtilityFn) :
    u.invMarginal u.marginalAtZero = 0 := by
  simp [u.invMarginal_def]

@[simp]
theorem invMarginal_top (u : UtilityFn) : u.invMarginal ⊤ = 0 := by
  simp [u.invMarginal_def]

/-- Left-inverse property `invMarginal (marginal c) = 0` for `c ≤ 0`. -/
theorem invMarginal_marginal_of_nonpos (u : UtilityFn) {c : ℝ} (hc : c ≤ 0) :
    u.invMarginal (u.marginal c) = 0 := by
  simp [u.marginal_of_nonpos hc]

/-- Order equivalence `c ≤ u.invMarginal κ ↔ κ ≤ u.marginal c` for `c ≥ 0` and
`marginalInf < κ ≤ marginalAtZero`. -/
theorem le_invMarginal_iff {u : UtilityFn} {c : ℝ} (hc : 0 ≤ c) {κ : ℝ≥0∞}
    (hinf : u.marginalInf < κ) (hzero : κ ≤ u.marginalAtZero) :
    c ≤ u.invMarginal κ ↔ κ ≤ u.marginal c := by
  rcases eq_or_lt_of_le hzero with rfl | hlt
  · simp only [invMarginal_marginalAtZero]
    constructor
    · intro hc0
      have h0 : c = 0 := le_antisymm hc0 hc
      rw [h0, u.marginal_zero]
    · intro hle
      by_contra! hcpos
      have hgt : u.marginal c < u.marginalAtZero := by
        have h1 : u.marginal c < u.marginal (c / 2) :=
          u.marginal_strictAntiOn (half_pos hcpos) hcpos (half_lt_self hcpos)
        exact h1.trans_le ((u.marginal_antitone (half_pos hcpos).le).trans_eq u.marginal_zero)
      exact hgt.not_ge hle
  · have hx_pos : 0 < u.invMarginal κ := u.invMarginal_pos_of_lt hinf hlt
    have hx_eq : u.marginal (u.invMarginal κ) = κ := u.marginal_invMarginal_of_lt hinf hlt
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp [hx_pos.le, hlt.le]
    · conv_rhs => rw [← hx_eq]
      exact (u.marginal_strictAntiOn.le_iff_ge hx_pos hc_pos).symm

/-- Antitonicity of `invMarginal` on `(marginalInf, ∞)`. -/
theorem invMarginal_antitone_on_Ioi (u : UtilityFn) :
    AntitoneOn u.invMarginal (Set.Ioi u.marginalInf) := by
  intro a ha b hb hab
  rcases le_or_gt u.marginalAtZero b with hb0 | hb0
  · rw [invMarginal_def, dite_eq_left hb0]
    exact u.invMarginal_nonneg a
  · have ha0 : a < u.marginalAtZero := lt_of_le_of_lt hab hb0
    have ha_eq : u.marginal (u.invMarginal a) = a := u.marginal_invMarginal_of_lt ha ha0
    have hb_eq : u.marginal (u.invMarginal b) = b := u.marginal_invMarginal_of_lt hb hb0
    by_contra! hlt
    have hstrict : u.marginal (u.invMarginal b) < u.marginal (u.invMarginal a) :=
      u.marginal_strictAntiOn (u.invMarginal_pos_of_lt ha ha0)
        (u.invMarginal_pos_of_lt hb hb0) hlt
    rw [ha_eq, hb_eq] at hstrict
    exact hab.not_gt hstrict

/-- Strict antitonicity of `invMarginal` on `(marginalInf, marginalAtZero)`. -/
theorem invMarginal_strictAntiOn (u : UtilityFn) :
    StrictAntiOn u.invMarginal (Set.Ioo u.marginalInf u.marginalAtZero) := by
  intro a ha b hb hab
  have ha_pos := u.invMarginal_pos_of_lt ha.1 ha.2
  have hb_pos := u.invMarginal_pos_of_lt hb.1 hb.2
  have ha_eq := u.marginal_invMarginal_of_lt ha.1 ha.2
  have hb_eq := u.marginal_invMarginal_of_lt hb.1 hb.2
  rcases lt_trichotomy (u.invMarginal b) (u.invMarginal a) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have : b = a := by rw [← hb_eq, ← ha_eq, heq]
    exact hab.ne this.symm
  · exfalso
    have hstrict : u.marginal (u.invMarginal b) < u.marginal (u.invMarginal a) :=
      u.marginal_strictAntiOn ha_pos hb_pos hgt
    rw [ha_eq, hb_eq] at hstrict
    exact lt_asymm hab hstrict

/-- Right-limit of `ENNReal.ofReal (deriv u c)` as `c → 0⁺` equals `marginalAtZero`. -/
theorem tendsto_deriv_nhdsWithin_zero (u : UtilityFn) :
    Tendsto (fun c : ℝ ↦ ENNReal.ofReal (deriv u c)) (𝓝[>] 0) (𝓝 u.marginalAtZero) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨⟨c, hc⟩, hac⟩ := lt_iSup_iff.mp ha
    filter_upwards [Ioo_mem_nhdsGT hc] with x hx
    refine lt_of_lt_of_le hac (ENNReal.ofReal_le_ofReal ?_)
    exact (u.deriv_strictAntiOn hx.1 hc hx.2).le
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact lt_of_le_of_lt
      (le_iSup (fun y : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv u y.1)) ⟨x, hx⟩) hb

/-- Right-limit of `u.marginal c` as `c → 0⁺` equals `marginalAtZero`. -/
theorem tendsto_marginal_nhdsWithin_zero (u : UtilityFn) :
    Tendsto u.marginal (𝓝[>] 0) (𝓝 u.marginalAtZero) := by
  refine u.tendsto_deriv_nhdsWithin_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (u.marginal_of_pos hx).symm

/-- Limit of `u.marginal c` as `c → ∞` equals `marginalInf`. -/
theorem tendsto_marginal_atTop (u : UtilityFn) :
    Tendsto u.marginal atTop (𝓝 u.marginalInf) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact lt_of_lt_of_le ha (u.marginal_of_pos hx ▸
      iInf_le (fun y : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv u y.1)) ⟨x, hx⟩)
  · obtain ⟨⟨c, hc⟩, hcb⟩ := iInf_lt_iff.mp hb
    filter_upwards [eventually_gt_atTop c] with x hcx
    have hx : 0 < x := lt_trans hc hcx
    rw [u.marginal_of_pos hx]
    have hlt : deriv u x < deriv u c := u.deriv_strictAntiOn hc hx hcx
    exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff (u.deriv_pos hc)).2 hlt) hcb

/-- Continuity from the right at `0` of `(u.marginal c).toReal` when `marginalAtZero < ⊤`. -/
theorem continuousWithinAt_marginal_zero_of_lt_top (u : UtilityFn)
    (hfin : u.marginalAtZero < ⊤) :
    ContinuousWithinAt (fun c : ℝ ↦ (u.marginal c).toReal) (Set.Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, u.marginal_zero]
  have h1 : Tendsto (fun c : ℝ ↦ (ENNReal.ofReal (deriv u c)).toReal)
      (𝓝[>] 0) (𝓝 u.marginalAtZero.toReal) :=
    (ENNReal.continuousAt_toReal hfin.ne).tendsto.comp u.tendsto_deriv_nhdsWithin_zero
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [u.marginal_of_pos hx]

/-- Continuity of `c ↦ (u.marginal c).toReal` on `(0, ∞)`. -/
theorem continuousOn_marginalReal_pos (u : UtilityFn) :
    ContinuousOn (fun c : ℝ ↦ (u.marginal c).toReal) (Set.Ioi 0) := by
  refine ENNReal.continuousOn_toReal.comp u.continuousOn_marginal_pos fun c hc ↦ ?_
  exact (u.marginal_lt_top_of_pos hc).ne

/-- Continuity of `κ ↦ u.invMarginal (ENNReal.ofReal κ)` on `(marginalInf.toReal, ∞)`. -/
theorem continuousOn_invMarginal_ofReal (u : UtilityFn) :
    ContinuousOn (fun κ : ℝ ↦ u.invMarginal (ENNReal.ofReal κ))
      (Set.Ioi u.marginalInf.toReal) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro κ hκ
  have hκ_pos : 0 < κ := lt_of_le_of_lt ENNReal.toReal_nonneg hκ
  have hinf_lt : u.marginalInf < ENNReal.ofReal κ := by
    have hinf_top : u.marginalInf < ⊤ := lt_of_lt_of_le u.marginalInf_lt_one le_top
    rw [← ENNReal.ofReal_toReal hinf_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hκ_pos).2 hκ
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases le_or_gt u.marginalAtZero (ENNReal.ofReal κ) with hge | hlt
  · have hval : u.invMarginal (ENNReal.ofReal κ) = 0 := by
      rw [invMarginal_def, dite_eq_left hge]
    rw [hval]
    have hfin : u.marginalAtZero < ⊤ := lt_of_le_of_lt hge ENNReal.ofReal_lt_top
    have hlt_zero : u.marginal ε < u.marginalAtZero := by
      have h1 : u.marginal ε < u.marginal (ε / 2) :=
        u.marginal_strictAntiOn (half_pos hε) hε (half_lt_self hε)
      exact h1.trans_le ((u.marginal_antitone (half_pos hε).le).trans_eq u.marginal_zero)
    have hδ_pos : 0 < κ - (u.marginal ε).toReal := by
      have hle : (u.marginal ε).toReal < u.marginalAtZero.toReal :=
        (ENNReal.toReal_lt_toReal (u.marginal_lt_top_of_pos hε).ne hfin.ne).2 hlt_zero
      have hle2 : u.marginalAtZero.toReal ≤ κ :=
        ENNReal.toReal_le_of_le_ofReal hκ_pos.le hge
      linarith
    refine ⟨κ - (u.marginal ε).toReal, hδ_pos, fun κ' hκ' ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (u.invMarginal_nonneg _)]
    have hε_lt_κ' : u.marginal ε < ENNReal.ofReal κ' := by
      have h1 : (u.marginal ε).toReal < κ' := by
        have := abs_lt.1 (Real.dist_eq κ' κ ▸ hκ')
        linarith
      have h2 : 0 < κ' := lt_of_le_of_lt ENNReal.toReal_nonneg h1
      rw [← ENNReal.ofReal_toReal (u.marginal_lt_top_of_pos hε).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff h2).2 h1
    rcases le_or_gt u.marginalAtZero (ENNReal.ofReal κ') with hge' | hlt'
    · rw [invMarginal_def, dite_eq_left hge']
      exact hε
    · have hinf' : u.marginalInf < ENNReal.ofReal κ' :=
        lt_trans (u.marginalInf_lt_marginal hε) hε_lt_κ'
      have hm_lt : u.marginal (u.invMarginal (ENNReal.ofReal κ')) = ENNReal.ofReal κ' :=
        u.marginal_invMarginal_of_lt hinf' hlt'
      by_contra! hnot
      rcases eq_or_lt_of_le hnot with heq | hgt_ε
      · rw [← hm_lt, heq] at hε_lt_κ'
        exact lt_irrefl _ hε_lt_κ'
      · have hpos' := u.invMarginal_pos_of_lt hinf' hlt'
        have hstrict := u.marginal_strictAntiOn hε hpos' hgt_ε
        rw [hm_lt] at hstrict
        exact lt_asymm hε_lt_κ' hstrict
  · set c₀ := u.invMarginal (ENNReal.ofReal κ)
    have hc₀_pos : 0 < c₀ := u.invMarginal_pos_of_lt hinf_lt hlt
    have hc₀_eq : u.marginal c₀ = ENNReal.ofReal κ := u.marginal_invMarginal_of_lt hinf_lt hlt
    set a := max (c₀ / 2) (c₀ - ε / 2)
    set b := c₀ + ε / 2
    have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hc₀_pos) (le_max_left _ _)
    have ha_lt : a < c₀ := max_lt (half_lt_self hc₀_pos) (by linarith)
    have hc₀_lt : c₀ < b := lt_add_of_pos_right c₀ (half_pos hε)
    have hb_pos : 0 < b := lt_trans hc₀_pos hc₀_lt
    have hmb : (u.marginal b).toReal < κ := by
      have h1 : u.marginal b < u.marginal c₀ := u.marginal_strictAntiOn hc₀_pos hb_pos hc₀_lt
      rw [hc₀_eq] at h1
      exact (ENNReal.lt_ofReal_iff_toReal_lt (u.marginal_lt_top_of_pos hb_pos).ne).1 h1
    have hma : κ < (u.marginal a).toReal := by
      have h1 : ENNReal.ofReal κ < u.marginal a := by
        simpa [hc₀_eq] using u.marginal_strictAntiOn ha_pos hc₀_pos ha_lt
      have h1' : (ENNReal.ofReal κ).toReal < (u.marginal a).toReal :=
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (u.marginal_lt_top_of_pos ha_pos).ne).2 h1
      simpa [ENNReal.toReal_ofReal hκ_pos.le] using h1'
    refine ⟨min (κ - (u.marginal b).toReal) ((u.marginal a).toReal - κ),
      lt_min (sub_pos.2 hmb) (sub_pos.2 hma), fun κ' hκ' ↦ ?_⟩
    have hdist := Real.dist_eq κ' κ ▸ hκ'
    have hκ'_gt_b : (u.marginal b).toReal < κ' := by
      linarith [(abs_lt.1 hdist).1, min_le_left (κ - (u.marginal b).toReal)
        ((u.marginal a).toReal - κ)]
    have hκ'_lt_a : κ' < (u.marginal a).toReal := by
      linarith [(abs_lt.1 hdist).2, min_le_right (κ - (u.marginal b).toReal)
        ((u.marginal a).toReal - κ)]
    have hκ'_pos : 0 < κ' := lt_of_le_of_lt ENNReal.toReal_nonneg hκ'_gt_b
    have hmb_lt : u.marginal b < ENNReal.ofReal κ' := by
      rw [← ENNReal.ofReal_toReal (u.marginal_lt_top_of_pos hb_pos).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hκ'_pos).2 hκ'_gt_b
    have hma_gt : ENNReal.ofReal κ' < u.marginal a := by
      have hma_pos : 0 < (u.marginal a).toReal := lt_trans hκ'_pos hκ'_lt_a
      rw [← ENNReal.ofReal_toReal (u.marginal_lt_top_of_pos ha_pos).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hma_pos).2 hκ'_lt_a
    have hinf' : u.marginalInf < ENNReal.ofReal κ' :=
      lt_trans (u.marginalInf_lt_marginal hb_pos) hmb_lt
    have hzero' : ENNReal.ofReal κ' < u.marginalAtZero :=
      lt_of_lt_of_le hma_gt ((u.marginal_antitone ha_pos.le).trans_eq u.marginal_zero)
    have hm_eq' : u.marginal (u.invMarginal (ENNReal.ofReal κ')) = ENNReal.ofReal κ' :=
      u.marginal_invMarginal_of_lt hinf' hzero'
    have hc'_pos : 0 < u.invMarginal (ENNReal.ofReal κ') :=
      u.invMarginal_pos_of_lt hinf' hzero'
    have ha_lt_c' : a < u.invMarginal (ENNReal.ofReal κ') := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hlt_a
      · rw [← hm_eq', heq] at hma_gt
        exact lt_irrefl _ hma_gt
      · have := u.marginal_strictAntiOn hc'_pos ha_pos hlt_a
        rw [hm_eq'] at this
        exact lt_asymm hma_gt this
    have hc'_lt_b : u.invMarginal (ENNReal.ofReal κ') < b := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hgt_b
      · rw [← hm_eq', heq] at hmb_lt
        exact lt_irrefl _ hmb_lt
      · have := u.marginal_strictAntiOn hb_pos hc'_pos hgt_b
        rw [hm_eq'] at this
        exact lt_asymm this hmb_lt
    rw [Real.dist_eq, abs_lt]
    have ha_bound : c₀ - ε / 2 ≤ a := le_max_right _ _
    dsimp only [b] at hc'_lt_b
    constructor <;> linarith

/-- Concavity lower bound `u 1 - deriv u c ≤ u c` for `c > 0`. -/
theorem eval_ge_eval_one_sub_deriv (u : UtilityFn) {c : ℝ} (hc : 0 < c) :
    u 1 - deriv u c ≤ u c := by
  rcases le_or_gt 1 c with h1c | hc1
  · have hu_mono : u 1 ≤ u c := by
      rcases eq_or_lt_of_le h1c with rfl | hlt
      · exact le_rfl
      · have hsub1 : Set.Icc (1 : ℝ) c ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
        obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope u hlt
          (u.differentiableOn_pos.continuousOn.mono hsub1)
          (u.differentiableOn_pos.mono (Set.Ioo_subset_Icc_self.trans hsub1))
        have hpos : 0 < (u c - u 1) / (c - 1) :=
          hξ ▸ u.deriv_pos (lt_trans zero_lt_one hξ_mem.1)
        have hsub : 0 < c - 1 := sub_pos.mpr hlt
        linarith [(div_pos_iff_of_pos_right hsub).mp hpos]
    linarith [u.deriv_pos hc]
  · have hsubc : Set.Icc c 1 ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hc hx.1
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope u hc1
      (u.differentiableOn_pos.continuousOn.mono hsubc)
      (u.differentiableOn_pos.mono (Set.Ioo_subset_Icc_self.trans hsubc))
    have hderiv_le : deriv u ξ ≤ deriv u c :=
      (u.deriv_strictAntiOn hc (lt_trans hc hξ_mem.1) hξ_mem.1).le
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
    have hdiff_le : u 1 - u c ≤ deriv u c * (1 - c) := by
      have hmul : (u 1 - u c) / (1 - c) * (1 - c) ≤ deriv u c * (1 - c) :=
        mul_le_mul_of_nonneg_right (hξ ▸ hderiv_le) h1c_pos.le
      rwa [div_mul_cancel₀ _ h1c_pos.ne'] at hmul
    have hprod_le : deriv u c * (1 - c) ≤ deriv u c := by
      nlinarith [u.deriv_pos hc]
    linarith

/-- Tangent upper bound on `(0, ∞)`: `u y - u x ≤ deriv u x * (y - x)` for all `x, y > 0`. -/
theorem sub_le_deriv_mul_sub_of_pos (u : UtilityFn) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    u y - u x ≤ deriv u x * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsub : Set.Icc x y ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le hx ht.1
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope u hxy
      (u.differentiableOn_pos.continuousOn.mono hsub)
      (u.differentiableOn_pos.mono (Set.Ioo_subset_Icc_self.trans hsub))
    have hderiv_le : deriv u ξ ≤ deriv u x :=
      (u.deriv_strictAntiOn hx (lt_trans hx hξ_mem.1) hξ_mem.1).le
    have hyx_pos : 0 < y - x := sub_pos.mpr hxy
    have hmul : (u y - u x) / (y - x) * (y - x) ≤ deriv u x * (y - x) :=
      mul_le_mul_of_nonneg_right (hξ ▸ hderiv_le) hyx_pos.le
    rwa [div_mul_cancel₀ _ hyx_pos.ne'] at hmul
  · simp
  · have hsub : Set.Icc y x ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le hy ht.1
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope u hyx
      (u.differentiableOn_pos.continuousOn.mono hsub)
      (u.differentiableOn_pos.mono (Set.Ioo_subset_Icc_self.trans hsub))
    have hx_le_deriv : deriv u x ≤ deriv u ξ :=
      (u.deriv_strictAntiOn (lt_trans hy hξ_mem.1) hx hξ_mem.2).le
    have hxy_pos : 0 < x - y := sub_pos.mpr hyx
    have hmul : deriv u x * (x - y) ≤ (u x - u y) / (x - y) * (x - y) :=
      mul_le_mul_of_nonneg_right (hξ ▸ hx_le_deriv) hxy_pos.le
    rw [div_mul_cancel₀ _ hxy_pos.ne'] at hmul
    linarith

/-- Linear upper bound `u y ≤ u 1 + deriv u 1 * (y - 1)` for all `y > 0`. -/
theorem le_linear_at_one_of_pos (u : UtilityFn) {y : ℝ} (hy : 0 < y) :
    u y ≤ u 1 + deriv u 1 * (y - 1) := by
  linarith [u.sub_le_deriv_mul_sub_of_pos zero_lt_one hy]

/-- When `marginalAtZero < ⊤`, `atZero` is finite (`u.atZero ≠ ⊥`). -/
theorem atZero_ne_bot_of_marginalAtZero_lt_top (u : UtilityFn)
    (hfin : u.marginalAtZero < ⊤) : u.atZero ≠ ⊥ := by
  intro hbot
  have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, u 1 - u.marginalAtZero.toReal ≤ u x := by
    intro x hx
    have h1 : u 1 - u x ≤ deriv u x * (1 - x) :=
      u.sub_le_deriv_mul_sub_of_pos hx.1 zero_lt_one
    have hd_le : deriv u x ≤ u.marginalAtZero.toReal := by
      have hle : ENNReal.ofReal (deriv u x) ≤ u.marginalAtZero :=
        le_iSup (fun y : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv u y.1)) ⟨x, hx.1⟩
      exact (ENNReal.toReal_mono hfin.ne hle).trans_eq'
        (ENNReal.toReal_ofReal (u.deriv_pos hx.1).le)
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
    have h1x_le : 1 - x ≤ 1 := by linarith [hx.1]
    have hprod : deriv u x * (1 - x) ≤ u.marginalAtZero.toReal := by
      nlinarith [u.deriv_pos hx.1]
    linarith
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ((u 1 - u.marginalAtZero.toReal : ℝ) : EReal) ≤ (u x : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact EReal.coe_le_coe_iff.2 (hbound x hx)
  have hlim : ((u 1 - u.marginalAtZero.toReal : ℝ) : EReal) ≤ u.atZero :=
    ge_of_tendsto u.continuousWithinAt_zero hev
  rw [hbot] at hlim
  exact (EReal.coe_ne_bot _) (le_bot_iff.1 hlim)

/-- Extended tangent inequality `u.eval y ≤ u.eval x + ((u.marginal x).toReal * (y - x) : EReal)`
for all `x, y ≥ 0` (requiring `x > 0` when `u.marginalAtZero = ⊤`). -/
theorem eval_le_eval_add_marginal_mul (u : UtilityFn) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx_pos : u.marginalAtZero = ⊤ → 0 < x) :
    u.eval y ≤ u.eval x + (((u.marginal x).toReal * (y - x) : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · have hfin : u.marginalAtZero < ⊤ := by
      by_contra! htop
      exact (lt_irrefl 0) (hx_pos (top_le_iff.1 htop))
    have hatZero_top : u.atZero ≠ ⊤ := by
      intro htop
      have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), (u z : EReal) ≤ ((u 1 : ℝ) : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
        have h1 : u 1 - u z ≥ deriv u 1 * (1 - z) := by
          linarith [u.sub_le_deriv_mul_sub_of_pos zero_lt_one hz.1]
        have hpos : 0 ≤ deriv u 1 * (1 - z) :=
          mul_nonneg (u.deriv_pos zero_lt_one).le (sub_pos.2 hz.2).le
        exact EReal.coe_le_coe_iff.2 (by linarith)
      have hlim := le_of_tendsto u.continuousWithinAt_zero hev
      rw [htop] at hlim
      exact (EReal.coe_ne_top _) (top_le_iff.1 hlim)
    have hatZero_bot := u.atZero_ne_bot_of_marginalAtZero_lt_top hfin
    rw [u.eval_zero, u.marginal_zero]
    rw [← EReal.coe_toReal hatZero_top hatZero_bot]
    rcases eq_or_lt_of_le hy with rfl | hy_gt
    · rw [u.eval_zero, ← EReal.coe_toReal hatZero_top hatZero_bot]
      simp
    · rw [← EReal.coe_add, u.eval_of_pos hy_gt, EReal.coe_le_coe_iff]
      have hlim : Tendsto (fun z : ℝ ↦ u z + u.marginalAtZero.toReal * (y - z))
          (𝓝[>] 0) (𝓝 (u.atZero.toReal + u.marginalAtZero.toReal * (y - 0))) := by
        have hz_real : Tendsto (fun z : ℝ ↦ u z) (𝓝[>] 0) (𝓝 u.atZero.toReal) :=
          (EReal.tendsto_toReal hatZero_top hatZero_bot).comp u.continuousWithinAt_zero
        exact hz_real.add ((tendsto_const_nhds (x := u.marginalAtZero.toReal)).mul
          ((tendsto_const_nhds (x := y)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)))
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hy_gt] with z hz
      have h1 := u.sub_le_deriv_mul_sub_of_pos hz.1 hy_gt
      have h2 : deriv u z ≤ u.marginalAtZero.toReal := by
        have hle : ENNReal.ofReal (deriv u z) ≤ u.marginalAtZero :=
          le_iSup (fun w : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv u w.1)) ⟨z, hz.1⟩
        exact (ENNReal.toReal_mono hfin.ne hle).trans_eq'
          (ENNReal.toReal_ofReal (u.deriv_pos hz.1).le)
      have hyz : 0 < y - z := sub_pos.2 hz.2
      nlinarith
  · rw [u.eval_of_pos hx_gt, u.marginal_of_pos hx_gt,
      ENNReal.toReal_ofReal (u.deriv_pos hx_gt).le]
    rcases eq_or_lt_of_le hy with rfl | hy_gt
    · by_cases hbot : u.atZero = ⊥
      · rw [u.eval_zero, hbot]
        exact bot_le
      · have htop : u.atZero ≠ ⊤ := by
          intro htop_eq
          have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), (u z : EReal) ≤ (u x : EReal) := by
            filter_upwards [Ioo_mem_nhdsGT hx_gt] with z hz
            have h1 := u.sub_le_deriv_mul_sub_of_pos hx_gt hz.1
            have hneg : deriv u x * (z - x) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (u.deriv_pos hx_gt).le (sub_nonpos.2 hz.2.le)
            exact EReal.coe_le_coe_iff.2 (by linarith)
          have hlim := le_of_tendsto u.continuousWithinAt_zero hev
          rw [htop_eq] at hlim
          exact (EReal.coe_ne_top _) (top_le_iff.1 hlim)
        rw [u.eval_zero, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hz_real : Tendsto (fun z : ℝ ↦ u z) (𝓝[>] 0) (𝓝 u.atZero.toReal) :=
          (EReal.tendsto_toReal htop hbot).comp u.continuousWithinAt_zero
        have hrhs : Tendsto (fun z : ℝ ↦ u x + deriv u x * (z - x))
            (𝓝[>] 0) (𝓝 (u x + deriv u x * (0 - x))) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul
            ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds))
        refine le_of_tendsto_of_tendsto hz_real hrhs ?_
        filter_upwards [Ioo_mem_nhdsGT hx_gt] with z hz
        linarith [u.sub_le_deriv_mul_sub_of_pos hx_gt hz.1]
    · rw [u.eval_of_pos hy_gt, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [u.sub_le_deriv_mul_sub_of_pos hx_gt hy_gt]

end UtilityFn

/-! ### Concrete CRRA and CARA Utility Instances -/

private lemma hasDerivAt_crraFun (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ if γ = 1 then Real.log x else x ^ (1 - γ) / (1 - γ))
      (c ^ (-γ)) c := by
  by_cases h1 : γ = 1
  · subst h1
    have hd : HasDerivAt (fun x : ℝ ↦ if (1 : ℝ) = 1 then Real.log x else x ^ (1 - 1) / (1 - 1))
        c⁻¹ c := by
      simpa using Real.hasDerivAt_log hc.ne'
    simpa [Real.rpow_neg_one] using hd
  · have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hd : HasDerivAt (fun x : ℝ ↦ if γ = 1 then Real.log x else x ^ (1 - γ) / (1 - γ))
        (((1 - γ) * c ^ ((1 - γ) - 1)) / (1 - γ)) c := by
      simpa [h1] using (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hc.ne')).div_const (1 - γ)
    rwa [mul_div_cancel_left₀ _ hne, sub_sub_cancel_left] at hd

/-- Constant relative risk aversion (CRRA) utility function with risk aversion
`γ > 0`: `u(c) = c^{1-γ}/(1-γ)` for `γ ≠ 1` and `u(c) = log c` for `γ = 1`. -/
noncomputable def crraUtility (γ : ℝ) (hγ : 0 < γ) : UtilityFn where
  toFun c := if γ = 1 then Real.log c else c ^ (1 - γ) / (1 - γ)
  atZero := if 1 ≤ γ then ⊥ else (0 : EReal)
  continuousWithinAt_zero := by
    by_cases h1 : γ = 1
    · subst h1
      simp only [↓reduceIte, le_refl]
      exact EReal.tendsto_coe_atBot.comp Real.tendsto_log_nhdsGT_zero
    · simp only [h1, ↓reduceIte]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hnot : ¬ (1 ≤ γ) := not_le.mpr hlt
        simp only [hnot, ↓reduceIte]
        have hpos : 0 < 1 - γ := sub_pos.mpr hlt
        have ht : Tendsto (fun c : ℝ ↦ c ^ (1 - γ) / (1 - γ))
            (𝓝[>] 0) (𝓝 (0 ^ (1 - γ) / (1 - γ))) :=
          ((Real.continuous_rpow_const hpos.le).continuousWithinAt).div_const (1 - γ)
        simpa [Real.zero_rpow hpos.ne', zero_div] using EReal.tendsto_coe.mpr ht
      · have hle : 1 ≤ γ := hgt.le
        simp only [hle, ↓reduceIte]
        have hneg : 1 - γ < 0 := sub_neg.mpr hgt
        have ht0 : Tendsto (fun c : ℝ ↦ c ^ (1 - γ)) (𝓝[>] 0) atTop := by
          refine ((tendsto_rpow_atTop (sub_pos.mpr hgt)).comp tendsto_inv_nhdsGT_zero).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [Function.comp_apply, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_sub]
        have ht : Tendsto (fun c : ℝ ↦ c ^ (1 - γ) / (1 - γ)) (𝓝[>] 0) atBot := by
          simp_rw [div_eq_mul_inv]
          exact Tendsto.atTop_mul_const_of_neg (inv_neg''.mpr hneg) ht0
        exact EReal.tendsto_coe_atBot.comp ht
  differentiableOn_pos :=
    fun _ hc ↦ (hasDerivAt_crraFun γ hc).differentiableAt.differentiableWithinAt
  deriv_differentiableOn_pos := by
    intro c hc
    refine ((Real.differentiableAt_rpow_const_of_ne (-γ)
      hc.ne').differentiableWithinAt.congr_of_eventuallyEq ?_ (hasDerivAt_crraFun γ hc).deriv)
    filter_upwards [eventually_nhdsWithin_of_forall fun _ hy ↦ hy] with y hy
    exact (hasDerivAt_crraFun γ hy).deriv
  deriv_pos := by
    intro c hc
    rw [(hasDerivAt_crraFun γ hc).deriv]
    exact Real.rpow_pos_of_pos hc (-γ)
  secondDeriv_neg := by
    intro c hc
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (-γ)) (-γ * c ^ (-γ - 1)) c :=
      Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hc.ne')
    have hd2' : HasDerivAt
        (deriv (fun t : ℝ ↦ if γ = 1 then Real.log t else t ^ (1 - γ) / (1 - γ)))
        (-γ * c ^ (-γ - 1)) c := by
      refine hd2.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hc] with x hx
      exact (hasDerivAt_crraFun γ hx).deriv
    rw [hd2'.deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.rpow_pos_of_pos hc (-γ - 1))
  deriv_lt_one_eventually := by
    have hlim : Tendsto (fun c : ℝ ↦ c ^ (-γ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hγ
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds zero_lt_one)]
      with c hc hlt
    rwa [(hasDerivAt_crraFun γ hc).deriv]

@[simp]
lemma crraUtility_deriv {γ : ℝ} (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) :
    deriv (crraUtility γ hγ) c = c ^ (-γ) :=
  (hasDerivAt_crraFun γ hc).deriv

@[simp]
lemma crraUtility_marginalAtZero {γ : ℝ} (hγ : 0 < γ) :
    (crraUtility γ hγ).marginalAtZero = ⊤ := by
  rw [UtilityFn.marginalAtZero_def, iSup_eq_top]
  intro b hb
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ⟨⟨1, zero_lt_one⟩, by simp⟩
  · lift b to NNReal using hb.ne
    have hb_nn : b ≠ 0 := fun h ↦ hb0 (by simp [h])
    have hb_pos : (0 : ℝ) < b := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb_nn)
    have hlim : Tendsto (fun c : ℝ ↦ c ^ (-γ)) (𝓝[>] 0) atTop := by
      refine ((tendsto_rpow_atTop hγ).comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Function.comp_apply, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    obtain ⟨c, hc_gt, hc_mem⟩ :=
      ((hlim.eventually (eventually_gt_atTop (b : ℝ))).and self_mem_nhdsWithin).exists
    refine ⟨⟨c, hc_mem⟩, ?_⟩
    rw [crraUtility_deriv hγ hc_mem, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hb_pos hc_gt)).2 hc_gt

@[simp]
lemma crraUtility_marginalInf {γ : ℝ} (hγ : 0 < γ) :
    (crraUtility γ hγ).marginalInf = 0 := by
  rw [UtilityFn.marginalInf_def, ← le_zero_iff, iInf_le_iff]
  intro b hb
  by_cases hbtop : b = ⊤
  · subst hbtop
    exact absurd (top_le_iff.mp (hb ⟨1, zero_lt_one⟩)) ENNReal.ofReal_ne_top
  · by_cases hb0 : b = 0
    · subst hb0
      exact le_rfl
    · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hbtop
      have hlim : Tendsto (fun c : ℝ ↦ c ^ (-γ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hγ
      obtain ⟨c, hc_pos, hc_lt⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hb_pos))).exists
      have hle : b ≤ ENNReal.ofReal (c ^ (-γ)) := by
        simpa [crraUtility_deriv hγ hc_pos] using hb ⟨c, hc_pos⟩
      have hlt : ENNReal.ofReal (c ^ (-γ)) < b := by
        rw [← ENNReal.ofReal_toReal hbtop]
        exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).2 hc_lt
      exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl b)

@[simp]
lemma crraUtility_invMarginal_ofReal {γ : ℝ} (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ) :
    (crraUtility γ hγ).invMarginal (ENNReal.ofReal κ) = κ ^ (-1 / γ) := by
  have hc_pos : 0 < κ ^ (-1 / γ) := Real.rpow_pos_of_pos hκ (-1 / γ)
  have hm : (crraUtility γ hγ).marginal (κ ^ (-1 / γ)) = ENNReal.ofReal κ := by
    rw [(crraUtility γ hγ).marginal_of_pos hc_pos, crraUtility_deriv hγ hc_pos,
      ← Real.rpow_mul hκ.le]
    have hexp : (-1 / γ) * (-γ) = 1 := by field_simp [hγ.ne']
    rw [hexp, Real.rpow_one]
  rw [← hm, (crraUtility γ hγ).invMarginal_marginal_of_pos hc_pos]

private lemma hasDerivAt_caraFun (α c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-α * t)) (α * Real.exp (-α * c)) c := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) c := by
    simpa using (hasDerivAt_id c).const_mul (-α)
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-α * t)) (0 - Real.exp (-α * c) * (-α)) c :=
    (hasDerivAt_const c (1 : ℝ)).sub h1.exp
  convert h2 using 1
  ring

/-- Constant absolute risk aversion (CARA) utility `u(c) = 1 - exp(-α c)` for `α > 0`, providing
a concrete utility instance with finite marginal utility at zero `u'(0) = α < ∞`. -/
noncomputable def caraUtility (α : ℝ) (hα : 0 < α) : UtilityFn where
  toFun c := 1 - Real.exp (-α * c)
  atZero := (0 : EReal)
  continuousWithinAt_zero := by
    have ht : Tendsto (fun c : ℝ ↦ 1 - Real.exp (-α * c))
        (𝓝[>] 0) (𝓝 (1 - Real.exp (-α * 0))) :=
      (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using EReal.tendsto_coe.mpr ht
  differentiableOn_pos :=
    fun c _ ↦ (hasDerivAt_caraFun α c).differentiableAt.differentiableWithinAt
  deriv_differentiableOn_pos := by
    have hderiv : deriv (fun c : ℝ ↦ 1 - Real.exp (-α * c)) =
        fun c : ℝ ↦ α * Real.exp (-α * c) :=
      funext (hasDerivAt_caraFun α · |>.deriv)
    rw [hderiv]
    exact fun _ _ ↦ ((differentiableAt_id.const_mul (-α)).exp.const_mul α).differentiableWithinAt
  deriv_pos := by
    intro c _
    rw [(hasDerivAt_caraFun α c).deriv]
    exact mul_pos hα (Real.exp_pos _)
  secondDeriv_neg := by
    intro c _
    have hderiv : deriv (fun t : ℝ ↦ 1 - Real.exp (-α * t)) =
        fun t : ℝ ↦ α * Real.exp (-α * t) :=
      funext (hasDerivAt_caraFun α · |>.deriv)
    rw [hderiv]
    have h1 : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) c := by
      simpa using (hasDerivAt_id c).const_mul (-α)
    have hd2 : HasDerivAt (fun t : ℝ ↦ α * Real.exp (-α * t))
        (-(α ^ 2 * Real.exp (-α * c))) c := by
      convert h1.exp.const_mul α using 1
      ring
    rw [hd2.deriv]
    exact neg_neg_of_pos (mul_pos (sq_pos_of_pos hα) (Real.exp_pos _))
  deriv_lt_one_eventually := by
    have hlim : Tendsto (fun c : ℝ ↦ α * Real.exp (-α * c)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun c : ℝ ↦ -α * c) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hα) tendsto_id
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with c hc
    rwa [(hasDerivAt_caraFun α c).deriv]

@[simp]
lemma caraUtility_marginalAtZero {α : ℝ} (hα : 0 < α) :
    (caraUtility α hα).marginalAtZero = ENNReal.ofReal α := by
  have hderiv : ∀ c : ℝ, deriv (caraUtility α hα) c = α * Real.exp (-α * c) :=
    fun c ↦ (hasDerivAt_caraFun α c).deriv
  rw [UtilityFn.marginalAtZero_def]
  refine le_antisymm (iSup_le fun ⟨c, hc⟩ ↦ ?_) ?_
  · rw [hderiv c]
    have hc_pos : 0 < c := hc
    have hle : -α * c ≤ 0 := by nlinarith
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hα.le (Real.exp_le_one_iff.mpr hle))
  · rw [← ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
    refine le_of_tendsto
      (f := fun c : ℝ ↦ ENNReal.ofReal (α * Real.exp (-α * c))) (x := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have hcont : Continuous (fun c : ℝ ↦ ENNReal.ofReal (α * Real.exp (-α * c))) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c hc
      rw [← hderiv c]
      exact le_iSup (fun y : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv (caraUtility α hα) y.1))
        ⟨c, hc⟩

/-! ## Positive and Negative Parts in `EReal` -/

/-- Positive part `x⁺ ∈ ℝ≥0∞` of an extended real number `x ∈ EReal`. -/
@[expose] noncomputable def erealPosPart (x : EReal) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal x.toReal

/-- Negative part `x⁻ = (-x)⁺ ∈ ℝ≥0∞` of an extended real number `x ∈ EReal`. -/
@[expose] noncomputable def erealNegPart (x : EReal) : ℝ≥0∞ :=
  erealPosPart (-x)

@[simp]
lemma erealPosPart_coe (r : ℝ) : erealPosPart (r : EReal) = ENNReal.ofReal r := by
  rw [erealPosPart]
  split_ifs with h
  · exact absurd h (EReal.coe_ne_top r)
  · rw [EReal.toReal_coe]

@[simp]
lemma erealNegPart_coe (r : ℝ) : erealNegPart (r : EReal) = ENNReal.ofReal (-r) := by
  rw [erealNegPart, ← EReal.coe_neg, erealPosPart_coe]

@[simp]
lemma erealPosPart_top : erealPosPart ⊤ = ⊤ := by
  simp [erealPosPart]

@[simp]
lemma erealPosPart_bot : erealPosPart ⊥ = 0 := by
  simp [erealPosPart]

@[simp]
lemma erealNegPart_bot : erealNegPart ⊥ = ⊤ := by
  simp [erealNegPart]

@[simp]
lemma erealNegPart_top : erealNegPart ⊤ = 0 := by
  simp [erealNegPart]

/-- Measurability of `erealPosPart`. -/
lemma measurable_erealPosPart : Measurable erealPosPart := by
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  exact ENNReal.continuous_ofReal.measurable.comp measurable_ereal_toReal

/-- Measurability of `erealNegPart`. -/
lemma measurable_erealNegPart : Measurable erealNegPart :=
  measurable_erealPosPart.comp measurable_neg

/-! ## Monotone Matrices, First-Order Stochastic Dominance, and Bayes Updating -/

section Matrices

variable {Z : Type*}

/-- A transition matrix `P` on a poset `Z` is monotone when `P *ᵥ h` is monotone for every
monotone function `h : Z → ℝ`. -/
@[expose] def IsMonotoneMatrix [Fintype Z] [PartialOrder Z] (P : Matrix Z Z ℝ) : Prop :=
  ∀ ⦃h : Z → ℝ⦄, Monotone h → Monotone (P *ᵥ h)

lemma isMonotoneMatrix_def [Fintype Z] [PartialOrder Z] (P : Matrix Z Z ℝ) :
    IsMonotoneMatrix P ↔ ∀ ⦃h : Z → ℝ⦄, Monotone h → Monotone (P *ᵥ h) := Iff.rfl

/-- First-order stochastic dominance `P ⪯ Q` between transition matrices on a poset `Z`: for every
monotone function `h : Z → ℝ` and state `z`, `(P *ᵥ h) z ≤ (Q *ᵥ h) z`. -/
@[expose] def FOSD [Fintype Z] [PartialOrder Z] (P Q : Matrix Z Z ℝ) : Prop :=
  ∀ ⦃h : Z → ℝ⦄, Monotone h → ∀ z, (P *ᵥ h) z ≤ (Q *ᵥ h) z

lemma fosd_def [Fintype Z] [PartialOrder Z] (P Q : Matrix Z Z ℝ) :
    FOSD P Q ↔ ∀ ⦃h : Z → ℝ⦄, Monotone h → ∀ z, (P *ᵥ h) z ≤ (Q *ᵥ h) z := Iff.rfl

/-- Reflexivity of first-order stochastic dominance. -/
theorem fosd_refl [Fintype Z] [PartialOrder Z] (P : Matrix Z Z ℝ) : FOSD P P :=
  fun _ _ _ ↦ le_rfl

/-- Transitivity of first-order stochastic dominance. -/
theorem fosd_trans [Fintype Z] [PartialOrder Z] {P Q R : Matrix Z Z ℝ}
    (hPQ : FOSD P Q) (hQR : FOSD Q R) : FOSD P R :=
  fun _ hh z ↦ (hPQ hh z).trans (hQR hh z)

/-- Construct a simplex point in `StdSimplex ℝ (Fin N)` from a weight vector `w : Fin N → ℝ`. -/
@[expose] noncomputable def mkSimplex {N : ℕ} (w : Fin N → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) : StdSimplex ℝ (Fin N) where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using hw_nonneg i
  total := by simpa [Finsupp.sum_fintype] using hw_sum

@[simp]
lemma mkSimplex_weights {N : ℕ} (w : Fin N → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (i : Fin N) :
    (mkSimplex w hw_nonneg hw_sum).weights i = w i := by
  simp [mkSimplex]

/-- Subjective transition matrix `P_θ = ∑ i, θ_i P_i` induced by belief `θ`. -/
@[expose] def subjectiveTransition {N : ℕ} (P : Fin N → Matrix Z Z ℝ)
    (θ : StdSimplex ℝ (Fin N)) : Matrix Z Z ℝ :=
  Matrix.of fun z z' ↦ ∑ i, θ.weights i * P i z z'

@[simp]
lemma subjectiveTransition_apply {N : ℕ} (P : Fin N → Matrix Z Z ℝ)
    (θ : StdSimplex ℝ (Fin N)) (z z' : Z) :
    subjectiveTransition P θ z z' = ∑ i, θ.weights i * P i z z' := rfl

/-- The subjective mixture `P_θ` of row-stochastic matrices is row-stochastic. -/
theorem isStochasticMatrix_subjectiveTransition [Fintype Z] {N : ℕ}
    (P : Fin N → Matrix Z Z ℝ) (hP : ∀ i, ProbabilityTheory.IsStochasticMatrix (P i))
    (θ : StdSimplex ℝ (Fin N)) :
    ProbabilityTheory.IsStochasticMatrix (subjectiveTransition P θ) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun z z' ↦ ?_, fun z ↦ ?_⟩
  · rw [subjectiveTransition_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (θ.weights_nonneg i) ((hP i).1 z z')
  · simp_rw [subjectiveTransition_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun i ↦ (hP i).2 z, mul_one, θ.total_of_fintype]

@[fun_prop]
theorem continuous_subjectiveTransition {N : ℕ} (P : Fin N → Matrix Z Z ℝ) (z z' : Z) :
    Continuous (fun θ : StdSimplex ℝ (Fin N) ↦ subjectiveTransition P θ z z') := by
  have hsum : Continuous (fun θ : StdSimplex ℝ (Fin N) ↦ ∑ i, θ.weights i * P i z z') := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((StdSimplex.continuous_weights_apply ℝ i).mul continuous_const).add ih
  exact hsum.congr fun θ ↦ (subjectiveTransition_apply P θ z z').symm

/-- Bayesian posterior belief update on `StdSimplex ℝ (Fin N)` after observing transition
`z ↦ z'`, returning `θ` on the zero-probability event `P_θ(z, z') = 0`. -/
@[expose] noncomputable def bayesUpdate {N : ℕ} (P : Fin N → Matrix Z Z ℝ)
    (hP : ∀ i, ∀ z z', 0 ≤ P i z z')
    (θ : StdSimplex ℝ (Fin N)) (z z' : Z) : StdSimplex ℝ (Fin N) :=
  if hpos : 0 < subjectiveTransition P θ z z' then
    mkSimplex (fun i ↦ θ.weights i * P i z z' / subjectiveTransition P θ z z')
      (fun i ↦ div_nonneg (mul_nonneg (θ.weights_nonneg i) (hP i z z')) hpos.le)
      (by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← subjectiveTransition_apply]
        exact mul_inv_cancel₀ hpos.ne')
  else θ

lemma bayesUpdate_of_pos {N : ℕ} (P : Fin N → Matrix Z Z ℝ)
    (hP : ∀ i, ∀ z z', 0 ≤ P i z z')
    {θ : StdSimplex ℝ (Fin N)} {z z' : Z}
    (hpos : 0 < subjectiveTransition P θ z z') (i : Fin N) :
    (bayesUpdate P hP θ z z').weights i =
      θ.weights i * P i z z' / subjectiveTransition P θ z z' := by
  rw [bayesUpdate]
  split_ifs
  rw [mkSimplex_weights]

lemma bayesUpdate_of_nonpos {N : ℕ} (P : Fin N → Matrix Z Z ℝ)
    (hP : ∀ i, ∀ z z', 0 ≤ P i z z')
    {θ : StdSimplex ℝ (Fin N)} {z z' : Z}
    (hnonpos : ¬ 0 < subjectiveTransition P θ z z') :
    bayesUpdate P hP θ z z' = θ := by
  rw [bayesUpdate, dite_eq_right hnonpos]

/-- Continuity of `bayesUpdate` at beliefs where `0 < P_θ(z, z')`. -/
theorem continuousAt_bayesUpdate_of_pos {N : ℕ} (P : Fin N → Matrix Z Z ℝ)
    (hP : ∀ i, ∀ z z', 0 ≤ P i z z')
    {θ : StdSimplex ℝ (Fin N)} {z z' : Z}
    (hpos : 0 < subjectiveTransition P θ z z') :
    ContinuousAt (fun θ' : StdSimplex ℝ (Fin N) ↦ bayesUpdate P hP θ' z z') θ := by
  have hev : ∀ᶠ θ' in 𝓝 θ, 0 < subjectiveTransition P θ' z z' :=
    (continuous_subjectiveTransition P z z').continuousAt.eventually (lt_mem_nhds hpos)
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin N)).continuousAt_iff,
    continuousAt_pi]
  intro i
  have hdiv : ContinuousAt
      (fun θ' : StdSimplex ℝ (Fin N) ↦
        θ'.weights i * P i z z' / subjectiveTransition P θ' z z') θ :=
    ((StdSimplex.continuous_weights_apply ℝ i).continuousAt.mul continuousAt_const).div
      (continuous_subjectiveTransition P z z').continuousAt hpos.ne'
  refine hdiv.congr ?_
  filter_upwards [hev] with θ' hθ'
  exact (bayesUpdate_of_pos P hP hθ' i).symm

/-- Scoped Borel measurable space on `StdSimplex ℝ (Fin N)`. -/
noncomputable scoped instance instMeasurableSpaceStdSimplex (N : ℕ) :
    MeasurableSpace (StdSimplex ℝ (Fin N)) :=
  borel (StdSimplex ℝ (Fin N))

/-- Scoped Borel space instance on `StdSimplex ℝ (Fin N)`. -/
scoped instance instBorelSpaceStdSimplex (N : ℕ) :
    BorelSpace (StdSimplex ℝ (Fin N)) :=
  ⟨rfl⟩

/-- Borel measurability of `bayesUpdate` with respect to `θ`. -/
theorem measurable_bayesUpdate {N : ℕ} (P : Fin N → Matrix Z Z ℝ)
    (hP : ∀ i, ∀ z z', 0 ≤ P i z z') (z z' : Z) :
    Measurable (fun θ : StdSimplex ℝ (Fin N) ↦ bayesUpdate P hP θ z z') := by
  have hemb := (StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin N)).measurableEmbedding
  rw [← hemb.measurable_comp_iff]
  refine Measurable.of_eval fun i ↦ ?_
  have hs : MeasurableSet {θ : StdSimplex ℝ (Fin N) | 0 < subjectiveTransition P θ z z'} :=
    measurableSet_lt measurable_const (continuous_subjectiveTransition P z z').measurable
  have h1 : Measurable (fun θ : StdSimplex ℝ (Fin N) ↦
      θ.weights i * P i z z' / subjectiveTransition P θ z z') :=
    ((StdSimplex.continuous_weights_apply ℝ i).measurable.mul measurable_const).div
      (continuous_subjectiveTransition P z z').measurable
  have h2 : Measurable (fun θ : StdSimplex ℝ (Fin N) ↦ θ.weights i) :=
    (StdSimplex.continuous_weights_apply ℝ i).measurable
  have hfun : (fun θ : StdSimplex ℝ (Fin N) ↦ (bayesUpdate P hP θ z z').weights i) =
      fun θ : StdSimplex ℝ (Fin N) ↦
        if 0 < subjectiveTransition P θ z z' then
          θ.weights i * P i z z' / subjectiveTransition P θ z z'
        else θ.weights i := by
    ext θ
    split_ifs with hpos
    · exact bayesUpdate_of_pos P hP hpos i
    · rw [bayesUpdate_of_nonpos P hP hpos]
  change Measurable (fun θ : StdSimplex ℝ (Fin N) ↦ (bayesUpdate P hP θ z z').weights i)
  rw [hfun]
  exact Measurable.ite hs h1 h2

end Matrices

end Papers.arxiv_2603_08663

end
