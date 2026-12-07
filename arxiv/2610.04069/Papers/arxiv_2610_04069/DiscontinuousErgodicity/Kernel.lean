module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Basic

/-!
# Parametric Transition Kernel with Discontinuous Ergodic Regime: Kernel Definition

Defines the parametric integer-valued Markov transition kernel `paramEscapeKernel θ` (`θ : ℝ`) on
`ℤ` from Section 1 (Proposition 1.1, `prop:no-continuity`, `sec-introduction.tex:136-153`) of
`arXiv:2610.04069v1`:

* At state `0`: `P_θ(-1 | 0) = P_θ(1 | 0) = 1 / 4` and `P_θ(0 | 0) = 1 / 2`.
* At every nonzero state `x ≠ 0`:
  `P_θ(x + sgn(x) | x) = 1 - 1 / (1 + |θ| x^2)` and `P_θ(0 | x) = 1 / (1 + |θ| x^2)`.

Proves the Markov kernel property for every `θ : ℝ`, elementary transition evaluations, and
continuity of `θ ↦ (paramEscapeKernel θ x).real B` and `θ ↦ (paramEscapeKernel θ x).real {y}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2610_04069

private lemma dirac_singleton_of_ne {a b : ℤ} (h : a ≠ b) :
    (Measure.dirac a : Measure ℤ) {b} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton b),
    Set.indicator_of_notMem (fun hab ↦ h (Set.mem_singleton_iff.mp hab))]

/-- **Parametric escape-or-reset transition kernel** `P_θ` on `ℤ` (`θ : ℝ`): from `0`, the chain
steps to `-1`, `0`, `1` with probabilities `1 / 4`, `1 / 2`, `1 / 4`; from `x ≠ 0`, the chain steps
outward to `x + x.sign` with probability `1 - 1 / (1 + |θ| * x^2)` and resets to `0` with
probability `1 / (1 + |θ| * x^2)`. -/
def paramEscapeKernel (θ : ℝ) : Kernel ℤ ℤ where
  toFun x :=
    if x = 0 then
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℤ) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℤ)
    else
      ENNReal.ofReal (1 - 1 / (1 + |θ| * (x : ℝ) ^ 2)) • Measure.dirac (x + x.sign) +
        ENNReal.ofReal (1 / (1 + |θ| * (x : ℝ) ^ 2)) • Measure.dirac (0 : ℤ)
  measurable' := measurable_of_countable _

/-- Definitional unfolding of `paramEscapeKernel`. -/
theorem paramEscapeKernel_def (θ : ℝ) (x : ℤ) :
    paramEscapeKernel θ x =
      if x = 0 then
        (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℤ) +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℤ)
      else
        ENNReal.ofReal (1 - 1 / (1 + |θ| * (x : ℝ) ^ 2)) • Measure.dirac (x + x.sign) +
          ENNReal.ofReal (1 / (1 + |θ| * (x : ℝ) ^ 2)) • Measure.dirac (0 : ℤ) := by rfl

/-- Transition distribution of `paramEscapeKernel θ` from the origin `0 : ℤ`. -/
@[simp, grind =]
theorem paramEscapeKernel_zero_state (θ : ℝ) :
    paramEscapeKernel θ 0 =
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℤ) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℤ) := by
  simp [paramEscapeKernel_def]

/-- Transition distribution of `paramEscapeKernel θ` from a nonzero integer `x ≠ 0`. -/
@[simp, grind =]
theorem paramEscapeKernel_ne_zero (θ : ℝ) {x : ℤ} (hx : x ≠ 0) :
    paramEscapeKernel θ x =
      ENNReal.ofReal (1 - 1 / (1 + |θ| * (x : ℝ) ^ 2)) • Measure.dirac (x + x.sign) +
        ENNReal.ofReal (1 / (1 + |θ| * (x : ℝ) ^ 2)) • Measure.dirac (0 : ℤ) := by
  simp [paramEscapeKernel_def, hx]

/-- At parameter `θ = 0`, every nonzero state `x ≠ 0` transitions deterministically to `0`. -/
theorem paramEscapeKernel_zero_param_ne_zero {x : ℤ} (hx : x ≠ 0) :
    paramEscapeKernel 0 x = Measure.dirac 0 := by
  simp [hx]

private lemma resetProb_pos (θ : ℝ) (x : ℤ) : 0 < 1 / (1 + |θ| * (x : ℝ) ^ 2) := by
  positivity

private lemma resetProb_le_one (θ : ℝ) (x : ℤ) : 1 / (1 + |θ| * (x : ℝ) ^ 2) ≤ 1 := by
  have hden : (1 : ℝ) ≤ 1 + |θ| * (x : ℝ) ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg (abs_nonneg θ) (sq_nonneg (x : ℝ)))
  exact div_le_one_of_le₀ hden (by positivity)

private lemma stepProb_nonneg (θ : ℝ) (x : ℤ) : 0 ≤ 1 - 1 / (1 + |θ| * (x : ℝ) ^ 2) :=
  sub_nonneg.mpr (resetProb_le_one θ x)

private lemma add_sign_ne_zero {x : ℤ} (hx : x ≠ 0) : x + x.sign ≠ 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt]; omega
  · rw [Int.sign_eq_one_of_pos hgt]; omega

private lemma one_fourth_add_half_add_one_fourth :
    (1 / 4 : ℝ≥0∞) + 1 / 2 + 1 / 4 = 1 := by
  apply (ENNReal.toReal_eq_one_iff _).mp
  have h4 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have h2 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h4, h2⟩) h4, ENNReal.toReal_add h4 h2]
  norm_num

/-- For every `θ : ℝ`, `paramEscapeKernel θ` is a Markov transition kernel on `ℤ`. -/
instance instIsMarkovKernelParamEscapeKernel (θ : ℝ) : IsMarkovKernel (paramEscapeKernel θ) where
  isProbabilityMeasure x := by
    constructor
    by_cases hx : x = 0
    · subst hx
      simp only [paramEscapeKernel_zero_state, _root_.add_apply, _root_.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      exact one_fourth_add_half_add_one_fourth
    · simp only [paramEscapeKernel_ne_zero θ hx, _root_.add_apply, _root_.smul_apply,
        measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (stepProb_nonneg θ x) (resetProb_pos θ x).le,
        sub_add_cancel, ENNReal.ofReal_one]

/-- Transition mass of `paramEscapeKernel θ` from `0` to `-1` in `ℝ≥0∞`. -/
@[grind =]
theorem paramEscapeKernel_zero_apply_neg_one (θ : ℝ) :
    paramEscapeKernel θ 0 {-1} = 1 / 4 := by
  simp

/-- Transition mass of `paramEscapeKernel θ` from `0` to `0` in `ℝ≥0∞`. -/
@[grind =]
theorem paramEscapeKernel_zero_apply_zero (θ : ℝ) :
    paramEscapeKernel θ 0 {0} = 1 / 2 := by
  simp

/-- Transition mass of `paramEscapeKernel θ` from `0` to `1` in `ℝ≥0∞`. -/
@[grind =]
theorem paramEscapeKernel_zero_apply_one (θ : ℝ) :
    paramEscapeKernel θ 0 {1} = 1 / 4 := by
  simp

/-- Real transition probability `(paramEscapeKernel θ 0).real {-1} = 1 / 4`. -/
@[grind =]
theorem paramEscapeKernel_zero_real_neg_one (θ : ℝ) :
    (paramEscapeKernel θ 0).real {-1} = 1 / 4 := by
  rw [Measure.real, paramEscapeKernel_zero_apply_neg_one]
  norm_num

/-- Real transition probability `(paramEscapeKernel θ 0).real {0} = 1 / 2`. -/
@[grind =]
theorem paramEscapeKernel_zero_real_zero (θ : ℝ) :
    (paramEscapeKernel θ 0).real {0} = 1 / 2 := by
  rw [Measure.real, paramEscapeKernel_zero_apply_zero]
  norm_num

/-- Real transition probability `(paramEscapeKernel θ 0).real {1} = 1 / 4`. -/
@[grind =]
theorem paramEscapeKernel_zero_real_one (θ : ℝ) :
    (paramEscapeKernel θ 0).real {1} = 1 / 4 := by
  rw [Measure.real, paramEscapeKernel_zero_apply_one]
  norm_num

/-- Normalization identity `4 * (paramEscapeKernel θ 0).real {-1} = 1`. -/
theorem four_mul_paramEscapeKernel_zero_real_neg_one (θ : ℝ) :
    4 * (paramEscapeKernel θ 0).real {-1} = 1 := by
  rw [paramEscapeKernel_zero_real_neg_one]
  norm_num

/-- Normalization identity `4 * (paramEscapeKernel θ 0).real {1} = 1`. -/
theorem four_mul_paramEscapeKernel_zero_real_one (θ : ℝ) :
    4 * (paramEscapeKernel θ 0).real {1} = 1 := by
  rw [paramEscapeKernel_zero_real_one]
  norm_num

/-- Normalization identity `2 * (paramEscapeKernel θ 0).real {0} = 1`. -/
theorem two_mul_paramEscapeKernel_zero_real_zero (θ : ℝ) :
    2 * (paramEscapeKernel θ 0).real {0} = 1 := by
  rw [paramEscapeKernel_zero_real_zero]
  norm_num

/-- Outward drift transition mass in `ℝ≥0∞` from `x ≠ 0` to `x + x.sign`. -/
theorem paramEscapeKernel_apply_step_of_ne_zero (θ : ℝ) {x : ℤ} (hx : x ≠ 0) :
    paramEscapeKernel θ x {x + x.sign} =
      ENNReal.ofReal (1 - 1 / (1 + |θ| * (x : ℝ) ^ 2)) := by
  rw [paramEscapeKernel_ne_zero θ hx, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
    dirac_singleton_of_ne (add_sign_ne_zero hx).symm, mul_one, mul_zero, add_zero]

/-- Reset transition mass in `ℝ≥0∞` from `x ≠ 0` to `0`. -/
theorem paramEscapeKernel_apply_zero_of_ne_zero (θ : ℝ) {x : ℤ} (hx : x ≠ 0) :
    paramEscapeKernel θ x {0} = ENNReal.ofReal (1 / (1 + |θ| * (x : ℝ) ^ 2)) := by
  rw [paramEscapeKernel_ne_zero θ hx, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, dirac_singleton_of_ne (add_sign_ne_zero hx),
    Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_zero, mul_one, zero_add]

/-- Real outward drift transition probability from `x ≠ 0` to `x + x.sign`. -/
@[grind =]
theorem paramEscapeKernel_real_step_of_ne_zero (θ : ℝ) {x : ℤ} (hx : x ≠ 0) :
    (paramEscapeKernel θ x).real {x + x.sign} = 1 - 1 / (1 + |θ| * (x : ℝ) ^ 2) := by
  rw [Measure.real, paramEscapeKernel_apply_step_of_ne_zero θ hx,
    ENNReal.toReal_ofReal (stepProb_nonneg θ x)]

/-- Real reset transition probability from `x ≠ 0` to `0`. -/
@[grind =]
theorem paramEscapeKernel_real_zero_of_ne_zero (θ : ℝ) {x : ℤ} (hx : x ≠ 0) :
    (paramEscapeKernel θ x).real {0} = 1 / (1 + |θ| * (x : ℝ) ^ 2) := by
  rw [Measure.real, paramEscapeKernel_apply_zero_of_ne_zero θ hx,
    ENNReal.toReal_ofReal (resetProb_pos θ x).le]

/-- Complementarity of the outward-step and reset transition probabilities from `x ≠ 0`. -/
theorem paramEscapeKernel_real_step_eq_one_sub_zero (θ : ℝ) {x : ℤ} (hx : x ≠ 0) :
    (paramEscapeKernel θ x).real {x + x.sign} = 1 - (paramEscapeKernel θ x).real {0} := by
  rw [paramEscapeKernel_real_step_of_ne_zero θ hx, paramEscapeKernel_real_zero_of_ne_zero θ hx]

/-- For every initial state `x : ℤ` and event `B : Set ℤ`, the transition probability
`θ ↦ (paramEscapeKernel θ x).real B` is continuous on `ℝ`. -/
theorem continuous_paramEscapeKernel_real (x : ℤ) (B : Set ℤ) :
    Continuous fun θ : ℝ ↦ (paramEscapeKernel θ x).real B := by
  by_cases hx : x = 0
  · subst hx
    have hconst : (fun θ : ℝ ↦ (paramEscapeKernel θ 0).real B) =
        fun _ ↦ (paramEscapeKernel 0 0).real B := by
      funext θ; simp [Measure.real]
    rw [hconst]
    exact continuous_const
  · have hform : (fun θ : ℝ ↦ (paramEscapeKernel θ x).real B) = fun θ : ℝ ↦
        (1 - 1 / (1 + |θ| * (x : ℝ) ^ 2)) * ((Measure.dirac (x + x.sign) B).toReal) +
          (1 / (1 + |θ| * (x : ℝ) ^ 2)) * ((Measure.dirac (0 : ℤ) B).toReal) := by
      funext θ
      rw [Measure.real, paramEscapeKernel_ne_zero θ hx, _root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (stepProb_nonneg θ x),
        ENNReal.toReal_ofReal (resetProb_pos θ x).le]
    rw [hform]
    have hden : Continuous fun θ : ℝ ↦ 1 + |θ| * (x : ℝ) ^ 2 :=
      continuous_const.add (continuous_abs.mul continuous_const)
    have hne : ∀ θ : ℝ, 1 + |θ| * (x : ℝ) ^ 2 ≠ 0 := fun θ ↦ by positivity
    have hreset : Continuous fun θ : ℝ ↦ 1 / (1 + |θ| * (x : ℝ) ^ 2) :=
      continuous_const.div hden hne
    exact ((continuous_const.sub hreset).mul continuous_const).add (hreset.mul continuous_const)

/-- For every pair of states `x, y : ℤ`, the singleton transition probability
`θ ↦ (paramEscapeKernel θ x).real {y}` is continuous on `ℝ`. -/
theorem continuous_paramEscapeKernel_real_singleton (x y : ℤ) :
    Continuous fun θ : ℝ ↦ (paramEscapeKernel θ x).real {y} :=
  continuous_paramEscapeKernel_real x {y}

end Papers.arxiv_2610_04069

end

end
