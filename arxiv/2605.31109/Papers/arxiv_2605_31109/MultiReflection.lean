module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.SingleReflection

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Reflection Scattering Kernel, Non-Negativity, and Normalisation

Construction of the multi-reflection global scattering kernel `multiReflectionKernel` via
ballistic intermediate collisions (`def:multi_reflection_scattering_kernel`), proof of
non-negativity (`lemma:nonnegativity_multi_refl`), Tonelli/monotone-convergence proof of
normalisation (`lemma:normalisation_multi_refl`) together with the `singleReflectionKernel`
bridge, and global reciprocity (`eq:reciprocity_general`) for the `n = 1` single-reflection term
under `HasTimeReversalSymmetry` (`lemma:reciprocity_multi_refl`, `n = 1` case), verified under
standard Lean axioms.

## Main declarations

- Ballistic intermediate collision kernel (`def:multi_reflection_scattering_kernel`):
  `collisionWeightENN`, `recollisionProbENN`, `recollisionProb`, `collisionStepENN`,
  `multiReflectionRawENN`, `multiReflectionTermENN`, `multiReflectionTerm`,
  `multiReflectionKernelENN`, `multiReflectionKernel`.
- Non-negativity (`lemma:nonnegativity_multi_refl`): `multiReflectionTerm_nonneg`,
  `multiReflectionKernel_nonneg`.
- Normalisation (`lemma:normalisation_multi_refl`): `HasShadowingIntegralCondition`,
  `recollisionProbENN_add_onePoint_eq_one_of_cond`, `HasEscapeLowerBound`,
  `HasEscapeLowerBoundOn`, `hasEscapeLowerBound_singleReflection`,
  `hasEscapeLowerBoundOn_singleReflection`, `normConstENN`, `remainderConstENN`,
  `normConstENN_add_remainderConstENN_succ`, `partialSum_normConstENN_add_remainderConstENN`,
  `remainderConstENN_le`, `lintegral_multiReflectionKernelENN_eq_one`,
  `multiReflectionKernel_normalised`, `multiReflectionKernel_normalisedOn`,
  `multiReflectionKernel_lintegral_eq_one_singleReflection`.
- Reciprocity (`lemma:reciprocity_multi_refl`, `n = 1` case & `eq:shadowing_condition_1`):
  `HasShadowingTimeReversalReciprocity`, `multiReflectionTermENN_zero_reciprocal`,
  `multiReflectionTerm_zero_reciprocal`.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 1752–3011):
  `\label{def:multi_reflection_scattering_kernel}`,
  `\label{lemma:reciprocity_multi_refl}` (`n = 1` term & `\label{eq:shadowing_condition_1}`),
  `\label{lemma:nonnegativity_multi_refl}`.

## Formalization Notes

- In `\label{def:multi_reflection_scattering_kernel}` (`sn-article.tex:1819-1825`), the formal
  differential list omits `v_{i_n}, r_{i_n}, t_{i_n}` (`dif v_{i_2}...dif v_{i_{n-1}}`, etc.),
  whereas the proof of `\label{lemma:normalisation_multi_refl}` (`sn-article.tex:2476-2526`)
  includes `dif φ_{i_n}` and uses the ballistic trajectory parameterization
  `φ_{i_k} = ballisticState φ_{r_{k-1}} τ_k` for `τ_k ∈ Set.Ici (0 : ℝ)`, which our definition
  follows.
- In `\label{eq:shadowing_single_scale_condition_3}` (`sn-article.tex:2407-2415`), the strict
  escape bound `> ε` cannot hold at zero incident velocity `v_i = 0` where
  `visibleFlux (pn 0) 0 = 0` and `singleReflectionKernel` vanishes; the non-vacuous bridge holds
  on incident states with `0 < visibleFlux (pn φi.2.1) φi.2.1`
  (`hasEscapeLowerBoundOn_singleReflection`).
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ### 1. Ballistic intermediate collision kernel (`def:multi_reflection_scattering_kernel`) -/

/-- Ballistic recollision hazard weight `S(φ_r + τ v_r, φ_r) f_φ(φ_r + τ v_r)` in `ℝ≥0∞`. -/
def collisionWeightENN (S : ShadowingSystem) (φr : PhaseState) (τ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (S.twoPoint (ballisticState φr τ) φr * S.hazard (ballisticState φr τ))

theorem collisionWeightENN_def (S : ShadowingSystem) (φr : PhaseState) (τ : ℝ) :
    collisionWeightENN S φr τ =
      ENNReal.ofReal (S.twoPoint (ballisticState φr τ) φr * S.hazard (ballisticState φr τ)) := by
  rw [collisionWeightENN]

theorem collisionWeightENN_ne_top (S : ShadowingSystem) (φr : PhaseState) (τ : ℝ) :
    collisionWeightENN S φr τ ≠ ⊤ := by
  rw [collisionWeightENN_def]; exact ENNReal.ofReal_ne_top

/-- Total recollision probability `𝒪(φ_r) = ∫_0^∞ S(φ_r + τ v_r, φ_r) f_φ(...) dτ` in `ℝ≥0∞`. -/
def recollisionProbENN (S : ShadowingSystem) (φr : PhaseState) : ℝ≥0∞ :=
  ∫⁻ τ in Set.Ici (0 : ℝ), collisionWeightENN S φr τ

theorem recollisionProbENN_def (S : ShadowingSystem) (φr : PhaseState) :
    recollisionProbENN S φr = ∫⁻ τ in Set.Ici (0 : ℝ), collisionWeightENN S φr τ := by
  rw [recollisionProbENN]

/-- Real-valued total recollision probability `𝒪(φ_r)` (`sn-article.tex:2424-2433`). -/
def recollisionProb (S : ShadowingSystem) (φr : PhaseState) : ℝ :=
  ∫ τ in Set.Ici (0 : ℝ), S.twoPoint (ballisticState φr τ) φr * S.hazard (ballisticState φr τ)

theorem recollisionProb_def (S : ShadowingSystem) (φr : PhaseState) :
    recollisionProb S φr =
      ∫ τ in Set.Ici (0 : ℝ),
        S.twoPoint (ballisticState φr τ) φr * S.hazard (ballisticState φr τ) := by
  rw [recollisionProb]

theorem recollisionProb_nonneg (S : ShadowingSystem) (φr : PhaseState) :
    0 ≤ recollisionProb S φr := by
  rw [recollisionProb_def]
  exact setIntegral_nonneg measurableSet_Ici fun τ _ ↦
    mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _)

/-- One ballistic intermediate flight and reflection step from `φ_r` to `φ'` in `ℝ≥0∞`. -/
def collisionStepENN (KK : PhaseKernel) (S : ShadowingSystem) (φr φ' : PhaseState) : ℝ≥0∞ :=
  ∫⁻ τ in Set.Ici (0 : ℝ),
    collisionWeightENN S φr τ * ENNReal.ofReal (KK (ballisticState φr τ) φ')

theorem collisionStepENN_def (KK : PhaseKernel) (S : ShadowingSystem) (φr φ' : PhaseState) :
    collisionStepENN KK S φr φ' =
      ∫⁻ τ in Set.Ici (0 : ℝ),
        collisionWeightENN S φr τ * ENNReal.ofReal (KK (ballisticState φr τ) φ') := by
  rw [collisionStepENN]

/-- Pre-escape `(n + 1)`-reflection transition weight in `ℝ≥0∞` (`n = 0` is 1 bounce). -/
def multiReflectionRawENN (KK : PhaseKernel) (S : ShadowingSystem) :
    ℕ → PhaseState → PhaseState → ℝ≥0∞
  | 0, φi, φr => ENNReal.ofReal (KK φi φr)
  | n + 1, φi, φr =>
      ∫⁻ φPrev : PhaseState,
        multiReflectionRawENN KK S n φi φPrev * collisionStepENN KK S φPrev φr

@[simp]
theorem multiReflectionRawENN_zero (KK : PhaseKernel) (S : ShadowingSystem)
    (φi φr : PhaseState) :
    multiReflectionRawENN KK S 0 φi φr = ENNReal.ofReal (KK φi φr) := by
  rw [multiReflectionRawENN]

@[simp]
theorem multiReflectionRawENN_succ (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ)
    (φi φr : PhaseState) :
    multiReflectionRawENN KK S (n + 1) φi φr =
      ∫⁻ φPrev : PhaseState,
        multiReflectionRawENN KK S n φi φPrev * collisionStepENN KK S φPrev φr := by
  rw [multiReflectionRawENN]

/-- Escaping `(n + 1)`-reflection term `𝒦_{K, n+1}(φ_i → φ_r)` in `ℝ≥0∞`. -/
def multiReflectionTermENN (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ)
    (φi φr : PhaseState) : ℝ≥0∞ :=
  multiReflectionRawENN KK S n φi φr * ENNReal.ofReal (S.onePoint φr)

theorem multiReflectionTermENN_def (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ)
    (φi φr : PhaseState) :
    multiReflectionTermENN KK S n φi φr =
      multiReflectionRawENN KK S n φi φr * ENNReal.ofReal (S.onePoint φr) := by
  rw [multiReflectionTermENN]

theorem multiReflectionTermENN_zero (KK : PhaseKernel) (S : ShadowingSystem)
    (φi φr : PhaseState) :
    multiReflectionTermENN KK S 0 φi φr =
      ENNReal.ofReal (KK φi φr) * ENNReal.ofReal (S.onePoint φr) := by
  rw [multiReflectionTermENN_def, multiReflectionRawENN_zero]

theorem multiReflectionTermENN_one (KK : PhaseKernel) (S : ShadowingSystem)
    (φi φr : PhaseState) :
    multiReflectionTermENN KK S 1 φi φr =
      (∫⁻ φPrev : PhaseState, ENNReal.ofReal (KK φi φPrev) * collisionStepENN KK S φPrev φr) *
        ENNReal.ofReal (S.onePoint φr) := by
  rw [multiReflectionTermENN_def, multiReflectionRawENN_succ]
  simp only [multiReflectionRawENN_zero]

/-- Real-valued `(n + 1)`-reflection term `𝒦_{K, n+1}(φ_i → φ_r)`. -/
def multiReflectionTerm (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ)
    (φi φr : PhaseState) : ℝ :=
  (multiReflectionTermENN KK S n φi φr).toReal

theorem multiReflectionTerm_def (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ)
    (φi φr : PhaseState) :
    multiReflectionTerm KK S n φi φr = (multiReflectionTermENN KK S n φi φr).toReal := by
  rw [multiReflectionTerm]

/-- Multi-reflection global scattering kernel `𝒦_{MK}` in `ℝ≥0∞`
(`def:multi_reflection_scattering_kernel`). -/
def multiReflectionKernelENN (KK : PhaseKernel) (S : ShadowingSystem)
    (φi φr : PhaseState) : ℝ≥0∞ :=
  ∑' n : ℕ, multiReflectionTermENN KK S n φi φr

theorem multiReflectionKernelENN_def (KK : PhaseKernel) (S : ShadowingSystem)
    (φi φr : PhaseState) :
    multiReflectionKernelENN KK S φi φr = ∑' n : ℕ, multiReflectionTermENN KK S n φi φr := by
  rw [multiReflectionKernelENN]

/-- Real-valued multi-reflection global scattering kernel `𝒦_{MK}`
(`def:multi_reflection_scattering_kernel`, `eq:multi_reflection_kernel`). -/
def multiReflectionKernel (KK : PhaseKernel) (S : ShadowingSystem) (φi φr : PhaseState) : ℝ :=
  (multiReflectionKernelENN KK S φi φr).toReal

theorem multiReflectionKernel_def (KK : PhaseKernel) (S : ShadowingSystem)
    (φi φr : PhaseState) :
    multiReflectionKernel KK S φi φr = (multiReflectionKernelENN KK S φi φr).toReal := by
  rw [multiReflectionKernel]

theorem multiReflectionTermENN_le_multiReflectionKernelENN (KK : PhaseKernel)
    (S : ShadowingSystem) (n : ℕ) (φi φr : PhaseState) :
    multiReflectionTermENN KK S n φi φr ≤ multiReflectionKernelENN KK S φi φr := by
  rw [multiReflectionKernelENN_def]
  exact le_tsum (fun m ↦ multiReflectionTermENN KK S m φi φr) n

theorem summable_multiReflectionTerm_of_lt_top {KK : PhaseKernel} {S : ShadowingSystem}
    {φi φr : PhaseState} (h : multiReflectionKernelENN KK S φi φr < ⊤) :
    Summable (fun n ↦ multiReflectionTerm KK S n φi φr) := by
  rw [multiReflectionKernelENN_def] at h
  have hne : (∑' n : ℕ, multiReflectionTermENN KK S n φi φr) ≠ ⊤ := h.ne
  exact ENNReal.summable_toReal hne

theorem multiReflectionKernel_eq_tsum_of_lt_top {KK : PhaseKernel} {S : ShadowingSystem}
    {φi φr : PhaseState} (h : multiReflectionKernelENN KK S φi φr < ⊤) :
    multiReflectionKernel KK S φi φr = ∑' n : ℕ, multiReflectionTerm KK S n φi φr := by
  rw [multiReflectionKernel_def, multiReflectionKernelENN_def]
  rw [multiReflectionKernelENN_def] at h
  have hne : ∀ n : ℕ, multiReflectionTermENN KK S n φi φr ≠ ⊤ := fun n ↦
    ((le_tsum (fun m ↦ multiReflectionTermENN KK S m φi φr) n).trans_lt h).ne
  simp_rw [multiReflectionTerm_def]
  exact ENNReal.tsum_toReal_eq hne

/-! ### 2. Non-negativity (`lemma:nonnegativity_multi_refl`) -/

theorem multiReflectionTerm_nonneg (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ)
    (φi φr : PhaseState) : 0 ≤ multiReflectionTerm KK S n φi φr := by
  rw [multiReflectionTerm_def]; exact ENNReal.toReal_nonneg

/-- Non-negativity of the multi-reflection scattering kernel
(`lemma:nonnegativity_multi_refl`). -/
theorem multiReflectionKernel_nonneg (KK : PhaseKernel) (S : ShadowingSystem) :
    IsNonneg (multiReflectionKernel KK S) := by
  rw [IsNonneg_iff]; intro φi φr; rw [multiReflectionKernel_def]; exact ENNReal.toReal_nonneg

/-! ### 3. Normalisation (`lemma:normalisation_multi_refl`) -/

/-- Integral identity `𝒪(φ_r) = 1 - 𝒮(φ_r)` for recollision probability
(`eq:shadowing_condition_2`). -/
def HasShadowingIntegralCondition (S : ShadowingSystem) : Prop :=
  ∀ φr : PhaseState,
    recollisionProb S φr = 1 - S.onePoint φr ∧
      IntegrableOn (fun τ ↦ S.twoPoint (ballisticState φr τ) φr * S.hazard (ballisticState φr τ))
        (Set.Ici (0 : ℝ))

theorem HasShadowingIntegralCondition_def (S : ShadowingSystem) :
    HasShadowingIntegralCondition S =
      (∀ φr : PhaseState,
        recollisionProb S φr = 1 - S.onePoint φr ∧
          IntegrableOn
            (fun τ ↦ S.twoPoint (ballisticState φr τ) φr * S.hazard (ballisticState φr τ))
            (Set.Ici (0 : ℝ))) := by
  rw [HasShadowingIntegralCondition]

theorem HasShadowingIntegralCondition_iff (S : ShadowingSystem) :
    HasShadowingIntegralCondition S ↔
      ∀ φr : PhaseState,
        recollisionProb S φr = 1 - S.onePoint φr ∧
          IntegrableOn
            (fun τ ↦ S.twoPoint (ballisticState φr τ) φr * S.hazard (ballisticState φr τ))
            (Set.Ici (0 : ℝ)) := by
  rw [HasShadowingIntegralCondition_def]

theorem recollisionProbENN_add_onePoint_eq_one_of_cond {S : ShadowingSystem}
    (hS : HasShadowingIntegralCondition S) (φr : PhaseState) :
    recollisionProbENN S φr + ENNReal.ofReal (S.onePoint φr) = 1 := by
  rcases (HasShadowingIntegralCondition_iff S).mp hS φr with ⟨heq, hint⟩
  have hlin : ENNReal.ofReal (recollisionProb S φr) = recollisionProbENN S φr := by
    rw [recollisionProb_def, recollisionProbENN_def]
    exact ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun τ ↦ mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _))
  rw [← hlin, heq, ← ENNReal.ofReal_add (sub_nonneg.mpr (S.onePoint_le_one φr))
    (S.onePoint_nonneg φr), sub_add_cancel, ENNReal.ofReal_one]

/-- Uniform single-reflection escape probability lower bound `ε` on all incident states
(`eq:shadowing_single_scale_condition_3`). -/
def HasEscapeLowerBound (KK : PhaseKernel) (S : ShadowingSystem) (ε : ℝ) : Prop :=
  ∀ φi : PhaseState,
    ENNReal.ofReal ε ≤
      ∫⁻ φr : PhaseState, ENNReal.ofReal (KK φi φr) * ENNReal.ofReal (S.onePoint φr)

theorem HasEscapeLowerBound_def (KK : PhaseKernel) (S : ShadowingSystem) (ε : ℝ) :
    HasEscapeLowerBound KK S ε =
      (∀ φi : PhaseState,
        ENNReal.ofReal ε ≤
          ∫⁻ φr : PhaseState, ENNReal.ofReal (KK φi φr) * ENNReal.ofReal (S.onePoint φr)) := by
  rw [HasEscapeLowerBound]

theorem HasEscapeLowerBound_iff (KK : PhaseKernel) (S : ShadowingSystem) (ε : ℝ) :
    HasEscapeLowerBound KK S ε ↔
      ∀ φi : PhaseState,
        ENNReal.ofReal ε ≤
          ∫⁻ φr : PhaseState, ENNReal.ofReal (KK φi φr) * ENNReal.ofReal (S.onePoint φr) := by
  rw [HasEscapeLowerBound_def]

/-- Single-reflection escape probability lower bound `ε` restricted to incident locus `P`. -/
def HasEscapeLowerBoundOn (KK : PhaseKernel) (S : ShadowingSystem) (P : PhaseState → Prop)
    (ε : ℝ) : Prop :=
  ∀ φi : PhaseState, P φi →
    ENNReal.ofReal ε ≤
      ∫⁻ φr : PhaseState, ENNReal.ofReal (KK φi φr) * ENNReal.ofReal (S.onePoint φr)

theorem HasEscapeLowerBoundOn_def (KK : PhaseKernel) (S : ShadowingSystem) (P : PhaseState → Prop)
    (ε : ℝ) :
    HasEscapeLowerBoundOn KK S P ε =
      (∀ φi : PhaseState, P φi →
        ENNReal.ofReal ε ≤
          ∫⁻ φr : PhaseState, ENNReal.ofReal (KK φi φr) * ENNReal.ofReal (S.onePoint φr)) := by
  rw [HasEscapeLowerBoundOn]

theorem HasEscapeLowerBoundOn_iff (KK : PhaseKernel) (S : ShadowingSystem) (P : PhaseState → Prop)
    (ε : ℝ) :
    HasEscapeLowerBoundOn KK S P ε ↔
      ∀ φi : PhaseState, P φi →
        ENNReal.ofReal ε ≤
          ∫⁻ φr : PhaseState, ENNReal.ofReal (KK φi φr) * ENNReal.ofReal (S.onePoint φr) := by
  rw [HasEscapeLowerBoundOn_def]

/-- `(n + 1)`-reflection normalisation constant `𝒩_{K, n+1}(φ_i)` in `ℝ≥0∞`. -/
def normConstENN (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ) (φi : PhaseState) : ℝ≥0∞ :=
  ∫⁻ φr : PhaseState, multiReflectionTermENN KK S n φi φr

theorem normConstENN_def (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ) (φi : PhaseState) :
    normConstENN KK S n φi = ∫⁻ φr : PhaseState, multiReflectionTermENN KK S n φi φr := by
  rw [normConstENN]

/-- `(n + 1)`-reflection recollision remainder `ℛ_{K, n+1}(φ_i)` in `ℝ≥0∞`. -/
def remainderConstENN (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ) (φi : PhaseState) :
    ℝ≥0∞ :=
  ∫⁻ φr : PhaseState, multiReflectionRawENN KK S n φi φr * recollisionProbENN S φr

theorem remainderConstENN_def (KK : PhaseKernel) (S : ShadowingSystem) (n : ℕ)
    (φi : PhaseState) :
    remainderConstENN KK S n φi =
      ∫⁻ φr : PhaseState, multiReflectionRawENN KK S n φi φr * recollisionProbENN S φr := by
  rw [remainderConstENN]

private theorem continuous_ballisticState :
    Continuous (fun p : PhaseState × ℝ ↦ ballisticState p.1 p.2) := by
  have heq : (fun p : PhaseState × ℝ ↦ ballisticState p.1 p.2) =
      fun p ↦ (p.1.1 + p.2 • p.1.2.1, p.1.2.1, p.1.2.2 + p.2) := by
    ext1 p; exact ballisticState_def p.1 p.2
  rw [heq]
  exact (continuous_fst.comp continuous_fst).add
    (continuous_snd.smul (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    |>.prodMk ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).add continuous_snd))

private theorem measurable_ballisticState :
    Measurable (fun p : PhaseState × ℝ ↦ ballisticState p.1 p.2) :=
  continuous_ballisticState.measurable

private theorem measurable_collisionWeightENN {S : ShadowingSystem}
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hSf : Measurable S.hazard) :
    Measurable (Function.uncurry (collisionWeightENN S)) := by
  have heq : Function.uncurry (collisionWeightENN S) = fun p : PhaseState × ℝ ↦
      ENNReal.ofReal (S.twoPoint (ballisticState p.1 p.2) p.1 *
        S.hazard (ballisticState p.1 p.2)) := by
    ext1 p; exact collisionWeightENN_def S p.1 p.2
  rw [heq]
  exact ENNReal.measurable_ofReal.comp
    ((hS2.comp (measurable_ballisticState.prodMk measurable_fst)).mul
      (hSf.comp measurable_ballisticState))

private theorem measurable_recollisionProbENN {S : ShadowingSystem}
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hSf : Measurable S.hazard) :
    Measurable (recollisionProbENN S) := by
  have heq : recollisionProbENN S = fun φr ↦
      ∫⁻ τ : ℝ, Function.uncurry (collisionWeightENN S) (φr, τ)
        ∂(volume.restrict (Set.Ici (0 : ℝ))) := by
    ext φr; exact recollisionProbENN_def S φr
  rw [heq]
  exact (measurable_collisionWeightENN hS2 hSf).lintegral_prod_right'

private theorem measurable_collisionStepENN_integrand {KK : PhaseKernel} {S : ShadowingSystem}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hSf : Measurable S.hazard) :
    Measurable (fun q : (PhaseState × PhaseState) × ℝ ↦
      collisionWeightENN S q.1.1 q.2 * ENNReal.ofReal (KK (ballisticState q.1.1 q.2) q.1.2)) := by
  have hcw : Measurable (fun q : (PhaseState × PhaseState) × ℝ ↦
      collisionWeightENN S q.1.1 q.2) :=
    (measurable_collisionWeightENN hS2 hSf).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hbal : Measurable (fun q : (PhaseState × PhaseState) × ℝ ↦
      ballisticState q.1.1 q.2) :=
    measurable_ballisticState.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact hcw.mul (ENNReal.measurable_ofReal.comp (hKK.comp (hbal.prodMk
    (measurable_snd.comp measurable_fst))))

private theorem measurable_collisionStepENN {KK : PhaseKernel} {S : ShadowingSystem}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hSf : Measurable S.hazard) :
    Measurable (Function.uncurry (collisionStepENN KK S)) := by
  have heq : Function.uncurry (collisionStepENN KK S) = fun p : PhaseState × PhaseState ↦
      ∫⁻ τ : ℝ, collisionWeightENN S p.1 τ * ENNReal.ofReal (KK (ballisticState p.1 τ) p.2)
        ∂(volume.restrict (Set.Ici (0 : ℝ))) := by
    ext1 p; exact collisionStepENN_def KK S p.1 p.2
  rw [heq]
  exact (measurable_collisionStepENN_integrand hKK hS2 hSf).lintegral_prod_right'

private theorem measurable_multiReflectionRawENN {KK : PhaseKernel} {S : ShadowingSystem}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hSf : Measurable S.hazard) :
    ∀ (n : ℕ) (φi : PhaseState), Measurable (multiReflectionRawENN KK S n φi)
  | 0, φi => by
    have heq : multiReflectionRawENN KK S 0 φi = fun φr ↦ ENNReal.ofReal (KK φi φr) := by
      ext φr; exact multiReflectionRawENN_zero KK S φi φr
    rw [heq]
    exact ENNReal.measurable_ofReal.comp (hKK.comp (measurable_const.prodMk measurable_id))
  | n + 1, φi => by
    have ih := measurable_multiReflectionRawENN hKK hS2 hSf n φi
    have hstep := measurable_collisionStepENN hKK hS2 hSf
    have heq : multiReflectionRawENN KK S (n + 1) φi = fun φr ↦
        ∫⁻ φPrev : PhaseState, multiReflectionRawENN KK S n φi φPrev *
          collisionStepENN KK S φPrev φr := by
      ext φr; exact multiReflectionRawENN_succ KK S n φi φr
    rw [heq]
    exact (((ih.comp measurable_snd).mul
      (hstep.comp (measurable_snd.prodMk measurable_fst))).lintegral_prod_right')

private theorem measurable_multiReflectionTermENN {KK : PhaseKernel} {S : ShadowingSystem}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (n : ℕ) (φi : PhaseState) :
    Measurable (multiReflectionTermENN KK S n φi) := by
  have heq : multiReflectionTermENN KK S n φi = fun φr ↦
      multiReflectionRawENN KK S n φi φr * ENNReal.ofReal (S.onePoint φr) := by
    ext φr; exact multiReflectionTermENN_def KK S n φi φr
  rw [heq]
  exact (measurable_multiReflectionRawENN hKK hS2 hSf n φi).mul
    (ENNReal.measurable_ofReal.comp hS1)

private theorem measurable_multiReflectionKernelENN {KK : PhaseKernel} {S : ShadowingSystem}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (φi : PhaseState) :
    Measurable (multiReflectionKernelENN KK S φi) := by
  have heq : multiReflectionKernelENN KK S φi = fun φr ↦
      ∑' n : ℕ, multiReflectionTermENN KK S n φi φr := by
    ext φr; exact multiReflectionKernelENN_def KK S φi φr
  rw [heq]
  exact Measurable.tsum (fun n ↦ measurable_multiReflectionTermENN hKK hS2 hS1 hSf n φi)

private theorem zeroOutside_multiReflectionRawENN {KK : PhaseKernel} {S : ShadowingSystem}
    {P : PhaseState → Prop}
    (hP_bal : ∀ φ τ, 0 ≤ τ → P φ → P (ballisticState φ τ))
    (hP_closed : (∀ᵐ φ' : PhaseState, P φ') ∨ (∀ φ φ', P φ → ¬ P φ' → KK φ φ' ≤ 0))
    {φi : PhaseState} (hPi : P φi) :
    ∀ n : ℕ, ∀ᵐ φr : PhaseState, multiReflectionRawENN KK S n φi φr = 0 ∨ P φr := by
  rcases hP_closed with hae | hzero
  · intro n
    exact hae.mono fun φr hPr ↦ Or.inr hPr
  · suffices hpt : ∀ (n : ℕ) (φr : PhaseState),
        multiReflectionRawENN KK S n φi φr = 0 ∨ P φr from
      fun n ↦ ae_of_all _ (hpt n)
    intro n
    induction n with
    | zero =>
      intro φr
      by_cases hPr : P φr
      · exact Or.inr hPr
      · left; rw [multiReflectionRawENN_zero, ENNReal.ofReal_eq_zero]
        exact hzero φi φr hPi hPr
    | succ n ih =>
      intro φr
      by_cases hPr : P φr
      · exact Or.inr hPr
      · left
        rw [multiReflectionRawENN_succ]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun φPrev ↦ ?_)
        rcases ih φPrev with h0 | hPrev
        · simp [h0]
        · have hstep0 : collisionStepENN KK S φPrev φr = 0 := by
            rw [collisionStepENN_def]
            refine lintegral_eq_zero_of_ae_eq_zero ?_
            filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
            have hbal : P (ballisticState φPrev τ) := hP_bal φPrev τ hτ hPrev
            have hKK0 : ENNReal.ofReal (KK (ballisticState φPrev τ) φr) = 0 :=
              ENNReal.ofReal_eq_zero.mpr (hzero _ _ hbal hPr)
            simp [hKK0]
          simp [hstep0]

private theorem lintegral_collisionStepENN_eq {KK : PhaseKernel} {S : ShadowingSystem}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hSf : Measurable S.hazard)
    {φPrev : PhaseState}
    (hNorm : ∀ τ : ℝ, 0 ≤ τ →
      ∫⁻ φr : PhaseState, ENNReal.ofReal (KK (ballisticState φPrev τ) φr) = 1) :
    ∫⁻ φr : PhaseState, collisionStepENN KK S φPrev φr = recollisionProbENN S φPrev := by
  simp_rw [collisionStepENN_def]
  have haem : AEMeasurable (Function.uncurry fun φr τ ↦
      collisionWeightENN S φPrev τ * ENNReal.ofReal (KK (ballisticState φPrev τ) φr))
      ((volume : Measure PhaseState).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    have hm : Measurable (fun p : PhaseState × ℝ ↦
        collisionWeightENN S φPrev p.2 * ENNReal.ofReal (KK (ballisticState φPrev p.2) p.1)) :=
      ((measurable_collisionWeightENN hS2 hSf).comp (measurable_const.prodMk measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp
          (hKK.comp ((measurable_ballisticState.comp
            (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)))
    exact hm.aemeasurable
  rw [MeasureTheory.lintegral_lintegral_swap haem]
  rw [recollisionProbENN_def]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  rw [lintegral_const_mul' _ _ (collisionWeightENN_ne_top S φPrev τ), hNorm τ hτ, mul_one]

private theorem lintegral_collisionStepENN_mul_recollisionProbENN_le {KK : PhaseKernel}
    {S : ShadowingSystem} (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hSf : Measurable S.hazard)
    {φPrev : PhaseState} {c : ℝ≥0∞}
    (hRem : ∀ τ : ℝ, 0 ≤ τ →
      (∫⁻ φr : PhaseState,
        ENNReal.ofReal (KK (ballisticState φPrev τ) φr) * recollisionProbENN S φr) ≤ c) :
    (∫⁻ φr : PhaseState, collisionStepENN KK S φPrev φr * recollisionProbENN S φr) ≤
      recollisionProbENN S φPrev * c := by
  have hrecoll := measurable_recollisionProbENN hS2 hSf
  have hm_sub : Measurable (fun p : PhaseState × ℝ ↦
      collisionWeightENN S φPrev p.2 * ENNReal.ofReal (KK (ballisticState φPrev p.2) p.1) *
        recollisionProbENN S p.1) :=
    (((measurable_collisionWeightENN hS2 hSf).comp (measurable_const.prodMk measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp
        (hKK.comp ((measurable_ballisticState.comp
          (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)))).mul
      (hrecoll.comp measurable_fst)
  have heq : (fun φr : PhaseState ↦ collisionStepENN KK S φPrev φr * recollisionProbENN S φr) =
      fun φr ↦ ∫⁻ τ in Set.Ici (0 : ℝ),
        collisionWeightENN S φPrev τ * ENNReal.ofReal (KK (ballisticState φPrev τ) φr) *
          recollisionProbENN S φr := by
    ext φr
    rw [collisionStepENN_def, ← lintegral_mul_const _ (by
      exact ((measurable_collisionWeightENN hS2 hSf).comp
        (measurable_const.prodMk measurable_id)).mul (ENNReal.measurable_ofReal.comp
          (hKK.comp ((measurable_ballisticState.comp
            (measurable_const.prodMk measurable_id)).prodMk measurable_const))))]
  rw [heq, MeasureTheory.lintegral_lintegral_swap hm_sub.aemeasurable]
  calc
    (∫⁻ τ in Set.Ici (0 : ℝ),
      ∫⁻ φr : PhaseState,
        collisionWeightENN S φPrev τ * ENNReal.ofReal (KK (ballisticState φPrev τ) φr) *
          recollisionProbENN S φr)
      = ∫⁻ τ in Set.Ici (0 : ℝ), collisionWeightENN S φPrev τ *
          ∫⁻ φr : PhaseState,
            ENNReal.ofReal (KK (ballisticState φPrev τ) φr) * recollisionProbENN S φr := by
        refine lintegral_congr_ae (ae_of_all _ fun τ ↦ ?_)
        simp_rw [mul_assoc]
        exact lintegral_const_mul' _ _ (collisionWeightENN_ne_top S φPrev τ)
    _ ≤ ∫⁻ τ in Set.Ici (0 : ℝ), collisionWeightENN S φPrev τ * c := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
        exact mul_le_mul_right (hRem τ hτ) _
    _ = recollisionProbENN S φPrev * c := by
        rw [recollisionProbENN_def]
        exact lintegral_mul_const (f := fun τ ↦ collisionWeightENN S φPrev τ) c
          ((measurable_collisionWeightENN hS2 hSf).comp (measurable_const.prodMk measurable_id))

private theorem normConstENN_zero_add_remainderConstENN_zero {KK : PhaseKernel}
    {S : ShadowingSystem} (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    {φi : PhaseState} (hKK_norm : ∫⁻ φr : PhaseState, ENNReal.ofReal (KK φi φr) = 1) :
    normConstENN KK S 0 φi + remainderConstENN KK S 0 φi = 1 := by
  rw [normConstENN_def, remainderConstENN_def]
  rw [← lintegral_add_left (measurable_multiReflectionTermENN hKK hS2 hS1 hSf 0 φi)]
  have heq : (fun φr : PhaseState ↦ multiReflectionTermENN KK S 0 φi φr +
      multiReflectionRawENN KK S 0 φi φr * recollisionProbENN S φr) =
      fun φr ↦ ENNReal.ofReal (KK φi φr) := by
    ext φr
    rw [multiReflectionTermENN_zero, multiReflectionRawENN_zero, ← mul_add,
      add_comm (ENNReal.ofReal (S.onePoint φr)),
      recollisionProbENN_add_onePoint_eq_one_of_cond hS_cond φr, mul_one]
  rw [heq, hKK_norm]

/-- Inductive conservation law `𝒩_{K, n+2}(φ_i) + ℛ_{K, n+2}(φ_i) = ℛ_{K, n+1}(φ_i)`
on a ballistic-invariant reflection locus `P` (`sn-article.tex:2644-2750`). -/
theorem normConstENN_add_remainderConstENN_succ_on {KK : PhaseKernel} {S : ShadowingSystem}
    {P : PhaseState → Prop} (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, P φ → ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (hP_bal : ∀ φ τ, 0 ≤ τ → P φ → P (ballisticState φ τ))
    (hP_closed : (∀ᵐ φ' : PhaseState, P φ') ∨ (∀ φ φ', P φ → ¬ P φ' → KK φ φ' ≤ 0))
    (n : ℕ) {φi : PhaseState} (hPi : P φi) :
    normConstENN KK S (n + 1) φi + remainderConstENN KK S (n + 1) φi =
      remainderConstENN KK S n φi := by
  rw [normConstENN_def, remainderConstENN_def]
  rw [← lintegral_add_left (measurable_multiReflectionTermENN hKK hS2 hS1 hSf (n + 1) φi)]
  have heq1 : (fun φr : PhaseState ↦ multiReflectionTermENN KK S (n + 1) φi φr +
      multiReflectionRawENN KK S (n + 1) φi φr * recollisionProbENN S φr) =
      fun φr ↦ multiReflectionRawENN KK S (n + 1) φi φr := by
    ext φr
    rw [multiReflectionTermENN_def, ← mul_add, add_comm (ENNReal.ofReal (S.onePoint φr)),
      recollisionProbENN_add_onePoint_eq_one_of_cond hS_cond φr, mul_one]
  rw [heq1]
  simp_rw [multiReflectionRawENN_succ]
  have hm_swap : Measurable (Function.uncurry fun φr φPrev : PhaseState ↦
      multiReflectionRawENN KK S n φi φPrev * collisionStepENN KK S φPrev φr) :=
    ((measurable_multiReflectionRawENN hKK hS2 hSf n φi).comp measurable_snd).mul
      ((measurable_collisionStepENN hKK hS2 hSf).comp (measurable_snd.prodMk measurable_fst))
  rw [MeasureTheory.lintegral_lintegral_swap hm_swap.aemeasurable]
  have heq2 : (fun φPrev : PhaseState ↦ ∫⁻ φr : PhaseState,
      multiReflectionRawENN KK S n φi φPrev * collisionStepENN KK S φPrev φr) =
      fun φPrev ↦ multiReflectionRawENN KK S n φi φPrev *
        ∫⁻ φr : PhaseState, collisionStepENN KK S φPrev φr := by
    ext φPrev
    exact lintegral_const_mul _ ((measurable_collisionStepENN hKK hS2 hSf).comp
      (measurable_const.prodMk measurable_id))
  rw [heq2, remainderConstENN_def]
  refine lintegral_congr_ae ?_
  filter_upwards [zeroOutside_multiReflectionRawENN hP_bal hP_closed hPi n] with φPrev hPrev
  rcases hPrev with h0 | hPprev
  · rw [h0, zero_mul, zero_mul]
  · rw [lintegral_collisionStepENN_eq hKK hS2 hSf
      (fun τ hτ ↦ hKK_norm _ (hP_bal φPrev τ hτ hPprev))]

/-- Global inductive conservation law `𝒩_{K, n+2}(φ_i) + ℛ_{K, n+2}(φ_i) = ℛ_{K, n+1}(φ_i)`
(`sn-article.tex:2644-2750`). -/
theorem normConstENN_add_remainderConstENN_succ {KK : PhaseKernel} {S : ShadowingSystem}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (n : ℕ) (φi : PhaseState) :
    normConstENN KK S (n + 1) φi + remainderConstENN KK S (n + 1) φi =
      remainderConstENN KK S n φi :=
  normConstENN_add_remainderConstENN_succ_on (P := fun _ ↦ True) hKK hS2 hS1 hSf hS_cond
    (fun φ _ ↦ hKK_norm φ) (fun _ _ _ _ ↦ trivial) (Or.inl (ae_of_all _ fun _ ↦ trivial)) n
    trivial

/-- Partial sum conservation identity (`eq:induction_normalisation`) on locus `P`. -/
theorem partialSum_normConstENN_add_remainderConstENN_on {KK : PhaseKernel} {S : ShadowingSystem}
    {P : PhaseState → Prop} (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, P φ → ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (hP_bal : ∀ φ τ, 0 ≤ τ → P φ → P (ballisticState φ τ))
    (hP_closed : (∀ᵐ φ' : PhaseState, P φ') ∨ (∀ φ φ', P φ → ¬ P φ' → KK φ φ' ≤ 0))
    (M : ℕ) {φi : PhaseState} (hPi : P φi) :
    (∑ k ∈ Finset.range (M + 1), normConstENN KK S k φi) + remainderConstENN KK S M φi = 1 := by
  induction M with
  | zero =>
    simpa using normConstENN_zero_add_remainderConstENN_zero hKK hS2 hS1 hSf hS_cond
      (hKK_norm φi hPi)
  | succ M ih =>
    rw [Finset.sum_range_succ, add_assoc,
      normConstENN_add_remainderConstENN_succ_on hKK hS2 hS1 hSf hS_cond hKK_norm hP_bal
        hP_closed M hPi]
    exact ih

/-- Global partial sum conservation identity (`eq:induction_normalisation`). -/
theorem partialSum_normConstENN_add_remainderConstENN {KK : PhaseKernel} {S : ShadowingSystem}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (M : ℕ) (φi : PhaseState) :
    (∑ k ∈ Finset.range (M + 1), normConstENN KK S k φi) + remainderConstENN KK S M φi = 1 :=
  partialSum_normConstENN_add_remainderConstENN_on (P := fun _ ↦ True) hKK hS2 hS1 hSf hS_cond
    (fun φ _ ↦ hKK_norm φ) (fun _ _ _ _ ↦ trivial) (Or.inl (ae_of_all _ fun _ ↦ trivial)) M
    trivial

/-- Geometric decay bound `ℛ_{K, M+1}(φ_i) ≤ (1 - ε)^{M+1}` on locus `P`. -/
theorem remainderConstENN_le_on {KK : PhaseKernel} {S : ShadowingSystem}
    {P : PhaseState → Prop} {ε : ℝ} (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, P φ → ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (hP_bal : ∀ φ τ, 0 ≤ τ → P φ → P (ballisticState φ τ))
    (hP_closed : (∀ᵐ φ' : PhaseState, P φ') ∨ (∀ φ φ', P φ → ¬ P φ' → KK φ φ' ≤ 0))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hEsc : HasEscapeLowerBoundOn KK S P ε) :
    ∀ (M : ℕ) {φi : PhaseState}, P φi →
      remainderConstENN KK S M φi ≤ ENNReal.ofReal ((1 - ε) ^ (M + 1)) := by
  have hbase : ∀ φi : PhaseState, P φi →
      remainderConstENN KK S 0 φi ≤ ENNReal.ofReal (1 - ε) := by
    intro φi hPi
    have hsum : normConstENN KK S 0 φi + remainderConstENN KK S 0 φi = 1 :=
      normConstENN_zero_add_remainderConstENN_zero hKK hS2 hS1 hSf hS_cond (hKK_norm φi hPi)
    have hlb : ENNReal.ofReal ε ≤ normConstENN KK S 0 φi := by
      rw [normConstENN_def]
      simpa only [multiReflectionTermENN_zero] using
        (HasEscapeLowerBoundOn_iff KK S P ε).mp hEsc φi hPi
    have hle : ENNReal.ofReal ε + remainderConstENN KK S 0 φi ≤
        ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := by
      calc
        ENNReal.ofReal ε + remainderConstENN KK S 0 φi
          ≤ normConstENN KK S 0 φi + remainderConstENN KK S 0 φi := by gcongr
        _ = 1 := hsum
        _ = ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := by
          rw [← ENNReal.ofReal_add hε_pos.le (sub_nonneg.mpr hε_le), add_sub_cancel,
            ENNReal.ofReal_one]
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  intro M
  induction M with
  | zero =>
    intro φi hPi
    simpa only [zero_add, pow_one] using hbase φi hPi
  | succ M ih =>
    intro φi hPi
    rw [remainderConstENN_def]
    simp_rw [multiReflectionRawENN_succ]
    have hrecoll := measurable_recollisionProbENN hS2 hSf
    have hm_sub : Measurable (Function.uncurry fun φr φPrev : PhaseState ↦
        multiReflectionRawENN KK S M φi φPrev * collisionStepENN KK S φPrev φr *
          recollisionProbENN S φr) :=
      (((measurable_multiReflectionRawENN hKK hS2 hSf M φi).comp measurable_snd).mul
        ((measurable_collisionStepENN hKK hS2 hSf).comp
          (measurable_snd.prodMk measurable_fst))).mul (hrecoll.comp measurable_fst)
    have heq : (fun φr : PhaseState ↦
        (∫⁻ φPrev : PhaseState,
          multiReflectionRawENN KK S M φi φPrev * collisionStepENN KK S φPrev φr) *
        recollisionProbENN S φr) =
        fun φr ↦ ∫⁻ φPrev : PhaseState,
          multiReflectionRawENN KK S M φi φPrev * collisionStepENN KK S φPrev φr *
            recollisionProbENN S φr := by
      ext φr
      exact (lintegral_mul_const (f := fun φPrev ↦
        multiReflectionRawENN KK S M φi φPrev * collisionStepENN KK S φPrev φr)
        (recollisionProbENN S φr)
        ((measurable_multiReflectionRawENN hKK hS2 hSf M φi).mul
          ((measurable_collisionStepENN hKK hS2 hSf).comp
            (measurable_id.prodMk measurable_const)))).symm
    rw [heq, MeasureTheory.lintegral_lintegral_swap hm_sub.aemeasurable]
    have heq2 : (fun φPrev : PhaseState ↦ ∫⁻ φr : PhaseState,
        multiReflectionRawENN KK S M φi φPrev * collisionStepENN KK S φPrev φr *
          recollisionProbENN S φr) =
        fun φPrev ↦ multiReflectionRawENN KK S M φi φPrev *
          ∫⁻ φr : PhaseState, collisionStepENN KK S φPrev φr * recollisionProbENN S φr := by
      ext φPrev
      simp_rw [mul_assoc]
      exact lintegral_const_mul _ (((measurable_collisionStepENN hKK hS2 hSf).comp
        (measurable_const.prodMk measurable_id)).mul hrecoll)
    rw [heq2]
    have hle_step : (∫⁻ φPrev : PhaseState, multiReflectionRawENN KK S M φi φPrev *
          ∫⁻ φr : PhaseState, collisionStepENN KK S φPrev φr * recollisionProbENN S φr) ≤
        ∫⁻ φPrev : PhaseState, multiReflectionRawENN KK S M φi φPrev *
          (recollisionProbENN S φPrev * ENNReal.ofReal (1 - ε)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [zeroOutside_multiReflectionRawENN hP_bal hP_closed hPi M] with φPrev hPrev
      rcases hPrev with h0 | hPprev
      · rw [h0, zero_mul, zero_mul]
      · refine mul_le_mul_right ?_ _
        refine lintegral_collisionStepENN_mul_recollisionProbENN_le hKK hS2 hSf fun τ hτ ↦ ?_
        simpa only [remainderConstENN_def, multiReflectionRawENN_zero] using
          hbase (ballisticState φPrev τ) (hP_bal φPrev τ hτ hPprev)
    refine hle_step.trans ?_
    have heq3 : (∫⁻ φPrev : PhaseState, multiReflectionRawENN KK S M φi φPrev *
        (recollisionProbENN S φPrev * ENNReal.ofReal (1 - ε))) =
        remainderConstENN KK S M φi * ENNReal.ofReal (1 - ε) := by
      simp_rw [← mul_assoc]
      rw [lintegral_mul_const (f := fun φPrev ↦
          multiReflectionRawENN KK S M φi φPrev * recollisionProbENN S φPrev)
        (ENNReal.ofReal (1 - ε))
        ((measurable_multiReflectionRawENN hKK hS2 hSf M φi).mul hrecoll), remainderConstENN_def]
    rw [heq3, pow_succ, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hε_le) _)]
    exact mul_le_mul_left (ih hPi) _

/-- Global geometric decay bound `ℛ_{K, M+1}(φ_i) ≤ (1 - ε)^{M+1}`
(`sn-article.tex:2844-2916`). -/
theorem remainderConstENN_le {KK : PhaseKernel} {S : ShadowingSystem} {ε : ℝ}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hEsc : HasEscapeLowerBound KK S ε)
    (M : ℕ) (φi : PhaseState) :
    remainderConstENN KK S M φi ≤ ENNReal.ofReal ((1 - ε) ^ (M + 1)) :=
  remainderConstENN_le_on (P := fun _ ↦ True) hKK hS2 hS1 hSf hS_cond (fun φ _ ↦ hKK_norm φ)
    (fun _ _ _ _ ↦ trivial) (Or.inl (ae_of_all _ fun _ ↦ trivial)) hε_pos hε_le
    (fun φi _ ↦ (HasEscapeLowerBound_iff KK S ε).mp hEsc φi) M trivial

/-- `ℝ≥0∞` normalisation of `multiReflectionKernelENN` on a locus `P`. -/
theorem lintegral_multiReflectionKernelENN_eq_one_on {KK : PhaseKernel} {S : ShadowingSystem}
    {P : PhaseState → Prop} {ε : ℝ} (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, P φ → ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (hP_bal : ∀ φ τ, 0 ≤ τ → P φ → P (ballisticState φ τ))
    (hP_closed : (∀ᵐ φ' : PhaseState, P φ') ∨ (∀ φ φ', P φ → ¬ P φ' → KK φ φ' ≤ 0))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hEsc : HasEscapeLowerBoundOn KK S P ε)
    {φi : PhaseState} (hPi : P φi) :
    ∫⁻ φr : PhaseState, multiReflectionKernelENN KK S φi φr ∂volume = 1 := by
  simp_rw [multiReflectionKernelENN_def]
  rw [lintegral_tsum
    (fun n ↦ (measurable_multiReflectionTermENN hKK hS2 hS1 hSf n φi).aemeasurable)]
  simp_rw [← normConstENN_def]
  have hsum_tendsto : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 1), normConstENN KK S k φi)
      atTop (nhds (∑' n : ℕ, normConstENN KK S n φi)) :=
    ((CompleteLattice.summable).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hrem_tendsto : Tendsto (fun M : ℕ ↦ remainderConstENN KK S M φi) atTop (nhds 0) := by
    have hpow : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((1 - ε) ^ (M + 1))) atTop (nhds 0) := by
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε_le)
          (sub_lt_self 1 hε_pos)).comp (tendsto_add_atTop_nat 1))
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ ↦ bot_le)
      (fun M ↦ remainderConstENN_le_on hKK hS2 hS1 hSf hS_cond hKK_norm hP_bal hP_closed
        hε_pos hε_le hEsc M hPi)
  have hadd := hsum_tendsto.add hrem_tendsto
  have hconst : (fun M : ℕ ↦
      (∑ k ∈ Finset.range (M + 1), normConstENN KK S k φi) + remainderConstENN KK S M φi) =
      fun _ ↦ 1 :=
    funext fun M ↦ partialSum_normConstENN_add_remainderConstENN_on hKK hS2 hS1 hSf hS_cond
      hKK_norm hP_bal hP_closed M hPi
  rw [hconst] at hadd
  simpa only [add_zero] using tendsto_nhds_unique hadd tendsto_const_nhds

/-- Global `ℝ≥0∞` normalisation of `multiReflectionKernelENN`
(`lemma:normalisation_multi_refl`). -/
theorem lintegral_multiReflectionKernelENN_eq_one {KK : PhaseKernel} {S : ShadowingSystem}
    {ε : ℝ} (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hEsc : HasEscapeLowerBound KK S ε) (φi : PhaseState) :
    ∫⁻ φr : PhaseState, multiReflectionKernelENN KK S φi φr ∂volume = 1 :=
  lintegral_multiReflectionKernelENN_eq_one_on (P := fun _ ↦ True) hKK hS2 hS1 hSf hS_cond
    (fun φ _ ↦ hKK_norm φ) (fun _ _ _ _ ↦ trivial) (Or.inl (ae_of_all _ fun _ ↦ trivial))
    hε_pos hε_le (fun φi _ ↦ (HasEscapeLowerBound_iff KK S ε).mp hEsc φi) trivial

private theorem integrable_and_integral_eq_one_of_lintegral_eq_one {KK : PhaseKernel}
    {S : ShadowingSystem} (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) {φi : PhaseState}
    (hlin : ∫⁻ φr : PhaseState, multiReflectionKernelENN KK S φi φr ∂volume = 1) :
    Integrable (multiReflectionKernel KK S φi) ∧
      ∫ φr : PhaseState, multiReflectionKernel KK S φi φr = 1 := by
  have hm_enn : Measurable (multiReflectionKernelENN KK S φi) :=
    measurable_multiReflectionKernelENN hKK hS2 hS1 hSf φi
  have hae_lt : ∀ᵐ φr : PhaseState, multiReflectionKernelENN KK S φi φr < ⊤ :=
    ae_lt_top hm_enn (by rw [hlin]; exact ENNReal.one_ne_top)
  have hm_real : Measurable (multiReflectionKernel KK S φi) := by
    have heq : multiReflectionKernel KK S φi = fun φr ↦
        (multiReflectionKernelENN KK S φi φr).toReal := by
      ext φr; exact multiReflectionKernel_def KK S φi φr
    rw [heq]; exact hm_enn.ennreal_toReal
  have hfin : HasFiniteIntegral (multiReflectionKernel KK S φi) volume := by
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun φr : PhaseState ↦ ‖multiReflectionKernel KK S φi φr‖ₑ) =ᵐ[volume]
        multiReflectionKernelENN KK S φi := by
      filter_upwards [hae_lt] with φr hlt
      rw [multiReflectionKernel_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hlt.ne]
    rw [lintegral_congr_ae heq, hlin]
    exact ENNReal.one_lt_top
  have hint : Integrable (multiReflectionKernel KK S φi) := ⟨hm_real.aestronglyMeasurable, hfin⟩
  have hofReal : ENNReal.ofReal (∫ φr : PhaseState, multiReflectionKernel KK S φi φr) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun φr ↦ (multiReflectionKernel_nonneg KK S).apply φi φr)]
    have heq : (fun φr : PhaseState ↦ ENNReal.ofReal (multiReflectionKernel KK S φi φr))
        =ᵐ[volume] multiReflectionKernelENN KK S φi := by
      filter_upwards [hae_lt] with φr hlt
      rw [multiReflectionKernel_def, ENNReal.ofReal_toReal hlt.ne]
    rw [lintegral_congr_ae heq, hlin]
  exact ⟨hint, ENNReal.ofReal_eq_one.mp hofReal⟩

/-- Scoped normalisation of `multiReflectionKernel` on locus `P`
(`lemma:normalisation_multi_refl`). -/
theorem multiReflectionKernel_normalisedOn {KK : PhaseKernel} {S : ShadowingSystem}
    {P : PhaseState → Prop} {ε : ℝ} (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, P φ → ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (hP_bal : ∀ φ τ, 0 ≤ τ → P φ → P (ballisticState φ τ))
    (hP_closed : (∀ᵐ φ' : PhaseState, P φ') ∨ (∀ φ φ', P φ → ¬ P φ' → KK φ φ' ≤ 0))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hEsc : HasEscapeLowerBoundOn KK S P ε) :
    IsNormalisedOn (multiReflectionKernel KK S) P := by
  rw [IsNormalisedOn_iff]; intro φi hPi
  exact integrable_and_integral_eq_one_of_lintegral_eq_one hKK hS2 hS1 hSf
    (lintegral_multiReflectionKernelENN_eq_one_on hKK hS2 hS1 hSf hS_cond hKK_norm hP_bal
      hP_closed hε_pos hε_le hEsc hPi)

/-- Global normalisation of `multiReflectionKernel` (`lemma:normalisation_multi_refl`). -/
theorem multiReflectionKernel_normalised {KK : PhaseKernel} {S : ShadowingSystem} {ε : ℝ}
    (hKK : Measurable (Function.uncurry KK))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hKK_norm : ∀ φ : PhaseState, ∫⁻ φ' : PhaseState, ENNReal.ofReal (KK φ φ') = 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hEsc : HasEscapeLowerBound KK S ε) :
    IsNormalised (multiReflectionKernel KK S) := by
  rw [IsNormalised_iff]; intro φi
  exact integrable_and_integral_eq_one_of_lintegral_eq_one hKK hS2 hS1 hSf
    (lintegral_multiReflectionKernelENN_eq_one hKK hS2 hS1 hSf hS_cond hKK_norm hε_pos hε_le
      hEsc φi)

/-! ### 3b. Single-reflection kernel bridges (`eq:shadowing_single_scale_condition_3`) -/

/-- Scoped escape-probability lower bound bridge for `singleReflectionKernel KL pn` from
`eq:shadowing_single_scale_condition_3` (`sn-article.tex:2408-2416`) with `S_L = 1`. -/
theorem hasEscapeLowerBoundOn_singleReflection {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {S : ShadowingSystem} {P : PhaseState → Prop} {ε : ℝ}
    (hKL_nn : IsNonneg KL) (hKL_norm : IsNormalised KL)
    (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hS_meas : AEStronglyMeasurable S.onePoint volume)
    (haesm : ∀ φi : PhaseState, P φi →
      AEStronglyMeasurable (Function.uncurry (singleReflectionIntegrand KL pn φi))
        ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3)))
    (hcond : ∀ φi : PhaseState, P φi → ε < ∫ φr : PhaseState,
      (∫ nL : KineticTransport.UnitSphere 3,
        singleReflectionIntegrand KL pn φi φr nL ∂(KineticTransport.sphereMeasure 3)) *
        S.onePoint φr) :
    HasEscapeLowerBoundOn (singleReflectionKernel KL pn) S P ε := by
  rw [HasEscapeLowerBoundOn_iff]; intro φi hPi
  have hint_prod := integrable_singleReflectionKernel_prod_of_aesm hKL_nn hKL_norm hpn_nn hpn_int
    (haesm φi hPi)
  have hint_k : Integrable (singleReflectionKernel KL pn φi) :=
    singleReflectionKernel_integrable hint_prod
  have hint_mul : Integrable (fun φr : PhaseState ↦
      singleReflectionKernel KL pn φi φr * S.onePoint φr) := by
    have h := hint_k.bdd_mul hS_meas (ae_of_all _ fun φr ↦ by
      rw [Real.norm_of_nonneg (S.onePoint_nonneg φr)]; exact S.onePoint_le_one φr)
    exact h.congr (ae_of_all _ fun φr ↦ mul_comm _ _)
  have hlt : ε < ∫ φr : PhaseState, singleReflectionKernel KL pn φi φr * S.onePoint φr := by
    simpa only [← singleReflectionKernel_def KL pn φi] using hcond φi hPi
  have hnn : ∀ φr : PhaseState,
      0 ≤ singleReflectionKernel KL pn φi φr * S.onePoint φr := fun φr ↦
    mul_nonneg ((singleReflectionKernel_nonneg hKL_nn hpn_nn).apply φi φr) (S.onePoint_nonneg φr)
  calc
    ENNReal.ofReal ε
      ≤ ENNReal.ofReal (∫ φr : PhaseState, singleReflectionKernel KL pn φi φr * S.onePoint φr) :=
        ENNReal.ofReal_le_ofReal hlt.le
    _ = ∫⁻ φr : PhaseState,
          ENNReal.ofReal (singleReflectionKernel KL pn φi φr * S.onePoint φr) :=
        ofReal_integral_eq_lintegral_ofReal hint_mul (ae_of_all _ hnn)
    _ = ∫⁻ φr : PhaseState,
          ENNReal.ofReal (singleReflectionKernel KL pn φi φr) * ENNReal.ofReal (S.onePoint φr) :=
        lintegral_congr_ae (ae_of_all _ fun φr ↦ by
          dsimp only
          rw [ENNReal.ofReal_mul ((singleReflectionKernel_nonneg hKL_nn hpn_nn).apply φi φr)])

/-- Escape-probability lower bound bridge for `singleReflectionKernel KL pn` from
`eq:shadowing_single_scale_condition_3` (`sn-article.tex:2408-2416`) with `S_L = 1`. -/
theorem hasEscapeLowerBound_singleReflection {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {S : ShadowingSystem} {ε : ℝ}
    (hKL_nn : IsNonneg KL) (hKL_norm : IsNormalised KL)
    (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hS_meas : AEStronglyMeasurable S.onePoint volume)
    (haesm : ∀ φi : PhaseState,
      AEStronglyMeasurable (Function.uncurry (singleReflectionIntegrand KL pn φi))
        ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3)))
    (hcond : ∀ φi : PhaseState, ε < ∫ φr : PhaseState,
      (∫ nL : KineticTransport.UnitSphere 3,
        singleReflectionIntegrand KL pn φi φr nL ∂(KineticTransport.sphereMeasure 3)) *
        S.onePoint φr) :
    HasEscapeLowerBound (singleReflectionKernel KL pn) S ε := by
  rw [HasEscapeLowerBound_iff]; intro φi
  exact (HasEscapeLowerBoundOn_iff _ _ (fun _ ↦ True) _).mp
    (hasEscapeLowerBoundOn_singleReflection hKL_nn hKL_norm hpn_nn hpn_int hS_meas
      (fun φ _ ↦ haesm φ) (fun φ _ ↦ hcond φ)) φi trivial

private theorem ae_phaseState_vel_ne_zero : ∀ᵐ φ : PhaseState, φ.2.1 ≠ 0 := by
  rw [ae_iff]
  have heq : {φ : PhaseState | ¬φ.2.1 ≠ 0} =
      Set.univ ×ˢ (({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.univ) := by
    ext φ; simp
  rw [heq, Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    measure_singleton, zero_mul, mul_zero]

private theorem measurable_singleReflectionKernel_of_integrand {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    (hm : Measurable (fun p : (PhaseState × PhaseState) × KineticTransport.UnitSphere 3 ↦
      singleReflectionIntegrand KL pn p.1.1 p.1.2 p.2)) :
    Measurable (Function.uncurry (singleReflectionKernel KL pn)) := by
  have heq : Function.uncurry (singleReflectionKernel KL pn) = fun q : PhaseState × PhaseState ↦
      ∫ nL : KineticTransport.UnitSphere 3, singleReflectionIntegrand KL pn q.1 q.2 nL
        ∂(KineticTransport.sphereMeasure 3) := by
    ext1 q; exact singleReflectionKernel_def KL pn q.1 q.2
  rw [heq]
  have hs : StronglyMeasurable (Function.uncurry
      fun (nL : KineticTransport.UnitSphere 3) (q : PhaseState × PhaseState) ↦
        singleReflectionIntegrand KL pn q.1 q.2 nL) :=
    (hm.comp measurable_swap).stronglyMeasurable
  exact hs.integral_prod_left.measurable

private theorem aesm_singleReflectionIntegrand_of_meas {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    (hm : Measurable (fun p : (PhaseState × PhaseState) × KineticTransport.UnitSphere 3 ↦
      singleReflectionIntegrand KL pn p.1.1 p.1.2 p.2))
    (φi : PhaseState) :
    AEStronglyMeasurable (Function.uncurry (singleReflectionIntegrand KL pn φi))
      ((volume : Measure PhaseState).prod (KineticTransport.sphereMeasure 3)) :=
  (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable

/-- `ℝ≥0∞` normalisation of the multi-reflection kernel built from `singleReflectionKernel` at any
incident state with positive visible flux (`lemma:normalisation_multi_refl`). -/
theorem multiReflectionKernel_lintegral_eq_one_singleReflection {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {S : ShadowingSystem} {ε : ℝ}
    (hKL_nn : IsNonneg KL) (hKL_norm : IsNormalised KL)
    (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hQ_nz : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → 0 < visibleFlux (pn v) v)
    (h_integrand_meas : Measurable
      (fun p : (PhaseState × PhaseState) × KineticTransport.UnitSphere 3 ↦
        singleReflectionIntegrand KL pn p.1.1 p.1.2 p.2))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hcond : ∀ φi : PhaseState, 0 < visibleFlux (pn φi.2.1) φi.2.1 → ε < ∫ φr : PhaseState,
      (∫ nL : KineticTransport.UnitSphere 3,
        singleReflectionIntegrand KL pn φi φr nL ∂(KineticTransport.sphereMeasure 3)) *
        S.onePoint φr)
    {φi : PhaseState} (hQi : 0 < visibleFlux (pn φi.2.1) φi.2.1) :
    ∫⁻ φr : PhaseState,
      multiReflectionKernelENN (singleReflectionKernel KL pn) S φi φr ∂volume = 1 := by
  let P : PhaseState → Prop := fun φ ↦ 0 < visibleFlux (pn φ.2.1) φ.2.1
  have hEsc : HasEscapeLowerBoundOn (singleReflectionKernel KL pn) S P ε :=
    hasEscapeLowerBoundOn_singleReflection hKL_nn hKL_norm hpn_nn hpn_int hS1.aestronglyMeasurable
      (fun φ _ ↦ aesm_singleReflectionIntegrand_of_meas h_integrand_meas φ) hcond
  exact lintegral_multiReflectionKernelENN_eq_one_on (P := P)
    (measurable_singleReflectionKernel_of_integrand h_integrand_meas) hS2 hS1 hSf hS_cond
    (fun φ hP ↦ lintegral_singleReflectionKernel_eq_one hKL_nn hKL_norm hpn_nn hpn_int hP
      (aesm_singleReflectionIntegrand_of_meas h_integrand_meas φ))
    (fun φ τ _ hP ↦ by simpa only [P, ballisticState_snd] using hP)
    (Or.inl (ae_phaseState_vel_ne_zero.mono fun φ hne ↦ hQ_nz φ.2.1 hne))
    hε_pos hε_le hEsc hQi

/-- Scoped normalisation of the multi-reflection kernel built from `singleReflectionKernel` on all
incident states with positive visible flux (`lemma:normalisation_multi_refl`). -/
theorem multiReflectionKernel_normalisedOn_singleReflection {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {S : ShadowingSystem} {ε : ℝ}
    (hKL_nn : IsNonneg KL) (hKL_norm : IsNormalised KL)
    (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hQ_nz : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → 0 < visibleFlux (pn v) v)
    (h_integrand_meas : Measurable
      (fun p : (PhaseState × PhaseState) × KineticTransport.UnitSphere 3 ↦
        singleReflectionIntegrand KL pn p.1.1 p.1.2 p.2))
    (hS2 : Measurable (Function.uncurry S.twoPoint)) (hS1 : Measurable S.onePoint)
    (hSf : Measurable S.hazard) (hS_cond : HasShadowingIntegralCondition S)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hcond : ∀ φi : PhaseState, 0 < visibleFlux (pn φi.2.1) φi.2.1 → ε < ∫ φr : PhaseState,
      (∫ nL : KineticTransport.UnitSphere 3,
        singleReflectionIntegrand KL pn φi φr nL ∂(KineticTransport.sphereMeasure 3)) *
        S.onePoint φr) :
    IsNormalisedOn (multiReflectionKernel (singleReflectionKernel KL pn) S)
      (fun φ ↦ 0 < visibleFlux (pn φ.2.1) φ.2.1) := by
  rw [IsNormalisedOn_iff]; intro φi hQi
  exact integrable_and_integral_eq_one_of_lintegral_eq_one
    (measurable_singleReflectionKernel_of_integrand h_integrand_meas) hS2 hS1 hSf
    (multiReflectionKernel_lintegral_eq_one_singleReflection hKL_nn hKL_norm hpn_nn hpn_int hQ_nz
      h_integrand_meas hS2 hS1 hSf hS_cond hε_pos hε_le hcond hQi)

/-! ### 4. `n = 1` Reciprocity and time-reversal shadowing condition -/

/-- Time-reversal reciprocity condition for the two-point shadowing function
(`eq:shadowing_condition_1`). -/
def HasShadowingTimeReversalReciprocity (S : ShadowingSystem) : Prop :=
  HasShadowingReciprocity S

theorem HasShadowingTimeReversalReciprocity_def (S : ShadowingSystem) :
    HasShadowingTimeReversalReciprocity S = HasShadowingReciprocity S := by
  rw [HasShadowingTimeReversalReciprocity]

theorem HasShadowingTimeReversalReciprocity_iff (S : ShadowingSystem) :
    HasShadowingTimeReversalReciprocity S ↔
      ∀ φi φr : PhaseState,
        S.twoPoint φi φr = S.twoPoint (timeReverseState φr) (timeReverseState φi) := by
  rw [HasShadowingTimeReversalReciprocity_def, HasShadowingReciprocity_def]

/-- Global reciprocity (`eq:reciprocity_general`) for the `n = 1` (`k = 0`) single-reflection term
of `multiReflectionKernel` under `HasTimeReversalSymmetry` (`lemma:reciprocity_multi_refl`,
`n = 1` case). -/
theorem multiReflectionTerm_zero_reciprocal {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {S : ShadowingSystem} {fφ0 : PhaseState → ℝ} {φi φr : PhaseState}
    (hKL_nn : IsNonneg KL) (hKL_imp : IsImpermeable KL stdE2)
    (hKL_rec : ∀ nL : KineticTransport.UnitSphere 3,
      IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2)
        (fun φ ↦ fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm φ)))
    (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hpn_rev : ∀ nL, pn φi.2.1 nL = pn (-φr.2.1) nL)
    (hS_sym : HasTimeReversalSymmetry S) :
    multiReflectionTerm (singleReflectionKernel KL pn) S 0 φi φr *
        visibleFlux (pn φi.2.1) φi.2.1 * fφ0 φi * S.masking φi =
      multiReflectionTerm (singleReflectionKernel KL pn) S 0
          (timeReverseState φr) (timeReverseState φi) *
        visibleFlux (pn (-φr.2.1)) (-φr.2.1) * fφ0 (timeReverseState φr) *
        S.masking (timeReverseState φr) := by
  have hterm : ∀ a b : PhaseState,
      multiReflectionTerm (singleReflectionKernel KL pn) S 0 a b =
        singleReflectionKernel KL pn a b * S.onePoint b := fun a b ↦ by
    rw [multiReflectionTerm_def, multiReflectionTermENN_zero,
      ← ENNReal.ofReal_mul ((singleReflectionKernel_nonneg hKL_nn hpn_nn).apply a b),
      ENNReal.toReal_ofReal (mul_nonneg ((singleReflectionKernel_nonneg hKL_nn hpn_nn).apply a b)
        (S.onePoint_nonneg b))]
  have hS1_i : S.masking φi = S.onePoint (timeReverseState φi) :=
    ((HasTimeReversalSymmetry_def S).mp hS_sym φi).symm
  have hS1_r : S.onePoint φr = S.masking (timeReverseState φr) := by
    simpa only [timeReverseState_involutive] using
      (HasTimeReversalSymmetry_def S).mp hS_sym (timeReverseState φr)
  have hrec := singleReflectionKernel_pointwiseReciprocal hKL_imp hKL_rec hpn_nn hpn_int hpn_rev
  rw [hterm φi φr, hterm (timeReverseState φr) (timeReverseState φi)]
  calc
    singleReflectionKernel KL pn φi φr * S.onePoint φr *
        visibleFlux (pn φi.2.1) φi.2.1 * fφ0 φi * S.masking φi
      = (singleReflectionKernel KL pn φi φr * visibleFlux (pn φi.2.1) φi.2.1 * fφ0 φi) *
          (S.onePoint φr * S.masking φi) := by ring
    _ = (singleReflectionKernel KL pn (timeReverseState φr) (timeReverseState φi) *
            visibleFlux (pn (-φr.2.1)) (-φr.2.1) * fφ0 (timeReverseState φr)) *
          (S.masking (timeReverseState φr) * S.onePoint (timeReverseState φi)) := by
        rw [hrec, hS1_r, hS1_i]
    _ = singleReflectionKernel KL pn (timeReverseState φr) (timeReverseState φi) *
          S.onePoint (timeReverseState φi) * visibleFlux (pn (-φr.2.1)) (-φr.2.1) *
          fφ0 (timeReverseState φr) * S.masking (timeReverseState φr) := by ring

/-- `ℝ≥0∞` global reciprocity (`eq:reciprocity_general`) for `multiReflectionTermENN ... 0`
under `HasTimeReversalSymmetry` (`lemma:reciprocity_multi_refl`, `n = 1` case). -/
theorem multiReflectionTermENN_zero_reciprocal {KL : PhaseKernel}
    {pn : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ}
    {S : ShadowingSystem} {fφ0 : PhaseState → ℝ} {φi φr : PhaseState}
    (hKL_nn : IsNonneg KL) (hKL_imp : IsImpermeable KL stdE2)
    (hKL_rec : ∀ nL : KineticTransport.UnitSphere 3,
      IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2)
        (fun φ ↦ fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm φ)))
    (hpn_nn : ∀ v nL, 0 ≤ pn v nL)
    (hpn_int : ∀ v, Integrable (pn v) (KineticTransport.sphereMeasure 3))
    (hpn_rev : ∀ nL, pn φi.2.1 nL = pn (-φr.2.1) nL)
    (hfφ0_nn : ∀ φ : PhaseState, 0 ≤ fφ0 φ)
    (hS_sym : HasTimeReversalSymmetry S) :
    multiReflectionTermENN (singleReflectionKernel KL pn) S 0 φi φr *
        ENNReal.ofReal (visibleFlux (pn φi.2.1) φi.2.1) *
        ENNReal.ofReal (fφ0 φi) * ENNReal.ofReal (S.masking φi) =
      multiReflectionTermENN (singleReflectionKernel KL pn) S 0
          (timeReverseState φr) (timeReverseState φi) *
        ENNReal.ofReal (visibleFlux (pn (-φr.2.1)) (-φr.2.1)) *
        ENNReal.ofReal (fφ0 (timeReverseState φr)) *
        ENNReal.ofReal (S.masking (timeReverseState φr)) := by
  have hreal := multiReflectionTerm_zero_reciprocal hKL_nn hKL_imp hKL_rec hpn_nn hpn_int hpn_rev
    hS_sym
  have hto : ∀ a b : PhaseState,
      ENNReal.ofReal (multiReflectionTerm (singleReflectionKernel KL pn) S 0 a b) =
        multiReflectionTermENN (singleReflectionKernel KL pn) S 0 a b := fun a b ↦ by
    rw [multiReflectionTerm_def, multiReflectionTermENN_zero,
      ← ENNReal.ofReal_mul ((singleReflectionKernel_nonneg hKL_nn hpn_nn).apply a b),
      ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  have heq := congrArg ENNReal.ofReal hreal
  have hlhs :
      ENNReal.ofReal (multiReflectionTerm (singleReflectionKernel KL pn) S 0 φi φr *
          visibleFlux (pn φi.2.1) φi.2.1 * fφ0 φi * S.masking φi) =
        multiReflectionTermENN (singleReflectionKernel KL pn) S 0 φi φr *
          ENNReal.ofReal (visibleFlux (pn φi.2.1) φi.2.1) *
          ENNReal.ofReal (fφ0 φi) * ENNReal.ofReal (S.masking φi) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (multiReflectionTerm_nonneg _ _ _ _ _)
        (visibleFlux_nonneg (hpn_nn φi.2.1) φi.2.1)) (hfφ0_nn φi)),
      ENNReal.ofReal_mul (mul_nonneg (multiReflectionTerm_nonneg _ _ _ _ _)
        (visibleFlux_nonneg (hpn_nn φi.2.1) φi.2.1)),
      ENNReal.ofReal_mul (multiReflectionTerm_nonneg _ _ _ _ _), hto]
  have hrhs :
      ENNReal.ofReal (multiReflectionTerm (singleReflectionKernel KL pn) S 0
            (timeReverseState φr) (timeReverseState φi) *
          visibleFlux (pn (-φr.2.1)) (-φr.2.1) * fφ0 (timeReverseState φr) *
          S.masking (timeReverseState φr)) =
        multiReflectionTermENN (singleReflectionKernel KL pn) S 0
            (timeReverseState φr) (timeReverseState φi) *
          ENNReal.ofReal (visibleFlux (pn (-φr.2.1)) (-φr.2.1)) *
          ENNReal.ofReal (fφ0 (timeReverseState φr)) *
          ENNReal.ofReal (S.masking (timeReverseState φr)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (multiReflectionTerm_nonneg _ _ _ _ _)
        (visibleFlux_nonneg (hpn_nn (-φr.2.1)) (-φr.2.1))) (hfφ0_nn (timeReverseState φr))),
      ENNReal.ofReal_mul (mul_nonneg (multiReflectionTerm_nonneg _ _ _ _ _)
        (visibleFlux_nonneg (hpn_nn (-φr.2.1)) (-φr.2.1))),
      ENNReal.ofReal_mul (multiReflectionTerm_nonneg _ _ _ _ _), hto]
  rwa [hlhs, hrhs] at heq

theorem isGlobalReciprocal_multiReflectionTerm_zero_of_normalDensity {KL : PhaseKernel}
    (p : NormalDensity) {S : ShadowingSystem} {fφ0 : PhaseState → ℝ}
    (hKL_nn : IsNonneg KL) (hKL_imp : IsImpermeable KL stdE2)
    (hKL_rec : ∀ nL : KineticTransport.UnitSphere 3,
      IsPointwiseReciprocal KL (fun v ↦ visibleFluxSmooth v stdE2)
        (fun φ ↦ fφ0 (transformPhaseState (localFrameIsoOfNormal nL).symm φ)))
    (hS_sym : HasTimeReversalSymmetry S) :
    IsGlobalReciprocal (multiReflectionTerm (singleReflectionKernel KL (fun _ ↦ p)) S 0)
      (visibleFlux p) fφ0 S.masking := by
  rw [IsGlobalReciprocal_iff]; intro φi φr
  exact multiReflectionTerm_zero_reciprocal hKL_nn hKL_imp hKL_rec
    (fun _ nL ↦ p.apply_nonneg nL) (fun _ ↦ p.integrable) (fun _ ↦ rfl) hS_sym

end

end Papers.arxiv_2605_31109

end
