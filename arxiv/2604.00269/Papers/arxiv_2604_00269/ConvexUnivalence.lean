/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Rodrigo Hernández,
   "Harmonic mappings, univalence criteria and a theorem of Lehtinen", arXiv:2604.00269,
   https://arxiv.org/abs/2604.00269, DOI: https://doi.org/10.1007/s41478-026-01157-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.ConvexUnivalence
public import PaperLib.Analysis.HarmonicMapping.Lewy
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proposition 1: Convex Harmonic Univalence Criterion (`arXiv:2604.00269v2`)

This module formalizes Proposition 1 at the end of Section 4 of I. Efraimidis and R. Hernández,
*"Harmonic mappings, univalence criteria and a theorem of Lehtinen"* (`arXiv:2604.00269v2`,
`Efraimidis,Hernandez_-_revised_manuscript.tex`), together with a non-degenerate joint witness and
a sense-reversing sharpness witness showing that the standard sense-preserving convention
($|g'| < |h'|$, $J_f > 0$) of `[Du]` and `[CH07]` cannot be relaxed to mere local univalence
($J_f \neq 0$). All results hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2604_00269.proposition1`,
  `Papers.arxiv_2604_00269.proposition1_isSensePreserving`,
  `Papers.arxiv_2604_00269.proposition1_joint_witness`: Proposition 1 on `Metric.ball (0 : ℂ) 1`
  for sense-preserving harmonic mappings $f = h + \overline{g}$ with $h''(0) = 0$ and
  $|Sh(z)| \le 2 c^2$ (`c = Complex.firstTwoXTanXRoot`, the first nonnegative solution of
  $2 x \tan x = 1$), together with a non-degenerate joint witness.
* `Papers.arxiv_2604_00269.senseReversingWitnessH`, `senseReversingWitnessG`,
  `senseReversingWitnessF`, `Papers.arxiv_2604_00269.proposition1_requires_sensePreserving`,
  `Papers.arxiv_2604_00269.not_proposition1_of_isLocallyUnivalentOn`:
  explicit locally univalent (sense-reversing) harmonic mapping with $h(z) = z$ ($h''(0) = 0$,
  $Sh \equiv 0$) and $g(z) = 100 e^{4 z}$ that fails to be injective on `Metric.ball (0 : ℂ) 1`,
  confirming that Proposition 1 depends on the standard sense-preserving convention.

## Source correspondence

* `Efraimidis,Hernandez_-_revised_manuscript.tex`, Section 4, L316–L322 (Proposition 1 and proof):
  `proposition1`, `proposition1_isSensePreserving`, `proposition1_joint_witness`,
  `proposition1_requires_sensePreserving`, `not_proposition1_of_isLocallyUnivalentOn`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

/-! ### 1. Proposition 1 and Non-Degenerate Joint Witness -/

section Proposition1

/-- **Proposition 1 (convex harmonic univalence criterion, `L316–L318`):** if `h, g : ℂ → ℂ` are
holomorphic on `Metric.ball (0 : ℂ) 1` with `deriv h z ≠ 0`, `‖deriv g z‖ < ‖deriv h z‖`
(sense-preserving), `iteratedDeriv 2 h 0 = 0`, and
`‖TauCeti.schwarzian h z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2` for all `z ∈ Metric.ball (0 : ℂ) 1`,
then `z ↦ h z + conj (g z)` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem proposition1 {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hd : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0)
    (hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖)
    (hh2 : iteratedDeriv 2 h 0 = 0)
    (hS : ∀ z ∈ ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian h z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2) :
    Set.InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := by
  obtain ⟨hinj, hconv⟩ := Complex.injOn_and_convex_image_of_norm_schwarzian_le hh hd hh2 hS
  exact Complex.injOn_add_conj_of_convex_image isOpen_ball hh hg hinj hconv hlt

/-- Variant of `proposition1` taking `Complex.IsSensePreservingOn` in place of the explicit
derivative inequality `‖deriv g z‖ < ‖deriv h z‖` and `deriv h z ≠ 0`. -/
theorem proposition1_isSensePreserving {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hsp : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hh2 : iteratedDeriv 2 h 0 = 0)
    (hS : ∀ z ∈ ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian h z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2) :
    Set.InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := by
  have hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ :=
    (Complex.isSensePreservingOn_add_conj_iff
      (fun z hz ↦ hh.differentiableAt (isOpen_ball.mem_nhds hz))
      (fun z hz ↦ hg.differentiableAt (isOpen_ball.mem_nhds hz))).mp hsp
  have hd : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hlt z hz))
  exact proposition1 hh hg hd hlt hh2 hS

/-- Non-degenerate joint witness for `proposition1`: for `h(z) = z + (1 / 20) * z ^ 3` and
`g(z) = (1 / 4) * z ^ 2`, all hypotheses of `proposition1` hold simultaneously on
`Metric.ball (0 : ℂ) 1`, yielding injectivity of `z ↦ h z + conj (g z)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem proposition1_joint_witness :
    let h : ℂ → ℂ := fun z ↦ z + (1 / 20 : ℂ) * z ^ 3
    let g : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) * z ^ 2
    DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) ∧
      iteratedDeriv 2 h 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ‖TauCeti.schwarzian h z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2) ∧
      Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      Set.InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := by
  intro h g
  have hh_diff : Differentiable ℂ h := by dsimp [h]; fun_prop
  have hg_diff : Differentiable ℂ g := by dsimp [g]; fun_prop
  have hh_on : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := hh_diff.differentiableOn
  have hg_on : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hg_diff.differentiableOn
  have hd_h : ∀ z : ℂ, deriv h z = 1 + (3 / 20 : ℂ) * z ^ 2 := fun z ↦ by
    have hd : HasDerivAt h (1 + (1 / 20 : ℂ) * ((3 : ℂ) * z ^ 2)) z := by
      dsimp [h]; exact (hasDerivAt_id' z).add ((hasDerivAt_pow 3 z).const_mul (1 / 20 : ℂ))
    rw [hd.deriv]; ring
  have hd_g : ∀ z : ℂ, deriv g z = (1 / 2 : ℂ) * z := fun z ↦ by
    have hd : HasDerivAt g ((1 / 4 : ℂ) * ((2 : ℂ) * z ^ 1)) z := by
      dsimp [g]; exact (hasDerivAt_pow 2 z).const_mul (1 / 4 : ℂ)
    rw [hd.deriv]; ring
  have hd2_h : ∀ z : ℂ, iteratedDeriv 2 h z = (3 / 10 : ℂ) * z := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd_h]
    have hd : HasDerivAt (fun w : ℂ ↦ 1 + (3 / 20 : ℂ) * w ^ 2)
        ((3 / 20 : ℂ) * ((2 : ℂ) * z ^ 1)) z :=
      ((hasDerivAt_pow 2 z).const_mul (3 / 20 : ℂ)).const_add 1
    rw [hd.deriv]; ring
  have hd3_h : ∀ z : ℂ, iteratedDeriv 3 h z = (3 / 10 : ℂ) := fun z ↦ by
    rw [iteratedDeriv_succ, funext hd2_h, ((hasDerivAt_id' z).const_mul (3 / 10 : ℂ)).deriv]
    ring
  have hdh_lb : ∀ z ∈ ball (0 : ℂ) 1, (17 / 20 : ℝ) ≤ ‖deriv h z‖ := fun z hz ↦ by
    rw [hd_h z]
    have hnorm_z : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hterm : ‖(3 / 20 : ℂ) * z ^ 2‖ < 3 / 20 := by
      rw [norm_mul, norm_pow, show ‖(3 / 20 : ℂ)‖ = 3 / 20 by
        rw [show (3 / 20 : ℂ) = ((3 / 20 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num)]]
      nlinarith [norm_nonneg z]
    have hrev := norm_sub_norm_le (1 : ℂ) (-((3 / 20 : ℂ) * z ^ 2))
    rw [sub_neg_eq_add, norm_neg, norm_one] at hrev
    linarith
  have hd : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hdh_lb z hz))
  have hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ := fun z hz ↦ by
    rw [hd_g z, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]]
    linarith [mem_ball_zero_iff.mp hz, hdh_lb z hz]
  have hh2 : iteratedDeriv 2 h 0 = 0 := by rw [hd2_h 0, mul_zero]
  have hS : ∀ z ∈ ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian h z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2 := fun z hz ↦ by
    rw [TauCeti.schwarzian_eq_div_sub_sq, hd3_h z, hd2_h z]
    have hdh_pos := hdh_lb z hz
    have hnorm_z := mem_ball_zero_iff.mp hz
    have h310 : ‖(3 / 10 : ℂ)‖ = 3 / 10 := by
      rw [show (3 / 10 : ℂ) = ((3 / 10 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
    have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
    have hq3 : ‖(3 / 10 : ℂ) / deriv h z‖ ≤ 6 / 17 := by
      rw [norm_div, h310]
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdh_pos).trans_eq (by norm_num)
    have hq2 : ‖(3 / 10 : ℂ) * z / deriv h z‖ ≤ 6 / 17 := by
      rw [norm_div, norm_mul, h310]
      have hnum : (3 / 10 : ℝ) * ‖z‖ ≤ 3 / 10 := by nlinarith [norm_nonneg z]
      exact (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 3 / 10) hnum (by norm_num) hdh_pos).trans_eq
        (by norm_num)
    have htri : ‖(3 / 10 : ℂ) / deriv h z - 3 / 2 * ((3 / 10 : ℂ) * z / deriv h z) ^ 2‖ ≤
        6 / 17 + 3 / 2 * (6 / 17) ^ 2 := by
      calc ‖(3 / 10 : ℂ) / deriv h z - 3 / 2 * ((3 / 10 : ℂ) * z / deriv h z) ^ 2‖
          ≤ ‖(3 / 10 : ℂ) / deriv h z‖ + ‖(3 / 2 : ℂ) * ((3 / 10 : ℂ) * z / deriv h z) ^ 2‖ :=
            norm_sub_le _ _
        _ = ‖(3 / 10 : ℂ) / deriv h z‖ + (3 / 2 : ℝ) * ‖(3 / 10 : ℂ) * z / deriv h z‖ ^ 2 := by
            rw [norm_mul, norm_pow, h32]
        _ ≤ 6 / 17 + 3 / 2 * (6 / 17) ^ 2 := by
            nlinarith [norm_nonneg ((3 / 10 : ℂ) * z / deriv h z)]
    have hnum_le : (6 / 17 : ℝ) + 3 / 2 * (6 / 17) ^ 2 ≤ 2 * (3 / 5 : ℝ) ^ 2 := by norm_num
    have hsq_le : (3 / 5 : ℝ) ^ 2 ≤ Complex.firstTwoXTanXRoot ^ 2 := by
      nlinarith [Complex.firstTwoXTanXRoot_mem_Ioo.1]
    exact htri.trans (hnum_le.trans (by linarith))
  have hsp : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) :=
    (Complex.isSensePreservingOn_add_conj_iff
      (fun _ _ ↦ hh_diff.differentiableAt) (fun _ _ ↦ hg_diff.differentiableAt)).mpr hlt
  exact ⟨hh_on, hg_on, hd, hlt, hh2, hS, hsp, proposition1 hh_on hg_on hd hlt hh2 hS⟩

end Proposition1

/-! ### 2. Sharpness Witness: Sense-Preservation Convention in Proposition 1 -/

section SenseReversingWitness

/-- Analytic part $h(z) = z$ of the sense-reversing locally univalent witness (`h''(0) = 0`,
`S h ≡ 0`) showing that `IsLocallyUnivalentOn` cannot replace `IsSensePreservingOn` in
Proposition 1 (`L316–L318`). -/
def senseReversingWitnessH (z : ℂ) : ℂ := z

/-- Function-level unfolding of `senseReversingWitnessH`. -/
theorem senseReversingWitnessH_def : senseReversingWitnessH = fun z : ℂ ↦ z := by rfl

/-- Pointwise evaluation of `senseReversingWitnessH`. -/
@[grind =]
theorem senseReversingWitnessH_apply (z : ℂ) : senseReversingWitnessH z = z := by rfl

/-- Co-analytic part $g(z) = 100 e^{4 z}$ of the sense-reversing witness
`senseReversingWitnessF`. -/
noncomputable def senseReversingWitnessG (z : ℂ) : ℂ :=
  100 * Complex.exp (4 * z)

/-- Function-level unfolding of `senseReversingWitnessG`. -/
theorem senseReversingWitnessG_def :
    senseReversingWitnessG = fun z : ℂ ↦ 100 * Complex.exp (4 * z) := by rfl

/-- Pointwise evaluation of `senseReversingWitnessG`. -/
@[grind =]
theorem senseReversingWitnessG_apply (z : ℂ) :
    senseReversingWitnessG z = 100 * Complex.exp (4 * z) := by rfl

/-- Harmonic mapping $f = h + \overline{g}$ on `Metric.ball (0 : ℂ) 1` with $h(z) = z$ and
$g(z) = 100 e^{4 z}$ that is locally univalent and satisfies `h''(0) = 0` and `S h ≡ 0`, yet is
sense-reversing and fails to be injective. -/
noncomputable def senseReversingWitnessF (z : ℂ) : ℂ :=
  senseReversingWitnessH z + conj (senseReversingWitnessG z)

/-- Function-level unfolding of `senseReversingWitnessF`. -/
theorem senseReversingWitnessF_def :
    senseReversingWitnessF =
      fun z ↦ senseReversingWitnessH z + conj (senseReversingWitnessG z) := by
  rfl

/-- Pointwise evaluation of `senseReversingWitnessF`. -/
@[grind =]
theorem senseReversingWitnessF_apply (z : ℂ) :
    senseReversingWitnessF z = senseReversingWitnessH z + conj (senseReversingWitnessG z) := by rfl

/-- Analyticity of `senseReversingWitnessH` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_senseReversingWitnessH :
    AnalyticOnNhd ℂ senseReversingWitnessH (ball (0 : ℂ) 1) := by
  rw [senseReversingWitnessH_def]; exact analyticOnNhd_id

/-- Analyticity of `senseReversingWitnessG` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_senseReversingWitnessG :
    AnalyticOnNhd ℂ senseReversingWitnessG (ball (0 : ℂ) 1) := by
  rw [senseReversingWitnessG_def]
  exact analyticOnNhd_const.mul ((analyticOnNhd_const.mul analyticOnNhd_id).cexp)

/-- Harmonicity of `senseReversingWitnessF` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_senseReversingWitnessF :
    HarmonicOnNhd senseReversingWitnessF (ball (0 : ℂ) 1) := by
  rw [senseReversingWitnessF_def]
  exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    analyticOnNhd_senseReversingWitnessH analyticOnNhd_senseReversingWitnessG

/-- `senseReversingWitnessH` satisfies `iteratedDeriv 2 senseReversingWitnessH 0 = 0`. -/
theorem iteratedDeriv_two_senseReversingWitnessH_zero :
    iteratedDeriv 2 senseReversingWitnessH 0 = 0 := by
  rw [senseReversingWitnessH_def, iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const']

/-- `TauCeti.schwarzian senseReversingWitnessH z = 0` everywhere on `ℂ`. -/
theorem schwarzian_senseReversingWitnessH (z : ℂ) :
    TauCeti.schwarzian senseReversingWitnessH z = 0 := by
  rw [senseReversingWitnessH_def]; simpa using TauCeti.schwarzian_affine (1 : ℂ) 0 z

/-- `‖TauCeti.schwarzian senseReversingWitnessH z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2` everywhere
on `ℂ`. -/
theorem norm_schwarzian_senseReversingWitnessH_le (z : ℂ) :
    ‖TauCeti.schwarzian senseReversingWitnessH z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2 := by
  rw [schwarzian_senseReversingWitnessH z, norm_zero]; positivity

/-- `senseReversingWitnessF` is locally univalent (in fact sense-reversing with
`‖g'‖ > 1 = ‖h'‖`) on `Metric.ball (0 : ℂ) 1`. -/
theorem isLocallyUnivalentOn_senseReversingWitnessF :
    Complex.IsLocallyUnivalentOn senseReversingWitnessF (ball (0 : ℂ) 1) := by
  rw [Complex.isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero
    harmonicOnNhd_senseReversingWitnessF]
  intro z hz
  rw [senseReversingWitnessF_def, Complex.complexJacobian_add_conj
    (analyticOnNhd_senseReversingWitnessH z hz).differentiableAt
    (analyticOnNhd_senseReversingWitnessG z hz).differentiableAt]
  have hdh : deriv senseReversingWitnessH z = 1 := by rw [senseReversingWitnessH_def, deriv_id'']
  have hdg : deriv senseReversingWitnessG z = 400 * Complex.exp (4 * z) := by
    have hd := (((hasDerivAt_id' z).const_mul (4 : ℂ)).cexp).const_mul (100 : ℂ)
    rw [senseReversingWitnessG_def, hd.deriv]; ring
  have hexp4 : Real.exp 4 < 81 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 4 < (3 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
      _ = 81 := by norm_num
  have hnorm_g : 1 < ‖deriv senseReversingWitnessG z‖ := by
    rw [hdg, norm_mul, Complex.norm_exp]
    have h400 : ‖(400 : ℂ)‖ = 400 := by
      rw [show (400 : ℂ) = ((400 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
    have hzre : -1 < z.re :=
      (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))).1
    have hmul_re : (4 * z).re = 4 * z.re := by simp [Complex.mul_re]
    have hexp_gt : 1 / 81 < Real.exp (4 * z.re) := by
      have hgt : Real.exp (-4) < Real.exp (4 * z.re) := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg] at hgt
      exact ((one_div (81 : ℝ)).symm ▸
        (inv_lt_inv₀ (by norm_num) (Real.exp_pos 4)).mpr hexp4).trans hgt
    rw [h400, hmul_re]; nlinarith
  rw [hdh, norm_one]; nlinarith

/-- `senseReversingWitnessF` is not sense-preserving on `Metric.ball (0 : ℂ) 1`. -/
theorem not_isSensePreservingOn_senseReversingWitnessF :
    ¬ Complex.IsSensePreservingOn senseReversingWitnessF (ball (0 : ℂ) 1) := by
  intro hsp
  have h0 := (Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ (analyticOnNhd_senseReversingWitnessH z hz).differentiableAt)
    (fun z hz ↦ (analyticOnNhd_senseReversingWitnessG z hz).differentiableAt)).mp
    (by simpa only [senseReversingWitnessF_def] using hsp) 0 (mem_ball_self one_pos)
  have hdh : deriv senseReversingWitnessH 0 = 1 := by rw [senseReversingWitnessH_def, deriv_id'']
  have hdg : deriv senseReversingWitnessG 0 = 400 := by
    have hd := (((hasDerivAt_id' (0 : ℂ)).const_mul (4 : ℂ)).cexp).const_mul (100 : ℂ)
    rw [senseReversingWitnessG_def, hd.deriv]; norm_num
  rw [hdh, hdg, norm_one] at h0
  norm_num at h0

/-- `senseReversingWitnessF` is not injective on `Metric.ball (0 : ℂ) 1`. -/
theorem not_injOn_senseReversingWitnessF :
    ¬ Set.InjOn senseReversingWitnessF (ball (0 : ℂ) 1) := by
  let ψ : ℝ → ℝ := fun y ↦ 2 * y - 200 * Real.exp (-2) * Real.sin (4 * y)
  have hcont : ContinuousOn ψ (Icc (3 / 4 : ℝ) (4 / 5)) := by fun_prop
  have hψ_lo : ψ (3 / 4) < 0 := by
    dsimp [ψ]; rw [show 4 * (3 / 4 : ℝ) = 3 by norm_num]
    have hpi_sub_pos : 0 < Real.pi - 3 := sub_pos.mpr Real.pi_gt_three
    have hpi_sub_gt : (0.14 : ℝ) < Real.pi - 3 := by linarith [Real.pi_gt_d2]
    have hpi_sub_lt : Real.pi - 3 < (0.15 : ℝ) := by linarith [Real.pi_lt_d2]
    have hsin3 : (0.13 : ℝ) < Real.sin 3 := by
      have hcube : (Real.pi - 3) - (Real.pi - 3) ^ 3 / 6 < Real.sin (Real.pi - 3) :=
        Real.sin_gt_sub_cube hpi_sub_pos
      have hpow_lt : (Real.pi - 3) ^ 3 < (0.15 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hpi_sub_lt hpi_sub_pos.le (by decide)
      rw [Real.sin_pi_sub] at hcube; linarith
    have hexp2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      calc Real.exp 1 ^ 2 < (3 : ℝ) ^ 2 :=
            pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
        _ = 9 := by norm_num
    have hexp_neg2 : 1 / 9 < Real.exp (-2) := by
      rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)).mpr hexp2
    nlinarith
  have hψ_hi : 0 < ψ (4 / 5) := by
    dsimp [ψ]; rw [show 4 * (4 / 5 : ℝ) = 16 / 5 by norm_num]
    have hpos : 0 < Real.sin (16 / 5 - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_gt_three])
    rw [Real.sin_sub_pi] at hpos
    have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
    nlinarith
  obtain ⟨y, hy_mem, hψy⟩ := intermediate_value_Icc (by norm_num : (3 / 4 : ℝ) ≤ 4 / 5)
    hcont ⟨hψ_lo.le, hψ_hi.le⟩
  let z₁ : ℂ := -(1 / 2 : ℂ) + I * (y : ℂ)
  let z₂ : ℂ := -(1 / 2 : ℂ) - I * (y : ℂ)
  have hz₁_mem : z₁ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg z₁) zero_le_one, one_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hy_sq : y ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [hy_mem.1, hy_mem.2]
    have hre : z₁.re = -(1 / 2 : ℝ) := by simp [z₁]
    have him : z₁.im = y := by simp [z₁]
    rw [hre, him]; nlinarith
  have hz₂_mem : z₂ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg z₂) zero_le_one, one_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hy_sq : y ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [hy_mem.1, hy_mem.2]
    have hre : z₂.re = -(1 / 2 : ℝ) := by simp [z₂]
    have him : z₂.im = -y := by simp [z₂]
    rw [hre, him]; nlinarith
  have hne : z₁ ≠ z₂ := fun heq ↦ by
    have him := congrArg Complex.im heq; simp [z₁, z₂] at him; linarith [hy_mem.1]
  have hFeq : senseReversingWitnessF z₁ = senseReversingWitnessF z₂ := by
    have hdiff : senseReversingWitnessF z₁ - senseReversingWitnessF z₂ = (ψ y : ℂ) * I := by
      rw [senseReversingWitnessF_apply, senseReversingWitnessF_apply, senseReversingWitnessH_apply,
        senseReversingWitnessH_apply, senseReversingWitnessG_apply, senseReversingWitnessG_apply]
      have hexp1 : Complex.exp (4 * z₁) =
          (Real.exp (-2) : ℂ) * (Real.cos (4 * y) + Real.sin (4 * y) * I) := by
        have harg : 4 * z₁ = ((-2 : ℝ) : ℂ) + (((4 * y : ℝ) : ℂ) * I) := by
          dsimp [z₁]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
      have hexp2 : Complex.exp (4 * z₂) =
          (Real.exp (-2) : ℂ) * (Real.cos (4 * y) - Real.sin (4 * y) * I) := by
        have harg : 4 * z₂ = ((-2 : ℝ) : ℂ) + (((-(4 * y) : ℝ) : ℂ) * I) := by
          dsimp [z₂]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.ofReal_exp, Complex.exp_ofReal_mul_I, Real.cos_neg,
          Real.sin_neg]
        push_cast; ring
      rw [hexp1, hexp2]
      simp only [map_mul, map_sub, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      dsimp [z₁, z₂, ψ]; push_cast; ring
    rw [hψy, Complex.ofReal_zero, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  exact fun hinj ↦ hne (hinj hz₁_mem hz₂_mem hFeq)

/-- Sharpness witness for Proposition 1 (`L316–L318`): `senseReversingWitnessF = h + conj ∘ g`
(with `h(z) = z` and `g(z) = 100 * exp (4 * z)`) is harmonic and locally univalent on
`Metric.ball (0 : ℂ) 1` with `iteratedDeriv 2 h 0 = 0` and `TauCeti.schwarzian h ≡ 0`, yet is not
sense-preserving (`J_f < 0`) and fails to be injective on `Metric.ball (0 : ℂ) 1`. This confirms
that Proposition 1 relies on the standard sense-preserving convention (`|g'| < |h'|`) of
`[Du]` and `[CH07]`. -/
theorem proposition1_requires_sensePreserving :
    AnalyticOnNhd ℂ senseReversingWitnessH (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ senseReversingWitnessG (ball (0 : ℂ) 1) ∧
      HarmonicOnNhd senseReversingWitnessF (ball (0 : ℂ) 1) ∧
      iteratedDeriv 2 senseReversingWitnessH 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ‖TauCeti.schwarzian senseReversingWitnessH z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2) ∧
      Complex.IsLocallyUnivalentOn senseReversingWitnessF (ball (0 : ℂ) 1) ∧
      ¬ Complex.IsSensePreservingOn senseReversingWitnessF (ball (0 : ℂ) 1) ∧
      ¬ Set.InjOn senseReversingWitnessF (ball (0 : ℂ) 1) :=
  ⟨analyticOnNhd_senseReversingWitnessH, analyticOnNhd_senseReversingWitnessG,
    harmonicOnNhd_senseReversingWitnessF, iteratedDeriv_two_senseReversingWitnessH_zero,
    fun z _ ↦ norm_schwarzian_senseReversingWitnessH_le z,
    isLocallyUnivalentOn_senseReversingWitnessF, not_isSensePreservingOn_senseReversingWitnessF,
    not_injOn_senseReversingWitnessF⟩

/-- Direct refutation of Proposition 1 (`L316–L318`) under literal local univalence
(`Complex.IsLocallyUnivalentOn`, $J_f \neq 0$) without the standing sense-preserving convention
($|g'| < |h'|$). -/
theorem not_proposition1_of_isLocallyUnivalentOn :
    ¬ (∀ (h g : ℂ → ℂ),
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) →
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0) →
      Complex.IsLocallyUnivalentOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) →
      iteratedDeriv 2 h 0 = 0 →
      (∀ z ∈ ball (0 : ℂ) 1,
        ‖TauCeti.schwarzian h z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2) →
      Set.InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) := by
  intro hall
  obtain ⟨hh, hg, _, hh2, hS, hloc, _, hnot_inj⟩ := proposition1_requires_sensePreserving
  have hdh : ∀ z ∈ ball (0 : ℂ) 1, deriv senseReversingWitnessH z ≠ 0 := fun _ _ ↦ by
    rw [senseReversingWitnessH_def, deriv_id'']; exact one_ne_zero
  exact hnot_inj <| hall senseReversingWitnessH senseReversingWitnessG
    hh.differentiableOn hg.differentiableOn hdh
    (by simpa only [senseReversingWitnessF_def] using hloc) hh2 hS

end SenseReversingWitness

end Papers.arxiv_2604_00269
