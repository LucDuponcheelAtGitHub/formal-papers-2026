module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.SymmetricChamber
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth Dead-Zone Activations and Gradient-Flow Vector Fields (`arXiv:2608.04451`)

This module defines the `C^∞` dead-zone cutoff class `IsDeadZoneCutoff` (along with the canonical
Mathlib witness `Real.smoothTransition`), the smoothed activation `σ_ε(z) = z * ψ(z / ε)` and its
derivative `σ_ε'`, and the full and central-gate gradient-flow vector fields `smoothedLossField`
and `centralSmoothActField`, establishing `C¹` regularity, global linear growth, and exact
equality with `-gradient (smoothedLoss p σ)`.

## Main declarations

* `IsDeadZoneCutoff`, `isDeadZoneCutoff_smoothTransition`: `C^∞` dead-zone cutoff predicate and
  canonical `Real.smoothTransition` witness.
* `smoothDeadAct`, `smoothDeadActDeriv`: $\sigma_\varepsilon(z) = z \psi(z/\varepsilon)$ and its
  derivative (`app:sigma`, `app:sigma-properties`).
* `smoothedLossField`, `centralSmoothActField`, `gradient_smoothedLoss_eq`: smooth gradient-flow
  vector field, regularity, linear growth, and central-chamber reduction.

## Source correspondence

* `appendix.tex` (`\label{thm:app-smoothing}`, `\label{app:sigma}`, `\label{app:sigma-properties}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function MeasureTheory Metric ODE Set
open scoped ContDiff InnerProductSpace NNReal Topology

public section

section SmoothDeadZoneCutoff

/-- Predicate characterizing `C^∞` dead-zone cutoff profiles `ψ : ℝ → [0, 1]` from
`thm:app-smoothing`: `ψ ∈ C^∞(ℝ; [0, 1])` is nondecreasing, vanishes on `(-∞, 0]`, is strictly
positive on `(0, ∞)`, and equals `1` on `[1, ∞)`. -/
structure IsDeadZoneCutoff (ψ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) ψ
  monotone : Monotone ψ
  mem_Icc : ∀ t : ℝ, ψ t ∈ Icc (0 : ℝ) 1
  zero_of_nonpos : ∀ {t : ℝ}, t ≤ 0 → ψ t = 0
  pos_of_pos : ∀ {t : ℝ}, 0 < t → 0 < ψ t
  one_of_one_le : ∀ {t : ℝ}, 1 ≤ t → ψ t = 1

/-- Canonical `Mathlib` witness `Real.smoothTransition` satisfies `IsDeadZoneCutoff`. -/
theorem isDeadZoneCutoff_smoothTransition : IsDeadZoneCutoff Real.smoothTransition where
  contDiff := Real.smoothTransition.contDiff
  monotone := Real.smoothTransition.monotone
  mem_Icc t := ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  zero_of_nonpos ht := Real.smoothTransition.zero_of_nonpos ht
  pos_of_pos ht := Real.smoothTransition.pos_of_pos ht
  one_of_one_le ht := Real.smoothTransition.one_of_one_le ht

/-- Smoothed dead-zone activation `σ_ε(z) := z * ψ(z / ε)` (`\label{app:sigma}`). -/
noncomputable def smoothDeadAct (ψ : ℝ → ℝ) (ε z : ℝ) : ℝ :=
  z * ψ (z / ε)

/-- Analytic derivative formula `σ_ε'(z) := ψ(z / ε) + (z / ε) * ψ'(z / ε)`. -/
noncomputable def smoothDeadActDeriv (ψ : ℝ → ℝ) (ε z : ℝ) : ℝ :=
  ψ (z / ε) + (z / ε) * deriv ψ (z / ε)

/-- Definitional formula for `smoothDeadAct`. -/
theorem smoothDeadAct_def (ψ : ℝ → ℝ) (ε z : ℝ) :
    smoothDeadAct ψ ε z = z * ψ (z / ε) := by rfl

/-- Definitional formula for `smoothDeadActDeriv`. -/
theorem smoothDeadActDeriv_def (ψ : ℝ → ℝ) (ε z : ℝ) :
    smoothDeadActDeriv ψ ε z = ψ (z / ε) + (z / ε) * deriv ψ (z / ε) := by rfl

/-- Every `IsDeadZoneCutoff` profile has a `C^∞` derivative `deriv ψ`. -/
theorem IsDeadZoneCutoff.contDiff_deriv {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by
  have hinf : ContDiff ℝ ∞ ψ := hψ.contDiff
  exact (contDiff_infty_iff_deriv.mp hinf).2

/-- Derivative of `smoothDeadAct ψ ε` everywhere on `ℝ`. -/
theorem hasDerivAt_smoothDeadAct {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {ε : ℝ} (hε : 0 < ε)
    (z : ℝ) : HasDerivAt (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε z) z := by
  have hdiff : DifferentiableAt ℝ ψ (z / ε) :=
    (hψ.contDiff.differentiable (by simp)).differentiableAt
  have hcomp : HasDerivAt (fun x ↦ ψ (x / ε)) (deriv ψ (z / ε) * ε⁻¹) z := by
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / ε) ε⁻¹ z := by
      simpa only [id_eq, div_eq_mul_inv, one_mul] using (hasDerivAt_id z).mul_const ε⁻¹
    exact hdiff.hasDerivAt.comp z hdiv
  refine ((hasDerivAt_id z).mul hcomp).congr_deriv ?_
  dsimp only [smoothDeadActDeriv, id_eq]
  rw [one_mul]
  congr 1
  field_simp [hε.ne']

/-- For `z ≤ 0`, `smoothDeadAct ψ ε z = 0`. -/
theorem smoothDeadAct_eq_zero_of_nonpos {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {ε z : ℝ}
    (hε : 0 < ε) (hz : z ≤ 0) : smoothDeadAct ψ ε z = 0 := by
  rw [smoothDeadAct_def, hψ.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz hε.le), mul_zero]

/-- On `(-∞, 0)`, `deriv ψ` vanishes identically. -/
theorem IsDeadZoneCutoff.deriv_eq_zero_of_neg {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {t : ℝ}
    (ht : t < 0) : deriv ψ t = 0 := by
  have hev : ψ =ᶠ[𝓝 t] 0 := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact hψ.zero_of_nonpos hs.le
  rw [hev.deriv_eq]
  simp only [Pi.zero_def, deriv_const]

/-- On `(1, ∞)`, `deriv ψ` vanishes identically. -/
theorem IsDeadZoneCutoff.deriv_eq_zero_of_one_lt {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {t : ℝ}
    (ht : 1 < t) : deriv ψ t = 0 := by
  have hev : ψ =ᶠ[𝓝 t] fun _ ↦ 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hψ.one_of_one_le hs.le
  rw [hev.deriv_eq, deriv_const]

/-- For `z ≤ 0`, `smoothDeadActDeriv ψ ε z = 0`. -/
theorem smoothDeadActDeriv_eq_zero_of_nonpos {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {ε z : ℝ}
    (hε : 0 < ε) (hz : z ≤ 0) : smoothDeadActDeriv ψ ε z = 0 := by
  rw [smoothDeadActDeriv_def]
  rcases eq_or_lt_of_le hz with rfl | hneg
  · rw [zero_div, hψ.zero_of_nonpos le_rfl, zero_mul, add_zero]
  · have hdiv : z / ε < 0 := div_neg_of_neg_of_pos hneg hε
    rw [hψ.zero_of_nonpos hdiv.le, hψ.deriv_eq_zero_of_neg hdiv, mul_zero, add_zero]

/-- For `ε ≤ z`, `smoothDeadAct ψ ε z = z`. -/
theorem smoothDeadAct_eq_self_of_le {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {ε z : ℝ}
    (hε : 0 < ε) (hz : ε ≤ z) : smoothDeadAct ψ ε z = z := by
  rw [smoothDeadAct_def, hψ.one_of_one_le ((one_le_div hε).mpr hz), mul_one]

/-- Nonnegativity of `smoothDeadAct ψ ε z` on `ℝ` (`0 ≤ σ_ε(z)`). -/
theorem smoothDeadAct_nonneg {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {ε : ℝ} (hε : 0 < ε)
    (z : ℝ) : 0 ≤ smoothDeadAct ψ ε z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [smoothDeadAct_eq_zero_of_nonpos hψ hε hz]
  · rw [smoothDeadAct_def]
    exact mul_nonneg hz.le (hψ.mem_Icc _).1

/-- Strict positivity of `smoothDeadAct ψ ε z` for `z > 0`. -/
theorem smoothDeadAct_pos_of_pos {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {ε z : ℝ}
    (hε : 0 < ε) (hz : 0 < z) : 0 < smoothDeadAct ψ ε z := by
  rw [smoothDeadAct_def]
  exact mul_pos hz (hψ.pos_of_pos (div_pos hz hε))

/-- Nonnegativity of `deriv ψ t` for all `t : ℝ`. -/
theorem IsDeadZoneCutoff.deriv_nonneg {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) (t : ℝ) :
    0 ≤ deriv ψ t :=
  hψ.monotone.deriv_nonneg

/-- Strict positivity of `smoothDeadActDeriv ψ ε z` for `z > 0` (`app:sigma-properties`). -/
theorem smoothDeadActDeriv_pos_of_pos {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {ε z : ℝ}
    (hε : 0 < ε) (hz : 0 < z) : 0 < smoothDeadActDeriv ψ ε z := by
  rw [smoothDeadActDeriv_def]
  have h1 : 0 < ψ (z / ε) := hψ.pos_of_pos (div_pos hz hε)
  have h2 : 0 ≤ (z / ε) * deriv ψ (z / ε) :=
    mul_nonneg (div_pos hz hε).le (hψ.deriv_nonneg _)
  linarith

/-- Nonnegativity of `smoothDeadActDeriv ψ ε z` everywhere on `ℝ`. -/
theorem smoothDeadActDeriv_nonneg {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {ε : ℝ}
    (hε : 0 < ε) (z : ℝ) : 0 ≤ smoothDeadActDeriv ψ ε z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [smoothDeadActDeriv_eq_zero_of_nonpos hψ hε hz]
  · exact (smoothDeadActDeriv_pos_of_pos hψ hε hz).le

/-- Fundamental inequality `σ_ε(z) ≤ z * σ_ε'(z)` for `0 ≤ z` (`\label{app:sigma-properties}`). -/
theorem smoothDeadAct_le_mul_smoothDeadActDeriv {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ)
    {ε z : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) :
    smoothDeadAct ψ ε z ≤ z * smoothDeadActDeriv ψ ε z := by
  rw [smoothDeadAct_def, smoothDeadActDeriv_def]
  have h2 : 0 ≤ (z / ε) * deriv ψ (z / ε) :=
    mul_nonneg (div_nonneg hz hε.le) (hψ.deriv_nonneg _)
  nlinarith

/-- Linear growth bound `|smoothDeadAct ψ ε z| ≤ |z|` everywhere on `ℝ`. -/
theorem abs_smoothDeadAct_le {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) (ε z : ℝ) :
    |smoothDeadAct ψ ε z| ≤ |z| := by
  rw [smoothDeadAct_def, abs_mul]
  have hmem := hψ.mem_Icc (z / ε)
  have habs : |ψ (z / ε)| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  exact mul_le_of_le_one_right (abs_nonneg z) habs

/-- Uniform global bound on `smoothDeadActDeriv ψ ε`. -/
theorem smoothDeadActDeriv_bounded {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) (ε : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, |smoothDeadActDeriv ψ ε z| ≤ M := by
  have hcont : Continuous fun t : ℝ ↦ |deriv ψ t| :=
    hψ.contDiff_deriv.continuous.abs
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hcont.continuousOn
  let Mψ : ℝ := |deriv ψ t₀|
  have hMψ : 0 ≤ Mψ := abs_nonneg _
  refine ⟨1 + Mψ, by positivity, fun z ↦ ?_⟩
  rw [smoothDeadActDeriv_def]
  have hmem := hψ.mem_Icc (z / ε)
  have h1 : |ψ (z / ε)| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have h2 : |(z / ε) * deriv ψ (z / ε)| ≤ Mψ := by
    rcases lt_or_ge (z / ε) 0 with hneg | hnn
    · rw [hψ.deriv_eq_zero_of_neg hneg, mul_zero, abs_zero]; exact hMψ
    · rcases le_or_gt (z / ε) 1 with hle | hgt
      · rw [abs_mul, abs_of_nonneg hnn]
        have hd : |deriv ψ (z / ε)| ≤ Mψ := ht₀ ⟨hnn, hle⟩
        exact (mul_le_mul hle hd (abs_nonneg _) zero_le_one).trans_eq (one_mul Mψ)
      · rw [hψ.deriv_eq_zero_of_one_lt hgt, mul_zero, abs_zero]; exact hMψ
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `smoothDeadAct ψ ε` is `C¹` on `ℝ`. -/
theorem contDiff_smoothDeadAct {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) (ε : ℝ) :
    ContDiff ℝ 1 (smoothDeadAct ψ ε) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.contDiff.of_le (by simp)
  change ContDiff ℝ 1 fun z : ℝ ↦ z * ψ (z / ε)
  exact contDiff_id.mul (hψ1.comp (contDiff_id.div_const ε))

/-- `smoothDeadActDeriv ψ ε` is `C¹` on `ℝ`. -/
theorem contDiff_smoothDeadActDeriv {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) (ε : ℝ) :
    ContDiff ℝ 1 (smoothDeadActDeriv ψ ε) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.contDiff.of_le (by simp)
  have hd1 : ContDiff ℝ 1 (deriv ψ) := hψ.contDiff_deriv.of_le (by simp)
  change ContDiff ℝ 1 fun z : ℝ ↦ ψ (z / ε) + (z / ε) * deriv ψ (z / ε)
  exact (hψ1.comp (contDiff_id.div_const ε)).add
    ((contDiff_id.div_const ε).mul (hd1.comp (contDiff_id.div_const ε)))

end SmoothDeadZoneCutoff

section SmoothedVectorFields

/-- Negative gradient vector field `-∑_{a,b} smoothedGateGrad p a b (σ z_{ab}) (σ' z_{ab}) w`
of the smoothed loss `smoothedLoss p σ`. -/
noncomputable def smoothedLossField (p : ℕ) [NeZero p] (σ σ' : ℝ → ℝ) (θ : ParamSpace p) :
    ParamSpace p :=
  -∑ a : ZMod p, ∑ b : ZMod p,
    smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ)

/-- Single central-gate smooth vector field `-smoothedGateGrad p 0 0 (σ z_{00}) (σ' z_{00}) w`.
-/
noncomputable def centralSmoothActField (p : ℕ) [NeZero p] (σ σ' : ℝ → ℝ) (θ : ParamSpace p) :
    ParamSpace p :=
  -smoothedGateGrad p 0 0 (σ (preact p θ 0 0)) (σ' (preact p θ 0 0)) (wPart p θ)

variable {p : ℕ} [NeZero p]

/-- Definitional formula for `smoothedLossField`. -/
theorem smoothedLossField_def (σ σ' : ℝ → ℝ) (θ : ParamSpace p) :
    smoothedLossField p σ σ' θ =
      -∑ a : ZMod p, ∑ b : ZMod p,
        smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ) := by rfl

/-- Definitional formula for `centralSmoothActField`. -/
theorem centralSmoothActField_def (σ σ' : ℝ → ℝ) (θ : ParamSpace p) :
    centralSmoothActField p σ σ' θ =
      -smoothedGateGrad p 0 0 (σ (preact p θ 0 0)) (σ' (preact p θ 0 0)) (wPart p θ) := by rfl

/-- Exact identification `-gradient (smoothedLoss p σ) θ = smoothedLossField p σ σ' θ`. -/
theorem neg_gradient_smoothedLoss_eq {σ σ' : ℝ → ℝ}
    (hσ : ∀ z : ℝ, HasDerivAt σ (σ' z) z) (θ : ParamSpace p) :
    -gradient (smoothedLoss p σ) θ = smoothedLossField p σ σ' θ := by
  have hf := hasFDerivAt_smoothedLoss (p := p) (σ := σ) (σ' := σ') (θ := θ)
    fun a b ↦ hσ (preact p θ a b)
  have hgrad : HasGradientAt (smoothedLoss p σ)
      (∑ a : ZMod p, ∑ b : ZMod p,
        smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ)) θ := hf
  rw [hgrad.gradient, smoothedLossField_def]

/-- When all non-central preactivations are nonpositive, `smoothedLossField` reduces exactly to
`centralSmoothActField`. -/
theorem smoothedLossField_eq_centralSmoothActField {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ)
    {ε : ℝ} (hε : 0 < ε) {θ : ParamSpace p}
    (hoff : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b ≤ 0) :
    smoothedLossField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε) θ =
      centralSmoothActField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε) θ := by
  rw [smoothedLossField_def, centralSmoothActField_def]
  congr 1
  have hzero : ∀ a b : ZMod p, (a, b) ≠ (0, 0) →
      smoothedGateGrad p a b
        (smoothDeadAct ψ ε (preact p θ a b))
        (smoothDeadActDeriv ψ ε (preact p θ a b)) (wPart p θ) = 0 := fun a b hab ↦ by
    rw [smoothDeadAct_eq_zero_of_nonpos hψ hε (hoff a b hab),
      smoothDeadActDeriv_eq_zero_of_nonpos hψ hε (hoff a b hab), smoothedGateGrad_def]
    simp only [zero_mul, zero_smul]
    exact smul_eq_zero.mpr (Or.inr (by ext ⟨i, c⟩; fin_cases i <;> simp [mkParam_def]))
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · rw [Finset.sum_eq_single (0 : ZMod p)]
    · intro b _ hb0; exact hzero 0 b fun h ↦ hb0 (congrArg Prod.snd h)
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  · intro a _ ha0
    exact Finset.sum_eq_zero fun b _ ↦ hzero a b fun h ↦ ha0 (congrArg Prod.fst h)
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- `centralSmoothActField` vanishes whenever `preact p θ 0 0 ≤ 0`. -/
theorem centralSmoothActField_eq_zero_of_nonpos {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ)
    {ε : ℝ} (hε : 0 < ε) {θ : ParamSpace p} (h0 : preact p θ 0 0 ≤ 0) :
    centralSmoothActField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε) θ = 0 := by
  rw [centralSmoothActField_def, smoothDeadAct_eq_zero_of_nonpos hψ hε h0,
    smoothDeadActDeriv_eq_zero_of_nonpos hψ hε h0, smoothedGateGrad_def]
  simp only [zero_mul, zero_smul]
  exact neg_eq_zero.mpr (smul_eq_zero.mpr
    (Or.inr (by ext ⟨i, c⟩; fin_cases i <;> simp [mkParam_def])))

private lemma contDiff_smoothedGateGrad_comp {σ σ' : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ' : ContDiff ℝ 1 σ') (a b : ZMod p) :
    ContDiff ℝ 1 fun θ : ParamSpace p ↦
      smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ) := by
  have hpre : ContDiff ℝ 1 fun θ : ParamSpace p ↦ preact p θ a b := by
    simpa only [← preactCLM_apply] using (preactCLM p a b).contDiff
  have hact : ContDiff ℝ 1 fun θ : ParamSpace p ↦ σ (preact p θ a b) := hσ.comp hpre
  have hdact : ContDiff ℝ 1 fun θ : ParamSpace p ↦ σ' (preact p θ a b) := hσ'.comp hpre
  have hw_coord : ∀ c : ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦ wPart p θ c := fun c ↦
    (EuclideanSpace.proj c).contDiff.comp (wPart p).contDiff
  have hexp : ∀ c : ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦
      Real.exp (σ (preact p θ a b) * wPart p θ c) := fun c ↦
    (hact.mul (hw_coord c)).exp
  have hZ : ContDiff ℝ 1 fun θ : ParamSpace p ↦
      ∑ d : ZMod p, Real.exp (σ (preact p θ a b) * wPart p θ d) :=
    ContDiff.sum fun d _ ↦ hexp d
  have hsoft : ∀ c : ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦
      softmaxProb p (σ (preact p θ a b)) (wPart p θ) c := fun c ↦ by
    simp_rw [softmaxProb_def]
    exact (hexp c).div hZ fun θ ↦ (sum_exp_pos _ _).ne'
  have hslope : ContDiff ℝ 1 fun θ : ParamSpace p ↦
      lossSlope p (a + b) (σ (preact p θ a b)) (wPart p θ) := by
    simp_rw [lossSlope_def]
    exact (ContDiff.sum fun c _ ↦ (hsoft c).mul (hw_coord c)).sub (hw_coord (a + b))
  have hcoord : ∀ k : Fin 3 × ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦
      smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ) k := by
    intro ⟨i, c⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · have heq : (fun θ : ParamSpace p ↦
          smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ) (0, c)) =
          fun θ ↦ ((p : ℝ) ^ 2)⁻¹ *
            ((σ' (preact p θ a b) *
              lossSlope p (a + b) (σ (preact p θ a b)) (wPart p θ)) * eVec p a c) := by
        ext θ; simp [smoothedGateGrad_def, mkParam_def]
      rw [heq]; exact contDiff_const.mul ((hdact.mul hslope).mul contDiff_const)
    · have heq : (fun θ : ParamSpace p ↦
          smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ) (1, c)) =
          fun θ ↦ ((p : ℝ) ^ 2)⁻¹ *
            ((σ' (preact p θ a b) *
              lossSlope p (a + b) (σ (preact p θ a b)) (wPart p θ)) * eVec p b c) := by
        ext θ; simp [smoothedGateGrad_def, mkParam_def]
      rw [heq]; exact contDiff_const.mul ((hdact.mul hslope).mul contDiff_const)
    · have heq : (fun θ : ParamSpace p ↦
          smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ) (2, c)) =
          fun θ ↦ ((p : ℝ) ^ 2)⁻¹ * (σ (preact p θ a b) *
            (softmaxProb p (σ (preact p θ a b)) (wPart p θ) c - if c = a + b then 1 else 0)) := by
        ext θ; simp [smoothedGateGrad_def, mkParam_def]
      rw [heq]; exact contDiff_const.mul (hact.mul ((hsoft c).sub contDiff_const))
  have hpi : (fun θ : ParamSpace p ↦
      smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ)) =
      (EuclideanSpace.equiv (Fin 3 × ZMod p) ℝ).symm ∘ fun θ k ↦
        smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ) k := by
    ext θ k; rfl
  rw [hpi]
  exact (EuclideanSpace.equiv (Fin 3 × ZMod p) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcoord)

/-- `smoothedLossField` is `C¹` on `ParamSpace p`. -/
theorem contDiff_smoothedLossField {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) (ε : ℝ) :
    ContDiff ℝ 1 (smoothedLossField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε)) :=
  (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    contDiff_smoothedGateGrad_comp (contDiff_smoothDeadAct hψ ε)
      (contDiff_smoothDeadActDeriv hψ ε) a b).neg

/-- `centralSmoothActField` is `C¹` on `ParamSpace p`. -/
theorem contDiff_centralSmoothActField {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) (ε : ℝ) :
    ContDiff ℝ 1 (centralSmoothActField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε)) :=
  (contDiff_smoothedGateGrad_comp (contDiff_smoothDeadAct hψ ε)
    (contDiff_smoothDeadActDeriv hψ ε) 0 0).neg

private lemma norm_smoothedGateGrad_le {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ)
    {ε M : ℝ} (hM : 0 ≤ M) (hMbd : ∀ z : ℝ, |smoothDeadActDeriv ψ ε z| ≤ M)
    (a b : ZMod p) (θ : ParamSpace p) :
    ‖smoothedGateGrad p a b (smoothDeadAct ψ ε (preact p θ a b))
      (smoothDeadActDeriv ψ ε (preact p θ a b)) (wPart p θ)‖ ≤
      ((p : ℝ) ^ 2)⁻¹ * ((4 * M + 2 * Real.sqrt p) * ‖θ‖) := by
  rw [smoothedGateGrad_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hw_le : ‖wPart p θ‖ ≤ ‖θ‖ := norm_wPart_le θ
  have hcoord : ∀ c : ZMod p, |wPart p θ c| ≤ ‖θ‖ := fun c ↦
    (Real.norm_eq_abs (wPart p θ c) ▸ PiLp.norm_apply_le (wPart p θ) c).trans hw_le
  set h := smoothDeadAct ψ ε (preact p θ a b)
  set h' := smoothDeadActDeriv ψ ε (preact p θ a b)
  have hls : |lossSlope p (a + b) h (wPart p θ)| ≤ 2 * ‖θ‖ := by
    rw [lossSlope_def]
    have hsum : |∑ c : ZMod p, softmaxProb p h (wPart p θ) c * wPart p θ c| ≤ ‖θ‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ c : ZMod p, |softmaxProb p h (wPart p θ) c * wPart p θ c|
          ≤ ∑ c : ZMod p, softmaxProb p h (wPart p θ) c * ‖θ‖ := Finset.sum_le_sum fun c _ ↦ by
            rw [abs_mul, abs_of_nonneg (softmaxProb_pos _ _ _).le]
            exact mul_le_mul_of_nonneg_left (hcoord c) (softmaxProb_pos _ _ _).le
        _ = ‖θ‖ := by rw [← Finset.sum_mul, sum_softmaxProb, one_mul]
    exact (abs_sub _ _).trans (by linarith [hcoord (a + b)])
  have hpre : |preact p θ a b| ≤ 2 * ‖θ‖ := by
    rw [preact_def]
    have hu := (Real.norm_eq_abs (uPart p θ a) ▸ PiLp.norm_apply_le (uPart p θ) a).trans
      (norm_uPart_le θ)
    have hv := (Real.norm_eq_abs (vPart p θ b) ▸ PiLp.norm_apply_le (vPart p θ) b).trans
      (norm_vPart_le θ)
    exact (abs_add_le _ _).trans (by linarith)
  have hact : |h| ≤ 2 * ‖θ‖ := (abs_smoothDeadAct_le hψ ε _).trans hpre
  have hcoef : |h' * lossSlope p (a + b) h (wPart p θ)| ≤ 2 * M * ‖θ‖ := by
    rw [abs_mul]
    exact (mul_le_mul (hMbd _) hls (abs_nonneg _) hM).trans_eq (by ring)
  let wg : VecSpace p := WithLp.toLp 2 fun c : ZMod p ↦
    h * (softmaxProb p h (wPart p θ) c - if c = a + b then 1 else 0)
  have hwg : ‖wg‖ ≤ 2 * Real.sqrt p * ‖θ‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    have hterm : ∀ c : ZMod p, ‖wg c‖ ^ 2 ≤ (2 * ‖θ‖) ^ 2 := fun c ↦ by
      rw [Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      change |h * (softmaxProb p h (wPart p θ) c - if c = a + b then 1 else 0)| ≤ _
      rw [abs_mul]
      have h0 := (softmaxProb_pos h (wPart p θ) c).le
      have h1 := softmaxProb_le_one h (wPart p θ) c
      have hdiff : |softmaxProb p h (wPart p θ) c - if c = a + b then 1 else 0| ≤ 1 := by
        split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul hact hdiff (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (Finset.sum_le_sum fun c _ ↦ hterm c).trans_eq
      (by simp [ZMod.card, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring)
  have hmk : ‖mkParam p ((h' * lossSlope p (a + b) h (wPart p θ)) • eVec p a)
      ((h' * lossSlope p (a + b) h (wPart p θ)) • eVec p b) wg‖ ≤
      (4 * M + 2 * Real.sqrt p) * ‖θ‖ := by
    have hsq : ‖mkParam p ((h' * lossSlope p (a + b) h (wPart p θ)) • eVec p a)
        ((h' * lossSlope p (a + b) h (wPart p θ)) • eVec p b) wg‖ ^ 2 ≤
        ((4 * M + 2 * Real.sqrt p) * ‖θ‖) ^ 2 := by
      rw [norm_sq_mkParam, norm_smul, norm_smul, norm_eVec, norm_eVec, mul_one, Real.norm_eq_abs]
      nlinarith [norm_nonneg wg, sq_nonneg (‖wg‖ - 2 * Real.sqrt p * ‖θ‖),
        abs_nonneg (h' * lossSlope p (a + b) h (wPart p θ)), Real.sqrt_nonneg p, norm_nonneg θ]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact hmk

/-- Global linear growth bound on `centralSmoothActField`. -/
theorem linearGrowth_centralSmoothActField {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ParamSpace p,
      ‖centralSmoothActField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε) θ‖ ≤
        C * ‖θ‖ + 0 := by
  obtain ⟨M, hM, hMbd⟩ := smoothDeadActDeriv_bounded hψ ε
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
    nlinarith
  have hinv : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  refine ⟨4 * M + 2 * Real.sqrt p, by positivity, fun θ ↦ ?_⟩
  rw [add_zero, centralSmoothActField_def, norm_neg]
  exact (norm_smoothedGateGrad_le hψ hM hMbd 0 0 θ).trans
    (mul_le_of_le_one_left (by positivity) hinv)

/-- Global linear growth bound on `smoothedLossField`. -/
theorem linearGrowth_smoothedLossField {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ParamSpace p,
      ‖smoothedLossField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε) θ‖ ≤ C * ‖θ‖ + 0 := by
  obtain ⟨M, hM, hMbd⟩ := smoothDeadActDeriv_bounded hψ ε
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  refine ⟨4 * M + 2 * Real.sqrt p, by positivity, fun θ ↦ ?_⟩
  rw [add_zero, smoothedLossField_def, norm_neg]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)).trans ?_
  refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    norm_smoothedGateGrad_le hψ hM hMbd a b θ).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hp_ne]

end SmoothedVectorFields

end

end Papers.arxiv_2608_04451
