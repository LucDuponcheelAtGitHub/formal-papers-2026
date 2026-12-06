module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13105.Defs
public import PaperLib.Analysis.RadonTransform.FilteredBackprojectionExt

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Perturbative Radon Inversion, Multi-Speed Extrapolation, and Critical Speed (§3.2)

This module formalizes the second half of Section 3.2 of `arXiv:2608.13105v1`
(`Tomography.tex:583–642`):
- Linearized filtered backprojection `effectiveField_expansion` giving
  $\mathbf{F}_v = \mathbf{F} + \epsilon \mathbf{G}_1[\mathbf{F}] +
  \epsilon^2 \mathbf{G}_2[\mathbf{F}] + \mathcal{R}^{-1}[\mathbf{R}]$.
- Single-speed first-order and second-order iterative cancellation
  (`singleSpeed_first_iteration_cancel`, `secondOrder_iteration_step`,
  `secondOrder_iteration_cancel`).
- Exact two-speed and three-speed extrapolation formulas and error bounds
  (`twoSpeed_extrapolation_formula`, `twoSpeed_extrapolation_error`,
  `threeSpeed_quadratic_extrapolation`).
- Critical speed characterization `criticalSpeed_eq_sqrt_two_div_mass` and the footnote
  counterexample `erratum_criticalSpeed_footnote_counterexample` (`Tomography.tex:619`).
-/

public section

namespace Papers.arxiv_2608_13105

open InnerProductSpace MeasureTheory Filter Topology

section InversionAndExtrapolation

/-- Effective (naively reconstructed) force field $\mathbf{F}_v(\mathbf{x}) =
\mathcal{R}^{-1}[\mathbf{J}_v](\mathbf{x})$ (`Tomography.tex:585`). -/
noncomputable def effectiveField
    (J : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := vecFilteredBackprojection J x

theorem effectiveField_def : effectiveField = fun J x ↦ vecFilteredBackprojection J x := by rfl

@[simp, grind =] theorem effectiveField_apply
    (J : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    effectiveField J x = vecFilteredBackprojection J x := by rfl

/-- First-order perturbative correction field $\mathbf{G}_1[\mathbf{F}]$ (`Tomography.tex:592`). -/
noncomputable def pertG1
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m δU : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vecFilteredBackprojection
    (fun θ ρ ↦ pertQ F (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) m δU) x

theorem pertG1_def : pertG1 = fun F m δU x ↦ vecFilteredBackprojection
    (fun θ ρ ↦ pertQ F (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) m δU) x := by rfl

@[simp, grind =] theorem pertG1_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m δU : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pertG1 F m δU x = vecFilteredBackprojection
      (fun θ ρ ↦ pertQ F (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) m δU) x := by rfl

/-- Second-order perturbative correction field $\mathbf{G}_2[\mathbf{F}]$
(`Tomography.tex:593`). -/
noncomputable def pertG2
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m δU : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vecFilteredBackprojection
    (fun θ ρ ↦ pertP F (chordEntry θ ρ) (unitTangent θ) (unitNormal θ) (chordLength ρ) m δU) x

theorem pertG2_def : pertG2 = fun F m δU x ↦ vecFilteredBackprojection
    (fun θ ρ ↦ pertP F (chordEntry θ ρ) (unitTangent θ) (unitNormal θ) (chordLength ρ) m δU)
    x := by rfl

@[simp, grind =] theorem pertG2_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m δU : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pertG2 F m δU x = vecFilteredBackprojection
      (fun θ ρ ↦ pertP F (chordEntry θ ρ) (unitTangent θ) (unitNormal θ) (chordLength ρ) m δU)
      x := by rfl

private lemma vecRadonTransform_fbp {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsupp : HasCompactSupport F) (hf : ContDiff ℝ 3 F) (x : EuclideanSpace ℝ (Fin 2)) :
    vecFilteredBackprojection
        (fun θ ρ ↦ vecRadonTransform F (MeasureTheory.unitCircleMap θ) ρ) x = F x := by
  ext i; rw [vecFilteredBackprojection_apply]
  have hsi : HasCompactSupport (fun y ↦ F y i) :=
    hsupp.comp_left (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (by simp)
  have hfi : ContDiff ℝ 3 (fun y ↦ F y i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hf
  change scalarFilteredBackprojection
      (fun θ ρ ↦ (vecRadonTransform F (MeasureTheory.unitCircleMap θ) ρ).ofLp i) x = F x i
  rw [scalarFilteredBackprojection_apply]; simp only [vecRadonTransform_apply, unitNormal_apply]
  exact (MeasureTheory.realRadonTransform_filtered_backprojection hsi hfi x).symm

private def SinogramReg (x : EuclideanSpace ℝ (Fin 2))
    (J : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ,
    DifferentiableAt ℝ (fun ρ' ↦ J θ ρ' i) ρ) ∧
  (∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasCompactSupport (deriv fun ρ' ↦ J θ ρ' i)) ∧
  (∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ContDiff ℝ 1 (deriv fun ρ' ↦ J θ ρ' i)) ∧
  (∀ i : Fin 2, IntervalIntegrable
    (fun θ ↦ (Complex.hilbertTransformPV
      (fun ρ ↦ ((deriv (fun ρ' ↦ J θ ρ' i) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re)
    volume 0 Real.pi)

private lemma sinogramReg_smul {x : EuclideanSpace ℝ (Fin 2)} (c : ℝ)
    {J : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} (h : SinogramReg x J) : SinogramReg x (c • J) := by
  have hfun : ∀ i θ, (fun ρ' ↦ (c • J) θ ρ' i) = fun ρ' ↦ c * J θ ρ' i := fun _ _ ↦
    funext fun _ ↦ by simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  have hd : ∀ i θ, θ ∈ Set.Icc (0 : ℝ) Real.pi →
      (deriv fun ρ' ↦ (c • J) θ ρ' i) = fun ρ' ↦ c * deriv (fun s ↦ J θ s i) ρ' :=
    fun i θ hθ ↦ by rw [hfun]; exact funext fun ρ ↦ deriv_const_mul c (h.1 i θ hθ ρ)
  refine ⟨fun i θ hθ ρ ↦ by rw [hfun]; exact (h.1 i θ hθ ρ).const_mul c,
    fun i θ hθ ↦ by rw [hd i θ hθ]; exact (h.2.1 i θ hθ).mul_left,
    fun i θ hθ ↦ by rw [hd i θ hθ]; exact contDiff_const.mul (h.2.2.1 i θ hθ), fun i ↦ ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
    ((h.2.2.2 i).const_mul c)).congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  have hθ' := Set.Ioc_subset_Icc_self hθ
  have hcx : (fun ρ ↦ ((deriv (fun ρ' ↦ (c • J) θ ρ' i) ρ : ℝ) : ℂ)) =
      fun ρ ↦ (c : ℂ) * ((deriv (fun ρ' ↦ J θ ρ' i) ρ : ℝ) : ℂ) :=
    funext fun ρ ↦ by rw [hd i θ hθ', Complex.ofReal_mul]
  rw [hcx, Complex.hilbertTransformPV_const_mul
    (u := fun ρ ↦ ((deriv (fun ρ' ↦ J θ ρ' i) ρ : ℝ) : ℂ))
    ((h.2.1 i θ hθ').comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (h.2.2.1 i θ hθ')), Complex.re_ofReal_mul]

private lemma sinogramReg_add {x : EuclideanSpace ℝ (Fin 2)}
    {J₁ J₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : SinogramReg x J₁) (h₂ : SinogramReg x J₂) : SinogramReg x (J₁ + J₂) := by
  have hfun : ∀ i θ, (fun ρ' ↦ (J₁ + J₂) θ ρ' i) = fun ρ' ↦ J₁ θ ρ' i + J₂ θ ρ' i :=
    fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, PiLp.add_apply]
  have hd : ∀ i θ, θ ∈ Set.Icc (0 : ℝ) Real.pi → (deriv fun ρ' ↦ (J₁ + J₂) θ ρ' i) =
      fun ρ' ↦ deriv (fun s ↦ J₁ θ s i) ρ' + deriv (fun s ↦ J₂ θ s i) ρ' :=
    fun i θ hθ ↦ by rw [hfun]; exact funext fun ρ ↦ deriv_add (h₁.1 i θ hθ ρ) (h₂.1 i θ hθ ρ)
  refine ⟨fun i θ hθ ρ ↦ by rw [hfun]; exact (h₁.1 i θ hθ ρ).add (h₂.1 i θ hθ ρ),
    fun i θ hθ ↦ by rw [hd i θ hθ]; exact (h₁.2.1 i θ hθ).add (h₂.2.1 i θ hθ),
    fun i θ hθ ↦ by rw [hd i θ hθ]; exact (h₁.2.2.1 i θ hθ).add (h₂.2.2.1 i θ hθ), fun i ↦ ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
    ((h₁.2.2.2 i).add (h₂.2.2.2 i))).congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  have hθ' := Set.Ioc_subset_Icc_self hθ
  have hcx : (fun ρ ↦ ((deriv (fun ρ' ↦ (J₁ + J₂) θ ρ' i) ρ : ℝ) : ℂ)) =
      fun ρ ↦ ((deriv (fun ρ' ↦ J₁ θ ρ' i) ρ : ℝ) : ℂ) +
        ((deriv (fun ρ' ↦ J₂ θ ρ' i) ρ : ℝ) : ℂ) :=
    funext fun ρ ↦ by rw [hd i θ hθ', Complex.ofReal_add]
  rw [hcx, Complex.hilbertTransformPV_add
    (u := fun ρ ↦ ((deriv (fun ρ' ↦ J₁ θ ρ' i) ρ : ℝ) : ℂ))
    (v := fun ρ ↦ ((deriv (fun ρ' ↦ J₂ θ ρ' i) ρ : ℝ) : ℂ))
    ((h₁.2.1 i θ hθ').comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (h₁.2.2.1 i θ hθ'))
    ((h₂.2.1 i θ hθ').comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (h₂.2.2.1 i θ hθ')), Complex.add_re]

/-- Linearized filtered backprojection expansion $\mathbf{F}_v = \mathbf{F} + \epsilon
\mathbf{G}_1[\mathbf{F}] + \epsilon^2 \mathbf{G}_2[\mathbf{F}] + \mathcal{R}^{-1}[\mathbf{R}]$
(`Tomography.tex:585–594`). -/
theorem effectiveField_expansion
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF_supp : HasCompactSupport F) (hF_cd : ContDiff ℝ 3 F)
    {R : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {m δU ε : ℝ} (x : EuclideanSpace ℝ (Fin 2))
    (h_reg : ∀ J : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      (J = (fun θ ρ ↦ vecRadonTransform F (MeasureTheory.unitCircleMap θ) ρ) ∨
       J = (fun θ ρ ↦ pertQ F (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) m δU) ∨
       J = (fun θ ρ ↦ pertP F (chordEntry θ ρ) (unitTangent θ) (unitNormal θ)
         (chordLength ρ) m δU) ∨ J = R) →
      (∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ,
        DifferentiableAt ℝ (fun ρ' ↦ J θ ρ' i) ρ) ∧
      (∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasCompactSupport (deriv fun ρ' ↦ J θ ρ' i)) ∧
      (∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ContDiff ℝ 1 (deriv fun ρ' ↦ J θ ρ' i)) ∧
      (∀ i : Fin 2, IntervalIntegrable (fun θ ↦ (Complex.hilbertTransformPV
        (fun ρ ↦ ((deriv (fun ρ' ↦ J θ ρ' i) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re)
        volume 0 Real.pi)) :
    let J_inf := fun θ ρ ↦ vecRadonTransform F (MeasureTheory.unitCircleMap θ) ρ
    let Q := fun θ ρ ↦ pertQ F (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) m δU
    let P := fun θ ρ ↦ pertP F (chordEntry θ ρ) (unitTangent θ) (unitNormal θ) (chordLength ρ) m δU
    effectiveField (J_inf + (ε • Q + (ε ^ 2 • P + R))) x =
      F x + ε • pertG1 F m δU x + ε ^ 2 • pertG2 F m δU x + effectiveField R x := by
  intro J_inf Q P
  have hJ : SinogramReg x J_inf := h_reg J_inf (Or.inl rfl)
  have hQ : SinogramReg x Q := h_reg Q (Or.inr (Or.inl rfl))
  have hP : SinogramReg x P := h_reg P (Or.inr (Or.inr (Or.inl rfl)))
  have hR : SinogramReg x R := h_reg R (Or.inr (Or.inr (Or.inr rfl)))
  have hεQ := sinogramReg_smul ε hQ; have hε2P := sinogramReg_smul (ε ^ 2) hP
  have hε2PR := sinogramReg_add hε2P hR; have htail := sinogramReg_add hεQ hε2PR
  rw [effectiveField_apply,
    vecFilteredBackprojection_add x hJ.1 htail.1 hJ.2.1 htail.2.1 hJ.2.2.1 htail.2.2.1
      hJ.2.2.2 htail.2.2.2,
    vecFilteredBackprojection_add x hεQ.1 hε2PR.1 hεQ.2.1 hε2PR.2.1 hεQ.2.2.1 hε2PR.2.2.1
      hεQ.2.2.2 hε2PR.2.2.2,
    vecFilteredBackprojection_add x hε2P.1 hR.1 hε2P.2.1 hR.2.1 hε2P.2.2.1 hR.2.2.1
      hε2P.2.2.2 hR.2.2.2,
    vecFilteredBackprojection_smul ε x hQ.1 hQ.2.1 hQ.2.2.1,
    vecFilteredBackprojection_smul (ε ^ 2) x hP.1 hP.2.1 hP.2.2.1,
    vecRadonTransform_fbp hF_supp hF_cd x, pertG1_apply, pertG2_apply, effectiveField_apply]
  module

/-- Single-speed first-order iteration $\mathbf{F}^{(1)} = \mathbf{F}_v - \epsilon
\mathbf{G}_1[\mathbf{F}_v]$ cancels the $O(\epsilon)$ bias, leaving $O(\epsilon^2)$ error
(`Tomography.tex:617`). -/
theorem singleSpeed_first_iteration_cancel
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G₁ : V → V} {F F_v : V} {ε C_v M₁ K₁ : ℝ} (hε : 0 ≤ ε) (hK₁ : 0 ≤ K₁)
    (hFv : ‖F_v - (F + ε • G₁ F)‖ ≤ C_v * ε ^ 2) (hdiff : ‖F_v - F‖ ≤ M₁ * ε)
    (hG₁_lip : ‖G₁ F_v - G₁ F‖ ≤ K₁ * ‖F_v - F‖) :
    ‖(F_v - ε • G₁ F_v) - F‖ ≤ (C_v + K₁ * M₁) * ε ^ 2 := by
  rw [show (F_v - ε • G₁ F_v) - F = (F_v - (F + ε • G₁ F)) - ε • (G₁ F_v - G₁ F) by module]
  have h2 : ‖ε • (G₁ F_v - G₁ F)‖ ≤ K₁ * M₁ * ε ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    exact (mul_le_mul_of_nonneg_left (hG₁_lip.trans (mul_le_mul_of_nonneg_left hdiff hK₁))
      hε).trans_eq (by ring)
  exact (norm_sub_le _ _).trans ((add_le_add hFv h2).trans_eq (by ring))

/-- Algebraic two-speed extrapolation eliminating $\mathbf{G}_1$ (`Tomography.tex:622–625`). -/
noncomputable def twoSpeedExtrapolation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (m δU v₁ v₂ : ℝ) (F₁ F₂ : V) : V :=
  let ε₁ := pertEpsilon m δU v₁; let ε₂ := pertEpsilon m δU v₂
  F₁ - (ε₁ / (ε₁ - ε₂)) • (F₁ - F₂)

theorem twoSpeedExtrapolation_def {V : Type*} [AddCommGroup V] [Module ℝ V] :
    @twoSpeedExtrapolation V _ _ = fun m δU v₁ v₂ F₁ F₂ ↦
      let ε₁ := pertEpsilon m δU v₁; let ε₂ := pertEpsilon m δU v₂
      F₁ - (ε₁ / (ε₁ - ε₂)) • (F₁ - F₂) := by rfl

@[simp, grind =] theorem twoSpeedExtrapolation_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (m δU v₁ v₂ : ℝ) (F₁ F₂ : V) :
    twoSpeedExtrapolation m δU v₁ v₂ F₁ F₂ =
      let ε₁ := pertEpsilon m δU v₁; let ε₂ := pertEpsilon m δU v₂
      F₁ - (ε₁ / (ε₁ - ε₂)) • (F₁ - F₂) := by rfl

private lemma pertEpsilon_sub_ne_zero {m δU a b : ℝ} (hm : m ≠ 0) (hδU : δU ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    pertEpsilon m δU a - pertEpsilon m δU b ≠ 0 := by
  simp only [pertEpsilon_apply]; intro h0
  have := congrArg (δU / ·) (sub_eq_zero.mp h0)
  rw [div_div_cancel₀ hδU, div_div_cancel₀ hδU] at this
  exact hab ((sq_eq_sq₀ ha.le hb.le).mp (mul_left_cancel₀ hm this))

/-- Exact two-speed cancellation of $\mathbf{G}_1$ (`Tomography.tex:622–625`). -/
theorem twoSpeed_extrapolation_formula
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m δU v₁ v₂ : ℝ} (hm : m ≠ 0) (hδU : δU ≠ 0) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv : v₁ ≠ v₂)
    (F G₁ R₁ R₂ : V) :
    let F₁ := F + pertEpsilon m δU v₁ • G₁ + R₁
    let F₂ := F + pertEpsilon m δU v₂ • G₁ + R₂
    twoSpeedExtrapolation m δU v₁ v₂ F₁ F₂ =
      F + (v₁ ^ 2 / (v₁ ^ 2 - v₂ ^ 2)) • R₁ - (v₂ ^ 2 / (v₁ ^ 2 - v₂ ^ 2)) • R₂ := by
  intro F₁ F₂
  have hv2_ne : v₁ ^ 2 - v₂ ^ 2 ≠ 0 := fun h0 ↦
    hv ((sq_eq_sq₀ hv₁.le hv₂.le).mp (sub_eq_zero.mp h0))
  have hε_ne := pertEpsilon_sub_ne_zero hm hδU hv₁ hv₂ hv
  have hc1 : pertEpsilon m δU v₁ / (pertEpsilon m δU v₁ - pertEpsilon m δU v₂) =
      -(v₂ ^ 2 / (v₁ ^ 2 - v₂ ^ 2)) := by
    rw [← neg_div, div_eq_div_iff hε_ne hv2_ne]
    simp only [pertEpsilon_apply]
    field_simp [hm, hv₁.ne', hv₂.ne']; ring
  rw [twoSpeedExtrapolation_apply]; dsimp only
  rw [show F₁ - F₂ = (pertEpsilon m δU v₁ - pertEpsilon m δU v₂) • G₁ + (R₁ - R₂) by
      simp only [F₁, F₂]; module,
    smul_add, smul_smul, div_mul_cancel₀ _ hε_ne,
    show F₁ - (pertEpsilon m δU v₁ • G₁ +
        (pertEpsilon m δU v₁ / (pertEpsilon m δU v₁ - pertEpsilon m δU v₂)) • (R₁ - R₂)) =
      F + (1 - pertEpsilon m δU v₁ / (pertEpsilon m δU v₁ - pertEpsilon m δU v₂)) • R₁ +
        (pertEpsilon m δU v₁ / (pertEpsilon m δU v₁ - pertEpsilon m δU v₂)) • R₂ by
      simp only [F₁]; module,
    hc1, show 1 - -(v₂ ^ 2 / (v₁ ^ 2 - v₂ ^ 2)) = v₁ ^ 2 / (v₁ ^ 2 - v₂ ^ 2) by
      field_simp [hv2_ne]; ring, neg_smul, ← sub_eq_add_neg]

/-- Error bound for two-speed extrapolation when $\mathbf{R}_i = O(v_i^{-4})$
(`Tomography.tex:625`). -/
theorem twoSpeed_extrapolation_error
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m δU v₁ v₂ C : ℝ} (hm : m ≠ 0) (hδU : δU ≠ 0) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hv : v₁ ≠ v₂) (F G₁ R₁ R₂ : V)
    (hR₁ : ‖R₁‖ ≤ C / v₁ ^ 4) (hR₂ : ‖R₂‖ ≤ C / v₂ ^ 4) :
    let F₁ := F + pertEpsilon m δU v₁ • G₁ + R₁
    let F₂ := F + pertEpsilon m δU v₂ • G₁ + R₂
    ‖twoSpeedExtrapolation m δU v₁ v₂ F₁ F₂ - F‖ ≤
      (C / |v₁ ^ 2 - v₂ ^ 2|) * (v₁⁻¹ ^ 2 + v₂⁻¹ ^ 2) := by
  intro F₁ F₂
  rw [twoSpeed_extrapolation_formula hm hδU hv₁ hv₂ hv F G₁ R₁ R₂,
    show F + (v₁ ^ 2 / (v₁ ^ 2 - v₂ ^ 2)) • R₁ - (v₂ ^ 2 / (v₁ ^ 2 - v₂ ^ 2)) • R₂ - F =
      (v₁ ^ 2 / (v₁ ^ 2 - v₂ ^ 2)) • R₁ - (v₂ ^ 2 / (v₁ ^ 2 - v₂ ^ 2)) • R₂ by module]
  have hb : ∀ {R : V} {s : ℝ}, 0 < s → ‖R‖ ≤ C / s ^ 4 →
      ‖(s ^ 2 / (v₁ ^ 2 - v₂ ^ 2)) • R‖ ≤ (C / |v₁ ^ 2 - v₂ ^ 2|) * s⁻¹ ^ 2 := fun hs hR ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hs)]
    exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans_eq (by field_simp [hs.ne'])
  exact (norm_sub_le _ _).trans ((add_le_add (hb hv₁ hR₁) (hb hv₂ hR₂)).trans_eq (by ring))

/-- One step of the second-order iteration increases the error exponent by $1$ up to $O(\epsilon^3)$
(`Tomography.tex:637–640`). -/
theorem secondOrder_iteration_step
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G₁ G₂ : V → V} {F F_v Fk : V} {ε C_v C_k K₁ K₂ : ℝ} {r : ℕ}
    (hε0 : 0 ≤ ε) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hFv : ‖F_v - (F + ε • G₁ F + ε ^ 2 • G₂ F)‖ ≤ C_v * ε ^ 3)
    (hFk : ‖Fk - F‖ ≤ C_k * ε ^ r)
    (hG₁ : ‖G₁ Fk - G₁ F‖ ≤ K₁ * ‖Fk - F‖) (hG₂ : ‖G₂ Fk - G₂ F‖ ≤ K₂ * ‖Fk - F‖) :
    ‖(F_v - ε • G₁ Fk - ε ^ 2 • G₂ Fk) - F‖ ≤
      C_v * ε ^ 3 + (K₁ * C_k) * ε ^ (r + 1) + (K₂ * C_k) * ε ^ (r + 2) := by
  rw [show (F_v - ε • G₁ Fk - ε ^ 2 • G₂ Fk) - F =
      (F_v - (F + ε • G₁ F + ε ^ 2 • G₂ F)) - ε • (G₁ Fk - G₁ F) - ε ^ 2 • (G₂ Fk - G₂ F) by
    module]
  have h1 : ‖ε • (G₁ Fk - G₁ F)‖ ≤ (K₁ * C_k) * ε ^ (r + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0]
    exact (mul_le_mul_of_nonneg_left (hG₁.trans (mul_le_mul_of_nonneg_left hFk hK₁))
      hε0).trans_eq (by rw [pow_succ]; ring)
  have h2 : ‖ε ^ 2 • (G₂ Fk - G₂ F)‖ ≤ (K₂ * C_k) * ε ^ (r + 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul_of_nonneg_left (hG₂.trans (mul_le_mul_of_nonneg_left hFk hK₂))
      (sq_nonneg ε)).trans_eq (by rw [pow_add]; ring)
  linarith [norm_sub_le (F_v - (F + ε • G₁ F + ε ^ 2 • G₂ F) - ε • (G₁ Fk - G₁ F))
    (ε ^ 2 • (G₂ Fk - G₂ F)), norm_sub_le (F_v - (F + ε • G₁ F + ε ^ 2 • G₂ F))
    (ε • (G₁ Fk - G₁ F))]

/-- Two steps of the second-order iteration cancel both $O(\epsilon)$ and $O(\epsilon^2)$ terms
(`Tomography.tex:637–640`). -/
theorem secondOrder_iteration_cancel
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G₁ G₂ : V → V} {F F_v : V} {ε C_v M₀ K₁ K₂ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hC_v : 0 ≤ C_v) (hM₀ : 0 ≤ M₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hFv : ‖F_v - (F + ε • G₁ F + ε ^ 2 • G₂ F)‖ ≤ C_v * ε ^ 3)
    (hdiff : ‖F_v - F‖ ≤ M₀ * ε)
    (hG_lip : ∀ u : V, ‖G₁ u - G₁ F‖ ≤ K₁ * ‖u - F‖ ∧ ‖G₂ u - G₂ F‖ ≤ K₂ * ‖u - F‖) :
    let step : V → V := fun u ↦ F_v - ε • G₁ u - ε ^ 2 • G₂ u
    ‖step (step F_v) - F‖ ≤
      (C_v + K₁ * (C_v + K₁ * M₀ + K₂ * M₀) + K₂ * (C_v + K₁ * M₀ + K₂ * M₀)) * ε ^ 3 := by
  intro step
  have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hε4 : ε ^ 4 ≤ ε ^ 3 := by nlinarith [pow_nonneg hε0 2]
  have h1 : ‖step F_v - F‖ ≤ (C_v + K₁ * M₀ + K₂ * M₀) * ε ^ 2 := by
    have hs := secondOrder_iteration_step hε0 hK₁ hK₂ hFv
      (by simpa using hdiff : ‖F_v - F‖ ≤ M₀ * ε ^ 1) (hG_lip F_v).1 (hG_lip F_v).2
    exact hs.trans ((by gcongr : C_v * ε ^ 3 + K₁ * M₀ * ε ^ 2 + K₂ * M₀ * ε ^ 3 ≤
      C_v * ε ^ 2 + K₁ * M₀ * ε ^ 2 + K₂ * M₀ * ε ^ 2).trans_eq (by ring))
  have hs2 := secondOrder_iteration_step hε0 hK₁ hK₂ hFv h1
    (hG_lip (step F_v)).1 (hG_lip (step F_v)).2
  have hCM : 0 ≤ C_v + K₁ * M₀ + K₂ * M₀ := by positivity
  exact hs2.trans ((by gcongr : C_v * ε ^ 3 + K₁ * (C_v + K₁ * M₀ + K₂ * M₀) * ε ^ 3 +
      K₂ * (C_v + K₁ * M₀ + K₂ * M₀) * ε ^ 4 ≤ C_v * ε ^ 3 +
      K₁ * (C_v + K₁ * M₀ + K₂ * M₀) * ε ^ 3 + K₂ * (C_v + K₁ * M₀ + K₂ * M₀) * ε ^ 3).trans_eq
    (by ring))

/-- Three-speed quadratic Lagrange extrapolation in $\epsilon = \delta U / (m v^2)$ to
$\epsilon = 0$ (`Tomography.tex:641`). -/
noncomputable def threeSpeedExtrapolation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (m δU v₁ v₂ v₃ : ℝ) (F₁ F₂ F₃ : V) : V :=
  let ε₁ := pertEpsilon m δU v₁; let ε₂ := pertEpsilon m δU v₂; let ε₃ := pertEpsilon m δU v₃
  ((ε₂ * ε₃) / ((ε₁ - ε₂) * (ε₁ - ε₃))) • F₁ + ((ε₁ * ε₃) / ((ε₂ - ε₁) * (ε₂ - ε₃))) • F₂ +
    ((ε₁ * ε₂) / ((ε₃ - ε₁) * (ε₃ - ε₂))) • F₃

theorem threeSpeedExtrapolation_def {V : Type*} [AddCommGroup V] [Module ℝ V] :
    @threeSpeedExtrapolation V _ _ = fun m δU v₁ v₂ v₃ F₁ F₂ F₃ ↦
      let ε₁ := pertEpsilon m δU v₁; let ε₂ := pertEpsilon m δU v₂; let ε₃ := pertEpsilon m δU v₃
      ((ε₂ * ε₃) / ((ε₁ - ε₂) * (ε₁ - ε₃))) • F₁ + ((ε₁ * ε₃) / ((ε₂ - ε₁) * (ε₂ - ε₃))) • F₂ +
        ((ε₁ * ε₂) / ((ε₃ - ε₁) * (ε₃ - ε₂))) • F₃ := by rfl

@[simp, grind =] theorem threeSpeedExtrapolation_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (m δU v₁ v₂ v₃ : ℝ) (F₁ F₂ F₃ : V) :
    threeSpeedExtrapolation m δU v₁ v₂ v₃ F₁ F₂ F₃ =
      let ε₁ := pertEpsilon m δU v₁; let ε₂ := pertEpsilon m δU v₂; let ε₃ := pertEpsilon m δU v₃
      ((ε₂ * ε₃) / ((ε₁ - ε₂) * (ε₁ - ε₃))) • F₁ + ((ε₁ * ε₃) / ((ε₂ - ε₁) * (ε₂ - ε₃))) • F₂ +
        ((ε₁ * ε₂) / ((ε₃ - ε₁) * (ε₃ - ε₂))) • F₃ := by rfl

/-- Three-speed quadratic extrapolation at pairwise distinct positive speeds cancels both
$\mathbf{G}_1$ and $\mathbf{G}_2$ identically (`Tomography.tex:641`). -/
theorem threeSpeed_quadratic_extrapolation
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m δU v₁ v₂ v₃ : ℝ} (hm : m ≠ 0) (hδU : δU ≠ 0)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (F G₁ G₂ R₁ R₂ R₃ : V) :
    let ε₁ := pertEpsilon m δU v₁; let ε₂ := pertEpsilon m δU v₂; let ε₃ := pertEpsilon m δU v₃
    let w₁ := (ε₂ * ε₃) / ((ε₁ - ε₂) * (ε₁ - ε₃))
    let w₂ := (ε₁ * ε₃) / ((ε₂ - ε₁) * (ε₂ - ε₃))
    let w₃ := (ε₁ * ε₂) / ((ε₃ - ε₁) * (ε₃ - ε₂))
    threeSpeedExtrapolation m δU v₁ v₂ v₃
        (F + ε₁ • G₁ + ε₁ ^ 2 • G₂ + R₁) (F + ε₂ • G₁ + ε₂ ^ 2 • G₂ + R₂)
        (F + ε₃ • G₁ + ε₃ ^ 2 • G₂ + R₃) = F + w₁ • R₁ + w₂ • R₂ + w₃ • R₃ := by
  intro ε₁ ε₂ ε₃ w₁ w₂ w₃
  have d12 := pertEpsilon_sub_ne_zero hm hδU hv₁ hv₂ h12
  have d13 := pertEpsilon_sub_ne_zero hm hδU hv₁ hv₃ h13
  have d23 := pertEpsilon_sub_ne_zero hm hδU hv₂ hv₃ h23
  have hD : (ε₁ - ε₂) * (ε₁ - ε₃) * (ε₂ - ε₃) ≠ 0 := mul_ne_zero (mul_ne_zero d12 d13) d23
  have hw₁ : w₁ = (ε₂ * ε₃ * (ε₂ - ε₃)) / ((ε₁ - ε₂) * (ε₁ - ε₃) * (ε₂ - ε₃)) := by
    dsimp [w₁]; rw [mul_div_mul_right _ _ d23]
  have hw₂ : w₂ = (-(ε₁ * ε₃ * (ε₁ - ε₃))) / ((ε₁ - ε₂) * (ε₁ - ε₃) * (ε₂ - ε₃)) := by
    dsimp [w₂]
    rw [show (ε₂ - ε₁) * (ε₂ - ε₃) = -((ε₁ - ε₂) * (ε₂ - ε₃)) by ring, div_neg, ← neg_div,
      show (ε₁ - ε₂) * (ε₁ - ε₃) * (ε₂ - ε₃) = ((ε₁ - ε₂) * (ε₂ - ε₃)) * (ε₁ - ε₃) by ring,
      show -(ε₁ * ε₃ * (ε₁ - ε₃)) = (-(ε₁ * ε₃)) * (ε₁ - ε₃) by ring,
      mul_div_mul_right _ _ d13]
  have hw₃ : w₃ = (ε₁ * ε₂ * (ε₁ - ε₂)) / ((ε₁ - ε₂) * (ε₁ - ε₃) * (ε₂ - ε₃)) := by
    dsimp [w₃]
    rw [show (ε₃ - ε₁) * (ε₃ - ε₂) = (ε₁ - ε₃) * (ε₂ - ε₃) by ring,
      show (ε₁ - ε₂) * (ε₁ - ε₃) * (ε₂ - ε₃) = (ε₁ - ε₂) * ((ε₁ - ε₃) * (ε₂ - ε₃)) by ring,
      show ε₁ * ε₂ * (ε₁ - ε₂) = (ε₁ - ε₂) * (ε₁ * ε₂) by ring,
      mul_div_mul_left _ _ d12]
  have hw_sum : w₁ + w₂ + w₃ = 1 := by
    rw [hw₁, hw₂, hw₃, ← add_div, ← add_div, div_eq_one_iff_eq hD]; ring
  have hw_lin : w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃ = 0 := by
    rw [hw₁, hw₂, hw₃, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, ← add_div, div_eq_zero_iff]; exact Or.inl (by ring)
  have hw_sq : w₁ * ε₁ ^ 2 + w₂ * ε₂ ^ 2 + w₃ * ε₃ ^ 2 = 0 := by
    rw [hw₁, hw₂, hw₃, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, ← add_div, div_eq_zero_iff]; exact Or.inl (by ring)
  rw [threeSpeedExtrapolation_apply]
  change w₁ • (F + ε₁ • G₁ + ε₁ ^ 2 • G₂ + R₁) + w₂ • (F + ε₂ • G₁ + ε₂ ^ 2 • G₂ + R₂) +
      w₃ • (F + ε₃ • G₁ + ε₃ ^ 2 • G₂ + R₃) = F + w₁ • R₁ + w₂ • R₂ + w₃ • R₃
  rw [show w₁ • (F + ε₁ • G₁ + ε₁ ^ 2 • G₂ + R₁) + w₂ • (F + ε₂ • G₁ + ε₂ ^ 2 • G₂ + R₂) +
        w₃ • (F + ε₃ • G₁ + ε₃ ^ 2 • G₂ + R₃) =
      (w₁ + w₂ + w₃) • F + (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) • G₁ +
        (w₁ * ε₁ ^ 2 + w₂ * ε₂ ^ 2 + w₃ * ε₃ ^ 2) • G₂ + (w₁ • R₁ + w₂ • R₂ + w₃ • R₃) by
      simp only [smul_add, smul_smul]; module,
    hw_sum, hw_lin, hw_sq, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  module

/-- Exact critical speed solving $\epsilon_c = \delta U / (m v^2) = 1 / 2$ for $v > 0$:
$v_c = \sqrt{2 \delta U / m}$ (`Tomography.tex:619`). -/
theorem criticalSpeed_eq_sqrt_two_div_mass {m δU v : ℝ} (hm : 0 < m) (hδU : 0 < δU)
    (hv : 0 < v) :
    pertEpsilon m δU v = 1 / 2 ↔ v = Real.sqrt (2 * δU / m) := by
  rw [pertEpsilon_apply]; constructor
  · intro h
    rw [← Real.sqrt_sq hv.le, show v ^ 2 = 2 * δU / m by
      have := (div_eq_iff (mul_pos hm (sq_pos_of_pos hv)).ne').mp h
      field_simp [hm.ne'] at this ⊢; linarith]
  · intro h; rw [h, Real.sq_sqrt (by positivity)]; field_simp [hm.ne', hδU.ne']

/-- **Critical-speed footnote erratum counterexample (`Tomography.tex:619`)**: at $\delta U = 1$,
$m = 4$, the footnote formula $\sqrt{2 \delta U m}$ disagrees with $\sqrt{2 \delta U / m}$. -/
theorem erratum_criticalSpeed_footnote_counterexample :
    let δU : ℝ := 1; let m : ℝ := 4
    let v_true := Real.sqrt (2 * δU / m); let v_foot := Real.sqrt (2 * δU * m)
    0 < v_true ∧ pertEpsilon m δU v_true = 1 / 2 ∧
      v_foot ≠ v_true ∧ pertEpsilon m δU v_foot = 1 / 32 := by
  intro δU m v_true v_foot
  have htrue : v_true = Real.sqrt (1 / 2) := by simp only [v_true, δU, m]; norm_num
  have hfoot : v_foot = Real.sqrt 8 := by simp only [v_foot, δU, m]; norm_num
  refine ⟨by rw [htrue]; positivity, ?_, fun h ↦ ?_, ?_⟩
  · rw [pertEpsilon_apply, htrue, Real.sq_sqrt (by norm_num)]; norm_num [m, δU]
  · have hsq := congrArg (· ^ 2) h
    rw [hfoot, htrue, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [pertEpsilon_apply, hfoot, Real.sq_sqrt (by norm_num)]; norm_num [m, δU]

end InversionAndExtrapolation

end Papers.arxiv_2608_13105
