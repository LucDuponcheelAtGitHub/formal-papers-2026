module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Collisional Invariants and Smooth-Bump Regularization for Kinetic Oscillator Chains

Formalizes the collisional-invariant definitions, resonant-branch geometry, and smooth-bump kernel
regularization (`L^1(\mathbb{T}) \to C^2((0, 2\pi))`, Steps 3–4 of Theorem 3) from Section 7.2
(`\label{sec:collisional invariants}`, lines 2334–2430) of Pierre Germain, Joonhyun La, and
Angeliki Menegaki, *A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`),
under standard Lean axioms:

* Pointwise and almost-everywhere four-phonon collisional invariants `IsCollisionalInvariant`,
  `IsCollisionalInvariantAE`, and their real submodules `c1CollisionalInvariantSubmodule`,
  `l1FputCollisionalInvariantSubmodule`.
* Smooth resonant branch `fputBranchGt` on the upper triangle $0 < x_2 < x_0 < 2\pi$, swap symmetry
  `fputFourthFreq_eq_swap`, reflection identity `fputBranchGt_reflect`, boundary derivative
  asymptotics `deriv_fputBranchGt_two_pi`, and triangle enclosure `fputBranchGt_bounds_on_triangle`.
* Smooth-bump pullback regularization `exists_contDiffOn_two_rep_of_isCollisionalInvariantAE`
  upgrading any $L^1(\mathbb{T})$ FPUT collisional invariant to an a.e.-equal $C^2((0, 2\pi))$
  representative satisfying the pointwise collisional functional equation on the open upper
  triangle.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Manifold ContDiff

namespace Papers.arxiv_2606_01358

local instance instFactTwoPiPosCollInv : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeOneCollInv : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance instFactOneLeTwoCollInv : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Collisional Invariant Predicates and Submodules -/

section Predicates

/-- Pointwise four-phonon collisional invariant equation on `AddCircle (2 * Real.pi)`. -/
def IsCollisionalInvariant
    (h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi))
    (g : AddCircle (2 * Real.pi) → ℝ) : Prop :=
  ∀ ξ₀ ξ₂, g ξ₀ + g (h ξ₀ ξ₂) - g ξ₂ - g (ξ₀ + h ξ₀ ξ₂ - ξ₂) = 0

theorem isCollisionalInvariant_def
    (h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi))
    (g : AddCircle (2 * Real.pi) → ℝ) :
    IsCollisionalInvariant h g ↔
      ∀ ξ₀ ξ₂, g ξ₀ + g (h ξ₀ ξ₂) - g ξ₂ - g (ξ₀ + h ξ₀ ξ₂ - ξ₂) = 0 := Iff.rfl

/-- Almost-everywhere four-phonon collisional invariant equation for `brillouinMeasure`. -/
def IsCollisionalInvariantAE
    (h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi))
    (g : AddCircle (2 * Real.pi) → ℝ) : Prop :=
  ∀ᵐ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
    ∂(PhononBoltzmann.brillouinMeasure.prod PhononBoltzmann.brillouinMeasure),
    g p.1 + g (h p.1 p.2) - g p.2 - g (p.1 + h p.1 p.2 - p.2) = 0

theorem isCollisionalInvariantAE_def
    (h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi))
    (g : AddCircle (2 * Real.pi) → ℝ) :
    IsCollisionalInvariantAE h g ↔
      ∀ᵐ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
        ∂(PhononBoltzmann.brillouinMeasure.prod PhononBoltzmann.brillouinMeasure),
        g p.1 + g (h p.1 p.2) - g p.2 - g (p.1 + h p.1 p.2 - p.2) = 0 := Iff.rfl

/-- Every pointwise collisional invariant is an almost-everywhere collisional invariant. -/
theorem IsCollisionalInvariant.ae
    {h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)}
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : IsCollisionalInvariant h g) :
    IsCollisionalInvariantAE h g := Eventually.of_forall fun p ↦ hg p.1 p.2

/-- Constant functions solve the pointwise collisional invariant equation for any map `h`. -/
theorem IsCollisionalInvariant.const
    (h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) (c : ℝ) :
    IsCollisionalInvariant h (fun _ ↦ c) := fun _ _ ↦ by ring

theorem IsCollisionalInvariant.zero
    (h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :
    IsCollisionalInvariant h 0 := fun _ _ ↦ by simp

theorem IsCollisionalInvariant.add
    {h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)}
    {g₁ g₂ : AddCircle (2 * Real.pi) → ℝ}
    (h₁ : IsCollisionalInvariant h g₁) (h₂ : IsCollisionalInvariant h g₂) :
    IsCollisionalInvariant h (g₁ + g₂) := fun ξ₀ ξ₂ ↦ by
  simp only [Pi.add_apply]; linear_combination h₁ ξ₀ ξ₂ + h₂ ξ₀ ξ₂

theorem IsCollisionalInvariant.sub
    {h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)}
    {g₁ g₂ : AddCircle (2 * Real.pi) → ℝ}
    (h₁ : IsCollisionalInvariant h g₁) (h₂ : IsCollisionalInvariant h g₂) :
    IsCollisionalInvariant h (g₁ - g₂) := fun ξ₀ ξ₂ ↦ by
  simp only [Pi.sub_apply]; linear_combination h₁ ξ₀ ξ₂ - h₂ ξ₀ ξ₂

theorem IsCollisionalInvariant.smul
    {h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)}
    (c : ℝ) {g : AddCircle (2 * Real.pi) → ℝ} (hg : IsCollisionalInvariant h g) :
    IsCollisionalInvariant h (c • g) := fun ξ₀ ξ₂ ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hg ξ₀ ξ₂

theorem IsCollisionalInvariantAE.zero
    (h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :
    IsCollisionalInvariantAE h 0 := (IsCollisionalInvariant.zero h).ae

theorem IsCollisionalInvariantAE.add
    {h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)}
    {g₁ g₂ : AddCircle (2 * Real.pi) → ℝ}
    (h₁ : IsCollisionalInvariantAE h g₁) (h₂ : IsCollisionalInvariantAE h g₂) :
    IsCollisionalInvariantAE h (g₁ + g₂) := by
  filter_upwards [h₁, h₂] with p hp₁ hp₂
  simp only [Pi.add_apply]; linear_combination hp₁ + hp₂

theorem IsCollisionalInvariantAE.smul
    {h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)}
    (c : ℝ) {g : AddCircle (2 * Real.pi) → ℝ} (hg : IsCollisionalInvariantAE h g) :
    IsCollisionalInvariantAE h (c • g) := by
  filter_upwards [hg] with p hp
  simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hp

/-- The acoustic FPUT dispersion `PhononBoltzmann.fputDispersion` is a pointwise collisional
invariant of `PhononBoltzmann.fputResonantMap`. -/
theorem isCollisionalInvariant_fputDispersion :
    IsCollisionalInvariant PhononBoltzmann.fputResonantMap PhononBoltzmann.fputDispersion :=
  fun ξ₀ ξ₂ ↦ by
    have hcons := PhononBoltzmann.fputResonantMap_energy_conservation ξ₀ ξ₂
    rw [PhononBoltzmann.fputFourthFreq_def] at hcons; linarith

/-- Real submodule of $C^1(\mathbb{T}, \mathbb{R})$ maps solving `IsCollisionalInvariant h`. -/
def c1CollisionalInvariantSubmodule
    (h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :
    Submodule ℝ C^1⟮𝓘(ℝ), AddCircle (2 * Real.pi); ℝ⟯ where
  carrier := {g | IsCollisionalInvariant h g}
  zero_mem' := IsCollisionalInvariant.zero h
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hg := hg.smul c

@[simp, grind =]
theorem mem_c1CollisionalInvariantSubmodule
    {h : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)}
    {g : C^1⟮𝓘(ℝ), AddCircle (2 * Real.pi); ℝ⟯} :
    g ∈ c1CollisionalInvariantSubmodule h ↔ IsCollisionalInvariant h g := Iff.rfl

end Predicates

/-! ### 2. FPUT Resonant Branch Geometry and Smooth-Bump Regularization -/

section FputRegularization

/-- Smooth real branch of the FPUT effective resonant map for $x_2 \le x_0$:
$h_{>}(x_0, x_2) = (x_2 - x_0)/2 + 2\arcsin(\tan((x_0 - x_2)/4)\cos((x_0 + x_2)/4))$. -/
def fputBranchGt (x₀ x₂ : ℝ) : ℝ :=
  (x₂ - x₀) / 2 + 2 * Real.arcsin (Real.tan ((x₀ - x₂) / 4) * Real.cos ((x₀ + x₂) / 4))

theorem fputBranchGt_def (x₀ x₂ : ℝ) :
    fputBranchGt x₀ x₂ =
      (x₂ - x₀) / 2 + 2 * Real.arcsin (Real.tan ((x₀ - x₂) / 4) * Real.cos ((x₀ + x₂) / 4)) := by
  rfl

/-- `fputBranchGt` agrees with `PhononBoltzmann.fputResonantReal` for $x_2 \le x_0$. -/
theorem fputBranchGt_eq_fputResonantReal {x₀ x₂ : ℝ} (hle : x₂ ≤ x₀) :
    fputBranchGt x₀ x₂ = PhononBoltzmann.fputResonantReal x₀ x₂ := by
  rw [fputBranchGt, PhononBoltzmann.fputResonantReal_def,
    show |x₂ - x₀| = x₀ - x₂ by rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]]

/-- Exact swap symmetry $\xi_0 + h(\xi_0, \xi_2) - \xi_2 = h(\xi_2, \xi_0)$ of the FPUT fourth
resonant wavenumber. -/
theorem fputFourthFreq_eq_swap (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    PhononBoltzmann.fputFourthFreq ξ₀ ξ₂ = PhononBoltzmann.fputResonantMap ξ₂ ξ₀ := by
  rw [PhononBoltzmann.fputFourthFreq_def, PhononBoltzmann.fputResonantMap_def,
    PhononBoltzmann.fputResonantMap_def]
  set x₀ := PhononBoltzmann.toIcoTwoPi ξ₀; set x₂ := PhononBoltzmann.toIcoTwoPi ξ₂
  rw [← PhononBoltzmann.coe_toIcoTwoPi ξ₀, ← PhononBoltzmann.coe_toIcoTwoPi ξ₂,
    ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]; congr 1
  rw [PhononBoltzmann.fputResonantReal_def, PhononBoltzmann.fputResonantReal_def,
    abs_sub_comm, add_comm x₂]; ring

/-- Boundary evaluation $h_{>}(2\pi, x_2) = x_2 - 2\pi$ for $x_2 \in (0, 2\pi)$. -/
theorem fputBranchGt_two_pi (x₂ : ℝ) (hx₂ : x₂ ∈ Ioo 0 (2 * Real.pi)) :
    fputBranchGt (2 * Real.pi) x₂ = x₂ - 2 * Real.pi := by
  set t := x₂ / 4
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by dsimp [t]; linarith [hx₂.1])
    (by dsimp [t]; linarith [hx₂.2, Real.pi_pos])).ne'
  rw [fputBranchGt, show (2 * Real.pi - x₂) / 4 = Real.pi / 2 - t by dsimp [t]; ring,
    Real.tan_pi_div_two_sub, inv_eq_one_div, Real.tan_eq_sin_div_cos, one_div_div,
    show (2 * Real.pi + x₂) / 4 = t + Real.pi / 2 by dsimp [t]; ring, Real.cos_add_pi_div_two,
    show Real.cos t / Real.sin t * (-Real.sin t) = -Real.cos t by field_simp [hsin],
    Real.arcsin_neg, ← Real.sin_pi_div_two_sub,
    Real.arcsin_sin (by dsimp [t]; linarith [hx₂.2, Real.pi_pos]) (by dsimp [t]; linarith [hx₂.1])]
  dsimp [t]; ring

/-- Reflection identity $h_{>}(2\pi - x_2, 2\pi - x_0) = -(x_0 + h_{>}(x_0, x_2) - x_2)$. -/
theorem fputBranchGt_reflect {x₀ x₂ : ℝ} :
    fputBranchGt (2 * Real.pi - x₂) (2 * Real.pi - x₀) = -(x₀ + fputBranchGt x₀ x₂ - x₂) := by
  rw [fputBranchGt, fputBranchGt,
    show ((2 * Real.pi - x₂) - (2 * Real.pi - x₀)) / 4 = (x₀ - x₂) / 4 by ring,
    show ((2 * Real.pi - x₂) + (2 * Real.pi - x₀)) / 4 = Real.pi - (x₀ + x₂) / 4 by ring,
    Real.cos_pi_sub, mul_neg, Real.arcsin_neg]; ring

/-- Open domain in $\mathbb{R}^2$ on which `fputBranchGt` is real-analytic ($C^\infty$), containing
both $0 < x_2 < x_0 < 2\pi$ and $\{2\pi\} \times (0, 2\pi)$. -/
def fputSmoothDom : Set (ℝ × ℝ) :=
  {p | 0 < p.1 - p.2 ∧ p.1 - p.2 < 2 * Real.pi ∧
    |Real.tan ((p.1 - p.2) / 4) * Real.cos ((p.1 + p.2) / 4)| < 1}

theorem fputSmoothDom_def :
    fputSmoothDom = {p | 0 < p.1 - p.2 ∧ p.1 - p.2 < 2 * Real.pi ∧
      |Real.tan ((p.1 - p.2) / 4) * Real.cos ((p.1 + p.2) / 4)| < 1} := by
  rfl

/-- `fputSmoothDom` is open in $\mathbb{R}^2$. -/
theorem isOpen_fputSmoothDom : IsOpen fputSmoothDom := by
  set U₁ : Set (ℝ × ℝ) := {p | 0 < p.1 - p.2 ∧ p.1 - p.2 < 2 * Real.pi}
  have hU₁ : IsOpen U₁ := (isOpen_lt continuous_const (continuous_fst.sub continuous_snd)).inter
    (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const)
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ |Real.tan ((p.1 - p.2) / 4) * Real.cos ((p.1 + p.2) / 4)|) U₁ :=
    fun p hp ↦ (ContinuousAt.comp (g := abs) continuous_abs.continuousAt
      ((ContinuousAt.comp (g := Real.tan) (f := fun q : ℝ × ℝ ↦ (q.1 - q.2) / 4)
        (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hp.1, Real.pi_pos], by linarith [hp.2]⟩).ne')
        ((continuous_fst.sub continuous_snd).div_const 4).continuousAt).mul
        (Real.continuous_cos.comp ((continuous_fst.add continuous_snd).div_const 4)).continuousAt)
      ).continuousWithinAt
  rw [show fputSmoothDom = U₁ ∩
      (fun p : ℝ × ℝ ↦ |Real.tan ((p.1 - p.2) / 4) * Real.cos ((p.1 + p.2) / 4)|) ⁻¹' Iio 1 by
    ext p; simp [fputSmoothDom, U₁, and_assoc]]
  exact hcont.isOpen_inter_preimage hU₁ isOpen_Iio

/-- The open upper triangle $0 < x_2 < x_0 < 2\pi$ lies in `fputSmoothDom`. -/
theorem mem_fputSmoothDom_of_triangle {x₀ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hlt : x₂ < x₀) (hx₀ : x₀ < 2 * Real.pi) : (x₀, x₂) ∈ fputSmoothDom := by
  refine ⟨by linarith, by linarith, ?_⟩
  have habs := PhononBoltzmann.abs_tan_mul_cos_lt_one
    (x₀ : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi))
  rw [PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨by linarith, hx₀⟩,
    PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨hx₂.le, by linarith⟩,
    show |x₂ - x₀| = x₀ - x₂ by rw [abs_of_neg (by linarith), neg_sub]] at habs
  exact habs

/-- The upper boundary segment $\{2\pi\} \times (0, 2\pi)$ lies in `fputSmoothDom`. -/
theorem mem_fputSmoothDom_two_pi {x₂ : ℝ} (hx₂ : x₂ ∈ Ioo 0 (2 * Real.pi)) :
    (2 * Real.pi, x₂) ∈ fputSmoothDom := by
  refine ⟨by linarith [hx₂.2], by linarith [hx₂.1], ?_⟩
  set t := x₂ / 4
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by dsimp [t]; linarith [hx₂.1])
    (by dsimp [t]; linarith [hx₂.2, Real.pi_pos])
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [t]; linarith [hx₂.1, Real.pi_pos], by dsimp [t]; linarith [hx₂.2]⟩
  have hprod : Real.tan ((2 * Real.pi - x₂) / 4) * Real.cos ((2 * Real.pi + x₂) / 4) =
      -Real.cos t := by
    rw [show (2 * Real.pi - x₂) / 4 = Real.pi / 2 - t by dsimp [t]; ring,
      Real.tan_pi_div_two_sub, inv_eq_one_div, Real.tan_eq_sin_div_cos, one_div_div,
      show (2 * Real.pi + x₂) / 4 = t + Real.pi / 2 by dsimp [t]; ring, Real.cos_add_pi_div_two]
    field_simp [hsin.ne']
  rw [hprod, abs_neg, abs_of_pos hcos]
  nlinarith [Real.sin_sq_add_cos_sq t, sq_pos_of_pos hsin]

/-- `fputBranchGt` is $C^n$ at every point of `fputSmoothDom`. -/
theorem contDiffAt_fputBranchGt {p : ℝ × ℝ} (hp : p ∈ fputSmoothDom) (n : ℕ∞ω) :
    ContDiffAt ℝ n fputBranchGt.uncurry p := by
  have hcos : Real.cos ((p.1 - p.2) / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_pos], by linarith [hp.2.1]⟩).ne'
  have hlt := abs_lt.mp hp.2.2
  exact ((contDiffAt_snd.sub contDiffAt_fst).div_const 2).add (contDiffAt_const.mul
    (ContDiffAt.comp (g := Real.arcsin) p (Real.contDiffAt_arcsin hlt.1.ne' hlt.2.ne)
      ((ContDiffAt.comp (g := Real.tan) p (Real.contDiffAt_tan.mpr hcos)
        ((contDiffAt_fst.sub contDiffAt_snd).div_const 4)).mul
        (ContDiffAt.comp (g := Real.cos) p Real.contDiff_cos.contDiffAt
          ((contDiffAt_fst.add contDiffAt_snd).div_const 4)))))

/-- `fputBranchGt` is $C^n$ on `fputSmoothDom`. -/
theorem contDiffOn_fputBranchGt (n : ℕ∞ω) :
    ContDiffOn ℝ n fputBranchGt.uncurry fputSmoothDom :=
  isOpen_fputSmoothDom.contDiffOn_iff.mpr fun _ hp ↦ contDiffAt_fputBranchGt hp n

/-- First partial derivative of `fputBranchGt` on `fputSmoothDom`. -/
theorem hasDerivAt_fputBranchGt_fst {x₀ x₂ : ℝ} (hp : (x₀, x₂) ∈ fputSmoothDom) :
    let A := (x₀ - x₂) / 4; let B := (x₀ + x₂) / 4; let u := Real.tan A * Real.cos B
    HasDerivAt (fun x ↦ fputBranchGt x x₂)
      (-1 / 2 + (Real.cos B / Real.cos A ^ 2 - Real.tan A * Real.sin B) /
        (2 * Real.sqrt (1 - u ^ 2))) x₀ := by
  intro A B u
  have hcosA : Real.cos A ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [A]; linarith [hp.1, Real.pi_pos], by dsimp [A]; linarith [hp.2.1]⟩).ne'
  have hlt := abs_lt.mp hp.2.2
  have hsq : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by dsimp [u]; nlinarith)).ne'
  have htan := HasDerivAt.comp (h₂ := Real.tan) x₀ (Real.hasDerivAt_tan hcosA)
    (by simpa using ((hasDerivAt_id x₀).sub_const x₂).div_const 4)
  have hcos := HasDerivAt.comp (h₂ := Real.cos) x₀ (Real.hasDerivAt_cos B)
    (by simpa using ((hasDerivAt_id x₀).add_const x₂).div_const 4)
  have hasin := HasDerivAt.comp (h₂ := Real.arcsin) x₀
    (Real.hasDerivAt_arcsin hlt.1.ne' hlt.2.ne) (htan.mul hcos)
  have hlin : HasDerivAt (fun x ↦ (x₂ - x) / 2) ((0 - 1) / 2 : ℝ) x₀ :=
    (((hasDerivAt_const x₀ x₂).sub (hasDerivAt_id x₀)).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  exact ((hlin.add (hasin.const_mul 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp [A, B, u]; field_simp [hcosA, hsq]; ring)

/-- Second partial derivative of `fputBranchGt` on `fputSmoothDom`. -/
theorem hasDerivAt_fputBranchGt_snd {x₀ x₂ : ℝ} (hp : (x₀, x₂) ∈ fputSmoothDom) :
    let A := (x₀ - x₂) / 4; let B := (x₀ + x₂) / 4; let u := Real.tan A * Real.cos B
    HasDerivAt (fun y ↦ fputBranchGt x₀ y)
      (1 / 2 + (-Real.cos B / Real.cos A ^ 2 - Real.tan A * Real.sin B) /
        (2 * Real.sqrt (1 - u ^ 2))) x₂ := by
  intro A B u
  have hcosA : Real.cos A ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [A]; linarith [hp.1, Real.pi_pos], by dsimp [A]; linarith [hp.2.1]⟩).ne'
  have hlt := abs_lt.mp hp.2.2
  have hsq : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by dsimp [u]; nlinarith)).ne'
  have hA : HasDerivAt (fun y ↦ (x₀ - y) / 4) ((0 - 1) / 4 : ℝ) x₂ :=
    (((hasDerivAt_const x₂ x₀).sub (hasDerivAt_id x₂)).div_const 4).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have htan := HasDerivAt.comp (h₂ := Real.tan) x₂ (Real.hasDerivAt_tan hcosA) hA
  have hcos := HasDerivAt.comp (h₂ := Real.cos) x₂ (Real.hasDerivAt_cos B)
    (by simpa using ((hasDerivAt_id x₂).const_add x₀).div_const 4)
  have hasin := HasDerivAt.comp (h₂ := Real.arcsin) x₂
    (Real.hasDerivAt_arcsin hlt.1.ne' hlt.2.ne) (htan.mul hcos)
  have hlin : HasDerivAt (fun y ↦ (y - x₀) / 2) (1 / 2 : ℝ) x₂ := by
    simpa using ((hasDerivAt_id x₂).sub_const x₀).div_const 2
  exact ((hlin.add (hasin.const_mul 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp [A, B, u]; field_simp [hcosA, hsq]; ring)

private lemma deriv_fputBranchGt_fst_neg {x₀ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hlt : x₂ < x₀) (hx₀ : x₀ < 2 * Real.pi) :
    deriv (fun x ↦ fputBranchGt x x₂) x₀ < 0 := by
  have hp := mem_fputSmoothDom_of_triangle hx₂ hlt hx₀
  rw [(hasDerivAt_fputBranchGt_fst hp).deriv]
  set A := (x₀ - x₂) / 4; set B := (x₀ + x₂) / 4; set u := Real.tan A * Real.cos B
  have hcosA : 0 < Real.cos A :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [A]; linarith [Real.pi_pos], by dsimp [A]; linarith⟩
  have hsinA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi (by dsimp [A]; linarith)
    (by dsimp [A]; linarith)
  have hsinB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi (by dsimp [B]; linarith)
    (by dsimp [B]; linarith)
  have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) :=
    Real.sqrt_pos.mpr (by have := abs_lt.mp hp.2.2; dsimp [u]; nlinarith)
  have hrad_eq : Real.cos A * Real.sqrt (1 - u ^ 2) =
      Real.sqrt (Real.cos A ^ 2 - Real.sin A ^ 2 * Real.cos B ^ 2) := by
    rw [← Real.sqrt_sq hcosA.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; dsimp [u]; rw [Real.tan_eq_sin_div_cos, Real.sqrt_sq hcosA.le]; field_simp [hcosA.ne']
  have hkey : Real.cos B - Real.sin A * Real.cos A * Real.sin B <
      Real.cos A * (Real.cos A * Real.sqrt (1 - u ^ 2)) := by
    by_cases hcB : Real.cos B ≤ 0
    · exact (by nlinarith [mul_pos (mul_pos hsinA hcosA) hsinB] :
        Real.cos B - Real.sin A * Real.cos A * Real.sin B < 0).trans (by positivity)
    · push Not at hcB
      have hB_half : B < Real.pi / 2 := by
        by_contra hge
        have hle := Real.cos_nonpos_of_pi_div_two_le_of_le (x := B) (by linarith)
          (by dsimp [B]; linarith)
        linarith
      have hcos_lt : Real.cos B < Real.cos A :=
        Real.strictAntiOn_cos ⟨by dsimp [A]; linarith, by dsimp [A]; linarith⟩
          ⟨by dsimp [B]; linarith, hB_half.le.trans (by linarith)⟩ (by dsimp [A, B]; linarith)
      have hds : 0 < Real.sin B * Real.cos A - Real.cos B * Real.sin A := by
        rw [← Real.sin_sub]
        exact Real.sin_pos_of_pos_of_lt_pi (by dsimp [A, B]; linarith) (by dsimp [A, B]; linarith)
      have hQ : Real.cos B - Real.sin A * Real.cos A * Real.sin B <
          Real.cos A * (Real.cos A * Real.cos B) := by
        have h1 : Real.sin A ^ 2 * Real.cos B < Real.sin A * Real.cos A * Real.sin B := by nlinarith
        have h2 : Real.cos B * (1 - Real.sin A ^ 2) = Real.cos A * (Real.cos A * Real.cos B) := by
          linear_combination -Real.cos B * Real.sin_sq_add_cos_sq A
        linarith
      have hsq : (Real.cos A * Real.cos B) ^ 2 <
          Real.cos A ^ 2 - Real.sin A ^ 2 * Real.cos B ^ 2 := by
        have h3 : (Real.cos A * Real.cos B) ^ 2 + Real.sin A ^ 2 * Real.cos B ^ 2 =
            Real.cos B ^ 2 := by linear_combination Real.cos B ^ 2 * Real.sin_sq_add_cos_sq A
        nlinarith
      rw [hrad_eq]
      have hrt : Real.cos A * Real.cos B <
          Real.sqrt (Real.cos A ^ 2 - Real.sin A ^ 2 * Real.cos B ^ 2) :=
        (Real.sqrt_sq (mul_pos hcosA hcB).le).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      exact hQ.trans (mul_lt_mul_of_pos_left hrt hcosA)
  have hdiv : (Real.cos B / Real.cos A ^ 2 - Real.tan A * Real.sin B) /
      (2 * Real.sqrt (1 - u ^ 2)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hnum : (Real.cos B / Real.cos A ^ 2 - Real.tan A * Real.sin B) * Real.cos A ^ 2 =
        Real.cos B - Real.sin A * Real.cos A * Real.sin B := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcosA.ne']
    exact lt_of_mul_lt_mul_right (by rw [hnum]; nlinarith [hcosA]) (sq_nonneg _)
  linarith

private lemma deriv_fputBranchGt_snd_lt_one {x₀ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hlt : x₂ < x₀) (hx₀ : x₀ < 2 * Real.pi) :
    deriv (fun y ↦ fputBranchGt x₀ y) x₂ < 1 := by
  have hhd := hasDerivAt_fputBranchGt_fst (x₀ := 2 * Real.pi - x₂) (x₂ := 2 * Real.pi - x₀)
    (mem_fputSmoothDom_of_triangle (by linarith) (by linarith) (by linarith))
  have href : (fun y ↦ fputBranchGt x₀ y) =
      fun y ↦ y - x₀ - fputBranchGt (2 * Real.pi - y) (2 * Real.pi - x₀) :=
    funext fun y ↦ by linarith [fputBranchGt_reflect (x₀ := x₀) (x₂ := y)]
  have hcomp := HasDerivAt.comp (h₂ := fun x ↦ fputBranchGt x (2 * Real.pi - x₀)) x₂
    hhd.differentiableAt.hasDerivAt
    (((hasDerivAt_const x₂ (2 * Real.pi)).sub (hasDerivAt_id x₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  have hd : HasDerivAt (fun y ↦ fputBranchGt x₀ y)
      (1 + deriv (fun x ↦ fputBranchGt x (2 * Real.pi - x₀)) (2 * Real.pi - x₂)) x₂ := by
    rw [href]
    exact (((hasDerivAt_id x₂).sub_const x₀).sub hcomp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  rw [hd.deriv]
  linarith [deriv_fputBranchGt_fst_neg (x₀ := 2 * Real.pi - x₂) (x₂ := 2 * Real.pi - x₀)
    (by linarith) (by linarith) (by linarith)]

/-- Boundary partial derivatives of `fputBranchGt` at $x_0 = 2\pi$ for $x_2 \in (0, 2\pi)$
(`\eqref{eq:h_derivatives}`). -/
theorem deriv_fputBranchGt_two_pi {x₂ : ℝ} (hx₂ : x₂ ∈ Ioo 0 (2 * Real.pi)) :
    deriv (fun x ↦ fputBranchGt x x₂) (2 * Real.pi) =
        -1 - Real.tan ((2 * Real.pi - x₂) / 4) ^ 2 ∧
      deriv (fun y ↦ fputBranchGt (2 * Real.pi) y) x₂ = 1 := by
  have hp := mem_fputSmoothDom_two_pi hx₂; set t := x₂ / 4
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by dsimp [t]; linarith [hx₂.1])
    (by dsimp [t]; linarith [hx₂.2, Real.pi_pos])
  have hA : (2 * Real.pi - x₂) / 4 = Real.pi / 2 - t := by dsimp [t]; ring
  have hB : (2 * Real.pi + x₂) / 4 = t + Real.pi / 2 := by dsimp [t]; ring
  have hcosA : Real.cos ((2 * Real.pi - x₂) / 4) = Real.sin t := by rw [hA, Real.cos_pi_div_two_sub]
  have htanA : Real.tan ((2 * Real.pi - x₂) / 4) = Real.cos t / Real.sin t := by
    rw [hA, Real.tan_pi_div_two_sub, inv_eq_one_div, Real.tan_eq_sin_div_cos, one_div_div]
  have hcosB : Real.cos ((2 * Real.pi + x₂) / 4) = -Real.sin t := by
    rw [hB, Real.cos_add_pi_div_two]
  have hsinB : Real.sin ((2 * Real.pi + x₂) / 4) = Real.cos t := by rw [hB, Real.sin_add_pi_div_two]
  have hsqrt : Real.sqrt (1 - (Real.tan ((2 * Real.pi - x₂) / 4) *
      Real.cos ((2 * Real.pi + x₂) / 4)) ^ 2) = Real.sin t := by
    rw [show Real.tan ((2 * Real.pi - x₂) / 4) * Real.cos ((2 * Real.pi + x₂) / 4) = -Real.cos t
        by rw [htanA, hcosB]; field_simp [hsin.ne'], neg_sq,
      show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by linear_combination -Real.sin_sq_add_cos_sq t,
      Real.sqrt_sq hsin.le]
  exact ⟨by rw [(hasDerivAt_fputBranchGt_fst hp).deriv, hsqrt, hcosA, htanA, hcosB, hsinB]
            field_simp [hsin.ne']; linear_combination Real.sin_sq_add_cos_sq t,
         by rw [(hasDerivAt_fputBranchGt_snd hp).deriv, hsqrt, hcosA, htanA, hcosB, hsinB]
            field_simp [hsin.ne']; linear_combination -Real.sin_sq_add_cos_sq t⟩

/-- Image enclosure of the resonant frequencies $h(x_0, x_2) + 2\pi$ and
$x_0 + h(x_0, x_2) - x_2$ inside $(0, 2\pi)$ on the open upper triangle $0 < x_2 < x_0 < 2\pi$. -/
theorem fputBranchGt_bounds_on_triangle {x₀ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hlt : x₂ < x₀) (hx₀ : x₀ < 2 * Real.pi) :
    (x₂ < fputBranchGt x₀ x₂ + 2 * Real.pi ∧
      fputBranchGt x₀ x₂ + 2 * Real.pi < 2 * Real.pi) ∧
      (0 < x₀ + fputBranchGt x₀ x₂ - x₂ ∧ x₀ + fputBranchGt x₀ x₂ - x₂ < x₀) := by
  have hb1 : ∀ {a b : ℝ}, 0 < b → b < a → a < 2 * Real.pi →
      b - 2 * Real.pi < fputBranchGt a b ∧ fputBranchGt a b < 0 := fun {a b} hb hba ha ↦ by
    have hcont : ContinuousOn (fun x ↦ fputBranchGt x b) (Icc b (2 * Real.pi)) := fun x hx ↦ by
      have hcos : Real.cos ((x - b) / 4) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, hb]⟩).ne'
      have h1 : ContinuousAt (fun z : ℝ ↦ Real.tan ((z - b) / 4)) x :=
        ContinuousAt.comp (g := Real.tan) (Real.continuousAt_tan.mpr hcos)
          ((continuous_id.sub continuous_const).div_const 4).continuousAt
      have h2 : ContinuousAt (fun z : ℝ ↦ Real.cos ((z + b) / 4)) x :=
        (Real.continuous_cos.comp ((continuous_id.add continuous_const).div_const 4)).continuousAt
      exact ((((continuous_const.sub continuous_id).div_const 2).continuousAt).add
        (continuousAt_const.mul (ContinuousAt.comp (g := Real.arcsin)
          Real.continuous_arcsin.continuousAt (h1.mul h2)))).continuousWithinAt
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx ↦ by
      rw [interior_Icc] at hx; exact deriv_fputBranchGt_fst_neg hb hx.1 hx.2
    have hu := hanti ⟨le_rfl, (hba.trans ha).le⟩ ⟨hba.le, ha.le⟩ hba
    have hl := hanti ⟨hba.le, ha.le⟩ ⟨(hba.trans ha).le, le_rfl⟩ ha
    dsimp only at hu hl
    rw [show fputBranchGt b b = 0 by simp [fputBranchGt]] at hu
    rw [fputBranchGt_two_pi b ⟨hb, hba.trans ha⟩] at hl; exact ⟨hl, hu⟩
  have h1 := hb1 hx₂ hlt hx₀
  have h2 := hb1 (a := 2 * Real.pi - x₂) (b := 2 * Real.pi - x₀)
    (by linarith) (by linarith) (by linarith)
  rw [fputBranchGt_reflect] at h2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Quotient projection `(0, 2π) → AddCircle (2π)` is measure-preserving onto `brillouinMeasure`. -/
theorem measurePreserving_coe_Ioo :
    MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      (volume.restrict (Ioo 0 (2 * Real.pi))) PhononBoltzmann.brillouinMeasure := by
  rw [PhononBoltzmann.brillouinMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simpa only [zero_add] using AddCircle.measurePreserving_mk (2 * Real.pi) 0

private lemma measurable_fputResonantMap_uncurry :
    Measurable (Function.uncurry PhononBoltzmann.fputResonantMap) := by
  have htan : Measurable Real.tan :=
    (show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos) ▸
      Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  have hreal : Measurable (Function.uncurry PhononBoltzmann.fputResonantReal) := by
    rw [show Function.uncurry PhononBoltzmann.fputResonantReal = fun p : ℝ × ℝ ↦
        (p.2 - p.1) / 2 + 2 * Real.arcsin
          (Real.tan (|p.2 - p.1| / 4) * Real.cos ((p.1 + p.2) / 4)) from
      funext fun p ↦ PhononBoltzmann.fputResonantReal_def p.1 p.2]
    exact ((measurable_snd.sub measurable_fst).div_const 2).add (measurable_const.mul
      (Real.continuous_arcsin.measurable.comp ((htan.comp ((continuous_abs.measurable.comp
        (measurable_snd.sub measurable_fst)).div_const 4)).mul
        (Real.continuous_cos.measurable.comp ((measurable_fst.add measurable_snd).div_const 4)))))
  rw [show Function.uncurry PhononBoltzmann.fputResonantMap = fun p ↦
      (PhononBoltzmann.fputResonantReal (PhononBoltzmann.toIcoTwoPi p.1)
        (PhononBoltzmann.toIcoTwoPi p.2) : AddCircle (2 * Real.pi)) from
    funext fun p ↦ PhononBoltzmann.fputResonantMap_def p.1 p.2]
  exact AddCircle.measurable_mk'.comp
    (hreal.comp ((PhononBoltzmann.measurable_toIcoTwoPi.comp measurable_fst).prodMk
      (PhononBoltzmann.measurable_toIcoTwoPi.comp measurable_snd)))

private lemma null_set_preimage_fputBranch_interval {E : Set ℝ} (hEm : MeasurableSet E)
    (hE0 : volume E = 0) {s : Set ℝ} (hs : IsOpen s) {φ φ' : ℝ → ℝ}
    (hφ'_cont : ContinuousOn φ' s) (hderiv : ∀ x ∈ s, HasDerivAt φ (φ' x) x) (hinj : InjOn φ s)
    (hne : ∀ x ∈ s, φ' x ≠ 0) : volume (s ∩ φ ⁻¹' E) = 0 := by
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hs.measurableSet
    (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hinj (E.indicator (1 : ℝ → ℝ≥0∞))
  rw [show ∫⁻ y in φ '' s, E.indicator (1 : ℝ → ℝ≥0∞) y ∂volume = 0 by
    rw [lintegral_indicator hEm]
    simp [Measure.restrict_apply hEm, measure_mono_null inter_subset_left hE0]] at hjac
  have hφc : ContinuousOn φ s := fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hzero : ∀ᵐ x ∂volume.restrict s,
      ENNReal.ofReal |φ' x| * E.indicator (1 : ℝ → ℝ≥0∞) (φ x) = 0 :=
    (lintegral_eq_zero_iff' ((AEMeasurable.ennreal_ofReal
      ((continuous_abs.comp_continuousOn hφ'_cont).aemeasurable hs.measurableSet)).mul
      ((measurable_const.indicator hEm).comp_aemeasurable
        (hφc.aemeasurable hs.measurableSet)))).mp hjac.symm
  rw [ae_restrict_iff' hs.measurableSet] at hzero; rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hzero] with x hx ⟨hxs, hxE⟩
  have hx0 := hx hxs
  rw [Set.indicator_of_mem (mem_preimage.mp hxE), Pi.one_apply, mul_one] at hx0
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hne x hxs))).ne' hx0

/-- Joint measurability of `PhononBoltzmann.fputResonantMap` on $\mathbb{T} \times \mathbb{T}$. -/
theorem measurable_uncurry_fputResonantMap :
    Measurable (Function.uncurry PhononBoltzmann.fputResonantMap) :=
  measurable_fputResonantMap_uncurry

/-- `PhononBoltzmann.fputResonantMap` is quasi-measure-preserving from $\mu_B \times \mu_B$ to
$\mu_B$. -/
theorem quasiMeasurePreserving_fputResonantMap :
    QuasiMeasurePreserving (Function.uncurry PhononBoltzmann.fputResonantMap)
      (PhononBoltzmann.brillouinMeasure.prod PhononBoltzmann.brillouinMeasure)
      PhononBoltzmann.brillouinMeasure := by
  refine ⟨measurable_fputResonantMap_uncurry.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun N hNm hN0 ↦ ?_⟩
  rw [Measure.map_apply measurable_fputResonantMap_uncurry hNm]
  set E := ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' N
  have hEm : MeasurableSet E := AddCircle.measurable_mk' hNm
  have hE0 : volume E = 0 := by
    have hcov : E ⊆ ⋃ k : ℤ, E ∩ Ioc ((k : ℝ) - 1) ((k : ℝ) - 1 + 2 * Real.pi) := fun x hxE ↦
      mem_iUnion.mpr ⟨⌊x⌋, hxE, by linarith [Int.floor_le x],
        by linarith [Int.lt_floor_add_one x, Real.two_le_pi]⟩
    refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
    have hpre := (PhononBoltzmann.brillouinMeasure_def ▸ AddCircle.measurePreserving_mk
      (2 * Real.pi) ((k : ℝ) - 1)).measure_preimage hNm.nullMeasurableSet
    rw [Measure.restrict_apply hEm] at hpre; exact hpre.trans hN0
  set S := Function.uncurry PhononBoltzmann.fputResonantMap ⁻¹' N
  have hSm : MeasurableSet S := measurable_fputResonantMap_uncurry hNm
  rw [Measure.prod_apply_symm hSm,
    PhononBoltzmann.lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have hzero_slice : ∀ x₂ ∈ Ioo 0 (2 * Real.pi), PhononBoltzmann.brillouinMeasure
      ((fun ξ₀ ↦ (ξ₀, (x₂ : AddCircle (2 * Real.pi)))) ⁻¹' S) = 0 := fun x₂ hx₂ ↦ by
    set A₂ := (fun ξ₀ ↦ (ξ₀, (x₂ : AddCircle (2 * Real.pi)))) ⁻¹' S
    have hA₂m : MeasurableSet A₂ := (measurable_id.prodMk measurable_const) hSm
    rw [← measurePreserving_coe_Ioo.measure_preimage hA₂m.nullMeasurableSet,
      Measure.restrict_apply (AddCircle.measurable_mk' hA₂m), inter_comm]
    have hsub : Ioo 0 (2 * Real.pi) ∩ ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' A₂ ⊆
        (Ioo 0 x₂ ∩ (fun x₀ ↦ x₂ - x₀ + fputBranchGt x₂ x₀) ⁻¹' E) ∪
          {x₂} ∪ (Ioo x₂ (2 * Real.pi) ∩ (fun x₀ ↦ fputBranchGt x₀ x₂) ⁻¹' E) := by
      intro x₀ ⟨hx₀, hx₀A⟩
      have hmemE : PhononBoltzmann.fputResonantReal x₀ x₂ ∈ E := by
        have hm : PhononBoltzmann.fputResonantMap (x₀ : AddCircle (2 * Real.pi))
            (x₂ : AddCircle (2 * Real.pi)) ∈ N := hx₀A
        rwa [PhononBoltzmann.fputResonantMap_def,
          PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩,
          PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨hx₂.1.le, hx₂.2⟩] at hm
      rcases lt_trichotomy x₀ x₂ with hlt | rfl | hgt
      · refine Or.inl (Or.inl ⟨⟨hx₀.1, hlt⟩, ?_⟩)
        have heq : x₂ - x₀ + fputBranchGt x₂ x₀ = PhononBoltzmann.fputResonantReal x₀ x₂ := by
          rw [fputBranchGt_eq_fputResonantReal hlt.le, PhononBoltzmann.fputResonantReal_def,
            PhononBoltzmann.fputResonantReal_def, abs_sub_comm, add_comm x₂]; ring
        rwa [mem_preimage, heq]
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨⟨hgt, hx₀.2⟩, by rwa [mem_preimage, fputBranchGt_eq_fputResonantReal hgt.le]⟩
    have hcd_gt : ContDiffOn ℝ 1 (fun x ↦ fputBranchGt x x₂) (Ioo x₂ (2 * Real.pi)) := fun x hx ↦
      (ContDiffAt.comp (g := fputBranchGt.uncurry) x
        (contDiffAt_fputBranchGt (mem_fputSmoothDom_of_triangle hx₂.1 hx.1 hx.2) 1)
        (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
    have hnull_gt := null_set_preimage_fputBranch_interval hEm hE0 isOpen_Ioo
      (hcd_gt.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)
      (fun x hx ↦ (hasDerivAt_fputBranchGt_fst
        (mem_fputSmoothDom_of_triangle hx₂.1 hx.1 hx.2)).differentiableAt.hasDerivAt)
      (strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcd_gt.continuousOn fun x hx ↦ by
        rw [interior_Ioo] at hx; exact deriv_fputBranchGt_fst_neg hx₂.1 hx.1 hx.2).injOn
      fun x hx ↦ (deriv_fputBranchGt_fst_neg hx₂.1 hx.1 hx.2).ne
    have hcd_sub : ContDiffOn ℝ 1 (fun y ↦ fputBranchGt x₂ y) (Ioo 0 x₂) := fun x hx ↦
      (ContDiffAt.comp (g := fputBranchGt.uncurry) x
        (contDiffAt_fputBranchGt (mem_fputSmoothDom_of_triangle hx.1 hx.2 hx₂.2) 1)
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    have hdφ : ∀ x ∈ Ioo 0 x₂, HasDerivAt (fun x₀ ↦ x₂ - x₀ + fputBranchGt x₂ x₀)
        (-1 + deriv (fun y ↦ fputBranchGt x₂ y) x) x := fun x hx ↦
      ((((hasDerivAt_const x x₂).sub (hasDerivAt_id x)).congr_deriv (by ring)).add
        (hasDerivAt_fputBranchGt_snd
          (mem_fputSmoothDom_of_triangle hx.1 hx.2 hx₂.2)).differentiableAt.hasDerivAt
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hneg : ∀ x ∈ Ioo 0 x₂, -1 + deriv (fun y ↦ fputBranchGt x₂ y) x < 0 := fun x hx ↦ by
      linarith [deriv_fputBranchGt_snd_lt_one hx.1 hx.2 hx₂.2]
    have hnull_lt := null_set_preimage_fputBranch_interval hEm hE0 isOpen_Ioo
      (continuousOn_const.add (hcd_sub.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)) hdφ
      (strictAntiOn_of_deriv_neg (convex_Ioo _ _)
        (fun x hx ↦ (hdφ x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
          rw [interior_Ioo] at hx; rw [(hdφ x hx).deriv]; exact hneg x hx).injOn
      fun x hx ↦ (hneg x hx).ne
    exact measure_mono_null hsub
      (measure_union_null (measure_union_null hnull_lt Real.volume_singleton) hnull_gt)
  rw [setLIntegral_congr_fun measurableSet_Ioo hzero_slice]; simp

/-- Almost-everywhere congruence for `IsCollisionalInvariantAE` on the FPUT resonant manifold. -/
theorem IsCollisionalInvariantAE.congr_ae {g₁ g₂ : AddCircle (2 * Real.pi) → ℝ}
    (hg : IsCollisionalInvariantAE PhononBoltzmann.fputResonantMap g₁)
    (heq : g₁ =ᵐ[PhononBoltzmann.brillouinMeasure] g₂) :
    IsCollisionalInvariantAE PhononBoltzmann.fputResonantMap g₂ := by
  have h4 : QuasiMeasurePreserving (Function.uncurry PhononBoltzmann.fputFourthFreq)
      (PhononBoltzmann.brillouinMeasure.prod PhononBoltzmann.brillouinMeasure)
      PhononBoltzmann.brillouinMeasure := by
    rw [show Function.uncurry PhononBoltzmann.fputFourthFreq =
        Function.uncurry PhononBoltzmann.fputResonantMap ∘ Prod.swap from
      funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2]
    exact quasiMeasurePreserving_fputResonantMap.comp
      Measure.measurePreserving_swap.quasiMeasurePreserving
  filter_upwards [hg, (Measure.quasiMeasurePreserving_fst (μ := PhononBoltzmann.brillouinMeasure)
      (ν := PhononBoltzmann.brillouinMeasure)).ae_eq_comp heq,
    (Measure.quasiMeasurePreserving_snd (μ := PhononBoltzmann.brillouinMeasure)
      (ν := PhononBoltzmann.brillouinMeasure)).ae_eq_comp heq,
    quasiMeasurePreserving_fputResonantMap.ae_eq_comp heq, h4.ae_eq_comp heq] with p hp h1 h2 h3 h4
  dsimp only [Function.comp_apply, Function.uncurry] at h1 h2 h3 h4
  rw [PhononBoltzmann.fputFourthFreq_def] at h4; linarith

/-- Real submodule of $L^1(\mathbb{T})$ classes solving the FPUT collisional invariant equation
almost everywhere. -/
def l1FputCollisionalInvariantSubmodule :
    Submodule ℝ (Lp ℝ 1 PhononBoltzmann.brillouinMeasure) where
  carrier := {u | IsCollisionalInvariantAE PhononBoltzmann.fputResonantMap u}
  zero_mem' := (IsCollisionalInvariantAE.zero _).congr_ae (Lp.coeFn_zero ℝ 1 _).symm
  add_mem' {u v} hu hv := (hu.add hv).congr_ae (Lp.coeFn_add u v).symm
  smul_mem' c u hu := (hu.smul c).congr_ae (Lp.coeFn_smul c u).symm

@[simp, grind =]
theorem mem_l1FputCollisionalInvariantSubmodule
    {u : Lp ℝ 1 PhononBoltzmann.brillouinMeasure} :
    u ∈ l1FputCollisionalInvariantSubmodule ↔
      IsCollisionalInvariantAE PhononBoltzmann.fputResonantMap u := Iff.rfl

private lemma continuousOn_snd_of_contOn_prod {J : Set ℝ} (hJ : IsOpen J)
    {κ : ℝ → ℝ → ℝ} (hκ : ContinuousOn κ.uncurry (J ×ˢ univ)) {z : ℝ} (hz : z ∈ J) :
    ContinuousOn (fun y ↦ κ z y) (Icc 0 (2 * Real.pi)) := fun _ _ ↦
  (ContinuousAt.comp (g := κ.uncurry)
    (hκ.continuousAt ((hJ.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩))
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

private lemma integrableOn_mul_of_continuousOn {G f : ℝ → ℝ}
    (hG : IntegrableOn G (Icc 0 (2 * Real.pi)) volume)
    (hf : ContinuousOn f (Icc 0 (2 * Real.pi))) :
    IntegrableOn (fun y ↦ f y * G y) (Icc 0 (2 * Real.pi)) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hG.integrable.norm.const_mul (max M 0)).mono'
    ((hf.aestronglyMeasurable measurableSet_Icc).mul hG.integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left M 0)) (norm_nonneg _)

private lemma contDiffOn_integral_mul_of_contDiffOn {G : ℝ → ℝ}
    (hG : IntegrableOn G (Icc 0 (2 * Real.pi)) volume) {J : Set ℝ} (hJ : IsOpen J) :
    ∀ (n : ℕ) {κ : ℝ → ℝ → ℝ}, ContDiffOn ℝ n κ.uncurry (J ×ˢ univ) →
      ContDiffOn ℝ n (fun z ↦ ∫ y in Icc 0 (2 * Real.pi), κ z y * G y) J
  | 0, κ, hκ => contDiffOn_zero.mpr fun z₀ hz₀ ↦ ContinuousAt.continuousWithinAt <| by
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hJ z₀ hz₀
    have hsub : closedBall z₀ (r / 2) ⊆ J := (closedBall_subset_ball (half_lt_self hr)).trans hbr
    obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ (r / 2)).prod isCompact_Icc
      ).exists_bound_of_continuousOn (hκ.continuousOn.mono (Set.prod_mono hsub (subset_univ _)))
    refine MeasureTheory.continuousAt_of_dominated (bound := fun y ↦ max M 0 * ‖G y‖)
      (by filter_upwards [ball_mem_nhds z₀ (half_pos hr)] with z hz
          exact ((continuousOn_snd_of_contOn_prod hJ hκ.continuousOn
            (hsub (ball_subset_closedBall hz))).aestronglyMeasurable measurableSet_Icc).mul
            hG.integrable.aestronglyMeasurable)
      (by filter_upwards [ball_mem_nhds z₀ (half_pos hr)] with z hz
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            ((hM (z, y) ⟨ball_subset_closedBall hz, hy⟩).trans (le_max_left M 0)) (norm_nonneg _))
      (hG.integrable.norm.const_mul (max M 0))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
          exact (ContinuousAt.comp (g := κ.uncurry)
            (hκ.continuousOn.continuousAt ((hJ.prod isOpen_univ).mem_nhds ⟨hz₀, trivial⟩))
            (continuous_id.prodMk continuous_const).continuousAt).mul continuousAt_const)
  | n + 1, κ, hκ => by
    have hU : IsOpen (J ×ˢ (univ : Set ℝ)) := hJ.prod isOpen_univ
    set κ' : ℝ → ℝ → ℝ := fun z y ↦ fderiv ℝ κ.uncurry (z, y) (1, 0)
    have hκ'_cd : ContDiffOn ℝ n κ'.uncurry (J ×ˢ univ) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff (n := n)).comp_contDiffOn
        ((hκ.fderivWithin hU.uniqueDiffOn
          (by norm_num : (n : ℕ∞ω) + 1 ≤ ((n + 1 : ℕ) : ℕ∞ω))).congr
          fun _ hp ↦ (fderivWithin_of_isOpen hU hp).symm)
    have hderiv_pt : ∀ z₀ ∈ J, HasDerivAt (fun z ↦ ∫ y in Icc 0 (2 * Real.pi), κ z y * G y)
        (∫ y in Icc 0 (2 * Real.pi), κ' z₀ y * G y) z₀ := fun z₀ hz₀ ↦ by
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hJ z₀ hz₀
      have hsub : closedBall z₀ (r / 2) ⊆ J := (closedBall_subset_ball (half_lt_self hr)).trans hbr
      obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ (r / 2)).prod isCompact_Icc
        ).exists_bound_of_continuousOn
          (hκ'_cd.continuousOn.mono (Set.prod_mono hsub (subset_univ _)))
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z y ↦ κ z y * G y)
        (F' := fun z y ↦ κ' z y * G y) (s := ball z₀ (r / 2)) (ball_mem_nhds z₀ (half_pos hr))
        (by filter_upwards [ball_mem_nhds z₀ (half_pos hr)] with z hz
            exact ((continuousOn_snd_of_contOn_prod hJ hκ.continuousOn
              (hsub (ball_subset_closedBall hz))).aestronglyMeasurable measurableSet_Icc).mul
              hG.integrable.aestronglyMeasurable)
        (integrableOn_mul_of_continuousOn hG
          (continuousOn_snd_of_contOn_prod hJ hκ.continuousOn hz₀))
        (((continuousOn_snd_of_contOn_prod hJ hκ'_cd.continuousOn hz₀).aestronglyMeasurable
          measurableSet_Icc).mul hG.integrable.aestronglyMeasurable)
        (bound := fun y ↦ max M 0 * ‖G y‖)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy z hz
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right
              ((hM (z, y) ⟨ball_subset_closedBall hz, hy⟩).trans (le_max_left M 0)) (norm_nonneg _))
        (hG.integrable.norm.const_mul (max M 0))
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y _ z hz
            have hp : (z, y) ∈ J ×ˢ (univ : Set ℝ) := ⟨hsub (ball_subset_closedBall hz), trivial⟩
            exact (((hκ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp z
              (hasFDerivAt_prodMk_left z y)).hasDerivAt.mul_const (G y))).2
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨fun z hz ↦ (hderiv_pt z hz).differentiableAt.differentiableWithinAt, ?_,
      (contDiffOn_integral_mul_of_contDiffOn hG hJ n hκ'_cd).congr
        fun z hz ↦ (hderiv_pt z hz).deriv⟩
    intro h; nomatch h

private def shearLinearEquiv (L : ℝ × ℝ →L[ℝ] ℝ) (hL : L (1, 0) ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (L p, p.2), map_add' := fun _ _ ↦ by ext <;> simp [map_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul]
      invFun := fun q ↦ ((L (1, 0))⁻¹ * (q.1 - q.2 * L (0, 1)), q.2)
      left_inv := fun p ↦ by
        have hp : L p = p.1 * L (1, 0) + p.2 * L (0, 1) := by
          conv_lhs => rw [show p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • (0, 1) by ext <;> simp]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ext; · dsimp; rw [hp]; field_simp [hL]; ring
        · rfl
      right_inv := fun q ↦ by
        set u := (L (1, 0))⁻¹ * (q.1 - q.2 * L (0, 1))
        have hq : L (u, q.2) = u * L (1, 0) + q.2 * L (0, 1) := by
          conv_lhs => rw [show (u, q.2) = u • ((1 : ℝ), (0 : ℝ)) + q.2 • (0, 1) by ext <;> simp]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ext; · dsimp; rw [hq]; dsimp [u]; field_simp [hL]; ring
        · rfl }

private lemma exists_smooth_pullback_kernel {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {x_c z₀ : ℝ} (hp₀ : (x_c, z₀) ∈ U) {ψ : ℝ → ℝ → ℝ}
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ.uncurry U)
    (hrange : ∀ p ∈ U, ψ p.1 p.2 ∈ Ioo 0 (2 * Real.pi))
    (hneg : ∀ p ∈ U, deriv (fun x ↦ ψ x p.2) p.1 < 0) :
    ∃ r₀ > 0, ∃ δ₀ > 0, ∀ {r : ℝ}, r ≤ r₀ → ∀ {ρ : ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) ρ → Function.support ρ ⊆ ball x_c (r / 2) → 0 < r →
      ∃ κ : ℝ → ℝ → ℝ,
        ContDiffOn ℝ (2 : ℕ) κ.uncurry (Ioo (z₀ - δ₀) (z₀ + δ₀) ×ˢ univ) ∧
        ∀ z ∈ Ioo (z₀ - δ₀) (z₀ + δ₀), ∀ G : ℝ → ℝ,
          (IntegrableOn G (Icc 0 (2 * Real.pi)) volume →
            Integrable (fun x ↦ ρ x * G (ψ x z)) volume) ∧
          ∫ x, ρ x * G (ψ x z) = ∫ y in Icc 0 (2 * Real.pi), κ z y * G y := by
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (ψ p.1 p.2, p.2)
  set ψ₁' : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ ψ.uncurry p (1, 0)
  have hψ₁'_neg : ∀ p ∈ U, ψ₁' p < 0 := fun p hp ↦
    ((((hψ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p.1
      (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt.deriv).symm.trans_lt (hneg p hp)
  have hΦ_cd : ∀ p ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) Φ p := fun p hp ↦
    (hψ.contDiffAt (hU.mem_nhds hp)).prodMk contDiffAt_snd
  have hΦ_fd : ∀ p (hp : p ∈ U), HasFDerivAt Φ
      (shearLinearEquiv (fderiv ℝ ψ.uncurry p) (hψ₁'_neg p hp).ne : ℝ × ℝ →L[ℝ] ℝ × ℝ) p :=
    fun p hp ↦ (((hψ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  set e := (hΦ_cd (x_c, z₀) hp₀).toOpenPartialHomeomorph Φ (hΦ_fd (x_c, z₀) hp₀) (by simp)
  have he_coe : (e : ℝ × ℝ → ℝ × ℝ) = Φ := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.inter e.open_source) (x_c, z₀)
    ⟨hp₀, ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _⟩
  refine ⟨ε / 2, half_pos hε, ε / 2, half_pos hε, fun {r} hr {ρ} hρ hsupp hr0 ↦ ?_⟩
  set r₀ := ε / 2
  have hR_sub : closedBall x_c r₀ ×ˢ Icc (z₀ - r₀) (z₀ + r₀) ⊆ U ∩ e.source := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩; apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(mem_closedBall.mp hx).trans_lt (half_lt_self hε), ?_⟩
    rw [Real.dist_eq, abs_lt]; dsimp [r₀] at hz ⊢
    exact ⟨by linarith [hz.1, half_lt_self hε], by linarith [hz.2, half_lt_self hε]⟩
  set U₀ : Set (ℝ × ℝ) := ball x_c r₀ ×ˢ Ioo (z₀ - r₀) (z₀ + r₀)
  have hU₀_sub : U₀ ⊆ U ∩ e.source :=
    (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self).trans hR_sub
  set V₀ : Set (ℝ × ℝ) := e '' U₀
  have hV₀_eq : V₀ = e.target ∩ e.symm ⁻¹' U₀ :=
    e.image_eq_target_inter_inv_preimage fun p hp ↦ (hU₀_sub hp).2
  have hV₀_open : IsOpen V₀ :=
    hV₀_eq ▸ e.continuousOn_invFun.isOpen_inter_preimage e.open_target (isOpen_ball.prod isOpen_Ioo)
  have hψ₁'_cd : ContDiffOn ℝ (2 : ℕ) ψ₁' U :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff (n := 2)).comp_contDiffOn
      ((hψ.fderivWithin hU.uniqueDiffOn (by simp : (2 : ℕ∞ω) + 1 ≤ (⊤ : ℕ∞))).congr
        fun _ hp ↦ (fderivWithin_of_isOpen hU hp).symm)
  set F_val : ℝ × ℝ → ℝ := fun w ↦ ρ (e.symm w).1 * (-ψ₁' (e.symm w))⁻¹
  set κ : ℝ → ℝ → ℝ := fun z y ↦ V₀.indicator F_val (y, z)
  set K₀ : Set (ℝ × ℝ) := Φ '' (closedBall x_c (r / 2) ×ˢ Icc (z₀ - r₀) (z₀ + r₀))
  have hcb_sub : closedBall x_c (r / 2) ⊆ ball x_c r₀ :=
    (closedBall_subset_ball (by linarith)).trans (ball_subset_ball hr)
  have hK₀_compact : IsCompact K₀ :=
    ((isCompact_closedBall x_c (r / 2)).prod isCompact_Icc).image_of_continuousOn
      ((hψ.continuousOn.prodMk continuousOn_snd).mono
        ((Set.prod_mono (hcb_sub.trans ball_subset_closedBall) subset_rfl).trans
          (hR_sub.trans inter_subset_left)))
  have hκ_cd : ContDiffOn ℝ (2 : ℕ) κ.uncurry (Ioo (z₀ - r₀) (z₀ + r₀) ×ˢ univ) := by
    rw [(isOpen_Ioo.prod isOpen_univ).contDiffOn_iff]
    rintro ⟨z₁, y₁⟩ ⟨hz₁, _⟩
    by_cases hwV : (y₁, z₁) ∈ V₀
    · have hsymm_U : e.symm (y₁, z₁) ∈ U := (hU₀_sub (hV₀_eq ▸ hwV).2).1
      have hsymm_cd := e.contDiffAt_symm (hV₀_eq ▸ hwV).1 (he_coe ▸ hΦ_fd _ hsymm_U)
        ((he_coe ▸ hΦ_cd _ hsymm_U).of_le (by simp)) (n := (2 : ℕ))
      have hF_cd : ContDiffAt ℝ (2 : ℕ) F_val (y₁, z₁) :=
        (ContDiffAt.comp (g := ρ) (y₁, z₁) (hρ.contDiffAt.of_le (by simp))
          (contDiffAt_fst.comp (y₁, z₁) hsymm_cd)).mul
          ((ContDiffAt.comp (g := ψ₁') (y₁, z₁) (hψ₁'_cd.contDiffAt (hU.mem_nhds hsymm_U))
            hsymm_cd).neg.inv (neg_ne_zero.mpr (hψ₁'_neg _ hsymm_U).ne))
      refine (ContDiffAt.comp (g := F_val) (z₁, y₁) hF_cd
        (contDiffAt_snd.prodMk contDiffAt_fst)).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.prodMk continuous_fst).continuousAt.preimage_mem_nhds
        (hV₀_open.mem_nhds hwV)] with q hq
      exact Set.indicator_of_mem (s := V₀) hq F_val
    · have hwK : (y₁, z₁) ∉ K₀ := by
        rintro ⟨⟨x, z'⟩, ⟨hx, _⟩, hEq⟩; obtain rfl : z' = z₁ := congrArg Prod.snd hEq
        exact hwV ⟨(x, z'), ⟨hcb_sub hx, hz₁⟩, he_coe.symm ▸ hEq⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_Ioo.prod isOpen_univ).inter
        (hK₀_compact.isClosed.isOpen_compl.preimage (continuous_snd.prodMk continuous_fst))
        ).mem_nhds ⟨⟨hz₁, trivial⟩, hwK⟩] with q ⟨_, hqK⟩
      dsimp only [Function.uncurry, κ]
      by_cases hqV : (q.2, q.1) ∈ V₀
      · rw [Set.indicator_of_mem hqV]; obtain ⟨⟨x, z'⟩, ⟨hx, hz'⟩, hEq⟩ := hqV
        have hsymm_eq : e.symm (q.2, q.1) = (x, z') := by
          rw [← hEq, e.left_inv (hU₀_sub ⟨hx, hz'⟩).2]
        have hns : x ∉ Function.support ρ := fun hxs ↦
          hqK ⟨(x, z'), ⟨ball_subset_closedBall (hsupp hxs), Ioo_subset_Icc_self hz'⟩,
            he_coe ▸ hEq⟩
        dsimp only [F_val]; rw [hsymm_eq, Function.notMem_support.mp hns, zero_mul]
      · exact Set.indicator_of_notMem hqV F_val
  refine ⟨κ, hκ_cd, fun z hz G ↦ ?_⟩
  set s := ball x_c r₀
  have hinj : InjOn (fun x ↦ ψ x z) s := fun x₁ hx₁ x₂ hx₂ heq ↦ congrArg Prod.fst <|
    e.injOn (x₁ := (x₁, z)) (x₂ := (x₂, z)) (hU₀_sub ⟨hx₁, hz⟩).2 (hU₀_sub ⟨hx₂, hz⟩).2
      (by rw [he_coe]; exact Prod.ext heq rfl)
  have hd_s : ∀ x ∈ s, HasDerivWithinAt (fun t ↦ ψ t z) (ψ₁' (x, z)) s x := fun x hx ↦
    ((((hψ.contDiffAt (hU.mem_nhds (hU₀_sub ⟨hx, hz⟩).1)).differentiableAt
      (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x z)).hasDerivAt).hasDerivWithinAt
  have hpt : ∀ x ∈ s, |ψ₁' (x, z)| • (κ z (ψ x z) * G (ψ x z)) = ρ x * G (ψ x z) := fun x hx ↦ by
    have hwV : (ψ x z, z) ∈ V₀ := ⟨(x, z), ⟨hx, hz⟩, by rw [he_coe]⟩
    have hsymm : e.symm (ψ x z, z) = (x, z) := by
      have he_xz : e (x, z) = (ψ x z, z) := by rw [he_coe]
      rw [← he_xz, e.left_inv (hU₀_sub ⟨hx, hz⟩).2]
    have hneg_x := hψ₁'_neg (x, z) (hU₀_sub ⟨hx, hz⟩).1
    dsimp only [κ, F_val, smul_eq_mul]; rw [Set.indicator_of_mem hwV, hsymm, abs_of_neg hneg_x]
    field_simp [hneg_x.ne]
  have himg : (fun x ↦ ψ x z) '' s ⊆ Icc 0 (2 * Real.pi) := by
    rintro _ ⟨x, hx, rfl⟩; exact Ioo_subset_Icc_self (hrange (x, z) (hU₀_sub ⟨hx, hz⟩).1)
  have hout : ∀ x ∉ s, ρ x * G (ψ x z) = 0 := fun x hxs ↦ by
    rw [Function.notMem_support.mp fun h ↦ hxs ((ball_subset_ball (by linarith)) (hsupp h)),
      zero_mul]
  constructor
  · intro hG
    have hint_s := ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      isOpen_ball.measurableSet hd_s hinj (fun y ↦ κ z y * G y)).mp
      ((integrableOn_mul_of_continuousOn hG
        (continuousOn_snd_of_contOn_prod isOpen_Ioo hκ_cd.continuousOn hz)).mono_set himg)
      ).congr_fun hpt isOpen_ball.measurableSet
    rw [show (fun x ↦ ρ x * G (ψ x z)) = s.indicator (fun x ↦ ρ x * G (ψ x z)) from funext fun x ↦
      by by_cases hx : x ∈ s
         · exact (Set.indicator_of_mem hx (fun t ↦ ρ t * G (ψ t z))).symm
         · rw [Set.indicator_of_notMem hx, hout x hx]]
    exact (integrable_indicator_iff isOpen_ball.measurableSet).mpr hint_s
  · have hs_int : ∫ x, ρ x * G (ψ x z) = ∫ x in s, ρ x * G (ψ x z) := by
      have huniv := MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        MeasurableSet.univ (subset_univ s) (μ := volume) (f := fun x ↦ ρ x * G (ψ x z))
        fun x ⟨_, h⟩ ↦ hout x h
      rwa [Measure.restrict_univ] at huniv
    rw [hs_int, ← setIntegral_congr_fun isOpen_ball.measurableSet hpt,
      ← MeasureTheory.integral_image_eq_integral_abs_deriv_smul isOpen_ball.measurableSet hd_s
        hinj (fun y ↦ κ z y * G y)]
    exact (MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc himg
      fun y ⟨_, hy_not⟩ ↦ by
        have hyV : (y, z) ∉ V₀ := by
          rintro ⟨⟨x, z'⟩, ⟨hx, _⟩, hEq⟩
          rw [he_coe] at hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact hy_not ⟨x, hx, rfl⟩
        dsimp only [κ]; rw [Set.indicator_of_notMem hyV, zero_mul]).symm

/-- Smooth-bump regularization (Steps 3–4 of Theorem 3):
every $L^1(\mathbb{T})$ FPUT collisional invariant admits an a.e.-equal $C^2((0, 2\pi))$
representative satisfying the pointwise collisional functional equation on the open upper
triangle $0 < x_2 < x_0 < 2\pi$. -/
theorem exists_contDiffOn_two_rep_of_isCollisionalInvariantAE
    {g : AddCircle (2 * Real.pi) → ℝ}
    (hg_int : Integrable g PhononBoltzmann.brillouinMeasure)
    (hg_inv : IsCollisionalInvariantAE PhononBoltzmann.fputResonantMap g) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ioo 0 (2 * Real.pi)) ∧
      (f =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] fun x ↦ g (x : AddCircle (2 * Real.pi))) ∧
      ∀ ⦃x₀ x₂ : ℝ⦄, 0 < x₂ → x₂ < x₀ → x₀ < 2 * Real.pi →
        f x₀ + f (fputBranchGt x₀ x₂ + 2 * Real.pi) - f x₂ -
          f (x₀ + fputBranchGt x₀ x₂ - x₂) = 0 := by
  set g₀ := hg_int.1.mk g; have hg₀_ae := hg_int.1.ae_eq_mk
  have hg₀_int := hg_int.congr hg₀_ae; have hg₀_inv := hg_inv.congr_ae hg₀_ae
  set G₀ : ℝ → ℝ := fun x ↦ g₀ (x : AddCircle (2 * Real.pi))
  have hG₀_int : IntegrableOn G₀ (Icc 0 (2 * Real.pi)) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact measurePreserving_coe_Ioo.integrable_comp_of_integrable hg₀_int
  have hae_slice : ∀ᵐ z : ℝ ∂volume.restrict (Ioo 0 (2 * Real.pi)),
      ∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 (2 * Real.pi)),
        g₀ (x : AddCircle (2 * Real.pi)) +
          g₀ (PhononBoltzmann.fputResonantMap (x : AddCircle (2 * Real.pi))
            (z : AddCircle (2 * Real.pi))) - g₀ (z : AddCircle (2 * Real.pi)) -
          g₀ (PhononBoltzmann.fputFourthFreq (x : AddCircle (2 * Real.pi))
            (z : AddCircle (2 * Real.pi))) = 0 := by
    have hsw : ∀ᵐ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
        ∂(PhononBoltzmann.brillouinMeasure.prod PhononBoltzmann.brillouinMeasure),
        g₀ p.2 + g₀ (PhononBoltzmann.fputResonantMap p.2 p.1) - g₀ p.1 -
          g₀ (PhononBoltzmann.fputFourthFreq p.2 p.1) = 0 := by
      filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg₀_inv] with p hp
      rw [PhononBoltzmann.fputFourthFreq_def]; exact hp
    filter_upwards [measurePreserving_coe_Ioo.quasiMeasurePreserving.ae
      (Measure.ae_ae_of_ae_prod hsw)] with z hz
    exact measurePreserving_coe_Ioo.quasiMeasurePreserving.ae hz
  set Tri : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 2 * Real.pi}
  have hTri_open : IsOpen Tri := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  have hTri_sub : Tri ⊆ fputSmoothDom := fun p hp ↦ mem_fputSmoothDom_of_triangle hp.1 hp.2.1 hp.2.2
  set d₁h : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ fputBranchGt.uncurry p (1, 0)
  have hd₁h_cont : ContinuousOn d₁h fputSmoothDom :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp_continuousOn
      (((contDiffOn_fputBranchGt 1).fderivWithin isOpen_fputSmoothDom.uniqueDiffOn
        (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn.congr
        fun _ hp ↦ (fderivWithin_of_isOpen isOpen_fputSmoothDom hp).symm)
  have hd₁h_eq : ∀ p ∈ fputSmoothDom, d₁h p = deriv (fun x ↦ fputBranchGt x p.2) p.1 :=
    fun p hp ↦ by
      have hf := ((contDiffAt_fputBranchGt hp 1).differentiableAt one_ne_zero).hasFDerivAt
      exact ((hf.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt.deriv).symm
  set U : Set (ℝ × ℝ) := Tri ∩ d₁h ⁻¹' Iio (-1)
  have hU_open : IsOpen U := (hd₁h_cont.mono hTri_sub).isOpen_inter_preimage hTri_open isOpen_Iio
  set ψ₁ : ℝ → ℝ → ℝ := fun x z ↦ fputBranchGt x z + 2 * Real.pi
  set ψ₂ : ℝ → ℝ → ℝ := fun x z ↦ x + fputBranchGt x z - z
  have hψ₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ₁.uncurry U :=
    ((contDiffOn_fputBranchGt (⊤ : ℕ∞)).mono (inter_subset_left.trans hTri_sub)).add
      contDiffOn_const
  have hψ₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ₂.uncurry U := (contDiffOn_fst.add
    ((contDiffOn_fputBranchGt (⊤ : ℕ∞)).mono (inter_subset_left.trans hTri_sub))).sub
    contDiffOn_snd
  have hψ₁_rng : ∀ p ∈ U, ψ₁ p.1 p.2 ∈ Ioo 0 (2 * Real.pi) := fun p hp ↦
    let hb := (fputBranchGt_bounds_on_triangle hp.1.1 hp.1.2.1 hp.1.2.2).1
    ⟨hp.1.1.trans hb.1, hb.2⟩
  have hψ₂_rng : ∀ p ∈ U, ψ₂ p.1 p.2 ∈ Ioo 0 (2 * Real.pi) := fun p hp ↦
    let hb := (fputBranchGt_bounds_on_triangle hp.1.1 hp.1.2.1 hp.1.2.2).2
    ⟨hb.1, hb.2.trans hp.1.2.2⟩
  have hψ₁_neg : ∀ p ∈ U, deriv (fun x ↦ ψ₁ x p.2) p.1 < 0 := fun p hp ↦ by
    dsimp only [ψ₁]
    rw [((hasDerivAt_fputBranchGt_fst (hTri_sub hp.1)).differentiableAt.hasDerivAt.add_const
      (2 * Real.pi)).deriv]
    exact deriv_fputBranchGt_fst_neg hp.1.1 hp.1.2.1 hp.1.2.2
  have hψ₂_neg : ∀ p ∈ U, deriv (fun x ↦ ψ₂ x p.2) p.1 < 0 := fun p hp ↦ by
    have hd : HasDerivAt (fun x ↦ ψ₂ x p.2) (1 + deriv (fun x ↦ fputBranchGt x p.2) p.1 - 0) p.1 :=
      (((hasDerivAt_id p.1).add
        (hasDerivAt_fputBranchGt_fst (hTri_sub hp.1)).differentiableAt.hasDerivAt).sub
        (hasDerivAt_const p.1 p.2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hd.deriv]; have hlt1 : d₁h p < -1 := hp.2; rw [hd₁h_eq p (hTri_sub hp.1)] at hlt1; linarith
  have hloc : ∀ z₀ : ℝ, ∃ J : Set ℝ, ∃ φ : ℝ → ℝ, z₀ ∈ Ioo 0 (2 * Real.pi) →
      IsOpen J ∧ z₀ ∈ J ∧ J ⊆ Ioo 0 (2 * Real.pi) ∧ ContDiffOn ℝ 2 φ J ∧
        φ =ᵐ[volume.restrict J] G₀ := fun z₀ ↦ by
    by_cases hz₀ : z₀ ∈ Ioo 0 (2 * Real.pi)
    · have hp_2pi := mem_fputSmoothDom_two_pi hz₀
      have hd_2pi : d₁h (2 * Real.pi, z₀) < -1 := by
        rw [hd₁h_eq _ hp_2pi, (deriv_fputBranchGt_two_pi hz₀).1]
        have htp : 0 < Real.tan ((2 * Real.pi - z₀) / 4) :=
          Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hz₀.2]) (by linarith [hz₀.1])
        nlinarith [sq_pos_of_pos htp]
      have hc_line : ContinuousAt (fun x ↦ d₁h (x, z₀)) (2 * Real.pi) :=
        ContinuousAt.comp (g := d₁h) (hd₁h_cont.continuousAt (isOpen_fputSmoothDom.mem_nhds hp_2pi))
          (continuous_id.prodMk continuous_const).continuousAt
      obtain ⟨ηx, hηx, hbx⟩ := Metric.mem_nhds_iff.mp (hc_line (isOpen_Iio.mem_nhds hd_2pi))
      set x_c : ℝ := 2 * Real.pi - min (ηx / 2) ((2 * Real.pi - z₀) / 2)
      have hxc_gt : z₀ < x_c := by
        dsimp [x_c]; linarith [min_le_right (ηx / 2) ((2 * Real.pi - z₀) / 2), hz₀.2]
      have hxc_lt : x_c < 2 * Real.pi := by
        dsimp [x_c]
        linarith [lt_min (half_pos hηx) (by linarith [hz₀.2] : 0 < (2 * Real.pi - z₀) / 2)]
      have hp₀U : (x_c, z₀) ∈ U := ⟨⟨hz₀.1, hxc_gt, hxc_lt⟩, hbx (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
        dsimp [x_c]; linarith [min_le_left (ηx / 2) ((2 * Real.pi - z₀) / 2)])⟩
      obtain ⟨r₁, hr₁, δ₁, hδ₁, hker₁⟩ :=
        exists_smooth_pullback_kernel hU_open hp₀U hψ₁_cd hψ₁_rng hψ₁_neg
      obtain ⟨r₂, hr₂, δ₂, hδ₂, hker₂⟩ :=
        exists_smooth_pullback_kernel hU_open hp₀U hψ₂_cd hψ₂_rng hψ₂_neg
      set gap : ℝ := min (z₀ / 2) (min ((2 * Real.pi - x_c) / 2) ((x_c - z₀) / 3))
      have hgap : 0 < gap := lt_min (by linarith [hz₀.1]) (lt_min (by linarith) (by linarith))
      set r : ℝ := min (min r₁ r₂) gap; set δ : ℝ := min (min δ₁ δ₂) gap
      have hr0 : 0 < r := lt_min (lt_min hr₁ hr₂) hgap
      have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hgap
      have hr_gap : r ≤ gap := min_le_right _ _; have hδ_gap : δ ≤ gap := min_le_right _ _
      have hg1 : gap ≤ z₀ / 2 := min_le_left _ _
      have hg2 : gap ≤ (2 * Real.pi - x_c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hg3 : gap ≤ (x_c - z₀) / 3 := (min_le_right _ _).trans (min_le_right _ _)
      let bump : ContDiffBump x_c := ⟨r / 4, r / 2, by positivity, by linarith⟩
      set ρ : ℝ → ℝ := bump.normed volume
      obtain ⟨κ₁, hκ₁_cd, hκ₁_prop⟩ := hker₁ ((min_le_left _ _).trans (min_le_left _ _))
        (ρ := ρ) bump.contDiff_normed bump.support_normed_eq.le hr0
      obtain ⟨κ₂, hκ₂_cd, hκ₂_prop⟩ := hker₂ ((min_le_left _ _).trans (min_le_right _ _))
        (ρ := ρ) bump.contDiff_normed bump.support_normed_eq.le hr0
      set J : Set ℝ := Ioo (z₀ - δ) (z₀ + δ)
      have hJ_sub : J ⊆ Ioo 0 (2 * Real.pi) := fun z hz ↦
        ⟨by linarith [hz.1, hδ_gap, hg1], by linarith [hz.2, hδ_gap, hg3, hxc_lt]⟩
      have hJ_δ₁ : J ⊆ Ioo (z₀ - δ₁) (z₀ + δ₁) := Ioo_subset_Ioo
        (by linarith [(min_le_left (min δ₁ δ₂) gap).trans (min_le_left δ₁ δ₂)])
        (by linarith [(min_le_left (min δ₁ δ₂) gap).trans (min_le_left δ₁ δ₂)])
      have hJ_δ₂ : J ⊆ Ioo (z₀ - δ₂) (z₀ + δ₂) := Ioo_subset_Ioo
        (by linarith [(min_le_left (min δ₁ δ₂) gap).trans (min_le_right δ₁ δ₂)])
        (by linarith [(min_le_left (min δ₁ δ₂) gap).trans (min_le_right δ₁ δ₂)])
      refine ⟨J, fun z ↦ (∫ x, ρ x * G₀ x) + (∫ y in Icc 0 (2 * Real.pi), κ₁ z y * G₀ y) -
          (∫ y in Icc 0 (2 * Real.pi), κ₂ z y * G₀ y), fun _ ↦ ⟨isOpen_Ioo,
        ⟨by linarith, by linarith⟩, hJ_sub,
        (contDiffOn_const.add (contDiffOn_integral_mul_of_contDiffOn hG₀_int isOpen_Ioo 2
          (hκ₁_cd.mono (Set.prod_mono hJ_δ₁ subset_rfl)))).sub
          (contDiffOn_integral_mul_of_contDiffOn hG₀_int isOpen_Ioo 2
            (hκ₂_cd.mono (Set.prod_mono hJ_δ₂ subset_rfl))), ?_⟩⟩
      have hint_ρG₀ : Integrable (fun x ↦ ρ x * G₀ x) volume := by
        have hball_sub : ball x_c (r / 2) ⊆ Icc 0 (2 * Real.pi) := fun x hx ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
          exact ⟨by linarith [hz₀.1, hr_gap, hg3], by linarith [hr_gap, hg2]⟩
        rw [show (fun x ↦ ρ x * G₀ x) = (Icc 0 (2 * Real.pi)).indicator (fun x ↦ ρ x * G₀ x) from
          funext fun x ↦ by
            by_cases hxI : x ∈ Icc 0 (2 * Real.pi)
            · exact (Set.indicator_of_mem hxI (fun t ↦ ρ t * G₀ t)).symm
            · rw [Set.indicator_of_notMem hxI]
              have hns : x ∉ Function.support ρ := fun h ↦
                hxI (hball_sub (bump.support_normed_eq.le h))
              rw [Function.notMem_support.mp hns, zero_mul]]
        exact (integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_mul_of_continuousOn hG₀_int bump.continuous_normed.continuousOn)
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet,
        ae_restrict_of_ae_restrict_of_subset hJ_sub hae_slice] with z hzJ hx_ae
      have hpt_ae : (fun x ↦ ρ x * G₀ z) =ᵐ[volume]
          fun x ↦ ρ x * G₀ x + ρ x * G₀ (ψ₁ x z) - ρ x * G₀ (ψ₂ x z) := by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hx_ae] with x hx_imp
        by_cases hxs : x ∈ Function.support ρ
        · have hxb := bump.support_normed_eq.le hxs
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxb
          have hrout : bump.rOut = r / 2 := rfl
          have hzx : z < x := by linarith [hzJ.2, hxb.1, hrout, hr_gap, hδ_gap, hg3]
          have hx_lt : x < 2 * Real.pi := by linarith [hxb.2, hrout, hr_gap, hg2]
          have hz_pos : 0 < z := (hJ_sub hzJ).1
          have hx_eq := hx_imp ⟨hz_pos.trans hzx, hx_lt⟩
          have h0x := PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨(hz_pos.trans hzx).le, hx_lt⟩
          have h0z := PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨hz_pos.le, (hJ_sub hzJ).2⟩
          have hm1 : PhononBoltzmann.fputResonantMap (x : AddCircle (2 * Real.pi))
              (z : AddCircle (2 * Real.pi)) = (ψ₁ x z : AddCircle (2 * Real.pi)) := by
            rw [PhononBoltzmann.fputResonantMap_def, h0x, h0z,
              ← fputBranchGt_eq_fputResonantReal hzx.le]
            dsimp [ψ₁]; rw [AddCircle.coe_period, add_zero]
          have hm2 : PhononBoltzmann.fputFourthFreq (x : AddCircle (2 * Real.pi))
              (z : AddCircle (2 * Real.pi)) = (ψ₂ x z : AddCircle (2 * Real.pi)) := by
            rw [PhononBoltzmann.fputFourthFreq_def, hm1]; dsimp [ψ₁, ψ₂]
            rw [AddCircle.coe_period, add_zero]
          rw [hm1, hm2] at hx_eq; linear_combination -ρ x * hx_eq
        · rw [Function.notMem_support.mp hxs]; ring
      have heq := integral_congr_ae hpt_ae
      rw [integral_mul_const, bump.integral_normed, one_mul] at heq
      rw [heq, integral_sub (f := fun a ↦ ρ a * G₀ a + ρ a * G₀ (ψ₁ a z))
        (hint_ρG₀.add ((hκ₁_prop z (hJ_δ₁ hzJ) G₀).1 hG₀_int))
        ((hκ₂_prop z (hJ_δ₂ hzJ) G₀).1 hG₀_int),
        integral_add hint_ρG₀ ((hκ₁_prop z (hJ_δ₁ hzJ) G₀).1 hG₀_int),
        (hκ₁_prop z (hJ_δ₁ hzJ) G₀).2, (hκ₂_prop z (hJ_δ₂ hzJ) G₀).2]
    · exact ⟨∅, 0, fun h ↦ absurd h hz₀⟩
  set JOf := fun z ↦ (hloc z).choose; set φOf := fun z ↦ (hloc z).choose_spec.choose
  have hspec : ∀ {z : ℝ}, z ∈ Ioo 0 (2 * Real.pi) → IsOpen (JOf z) ∧ z ∈ JOf z ∧
      JOf z ⊆ Ioo 0 (2 * Real.pi) ∧ ContDiffOn ℝ 2 (φOf z) (JOf z) ∧
      φOf z =ᵐ[volume.restrict (JOf z)] G₀ := fun hz ↦ (hloc _).choose_spec.choose_spec hz
  set f : ℝ → ℝ := fun x ↦ φOf x x
  have hf_eqOn : ∀ {z : ℝ}, z ∈ Ioo 0 (2 * Real.pi) → EqOn f (φOf z) (JOf z) := fun {z} hz x hx ↦ by
    have h1 : φOf x =ᵐ[volume.restrict (JOf x ∩ JOf z)] G₀ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hspec ((hspec hz).2.2.1 hx)).2.2.2.2
    have h2 : φOf z =ᵐ[volume.restrict (JOf x ∩ JOf z)] G₀ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hspec hz).2.2.2.2
    exact Measure.eqOn_open_of_ae_eq (h1.trans h2.symm)
      ((hspec ((hspec hz).2.2.1 hx)).1.inter (hspec hz).1)
      ((hspec ((hspec hz).2.2.1 hx)).2.2.2.1.continuousOn.mono inter_subset_left)
      ((hspec hz).2.2.2.1.continuousOn.mono inter_subset_right)
      ⟨(hspec ((hspec hz).2.2.1 hx)).2.1, hx⟩
  have hf_cd : ContDiffOn ℝ 2 f (Ioo 0 (2 * Real.pi)) := isOpen_Ioo.contDiffOn_iff.mpr fun z hz ↦
    ((hspec hz).2.2.2.1.contDiffAt ((hspec hz).1.mem_nhds (hspec hz).2.1)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((hspec hz).1.mem_nhds (hspec hz).2.1) (hf_eqOn hz))
  have hf_ae_G₀ : f =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] G₀ := by
    obtain ⟨b', hb'_sub, hb'_cnt, hb'_cov⟩ :=
      (HereditarilyLindelofSpace.isLindelof (Ioo 0 (2 * Real.pi))).elim_countable_subcover_image
        (b := Ioo 0 (2 * Real.pi)) (c := JOf) (fun z hz ↦ (hspec hz).1)
        (fun z hz ↦ mem_biUnion hz (hspec hz).2.1)
    have hae_u : f =ᵐ[volume.restrict (⋃ z ∈ b', JOf z)] G₀ := by
      rw [EventuallyEq, ae_restrict_biUnion_iff _ hb'_cnt]
      exact fun z hzb ↦ (Filter.eventuallyEq_of_mem
        (self_mem_ae_restrict (hspec (hb'_sub hzb)).1.measurableSet)
        (hf_eqOn (hb'_sub hzb))).trans (hspec (hb'_sub hzb)).2.2.2.2
    exact ae_restrict_of_ae_restrict_of_subset hb'_cov hae_u
  refine ⟨f, hf_cd, hf_ae_G₀.trans (measurePreserving_coe_Ioo.quasiMeasurePreserving.ae_eq_comp
    hg₀_ae.symm), ?_⟩
  set fT : AddCircle (2 * Real.pi) → ℝ := fun ξ ↦ f (PhononBoltzmann.toIcoTwoPi ξ)
  have hfT_ae : g₀ =ᵐ[PhononBoltzmann.brillouinMeasure] fT := by
    have hmeas_ind : Measurable ((Ioo 0 (2 * Real.pi)).indicator f) := measurable_of_isOpen
      fun s hs ↦ by
        by_cases h0s : (0 : ℝ) ∈ s
        · rw [show (Ioo 0 (2 * Real.pi)).indicator f ⁻¹' s =
              (Ioo 0 (2 * Real.pi) ∩ f ⁻¹' s) ∪ (Ioo 0 (2 * Real.pi))ᶜ by
            ext x; by_cases hx : x ∈ Ioo 0 (2 * Real.pi) <;> simp [Set.indicator, hx, h0s]]
          exact (hf_cd.continuousOn.isOpen_inter_preimage isOpen_Ioo hs).measurableSet.union
            measurableSet_Ioo.compl
        · rw [show (Ioo 0 (2 * Real.pi)).indicator f ⁻¹' s = Ioo 0 (2 * Real.pi) ∩ f ⁻¹' s by
            ext x; by_cases hx : x ∈ Ioo 0 (2 * Real.pi) <;> simp [Set.indicator, hx, h0s]]
          exact (hf_cd.continuousOn.isOpen_inter_preimage isOpen_Ioo hs).measurableSet
    have hmeas_fT : Measurable fT := by
      rw [show fT = fun ξ ↦ if ξ = 0 then f 0 else
          (Ioo 0 (2 * Real.pi)).indicator f (PhononBoltzmann.toIcoTwoPi ξ) from funext fun ξ ↦ by
        by_cases hξ : ξ = 0
        · simp [fT, hξ]
        · dsimp only [fT]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
          exact (Set.indicator_of_mem (s := Ioo 0 (2 * Real.pi))
            ⟨(PhononBoltzmann.toIcoTwoPi_pos_iff ξ).mpr hξ,
              PhononBoltzmann.toIcoTwoPi_lt_two_pi ξ⟩ f).symm]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (hmeas_ind.comp PhononBoltzmann.measurable_toIcoTwoPi)
    rw [← measurePreserving_coe_Ioo.map_eq, EventuallyEq,
      ae_map_iff AddCircle.measurable_mk'.aemeasurable
        (measurableSet_eq_fun hg_int.1.stronglyMeasurable_mk.measurable hmeas_fT)]
    filter_upwards [hf_ae_G₀.symm, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    dsimp [G₀, fT] at hx ⊢; rwa [PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨hxI.1.le, hxI.2⟩]
  have hfT_inv := hg₀_inv.congr_ae hfT_ae
  set H : ℝ × ℝ → ℝ := fun p ↦ f p.1 + f (ψ₁ p.1 p.2) - f p.2 - f (ψ₂ p.1 p.2)
  have hH_cont : ContinuousOn H Tri := fun p hp ↦ by
    have hb := fputBranchGt_bounds_on_triangle hp.1 hp.2.1 hp.2.2
    have hc_h := (contDiffAt_fputBranchGt (hTri_sub hp) 0).continuousAt
    exact ((((ContinuousAt.comp (g := f) (f := fun q : ℝ × ℝ ↦ q.1)
      (hf_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨hp.1.trans hp.2.1, hp.2.2⟩))
      continuous_fst.continuousAt).add
      (ContinuousAt.comp (g := f) (f := fun q : ℝ × ℝ ↦ ψ₁ q.1 q.2)
        (hf_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨hp.1.trans hb.1.1, hb.1.2⟩))
        (hc_h.add continuousAt_const))).sub
      (ContinuousAt.comp (g := f) (f := fun q : ℝ × ℝ ↦ q.2)
        (hf_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨hp.1, hp.2.1.trans hp.2.2⟩))
        continuous_snd.continuousAt)).sub
      (ContinuousAt.comp (g := f) (f := fun q : ℝ × ℝ ↦ ψ₂ q.1 q.2)
        (hf_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨hb.2.1, hb.2.2.trans hp.2.2⟩))
        ((continuous_fst.continuousAt.add hc_h).sub continuous_snd.continuousAt))
      ).continuousWithinAt
  have hH_ae : H =ᵐ[volume.restrict Tri] (0 : ℝ × ℝ → ℝ) := by
    have hprod := (measurePreserving_coe_Ioo.prod measurePreserving_coe_Ioo
      ).quasiMeasurePreserving.ae hfT_inv
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    have hsub_Tri : Tri ⊆ Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi) := fun p hp ↦
      ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Tri hprod,
      ae_restrict_mem hTri_open.measurableSet] with ⟨y₀, y₂⟩ hp hpt
    have hb := fputBranchGt_bounds_on_triangle hpt.1 hpt.2.1 hpt.2.2
    have hp0 := PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨(hpt.1.trans hpt.2.1).le, hpt.2.2⟩
    have hp2 := PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨hpt.1.le, hpt.2.1.trans hpt.2.2⟩
    have hm1 : PhononBoltzmann.fputResonantMap (y₀ : AddCircle (2 * Real.pi))
        (y₂ : AddCircle (2 * Real.pi)) = (ψ₁ y₀ y₂ : AddCircle (2 * Real.pi)) := by
      rw [PhononBoltzmann.fputResonantMap_def, hp0, hp2,
        ← fputBranchGt_eq_fputResonantReal hpt.2.1.le]
      dsimp [ψ₁]; rw [AddCircle.coe_period, add_zero]
    have hm2 : (y₀ : AddCircle (2 * Real.pi)) + PhononBoltzmann.fputResonantMap
        (y₀ : AddCircle (2 * Real.pi)) (y₂ : AddCircle (2 * Real.pi)) -
        (y₂ : AddCircle (2 * Real.pi)) = (ψ₂ y₀ y₂ : AddCircle (2 * Real.pi)) := by
      rw [PhononBoltzmann.fputResonantMap_def, hp0, hp2,
        ← fputBranchGt_eq_fputResonantReal hpt.2.1.le]; rfl
    dsimp only [H, fT, Prod.map_apply, Pi.zero_apply] at hp ⊢
    rwa [hp0, hp2, hm1, PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨(hpt.1.trans hb.1.1).le, hb.1.2⟩,
      ← hm1, hm2, PhononBoltzmann.toIcoTwoPi_coe_of_mem ⟨hb.2.1.le, hb.2.2.trans hpt.2.2⟩] at hp
  exact fun x₀ x₂ hx₂ hlt hx₀ ↦
    Measure.eqOn_open_of_ae_eq hH_ae hTri_open hH_cont continuousOn_const
      (show (x₀, x₂) ∈ Tri from ⟨hx₂, hlt, hx₀⟩)

end FputRegularization

/-! ### 4. Nearest-Neighbor Dispersion Relation -/

section NearestNeighborDispersion

/-- Real-line lift $\omega_\delta(x) = \sqrt{1 - 2\delta \cos x}$ of the nearest-neighbor harmonic
chain dispersion relation (Section 2.4, line 599, and Section 7.2, line 2433). -/
def nearestNeighborDispersionReal (δ x : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * δ * Real.cos x)

theorem nearestNeighborDispersionReal_def (δ x : ℝ) :
    nearestNeighborDispersionReal δ x = Real.sqrt (1 - 2 * δ * Real.cos x) := by rfl

theorem nearestNeighborDispersionReal_periodic (δ : ℝ) :
    Function.Periodic (nearestNeighborDispersionReal δ) (2 * Real.pi) := fun x ↦ by
  simp only [nearestNeighborDispersionReal_def, Real.cos_add_two_pi]

/-- Nearest-neighbor harmonic dispersion relation $\omega_\delta(\xi) = \sqrt{1 - 2\delta \cos \xi}$
on the Brillouin torus `AddCircle (2 * Real.pi)` (Section 2.4, line 599). -/
def nearestNeighborDispersion (δ : ℝ) (ξ : AddCircle (2 * Real.pi)) : ℝ :=
  (nearestNeighborDispersionReal_periodic δ).lift ξ

theorem nearestNeighborDispersion_def (δ : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    nearestNeighborDispersion δ ξ = (nearestNeighborDispersionReal_periodic δ).lift ξ := by rfl

@[simp, grind =]
theorem nearestNeighborDispersion_coe (δ x : ℝ) :
    nearestNeighborDispersion δ (x : AddCircle (2 * Real.pi)) =
      Real.sqrt (1 - 2 * δ * Real.cos x) := by
  rw [nearestNeighborDispersion_def]
  exact (nearestNeighborDispersionReal_periodic δ).lift_coe x

@[simp, grind =]
theorem nearestNeighborDispersion_neg (δ : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    nearestNeighborDispersion δ (-ξ) = nearestNeighborDispersion δ ξ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  change nearestNeighborDispersion δ (-(x : AddCircle (2 * Real.pi))) =
    nearestNeighborDispersion δ (x : AddCircle (2 * Real.pi))
  rw [← QuotientAddGroup.mk_neg]
  change nearestNeighborDispersion δ ((-x : ℝ) : AddCircle (2 * Real.pi)) = _
  rw [nearestNeighborDispersion_coe, nearestNeighborDispersion_coe, Real.cos_neg]

/-- At the acoustic endpoint $\delta = 1/2$, $\omega_{1/2}(\xi) = \sqrt{2}\,|\sin(\xi/2)| =
\sqrt{2}\,\omega_{\mathrm{FPUT}}(\xi)$. -/
theorem nearestNeighborDispersion_half_eq (ξ : AddCircle (2 * Real.pi)) :
    nearestNeighborDispersion (1 / 2) ξ = Real.sqrt 2 * PhononBoltzmann.fputDispersion ξ := by
  rw [← PhononBoltzmann.coe_toIcoTwoPi ξ, nearestNeighborDispersion_coe,
    PhononBoltzmann.coe_toIcoTwoPi, PhononBoltzmann.fputDispersion_eq_sin_half]
  set x := PhononBoltzmann.toIcoTwoPi ξ
  have hx0 : 0 ≤ x / 2 := by linarith [PhononBoltzmann.toIcoTwoPi_nonneg ξ]
  have hxpi : x / 2 ≤ Real.pi := by linarith [PhononBoltzmann.toIcoTwoPi_lt_two_pi ξ]
  have hsin : 0 ≤ Real.sin (x / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
  have htrig : 1 - 2 * (1 / 2 : ℝ) * Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul']
    linear_combination -Real.sin_sq_add_cos_sq (x / 2)
  rw [htrig, Real.sqrt_mul zero_le_two, Real.sqrt_sq hsin]

end NearestNeighborDispersion

end Papers.arxiv_2606_01358

end
end


