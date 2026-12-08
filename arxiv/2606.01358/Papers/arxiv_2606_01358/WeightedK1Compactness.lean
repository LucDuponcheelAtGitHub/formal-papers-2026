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

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.LinearizedOperator
public import Papers.arxiv_2606_01358.LinearizedOperatorL2
public import Papers.arxiv_2606_01358.SymmetricK1Kernel
public import Papers.arxiv_2606_01358.WeightedKernelOperators

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.CollisionFreqAsymptotics
import Papers.arxiv_2606_01358.DenominatorMinusBounds
import Papers.arxiv_2606_01358.KineticWaveProperties
import Papers.arxiv_2606_01358.WeightedCollisionBounds
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# Compactness and $L^p$ Mapping Properties of the Weighted Operator $a^{-1/2} K_1 a^{-1/2}$

Formalizes the weighted kernel $\widetilde{K}_1(\xi_0, \xi_1) =
a(\xi_0)^{-1/2} K_1^{\mathrm{sym}}(\xi_0, \xi_1) a(\xi_1)^{-1/2}$, its sharp row $L^p$ bounds
($1 \le p < 2$) yielding small-frequency decay $O(\omega_0^{p/6})$ and uniform $L^{3/2}$ control,
the bounded self-adjoint $L^2(\mathbb{T})$ operator `fputWeightedK1Lp`, **Lemma 8.5**
(`isCompactOperator_fputWeightedK1Lp`: compactness of $a^{-1/2} K_1 a^{-1/2}$ via norm-convergent
bounded kernel truncations), the conjugation identity $a^{1/2} \widetilde{K}_1 a^{1/2} = K_1$,
and the bootstrap regularity maps $L^2 \to L^4$, $L^4 \to L^\infty$, and
$L^\infty \to \omega^{1/6} L^\infty$ (Section 8.3 of `arXiv:2606.01358v1`, lines 2786–2792),
under standard Lean axioms.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosWk1 : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoWk1 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma hpos_of_nonneg_pos {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∀ ξ, 0 < β * fputDispersion ξ + γ := fun ξ ↦ by
  have hω := fputDispersion_nonneg ξ
  positivity

/-! ### 1. Weighted Symmetric Kernel $\widetilde{K}_1$ and Row $L^p$ Estimates -/

section WeightedK1Kernel

/-- Weighted symmetric $K_1$ kernel $\widetilde{K}_1(\xi_0, \xi_1) =
a(\xi_0)^{-1/2} K_1^{\mathrm{sym}}(\xi_0, \xi_1) a(\xi_1)^{-1/2}$. -/
def fputWeightedK1Kernel (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) : ℝ :=
  fputInvSqrtFreq β γ ξ₀ * fputK1SymKernel β γ ξ₀ ξ₁ * fputInvSqrtFreq β γ ξ₁

theorem fputWeightedK1Kernel_def (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) :
    fputWeightedK1Kernel β γ ξ₀ ξ₁ =
      fputInvSqrtFreq β γ ξ₀ * fputK1SymKernel β γ ξ₀ ξ₁ * fputInvSqrtFreq β γ ξ₁ := by rfl

theorem fputWeightedK1Kernel_symm (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) :
    fputWeightedK1Kernel β γ ξ₀ ξ₁ = fputWeightedK1Kernel β γ ξ₁ ξ₀ := by
  rw [fputWeightedK1Kernel_def, fputWeightedK1Kernel_def, fputK1SymKernel_symm]; ring

theorem fputWeightedK1Kernel_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) : 0 ≤ fputWeightedK1Kernel β γ ξ₀ ξ₁ :=
  mul_nonneg (mul_nonneg (fputInvSqrtFreq_nonneg β γ ξ₀) (fputK1SymKernel_nonneg hβ hγ ξ₀ ξ₁))
    (fputInvSqrtFreq_nonneg β γ ξ₁)

theorem fputWeightedK1Kernel_neg (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) :
    fputWeightedK1Kernel β γ (-ξ₀) (-ξ₁) = fputWeightedK1Kernel β γ ξ₀ ξ₁ := by
  simp only [fputWeightedK1Kernel_def, fputInvSqrtFreq_neg, fputK1SymKernel_neg]

theorem measurable_fputWeightedK1Kernel {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    Measurable (Function.uncurry (fputWeightedK1Kernel β γ)) := by
  have hi_m := measurable_fputInvSqrtFreq (hpos_of_nonneg_pos hβ hγ)
  have hk_m := measurable_fputK1SymKernel β γ
  exact ((hi_m.comp measurable_fst).mul hk_m).mul (hi_m.comp measurable_snd)

private lemma setLIntegral_Ioo_inv_sqrt_pow {a p : ℝ} (ha : 0 ≤ a) (hp : p < 2) :
    ∫⁻ x in Ioo 0 a, ENNReal.ofReal (x ^ (-(p / 2))) ∂volume =
      ENNReal.ofReal (a ^ (1 - p / 2) / (1 - p / 2)) := by
  have hr : -1 < -(p / 2) := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow (by linarith : 1 - p / 2 ≠ 0)]
  · have hi : IntegrableOn (fun x : ℝ ↦ x ^ (-(p / 2))) (Ioc 0 a) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).1
        (intervalIntegral.intervalIntegrable_rpow' hr)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg hx.1.le _),
      ← intervalIntegral.integral_of_le ha_pos.le, integral_rpow (Or.inl hr),
      Real.zero_rpow (by linarith), sub_zero, show -(p / 2) + 1 = 1 - p / 2 by ring]

private lemma phiMinus_ge_half_Ioc_pi {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (1 / 64 : ℝ))
    (hx₁ : x₁ ∈ Ioc 0 Real.pi) : (1 / 2 : ℝ) ≤ phiMinus x₀ x₁ := by
  rw [phiMinus_def]
  have hcos₀ : 31 / 32 ≤ Real.cos (x₀ / 2) := by
    have hsin : Real.sin (x₀ / 4) ≤ x₀ / 4 := Real.sin_le (by linarith [hx₀.1])
    have hsq : Real.sin (x₀ / 4) ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by
      have h0 : 0 ≤ Real.sin (x₀ / 4) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₀.1])
          (by linarith [hx₀.2, Real.two_le_pi])
      nlinarith [hx₀.2]
    have hcos_eq : Real.cos (x₀ / 2) = 1 - 2 * Real.sin (x₀ / 4) ^ 2 := by
      rw [show x₀ / 2 = 2 * (x₀ / 4) by ring, Real.cos_two_mul', Real.cos_sq']; ring
    linarith
  have hcos₁ : 0 ≤ Real.cos (x₁ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx₁.1, Real.pi_pos], by linarith [hx₁.2]⟩
  have hsin₀ : Real.sin (x₀ / 2) ≤ 1 / 128 := by
    have := Real.sin_le (by linarith [hx₀.1] : 0 ≤ x₀ / 2)
    linarith [hx₀.2]
  have hsin₁ : Real.sin (x₁ / 2) ≤ 1 := Real.sin_le_one _
  have hsin₀_nn : 0 ≤ Real.sin (x₀ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₀.1]) (by linarith [hx₀.2, Real.two_le_pi])
  have hsin₁_nn : 0 ≤ Real.sin (x₁ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₁.1]) (by linarith [hx₁.2, Real.pi_pos])
  have hprod : 4 * Real.sin (x₀ / 2) * Real.sin (x₁ / 2) ≤ 1 / 32 := by nlinarith
  have hsq : (31 / 32 : ℝ) ^ 2 ≤ (Real.cos (x₀ / 2) + Real.cos (x₁ / 2)) ^ 2 := by nlinarith
  linarith

private lemma abs_cos_sub_cos_le_half_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    |Real.cos a - Real.cos b| ≤ b ^ 2 / 2 := by
  have hca : Real.cos a = 1 - 2 * Real.sin (a / 2) ^ 2 := by
    rw [show a = 2 * (a / 2) by ring, Real.cos_two_mul', Real.cos_sq']; ring
  have hcb : Real.cos b = 1 - 2 * Real.sin (b / 2) ^ 2 := by
    rw [show b = 2 * (b / 2) by ring, Real.cos_two_mul', Real.cos_sq']; ring
  have hsa : Real.sin (a / 2) ^ 2 ≤ (a / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (a / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (by linarith))) 2
  have hsb : Real.sin (b / 2) ^ 2 ≤ (b / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (b / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (by linarith))) 2
  have ha2 : 0 ≤ 2 * Real.sin (a / 2) ^ 2 := by positivity
  have hb2 : 0 ≤ 2 * Real.sin (b / 2) ^ 2 := by positivity
  rw [hca, hcb, abs_le]
  constructor <;> nlinarith

private lemma phiMinus_neg_at_small_roots {x₀ x₁' x₁'' : ℝ} (hx₀ : x₀ ∈ Ioo 0 (1 / 64 : ℝ))
    (hx1' : 0 < x₁') (hx1'm : x₁' < 2 * Real.pi - x₀) (hmx1'' : 2 * Real.pi - x₀ < x₁'')
    (hx1'' : x₁'' < 2 * Real.pi)
    (hpos1 : ∀ x₁ ∈ Ico 0 x₁', 0 < phiMinus x₀ x₁)
    (hpos2 : ∀ x₁ ∈ Ioc x₁'' (2 * Real.pi), 0 < phiMinus x₀ x₁) :
    (1 / 2 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤ 2 * Real.pi - x₁' ∧
      2 * Real.pi - x₁'' ≤ x₀ ^ (3 : ℕ) := by
  have hx₀_lt_pi : x₀ < Real.pi := hx₀.2.trans (by linarith [Real.two_le_pi])
  have hx₀_23 : x₀ ^ (2 / 3 : ℝ) ≤ 1 / 16 := by
    have h1 := Real.rpow_le_rpow hx₀.1.le hx₀.2.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h64 : ((1 / 64 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (1 / 64) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) (2 / 3 : ℝ)]
  have hx₀_13 : x₀ ^ (1 / 3 : ℝ) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow hx₀.1.le hx₀.2.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h64 : ((1 / 64 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 1 / 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) (1 / 3 : ℝ)]
  have hx₀_lt_y : x₀ < (1 / 2 : ℝ) * x₀ ^ (1 / 3 : ℝ) := by
    have h4x : 4 * x₀ ≤ x₀ ^ (1 / 3 : ℝ) := by
      calc 4 * x₀ = 4 * (x₀ ^ (2 / 3 : ℝ) * x₀ ^ (1 / 3 : ℝ)) := by
            rw [← Real.rpow_add hx₀.1]; norm_num
        _ ≤ 4 * ((1 / 16 : ℝ) * x₀ ^ (1 / 3 : ℝ)) := by
            gcongr; exact Real.rpow_nonneg hx₀.1.le _
        _ ≤ x₀ ^ (1 / 3 : ℝ) := by linarith [Real.rpow_pos_of_pos hx₀.1 (1 / 3 : ℝ)]
    linarith [hx₀.1]
  have hhs : ∀ {w : ℝ}, 0 ≤ w → w ≤ Real.pi → w / Real.pi ≤ Real.sin (w / 2) := fun {w} hw1 hw2 ↦ by
    have h := Real.mul_le_sin (x := w / 2) (by linarith) (by linarith)
    rwa [show 2 / Real.pi * (w / 2) = w / Real.pi by field_simp [Real.pi_pos.ne']] at h
  have hpi2 : (1 / 8 : ℝ) < 2 / Real.pi ^ 2 := by
    have : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    rw [lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith
  have hleft : (1 / 2 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤ 2 * Real.pi - x₁' := by
    set y := (1 / 2 : ℝ) * x₀ ^ (1 / 3 : ℝ)
    have hy_pos : 0 < y := mul_pos (by norm_num) (Real.rpow_pos_of_pos hx₀.1 _)
    have hy_lt_pi : y < Real.pi := by
      have : y ≤ 1 / 8 := by dsimp [y]; linarith
      exact this.trans_lt (by linarith [Real.two_le_pi])
    have hphi_neg : phiMinus x₀ (2 * Real.pi - y) < 0 := by
      rw [phiMinus_def, show (2 * Real.pi - y) / 2 = Real.pi - y / 2 by ring, Real.cos_pi_sub,
        Real.sin_pi_sub, ← sub_eq_add_neg]
      have hdiff := abs_cos_sub_cos_le_half_sq (by linarith [hx₀.1]) (by linarith)
        (by linarith : x₀ / 2 ≤ y / 2)
      have hp4 : (x₀ ^ (1 / 3 : ℝ)) ^ (4 : ℕ) = x₀ ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.1.le]; norm_num
      have hsq_le : (Real.cos (x₀ / 2) - Real.cos (y / 2)) ^ 2 ≤
          (1 / 1024 : ℝ) * x₀ ^ (4 / 3 : ℝ) := by
        have h1 : (Real.cos (x₀ / 2) - Real.cos (y / 2)) ^ 2 ≤ ((y / 2) ^ 2 / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        calc (Real.cos (x₀ / 2) - Real.cos (y / 2)) ^ 2 ≤ ((y / 2) ^ 2 / 2) ^ 2 := h1
          _ = (1 / 1024 : ℝ) * (x₀ ^ (1 / 3 : ℝ)) ^ (4 : ℕ) := by dsimp [y]; ring
          _ = (1 / 1024 : ℝ) * x₀ ^ (4 / 3 : ℝ) := by rw [hp4]
      have hs0 := hhs hx₀.1.le hx₀_lt_pi.le; have hsy := hhs hy_pos.le hy_lt_pi.le
      have h43 : x₀ * x₀ ^ (1 / 3 : ℝ) = x₀ ^ (4 / 3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one x₀]; rw [← Real.rpow_add hx₀.1]; norm_num
      have h1 : (2 / Real.pi ^ 2) * x₀ ^ (4 / 3 : ℝ) ≤
          4 * Real.sin (x₀ / 2) * Real.sin (y / 2) := by
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hs0 zero_le_four) hsy
          (div_nonneg hy_pos.le Real.pi_pos.le) (mul_nonneg zero_le_four
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₀.1]) (by linarith)))
        refine le_trans (le_of_eq ?_) hm
        dsimp [y]; rw [← h43]; ring
      have h2 : (1 / 8 : ℝ) * x₀ ^ (4 / 3 : ℝ) < (2 / Real.pi ^ 2) * x₀ ^ (4 / 3 : ℝ) :=
        mul_lt_mul_of_pos_right hpi2 (Real.rpow_pos_of_pos hx₀.1 _)
      linarith [Real.rpow_pos_of_pos hx₀.1 (4 / 3 : ℝ)]
    by_contra hlt; push Not at hlt
    linarith [hpos1 (2 * Real.pi - y) ⟨by linarith [Real.pi_pos], by linarith⟩]
  have hright : 2 * Real.pi - x₁'' ≤ x₀ ^ (3 : ℕ) := by
    set z := x₀ ^ (3 : ℕ)
    have hz_pos : 0 < z := pow_pos hx₀.1 3
    have hz_lt_pi : z < Real.pi :=
      (by dsimp [z]; nlinarith [sq_nonneg x₀, hx₀.1, hx₀.2] : z < x₀).trans hx₀_lt_pi
    have hphi_neg : phiMinus x₀ (2 * Real.pi - z) < 0 := by
      rw [phiMinus_def, show (2 * Real.pi - z) / 2 = Real.pi - z / 2 by ring, Real.cos_pi_sub,
        Real.sin_pi_sub, ← sub_eq_add_neg]
      have hdiff := abs_cos_sub_cos_le_half_sq (by linarith) (by linarith [hx₀.1])
        (by dsimp [z]; nlinarith [sq_nonneg x₀, hx₀.1, hx₀.2] : z / 2 ≤ x₀ / 2)
      have hsq_le : (Real.cos (x₀ / 2) - Real.cos (z / 2)) ^ 2 ≤ (1 / 64 : ℝ) * x₀ ^ (4 : ℕ) := by
        have h1 : (Real.cos (z / 2) - Real.cos (x₀ / 2)) ^ 2 ≤ ((x₀ / 2) ^ 2 / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        calc (Real.cos (x₀ / 2) - Real.cos (z / 2)) ^ 2
            = (Real.cos (z / 2) - Real.cos (x₀ / 2)) ^ 2 := by ring
          _ ≤ ((x₀ / 2) ^ 2 / 2) ^ 2 := h1
          _ = (1 / 64 : ℝ) * x₀ ^ (4 : ℕ) := by ring
      have hs0 := hhs hx₀.1.le hx₀_lt_pi.le; have hsz := hhs hz_pos.le hz_lt_pi.le
      have h1 : (4 / Real.pi ^ 2) * x₀ ^ (4 : ℕ) ≤ 4 * Real.sin (x₀ / 2) * Real.sin (z / 2) := by
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hs0 zero_le_four) hsz
          (div_nonneg hz_pos.le Real.pi_pos.le) (mul_nonneg zero_le_four
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₀.1]) (by linarith)))
        refine le_trans (le_of_eq ?_) hm
        dsimp [z]; ring
      have h2 : (1 / 4 : ℝ) * x₀ ^ (4 : ℕ) < (4 / Real.pi ^ 2) * x₀ ^ (4 : ℕ) :=
        mul_lt_mul_of_pos_right (by
          have h4 : 4 / Real.pi ^ 2 = 2 * (2 / Real.pi ^ 2) := by ring
          linarith [hpi2]) (pow_pos hx₀.1 4)
      linarith [pow_pos hx₀.1 4]
    by_contra hlt; push Not at hlt
    linarith [hpos2 (2 * Real.pi - z) ⟨by linarith, by linarith⟩]
  exact ⟨hleft, hright⟩

private lemma fputWeightedK1Kernel_rpow_Ioc_pi {β γ p : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₀ ∈ Ioc (0 : ℝ) Real.pi,
      ∫⁻ x₁ in Ioo 0 (2 * Real.pi),
          ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume ≤
        ENNReal.ofReal (C * fputDispersion (x₀ : T) ^ (p / 6)) := by
  have hpos := hpos_of_nonneg_pos hβ hγ
  obtain ⟨Ci, hCi, hCi_bd⟩ := exists_fputInvSqrtFreq_bound hpos
  have hp_pos : 0 < p := by linarith
  let K : ℝ := Ci ^ 2 * (8 / γ ^ 2)
  have hK : 0 < K := by positivity
  let I : ℝ := (2 * Real.pi) ^ (1 - p / 2) / (1 - p / 2)
  have h1p : 0 < 1 - p / 2 := by linarith
  have hI : 0 < I := div_pos (Real.rpow_pos_of_pos Real.two_pi_pos _) h1p
  let c0 : ℝ := Real.sin (1 / 128 : ℝ)
  have hc0 : 0 < c0 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  let C_sm_1 : ℝ := (K * Real.sqrt 2) ^ p * Real.pi
  let C_sm_2 : ℝ := (K * (2 * Real.pi) ^ (5 / 6 : ℝ) / Real.sqrt 2) ^ p * I
  let C_sm_3 : ℝ := (K * (Real.pi ^ 3 / 2) ^ (7 / 6 : ℝ) / Real.sqrt 2) ^ p * I
  let C_lg : ℝ := (K / Real.sqrt (2 * c0)) ^ p * (2 * I) * c0 ^ (-(p / 6))
  let C : ℝ := C_sm_1 + C_sm_2 + C_sm_3 + C_lg
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_mem : x₀ ∈ Ioo 0 (2 * Real.pi) := ⟨hx₀.1, hx₀.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hx₀_ne : (x₀ : T) ≠ 0 := by
    rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₀_mem.1.le, hx₀_mem.2⟩]; exact hx₀_mem.1
  set ω₀ := fputDispersion (x₀ : T)
  have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff (x₀ : T)).2 hx₀_ne
  have hω₀_le : ω₀ ≤ 1 := fputDispersion_le_one _
  have hω₀_sin : ω₀ = Real.sin (x₀ / 2) := fputDispersion_coe_Ioo hx₀_mem
  obtain ⟨x₁', x₁'', hx1', hx1'm, hmx1'', hx1'', _, _, hlb1, hpos1, hneg, hpos2, hlb2⟩ :=
    phiMinus_roots_and_lower_bound hx₀_mem
  have hK1_le1 : ∀ x₁ ∈ Ioo 0 (2 * Real.pi),
      fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ≤
        K * ω₀ ^ (1 / 6 : ℝ) * fputDispersion (x₁ : T) ^ (1 / 6 : ℝ) /
          Real.sqrt (phiMinus x₀ x₁) := fun x₁ hx₁ ↦ by
    by_cases hF : 0 < phiMinus x₀ x₁
    · have hF_eq : fputDenominatorMinus (x₀ : T) (x₁ : T) = phiMinus x₀ x₁ :=
        fputDenominatorMinus_eq_phiMinus ⟨hx₀_mem.1.le, hx₀_mem.2⟩ ⟨hx₁.1.le, hx₁.2⟩
      have hx₁_ne : (x₁ : T) ≠ 0 := by
        rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₁.1.le, hx₁.2⟩]; exact hx₁.1
      have hω₁ : 0 < fputDispersion (x₁ : T) := (fputDispersion_pos_iff _).2 hx₁_ne
      have hsym := ((fputK1SymKernel_bounds hβ hγ (x₀ : T) (x₁ : T)).1
        ⟨hF_eq ▸ hF, hx₀_ne, hx₁_ne⟩).1
      rw [hF_eq] at hsym
      rw [fputWeightedK1Kernel_def]
      calc fputInvSqrtFreq β γ (x₀ : T) * fputK1SymKernel β γ (x₀ : T) (x₁ : T) *
            fputInvSqrtFreq β γ (x₁ : T)
          ≤ (Ci * ω₀ ^ (-(5 / 6 : ℝ))) *
              ((2 / γ ^ 2) * (ω₀ * fputDispersion (x₁ : T)) / Real.sqrt (phiMinus x₀ x₁)) *
              (Ci * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ))) := by
            refine mul_le_mul (mul_le_mul (hCi_bd _) hsym (fputK1SymKernel_nonneg hβ hγ _ _)
              (by positivity)) (hCi_bd _) (fputInvSqrtFreq_nonneg _ _ _) (by positivity)
        _ ≤ (Ci * ω₀ ^ (-(5 / 6 : ℝ))) *
              ((8 / γ ^ 2) * (ω₀ * fputDispersion (x₁ : T)) / Real.sqrt (phiMinus x₀ x₁)) *
              (Ci * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ))) := by gcongr; norm_num
        _ = K * (ω₀ ^ (-(5 / 6 : ℝ)) * ω₀) *
              (fputDispersion (x₁ : T) * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ))) /
              Real.sqrt (phiMinus x₀ x₁) := by dsimp [K]; ring
        _ = K * ω₀ ^ (1 / 6 : ℝ) * fputDispersion (x₁ : T) ^ (1 / 6 : ℝ) /
              Real.sqrt (phiMinus x₀ x₁) := by
            have h0 : ω₀ ^ (-(5 / 6 : ℝ)) * ω₀ = ω₀ ^ (1 / 6 : ℝ) := by
              nth_rw 2 [← Real.rpow_one ω₀]; rw [← Real.rpow_add hω₀]; norm_num
            have h1 : fputDispersion (x₁ : T) * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ)) =
                fputDispersion (x₁ : T) ^ (1 / 6 : ℝ) := by
              nth_rw 1 [← Real.rpow_one (fputDispersion (x₁ : T))]
              rw [← Real.rpow_add hω₁]; norm_num
            rw [h0, h1]
    · have hF_eq : fputDenominatorMinus (x₀ : T) (x₁ : T) = phiMinus x₀ x₁ :=
        fputDenominatorMinus_eq_phiMinus ⟨hx₀_mem.1.le, hx₀_mem.2⟩ ⟨hx₁.1.le, hx₁.2⟩
      have hnot : ¬ (0 < fputDenominatorMinus (x₀ : T) (x₁ : T) ∧ (x₀ : T) ≠ 0 ∧
          (x₁ : T) ≠ 0) := fun h ↦ hF (hF_eq ▸ h.1)
      rw [fputWeightedK1Kernel_def, (fputK1SymKernel_bounds hβ hγ (x₀ : T) (x₁ : T)).2 hnot,
        mul_zero, zero_mul]
      exact div_nonneg (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hω₀.le _))
        (Real.rpow_nonneg (fputDispersion_nonneg _) _)) (Real.sqrt_nonneg _)
  have hK1_le2 : ∀ x₁ ∈ Ioo 0 (2 * Real.pi), 0 < phiMinus x₀ x₁ →
      fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ≤
        K * ω₀ ^ (7 / 6 : ℝ) * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ)) /
          Real.sqrt (phiMinus x₀ x₁) := fun x₁ hx₁ hF ↦ by
    have hF_eq : fputDenominatorMinus (x₀ : T) (x₁ : T) = phiMinus x₀ x₁ :=
      fputDenominatorMinus_eq_phiMinus ⟨hx₀_mem.1.le, hx₀_mem.2⟩ ⟨hx₁.1.le, hx₁.2⟩
    have hx₁_ne : (x₁ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₁.1.le, hx₁.2⟩]; exact hx₁.1
    have hsym := ((fputK1SymKernel_bounds hβ hγ (x₀ : T) (x₁ : T)).1
      ⟨hF_eq ▸ hF, hx₀_ne, hx₁_ne⟩).2.1
    rw [hF_eq] at hsym
    rw [fputWeightedK1Kernel_def]
    calc fputInvSqrtFreq β γ (x₀ : T) * fputK1SymKernel β γ (x₀ : T) (x₁ : T) *
          fputInvSqrtFreq β γ (x₁ : T)
        ≤ (Ci * ω₀ ^ (-(5 / 6 : ℝ))) *
            ((8 / γ ^ 2) * ω₀ ^ 2 / Real.sqrt (phiMinus x₀ x₁)) *
            (Ci * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ))) := by
          refine mul_le_mul (mul_le_mul (hCi_bd _) hsym (fputK1SymKernel_nonneg hβ hγ _ _)
            (by positivity)) (hCi_bd _) (fputInvSqrtFreq_nonneg _ _ _) (by positivity)
      _ = K * (ω₀ ^ (-(5 / 6 : ℝ)) * ω₀ ^ (2 : ℝ)) *
            fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ)) / Real.sqrt (phiMinus x₀ x₁) := by
          dsimp [K]; rw [Real.rpow_two]; ring
      _ = K * ω₀ ^ (7 / 6 : ℝ) * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ)) /
            Real.sqrt (phiMinus x₀ x₁) := by rw [← Real.rpow_add hω₀]; norm_num
  have hK1_le3 : ∀ x₁ ∈ Ioo 0 (2 * Real.pi), 0 < phiMinus x₀ x₁ →
      fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ≤
        K * ω₀ ^ (-(5 / 6 : ℝ)) * fputDispersion (x₁ : T) ^ (7 / 6 : ℝ) /
          Real.sqrt (phiMinus x₀ x₁) := fun x₁ hx₁ hF ↦ by
    have hF_eq : fputDenominatorMinus (x₀ : T) (x₁ : T) = phiMinus x₀ x₁ :=
      fputDenominatorMinus_eq_phiMinus ⟨hx₀_mem.1.le, hx₀_mem.2⟩ ⟨hx₁.1.le, hx₁.2⟩
    have hx₁_ne : (x₁ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₁.1.le, hx₁.2⟩]; exact hx₁.1
    have hω₁ : 0 < fputDispersion (x₁ : T) := (fputDispersion_pos_iff _).2 hx₁_ne
    have hsym := ((fputK1SymKernel_bounds hβ hγ (x₀ : T) (x₁ : T)).1
      ⟨hF_eq ▸ hF, hx₀_ne, hx₁_ne⟩).2.2
    rw [hF_eq] at hsym
    rw [fputWeightedK1Kernel_def]
    calc fputInvSqrtFreq β γ (x₀ : T) * fputK1SymKernel β γ (x₀ : T) (x₁ : T) *
          fputInvSqrtFreq β γ (x₁ : T)
        ≤ (Ci * ω₀ ^ (-(5 / 6 : ℝ))) *
            ((8 / γ ^ 2) * fputDispersion (x₁ : T) ^ 2 / Real.sqrt (phiMinus x₀ x₁)) *
            (Ci * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ))) := by
          refine mul_le_mul (mul_le_mul (hCi_bd _) hsym (fputK1SymKernel_nonneg hβ hγ _ _)
            (by positivity)) (hCi_bd _) (fputInvSqrtFreq_nonneg _ _ _) (by positivity)
      _ = K * ω₀ ^ (-(5 / 6 : ℝ)) *
            (fputDispersion (x₁ : T) ^ (2 : ℝ) * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ))) /
            Real.sqrt (phiMinus x₀ x₁) := by dsimp [K]; rw [Real.rpow_two]; ring
      _ = K * ω₀ ^ (-(5 / 6 : ℝ)) * fputDispersion (x₁ : T) ^ (7 / 6 : ℝ) /
            Real.sqrt (phiMinus x₀ x₁) := by rw [← Real.rpow_add hω₁]; norm_num
  have hmid_zero : ∫⁻ x₁ in Ioo x₁' x₁'',
      ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume = 0 := by
    calc _ = ∫⁻ _ in Ioo x₁' x₁'', (0 : ℝ≥0∞) ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun x₁ hx₁ ↦ ?_
          have hx₁_mem : x₁ ∈ Ioo 0 (2 * Real.pi) := ⟨hx1'.trans hx₁.1, hx₁.2.trans hx1''⟩
          have hF_eq : fputDenominatorMinus (x₀ : T) (x₁ : T) = phiMinus x₀ x₁ :=
            fputDenominatorMinus_eq_phiMinus ⟨hx₀_mem.1.le, hx₀_mem.2⟩ ⟨hx₁_mem.1.le, hx₁_mem.2⟩
          have hnot : ¬ (0 < fputDenominatorMinus (x₀ : T) (x₁ : T) ∧ (x₀ : T) ≠ 0 ∧
              (x₁ : T) ≠ 0) := fun h ↦ by linarith [hF_eq ▸ h.1, hneg x₁ hx₁]
          rw [fputWeightedK1Kernel_def, (fputK1SymKernel_bounds hβ hγ (x₀ : T) (x₁ : T)).2 hnot,
            mul_zero, zero_mul, Real.zero_rpow hp_pos.ne', ENNReal.ofReal_zero]
      _ = 0 := by simp
  have hlin_int_left : ∀ (a M : ℝ), 0 ≤ a → a ≤ x₁' → 0 ≤ M →
      (∀ x₁ ∈ Ioo a x₁',
        fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ≤ M * (x₁' - x₁) ^ (-(1 / 2 : ℝ))) →
      ∫⁻ x₁ in Ioo a x₁',
          ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume ≤
        ENNReal.ofReal (M ^ p * I) := fun a M ha hax hM hpt ↦ by
    have hcov : ∫⁻ x₁ in Ioo a x₁', ENNReal.ofReal ((x₁' - x₁) ^ (-(p / 2))) ∂volume ≤
        ENNReal.ofReal I := by
      have hsub' : ∫⁻ x₁ in Ioo a x₁', ENNReal.ofReal ((x₁' - x₁) ^ (-(p / 2))) ∂volume =
          ∫⁻ u in Ioo 0 (x₁' - a), ENNReal.ofReal (u ^ (-(p / 2))) ∂volume := by
        calc ∫⁻ x₁ in Ioo a x₁', ENNReal.ofReal ((x₁' - x₁) ^ (-(p / 2))) ∂volume
            = ∫⁻ u in Ioo (x₁' - x₁') (x₁' - a), ENNReal.ofReal (u ^ (-(p / 2))) ∂volume :=
              setLIntegral_const_sub_Ioo x₁' a x₁' (fun y ↦ ENNReal.ofReal (y ^ (-(p / 2))))
          _ = ∫⁻ u in Ioo 0 (x₁' - a), ENNReal.ofReal (u ^ (-(p / 2))) ∂volume := by rw [sub_self]
      rw [hsub', setLIntegral_Ioo_inv_sqrt_pow (by linarith) hp2]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by linarith))
      exact Real.rpow_le_rpow (by linarith) (by linarith [hx1'm, hx₀.1]) (by linarith)
    calc ∫⁻ x₁ in Ioo a x₁',
          ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume
        ≤ ∫⁻ x₁ in Ioo a x₁',
            ENNReal.ofReal (M ^ p) * ENNReal.ofReal ((x₁' - x₁) ^ (-(p / 2))) ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun x₁ hx₁ ↦ ?_)
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM p)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow := Real.rpow_le_rpow (fputWeightedK1Kernel_nonneg hβ hγ _ _)
            (hpt x₁ hx₁) hp_pos.le
          rw [Real.mul_rpow hM (Real.rpow_nonneg (sub_pos.2 hx₁.2).le _),
            ← Real.rpow_mul (sub_pos.2 hx₁.2).le, show -(1 / 2 : ℝ) * p = -(p / 2) by ring] at hpow
          exact hpow
      _ = ENNReal.ofReal (M ^ p) *
            ∫⁻ x₁ in Ioo a x₁', ENNReal.ofReal ((x₁' - x₁) ^ (-(p / 2))) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M ^ p) * ENNReal.ofReal I := mul_le_mul_of_nonneg_left hcov zero_le
      _ = ENNReal.ofReal (M ^ p * I) := (ENNReal.ofReal_mul (Real.rpow_nonneg hM p)).symm
  have hlin_int_right : ∀ M : ℝ, 0 ≤ M →
      (∀ x₁ ∈ Ioo x₁'' (2 * Real.pi),
        fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ≤ M * (x₁ - x₁'') ^ (-(1 / 2 : ℝ))) →
      ∫⁻ x₁ in Ioo x₁'' (2 * Real.pi),
          ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume ≤
        ENNReal.ofReal (M ^ p * I) := fun M hM hpt ↦ by
    have hcov : ∫⁻ x₁ in Ioo x₁'' (2 * Real.pi),
          ENNReal.ofReal ((x₁ - x₁'') ^ (-(p / 2))) ∂volume ≤ ENNReal.ofReal I := by
      have hsub' : ∫⁻ x₁ in Ioo x₁'' (2 * Real.pi),
            ENNReal.ofReal ((x₁ - x₁'') ^ (-(p / 2))) ∂volume =
          ∫⁻ u in Ioo 0 (2 * Real.pi - x₁''), ENNReal.ofReal (u ^ (-(p / 2))) ∂volume := by
        have h2 := setLIntegral_add_left_Ioo x₁'' 0 (2 * Real.pi - x₁'')
          (fun y ↦ ENNReal.ofReal ((y - x₁'') ^ (-(p / 2))))
        rw [add_zero, add_sub_cancel] at h2
        calc ∫⁻ x₁ in Ioo x₁'' (2 * Real.pi),
              ENNReal.ofReal ((x₁ - x₁'') ^ (-(p / 2))) ∂volume
            = ∫⁻ u in Ioo 0 (2 * Real.pi - x₁''),
                ENNReal.ofReal (((x₁'' + u) - x₁'') ^ (-(p / 2))) ∂volume := h2.symm
          _ = ∫⁻ u in Ioo 0 (2 * Real.pi - x₁''), ENNReal.ofReal (u ^ (-(p / 2))) ∂volume :=
              setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by rw [add_sub_cancel_left]
      rw [hsub', setLIntegral_Ioo_inv_sqrt_pow (by linarith) hp2]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by linarith))
      exact Real.rpow_le_rpow (by linarith) (by linarith [hx1', hx1'm, hmx1'']) (by linarith)
    calc ∫⁻ x₁ in Ioo x₁'' (2 * Real.pi),
          ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume
        ≤ ∫⁻ x₁ in Ioo x₁'' (2 * Real.pi),
            ENNReal.ofReal (M ^ p) * ENNReal.ofReal ((x₁ - x₁'') ^ (-(p / 2))) ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun x₁ hx₁ ↦ ?_)
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM p)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow := Real.rpow_le_rpow (fputWeightedK1Kernel_nonneg hβ hγ _ _)
            (hpt x₁ hx₁) hp_pos.le
          rw [Real.mul_rpow hM (Real.rpow_nonneg (sub_pos.2 hx₁.1).le _),
            ← Real.rpow_mul (sub_pos.2 hx₁.1).le, show -(1 / 2 : ℝ) * p = -(p / 2) by ring] at hpow
          exact hpow
      _ = ENNReal.ofReal (M ^ p) *
            ∫⁻ x₁ in Ioo x₁'' (2 * Real.pi), ENNReal.ofReal ((x₁ - x₁'') ^ (-(p / 2))) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M ^ p) * ENNReal.ofReal I := mul_le_mul_of_nonneg_left hcov zero_le
      _ = ENNReal.ofReal (M ^ p * I) := (ENNReal.ofReal_mul (Real.rpow_nonneg hM p)).symm
  by_cases hsm : x₀ < 1 / 64
  · obtain ⟨hroot1, hroot2⟩ := phiMinus_neg_at_small_roots ⟨hx₀.1, hsm⟩ hx1' hx1'm hmx1'' hx1''
      hpos1 hpos2
    have hsplit : Ioo 0 (2 * Real.pi) ⊆
        (Ioo 0 Real.pi ∪ Ioo Real.pi x₁' ∪ Ioo x₁' x₁'' ∪ Ioo x₁'' (2 * Real.pi)) ∪
          ({Real.pi} ∪ {x₁'} ∪ {x₁''}) := fun x₁ hx₁ ↦ by
      rcases lt_trichotomy x₁ Real.pi with h1 | rfl | h1
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx₁.1, h1⟩)))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · rcases lt_trichotomy x₁ x₁' with h2 | rfl | h2
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · rcases lt_trichotomy x₁ x₁'' with h3 | rfl | h3
          · exact Or.inl (Or.inl (Or.inr ⟨h2, h3⟩))
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr ⟨h3, hx₁.2⟩)
    have hp_null : ∫⁻ x₁ in ({Real.pi} ∪ {x₁'} ∪ {x₁''} : Set ℝ),
        ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume = 0 := by
      rw [Measure.restrict_eq_zero.mpr (measure_union_null (measure_union_null (by simp) (by simp))
        (by simp)), lintegral_zero_measure]
    have h1 : ∫⁻ x₁ in Ioo 0 Real.pi,
        ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume ≤
        ENNReal.ofReal (C_sm_1 * ω₀ ^ (p / 6)) := by
      have hpt : ∀ x₁ ∈ Ioo 0 Real.pi,
          fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ≤ K * Real.sqrt 2 * ω₀ ^ (1 / 6 : ℝ) := by
        intro x₁ hx₁
        have hx₁_mem : x₁ ∈ Ioo 0 (2 * Real.pi) := ⟨hx₁.1, hx₁.2.trans (by linarith [Real.pi_pos])⟩
        have hphi := phiMinus_ge_half_Ioc_pi ⟨hx₀.1, hsm⟩ ⟨hx₁.1, hx₁.2.le⟩
        have h1 := hK1_le1 x₁ hx₁_mem
        have hω₁_pow : fputDispersion (x₁ : T) ^ (1 / 6 : ℝ) ≤ 1 :=
          Real.rpow_le_one (fputDispersion_nonneg _) (fputDispersion_le_one _) (by norm_num)
        have hrt : 1 / Real.sqrt 2 ≤ Real.sqrt (phiMinus x₀ x₁) := by
          rw [one_div, ← Real.sqrt_inv]; exact Real.sqrt_le_sqrt (by linarith)
        calc fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T)
            ≤ K * ω₀ ^ (1 / 6 : ℝ) * fputDispersion (x₁ : T) ^ (1 / 6 : ℝ) /
                Real.sqrt (phiMinus x₀ x₁) := h1
          _ ≤ K * ω₀ ^ (1 / 6 : ℝ) * 1 / (1 / Real.sqrt 2) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hω₁_pow (by positivity)) (by positivity) hrt
          _ = K * Real.sqrt 2 * ω₀ ^ (1 / 6 : ℝ) := by
              rw [div_div_eq_mul_div, mul_one, div_one]; ring
      calc _ ≤ ∫⁻ _ in Ioo 0 Real.pi,
              ENNReal.ofReal ((K * Real.sqrt 2) ^ p * ω₀ ^ (p / 6)) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun x₁ hx₁ ↦ ?_)
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow := Real.rpow_le_rpow (fputWeightedK1Kernel_nonneg hβ hγ _ _)
              (hpt x₁ hx₁) hp_pos.le
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hω₀.le _),
              ← Real.rpow_mul hω₀.le, show (1 / 6 : ℝ) * p = p / 6 by ring] at hpow
            exact hpow
        _ = ENNReal.ofReal (C_sm_1 * ω₀ ^ (p / 6)) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
              ← ENNReal.ofReal_mul Real.pi_pos.le]
            congr 1; dsimp [C_sm_1]; ring
    have h2 : ∫⁻ x₁ in Ioo Real.pi x₁',
        ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume ≤
        ENNReal.ofReal (C_sm_2 * ω₀ ^ (p / 6)) := by
      by_cases hpi_lt : Real.pi < x₁'
      · refine (hlin_int_left Real.pi (K * (2 * Real.pi) ^ (5 / 6 : ℝ) / Real.sqrt 2 *
            ω₀ ^ (1 / 6 : ℝ)) Real.pi_pos.le hpi_lt.le (by positivity) fun x₁ hx₁ ↦ ?_).trans ?_
        · have hx₁_mem : x₁ ∈ Ioo 0 (2 * Real.pi) :=
            ⟨Real.pi_pos.trans hx₁.1, hx₁.2.trans (hx1'm.trans (by linarith [hx₀.1]))⟩
          have hphi_lb := hlb1 x₁ ⟨hx₁_mem.1.le, hx₁.2.le⟩
          have hphi_pos : 0 < phiMinus x₀ x₁ := hpos1 x₁ ⟨hx₁_mem.1.le, hx₁.2⟩
          have h2pi_x1_ge : (1 / 2 : ℝ) * ω₀ ^ (1 / 3 : ℝ) ≤ 2 * Real.pi - x₁ := by
            have hω₀_x0 : ω₀ ≤ x₀ := by
              rw [hω₀_sin]; exact (Real.sin_le (by linarith [hx₀.1])).trans (by linarith [hx₀.1])
            have hp13 : ω₀ ^ (1 / 3 : ℝ) ≤ x₀ ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow hω₀.le hω₀_x0 (by norm_num)
            have hx1_lt : x₁ < x₁' := hx₁.2
            linarith
          have hω₁_lb : ω₀ ^ (1 / 3 : ℝ) / (2 * Real.pi) ≤ fputDispersion (x₁ : T) := by
            rw [fputDispersion_coe_Ioo hx₁_mem, ← Real.sin_pi_sub,
              show Real.pi - x₁ / 2 = (2 * Real.pi - x₁) / 2 by ring]
            have hlin := Real.mul_le_sin (x := (2 * Real.pi - x₁) / 2)
              (by linarith [hx₁_mem.2]) (by linarith [hx₁.1])
            have hlb' : (2 * Real.pi - x₁) / Real.pi ≤ Real.sin ((2 * Real.pi - x₁) / 2) := by
              rwa [show 2 / Real.pi * ((2 * Real.pi - x₁) / 2) = (2 * Real.pi - x₁) / Real.pi by
                field_simp [Real.pi_pos.ne']] at hlin
            calc ω₀ ^ (1 / 3 : ℝ) / (2 * Real.pi)
                = ((1 / 2 : ℝ) * ω₀ ^ (1 / 3 : ℝ)) / Real.pi := by ring
              _ ≤ (2 * Real.pi - x₁) / Real.pi := div_le_div_of_nonneg_right h2pi_x1_ge
                  Real.pi_pos.le
              _ ≤ Real.sin ((2 * Real.pi - x₁) / 2) := hlb'
          have hω₁_pos : 0 < ω₀ ^ (1 / 3 : ℝ) / (2 * Real.pi) := by positivity
          have hω₁_pow : fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ)) ≤
              (2 * Real.pi) ^ (5 / 6 : ℝ) * ω₀ ^ (-(5 / 18 : ℝ)) := by
            have h1 := Real.rpow_le_rpow_of_nonpos hω₁_pos hω₁_lb (by norm_num : -(5 / 6 : ℝ) ≤ 0)
            rw [Real.div_rpow (Real.rpow_nonneg hω₀.le _) (by positivity),
              Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi), div_inv_eq_mul,
              ← Real.rpow_mul hω₀.le,
              show (1 / 3 : ℝ) * (-(5 / 6 : ℝ)) = -(5 / 18 : ℝ) by norm_num] at h1
            exact h1.trans_eq (mul_comm _ _)
          have hrt_lb : Real.sqrt (2 * ω₀) * (x₁' - x₁) ^ (1 / 2 : ℝ) ≤
              Real.sqrt (phiMinus x₀ x₁) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
            exact Real.sqrt_le_sqrt (hω₀_sin ▸ hphi_lb)
          have hω₀_pow : ω₀ ^ (7 / 18 : ℝ) ≤ ω₀ ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hω₀ hω₀_le (by norm_num)
          have hrt2 : Real.sqrt 2 ≠ 0 := by positivity
          have hw : ω₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hω₀ _).ne'
          calc fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T)
              ≤ K * ω₀ ^ (7 / 6 : ℝ) * fputDispersion (x₁ : T) ^ (-(5 / 6 : ℝ)) /
                  Real.sqrt (phiMinus x₀ x₁) := hK1_le2 x₁ hx₁_mem hphi_pos
            _ ≤ K * ω₀ ^ (7 / 6 : ℝ) * ((2 * Real.pi) ^ (5 / 6 : ℝ) * ω₀ ^ (-(5 / 18 : ℝ))) /
                  (Real.sqrt (2 * ω₀) * (x₁' - x₁) ^ (1 / 2 : ℝ)) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hω₁_pow (by positivity))
                  (mul_pos (Real.sqrt_pos.2 (by positivity))
                    (Real.rpow_pos_of_pos (sub_pos.2 hx₁.2) _)) hrt_lb
            _ = (K * (2 * Real.pi) ^ (5 / 6 : ℝ) / Real.sqrt 2) * ω₀ ^ (7 / 18 : ℝ) *
                  (x₁' - x₁) ^ (-(1 / 2 : ℝ)) := by
                have hpow : ω₀ ^ (7 / 6 : ℝ) * ω₀ ^ (-(5 / 18 : ℝ)) =
                    ω₀ ^ (7 / 18 : ℝ) * ω₀ ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_add hω₀, ← Real.rpow_add hω₀]; norm_num
                rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ω₀,
                  Real.rpow_neg (sub_pos.2 hx₁.2).le]
                calc K * ω₀ ^ (7 / 6 : ℝ) * ((2 * Real.pi) ^ (5 / 6 : ℝ) * ω₀ ^ (-(5 / 18 : ℝ))) /
                      (Real.sqrt 2 * ω₀ ^ (1 / 2 : ℝ) * (x₁' - x₁) ^ (1 / 2 : ℝ))
                    = K * (2 * Real.pi) ^ (5 / 6 : ℝ) *
                        (ω₀ ^ (7 / 6 : ℝ) * ω₀ ^ (-(5 / 18 : ℝ))) /
                        (Real.sqrt 2 * ω₀ ^ (1 / 2 : ℝ) * (x₁' - x₁) ^ (1 / 2 : ℝ)) := by ring
                  _ = K * (2 * Real.pi) ^ (5 / 6 : ℝ) * (ω₀ ^ (7 / 18 : ℝ) * ω₀ ^ (1 / 2 : ℝ)) /
                        (Real.sqrt 2 * ω₀ ^ (1 / 2 : ℝ) * (x₁' - x₁) ^ (1 / 2 : ℝ)) := by rw [hpow]
                  _ = _ := by field_simp [hrt2, hw]
            _ ≤ (K * (2 * Real.pi) ^ (5 / 6 : ℝ) / Real.sqrt 2 * ω₀ ^ (1 / 6 : ℝ)) *
                  (x₁' - x₁) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right (by gcongr) (Real.rpow_nonneg (sub_pos.2 hx₁.2).le _)
        · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hω₀.le _),
            ← Real.rpow_mul hω₀.le, show (1 / 6 : ℝ) * p = p / 6 by ring]
          dsimp [C_sm_2]; ring
      · rw [Ioo_eq_empty_of_le (not_lt.mp hpi_lt), Measure.restrict_empty, lintegral_zero_measure]
        exact bot_le
    have h3 : ∫⁻ x₁ in Ioo x₁'' (2 * Real.pi),
        ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume ≤
        ENNReal.ofReal (C_sm_3 * ω₀ ^ (p / 6)) := by
      refine (hlin_int_right (K * (Real.pi ^ 3 / 2) ^ (7 / 6 : ℝ) / Real.sqrt 2 *
          ω₀ ^ (1 / 6 : ℝ)) (by positivity) fun x₁ hx₁ ↦ ?_).trans ?_
      · have hx₁_mem : x₁ ∈ Ioo 0 (2 * Real.pi) :=
          ⟨((hx1'.trans hx1'm).trans hmx1'').trans hx₁.1, hx₁.2⟩
        have hphi_lb := hlb2 x₁ ⟨hx₁.1.le, hx₁.2.le⟩
        have hphi_pos : 0 < phiMinus x₀ x₁ := hpos2 x₁ ⟨hx₁.1, hx₁.2.le⟩
        have hx0_le : x₀ ≤ Real.pi * ω₀ := by
          have hlin := Real.mul_le_sin (x := x₀ / 2) (by linarith [hx₀.1])
            (by linarith [hsm, Real.two_le_pi])
          rw [show 2 / Real.pi * (x₀ / 2) = x₀ / Real.pi by field_simp [Real.pi_pos.ne'],
            ← hω₀_sin] at hlin
          simpa only [mul_div_cancel₀ _ Real.pi_pos.ne'] using
            mul_le_mul_of_nonneg_left hlin Real.pi_pos.le
        have hω₁_le : fputDispersion (x₁ : T) ≤ (Real.pi ^ 3 / 2) * ω₀ ^ (3 : ℕ) := by
          rw [fputDispersion_coe_Ioo hx₁_mem, ← Real.sin_pi_sub,
            show Real.pi - x₁ / 2 = (2 * Real.pi - x₁) / 2 by ring]
          have hs := Real.sin_le (by linarith [hx₁.2] : 0 ≤ (2 * Real.pi - x₁) / 2)
          have hdiff_lt : 2 * Real.pi - x₁ ≤ x₀ ^ (3 : ℕ) := by linarith [hx₁.1, hroot2]
          have hx0_3 : x₀ ^ (3 : ℕ) ≤ (Real.pi * ω₀) ^ (3 : ℕ) :=
            pow_le_pow_left₀ hx₀.1.le hx0_le 3
          calc Real.sin ((2 * Real.pi - x₁) / 2) ≤ (2 * Real.pi - x₁) / 2 := hs
            _ ≤ (Real.pi * ω₀) ^ (3 : ℕ) / 2 := by linarith
            _ = (Real.pi ^ 3 / 2) * ω₀ ^ (3 : ℕ) := by ring
        have hω₁_pow : fputDispersion (x₁ : T) ^ (7 / 6 : ℝ) ≤
            (Real.pi ^ 3 / 2) ^ (7 / 6 : ℝ) * ω₀ ^ (7 / 2 : ℝ) := by
          have h1 := Real.rpow_le_rpow (fputDispersion_nonneg _) hω₁_le
            (by norm_num : (0 : ℝ) ≤ 7 / 6)
          rwa [Real.mul_rpow (by positivity) (pow_nonneg hω₀.le 3), ← Real.rpow_natCast ω₀ 3,
            ← Real.rpow_mul hω₀.le, show ((3 : ℕ) : ℝ) * (7 / 6 : ℝ) = 7 / 2 by norm_num] at h1
        have hrt_lb : Real.sqrt (2 * ω₀) * (x₁ - x₁'') ^ (1 / 2 : ℝ) ≤
            Real.sqrt (phiMinus x₀ x₁) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (hω₀_sin ▸ hphi_lb)
        have hω₀_pow : ω₀ ^ (13 / 6 : ℝ) ≤ ω₀ ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hω₀ hω₀_le (by norm_num)
        have hrt2 : Real.sqrt 2 ≠ 0 := by positivity
        have hw : ω₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hω₀ _).ne'
        calc fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T)
            ≤ K * ω₀ ^ (-(5 / 6 : ℝ)) * fputDispersion (x₁ : T) ^ (7 / 6 : ℝ) /
                Real.sqrt (phiMinus x₀ x₁) := hK1_le3 x₁ hx₁_mem hphi_pos
          _ ≤ K * ω₀ ^ (-(5 / 6 : ℝ)) *
                ((Real.pi ^ 3 / 2) ^ (7 / 6 : ℝ) * ω₀ ^ (7 / 2 : ℝ)) /
                (Real.sqrt (2 * ω₀) * (x₁ - x₁'') ^ (1 / 2 : ℝ)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hω₁_pow (by positivity))
                (mul_pos (Real.sqrt_pos.2 (by positivity))
                  (Real.rpow_pos_of_pos (sub_pos.2 hx₁.1) _)) hrt_lb
          _ = (K * (Real.pi ^ 3 / 2) ^ (7 / 6 : ℝ) / Real.sqrt 2) * ω₀ ^ (13 / 6 : ℝ) *
                (x₁ - x₁'') ^ (-(1 / 2 : ℝ)) := by
              have hpow : ω₀ ^ (-(5 / 6 : ℝ)) * ω₀ ^ (7 / 2 : ℝ) =
                  ω₀ ^ (13 / 6 : ℝ) * ω₀ ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hω₀, ← Real.rpow_add hω₀]; norm_num
              rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ω₀,
                Real.rpow_neg (sub_pos.2 hx₁.1).le]
              calc K * ω₀ ^ (-(5 / 6 : ℝ)) * ((Real.pi ^ 3 / 2) ^ (7 / 6 : ℝ) * ω₀ ^ (7 / 2 : ℝ)) /
                    (Real.sqrt 2 * ω₀ ^ (1 / 2 : ℝ) * (x₁ - x₁'') ^ (1 / 2 : ℝ))
                  = K * (Real.pi ^ 3 / 2) ^ (7 / 6 : ℝ) *
                      (ω₀ ^ (-(5 / 6 : ℝ)) * ω₀ ^ (7 / 2 : ℝ)) /
                      (Real.sqrt 2 * ω₀ ^ (1 / 2 : ℝ) * (x₁ - x₁'') ^ (1 / 2 : ℝ)) := by ring
                _ = K * (Real.pi ^ 3 / 2) ^ (7 / 6 : ℝ) * (ω₀ ^ (13 / 6 : ℝ) * ω₀ ^ (1 / 2 : ℝ)) /
                      (Real.sqrt 2 * ω₀ ^ (1 / 2 : ℝ) * (x₁ - x₁'') ^ (1 / 2 : ℝ)) := by rw [hpow]
                _ = _ := by field_simp [hrt2, hw]
          _ ≤ (K * (Real.pi ^ 3 / 2) ^ (7 / 6 : ℝ) / Real.sqrt 2 * ω₀ ^ (1 / 6 : ℝ)) *
                (x₁ - x₁'') ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by gcongr) (Real.rpow_nonneg (sub_pos.2 hx₁.1).le _)
      · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hω₀.le _),
          ← Real.rpow_mul hω₀.le, show (1 / 6 : ℝ) * p = p / 6 by ring]
        dsimp [C_sm_3]; ring
    refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [hp_null, add_zero]
    refine (lintegral_union_le _ _ _).trans ((add_le_add
      ((lintegral_union_le _ _ _).trans (add_le_add
        ((lintegral_union_le _ _ _).trans (add_le_add h1 h2))
        (le_of_eq hmid_zero))) h3).trans ?_)
    rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C_sm_1 * ω₀ ^ (p / 6) + C_sm_2 * ω₀ ^ (p / 6) + C_sm_3 * ω₀ ^ (p / 6)
        = (C_sm_1 + C_sm_2 + C_sm_3) * ω₀ ^ (p / 6) := by ring
      _ ≤ (C_sm_1 + C_sm_2 + C_sm_3 + C_lg) * ω₀ ^ (p / 6) :=
          mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C_lg by positivity])
            (Real.rpow_nonneg hω₀.le _)
  · push Not at hsm
    have hc0_le_ω₀ : c0 ≤ ω₀ := by
      rw [hω₀_sin]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
        ⟨by linarith [hx₀.1, Real.pi_pos], by linarith [hx₀.2]⟩ (by linarith)
    have hsplit : Ioo 0 (2 * Real.pi) ⊆
        (Ioo 0 x₁' ∪ Ioo x₁' x₁'' ∪ Ioo x₁'' (2 * Real.pi)) ∪ ({x₁'} ∪ {x₁''}) :=
      fun x₁ hx₁ ↦ by
        rcases lt_trichotomy x₁ x₁' with h1 | rfl | h1
        · exact Or.inl (Or.inl (Or.inl ⟨hx₁.1, h1⟩))
        · exact Or.inr (Or.inl rfl)
        · rcases lt_trichotomy x₁ x₁'' with h2 | rfl | h2
          · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr ⟨h2, hx₁.2⟩)
    have hp_null : ∫⁻ x₁ in ({x₁'} ∪ {x₁''} : Set ℝ),
        ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume = 0 := by
      rw [Measure.restrict_eq_zero.mpr (measure_union_null (by simp) (by simp)),
        lintegral_zero_measure]
    have h_bd_side : ∀ x₁ ∈ Ioo 0 (2 * Real.pi), ∀ d : ℝ, 0 < d → 2 * c0 * d ≤ phiMinus x₀ x₁ →
        fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ≤
          (K / Real.sqrt (2 * c0)) * d ^ (-(1 / 2 : ℝ)) := fun x₁ hx₁ d hd hphi ↦ by
      have hω₀_p : ω₀ ^ (1 / 6 : ℝ) ≤ 1 := Real.rpow_le_one hω₀.le hω₀_le (by norm_num)
      have hω₁_p : fputDispersion (x₁ : T) ^ (1 / 6 : ℝ) ≤ 1 :=
        Real.rpow_le_one (fputDispersion_nonneg _) (fputDispersion_le_one _) (by norm_num)
      have hrt : Real.sqrt (2 * c0) * d ^ (1 / 2 : ℝ) ≤ Real.sqrt (phiMinus x₀ x₁) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hphi
      calc fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T)
          ≤ K * ω₀ ^ (1 / 6 : ℝ) * fputDispersion (x₁ : T) ^ (1 / 6 : ℝ) /
              Real.sqrt (phiMinus x₀ x₁) := hK1_le1 x₁ hx₁
        _ ≤ K * 1 * 1 / (Real.sqrt (2 * c0) * d ^ (1 / 2 : ℝ)) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left hω₀_p hK.le) hω₁_p
                (Real.rpow_nonneg (fputDispersion_nonneg _) _) (mul_nonneg hK.le zero_le_one))
              (mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.rpow_pos_of_pos hd _)) hrt
        _ = (K / Real.sqrt (2 * c0)) * d ^ (-(1 / 2 : ℝ)) := by
            rw [mul_one, mul_one, Real.rpow_neg hd.le]; ring
    have hL : ∫⁻ x₁ in Ioo 0 x₁',
        ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume ≤
        ENNReal.ofReal ((K / Real.sqrt (2 * c0)) ^ p * I) :=
      hlin_int_left 0 (K / Real.sqrt (2 * c0)) le_rfl hx1'.le (by positivity) fun x₁ hx₁ ↦
        h_bd_side x₁ ⟨hx₁.1, hx₁.2.trans (hx1'm.trans (by linarith [hx₀.1]))⟩ (x₁' - x₁)
          (sub_pos.2 hx₁.2) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hω₀_sin ▸ hc0_le_ω₀) zero_le_two) (sub_pos.2 hx₁.2).le).trans
            (hlb1 x₁ ⟨hx₁.1.le, hx₁.2.le⟩))
    have hR : ∫⁻ x₁ in Ioo x₁'' (2 * Real.pi),
        ENNReal.ofReal (fputWeightedK1Kernel β γ (x₀ : T) (x₁ : T) ^ p) ∂volume ≤
        ENNReal.ofReal ((K / Real.sqrt (2 * c0)) ^ p * I) :=
      hlin_int_right (K / Real.sqrt (2 * c0)) (by positivity) fun x₁ hx₁ ↦
        h_bd_side x₁ ⟨((hx1'.trans hx1'm).trans hmx1'').trans hx₁.1, hx₁.2⟩ (x₁ - x₁'')
          (sub_pos.2 hx₁.1) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hω₀_sin ▸ hc0_le_ω₀) zero_le_two) (sub_pos.2 hx₁.1).le).trans
            (hlb2 x₁ ⟨hx₁.1.le, hx₁.2.le⟩))
    have h1_le : (1 : ℝ) ≤ c0 ^ (-(p / 6)) * ω₀ ^ (p / 6) := by
      have h1 : c0 ^ (p / 6) ≤ ω₀ ^ (p / 6) := Real.rpow_le_rpow hc0.le hc0_le_ω₀ (by positivity)
      rw [Real.rpow_neg hc0.le, ← div_eq_inv_mul, le_div_iff₀' (Real.rpow_pos_of_pos hc0 _)]
      simpa [one_mul] using h1
    refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [hp_null, add_zero]
    refine (lintegral_union_le _ _ _).trans ((add_le_add
      ((lintegral_union_le _ _ _).trans (add_le_add hL (le_of_eq hmid_zero))) hR).trans ?_)
    rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (K / Real.sqrt (2 * c0)) ^ p * I + (K / Real.sqrt (2 * c0)) ^ p * I
        = (K / Real.sqrt (2 * c0)) ^ p * (2 * I) * 1 := by ring
      _ ≤ (K / Real.sqrt (2 * c0)) ^ p * (2 * I) * (c0 ^ (-(p / 6)) * ω₀ ^ (p / 6)) := by
          gcongr
      _ = C_lg * ω₀ ^ (p / 6) := by dsimp [C_lg]; ring
      _ ≤ C * ω₀ ^ (p / 6) := by
          gcongr; dsimp [C]; linarith [show 0 ≤ C_sm_1 + C_sm_2 + C_sm_3 by positivity]

/-- Row $L^p$ bound $\int_{\mathbb{T}} \widetilde{K}_1(\xi_0, \xi_1)^p\,\mathrm{d}\xi_1 \le
C_p \omega(\xi_0)^{p/6}$ for all $p \in [1, 2)$. -/
theorem exists_lintegral_fputWeightedK1Kernel_rpow_le {β γ p : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ₀ : AddCircle (2 * Real.pi),
      ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ p) ∂brillouinMeasure ≤
        ENNReal.ofReal (C * fputDispersion ξ₀ ^ (p / 6)) := by
  obtain ⟨C, hC, hbd⟩ := fputWeightedK1Kernel_rpow_Ioc_pi hβ hγ hp1 hp2
  have hp_pos : 0 < p := by linarith
  refine ⟨C, hC, fun ξ₀ ↦ ?_⟩
  by_cases h₀ : ξ₀ = 0
  · subst h₀
    have h0 : (fun ξ₁ : T ↦ ENNReal.ofReal (fputWeightedK1Kernel β γ 0 ξ₁ ^ p)) = 0 := by
      ext ξ₁; simp [fputWeightedK1Kernel_def, hp_pos.ne']
    rw [h0, Pi.zero_def, lintegral_zero]; exact bot_le
  · set x₀ := toIcoTwoPi ξ₀
    have hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨(toIcoTwoPi_pos_iff ξ₀).2 h₀, toIcoTwoPi_lt_two_pi ξ₀⟩
    have hcoe : (x₀ : T) = ξ₀ := coe_toIcoTwoPi ξ₀
    rcases le_or_gt x₀ Real.pi with hle | hgt
    · rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
      have h1 := hbd x₀ ⟨hx₀.1, hle⟩
      simpa only [hcoe] using h1
    · have hy₀ : 2 * Real.pi - x₀ ∈ Ioc 0 Real.pi :=
        ⟨by linarith [hx₀.2], by linarith⟩
      have hneg_eq : ((2 * Real.pi - x₀ : ℝ) : T) = -ξ₀ := by
        rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub, hcoe]
      have hmp : ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ p) ∂μB =
          ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ (-ξ₀) ξ₁ ^ p) ∂μB := by
        have hm : Measurable
            (fun ξ₁ : T ↦ ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ p)) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_fputWeightedK1Kernel hβ hγ).comp
              (measurable_const.prodMk measurable_id)).pow_const p)
        calc _ = ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ (-ξ₁) ^ p) ∂μB :=
              (measurePreserving_neg_brillouin.lintegral_comp hm).symm
          _ = ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ (-ξ₀) ξ₁ ^ p) ∂μB := by
              refine lintegral_congr fun ξ₁ ↦ ?_
              rw [← fputWeightedK1Kernel_neg β γ (-ξ₀) ξ₁, neg_neg]
      rw [hmp, lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add, ← hneg_eq]
      have h1 := hbd (2 * Real.pi - x₀) hy₀
      simpa only [hneg_eq, fputDispersion_neg] using h1

/-- Uniform row $L^1$ bound $\int_{\mathbb{T}} \widetilde{K}_1(\xi_0, \xi_1)\,\mathrm{d}\xi_1 \le
C \omega(\xi_0)^{1/6}$ on $\mathbb{T}$. -/
theorem exists_integral_fputWeightedK1Kernel_le {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ₀ : AddCircle (2 * Real.pi),
      Integrable (fputWeightedK1Kernel β γ ξ₀) brillouinMeasure ∧
      ∫ ξ₁, fputWeightedK1Kernel β γ ξ₀ ξ₁ ∂brillouinMeasure ≤
        C * fputDispersion ξ₀ ^ (1 / 6 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_lintegral_fputWeightedK1Kernel_rpow_le hβ hγ (p := 1)
    le_rfl (by norm_num)
  refine ⟨C, hC, fun ξ₀ ↦ ?_⟩
  have hm : Measurable (fputWeightedK1Kernel β γ ξ₀) :=
    (measurable_fputWeightedK1Kernel hβ hγ).comp (measurable_const.prodMk measurable_id)
  have h1 := hbd ξ₀
  simp only [Real.rpow_one, one_div] at h1
  have hfin : ∫⁻ ξ₁, ‖fputWeightedK1Kernel β γ ξ₀ ξ₁‖ₑ ∂μB ≤
      ENNReal.ofReal (C * fputDispersion ξ₀ ^ (6 : ℝ)⁻¹) := by
    refine (lintegral_mono fun ξ₁ ↦ ?_).trans h1
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁)]
  have hi : Integrable (fputWeightedK1Kernel β γ ξ₀) μB :=
    ⟨hm.aestronglyMeasurable, hfin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC.le (Real.rpow_nonneg (fputDispersion_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fputWeightedK1Kernel_nonneg hβ hγ ξ₀)), one_div]
  exact h1

end WeightedK1Kernel

/-! ### 2. Operator $\widetilde{K}_1$, Compactness (Lemma 8.5), and Conjugation -/

section WeightedK1Operator

private def fputWeightedK1OpKernel (β γ : ℝ) : T → T → (ℝ →L[ℝ] ℝ) :=
  fun ξ₀ ξ₁ ↦ fputWeightedK1Kernel β γ ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ

private def fputWeightedK1SchurBound {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) : ℝ≥0 :=
  ⟨(exists_lintegral_fputWeightedK1Kernel_rpow_le hβ hγ (p := 1) le_rfl (by norm_num)).choose,
    (exists_lintegral_fputWeightedK1Kernel_rpow_le hβ hγ (p := 1) le_rfl
      (by norm_num)).choose_spec.1.le⟩

private lemma aestronglyMeasurable_fputWeightedK1OpKernel {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    AEStronglyMeasurable (Function.uncurry (fputWeightedK1OpKernel β γ)) (Measure.prod μB μB) :=
  (continuous_id.smul continuous_const).comp_aestronglyMeasurable
    (measurable_fputWeightedK1Kernel hβ hγ).aestronglyMeasurable

private lemma bound_fputWeightedK1OpKernel {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    (∀ᵐ ξ₀ ∂μB,
      ∫⁻ ξ₁, ‖fputWeightedK1OpKernel β γ ξ₀ ξ₁‖ₑ ∂μB ≤ fputWeightedK1SchurBound hβ hγ) ∧
    (∀ᵐ ξ₁ ∂μB,
      ∫⁻ ξ₀, ‖fputWeightedK1OpKernel β γ ξ₀ ξ₁‖ₑ ∂μB ≤ fputWeightedK1SchurBound hβ hγ) := by
  have hspec := (exists_lintegral_fputWeightedK1Kernel_rpow_le hβ hγ (p := 1) le_rfl
    (by norm_num)).choose_spec
  set C := (exists_lintegral_fputWeightedK1Kernel_rpow_le hβ hγ (p := 1) le_rfl
    (by norm_num)).choose
  have hrow : ∀ ξ₀, ∫⁻ ξ₁, ‖fputWeightedK1OpKernel β γ ξ₀ ξ₁‖ₑ ∂μB ≤
      fputWeightedK1SchurBound hβ hγ := fun ξ₀ ↦ by
    have h1 := hspec.2 ξ₀
    simp only [Real.rpow_one] at h1
    have hω_le : fputDispersion ξ₀ ^ (1 / 6 : ℝ) ≤ 1 :=
      Real.rpow_le_one (fputDispersion_nonneg _) (fputDispersion_le_one _) (by norm_num)
    have hle : ENNReal.ofReal (C * fputDispersion ξ₀ ^ (1 / 6 : ℝ)) ≤ ENNReal.ofReal C :=
      ENNReal.ofReal_le_ofReal (by nlinarith [hspec.1])
    calc ∫⁻ ξ₁, ‖fputWeightedK1OpKernel β γ ξ₀ ξ₁‖ₑ ∂μB
        ≤ ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ∂μB := by
          refine lintegral_mono fun ξ₁ ↦ ?_
          rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
          calc ‖fputWeightedK1OpKernel β γ ξ₀ ξ₁‖
              = ‖fputWeightedK1Kernel β γ ξ₀ ξ₁‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul _ _
            _ ≤ fputWeightedK1Kernel β γ ξ₀ ξ₁ * 1 := by
                rw [Real.norm_of_nonneg (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁)]
                exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
                  (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁)
            _ = fputWeightedK1Kernel β γ ξ₀ ξ₁ := mul_one _
      _ ≤ ENNReal.ofReal C := h1.trans hle
      _ = fputWeightedK1SchurBound hβ hγ := by
          change ENNReal.ofReal (fputWeightedK1SchurBound hβ hγ : ℝ) =
            (fputWeightedK1SchurBound hβ hγ : ℝ≥0∞)
          exact ENNReal.ofReal_coe_nnreal
  refine ⟨Eventually.of_forall hrow, Eventually.of_forall fun ξ₁ ↦ ?_⟩
  have hsym : (fun ξ₀ ↦ ‖fputWeightedK1OpKernel β γ ξ₀ ξ₁‖ₑ) =
      fun ξ₀ ↦ ‖fputWeightedK1OpKernel β γ ξ₁ ξ₀‖ₑ := funext fun ξ₀ ↦ by
    dsimp only [fputWeightedK1OpKernel]; rw [fputWeightedK1Kernel_symm]
  rw [hsym]; exact hrow ξ₁

/-- Weighted integral operator $\widetilde{K}_1 = a^{-1/2} K_1 a^{-1/2}$ on $L^2(\mathbb{T})$,
constructed via Schur's test. -/
def fputWeightedK1Lp (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  TauCeti.integralOperatorLp (fputWeightedK1OpKernel β γ) 2
    (aestronglyMeasurable_fputWeightedK1OpKernel hβ hγ)
    (bound_fputWeightedK1OpKernel hβ hγ).1 (bound_fputWeightedK1OpKernel hβ hγ).2

theorem fputWeightedK1Lp_coeFn {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    (fputWeightedK1Lp β γ hβ hγ u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ₀ ↦ ∫ ξ₁, fputWeightedK1Kernel β γ ξ₀ ξ₁ * u ξ₁ ∂brillouinMeasure := by
  rw [fputWeightedK1Lp]
  filter_upwards [TauCeti.coeFn_integralOperatorLp (𝕜 := ℝ) (K := fputWeightedK1OpKernel β γ)
    (hK := aestronglyMeasurable_fputWeightedK1OpKernel hβ hγ)
    (hA := (bound_fputWeightedK1OpKernel hβ hγ).1)
    (hB := (bound_fputWeightedK1OpKernel hβ hγ).2) u] with ξ₀ hξ₀
  rw [hξ₀]
  exact integral_congr_ae (Eventually.of_forall fun ξ₁ ↦ by simp [fputWeightedK1OpKernel])

theorem isSelfAdjoint_fputWeightedK1Lp {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    IsSelfAdjoint (fputWeightedK1Lp β γ hβ hγ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, fputWeightedK1Lp,
    TauCeti.adjoint_integralOperatorLp]
  ext1 u; rw [TauCeti.integralOperatorLp_eq_iff (𝕜 := ℝ)]
  filter_upwards [TauCeti.coeFn_integralOperatorLp (𝕜 := ℝ) (K := fputWeightedK1OpKernel β γ)
    (hK := aestronglyMeasurable_fputWeightedK1OpKernel hβ hγ)
    (hA := (bound_fputWeightedK1OpKernel hβ hγ).1)
    (hB := (bound_fputWeightedK1OpKernel hβ hγ).2) u] with ξ₀ hξ₀
  refine (integral_congr_ae (Eventually.of_forall fun ξ₁ ↦ ?_)).trans hξ₀.symm
  dsimp only [fputWeightedK1OpKernel]
  have hadj : ∀ (a x : ℝ), ContinuousLinearMap.adjoint (a • ContinuousLinearMap.id ℝ ℝ) x =
      a * x := fun a x ↦ by
    have h1 := ContinuousLinearMap.adjoint_inner_right (a • ContinuousLinearMap.id ℝ ℝ) 1 x
    simp only [RCLike.inner_apply, conj_trivial, mul_one, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] at h1
    linarith
  rw [hadj, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, fputWeightedK1Kernel_symm]

/-- **Lemma 8.5** (Section 8.3, line 2786): for $\beta \ge 0, \gamma > 0$,
$a^{-1/2} K_1 a^{-1/2}$ is compact on $L^2(\mathbb{T})$. -/
theorem isCompactOperator_fputWeightedK1Lp {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    IsCompactOperator (fputWeightedK1Lp β γ hβ hγ) := by
  obtain ⟨C32, hC32, hbd32⟩ := exists_lintegral_fputWeightedK1Kernel_rpow_le hβ hγ
    (p := 3 / 2) (by norm_num) (by norm_num)
  let truncKernel : ℕ → T → T → ℝ := fun n ξ₀ ξ₁ ↦
    if fputWeightedK1Kernel β γ ξ₀ ξ₁ ≤ (n : ℝ) + 1 then fputWeightedK1Kernel β γ ξ₀ ξ₁ else 0
  let tailKernel : ℕ → T → T → ℝ := fun n ξ₀ ξ₁ ↦
    if fputWeightedK1Kernel β γ ξ₀ ξ₁ ≤ (n : ℝ) + 1 then 0 else fputWeightedK1Kernel β γ ξ₀ ξ₁
  have hmK := measurable_fputWeightedK1Kernel hβ hγ
  have htrunc_m : ∀ n, Measurable (Function.uncurry (truncKernel n)) := fun n ↦
    Measurable.ite (measurableSet_le hmK measurable_const) hmK measurable_const
  have htail_m : ∀ n, Measurable (Function.uncurry (tailKernel n)) := fun n ↦
    Measurable.ite (measurableSet_le hmK measurable_const) measurable_const hmK
  have htrunc_nn : ∀ n ξ₀ ξ₁, 0 ≤ truncKernel n ξ₀ ξ₁ := fun n ξ₀ ξ₁ ↦ by
    dsimp only [truncKernel]; split_ifs <;> [exact fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁; rfl]
  have htrunc_bd : ∀ n ξ₀ ξ₁, truncKernel n ξ₀ ξ₁ ≤ (n : ℝ) + 1 := fun n ξ₀ ξ₁ ↦ by
    dsimp only [truncKernel]; split_ifs with h <;> [exact h; positivity]
  have htail_nn : ∀ n ξ₀ ξ₁, 0 ≤ tailKernel n ξ₀ ξ₁ := fun n ξ₀ ξ₁ ↦ by
    dsimp only [tailKernel]; split_ifs <;> [rfl; exact fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁]
  have htail_le : ∀ n ξ₀ ξ₁, tailKernel n ξ₀ ξ₁ ≤
      ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ) :=
    fun n ξ₀ ξ₁ ↦ by
      dsimp only [tailKernel]; split_ifs with h
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁) _)
      · push Not at h
        have hRn : 0 < (n : ℝ) + 1 := by positivity
        have hK_pos : 0 < fputWeightedK1Kernel β γ ξ₀ ξ₁ := hRn.trans h
        calc fputWeightedK1Kernel β γ ξ₀ ξ₁
            = fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (-(1 / 2 : ℝ)) *
                fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hK_pos, show -(1 / 2 : ℝ) + 3 / 2 = 1 by norm_num, Real.rpow_one]
          _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hRn h.le (by norm_num))
                (Real.rpow_nonneg hK_pos.le _)
  let truncBound : ℕ → ℝ≥0 := fun n ↦ ⟨((n : ℝ) + 1) * (2 * Real.pi), by positivity⟩
  have htrunc_row : ∀ n : ℕ, ∀ ξ₀ : T,
      ∫⁻ ξ₁, ‖truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂μB ≤ truncBound n :=
    fun n ξ₀ ↦ by
      calc ∫⁻ ξ₁, ‖truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂μB
          ≤ ∫⁻ _ : T, ENNReal.ofReal ((n : ℝ) + 1) ∂μB := by
            refine lintegral_mono fun ξ₁ ↦ ?_
            rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
            calc ‖truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖
                = ‖truncKernel n ξ₀ ξ₁‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul _ _
              _ ≤ ((n : ℝ) + 1) * 1 := by
                  rw [Real.norm_of_nonneg (htrunc_nn n ξ₀ ξ₁)]
                  exact mul_le_mul (htrunc_bd n ξ₀ ξ₁) ContinuousLinearMap.norm_id_le
                    (norm_nonneg (ContinuousLinearMap.id ℝ ℝ)) (by positivity)
              _ = (n : ℝ) + 1 := mul_one _
        _ = ENNReal.ofReal (((n : ℝ) + 1) * (2 * Real.pi)) := by
            rw [lintegral_const, brillouinMeasure_univ, ← ENNReal.ofReal_mul (by positivity)]
        _ = truncBound n := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have htrunc_schur : ∀ n : ℕ, ∃ B : ℝ≥0,
      (∀ᵐ ξ₀ ∂μB, ∫⁻ ξ₁, ‖truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂μB ≤ B) ∧
      (∀ᵐ ξ₁ ∂μB, ∫⁻ ξ₀, ‖truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂μB ≤ B) :=
    fun n ↦ ⟨truncBound n, Eventually.of_forall (htrunc_row n),
      Eventually.of_forall fun ξ₁ ↦ by
        simpa only [truncKernel, fputWeightedK1Kernel_symm] using htrunc_row n ξ₁⟩
  let errBound : ℕ → ℝ≥0 := fun n ↦ ⟨C32 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)), by positivity⟩
  have htail_schur : ∀ n : ℕ,
      (∀ᵐ ξ₀ ∂μB,
        ∫⁻ ξ₁, ‖tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂μB ≤ errBound n) ∧
      (∀ᵐ ξ₁ ∂μB,
        ∫⁻ ξ₀, ‖tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂μB ≤ errBound n) :=
    fun n ↦ by
      have hrow : ∀ ξ₀, ∫⁻ ξ₁, ‖tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂μB ≤
          errBound n := fun ξ₀ ↦ by
        have hω_le : fputDispersion ξ₀ ^ ((3 / 2 : ℝ) / 6) ≤ 1 :=
          Real.rpow_le_one (fputDispersion_nonneg _) (fputDispersion_le_one _) (by norm_num)
        have hC_le : ENNReal.ofReal (C32 * fputDispersion ξ₀ ^ ((3 / 2 : ℝ) / 6)) ≤
            ENNReal.ofReal C32 :=
          ENNReal.ofReal_le_ofReal (by nlinarith [hC32])
        calc ∫⁻ ξ₁, ‖tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂μB
            ≤ ∫⁻ ξ₁, ENNReal.ofReal (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
                ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) ∂μB := by
              refine lintegral_mono fun ξ₁ ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
              apply ENNReal.ofReal_le_ofReal
              calc ‖tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ‖
                  = ‖tailKernel n ξ₀ ξ₁‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul _ _
                _ ≤ tailKernel n ξ₀ ξ₁ * 1 := by
                    rw [Real.norm_of_nonneg (htail_nn n ξ₀ ξ₁)]
                    exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
                      (htail_nn n ξ₀ ξ₁)
                _ = tailKernel n ξ₀ ξ₁ := mul_one _
                _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ) :=
                    htail_le n ξ₀ ξ₁
          _ = ENNReal.ofReal (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
                ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) ∂μB :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal C32 :=
              mul_le_mul_of_nonneg_left ((hbd32 ξ₀).trans hC_le) zero_le
          _ = errBound n := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_comm, ← ENNReal.ofReal_coe_nnreal]; rfl
      refine ⟨Eventually.of_forall hrow, Eventually.of_forall fun ξ₁ ↦ ?_⟩
      simpa only [tailKernel, fputWeightedK1Kernel_symm] using hrow ξ₁
  let Tₙ : ℕ → Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB := fun n ↦
    TauCeti.integralOperatorLp (fun ξ₀ ξ₁ ↦ truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ) 2
      ((continuous_id.smul continuous_const).comp_aestronglyMeasurable
        (htrunc_m n).aestronglyMeasurable)
      (htrunc_schur n).choose_spec.1 (htrunc_schur n).choose_spec.2
  let Dₙ : ℕ → Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB := fun n ↦
    TauCeti.integralOperatorLp (fun ξ₀ ξ₁ ↦ tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ) 2
      ((continuous_id.smul continuous_const).comp_aestronglyMeasurable
        (htail_m n).aestronglyMeasurable)
      (htail_schur n).1 (htail_schur n).2
  have hT_comp : ∀ n : ℕ, IsCompactOperator (Tₙ n) := fun n ↦ by
    refine MeasureTheory.isCompactOperator_of_ae_eq_integral_of_bounded
      (k := Function.uncurry (truncKernel n)) (htrunc_m n).aestronglyMeasurable
      ⟨(n : ℝ) + 1, Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (htrunc_nn n p.1 p.2)]; exact htrunc_bd n p.1 p.2⟩
      fun u ↦ ?_
    filter_upwards [TauCeti.coeFn_integralOperatorLp (𝕜 := ℝ)
      (K := fun ξ₀ ξ₁ ↦ truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ)
      (hK := (continuous_id.smul continuous_const).comp_aestronglyMeasurable
        (htrunc_m n).aestronglyMeasurable)
      (hA := (htrunc_schur n).choose_spec.1) (hB := (htrunc_schur n).choose_spec.2) u] with ξ₀ hξ₀
    rw [hξ₀]
    exact integral_congr_ae (Eventually.of_forall fun ξ₁ ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Function.uncurry_apply_pair])
  have hdiff_eq : ∀ n : ℕ, fputWeightedK1Lp β γ hβ hγ - Tₙ n = Dₙ n := fun n ↦ by
    ext1 u; rw [sub_apply, Lp.ext_iff]
    have hm_t : AEStronglyMeasurable
        (Function.uncurry fun ξ₀ ξ₁ ↦ truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ)
        (Measure.prod μB μB) :=
      (continuous_id.smul continuous_const).comp_aestronglyMeasurable
        (htrunc_m n).aestronglyMeasurable
    have hm_e : AEStronglyMeasurable
        (Function.uncurry fun ξ₀ ξ₁ ↦ tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ)
        (Measure.prod μB μB) :=
      (continuous_id.smul continuous_const).comp_aestronglyMeasurable
        (htail_m n).aestronglyMeasurable
    have hae_it := TauCeti.ae_integrable_apply_of_memLp hm_t (Lp.memLp u) (by norm_num)
      (htrunc_schur n).choose_spec.1 (htrunc_schur n).choose_spec.2
    have hae_ie := TauCeti.ae_integrable_apply_of_memLp hm_e (Lp.memLp u) (by norm_num)
      (htail_schur n).1 (htail_schur n).2
    filter_upwards [Lp.coeFn_sub (fputWeightedK1Lp β γ hβ hγ u) (Tₙ n u),
      fputWeightedK1Lp_coeFn hβ hγ u,
      TauCeti.coeFn_integralOperatorLp (𝕜 := ℝ)
        (K := fun ξ₀ ξ₁ ↦ truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ)
        (hK := hm_t) (hA := (htrunc_schur n).choose_spec.1)
        (hB := (htrunc_schur n).choose_spec.2) u,
      TauCeti.coeFn_integralOperatorLp (𝕜 := ℝ)
        (K := fun ξ₀ ξ₁ ↦ tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ)
        (hK := hm_e) (hA := (htail_schur n).1) (hB := (htail_schur n).2) u,
      hae_it, hae_ie] with ξ₀ hsub hK1 hT hD hit hie
    rw [hsub, Pi.sub_apply, hK1, hT, hD]
    have hit' := hit.congr (Eventually.of_forall fun ξ₁ ↦ by simp :
      ∀ᵐ ξ₁ ∂μB, (truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ) ((u : T → ℝ) ξ₁) =
        truncKernel n ξ₀ ξ₁ * (u : T → ℝ) ξ₁)
    have hie' := hie.congr (Eventually.of_forall fun ξ₁ ↦ by simp :
      ∀ᵐ ξ₁ ∂μB, (tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ) ((u : T → ℝ) ξ₁) =
        tailKernel n ξ₀ ξ₁ * (u : T → ℝ) ξ₁)
    have hst : ∫ ξ₁, (truncKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ) ((u : T → ℝ) ξ₁) ∂μB =
        ∫ ξ₁, truncKernel n ξ₀ ξ₁ * (u : T → ℝ) ξ₁ ∂μB :=
      integral_congr_ae (Eventually.of_forall fun ξ₁ ↦ by simp)
    have hse : ∫ ξ₁, (tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ) ((u : T → ℝ) ξ₁) ∂μB =
        ∫ ξ₁, tailKernel n ξ₀ ξ₁ * (u : T → ℝ) ξ₁ ∂μB :=
      integral_congr_ae (Eventually.of_forall fun ξ₁ ↦ by simp)
    rw [hst, hse, sub_eq_iff_eq_add', ← integral_add hit' hie']
    refine integral_congr_ae (Eventually.of_forall fun ξ₁ ↦ ?_)
    dsimp only [truncKernel, tailKernel]; split_ifs <;> ring
  have hD_norm : ∀ n : ℕ, ‖fputWeightedK1Lp β γ hβ hγ - Tₙ n‖ ≤ (errBound n : ℝ) := fun n ↦ by
    rw [hdiff_eq n]
    simpa [max_self] using (TauCeti.norm_integralOperatorLp_le_max (𝕜 := ℝ)
      (K := fun ξ₀ ξ₁ ↦ tailKernel n ξ₀ ξ₁ • ContinuousLinearMap.id ℝ ℝ) (p := 2)
      (hK := (continuous_id.smul continuous_const).comp_aestronglyMeasurable
        (htail_m n).aestronglyMeasurable)
      (hA := (htail_schur n).1) (hB := (htail_schur n).2))
  have htend_err : Tendsto (fun n : ℕ ↦ (errBound n : ℝ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    change Tendsto (fun n : ℕ ↦ C32 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0)
    simpa only [mul_zero] using hpow.const_mul C32
  refine isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (norm_sub_rev _ _).trans_le (hD_norm n))
      htend_err)) (Filter.Eventually.of_forall hT_comp)

/-- Conjugation identity $a^{1/2} \widetilde{K}_1 a^{1/2} = K_1$ on $L^2(\mathbb{T})$. -/
theorem fputWeightedK1Lp_conj_eq {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    (fputSqrtMultOpLp β γ (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ
        (fputDispersion_nonneg ξ)) hγ)).comp
      ((fputWeightedK1Lp β γ hβ hγ).comp (fputSqrtMultOpLp β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ))) =
      fputLinearizedK1Lp β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ) := by
  have hpos := hpos_of_nonneg_pos hβ hγ
  let LHS := (fputSqrtMultOpLp β γ hpos).comp
    ((fputWeightedK1Lp β γ hβ hγ).comp (fputSqrtMultOpLp β γ hpos))
  let RHS := fputLinearizedK1Lp β γ hpos
  have hbdd : ∀ (u : Lp ℝ 2 μB) (M : ℝ), 0 ≤ M →
      (∀ᵐ ξ ∂μB, |(u : T → ℝ) ξ| ≤ M) → LHS u = RHS u := fun u M hM hu_ae ↦ by
    let w : T → ℝ := fun ξ ↦ if |(u : T → ℝ) ξ| ≤ M then (u : T → ℝ) ξ else 0
    have hw_m : Measurable w :=
      Measurable.ite (measurableSet_le
        (continuous_abs.measurable.comp (Lp.stronglyMeasurable u).measurable) measurable_const)
        (Lp.stronglyMeasurable u).measurable measurable_const
    have hw_bd : ∀ ξ, |w ξ| ≤ M := fun ξ ↦ by
      dsimp only [w]; split_ifs with h <;> [exact h; simpa only [abs_zero]]
    have hw_eq : w =ᵐ[μB] (u : T → ℝ) := hu_ae.mono fun ξ hξ ↦ by simp only [w, hξ, ↓reduceIte]
    have hK1_u : ∀ {ξ₀ : T}, ξ₀ ≠ 0 →
        fputLinearizedK1 β γ w ξ₀ = ∫ ξ₁, fputK1SymKernel β γ ξ₀ ξ₁ * w ξ₁ ∂μB :=
      fun h₀ ↦ fputLinearizedK1_eq_integral_symKernel (β := β) (γ := γ) (C := M)
        hβ hγ hw_m hw_bd h₀
    have hK1_ae : ∀ {ξ₀ : T}, ξ₀ ≠ 0 →
        fputLinearizedK1 β γ (u : T → ℝ) ξ₀ =
          ∫ ξ₁, fputK1SymKernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁ ∂μB := fun {ξ₀} h₀ ↦ by
      have hae_res := (quasiMeasurePreserving_fputResonantMap_fst h₀).ae hw_eq
      have hL_eq : fputLinearizedK1 β γ (u : T → ℝ) ξ₀ = fputLinearizedK1 β γ w ξ₀ := by
        rw [fputLinearizedK1_def, fputLinearizedK1_def]
        exact integral_congr_ae (hae_res.mono fun ξ₂ hξ₂ ↦ by dsimp only at hξ₂ ⊢; rw [← hξ₂])
      have hR_eq : ∫ ξ₁, fputK1SymKernel β γ ξ₀ ξ₁ * w ξ₁ ∂μB =
          ∫ ξ₁, fputK1SymKernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁ ∂μB :=
        integral_congr_ae (hw_eq.mono fun ξ₁ hξ₁ ↦ by dsimp only; rw [hξ₁])
      exact hL_eq.trans ((hK1_u h₀).trans hR_eq)
    rw [Lp.ext_iff]
    have hae1 := Measure.ae_ae_of_ae_prod
      ((Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μB)).ae
        ((fputSqrtMultOpLp_coeFn β γ hpos u).and ae_ne_zero_brillouinMeasure))
    filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos
        (fputWeightedK1Lp β γ hβ hγ (fputSqrtMultOpLp β γ hpos u)),
      fputWeightedK1Lp_coeFn hβ hγ (fputSqrtMultOpLp β γ hpos u),
      fputLinearizedK1Lp_coeFn β γ hpos u, ae_ne_zero_brillouinMeasure, hae1]
      with ξ₀ hS hW hR hξ₀ hslice
    change (fputSqrtMultOpLp β γ hpos
      (fputWeightedK1Lp β γ hβ hγ (fputSqrtMultOpLp β γ hpos u)) : T → ℝ) ξ₀ =
      (fputLinearizedK1Lp β γ hpos u : T → ℝ) ξ₀
    rw [hS, hW, hR, hK1_ae hξ₀, ← smul_eq_mul (fputSqrtFreq β γ ξ₀), ← integral_smul]
    refine integral_congr_ae (hslice.mono fun ξ₁ ⟨hSu, hξ₁⟩ ↦ ?_)
    dsimp only; rw [smul_eq_mul, fputWeightedK1Kernel_def, hSu]
    have h0 : fputSqrtFreq β γ ξ₀ * fputInvSqrtFreq β γ ξ₀ = 1 := by
      rw [mul_comm]; exact fputInvSqrtFreq_mul_sqrt hpos hξ₀
    have h1 := fputInvSqrtFreq_mul_sqrt hpos hξ₁
    calc fputSqrtFreq β γ ξ₀ *
          (fputInvSqrtFreq β γ ξ₀ * fputK1SymKernel β γ ξ₀ ξ₁ * fputInvSqrtFreq β γ ξ₁ *
            (fputSqrtFreq β γ ξ₁ * (u : T → ℝ) ξ₁))
        = (fputSqrtFreq β γ ξ₀ * fputInvSqrtFreq β γ ξ₀) * fputK1SymKernel β γ ξ₀ ξ₁ *
            (fputInvSqrtFreq β γ ξ₁ * fputSqrtFreq β γ ξ₁) * (u : T → ℝ) ξ₁ := by ring
      _ = fputK1SymKernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁ := by rw [h0, h1, one_mul, mul_one]
  ext1 u
  let clamp : ℕ → T → ℝ := fun n ξ ↦ max (-(n : ℝ)) (min (n : ℝ) ((u : T → ℝ) ξ))
  have hclamp_m : ∀ n, Measurable (clamp n) := fun n ↦
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable u).measurable)
  have hclamp_bd : ∀ n ξ, |clamp n ξ| ≤ (n : ℝ) := fun n ξ ↦ by
    dsimp only [clamp]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_mem : ∀ n, MemLp (clamp n) 2 μB := fun n ↦
    MemLp.of_bound (hclamp_m n).aestronglyMeasurable (n : ℝ)
      (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hclamp_bd n ξ)
  let uₙ : ℕ → Lp ℝ 2 μB := fun n ↦ (hclamp_mem n).toLp (clamp n)
  have hu_bdd : ∀ n : ℕ, LHS (uₙ n) = RHS (uₙ n) := fun n ↦
    hbdd (uₙ n) n (Nat.cast_nonneg n)
      ((hclamp_mem n).coeFn_toLp.mono fun ξ hξ ↦ hξ ▸ hclamp_bd n ξ)
  have htend_u : Tendsto uₙ atTop (𝓝 u) := by
    have h_ae : ∀ᵐ ξ ∂μB, Tendsto (fun n : ℕ ↦ (clamp n ξ - (u : T → ℝ) ξ) ^ 2) atTop (𝓝 0) :=
      Eventually.of_forall fun ξ ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈|(u : T → ℝ) ξ|⌉₊)
        fun n hn ↦ by
          obtain ⟨h1, h2⟩ := abs_le.mp (Nat.ceil_le.mp hn)
          dsimp only [clamp]; rw [min_eq_right h2, max_eq_right h1, sub_self, sq_eq_zero_iff]
    have h_dom : ∀ n, ∀ᵐ ξ ∂μB,
        ‖(clamp n ξ - (u : T → ℝ) ξ) ^ 2‖ ≤ 4 * ‖(u : T → ℝ) ξ‖ ^ 2 := fun n ↦
      Eventually.of_forall fun ξ ↦ by
        have hcl : |clamp n ξ| ≤ |(u : T → ℝ) ξ| := by
          dsimp only [clamp]
          rcases le_or_gt 0 ((u : T → ℝ) ξ) with h0 | h0
          · have hmin_nn : 0 ≤ min (n : ℝ) ((u : T → ℝ) ξ) := le_min (Nat.cast_nonneg n) h0
            rw [abs_of_nonneg h0, abs_of_nonneg (le_max_of_le_right hmin_nn)]
            exact max_le (by linarith) (min_le_right _ _)
          · rw [min_eq_right (by linarith), abs_of_neg h0,
              abs_of_nonpos (max_le (by linarith) h0.le)]
            linarith [le_max_right (-(n : ℝ)) ((u : T → ℝ) ξ)]
        have hdiff : |clamp n ξ - (u : T → ℝ) ξ| ≤ 2 * |(u : T → ℝ) ξ| :=
          (abs_sub _ _).trans (by linarith [hcl])
        rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs, ← sq_abs (clamp n ξ - (u : T → ℝ) ξ)]
        exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (by ring)
    have hint_sq : Integrable (fun ξ ↦ 4 * ‖(u : T → ℝ) ξ‖ ^ 2) μB := by
      simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp u).integrable_sq.const_mul 4
    have htend_sq : Tendsto (fun n ↦ ‖uₙ n - u‖ ^ 2) atTop (𝓝 0) := by
      rw [show (fun n ↦ ‖uₙ n - u‖ ^ 2) = fun n ↦ ∫ ξ, (clamp n ξ - (u : T → ℝ) ξ) ^ 2 ∂μB from
        funext fun n ↦ by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (uₙ n) u, (hclamp_mem n).coeFn_toLp] with ξ hsub hcl
          rw [hsub, Pi.sub_apply, hcl, RCLike.inner_apply, conj_trivial, sq]]
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (μ := μB)
        (F := fun n ξ ↦ (clamp n ξ - (u : T → ℝ) ξ) ^ 2) (fun ξ ↦ 4 * ‖(u : T → ℝ) ξ‖ ^ 2)
        (fun n ↦ (((hclamp_m n).sub (Lp.stronglyMeasurable u).measurable).pow_const
          2).aestronglyMeasurable) hint_sq h_dom h_ae
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq)
  exact tendsto_nhds_unique ((LHS.continuous.tendsto u).comp htend_u)
    (((RHS.continuous.tendsto u).comp htend_u).congr'
      (Eventually.of_forall fun n ↦ (hu_bdd n).symm))

end WeightedK1Operator

/-! ### 3. Bootstrap Regularity $L^2 \to L^6$, $L^4 \to L^\infty$, and $\omega^{1/6} L^\infty$ -/

section BootstrapBounds

/-- `fputWeightedK1Lp` maps $L^2(\mathbb{T})$ boundedly into $L^6(\mathbb{T})$ and hence into
$L^4(\mathbb{T})$. -/
theorem memLp_four_fputWeightedK1Lp {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    MemLp (fputWeightedK1Lp β γ hβ hγ u : AddCircle (2 * Real.pi) → ℝ) 4 brillouinMeasure := by
  obtain ⟨C32, hC32, hbd32⟩ := exists_lintegral_fputWeightedK1Kernel_rpow_le hβ hγ
    (p := 3 / 2) (by norm_num) (by norm_num)
  have hrow : ∀ ξ₀ : T, ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) ∂μB ≤
      ENNReal.ofReal C32 := fun ξ₀ ↦ by
    have hω_le : fputDispersion ξ₀ ^ ((3 / 2 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one (fputDispersion_nonneg _) (fputDispersion_le_one _) (by norm_num)
    exact (hbd32 ξ₀).trans (ENNReal.ofReal_le_ofReal (by nlinarith [hC32]))
  have hmK := measurable_fputWeightedK1Kernel hβ hγ
  let G : T → ℝ≥0∞ := fun ξ ↦ ‖(u : T → ℝ) ξ‖ₑ
  have hmG : Measurable G := (Lp.stronglyMeasurable u).measurable.eNorm
  have hu_sq : ∫⁻ ξ, G ξ ^ (2 : ℝ) ∂μB = ENNReal.ofReal (‖u‖ ^ 2) := by
    have h1 := eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (Lp.aestronglyMeasurable u)
    have hnorm : (∫⁻ ξ, G ξ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖u‖ := by
      rw [ofReal_norm, Lp.eNorm_def, h1, eLpNorm'_eq_lintegral_eNorm]
      simp only [ENNReal.toReal_ofNat, one_div, G]
    calc ∫⁻ ξ, G ξ ^ (2 : ℝ) ∂μB
        = ((∫⁻ ξ, G ξ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      _ = (ENNReal.ofReal ‖u‖) ^ (2 : ℝ) := by rw [hnorm]
      _ = ENNReal.ofReal (‖u‖ ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  have hpt : ∀ ξ₀ : T,
      (∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) * G ξ₁ ∂μB) ^ (6 : ℝ) ≤
        ENNReal.ofReal (C32 ^ 3 * ‖u‖ ^ 4) *
          ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) * G ξ₁ ^ (2 : ℝ)
            ∂μB := fun ξ₀ ↦ by
    have hm_row : Measurable (fputWeightedK1Kernel β γ ξ₀) :=
      hmK.comp (measurable_const.prodMk measurable_id)
    have hm1 : Measurable
        (fun ξ₁ ↦ ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (3 / 4 : ℝ)) :=
      (ENNReal.measurable_ofReal.comp hm_row).pow_const _
    have hm2 : Measurable (fun ξ₁ ↦
        ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (1 / 4 : ℝ) * G ξ₁) :=
      ((ENNReal.measurable_ofReal.comp hm_row).pow_const _).mul hmG
    have hsplit1 : (fun ξ₁ ↦ ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) * G ξ₁) =
        fun ξ₁ ↦ (ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (3 / 4 : ℝ)) *
          (ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (1 / 4 : ℝ) * G ξ₁) :=
      funext fun ξ₁ ↦ by
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, ENNReal.rpow_one]
    have hho1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μB Real.HolderConjugate.two_two
      hm1.aemeasurable hm2.aemeasurable
    simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] at hho1
    have hho2_conj : (3 : ℝ).HolderConjugate (3 / 2) :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hm3 : Measurable (fun ξ₁ ↦
        ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (1 / 2 : ℝ) * G ξ₁ ^ (2 / 3 : ℝ)) :=
      ((ENNReal.measurable_ofReal.comp hm_row).pow_const _).mul (hmG.pow_const _)
    have hm4 : Measurable (fun ξ₁ ↦ G ξ₁ ^ (4 / 3 : ℝ)) := hmG.pow_const _
    have hsplit2 : (fun ξ₁ ↦ ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (1 / 2 : ℝ) *
          G ξ₁ ^ (2 : ℝ)) =
        fun ξ₁ ↦ (ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (1 / 2 : ℝ) *
            G ξ₁ ^ (2 / 3 : ℝ)) * G ξ₁ ^ (4 / 3 : ℝ) := funext fun ξ₁ ↦ by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (2 / 3 : ℝ) + 4 / 3 = 2 by norm_num]
    have hho2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μB hho2_conj hm3.aemeasurable hm4.aemeasurable
    simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num,
      show (2 / 3 : ℝ) * 3 = 2 by norm_num,
      show (4 / 3 : ℝ) * (3 / 2 : ℝ) = 2 by norm_num] at hho2
    have hA_eq : (∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (3 / 2 : ℝ) ∂μB) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (C32 ^ (1 / 2 : ℝ)) := by
      have hpow : ∀ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (3 / 2 : ℝ) =
          ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) := fun ξ₁ ↦
        ENNReal.ofReal_rpow_of_nonneg (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁) (by norm_num)
      simp_rw [hpow]
      refine (ENNReal.rpow_le_rpow (hrow ξ₀) (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg hC32.le (by norm_num)]
    have hstep : ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) * G ξ₁ ∂μB ≤
        ENNReal.ofReal (C32 ^ (1 / 2 : ℝ)) *
          ((∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) * G ξ₁ ^ (2 : ℝ)
              ∂μB) ^ (1 / 6 : ℝ) *
            ENNReal.ofReal (‖u‖ ^ (2 / 3 : ℝ))) := by
      rw [hsplit1]
      refine hho1.trans (mul_le_mul' hA_eq ?_)
      rw [hsplit2]
      refine (ENNReal.rpow_le_rpow hho2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 6 by norm_num,
        show (1 / (3 / 2 : ℝ)) * (1 / 2 : ℝ) = 1 / 3 by norm_num, hu_sq,
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ‖u‖) (by norm_num),
        ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u),
        show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num]
      congr 2; refine lintegral_congr fun ξ₁ ↦ ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁) (by norm_num)]
    refine (ENNReal.rpow_le_rpow hstep (by norm_num : (0 : ℝ) ≤ 6)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, show (1 / 6 : ℝ) * 6 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC32.le _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
      ← Real.rpow_mul hC32.le, ← Real.rpow_mul (norm_nonneg u),
      show (1 / 2 : ℝ) * 6 = (3 : ℕ) by norm_num, show (2 / 3 : ℝ) * 6 = (4 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, ENNReal.ofReal_mul (pow_nonneg hC32.le 3)]
    ring
  have hm_prod : Measurable (fun p : T × T ↦
      ENNReal.ofReal (fputWeightedK1Kernel β γ p.1 p.2 ^ (3 / 2 : ℝ)) * G p.2 ^ (2 : ℝ)) :=
    (ENNReal.measurable_ofReal.comp (hmK.pow_const _)).mul ((hmG.comp measurable_snd).pow_const _)
  have hFub : ∫⁻ ξ₀, ∫⁻ ξ₁,
        ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) * G ξ₁ ^ (2 : ℝ) ∂μB ∂μB ≤
      ENNReal.ofReal (C32 * ‖u‖ ^ 2) := by
    rw [lintegral_lintegral_swap hm_prod.aemeasurable]
    calc ∫⁻ ξ₁, ∫⁻ ξ₀,
            ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) * G ξ₁ ^ (2 : ℝ) ∂μB ∂μB
        = ∫⁻ ξ₁, (∫⁻ ξ₀, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₁ ξ₀ ^ (3 / 2 : ℝ)) ∂μB) *
            G ξ₁ ^ (2 : ℝ) ∂μB := by
          refine lintegral_congr fun ξ₁ ↦ ?_
          have hm_col : Measurable (fun ξ₀ : T ↦
              ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ))) :=
            ENNReal.measurable_ofReal.comp
              ((hmK.comp (measurable_id.prodMk measurable_const)).pow_const _)
          rw [lintegral_mul_const _ hm_col]
          congr 1; refine lintegral_congr fun ξ₀ ↦ ?_
          rw [fputWeightedK1Kernel_symm]
      _ ≤ ∫⁻ ξ₁, ENNReal.ofReal C32 * G ξ₁ ^ (2 : ℝ) ∂μB :=
          lintegral_mono fun ξ₁ ↦ mul_le_mul_of_nonneg_right (hrow ξ₁) zero_le
      _ = ENNReal.ofReal C32 * ∫⁻ ξ₁, G ξ₁ ^ (2 : ℝ) ∂μB :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C32 * ‖u‖ ^ 2) := by
          rw [hu_sq, ← ENNReal.ofReal_mul hC32.le]
  have h6_lt : ∫⁻ ξ₀, ‖(fputWeightedK1Lp β γ hβ hγ u : T → ℝ) ξ₀‖ₑ ^ (6 : ℝ) ∂μB < ⊤ := by
    have hae_le : ∀ᵐ ξ₀ ∂μB, ‖(fputWeightedK1Lp β γ hβ hγ u : T → ℝ) ξ₀‖ₑ ^ (6 : ℝ) ≤
        (∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) * G ξ₁ ∂μB) ^ (6 : ℝ) := by
      filter_upwards [fputWeightedK1Lp_coeFn hβ hγ u] with ξ₀ hξ₀
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [hξ₀]
      calc ‖∫ ξ₁, fputWeightedK1Kernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁ ∂μB‖ₑ
          ≤ ∫⁻ ξ₁, ‖fputWeightedK1Kernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁‖ₑ ∂μB :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) * G ξ₁ ∂μB := by
            refine lintegral_congr fun ξ₁ ↦ ?_
            rw [eNorm_mul, Real.eNorm_eq_ofReal (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁)]
    calc ∫⁻ ξ₀, ‖(fputWeightedK1Lp β γ hβ hγ u : T → ℝ) ξ₀‖ₑ ^ (6 : ℝ) ∂μB
        ≤ ∫⁻ ξ₀, (∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) * G ξ₁ ∂μB) ^ (6 : ℝ)
            ∂μB := lintegral_mono_ae hae_le
      _ ≤ ∫⁻ ξ₀, ENNReal.ofReal (C32 ^ 3 * ‖u‖ ^ 4) *
            ∫⁻ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) * G ξ₁ ^ (2 : ℝ)
              ∂μB ∂μB := lintegral_mono hpt
      _ = ENNReal.ofReal (C32 ^ 3 * ‖u‖ ^ 4) *
            ∫⁻ ξ₀, ∫⁻ ξ₁,
              ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (3 / 2 : ℝ)) * G ξ₁ ^ (2 : ℝ)
                ∂μB ∂μB := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C32 ^ 3 * ‖u‖ ^ 4) * ENNReal.ofReal (C32 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hFub zero_le
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hmem6 : MemLp (fputWeightedK1Lp β γ hβ hγ u : T → ℝ) 6 μB :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable _)).2 (by simpa only [ENNReal.toReal_ofNat] using h6_lt)
  exact hmem6.mono_exponent (by norm_num)

/-- `fputWeightedK1Lp` maps $L^4(\mathbb{T}) \cap L^2(\mathbb{T})$ boundedly into
$L^\infty(\mathbb{T})$. -/
theorem exists_fputWeightedK1Lp_l4_to_linfty {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Lp ℝ 2 brillouinMeasure,
      MemLp (u : AddCircle (2 * Real.pi) → ℝ) 4 brillouinMeasure →
        ∀ᵐ ξ₀ ∂brillouinMeasure,
          |(fputWeightedK1Lp β γ hβ hγ u : AddCircle (2 * Real.pi) → ℝ) ξ₀| ≤
            C * (eLpNorm (u : AddCircle (2 * Real.pi) → ℝ) 4 brillouinMeasure).toReal := by
  obtain ⟨Cq, hCq, hIq⟩ := exists_lintegral_fputWeightedK1Kernel_rpow_le hβ hγ
    (p := 4 / 3) (by norm_num) (by norm_num)
  refine ⟨Cq ^ (3 / 4 : ℝ), Real.rpow_pos_of_pos hCq _, fun u hu4 ↦ ?_⟩
  filter_upwards [fputWeightedK1Lp_coeFn hβ hγ u] with ξ₀ hK₁
  have hm_K : Measurable (fputWeightedK1Kernel β γ ξ₀) :=
    (measurable_fputWeightedK1Kernel hβ hγ).comp (measurable_const.prodMk measurable_id)
  have hconj : (4 / 3 : ℝ).HolderConjugate 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq μB hconj
    (ENNReal.measurable_ofReal.comp hm_K).aemeasurable (Lp.aestronglyMeasurable u).eNorm
  have hk_q : (∫⁻ ξ₁ : T, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (4 / 3 : ℝ) ∂μB) ^
        (3 / 4 : ℝ) ≤
      ENNReal.ofReal (Cq ^ (3 / 4 : ℝ)) := by
    have hpowq : ∀ ξ₁, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (4 / 3 : ℝ) =
        ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁ ^ (4 / 3 : ℝ)) := fun ξ₁ ↦
      ENNReal.ofReal_rpow_of_nonneg (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁) (by norm_num)
    simp_rw [hpowq]
    have hω_le : fputDispersion ξ₀ ^ ((4 / 3 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one (fputDispersion_nonneg _) (fputDispersion_le_one _) (by norm_num)
    have h1 : Cq * fputDispersion ξ₀ ^ ((4 / 3 : ℝ) / 6) ≤ Cq := by nlinarith [hCq]
    refine (ENNReal.rpow_le_rpow ((hIq ξ₀).trans (ENNReal.ofReal_le_ofReal h1))
      (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hCq.le (by norm_num)]
  have hu_4 : (∫⁻ ξ₁ : T, ‖(u : T → ℝ) ξ₁‖ₑ ^ (4 : ℝ) ∂μB) ^ (1 / 4 : ℝ) =
      ENNReal.ofReal (eLpNorm (u : T → ℝ) 4 μB).toReal := by
    have h1 := eLpNorm_eq_eLpNorm' (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
      (Lp.aestronglyMeasurable u)
    rw [ENNReal.ofReal_toReal hu4.eLpNorm_lt_top.ne, h1, eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.eNorm_eq_ofReal_abs, hK₁]
  calc ‖∫ ξ₁ : T, fputWeightedK1Kernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁ ∂μB‖ₑ
      ≤ ∫⁻ ξ₁ : T, ‖fputWeightedK1Kernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁‖ₑ ∂μB :=
          eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ξ₁ : T, (ENNReal.ofReal ∘ fputWeightedK1Kernel β γ ξ₀ *
            fun x : T ↦ ‖(u : T → ℝ) x‖ₑ) ξ₁ ∂μB := by
          refine lintegral_congr fun ξ₁ ↦ ?_
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [eNorm_mul, Real.eNorm_eq_ofReal (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁)]
    _ ≤ (∫⁻ ξ₁ : T, ENNReal.ofReal (fputWeightedK1Kernel β γ ξ₀ ξ₁) ^ (4 / 3 : ℝ) ∂μB) ^
            (1 / (4 / 3 : ℝ)) * (∫⁻ ξ₁ : T, ‖(u : T → ℝ) ξ₁‖ₑ ^ (4 : ℝ) ∂μB) ^ (1 / 4 : ℝ) := hho
    _ ≤ ENNReal.ofReal (Cq ^ (3 / 4 : ℝ)) * ENNReal.ofReal (eLpNorm (u : T → ℝ) 4 μB).toReal := by
          rw [show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num]; exact mul_le_mul' hk_q hu_4.le
    _ = ENNReal.ofReal (Cq ^ (3 / 4 : ℝ) * (eLpNorm (u : T → ℝ) 4 μB).toReal) :=
          (ENNReal.ofReal_mul (by positivity)).symm

/-- `fputWeightedK1Lp` maps bounded $L^2(\mathbb{T})$ functions into $\omega^{1/6} L^\infty$. -/
theorem exists_fputWeightedK1Lp_linfty_to_weighted_linfty {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp ℝ 2 brillouinMeasure) {M : ℝ}, 0 ≤ M →
      (∀ᵐ ξ ∂brillouinMeasure, |(u : AddCircle (2 * Real.pi) → ℝ) ξ| ≤ M) →
        ∀ᵐ ξ₀ ∂brillouinMeasure,
          |(fputWeightedK1Lp β γ hβ hγ u : AddCircle (2 * Real.pi) → ℝ) ξ₀| ≤
            C * M * fputDispersion ξ₀ ^ (1 / 6 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_fputWeightedK1Kernel_le hβ hγ
  refine ⟨C, hC, fun u M hM hu_ae ↦ ?_⟩
  filter_upwards [fputWeightedK1Lp_coeFn hβ hγ u] with ξ₀ hK₁
  have hae_le : ∀ᵐ ξ₁ ∂μB, ‖fputWeightedK1Kernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁‖ ≤
      M * fputWeightedK1Kernel β γ ξ₀ ξ₁ := by
    filter_upwards [hu_ae] with ξ₁ hξ₁
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁)]
    exact (mul_le_mul_of_nonneg_left hξ₁ (fputWeightedK1Kernel_nonneg hβ hγ ξ₀ ξ₁)).trans_eq
      (mul_comm _ _)
  have hint : Integrable (fun ξ₁ ↦ fputWeightedK1Kernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁) μB :=
    ((hbd ξ₀).1.const_mul M).mono'
      (((measurable_fputWeightedK1Kernel hβ hγ).comp (measurable_const.prodMk measurable_id)).mul
        (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
      hae_le
  rw [hK₁]
  calc |∫ ξ₁, fputWeightedK1Kernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁ ∂μB|
      ≤ ∫ ξ₁, |fputWeightedK1Kernel β γ ξ₀ ξ₁ * (u : T → ℝ) ξ₁| ∂μB :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ξ₁, M * fputWeightedK1Kernel β γ ξ₀ ξ₁ ∂μB :=
          integral_mono_ae hint.abs ((hbd ξ₀).1.const_mul M)
            (hae_le.mono fun ξ₁ hξ₁ ↦ by simpa only [Real.norm_eq_abs] using hξ₁)
    _ = M * ∫ ξ₁, fputWeightedK1Kernel β γ ξ₀ ξ₁ ∂μB := integral_const_mul M _
    _ ≤ M * (C * fputDispersion ξ₀ ^ (1 / 6 : ℝ)) := mul_le_mul_of_nonneg_left (hbd ξ₀).2 hM
    _ = C * M * fputDispersion ξ₀ ^ (1 / 6 : ℝ) := by ring

end BootstrapBounds
end Papers.arxiv_2606_01358
end
end
