module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2608_02743.JTDoubleTrumpet

import PaperLib.NumberTheory.Kloosterman.CompositeBound
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Baby-Universe Propagator in Pure AdS₃ Gravity

Formalization of Section 5.4 (`Baby-universe propagator in pure AdS_3 gravity`) of
`arXiv:2608.02743v2` (`erratic_draft_revised.tex`):

* Cotler–Jensen pure AdS₃ two-torus wormhole amplitude `Z(τ₁, τ₂)`, descendant-free primary
  amplitude `Z_prim(τ₁, τ₂)`, and exact stripping of the Dedekind eta factors.
* Spin-projected Fourier mode decomposition `F_{J, J}(β₁, β₂)` into the JT double-trumpet
  amplitude `f_DT(β₁, β₂)` plus the Kloosterman correction `f_2(J; β₁, β₂)`.
* Global uniform decay bound `‖f_2(J; β₁, β₂)‖ ≤ C * J^(-1/16) * (β₁ β₂)^(-3/8)` for all
  `J ≥ 1` and `β₁, β₂ > 0`, using the composite Weil–Estermann Kloosterman bound and elementary
  divisor bounds under standard Lean axioms.
* Regularized and UV-cutoff baby-universe propagator remainder `g̃(J; Ê₁, Ê₂)`,
  its `O(J^(-1/16))` polynomial decay as `J → ∞`, and the large-`J` reduction of the pure AdS₃
  propagator to the JT double-trumpet propagator.

## Source correspondence

* `erratic_draft_revised.tex`: Section 5.4, `\label{geg1}`.
* Reference version: `arXiv:2608.02743v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02743

open Asymptotics Filter MeasureTheory Set
open scoped Topology UpperHalfPlane

/-! ### Pure AdS₃ Two-Torus Wormhole and Primary Stripping -/

section PrimaryWormhole

/-- Single-boundary base partition factor `Z_0(τ) = (√(Im τ) |η(τ)|²)⁻¹` on the upper half-plane.
-/
noncomputable def ads3BasePartition (τ : UpperHalfPlane) : ℝ :=
  (Real.sqrt τ.im * ‖ModularForm.eta (τ : ℂ)‖ ^ 2)⁻¹

/-- Definitional expansion of `ads3BasePartition`. -/
theorem ads3BasePartition_def (τ : UpperHalfPlane) :
    ads3BasePartition τ = (Real.sqrt τ.im * ‖ModularForm.eta (τ : ℂ)‖ ^ 2)⁻¹ := by rfl

@[simp]
theorem ads3BasePartition_apply (τ : UpperHalfPlane) :
    ads3BasePartition τ = (Real.sqrt τ.im * ‖ModularForm.eta (τ : ℂ)‖ ^ 2)⁻¹ := by rfl

/-- The base partition factor `Z_0(τ)` is strictly positive on the upper half-plane. -/
theorem ads3BasePartition_pos (τ : UpperHalfPlane) : 0 < ads3BasePartition τ := by
  rw [ads3BasePartition_def]
  have hη : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have hη_pos : 0 < ‖ModularForm.eta (τ : ℂ)‖ := norm_pos_iff.mpr hη
  have him_pos : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
  positivity

/-- Individual modular-sum summand `Im(τ₁) Im(γ • τ₂) / |τ₁ + γ • τ₂|²` in the pure AdS₃
two-torus wormhole kernel `ℱ(τ₁, τ₂)`. -/
noncomputable def ads3WormholeKernelTerm (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (τ₁ τ₂ : UpperHalfPlane) : ℝ :=
  τ₁.im * (γ • τ₂).im / ‖(τ₁ : ℂ) + ((γ • τ₂ : UpperHalfPlane) : ℂ)‖ ^ 2

/-- Definitional expansion of `ads3WormholeKernelTerm`. -/
theorem ads3WormholeKernelTerm_def (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (τ₁ τ₂ : UpperHalfPlane) :
    ads3WormholeKernelTerm γ τ₁ τ₂ =
      τ₁.im * (γ • τ₂).im / ‖(τ₁ : ℂ) + ((γ • τ₂ : UpperHalfPlane) : ℂ)‖ ^ 2 := by rfl

@[simp]
theorem ads3WormholeKernelTerm_apply (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (τ₁ τ₂ : UpperHalfPlane) :
    ads3WormholeKernelTerm γ τ₁ τ₂ =
      τ₁.im * (γ • τ₂).im / ‖(τ₁ : ℂ) + ((γ • τ₂ : UpperHalfPlane) : ℂ)‖ ^ 2 := by rfl

/-- Each modular-sum term in the wormhole kernel is strictly positive. -/
theorem ads3WormholeKernelTerm_pos (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (τ₁ τ₂ : UpperHalfPlane) : 0 < ads3WormholeKernelTerm γ τ₁ τ₂ := by
  rw [ads3WormholeKernelTerm_def]
  have hsum_ne : (τ₁ : ℂ) + ((γ • τ₂ : UpperHalfPlane) : ℂ) ≠ 0 := by
    intro h0
    have him : ((τ₁ : ℂ) + ((γ • τ₂ : UpperHalfPlane) : ℂ)).im = 0 := by
      rw [h0, Complex.zero_im]
    rw [Complex.add_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im] at him
    have hpos : 0 < τ₁.im + (γ • τ₂).im := add_pos τ₁.im_pos (γ • τ₂).im_pos
    linarith
  have hnorm : 0 < ‖(τ₁ : ℂ) + ((γ • τ₂ : UpperHalfPlane) : ℂ)‖ := norm_pos_iff.mpr hsum_ne
  exact div_pos (mul_pos τ₁.im_pos (γ • τ₂).im_pos) (pow_pos hnorm 2)

/-- The wormhole kernel summand is invariant under negation in `SL(2, ℤ)` and hence descends to
`PSL(2, ℤ)`. -/
theorem ads3WormholeKernelTerm_neg (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (τ₁ τ₂ : UpperHalfPlane) :
    ads3WormholeKernelTerm (-γ) τ₁ τ₂ = ads3WormholeKernelTerm γ τ₁ τ₂ := by
  simp only [ads3WormholeKernelTerm_def, ModularGroup.SL_neg_smul]

/-- Descendant-stripped primary two-torus wormhole amplitude
`Z_prim(τ₁, τ₂) = (2 π² √(Im τ₁) √(Im τ₂))⁻¹ ℱ(τ₁, τ₂)`. -/
noncomputable def ads3PrimaryWormhole (F : UpperHalfPlane → UpperHalfPlane → ℝ)
    (τ₁ τ₂ : UpperHalfPlane) : ℝ :=
  (2 * Real.pi ^ 2 * Real.sqrt τ₁.im * Real.sqrt τ₂.im)⁻¹ * F τ₁ τ₂

/-- Definitional expansion of `ads3PrimaryWormhole`. -/
theorem ads3PrimaryWormhole_def (F : UpperHalfPlane → UpperHalfPlane → ℝ)
    (τ₁ τ₂ : UpperHalfPlane) :
    ads3PrimaryWormhole F τ₁ τ₂ =
      (2 * Real.pi ^ 2 * Real.sqrt τ₁.im * Real.sqrt τ₂.im)⁻¹ * F τ₁ τ₂ := by rfl

@[simp]
theorem ads3PrimaryWormhole_apply (F : UpperHalfPlane → UpperHalfPlane → ℝ)
    (τ₁ τ₂ : UpperHalfPlane) :
    ads3PrimaryWormhole F τ₁ τ₂ =
      (2 * Real.pi ^ 2 * Real.sqrt τ₁.im * Real.sqrt τ₂.im)⁻¹ * F τ₁ τ₂ := by rfl

/-- Stripping the Virasoro descendant factors `|η(τ₁)|² |η(τ₂)|²` from the full pure AdS₃
two-torus wormhole amplitude yields `ads3PrimaryWormhole`. -/
theorem ads3PrimaryWormhole_eq_strip (F : UpperHalfPlane → UpperHalfPlane → ℝ)
    (τ₁ τ₂ : UpperHalfPlane) :
    ‖ModularForm.eta (τ₁ : ℂ)‖ ^ 2 * ‖ModularForm.eta (τ₂ : ℂ)‖ ^ 2 *
        ((2 * Real.pi ^ 2)⁻¹ * ads3BasePartition τ₁ * ads3BasePartition τ₂ * F τ₁ τ₂) =
      ads3PrimaryWormhole F τ₁ τ₂ := by
  rw [ads3BasePartition_def, ads3BasePartition_def, ads3PrimaryWormhole_def]
  have hη₁ : ‖ModularForm.eta (τ₁ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero τ₁.im_pos)
  have hη₂ : ‖ModularForm.eta (τ₂ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero τ₂.im_pos)
  have hsq₁ : Real.sqrt τ₁.im ≠ 0 := (Real.sqrt_pos.mpr τ₁.im_pos).ne'
  have hsq₂ : Real.sqrt τ₂.im ≠ 0 := (Real.sqrt_pos.mpr τ₂.im_pos).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hη₁, hη₂, hsq₁, hsq₂, hpi]

end PrimaryWormhole

/-! ### Cotler–Jensen Kloosterman Correction `f_2(J; β₁, β₂)` -/

section KloostermanCorrection

/-- Auxiliary parameter `A(n; β₁, β₂) = 1 + 4 π² / (n² β₁ β₂)`. -/
noncomputable def ads3A (n : ℕ) (β₁ β₂ : ℝ) : ℝ :=
  1 + 4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 * β₁ * β₂)

/-- Definitional expansion of `ads3A`. -/
theorem ads3A_def (n : ℕ) (β₁ β₂ : ℝ) :
    ads3A n β₁ β₂ = 1 + 4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 * β₁ * β₂) := by rfl

@[simp]
theorem ads3A_apply (n : ℕ) (β₁ β₂ : ℝ) :
    ads3A n β₁ β₂ = 1 + 4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 * β₁ * β₂) := by rfl

/-- Auxiliary parameter `λ(β₁, β₂) = 4 π² (β₁ + β₂) / (β₁ β₂)`. -/
noncomputable def ads3Lambda (β₁ β₂ : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * (β₁ + β₂) / (β₁ * β₂)

/-- Definitional expansion of `ads3Lambda`. -/
theorem ads3Lambda_def (β₁ β₂ : ℝ) :
    ads3Lambda β₁ β₂ = 4 * Real.pi ^ 2 * (β₁ + β₂) / (β₁ * β₂) := by rfl

@[simp]
theorem ads3Lambda_apply (β₁ β₂ : ℝ) :
    ads3Lambda β₁ β₂ = 4 * Real.pi ^ 2 * (β₁ + β₂) / (β₁ * β₂) := by rfl

/-- The `n`-th Kloosterman-sum term inside the Cotler–Jensen correction `f_2(J; β₁, β₂)`. -/
noncomputable def ads3KloostermanTerm (J n : ℕ) (β₁ β₂ : ℝ) : ℂ :=
  ((((n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂))⁻¹ : ℝ) : ℂ) *
    Int.kloostermanSum J J n *
    ((Real.exp (-(ads3Lambda β₁ β₂ * (J : ℝ) /
      ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂))))) : ℝ) : ℂ)

/-- Definitional expansion of `ads3KloostermanTerm`. -/
theorem ads3KloostermanTerm_def (J n : ℕ) (β₁ β₂ : ℝ) :
    ads3KloostermanTerm J n β₁ β₂ =
      ((((n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂))⁻¹ : ℝ) : ℂ) *
        Int.kloostermanSum J J n *
        ((Real.exp (-(ads3Lambda β₁ β₂ * (J : ℝ) /
          ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂))))) : ℝ) : ℂ) := by rfl

@[simp]
theorem ads3KloostermanTerm_apply (J n : ℕ) (β₁ β₂ : ℝ) :
    ads3KloostermanTerm J n β₁ β₂ =
      ((((n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂))⁻¹ : ℝ) : ℂ) *
        Int.kloostermanSum J J n *
        ((Real.exp (-(ads3Lambda β₁ β₂ * (J : ℝ) /
          ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂))))) : ℝ) : ℂ) := by rfl

/-- Kloosterman-sum correction `f_2(J; β₁, β₂)` to the JT double-trumpet amplitude in the
diagonal spin-`J` Fourier mode of pure AdS₃ gravity. -/
noncomputable def ads3F2 (J : ℕ) (β₁ β₂ : ℝ) : ℂ :=
  ((Real.pi / Real.sqrt (β₁ * β₂) : ℝ) : ℂ) *
    ∑' n : ℕ, if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n β₁ β₂

/-- Definitional expansion of `ads3F2`. -/
theorem ads3F2_def (J : ℕ) (β₁ β₂ : ℝ) :
    ads3F2 J β₁ β₂ =
      ((Real.pi / Real.sqrt (β₁ * β₂) : ℝ) : ℂ) *
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n β₁ β₂ := by rfl

/-- Diagonal spin-`J` Fourier mode `F_{J, J}(β₁, β₂)` of the primary two-torus wormhole
amplitude. -/
noncomputable def ads3FourierMode (J : ℕ) (β₁ β₂ : ℝ) : ℂ :=
  ((Real.exp (-((β₁ + β₂) * (J : ℝ))) : ℝ) : ℂ) *
    ((jtDoubleTrumpet β₁ β₂ : ℂ) + ads3F2 J β₁ β₂)

/-- Definitional expansion of `ads3FourierMode`. -/
theorem ads3FourierMode_def (J : ℕ) (β₁ β₂ : ℝ) :
    ads3FourierMode J β₁ β₂ =
      ((Real.exp (-((β₁ + β₂) * (J : ℝ))) : ℝ) : ℂ) *
        ((jtDoubleTrumpet β₁ β₂ : ℂ) + ads3F2 J β₁ β₂) := by rfl

@[simp]
theorem ads3FourierMode_apply (J : ℕ) (β₁ β₂ : ℝ) :
    ads3FourierMode J β₁ β₂ =
      ((Real.exp (-((β₁ + β₂) * (J : ℝ))) : ℝ) : ℂ) *
        ((jtDoubleTrumpet β₁ β₂ : ℂ) + ads3F2 J β₁ β₂) := by rfl

/-- Positivity lower bound `1 ≤ A(n; β₁, β₂)` for `β₁, β₂ > 0`. -/
theorem one_le_ads3A (n : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    1 ≤ ads3A n β₁ β₂ := by
  rw [ads3A_def]
  have hnonneg : 0 ≤ 4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 * β₁ * β₂) := by positivity
  linarith

/-- Lower bound `4 π² / (n² β₁ β₂) ≤ A(n; β₁, β₂)`. -/
theorem div_le_ads3A (n : ℕ) (β₁ β₂ : ℝ) :
    4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 * β₁ * β₂) ≤ ads3A n β₁ β₂ := by
  rw [ads3A_def]; linarith

/-- AM-GM lower bound `8 π² / √(β₁ β₂) ≤ λ(β₁, β₂)` for `β₁, β₂ > 0`. -/
theorem eight_pi_sq_div_sqrt_le_ads3Lambda {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    8 * Real.pi ^ 2 / Real.sqrt (β₁ * β₂) ≤ ads3Lambda β₁ β₂ := by
  rw [ads3Lambda_def]
  have hprod : 0 < β₁ * β₂ := mul_pos hβ₁ hβ₂
  have hsq : 0 < Real.sqrt (β₁ * β₂) := Real.sqrt_pos.mpr hprod
  have hamgm : 2 * Real.sqrt (β₁ * β₂) ≤ β₁ + β₂ := by
    have h0 : 0 ≤ (Real.sqrt β₁ - Real.sqrt β₂) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt β₁ - Real.sqrt β₂) ^ 2 =
        β₁ + β₂ - 2 * Real.sqrt (β₁ * β₂) := by
      rw [sub_sq, Real.sq_sqrt hβ₁.le, Real.sq_sqrt hβ₂.le, Real.sqrt_mul hβ₁.le]
      ring
    linarith
  have hpi : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  have hnum : 8 * Real.pi ^ 2 * Real.sqrt (β₁ * β₂) ≤ 4 * Real.pi ^ 2 * (β₁ + β₂) := by
    nlinarith
  have hmsq : Real.sqrt (β₁ * β₂) * Real.sqrt (β₁ * β₂) = β₁ * β₂ :=
    Real.mul_self_sqrt hprod.le
  rw [div_le_div_iff₀ hsq hprod]
  calc
    8 * Real.pi ^ 2 * (β₁ * β₂)
        = (8 * Real.pi ^ 2 * Real.sqrt (β₁ * β₂)) * Real.sqrt (β₁ * β₂) := by
          rw [mul_assoc (8 * Real.pi ^ 2), hmsq]
    _ ≤ (4 * Real.pi ^ 2 * (β₁ + β₂)) * Real.sqrt (β₁ * β₂) :=
        mul_le_mul_of_nonneg_right hnum hsq.le

/-- Positivity of `λ(β₁, β₂)` for `β₁, β₂ > 0`. -/
theorem ads3Lambda_pos {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) : 0 < ads3Lambda β₁ β₂ := by
  rw [ads3Lambda_def]; positivity

end KloostermanCorrection

/-! ### Elementary Divisor Bounds and Uniform Pointwise Decay of `f_2` -/

section PointwiseDecay

/-- Subpolynomial bound on the divisor count `d(J) ≤ C₂ J^(1/16)`. -/
theorem card_divisors_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ J : ℕ, 1 ≤ J → (J.divisors.card : ℝ) ≤ C₂ * (J : ℝ) ^ (1 / 16 : ℝ) := by
  rcases TauCeti.exists_pos_card_divisors_le_rpow (by norm_num : (0 : ℝ) < 1 / 16) with
    ⟨C₂, hC₂, hbd⟩
  exact ⟨C₂, hC₂, fun J _ ↦ hbd J⟩

/-- Subpolynomial bound on the prime-factor multiplicity `2^ω(n) ≤ C₁ n^(1/16)`. -/
theorem two_pow_primeFactors_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ n.primeFactors.card ≤ C₁ * (n : ℝ) ^ (1 / 16 : ℝ) := by
  rcases card_divisors_le with ⟨C₁, hC₁, hdiv⟩
  refine ⟨C₁, hC₁, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hle_nat : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn0]
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
        refine Finset.prod_le_prod fun p hp ↦ ?_
        have hpos : 1 ≤ n.factorization p := by
          have hmem : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
          exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
        omega
  have hle_real : (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast hle_nat
  exact hle_real.trans (hdiv n hn)

private lemma exp_neg_le_div_rpow {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) :
    Real.exp (-x) ≤ (γ / x) ^ γ := by
  have h1 : x / γ ≤ Real.exp (x / γ) := by
    have := Real.add_one_le_exp (x / γ)
    linarith
  have h2 : (x / γ) ^ γ ≤ (Real.exp (x / γ)) ^ γ :=
    Real.rpow_le_rpow (div_pos hx hγ).le h1 hγ.le
  have h3 : (Real.exp (x / γ)) ^ γ = Real.exp x := by
    rw [← Real.exp_mul, div_mul_cancel₀ x hγ.ne']
  rw [h3] at h2
  rw [Real.exp_neg, ← inv_div x γ, Real.inv_rpow (div_pos hx hγ).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos hx hγ) γ) h2

private lemma rpow_neg_seven_sixteenths_ads3A_le {n : ℕ} (hn : 1 ≤ n) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (ads3A n β₁ β₂) ^ (-(7 / 16 : ℝ)) ≤
      ((n : ℝ) ^ (1 / 8 : ℝ)) * ((β₁ * β₂) ^ (1 / 16 : ℝ)) := by
  have hA1 : 1 ≤ ads3A n β₁ β₂ := one_le_ads3A n hβ₁ hβ₂
  have hApos : 0 < ads3A n β₁ β₂ := zero_lt_one.trans_le hA1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hprod_pos : 0 < β₁ * β₂ := mul_pos hβ₁ hβ₂
  have hstep1 : (ads3A n β₁ β₂) ^ (-(7 / 16 : ℝ)) ≤ (ads3A n β₁ β₂) ^ (-(1 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have hfrac_pos : 0 < 4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 * β₁ * β₂) := by positivity
  have hstep2 : (ads3A n β₁ β₂) ^ (-(1 / 16 : ℝ)) ≤
      (4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 * β₁ * β₂)) ^ (-(1 / 16 : ℝ)) := by
    rw [Real.rpow_neg hApos.le, Real.rpow_neg hfrac_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hfrac_pos _)
      (Real.rpow_le_rpow hfrac_pos.le (div_le_ads3A n β₁ β₂) (by norm_num))
  have h4pi : 1 ≤ 4 * Real.pi ^ 2 := by
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hstep3 : (4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 * β₁ * β₂)) ^ (-(1 / 16 : ℝ)) ≤
      ((n : ℝ) ^ (1 / 8 : ℝ)) * ((β₁ * β₂) ^ (1 / 16 : ℝ)) := by
    rw [Real.rpow_neg hfrac_pos.le, ← Real.inv_rpow hfrac_pos.le, inv_div]
    have heq : (n : ℝ) ^ 2 * β₁ * β₂ / (4 * Real.pi ^ 2) =
        ((n : ℝ) ^ 2 * (β₁ * β₂)) * (4 * Real.pi ^ 2)⁻¹ := by ring
    rw [heq, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hprod_pos.le]
    have hpi_le : ((4 * Real.pi ^ 2)⁻¹) ^ (1 / 16 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ h4pi) (by norm_num)
    have hnsq : ((n : ℝ) ^ 2) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [hnsq]
    calc
      (n : ℝ) ^ (1 / 8 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ) * ((4 * Real.pi ^ 2)⁻¹) ^ (1 / 16 : ℝ)
          ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hpi_le (by positivity)
      _ = (n : ℝ) ^ (1 / 8 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ) := mul_one _
  exact hstep1.trans (hstep2.trans hstep3)

private lemma exp_ads3_bound {J n : ℕ} (hJ : 1 ≤ J) (hn : 1 ≤ n) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Real.exp (-(ads3Lambda β₁ β₂ * (J : ℝ) /
        ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂))))) ≤
      (J : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) *
        (ads3A n β₁ β₂) ^ (1 / 16 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hA1 : 1 ≤ ads3A n β₁ β₂ := one_le_ads3A n hβ₁ hβ₂
  have hApos : 0 < ads3A n β₁ β₂ := zero_lt_one.trans_le hA1
  have hsqA : 1 ≤ Real.sqrt (ads3A n β₁ β₂) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA1
  have hlam_pos : 0 < ads3Lambda β₁ β₂ := ads3Lambda_pos hβ₁ hβ₂
  have hx_pos : 0 < ads3Lambda β₁ β₂ * (J : ℝ) /
      ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂))) := by positivity
  have hexp := exp_neg_le_div_rpow hx_pos (by norm_num : (0 : ℝ) < 1 / 8)
  have hprod_pos : 0 < β₁ * β₂ := mul_pos hβ₁ hβ₂
  have hbase_le : (1 / 8 : ℝ) / (ads3Lambda β₁ β₂ * (J : ℝ) /
      ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂)))) ≤
      (J : ℝ)⁻¹ * (n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂) * Real.sqrt (β₁ * β₂) := by
    have h1 : 1 + Real.sqrt (ads3A n β₁ β₂) ≤ 2 * Real.sqrt (ads3A n β₁ β₂) := by linarith
    have hlam : 8 * Real.pi ^ 2 / Real.sqrt (β₁ * β₂) ≤ ads3Lambda β₁ β₂ :=
      eight_pi_sq_div_sqrt_le_ads3Lambda hβ₁ hβ₂
    have hdenom_pos : 0 < 8 * Real.pi ^ 2 / Real.sqrt (β₁ * β₂) * (J : ℝ) := by positivity
    have hnum_le : (1 / 8 : ℝ) * ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂))) ≤
        (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂)) := by nlinarith
    rw [div_div_eq_mul_div]
    have hstepB : ((1 / 8 : ℝ) * ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂)))) /
        (ads3Lambda β₁ β₂ * (J : ℝ)) ≤
        ((1 / 4 : ℝ) * ((n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂))) /
          (8 * Real.pi ^ 2 / Real.sqrt (β₁ * β₂) * (J : ℝ)) :=
      div_le_div₀ (by positivity) hnum_le hdenom_pos
        (mul_le_mul_of_nonneg_right hlam hJ_pos.le)
    have hstepC : ((1 / 4 : ℝ) * ((n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂))) /
        (8 * Real.pi ^ 2 / Real.sqrt (β₁ * β₂) * (J : ℝ)) =
        (32 * Real.pi ^ 2)⁻¹ *
          ((J : ℝ)⁻¹ * (n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂) * Real.sqrt (β₁ * β₂)) := by
      have hsqp : Real.sqrt (β₁ * β₂) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hsqp, hpi, hJ_pos.ne']
      ring
    have h32pi : (32 * Real.pi ^ 2)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    calc
      ((1 / 8 : ℝ) * ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂)))) /
          (ads3Lambda β₁ β₂ * (J : ℝ))
          ≤ (32 * Real.pi ^ 2)⁻¹ *
            ((J : ℝ)⁻¹ * (n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂) * Real.sqrt (β₁ * β₂)) :=
        hstepC ▸ hstepB
      _ ≤ 1 * ((J : ℝ)⁻¹ * (n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂) * Real.sqrt (β₁ * β₂)) :=
        mul_le_mul_of_nonneg_right h32pi (by positivity)
      _ = (J : ℝ)⁻¹ * (n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂) * Real.sqrt (β₁ * β₂) :=
        one_mul _
  have hrpow := Real.rpow_le_rpow (by positivity) hbase_le (by norm_num : (0 : ℝ) ≤ 1 / 8)
  refine hexp.trans (hrpow.trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  rw [Real.inv_rpow hJ_pos.le, ← Real.rpow_neg hJ_pos.le]
  rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hApos.le]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hprod_pos.le]
  norm_num

/-- Uniform termwise norm bound for `ads3KloostermanTerm J n β₁ β₂` derived from the composite
Kloosterman bound `Int.norm_kloostermanSum_le_dyadic_two_pow_primeFactors`. -/
theorem exists_norm_ads3KloostermanTerm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ J n : ℕ, 1 ≤ J → 1 ≤ n → ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ →
      ‖ads3KloostermanTerm J n β₁ β₂‖ ≤
        C * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ) *
          ((n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) := by
  rcases two_pow_primeFactors_le with ⟨C₁, hC₁, hpf⟩
  refine ⟨Real.sqrt 2 * C₁, by positivity, fun J n hJ hn β₁ β₂ hβ₁ hβ₂ ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hA1 : 1 ≤ ads3A n β₁ β₂ := one_le_ads3A n hβ₁ hβ₂
  have hApos : 0 < ads3A n β₁ β₂ := zero_lt_one.trans_le hA1
  have hprod_pos : 0 < β₁ * β₂ := mul_pos hβ₁ hβ₂
  rw [ads3KloostermanTerm_def, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
  have hkl : ‖Int.kloostermanSum (J : ℤ) (J : ℤ) n‖ ≤
      Real.sqrt 2 * C₁ * (n : ℝ) ^ (1 / 16 : ℝ) *
        Real.sqrt (Nat.gcd J n) * Real.sqrt n := by
    have hcomp := Int.norm_kloostermanSum_le_dyadic_two_pow_primeFactors hn (J : ℤ) (J : ℤ)
    have hgcd : Int.gcd (J : ℤ) (J : ℤ) = J := by simp [Int.gcd]
    rw [hgcd] at hcomp
    have hdyad : (if 32 ∣ n then Real.sqrt 2 else (1 : ℝ)) ≤ Real.sqrt 2 := by
      split_ifs
      · exact le_rfl
      · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2pf : (2 : ℝ) ^ n.primeFactors.card ≤ C₁ * (n : ℝ) ^ (1 / 16 : ℝ) := hpf n hn
    calc
      ‖Int.kloostermanSum (J : ℤ) (J : ℤ) n‖
          ≤ (if 32 ∣ n then Real.sqrt 2 else 1) * (2 : ℝ) ^ n.primeFactors.card *
              Real.sqrt (Nat.gcd J n) * Real.sqrt n := hcomp
      _ ≤ (Real.sqrt 2 * (C₁ * (n : ℝ) ^ (1 / 16 : ℝ))) *
            Real.sqrt (Nat.gcd J n) * Real.sqrt n := by gcongr
      _ = Real.sqrt 2 * C₁ * (n : ℝ) ^ (1 / 16 : ℝ) *
            Real.sqrt (Nat.gcd J n) * Real.sqrt n := by ring
  have hexp := exp_ads3_bound hJ hn hβ₁ hβ₂
  have hstep1 :
      ((n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂))⁻¹ *
        ‖Int.kloostermanSum (J : ℤ) (J : ℤ) n‖ *
        Real.exp (-(ads3Lambda β₁ β₂ * (J : ℝ) /
          ((n : ℝ) ^ 2 * (1 + Real.sqrt (ads3A n β₁ β₂))))) ≤
      ((n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂))⁻¹ *
        (Real.sqrt 2 * C₁ * (n : ℝ) ^ (1 / 16 : ℝ) *
          Real.sqrt (Nat.gcd J n) * Real.sqrt n) *
        ((J : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) *
          (ads3A n β₁ β₂) ^ (1 / 16 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ)) := by gcongr
  refine hstep1.trans ?_
  have hA_pow : (Real.sqrt (ads3A n β₁ β₂))⁻¹ * (ads3A n β₁ β₂) ^ (1 / 16 : ℝ) =
      (ads3A n β₁ β₂) ^ (-(7 / 16 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hApos.le, ← Real.rpow_add hApos]
    norm_num
  have hn_pow : ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ (1 / 16 : ℝ) * Real.sqrt n *
      (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (-(19 / 16 : ℝ)) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    norm_num
  have hcombine :
      ((n : ℝ) ^ 2 * Real.sqrt (ads3A n β₁ β₂))⁻¹ *
        (Real.sqrt 2 * C₁ * (n : ℝ) ^ (1 / 16 : ℝ) *
          Real.sqrt (Nat.gcd J n) * Real.sqrt n) *
        ((J : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) *
          (ads3A n β₁ β₂) ^ (1 / 16 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ)) =
      (Real.sqrt 2 * C₁) * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 16 : ℝ) *
        (ads3A n β₁ β₂) ^ (-(7 / 16 : ℝ)) *
        ((n : ℝ) ^ (-(19 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) := by
    rw [mul_inv, ← hA_pow, ← hn_pow]; ring
  rw [hcombine]
  have hA_bd := rpow_neg_seven_sixteenths_ads3A_le hn hβ₁ hβ₂
  have hstep2 :
      (Real.sqrt 2 * C₁) * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 16 : ℝ) *
        (ads3A n β₁ β₂) ^ (-(7 / 16 : ℝ)) *
        ((n : ℝ) ^ (-(19 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) ≤
      (Real.sqrt 2 * C₁) * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 16 : ℝ) *
        ((n : ℝ) ^ (1 / 8 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ)) *
        ((n : ℝ) ^ (-(19 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) := by gcongr
  refine hstep2.trans_eq ?_
  have hβ_pow : (β₁ * β₂) ^ (1 / 16 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ) =
      (β₁ * β₂) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hprod_pos]; norm_num
  have hn_pow2 : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (-(19 / 16 : ℝ)) =
      (n : ℝ) ^ (-(17 / 16 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc
    (Real.sqrt 2 * C₁) * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 16 : ℝ) *
        ((n : ℝ) ^ (1 / 8 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ)) *
        ((n : ℝ) ^ (-(19 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n))
        = (Real.sqrt 2 * C₁) * (J : ℝ) ^ (-(1 / 8 : ℝ)) *
            ((β₁ * β₂) ^ (1 / 16 : ℝ) * (β₁ * β₂) ^ (1 / 16 : ℝ)) *
            (((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (-(19 / 16 : ℝ))) *
              Real.sqrt (Nat.gcd J n)) := by ring
    _ = Real.sqrt 2 * C₁ * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ) *
          ((n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) := by
      rw [hβ_pow, hn_pow2]

private lemma summable_gcd_rpow_and_tsum_le {J : ℕ} (hJ : 1 ≤ J) :
    Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) ∧
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else
          (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) ≤
        (J.divisors.card : ℝ) * ∑' m : ℕ, (m : ℝ) ^ (-(17 / 16 : ℝ)) := by
  have hp_sum : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(17 / 16 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let h : ℕ → ℕ → ℝ := fun g n ↦
    if n ≠ 0 ∧ g ∣ n then (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (g : ℝ) else 0
  have hh_nonneg : ∀ g n, 0 ≤ h g n := by
    intro g n; dsimp only [h]; split_ifs <;> positivity
  have hh_comp_le : ∀ g ∈ J.divisors, ∀ m : ℕ,
      h g (g * m) ≤ (m : ℝ) ^ (-(17 / 16 : ℝ)) := by
    intro g hg m
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
    have hg_real : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    dsimp only [h]
    split_ifs with hcond
    · have hm0 : m ≠ 0 := fun hm ↦ hcond.1 (by simp [hm])
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hg_rpos : (0 : ℝ) < (g : ℝ) := by positivity
      rw [Nat.cast_mul, Real.mul_rpow hg_rpos.le hm_pos.le]
      have hgle : (g : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (g : ℝ) ≤ 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg_rpos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hg_real (by norm_num)
      calc
        (g : ℝ) ^ (-(17 / 16 : ℝ)) * (m : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (g : ℝ)
            = ((g : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (g : ℝ)) * (m : ℝ) ^ (-(17 / 16 : ℝ)) :=
          by ring
        _ ≤ 1 * (m : ℝ) ^ (-(17 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_right hgle (by positivity)
        _ = (m : ℝ) ^ (-(17 / 16 : ℝ)) := one_mul _
    · positivity
  have hh_sum : ∀ g ∈ J.divisors, Summable (h g) ∧
      (∑' n : ℕ, h g n) ≤ ∑' m : ℕ, (m : ℝ) ^ (-(17 / 16 : ℝ)) := by
    intro g hg
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
    have hinj : Function.Injective (fun m : ℕ ↦ g * m) :=
      mul_right_injective₀ hg_pos.ne'
    have hsupp : ∀ n ∉ Set.range (fun m : ℕ ↦ g * m), h g n = 0 := by
      intro n hn
      dsimp only [h]
      split_ifs with hcond
      · rcases hcond.2 with ⟨m, rfl⟩
        exact (hn ⟨m, rfl⟩).elim
      · rfl
    have hcomp_sum : Summable (fun m : ℕ ↦ h g (g * m)) :=
      hp_sum.of_nonneg_of_le (fun m ↦ hh_nonneg g (g * m)) (hh_comp_le g hg)
    have hgs : Summable (h g) := (hinj.summable_iff hsupp).mp hcomp_sum
    refine ⟨hgs, ?_⟩
    rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hsupp)]
    exact hcomp_sum.tsum_le_tsum (hh_comp_le g hg) hp_sum
  have hsum_fin : Summable (fun n : ℕ ↦ ∑ g ∈ J.divisors, h g n) :=
    summable_sum fun g hg ↦ (hh_sum g hg).1
  have hdom : ∀ n : ℕ,
      (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) ≤
        ∑ g ∈ J.divisors, h g n := by
    intro n
    split_ifs with hn0
    · exact Finset.sum_nonneg fun g _ ↦ hh_nonneg g n
    · have hmem : Nat.gcd J n ∈ J.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left J n, by omega⟩
      have hsingle : h (Nat.gcd J n) n =
          (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n) := by
        dsimp only [h]
        exact ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hn0, Nat.gcd_dvd_right J n⟩).elim
      rw [← hsingle]
      exact Finset.single_le_sum (fun g _ ↦ hh_nonneg g n) hmem
  have hf_nonneg : ∀ n : ℕ, 0 ≤ (if n = 0 then (0 : ℝ) else
      (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) := by
    intro n; split_ifs <;> positivity
  have hf_sum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
      (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) :=
    hsum_fin.of_nonneg_of_le hf_nonneg hdom
  refine ⟨hf_sum, ?_⟩
  calc
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else
        (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n))
        ≤ ∑' n : ℕ, ∑ g ∈ J.divisors, h g n := hf_sum.tsum_le_tsum hdom hsum_fin
    _ = ∑ g ∈ J.divisors, ∑' n : ℕ, h g n :=
        Summable.tsum_finsetSum fun g hg ↦ (hh_sum g hg).1
    _ ≤ ∑ _g ∈ J.divisors, ∑' m : ℕ, (m : ℝ) ^ (-(17 / 16 : ℝ)) :=
        Finset.sum_le_sum fun g hg ↦ (hh_sum g hg).2
    _ = (J.divisors.card : ℝ) * ∑' m : ℕ, (m : ℝ) ^ (-(17 / 16 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Absolute summability of the Kloosterman series defining `ads3F2 J β₁ β₂`. -/
theorem summable_norm_ads3KloostermanTerm {J : ℕ} (hJ : 1 ≤ J) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Summable (fun n : ℕ ↦ ‖if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n β₁ β₂‖) := by
  rcases exists_norm_ads3KloostermanTerm_le with ⟨C, hC, hterm⟩
  have hgcd_sum := (summable_gcd_rpow_and_tsum_le hJ).1
  refine (hgcd_sum.mul_left
      (C * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ))).of_nonneg_of_le
      (fun n ↦ norm_nonneg _) fun n ↦ ?_
  split_ifs with hn0
  · simp
  · exact hterm J n hJ (Nat.pos_of_ne_zero hn0) β₁ β₂ hβ₁ hβ₂

/-- Summability of the Kloosterman series defining `ads3F2 J β₁ β₂`. -/
theorem summable_ads3KloostermanTerm {J : ℕ} (hJ : 1 ≤ J) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Summable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n β₁ β₂) :=
  (summable_norm_ads3KloostermanTerm hJ hβ₁ hβ₂).of_norm

/-- Global uniform decay bound `‖f_2(J; β₁, β₂)‖ ≤ C * J^(-1/16) * (β₁ β₂)^(-3/8)` for all
`J ≥ 1` and `β₁, β₂ > 0`. -/
theorem exists_norm_ads3F2_le :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 1 ≤ J → ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ →
      ‖ads3F2 J β₁ β₂‖ ≤
        C * (J : ℝ) ^ (-(1 / 16 : ℝ)) * (β₁ * β₂) ^ (-(3 / 8 : ℝ)) := by
  rcases exists_norm_ads3KloostermanTerm_le with ⟨C_term, hC_term, hterm⟩
  rcases card_divisors_le with ⟨C₂, hC₂, hdiv⟩
  set Z : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(17 / 16 : ℝ))
  have hZ_pos : 0 < Z := by
    have hsum : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(17 / 16 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have h1 : (1 : ℝ) ≤ Z := by
      have := hsum.le_tsum 1 (fun m _ ↦ by positivity)
      simpa using this
    linarith
  refine ⟨Real.pi * C_term * C₂ * Z, by positivity, fun J hJ β₁ β₂ hβ₁ hβ₂ ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hprod_pos : 0 < β₁ * β₂ := mul_pos hβ₁ hβ₂
  rw [ads3F2_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_sum := summable_norm_ads3KloostermanTerm hJ hβ₁ hβ₂
  have hgcd := summable_gcd_rpow_and_tsum_le hJ
  have htsum_bd :
      ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n β₁ β₂‖ ≤
        C_term * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ) *
          ((J.divisors.card : ℝ) * Z) := by
    calc
      ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n β₁ β₂‖
          ≤ ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n β₁ β₂‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (C_term * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ)) *
            (if n = 0 then (0 : ℝ) else
              (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) := by
        refine hnorm_sum.tsum_le_tsum (fun n ↦ ?_) (hgcd.1.mul_left _)
        split_ifs with hn0
        · simp
        · exact hterm J n hJ (Nat.pos_of_ne_zero hn0) β₁ β₂ hβ₁ hβ₂
      _ = (C_term * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ)) *
            ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
              (n : ℝ) ^ (-(17 / 16 : ℝ)) * Real.sqrt (Nat.gcd J n)) := tsum_mul_left
      _ ≤ (C_term * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ)) *
            ((J.divisors.card : ℝ) * Z) :=
        mul_le_mul_of_nonneg_left hgcd.2 (by positivity)
  have hdiv_bd : (J.divisors.card : ℝ) ≤ C₂ * (J : ℝ) ^ (1 / 16 : ℝ) := hdiv J hJ
  have hstep1 :
      Real.pi / Real.sqrt (β₁ * β₂) *
        ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n β₁ β₂‖ ≤
      Real.pi / Real.sqrt (β₁ * β₂) *
        (C_term * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ) *
          (C₂ * (J : ℝ) ^ (1 / 16 : ℝ) * Z)) := by
    have hmul : C_term * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ) *
        ((J.divisors.card : ℝ) * Z) ≤
        C_term * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ) *
          (C₂ * (J : ℝ) ^ (1 / 16 : ℝ) * Z) := by gcongr
    exact mul_le_mul_of_nonneg_left (htsum_bd.trans hmul) (by positivity)
  refine hstep1.trans_eq ?_
  have hJ_pow : (J : ℝ) ^ (-(1 / 8 : ℝ)) * (J : ℝ) ^ (1 / 16 : ℝ) =
      (J : ℝ) ^ (-(1 / 16 : ℝ)) := by
    rw [← Real.rpow_add hJ_pos]; norm_num
  have hβ_pow : (Real.sqrt (β₁ * β₂))⁻¹ * (β₁ * β₂) ^ (1 / 8 : ℝ) =
      (β₁ * β₂) ^ (-(3 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hprod_pos.le, ← Real.rpow_add hprod_pos]
    norm_num
  rw [div_eq_mul_inv]
  calc
    Real.pi * (Real.sqrt (β₁ * β₂))⁻¹ *
        (C_term * (J : ℝ) ^ (-(1 / 8 : ℝ)) * (β₁ * β₂) ^ (1 / 8 : ℝ) *
          (C₂ * (J : ℝ) ^ (1 / 16 : ℝ) * Z))
        = (Real.pi * C_term * C₂ * Z) *
            ((J : ℝ) ^ (-(1 / 8 : ℝ)) * (J : ℝ) ^ (1 / 16 : ℝ)) *
            ((Real.sqrt (β₁ * β₂))⁻¹ * (β₁ * β₂) ^ (1 / 8 : ℝ)) := by ring
    _ = Real.pi * C_term * C₂ * Z * (J : ℝ) ^ (-(1 / 16 : ℝ)) *
          (β₁ * β₂) ^ (-(3 / 8 : ℝ)) := by
      rw [hJ_pow, hβ_pow]

/-- Big-`O` pointwise polynomial decay `f_2(J; β₁, β₂) = O(J^(-1/16))` as `J → ∞`. -/
theorem isBigO_ads3F2 {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (fun J : ℕ ↦ ads3F2 J β₁ β₂) =O[atTop] (fun J : ℕ ↦ (J : ℝ) ^ (-(1 / 16 : ℝ))) := by
  rcases exists_norm_ads3F2_le with ⟨C, _, hbd⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * (β₁ * β₂) ^ (-(3 / 8 : ℝ)), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with J hJ
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hJ_pos.le _)]
  calc
    ‖ads3F2 J β₁ β₂‖ ≤ C * (J : ℝ) ^ (-(1 / 16 : ℝ)) * (β₁ * β₂) ^ (-(3 / 8 : ℝ)) :=
      hbd J hJ β₁ β₂ hβ₁ hβ₂
    _ = C * (β₁ * β₂) ^ (-(3 / 8 : ℝ)) * (J : ℝ) ^ (-(1 / 16 : ℝ)) := by ring

/-- Pointwise vanishing `f_2(J; β₁, β₂) → 0` as `J → ∞` for fixed `β₁, β₂ > 0`. -/
theorem tendsto_ads3F2_zero {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Tendsto (fun J : ℕ ↦ ads3F2 J β₁ β₂) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun J : ℕ ↦ (J : ℝ) ^ (-(1 / 16 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
  exact (isBigO_ads3F2 hβ₁ hβ₂).trans_tendsto hrpow

/-- Large-`J` reduction of the rescaled spin-`J` Fourier mode `e^((β₁ + β₂) J) F_{J, J}(β₁, β₂)`
to the JT gravity double-trumpet amplitude `f_DT(β₁, β₂)`. -/
theorem tendsto_exp_mul_ads3FourierMode {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Tendsto (fun J : ℕ ↦
        ((Real.exp ((β₁ + β₂) * (J : ℝ)) : ℝ) : ℂ) * ads3FourierMode J β₁ β₂)
      atTop (𝓝 (jtDoubleTrumpet β₁ β₂ : ℂ)) := by
  have heq : (fun J : ℕ ↦
      ((Real.exp ((β₁ + β₂) * (J : ℝ)) : ℝ) : ℂ) * ads3FourierMode J β₁ β₂) =
      (fun J : ℕ ↦ (jtDoubleTrumpet β₁ β₂ : ℂ) + ads3F2 J β₁ β₂) := by
    ext J
    rw [ads3FourierMode_def, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  rw [heq]
  simpa using (tendsto_const_nhds (x := (jtDoubleTrumpet β₁ β₂ : ℂ))).add
    (tendsto_ads3F2_zero hβ₁ hβ₂)

end PointwiseDecay

/-! ### Baby-Universe Propagator Remainder and Large-`J` Reduction to JT Gravity -/

section PropagatorDecay

/-- Regularized pure AdS₃ baby-universe propagator remainder `g̃_reg(δ, J; a₁, a₂)` for `a_s = -Ê_s`
and `δ > 3/8`; the case `δ = 1` is the exact unregularized resolvent two-point correlator
`∂_{Ê₁} ∂_{Ê₂} g̃(J; Ê₁, Ê₂)`. -/
noncomputable def ads3TildeGReg (δ : ℝ) (J : ℕ) (a₁ a₂ : ℝ) : ℂ :=
  ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    (((p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
      ads3F2 J p.1 p.2

/-- Definitional expansion of `ads3TildeGReg`. -/
theorem ads3TildeGReg_def (δ : ℝ) (J : ℕ) (a₁ a₂ : ℝ) :
    ads3TildeGReg δ J a₁ a₂ =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        (((p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
          ads3F2 J p.1 p.2 := by rfl

/-- UV-cutoff pure AdS₃ baby-universe propagator remainder `g̃_ε(J; a₁, a₂)` integrated over
`(ε, ∞) × (ε, ∞)`. -/
noncomputable def ads3TildeGCutoff (ε : ℝ) (J : ℕ) (a₁ a₂ : ℝ) : ℂ :=
  ∫ p in Ioi ε ×ˢ Ioi ε,
    (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) * ads3F2 J p.1 p.2

/-- Definitional expansion of `ads3TildeGCutoff`. -/
theorem ads3TildeGCutoff_def (ε : ℝ) (J : ℕ) (a₁ a₂ : ℝ) :
    ads3TildeGCutoff ε J a₁ a₂ =
      ∫ p in Ioi ε ×ˢ Ioi ε,
        (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) * ads3F2 J p.1 p.2 := by rfl

/-- UV-cutoff full spin-`J` pure AdS₃ baby-universe propagator `g_ε(J; E₁, E₂)` integrated over
`(ε, ∞) × (ε, ∞)`. -/
noncomputable def ads3PropagatorCutoff (ε : ℝ) (J : ℕ) (E₁ E₂ : ℝ) : ℂ :=
  ∫ p in Ioi ε ×ˢ Ioi ε,
    (((p.1 * p.2)⁻¹ * Real.exp (p.1 * E₁ + p.2 * E₂) : ℝ) : ℂ) *
      ads3FourierMode J p.1 p.2

/-- Definitional expansion of `ads3PropagatorCutoff`. -/
theorem ads3PropagatorCutoff_def (ε : ℝ) (J : ℕ) (E₁ E₂ : ℝ) :
    ads3PropagatorCutoff ε J E₁ E₂ =
      ∫ p in Ioi ε ×ˢ Ioi ε,
        (((p.1 * p.2)⁻¹ * Real.exp (p.1 * E₁ + p.2 * E₂) : ℝ) : ℂ) *
          ads3FourierMode J p.1 p.2 := by rfl

/-- UV-cutoff JT double-trumpet baby-universe propagator `g_{DT, ε}(a₁, a₂)` integrated over
`(ε, ∞) × (ε, ∞)` with `a_s = -Ê_s > 0`. -/
noncomputable def jtPropagatorCutoff (ε : ℝ) (a₁ a₂ : ℝ) : ℂ :=
  ∫ p in Ioi ε ×ˢ Ioi ε,
    (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
      (jtDoubleTrumpet p.1 p.2 : ℂ)

/-- Definitional expansion of `jtPropagatorCutoff`. -/
theorem jtPropagatorCutoff_def (ε : ℝ) (a₁ a₂ : ℝ) :
    jtPropagatorCutoff ε a₁ a₂ =
      ∫ p in Ioi ε ×ˢ Ioi ε,
        (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
          (jtDoubleTrumpet p.1 p.2 : ℂ) := by rfl

private lemma measurable_ads3KloostermanTerm (J n : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ ads3KloostermanTerm J n p.1 p.2) := by
  unfold ads3KloostermanTerm ads3A ads3Lambda
  fun_prop

private lemma aestronglyMeasurable_ads3F2_on {J : ℕ} (hJ : 1 ≤ J) {s : Set (ℝ × ℝ)}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ads3F2 J p.1 p.2) (volume.restrict s) := by
  have hpre : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      ((Real.pi / Real.sqrt (p.1 * p.2) : ℝ) : ℂ)) (volume.restrict s) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      ((Real.pi / Real.sqrt (p.1 * p.2) : ℝ) : ℂ)).aestronglyMeasurable
  have htsum : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n p.1 p.2)
      (volume.restrict s) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N p ↦ ∑ n ∈ Finset.range N,
        if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n p.1 p.2)
      (fun N ↦ ?_) ?_
    · refine (Finset.measurable_sum _ fun n _ ↦ ?_).aestronglyMeasurable
      split_ifs with hn0
      · exact measurable_const
      · exact measurable_ads3KloostermanTerm J n
    · filter_upwards [ae_restrict_mem hs_meas] with p hp
      have hp' := hs_sub hp
      exact (summable_ads3KloostermanTerm hJ hp'.1 hp'.2).hasSum.tendsto_sum_nat
  have hmul := hpre.mul htsum
  have hfun : (fun p : ℝ × ℝ ↦ ads3F2 J p.1 p.2) =
      (fun p : ℝ × ℝ ↦ ((Real.pi / Real.sqrt (p.1 * p.2) : ℝ) : ℂ)) *
        (fun p : ℝ × ℝ ↦ ∑' n : ℕ, if n = 0 then (0 : ℂ) else ads3KloostermanTerm J n p.1 p.2) := by
    ext p; exact ads3F2_def J p.1 p.2
  rwa [hfun]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * Real.exp (-a * t)) (Ioi 0) := by
  have hgam : Integrable ((Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x) * x ^ (r - 1))) :=
    (Real.GammaIntegral_convergent hr).integrable_indicator measurableSet_Ioi
  have hcomp : Integrable
      (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x) * x ^ (r - 1)) (a * t)) :=
    hgam.comp_mul_left' ha.ne'
  have hind : Integrable
      ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (r - 1))) := by
    refine hcomp.congr (.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · have hat : 0 < a * t := mul_pos ha ht
      simp [Set.indicator_of_mem, Set.mem_Ioi, ht, hat]
    · have hat : ¬ 0 < a * t := fun h ↦ ht (pos_of_mul_pos_right h ha.le)
      simp [Set.indicator_of_notMem, Set.mem_Ioi, ht, hat]
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (r - 1)) (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp hind
  have hconst : IntegrableOn
      (fun t : ℝ ↦ (a ^ (r - 1))⁻¹ * (Real.exp (-(a * t)) * (a * t) ^ (r - 1))) (Ioi 0) :=
    hscale.const_mul _
  refine hconst.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht_pos : 0 < t := ht
  dsimp only
  rw [Real.mul_rpow ha.le ht_pos.le, neg_mul]
  have ha_ne : a ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp [ha_ne]

private lemma norm_ads3TildeGReg_integrand_le {δ a₁ a₂ C : ℝ} {J : ℕ} (hJ : 1 ≤ J)
    (hbd : ∀ J : ℕ, 1 ≤ J → ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ →
      ‖ads3F2 J β₁ β₂‖ ≤ C * (J : ℝ) ^ (-(1 / 16 : ℝ)) * (β₁ * β₂) ^ (-(3 / 8 : ℝ)))
    {p : ℝ × ℝ} (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
    ‖(((p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
        ads3F2 J p.1 p.2‖ ≤
      C * (J : ℝ) ^ (-(1 / 16 : ℝ)) *
        ((p.1 ^ (δ - 11 / 8) * Real.exp (-a₁ * p.1)) *
          (p.2 ^ (δ - 11 / 8) * Real.exp (-a₂ * p.2))) := by
  have hp1 : 0 < p.1 := hp.1
  have hp2 : 0 < p.2 := hp.2
  have hprod_pos : 0 < p.1 * p.2 := mul_pos hp1 hp2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    (p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) * ‖ads3F2 J p.1 p.2‖
        ≤ (p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) *
          (C * (J : ℝ) ^ (-(1 / 16 : ℝ)) * (p.1 * p.2) ^ (-(3 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hbd J hJ p.1 p.2 hp1 hp2) (by positivity)
    _ = C * (J : ℝ) ^ (-(1 / 16 : ℝ)) *
          ((p.1 ^ (δ - 11 / 8) * Real.exp (-a₁ * p.1)) *
            (p.2 ^ (δ - 11 / 8) * Real.exp (-a₂ * p.2))) := by
      rw [sub_eq_add_neg (-a₁ * p.1), Real.exp_add, ← neg_mul]
      have hrp : (p.1 * p.2) ^ (δ - 1) * (p.1 * p.2) ^ (-(3 / 8 : ℝ)) =
          p.1 ^ (δ - 11 / 8) * p.2 ^ (δ - 11 / 8) := by
        rw [← Real.rpow_add hprod_pos, Real.mul_rpow hp1.le hp2.le]
        ring_nf
      calc
        (p.1 * p.2) ^ (δ - 1) * (Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2)) *
            (C * (J : ℝ) ^ (-(1 / 16 : ℝ)) * (p.1 * p.2) ^ (-(3 / 8 : ℝ)))
            = C * (J : ℝ) ^ (-(1 / 16 : ℝ)) *
                ((p.1 * p.2) ^ (δ - 1) * (p.1 * p.2) ^ (-(3 / 8 : ℝ))) *
                Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2) := by ring
        _ = C * (J : ℝ) ^ (-(1 / 16 : ℝ)) *
              ((p.1 ^ (δ - 11 / 8) * Real.exp (-a₁ * p.1)) *
                (p.2 ^ (δ - 11 / 8) * Real.exp (-a₂ * p.2))) := by
          rw [hrp]; ring

private lemma integrableOn_prod_rpow_exp {δ a₁ a₂ : ℝ} (hδ : 3 / 8 < δ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        (p.1 ^ (δ - 11 / 8) * Real.exp (-a₁ * p.1)) *
          (p.2 ^ (δ - 11 / 8) * Real.exp (-a₂ * p.2)))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  have heq_exp : δ - 3 / 8 - 1 = δ - 11 / 8 := by ring
  have hh₁ : IntegrableOn (fun t : ℝ ↦ t ^ (δ - 11 / 8) * Real.exp (-a₁ * t)) (Ioi 0) := by
    simpa only [heq_exp] using
      integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < δ - 3 / 8) ha₁
  have hh₂ : IntegrableOn (fun t : ℝ ↦ t ^ (δ - 11 / 8) * Real.exp (-a₂ * t)) (Ioi 0) := by
    simpa only [heq_exp] using
      integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < δ - 3 / 8) ha₂
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hh₁.mul_prod hh₂

/-- Integrability of the integrand of `ads3TildeGReg δ J a₁ a₂` on `(0, ∞) × (0, ∞)` for
`δ > 3/8`, `a₁, a₂ > 0`, `J ≥ 1`. -/
theorem integrableOn_ads3TildeGReg_integrand {δ a₁ a₂ : ℝ} (hδ : 3 / 8 < δ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {J : ℕ} (hJ : 1 ≤ J) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        (((p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
          ads3F2 J p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  rcases exists_norm_ads3F2_le with ⟨C, _, hbd⟩
  have hdom := (integrableOn_prod_rpow_exp hδ ha₁ ha₂).const_mul (C * (J : ℝ) ^ (-(1 / 16 : ℝ)))
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (((p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
        ads3F2 J p.1 p.2) (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (((p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        (((p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ)).aestronglyMeasurable
    exact h1.mul (aestronglyMeasurable_ads3F2_on hJ
      (measurableSet_Ioi.prod measurableSet_Ioi) Subset.rfl)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  exact norm_ads3TildeGReg_integrand_le hJ hbd hp

/-- Explicit polynomial decay bound `‖g̃_reg(δ, J; a₁, a₂)‖ ≤ K * J^(-1/16)` for all `J ≥ 1`
whenever `δ > 3/8` and `a₁, a₂ > 0`. -/
theorem exists_norm_ads3TildeGReg_le {δ a₁ a₂ : ℝ} (hδ : 3 / 8 < δ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ J : ℕ, 1 ≤ J →
      ‖ads3TildeGReg δ J a₁ a₂‖ ≤ K * (J : ℝ) ^ (-(1 / 16 : ℝ)) := by
  rcases exists_norm_ads3F2_le with ⟨C, hC, hbd⟩
  have hprod := integrableOn_prod_rpow_exp hδ ha₁ ha₂
  set I : ℝ := ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    (p.1 ^ (δ - 11 / 8) * Real.exp (-a₁ * p.1)) *
      (p.2 ^ (δ - 11 / 8) * Real.exp (-a₂ * p.2))
  have hI_nonneg : 0 ≤ I := by
    refine setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    positivity
  refine ⟨C * I + 1, by positivity, fun J hJ ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  rw [ads3TildeGReg_def]
  have hint := integrableOn_ads3TildeGReg_integrand hδ ha₁ ha₂ hJ
  have hdom := hprod.const_mul (C * (J : ℝ) ^ (-(1 / 16 : ℝ)))
  have hstep1 :
      ‖∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          (((p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
            ads3F2 J p.1 p.2‖ ≤
      C * (J : ℝ) ^ (-(1 / 16 : ℝ)) * I := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hint.norm hdom ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    exact norm_ads3TildeGReg_integrand_le hJ hbd hp
  calc
    ‖∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        (((p.1 * p.2) ^ (δ - 1) * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
          ads3F2 J p.1 p.2‖
        ≤ C * (J : ℝ) ^ (-(1 / 16 : ℝ)) * I := hstep1
    _ = C * I * (J : ℝ) ^ (-(1 / 16 : ℝ)) := by ring
    _ ≤ (C * I + 1) * (J : ℝ) ^ (-(1 / 16 : ℝ)) := by
      have hr : 0 ≤ (J : ℝ) ^ (-(1 / 16 : ℝ)) := Real.rpow_nonneg hJ_pos.le _
      nlinarith

/-- Big-`O` polynomial decay `g̃_reg(δ, J; a₁, a₂) = O(J^(-1/16))` as `J → ∞`. -/
theorem isBigO_ads3TildeGReg {δ a₁ a₂ : ℝ} (hδ : 3 / 8 < δ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (fun J : ℕ ↦ ads3TildeGReg δ J a₁ a₂) =O[atTop] (fun J : ℕ ↦ (J : ℝ) ^ (-(1 / 16 : ℝ))) := by
  rcases exists_norm_ads3TildeGReg_le hδ ha₁ ha₂ with ⟨K, _, hbd⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with J hJ
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hJ_pos.le _)]
  exact hbd J hJ

/-- Vanishing `g̃_reg(δ, J; a₁, a₂) → 0` as `J → ∞` for every `δ > 3/8` and `a₁, a₂ > 0`. -/
theorem tendsto_ads3TildeGReg_zero {δ a₁ a₂ : ℝ} (hδ : 3 / 8 < δ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Tendsto (fun J : ℕ ↦ ads3TildeGReg δ J a₁ a₂) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun J : ℕ ↦ (J : ℝ) ^ (-(1 / 16 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
  exact (isBigO_ads3TildeGReg hδ ha₁ ha₂).trans_tendsto hrpow

/-- Vanishing of the unregularized (`δ = 1`) resolvent two-point remainder as `J → ∞`. -/
theorem tendsto_ads3TildeGReg_one_zero {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Tendsto (fun J : ℕ ↦ ads3TildeGReg 1 J a₁ a₂) atTop (𝓝 0) :=
  tendsto_ads3TildeGReg_zero (by norm_num) ha₁ ha₂

private lemma integrableOn_prod_exp_Ioi {ε a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2))
      (Ioi ε ×ˢ Ioi ε) := by
  have he₁ : IntegrableOn (fun t : ℝ ↦ Real.exp (-a₁ * t)) (Ioi ε) :=
    integrableOn_exp_mul_Ioi (by linarith) ε
  have he₂ : IntegrableOn (fun t : ℝ ↦ Real.exp (-a₂ * t)) (Ioi ε) :=
    integrableOn_exp_mul_Ioi (by linarith) ε
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact he₁.mul_prod he₂

private lemma norm_ads3TildeGCutoff_integrand_le {ε a₁ a₂ C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    {J : ℕ} (hJ : 1 ≤ J)
    (hbd : ∀ J : ℕ, 1 ≤ J → ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ →
      ‖ads3F2 J β₁ β₂‖ ≤ C * (J : ℝ) ^ (-(1 / 16 : ℝ)) * (β₁ * β₂) ^ (-(3 / 8 : ℝ)))
    {p : ℝ × ℝ} (hp : p ∈ Ioi ε ×ˢ Ioi ε) :
    ‖(((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) * ads3F2 J p.1 p.2‖ ≤
      (C * (ε * ε) ^ (-(11 / 8 : ℝ)) * (J : ℝ) ^ (-(1 / 16 : ℝ))) *
        (Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2)) := by
  have hp1 : ε < p.1 := hp.1
  have hp2 : ε < p.2 := hp.2
  have hp1_pos : 0 < p.1 := hε.trans hp1
  have hp2_pos : 0 < p.2 := hε.trans hp2
  have hprod_pos : 0 < p.1 * p.2 := mul_pos hp1_pos hp2_pos
  have hε_prod : ε * ε ≤ p.1 * p.2 := mul_le_mul hp1.le hp2.le hε.le hp1_pos.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpow_le : (p.1 * p.2)⁻¹ * (p.1 * p.2) ^ (-(3 / 8 : ℝ)) ≤
      (ε * ε) ^ (-(11 / 8 : ℝ)) := by
    have heq : (p.1 * p.2)⁻¹ * (p.1 * p.2) ^ (-(3 / 8 : ℝ)) =
        (p.1 * p.2) ^ (-(11 / 8 : ℝ)) := by
      rw [← Real.rpow_neg_one (p.1 * p.2), ← Real.rpow_add hprod_pos]
      norm_num
    rw [heq, Real.rpow_neg hprod_pos.le, Real.rpow_neg (mul_pos hε hε).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hε hε) _)
      (Real.rpow_le_rpow (mul_pos hε hε).le hε_prod (by norm_num))
  calc
    (p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) * ‖ads3F2 J p.1 p.2‖
        ≤ (p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) *
          (C * (J : ℝ) ^ (-(1 / 16 : ℝ)) * (p.1 * p.2) ^ (-(3 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hbd J hJ p.1 p.2 hp1_pos hp2_pos) (by positivity)
    _ = C * ((p.1 * p.2)⁻¹ * (p.1 * p.2) ^ (-(3 / 8 : ℝ))) * (J : ℝ) ^ (-(1 / 16 : ℝ)) *
          (Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2)) := by
      rw [sub_eq_add_neg (-a₁ * p.1), Real.exp_add, ← neg_mul]; ring
    _ ≤ C * (ε * ε) ^ (-(11 / 8 : ℝ)) * (J : ℝ) ^ (-(1 / 16 : ℝ)) *
          (Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2)) := by gcongr

/-- Integrability of the UV-cutoff remainder integrand on `(ε, ∞) × (ε, ∞)` for `ε, a₁, a₂ > 0`
and `J ≥ 1`. -/
theorem integrableOn_ads3TildeGCutoff_integrand {ε a₁ a₂ : ℝ} (hε : 0 < ε)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {J : ℕ} (hJ : 1 ≤ J) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) * ads3F2 J p.1 p.2)
      (Ioi ε ×ˢ Ioi ε) := by
  rcases exists_norm_ads3F2_le with ⟨C, hC, hbd⟩
  have hdom := (integrableOn_prod_exp_Ioi (ε := ε) ha₁ ha₂).const_mul
    (C * (ε * ε) ^ (-(11 / 8 : ℝ)) * (J : ℝ) ^ (-(1 / 16 : ℝ)))
  have hsub : Ioi ε ×ˢ Ioi ε ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    prod_mono (Ioi_subset_Ioi hε.le) (Ioi_subset_Ioi hε.le)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) * ads3F2 J p.1 p.2)
      (volume.restrict (Ioi ε ×ˢ Ioi ε)) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ))
        (volume.restrict (Ioi ε ×ˢ Ioi ε)) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ)).aestronglyMeasurable
    exact h1.mul (aestronglyMeasurable_ads3F2_on hJ
      (measurableSet_Ioi.prod measurableSet_Ioi) hsub)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  exact norm_ads3TildeGCutoff_integrand_le hε hC.le hJ hbd hp

/-- Explicit polynomial decay bound `‖g̃_ε(J; a₁, a₂)‖ ≤ K' * J^(-1/16)` for all `J ≥ 1`
whenever `ε, a₁, a₂ > 0`. -/
theorem exists_norm_ads3TildeGCutoff_le {ε a₁ a₂ : ℝ} (hε : 0 < ε)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ J : ℕ, 1 ≤ J →
      ‖ads3TildeGCutoff ε J a₁ a₂‖ ≤ K * (J : ℝ) ^ (-(1 / 16 : ℝ)) := by
  rcases exists_norm_ads3F2_le with ⟨C, hC, hbd⟩
  have hprod := integrableOn_prod_exp_Ioi (ε := ε) ha₁ ha₂
  set I : ℝ := ∫ p in Ioi ε ×ˢ Ioi ε, Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2)
  have hI_nonneg : 0 ≤ I := setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi)
    fun _ _ ↦ by positivity
  refine ⟨C * (ε * ε) ^ (-(11 / 8 : ℝ)) * I + 1, by positivity, fun J hJ ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  rw [ads3TildeGCutoff_def]
  have hint := integrableOn_ads3TildeGCutoff_integrand hε ha₁ ha₂ hJ
  have hdom := hprod.const_mul (C * (ε * ε) ^ (-(11 / 8 : ℝ)) * (J : ℝ) ^ (-(1 / 16 : ℝ)))
  have hstep1 :
      ‖∫ p in Ioi ε ×ˢ Ioi ε,
          (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) * ads3F2 J p.1 p.2‖ ≤
      C * (ε * ε) ^ (-(11 / 8 : ℝ)) * (J : ℝ) ^ (-(1 / 16 : ℝ)) * I := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hint.norm hdom ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    exact norm_ads3TildeGCutoff_integrand_le hε hC.le hJ hbd hp
  calc
    ‖∫ p in Ioi ε ×ˢ Ioi ε,
        (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) * ads3F2 J p.1 p.2‖
        ≤ C * (ε * ε) ^ (-(11 / 8 : ℝ)) * (J : ℝ) ^ (-(1 / 16 : ℝ)) * I := hstep1
    _ = C * (ε * ε) ^ (-(11 / 8 : ℝ)) * I * (J : ℝ) ^ (-(1 / 16 : ℝ)) := by ring
    _ ≤ (C * (ε * ε) ^ (-(11 / 8 : ℝ)) * I + 1) * (J : ℝ) ^ (-(1 / 16 : ℝ)) := by
      have hr : 0 ≤ (J : ℝ) ^ (-(1 / 16 : ℝ)) := Real.rpow_nonneg hJ_pos.le _
      nlinarith

/-- Big-`O` polynomial decay `g̃_ε(J; a₁, a₂) = O(J^(-1/16))` as `J → ∞`. -/
theorem isBigO_ads3TildeGCutoff {ε a₁ a₂ : ℝ} (hε : 0 < ε)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (fun J : ℕ ↦ ads3TildeGCutoff ε J a₁ a₂) =O[atTop]
      (fun J : ℕ ↦ (J : ℝ) ^ (-(1 / 16 : ℝ))) := by
  rcases exists_norm_ads3TildeGCutoff_le hε ha₁ ha₂ with ⟨K, _, hbd⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with J hJ
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hJ_pos.le _)]
  exact hbd J hJ

/-- Vanishing `g̃_ε(J; a₁, a₂) → 0` as `J → ∞` for every `ε, a₁, a₂ > 0`. -/
theorem tendsto_ads3TildeGCutoff_zero {ε a₁ a₂ : ℝ} (hε : 0 < ε)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Tendsto (fun J : ℕ ↦ ads3TildeGCutoff ε J a₁ a₂) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun J : ℕ ↦ (J : ℝ) ^ (-(1 / 16 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
  exact (isBigO_ads3TildeGCutoff hε ha₁ ha₂).trans_tendsto hrpow

private lemma integrableOn_jtPropagatorCutoff_integrand {ε a₁ a₂ : ℝ} (hε : 0 < ε)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
          (jtDoubleTrumpet p.1 p.2 : ℂ))
      (Ioi ε ×ˢ Ioi ε) := by
  have hdom := (integrableOn_prod_exp_Ioi (ε := ε) ha₁ ha₂).const_mul (4 * Real.pi * ε ^ 2)⁻¹
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
        (jtDoubleTrumpet p.1 p.2 : ℂ))
      (volume.restrict (Ioi ε ×ˢ Ioi ε)) := by
    have hf : Measurable (fun p : ℝ × ℝ ↦
        (((p.1 * p.2)⁻¹ * Real.exp (-a₁ * p.1 - a₂ * p.2) : ℝ) : ℂ) *
          ((Real.sqrt (p.1 * p.2) / (2 * Real.pi * (p.1 + p.2)) : ℝ) : ℂ)) := by fun_prop
    simpa only [jtDoubleTrumpet_def] using hf.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  have hp1 : ε < p.1 := hp.1
  have hp2 : ε < p.2 := hp.2
  have hp1_pos : 0 < p.1 := hε.trans hp1
  have hp2_pos : 0 < p.2 := hε.trans hp2
  have hprod_pos : 0 < p.1 * p.2 := mul_pos hp1_pos hp2_pos
  rw [norm_mul, Complex.norm_real, Complex.norm_real, jtDoubleTrumpet_def,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hsq_le : ε ≤ Real.sqrt (p.1 * p.2) := by
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul hp1.le hp2.le hε.le hp1_pos.le)
  have hsum_le : 2 * ε ≤ p.1 + p.2 := by linarith
  have hcoeff : (p.1 * p.2)⁻¹ * (Real.sqrt (p.1 * p.2) / (2 * Real.pi * (p.1 + p.2))) ≤
      (4 * Real.pi * ε ^ 2)⁻¹ := by
    have hinv_sq : (p.1 * p.2)⁻¹ * Real.sqrt (p.1 * p.2) = (Real.sqrt (p.1 * p.2))⁻¹ :=
      eq_inv_of_mul_eq_one_left <| by
        rw [mul_assoc, Real.mul_self_sqrt hprod_pos.le, inv_mul_cancel₀ hprod_pos.ne']
    have heq : (p.1 * p.2)⁻¹ * (Real.sqrt (p.1 * p.2) / (2 * Real.pi * (p.1 + p.2))) =
        (2 * Real.pi * (p.1 + p.2) * Real.sqrt (p.1 * p.2))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, hinv_sq, ← mul_inv, mul_comm]
    rw [heq]
    refine inv_anti₀ (by positivity) ?_
    calc
      4 * Real.pi * ε ^ 2 = (2 * Real.pi * (2 * ε)) * ε := by ring
      _ ≤ (2 * Real.pi * (p.1 + p.2)) * Real.sqrt (p.1 * p.2) := by gcongr
  rw [sub_eq_add_neg (-a₁ * p.1), Real.exp_add, ← neg_mul]
  calc
    (p.1 * p.2)⁻¹ * (Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2)) *
        (Real.sqrt (p.1 * p.2) / (2 * Real.pi * (p.1 + p.2)))
        = ((p.1 * p.2)⁻¹ * (Real.sqrt (p.1 * p.2) / (2 * Real.pi * (p.1 + p.2)))) *
            (Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2)) := by ring
    _ ≤ (4 * Real.pi * ε ^ 2)⁻¹ * (Real.exp (-a₁ * p.1) * Real.exp (-a₂ * p.2)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-- Exact decomposition `g_ε(J; E₁, E₂) = g_{DT, ε}(J - E₁, J - E₂) + g̃_ε(J; J - E₁, J - E₂)`
for `ε > 0`, `J ≥ 1`, and `E₁, E₂ < J`. -/
theorem ads3PropagatorCutoff_eq_jt_add_tilde {ε E₁ E₂ : ℝ} {J : ℕ} (hε : 0 < ε) (hJ : 1 ≤ J)
    (hE₁ : E₁ < (J : ℝ)) (hE₂ : E₂ < (J : ℝ)) :
    ads3PropagatorCutoff ε J E₁ E₂ =
      jtPropagatorCutoff ε ((J : ℝ) - E₁) ((J : ℝ) - E₂) +
        ads3TildeGCutoff ε J ((J : ℝ) - E₁) ((J : ℝ) - E₂) := by
  have ha₁ : 0 < (J : ℝ) - E₁ := sub_pos.mpr hE₁
  have ha₂ : 0 < (J : ℝ) - E₂ := sub_pos.mpr hE₂
  rw [ads3PropagatorCutoff_def, jtPropagatorCutoff_def, ads3TildeGCutoff_def]
  rw [← integral_add (integrableOn_jtPropagatorCutoff_integrand hε ha₁ ha₂)
    (integrableOn_ads3TildeGCutoff_integrand hε ha₁ ha₂ hJ)]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
  rw [ads3FourierMode_def, ← mul_assoc, ← Complex.ofReal_mul]
  have hexp : (p.1 * p.2)⁻¹ * Real.exp (p.1 * E₁ + p.2 * E₂) *
      Real.exp (-((p.1 + p.2) * (J : ℝ))) =
      (p.1 * p.2)⁻¹ * Real.exp (-((J : ℝ) - E₁) * p.1 - ((J : ℝ) - E₂) * p.2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hexp, mul_add]

/-- Large-`J` reduction of the UV-cutoff pure AdS₃ baby-universe propagator at fixed shifted
energies `Ê_s = E_s - J = -a_s < 0` to the JT double-trumpet propagator. -/
theorem tendsto_ads3PropagatorCutoff_shift {ε a₁ a₂ : ℝ} (hε : 0 < ε)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Tendsto (fun J : ℕ ↦ ads3PropagatorCutoff ε J ((J : ℝ) - a₁) ((J : ℝ) - a₂))
      atTop (𝓝 (jtPropagatorCutoff ε a₁ a₂)) := by
  have hev : (fun J : ℕ ↦ ads3PropagatorCutoff ε J ((J : ℝ) - a₁) ((J : ℝ) - a₂)) =ᶠ[atTop]
      (fun J : ℕ ↦ jtPropagatorCutoff ε a₁ a₂ + ads3TildeGCutoff ε J a₁ a₂) := by
    filter_upwards [eventually_ge_atTop 1] with J hJ
    have h1 := ads3PropagatorCutoff_eq_jt_add_tilde (ε := ε) (E₁ := (J : ℝ) - a₁)
      (E₂ := (J : ℝ) - a₂) hε hJ (by linarith) (by linarith)
    simpa [sub_sub_cancel] using h1
  refine Tendsto.congr' hev.symm ?_
  simpa using (tendsto_const_nhds (x := jtPropagatorCutoff ε a₁ a₂)).add
    (tendsto_ads3TildeGCutoff_zero hε ha₁ ha₂)

end PropagatorDecay

/-! ### Intended-Domain Non-Vacuity Checks -/

section NonVacuity

/-- Concrete non-vacuity witness at `a₁ = 1`, `a₂ = 1`, `β₁ = 1`, `β₂ = 1`, `J = 1`, including
`S(1, 1, 1) = 1`, strict positivity of the base partition factor and `n = 1` Kloosterman term,
and large-`J` convergence of both regularized and cutoff remainders. -/
theorem witness_ads3Propagator_unit :
    Int.kloostermanSum 1 1 1 = 1 ∧
      0 < (ads3KloostermanTerm 1 1 1 1).re ∧
      0 < ads3BasePartition ⟨Complex.I, by simp⟩ ∧
      ads3WormholeKernelTerm 1 ⟨Complex.I, by simp⟩ ⟨Complex.I, by simp⟩ = 1 / 4 ∧
      Tendsto (fun J : ℕ ↦ ads3TildeGReg 1 J 1 1) atTop (𝓝 0) ∧
      Tendsto (fun J : ℕ ↦ ads3TildeGCutoff 1 J 1 1) atTop (𝓝 0) := by
  have hkl1 : Int.kloostermanSum 1 1 1 = 1 := by
    rw [Int.kloostermanSum_eq_sum]
    simp [ZMod.stdExpChar_one_mod]
  have hterm_pos : 0 < (ads3KloostermanTerm 1 1 1 1).re := by
    rw [ads3KloostermanTerm_def]
    simp only [Nat.cast_one, hkl1, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hA : 0 < ads3A 1 1 1 := zero_lt_one.trans_le (one_le_ads3A 1 zero_lt_one zero_lt_one)
    positivity
  have hkern : ads3WormholeKernelTerm 1 ⟨Complex.I, by simp⟩ ⟨Complex.I, by simp⟩ = 1 / 4 := by
    let τI : UpperHalfPlane := ⟨Complex.I, by simp⟩
    change ads3WormholeKernelTerm 1 τI τI = 1 / 4
    rw [ads3WormholeKernelTerm_def, one_smul]
    have hτI_coe : (τI : ℂ) = Complex.I := rfl
    have hτI_im : τI.im = 1 := by
      rw [← UpperHalfPlane.coe_im, hτI_coe, Complex.I_im]
    have hnorm : ‖(Complex.I : ℂ) + Complex.I‖ = 2 := by
      rw [← two_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [hτI_im, hτI_coe, hnorm]
    norm_num
  exact ⟨hkl1, hterm_pos, ads3BasePartition_pos ⟨Complex.I, by simp⟩, hkern,
    tendsto_ads3TildeGReg_one_zero zero_lt_one zero_lt_one,
    tendsto_ads3TildeGCutoff_zero zero_lt_one zero_lt_one zero_lt_one⟩

end NonVacuity

end Papers.arxiv_2608_02743
