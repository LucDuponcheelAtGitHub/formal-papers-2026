module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.CurveArcLength
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Straight Lines and the Elementary Mushroom Conformal Step

This module formalizes straight lines in `ℂ` and the elementary conformal "mushroom" step at the
heart of Øyma's lower-bound construction (`\cite{OymaConstant}`, cited in Theorem 1.1 of
Paata Ivanisvili, *"The Hayman--Wu constant is $\pi^2$"*, `arXiv:2608.12844`):

1. **Affine lines in `ℂ`**: `IsAffineLine`, equivalence with 1-dimensional nonempty real affine
   subspaces (`isAffineLine_iff_affineSubspace`), real-axis specialization
   (`isAffineLine_realAxis`), and complex-affine invariance (`isAffineLine_image_mul_add`).
2. **Elementary mushroom conformal pair**: `(oymaBaseG θ a, oymaBasePsi θ a)` centered at
   `-1 : Circle`, mapping `ball 0 1` into itself (`oymaBaseG`) with `oymaBaseG 0 = 0`, real
   positive derivative at `0` satisfying `-Real.log (deriv (oymaBaseG θ a) 0).re ≤ a ^ 2`,
   unimodular boundary values outside a tiny arc of half-width `2 * Real.arctan a` around `-1`,
   explicit univalent inverse `oymaBasePsi` on `ball 0 1`, and an explicit interior curve
   `oymaBaseCurve θ a` whose image under `oymaBasePsi` lands on `Circle` near `-1` with exact
   compact-interval `μH[1]` arc-length formula achieving length-to-harmonic-measure ratio
   arbitrarily close to `π / 2`.

## Main declarations

* `Papers.«arxiv-2608.12844».IsAffineLine`: straight line in `ℂ` parameterized over `ℝ`.
* `Papers.«arxiv-2608.12844».isAffineLine_iff_affineSubspace`: equivalence with 1-dimensional
  nonempty `AffineSubspace ℝ ℂ`.
* `Papers.«arxiv-2608.12844».isAffineLine_realAxis`: `Set.range Complex.ofReal` is an affine line.
* `Papers.«arxiv-2608.12844».oymaBaseG`, `Papers.«arxiv-2608.12844».oymaBasePsi`,
  `Papers.«arxiv-2608.12844».oymaBaseCurve`: base mushroom conformal pair and interior curve.

## Source correspondence

Corresponds to Section 1 and Section 4 of `S-V3.tex`:
* `\label{thm:main}`: straight-line carrier `IsAffineLine` and single-step conformal mushroom map
  underlying Øyma's sharpness construction `\cite{OymaConstant}`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

/-! ### Section 1: Straight lines in `ℂ` -/

/-- A subset `L ⊆ ℂ` is a **straight line** (real 1-dimensional affine line) if `L` is the range of
`t ↦ z₀ + t * v` (`t : ℝ`) for some base point `z₀ : ℂ` and nonzero direction `v : ℂ`. -/
def IsAffineLine (L : Set ℂ) : Prop :=
  ∃ z₀ v : ℂ, v ≠ 0 ∧ L = Set.range fun t : ℝ ↦ z₀ + (t : ℂ) * v

/-- Definitional unfolding of `IsAffineLine`. -/
theorem isAffineLine_def (L : Set ℂ) :
    IsAffineLine L = ∃ z₀ v : ℂ, v ≠ 0 ∧ L = Set.range fun t : ℝ ↦ z₀ + (t : ℂ) * v := by rfl

/-- Characterization of `IsAffineLine`. -/
@[simp]
theorem isAffineLine_iff (L : Set ℂ) :
    IsAffineLine L ↔ ∃ z₀ v : ℂ, v ≠ 0 ∧ L = Set.range fun t : ℝ ↦ z₀ + (t : ℂ) * v := by rfl

/-- The real axis `ℝ ⊆ ℂ` is a straight line. -/
theorem isAffineLine_realAxis : IsAffineLine (Set.range Complex.ofReal) :=
  ⟨0, 1, one_ne_zero, by ext z; simp⟩

/-- Every straight line in `ℂ` is nonempty. -/
theorem IsAffineLine.nonempty {L : Set ℂ} (hL : IsAffineLine L) : L.Nonempty := by
  rcases hL with ⟨z₀, _, _, rfl⟩; exact ⟨z₀, 0, by simp⟩

/-- Equivalence between `IsAffineLine L` and being the carrier set of a nonempty 1-dimensional real
affine subspace of `ℂ`. -/
theorem isAffineLine_iff_affineSubspace (L : Set ℂ) :
    IsAffineLine L ↔
      ∃ S : AffineSubspace ℝ ℂ, (S : Set ℂ).Nonempty ∧ Module.finrank ℝ S.direction = 1 ∧
        L = (S : Set ℂ) := by
  constructor
  · rintro ⟨z₀, v, hv, rfl⟩
    let W : Submodule ℝ ℂ := Submodule.span ℝ {v}
    let S : AffineSubspace ℝ ℂ := AffineSubspace.mk' z₀ W
    refine ⟨S, ⟨z₀, AffineSubspace.self_mem_mk' z₀ W⟩,
      by rw [AffineSubspace.direction_mk', finrank_span_singleton hv], ?_⟩
    ext z
    simp only [Set.mem_range, SetLike.mem_coe, S, AffineSubspace.mem_mk', vsub_eq_sub, W,
      Submodule.mem_span_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, by subst ht; simp [Complex.real_smul]⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
    calc z₀ + (t : ℂ) * v = z₀ + t • v := by simp [Complex.real_smul]
      _ = z := by rw [ht]; ring
  · rintro ⟨S, ⟨z₀, hz₀⟩, hfin, rfl⟩
    rw [finrank_eq_one_iff'] at hfin
    obtain ⟨⟨v, hvS⟩, hv0, hvspan⟩ := hfin
    refine ⟨z₀, v, fun h ↦ hv0 (Subtype.ext h), ?_⟩
    ext z
    simp only [SetLike.mem_coe, Set.mem_range]
    constructor
    · intro hz
      obtain ⟨t, ht⟩ := hvspan ⟨z -ᵥ z₀, AffineSubspace.vsub_mem_direction hz hz₀⟩
      have ht' : t • v = z - z₀ := congrArg Subtype.val ht
      refine ⟨t, ?_⟩
      calc z₀ + (t : ℂ) * v = z₀ + t • v := by simp [Complex.real_smul]
        _ = z := by rw [ht']; ring
    · rintro ⟨t, rfl⟩
      have hsmul : (t : ℂ) * v ∈ S.direction := by
        simpa [Complex.real_smul] using S.direction.smul_mem t hvS
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hsmul hz₀

/-- Straight lines are preserved under non-degenerate complex affine transformations
`z ↦ w₀ + a * z` (`a ≠ 0`). -/
theorem isAffineLine_image_mul_add {L : Set ℂ} {w₀ a : ℂ} (ha : a ≠ 0) (hL : IsAffineLine L) :
    IsAffineLine ((fun z : ℂ ↦ w₀ + a * z) '' L) := by
  rcases hL with ⟨z₀, v, hv, rfl⟩
  refine ⟨w₀ + a * z₀, a * v, mul_ne_zero ha hv, ?_⟩
  ext w; simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ ↦ ⟨t, by rw [← h]; ring⟩,
    fun ⟨t, h⟩ ↦ ⟨z₀ + (t : ℂ) * v, ⟨t, rfl⟩, by rw [← h]; ring⟩⟩

/-! ### Section 2: Base mushroom conformal pair centered at `-1` -/

/-- Exponent `β(θ) = π / (2π - θ)` compressing a sector of opening `2π - θ` onto a half-plane. -/
def oymaBeta (θ : ℝ) : ℝ := π / (2 * π - θ)

/-- Definitional formula for `oymaBeta`. -/
theorem oymaBeta_def (θ : ℝ) : oymaBeta θ = π / (2 * π - θ) := by rfl

/-- Inverse exponent `α(θ) = (2π - θ) / π = (oymaBeta θ)⁻¹`. -/
def oymaAlpha (θ : ℝ) : ℝ := (2 * π - θ) / π

/-- Definitional formula for `oymaAlpha`. -/
theorem oymaAlpha_def (θ : ℝ) : oymaAlpha θ = (2 * π - θ) / π := by rfl

/-- Half-width `δ(θ, a) = 2 * oymaBeta θ * Real.arctan a` of the image boundary arc in the new
unit circle. -/
def oymaDelta (θ a : ℝ) : ℝ := 2 * oymaBeta θ * Real.arctan a

/-- Definitional formula for `oymaDelta`. -/
theorem oymaDelta_def (θ a : ℝ) : oymaDelta θ a = 2 * oymaBeta θ * Real.arctan a := by rfl

/-- Unconsumed open arc on `Circle` outside the tiny neighborhood of `-1` of angular half-width
`2 * Real.arctan a`. -/
def oymaBaseArc (a : ℝ) : Set Circle :=
  {ζ : Circle | 2 * Real.sin (Real.arctan a) < ‖1 + (ζ : ℂ)‖}

/-- Definitional formula for `oymaBaseArc`. -/
theorem oymaBaseArc_def (a : ℝ) :
    oymaBaseArc a = {ζ : Circle | 2 * Real.sin (Real.arctan a) < ‖1 + (ζ : ℂ)‖} := by rfl

/-- Surviving open arc on `Circle` in the image of `oymaBaseG θ a`, outside the arc of angular
half-width `oymaDelta θ a` around `-1`. -/
def oymaBaseNewArc (θ a : ℝ) : Set Circle :=
  {ζ : Circle | 2 * Real.sin (oymaDelta θ a / 2) < ‖1 + (ζ : ℂ)‖}

/-- Definitional formula for `oymaBaseNewArc`. -/
theorem oymaBaseNewArc_def (θ a : ℝ) :
    oymaBaseNewArc θ a = {ζ : Circle | 2 * Real.sin (oymaDelta θ a / 2) < ‖1 + (ζ : ℂ)‖} := by rfl

private def oymaMDisc (a : ℝ) (w : ℂ) : ℂ :=
  ((1 + w) - I * (a : ℂ) * (1 - w)) / ((1 + w) + I * (a : ℂ) * (1 - w))

private def oymaPDisc (θ a : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * oymaMDisc a w

private def oymaVDisc (θ a : ℝ) (w : ℂ) : ℂ :=
  (oymaPDisc θ a w) ^ ((oymaBeta θ : ℝ) : ℂ)

private def oymaV0 (θ a : ℝ) : ℂ :=
  (Real.sin (oymaDelta θ a) : ℂ) + I * (Real.cos (oymaDelta θ a) : ℂ)

/-- Base elementary mushroom self-map `g_{θ, a} : ℂ → ℂ` centered at `-1 : Circle`. -/
def oymaBaseG (θ a : ℝ) (w : ℂ) : ℂ :=
  (-I * starRingEnd ℂ (oymaV0 θ a)) *
    ((oymaVDisc θ a w - oymaV0 θ a) / (oymaVDisc θ a w + starRingEnd ℂ (oymaV0 θ a)))

/-- Definitional formula for `oymaBaseG` in terms of its elementary Cayley-sector stages. -/
theorem oymaBaseG_def (θ a : ℝ) (w : ℂ) :
    oymaBaseG θ a w =
      let m := ((1 + w) - I * (a : ℂ) * (1 - w)) / ((1 + w) + I * (a : ℂ) * (1 - w))
      let p := Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)) * m
      let v := p ^ ((oymaBeta θ : ℝ) : ℂ)
      let v₀ := (Real.sin (oymaDelta θ a) : ℂ) + I * (Real.cos (oymaDelta θ a) : ℂ)
      (-I * starRingEnd ℂ v₀) * ((v - v₀) / (v + starRingEnd ℂ v₀)) := by rfl

private lemma one_sub_cos_eq (t : ℝ) : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
  have h := Real.cos_two_mul (t / 2); have hsc := Real.sin_sq_add_cos_sq (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h; linarith

private lemma oymaBeta_bounds {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    1 / 2 < oymaBeta θ ∧ oymaBeta θ < 2 / 3 ∧ 0 < oymaBeta θ := by
  have hden : 0 < 2 * π - θ := by linarith [hθ.2, Real.pi_pos]
  refine ⟨?_, ?_, div_pos Real.pi_pos hden⟩
  · rw [oymaBeta, div_lt_div_iff₀ zero_lt_two hden]; linarith [hθ.1]
  · rw [oymaBeta, div_lt_div_iff₀ hden (by norm_num)]; linarith [hθ.2]

private lemma oymaAlpha_mul_oymaBeta {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    oymaAlpha θ * oymaBeta θ = 1 ∧ oymaBeta θ * oymaAlpha θ = 1 := by
  have hden : 2 * π - θ ≠ 0 := by linarith [hθ.2, Real.pi_pos]
  have h1 : oymaAlpha θ * oymaBeta θ = 1 := by
    dsimp [oymaAlpha, oymaBeta]
    rw [div_mul_div_comm, mul_comm (2 * π - θ) π, div_self (mul_ne_zero Real.pi_ne_zero hden)]
  exact ⟨h1, by rwa [mul_comm]⟩

private lemma oymaAlpha_bounds {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    0 < oymaAlpha θ ∧ oymaAlpha θ < 2 ∧ π / 2 < π / oymaAlpha θ := by
  have hαpos : 0 < oymaAlpha θ := div_pos (by linarith [hθ.2, Real.pi_pos]) Real.pi_pos
  have hα2 : oymaAlpha θ < 2 := by dsimp [oymaAlpha]; rw [div_lt_iff₀ Real.pi_pos]; linarith [hθ.1]
  exact ⟨hαpos, hα2, by rw [div_lt_div_iff₀ zero_lt_two hαpos]; nlinarith [Real.pi_pos]⟩

private lemma oymaBeta_mul_pi_sub_half {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    oymaBeta θ * (π - θ / 2) = π / 2 := by
  have hden : 2 * π - θ ≠ 0 := by linarith [hθ.2, Real.pi_pos]
  dsimp [oymaBeta]; rw [div_mul_eq_mul_div, div_eq_iff hden]; ring

private lemma arctan_le_self_of_nonneg {a : ℝ} (ha : 0 ≤ a) : Real.arctan a ≤ a := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.arctan) (s := Icc 0 a)
    (C := 1) (fun x _ ↦ Real.differentiableAt_arctan x)
    (fun x _ ↦ by
      rw [Real.deriv_arctan, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith) (by positivity))
    (convex_Icc 0 a) (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha)
  simpa [Real.norm_of_nonneg (Real.arctan_nonneg.mpr ha), Real.norm_of_nonneg ha] using hmv

private lemma oymaDelta_bounds {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    0 < oymaDelta θ a ∧ oymaDelta θ a < 2 * π / 3 ∧ 0 < Real.sin (oymaDelta θ a) := by
  obtain ⟨_, hβ2, hβpos⟩ := oymaBeta_bounds hθ
  have harc_pos : 0 < Real.arctan a := Real.arctan_pos.mpr ha
  have harc_lt : Real.arctan a < π / 2 := Real.arctan_lt_pi_div_two a
  have hδpos : 0 < oymaDelta θ a := by dsimp [oymaDelta]; positivity
  have hδlt : oymaDelta θ a < 2 * π / 3 := by dsimp [oymaDelta]; nlinarith [Real.pi_pos]
  exact ⟨hδpos, hδlt, Real.sin_pos_of_pos_of_lt_pi hδpos (by linarith [Real.pi_pos])⟩

private lemma norm_one_add_I_mul_real (a : ℝ) :
    ‖(1 : ℂ) + I * (a : ℂ)‖ = Real.sqrt (1 + a ^ 2) ∧
      ‖(1 : ℂ) - I * (a : ℂ)‖ = Real.sqrt (1 + a ^ 2) := by
  have h1 : ‖(1 : ℂ) + I * (a : ℂ)‖ = Real.sqrt (1 + a ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hconj : starRingEnd ℂ ((1 : ℂ) + I * (a : ℂ)) = (1 : ℂ) - I * (a : ℂ) := by
    simp [sub_eq_add_neg]
  exact ⟨h1, by rw [← hconj, Complex.norm_conj, h1]⟩

private lemma oymaMDisc_denom_ne_zero_of_mem_ball (a : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (1 + w) + I * (a : ℂ) * (1 - w) ≠ 0 := by
  intro h0
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_right (show (1 - I * (a : ℂ)) * w +
    (1 + I * (a : ℂ)) = 0 by linear_combination h0))
  obtain ⟨hn1, hn2⟩ := norm_one_add_I_mul_real a
  rw [norm_neg, norm_mul, hn1, hn2] at hnorm
  have hpos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact (mem_ball_zero_iff.mp hw).ne (mul_left_cancel₀ hpos.ne' (hnorm.symm.trans (mul_one _).symm))

private lemma oymaMDisc_re_im (a : ℝ) {w : ℂ}
    (hd : (1 + w) + I * (a : ℂ) * (1 - w) ≠ 0) :
    let D := (1 + w) + I * (a : ℂ) * (1 - w)
    (oymaMDisc a w).re = (‖1 + w‖ ^ 2 - a ^ 2 * ‖1 - w‖ ^ 2) / ‖D‖ ^ 2 ∧
      (oymaMDisc a w).im = -2 * a * (1 - ‖w‖ ^ 2) / ‖D‖ ^ 2 := by
  intro D
  let A : ℝ := ‖1 + w‖ ^ 2 - a ^ 2 * ‖1 - w‖ ^ 2; let B : ℝ := 2 * a * (1 - ‖w‖ ^ 2)
  have hmul : ((1 + w) - I * (a : ℂ) * (1 - w)) * starRingEnd ℂ D = (A : ℂ) - I * (B : ℂ) := by
    dsimp [D, A, B]; simp only [Complex.sq_norm, Complex.normSq_apply]
    refine Complex.ext ?_ ?_ <;> simp [sq] <;> ring
  have hconj_ne : starRingEnd ℂ D ≠ 0 := fun h ↦
    hd ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  have hdiv : oymaMDisc a w = ((A : ℂ) - I * (B : ℂ)) * (((‖D‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [oymaMDisc, ← mul_div_mul_right _ D hconj_ne, hmul, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, div_eq_mul_inv, Complex.ofReal_inv]
  rw [hdiv]; refine ⟨?_, ?_⟩
  · simp only [mul_re, sub_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      sub_im, mul_im, zero_mul]
    rw [div_eq_mul_inv]
  · simp only [mul_im, sub_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_im]; dsimp [B]; ring

private lemma oymaMDisc_im_neg_of_mem_ball {a : ℝ} (ha : 0 < a) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : (oymaMDisc a w).im < 0 := by
  have hd := oymaMDisc_denom_ne_zero_of_mem_ball a hw
  rw [(oymaMDisc_re_im a hd).2]
  have hwsq : ‖w‖ ^ 2 < 1 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos (norm_pos_iff.mpr hd))

private lemma oymaMDisc_on_baseArc {a : ℝ} (ha : 0 < a) {ζ : Circle} (hζ : ζ ∈ oymaBaseArc a) :
    (1 + (ζ : ℂ)) + I * (a : ℂ) * (1 - (ζ : ℂ)) ≠ 0 ∧
      0 < (oymaMDisc a (ζ : ℂ)).re ∧ (oymaMDisc a (ζ : ℂ)).im = 0 := by
  have hlt : 2 * (a / Real.sqrt (1 + a ^ 2)) < ‖1 + (ζ : ℂ)‖ := by
    simpa [oymaBaseArc, Real.sin_arctan] using hζ
  have hsq : 4 * a ^ 2 / (1 + a ^ 2) < ‖1 + (ζ : ℂ)‖ ^ 2 := by
    have hpow := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    rwa [mul_pow, div_pow, Real.sq_sqrt (by positivity),
      show (2 : ℝ) ^ 2 * (a ^ 2 / (1 + a ^ 2)) = 4 * a ^ 2 / (1 + a ^ 2) by ring] at hpow
  have hpar : ‖1 + (ζ : ℂ)‖ ^ 2 + ‖1 - (ζ : ℂ)‖ ^ 2 = 4 := by
    have hζsq : ‖(ζ : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im,
      sub_re, sub_im] at hζsq ⊢; linear_combination 2 * hζsq
  have hdiff_pos : 0 < ‖1 + (ζ : ℂ)‖ ^ 2 - a ^ 2 * ‖1 - (ζ : ℂ)‖ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hsq; nlinarith
  have hd : (1 + (ζ : ℂ)) + I * (a : ℂ) * (1 - (ζ : ℂ)) ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg (fun z ↦ ‖z‖ ^ 2) (eq_neg_of_add_eq_zero_left h0)
    simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, mul_pow] at hnorm; linarith
  obtain ⟨hre, him⟩ := oymaMDisc_re_im a hd
  exact ⟨hd, hre ▸ div_pos hdiff_pos (sq_pos_of_pos (norm_pos_iff.mpr hd)),
    by rw [him, Circle.norm_coe, one_pow, sub_self, mul_zero, zero_div]⟩

private lemma arg_mem_Ioo_neg_pi_zero_of_im_neg {z : ℂ} (hz : z.im < 0) : z.arg ∈ Ioo (-π) 0 := by
  have hne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hz; exact lt_irrefl 0 hz
  have hmem := Complex.arg_mem_Ioc z
  have hsin_neg : Real.sin z.arg < 0 := by
    have h := congrArg Complex.im (Complex.norm_mul_cos_add_sin_mul_I z)
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    simp only [mul_im, ofReal_re, add_im, I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero] at h
    nlinarith [norm_pos_iff.mpr hne]
  refine ⟨hmem.1, ?_⟩; by_contra! hge
  exact not_le_of_gt hsin_neg (Real.sin_nonneg_of_nonneg_of_le_pi hge hmem.2)

private lemma exp_I_mul_real_eq_cos_add_sin (t : ℝ) :
    Complex.exp (I * (t : ℂ)) = Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * I := by
  rw [mul_comm, Complex.exp_mul_I]

private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma oymaPDisc_arg_of_mem_ball {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    oymaPDisc θ a w ∈ Complex.slitPlane ∧
      (oymaPDisc θ a w).arg ∈ Ioo (-θ / 2) (π - θ / 2) := by
  have him := oymaMDisc_im_neg_of_mem_ball ha hw
  have hmarg := arg_mem_Ioo_neg_pi_zero_of_im_neg him
  have hmne : oymaMDisc a w ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at him; exact lt_irrefl 0 him
  let φ : ℝ := (oymaMDisc a w).arg + (π - θ / 2)
  have hφ_Ioo : φ ∈ Ioo (-θ / 2) (π - θ / 2) :=
    ⟨by dsimp [φ]; linarith [hmarg.1], by dsimp [φ]; linarith [hmarg.2]⟩
  have hp_eq : oymaPDisc θ a w =
      (‖oymaMDisc a w‖ : ℂ) * (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * I) := by
    dsimp [oymaPDisc, φ]
    conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I (oymaMDisc a w)]
    rw [← exp_I_mul_real_eq_cos_add_sin (oymaMDisc a w).arg,
      ← exp_I_mul_real_eq_cos_add_sin ((oymaMDisc a w).arg + (π - θ / 2)),
      show (((oymaMDisc a w).arg + (π - θ / 2) : ℝ) : ℂ) =
        ((oymaMDisc a w).arg : ℂ) + ((π - θ / 2 : ℝ) : ℂ) by push_cast; ring,
      mul_add, Complex.exp_add]; ring
  have harg : (oymaPDisc θ a w).arg = φ := hp_eq ▸ Complex.arg_mul_cos_add_sin_mul_I
    (norm_pos_iff.mpr hmne)
    ⟨by linarith [hφ_Ioo.1, hθ.2, Real.pi_pos], by linarith [hφ_Ioo.2, hθ.1]⟩
  exact ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [harg]; linarith [hφ_Ioo.2, hθ.1],
    by rw [oymaPDisc]; exact mul_ne_zero (Complex.exp_ne_zero _) hmne⟩, harg ▸ hφ_Ioo⟩

private lemma cpow_ofReal_eq_norm_rpow_mul_exp {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    z ^ (r : ℂ) = ((‖z‖ ^ r : ℝ) : ℂ) * Complex.exp (I * ((r * z.arg : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.re_add_im (Complex.log z), Complex.log_re,
    Complex.log_im, show (((Real.log ‖z‖ : ℝ) : ℂ) + (z.arg : ℂ) * I) * (r : ℂ) =
      ((Real.log ‖z‖ * r : ℝ) : ℂ) + I * ((r * z.arg : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma oymaVDisc_re_pos_of_mem_ball {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 < (oymaVDisc θ a w).re := by
  obtain ⟨hslit, hparg⟩ := oymaPDisc_arg_of_mem_ball hθ ha hw
  obtain ⟨_, _, hβpos⟩ := oymaBeta_bounds hθ
  have hpne : oymaPDisc θ a w ≠ 0 := Complex.slitPlane_ne_zero hslit
  let ψ : ℝ := oymaBeta θ * (oymaPDisc θ a w).arg
  have hψhi : ψ < π / 2 := (mul_lt_mul_of_pos_left hparg.2 hβpos).trans_eq
    (oymaBeta_mul_pi_sub_half hθ)
  have hψlo : -(π / 2) < ψ := by
    have h1 := mul_lt_mul_of_pos_left hparg.1 hβpos; nlinarith [hθ.1, hθ.2, Real.pi_pos]
  dsimp [oymaVDisc]
  rw [cpow_ofReal_eq_norm_rpow_mul_exp hpne, show oymaBeta θ * (oymaPDisc θ a w).arg = ψ from rfl,
    exp_I_mul_real_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (((‖oymaPDisc θ a w‖ ^ oymaBeta θ : ℝ) : ℂ) *
      ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I)).re =
      ‖oymaPDisc θ a w‖ ^ oymaBeta θ * Real.cos ψ := by
    simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, add_zero,
      zero_mul]
  rw [hre]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hpne) _)
    (Real.cos_pos_of_mem_Ioo ⟨hψlo, hψhi⟩)

private lemma oymaPDisc_and_vDisc_on_baseArc {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    {ζ : Circle} (hζ : ζ ∈ oymaBaseArc a) :
    oymaPDisc θ a (ζ : ℂ) ∈ Complex.slitPlane ∧
      (oymaPDisc θ a (ζ : ℂ)).arg = π - θ / 2 ∧
      (oymaVDisc θ a (ζ : ℂ)).re = 0 ∧ 0 < (oymaVDisc θ a (ζ : ℂ)).im := by
  obtain ⟨_, hre_pos, him_zero⟩ := oymaMDisc_on_baseArc ha hζ
  let r : ℝ := (oymaMDisc a (ζ : ℂ)).re
  have hm_eq : oymaMDisc a (ζ : ℂ) = (r : ℂ) := Complex.ext rfl (by simp [him_zero])
  have hp_eq : oymaPDisc θ a (ζ : ℂ) =
      (r : ℂ) * (Complex.cos ((π - θ / 2 : ℝ) : ℂ) + Complex.sin ((π - θ / 2 : ℝ) : ℂ) * I) := by
    dsimp [oymaPDisc]; rw [hm_eq, exp_I_mul_real_eq_cos_add_sin, mul_comm]
  have hp_arg : (oymaPDisc θ a (ζ : ℂ)).arg = π - θ / 2 := hp_eq ▸
    Complex.arg_mul_cos_add_sin_mul_I hre_pos ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
  have hp_norm : ‖oymaPDisc θ a (ζ : ℂ)‖ = r := by
    dsimp [oymaPDisc]; rw [norm_mul, norm_exp_I_mul_real, one_mul, hm_eq,
      Complex.norm_real, Real.norm_of_nonneg hre_pos.le]
  have hp_ne : oymaPDisc θ a (ζ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (hp_norm ▸ hre_pos.ne')
  have hv_eq : oymaVDisc θ a (ζ : ℂ) = ((r ^ oymaBeta θ : ℝ) : ℂ) * I := by
    dsimp [oymaVDisc]
    rw [cpow_ofReal_eq_norm_rpow_mul_exp hp_ne, hp_norm, hp_arg, oymaBeta_mul_pi_sub_half hθ,
      exp_I_mul_real_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  exact ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [hp_arg]; linarith [hθ.1], hp_ne⟩,
    hp_arg, by rw [hv_eq]; simp, by
      rw [hv_eq]; simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
        add_zero]
      exact Real.rpow_pos_of_pos hre_pos _⟩

private lemma norm_oymaV0 (θ a : ℝ) :
    ‖oymaV0 θ a‖ = 1 ∧ ‖-I * starRingEnd ℂ (oymaV0 θ a)‖ = 1 ∧
      starRingEnd ℂ (oymaV0 θ a) * oymaV0 θ a = 1 ∧
      (oymaV0 θ a).re = Real.sin (oymaDelta θ a) ∧
      oymaV0 θ a + starRingEnd ℂ (oymaV0 θ a) = ((2 * Real.sin (oymaDelta θ a) : ℝ) : ℂ) ∧
      (-I * starRingEnd ℂ (oymaV0 θ a)) * (I * oymaV0 θ a) = 1 := by
  have hv0 : oymaV0 θ a = Complex.exp (I * ((π / 2 - oymaDelta θ a : ℝ) : ℂ)) := by
    rw [exp_I_mul_real_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; dsimp [oymaV0]; ring
  have hn : ‖oymaV0 θ a‖ = 1 := by rw [hv0, norm_exp_I_mul_real]
  have hconj : starRingEnd ℂ (oymaV0 θ a) * oymaV0 θ a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  refine ⟨hn, by simp [hn], hconj, by dsimp [oymaV0]; simp, ?_, ?_⟩
  · dsimp [oymaV0]; exact Complex.ext (by simp; ring) (by simp)
  · rw [show (-I * starRingEnd ℂ (oymaV0 θ a)) * (I * oymaV0 θ a) =
      (-I * I) * (starRingEnd ℂ (oymaV0 θ a) * oymaV0 θ a) by ring, hconj, mul_one]
    linear_combination -Complex.I_sq

private lemma norm_sub_sq_lt_norm_add_conj_sq {v v₀ : ℂ} (hv : 0 < v.re) (hv₀ : 0 < v₀.re) :
    v + starRingEnd ℂ v₀ ≠ 0 ∧ ‖(v - v₀) / (v + starRingEnd ℂ v₀)‖ < 1 := by
  have hd_re : 0 < (v + starRingEnd ℂ v₀).re := by simp; linarith
  have hd_ne : v + starRingEnd ℂ v₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hd_re; linarith
  have hdiff : ‖v + starRingEnd ℂ v₀‖ ^ 2 - ‖v - v₀‖ ^ 2 = 4 * v.re * v₀.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [norm_div]
  exact ⟨hd_ne, (div_lt_one (norm_pos_iff.mpr hd_ne)).mpr
    (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith))⟩

private lemma oymaMDisc_zero_and_deriv {a : ℝ} :
    oymaMDisc a 0 = Complex.exp (I * ((-2 * Real.arctan a : ℝ) : ℂ)) ∧
      HasDerivAt (oymaMDisc a) (((4 * a / (1 + a ^ 2) : ℝ) : ℂ) * I * oymaMDisc a 0) 0 := by
  have hsqrt_ne : (Real.sqrt (1 + a ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1p : (1 : ℂ) + I * (a : ℂ) =
      (Real.sqrt (1 + a ^ 2) : ℂ) * Complex.exp (I * (Real.arctan a : ℂ)) := by
    rw [exp_I_mul_real_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arctan, Real.sin_arctan, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hsqrt_ne]
  have h1m : (1 : ℂ) - I * (a : ℂ) =
      (Real.sqrt (1 + a ^ 2) : ℂ) * Complex.exp (I * ((-Real.arctan a : ℝ) : ℂ)) := by
    rw [exp_I_mul_real_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_arctan, Real.sin_arctan, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_div, Complex.ofReal_one]; field_simp [hsqrt_ne]; ring
  have hd0_ne : (1 : ℂ) + I * (a : ℂ) ≠ 0 := h1p ▸ mul_ne_zero hsqrt_ne (Complex.exp_ne_zero _)
  have hm0_val : oymaMDisc a 0 = ((1 : ℂ) - I * (a : ℂ)) / ((1 : ℂ) + I * (a : ℂ)) := by
    dsimp [oymaMDisc]; ring_nf
  have hm0_exp : oymaMDisc a 0 = Complex.exp (I * ((-2 * Real.arctan a : ℝ) : ℂ)) := by
    rw [hm0_val, h1m, h1p, mul_div_mul_left _ _ hsqrt_ne, ← Complex.exp_sub]; congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 (0 : ℂ) := (hasDerivAt_id 0).const_add 1
  have h2 : HasDerivAt (fun w : ℂ ↦ I * (a : ℂ) * (1 - w)) (-(I * (a : ℂ))) (0 : ℂ) := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_sub 1).const_mul (I * (a : ℂ)))
  have hquo_hd := (h1.sub h2).div (h1.add h2) (by simpa using hd0_ne)
  refine ⟨hm0_exp, hquo_hd.congr_deriv ?_⟩; rw [hm0_val]
  have hprod : ((1 : ℂ) + I * (a : ℂ)) * ((1 : ℂ) - I * (a : ℂ)) = (1 : ℂ) + (a : ℂ) ^ 2 := by
    linear_combination -(a : ℂ) ^ 2 * Complex.I_sq
  have h1a_ne : (1 : ℂ) + (a : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show 1 + a ^ 2 ≠ 0 by positivity)
  have hm_ne : (1 : ℂ) - I * (a : ℂ) ≠ 0 := fun h0 ↦ h1a_ne (by rw [← hprod, h0, mul_zero])
  dsimp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply]
  simp only [add_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, ← hprod]
  field_simp [hd0_ne, hm_ne]; ring

/-- Open neighborhood of `ball 0 1 ∪ ((↑) '' oymaBaseArc a)` on which `oymaBaseG θ a` is
holomorphic, together with its origin normalization, exact derivative at `0`, Herglotz mass bound
`-Real.log (deriv (oymaBaseG θ a) 0).re ≤ a ^ 2`, and unimodularity on `oymaBaseArc a`. -/
theorem oymaBaseG_properties {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    IsOpen (oymaBaseArc a) ∧
      (∃ W : Set ℂ, IsOpen W ∧
        ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseArc a) ⊆ W ∧
        DifferentiableOn ℂ (oymaBaseG θ a) W) ∧
      MapsTo (oymaBaseG θ a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      oymaBaseG θ a 0 = 0 ∧
      HasDerivAt (oymaBaseG θ a)
        (((2 * oymaBeta θ * a / ((1 + a ^ 2) * Real.sin (oymaDelta θ a)) : ℝ) : ℂ)) 0 ∧
      0 < (deriv (oymaBaseG θ a) 0).re ∧
      (deriv (oymaBaseG θ a) 0).im = 0 ∧
      -Real.log (deriv (oymaBaseG θ a) 0).re ≤ a ^ 2 ∧
      (∀ ζ ∈ oymaBaseArc a, ‖oymaBaseG θ a (ζ : ℂ)‖ = 1) := by
  obtain ⟨_, _, hβpos⟩ := oymaBeta_bounds hθ
  obtain ⟨hδpos, _, hsinδ_pos⟩ := oymaDelta_bounds hθ ha
  obtain ⟨_, hv0_mI_norm, _, hv0_re_eq, hsum_v0, hnegI_mul_I⟩ := norm_oymaV0 θ a
  have hv0_re : 0 < (oymaV0 θ a).re := hv0_re_eq ▸ hsinδ_pos
  have hU_open : IsOpen (oymaBaseArc a) :=
    isOpen_lt continuous_const ((continuous_const.add continuous_subtype_val).norm)
  let O₁ : Set ℂ := {w : ℂ | (1 + w) + I * (a : ℂ) * (1 - w) ≠ 0}
  have hO₁_open : IsOpen O₁ := isOpen_ne_fun
    ((continuous_const.add continuous_id).add
      (continuous_const.mul (continuous_const.sub continuous_id))) continuous_const
  have hp_diff₁ : DifferentiableOn ℂ (oymaPDisc θ a) O₁ := fun w hw ↦
    (((((differentiableAt_id.const_add (1 : ℂ)).sub
      ((differentiableAt_id.const_sub (1 : ℂ)).const_mul _)).div
      ((differentiableAt_id.const_add (1 : ℂ)).add
        ((differentiableAt_id.const_sub (1 : ℂ)).const_mul _)) hw)).const_mul
      _).differentiableWithinAt
  let O₂ : Set ℂ := O₁ ∩ oymaPDisc θ a ⁻¹' Complex.slitPlane
  have hO₂_open : IsOpen O₂ :=
    hp_diff₁.continuousOn.isOpen_inter_preimage hO₁_open Complex.isOpen_slitPlane
  have hv_diff₂ : DifferentiableOn ℂ (oymaVDisc θ a) O₂ :=
    (hp_diff₁.mono inter_subset_left).cpow_const fun _ (hw : _ ∈ O₂) ↦ hw.2
  let W : Set ℂ := O₂ ∩ {w : ℂ | oymaVDisc θ a w + starRingEnd ℂ (oymaV0 θ a) ≠ 0}
  have hW_open : IsOpen W :=
    (hv_diff₂.continuousOn.add continuousOn_const).isOpen_inter_preimage hO₂_open
      isOpen_compl_singleton
  have hg_diff : DifferentiableOn ℂ (oymaBaseG θ a) W :=
    (((hv_diff₂.mono inter_subset_left).sub_const _).div
      ((hv_diff₂.mono inter_subset_left).add_const _) fun _ (hw : _ ∈ W) ↦ hw.2).const_mul _
  have hUW : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseArc a) ⊆ W := by
    rintro w (hw | ⟨ζ, hζ, rfl⟩)
    · exact ⟨⟨oymaMDisc_denom_ne_zero_of_mem_ball a hw, (oymaPDisc_arg_of_mem_ball hθ ha hw).1⟩,
        (norm_sub_sq_lt_norm_add_conj_sq (oymaVDisc_re_pos_of_mem_ball hθ ha hw) hv0_re).1⟩
    · obtain ⟨hd, _, _⟩ := oymaMDisc_on_baseArc ha hζ
      obtain ⟨hslit, _, hvre0, _⟩ := oymaPDisc_and_vDisc_on_baseArc hθ ha hζ
      refine ⟨⟨hd, hslit⟩, fun h0 ↦ ?_⟩
      have hre := congrArg Complex.re h0
      simp only [add_re, hvre0, zero_add, conj_re, zero_re] at hre; linarith
  have hmaps : MapsTo (oymaBaseG θ a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, oymaBaseG, norm_mul, hv0_mI_norm, one_mul]
    exact (norm_sub_sq_lt_norm_add_conj_sq (oymaVDisc_re_pos_of_mem_ball hθ ha hw) hv0_re).2
  obtain ⟨hm0_exp, hm0_hd⟩ := oymaMDisc_zero_and_deriv (a := a)
  have hp0_eq : oymaPDisc θ a 0 =
      Complex.exp (I * ((π - θ / 2 - 2 * Real.arctan a : ℝ) : ℂ)) := by
    dsimp [oymaPDisc]; rw [hm0_exp, ← Complex.exp_add]; congr 1
    simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]; ring
  have hlog_p0 : Complex.log (oymaPDisc θ a 0) =
      I * ((π - θ / 2 - 2 * Real.arctan a : ℝ) : ℂ) := by
    rw [hp0_eq]
    have him_eq : (I * ((π - θ / 2 - 2 * Real.arctan a : ℝ) : ℂ)).im =
        π - θ / 2 - 2 * Real.arctan a := by
      simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    refine Complex.log_exp ?_ ?_ <;> rw [him_eq]
    · linarith [Real.arctan_lt_pi_div_two a, hθ.2, Real.pi_pos]
    · linarith [Real.arctan_pos.mpr ha, hθ.1]
  have hv0_at_zero : oymaVDisc θ a 0 = oymaV0 θ a := by
    dsimp [oymaVDisc]; rw [Complex.cpow_def_of_ne_zero (hp0_eq ▸ Complex.exp_ne_zero _), hlog_p0]
    have hreal : (π - θ / 2 - 2 * Real.arctan a) * oymaBeta θ = π / 2 - oymaDelta θ a := by
      dsimp [oymaDelta]; linarith [oymaBeta_mul_pi_sub_half hθ]
    rw [mul_assoc, ← Complex.ofReal_mul, hreal, exp_I_mul_real_eq_cos_add_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; dsimp [oymaV0]; ring
  have hg_zero : oymaBaseG θ a 0 = 0 := by simp [oymaBaseG, hv0_at_zero]
  have hp0_hd : HasDerivAt (oymaPDisc θ a)
      (((4 * a / (1 + a ^ 2) : ℝ) : ℂ) * I * oymaPDisc θ a 0) 0 := by
    dsimp [oymaPDisc]
    exact (hm0_hd.const_mul (Complex.exp (I * ((π - θ / 2 : ℝ) : ℂ)))).congr_deriv (by ring)
  have hp0_slit : oymaPDisc θ a 0 ∈ Complex.slitPlane :=
    (oymaPDisc_arg_of_mem_ball hθ ha (mem_ball_self zero_lt_one)).1
  have hv0_hd : HasDerivAt (oymaVDisc θ a)
      ((oymaBeta θ : ℂ) * ((4 * a / (1 + a ^ 2) : ℝ) : ℂ) * I * oymaV0 θ a) 0 := by
    refine (hp0_hd.cpow_const (c := (oymaBeta θ : ℂ)) hp0_slit).congr_deriv ?_
    have hp0_ne : oymaPDisc θ a 0 ≠ 0 := Complex.slitPlane_ne_zero hp0_slit
    have hpow : oymaPDisc θ a 0 ^ ((oymaBeta θ : ℂ) - 1) * oymaPDisc θ a 0 = oymaV0 θ a := by
      rw [← hv0_at_zero]; dsimp [oymaVDisc]
      rw [Complex.cpow_sub _ _ hp0_ne, Complex.cpow_one, div_mul_cancel₀ _ hp0_ne]
    linear_combination (oymaBeta θ : ℂ) * ((4 * a / (1 + a ^ 2) : ℝ) : ℂ) * I * hpow
  have hsum_ne : oymaVDisc θ a 0 + starRingEnd ℂ (oymaV0 θ a) ≠ 0 :=
    hv0_at_zero.symm ▸ hsum_v0.symm ▸ Complex.ofReal_ne_zero.mpr (by positivity)
  have hg_hd : HasDerivAt (oymaBaseG θ a)
      (((2 * oymaBeta θ * a / ((1 + a ^ 2) * Real.sin (oymaDelta θ a)) : ℝ) : ℂ)) 0 := by
    refine (((hv0_hd.sub_const _).div (hv0_hd.add_const _) hsum_ne).const_mul
      (-I * starRingEnd ℂ (oymaV0 θ a))).congr_deriv ?_
    rw [hv0_at_zero, sub_self, zero_mul, sub_zero, hsum_v0]
    let c₁ : ℝ := 4 * a / (1 + a ^ 2)
    let sδ : ℝ := Real.sin (oymaDelta θ a)
    have h2s : (2 : ℂ) * (sδ : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsinδ_pos.ne')
    change -I * starRingEnd ℂ (oymaV0 θ a) * ((oymaBeta θ : ℂ) * (c₁ : ℂ) * I * oymaV0 θ a *
      ((2 * sδ : ℝ) : ℂ) / ((2 * sδ : ℝ) : ℂ) ^ 2) =
      ((2 * oymaBeta θ * a / ((1 + a ^ 2) * sδ) : ℝ) : ℂ)
    rw [Complex.ofReal_mul (2 : ℝ) sδ, Complex.ofReal_ofNat,
      show -I * starRingEnd ℂ (oymaV0 θ a) *
          ((oymaBeta θ : ℂ) * (c₁ : ℂ) * I * oymaV0 θ a * (2 * (sδ : ℂ)) / (2 * (sδ : ℂ)) ^ 2) =
        ((-I * starRingEnd ℂ (oymaV0 θ a)) * (I * oymaV0 θ a)) *
          ((oymaBeta θ : ℂ) * (c₁ : ℂ) * (2 * (sδ : ℂ)) / ((2 * (sδ : ℂ)) * (2 * (sδ : ℂ)))) by
        ring, hnegI_mul_I, one_mul, mul_div_mul_right _ _ h2s]
    have hreal : oymaBeta θ * c₁ / (2 * sδ) = 2 * oymaBeta θ * a / ((1 + a ^ 2) * sδ) := by
      dsimp [c₁]; field_simp [hsinδ_pos.ne', (show (0 : ℝ) < 1 + a ^ 2 by positivity).ne']; ring
    rw [← hreal]; simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hd_eq := hg_hd.deriv
  have hmass_le : -Real.log (deriv (oymaBaseG θ a) 0).re ≤ a ^ 2 := by
    rw [hd_eq, Complex.ofReal_re]
    have hsin_le : Real.sin (oymaDelta θ a) ≤ 2 * oymaBeta θ * a :=
      (Real.sin_le hδpos.le).trans
        (mul_le_mul_of_nonneg_left (arctan_le_self_of_nonneg ha.le) (by positivity))
    have hinv_le : (1 + a ^ 2)⁻¹ ≤
        2 * oymaBeta θ * a / ((1 + a ^ 2) * Real.sin (oymaDelta θ a)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith [show (0 : ℝ) ≤ 1 + a ^ 2 by positivity]
    have hlog_ge := Real.log_le_log (by positivity) hinv_le
    rw [Real.log_inv] at hlog_ge
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + a ^ 2 by positivity)]
  have hunimod : ∀ ζ ∈ oymaBaseArc a, ‖oymaBaseG θ a (ζ : ℂ)‖ = 1 := fun ζ hζ ↦ by
    obtain ⟨_, _, hvre0, _⟩ := oymaPDisc_and_vDisc_on_baseArc hθ ha hζ
    let y : ℝ := (oymaVDisc θ a (ζ : ℂ)).im
    have hv_im : oymaVDisc θ a (ζ : ℂ) = (y : ℂ) * I := by
      rw [← Complex.re_add_im (oymaVDisc θ a (ζ : ℂ)), hvre0]; simp [y]
    have hsq : ‖oymaVDisc θ a (ζ : ℂ) - oymaV0 θ a‖ ^ 2 =
        ‖oymaVDisc θ a (ζ : ℂ) + starRingEnd ℂ (oymaV0 θ a)‖ ^ 2 := by
      rw [hv_im]; simp only [oymaV0, Complex.sq_norm, Complex.normSq_apply, sub_re, add_re,
        conj_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, sub_im, add_im, conj_im, mul_im]; ring
    have hd_v : oymaVDisc θ a (ζ : ℂ) + starRingEnd ℂ (oymaV0 θ a) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, hvre0, zero_add, conj_re, zero_re] at hre; linarith
    rw [oymaBaseG, norm_mul, hv0_mI_norm, one_mul, norm_div,
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, div_self (norm_ne_zero_iff.mpr hd_v)]
  exact ⟨hU_open, ⟨W, hW_open, hUW, hg_diff⟩, hmaps, hg_zero, hg_hd,
    by rw [hd_eq, Complex.ofReal_re]; positivity, by rw [hd_eq, Complex.ofReal_im],
    hmass_le, hunimod⟩

private def oymaW1 (θ a : ℝ) (z : ℂ) : ℂ := I * oymaV0 θ a * z

private def oymaVInv (θ a : ℝ) (z : ℂ) : ℂ :=
  (Real.sin (oymaDelta θ a) : ℂ) * ((1 + oymaW1 θ a z) / (1 - oymaW1 θ a z)) +
    I * (Real.cos (oymaDelta θ a) : ℂ)

private def oymaPInv (θ a : ℝ) (z : ℂ) : ℂ := (oymaVInv θ a z) ^ ((oymaAlpha θ : ℝ) : ℂ)

private def oymaMInv (θ a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-I * ((π - θ / 2 : ℝ) : ℂ)) * oymaPInv θ a z

/-- Base elementary mushroom inverse map `ψ_{θ, a} : ℂ → ℂ` centered at `-1 : Circle`. -/
def oymaBasePsi (θ a : ℝ) (z : ℂ) : ℂ :=
  (I * (a : ℂ) * (1 + oymaMInv θ a z) - (1 - oymaMInv θ a z)) /
    ((1 - oymaMInv θ a z) + I * (a : ℂ) * (1 + oymaMInv θ a z))

/-- Definitional formula for `oymaBasePsi`. -/
theorem oymaBasePsi_def (θ a : ℝ) (z : ℂ) :
    oymaBasePsi θ a z =
      let v₀ := (Real.sin (oymaDelta θ a) : ℂ) + I * (Real.cos (oymaDelta θ a) : ℂ)
      let w₁ := I * v₀ * z
      let v := (Real.sin (oymaDelta θ a) : ℂ) * ((1 + w₁) / (1 - w₁)) +
        I * (Real.cos (oymaDelta θ a) : ℂ)
      let p := v ^ ((oymaAlpha θ : ℝ) : ℂ)
      let m := Complex.exp (-I * ((π - θ / 2 : ℝ) : ℂ)) * p
      (I * (a : ℂ) * (1 + m) - (1 - m)) / ((1 - m) + I * (a : ℂ) * (1 + m)) := by rfl

private lemma oymaVInv_of_mem_ball {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - oymaW1 θ a z ≠ 0 ∧ 0 < (oymaVInv θ a z).re ∧
      oymaVInv θ a z ∈ Complex.slitPlane ∧ |(oymaVInv θ a z).arg| < π / 2 := by
  obtain ⟨_, _, hsinδ_pos⟩ := oymaDelta_bounds hθ ha
  let u : ℂ := oymaW1 θ a z
  have hu_lt : ‖u‖ < 1 := by
    dsimp [u, oymaW1]
    rw [norm_mul, norm_mul, Complex.norm_I, (norm_oymaV0 θ a).1, one_mul, one_mul]
    exact mem_ball_zero_iff.mp hz
  have h1w_ne : 1 - u ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by rw [← h1, norm_one] at hu_lt; linarith
  have hre_cay : 0 < ((1 + u) / (1 - u)).re := by
    have hconj_ne : starRingEnd ℂ (1 - u) ≠ 0 := fun h ↦
      h1w_ne ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
    have hmul : (1 + u) * starRingEnd ℂ (1 - u) =
        ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) + I * ((2 * u.im : ℝ) : ℂ) := by
      simp only [Complex.sq_norm, Complex.normSq_apply]; refine Complex.ext ?_ ?_ <;> simp <;> ring
    have hdiv : (1 + u) / (1 - u) =
        (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) + I * ((2 * u.im : ℝ) : ℂ)) * (((‖1 - u‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← mul_div_mul_right _ _ hconj_ne, hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        div_eq_mul_inv, Complex.ofReal_inv]
    have hre_eq : ((1 + u) / (1 - u)).re = (1 - ‖u‖ ^ 2) * (‖1 - u‖ ^ 2)⁻¹ := by
      rw [hdiv]; simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul,
        sub_zero, add_im, mul_im, mul_zero, add_zero]
    exact hre_eq ▸ mul_pos (by nlinarith [norm_nonneg u])
      (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr h1w_ne)))
  have hre_v : 0 < (oymaVInv θ a z).re := by
    have h : (oymaVInv θ a z).re = Real.sin (oymaDelta θ a) * ((1 + u) / (1 - u)).re := by
      dsimp [oymaVInv, u]
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, one_mul, add_zero]
    exact h ▸ mul_pos hsinδ_pos hre_cay
  exact ⟨h1w_ne, hre_v, Complex.mem_slitPlane_iff.mpr (Or.inl hre_v),
    abs_lt.mpr ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre_v),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_v)⟩⟩

private lemma oymaVInv_of_cayley {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) {v : ℂ}
    (hv_ne : v + starRingEnd ℂ (oymaV0 θ a) ≠ 0) :
    let z := (-I * starRingEnd ℂ (oymaV0 θ a)) *
      ((v - oymaV0 θ a) / (v + starRingEnd ℂ (oymaV0 θ a)))
    1 - oymaW1 θ a z ≠ 0 ∧ oymaVInv θ a z = v := by
  intro z
  obtain ⟨_, _, hsinδ_pos⟩ := oymaDelta_bounds hθ ha
  obtain ⟨_, _, _, _, hsum_v0, hnegI_mul_I⟩ := norm_oymaV0 θ a
  let v₀ := oymaV0 θ a
  have hiv0 : (I * v₀) * (-I * starRingEnd ℂ v₀) = 1 := by rw [mul_comm]; exact hnegI_mul_I
  have hw1_eq : oymaW1 θ a z = (v - v₀) / (v + starRingEnd ℂ v₀) := by
    dsimp [oymaW1, z]
    rw [show I * v₀ * (-I * starRingEnd ℂ v₀ * ((v - v₀) / (v + starRingEnd ℂ v₀))) =
      ((I * v₀) * (-I * starRingEnd ℂ v₀)) * ((v - v₀) / (v + starRingEnd ℂ v₀)) by ring,
      hiv0, one_mul]
  have h1_sub : 1 - (v - v₀) / (v + starRingEnd ℂ v₀) =
      (v₀ + starRingEnd ℂ v₀) / (v + starRingEnd ℂ v₀) := by rw [one_sub_div hv_ne]; congr 1; ring
  refine ⟨by rw [hw1_eq, h1_sub, hsum_v0]; exact
    div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hv_ne, ?_⟩
  dsimp [oymaVInv]; rw [hw1_eq]
  have h1_add : 1 + (v - v₀) / (v + starRingEnd ℂ v₀) =
      (2 * v - (v₀ - starRingEnd ℂ v₀)) / (v + starRingEnd ℂ v₀) := by
    rw [one_add_div hv_ne]; congr 1; ring
  have hv0_diff : v₀ - starRingEnd ℂ v₀ = 2 * I * (Real.cos (oymaDelta θ a) : ℂ) := by
    dsimp [v₀, oymaV0]; refine Complex.ext ?_ ?_ <;>
      simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im, mul_re,
        mul_im, I_re, I_im, re_ofNat, im_ofNat] <;> ring
  have hs_ne : (Real.sin (oymaDelta θ a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinδ_pos.ne'
  rw [h1_add, h1_sub, div_div_div_cancel_right₀ hv_ne, hsum_v0, hv0_diff,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hs_ne]; ring

private lemma oymaMInv_polar {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ ψ ∈ Ioo (-2 * π + θ) 0,
      oymaMInv θ a z = (r : ℂ) * Complex.exp (I * (ψ : ℂ)) := by
  obtain ⟨_, hre_v, _, harg_v⟩ := oymaVInv_of_mem_ball hθ ha hz
  have hv_ne : oymaVInv θ a z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre_v; linarith
  have hαpos : 0 < oymaAlpha θ := div_pos (by linarith [hθ.2, Real.pi_pos]) Real.pi_pos
  have hα_half : oymaAlpha θ * (π / 2) = π - θ / 2 := by
    dsimp [oymaAlpha]; field_simp [Real.pi_ne_zero]
  have hγ_lt : |oymaAlpha θ * (oymaVInv θ a z).arg| < π - θ / 2 := by
    rw [abs_mul, abs_of_pos hαpos, ← hα_half]; exact mul_lt_mul_of_pos_left harg_v hαpos
  refine ⟨‖oymaVInv θ a z‖ ^ oymaAlpha θ, Real.rpow_pos_of_pos (norm_pos_iff.mpr hv_ne) _,
    oymaAlpha θ * (oymaVInv θ a z).arg - (π - θ / 2),
    ⟨by linarith [(abs_lt.mp hγ_lt).1], by linarith [(abs_lt.mp hγ_lt).2]⟩, ?_⟩
  dsimp [oymaMInv, oymaPInv]
  rw [cpow_ofReal_eq_norm_rpow_mul_exp hv_ne,
    show Complex.exp (-I * ((π - θ / 2 : ℝ) : ℂ)) *
        (((‖oymaVInv θ a z‖ ^ oymaAlpha θ : ℝ) : ℂ) *
          Complex.exp (I * ((oymaAlpha θ * (oymaVInv θ a z).arg : ℝ) : ℂ))) =
      ((‖oymaVInv θ a z‖ ^ oymaAlpha θ : ℝ) : ℂ) *
        (Complex.exp (I * ((oymaAlpha θ * (oymaVInv θ a z).arg : ℝ) : ℂ)) *
          Complex.exp (-I * ((π - θ / 2 : ℝ) : ℂ))) by ring,
    ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma oymaMInv_denom_and_loc_of_mem_ball {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2))
    (ha : 0 < a) (ha_le : a ≤ Real.tan (θ / 2) / 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - oymaMInv θ a z) + I * (a : ℂ) * (1 + oymaMInv θ a z) ≠ 0 ∧
      (oymaBasePsi θ a z ∈ ball (0 : ℂ) 1 ∨
        oymaBasePsi θ a z ∈ closedBall (-1 : ℂ) (4 * a / Real.tan (θ / 2))) := by
  obtain ⟨r, hr, ψ, hψ_bounds, hm_polar⟩ := oymaMInv_polar hθ ha hz
  let m : ℂ := oymaMInv θ a z
  rcases lt_or_ge (-π) ψ with hψ_gt | hψ_le
  · have hm_im : m.im < 0 := by
      have him : ((r : ℂ) * Complex.exp (I * (ψ : ℂ))).im = r * Real.sin ψ := by
        rw [exp_I_mul_real_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [mul_im, ofReal_re, ofReal_im, add_re, add_im, mul_re, I_re, I_im]; ring
      rw [show m = oymaMInv θ a z from rfl, hm_polar, him]
      have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hψ_bounds.2) (by linarith)
      rw [Real.sin_neg, neg_pos] at hpos; exact mul_neg_of_pos_of_neg hr hpos
    let Q : ℂ := I * (a : ℂ) * (1 + m); let R : ℂ := 1 - m
    have hdiff_sq : ‖R + Q‖ ^ 2 - ‖Q - R‖ ^ 2 = -8 * a * m.im := by
      dsimp [Q, R]; simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hlt_sq : ‖Q - R‖ ^ 2 < ‖R + Q‖ ^ 2 := by nlinarith
    have hR_Q_pos : 0 < ‖R + Q‖ := by
      nlinarith [lt_of_le_of_lt (sq_nonneg _) hlt_sq, norm_nonneg (R + Q)]
    refine ⟨norm_pos_iff.mp hR_Q_pos, Or.inl ?_⟩; rw [mem_ball_zero_iff, oymaBasePsi, norm_div]
    exact (div_lt_one hR_Q_pos).mpr (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt_sq)
  · let φ' : ℝ := ψ + 2 * π
    have hφ'_bounds : θ < φ' ∧ φ' ≤ π :=
      ⟨by dsimp [φ']; linarith [hψ_bounds.1], by dsimp [φ']; linarith [hψ_le]⟩
    have hm_φ' : m = (r : ℂ) * ((Real.cos φ' : ℂ) + (Real.sin φ' : ℂ) * I) := by
      rw [show m = oymaMInv θ a z from rfl, hm_polar]; congr 1
      have hsub : I * (φ' : ℂ) = I * (ψ : ℂ) + (2 * π : ℂ) * I := by dsimp [φ']; push_cast; ring
      rw [show Complex.exp (I * (ψ : ℂ)) = Complex.exp (I * (φ' : ℂ)) by
        rw [hsub, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one],
        exp_I_mul_real_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos_le : Real.cos φ' ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [hθ.1, hφ'_bounds.1]) hφ'_bounds.2 hφ'_bounds.1.le
    have hθ2_mem : θ / 2 ∈ Ioo 0 (π / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hsin2 := Real.sin_pos_of_pos_of_lt_pi hθ2_mem.1 (by linarith [hθ2_mem.2, Real.pi_pos])
    have hcos2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2_mem.1, Real.pi_pos], hθ2_mem.2⟩
    have hcosθ_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h1m_sq : ‖1 - m‖ ^ 2 = 1 - 2 * r * Real.cos φ' + r ^ 2 := by
      rw [hm_φ']; have hsc := Real.sin_sq_add_cos_sq φ'
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im, mul_re,
        mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, mul_one,
        sub_zero, add_zero, zero_sub]
      nlinarith
    have h1p_sq : ‖1 + m‖ ^ 2 = 1 + 2 * r * Real.cos φ' + r ^ 2 := by
      rw [hm_φ']; have hsc := Real.sin_sq_add_cos_sq φ'
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, one_re, one_im, mul_re,
        mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, mul_one, sub_zero,
        add_zero]
      nlinarith
    have h1m_pos : 0 < ‖1 - m‖ := by
      have hsinθ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hsq_lb : Real.sin θ ^ 2 ≤ ‖1 - m‖ ^ 2 := by
        rw [h1m_sq]; have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (r - Real.cos θ),
          show 2 * r * Real.cos φ' ≤ 2 * r * Real.cos θ by nlinarith]
      nlinarith [lt_of_lt_of_le (sq_pos_of_pos hsinθ) hsq_lb, norm_nonneg (1 - m)]
    have hcot_sq : (Real.sin (θ / 2) * ‖1 + m‖) ^ 2 ≤ (Real.cos (θ / 2) * ‖1 - m‖) ^ 2 := by
      rw [mul_pow, mul_pow, h1p_sq, h1m_sq]
      have hc2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2); have hsc := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h; linarith
      have hdiff : Real.cos (θ / 2) ^ 2 * (1 - 2 * r * Real.cos φ' + r ^ 2) -
          Real.sin (θ / 2) ^ 2 * (1 + 2 * r * Real.cos φ' + r ^ 2) =
          Real.cos θ * (1 + r ^ 2) - 2 * r * Real.cos φ' := by
        linear_combination (1 + r ^ 2) * hc2.symm -
          2 * r * Real.cos φ' * Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith [show 0 ≤ Real.cos θ * (1 - r) ^ 2 by positivity,
        show Real.cos θ * (1 - r) ^ 2 = Real.cos θ * (1 + r ^ 2) - 2 * r * Real.cos θ by ring]
    have hcot := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hcos2.le (norm_nonneg _)) hcot_sq
    have h1p_le : ‖1 + m‖ ≤ ‖1 - m‖ / Real.tan (θ / 2) := by
      rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, le_div_iff₀ hsin2]; linarith
    let D : ℂ := (1 - m) + I * (a : ℂ) * (1 + m)
    have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hθ2_mem.1 hθ2_mem.2
    have hD_lb : ‖1 - m‖ / 2 ≤ ‖D‖ := by
      have ha_mul_le : a * ‖1 + m‖ ≤ ‖1 - m‖ / 2 :=
        calc a * ‖1 + m‖ ≤ (Real.tan (θ / 2) / 2) * (‖1 - m‖ / Real.tan (θ / 2)) :=
              mul_le_mul ha_le h1p_le (norm_nonneg _) (by positivity)
          _ = ‖1 - m‖ / 2 := by field_simp [htan_pos.ne']
      have htri := norm_sub_norm_le (1 - m) (-(I * (a : ℂ) * (1 + m)))
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg ha.le] at htri; dsimp [D]; linarith
    have hD_pos : 0 < ‖D‖ := lt_of_lt_of_le (half_pos h1m_pos) hD_lb
    have hD_ne : (1 - m) + I * (a : ℂ) * (1 + m) ≠ 0 := norm_pos_iff.mp hD_pos
    refine ⟨hD_ne, Or.inr ?_⟩; rw [Metric.mem_closedBall, Complex.dist_eq, sub_neg_eq_add]
    have hadd1 : oymaBasePsi θ a z + 1 = (2 * I * (a : ℂ) * (1 + m)) / D := by
      rw [oymaBasePsi, show oymaMInv θ a z = m from rfl, div_add_one hD_ne]
      dsimp [D]; congr 1; ring
    rw [hadd1, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le, div_le_iff₀ hD_pos]
    calc 2 * a * ‖1 + m‖ ≤ 2 * a * (‖1 - m‖ / Real.tan (θ / 2)) :=
          mul_le_mul_of_nonneg_left h1p_le (by positivity)
      _ = (4 * a / Real.tan (θ / 2)) * (‖1 - m‖ / 2) := by ring
      _ ≤ (4 * a / Real.tan (θ / 2)) * ‖D‖ :=
        mul_le_mul_of_nonneg_left hD_lb (div_nonneg (by positivity) htan_pos.le)

private lemma re_sq_add_im_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z.re ^ 2 + z.im ^ 2 = 1 := by
  have h : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith

private def oymaPsiDomain (θ a : ℝ) : Set ℂ :=
  ({z : ℂ | 1 - oymaW1 θ a z ≠ 0} ∩
    oymaVInv θ a ⁻¹' (Complex.slitPlane ∩
      Complex.arg ⁻¹' Ioo (-(π / oymaAlpha θ)) (π / oymaAlpha θ))) ∩
    {z : ℂ | (1 - oymaMInv θ a z) + I * (a : ℂ) * (1 + oymaMInv θ a z) ≠ 0}

private lemma oymaPsiDomain_open_diff_inj {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    IsOpen (oymaPsiDomain θ a) ∧ DifferentiableOn ℂ (oymaBasePsi θ a) (oymaPsiDomain θ a) ∧
      InjOn (oymaBasePsi θ a) (oymaPsiDomain θ a) := by
  obtain ⟨_, _, hsinδ_pos⟩ := oymaDelta_bounds hθ ha
  obtain ⟨hαpos, _, _⟩ := oymaAlpha_bounds hθ
  let U₁ : Set ℂ := {z : ℂ | 1 - oymaW1 θ a z ≠ 0}
  have hU₁_open : IsOpen U₁ :=
    isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
  have hv_diff₁ : DifferentiableOn ℂ (oymaVInv θ a) U₁ := fun z hz ↦ by
    have hw1_at : DifferentiableAt ℂ (oymaW1 θ a) z := differentiableAt_id.const_mul _
    exact ((((hw1_at.const_add (1 : ℂ)).div (hw1_at.const_sub (1 : ℂ)) hz).const_mul _).add_const
      _).differentiableWithinAt
  let S_arg : Set ℂ :=
    Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo (-(π / oymaAlpha θ)) (π / oymaAlpha θ)
  have hU₂_open : IsOpen (U₁ ∩ oymaVInv θ a ⁻¹' S_arg) :=
    hv_diff₁.continuousOn.isOpen_inter_preimage hU₁_open
      (Complex.continuousOn_arg.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Ioo)
  have hm_diff₂ : DifferentiableOn ℂ (oymaMInv θ a) (U₁ ∩ oymaVInv θ a ⁻¹' S_arg) :=
    ((hv_diff₁.mono inter_subset_left).cpow_const
      fun _ (hz : _ ∈ U₁ ∩ oymaVInv θ a ⁻¹' S_arg) ↦ hz.2.1).const_mul _
  have hΩ_open : IsOpen (oymaPsiDomain θ a) :=
    ((continuousOn_const.sub hm_diff₂.continuousOn).add
      (continuousOn_const.mul (continuousOn_const.add hm_diff₂.continuousOn))).isOpen_inter_preimage
        hU₂_open isOpen_compl_singleton
  have hpsi_diff : DifferentiableOn ℂ (oymaBasePsi θ a) (oymaPsiDomain θ a) := by
    have hm_Ω : DifferentiableOn ℂ (oymaMInv θ a) (oymaPsiDomain θ a) :=
      hm_diff₂.mono inter_subset_left
    exact ((hm_Ω.const_add 1 |>.const_mul _).sub (hm_Ω.const_sub 1)).div
      ((hm_Ω.const_sub 1).add (hm_Ω.const_add 1 |>.const_mul _)) fun _ hz ↦ hz.2
  have h4a_ne : 4 * I * (a : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Complex.ofReal_ne_zero.mpr ha.ne')
  have hpsi_inj : InjOn (oymaBasePsi θ a) (oymaPsiDomain θ a) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hm_eq : oymaMInv θ a z₁ = oymaMInv θ a z₂ := by
      dsimp [oymaBasePsi] at heq; rw [div_eq_div_iff hz₁.2 hz₂.2] at heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (4 * I * (a : ℂ)) *
        (oymaMInv θ a z₁ - oymaMInv θ a z₂) = 0 by linear_combination heq)).resolve_left h4a_ne)
    have hp_eq : oymaPInv θ a z₁ = oymaPInv θ a z₂ := mul_left_cancel₀ (Complex.exp_ne_zero _) hm_eq
    have hv₁_ne := Complex.slitPlane_ne_zero hz₁.1.2.1
    have hv₂_ne := Complex.slitPlane_ne_zero hz₂.1.2.1
    have hnorm_v : ‖oymaVInv θ a z₁‖ = ‖oymaVInv θ a z₂‖ := by
      have hn := congrArg norm hp_eq; dsimp [oymaPInv] at hn
      rw [cpow_ofReal_eq_norm_rpow_mul_exp hv₁_ne, cpow_ofReal_eq_norm_rpow_mul_exp hv₂_ne] at hn
      simp only [norm_mul, norm_exp_I_mul_real, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hn
      exact Real.rpow_left_injOn hαpos.ne' (norm_nonneg _) (norm_nonneg _) hn
    have harg_v : (oymaVInv θ a z₁).arg = (oymaVInv θ a z₂).arg := by
      dsimp [oymaPInv] at hp_eq
      rw [cpow_ofReal_eq_norm_rpow_mul_exp hv₁_ne, cpow_ofReal_eq_norm_rpow_mul_exp hv₂_ne,
        hnorm_v] at hp_eq
      have hr_ne : ((‖oymaVInv θ a z₂‖ ^ oymaAlpha θ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv₂_ne) _).ne'
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hr_ne hp_eq)
      have him : oymaAlpha θ * (oymaVInv θ a z₁).arg =
          oymaAlpha θ * (oymaVInv θ a z₂).arg + (k : ℝ) * (2 * π) := by
        simpa [mul_assoc] using congrArg Complex.im hk
      have hsub : |(oymaVInv θ a z₁).arg - (oymaVInv θ a z₂).arg| < 2 * (π / oymaAlpha θ) :=
        abs_lt.mpr ⟨by linarith [hz₁.1.2.2.1, hz₂.1.2.2.2], by linarith [hz₁.1.2.2.2, hz₂.1.2.2.1]⟩
      have hdiff_lt : |oymaAlpha θ * (oymaVInv θ a z₁).arg -
          oymaAlpha θ * (oymaVInv θ a z₂).arg| < 2 * π := by
        rw [← mul_sub, abs_mul, abs_of_pos hαpos]
        exact (mul_lt_mul_of_pos_left hsub hαpos).trans_eq (by field_simp [hαpos.ne'])
      have hk_bounds := abs_lt.mp hdiff_lt
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < k := by
          exact_mod_cast (show -1 < (k : ℝ) by nlinarith [Real.pi_pos, hk_bounds.1])
        have h2 : k < (1 : ℤ) := by
          exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos, hk_bounds.2])
        omega
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at him; exact mul_left_cancel₀ hαpos.ne' him
    have hv_eq : oymaVInv θ a z₁ = oymaVInv θ a z₂ := by
      rw [← Complex.norm_mul_cos_add_sin_mul_I (oymaVInv θ a z₁),
        ← Complex.norm_mul_cos_add_sin_mul_I (oymaVInv θ a z₂), hnorm_v, harg_v]
    have hw1_eq : oymaW1 θ a z₁ = oymaW1 θ a z₂ := by
      dsimp [oymaVInv] at hv_eq
      have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hsinδ_pos.ne')
        (add_right_cancel hv_eq)
      rw [div_eq_div_iff hz₁.1.1 hz₂.1.1] at h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (oymaW1 θ a z₁ - oymaW1 θ a z₂) = 0
        by linear_combination h2)).resolve_left two_ne_zero)
    dsimp [oymaW1] at hw1_eq
    exact mul_left_cancel₀ (mul_ne_zero I_ne_zero (by
      rw [← norm_ne_zero_iff, (norm_oymaV0 θ a).1]; exact one_ne_zero)) hw1_eq
  exact ⟨hΩ_open, hpsi_diff, hpsi_inj⟩

private lemma oymaPsi_leftInv_step {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    ∀ w ∈ ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseArc a),
      oymaBaseG θ a w ∈ oymaPsiDomain θ a ∧ oymaBasePsi θ a (oymaBaseG θ a w) = w := by
  intro w hw
  obtain ⟨_, _, hβpos⟩ := oymaBeta_bounds hθ
  obtain ⟨_, _, hsinδ_pos⟩ := oymaDelta_bounds hθ ha
  obtain ⟨_, _, hpi_div_α_gt⟩ := oymaAlpha_bounds hθ
  have h4a_ne : 4 * I * (a : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Complex.ofReal_ne_zero.mpr ha.ne')
  have hd_m_and_p : ((1 + w) + I * (a : ℂ) * (1 - w) ≠ 0) ∧
      oymaPDisc θ a w ∈ Complex.slitPlane ∧
      (oymaPDisc θ a w).arg ∈ Ioc (-θ / 2) (π - θ / 2) ∧ 0 ≤ (oymaVDisc θ a w).re := by
    rcases hw with hw_b | ⟨ζ, hζ, rfl⟩
    · obtain ⟨hs, ha_p⟩ := oymaPDisc_arg_of_mem_ball hθ ha hw_b
      exact ⟨oymaMDisc_denom_ne_zero_of_mem_ball a hw_b, hs, Ioo_subset_Ioc_self ha_p,
        (oymaVDisc_re_pos_of_mem_ball hθ ha hw_b).le⟩
    · obtain ⟨hs, harg, hre0, _⟩ := oymaPDisc_and_vDisc_on_baseArc hθ ha hζ
      exact ⟨(oymaMDisc_on_baseArc ha hζ).1, hs,
        by rw [harg]; exact ⟨by linarith [Real.pi_pos, hθ.2], le_rfl⟩, hre0.ge⟩
  obtain ⟨hd_m, hp_slit, hp_arg_mem, hv_re_nn⟩ := hd_m_and_p
  let v := oymaVDisc θ a w; let p := oymaPDisc θ a w
  let m := oymaMDisc a w; let z := oymaBaseG θ a w
  have hp_ne : p ≠ 0 := Complex.slitPlane_ne_zero hp_slit
  have hv_add_ne : v + starRingEnd ℂ (oymaV0 θ a) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [oymaV0, add_re, conj_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul,
      ofReal_im, sub_self, add_zero, zero_re] at hre; linarith
  obtain ⟨h1w_ne, hv_inv_eq⟩ := oymaVInv_of_cayley hθ ha hv_add_ne
  change 1 - oymaW1 θ a z ≠ 0 at h1w_ne; change oymaVInv θ a z = v at hv_inv_eq
  have hβ_arg_bounds : oymaBeta θ * p.arg ∈ Ioc (-(π / 2)) (π / 2) :=
    ⟨by have h1 := mul_lt_mul_of_pos_left hp_arg_mem.1 hβpos; nlinarith [hθ.1, hθ.2, Real.pi_pos],
      (mul_le_mul_of_nonneg_left hp_arg_mem.2 hβpos.le).trans_eq (oymaBeta_mul_pi_sub_half hθ)⟩
  have hv_arg_eq : v.arg = oymaBeta θ * p.arg := by
    dsimp [v, oymaVDisc]; rw [cpow_ofReal_eq_norm_rpow_mul_exp hp_ne, exp_I_mul_real_eq_cos_add_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp_ne) _)
      ⟨by linarith [hβ_arg_bounds.1, Real.pi_pos], by linarith [hβ_arg_bounds.2, Real.pi_pos]⟩
  have hv_slit : v ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨by rw [hv_arg_eq]; linarith [hβ_arg_bounds.2, Real.pi_pos], ?_⟩
    dsimp [v, oymaVDisc]; rw [cpow_ofReal_eq_norm_rpow_mul_exp hp_ne]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp_ne) _).ne') (Complex.exp_ne_zero _)
  have hv_arg_lt_α : |v.arg| < π / oymaAlpha θ :=
    (hv_arg_eq ▸ abs_le.mpr ⟨hβ_arg_bounds.1.le, hβ_arg_bounds.2⟩).trans_lt hpi_div_α_gt
  have hp_inv_eq : oymaPInv θ a z = p := by
    dsimp [oymaPInv]; rw [hv_inv_eq]
    have hv_ne : v ≠ 0 := Complex.slitPlane_ne_zero hv_slit
    have hv_norm : ‖v‖ = ‖p‖ ^ oymaBeta θ := by
      dsimp [v, oymaVDisc]
      rw [cpow_ofReal_eq_norm_rpow_mul_exp hp_ne, norm_mul, norm_exp_I_mul_real, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [cpow_ofReal_eq_norm_rpow_mul_exp hv_ne, hv_norm, ← Real.rpow_mul (norm_nonneg p),
      (oymaAlpha_mul_oymaBeta hθ).2, Real.rpow_one, hv_arg_eq, ← mul_assoc,
      (oymaAlpha_mul_oymaBeta hθ).1, one_mul, exp_I_mul_real_eq_cos_add_sin,
      Complex.norm_mul_cos_add_sin_mul_I]
  have hm_inv_eq : oymaMInv θ a z = m := by
    dsimp [oymaMInv]; rw [hp_inv_eq]; dsimp [p, oymaPDisc]
    rw [← mul_assoc, ← Complex.exp_add,
      show -I * ((π - θ / 2 : ℝ) : ℂ) + I * ((π - θ / 2 : ℝ) : ℂ) = 0 by ring,
      Complex.exp_zero, one_mul]
  have hd_psi_eq : (1 - m) + I * (a : ℂ) * (1 + m) =
      (4 * I * (a : ℂ)) / ((1 + w) + I * (a : ℂ) * (1 - w)) := by
    dsimp [m, oymaMDisc]; field_simp [hd_m]; ring
  have hnum_psi_eq : I * (a : ℂ) * (1 + m) - (1 - m) =
      (4 * I * (a : ℂ) * w) / ((1 + w) + I * (a : ℂ) * (1 - w)) := by
    dsimp [m, oymaMDisc]; field_simp [hd_m]; ring
  have hd_psi_ne : (1 - oymaMInv θ a z) + I * (a : ℂ) * (1 + oymaMInv θ a z) ≠ 0 := by
    rw [hm_inv_eq, hd_psi_eq]; exact div_ne_zero h4a_ne hd_m
  refine ⟨⟨⟨h1w_ne, by rw [hv_inv_eq]; exact hv_slit,
    by rw [hv_inv_eq]; exact abs_lt.mp hv_arg_lt_α⟩, hd_psi_ne⟩, ?_⟩
  dsimp [oymaBasePsi]
  rw [hm_inv_eq, hnum_psi_eq, hd_psi_eq, div_div_div_cancel_right₀ hd_m,
    mul_div_cancel_left₀ w h4a_ne]

private lemma oymaBaseG_subset_baseNewArc {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    oymaBaseG θ a '' (((↑) : Circle → ℂ) '' oymaBaseArc a) ⊆
      (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) := by
  obtain ⟨hδpos, hδlt, _⟩ := oymaDelta_bounds hθ ha; let δ := oymaDelta θ a
  have hcos_sub := one_sub_cos_eq δ
  have hcos_add : 1 + Real.cos δ = 2 * Real.cos (δ / 2) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (δ / 2); linarith
  have hcos2_pos : 0 < Real.cos (δ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin2_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδpos) (by linarith)
  rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
  have hz1 : ‖oymaBaseG θ a (ζ : ℂ)‖ = 1 := (oymaBaseG_properties hθ ha).2.2.2.2.2.2.2.2 ζ hζ
  refine ⟨⟨oymaBaseG θ a (ζ : ℂ), mem_sphere_zero_iff_norm.mpr hz1⟩, ?_, rfl⟩
  obtain ⟨_, _, hvre0, hy_pos⟩ := oymaPDisc_and_vDisc_on_baseArc hθ ha hζ
  let y : ℝ := (oymaVDisc θ a (ζ : ℂ)).im
  have hv_im : oymaVDisc θ a (ζ : ℂ) = (y : ℂ) * I := by
    rw [← Complex.re_add_im (oymaVDisc θ a (ζ : ℂ)), hvre0]; simp [y]
  let D := oymaVDisc θ a (ζ : ℂ) + starRingEnd ℂ (oymaV0 θ a)
  have hd_v : D ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [D, oymaV0, add_re, hvre0, zero_add, conj_re, ofReal_re, mul_re, I_re, zero_mul,
      I_im, one_mul, ofReal_im, sub_self, zero_re] at hre
    linarith [(oymaDelta_bounds hθ ha).2.2]
  have h1z : 1 + oymaBaseG θ a (ζ : ℂ) =
      (((1 + y : ℝ) : ℂ) * ((Real.sin δ : ℂ) + I * ((1 - Real.cos δ : ℝ) : ℂ))) / D := by
    rw [oymaBaseG, ← mul_div_assoc, one_add_div hd_v]; congr 1; dsimp [D]; rw [hv_im]
    dsimp [oymaV0, δ]; have hsc := Real.sin_sq_add_cos_sq (oymaDelta θ a)
    refine Complex.ext ?_ ?_ <;>
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re,
        ofReal_im, I_re, I_im, neg_re, neg_im]
    · ring
    · linear_combination hsc
  have hD_sq : ‖D‖ ^ 2 = 1 - 2 * y * Real.cos δ + y ^ 2 := by
    dsimp [D]; rw [hv_im]; dsimp [oymaV0, δ]; have hsc := Real.sin_sq_add_cos_sq (oymaDelta θ a)
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im, conj_re,
      conj_im, ofReal_re, ofReal_im, I_re, I_im]; nlinarith
  have hN_sq : ‖((Real.sin δ : ℂ) + I * ((1 - Real.cos δ : ℝ) : ℂ))‖ ^ 2 =
      4 * Real.sin (δ / 2) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq δ
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re,
      ofReal_im, I_re, I_im]; nlinarith [hcos_sub]
  have hD_lt : ‖D‖ ^ 2 < (1 + y) ^ 2 := by
    rw [hD_sq]; nlinarith [mul_pos (show 0 < y from hy_pos) (sq_pos_of_pos hcos2_pos), hcos_add]
  change 2 * Real.sin (δ / 2) < ‖1 + oymaBaseG θ a (ζ : ℂ)‖
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [h1z, norm_div, div_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [show 0 < y from hy_pos]), mul_pow, mul_pow, hN_sq,
    lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hd_v))]
  nlinarith [sq_pos_of_pos hsin2_pos]

private lemma oymaVInv_on_baseNewArc {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    {ξ : Circle} (hξ : ξ ∈ oymaBaseNewArc θ a) :
    1 - oymaW1 θ a (ξ : ℂ) ≠ 0 ∧ oymaVInv θ a (ξ : ℂ) ∈ Complex.slitPlane ∧
      (oymaVInv θ a (ξ : ℂ)).arg = π / 2 ∧ 0 < ‖oymaVInv θ a (ξ : ℂ)‖ ∧
      oymaMInv θ a (ξ : ℂ) = ((‖oymaVInv θ a (ξ : ℂ)‖ ^ oymaAlpha θ : ℝ) : ℂ) := by
  obtain ⟨hδpos, hδlt, _⟩ := oymaDelta_bounds hθ ha; let δ := oymaDelta θ a
  have hcos_sub := one_sub_cos_eq δ
  have hsin2_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδpos) (by linarith)
  have hz_sq := re_sq_add_im_sq_of_norm_eq_one (Circle.norm_coe ξ)
  have h1z_gt : 4 * Real.sin (δ / 2) ^ 2 < ‖1 + (ξ : ℂ)‖ ^ 2 := by
    have hp := pow_lt_pow_left₀ (show 2 * Real.sin (δ / 2) < ‖1 + (ξ : ℂ)‖ from hξ)
      (by positivity) two_ne_zero
    rwa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
  have hz_re_cos : 0 < (ξ : ℂ).re + Real.cos δ := by
    have h1z_sq : ‖1 + (ξ : ℂ)‖ ^ 2 = 2 + 2 * (ξ : ℂ).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hz_sq]
    nlinarith [hcos_sub]
  let u := oymaW1 θ a (ξ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u, oymaW1]; rw [norm_mul, norm_mul, Complex.norm_I, (norm_oymaV0 θ a).1, one_mul,
      one_mul, Circle.norm_coe ξ]
  have husq := re_sq_add_im_sq_of_norm_eq_one hu_norm
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
    have hξ_eq : (ξ : ℂ) = -I * starRingEnd ℂ (oymaV0 θ a) := by
      calc (ξ : ℂ) = ((-I * starRingEnd ℂ (oymaV0 θ a)) * (I * oymaV0 θ a)) * (ξ : ℂ) := by
            rw [(norm_oymaV0 θ a).2.2.2.2.2, one_mul]
        _ = (-I * starRingEnd ℂ (oymaV0 θ a)) * u := by dsimp [u, oymaW1]; ring
        _ = -I * starRingEnd ℂ (oymaV0 θ a) := by rw [← h1, mul_one]
    have hre := congrArg Complex.re hξ_eq
    have hre_rhs : (-I * starRingEnd ℂ (oymaV0 θ a)).re = -Real.cos (oymaDelta θ a) := by
      dsimp [oymaV0]
      simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re, conj_im, add_re, add_im,
        ofReal_re, ofReal_im]; ring
    rw [hre_rhs] at hre; linarith
  have hconj_ne : starRingEnd ℂ (1 - u) ≠ 0 := fun h ↦
    h1u_ne ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  have hcay_im : (1 + u) / (1 - u) = I * ((2 * u.im / ‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : (1 + u) * starRingEnd ℂ (1 - u) = I * ((2 * u.im : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_ <;> simp <;> nlinarith [husq]
    have hden : (1 - u) * starRingEnd ℂ (1 - u) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← mul_div_mul_right _ _ hconj_ne, hmul, hden, mul_div_assoc, Complex.ofReal_div]
  let y : ℝ := Real.sin δ * (2 * u.im / ‖1 - u‖ ^ 2) + Real.cos δ
  have hv_eq : oymaVInv θ a (ξ : ℂ) = (y : ℂ) * I := by
    dsimp [oymaVInv, y, δ]; rw [show oymaW1 θ a (ξ : ℂ) = u from rfl, hcay_im]; push_cast; ring
  have hy_pos : 0 < y := by
    have hden_pos : 0 < ‖1 - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1u_ne)
    have h1u_sq : ‖1 - u‖ ^ 2 = 2 - 2 * u.re := by
      simp only [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [husq]
    have hnum_eq : Real.sin δ * (2 * u.im) + Real.cos δ * ‖1 - u‖ ^ 2 =
        2 * ((ξ : ℂ).re + Real.cos δ) := by
      rw [h1u_sq]; have hsc := Real.sin_sq_add_cos_sq (oymaDelta θ a); dsimp [u, oymaW1, oymaV0, δ]
      simp only [mul_re, mul_im, add_re, add_im, I_re, I_im, ofReal_re, ofReal_im]
      linear_combination 2 * (ξ : ℂ).re * hsc
    have hy_mul : y * ‖1 - u‖ ^ 2 = 2 * ((ξ : ℂ).re + Real.cos δ) := by
      dsimp [y]; field_simp [hden_pos.ne']; linarith [hnum_eq]
    nlinarith
  have hv_arg : (oymaVInv θ a (ξ : ℂ)).arg = π / 2 := by
    have hv_cs : oymaVInv θ a (ξ : ℂ) =
        (y : ℂ) * (Complex.cos ((π / 2 : ℝ) : ℂ) + Complex.sin ((π / 2 : ℝ) : ℂ) * I) := by
      rw [hv_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    exact hv_cs ▸ Complex.arg_mul_cos_add_sin_mul_I hy_pos ⟨by linarith [Real.pi_pos], by linarith⟩
  have hv_norm : ‖oymaVInv θ a (ξ : ℂ)‖ = y := by
    rw [hv_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
  have hv_slit : oymaVInv θ a (ξ : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hv_eq]; simp [hy_pos.ne']))
  have hα_half : oymaAlpha θ * (π / 2) = π - θ / 2 := by
    dsimp [oymaAlpha]; field_simp [Real.pi_ne_zero]
  refine ⟨h1u_ne, hv_slit, hv_arg, hv_norm ▸ hy_pos, ?_⟩
  dsimp [oymaMInv, oymaPInv]
  rw [cpow_ofReal_eq_norm_rpow_mul_exp (Complex.slitPlane_ne_zero hv_slit), hv_arg, hα_half,
    ← mul_assoc, mul_comm (Complex.exp _) ((‖oymaVInv θ a (ξ : ℂ)‖ ^ oymaAlpha θ : ℝ) : ℂ),
    mul_assoc, ← Complex.exp_add,
    show -I * ((π - θ / 2 : ℝ) : ℂ) + I * ((π - θ / 2 : ℝ) : ℂ) = 0 by ring,
    Complex.exp_zero, mul_one]

private lemma oymaBaseNewArc_subset_image_baseArc {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) ⊆
      oymaBaseG θ a '' (((↑) : Circle → ℂ) '' oymaBaseArc a) := by
  obtain ⟨_, _, hpsi_inj⟩ := oymaPsiDomain_open_diff_inj hθ ha
  obtain ⟨_, _, hpi_div_α_gt⟩ := oymaAlpha_bounds hθ
  rintro _ ⟨(ξ : Circle), hξ, rfl⟩
  obtain ⟨h1u_ne, hv_slit, hv_arg, hv_norm_pos, hm_eq_s⟩ := oymaVInv_on_baseNewArc hθ ha hξ
  let s : ℝ := ‖oymaVInv θ a (ξ : ℂ)‖ ^ oymaAlpha θ
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hv_norm_pos _
  let Dw : ℂ := (1 - (s : ℂ)) + I * (a : ℂ) * (1 + (s : ℂ))
  have hDw_ne : Dw ≠ 0 := fun h0 ↦ by
    have him : Dw.im = a * (1 + s) := by dsimp [Dw]; simp
    have him0 : Dw.im = 0 := by rw [h0, zero_im]
    nlinarith
  have hξ_Ω : (ξ : ℂ) ∈ oymaPsiDomain θ a := by
    refine ⟨⟨h1u_ne, hv_slit, abs_lt.mp (by
      rw [hv_arg, abs_of_pos (half_pos Real.pi_pos)]; exact hpi_div_α_gt)⟩, ?_⟩
    change (1 - oymaMInv θ a (ξ : ℂ)) + I * (a : ℂ) * (1 + oymaMInv θ a (ξ : ℂ)) ≠ 0
    rw [hm_eq_s]; exact hDw_ne
  let w := oymaBasePsi θ a (ξ : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖I * (a : ℂ) * (1 + (s : ℂ)) - (1 - (s : ℂ))‖ ^ 2 = ‖Dw‖ ^ 2 := by
      dsimp [Dw]; simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    dsimp [w, oymaBasePsi]; rw [hm_eq_s, norm_div,
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, div_self (norm_ne_zero_iff.mpr hDw_ne)]
  let ζ : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
  have hζ_arc : ζ ∈ oymaBaseArc a := by
    change 2 * Real.sin (Real.arctan a) < ‖1 + w‖; rw [Real.sin_arctan]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have h1w : 1 + w = (2 * I * (a : ℂ) * (1 + (s : ℂ))) / Dw := by
      dsimp [w, oymaBasePsi]; rw [hm_eq_s, one_add_div hDw_ne]; dsimp [Dw]; congr 1; ring
    have hDw_sq : ‖Dw‖ ^ 2 = (1 - s) ^ 2 + a ^ 2 * (1 + s) ^ 2 := by
      dsimp [Dw]; simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [h1w, norm_div, div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
      show (2 : ℝ) ^ 2 * (a ^ 2 / (1 + a ^ 2)) = 4 * a ^ 2 / (1 + a ^ 2) by ring,
      div_lt_div_iff₀ (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hDw_ne)), norm_mul,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ha.le, show (1 : ℂ) + (s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, hDw_sq]
    nlinarith [sq_pos_of_pos ha]
  obtain ⟨hgw_Ω, hpsi_gw⟩ := oymaPsi_leftInv_step hθ ha (ζ : ℂ) (Or.inr ⟨ζ, hζ_arc, rfl⟩)
  exact ⟨(ζ : ℂ), ⟨ζ, hζ_arc, rfl⟩, hpsi_inj hgw_Ω hξ_Ω hpsi_gw⟩

/-- `oymaBaseG θ a` maps the unconsumed boundary arc `oymaBaseArc a` onto `oymaBaseNewArc θ a`. -/
theorem oymaBaseG_image_baseArc {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) :
    oymaBaseG θ a '' (((↑) : Circle → ℂ) '' oymaBaseArc a) =
      (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) :=
  Subset.antisymm (oymaBaseG_subset_baseNewArc hθ ha) (oymaBaseNewArc_subset_image_baseArc hθ ha)

/-- Complete mapping, holomorphicity, injectivity, mushroom localization, boundary-arc bijection,
and inverse specification for `oymaBasePsi θ a`. -/
theorem oymaBasePsi_properties {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a)
    (ha_le : a ≤ Real.tan (θ / 2) / 2) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧
      ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) ⊆ Ω ∧
      DifferentiableOn ℂ (oymaBasePsi θ a) Ω ∧ InjOn (oymaBasePsi θ a) Ω ∧
      oymaBasePsi θ a '' ball (0 : ℂ) 1 ⊆
        ball (0 : ℂ) 1 ∪ closedBall (-1 : ℂ) (4 * a / Real.tan (θ / 2)) ∧
      LeftInvOn (oymaBasePsi θ a) (oymaBaseG θ a)
        (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseArc a)) ∧
      InjOn (oymaBaseG θ a) (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseArc a)) ∧
      MapsTo (oymaBasePsi θ a) (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a)
        (((↑) : Circle → ℂ) '' oymaBaseArc a) ∧
      RightInvOn (oymaBasePsi θ a) (oymaBaseG θ a)
        (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) := by
  obtain ⟨hΩ_open, hpsi_diff, hpsi_inj⟩ := oymaPsiDomain_open_diff_inj hθ ha
  obtain ⟨_, _, hpi_div_α_gt⟩ := oymaAlpha_bounds hθ
  have himg_arc := oymaBaseG_image_baseArc hθ ha
  have hsub_Ω : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) ⊆
      oymaPsiDomain θ a := by
    rw [← himg_arc]; rintro z (hz_b | ⟨w, hw, rfl⟩)
    · obtain ⟨h1w, _, hslit, harg_lt⟩ := oymaVInv_of_mem_ball hθ ha hz_b
      exact ⟨⟨h1w, hslit, abs_lt.mp (harg_lt.trans hpi_div_α_gt)⟩,
        (oymaMInv_denom_and_loc_of_mem_ball hθ ha ha_le hz_b).1⟩
    · exact (oymaPsi_leftInv_step hθ ha w (Or.inr hw)).1
  have hleft : LeftInvOn (oymaBasePsi θ a) (oymaBaseG θ a)
      (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaBaseArc a)) := fun w hw ↦
    (oymaPsi_leftInv_step hθ ha w hw).2
  have hmaps_arc : MapsTo (oymaBasePsi θ a) (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a)
      (((↑) : Circle → ℂ) '' oymaBaseArc a) := by
    rw [← himg_arc]; rintro _ ⟨w, hw, rfl⟩; rwa [hleft (Or.inr hw)]
  have hright_arc : RightInvOn (oymaBasePsi θ a) (oymaBaseG θ a)
      (((↑) : Circle → ℂ) '' oymaBaseNewArc θ a) := by
    rw [← himg_arc]; rintro _ ⟨w, hw, rfl⟩; rw [hleft (Or.inr hw)]
  refine ⟨oymaPsiDomain θ a, hΩ_open, hsub_Ω, hpsi_diff, hpsi_inj, ?_, hleft, hleft.injOn,
    hmaps_arc, hright_arc⟩
  rintro _ ⟨z, hz, rfl⟩; exact (oymaMInv_denom_and_loc_of_mem_ball hθ ha ha_le hz).2

/-! ### Section 3: Base mushroom interior curve and exact arc-length formula -/

/-- Base interior curve `γ_{θ, a} : ℝ → ℂ` inside `ball 0 1` whose image under `oymaBasePsi θ a`
lands on `Circle` inside the removed arc `(oymaBaseArc a)ᶜ` near `-1`. -/
def oymaBaseCurve (θ a : ℝ) (r : ℝ) : ℂ :=
  let v := (r : ℂ) * Complex.exp (-I * ((oymaBeta θ * (θ / 2) : ℝ) : ℂ))
  let v₀ := (Real.sin (oymaDelta θ a) : ℂ) + I * (Real.cos (oymaDelta θ a) : ℂ)
  (-I * starRingEnd ℂ v₀) * ((v - v₀) / (v + starRingEnd ℂ v₀))

/-- Definitional formula for `oymaBaseCurve`. -/
theorem oymaBaseCurve_def (θ a : ℝ) (r : ℝ) :
    oymaBaseCurve θ a r =
      let v := (r : ℂ) * Complex.exp (-I * ((oymaBeta θ * (θ / 2) : ℝ) : ℂ))
      let v₀ := (Real.sin (oymaDelta θ a) : ℂ) + I * (Real.cos (oymaDelta θ a) : ℂ)
      (-I * starRingEnd ℂ v₀) * ((v - v₀) / (v + starRingEnd ℂ v₀)) := by rfl

/-- Mapping, smoothness, injectivity, boundary-landing, and exact compact-subinterval `μH[1]`
arc-length formula for `oymaBaseCurve θ a`. -/
theorem oymaBaseCurve_properties {θ a : ℝ} (hθ : θ ∈ Ioo 0 (π / 4)) (ha : 0 < a)
    (ha_le : a ≤ Real.tan (θ / 2) / 2) :
    let φ := oymaBeta θ * (θ / 2)
    let δ := oymaDelta θ a
    0 < φ + δ ∧ φ + δ < π / 2 ∧
      DifferentiableOn ℝ (oymaBaseCurve θ a) (Ioi 0) ∧
      ContinuousOn (deriv (oymaBaseCurve θ a)) (Ioi 0) ∧
      InjOn (oymaBaseCurve θ a) (Ioi 0) ∧
      (∀ r > 0, oymaBaseCurve θ a r ∈ ball (0 : ℂ) 1 ∧ ‖oymaBaseCurve θ a r + 1‖ < 2 * δ) ∧
      (∀ r > 0, ‖oymaBasePsi θ a (oymaBaseCurve θ a r)‖ = 1 ∧
        ‖1 + oymaBasePsi θ a (oymaBaseCurve θ a r)‖ < 2 * Real.sin (Real.arctan a)) ∧
      (∀ ⦃s₁ s₂ : ℝ⦄, 0 < s₁ → s₁ < s₂ →
        μH[1] (oymaBaseCurve θ a '' Icc s₁ s₂) =
          ENNReal.ofReal ((2 * Real.sin δ / Real.cos (φ + δ)) *
            (Real.arctan ((s₂ + Real.sin (φ + δ)) / Real.cos (φ + δ)) -
              Real.arctan ((s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ))))) := by
  intro φ δ; have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  obtain ⟨_, hβ2, hβpos⟩ := oymaBeta_bounds hθ2
  obtain ⟨hδpos, _, hsinδ_pos⟩ := oymaDelta_bounds hθ2 ha
  have htan_lt : Real.tan (θ / 2) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.2])
  have hφ_pos : 0 < φ := mul_pos hβpos (half_pos hθ.1)
  have hφ_lt : φ < π / 12 := by dsimp [φ]; nlinarith [hθ.2, Real.pi_pos]
  have hδ_lt : δ < 2 / 3 := by
    have harc := arctan_le_self_of_nonneg ha.le; dsimp [δ, oymaDelta]; nlinarith
  have hφδ_pos : 0 < φ + δ := by linarith
  have hφδ_lt : φ + δ < π / 2 := by linarith [Real.pi_gt_three]
  let u_φ : ℂ := Complex.exp (-I * (φ : ℂ))
  have hu_φ_cs : u_φ = (Real.cos φ : ℂ) - I * (Real.sin φ : ℂ) := by
    dsimp [u_φ]; rw [show -I * (φ : ℂ) = I * ((-φ : ℝ) : ℂ) by push_cast; ring,
      exp_I_mul_real_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hu_φ_norm : ‖u_φ‖ = 1 := by
    dsimp [u_φ]; rw [show -I * (φ : ℂ) = I * ((-φ : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real]
  have hcosφ_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hv0_re : 0 < (oymaV0 θ a).re := (norm_oymaV0 θ a).2.2.2.1 ▸ hsinδ_pos
  have hden_sq : ∀ r : ℝ, ‖(r : ℂ) * u_φ + starRingEnd ℂ (oymaV0 θ a)‖ ^ 2 =
      r ^ 2 + 2 * r * Real.sin (φ + δ) + 1 := fun r ↦ by
    rw [hu_φ_cs]; dsimp [oymaV0, δ]
    have hscφ := Real.sin_sq_add_cos_sq φ; have hscδ := Real.sin_sq_add_cos_sq (oymaDelta θ a)
    have hsin_add := Real.sin_add φ (oymaDelta θ a)
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im, mul_re,
      mul_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination r ^ 2 * hscφ + hscδ - 2 * r * hsin_add
  have hcos_φδ_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφδ_lt⟩
  have hden_ne : ∀ r : ℝ, (r : ℂ) * u_φ + starRingEnd ℂ (oymaV0 θ a) ≠ 0 := fun r h0 ↦ by
    have h := hden_sq r; rw [h0, norm_zero, zero_pow two_ne_zero] at h
    have hsc := Real.sin_sq_add_cos_sq (φ + δ)
    nlinarith [sq_pos_of_pos hcos_φδ_pos, sq_nonneg (r + Real.sin (φ + δ))]
  have hsum_v0 := (norm_oymaV0 θ a).2.2.2.2.1
  have hγ_hd : ∀ r : ℝ, HasDerivAt (oymaBaseCurve θ a)
      ((-I * starRingEnd ℂ (oymaV0 θ a)) * (u_φ * ((2 * Real.sin δ : ℝ) : ℂ) /
        ((r : ℂ) * u_φ + starRingEnd ℂ (oymaV0 θ a)) ^ 2)) r := fun r ↦ by
    have hv_hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * u_φ) u_φ r :=
      (Complex.ofRealCLM.hasDerivAt.mul_const u_φ).congr_deriv (by simp)
    refine (((hv_hd.sub_const (oymaV0 θ a)).div (hv_hd.add_const (starRingEnd ℂ (oymaV0 θ a)))
      (hden_ne r)).const_mul (-I * starRingEnd ℂ (oymaV0 θ a))).congr_deriv ?_
    congr 2; rw [← hsum_v0]; ring
  have hγ_diff : DifferentiableOn ℝ (oymaBaseCurve θ a) (Ioi 0) := fun r _ ↦
    (hγ_hd r).differentiableAt.differentiableWithinAt
  have hγ_deriv_eq : ∀ r : ℝ, deriv (oymaBaseCurve θ a) r =
      (-I * starRingEnd ℂ (oymaV0 θ a)) * (u_φ * ((2 * Real.sin δ : ℝ) : ℂ) /
        ((r : ℂ) * u_φ + starRingEnd ℂ (oymaV0 θ a)) ^ 2) := fun r ↦ (hγ_hd r).deriv
  have hγ_cont : Continuous (deriv (oymaBaseCurve θ a)) := by
    rw [funext hγ_deriv_eq]
    exact continuous_const.mul (continuous_const.div
      (((Complex.continuous_ofReal.mul continuous_const).add continuous_const).pow 2)
      fun r ↦ pow_ne_zero 2 (hden_ne r))
  have hγ_inj : InjOn (oymaBaseCurve θ a) (Ioi 0) := fun r₁ _ r₂ _ heq ↦ by
    have hv1 := (oymaVInv_of_cayley hθ2 ha (hden_ne r₁)).2
    have hv2 := (oymaVInv_of_cayley hθ2 ha (hden_ne r₂)).2
    change oymaVInv θ a (oymaBaseCurve θ a r₁) = (r₁ : ℂ) * u_φ at hv1
    change oymaVInv θ a (oymaBaseCurve θ a r₂) = (r₂ : ℂ) * u_φ at hv2
    exact Complex.ofReal_injective
      (mul_right_cancel₀ (Complex.exp_ne_zero _) (hv1.symm.trans (heq ▸ hv2)))
  have hγ_loc : ∀ r > 0, oymaBaseCurve θ a r ∈ ball (0 : ℂ) 1 ∧
      ‖oymaBaseCurve θ a r + 1‖ < 2 * δ := fun r hr ↦ by
    have hv_re : 0 < ((r : ℂ) * u_φ).re := by
      rw [hu_φ_cs]
      have hre : ((r : ℂ) * ((Real.cos φ : ℂ) - I * (Real.sin φ : ℂ))).re = r * Real.cos φ := by
        simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]; ring
      exact hre ▸ mul_pos hr hcosφ_pos
    have hball : oymaBaseCurve θ a r ∈ ball (0 : ℂ) 1 := by
      change (-I * starRingEnd ℂ (oymaV0 θ a)) *
        (((r : ℂ) * u_φ - oymaV0 θ a) / ((r : ℂ) * u_φ + starRingEnd ℂ (oymaV0 θ a))) ∈
        ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, (norm_oymaV0 θ a).2.1, one_mul]
      exact (norm_sub_sq_lt_norm_add_conj_sq hv_re hv0_re).2
    refine ⟨hball, ?_⟩
    let D := (r : ℂ) * u_φ + starRingEnd ℂ (oymaV0 θ a)
    let c₁ : ℂ := ((1 - Real.cos δ : ℝ) : ℂ) - I * (Real.sin δ : ℂ)
    let c₂ : ℂ := (Real.sin δ : ℂ) + I * ((1 - Real.cos δ : ℝ) : ℂ)
    have h1z : oymaBaseCurve θ a r + 1 = (c₁ * ((r : ℂ) * u_φ) + c₂) / D := by
      change (-I * starRingEnd ℂ (oymaV0 θ a)) * (((r : ℂ) * u_φ - oymaV0 θ a) / D) + 1 = _
      rw [← mul_div_assoc, div_add_one (hden_ne r)]; congr 1; dsimp [D, c₁, c₂, oymaV0, δ]
      have hsc := Real.sin_sq_add_cos_sq (oymaDelta θ a)
      refine Complex.ext ?_ ?_ <;>
        simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re,
          ofReal_im, I_re, I_im, neg_re, neg_im]
      · ring
      · linear_combination hsc
    have hc_le : ‖c₁‖ ≤ δ ∧ ‖c₂‖ ≤ δ := by
      have hcos_sub := one_sub_cos_eq δ; have hsc := Real.sin_sq_add_cos_sq δ
      have hp := mul_self_le_mul_self (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_gt_three])) (Real.sin_le (show 0 ≤ δ / 2 by positivity))
      have hsq_le : (1 - Real.cos δ) ^ 2 + Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith
      have hc1_sq : ‖c₁‖ ^ 2 ≤ δ ^ 2 := by
        dsimp [c₁]; simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re,
          mul_im, ofReal_re, ofReal_im, I_re, I_im]; nlinarith
      have hc2_sq : ‖c₂‖ ^ 2 ≤ δ ^ 2 := by
        dsimp [c₂]; simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re,
          mul_im, ofReal_re, ofReal_im, I_re, I_im]; nlinarith
      exact ⟨le_of_pow_le_pow_left₀ two_ne_zero hδpos.le hc1_sq,
        le_of_pow_le_pow_left₀ two_ne_zero hδpos.le hc2_sq⟩
    have hr1_lt : r + 1 < 2 * ‖D‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hφδ_pos (by linarith [Real.pi_pos])
      have hd_eq := hden_sq r; change ‖D‖ ^ 2 = _ at hd_eq
      nlinarith [sq_nonneg (r - 1), mul_pos hr hsin_pos]
    rw [h1z, norm_div, div_lt_iff₀ (norm_pos_iff.mpr (hden_ne r))]
    have htri : ‖c₁ * ((r : ℂ) * u_φ) + c₂‖ ≤ δ * (r + 1) := calc
      ‖c₁ * ((r : ℂ) * u_φ) + c₂‖ ≤ ‖c₁‖ * ‖(r : ℂ) * u_φ‖ + ‖c₂‖ := by
        simpa [norm_mul] using norm_add_le (c₁ * ((r : ℂ) * u_φ)) c₂
      _ = ‖c₁‖ * r + ‖c₂‖ := by
        rw [norm_mul, hu_φ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      _ ≤ δ * r + δ := add_le_add (mul_le_mul_of_nonneg_right hc_le.1 hr.le) hc_le.2
      _ = δ * (r + 1) := by ring
    nlinarith
  have hγ_bdry : ∀ r > 0, ‖oymaBasePsi θ a (oymaBaseCurve θ a r)‖ = 1 ∧
      ‖1 + oymaBasePsi θ a (oymaBaseCurve θ a r)‖ < 2 * Real.sin (Real.arctan a) := fun r hr ↦ by
    have hv_inv := (oymaVInv_of_cayley hθ2 ha (hden_ne r)).2
    change oymaVInv θ a (oymaBaseCurve θ a r) = (r : ℂ) * u_φ at hv_inv
    have hv_ne : (r : ℂ) * u_φ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    have hv_arg : ((r : ℂ) * u_φ).arg = -φ := by
      have hcs : (r : ℂ) * u_φ =
          (r : ℂ) * (Complex.cos ((-φ : ℝ) : ℂ) + Complex.sin ((-φ : ℝ) : ℂ) * I) := by
        dsimp [u_φ]; rw [show -I * (φ : ℂ) = I * ((-φ : ℝ) : ℂ) by push_cast; ring,
          exp_I_mul_real_eq_cos_add_sin]
      exact hcs ▸ Complex.arg_mul_cos_add_sin_mul_I hr
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hv_norm : ‖(r : ℂ) * u_φ‖ = r := by
      rw [norm_mul, hu_φ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    let s : ℝ := r ^ oymaAlpha θ
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hr _
    have hαφ : oymaAlpha θ * (-φ) = -(θ / 2) := by
      dsimp [φ]; rw [← mul_neg, ← mul_assoc, (oymaAlpha_mul_oymaBeta hθ2).1, one_mul]
    have hm_inv : oymaMInv θ a (oymaBaseCurve θ a r) = -(s : ℂ) := by
      dsimp [oymaMInv, oymaPInv, s]; rw [hv_inv, cpow_ofReal_eq_norm_rpow_mul_exp hv_ne,
        hv_norm, hv_arg, hαφ, ← mul_assoc, mul_comm (Complex.exp _) ((r ^ oymaAlpha θ : ℝ) : ℂ),
        mul_assoc, ← Complex.exp_add, show -I * ((π - θ / 2 : ℝ) : ℂ) + I * ((-(θ / 2) : ℝ) : ℂ)
          = -(π : ℂ) * I by push_cast; ring,
        neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
    let Dw : ℂ := (1 + (s : ℂ)) + I * (a : ℂ) * (1 - (s : ℂ))
    have hDw_ne : Dw ≠ 0 := fun h0 ↦ by
      have hre : Dw.re = 1 + s := by dsimp [Dw]; simp
      have hre0 : Dw.re = 0 := by rw [h0, zero_re]
      linarith
    have hpsi_eq : oymaBasePsi θ a (oymaBaseCurve θ a r) =
        (I * (a : ℂ) * (1 - (s : ℂ)) - (1 + (s : ℂ))) / Dw := by
      dsimp [oymaBasePsi, Dw]; rw [hm_inv]; congr 1 <;> ring
    have hw_norm : ‖oymaBasePsi θ a (oymaBaseCurve θ a r)‖ = 1 := by
      have hsq : ‖I * (a : ℂ) * (1 - (s : ℂ)) - (1 + (s : ℂ))‖ ^ 2 = ‖Dw‖ ^ 2 := by
        dsimp [Dw]; simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      rw [hpsi_eq, norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq,
        div_self (norm_ne_zero_iff.mpr hDw_ne)]
    refine ⟨hw_norm, ?_⟩; rw [Real.sin_arctan]; refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have h1w : 1 + oymaBasePsi θ a (oymaBaseCurve θ a r) =
        (2 * I * (a : ℂ) * (1 - (s : ℂ))) / Dw := by
      rw [hpsi_eq, one_add_div hDw_ne]; dsimp [Dw]; congr 1; ring
    have hDw_sq : ‖Dw‖ ^ 2 = (1 + s) ^ 2 + a ^ 2 * (1 - s) ^ 2 := by
      dsimp [Dw]; simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [h1w, norm_div, div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
      show (2 : ℝ) ^ 2 * (a ^ 2 / (1 + a ^ 2)) = 4 * a ^ 2 / (1 + a ^ 2) by ring,
      div_lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hDw_ne)) (by positivity), norm_mul,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ha.le, show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, hDw_sq]
    nlinarith [sq_pos_of_pos ha]
  have hγ_len : ∀ ⦃s₁ s₂ : ℝ⦄, 0 < s₁ → s₁ < s₂ →
      μH[1] (oymaBaseCurve θ a '' Icc s₁ s₂) = ENNReal.ofReal ((2 * Real.sin δ / Real.cos (φ + δ))
        * (Real.arctan ((s₂ + Real.sin (φ + δ)) / Real.cos (φ + δ)) -
          Real.arctan ((s₁ + Real.sin (φ + δ)) / Real.cos (φ + δ)))) := by
    intro s₁ s₂ hs₁ hs₁₂; have hsub_Ioi : Ioo s₁ s₂ ⊆ Ioi 0 := fun t ht ↦ hs₁.trans ht.1
    rw [MeasureTheory.hausdorffMeasure_one_image_Icc_of_differentiableOn_Ioo
      (hγ_diff.mono hsub_Ioi) hγ_cont.continuousOn (hγ_inj.mono hsub_Ioi)]
    let f : ℝ → ℝ := fun t ↦ 2 * Real.sin δ / ((t + Real.sin (φ + δ)) ^ 2 + Real.cos (φ + δ) ^ 2)
    have hnorm_deriv : ∀ t : ℝ, ‖deriv (oymaBaseCurve θ a) t‖ = f t := fun t ↦ by
      rw [hγ_deriv_eq t, norm_mul, (norm_oymaV0 θ a).2.1, one_mul, norm_div, norm_mul,
        hu_φ_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow,
        hden_sq t]; dsimp [f]; congr 1; linarith [Real.sin_sq_add_cos_sq (φ + δ)]
    rw [setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [← ofReal_norm, hnorm_deriv t]]
    have hf_cont : Continuous f :=
      continuous_const.div (((continuous_id.add continuous_const).pow 2).add continuous_const)
        fun t ↦ by nlinarith [sq_pos_of_pos hcos_φδ_pos, sq_nonneg (t + Real.sin (φ + δ))]
    let F : ℝ → ℝ := fun t ↦ (2 * Real.sin δ / Real.cos (φ + δ)) *
      Real.arctan ((t + Real.sin (φ + δ)) / Real.cos (φ + δ))
    have hF_hd : ∀ t ∈ uIcc s₁ s₂, HasDerivAt F (f t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x + Real.sin (φ + δ)) / Real.cos (φ + δ))
          (1 / Real.cos (φ + δ)) t := by
        simpa [one_div] using ((hasDerivAt_id t).add_const (Real.sin (φ + δ))).div_const
          (Real.cos (φ + δ))
      refine ((hlin.arctan).const_mul (2 * Real.sin δ / Real.cos (φ + δ))).congr_deriv ?_
      dsimp [f]; field_simp [hcos_φδ_pos.ne']; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hf_cont.continuousOn.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ div_nonneg (by positivity)
          (by positivity)),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs₁₂.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_hd
        (hf_cont.continuousOn.intervalIntegrable_of_Icc hs₁₂.le)]
    dsimp [F]; ring_nf
  exact ⟨hφδ_pos, hφδ_lt, hγ_diff, hγ_cont.continuousOn, hγ_inj, hγ_loc, hγ_bdry, hγ_len⟩

end Papers.arxiv_2608_12844
