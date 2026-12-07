module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Linear maps in
   $\mathcal{L}(\ell_{\MakeLowercase{p}},\mathcal{Y}) $ preserving parallel and TEA pairs",
   arXiv:2606.03281, https://arxiv.org/abs/2606.03281. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03281.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Parallel Pair Preservers from $\ell_1(J)$ and Invertible Maps $\ell_1^n \to \ell_\infty^n$

This module formalizes the first part of Section 3 of Arpita Mal, *Linear
maps in $\mathcal{L}(\ell_p, \mathcal{Y})$ preserving parallel and TEA pairs*
(`arXiv:2606.03281v1`), covering the rank-or-vanishing-basis dichotomy for $\ell_1(J)$ preservers,
finite-rank support reductions to $\ell_1^{|\Lambda|}$, the sufficient condition for parallel
pair preservers in $\mathcal{L}(\ell_1^n, \ell_\infty^m)$, and invertible parallel pair preservers
in $\mathcal{L}(\ell_1^n, \ell_\infty^n)$ (including the $2 \times 2$ characterization).

## Main declarations

* `Papers.arxiv_2606_03281.rclikePhase`: unified real/complex phase factor
  `cos θ + I * sin θ`.
* `Papers.arxiv_2606_03281.lp_rank_eq_one_or_single_eq_zero_of_ker_ne_bot`: rank-one or
  vanishing-basis dichotomy for parallel-pair preservers on `ℓ₁(ι, 𝕜)`.
* `Papers.arxiv_2606_03281.lp_nonvanishing_basis_finite_and_ncard_eq`: cardinality of the
  non-vanishing basis support equals finite rank `r > 1`, plus finite-support
  restriction equivalences (`lpSupportRestrict`, `exists_piLp_restrict_of_finite_support`).
* `Papers.arxiv_2606_03281.l1Fin_to_lInftyFin_preservesParallelPairs_of_re`,
  `Papers.arxiv_2606_03281.l1Fin_to_lInftyFin_preservesParallelPairs_of_cos`: sufficient
  conditions for parallel-pair preservers `ℓ₁^n →L[𝕜] ℓ_∞^m`.
* `Papers.arxiv_2606_03281.l1Fin_to_lInftyFin_const_col_norm_of_bijective`: constant column
  entry norms for bijective parallel-pair preservers `ℓ₁^n →L[𝕜] ℓ_∞^n`.
* `Papers.arxiv_2606_03281.l1Fin_to_lInftyFin_preservesParallelPairs_iff_of_bijective`,
  `Papers.arxiv_2606_03281.l1Fin_to_lInftyFin_preservesParallelPairs_iff_cos_of_bijective`:
  characterizations of bijective parallel-pair preservers `ℓ₁^n →L[𝕜] ℓ_∞^n`.
* `Papers.arxiv_2606_03281.l1Two_to_lInftyTwo_preservesParallelPairs_iff`: characterization of
  parallel-pair preservers in $\mathcal{L}(\ell_1^2, \ell_\infty^2)$.

## Source correspondence

- `\label{th-rank}`: `lp_rank_eq_one_or_single_eq_zero_of_ker_ne_bot`.
- `\label{cor-fr}`: `lp_nonvanishing_basis_finite_and_ncard_eq`,
  `lpSupportRestrict_preservesParallelPairs_iff`, `lpSupportRestrict_preservesTEAPairs_iff`,
  `exists_piLp_restrict_of_finite_support`.
- `\label{prop-nsuff}`: `l1Fin_to_lInftyFin_preservesParallelPairs_of_re`,
  `l1Fin_to_lInftyFin_preservesParallelPairs_of_cos`,
  `l1Fin_to_lInftyFin_preservesParallelPairs_of_cos_div`.
- `\label{lem-inv}`: `l1Fin_to_lInftyFin_const_col_norm_of_bijective`.
- `\label{th-inv}`: `l1Fin_to_lInftyFin_preservesParallelPairs_iff_of_bijective`,
  `l1Fin_to_lInftyFin_preservesParallelPairs_iff_cos_of_bijective`.
- Unlabelled $2 \times 2$ Corollary (L687–712): `l1Two_to_lInftyTwo_preservesParallelPairs_iff`.

## Formalization Notes

None in the results formalized in this file.
-/

public section

namespace Papers.arxiv_2606_03281

open Filter NormedSpace Set Topology
open scoped ENNReal

/-! ### Unified `RCLike` phases and `ℓ_∞` quadratic norm expansions -/

section PhaseHelpers

/-- Unified unit-circle / sign phase `(Real.cos θ : 𝕜) + RCLike.I * (Real.sin θ : 𝕜)` in
`𝕜 ∈ {ℝ, ℂ}`. -/
noncomputable def rclikePhase (𝕜 : Type*) [RCLike 𝕜] (θ : ℝ) : 𝕜 :=
  (Real.cos θ : 𝕜) + RCLike.I * (Real.sin θ : 𝕜)

/-- Defining formula for `rclikePhase`. -/
theorem rclikePhase_def {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) :
    rclikePhase 𝕜 θ = (Real.cos θ : 𝕜) + RCLike.I * (Real.sin θ : 𝕜) := by
  rfl

@[simp]
theorem rclikePhase_complex (θ : ℝ) :
    rclikePhase ℂ θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [rclikePhase_def, RCLike.I_to_complex, Complex.exp_mul_I]
  change ((Real.cos θ : ℝ) : ℂ) + Complex.I * ((Real.sin θ : ℝ) : ℂ) = _
  rw [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]

@[simp]
theorem rclikePhase_real (θ : ℝ) : rclikePhase ℝ θ = Real.cos θ := by
  rw [rclikePhase_def, RCLike.I_to_real, zero_mul, add_zero]; rfl

@[simp]
theorem rclikePhase_zero (𝕜 : Type*) [RCLike 𝕜] : rclikePhase 𝕜 0 = 1 := by
  rw [rclikePhase_def, Real.cos_zero, Real.sin_zero]; simp

@[simp]
theorem rclikePhase_pi (𝕜 : Type*) [RCLike 𝕜] : rclikePhase 𝕜 Real.pi = -1 := by
  rw [rclikePhase_def, Real.cos_pi, Real.sin_pi]; simp

/-- Norm of `rclikePhase 𝕜 θ` equals `1` whenever `θ ∈ {0, π}` in the real case. -/
theorem norm_rclikePhase {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ}
    (hℝ : (RCLike.I : 𝕜) = 0 → θ = 0 ∨ θ = Real.pi) : ‖rclikePhase 𝕜 θ‖ = 1 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · rcases hℝ hI with rfl | rfl <;> simp
  · rw [rclikePhase_def]
    have hsq : ‖(Real.cos θ : 𝕜) + RCLike.I * (Real.sin θ : 𝕜)‖ ^ 2 = 1 := by
      rw [RCLike.norm_sq_eq_def]
      have hre : RCLike.re ((Real.cos θ : 𝕜) + RCLike.I * (Real.sin θ : 𝕜)) = Real.cos θ := by
        rw [map_add, RCLike.ofReal_re, RCLike.I_mul_re, RCLike.ofReal_im, neg_zero, add_zero]
      have him : RCLike.im ((Real.cos θ : 𝕜) + RCLike.I * (Real.sin θ : 𝕜)) = Real.sin θ := by
        rw [map_add, RCLike.ofReal_im, zero_add, RCLike.mul_im, RCLike.I_re, hI,
          RCLike.ofReal_re, RCLike.ofReal_im]; ring
      rw [hre, him, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg ((Real.cos θ : 𝕜) + RCLike.I * (Real.sin θ : 𝕜))]

/-- Any unit-norm scalar `u : 𝕜` can be written as `rclikePhase 𝕜 θ` with `θ ∈ {0, π}` when
`𝕜 = ℝ` and `θ ∈ [0, 2π)` when `𝕜 = ℂ`. -/
theorem exists_rclikePhase_of_norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {u : 𝕜} (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, ((RCLike.I : 𝕜) = 0 → θ = 0 ∨ θ = Real.pi) ∧
      ((RCLike.I : 𝕜) ≠ 0 → θ ∈ Set.Ico 0 (2 * Real.pi)) ∧ u = rclikePhase 𝕜 θ := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have him : RCLike.im u = 0 := by
      have := RCLike.I_im u; rw [hI, map_zero, mul_zero] at this; exact this.symm
    have hre_sq : RCLike.re u ^ 2 = 1 := by
      have h := RCLike.norm_sq_eq_def (z := u)
      rw [hu, one_pow, him, mul_zero, add_zero, ← sq] at h; exact h.symm
    rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
    · refine ⟨0, fun _ ↦ Or.inl rfl, fun hne ↦ absurd hI hne, ?_⟩
      rw [rclikePhase_zero]; exact RCLike.ext (by simp [h1]) (by simp [him])
    · refine ⟨Real.pi, fun _ ↦ Or.inr rfl, fun hne ↦ absurd hI hne, ?_⟩
      rw [rclikePhase_pi]; exact RCLike.ext (by simp [hm1]) (by simp [him])
  · have hIne : (RCLike.I : 𝕜) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hI; exact zero_ne_one hI
    let z : ℂ := ⟨RCLike.re u, RCLike.im u⟩
    have hz1 : ‖z‖ = 1 := by
      have hzsq : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        exact (RCLike.norm_sq_eq_def (z := u)).symm.trans (by rw [hu, one_pow])
      nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    let a : ℝ := Complex.arg z
    let θ : ℝ := if 0 ≤ a then a else a + 2 * Real.pi
    have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) := by
      dsimp only [θ]; split_ifs with ha0
      · exact ⟨ha0, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    have hcos_θ : Real.cos θ = RCLike.re u := by
      have ha : Real.cos a = RCLike.re u := by simpa [hz1] using Complex.cos_arg hz0
      dsimp only [θ]; split_ifs <;> simp [Real.cos_add_two_pi, ha]
    have hsin_θ : Real.sin θ = RCLike.im u := by
      have ha : Real.sin a = RCLike.im u := by simpa [hz1] using Complex.sin_arg z
      dsimp only [θ]; split_ifs <;> simp [Real.sin_add_two_pi, ha]
    refine ⟨θ, fun h0 ↦ absurd h0 hIne, fun _ ↦ hθ_mem, ?_⟩
    rw [rclikePhase_def]; apply RCLike.ext
    · rw [map_add, RCLike.ofReal_re, RCLike.I_mul_re, RCLike.ofReal_im, neg_zero, add_zero,
        hcos_θ]
    · rw [map_add, RCLike.ofReal_im, zero_add, RCLike.mul_im, RCLike.I_re, hI,
        RCLike.ofReal_re, RCLike.ofReal_im, hsin_θ]; ring

private lemma real_sin_eq_zero_of_norm_rclikePhase_eq_one {𝕜 : Type*} [RCLike 𝕜] {θ : ℝ}
    (hI : (RCLike.I : 𝕜) = 0) (h : ‖rclikePhase 𝕜 θ‖ = 1) : Real.sin θ = 0 := by
  have hc : ‖(Real.cos θ : 𝕜)‖ = 1 := by simpa [rclikePhase_def, hI] using h
  rw [RCLike.norm_ofReal] at hc
  have hcos2 : Real.cos θ ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
  exact sq_eq_zero_iff.mp (by linarith [Real.sin_sq_add_cos_sq θ])

private lemma rclike_I_sq {𝕜 : Type*} [RCLike 𝕜] (hI : RCLike.im (RCLike.I : 𝕜) = 1) :
    (RCLike.I : 𝕜) ^ 2 = -1 := by
  rw [sq]
  exact RCLike.I_mul_I_of_ne_zero fun h0 ↦ by rw [h0, map_zero] at hI; exact zero_ne_one hI

private lemma rclikePhase_add {𝕜 : Type*} [RCLike 𝕜] {α β : ℝ}
    (hα : ‖rclikePhase 𝕜 α‖ = 1) (hβ : ‖rclikePhase 𝕜 β‖ = 1) :
    rclikePhase 𝕜 (α + β) = rclikePhase 𝕜 β * rclikePhase 𝕜 α := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have hsα := real_sin_eq_zero_of_norm_rclikePhase_eq_one hI hα
    have hsβ := real_sin_eq_zero_of_norm_rclikePhase_eq_one hI hβ
    rw [rclikePhase_def, rclikePhase_def, rclikePhase_def, hI, zero_mul, add_zero, zero_mul,
      add_zero, Real.cos_add, hsα, hsβ, mul_zero, sub_zero, RCLike.ofReal_mul]; ring
  · rw [rclikePhase_def, rclikePhase_def, rclikePhase_def, Real.cos_add, Real.sin_add]
    push_cast; linear_combination -(Real.sin α : 𝕜) * (Real.sin β : 𝕜) * rclike_I_sq hI

private lemma rclike_re_star_rclikePhase_mul_rclikePhase {𝕜 : Type*} [RCLike 𝕜]
    {α β : ℝ} (hα : ‖rclikePhase 𝕜 α‖ = 1) (hβ : ‖rclikePhase 𝕜 β‖ = 1) :
    RCLike.re (star (rclikePhase 𝕜 α) * rclikePhase 𝕜 β) = Real.cos (α - β) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have hsα := real_sin_eq_zero_of_norm_rclikePhase_eq_one hI hα
    have hsβ := real_sin_eq_zero_of_norm_rclikePhase_eq_one hI hβ
    rw [rclikePhase_def, rclikePhase_def, hI, zero_mul, zero_mul, add_zero, add_zero,
      RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, RCLike.ofReal_re, Real.cos_sub,
      hsα, hsβ, mul_zero, add_zero]
  · have hstar : star (rclikePhase 𝕜 α) = (Real.cos α : 𝕜) + -RCLike.I * (Real.sin α : 𝕜) := by
      rw [rclikePhase_def, RCLike.star_def, map_add, map_mul, RCLike.conj_ofReal,
        RCLike.conj_ofReal, RCLike.conj_I]
    have hexp : ((Real.cos α : 𝕜) + -RCLike.I * (Real.sin α : 𝕜)) *
          ((Real.cos β : 𝕜) + RCLike.I * (Real.sin β : 𝕜)) =
        ((Real.cos α * Real.cos β + Real.sin α * Real.sin β : ℝ) : 𝕜) +
          RCLike.I * ((Real.cos α * Real.sin β - Real.sin α * Real.cos β : ℝ) : 𝕜) := by
      push_cast; linear_combination -(Real.sin α : 𝕜) * (Real.sin β : 𝕜) * rclike_I_sq hI
    rw [hstar, rclikePhase_def, hexp, map_add, RCLike.ofReal_re, RCLike.I_mul_re,
      RCLike.ofReal_im, neg_zero, add_zero, Real.cos_sub]

/-- Real part of `star (t₁ * rclikePhase 𝕜 θ₁) * (t₂ * rclikePhase 𝕜 θ₂)` in polar form. -/
theorem rclike_re_star_mul_rclikePhase {𝕜 : Type*} [RCLike 𝕜]
    {t₁ t₂ : 𝕜} {φ₁ φ₂ θ₁ θ₂ : ℝ}
    (ht₁ : t₁ = (‖t₁‖ : 𝕜) * rclikePhase 𝕜 φ₁)
    (ht₂ : t₂ = (‖t₂‖ : 𝕜) * rclikePhase 𝕜 φ₂)
    (hθ₁ : ‖rclikePhase 𝕜 θ₁‖ = 1) (hθ₂ : ‖rclikePhase 𝕜 θ₂‖ = 1) :
    RCLike.re (star (t₁ * rclikePhase 𝕜 θ₁) * (t₂ * rclikePhase 𝕜 θ₂)) =
      ‖t₁‖ * ‖t₂‖ * Real.cos (θ₁ + φ₁ - θ₂ - φ₂) := by
  by_cases h1 : t₁ = 0; · subst h1; simp
  by_cases h2 : t₂ = 0; · subst h2; simp
  have norm_phase : ∀ {t : 𝕜} {φ : ℝ}, t ≠ 0 → t = (‖t‖ : 𝕜) * rclikePhase 𝕜 φ →
      ‖rclikePhase 𝕜 φ‖ = 1 := fun ht0 hteq ↦ by
    have hn := congrArg norm hteq; rw [norm_mul, RCLike.norm_ofReal, abs_norm] at hn
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr ht0) (by simpa using hn.symm)
  have hφ₁ := norm_phase h1 ht₁; have hφ₂ := norm_phase h2 ht₂
  have hadd₁ := rclikePhase_add hθ₁ hφ₁; have hadd₂ := rclikePhase_add hθ₂ hφ₂
  have hn₁ : ‖rclikePhase 𝕜 (θ₁ + φ₁)‖ = 1 := by rw [hadd₁, norm_mul, hφ₁, hθ₁, mul_one]
  have hn₂ : ‖rclikePhase 𝕜 (θ₂ + φ₂)‖ = 1 := by rw [hadd₂, norm_mul, hφ₂, hθ₂, mul_one]
  have hprod : star (t₁ * rclikePhase 𝕜 θ₁) * (t₂ * rclikePhase 𝕜 θ₂) =
      ((‖t₁‖ * ‖t₂‖ : ℝ) : 𝕜) * (star (rclikePhase 𝕜 (θ₁ + φ₁)) * rclikePhase 𝕜 (θ₂ + φ₂)) := by
    conv_lhs => rw [ht₁, ht₂, mul_assoc, mul_assoc, ← hadd₁, ← hadd₂]
    rw [star_mul, RCLike.star_def, RCLike.conj_ofReal]; push_cast; ring
  rw [hprod, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
    rclike_re_star_rclikePhase_mul_rclikePhase hn₁ hn₂]
  ring_nf

private lemma re_star_symm {𝕜 : Type*} [RCLike 𝕜] (w z : 𝕜) :
    RCLike.re (star z * w) = RCLike.re (star w * z) := by
  have hconj : star (star w * z) = star z * w := by simp [mul_comm]
  rw [← hconj, RCLike.star_def, RCLike.conj_re]

private lemma re_star_self {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : RCLike.re (star z * z) = ‖z‖ ^ 2 := by
  rw [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]; ring

private lemma star_self_eq_norm_sq {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
  apply RCLike.ext
  · simpa using re_star_self z
  · rw [RCLike.ofReal_im, RCLike.mul_im, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]; ring

private lemma sum_symm_eq_diag_add_two_mul_lt {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ j l : Fin n, f l j = f j l) :
    ∑ j : Fin n, ∑ l : Fin n, f j l =
      (∑ j : Fin n, f j j) +
        2 * ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), f j l := by
  have hsplit : ∀ j l : Fin n, f j l =
      (if l < j then f j l else 0) + (if l = j then f j l else 0) +
        (if j < l then f j l else 0) := fun j l ↦ by
    rcases lt_trichotomy l j with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  have hdiag : ∀ j : Fin n, (∑ l : Fin n, if l = j then f j l else 0) = f j j := fun j ↦ by
    simp [Finset.sum_ite_eq']
  have hswap : (∑ j : Fin n, ∑ l : Fin n, if l < j then f j l else 0) =
      ∑ j : Fin n, ∑ l : Fin n, if j < l then f j l else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> [exact hf j l; rfl]
  have hrow : ∀ j : Fin n, ∑ l : Fin n, f j l = (∑ l : Fin n, if l < j then f j l else 0) +
      f j j + ∑ l : Fin n, if j < l then f j l else 0 := fun j ↦ by
    simp_rw [Finset.sum_congr rfl fun l _ ↦ hsplit j l, Finset.sum_add_distrib, hdiag j]
  simp_rw [hrow, Finset.sum_add_distrib, hswap, ← Finset.sum_filter]; ring

private lemma piLp_to_lInfty_apply {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (x : PiLp 1 (fun _ : Fin n ↦ 𝕜)) (r : Fin m) :
    T x r = ∑ j : Fin n, x j * T (PiLp.single 1 j (1 : 𝕜)) r := by
  rw [piLp_clm_apply_eq_sum 1 T x]
  induction Finset.univ (α := Fin n) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]

private lemma norm_sq_piLp_to_lInfty_apply {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (a : Fin n → ℝ) (u : Fin n → 𝕜) (r : Fin m) :
    ‖T (WithLp.toLp 1 (fun j ↦ (a j : 𝕜) * u j)) r‖ ^ 2 =
      (∑ j : Fin n, a j ^ 2 * ‖T (PiLp.single 1 j (1 : 𝕜)) r * u j‖ ^ 2) +
        2 * ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), (a j * a l) *
          RCLike.re (star (T (PiLp.single 1 j (1 : 𝕜)) r * u j) *
            (T (PiLp.single 1 l (1 : 𝕜)) r * u l)) := by
  let z : Fin n → 𝕜 := fun j ↦ T (PiLp.single 1 j (1 : 𝕜)) r * u j
  let x : PiLp 1 (fun _ : Fin n ↦ 𝕜) := WithLp.toLp 1 (fun j ↦ (a j : 𝕜) * u j)
  have hTx : T x r = ∑ j : Fin n, (a j : 𝕜) * z j := by
    rw [piLp_to_lInfty_apply T x r]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (a j : 𝕜) * u j * T (PiLp.single 1 j (1 : 𝕜)) r = (a j : 𝕜) * z j; ring
  have hexp : RCLike.re (star (∑ j : Fin n, (a j : 𝕜) * z j) * ∑ l : Fin n, (a l : 𝕜) * z l) =
      ∑ j : Fin n, ∑ l : Fin n, (a j * a l) * RCLike.re (star (z j) * z l) := by
    rw [star_sum, Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hm : star ((a j : 𝕜) * z j) * ((a l : 𝕜) * z l) =
        ((a j * a l : ℝ) : 𝕜) * (star (z j) * z l) := by
      rw [star_mul, RCLike.star_def, RCLike.conj_ofReal]; push_cast; ring
    rw [hm, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
  rw [← re_star_self (T x r), hTx, hexp, sum_symm_eq_diag_add_two_mul_lt _ fun j l ↦ by
    rw [mul_comm (a l) (a j), re_star_symm]]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [re_star_self, sq]; ring

end PhaseHelpers

/-! ### Rank-or-vanishing dichotomy and finite-rank support reduction (`th-rank`, `cor-fr`) -/

section RankAndSupport

private lemma lp_add_apply {𝕜 ι : Type*} [RCLike 𝕜] (x y : lp (fun _ : ι ↦ 𝕜) 1) (i : ι) :
    (x + y) i = x i + y i := rfl

private lemma lp_sub_apply {𝕜 ι : Type*} [RCLike 𝕜] (x y : lp (fun _ : ι ↦ 𝕜) 1) (i : ι) :
    (x - y) i = x i - y i := rfl

private lemma lp_smul_apply {𝕜 ι : Type*} [RCLike 𝕜] (c : 𝕜) (x : lp (fun _ : ι ↦ 𝕜) 1)
    (i : ι) : (c • x) i = c * x i := rfl

private lemma lp_single_smul {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] (i : ι) (c : 𝕜) :
    (lp.single 1 i c : lp (fun _ : ι ↦ 𝕜) 1) = c • lp.single 1 i (1 : 𝕜) := by
  ext j; by_cases hj : j = i <;> simp [lp_smul_apply, hj]

private lemma isParallelPair_lp_single_left {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    (i : ι) (c : 𝕜) (z : lp (fun _ : ι ↦ 𝕜) 1) : IsParallelPair 𝕜 (lp.single 1 i c) z := by
  rw [lp.isParallelPair_one_rclike_iff]
  by_cases hcz : star c * z i = 0
  · refine ⟨1, norm_one, fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; simp only [lp.single_apply, Pi.single_eq_same, one_mul, hcz]
      rcases mul_eq_zero.mp hcz with hc0 | hzj
      · simp [star_eq_zero.mp hc0]
      · simp [hzj]
    · simp [hj]
  · refine ⟨((‖star c * z i‖ : ℝ) : 𝕜) / (star c * z i), ?_, fun j ↦ ?_⟩
    · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hcz)]
    · by_cases hj : j = i
      · subst hj
        rw [lp.single_apply_self (E := fun _ ↦ 𝕜) 1 j c, div_mul_cancel₀ _ hcz, norm_mul,
          norm_star]
      · simp [hj]

private lemma dep_pair_of_forall_isParallelPair_span {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {u v : Y} (hu : u ≠ 0) (hv : v ≠ 0)
    (hpar : ∀ y' z' : Submodule.span 𝕜 ({u, v} : Set Y), IsParallelPair 𝕜 y' z') :
    ∃ a b : 𝕜, a ≠ 0 ∧ b ≠ 0 ∧ a • u + b • v = 0 := by
  have hrank : Module.rank 𝕜 (Submodule.span 𝕜 ({u, v} : Set Y)) ≤ 1 :=
    rank_le_one_of_forall_isParallelPair hpar
  have hnot_li : ¬ LinearIndependent 𝕜 ![u, v] := fun hli ↦ by
    let w : Fin 2 → Submodule.span 𝕜 ({u, v} : Set Y) :=
      fun k ↦ ⟨![u, v] k, Submodule.subset_span (by fin_cases k <;> simp)⟩
    have hcomp :
        LinearIndependent 𝕜 (Submodule.subtype (Submodule.span 𝕜 ({u, v} : Set Y)) ∘ w) := by
      convert hli using 1; ext k; fin_cases k <;> rfl
    have hle : (2 : Cardinal) ≤ Module.rank 𝕜 (Submodule.span 𝕜 ({u, v} : Set Y)) := by
      simpa using (hcomp.of_comp (Submodule.subtype _)).cardinal_lift_le_rank
    exact not_le_of_gt (lt_of_lt_of_le (by norm_num) hle) hrank
  rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li
  obtain ⟨g, hg0, k, hk⟩ := hnot_li
  have hsum : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg0
  have ha0 : g 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, zero_add] at hsum
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hv
    fin_cases k <;> contradiction
  have hb0 : g 1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, add_zero] at hsum; exact ha0 ((smul_eq_zero.mp hsum).resolve_right hu)
  exact ⟨g 0, g 1, ha0, hb0, hsum⟩

private lemma lp_isTEAPair_of_two_coords {𝕜 ι : Type*} [RCLike 𝕜] {i₁ i₂ : ι}
    {u v : lp (fun _ : ι ↦ 𝕜) 1} (h1 : IsTEAPair (u i₁) (v i₁)) (h2 : IsTEAPair (u i₂) (v i₂))
    (hout : ∀ j, j ≠ i₁ → j ≠ i₂ → u j = 0 ∨ v j = 0) : IsTEAPair u v := by
  rw [lp.isTEAPair_one_iff]; intro j
  by_cases hj1 : j = i₁; · subst hj1; exact h1
  by_cases hj2 : j = i₂; · subst hj2; exact h2
  rcases hout j hj1 hj2 with h | h <;> simp [h]

private lemma lp_span_pair_parallel_of_unit_pair {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T) {i₁ i₂ : ι}
    (hcore : ∀ a b : 𝕜, a ≠ b →
      IsParallelPair 𝕜 (T (a • (lp.single 1 i₁ (1 : 𝕜) : lp (fun _ : ι ↦ 𝕜) 1) +
          lp.single 1 i₂ (1 : 𝕜)))
        (T (b • (lp.single 1 i₁ (1 : 𝕜) : lp (fun _ : ι ↦ 𝕜) 1) + lp.single 1 i₂ (1 : 𝕜)))) :
    ∀ y' z' : Submodule.span 𝕜
      ({T (lp.single 1 i₁ (1 : 𝕜)), T (lp.single 1 i₂ (1 : 𝕜))} : Set Y),
      IsParallelPair 𝕜 y' z' := by
  let e₁ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 i₁ 1
  let e₂ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 i₂ 1
  have hpair : ∀ α β γ δ : 𝕜,
      IsParallelPair 𝕜 (T (α • e₁ + β • e₂)) (T (γ • e₁ + δ • e₂)) := fun α β γ δ ↦ by
    let y := α • e₁ + β • e₂; let z := γ • e₁ + δ • e₂
    by_cases hpar : IsParallelPair 𝕜 y z; · exact (preservesParallelPairs_def 𝕜).mp hT y z hpar
    have hβ : β ≠ 0 := fun h0 ↦ hpar (by
      rw [show y = lp.single 1 i₁ α by
        dsimp [y, e₁]; rw [h0, zero_smul, add_zero, ← lp_single_smul]]
      exact isParallelPair_lp_single_left i₁ α z)
    have hδ : δ ≠ 0 := fun h0 ↦ hpar (by
      rw [show z = lp.single 1 i₁ γ by
        dsimp [z, e₁]; rw [h0, zero_smul, add_zero, ← lp_single_smul]]
      exact (isParallelPair_lp_single_left i₁ γ y).symm)
    let y₁ := β⁻¹ • y; let z₁ := δ⁻¹ • z
    have hy₁ : y₁ = (α / β) • e₁ + e₂ := by
      simp [y₁, y, smul_add, smul_smul, div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hβ]
    have hz₁ : z₁ = (γ / δ) • e₁ + e₂ := by
      simp [z₁, z, smul_add, smul_smul, div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hδ]
    have hne : α / β ≠ γ / δ := fun heq ↦ hpar (by
      have hp1 : IsParallelPair 𝕜 y₁ z₁ := by rw [hy₁, hz₁, heq]; exact isParallelPair_self _
      rwa [isParallelPair_smul_left_iff (inv_ne_zero hβ),
        isParallelPair_smul_right_iff (inv_ne_zero hδ)] at hp1)
    have hp1 := hcore (α / β) (γ / δ) hne; rw [← hy₁, ← hz₁] at hp1
    have hp2 : IsParallelPair 𝕜 (β⁻¹ • T y) (δ⁻¹ • T z) := by simpa [y₁, z₁, map_smul] using hp1
    rwa [isParallelPair_smul_left_iff (inv_ne_zero hβ),
      isParallelPair_smul_right_iff (inv_ne_zero hδ)] at hp2
  intro y' z'
  obtain ⟨α, β, hy'⟩ := Submodule.mem_span_pair.mp y'.2
  obtain ⟨γ, δ, hz'⟩ := Submodule.mem_span_pair.mp z'.2
  have h1 : T (α • e₁ + β • e₂) = y'.1 := by
    simpa [e₁, e₂, map_add, map_smul, add_comm] using hy'
  have h2 : T (γ • e₁ + δ • e₂) = z'.1 := by
    simpa [e₁, e₂, map_add, map_smul, add_comm] using hz'
  obtain ⟨μ, hμ, heq⟩ := isParallelPair_def.mp (hpair α β γ δ)
  refine isParallelPair_def.mpr ⟨μ, hμ, ?_⟩
  change ‖y'.1 + μ • z'.1‖ = ‖y'.1‖ + ‖z'.1‖; rwa [← h1, ← h2]

private lemma lp_span_two_parallel_of_ker {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {x : lp (fun _ : ι ↦ 𝕜) 1} (hxker : T x = 0) {i₁ i₂ : ι} (h₁₂ : i₁ ≠ i₂) (hx2 : x i₂ ≠ 0) :
    ∀ y' z' : Submodule.span 𝕜
      ({T (lp.single 1 i₁ (1 : 𝕜)), T (lp.single 1 i₂ (1 : 𝕜))} : Set Y),
      IsParallelPair 𝕜 y' z' := by
  refine lp_span_pair_parallel_of_unit_pair hT fun a b _ ↦ ?_
  let e₁ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 i₁ 1
  let e₂ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 i₂ 1
  let : NormedSpace ℝ 𝕜 := NormedSpace.restrictScalars ℝ 𝕜 𝕜
  have hratio : ∀ c d : 𝕜, d = x i₁ / x i₂ →
      IsParallelPair 𝕜 (T (c • e₁ + e₂)) (T (d • e₁ + e₂)) := fun c d hd ↦ by
    let u := (d • e₁ + e₂) - (x i₂)⁻¹ • x
    have hdisj : IsTEAPair (c • e₁ + e₂) u := by
      refine lp_isTEAPair_of_two_coords (i₁ := i₁) (i₂ := i₂) ?_ ?_ fun j hj1 hj2 ↦ Or.inl ?_
      · rw [show u i₁ = 0 by
          simp only [u, e₁, e₂, lp_sub_apply, lp_add_apply, lp_smul_apply, lp.single_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne h₁₂, hd]
          field_simp [hx2]; ring]
        exact isTEAPair_zero_right _
      · rw [show u i₂ = 0 by
          simp only [u, e₁, e₂, lp_sub_apply, lp_add_apply, lp_smul_apply, lp.single_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne h₁₂.symm]
          field_simp [hx2]; ring]
        exact isTEAPair_zero_right _
      · simp [e₁, e₂, lp_add_apply, lp_smul_apply, hj1, hj2]
    have hTu : T u = T (d • e₁ + e₂) := by simp [u, map_sub, map_smul, hxker]
    simpa [hTu] using (preservesParallelPairs_def 𝕜).mp hT _ _ hdisj.isParallelPair
  by_cases hb : b = x i₁ / x i₂; · exact hratio a b hb
  by_cases ha : a = x i₁ / x i₂; · exact (hratio b a ha).symm
  let μ : 𝕜 := (x i₁ / x i₂ - b) / (x i₁ / x i₂ - a)
  let lam : 𝕜 := (1 - μ) / x i₂
  have hden : x i₁ / x i₂ - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hμ0 : μ ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hb)) hden
  let w := μ • (a • e₁ + e₂) + lam • x
  have hw_tea : IsTEAPair w (b • e₁ + e₂) := by
    refine lp_isTEAPair_of_two_coords (i₁ := i₁) (i₂ := i₂) ?_ ?_ fun j hj1 hj2 ↦ Or.inr ?_
    · rw [show w i₁ = (b • e₁ + e₂) i₁ by
        simp only [w, e₁, e₂, lp_add_apply, lp_smul_apply, lp.single_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h₁₂, lam, mul_one, add_zero]
        have hmul : μ * (x i₁ / x i₂ - a) = x i₁ / x i₂ - b := div_mul_cancel₀ _ hden
        rw [show μ * a + (1 - μ) / x i₂ * x i₁ = x i₁ / x i₂ - μ * (x i₁ / x i₂ - a) by ring,
          hmul, sub_sub_cancel]]
      exact isTEAPair_self _
    · rw [show w i₂ = (b • e₁ + e₂) i₂ by
        simp only [w, e₁, e₂, lp_add_apply, lp_smul_apply, lp.single_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h₁₂.symm, lam]
        field_simp [hx2]; ring]
      exact isTEAPair_self _
    · simp [e₁, e₂, lp_add_apply, lp_smul_apply, hj1, hj2]
  have hTw : T w = μ • T (a • e₁ + e₂) := by simp [w, map_add, map_smul, hxker]
  have hpar_w := (preservesParallelPairs_def 𝕜).mp hT w (b • e₁ + e₂) hw_tea.isParallelPair
  rw [hTw] at hpar_w; exact (isParallelPair_smul_left_iff hμ0).mp hpar_w

private lemma lp_span_pair_parallel_of_dep {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {i₁ i₂ i : ι} (h₁₂ : i₁ ≠ i₂) (hi₁ : i ≠ i₁) (hi₂ : i ≠ i₂)
    {a b : 𝕜} (ha : a ≠ 0)
    (hdep : a • T (lp.single 1 i₁ (1 : 𝕜)) + b • T (lp.single 1 i₂ (1 : 𝕜)) = 0) :
    ∀ y' z' : Submodule.span 𝕜
      ({T (lp.single 1 i₁ (1 : 𝕜)), T (lp.single 1 i (1 : 𝕜))} : Set Y),
      IsParallelPair 𝕜 y' z' := by
  refine lp_span_pair_parallel_of_unit_pair hT fun α β _ ↦ ?_
  let e₁ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 i₁ 1
  let e₂ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 i₂ 1
  let eᵢ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 i 1
  let : NormedSpace ℝ 𝕜 := NormedSpace.restrictScalars ℝ 𝕜 𝕜
  let w := a • e₁ + b • e₂
  have hwker : T w = 0 := by simpa [w, e₁, e₂, map_add, map_smul] using hdep
  let v := (α • e₁ + eᵢ) + ((β - α) / a) • w
  have hv_tea : IsTEAPair v (β • e₁ + eᵢ) := by
    refine lp_isTEAPair_of_two_coords (i₁ := i₁) (i₂ := i) ?_ ?_ fun j hj1 hji ↦ Or.inr ?_
    · rw [show v i₁ = (β • e₁ + eᵢ) i₁ by
        simp only [v, w, e₁, e₂, eᵢ, lp_add_apply, lp_smul_apply, lp.single_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne hi₁.symm, Pi.single_eq_of_ne h₁₂]
        field_simp [ha]; ring]
      exact isTEAPair_self _
    · rw [show v i = (β • e₁ + eᵢ) i by
        simp only [v, w, e₁, e₂, eᵢ, lp_add_apply, lp_smul_apply, lp.single_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne hi₁, Pi.single_eq_of_ne hi₂]
        ring]
      exact isTEAPair_self _
    · simp [e₁, eᵢ, lp_add_apply, lp_smul_apply, hj1, hji]
  have hTv : T v = T (α • e₁ + eᵢ) := by simp [v, map_add, map_smul, hwker]
  simpa [hTv] using (preservesParallelPairs_def 𝕜).mp hT v (β • e₁ + eᵢ) hv_tea.isParallelPair

/-- **Rank-or-vanishing-basis dichotomy**: if a nonzero bounded linear map
`T : ℓ₁(ι, 𝕜) →L[𝕜] Y` preserves parallel pairs and has nontrivial kernel, then either
`rank T = 1` or `T (lp.single 1 i 1) = 0` for some `i : ι`. -/
theorem lp_rank_eq_one_or_single_eq_zero_of_ker_ne_bot
    {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (hT0 : T ≠ 0) (hT : PreservesParallelPairs 𝕜 T)
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) :
    T.toLinearMap.rank = 1 ∨ ∃ i : ι, T (lp.single 1 i (1 : 𝕜)) = 0 := by
  by_contra hcon; push Not at hcon; obtain ⟨hrank_ne, hsingle_ne⟩ := hcon
  obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hxker; change T x = 0 at hxker
  obtain ⟨i₁, hx1⟩ : ∃ i₁ : ι, x i₁ ≠ 0 := by_contra fun h0 ↦ by
    push Not at h0; exact hx0 (by ext i; exact h0 i)
  obtain ⟨i₂, h21, hx2⟩ : ∃ i₂ : ι, i₂ ≠ i₁ ∧ x i₂ ≠ 0 := by_contra fun h2 ↦ by
    push Not at h2
    have hx_eq : x = x i₁ • (lp.single 1 i₁ (1 : 𝕜) : lp (fun _ : ι ↦ 𝕜) 1) := by
      ext j; by_cases hj : j = i₁
      · subst hj; simp [lp_smul_apply]
      · simp [lp_smul_apply, hj, h2 j hj]
    have h1 : x i₁ • T (lp.single 1 i₁ (1 : 𝕜)) = 0 := by rw [← map_smul, ← hx_eq, hxker]
    exact hsingle_ne i₁ ((smul_eq_zero.mp h1).resolve_left hx1)
  have h₁₂ : i₁ ≠ i₂ := h21.symm
  let e₁ : lp (fun _ : ι ↦ 𝕜) 1 := lp.single 1 i₁ 1
  obtain ⟨a, b, ha0, hb0, hsum⟩ := dep_pair_of_forall_isParallelPair_span (hsingle_ne i₁)
    (hsingle_ne i₂) (lp_span_two_parallel_of_ker hT hxker h₁₂ hx2)
  let S₁ : Submodule 𝕜 Y := Submodule.span 𝕜 ({T e₁} : Set Y)
  have smul_mem_span : ∀ {u : Y} {c d : 𝕜}, d ≠ 0 → c • T e₁ + d • u = 0 → u ∈ S₁ := by
    intro u c d hd0 hcd
    have h2 := congrArg (d⁻¹ • ·) (by simpa [neg_smul] using eq_neg_of_add_eq_zero_right hcd)
    rw [smul_smul, inv_mul_cancel₀ hd0, one_smul] at h2
    rw [h2]; exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_singleton _))))
  have hmem_S1 : ∀ i : ι, T (lp.single 1 i (1 : 𝕜)) ∈ S₁ := fun i ↦ by
    by_cases hi1 : i = i₁; · subst hi1; exact Submodule.subset_span (Set.mem_singleton _)
    by_cases hi2 : i = i₂; · subst hi2; exact smul_mem_span hb0 hsum
    obtain ⟨c, d, _, hd0, hsum_i⟩ := dep_pair_of_forall_isParallelPair_span (hsingle_ne i₁)
      (hsingle_ne i) (lp_span_pair_parallel_of_dep hT h₁₂ hi1 hi2 ha0 hsum)
    exact smul_mem_span hd0 hsum_i
  have hS1_fin : FiniteDimensional 𝕜 S₁ :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton (T e₁))
  have hrange_le : LinearMap.range T.toLinearMap ≤ S₁ := by
    rintro _ ⟨u, rfl⟩; change T u ∈ S₁
    have htend : Tendsto (fun s : Finset ι ↦ T (∑ i ∈ s, lp.single 1 i (u i))) atTop (𝓝 (T u)) :=
      (T.continuous.tendsto u).comp (lp.hasSum_single (p := 1) (by simp) u)
    refine S₁.isClosed_of_finiteDimensional.mem_of_tendsto htend (Eventually.of_forall fun s ↦ ?_)
    rw [map_sum]; refine Submodule.sum_mem S₁ fun i _ ↦ ?_
    rw [lp_single_smul i (u i), map_smul]; exact Submodule.smul_mem S₁ (u i) (hmem_S1 i)
  exact hrank_ne (rank_eq_one_iff.mpr ⟨hT0, (Submodule.rank_mono hrange_le).trans
    (by simpa [S₁] using rank_span_le (R := 𝕜) ({T e₁} : Set Y))⟩)

private noncomputable def lpExtendInj {𝕜 ι κ : Type*} [RCLike 𝕜] {g : κ → ι}
    (hg : Function.Injective g) : lp (fun _ : κ ↦ 𝕜) 1 →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 1 := by
  have hhas : ∀ x : lp (fun _ : κ ↦ 𝕜) 1,
      HasSum (fun i : ι ↦ ‖Function.extend g (x : κ → 𝕜) 0 i‖) ‖x‖ := fun x ↦ by
    have hx : HasSum (fun a : κ ↦ ‖x a‖) ‖x‖ := by simpa using lp.hasSum_norm (p := 1) (by simp) x
    refine (hg.hasSum_iff fun i hi ↦ ?_).mp
      (by simpa [Function.comp_def, hg.extend_apply] using hx)
    simp [Function.extend_apply' _ _ _ hi]
  have hmem : ∀ x : lp (fun _ : κ ↦ 𝕜) 1, Memℓp (Function.extend g (x : κ → 𝕜) 0) 1 := fun x ↦
    memℓp_gen (p := 1) (by simpa using (hhas x).summable)
  refine
    { toFun := fun x ↦ ⟨Function.extend g (x : κ → 𝕜) 0, hmem x⟩
      map_add' := fun x y ↦ by
        ext i; change Function.extend g (fun b ↦ x b + y b) 0 i =
          Function.extend g (x : κ → 𝕜) 0 i + Function.extend g (y : κ → 𝕜) 0 i
        by_cases hi : ∃ a, g a = i
        · obtain ⟨a, rfl⟩ := hi; simp only [hg.extend_apply]
        · simp only [Function.extend_apply' _ _ _ hi, Pi.zero_apply, add_zero]
      map_smul' := fun c x ↦ by
        ext i; change Function.extend g (fun b ↦ c * x b) 0 i =
          c * Function.extend g (x : κ → 𝕜) 0 i
        by_cases hi : ∃ a, g a = i
        · obtain ⟨a, rfl⟩ := hi; simp only [hg.extend_apply]
        · simp only [Function.extend_apply' _ _ _ hi, Pi.zero_apply, mul_zero]
      norm_map' := fun x ↦ by
        have he : HasSum (fun i : ι ↦ ‖Function.extend g (x : κ → 𝕜) 0 i‖)
            ‖(⟨Function.extend g (x : κ → 𝕜) 0, hmem x⟩ : lp (fun _ : ι ↦ 𝕜) 1)‖ := by
          simpa using lp.hasSum_norm (p := 1) (by simp) ⟨Function.extend g (x : κ → 𝕜) 0, hmem x⟩
        exact he.unique (hhas x) }

private lemma lpExtendInj_apply_of_mem {𝕜 ι κ : Type*} [RCLike 𝕜] {g : κ → ι}
    (hg : Function.Injective g) (x : lp (fun _ : κ ↦ 𝕜) 1) (a : κ) :
    lpExtendInj hg x (g a) = x a :=
  hg.extend_apply (x : κ → 𝕜) 0 a

private lemma lpExtendInj_apply_of_notMem {𝕜 ι κ : Type*} [RCLike 𝕜] {g : κ → ι}
    (hg : Function.Injective g) (x : lp (fun _ : κ ↦ 𝕜) 1) {i : ι} (hi : i ∉ Set.range g) :
    lpExtendInj hg x i = 0 :=
  Function.extend_apply' (x : κ → 𝕜) (0 : ι → 𝕜) i hi

private lemma lpExtendInj_single {𝕜 ι κ : Type*} [RCLike 𝕜] [DecidableEq ι] [DecidableEq κ]
    {g : κ → ι} (hg : Function.Injective g) (a : κ) (c : 𝕜) :
    lpExtendInj hg (lp.single 1 a c) = lp.single 1 (g a) c := by
  ext i; by_cases hi : i ∈ Set.range g
  · obtain ⟨b, rfl⟩ := hi; rw [lpExtendInj_apply_of_mem]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba, hg.ne hba]
  · rw [lpExtendInj_apply_of_notMem hg _ hi]
    have hne : i ≠ g a := fun h ↦ hi ⟨a, h.symm⟩
    simp [hne]

private lemma lpExtendInj_isParallelPair_iff {𝕜 ι κ : Type*} [RCLike 𝕜] {g : κ → ι}
    (hg : Function.Injective g) {x y : lp (fun _ : κ ↦ 𝕜) 1} :
    IsParallelPair 𝕜 (lpExtendInj hg x) (lpExtendInj hg y) ↔ IsParallelPair 𝕜 x y := by
  rw [isParallelPair_def, isParallelPair_def]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  have hmap : lpExtendInj hg (x + μ • y) = lpExtendInj hg x + μ • lpExtendInj hg y := by
    ext i; by_cases hi : ∃ a, g a = i
    · obtain ⟨a, rfl⟩ := hi; simp [lp_add_apply, lp_smul_apply, lpExtendInj_apply_of_mem]
    · simp [lp_add_apply, lp_smul_apply, lpExtendInj_apply_of_notMem hg _ hi]
  rw [← hmap]; simp only [(lpExtendInj hg).norm_map]

private noncomputable def lpRestrictInj {𝕜 ι κ : Type*} [RCLike 𝕜] {g : κ → ι}
    (hg : Function.Injective g) : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] lp (fun _ : κ ↦ 𝕜) 1 := by
  have hmem : ∀ y : lp (fun _ : ι ↦ 𝕜) 1, Memℓp (fun a : κ ↦ y (g a)) 1 := fun y ↦ by
    refine memℓp_gen (p := 1) ?_
    have hy : Summable (fun i : ι ↦ ‖y i‖) := by simpa using (lp.memℓp y).summable (by simp)
    simpa [Function.comp_def] using hy.comp_injective hg
  let T₀ : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : κ ↦ 𝕜) 1 :=
    { toFun := fun y ↦ ⟨fun a : κ ↦ y (g a), hmem y⟩
      map_add' := fun x y ↦ by ext a; rfl
      map_smul' := fun c x ↦ by ext a; rfl }
  refine T₀.mkContinuous 1 fun y ↦ ?_; rw [one_mul]
  have hy_norm : HasSum (fun i : ι ↦ ‖y i‖) ‖y‖ := by
    simpa using lp.hasSum_norm (p := 1) (by simp) y
  have hsub_norm : HasSum (fun a : κ ↦ ‖y (g a)‖) ‖T₀ y‖ := by
    simpa [T₀] using lp.hasSum_norm (p := 1) (by simp) (T₀ y)
  have hle : ∑' a : κ, ‖y (g a)‖ ≤ ∑' i : ι, ‖y i‖ := by
    classical
    let f : ι → ℝ := fun i ↦ if i ∈ Set.range g then ‖y i‖ else 0
    have hf_sum : HasSum f (∑' a : κ, ‖y (g a)‖) :=
      (hg.hasSum_iff (f := f) fun i hi ↦ by
        dsimp [f]; rw [ite_eq_right_iff]; exact fun h ↦ absurd h hi).mp
        (by simpa [f, Function.comp_def] using hsub_norm.summable.hasSum)
    rw [← hf_sum.tsum_eq]
    exact hf_sum.summable.tsum_le_tsum (fun i ↦ by dsimp [f]; split_ifs <;> simp [norm_nonneg])
      hy_norm.summable
  rwa [hsub_norm.tsum_eq, hy_norm.tsum_eq] at hle

private lemma lp_comp_extendInj_restrictInj {𝕜 ι κ Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} {g : κ → ι} (hg : Function.Injective g)
    (hsupp : {i : ι | T (lp.single 1 i (1 : 𝕜)) ≠ 0} ⊆ Set.range g)
    (x : lp (fun _ : ι ↦ 𝕜) 1) : T (lpExtendInj hg (lpRestrictInj hg x)) = T x := by
  classical
  have hsum_Tx : HasSum (fun i : ι ↦ T (lp.single 1 i (x i))) (T x) :=
    (lp.hasSum_single (p := 1) (by simp) x).map T.toLinearMap.toAddMonoidHom T.continuous
  have hsum_k : HasSum (fun a : κ ↦ T (lp.single 1 (g a) (x (g a)))) (T x) := by
    refine (hg.hasSum_iff (f := fun i : ι ↦ T (lp.single 1 i (x i))) fun i hi ↦ ?_).mpr hsum_Tx
    have h0 : T (lp.single 1 i (1 : 𝕜)) = 0 := by_contra fun hne ↦ hi (hsupp hne)
    rw [lp_single_smul i (x i), map_smul, h0, smul_zero]
  let y := lpRestrictInj hg x; let S := T.comp (lpExtendInj hg).toContinuousLinearMap
  have hsum_Sy : HasSum (fun a : κ ↦ S (lp.single 1 a (y a))) (S y) :=
    (lp.hasSum_single (p := 1) (by simp) y).map S.toLinearMap.toAddMonoidHom S.continuous
  have heq : (fun a : κ ↦ S (lp.single 1 a (y a))) =
      (fun a : κ ↦ T (lp.single 1 (g a) (x (g a)))) := by
    ext a; change T (lpExtendInj hg (lp.single 1 a (x (g a)))) = T (lp.single 1 (g a) (x (g a)))
    rw [lpExtendInj_single hg]
  rw [heq] at hsum_Sy; exact hsum_Sy.unique hsum_k

private noncomputable def piLpOneEquivLpOneFin {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} :
    PiLp 1 (fun _ : Fin k ↦ 𝕜) ≃ₗᵢ[𝕜] lp (fun _ : Fin k ↦ 𝕜) 1 where
  toFun x := ⟨fun i ↦ x i, Memℓp.all _⟩
  invFun y := WithLp.toLp 1 (fun i ↦ y i)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x := by rw [PiLp.norm_eq_of_L1, lp.norm_eq_tsum_rpow (by simp)]; simp; rfl

/-- Restriction of `T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y` to `PiLp 1 (fun _ : Fin k ↦ 𝕜)` along
an equivalence `e : Fin k ≃ Λ`. -/
noncomputable def lpSupportRestrict {𝕜 ι Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {k : ℕ} {Λ : Set ι}
    (T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y) (e : Fin k ≃ Λ) :
    PiLp 1 (fun _ : Fin k ↦ 𝕜) →L[𝕜] Y :=
  T.comp ((lpExtendInj (Subtype.val_injective.comp e.injective)).comp
    piLpOneEquivLpOneFin.toLinearIsometry).toContinuousLinearMap

theorem lpSupportRestrict_single {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {k : ℕ} {Λ : Set ι}
    (T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y) (e : Fin k ≃ Λ) (j : Fin k) (c : 𝕜) :
    lpSupportRestrict T e (PiLp.single 1 j c) = T (lp.single 1 (e j).1 c) := by
  have hpi : piLpOneEquivLpOneFin (PiLp.single 1 j c) = lp.single 1 j c := by
    ext m; change (PiLp.single 1 j c : PiLp 1 (fun _ : Fin k ↦ 𝕜)) m = _
    by_cases hm : m = j <;> simp [hm]
  change T (lpExtendInj (Subtype.val_injective.comp e.injective)
    (piLpOneEquivLpOneFin (PiLp.single 1 j c))) = T (lp.single 1 (e j).1 c)
  rw [hpi, lpExtendInj_single]; rfl

private lemma lpSupportRestrict_range_eq {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {k : ℕ} {Λ : Set ι}
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (e : Fin k ≃ Λ)
    (hΛ : {i : ι | T (lp.single 1 i (1 : 𝕜)) ≠ 0} ⊆ Λ) (x : lp (fun _ : ι ↦ 𝕜) 1) :
    lpSupportRestrict T e (piLpOneEquivLpOneFin.symm
      (lpRestrictInj (Subtype.val_injective.comp e.injective) x)) = T x := by
  change T (lpExtendInj (Subtype.val_injective.comp e.injective)
    (piLpOneEquivLpOneFin (piLpOneEquivLpOneFin.symm
      (lpRestrictInj (Subtype.val_injective.comp e.injective) x)))) = T x
  rw [piLpOneEquivLpOneFin.apply_symm_apply]
  exact lp_comp_extendInj_restrictInj (Subtype.val_injective.comp e.injective)
    (fun i hi ↦ ⟨e.symm ⟨i, hΛ hi⟩, by simp⟩) x

/-- The finite restriction `lpSupportRestrict T e` preserves parallel pairs if and only if
`T` does, provided `{i | T (lp.single 1 i 1) ≠ 0} ⊆ Λ`. -/
theorem lpSupportRestrict_preservesParallelPairs_iff {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {k : ℕ} {Λ : Set ι}
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (e : Fin k ≃ Λ)
    (hΛ : {i : ι | T (lp.single 1 i (1 : 𝕜)) ≠ 0} ⊆ Λ) :
    PreservesParallelPairs 𝕜 (lpSupportRestrict T e) ↔ PreservesParallelPairs 𝕜 T := by
  have hg : Function.Injective (fun j : Fin k ↦ (e j).1) := Subtype.val_injective.comp e.injective
  constructor
  · intro hS; rw [preservesParallelPairs_def]; intro x y hxy
    obtain ⟨μ, hμ, h⟩ := lp.isParallelPair_one_rclike_iff.mp hxy
    let x' := piLpOneEquivLpOneFin.symm (lpRestrictInj hg x)
    let y' := piLpOneEquivLpOneFin.symm (lpRestrictInj hg y)
    have hpar := (preservesParallelPairs_def 𝕜).mp hS x' y'
      (PiLp.isParallelPair_one_rclike_iff.mpr ⟨μ, hμ, fun j ↦ h (e j).1⟩)
    rwa [lpSupportRestrict_range_eq e hΛ x, lpSupportRestrict_range_eq e hΛ y] at hpar
  · intro hT; rw [preservesParallelPairs_def]; intro x y hxy
    exact (preservesParallelPairs_def 𝕜).mp hT _ _ ((lpExtendInj_isParallelPair_iff hg).mpr
      (lp.isParallelPair_one_rclike_iff.mpr (PiLp.isParallelPair_one_rclike_iff.mp hxy)))

/-- The finite restriction `lpSupportRestrict T e` preserves TEA pairs if and only if `T` does,
provided `{i | T (lp.single 1 i 1) ≠ 0} ⊆ Λ`. -/
theorem lpSupportRestrict_preservesTEAPairs_iff {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {k : ℕ} {Λ : Set ι}
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (e : Fin k ≃ Λ)
    (hΛ : {i : ι | T (lp.single 1 i (1 : 𝕜)) ≠ 0} ⊆ Λ) :
    PreservesTEAPairs (lpSupportRestrict T e) ↔ PreservesTEAPairs T := by
  have hg : Function.Injective (fun j : Fin k ↦ (e j).1) := Subtype.val_injective.comp e.injective
  constructor
  · intro hS; rw [preservesTEAPairs_def]; intro x y hxy
    let x' := piLpOneEquivLpOneFin.symm (lpRestrictInj hg x)
    let y' := piLpOneEquivLpOneFin.symm (lpRestrictInj hg y)
    have htea := preservesTEAPairs_def.mp hS x' y'
      (PiLp.isTEAPair_one_rclike_iff.mpr fun j ↦ (lp.isTEAPair_one_rclike_iff.mp hxy) (e j).1)
    rwa [lpSupportRestrict_range_eq e hΛ x, lpSupportRestrict_range_eq e hΛ y] at htea
  · intro hT; rw [preservesTEAPairs_def]; intro x y hxy
    have hext : IsTEAPair (lpExtendInj hg (piLpOneEquivLpOneFin x))
        (lpExtendInj hg (piLpOneEquivLpOneFin y)) := by
      rw [isTEAPair_def, ← map_add, (lpExtendInj hg).norm_map, (lpExtendInj hg).norm_map,
        (lpExtendInj hg).norm_map, ← isTEAPair_def, lp.isTEAPair_one_rclike_iff]
      exact PiLp.isTEAPair_one_rclike_iff.mp hxy
    exact preservesTEAPairs_def.mp hT _ _ hext

/-- The finite restriction `lpSupportRestrict T e` has the same rank as `T` when
`{i | T (lp.single 1 i 1) ≠ 0} ⊆ Λ`. -/
theorem lpSupportRestrict_rank_eq {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {k : ℕ} {Λ : Set ι}
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (e : Fin k ≃ Λ)
    (hΛ : {i : ι | T (lp.single 1 i (1 : 𝕜)) ≠ 0} ⊆ Λ) :
    (lpSupportRestrict T e).toLinearMap.rank = T.toLinearMap.rank := by
  have hrange : LinearMap.range (lpSupportRestrict T e).toLinearMap =
      LinearMap.range T.toLinearMap := by
    ext z; constructor
    · rintro ⟨x, rfl⟩
      exact ⟨lpExtendInj (Subtype.val_injective.comp e.injective) (piLpOneEquivLpOneFin x), rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨piLpOneEquivLpOneFin.symm (lpRestrictInj (Subtype.val_injective.comp e.injective) x),
        lpSupportRestrict_range_eq e hΛ x⟩
  rw [LinearMap.rank, LinearMap.rank, hrange]

/-- **Finite-rank support cardinality**: if `T : ℓ₁(ι, 𝕜) →L[𝕜] Y` preserves
parallel pairs and has finite rank `r > 1`, then `Λ = {i : ι | T (lp.single 1 i 1) ≠ 0}` is
finite and has cardinality `r`. -/
theorem lp_nonvanishing_basis_finite_and_ncard_eq
    {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {r : ℕ} (hr1 : 1 < r) (hrank : T.toLinearMap.rank = (r : Cardinal)) :
    let Λ : Set ι := {i : ι | T (lp.single 1 i (1 : 𝕜)) ≠ 0}
    Λ.Finite ∧ Λ.ncard = r := by
  classical
  intro Λ
  let S : lp (fun _ : Λ ↦ 𝕜) 1 →L[𝕜] Y :=
    T.comp (lpExtendInj (Subtype.val_injective (p := (· ∈ Λ)))).toContinuousLinearMap
  have hS_par : PreservesParallelPairs 𝕜 S := by
    rw [preservesParallelPairs_def]; intro x y hxy
    exact (preservesParallelPairs_def 𝕜).mp hT _ _
      ((lpExtendInj_isParallelPair_iff Subtype.val_injective).mpr hxy)
  have hrange_S : LinearMap.range S.toLinearMap = LinearMap.range T.toLinearMap := by
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨lpExtendInj Subtype.val_injective x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨lpRestrictInj Subtype.val_injective x,
        lp_comp_extendInj_restrictInj Subtype.val_injective (fun i hi ↦ ⟨⟨i, hi⟩, rfl⟩) x⟩
  have hrank_S : Module.rank 𝕜 (LinearMap.range S.toLinearMap) = (r : Cardinal) := by
    change S.toLinearMap.rank = (r : Cardinal)
    rw [LinearMap.rank, hrange_S, ← LinearMap.rank, hrank]
  have hS0 : S ≠ 0 := fun h0 ↦ by
    have h0' : S.toLinearMap.rank = 0 := by rw [h0, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.rank_zero]
    have h0'' : (r : Cardinal) = 0 := hrank_S.symm.trans h0'
    have hr0 : r = 0 := Nat.cast_injective h0''; omega
  have hS_single_ne : ∀ a : Λ, S (lp.single 1 a (1 : 𝕜)) ≠ 0 := fun a ↦ by
    change T (lpExtendInj Subtype.val_injective (lp.single 1 a (1 : 𝕜))) ≠ 0
    rw [lpExtendInj_single]; exact a.2
  have hker_S : LinearMap.ker S.toLinearMap = ⊥ := by
    by_contra hker
    rcases lp_rank_eq_one_or_single_eq_zero_of_ker_ne_bot hS0 hS_par hker with h1 | ⟨a, ha⟩
    · have : (r : Cardinal) = 1 := hrank_S.symm.trans h1
      have : r = 1 := Nat.cast_injective this; omega
    · exact hS_single_ne a ha
  have hli_dom :
      LinearIndependent 𝕜 (fun a : Λ ↦ (lp.single 1 a (1 : 𝕜) : lp (fun _ : Λ ↦ 𝕜) 1)) := by
    rw [linearIndependent_iff']; intro s g hg a ha
    have hcoord := congrArg (fun f : lp (fun _ : Λ ↦ 𝕜) 1 ↦ f a) hg
    rw [← lp.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply, lp.coeFn_zero,
      Pi.zero_apply] at hcoord
    simp only [lp.coeFnAddMonoidHom_apply, lp_smul_apply, lp.single_apply] at hcoord
    rw [Finset.sum_eq_single a] at hcoord
    · simpa using hcoord
    · intro b _ hba; simp [hba.symm]
    · exact fun hna ↦ absurd ha hna
  have hli_ran : LinearIndependent 𝕜 (fun a : Λ ↦ S (lp.single 1 a (1 : 𝕜))) :=
    hli_dom.map' S.toLinearMap hker_S
  have hli_range : LinearIndependent 𝕜 (fun a : Λ ↦
      (⟨S (lp.single 1 a (1 : 𝕜)), ⟨lp.single 1 a 1, rfl⟩⟩ : LinearMap.range S.toLinearMap)) := by
    have hcomp : Submodule.subtype (LinearMap.range S.toLinearMap) ∘ (fun a : Λ ↦
        (⟨S (lp.single 1 a (1 : 𝕜)), ⟨lp.single 1 a 1, rfl⟩⟩ : LinearMap.range S.toLinearMap)) =
        fun a : Λ ↦ S (lp.single 1 a (1 : 𝕜)) := rfl
    exact (hcomp ▸ hli_ran).of_comp _
  have hfin_coe : Finite Λ := by
    have hle := hli_range.cardinal_lift_le_rank
    rw [hrank_S, Cardinal.lift_natCast] at hle
    exact Cardinal.lt_aleph0_iff_finite.mp
      (Cardinal.lift_lt_aleph0.mp (hle.trans_lt (Cardinal.natCast_lt_aleph0 (n := r))))
  refine ⟨Set.finite_coe_iff.mp hfin_coe, ?_⟩
  let e : Fin (Nat.card Λ) ≃ Λ := (Finite.equivFin Λ).symm
  let R : PiLp 1 (fun _ : Fin (Nat.card Λ) ↦ 𝕜) →L[𝕜] Y := lpSupportRestrict T e
  have hR_li : LinearIndependent 𝕜 (fun j : Fin (Nat.card Λ) ↦ R (PiLp.single 1 j (1 : 𝕜))) := by
    have hfun : (fun j : Fin (Nat.card Λ) ↦ R (PiLp.single 1 j (1 : 𝕜))) =
        (fun a : Λ ↦ S (lp.single 1 a (1 : 𝕜))) ∘ e := by
      ext j; rw [Function.comp_apply, lpSupportRestrict_single]
      change T (lp.single 1 (e j).1 1) =
        T (lpExtendInj Subtype.val_injective (lp.single 1 (e j) 1))
      rw [lpExtendInj_single]
    rw [hfun]; exact hli_ran.comp e e.injective
  have hR_inj : Function.Injective R.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker] at hx; change R x = 0 at hx
    rw [piLp_clm_apply_eq_sum 1 R x] at hx
    have hcoeff := (Fintype.linearIndependent_iff.mp hR_li) x hx; ext j; exact hcoeff j
  have hrank_eq : Cardinal.lift (Module.rank 𝕜 (PiLp 1 (fun _ : Fin (Nat.card Λ) ↦ 𝕜))) =
      Cardinal.lift (Module.rank 𝕜 (LinearMap.range R.toLinearMap)) :=
    (LinearEquiv.ofInjective R.toLinearMap hR_inj).lift_rank_eq
  have hdom_rank :
      Module.rank 𝕜 (PiLp 1 (fun _ : Fin (Nat.card Λ) ↦ 𝕜)) = (Nat.card Λ : Cardinal) := by
    rw [(WithLp.linearEquiv 1 𝕜 (Fin (Nat.card Λ) → 𝕜)).rank_eq, rank_fun']
    simp only [Fintype.card_fin]
  rw [hdom_rank, ← LinearMap.rank, lpSupportRestrict_rank_eq e (le_refl _), hrank] at hrank_eq
  rw [Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_inj] at hrank_eq
  simpa using hrank_eq

/-- Existential finite-support restriction helper for `cor-fr` and downstream TEA-preserver
reductions: when `Λ = {i : ι | T (lp.single 1 i 1) ≠ 0}` is finite, `T` restricts to a map
`S : ℓ₁^{|Λ|} →L[𝕜] Y` with all basis images nonzero, preserving and reflecting both parallel
and TEA pairs as well as rank. -/
theorem exists_piLp_restrict_of_finite_support
    {𝕜 ι Y : Type*} [RCLike 𝕜] [DecidableEq ι] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] Y)
    (hfin : ({i : ι | T (lp.single 1 i (1 : 𝕜)) ≠ 0} : Set ι).Finite) :
    let Λ : Set ι := {i : ι | T (lp.single 1 i (1 : 𝕜)) ≠ 0}
    ∃ (e : Fin Λ.ncard ≃ Λ) (S : PiLp 1 (fun _ : Fin Λ.ncard ↦ 𝕜) →L[𝕜] Y),
      (∀ j, S (PiLp.single 1 j (1 : 𝕜)) = T (lp.single 1 (e j).1 (1 : 𝕜))) ∧
      (∀ j, S (PiLp.single 1 j (1 : 𝕜)) ≠ 0) ∧
      (PreservesParallelPairs 𝕜 S ↔ PreservesParallelPairs 𝕜 T) ∧
      (PreservesTEAPairs S ↔ PreservesTEAPairs T) ∧
      S.toLinearMap.rank = T.toLinearMap.rank := by
  classical
  intro Λ
  let : Finite Λ := hfin.to_subtype
  let e : Fin Λ.ncard ≃ Λ := (Finite.equivFinOfCardEq (Set.ncard_def Λ).symm).symm
  refine ⟨e, lpSupportRestrict T e, fun j ↦ lpSupportRestrict_single T e j 1, fun j ↦ ?_,
    lpSupportRestrict_preservesParallelPairs_iff e (le_refl _),
    lpSupportRestrict_preservesTEAPairs_iff e (le_refl _),
    lpSupportRestrict_rank_eq e (le_refl _)⟩
  rw [lpSupportRestrict_single]; exact (e j).2

end RankAndSupport

/-! ### Sufficient condition for parallel-pair preservers `ℓ₁^n →L[𝕜] ℓ_∞^m` (`prop-nsuff`) -/

section GeneralL1ToLInftySuff

private lemma piLp_one_polar_of_isParallelPair {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {x y : PiLp 1 (fun _ : Fin n ↦ 𝕜)} (hxy : IsParallelPair 𝕜 x y) :
    ∃ (μ : 𝕜) (u : Fin n → 𝕜), ‖μ‖ = 1 ∧ (∀ j, ‖u j‖ = 1) ∧
      (x = WithLp.toLp 1 (fun j ↦ ((‖x j‖ : ℝ) : 𝕜) * u j)) ∧
      ((μ • y) = WithLp.toLp 1 (fun j ↦ ((‖(μ • y) j‖ : ℝ) : 𝕜) * u j)) := by
  rw [PiLp.isParallelPair_one_rclike_iff] at hxy
  rcases hxy with ⟨μ, hμ, hpair⟩; let z := μ • y
  have hz_tea : IsTEAPair x z := by
    rw [PiLp.isTEAPair_one_rclike_iff]; intro j
    change star (x j) * (μ * y j) = ((‖x j‖ * ‖μ * y j‖ : ℝ) : 𝕜)
    rw [norm_mul, hμ, one_mul, ← hpair j]; ring
  let u : Fin n → 𝕜 := fun j ↦
    if hx : x j ≠ 0 then x j / (‖x j‖ : 𝕜) else if hz : z j ≠ 0 then z j / (‖z j‖ : 𝕜) else 1
  have hu_norm : ∀ j : Fin n, ‖u j‖ = 1 := fun j ↦ by
    dsimp only [u]; split_ifs with hx hz
    · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hx)]
    · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hz)]
    · exact norm_one
  refine ⟨μ, u, hμ, hu_norm, ?_, ?_⟩
  · ext j; dsimp only [u]; split_ifs with hx hz
    · exact (mul_div_cancel₀ (x j) (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))).symm
    all_goals simp [not_not.mp hx]
  · ext j; change z j = ((‖z j‖ : ℝ) : 𝕜) * u j; dsimp only [u]; split_ifs with hx hz
    · have htea_j := (PiLp.isTEAPair_one_rclike_iff.mp hz_tea) j
      have hnx : ((‖x j‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      have h1 : ((‖x j‖ : ℝ) : 𝕜) * (((‖x j‖ : ℝ) : 𝕜) * z j) =
          ((‖x j‖ : ℝ) : 𝕜) * (((‖z j‖ : ℝ) : 𝕜) * x j) := calc
        ((‖x j‖ : ℝ) : 𝕜) * (((‖x j‖ : ℝ) : 𝕜) * z j) = ((‖x j‖ ^ 2 : ℝ) : 𝕜) * z j := by
          push_cast; ring
        _ = x j * (star (x j) * z j) := by rw [← mul_assoc, mul_comm (x j), star_self_eq_norm_sq]
        _ = x j * ((‖x j‖ * ‖z j‖ : ℝ) : 𝕜) := congrArg (x j * ·) htea_j
        _ = ((‖x j‖ : ℝ) : 𝕜) * (((‖z j‖ : ℝ) : 𝕜) * x j) := by push_cast; ring
      have h3 := congrArg (· / ((‖x j‖ : ℝ) : 𝕜)) (mul_left_cancel₀ hnx h1)
      rwa [mul_div_cancel_left₀ _ hnx, mul_div_assoc] at h3
    · exact (mul_div_cancel₀ (z j) (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).symm
    · simp [not_not.mp hz]

/-- **Sufficient condition for parallel-pair preservers `ℓ₁^n →L[𝕜] ℓ_∞^m` (`\label{prop-nsuff}`,
phase-free inner-product form)**: if for every unimodular vector `u : Fin n → 𝕜` there exists a
row `s` attaining every column's maximum norm (`‖t s j‖ = ‖T e_j‖`) whose pairwise cross terms
`Re (star (t s j * u j) * (t s l * u l))` dominate every other row `r`, then `T` preserves
parallel pairs. -/
theorem l1Fin_to_lInftyFin_preservesParallelPairs_of_re
    {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} [NeZero m]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hsuff : ∀ u : Fin n → 𝕜, (∀ j, ‖u j‖ = 1) →
      ∃ s : Fin m,
        (∀ j : Fin n, ‖T (PiLp.single 1 j (1 : 𝕜)) s‖ = ‖T (PiLp.single 1 j (1 : 𝕜))‖) ∧
        ∀ (r : Fin m) (j l : Fin n), j < l →
          RCLike.re (star (T (PiLp.single 1 j (1 : 𝕜)) r * u j) *
            (T (PiLp.single 1 l (1 : 𝕜)) r * u l)) ≤
          RCLike.re (star (T (PiLp.single 1 j (1 : 𝕜)) s * u j) *
            (T (PiLp.single 1 l (1 : 𝕜)) s * u l))) :
    PreservesParallelPairs 𝕜 T := by
  rw [preservesParallelPairs_def]; intro x y hxy
  obtain ⟨μ, u, hμ, hu_norm, hx_vec, hz_vec⟩ := piLp_one_polar_of_isParallelPair hxy
  obtain ⟨s, hs_max, hs_re⟩ := hsuff u hu_norm
  have hcol_le : ∀ r j, ‖T (PiLp.single 1 j (1 : 𝕜)) r‖ ≤ ‖T (PiLp.single 1 j (1 : 𝕜)) s‖ :=
    fun r j ↦ by rw [hs_max j]; exact PiLp.norm_apply_le _ r
  have hdom : ∀ (v : PiLp 1 (fun _ : Fin n ↦ 𝕜))
      (_hv : v = WithLp.toLp 1 (fun j ↦ ((‖v j‖ : ℝ) : 𝕜) * u j)) (r : Fin m),
      ‖T v r‖ ≤ ‖T v s‖ := fun v hv r ↦ by
    have hsq_le : ‖T v r‖ ^ 2 ≤ ‖T v s‖ ^ 2 := by
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      rw [norm_sq_piLp_to_lInfty_apply T (fun j ↦ ‖v j‖) u r,
        norm_sq_piLp_to_lInfty_apply T (fun j ↦ ‖v j‖) u s]
      refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l hl ↦ ?_) (by norm_num))
      · rw [norm_mul, norm_mul, hu_norm j, mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcol_le r j) 2)
          (sq_nonneg _)
      · rw [Finset.mem_filter] at hl
        exact mul_le_mul_of_nonneg_left (hs_re r j l hl.2)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [norm_nonneg (T v r), norm_nonneg (T v s)]
  have hx_dom := hdom x hx_vec
  have hy_dom : ∀ r : Fin m, ‖T y r‖ ≤ ‖T y s‖ := fun r ↦ by
    simpa [map_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, hμ] using hdom (μ • y) hz_vec r
  rw [PiLp.isParallelPair_top_rclike_iff]
  refine ⟨s,
    le_antisymm (PiLp.norm_apply_le _ s) (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le hx_dom),
    le_antisymm (PiLp.norm_apply_le _ s) (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le hy_dom)⟩

/-- **Sufficient condition for parallel-pair preservers `ℓ₁^n →L[𝕜] ℓ_∞^m` (`\label{prop-nsuff}`,
division-free trigonometric form)**: given polar factorizations
`t_{r,j} = ‖t_{r,j}‖ * rclikePhase 𝕜 (φ r j)`, if for every phase vector `Θ : Fin n → ℝ`
(`Θ j ∈ {0, π}` for `𝕜 = ℝ`, `Θ j ∈ [0, 2π)` for `𝕜 = ℂ`) there exists a row `s ∈ ⋂ j, C_{j1}`
(attaining every column norm `k_j = ‖T e_j‖`) such that
`‖t_{r,j}‖ * ‖t_{r,l}‖ * cos(Θ_j + φ_{r,j} - Θ_l - φ_{r,l}) ≤ k_j * k_l * cos(...)`
for all `r` and `j < l`, then `T` preserves parallel pairs. -/
theorem l1Fin_to_lInftyFin_preservesParallelPairs_of_cos
    {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} [NeZero m]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → Fin n → ℝ)
    (hφ : ∀ r j, T (PiLp.single 1 j (1 : 𝕜)) r =
      (‖T (PiLp.single 1 j (1 : 𝕜)) r‖ : 𝕜) * rclikePhase 𝕜 (φ r j))
    (hsuff : ∀ Θ : Fin n → ℝ,
      ((RCLike.I : 𝕜) = 0 → ∀ j, Θ j = 0 ∨ Θ j = Real.pi) →
      ((RCLike.I : 𝕜) ≠ 0 → ∀ j, Θ j ∈ Set.Ico 0 (2 * Real.pi)) →
      ∃ s : Fin m,
        (∀ j : Fin n, ‖T (PiLp.single 1 j (1 : 𝕜)) s‖ = ‖T (PiLp.single 1 j (1 : 𝕜))‖) ∧
        ∀ (r : Fin m) (j l : Fin n), j < l →
          ‖T (PiLp.single 1 j (1 : 𝕜)) r‖ * ‖T (PiLp.single 1 l (1 : 𝕜)) r‖ *
            Real.cos (Θ j + φ r j - Θ l - φ r l) ≤
          ‖T (PiLp.single 1 j (1 : 𝕜))‖ * ‖T (PiLp.single 1 l (1 : 𝕜))‖ *
            Real.cos (Θ j + φ s j - Θ l - φ s l)) :
    PreservesParallelPairs 𝕜 T := by
  refine l1Fin_to_lInftyFin_preservesParallelPairs_of_re T fun u hu ↦ ?_
  choose Θ hΘ_r hΘ_c hΘ_eq using fun j ↦ exists_rclikePhase_of_norm_eq_one (hu j)
  obtain ⟨s, hs_max, hs_cos⟩ := hsuff Θ (fun hI j ↦ hΘ_r j hI) (fun hI j ↦ hΘ_c j hI)
  refine ⟨s, hs_max, fun r j l hjl ↦ ?_⟩
  have hu1 : ‖rclikePhase 𝕜 (Θ j)‖ = 1 := by rw [← hΘ_eq j]; exact hu j
  have hu2 : ‖rclikePhase 𝕜 (Θ l)‖ = 1 := by rw [← hΘ_eq l]; exact hu l
  rw [hΘ_eq j, hΘ_eq l, rclike_re_star_mul_rclikePhase (hφ r j) (hφ r l) hu1 hu2,
    rclike_re_star_mul_rclikePhase (hφ s j) (hφ s l) hu1 hu2, hs_max j, hs_max l]
  exact hs_cos r j l hjl

/-- **Sufficient condition for parallel-pair preservers `ℓ₁^n →L[𝕜] ℓ_∞^m` (`\label{prop-nsuff}`,
quotient form when `k_j > 0` for all `j`)**: specialization of
`l1Fin_to_lInftyFin_preservesParallelPairs_of_cos` matching the paper's ratio inequality when
no column of `T` is zero. -/
theorem l1Fin_to_lInftyFin_preservesParallelPairs_of_cos_div
    {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} [NeZero m]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (hk_pos : ∀ j : Fin n, 0 < ‖T (PiLp.single 1 j (1 : 𝕜))‖)
    (φ : Fin m → Fin n → ℝ)
    (hφ : ∀ r j, T (PiLp.single 1 j (1 : 𝕜)) r =
      (‖T (PiLp.single 1 j (1 : 𝕜)) r‖ : 𝕜) * rclikePhase 𝕜 (φ r j))
    (hsuff : ∀ Θ : Fin n → ℝ,
      ((RCLike.I : 𝕜) = 0 → ∀ j, Θ j = 0 ∨ Θ j = Real.pi) →
      ((RCLike.I : 𝕜) ≠ 0 → ∀ j, Θ j ∈ Set.Ico 0 (2 * Real.pi)) →
      ∃ s : Fin m,
        (∀ j : Fin n, ‖T (PiLp.single 1 j (1 : 𝕜)) s‖ = ‖T (PiLp.single 1 j (1 : 𝕜))‖) ∧
        ∀ (r : Fin m) (j l : Fin n), j < l →
          (‖T (PiLp.single 1 j (1 : 𝕜)) r‖ * ‖T (PiLp.single 1 l (1 : 𝕜)) r‖) /
            (‖T (PiLp.single 1 j (1 : 𝕜))‖ * ‖T (PiLp.single 1 l (1 : 𝕜))‖) *
            Real.cos (Θ j + φ r j - Θ l - φ r l) ≤
          Real.cos (Θ j + φ s j - Θ l - φ s l)) :
    PreservesParallelPairs 𝕜 T := by
  refine l1Fin_to_lInftyFin_preservesParallelPairs_of_cos T φ hφ fun Θ hΘ_r hΘ_c ↦ ?_
  obtain ⟨s, hs_max, hs_div⟩ := hsuff Θ hΘ_r hΘ_c
  refine ⟨s, hs_max, fun r j l hjl ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hs_div r j l hjl)
    (mul_pos (hk_pos j) (hk_pos l)).le
  rwa [show ‖T (PiLp.single 1 j (1 : 𝕜))‖ * ‖T (PiLp.single 1 l (1 : 𝕜))‖ *
      ((‖T (PiLp.single 1 j (1 : 𝕜)) r‖ * ‖T (PiLp.single 1 l (1 : 𝕜)) r‖) /
        (‖T (PiLp.single 1 j (1 : 𝕜))‖ * ‖T (PiLp.single 1 l (1 : 𝕜))‖) *
        Real.cos (Θ j + φ r j - Θ l - φ r l)) =
      ‖T (PiLp.single 1 j (1 : 𝕜)) r‖ * ‖T (PiLp.single 1 l (1 : 𝕜)) r‖ *
        Real.cos (Θ j + φ r j - Θ l - φ r l) by
      field_simp [(hk_pos j).ne', (hk_pos l).ne']] at hmul

end GeneralL1ToLInftySuff

/-! ### Invertible parallel-pair preservers `ℓ₁^n →L[𝕜] ℓ_∞^n` (`lem-inv`, `th-inv`, `2 × 2`) -/

section InvertibleL1ToLInfty

private lemma piLp_single_smul {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    (p : ℝ≥0∞) (j : ι) (c : 𝕜) :
    (PiLp.single p j c : PiLp p (fun _ : ι ↦ 𝕜)) = c • PiLp.single p j (1 : 𝕜) := by
  ext k; by_cases hk : k = j <;> simp [hk]

private lemma isParallelPair_piLp_single_left {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (j : Fin n) (c : 𝕜) (x : PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    IsParallelPair 𝕜 (PiLp.single 1 j c) x := by
  rw [PiLp.isParallelPair_one_rclike_iff]
  by_cases hcx : star c * x j = 0
  · refine ⟨1, norm_one, fun k ↦ ?_⟩
    by_cases hk : k = j
    · subst hk; simp only [PiLp.single_eq_same, one_mul, hcx]
      rcases mul_eq_zero.mp hcx with hc0 | hxk
      · simp [star_eq_zero.mp hc0]
      · simp [hxk]
    · rw [PiLp.single_eq_of_ne 1 hk]; simp
  · refine ⟨((‖star c * x j‖ : ℝ) : 𝕜) / (star c * x j), ?_, fun k ↦ ?_⟩
    · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hcx)]
    · by_cases hk : k = j
      · subst hk; rw [PiLp.single_eq_same, div_mul_cancel₀ _ hcx, norm_mul, norm_star]
      · rw [PiLp.single_eq_of_ne 1 hk]; simp

/-- **Constant column magnitudes for invertible parallel-pair preservers**:
if `n ≥ 2` and `T : ℓ₁^n →L[𝕜] ℓ_∞^n` is bijective and preserves parallel pairs, then every
column of `T` has constant positive coordinate norm. -/
theorem l1Fin_to_lInftyFin_const_col_norm_of_bijective
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hbij : Function.Bijective T) (hT : PreservesParallelPairs 𝕜 T) :
    ∀ j : Fin n, ∃ k : ℝ, 0 < k ∧ ∀ i : Fin n, ‖T (PiLp.single 1 j (1 : 𝕜)) i‖ = k := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro j; refine ⟨‖T (PiLp.single 1 j (1 : 𝕜))‖, ?_, fun i ↦ ?_⟩
  · refine norm_pos_iff.mpr fun h0 ↦ ?_
    have heq : (PiLp.single 1 j (1 : 𝕜) : PiLp 1 (fun _ : Fin n ↦ 𝕜)) = 0 :=
      hbij.injective (by rw [h0, map_zero])
    simpa using congrArg (fun f : PiLp 1 (fun _ : Fin n ↦ 𝕜) ↦ f j) heq
  · obtain ⟨x, hx⟩ := hbij.surjective (PiLp.single ∞ i (1 : 𝕜))
    obtain ⟨r, hr1, hr2⟩ := PiLp.isParallelPair_top_rclike_iff.mp
      ((preservesParallelPairs_def 𝕜).mp hT _ _ (isParallelPair_piLp_single_left j 1 x))
    have hrx : r = i := by
      by_contra hri
      exact zero_ne_one <| by
        rw [← show ‖T x r‖ = 0 by rw [hx, PiLp.single_eq_of_ne ∞ hri, norm_zero], hr2, hx,
          PiLp.norm_single, norm_one]
    rwa [hrx] at hr1

private lemma two_pow_add_two_pow_inj {j₁ l₁ j₂ l₂ : ℕ} (h₁ : j₁ < l₁) (h₂ : j₂ < l₂)
    (heq : 2 ^ j₁ + 2 ^ l₁ = 2 ^ j₂ + 2 ^ l₂) : j₁ = j₂ ∧ l₁ = l₂ := by
  have hlt_pow {a b c d : ℕ} (hab : a < b) (hbd : b < d) :
      2 ^ a + 2 ^ b < 2 ^ c + 2 ^ d := by
    have h1 : 2 ^ a + 2 ^ b < 2 ^ (b + 1) := by
      rw [show 2 ^ (b + 1) = 2 ^ b + 2 ^ b by ring]
      exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by norm_num) hab) _
    exact h1.trans_le ((Nat.pow_le_pow_right (by norm_num) hbd).trans (Nat.le_add_left _ _))
  have hl : l₁ = l₂ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq (Nat.ne_of_lt (hlt_pow h₁ hlt))
    · exact absurd heq.symm (Nat.ne_of_lt (hlt_pow h₂ hgt))
  subst hl; exact ⟨Nat.pow_right_injective (by norm_num) (Nat.add_right_cancel heq), rfl⟩

private noncomputable def polyDiff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (t : Fin n → Fin n → 𝕜) (u : Fin n → 𝕜) (r k : Fin n) : Polynomial ℝ :=
  ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l),
    Polynomial.C (RCLike.re (star (t r j * u j) * (t r l * u l)) -
      RCLike.re (star (t k j * u j) * (t k l * u l))) *
      Polynomial.X ^ (2 ^ (j : ℕ) + 2 ^ (l : ℕ))

private lemma polyDiff_eval {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (t : Fin n → Fin n → 𝕜) (u : Fin n → 𝕜) (r k : Fin n) (s : ℝ) :
    (polyDiff t u r k).eval s =
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l),
        (s ^ (2 ^ (j : ℕ)) * s ^ (2 ^ (l : ℕ))) *
          (RCLike.re (star (t r j * u j) * (t r l * u l)) -
            RCLike.re (star (t k j * u j) * (t k l * u l))) := by
  simp only [polyDiff, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, pow_add, mul_comm]

private lemma polyDiff_coeff_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (t : Fin n → Fin n → 𝕜) (u : Fin n → 𝕜) (r k : Fin n) {j₀ l₀ : Fin n} (hjl : j₀ < l₀) :
    (polyDiff t u r k).coeff (2 ^ (j₀ : ℕ) + 2 ^ (l₀ : ℕ)) =
      RCLike.re (star (t r j₀ * u j₀) * (t r l₀ * u l₀)) -
        RCLike.re (star (t k j₀ * u j₀) * (t k l₀ * u l₀)) := by
  dsimp only [polyDiff]
  simp_rw [← Polynomial.lcoeff_apply (R := ℝ), map_sum, Polynomial.lcoeff_apply,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j₀]
  · rw [Finset.sum_eq_single l₀]
    · simp
    · intro l hl hne; rw [Finset.mem_filter] at hl; split_ifs with heq
      · exact absurd (Fin.ext (two_pow_add_two_pow_inj hjl hl.2 heq).2.symm) hne
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hjl⟩) hnot
  · intro j _ hne; refine Finset.sum_eq_zero fun l hl ↦ ?_; rw [Finset.mem_filter] at hl
    split_ifs with heq
    · exact absurd (Fin.ext (two_pow_add_two_pow_inj hjl hl.2 heq).1.symm) hne
    · rfl
  · exact fun hnot ↦ absurd (Finset.mem_univ j₀) hnot

private noncomputable def diagScalePiLp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (d : Fin n → 𝕜) :
    PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 1 (fun j ↦ d j * x j)
      map_add' := fun x y ↦ by ext j; simp [mul_add]
      map_smul' := fun c x ↦ by ext j; simp [mul_left_comm] }
    (∑ j : Fin n, ‖d j‖) fun x ↦ by
      rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ‖d j * x j‖ ≤ (∑ k : Fin n, ‖d k‖) * ‖x j‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ ↦ norm_nonneg (d k)) (Finset.mem_univ j))
        (norm_nonneg (x j))

private lemma diagScalePiLp_preservesParallelPairs {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (d : Fin n → 𝕜) : PreservesParallelPairs 𝕜 (diagScalePiLp d) := by
  rw [preservesParallelPairs_def]; intro x y hxy
  rw [PiLp.isParallelPair_one_rclike_iff] at hxy ⊢
  rcases hxy with ⟨μ, hμ, h⟩; refine ⟨μ, hμ, fun j ↦ ?_⟩
  change μ * (star (d j * x j) * (d j * y j)) = ((‖d j * x j‖ * ‖d j * y j‖ : ℝ) : 𝕜)
  calc
    μ * (star (d j * x j) * (d j * y j)) = (star (d j) * d j) * (μ * (star (x j) * y j)) := by
      rw [star_mul]; ring
    _ = ((‖d j‖ ^ 2 : ℝ) : 𝕜) * ((‖x j‖ * ‖y j‖ : ℝ) : 𝕜) := by rw [star_self_eq_norm_sq, h j]
    _ = ((‖d j * x j‖ * ‖d j * y j‖ : ℝ) : 𝕜) := by rw [norm_mul, norm_mul]; push_cast; ring

private lemma diagScalePiLp_single {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (d : Fin n → 𝕜) (j : Fin n) :
    diagScalePiLp d (PiLp.single 1 j (1 : 𝕜)) = PiLp.single 1 j (d j) := by
  ext k; change d k * (PiLp.single 1 j (1 : 𝕜) : PiLp 1 (fun _ : Fin n ↦ 𝕜)) k =
    (PiLp.single 1 j (d j) : PiLp 1 (fun _ : Fin n ↦ 𝕜)) k
  by_cases hk : k = j
  · subst hk; simp
  · rw [PiLp.single_eq_of_ne 1 hk, PiLp.single_eq_of_ne 1 hk, mul_zero]

private lemma star_self_eq_one_of_norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {u : 𝕜} (hu : ‖u‖ = 1) :
    star u * u = 1 := by
  rw [star_self_eq_norm_sq, hu, one_pow, RCLike.ofReal_one]

/-- **Characterization of invertible parallel-pair preservers in `ℒ(ℓ₁^n, ℓ_∞^n)`
(`\label{th-inv}`, algebraic phase form)**: for `n ≥ 2` and bijective
`T : ℓ₁^n →L[𝕜] ℓ_∞^n`, `T` preserves parallel pairs if and only if there exists an invertible
diagonal scaling `d : Fin n → 𝕜` normalizing every entry `t'_{r,j} = T (d j • e_j) r` to norm
`1` such that for every unimodular `u : Fin n → 𝕜` (`∀ j, ‖u j‖ = 1`), some row `i` maximizes
`Re (star (t'_{r,j} u_j) (t'_{r,l} u_l))` simultaneously across all pairs `j < l`. -/
theorem l1Fin_to_lInftyFin_preservesParallelPairs_iff_of_bijective
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hbij : Function.Bijective T) :
    PreservesParallelPairs 𝕜 T ↔
      ∃ d : Fin n → 𝕜, (∀ j, d j ≠ 0) ∧
        (∀ r j : Fin n, ‖T (PiLp.single 1 j (d j)) r‖ = 1) ∧
        ∀ u : Fin n → 𝕜, (∀ j, ‖u j‖ = 1) →
          ∃ i : Fin n, ∀ k j l : Fin n, j < l →
            RCLike.re (star (T (PiLp.single 1 j (d j)) k * u j) *
              (T (PiLp.single 1 l (d l)) k * u l)) ≤
            RCLike.re (star (T (PiLp.single 1 j (d j)) i * u j) *
              (T (PiLp.single 1 l (d l)) i * u l)) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : NeZero n := ⟨by omega⟩
  constructor
  · intro hT
    choose k hk_pos hk_eq using l1Fin_to_lInftyFin_const_col_norm_of_bijective hn hbij hT
    let d : Fin n → 𝕜 := fun j ↦ ((k j)⁻¹ : ℝ)
    have hd_ne : ∀ j, d j ≠ 0 := fun j ↦ RCLike.ofReal_ne_zero.mpr (inv_ne_zero (hk_pos j).ne')
    let T' : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜) :=
      T.comp (diagScalePiLp d)
    have hT'_single : ∀ j : Fin n, T' (PiLp.single 1 j (1 : 𝕜)) = T (PiLp.single 1 j (d j)) :=
      fun j ↦ by
        change T (diagScalePiLp d (PiLp.single 1 j (1 : 𝕜))) = _; rw [diagScalePiLp_single]
    have hnorm1 : ∀ r j : Fin n, ‖T (PiLp.single 1 j (d j)) r‖ = 1 := fun r j ↦ by
      rw [piLp_single_smul 1 j (d j), map_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, hk_eq j r]
      simp [d, abs_of_pos (hk_pos j), (hk_pos j).ne']
    refine ⟨d, hd_ne, hnorm1, fun u hu ↦ ?_⟩
    have hT'_par : PreservesParallelPairs 𝕜 T' := hT.comp (diagScalePiLp_preservesParallelPairs d)
    let t' : Fin n → Fin n → 𝕜 := fun r j ↦ T (PiLp.single 1 j (d j)) r
    let S : Finset ℝ := (Finset.univ : Finset (Fin n × Fin n)).biUnion fun p ↦
      if polyDiff t' u p.1 p.2 = 0 then ∅ else (polyDiff t' u p.1 p.2).roots.toFinset
    let s₀ : ℝ := 1 + ∑ z ∈ S, |z|
    have hs₀_pos : 0 < s₀ := by
      have hnn : 0 ≤ ∑ z ∈ S, |z| := Finset.sum_nonneg fun z _ ↦ abs_nonneg z
      dsimp [s₀]; linarith
    have hs₀_not_mem : s₀ ∉ S := fun hmem ↦ by
      have hle : s₀ ≤ ∑ z ∈ S, |z| := (le_abs_self s₀).trans
        (Finset.single_le_sum (fun z _ ↦ abs_nonneg z) hmem)
      dsimp [s₀] at hle; linarith
    let a : Fin n → ℝ := fun j ↦ s₀ ^ (2 ^ (j : ℕ))
    let x₀ : PiLp 1 (fun _ : Fin n ↦ 𝕜) := WithLp.toLp 1 (fun j ↦ (a j : 𝕜) * u j)
    obtain ⟨i, hi_max⟩ := Finite.exists_max (fun r : Fin n ↦ ‖T' x₀ r‖)
    have hi_norm : ‖T' x₀ i‖ = ‖T' x₀‖ :=
      le_antisymm (PiLp.norm_apply_le _ i) (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le hi_max)
    refine ⟨i, fun k j₀ l₀ hjl ↦ ?_⟩
    let y₀ : PiLp 1 (fun _ : Fin n ↦ 𝕜) :=
      u j₀ • PiLp.single 1 j₀ (1 : 𝕜) + u l₀ • PiLp.single 1 l₀ (1 : 𝕜)
    have hu_tea : ∀ j, star ((a j : 𝕜) * u j) * u j = ((‖(a j : 𝕜) * u j‖ * ‖u j‖ : ℝ) : 𝕜) :=
      fun j ↦ by
        rw [star_mul, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.star_def, mul_right_comm,
          star_self_eq_one_of_norm_eq_one (hu j), one_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_pos (pow_pos hs₀_pos _), hu j, mul_one, mul_one]
    have hxy : IsTEAPair x₀ y₀ := by
      rw [PiLp.isTEAPair_one_rclike_iff]; intro j
      by_cases hj : j = j₀
      · subst hj; simpa [x₀, y₀, hjl.ne] using hu_tea j
      · by_cases hl : j = l₀
        · subst hl; simpa [x₀, y₀, hjl.ne'] using hu_tea j
        · simp [x₀, y₀, hj, hl]
    obtain ⟨r, hrx, hry⟩ := PiLp.isParallelPair_top_rclike_iff.mp
      ((preservesParallelPairs_def 𝕜).mp hT'_par x₀ y₀ hxy.isParallelPair)
    have heval0 : (polyDiff t' u i r).eval s₀ = 0 := by
      have hnorm_ir : ‖T' x₀ i‖ ^ 2 - ‖T' x₀ r‖ ^ 2 = 0 := by rw [hi_norm, hrx, sub_self]
      rw [norm_sq_piLp_to_lInfty_apply T' a u i,
        norm_sq_piLp_to_lInfty_apply T' a u r] at hnorm_ir
      have hdiag : (∑ j : Fin n, a j ^ 2 * ‖T' (PiLp.single 1 j (1 : 𝕜)) i * u j‖ ^ 2) =
          (∑ j : Fin n, a j ^ 2 * ‖T' (PiLp.single 1 j (1 : 𝕜)) r * u j‖ ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hT'_single j, norm_mul, norm_mul, hnorm1 i j, hnorm1 r j]
      rw [hdiag] at hnorm_ir
      have hdiff : (polyDiff t' u i r).eval s₀ =
          (∑ j : Fin n, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), (a j * a l) *
            RCLike.re (star (T' (PiLp.single 1 j (1 : 𝕜)) i * u j) *
              (T' (PiLp.single 1 l (1 : 𝕜)) i * u l))) -
          (∑ j : Fin n, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), (a j * a l) *
            RCLike.re (star (T' (PiLp.single 1 j (1 : 𝕜)) r * u j) *
              (T' (PiLp.single 1 l (1 : 𝕜)) r * u l))) := by
        rw [polyDiff_eval, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hT'_single j, hT'_single l]; dsimp only [a, t']; ring
      linarith [hdiff]
    have hpoly0 : polyDiff t' u i r = 0 := by_contra fun hne ↦
      hs₀_not_mem (Finset.mem_biUnion.mpr ⟨(i, r), Finset.mem_univ _,
        by simp [hne, (Polynomial.mem_roots hne).mpr heval0]⟩)
    have hce : RCLike.re (star (t' i j₀ * u j₀) * (t' i l₀ * u l₀)) =
        RCLike.re (star (t' r j₀ * u j₀) * (t' r l₀ * u l₀)) := by
      have hcoeff0 : (polyDiff t' u i r).coeff (2 ^ (j₀ : ℕ) + 2 ^ (l₀ : ℕ)) = 0 := by
        rw [hpoly0, Polynomial.coeff_zero]
      rwa [polyDiff_coeff_eq t' u i r hjl, sub_eq_zero] at hcoeff0
    let b : Fin n → ℝ := fun j ↦ if j = j₀ ∨ j = l₀ then 1 else 0
    have hy₀_eq : y₀ = WithLp.toLp 1 (fun j ↦ (b j : 𝕜) * u j) := by
      ext j; by_cases hj : j = j₀
      · subst hj; simp [y₀, b, hjl.ne]
      · by_cases hl : j = l₀
        · subst hl; simp [y₀, b, hjl.ne']
        · simp [y₀, b, hj, hl]
    have hy_norm : ∀ m : Fin n,
        ‖T' y₀ m‖ ^ 2 = 2 + 2 * RCLike.re (star (t' m j₀ * u j₀) * (t' m l₀ * u l₀)) := fun m ↦ by
      rw [hy₀_eq, norm_sq_piLp_to_lInfty_apply T' b u m]
      have hterm : ∀ j : Fin n, b j ^ 2 * ‖T' (PiLp.single 1 j (1 : 𝕜)) m * u j‖ ^ 2 =
          if j = j₀ ∨ j = l₀ then 1 else 0 := fun j ↦ by
        rw [hT'_single j, norm_mul, hnorm1 m j, hu j, mul_one, one_pow, mul_one]
        dsimp [b]; split_ifs <;> norm_num
      have hdiag : (∑ j : Fin n, b j ^ 2 * ‖T' (PiLp.single 1 j (1 : 𝕜)) m * u j‖ ^ 2) = 2 := by
        simp_rw [hterm, Finset.sum_boole, Finset.filter_or]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
          hjl.ne (h1.symm.trans h2))]
        simp [Finset.filter_eq']
      have hcross : (∑ j : Fin n, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l),
          (b j * b l) * RCLike.re (star (T' (PiLp.single 1 j (1 : 𝕜)) m * u j) *
            (T' (PiLp.single 1 l (1 : 𝕜)) m * u l))) =
          RCLike.re (star (t' m j₀ * u j₀) * (t' m l₀ * u l₀)) := by
        rw [Finset.sum_eq_single j₀ _ fun h ↦ absurd (Finset.mem_univ j₀) h]
        · rw [Finset.sum_eq_single l₀ _ fun h ↦
            absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hjl⟩) h]
          · rw [hT'_single j₀, hT'_single l₀]; simp [b, t']
          · intro l hl hne; simp [b, hne, (Finset.mem_filter.mp hl).2.ne']
        · intro j _ hne; refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hlt := (Finset.mem_filter.mp hl).2
          by_cases hjl0 : j = l₀
          · subst hjl0; simp [b, (hjl.trans hlt).ne', hlt.ne']
          · simp [b, hne, hjl0]
      rw [hdiag, hcross]
    have hsq_kr : ‖T' y₀ k‖ ^ 2 ≤ ‖T' y₀ r‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by rw [hry]; exact PiLp.norm_apply_le _ k) 2
    rw [hy_norm k, hy_norm r] at hsq_kr
    dsimp only [t'] at hce hsq_kr ⊢; linarith
  · rintro ⟨d, hd_ne, hnorm1, hmax⟩
    let D := diagScalePiLp d; let Dinv := diagScalePiLp (fun j ↦ (d j)⁻¹)
    let T' : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜) := T.comp D
    have hcomp_eq : ∀ x, T x = T' (Dinv x) := fun x ↦ by
      change T x = T (D (Dinv x)); congr 1; ext j
      change x j = d j * ((d j)⁻¹ * x j); rw [← mul_assoc, mul_inv_cancel₀ (hd_ne j), one_mul]
    have hT'_single :
        ∀ r j : Fin n, T' (PiLp.single 1 j (1 : 𝕜)) r = T (PiLp.single 1 j (d j)) r :=
      fun r j ↦ by
        change T (diagScalePiLp d (PiLp.single 1 j (1 : 𝕜))) r = _; rw [diagScalePiLp_single]
    have hT'_suff : PreservesParallelPairs 𝕜 T' := by
      refine l1Fin_to_lInftyFin_preservesParallelPairs_of_re T' fun u hu ↦ ?_
      obtain ⟨i, hi⟩ := hmax u hu
      refine ⟨i, fun j ↦ ?_, fun k j l hjl ↦ ?_⟩
      · have hnorm_col : ∀ r : Fin n, ‖T' (PiLp.single 1 j (1 : 𝕜)) r‖ = 1 := fun r ↦ by
          rw [hT'_single r j, hnorm1 r j]
        exact le_antisymm (PiLp.norm_apply_le _ i)
          (by rw [hnorm_col i, PiLp.norm_eq_ciSup]; exact ciSup_le fun r ↦ (hnorm_col r).le)
      · rw [hT'_single k j, hT'_single k l, hT'_single i j, hT'_single i l]; exact hi k j l hjl
    rw [preservesParallelPairs_def]; intro x y hxy; rw [hcomp_eq x, hcomp_eq y]
    exact (preservesParallelPairs_def 𝕜).mp hT'_suff _ _
      ((preservesParallelPairs_def 𝕜).mp (diagScalePiLp_preservesParallelPairs _) x y hxy)

private lemma cos_eq_re_of_rclikePhase_col {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    {d : Fin n → 𝕜} {ξ : Fin n → Fin n → ℝ} {Θ : Fin n → ℝ} {u : Fin n → 𝕜}
    (hnorm1 : ∀ r j : Fin n, ‖T (PiLp.single 1 j (d j)) r‖ = 1)
    (hξ : ∀ r j : Fin n, T (PiLp.single 1 j (d j)) r = rclikePhase 𝕜 (ξ r j))
    (hu : ∀ j, ‖u j‖ = 1) (hΘ : ∀ j, u j = rclikePhase 𝕜 (Θ j)) (m j l : Fin n) :
    RCLike.re (star (T (PiLp.single 1 j (d j)) m * u j) *
      (T (PiLp.single 1 l (d l)) m * u l)) = Real.cos (Θ j - Θ l + ξ m j - ξ m l) := by
  have hp : ∀ r s, T (PiLp.single 1 s (d s)) r =
      (‖T (PiLp.single 1 s (d s)) r‖ : 𝕜) * rclikePhase 𝕜 (ξ r s) := fun r s ↦ by
    rw [hnorm1 r s, hξ r s]; simp
  rw [hΘ j, hΘ l, rclike_re_star_mul_rclikePhase (hp m j) (hp m l)
    (by rw [← hΘ j]; exact hu j) (by rw [← hΘ l]; exact hu l), hnorm1 m j, hnorm1 m l,
    one_mul, one_mul]; ring_nf

/-- **Characterization of invertible parallel-pair preservers in `ℒ(ℓ₁^n, ℓ_∞^n)`
(`\label{th-inv}`, trigonometric `Real.cos` form)**: equivalent to
`l1Fin_to_lInftyFin_preservesParallelPairs_iff_of_bijective` via `rclikePhase 𝕜`. -/
theorem l1Fin_to_lInftyFin_preservesParallelPairs_iff_cos_of_bijective
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ 𝕜)}
    (hbij : Function.Bijective T) :
    PreservesParallelPairs 𝕜 T ↔
      ∃ (d : Fin n → 𝕜) (ξ : Fin n → Fin n → ℝ), (∀ j, d j ≠ 0) ∧
        (∀ r j : Fin n, ((RCLike.I : 𝕜) = 0 → ξ r j = 0 ∨ ξ r j = Real.pi) ∧
          T (PiLp.single 1 j (d j)) r = rclikePhase 𝕜 (ξ r j)) ∧
        ∀ Θ : Fin n → ℝ,
          ((RCLike.I : 𝕜) = 0 → ∀ j, Θ j = 0 ∨ Θ j = Real.pi) →
          ((RCLike.I : 𝕜) ≠ 0 → ∀ j, Θ j ∈ Set.Ico 0 (2 * Real.pi)) →
          ∃ i : Fin n, ∀ k j l : Fin n, j < l →
            Real.cos (Θ j - Θ l + ξ k j - ξ k l) ≤ Real.cos (Θ j - Θ l + ξ i j - ξ i l) := by
  rw [l1Fin_to_lInftyFin_preservesParallelPairs_iff_of_bijective hn hbij]
  constructor
  · rintro ⟨d, hd_ne, hnorm1, hmax⟩
    choose ξ hξ_real _ hξ_eq using fun r j ↦ exists_rclikePhase_of_norm_eq_one (hnorm1 r j)
    refine ⟨d, ξ, hd_ne, fun r j ↦ ⟨hξ_real r j, hξ_eq r j⟩, fun Θ hΘ_r _ ↦ ?_⟩
    have hu : ∀ j, ‖rclikePhase 𝕜 (Θ j)‖ = 1 := fun j ↦ norm_rclikePhase (fun hI ↦ hΘ_r hI j)
    obtain ⟨i, hi⟩ := hmax (fun j ↦ rclikePhase 𝕜 (Θ j)) hu; refine ⟨i, fun k j l hjl ↦ ?_⟩
    have h := hi k j l hjl
    rwa [cos_eq_re_of_rclikePhase_col hnorm1 hξ_eq hu (fun _ ↦ rfl) k j l,
      cos_eq_re_of_rclikePhase_col hnorm1 hξ_eq hu (fun _ ↦ rfl) i j l] at h
  · rintro ⟨d, ξ, hd_ne, hξ, hcos⟩
    have hnorm1 : ∀ r j : Fin n, ‖T (PiLp.single 1 j (d j)) r‖ = 1 := fun r j ↦ by
      rw [(hξ r j).2]; exact norm_rclikePhase (hξ r j).1
    refine ⟨d, hd_ne, hnorm1, fun u hu ↦ ?_⟩
    choose Θ hΘ_r hΘ_c hΘ_eq using fun j ↦ exists_rclikePhase_of_norm_eq_one (hu j)
    obtain ⟨i, hi⟩ := hcos Θ (fun hI j ↦ hΘ_r j hI) (fun hI j ↦ hΘ_c j hI)
    refine ⟨i, fun k j l hjl ↦ ?_⟩
    rw [cos_eq_re_of_rclikePhase_col hnorm1 (fun r j ↦ (hξ r j).2) hu hΘ_eq k j l,
      cos_eq_re_of_rclikePhase_col hnorm1 (fun r j ↦ (hξ r j).2) hu hΘ_eq i j l]
    exact hi k j l hjl

/-- **Characterization of parallel-pair preservers in `ℒ(ℓ₁², ℓ_∞²)`** (unlabelled `2 × 2`
corollary): a bounded linear map `T : ℓ₁² →L[𝕜] ℓ_∞²` preserves parallel pairs if and only if
either `rank T ≤ 1` or `T` is bijective and both columns of `T` have constant entry norms. -/
theorem l1Two_to_lInftyTwo_preservesParallelPairs_iff
    {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)) :
    PreservesParallelPairs 𝕜 T ↔
      T.toLinearMap.rank ≤ 1 ∨
        (Function.Bijective T ∧
          ‖T (PiLp.single 1 0 (1 : 𝕜)) 0‖ = ‖T (PiLp.single 1 0 (1 : 𝕜)) 1‖ ∧
          ‖T (PiLp.single 1 1 (1 : 𝕜)) 0‖ = ‖T (PiLp.single 1 1 (1 : 𝕜)) 1‖) := by
  have hfin1 : Module.finrank 𝕜 (PiLp 1 (fun _ : Fin 2 ↦ 𝕜)) = 2 := by
    rw [(WithLp.linearEquiv 1 𝕜 (Fin 2 → 𝕜)).finrank_eq, Module.finrank_fin_fun]
  have hfin2 : Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)) = 2 := by
    rw [(WithLp.linearEquiv ∞ 𝕜 (Fin 2 → 𝕜)).finrank_eq, Module.finrank_fin_fun]
  constructor
  · intro hT; by_cases hrank : T.toLinearMap.rank ≤ 1
    · exact Or.inl hrank
    · right
      have hinj : Function.Injective T.toLinearMap := by
        rw [← LinearMap.ker_eq_bot]; by_contra hker
        let : Nontrivial (LinearMap.ker T.toLinearMap) := Submodule.nontrivial_iff_ne_bot.mpr hker
        have hrn := T.toLinearMap.finrank_range_add_finrank_ker; rw [hfin1] at hrn
        have hfin_ran : Module.finrank 𝕜 (LinearMap.range T.toLinearMap) ≤ 1 := by
          have := Module.finrank_pos (R := 𝕜) (M := LinearMap.ker T.toLinearMap); omega
        exact hrank (by rw [LinearMap.rank, ← Module.finrank_eq_rank]; exact_mod_cast hfin_ran)
      have hbij : Function.Bijective T := ⟨hinj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (hfin1.trans hfin2.symm)).mp hinj⟩
      have hcols := l1Fin_to_lInftyFin_const_col_norm_of_bijective (le_refl 2) hbij hT
      obtain ⟨k0, _, hk0⟩ := hcols 0; obtain ⟨k1, _, hk1⟩ := hcols 1
      exact ⟨hbij, (hk0 0).trans (hk0 1).symm, (hk1 0).trans (hk1 1).symm⟩
  · rintro (hrank | ⟨hbij, hc0, hc1⟩)
    · exact preservesParallelPairs_of_rank_le_one hrank
    · rw [l1Fin_to_lInftyFin_preservesParallelPairs_iff_of_bijective (le_refl 2) hbij]
      have hcol_eq : ∀ j : Fin 2,
          ‖T (PiLp.single 1 j (1 : 𝕜)) 0‖ = ‖T (PiLp.single 1 j (1 : 𝕜)) 1‖ := fun j ↦ by
        fin_cases j <;> assumption
      have hcol_pos : ∀ j : Fin 2, 0 < ‖T (PiLp.single 1 j (1 : 𝕜)) 0‖ := fun j ↦
        norm_pos_iff.mpr fun h0 ↦ by
          have hcol : T (PiLp.single 1 j (1 : 𝕜)) = 0 := by
            ext r; fin_cases r
            · exact h0
            · change T (PiLp.single 1 j (1 : 𝕜)) 1 = 0
              rw [← norm_eq_zero, ← hcol_eq j, norm_eq_zero]; exact h0
          simpa using congrArg (fun f : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) ↦ f j)
            (hbij.injective (hcol.trans (map_zero T).symm))
      let d : Fin 2 → 𝕜 := ![((‖T (PiLp.single 1 0 (1 : 𝕜)) 0‖⁻¹ : ℝ) : 𝕜),
        ((‖T (PiLp.single 1 1 (1 : 𝕜)) 0‖⁻¹ : ℝ) : 𝕜)]
      have hd_ne : ∀ j : Fin 2, d j ≠ 0 := fun j ↦ by
        fin_cases j <;> exact RCLike.ofReal_ne_zero.mpr (inv_ne_zero (hcol_pos _).ne')
      have hnorm1 : ∀ r j : Fin 2, ‖T (PiLp.single 1 j (d j)) r‖ = 1 := fun r j ↦ by
        rw [piLp_single_smul 1 j (d j), map_smul, PiLp.smul_apply, smul_eq_mul, norm_mul]
        have h0 := (hcol_pos 0).ne'; have h1 := (hcol_pos 1).ne'
        fin_cases j <;> fin_cases r <;> simp [d, ← hcol_eq 0, ← hcol_eq 1, h0, h1]
      refine ⟨d, hd_ne, hnorm1, fun u _ ↦ ?_⟩
      let c : Fin 2 → ℝ := fun r ↦ RCLike.re (star (T (PiLp.single 1 0 (d 0)) r * u 0) *
        (T (PiLp.single 1 1 (d 1)) r * u 1))
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ k : Fin 2, c k ≤ c i := by
        rcases le_total (c 1) (c 0) with h | h
        · exact ⟨0, fun k ↦ by fin_cases k <;> [exact le_rfl; exact h]⟩
        · exact ⟨1, fun k ↦ by fin_cases k <;> [exact h; exact le_rfl]⟩
      exact ⟨i, fun k j l _ ↦ by
        obtain ⟨rfl, rfl⟩ : j = 0 ∧ l = 1 := ⟨by omega, by omega⟩; exact hi k⟩

end InvertibleL1ToLInfty

end Papers.arxiv_2606_03281
