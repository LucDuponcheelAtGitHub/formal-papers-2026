module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_24675.MidpointAndMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2609_24675.LLRAsymptotics
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Single-Block Characteristic-Function Sub-Gaussian Decay and Uniform Contraction

This module formalizes the single-block characteristic-function estimates under the geometric
midpoint distribution `H_m` (`midpointBlockPMF`) from Appendices C.1 and D.1 of Zhang, Zhou, and
Li (`arXiv:2609.24675v2`), proved under standard Lean axioms:

* **Appendix C.1**: Via symmetrization of independent copies `(X_m, X_m')` of
  `X_m = √m * llrBlock C m hm` and the variance and centered third-moment bounds from Appendix G
  (`LLRAsymptotics`), the characteristic function of `X_m` satisfies the quadratic sub-Gaussian
  upper bound `‖E_{H_m}[e^{iu X_m}]‖ ≤ exp(-(χ₂(Q₁ ‖ Q₀) / 8) u^2)` on `|u| ≤ u₀` for `m ≥ m₀`,
  together with the rescaled bound on `|t| ≤ u₀ √m`.
* **Appendix D.1**: Following Steps 1–3 of Appendix D, replacing `X_m` by `Y_m = √m * B_m` under
  `H_m` incurs `O(m^{-1/2})` error in `L¹(H_m)` (combining `|log(1 + x) - x| ≤ x^2` on
  `|x| ≤ 1/2` with the `O(log m)` bound on `supp(H_m)` and Hoeffding tail on `{|B_m| > 1/2}`),
  replacing `H_m` by `Q₀^{⊗ m}` incurs `O(m^{-1/2})` total-variation error, and factoring
  `E_{Q₀^{⊗ m}}[e^{iu Y_m}] = φ_A(u / √m)^m` with quadratic contraction of `φ_A` yields uniform
  contraction `‖E_{H_m}[e^{it C_m}]‖ ≤ η < 1` on `u₀ √m ≤ |t| ≤ √(k m log m)`.

## Main declarations

* `scaledLLRBlock`, `scaledBlockRatioMean`, `singleLetterCharFun`: normalized block variables
  `X_m`, `Y_m`, and single-letter characteristic function `φ_A`.
* `charFun_llrSum_eq_pow`: factorization of the `l`-block midpoint characteristic function into
  the `l`-th power of the one-block midpoint characteristic function.
* `norm_charFun_llrBlock_le_quadratic`, `norm_charFun_llrBlock_le_of_abs_le`: Appendix C.1
  sub-Gaussian bound in `u` and rescaled `t`.
* `midpoint_abs_scaledLLRBlock_sub_scaledBlockRatioMean_le`,
  `norm_charFun_scaledLLRBlock_sub_scaledBlockRatioMean_le`,
  `sum_abs_midpointBlockPMF_sub_constProdPMF_le`,
  `norm_charFun_scaledBlockRatioMean_midpoint_sub_constProd_le`,
  `charFun_scaledBlockRatioMean_constProdPMF`,
  `norm_singleLetterCharFun_le_quadratic`,
  `norm_charFun_scaledLLRBlock_contraction`,
  `norm_charFun_llrBlock_contraction`: Appendix D.1 Steps 1–3 and uniform contraction.

## Source correspondence

`latex_0920.tex` (`arXiv:2609.24675v2`):
* Appendix C.1: `norm_charFun_llrBlock_le_quadratic` and
  `norm_charFun_llrBlock_le_of_abs_le`.
* Appendix D.1: Steps 1–3 and
  `norm_charFun_llrBlock_contraction`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2609_24675

/-! ### Normalized block variables, single-letter characteristic function, and factorization -/

section DefinitionsAndFactorization

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- Normalized one-block log-likelihood ratio `X_m(z) = √m * llrBlock C m hm z`. -/
noncomputable def scaledLLRBlock (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m)
    (z : Fin m → Z) : ℝ :=
  Real.sqrt (m : ℝ) * llrBlock C m hm z

/-- Unapplied definitional equality for `scaledLLRBlock`. -/
theorem scaledLLRBlock_def (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) :
    scaledLLRBlock C m hm = fun z ↦ Real.sqrt (m : ℝ) * llrBlock C m hm z := by rfl

/-- Pointwise evaluation of `scaledLLRBlock`. -/
@[simp, grind =]
theorem scaledLLRBlock_apply (C : BinaryCovertDMC Y Z) (m : ℕ) (hm : 0 < m) (z : Fin m → Z) :
    scaledLLRBlock C m hm z = Real.sqrt (m : ℝ) * llrBlock C m hm z := by rfl

/-- Normalized centered likelihood-ratio block sum `Y_m(z) = √m * blockRatioMean C m z`. -/
noncomputable def scaledBlockRatioMean (C : BinaryCovertDMC Y Z) (m : ℕ) (z : Fin m → Z) : ℝ :=
  Real.sqrt (m : ℝ) * blockRatioMean C m z

/-- Unapplied definitional equality for `scaledBlockRatioMean`. -/
theorem scaledBlockRatioMean_def (C : BinaryCovertDMC Y Z) (m : ℕ) :
    scaledBlockRatioMean C m = fun z ↦ Real.sqrt (m : ℝ) * blockRatioMean C m z := by rfl

/-- Pointwise evaluation of `scaledBlockRatioMean`. -/
@[simp, grind =]
theorem scaledBlockRatioMean_apply (C : BinaryCovertDMC Y Z) (m : ℕ) (z : Fin m → Z) :
    scaledBlockRatioMean C m z = Real.sqrt (m : ℝ) * blockRatioMean C m z := by rfl

/-- Single-letter characteristic function `φ_A(s) = E_{Q₀}[e^{i s A(Z)}]`. -/
noncomputable def singleLetterCharFun (C : BinaryCovertDMC Y Z) (s : ℝ) : ℂ :=
  ∑ w : Z, ((C.Q₀ w).toReal : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (singleLetterA C w : ℂ))

/-- Unapplied definitional equality for `singleLetterCharFun`. -/
theorem singleLetterCharFun_def (C : BinaryCovertDMC Y Z) :
    singleLetterCharFun C = fun s : ℝ ↦ ∑ w : Z,
      ((C.Q₀ w).toReal : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (singleLetterA C w : ℂ)) := by
  rfl

/-- Pointwise evaluation of `singleLetterCharFun`. -/
@[simp, grind =]
theorem singleLetterCharFun_apply (C : BinaryCovertDMC Y Z) (s : ℝ) :
    singleLetterCharFun C s = ∑ w : Z,
      ((C.Q₀ w).toReal : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (singleLetterA C w : ℂ)) := by
  rfl

/-- Factorization of the `l`-block midpoint characteristic function into the `l`-th power of the
one-block midpoint characteristic function. -/
theorem charFun_llrSum_eq_pow (C : BinaryCovertDMC Y Z) (m l : ℕ) (hm : 0 < m) (t : ℝ) :
    (∑ z : Fin l → Fin m → Z,
        ((constProdPMF (midpointBlockPMF C m hm) l z).toReal : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (llrSum C m l hm z : ℂ))) =
      (∑ z : Fin m → Z,
        ((midpointBlockPMF C m hm z).toReal : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (llrBlock C m hm z : ℂ))) ^ l := by
  have hterm : ∀ z : Fin l → Fin m → Z,
      ((constProdPMF (midpointBlockPMF C m hm) l z).toReal : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (llrSum C m l hm z : ℂ)) =
        ∏ i : Fin l, ((midpointBlockPMF C m hm (z i)).toReal : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (llrBlock C m hm (z i) : ℂ)) := fun z ↦ by
    rw [constProdPMF_def, toReal_prodPMF_apply, Complex.ofReal_prod, llrSum_def]
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (_ : Fin l) (w : Fin m → Z) ↦
    ((midpointBlockPMF C m hm w).toReal : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (llrBlock C m hm w : ℂ)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end DefinitionsAndFactorization

/-! ### Elementary analytic inequalities and general PMF symmetrization -/

section AnalyticAndSymmetrization

private lemma one_sub_cos_le_half_sq (y : ℝ) : 1 - Real.cos y ≤ y ^ 2 / 2 := by
  have haux : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 := fun t ht ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - (1 - Real.cos u))
        (x - Real.sin x) x := fun x ↦
      (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_cos x).const_sub 1)).congr_deriv
        (by ring)
    have hmono : MonotoneOn (fun u : ℝ ↦ u ^ 2 / 2 - (1 - Real.cos u)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          rw [interior_Ici, mem_Ioi] at hx
          rw [(hd x).deriv]
          linarith [Real.sin_le hx.le]
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.cos_zero, sub_self] at h0
    linarith
  have h := haux |y| (abs_nonneg y)
  rwa [Real.cos_abs, sq_abs] at h

private lemma one_sub_cos_ge_sq_sub_abs_cube (y : ℝ) :
    y ^ 2 / 2 - |y| ^ 3 / 6 ≤ 1 - Real.cos y := by
  have haux : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 - t ^ 3 / 6 ≤ 1 - Real.cos t := fun t ht ↦ by
    have hd2 : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ Real.cos u - 1 + u) (1 - Real.sin x) x :=
      fun x ↦ (((hasDerivAt_cos x).sub_const 1).add (hasDerivAt_id' x)).congr_deriv (by ring)
    have hg2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - 1 + x := fun x hx ↦ by
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ ↦ (hd2 u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hd2 u).differentiableAt.differentiableWithinAt) fun u _ ↦ by
          rw [(hd2 u).deriv]; linarith [Real.sin_le_one u]
      simpa using hm (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
    have hd1 : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ Real.sin u - u + u ^ 2 / 2)
        (Real.cos x - 1 + x) x := fun x ↦
      (((hasDerivAt_sin x).sub (hasDerivAt_id' x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    have hg1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - x + x ^ 2 / 2 := fun x hx ↦ by
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ ↦ (hd1 u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hd1 u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          rw [interior_Ici, mem_Ioi] at hu; rw [(hd1 u).deriv]; exact hg2 u hu.le
      simpa using hm (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
    have hd0 : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u - (u ^ 2 / 2 - u ^ 3 / 6))
        (Real.sin x - x + x ^ 2 / 2) x := fun x ↦
      (((hasDerivAt_cos x).const_sub 1).sub
        (((hasDerivAt_pow 2 x).div_const 2).sub
          ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)
    have hm0 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd0 u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd0 u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        rw [interior_Ici, mem_Ioi] at hu; rw [(hd0 u).deriv]; exact hg1 u hu.le
    have h0 := hm0 (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h0
    linarith
  have h := haux |y| (abs_nonneg y)
  rwa [Real.cos_abs, sq_abs] at h

private lemma norm_exp_I_mul_ofReal_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hsq :
      ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ^ 2 ≤
        |a - b| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show Complex.I * (a : ℂ) = (a : ℂ) * Complex.I by
      ring, show Complex.I * (b : ℂ) = (b : ℂ) * Complex.I by ring]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, sq_abs]
    have htrig : (Real.cos a - Real.cos b) * (Real.cos a - Real.cos b) +
        (Real.sin a - Real.sin b) * (Real.sin a - Real.sin b) =
        2 * (1 - Real.cos (a - b)) := by
      rw [Real.cos_sub]
      nlinarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]
    rw [htrig]
    linarith [one_sub_cos_le_half_sq (a - b)]
  exact le_of_sq_le_sq hsq (abs_nonneg _)

private lemma abs_log_one_add_sub_self_le_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hupper : Real.log (1 + x) - x ≤ x ^ 2 := by
    have hle : Real.log (1 + x) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
    nlinarith [sq_nonneg x]
  have hd : ∀ t : ℝ, -(1 / 2 : ℝ) ≤ t →
      HasDerivAt (fun u : ℝ ↦ Real.log (1 + u) - u + u ^ 2)
        (t * (1 + 2 * t) / (1 + t)) t := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < 1 + t := by linarith
    refine ((((hasDerivAt_id' t).const_add 1).log ht_pos.ne').sub (hasDerivAt_id' t) |>.add
      (hasDerivAt_pow 2 t)).congr_deriv ?_
    field_simp [ht_pos.ne']
    ring
  have hlower : 0 ≤ Real.log (1 + x) - x + x ^ 2 := by
    rcases le_total x 0 with hx0 | hx0
    · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0)
        (fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc, mem_Ioo] at ht
          rw [(hd t ht.1.le).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg ht.2.le (by linarith [ht.1])) (by linarith [ht.1])
      simpa using hanti ⟨hx_lo, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
    · have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht ↦ (hd t (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t
          (by linarith [mem_Ici.mp (interior_subset ht)])).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Ici, mem_Ioi] at ht
          rw [(hd t (by linarith)).deriv]
          exact div_nonneg (mul_nonneg ht.le (by linarith)) (by linarith)
      simpa using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx0 hx0
  exact abs_le.mpr ⟨by linarith, hupper⟩

private lemma one_sub_sq_norm_sum_pmf_cexp {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    (s : ℝ) :
    1 - ‖∑ x : α, ((p x).toReal : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (f x : ℂ))‖ ^ 2 =
      ∑ x : α, ∑ y : α,
        (p x).toReal * (p y).toReal * (1 - Real.cos (s * (f x - f y))) := by
  set φ : ℂ := ∑ x : α, ((p x).toReal : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (f x : ℂ))
  have hre : φ.re = ∑ x : α, (p x).toReal * Real.cos (s * f x) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show Complex.I * (s : ℂ) * (f x : ℂ) = ((s * f x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : φ.im = ∑ x : α, (p x).toReal * Real.sin (s * f x) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show Complex.I * (s : ℂ) * (f x : ℂ) = ((s * f x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hnorm_sq : ‖φ‖ ^ 2 =
      ∑ x : α, ∑ y : α, (p x).toReal * (p y).toReal * Real.cos (s * (f x - f y)) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show s * (f x - f y) = s * f x - s * f y by ring, Real.cos_sub]
    ring
  have hone : (1 : ℝ) = ∑ x : α, ∑ y : α, (p x).toReal * (p y).toReal := by
    rw [← Finset.sum_mul_sum, p.sum_toReal_eq_one, mul_one]
  rw [hnorm_sq]
  conv_lhs => rw [hone]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

private lemma one_sub_sq_norm_sum_pmf_cexp_ge {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    (s : ℝ) :
    let μ := ∑ w : α, (p w).toReal * f w
    s ^ 2 * (∑ x : α, (p x).toReal * (f x - μ) ^ 2) -
        (4 / 3 : ℝ) * |s| ^ 3 * (∑ x : α, (p x).toReal * |f x - μ| ^ 3) ≤
      1 - ‖∑ x : α, ((p x).toReal : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (f x : ℂ))‖ ^ 2 := by
  intro μ
  rw [one_sub_sq_norm_sum_pmf_cexp p f s]
  have hstep1 :
      ∑ x : α, ∑ y : α, (p x).toReal * (p y).toReal *
          ((s * (f x - f y)) ^ 2 / 2 - |s * (f x - f y)| ^ 3 / 6) ≤
        ∑ x : α, ∑ y : α,
          (p x).toReal * (p y).toReal * (1 - Real.cos (s * (f x - f y))) :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (one_sub_cos_ge_sq_sub_abs_cube (s * (f x - f y)))
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hmean_sub : ∑ x : α, (p x).toReal * (f x - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    dsimp only [μ]
    ring
  have hvar_symm :
      ∑ x : α, ∑ y : α, (p x).toReal * (p y).toReal * (f x - f y) ^ 2 =
        2 * ∑ x : α, (p x).toReal * (f x - μ) ^ 2 := by
    have hpt : ∀ x y : α, (p x).toReal * (p y).toReal * (f x - f y) ^ 2 =
        ((p x).toReal * (f x - μ) ^ 2) * (p y).toReal -
          (2 * ((p x).toReal * (f x - μ))) * ((p y).toReal * (f y - μ)) +
          (p x).toReal * ((p y).toReal * (f y - μ) ^ 2) := fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, p.sum_toReal_eq_one, hmean_sub, mul_one, mul_zero]
    ring
  have hcube_symm :
      ∑ x : α, ∑ y : α, (p x).toReal * (p y).toReal * |f x - f y| ^ 3 ≤
        8 * ∑ x : α, (p x).toReal * |f x - μ| ^ 3 := by
    have htri3 : ∀ a b : ℝ, |a - b| ^ 3 ≤ 4 * |a| ^ 3 + 4 * |b| ^ 3 := fun a b ↦
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sub a b) 3).trans
        (by nlinarith [abs_nonneg a, abs_nonneg b, sq_nonneg (|a| - |b|)])
    refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left
        (by simpa [sub_sub_sub_cancel_right] using htri3 (f x - μ) (f y - μ))
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans_eq ?_
    have hpt : ∀ x y : α,
        (p x).toReal * (p y).toReal * (4 * |f x - μ| ^ 3 + 4 * |f y - μ| ^ 3) =
          4 * (((p x).toReal * |f x - μ| ^ 3) * (p y).toReal) +
            4 * ((p x).toReal * ((p y).toReal * |f y - μ| ^ 3)) := fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      p.sum_toReal_eq_one, mul_one]
    ring
  have hexpand :
      ∑ x : α, ∑ y : α, (p x).toReal * (p y).toReal *
          ((s * (f x - f y)) ^ 2 / 2 - |s * (f x - f y)| ^ 3 / 6) =
        (s ^ 2 / 2) * (∑ x : α, ∑ y : α, (p x).toReal * (p y).toReal * (f x - f y) ^ 2) -
          (|s| ^ 3 / 6) *
            (∑ x : α, ∑ y : α, (p x).toReal * (p y).toReal * |f x - f y| ^ 3) := by
    have hpt : ∀ x y : α,
        (p x).toReal * (p y).toReal *
            ((s * (f x - f y)) ^ 2 / 2 - |s * (f x - f y)| ^ 3 / 6) =
          (s ^ 2 / 2) * ((p x).toReal * (p y).toReal * (f x - f y) ^ 2) -
            (|s| ^ 3 / 6) * ((p x).toReal * (p y).toReal * |f x - f y| ^ 3) := fun x y ↦ by
      rw [abs_mul]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hvar_symm] at hstep1
  have hcube_mul := mul_le_mul_of_nonneg_left hcube_symm (by positivity : 0 ≤ |s| ^ 3 / 6)
  linarith

private lemma norm_le_exp_of_one_sub_sq_ge {z : ℂ} {c : ℝ} (hc : c ≤ 1 - ‖z‖ ^ 2) :
    ‖z‖ ≤ Real.exp (-(c / 2)) := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  calc
    ‖z‖ ^ 2 ≤ 1 - c := by linarith
    _ ≤ Real.exp (-c) := Real.one_sub_le_exp_neg c
    _ = (Real.exp (-(c / 2))) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring

end AnalyticAndSymmetrization

/-! ### Appendix C.1: Quadratic sub-Gaussian decay of the block characteristic function -/

section AppendixC1

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

private lemma sum_midpointBlockPMF_cexp_rescale (C : BinaryCovertDMC Y Z)
    {m : ℕ} (hm : 0 < m) (t : ℝ) :
    (∑ z : Fin m → Z, ((midpointBlockPMF C m hm z).toReal : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (llrBlock C m hm z : ℂ))) =
      ∑ z : Fin m → Z, ((midpointBlockPMF C m hm z).toReal : ℂ) *
        Complex.exp (Complex.I * ((t / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (m : ℝ) * llrBlock C m hm z : ℝ) : ℂ)) := by
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 2
  have hreal : t * llrBlock C m hm z =
      (t / Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) * llrBlock C m hm z) := by
    field_simp [hsqrt_ne]
  calc
    Complex.I * (t : ℂ) * (llrBlock C m hm z : ℂ)
        = Complex.I * ((t * llrBlock C m hm z : ℝ) : ℂ) := by push_cast; ring
    _ = Complex.I * (((t / Real.sqrt (m : ℝ)) *
          (Real.sqrt (m : ℝ) * llrBlock C m hm z) : ℝ) : ℂ) := by rw [hreal]
    _ = _ := by push_cast; ring

/-- **Appendix C.1 (Sub-Gaussian decay of the scaled block LLR characteristic function)**:
there exist `u₀ > 0` and `m₀ ≥ 2` depending only on `C` such that for all `m ≥ m₀` and `|u| ≤ u₀`,
`‖E_{H_m}[exp(i u √m C_m)]‖ ≤ exp(-(χ₂(Q₁ ‖ Q₀) / 8) * u^2)`. -/
theorem norm_charFun_llrBlock_le_quadratic (C : BinaryCovertDMC Y Z) :
    ∃ (u₀ : ℝ) (m₀ : ℕ), 0 < u₀ ∧ 2 ≤ m₀ ∧
      ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ u : ℝ, |u| ≤ u₀ →
        ‖∑ z : Fin m → Z,
            ((midpointBlockPMF C m hm z).toReal : ℂ) *
              Complex.exp
                (Complex.I * (u : ℂ) * ((Real.sqrt (m : ℝ) * llrBlock C m hm z : ℝ) : ℂ))‖ ≤
          Real.exp (-(C.chiSqWarden / 8) * u ^ 2) := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  obtain ⟨K₂, _, hK₂⟩ := midpoint_llrBlock_variance_approx C
  obtain ⟨K₃, _, hK₃⟩ := midpoint_llrBlock_abs_cube_bound C
  have hχ : 0 < C.chiSqWarden := C.chiSqWarden_pos
  obtain ⟨m₀, hm₀_gt⟩ := exists_nat_gt (max 2 (2 * K₂ / C.chiSqWarden))
  have hm₀_ge2 : 2 ≤ m₀ := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm₀_gt).le
  let u₀ : ℝ := (C.chiSqWarden / 4) / ((4 / 3 : ℝ) * K₃ + 1)
  refine ⟨u₀, m₀, by positivity, hm₀_ge2, fun m hm hm_ge u hu ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let f : (Fin m → Z) → ℝ := fun z ↦ Real.sqrt (m : ℝ) * llrBlock C m hm z
  set p := midpointBlockPMF C m hm
  set μ_C : ℝ := ∑ w : Fin m → Z, (p w).toReal * llrBlock C m hm w
  have hμ_f : (∑ w : Fin m → Z, (p w).toReal * f w) = Real.sqrt (m : ℝ) * μ_C := by
    dsimp only [f, μ_C]
    simp_rw [← mul_assoc, mul_comm _ (Real.sqrt (m : ℝ)), mul_assoc, ← Finset.mul_sum]
  have hvar_f : C.chiSqWarden / 2 ≤
      ∑ z : Fin m → Z, (p z).toReal * (f z - ∑ w : Fin m → Z, (p w).toReal * f w) ^ 2 := by
    rw [hμ_f]
    have hpt : ∀ z : Fin m → Z,
        (p z).toReal * (f z - Real.sqrt (m : ℝ) * μ_C) ^ 2 =
          (m : ℝ) * ((p z).toReal * (llrBlock C m hm z - μ_C) ^ 2) := fun z ↦ by
      dsimp only [f]; rw [← mul_sub, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    have hv := (abs_le.mp (hK₂ m hm)).1
    have hmul := mul_le_mul_of_nonneg_left
      (show C.chiSqWarden / (m : ℝ) - K₂ / (m : ℝ) ^ 2 ≤
          ∑ z : Fin m → Z, (p z).toReal * (llrBlock C m hm z - μ_C) ^ 2 by linarith) hm_pos.le
    rw [show (m : ℝ) * (C.chiSqWarden / (m : ℝ) - K₂ / (m : ℝ) ^ 2) =
      C.chiSqWarden - K₂ / (m : ℝ) by field_simp [hm_pos.ne']] at hmul
    have hm_big : 2 * K₂ / C.chiSqWarden < (m : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm₀_gt) (Nat.cast_le.mpr hm_ge)
    have hK₂_div : K₂ / (m : ℝ) ≤ C.chiSqWarden / 2 := by
      rw [div_le_iff₀ hm_pos]; linarith [(div_lt_iff₀ hχ).mp hm_big]
    linarith
  have hcube_f :
      ∑ z : Fin m → Z, (p z).toReal * |f z - ∑ w : Fin m → Z, (p w).toReal * f w| ^ 3 ≤ K₃ := by
    rw [hμ_f]
    have hpt : ∀ z : Fin m → Z,
        (p z).toReal * |f z - Real.sqrt (m : ℝ) * μ_C| ^ 3 =
          ((m : ℝ) * Real.sqrt (m : ℝ)) *
            ((p z).toReal * |llrBlock C m hm z - μ_C| ^ 3) := fun z ↦ by
      dsimp only [f]
      rw [← mul_sub, abs_mul, abs_of_pos hsqrt_pos, mul_pow, pow_succ', Real.sq_sqrt hm_pos.le]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hK₃ m hm) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hsymm := one_sub_sq_norm_sum_pmf_cexp_ge p f u
  have hu_lin : ((4 / 3 : ℝ) * K₃) * |u| ≤ C.chiSqWarden / 4 :=
    ((by nlinarith [abs_nonneg u] : ((4 / 3 : ℝ) * K₃) * |u| ≤ ((4 / 3 : ℝ) * K₃ + 1) * |u|).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq
        (mul_div_cancel₀ _ (by positivity))
  have hcubic_dom : (4 / 3 : ℝ) * |u| ^ 3 * K₃ ≤ (C.chiSqWarden / 4) * u ^ 2 := by
    calc (4 / 3 : ℝ) * |u| ^ 3 * K₃ = (((4 / 3 : ℝ) * K₃) * |u|) * |u| ^ 2 := by ring
      _ ≤ (C.chiSqWarden / 4) * u ^ 2 := by
        simpa only [sq_abs] using mul_le_mul_of_nonneg_right hu_lin (sq_nonneg _)
  have hgap : (C.chiSqWarden / 4) * u ^ 2 ≤
      1 - ‖∑ z : Fin m → Z,
          ((p z).toReal : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (f z : ℂ))‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvar_f (sq_nonneg u)
    have h2 := mul_le_mul_of_nonneg_left hcube_f (by positivity : 0 ≤ (4 / 3 : ℝ) * |u| ^ 3)
    linarith [hsymm]
  simpa only [f, p, show -((C.chiSqWarden / 4) * u ^ 2 / 2) =
    -(C.chiSqWarden / 8) * u ^ 2 by ring] using norm_le_exp_of_one_sub_sq_ge hgap

/-- **Rescaled Appendix C.1 sub-Gaussian bound**:
for `|t| ≤ u₀ * √m` and `m ≥ m₀`,
`‖E_{H_m}[exp(i t C_m)]‖ ≤ exp(-(χ₂(Q₁ ‖ Q₀) / 8) * t^2 / m)`. -/
theorem norm_charFun_llrBlock_le_of_abs_le (C : BinaryCovertDMC Y Z) :
    ∃ (u₀ : ℝ) (m₀ : ℕ), 0 < u₀ ∧ 2 ≤ m₀ ∧
      ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ t : ℝ, |t| ≤ u₀ * Real.sqrt (m : ℝ) →
        ‖∑ z : Fin m → Z,
            ((midpointBlockPMF C m hm z).toReal : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (llrBlock C m hm z : ℂ))‖ ≤
          Real.exp (-(C.chiSqWarden / 8) * t ^ 2 / (m : ℝ)) := by
  obtain ⟨u₀, m₀, hu₀_pos, hm₀_ge2, hquad⟩ := norm_charFun_llrBlock_le_quadratic C
  refine ⟨u₀, m₀, hu₀_pos, hm₀_ge2, fun m hm hm_ge t ht ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hu : |t / Real.sqrt (m : ℝ)| ≤ u₀ := by
    rwa [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
  rw [sum_midpointBlockPMF_cexp_rescale C hm t]
  refine (hquad m hm hm_ge _ hu).trans_eq ?_
  congr 1; rw [div_pow, Real.sq_sqrt hm_pos.le]; ring

end AppendixC1

/-! ### Appendix D.1: Steps 1–3 and uniform characteristic-function contraction -/

section AppendixD1

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

private lemma support_Q₁_nonempty (C : BinaryCovertDMC Y Z) :
    (Finset.univ.filter fun w : Z ↦ C.Q₁ w ≠ 0).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∑ w : Z, (C.Q₁ w).toReal = 0 := Finset.sum_eq_zero fun w _ ↦ by
    have hw : C.Q₁ w = 0 := by
      by_contra hne
      exact Finset.notMem_empty w (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp [hw]
  linarith [C.Q₁.sum_toReal_eq_one]

private noncomputable def qRatioMin (C : BinaryCovertDMC Y Z) : ℝ :=
  ((Finset.univ.filter fun w : Z ↦ C.Q₁ w ≠ 0).image
    fun w ↦ (C.Q₁ w).toReal / (C.Q₀ w).toReal).min' ((support_Q₁_nonempty C).image _)

private lemma qRatioMin_pos (C : BinaryCovertDMC Y Z) : 0 < qRatioMin C := by
  rcases Finset.mem_image.mp (Finset.min'_mem _
    ((support_Q₁_nonempty C).image fun w ↦ (C.Q₁ w).toReal / (C.Q₀ w).toReal)) with
    ⟨w, hw_filt, hw_eq⟩
  have hQ₁_ne : C.Q₁ w ≠ 0 := (Finset.mem_filter.mp hw_filt).2
  have hQ₀_ne : C.Q₀ w ≠ 0 := fun h0 ↦ hQ₁_ne (C.warden_ac w h0)
  change 0 < ((Finset.univ.filter fun u : Z ↦ C.Q₁ u ≠ 0).image
    fun u ↦ (C.Q₁ u).toReal / (C.Q₀ u).toReal).min' _
  rw [← hw_eq]
  exact div_pos (ENNReal.toReal_pos hQ₁_ne (C.Q₁.apply_ne_top w))
    (ENNReal.toReal_pos hQ₀_ne (C.Q₀.apply_ne_top w))

private lemma abs_llrBlock_le_on_support_midpoint (C : BinaryCovertDMC Y Z)
    {m : ℕ} (hm : 0 < m) {z : Fin m → Z} (hz : midpointBlockPMF C m hm z ≠ 0) :
    |llrBlock C m hm z| ≤ |Real.log (qRatioMin C)| + aMax C + Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hPQ : ppmBlockPMF C.Q₀ C.Q₁ m hm z ≠ 0 ∧ constProdPMF C.Q₀ m z ≠ 0 := by
    have hnot := mt (midpointBlockPMF_eq_zero_iff C m hm z).mpr hz; tauto
  rcases hPQ with ⟨hP_ne, hQ_ne⟩
  have hcoord_Q₀ : ∀ j : Fin m, C.Q₀ (z j) ≠ 0 := fun j hj ↦
    hQ_ne (by rw [constProdPMF_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j) hj)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, C.Q₁ (z j₀) ≠ 0 := by
    by_contra! hno
    exact hP_ne (by rw [ppmBlockPMF_apply, mul_eq_zero]; right; exact
      Finset.sum_eq_zero fun j _ ↦ by simp [hno j])
  have hqmin_le : qRatioMin C ≤ 1 + singleLetterA C (z j₀) := by
    rw [singleLetterA_of_ne_zero C (hcoord_Q₀ j₀), add_sub_cancel]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem
      (fun w : Z ↦ (C.Q₁ w).toReal / (C.Q₀ w).toReal)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (z j₀), hj₀⟩))
  have h1pB_ge : qRatioMin C / (m : ℝ) ≤ 1 + blockRatioMean C m z := by
    have hsum_id : 1 + blockRatioMean C m z =
        (1 / (m : ℝ)) * ∑ j : Fin m, (1 + singleLetterA C (z j)) := by
      rw [blockRatioMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add, one_div_mul_cancel hm_pos.ne']
    rw [hsum_id, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (hqmin_le.trans (Finset.single_le_sum
        (fun j _ ↦ one_add_singleLetterA_nonneg C (z j)) (Finset.mem_univ j₀))) hm_pos.le
  have h1pB_le : 1 + blockRatioMean C m z ≤ 1 + aMax C := by
    linarith [(blockRatioMean_mem_Icc_of_ne_zero C hm hQ_ne).2]
  have hq_pos : 0 < qRatioMin C := qRatioMin_pos C
  have h1pB_pos : 0 < 1 + blockRatioMean C m z := lt_of_lt_of_le (div_pos hq_pos hm_pos) h1pB_ge
  have haMax_pos : 0 < aMax C := (aMin_lt_zero_and_zero_lt_aMax C).2
  rw [llrBlock_def, toReal_ppmBlockPMF_div_constProdPMF C hm hQ_ne, abs_le]
  refine ⟨?_, ?_⟩
  · have hlog_ge : Real.log (qRatioMin C) - Real.log (m : ℝ) ≤
        Real.log (1 + blockRatioMean C m z) := by
      rw [← Real.log_div hq_pos.ne' hm_pos.ne']
      exact Real.log_le_log (div_pos hq_pos hm_pos) h1pB_ge
    linarith [neg_abs_le (Real.log (qRatioMin C)), haMax_pos]
  · have hlog_le : Real.log (1 + blockRatioMean C m z) ≤ aMax C :=
      (Real.log_le_log h1pB_pos h1pB_le).trans
        (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + aMax C)])
    linarith [abs_nonneg (Real.log (qRatioMin C)), Real.log_nonneg hm_ge1]

private lemma exp_neg_div_le_two_div_sq {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : 0 < m) :
    Real.exp (-(m : ℝ) / σ) ≤ 2 * σ ^ 2 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set u : ℝ := (m : ℝ) / σ
  have hu_pos : 0 < u := div_pos hm_pos hσ
  have hu2_le : u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h
    linarith [sq_nonneg u]
  calc Real.exp (-(m : ℝ) / σ) = (Real.exp u)⁻¹ := by
        rw [show -(m : ℝ) / σ = -u by dsimp only [u]; ring, Real.exp_neg]
    _ ≤ (u ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hu2_le
    _ = 2 * σ ^ 2 / (m : ℝ) ^ 2 := by dsimp only [u]; field_simp [hm_pos.ne', hσ.ne']

private lemma exists_bhattacharyyaBlock_ge_half (C : BinaryCovertDMC Y Z) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} (hm : 0 < m), m₀ ≤ m → 1 / 2 ≤ bhattacharyyaBlock C m hm := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  obtain ⟨Kρ, hKρ_nn, hKρ⟩ := bhattacharyyaBlock_approx_sq C
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max 2 (4 * (C.chiSqWarden / 8 + Kρ)))
  refine ⟨m₀, by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm₀).le, fun {m} hm hm_ge ↦ ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_big : 4 * (C.chiSqWarden / 8 + Kρ) < (m : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm₀) (Nat.cast_le.mpr hm_ge)
  have ha : C.chiSqWarden / (8 * (m : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hm_ge1, hKρ_nn]
  have hK_le : Kρ / (m : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [C.chiSqWarden_pos, hm_ge1, hKρ_nn]
  linarith [(abs_le.mp (hKρ m hm)).1]

/-- **Appendix D.1 Step 1 (`L¹(H_m)` comparison of `X_m` and `Y_m`)**:
`E_{H_m}[|X_m - Y_m|] ≤ c_{D,2} / √m` for all `m ≥ 1`. -/
theorem midpoint_abs_scaledLLRBlock_sub_scaledBlockRatioMean_le (C : BinaryCovertDMC Y Z) :
    ∃ c_D2 : ℝ, 0 < c_D2 ∧
      ∀ (m : ℕ) (hm : 0 < m),
        (∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
            |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z|) ≤
          c_D2 / Real.sqrt (m : ℝ) := by
  classical
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  obtain ⟨m₀, hm₀_ge2, hρ_half⟩ := exists_bhattacharyyaBlock_ge_half C
  have haBound_nn : 0 ≤ aBound C := le_trans (abs_nonneg _) (le_max_left _ _)
  let c_D1 : ℝ := 2 * Real.sqrt (1 + aBound C)
  have hc_D1_nn : 0 ≤ c_D1 := by positivity
  let K₀ : ℝ := |Real.log (qRatioMin C)| + aMax C + aBound C
  have hK₀_nn : 0 ≤ K₀ := by
    have : 0 < aMax C := (aMin_lt_zero_and_zero_lt_aMax C).2; positivity
  let σ : ℝ := 2 * (aMax C - aMin C) ^ 2
  have hσ_pos : 0 < σ := by
    have : 0 < aMax C - aMin C := sub_pos.mpr (aMin_lt_aMax C); positivity
  let K_tail : ℝ := c_D1 * C.chiSqWarden + 4 * c_D1 * (K₀ + 1) * σ ^ 2 + 1
  let g_small : ℕ → ℝ := fun k ↦
    if hk : 0 < k then Real.sqrt (k : ℝ) * ∑ z : Fin k → Z,
      (midpointBlockPMF C k hk z).toReal * |scaledLLRBlock C k hk z - scaledBlockRatioMean C k z|
    else 0
  let K_small : ℝ := (Finset.Ico 1 m₀).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ g_small
  let c_D2 : ℝ := max K_tail K_small
  refine ⟨c_D2, lt_of_lt_of_le (by have := C.chiSqWarden_pos; positivity) (le_max_left _ _),
    fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  by_cases hm_lt : m < m₀
  · have hsup : g_small m ≤ K_small := Finset.le_sup' g_small (Finset.mem_Ico.mpr ⟨hm, hm_lt⟩)
    have hgm : g_small m = Real.sqrt (m : ℝ) * ∑ z : Fin m → Z,
        (midpointBlockPMF C m hm z).toReal *
          |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z| := by
      dsimp only [g_small]; split_ifs; rfl
    rw [hgm] at hsup
    exact (le_div_iff₀ hsqrt_pos).mpr
      (by linarith [hsup.trans (le_max_right K_tail K_small)])
  · push Not at hm_lt
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hρ_ge : 1 / 2 ≤ bhattacharyyaBlock C m hm := hρ_half hm hm_lt
    have hρ_pos : 0 < bhattacharyyaBlock C m hm := by linarith
    have hH_le_Q : ∀ z : Fin m → Z,
        (midpointBlockPMF C m hm z).toReal ≤ c_D1 * (constProdPMF C.Q₀ m z).toReal := fun z ↦ by
      by_cases hQ : constProdPMF C.Q₀ m z = 0
      · rw [toReal_midpointBlockPMF_eq C m hm z]; simp [hQ]
      · rw [toReal_midpointBlockPMF_eq C m hm z, toReal_ppmBlockPMF_div_constProdPMF C hm hQ,
          div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
        have hsq_le : Real.sqrt (1 + blockRatioMean C m z) ≤ Real.sqrt (1 + aBound C) :=
          Real.sqrt_le_sqrt (by linarith [(abs_le.mp (abs_blockRatioMean_le_aBound C hm hQ)).2])
        have hinv_le : (bhattacharyyaBlock C m hm)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hρ_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        exact (mul_le_mul hsq_le hinv_le (inv_nonneg.mpr hρ_pos.le)
          (Real.sqrt_nonneg _)).trans_eq (by dsimp only [c_D1]; ring)
    let S_in : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ |blockRatioMean C m z| ≤ 1 / 2
    let S_out : Finset (Fin m → Z) := Finset.univ.filter fun z ↦ 1 / 2 < |blockRatioMean C m z|
    have hsplit :
        (∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
            |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z|) =
          (∑ z ∈ S_in, (midpointBlockPMF C m hm z).toReal *
              |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z|) +
            (∑ z ∈ S_out, (midpointBlockPMF C m hm z).toReal *
              |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z|) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z ↦ |blockRatioMean C m z| ≤ 1 / 2)]
      congr 2; ext z; simp [S_out]
    have h_in_bound :
        ∑ z ∈ S_in, (midpointBlockPMF C m hm z).toReal *
            |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z| ≤
          (c_D1 * C.chiSqWarden) / Real.sqrt (m : ℝ) := by
      have hpt : ∀ z ∈ S_in,
          (midpointBlockPMF C m hm z).toReal *
              |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z| ≤
            c_D1 * Real.sqrt (m : ℝ) *
              ((constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 2) := fun z hz ↦ by
        by_cases hH : midpointBlockPMF C m hm z = 0
        · simp only [hH, ENNReal.toReal_zero, zero_mul]; positivity
        · have hQ : constProdPMF C.Q₀ m z ≠ 0 := fun h0 ↦
            hH ((midpointBlockPMF_eq_zero_iff C m hm z).mpr (Or.inr h0))
          have hdiff : |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z| ≤
              Real.sqrt (m : ℝ) * (blockRatioMean C m z) ^ 2 := by
            rw [scaledLLRBlock_apply, scaledBlockRatioMean_apply, ← mul_sub, abs_mul,
              abs_of_pos hsqrt_pos, llrBlock_def, toReal_ppmBlockPMF_div_constProdPMF C hm hQ]
            exact mul_le_mul_of_nonneg_left
              (abs_log_one_add_sub_self_le_sq (Finset.mem_filter.mp hz).2) hsqrt_pos.le
          exact (mul_le_mul (hH_le_Q z) hdiff (abs_nonneg _)
            (mul_nonneg hc_D1_nn ENNReal.toReal_nonneg)).trans_eq (by ring)
      calc ∑ z ∈ S_in, _ ≤ ∑ z : Fin m → Z, c_D1 * Real.sqrt (m : ℝ) *
              ((constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 2) :=
            (Finset.sum_le_sum hpt).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
        _ = (c_D1 * C.chiSqWarden) / Real.sqrt (m : ℝ) := by
            rw [← Finset.mul_sum, sum_constProdPMF_blockRatioMean_sq C hm]
            field_simp [hsqrt_pos.ne', hm_pos.ne']; rw [Real.sq_sqrt hm_pos.le]; ring
    have h_out_bound :
        ∑ z ∈ S_out, (midpointBlockPMF C m hm z).toReal *
            |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z| ≤
          (4 * c_D1 * (K₀ + 1) * σ ^ 2) / Real.sqrt (m : ℝ) := by
      have hsup_out : ∀ z ∈ S_out,
          (midpointBlockPMF C m hm z).toReal *
              |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z| ≤
            (c_D1 * (K₀ + 1) * ((m : ℝ) * Real.sqrt (m : ℝ))) *
              (constProdPMF C.Q₀ m z).toReal := fun z _ ↦ by
        by_cases hH : midpointBlockPMF C m hm z = 0
        · simp only [hH, ENNReal.toReal_zero, zero_mul]; positivity
        · have hQ : constProdPMF C.Q₀ m z ≠ 0 := fun h0 ↦
            hH ((midpointBlockPMF_eq_zero_iff C m hm z).mpr (Or.inr h0))
          have h1 : |llrBlock C m hm z - blockRatioMean C m z| ≤ (K₀ + 1) * (m : ℝ) :=
            (abs_sub _ _).trans ((add_le_add (abs_llrBlock_le_on_support_midpoint C hm hH)
              (abs_blockRatioMean_le_aBound C hm hQ)).trans
              (by dsimp only [K₀]; nlinarith [hK₀_nn, hm_ge1, Real.log_le_self hm_pos.le]))
          have hdiff_le : |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z| ≤
              (K₀ + 1) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
            rw [scaledLLRBlock_apply, scaledBlockRatioMean_apply, ← mul_sub, abs_mul,
              abs_of_pos hsqrt_pos]
            exact (mul_le_mul_of_nonneg_left h1 hsqrt_pos.le).trans_eq (by ring)
          exact (mul_le_mul (hH_le_Q z) hdiff_le (abs_nonneg _)
            (mul_nonneg hc_D1_nn ENNReal.toReal_nonneg)).trans_eq (by ring)
      have hhoeff : ∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal ≤ 2 * Real.exp (-(m : ℝ) / σ) := by
        have hmeas : (constProdPMF C.Q₀ m).toMeasure.real
            {z : Fin m → Z | 1 / 2 < |blockRatioMean C m z|} =
            ∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal := by
          rw [Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun z _ ↦
            ne_top_of_le_ne_top ((constProdPMF C.Q₀ m).apply_ne_top z)
              (Set.indicator_le_self _ _ z)]
          simp_rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
          rw [← Finset.sum_filter]; rfl
        simpa only [hmeas] using blockRatioMean_abs_gt_half_le C hm
      calc ∑ z ∈ S_out, _ ≤ (c_D1 * (K₀ + 1) * ((m : ℝ) * Real.sqrt (m : ℝ))) *
              ∑ z ∈ S_out, (constProdPMF C.Q₀ m z).toReal := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hsup_out
        _ ≤ (c_D1 * (K₀ + 1) * ((m : ℝ) * Real.sqrt (m : ℝ))) *
              (2 * (2 * σ ^ 2 / (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hhoeff.trans (mul_le_mul_of_nonneg_left
              (exp_neg_div_le_two_div_sq hσ_pos hm) (by norm_num))) (by positivity)
        _ = (4 * c_D1 * (K₀ + 1) * σ ^ 2) / Real.sqrt (m : ℝ) := by
            field_simp [hsqrt_pos.ne', hm_pos.ne']; rw [Real.sq_sqrt hm_pos.le]; ring
    rw [hsplit]
    refine (add_le_add h_in_bound h_out_bound).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      ((by dsimp only [K_tail]; linarith : _ ≤ K_tail).trans (le_max_left _ _)) hsqrt_pos.le

/-- **Appendix D.1 Step 1 (Characteristic-function difference between `X_m` and `Y_m`)**:
`‖E_{H_m}[e^{iu X_m}] - E_{H_m}[e^{iu Y_m}]‖ ≤ c_{D,2} * |u| / √m`. -/
theorem norm_charFun_scaledLLRBlock_sub_scaledBlockRatioMean_le (C : BinaryCovertDMC Y Z) :
    ∃ c_D2 : ℝ, 0 < c_D2 ∧
      ∀ (m : ℕ) (hm : 0 < m) (u : ℝ),
        ‖(∑ z : Fin m → Z, ((midpointBlockPMF C m hm z).toReal : ℂ) *
              Complex.exp (Complex.I * (u : ℂ) * (scaledLLRBlock C m hm z : ℂ))) -
            (∑ z : Fin m → Z, ((midpointBlockPMF C m hm z).toReal : ℂ) *
              Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ)))‖ ≤
          c_D2 * |u| / Real.sqrt (m : ℝ) := by
  obtain ⟨c_D2, hc_pos, hc⟩ := midpoint_abs_scaledLLRBlock_sub_scaledBlockRatioMean_le C
  refine ⟨c_D2, hc_pos, fun m hm u ↦ ?_⟩
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ z : Fin m → Z, (((midpointBlockPMF C m hm z).toReal : ℂ) *
          Complex.exp (Complex.I * (u : ℂ) * (scaledLLRBlock C m hm z : ℂ)) -
        ((midpointBlockPMF C m hm z).toReal : ℂ) *
          Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ)))‖
        ≤ ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
            (|u| * |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z|) := by
          simp_rw [← mul_sub]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hexp := norm_exp_I_mul_ofReal_sub_le (u * scaledLLRBlock C m hm z)
            (u * scaledBlockRatioMean C m z)
          rw [← mul_sub, abs_mul] at hexp
          simpa only [Complex.ofReal_mul, ← mul_assoc] using hexp
    _ = |u| * ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal *
          |scaledLLRBlock C m hm z - scaledBlockRatioMean C m z| := by
          simp_rw [← mul_assoc, mul_comm _ |u|, mul_assoc, ← Finset.mul_sum]
    _ ≤ c_D2 * |u| / Real.sqrt (m : ℝ) := by
          refine (mul_le_mul_of_nonneg_left (hc m hm) (abs_nonneg u)).trans_eq (by ring)

/-- **Appendix D.1 Step 2 (`L¹` comparison between `H_m` and `Q₀^{⊗ m}`)**:
`∑ z, |(H_m z).toReal - (Q₀^{⊗ m} z).toReal| ≤ c_{D,3} / √m` for all `m ≥ 1`. -/
theorem sum_abs_midpointBlockPMF_sub_constProdPMF_le (C : BinaryCovertDMC Y Z) :
    ∃ c_D3 : ℝ, 0 < c_D3 ∧
      ∀ (m : ℕ) (hm : 0 < m),
        (∑ z : Fin m → Z,
            |(midpointBlockPMF C m hm z).toReal - (constProdPMF C.Q₀ m z).toReal|) ≤
          c_D3 / Real.sqrt (m : ℝ) := by
  obtain ⟨m₀, _, hρ_half⟩ := exists_bhattacharyyaBlock_ge_half C
  let c_D3 : ℝ := max (4 * Real.sqrt C.chiSqWarden + 1) (2 * Real.sqrt (m₀ : ℝ) + 1)
  refine ⟨c_D3, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  by_cases hm_lt : m < m₀
  · have hsum_le2 : ∑ z : Fin m → Z,
        |(midpointBlockPMF C m hm z).toReal - (constProdPMF C.Q₀ m z).toReal| ≤ 2 := by
      refine (Finset.sum_le_sum fun z _ ↦ (abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonneg ENNReal.toReal_nonneg])).trans_eq ?_
      rw [Finset.sum_add_distrib, (midpointBlockPMF C m hm).sum_toReal_eq_one,
        (constProdPMF C.Q₀ m).sum_toReal_eq_one]; norm_num
    rw [le_div_iff₀ hsqrt_pos]
    exact (mul_le_mul hsum_le2 (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm_lt.le))
      hsqrt_pos.le (by norm_num)).trans ((by linarith : _ ≤ 2 * Real.sqrt (m₀ : ℝ) + 1).trans
        (le_max_right _ _))
  · push Not at hm_lt
    have hρ_ge : 1 / 2 ≤ bhattacharyyaBlock C m hm := hρ_half hm hm_lt
    have hρ_pos : 0 < bhattacharyyaBlock C m hm := by linarith
    have hinv_le : (bhattacharyyaBlock C m hm)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hρ_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hsqrt_sub : ∀ x : ℝ, 0 ≤ 1 + x → |Real.sqrt (1 + x) - 1| ≤ |x| := fun x hx ↦ by
      have habs := congrArg abs (show (Real.sqrt (1 + x) - 1) * (Real.sqrt (1 + x) + 1) = x by
        nlinarith [Real.sq_sqrt hx])
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (1 + x) + 1)] at habs
      nlinarith [abs_nonneg (Real.sqrt (1 + x) - 1), Real.sqrt_nonneg (1 + x)]
    have hB_L1 : ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| ≤
        Real.sqrt C.chiSqWarden / Real.sqrt (m : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Z))
        (fun z ↦ Real.sqrt (constProdPMF C.Q₀ m z).toReal)
        (fun z ↦ Real.sqrt (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z|)
      have hlhs : (∑ z : Fin m → Z, Real.sqrt (constProdPMF C.Q₀ m z).toReal *
          (Real.sqrt (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z|)) =
          ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z| :=
        Finset.sum_congr rfl fun z _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      have hrhs1 : ∑ z : Fin m → Z, (Real.sqrt (constProdPMF C.Q₀ m z).toReal) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact (constProdPMF C.Q₀ m).sum_toReal_eq_one
      have hrhs2 : ∑ z : Fin m → Z,
          (Real.sqrt (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z|) ^ 2 =
          (Real.sqrt C.chiSqWarden / Real.sqrt (m : ℝ)) ^ 2 := by
        simp_rw [show ∀ z : Fin m → Z,
          (Real.sqrt (constProdPMF C.Q₀ m z).toReal * |blockRatioMean C m z|) ^ 2 =
            (constProdPMF C.Q₀ m z).toReal * (blockRatioMean C m z) ^ 2 from fun z ↦ by
              rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]]
        rw [sum_constProdPMF_blockRatioMean_sq C hm, div_pow,
          Real.sq_sqrt C.chiSqWarden_pos.le, Real.sq_sqrt hm_pos.le]
      rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
      exact le_of_sq_le_sq hcs (by positivity)
    have hsqrt_L1 : ∑ z : Fin m → Z, (constProdPMF C.Q₀ m z).toReal *
        |Real.sqrt (1 + blockRatioMean C m z) - 1| ≤
        Real.sqrt C.chiSqWarden / Real.sqrt (m : ℝ) :=
      (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
        (hsqrt_sub _ (one_add_blockRatioMean_nonneg C m z)) ENNReal.toReal_nonneg).trans hB_L1
    have hρ_sub1 : |1 - bhattacharyyaBlock C m hm| ≤
        Real.sqrt C.chiSqWarden / Real.sqrt (m : ℝ) := by
      have hρ_id : 1 - bhattacharyyaBlock C m hm = ∑ z : Fin m → Z,
          (constProdPMF C.Q₀ m z).toReal * (1 - Real.sqrt (1 + blockRatioMean C m z)) := by
        conv_lhs => rw [← (constProdPMF C.Q₀ m).sum_toReal_eq_one, bhattacharyyaBlock_def]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hQ : constProdPMF C.Q₀ m z = 0
        · simp [hQ]
        · have hQ_pos : 0 < (constProdPMF C.Q₀ m z).toReal :=
            ENNReal.toReal_pos hQ ((constProdPMF C.Q₀ m).apply_ne_top z)
          rw [toReal_ppmBlockPMF_eq_mul_one_add C hm hQ,
            show (constProdPMF C.Q₀ m z).toReal * (1 + blockRatioMean C m z) *
                (constProdPMF C.Q₀ m z).toReal =
              (constProdPMF C.Q₀ m z).toReal ^ 2 * (1 + blockRatioMean C m z) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ_pos.le]
          ring
      rw [hρ_id]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ ↦ ?_).trans hsqrt_L1)
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_sub_comm]
    have hpt : ∀ z : Fin m → Z,
        |(midpointBlockPMF C m hm z).toReal - (constProdPMF C.Q₀ m z).toReal| ≤
          2 * ((constProdPMF C.Q₀ m z).toReal * |Real.sqrt (1 + blockRatioMean C m z) - 1| +
            (constProdPMF C.Q₀ m z).toReal * |1 - bhattacharyyaBlock C m hm|) := fun z ↦ by
      by_cases hQ : constProdPMF C.Q₀ m z = 0
      · rw [toReal_midpointBlockPMF_eq C m hm z]; simp [hQ]
      · rw [toReal_midpointBlockPMF_eq C m hm z, toReal_ppmBlockPMF_div_constProdPMF C hm hQ,
          show (Real.sqrt (1 + blockRatioMean C m z) / bhattacharyyaBlock C m hm) *
              (constProdPMF C.Q₀ m z).toReal - (constProdPMF C.Q₀ m z).toReal =
            (bhattacharyyaBlock C m hm)⁻¹ * ((constProdPMF C.Q₀ m z).toReal *
              (Real.sqrt (1 + blockRatioMean C m z) - bhattacharyyaBlock C m hm)) by
            field_simp [hρ_pos.ne'],
          abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hρ_pos), abs_of_nonneg ENNReal.toReal_nonneg]
        exact (mul_le_mul hinv_le
          (mul_le_mul_of_nonneg_left (abs_sub_le _ 1 _) ENNReal.toReal_nonneg)
          (by positivity) (by norm_num)).trans_eq (by ring)
    calc
      ∑ z : Fin m → Z, |(midpointBlockPMF C m hm z).toReal - (constProdPMF C.Q₀ m z).toReal|
          ≤ 2 * ((∑ z : Fin m → Z,
              (constProdPMF C.Q₀ m z).toReal * |Real.sqrt (1 + blockRatioMean C m z) - 1|) +
            |1 - bhattacharyyaBlock C m hm|) := by
            refine (Finset.sum_le_sum fun z _ ↦ hpt z).trans_eq ?_
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
              (constProdPMF C.Q₀ m).sum_toReal_eq_one, one_mul]
      _ ≤ (4 * Real.sqrt C.chiSqWarden) / Real.sqrt (m : ℝ) :=
            (mul_le_mul_of_nonneg_left (add_le_add hsqrt_L1 hρ_sub1) (by norm_num)).trans_eq
              (by ring)
      _ ≤ c_D3 / Real.sqrt (m : ℝ) :=
            div_le_div_of_nonneg_right
              ((by linarith : _ ≤ 4 * Real.sqrt C.chiSqWarden + 1).trans (le_max_left _ _))
              hsqrt_pos.le

/-- **Appendix D.1 Step 2 (Characteristic-function difference between `H_m` and `Q₀^{⊗ m}`)**:
`‖E_{H_m}[e^{iu Y_m}] - E_{Q₀^{⊗ m}}[e^{iu Y_m}]‖ ≤ c_{D,3} / √m`. -/
theorem norm_charFun_scaledBlockRatioMean_midpoint_sub_constProd_le
    (C : BinaryCovertDMC Y Z) :
    ∃ c_D3 : ℝ, 0 < c_D3 ∧
      ∀ (m : ℕ) (hm : 0 < m) (u : ℝ),
        ‖(∑ z : Fin m → Z, ((midpointBlockPMF C m hm z).toReal : ℂ) *
              Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ))) -
            (∑ z : Fin m → Z, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
              Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ)))‖ ≤
          c_D3 / Real.sqrt (m : ℝ) := by
  obtain ⟨c_D3, hc_pos, hc⟩ := sum_abs_midpointBlockPMF_sub_constProdPMF_le C
  refine ⟨c_D3, hc_pos, fun m hm u ↦ ?_⟩
  rw [← Finset.sum_sub_distrib]
  simp_rw [show ∀ z : Fin m → Z,
    ((midpointBlockPMF C m hm z).toReal : ℂ) *
        Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ)) -
      ((constProdPMF C.Q₀ m z).toReal : ℂ) *
        Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ)) =
    (((midpointBlockPMF C m hm z).toReal - (constProdPMF C.Q₀ m z).toReal : ℝ) : ℂ) *
      Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ)) from fun _ ↦ by
        push_cast; ring]
  refine (norm_sum_le _ _).trans ((Finset.sum_congr rfl fun z _ ↦ ?_).le.trans (hc m hm))
  rw [norm_mul, show Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ) =
    ((u * scaledBlockRatioMean C m z : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **Appendix D.1 Step 3 (Product factorization of `E_{Q₀^{⊗ m}}[e^{iu Y_m}]`)**:
`E_{Q₀^{⊗ m}}[e^{iu Y_m}] = φ_A(u / √m)^m`. -/
theorem charFun_scaledBlockRatioMean_constProdPMF (C : BinaryCovertDMC Y Z)
    {m : ℕ} (hm : 0 < m) (u : ℝ) :
    (∑ z : Fin m → Z, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
        Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ))) =
      (singleLetterCharFun C (u / Real.sqrt (m : ℝ))) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hterm : ∀ z : Fin m → Z,
      ((constProdPMF C.Q₀ m z).toReal : ℂ) *
          Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ)) =
        ∏ j : Fin m, ((C.Q₀ (z j)).toReal : ℂ) *
          Complex.exp (Complex.I * ((u / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
            (singleLetterA C (z j) : ℂ)) := fun z ↦ by
    have hscale : u * scaledBlockRatioMean C m z =
        ∑ j : Fin m, (u / Real.sqrt (m : ℝ)) * singleLetterA C (z j) := by
      rw [scaledBlockRatioMean_apply, blockRatioMean_def, ← Finset.mul_sum]
      field_simp [hsqrt_pos.ne', hm_pos.ne']; rw [Real.sq_sqrt hm_pos.le]
    have hexp_arg : Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ) =
        ∑ j : Fin m, Complex.I * ((u / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
          (singleLetterA C (z j) : ℂ) := by
      calc Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ)
            = Complex.I * ((u * scaledBlockRatioMean C m z : ℝ) : ℂ) := by push_cast; ring
        _ = Complex.I * ((∑ j : Fin m,
              (u / Real.sqrt (m : ℝ)) * singleLetterA C (z j) : ℝ) : ℂ) := by rw [hscale]
        _ = _ := by push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [constProdPMF_def, toReal_prodPMF_apply, Complex.ofReal_prod, hexp_arg,
      Complex.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (_ : Fin m) (w : Z) ↦
    ((C.Q₀ w).toReal : ℂ) *
      Complex.exp (Complex.I * ((u / Real.sqrt (m : ℝ) : ℝ) : ℂ) * (singleLetterA C w : ℂ)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, singleLetterCharFun_apply]

/-- **Appendix D.1 Step 3 (Quadratic contraction of `φ_A` near zero)**:
there exists `s₀ > 0` such that `‖φ_A(s)‖ ≤ exp(-(χ₂(Q₁ ‖ Q₀) / 4) * s^2)` for all `|s| ≤ s₀`. -/
theorem norm_singleLetterCharFun_le_quadratic (C : BinaryCovertDMC Y Z) :
    ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ s : ℝ, |s| ≤ s₀ →
        ‖singleLetterCharFun C s‖ ≤ Real.exp (-(C.chiSqWarden / 4) * s ^ 2) := by
  have haBound_nn : 0 ≤ aBound C := le_trans (abs_nonneg _) (le_max_left _ _)
  let s₀ : ℝ := (C.chiSqWarden / 2) / ((4 / 3 : ℝ) * (aBound C) ^ 3 + 1)
  refine ⟨s₀, by have := C.chiSqWarden_pos; positivity, fun s hs ↦ ?_⟩
  have hsymm := one_sub_sq_norm_sum_pmf_cexp_ge C.Q₀ (singleLetterA C) s
  have hmean : ∑ w : Z, (C.Q₀ w).toReal * singleLetterA C w = 0 :=
    sum_toReal_Q₀_mul_singleLetterA C
  have hvar : ∑ w : Z, (C.Q₀ w).toReal * (singleLetterA C w - 0) ^ 2 = C.chiSqWarden := by
    simpa only [sub_zero] using sum_toReal_Q₀_mul_singleLetterA_sq C
  have hcube : ∑ w : Z, (C.Q₀ w).toReal * |singleLetterA C w - 0| ^ 3 ≤ (aBound C) ^ 3 := by
    refine (Finset.sum_le_sum (g := fun w : Z ↦ (C.Q₀ w).toReal * (aBound C) ^ 3) fun w _ ↦ ?_
      ).trans_eq ?_
    · by_cases hw : C.Q₀ w = 0
      · simp [hw]
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (abs_singleLetterA_le_aBound C hw) 3)
          ENNReal.toReal_nonneg
    · rw [← Finset.sum_mul, C.Q₀.sum_toReal_eq_one, one_mul]
  dsimp only at hsymm
  rw [hmean, hvar] at hsymm
  have hs_lin : ((4 / 3 : ℝ) * (aBound C) ^ 3) * |s| ≤ C.chiSqWarden / 2 :=
    ((by nlinarith [abs_nonneg s] : _ ≤ ((4 / 3 : ℝ) * (aBound C) ^ 3 + 1) * |s|).trans
      (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq
        (mul_div_cancel₀ _ (by positivity))
  have hcubic_dom : (4 / 3 : ℝ) * |s| ^ 3 * (aBound C) ^ 3 ≤ (C.chiSqWarden / 2) * s ^ 2 := by
    calc (4 / 3 : ℝ) * |s| ^ 3 * (aBound C) ^ 3
          = (((4 / 3 : ℝ) * (aBound C) ^ 3) * |s|) * |s| ^ 2 := by ring
      _ ≤ (C.chiSqWarden / 2) * s ^ 2 := by
          simpa only [sq_abs] using mul_le_mul_of_nonneg_right hs_lin (sq_nonneg _)
  have hgap : (C.chiSqWarden / 2) * s ^ 2 ≤ 1 - ‖singleLetterCharFun C s‖ ^ 2 := by
    rw [singleLetterCharFun_apply]
    have h2 := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ (4 / 3 : ℝ) * |s| ^ 3)
    linarith [hsymm]
  simpa only [show -((C.chiSqWarden / 2) * s ^ 2 / 2) =
    -(C.chiSqWarden / 4) * s ^ 2 by ring] using norm_le_exp_of_one_sub_sq_ge hgap

/-- **Appendix D.1 Auxiliary Result (Uniform contraction in normalized frequency `u`)**:
for every `u₀ > 0` and `k > 0`, there exist `η ∈ (0, 1)` and `m₁ ≥ 2` such that for all `m ≥ m₁`
and `u₀ ≤ |u| ≤ √(k * log m)`, `‖E_{H_m}[e^{iu X_m}]‖ ≤ η`. -/
theorem norm_charFun_scaledLLRBlock_contraction (C : BinaryCovertDMC Y Z)
    {u₀ k : ℝ} (hu₀ : 0 < u₀) (hk : 0 < k) :
    ∃ (η : ℝ) (m₁ : ℕ), η ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 ≤ m₁ ∧
      ∀ (m : ℕ) (hm : 0 < m), m₁ ≤ m →
        ∀ u : ℝ, u₀ ≤ |u| → |u| ≤ Real.sqrt (k * Real.log (m : ℝ)) →
          ‖∑ z : Fin m → Z,
              ((midpointBlockPMF C m hm z).toReal : ℂ) *
                Complex.exp (Complex.I * (u : ℂ) *
                  ((Real.sqrt (m : ℝ) * llrBlock C m hm z : ℝ) : ℂ))‖ ≤ η := by
  obtain ⟨c_D2, hc2_pos, hc2⟩ := norm_charFun_scaledLLRBlock_sub_scaledBlockRatioMean_le C
  obtain ⟨c_D3, _, hc3⟩ := norm_charFun_scaledBlockRatioMean_midpoint_sub_constProd_le C
  obtain ⟨s₀, hs₀_pos, hs₀⟩ := norm_singleLetterCharFun_le_quadratic C
  let c_D6 : ℝ := C.chiSqWarden / 4
  have hc_D6_pos : 0 < c_D6 := div_pos C.chiSqWarden_pos (by norm_num)
  let e₀ : ℝ := Real.exp (-c_D6 * u₀ ^ 2)
  have he₀_pos : 0 < e₀ := Real.exp_pos _
  have he₀_lt1 : e₀ < 1 := Real.exp_lt_one_iff.mpr
    (by have := mul_pos hc_D6_pos (sq_pos_of_pos hu₀); linarith)
  let η : ℝ := (1 + e₀) / 2
  let δ : ℝ := (1 - e₀) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [η]; linarith, by dsimp only [η]; linarith⟩
  let c_D4 : ℝ := max c_D2 c_D3
  have hc_D4_pos : 0 < c_D4 := lt_of_lt_of_le hc2_pos (le_max_left _ _)
  let R : ℝ := max 1 (max (2 * Real.sqrt k / s₀) (c_D4 * (1 + 2 * Real.sqrt k) / δ))
  obtain ⟨m₁, hm₁_gt⟩ := exists_nat_gt (max 2 (R ^ 4))
  refine ⟨η, m₁, hη_mem, by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm₁_gt).le,
    fun m hm hm_ge u hu_lo hu_hi ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set r : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsqrt_pos
  have hr2 : r ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt hsqrt_pos.le
  have hr4 : r ^ 4 = (m : ℝ) := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (m : ℝ) := by rw [hr2, Real.sq_sqrt hm_pos.le]
  have hR_le_r : R ≤ r := by
    have hR4 : R ^ 4 ≤ (m : ℝ) :=
      (le_max_right _ _).trans (hm₁_gt.le.trans (Nat.cast_le.mpr hm_ge))
    have hR2 : R ^ 2 ≤ Real.sqrt (m : ℝ) := by
      have h := Real.sqrt_le_sqrt hR4
      rwa [show R ^ 4 = (R ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h
    have h := Real.sqrt_le_sqrt hR2
    rwa [Real.sqrt_sq (by positivity)] at h
  have hr_ge1 : 1 ≤ r := (le_max_left _ _).trans hR_le_r
  have hlog_div : k * Real.log (m : ℝ) / (m : ℝ) ≤ (2 * Real.sqrt k / r) ^ 2 := by
    have hlog_le : Real.log (m : ℝ) ≤ 4 * r := by
      rw [← hr4, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_le_self hr_pos.le]
    have hr2_le_r3 : r ^ 2 ≤ r ^ 3 :=
      (le_mul_of_one_le_right (sq_nonneg r) hr_ge1).trans_eq (by ring)
    calc k * Real.log (m : ℝ) / (m : ℝ) ≤ k * (4 * r) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hk.le) hm_pos.le
      _ = 4 * k / r ^ 3 := by rw [← hr4]; field_simp [hr_pos.ne']
      _ ≤ 4 * k / r ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hr2_le_r3
      _ = (2 * Real.sqrt k / r) ^ 2 := by rw [div_pow, mul_pow, Real.sq_sqrt hk.le]; ring
  have hsqrt_klog_div : Real.sqrt (k * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) ≤
      2 * Real.sqrt k / r := by
    rw [← Real.sqrt_div (mul_nonneg hk.le (Real.log_nonneg (by exact_mod_cast hm)))]
    exact (Real.sqrt_le_sqrt hlog_div).trans_eq (Real.sqrt_sq (by positivity))
  have hu_div_s0 : |u / Real.sqrt (m : ℝ)| ≤ s₀ := by
    rw [abs_div, abs_of_pos hsqrt_pos]
    calc |u| / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt k / R :=
          ((div_le_div_of_nonneg_right hu_hi hsqrt_pos.le).trans hsqrt_klog_div).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hR_le_r)
      _ ≤ s₀ := by
          rw [div_le_iff₀ (by positivity)]
          have hRb : 2 * Real.sqrt k / s₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
          linarith [(div_le_iff₀ hs₀_pos).mp hRb]
  set φ_X : ℂ := ∑ z : Fin m → Z, ((midpointBlockPMF C m hm z).toReal : ℂ) *
    Complex.exp (Complex.I * (u : ℂ) * (scaledLLRBlock C m hm z : ℂ))
  set φ_Y : ℂ := ∑ z : Fin m → Z, ((midpointBlockPMF C m hm z).toReal : ℂ) *
    Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ))
  set φ_Q : ℂ := ∑ z : Fin m → Z, ((constProdPMF C.Q₀ m z).toReal : ℂ) *
    Complex.exp (Complex.I * (u : ℂ) * (scaledBlockRatioMean C m z : ℂ))
  have hprod_bound : ‖φ_Q‖ ≤ e₀ := by
    dsimp only [φ_Q]
    rw [charFun_scaledBlockRatioMean_constProdPMF C hm u, norm_pow]
    calc ‖singleLetterCharFun C (u / Real.sqrt (m : ℝ))‖ ^ m
          ≤ (Real.exp (-c_D6 * (u / Real.sqrt (m : ℝ)) ^ 2)) ^ m :=
            pow_le_pow_left₀ (norm_nonneg _) (hs₀ _ hu_div_s0) m
      _ = Real.exp (-c_D6 * u ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1
            rw [div_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']
      _ ≤ e₀ := Real.exp_le_exp.mpr (by
            have hu_sq : u₀ ^ 2 ≤ u ^ 2 := by
              rw [← sq_abs u]; exact pow_le_pow_left₀ hu₀.le hu_lo 2
            nlinarith [hc_D6_pos])
  have herr_bound : ‖φ_X - φ_Q‖ ≤ δ := by
    have h1_r : 1 / Real.sqrt (m : ℝ) ≤ 1 / r := by
      rw [← hr2]; exact div_le_div_of_nonneg_left zero_le_one hr_pos (by nlinarith [hr_ge1])
    calc ‖φ_X - φ_Q‖ ≤ c_D2 * |u| / Real.sqrt (m : ℝ) + c_D3 / Real.sqrt (m : ℝ) :=
          (norm_sub_le_norm_sub_add_norm_sub φ_X φ_Y φ_Q).trans
            (add_le_add (hc2 m hm u) (hc3 m hm u))
      _ ≤ c_D4 * (1 / Real.sqrt (m : ℝ) + |u| / Real.sqrt (m : ℝ)) := by
          rw [show c_D4 * (1 / Real.sqrt (m : ℝ) + |u| / Real.sqrt (m : ℝ)) =
              (c_D4 + c_D4 * |u|) / Real.sqrt (m : ℝ) by ring, ← add_div]
          refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
          nlinarith [le_max_left c_D2 c_D3, le_max_right c_D2 c_D3, abs_nonneg u]
      _ ≤ c_D4 * (1 / r + 2 * Real.sqrt k / r) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_r
            ((div_le_div_of_nonneg_right hu_hi hsqrt_pos.le).trans hsqrt_klog_div)) hc_D4_pos.le
      _ ≤ c_D4 * (1 + 2 * Real.sqrt k) / R := by
          rw [show c_D4 * (1 / r + 2 * Real.sqrt k / r) = c_D4 * (1 + 2 * Real.sqrt k) / r by ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hR_le_r
      _ ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have hRb : c_D4 * (1 + 2 * Real.sqrt k) / δ ≤ R :=
            (le_max_right _ _).trans (le_max_right _ _)
          linarith [(div_le_iff₀ hδ_pos).mp hRb]
  have hfinal : ‖φ_X‖ ≤ ‖φ_Q‖ + ‖φ_X - φ_Q‖ := norm_le_norm_add_norm_sub' φ_X φ_Q
  have hsum_ed : e₀ + δ = η := by dsimp only [η, δ]; ring
  change ‖φ_X‖ ≤ η
  linarith

/-- **Appendix D.1 Auxiliary Result (Uniform contraction in unscaled frequency `t`)**:
for every `u₀ > 0` and `k > 0`, there exist `η ∈ (0, 1)` and `m₁ ≥ 2` such that for all `m ≥ m₁`
and `u₀ * √m ≤ |t| ≤ √(k * m * log m)`, `‖E_{H_m}[e^{it C_m}]‖ ≤ η`. -/
theorem norm_charFun_llrBlock_contraction (C : BinaryCovertDMC Y Z)
    {u₀ k : ℝ} (hu₀ : 0 < u₀) (hk : 0 < k) :
    ∃ (η : ℝ) (m₁ : ℕ), η ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 ≤ m₁ ∧
      ∀ (m : ℕ) (hm : 0 < m), m₁ ≤ m →
        ∀ t : ℝ, u₀ * Real.sqrt (m : ℝ) ≤ |t| →
          |t| ≤ Real.sqrt (k * (m : ℝ) * Real.log (m : ℝ)) →
            ‖∑ z : Fin m → Z,
                ((midpointBlockPMF C m hm z).toReal : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ) * (llrBlock C m hm z : ℂ))‖ ≤ η := by
  obtain ⟨η, m₁, hη_mem, hm₁_ge2, hcontr⟩ :=
    norm_charFun_scaledLLRBlock_contraction C hu₀ hk
  refine ⟨η, m₁, hη_mem, hm₁_ge2, fun m hm hm_ge t ht_lo ht_hi ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hu_lo : u₀ ≤ |t / Real.sqrt (m : ℝ)| := by
    rwa [abs_div, abs_of_pos hsqrt_pos, le_div_iff₀ hsqrt_pos]
  have hu_hi : |t / Real.sqrt (m : ℝ)| ≤ Real.sqrt (k * Real.log (m : ℝ)) := by
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
    refine ht_hi.trans_eq ?_
    rw [show k * (m : ℝ) * Real.log (m : ℝ) = (k * Real.log (m : ℝ)) * (m : ℝ) by ring,
      Real.sqrt_mul (mul_nonneg hk.le (Real.log_nonneg (by exact_mod_cast hm)))]
  rw [sum_midpointBlockPMF_cexp_rescale C hm t]
  exact hcontr m hm hm_ge _ hu_lo hu_hi

end AppendixD1

end Papers.arxiv_2609_24675

end
