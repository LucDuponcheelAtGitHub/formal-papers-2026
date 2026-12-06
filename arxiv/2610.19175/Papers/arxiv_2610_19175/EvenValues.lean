/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Even and Odd Integer Values
of the Secondary Zeta Function", arXiv:2610.19175v1, https://arxiv.org/abs/2610.19175v1.
Copyright (c) 2026 Artur Kawalec, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Papers.arxiv_2610_19175.Defs

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Papers.arxiv_2610_19175.DigammaSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Even Integer Values of the Secondary Zeta Function

This module formalizes Section 2 of Artur Kawalec, *Even and Odd Integer Values of the Secondary
Zeta Function* (`arXiv:2610.19175v1`), establishing:

* Unconditional strict positivity, evenness, $C^\infty$-smoothness, and logarithmic derivative
  identities for $\xi(x + \tfrac{1}{2})/\xi(\tfrac{1}{2})$ and
  $L(x) = \log(\xi(x + \tfrac{1}{2})/\xi(\tfrac{1}{2}))$ on $\mathbb{R}$, with vanishing of
  all odd derivatives at $x = 0$ ($s = \tfrac{1}{2}$).
* The expansions $L'(x) = \sum_{\gamma > 0} \frac{2x}{\gamma^2 + x^2}$,
  $L(x) = \sum_{\gamma > 0} \log(1 + x^2/\gamma^2)$,
  $\xi(x + \tfrac{1}{2})/\xi(\tfrac{1}{2}) = \prod_{\gamma > 0}(1 + x^2/\gamma^2)$, and
  $L(x) = \sum_{m=1}^\infty (-1)^{m+1} \frac{Z(2m)}{m} x^{2m}$ for $|x| < \gamma_1$.
* Central derivative formula
  $Z(2m) = \frac{(-1)^{m+1}}{2(2m-1)!} L^{(2m)}(0) = \frac{(-1)^{m+1}}{2(2m-1)!}
  \left.\frac{\mathrm{d}^{2m}}{\mathrm{d}s^{2m}}\log\xi(s)\right|_{s=1/2}$
  and Voros's functional-equation identity in terms of $D_{2m}$, $\zeta(2m)$, and
  `dirichletBeta (2 * m)`.

All unconditional properties and `*_of_rh` conditional companions are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), while the unconditionalized headline theorems
discharge `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2610_19175

/-! ### 1. Unconditional positivity, parity, smoothness, and derivatives of `L(x)` -/

/-- `riemannXi` does not vanish anywhere on the real axis. -/
theorem riemannXi_ofReal_ne_zero (x : ℝ) : riemannXi (x : ℂ) ≠ 0 := by
  rw [riemannXi_def]
  exact mul_ne_zero (by norm_num) (Complex.zetaEntireCompletion_ne_zero_of_real x)

/-- The real part of `riemannXi` does not vanish on the real axis. -/
theorem riemannXi_ofReal_re_ne_zero (x : ℝ) : (riemannXi (x : ℂ)).re ≠ 0 := fun hre ↦
  riemannXi_ofReal_ne_zero x (Complex.ext hre (riemannXi_ofReal_im_eq_zero x))

/-- `riemannXi` is strictly positive along the entire real axis. -/
theorem riemannXi_ofReal_pos (x : ℝ) : 0 < (riemannXi (x : ℂ)).re := by
  let f : ℝ → ℝ := fun t ↦ (riemannXi (t : ℂ)).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (continuous_riemannXi.comp Complex.continuous_ofReal)
  have hf_half : 0 < f (1 / 2 : ℝ) := by simpa [f] using riemannXi_half_re_pos
  by_contra hle; push Not at hle
  have hx_lt : f x < 0 := lt_of_le_of_ne hle (riemannXi_ofReal_re_ne_zero x)
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ Set.range f := by
    rcases le_or_gt x (1 / 2 : ℝ) with hle' | hgt'
    · exact Set.image_subset_range f _ (intermediate_value_Icc hle' hf_cont.continuousOn
      ⟨hx_lt.le, hf_half.le⟩)
    · exact Set.image_subset_range f _ (intermediate_value_Icc' hgt'.le hf_cont.continuousOn
      ⟨hx_lt.le, hf_half.le⟩)
  exact riemannXi_ofReal_re_ne_zero t ht

/-- Embedding `xiRatio x` into `ℂ` recovers `riemannXi (x + 1/2) / riemannXi (1/2)`. -/
theorem ofReal_xiRatio (x : ℝ) :
    ((xiRatio x : ℝ) : ℂ) = riemannXi ((x : ℂ) + 1 / 2) / riemannXi (1 / 2) := by
  have hreal : ∀ t : ℝ, (((riemannXi (t : ℂ)).re : ℝ) : ℂ) = riemannXi (t : ℂ) := fun t ↦
    Complex.ext rfl (riemannXi_ofReal_im_eq_zero t).symm
  have h1 := hreal (x + 1 / 2); push_cast at h1
  have h2 := hreal (1 / 2); push_cast at h2; rw [xiRatio_def, Complex.ofReal_div, h1, h2]

/-- `xiRatio x` is strictly positive for every `x : ℝ`. -/
theorem xiRatio_pos (x : ℝ) : 0 < xiRatio x := by
  rw [xiRatio_def]
  have hnum : 0 < (riemannXi ((x : ℂ) + 1 / 2)).re := by
    have h := riemannXi_ofReal_pos (x + 1 / 2); push_cast at h; exact h
  exact div_pos hnum riemannXi_half_re_pos

/-- Normalization `xiRatio 0 = 1`. -/
@[simp] theorem xiRatio_zero : xiRatio 0 = 1 := by
  rw [xiRatio_def, Complex.ofReal_zero, zero_add]; exact div_self riemannXi_half_re_pos.ne'

/-- Normalization `centeredLogXi 0 = 0`. -/
@[simp] theorem centeredLogXi_zero : centeredLogXi 0 = 0 := by
  rw [centeredLogXi_def, xiRatio_zero, Real.log_one]

/-- Evenness `xiRatio (-x) = xiRatio x`. -/
theorem xiRatio_neg (x : ℝ) : xiRatio (-x) = xiRatio x := by
  rw [xiRatio_def, xiRatio_def]
  have hsub : ((-x : ℝ) : ℂ) + 1 / 2 = 1 - ((x : ℂ) + 1 / 2) := by push_cast; ring
  rw [hsub, riemannXi_one_sub]

/-- Evenness `centeredLogXi (-x) = centeredLogXi x`. -/
theorem centeredLogXi_neg (x : ℝ) : centeredLogXi (-x) = centeredLogXi x := by
  rw [centeredLogXi_def, centeredLogXi_def, xiRatio_neg]

/-- `xiRatio` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_xiRatio : ContDiff ℝ (⊤ : WithTop ℕ∞) xiRatio := by
  have hξ_real : ContDiff ℝ (⊤ : WithTop ℕ∞) riemannXi :=
    ContDiff.restrict_scalars ℝ (analyticOnNhd_riemannXi.contDiff (n := (⊤ : WithTop ℕ∞)))
  have hshift : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : ℝ ↦ (x : ℂ) + 1 / 2) :=
    (Complex.ofRealCLM.contDiff).add contDiff_const
  have hcomp : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : ℝ ↦ (riemannXi ((x : ℂ) + 1 / 2)).re) :=
    Complex.reCLM.contDiff.comp (hξ_real.comp hshift)
  rw [show xiRatio = fun x : ℝ ↦ (riemannXi ((x : ℂ) + 1 / 2)).re * ((riemannXi (1 / 2)).re)⁻¹
    from funext fun x ↦ by rw [xiRatio_def, div_eq_mul_inv]]
  exact hcomp.mul contDiff_const

/-- `centeredLogXi` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_centeredLogXi : ContDiff ℝ (⊤ : WithTop ℕ∞) centeredLogXi :=
  ContDiff.log contDiff_xiRatio (fun x ↦ (xiRatio_pos x).ne')

private lemma hasDerivAt_xiRatio (x : ℝ) :
    HasDerivAt xiRatio ((deriv riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re) x := by
  have hshift : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + 1 / 2) (1 : ℂ) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (1 / 2 : ℂ)
  have hξ : HasDerivAt (fun t : ℝ ↦ riemannXi ((t : ℂ) + 1 / 2)) (deriv riemannXi ((x : ℂ) + 1 /
    2)) x := by
    simpa [Function.comp_def] using (differentiable_riemannXi.differentiableAt.hasDerivAt).scomp x
      hshift
  rw [show xiRatio = fun t : ℝ ↦ (riemannXi ((t : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re from
    funext xiRatio_def]
  simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hξ).div_const
    (riemannXi (1 / 2)).re

/-- `HasDerivAt` for `centeredLogXi` in terms of `logDeriv riemannXi`. -/
theorem hasDerivAt_centeredLogXi (x : ℝ) :
    HasDerivAt centeredLogXi (logDeriv riemannXi ((x : ℂ) + 1 / 2)).re x := by
  refine ((hasDerivAt_xiRatio x).log (xiRatio_pos x).ne').congr_deriv ?_
  rw [xiRatio_def, logDeriv_apply, div_div_div_cancel_right₀ riemannXi_half_re_pos.ne']
  have him : (riemannXi ((x : ℂ) + 1 / 2)).im = 0 := by
    have h := riemannXi_ofReal_im_eq_zero (x + 1 / 2); push_cast at h; exact h
  have hreal_eq : riemannXi ((x : ℂ) + 1 / 2) = (((riemannXi ((x : ℂ) + 1 / 2)).re : ℝ) : ℂ) :=
    Complex.ext rfl him
  conv_rhs => rw [hreal_eq, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]

/-- Derivative formula $L'(x) = \mathrm{Re}(\xi'(x + \tfrac{1}{2}) / \xi(x + \tfrac{1}{2}))$. -/
theorem deriv_centeredLogXi (x : ℝ) : deriv centeredLogXi x =
      (deriv riemannXi ((x : ℂ) + 1 / 2) / riemannXi ((x : ℂ) + 1 / 2)).re :=
  (hasDerivAt_centeredLogXi x).deriv

/-- Complexification of `deriv centeredLogXi x` equals `logDeriv riemannXi (x + 1/2)`. -/
theorem ofReal_deriv_centeredLogXi (x : ℝ) :
    ((deriv centeredLogXi x : ℝ) : ℂ) = logDeriv riemannXi ((x : ℂ) + 1 / 2) := by
  have h_eq : ((xiRatio x : ℝ) : ℂ) * riemannXi (1 / 2) = riemannXi ((x : ℂ) + 1 / 2) := by
    rw [ofReal_xiRatio, div_mul_cancel₀ _ riemannXi_half_ne_zero]
  have hd1 : HasDerivAt (fun t : ℝ ↦ ((xiRatio t : ℝ) : ℂ) * riemannXi (1 / 2)) (((deriv xiRatio x
    : ℝ) : ℂ) * riemannXi (1 / 2)) x := by
    rw [(hasDerivAt_xiRatio x).deriv]
    exact ((hasDerivAt_xiRatio x).ofReal_comp).mul_const (riemannXi (1 / 2))
  have hd2 : HasDerivAt (fun t : ℝ ↦ riemannXi ((t : ℂ) + 1 / 2)) (deriv riemannXi ((x : ℂ) + 1 /
    2)) x := by
    have hshift : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + 1 / 2) (1 : ℂ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (1 / 2 : ℂ)
    simpa [Function.comp_def] using (differentiable_riemannXi.differentiableAt.hasDerivAt).scomp x
      hshift
  have hcongr : (fun t : ℝ ↦ ((xiRatio t : ℝ) : ℂ) * riemannXi (1 / 2)) = (fun t : ℝ ↦ riemannXi
    ((t : ℂ) + 1 / 2)) :=
    funext fun t ↦ by rw [ofReal_xiRatio, div_mul_cancel₀ _ riemannXi_half_ne_zero]
  rw [hcongr] at hd1; have hdiv : ((deriv xiRatio x : ℝ) : ℂ) / ((xiRatio x : ℝ) : ℂ) =
      deriv riemannXi ((x : ℂ) + 1 / 2) / riemannXi ((x : ℂ) + 1 / 2) := by
    rw [← hd1.unique hd2, ← h_eq, mul_div_mul_right _ _ riemannXi_half_ne_zero]
  have hlog : deriv centeredLogXi x = deriv xiRatio x / xiRatio x := by
    rw [show centeredLogXi = fun t : ℝ ↦ Real.log (xiRatio t) from funext centeredLogXi_def,
      deriv.log (hasDerivAt_xiRatio x).differentiableAt (xiRatio_pos x).ne']
  rw [hlog, Complex.ofReal_div, hdiv, logDeriv_apply]

private lemma iteratedDeriv_neg_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) f) (hf : ∀ x : ℝ, f (-x) = f x) (k : ℕ)
      (x : ℝ) :
    iteratedDeriv k f (-x) = (-1 : ℝ) ^ k • iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simp [hf x]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (ContDiff.differentiable_iteratedDeriv k hf_smooth (by simp)).differentiableAt
    have hd := deriv_comp_neg (iteratedDeriv k f) x
    have hd2 : deriv (fun t : ℝ ↦ (-1 : ℝ) ^ k • iteratedDeriv k f t) x = (-1 : ℝ) ^ k • deriv
      (iteratedDeriv k f) x := deriv_const_smul ((-1 : ℝ) ^ k) hdiff
    rw [funext ih, hd2] at hd
    calc deriv (iteratedDeriv k f) (-x) = -(-deriv (iteratedDeriv k f) (-x)) := (neg_neg _).symm
      _ = -((-1 : ℝ) ^ k • deriv (iteratedDeriv k f) x) := by rw [← hd]
      _ = (-1 : ℝ) ^ (k + 1) • deriv (iteratedDeriv k f) x := by simp [pow_succ', neg_smul]

/-- Every odd-order derivative of `centeredLogXi` vanishes at `0`. -/
theorem iteratedDeriv_centeredLogXi_odd_zero (n : ℕ) :
    iteratedDeriv (2 * n + 1) centeredLogXi 0 = 0 := by
  have h := iteratedDeriv_neg_of_even contDiff_centeredLogXi centeredLogXi_neg (2 * n + 1) 0
  simp only [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
    neg_smul, one_smul] at h; linarith

/-- Every odd-order complex derivative of `riemannXi` vanishes at `1 / 2`. -/
theorem iteratedDeriv_riemannXi_odd_half_zero (n : ℕ) :
    iteratedDeriv (2 * n + 1) riemannXi (1 / 2) = 0 := by
  let g : ℝ → ℂ := fun t ↦ riemannXi ((t : ℂ) + 1 / 2)
  have hg_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) g :=
    (ContDiff.restrict_scalars ℝ (analyticOnNhd_riemannXi.contDiff (n := (⊤ : WithTop ℕ∞)))).comp
      ((Complex.ofRealCLM.contDiff).add contDiff_const)
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    dsimp [g]; have hsub : ((-t : ℝ) : ℂ) + 1 / 2 = 1 - ((t : ℂ) + 1 / 2) := by push_cast; ring
    rw [hsub, riemannXi_one_sub]
  have hiter : ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k g t = iteratedDeriv k riemannXi ((t : ℂ) + 1 / 2) := by
    intro k; induction k with
    | zero => intro t; simp [g]
    | succ k ih =>
      intro t; rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
      have hdiff : Differentiable ℂ (iteratedDeriv k riemannXi) :=
        ContDiff.differentiable_iteratedDeriv k (analyticOnNhd_riemannXi.contDiff (n := (⊤ :
          WithTop ℕ∞))) (by simp)
      have hshift : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + 1 / 2) (1 : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (1 / 2 : ℂ)
      simpa [Function.comp_def] using ((hdiff.differentiableAt.hasDerivAt).scomp t hshift).deriv
  have hodd : iteratedDeriv (2 * n + 1) g 0 = 0 := by
    have h := iteratedDeriv_neg_of_even hg_smooth hg_even (2 * n + 1) 0
    simp only [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
      neg_smul, one_smul] at h
    have h2 : (2 : ℂ) * iteratedDeriv (2 * n + 1) g 0 = 0 := by
      calc (2 : ℂ) * iteratedDeriv (2 * n + 1) g 0
          = iteratedDeriv (2 * n + 1) g 0 - -iteratedDeriv (2 * n + 1) g 0 := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  simpa [hiter (2 * n + 1) 0] using hodd

/-! ### 2. Centered product and series expansions under RH -/

private lemma zetaZeroVal_re_eq_half (hRH : RiemannHypothesis) (j : Complex.ZetaZeroIdx) :
    (Complex.zetaZeroVal j).re = 1 / 2 := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip j
  have hne1 : Complex.zetaZeroVal j ≠ 1 := fun h ↦ by simp [h] at hstrip
  have hζ0 : riemannZeta (Complex.zetaZeroVal j) = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hne1).mp
      (Complex.zetaEntireCompletion_zetaZeroVal j)
  have hntriv : ¬∃ n : ℕ, Complex.zetaZeroVal j = -2 * (n + 1 : ℂ) := by
    rintro ⟨n, h⟩; have hre := congrArg Complex.re h
    simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, add_re, natCast_re, one_re,
      zero_mul, sub_zero] at hre
    linarith [hstrip.1, Nat.cast_nonneg (α := ℝ) n]
  exact hRH _ hζ0 hntriv hne1

private lemma zetaZeroVal_eq_half_add_ordinate
    (hRH : RiemannHypothesis) (i : Complex.UpperHalfZetaZeroIdx) :
    Complex.zetaZeroVal i.1 = 1 / 2 + (zeroOrdinate i : ℂ) * I :=
  Complex.ext (by simp [zetaZeroVal_re_eq_half hRH i.1]) (by simp [zeroOrdinate_def])

private lemma zetaZeroVal_zetaZeroConj_eq_one_sub (hRH : RiemannHypothesis)
    (j : Complex.ZetaZeroIdx) :
    Complex.zetaZeroVal (Complex.zetaZeroConj j) = 1 - Complex.zetaZeroVal j := by
  rw [Complex.zetaZeroVal_zetaZeroConj]
  exact Complex.ext (by simp [zetaZeroVal_re_eq_half hRH j]; ring) (by simp)

private noncomputable def zetaZeroIdxEquivPosSum :
    Complex.UpperHalfZetaZeroIdx ⊕ Complex.UpperHalfZetaZeroIdx ≃ Complex.ZetaZeroIdx where
  toFun | Sum.inl i => i.1 | Sum.inr i => Complex.zetaZeroConj i.1
  invFun j :=
    if h : 0 < (Complex.zetaZeroVal j).im then Sum.inl ⟨j, h⟩
    else Sum.inr ⟨Complex.zetaZeroConj.symm j, by
      have hne := (Complex.zetaZeroVal_mem_criticalStrip j).2.2
      have hlt : (Complex.zetaZeroVal j).im < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      have hv := Complex.zetaZeroVal_zetaZeroConj (Complex.zetaZeroConj.symm j)
      rw [Complex.zetaZeroConj.apply_symm_apply] at hv
      have him := congrArg Complex.im hv; simp only [conj_im] at him; linarith⟩
  left_inv x := by
    rcases x with i | i
    · dsimp only; split_ifs with h
      · exact rfl
      · exact absurd i.2 h
    · have him : ¬ 0 < (Complex.zetaZeroVal (Complex.zetaZeroConj i.1)).im := by
        rw [zetaZeroVal_zetaZeroConj, Complex.conj_im]; linarith [i.2]
      dsimp only; split_ifs
      exact congrArg Sum.inr (Subtype.ext (Complex.zetaZeroConj.symm_apply_apply i.1))
  right_inv j := by
    dsimp only; split_ifs
    · rfl
    · exact Complex.zetaZeroConj.apply_symm_apply j

@[simp] private lemma zetaZeroIdxEquivPosSum_inl (i : Complex.UpperHalfZetaZeroIdx) :
    zetaZeroIdxEquivPosSum (Sum.inl i) = i.1 := rfl

@[simp] private lemma zetaZeroIdxEquivPosSum_inr (i : Complex.UpperHalfZetaZeroIdx) :
    zetaZeroIdxEquivPosSum (Sum.inr i) = Complex.zetaZeroConj i.1 := rfl

private lemma logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion (s : ℂ) :
    logDeriv riemannXi s = logDeriv TauCeti.LFunctions.zetaEntireCompletion s := by
  rw [logDeriv_apply, logDeriv_apply,
    show riemannXi = fun z : ℂ ↦ (1 / 2 : ℂ) * TauCeti.LFunctions.zetaEntireCompletion z from
      funext riemannXi_def,
    deriv_const_mul _ TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableAt,
    mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℂ) ≠ 0)]

private lemma inv_sub_add_inv_add_ordinate {x γ : ℝ} (hγ : 0 < γ) :
    (((x : ℂ) + 1 / 2) - (1 / 2 + (γ : ℂ) * I))⁻¹ + (((x : ℂ) + 1 / 2) - (1 / 2 - (γ : ℂ) * I))⁻¹
      = (2 * (x : ℂ)) / ((γ : ℂ) ^ 2 + (x : ℂ) ^ 2) := by
  have hsub1 : ((x : ℂ) + 1 / 2) - (1 / 2 + (γ : ℂ) * I) = (x : ℂ) - (γ : ℂ) * I := by ring
  have hsub2 : ((x : ℂ) + 1 / 2) - (1 / 2 - (γ : ℂ) * I) = (x : ℂ) + (γ : ℂ) * I := by ring
  have hden_ne : (γ : ℂ) ^ 2 + (x : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : 0 < γ ^ 2 + x ^ 2).ne'
  have hprod : ((x : ℂ) - (γ : ℂ) * I) * ((x : ℂ) + (γ : ℂ) * I) = (γ : ℂ) ^ 2 + (x : ℂ) ^ 2 := by
    calc ((x : ℂ) - (γ : ℂ) * I) * ((x : ℂ) + (γ : ℂ) * I)
        = (x : ℂ) ^ 2 - (γ : ℂ) ^ 2 * I ^ 2 := by ring
      _ = (γ : ℂ) ^ 2 + (x : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [hsub1, hsub2, inv_add_inv (left_ne_zero_of_mul (hprod ▸ hden_ne)) (right_ne_zero_of_mul
    (hprod ▸ hden_ne)), hprod]; ring

private noncomputable def zetaZeroPairTerm (x : ℝ) (j : Complex.ZetaZeroIdx) : ℂ :=
  (((x : ℂ) + 1 / 2) - Complex.zetaZeroVal j)⁻¹ + (((x : ℂ) + 1 / 2) - (1 - Complex.zetaZeroVal
    j))⁻¹

/-- Under RH (explicit hypothesis form),
$L'(x) = \sum_{\gamma > 0} \frac{2x}{\gamma^2 + x^2}$. -/
theorem deriv_centeredLogXi_eq_tsum_of_rh (hRH : RiemannHypothesis) (x : ℝ) :
    deriv centeredLogXi x =
      ∑' i : Complex.UpperHalfZetaZeroIdx, 2 * x / ((zeroOrdinate i) ^ 2 + x ^ 2) := by
  have hξ_ne : TauCeti.LFunctions.zetaEntireCompletion ((x : ℂ) + 1 / 2) ≠ 0 := by
    have h0 := riemannXi_ofReal_ne_zero (x + 1 / 2)
    rw [riemannXi_def] at h0; push_cast at h0; exact right_ne_zero_of_mul h0
  have hsum_sum : Summable (fun y ↦ zetaZeroPairTerm x (zetaZeroIdxEquivPosSum y)) :=
    (Equiv.summable_iff zetaZeroIdxEquivPosSum).mpr (Complex.summable_zetaZero_pair hξ_ne)
  have hsum_inl : Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ zetaZeroPairTerm x i.1) := by
    simpa only [Function.comp_def, zetaZeroIdxEquivPosSum_inl] using
      hsum_sum.comp_injective Sum.inl_injective
  have hsum_inr :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
        zetaZeroPairTerm x (Complex.zetaZeroConj i.1)) := by
    simpa only [Function.comp_def, zetaZeroIdxEquivPosSum_inr] using
      hsum_sum.comp_injective Sum.inr_injective
  have htsum_split : ∑' j : Complex.ZetaZeroIdx, zetaZeroPairTerm x j =
      (∑' i : Complex.UpperHalfZetaZeroIdx, zetaZeroPairTerm x i.1) +
        (∑' i : Complex.UpperHalfZetaZeroIdx, zetaZeroPairTerm x (Complex.zetaZeroConj i.1)) := by
    rw [← zetaZeroIdxEquivPosSum.tsum_eq (zetaZeroPairTerm x), hsum_inl.tsum_sum hsum_inr]; rfl
  have hterm_eq : ∀ i : Complex.UpperHalfZetaZeroIdx,
      zetaZeroPairTerm x i.1 =
        (2 * (x : ℂ)) / ((zeroOrdinate i : ℂ) ^ 2 + (x : ℂ) ^ 2) := fun i ↦ by
    have hval := zetaZeroVal_eq_half_add_ordinate hRH i; have h1sub : 1 - (1 / 2 + (zeroOrdinate i
      : ℂ) * I) = 1 / 2 - (zeroOrdinate i : ℂ) * I := by ring
    dsimp [zetaZeroPairTerm]; rw [hval, h1sub]
    exact inv_sub_add_inv_add_ordinate (zeroOrdinate_pos i)
  have hterm_conj : ∀ i : Complex.UpperHalfZetaZeroIdx,
      zetaZeroPairTerm x (Complex.zetaZeroConj i.1) = zetaZeroPairTerm x i.1 := fun i ↦ by
    dsimp [zetaZeroPairTerm]
    rw [zetaZeroVal_zetaZeroConj_eq_one_sub hRH i.1, sub_sub_cancel, add_comm]
  have hlogderiv : logDeriv riemannXi ((x : ℂ) + 1 / 2) =
      ∑' i : Complex.UpperHalfZetaZeroIdx,
        (2 * (x : ℂ)) / ((zeroOrdinate i : ℂ) ^ 2 + (x : ℂ) ^ 2) := by
    calc logDeriv riemannXi ((x : ℂ) + 1 / 2)
        = (1 / 2 : ℂ) * ∑' j : Complex.ZetaZeroIdx, zetaZeroPairTerm x j := by
          rw [logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion,
            Complex.logDeriv_zetaEntireCompletion_eq_half_tsum hξ_ne]; rfl
      _ = (1 / 2 : ℂ) *
            ((∑' i : Complex.UpperHalfZetaZeroIdx, zetaZeroPairTerm x i.1) +
              (∑' i : Complex.UpperHalfZetaZeroIdx, zetaZeroPairTerm x i.1)) := by
          rw [htsum_split, tsum_congr hterm_conj]
      _ = ∑' i : Complex.UpperHalfZetaZeroIdx, zetaZeroPairTerm x i.1 := by
          rw [← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
      _ = ∑' i : Complex.UpperHalfZetaZeroIdx,
            (2 * (x : ℂ)) / ((zeroOrdinate i : ℂ) ^ 2 + (x : ℂ) ^ 2) :=
          tsum_congr hterm_eq
  have hre := congrArg Complex.re hlogderiv
  rw [Complex.re_tsum (hsum_inl.congr hterm_eq), ← (hasDerivAt_centeredLogXi x).deriv] at hre
  refine hre.trans (tsum_congr fun i ↦ ?_)
  have hreal_term : (2 * (x : ℂ)) / ((zeroOrdinate i : ℂ) ^ 2 + (x : ℂ) ^ 2) = (((2 * x /
    ((zeroOrdinate i) ^ 2 + x ^ 2) : ℝ)) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_add, Complex.ofReal_pow]
  rw [hreal_term, Complex.ofReal_re]

/-- $L'(x) = \sum_{\gamma > 0} \frac{2x}{\gamma^2 + x^2}$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem deriv_centeredLogXi_eq_tsum (x : ℝ) :
    deriv centeredLogXi x =
      ∑' i : Complex.UpperHalfZetaZeroIdx, 2 * x / ((zeroOrdinate i) ^ 2 + x ^ 2) :=
  deriv_centeredLogXi_eq_tsum_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero x

private lemma hasDerivAt_singleZeroLog_real {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ singleZeroLog γ z) (2 * t / (γ ^ 2 + t ^ 2)) t := by
  have hd_inner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2 / γ ^ 2) (2 * t / γ ^ 2) t := by
    simpa using ((hasDerivAt_pow 2 t).div_const (γ ^ 2)).const_add 1
  refine (hd_inner.log (by positivity : (1 + t ^ 2 / γ ^ 2) ≠ 0)).congr_deriv ?_
  field_simp [(sq_pos_of_pos hγ).ne']

private lemma abs_two_mul_div_sq_add_sq_le {γ y R : ℝ} (hγ : 0 < γ) (hy : |y| ≤ R) :
    |2 * y / (γ ^ 2 + y ^ 2)| ≤ (2 * R) * γ ^ (-2 : ℝ) := by
  have hR : 0 ≤ R := (abs_nonneg y).trans hy
  have hden_ge : γ ^ 2 ≤ γ ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
  rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (by positivity : 0 < γ ^ 2 + y ^ 2)]
  calc 2 * |y| / (γ ^ 2 + y ^ 2) ≤ 2 * R / γ ^ 2 := by gcongr
    _ = (2 * R) * γ ^ (-2 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg hγ.le, Real.rpow_two]

/-- Summability of `singleZeroLog (zeroOrdinate i) x` for every `x : ℝ`. -/
theorem summable_singleZeroLog (x : ℝ) :
    Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ singleZeroLog (zeroOrdinate i) x) := by
  have hu :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
        (2 * (|x| + 1)) * (zeroOrdinate i) ^ (-2 : ℝ)) :=
    (summable_zeroOrdinate_rpow (by norm_num : (1 : ℝ) < 2)).mul_left _
  refine summable_of_summable_hasFDerivAt_of_isPreconnected hu Metric.isOpen_ball (convex_ball 0
    (|x| + 1)).isPreconnected (fun i y _ ↦ (hasDerivAt_singleZeroLog_real (zeroOrdinate_pos i)
    y).hasFDerivAt) (fun i y hy ↦ ?_) (Metric.mem_ball_self (by positivity)) (by simp
    [singleZeroLog_def, summable_zero]) (Metric.mem_ball.mpr (by simp))
  have hy_lt : |y| ≤ |x| + 1 :=
    (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy : |y| < |x| + 1).le
  have hbound := abs_two_mul_div_sq_add_sq_le (zeroOrdinate_pos i) hy_lt
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (Real.rpow_nonneg
    (zeroOrdinate_pos i).le _)) fun v ↦ ?_
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg v)).trans_eq (mul_comm _ _)

private lemma hasDerivAt_tsum_singleZeroLog (z : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' i : Complex.UpperHalfZetaZeroIdx, singleZeroLog (zeroOrdinate i) t)
      (∑' i : Complex.UpperHalfZetaZeroIdx, 2 * z / ((zeroOrdinate i) ^ 2 + z ^ 2)) z := by
  let R : ℝ := |z| + 1; have hR : 0 < R := by positivity
  have hu :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ (2 * R) * (zeroOrdinate i) ^ (-2 : ℝ)) :=
    (summable_zeroOrdinate_rpow (by norm_num : (1 : ℝ) < 2)).mul_left _
  refine hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball 0 R).isPreconnected
    (fun i y _ ↦ hasDerivAt_singleZeroLog_real (zeroOrdinate_pos i) y) (fun i y hy ↦ ?_)
    (Metric.mem_ball_self hR) (by simp [singleZeroLog_def, summable_zero]) (Metric.mem_ball.mpr
    (by simp [R]))
  have hy_lt : |y| ≤ R := (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy : |y| < R).le
  rw [Real.norm_eq_abs]; exact abs_two_mul_div_sq_add_sq_le (zeroOrdinate_pos i) hy_lt

/-- Under RH (explicit hypothesis form),
$L(x) = \sum_{\gamma > 0} \log(1 + x^2 / \gamma^2)$ for all $x \in \mathbb{R}$. -/
theorem centeredLogXi_eq_tsum_singleZeroLog_of_rh (hRH : RiemannHypothesis) (x : ℝ) :
    centeredLogXi x =
      ∑' i : Complex.UpperHalfZetaZeroIdx, singleZeroLog (zeroOrdinate i) x := by
  let S : ℝ → ℝ := fun z ↦ ∑' i : Complex.UpperHalfZetaZeroIdx, singleZeroLog (zeroOrdinate i) z
  have hdiff : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ centeredLogXi t - S t) 0 z := fun z ↦ by
    have hdL : HasDerivAt centeredLogXi
        (∑' i : Complex.UpperHalfZetaZeroIdx, 2 * z / ((zeroOrdinate i) ^ 2 + z ^ 2)) z := by
      rw [← deriv_centeredLogXi_eq_tsum_of_rh hRH z]
      exact (contDiff_centeredLogXi.differentiable (by decide)).differentiableAt.hasDerivAt
    simpa [Pi.sub_apply] using HasDerivAt.fun_sub hdL (hasDerivAt_tsum_singleZeroLog z)
  have hconst := is_const_of_deriv_eq_zero (fun z ↦ (hdiff z).differentiableAt) (fun z ↦ (hdiff
    z).deriv) x 0
  have hS0 : S 0 = 0 := by simp [S, singleZeroLog_def]
  linarith [centeredLogXi_zero]

/-- $L(x) = \sum_{\gamma > 0} \log(1 + x^2 / \gamma^2)$ for all $x \in \mathbb{R}$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem centeredLogXi_eq_tsum_singleZeroLog (x : ℝ) :
    centeredLogXi x =
      ∑' i : Complex.UpperHalfZetaZeroIdx, singleZeroLog (zeroOrdinate i) x :=
  centeredLogXi_eq_tsum_singleZeroLog_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero x

/-- Centered Hadamard product `\label{eq:centeredproduct}` in `HasProd` form (explicit RH
hypothesis form). -/
theorem hasProd_xiRatio_of_rh (hRH : RiemannHypothesis) (x : ℝ) :
    HasProd
      (fun i : Complex.UpperHalfZetaZeroIdx ↦ 1 + x ^ 2 / (zeroOrdinate i) ^ 2)
      (xiRatio x) := by
  have hsum :
      HasSum (fun i : Complex.UpperHalfZetaZeroIdx ↦ singleZeroLog (zeroOrdinate i) x)
        (centeredLogXi x) := by
    rw [centeredLogXi_eq_tsum_singleZeroLog_of_rh hRH x]; exact (summable_singleZeroLog x).hasSum
  have hexp := hsum.rexp; rw [centeredLogXi_def, Real.exp_log (xiRatio_pos x)] at hexp
  refine hexp.congr_fun fun i ↦ ?_
  dsimp only [Function.comp_def]; rw [singleZeroLog_def, Real.exp_log (by positivity)]

/-- Centered Hadamard product `\label{eq:centeredproduct}` in `HasProd` form (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem hasProd_xiRatio (x : ℝ) :
    HasProd
      (fun i : Complex.UpperHalfZetaZeroIdx ↦ 1 + x ^ 2 / (zeroOrdinate i) ^ 2)
      (xiRatio x) :=
  hasProd_xiRatio_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero x

/-- Centered Hadamard product `\label{eq:centeredproduct}` (explicit RH hypothesis form):
$\xi(x + \tfrac{1}{2}) / \xi(\tfrac{1}{2}) = \prod_{\gamma > 0}(1 + x^2/\gamma^2)$. -/
theorem xiRatio_eq_tprod_of_rh (hRH : RiemannHypothesis) (x : ℝ) :
    xiRatio x = ∏' i : Complex.UpperHalfZetaZeroIdx, (1 + x ^ 2 / (zeroOrdinate i) ^ 2) :=
  (hasProd_xiRatio_of_rh hRH x).tprod_eq.symm

/-- Centered Hadamard product `\label{eq:centeredproduct}`:
$\xi(x + \tfrac{1}{2}) / \xi(\tfrac{1}{2}) = \prod_{\gamma > 0}(1 + x^2/\gamma^2)$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem xiRatio_eq_tprod (x : ℝ) :
    xiRatio x = ∏' i : Complex.UpperHalfZetaZeroIdx, (1 + x ^ 2 / (zeroOrdinate i) ^ 2) :=
  xiRatio_eq_tprod_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero x

private lemma hasSum_singleZeroLog_even_power {γ x : ℝ} (hγ : 0 < γ) (hx : |x| < γ) :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ (m + 2) * (x ^ (2 * (m + 1)) / (((m + 1 : ℕ) : ℝ) * γ ^ (2 * (m + 1)))))
        (singleZeroLog γ x) := by
  let u : ℝ := x ^ 2 / γ ^ 2; have hu_lt : u < 1 := by
    rw [div_lt_one (sq_pos_of_pos hγ)]; exact sq_lt_sq.mpr (by rwa [abs_of_pos hγ])
  have habs : |-u| < 1 := by rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ u)]; exact hu_lt
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (-1 : ℝ)
  have hrhs : (-1 : ℝ) * -Real.log (1 - -u) = singleZeroLog γ x := by
    rw [neg_one_mul, neg_neg, sub_neg_eq_add, singleZeroLog_def]
  rw [hrhs] at hlog; refine hlog.congr_fun fun m ↦ ?_
  have hu_pow : u ^ (m + 1) = x ^ (2 * (m + 1)) / γ ^ (2 * (m + 1)) := by
    dsimp [u]; rw [div_pow, ← pow_mul, ← pow_mul]
  conv_rhs => rw [neg_pow, hu_pow]
  rw [show m + 2 = (m + 1) + 1 by ring, pow_succ (-1 : ℝ) (m + 1)]
  have hm1 : (1 + (m : ℝ)) ≠ 0 := by positivity
  push_cast; field_simp [hγ.ne', hm1]

private lemma abs_even_power_term_le {x γ γ₁ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ) (m : ℕ) :
    |(-1 : ℝ) ^ (m + 2) * (x ^ (2 * (m + 1)) / (((m + 1 : ℕ) : ℝ) * γ ^ (2 * (m + 1))))| ≤ (|x| ^
      2 * γ ^ (-2 : ℝ)) * (|x| / γ₁) ^ (2 * m) := by
  have hγ_pos : 0 < γ := hγ₁.trans_le hγ
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, ← pow_abs,
    abs_of_pos (by positivity : 0 < ((m + 1 : ℕ) : ℝ) * γ ^ (2 * (m + 1)))]
  calc |x| ^ (2 * (m + 1)) / (((m + 1 : ℕ) : ℝ) * γ ^ (2 * (m + 1)))
      ≤ |x| ^ (2 * (m + 1)) / (1 * γ ^ (2 * (m + 1))) := by gcongr
    _ = (|x| ^ 2 * γ ^ (-2 : ℝ)) * (|x| / γ) ^ (2 * m) := by
        rw [one_mul, Real.rpow_neg hγ_pos.le, Real.rpow_two, div_pow,
          show 2 * (m + 1) = 2 + 2 * m by ring, pow_add, pow_add]; field_simp [hγ_pos.ne']
    _ ≤ (|x| ^ 2 * γ ^ (-2 : ℝ)) * (|x| / γ₁) ^ (2 * m) := by gcongr

private noncomputable def evenPowerGridTerm (x : ℝ) (i : Complex.UpperHalfZetaZeroIdx) (m : ℕ) :
    ℝ :=
  (-1 : ℝ) ^ (m + 2) * (x ^ (2 * (m + 1)) / (((m + 1 : ℕ) : ℝ) * (zeroOrdinate i) ^ (2 * (m +
    1))))

/-- Even power series expansion `\label{eq:Lseries}` in `HasSum` form for $|x| < \gamma_1$
(explicit RH hypothesis form). -/
theorem hasSum_centeredLogXi_even_power_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : |x| < firstZeroOrdinate) : HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ (m + 2) * (secondaryZetaReal (2 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
        x ^ (2 * (m + 1))) (centeredLogXi x) := by
  let r : ℝ := |x| / firstZeroOrdinate
  have hr_nonneg : 0 ≤ r := div_nonneg (abs_nonneg x) firstZeroOrdinate_pos.le
  have hsum_i :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ |x| ^ 2 * (zeroOrdinate i) ^ (-2 : ℝ)) :=
    (summable_zeroOrdinate_rpow (by norm_num : (1 : ℝ) < 2)).mul_left _
  have hsum_m : Summable (fun m : ℕ ↦ r ^ (2 * m)) := by
    simpa [pow_mul] using summable_geometric_of_lt_one (sq_nonneg r) ((sq_lt_one_iff₀
      hr_nonneg).mpr ((div_lt_one firstZeroOrdinate_pos).mpr hx))
  have hsum_prod : Summable (Function.uncurry (evenPowerGridTerm x)) := by
    refine Summable.of_norm_bounded (hsum_i.mul_of_nonneg hsum_m
      (fun i ↦ by have := zeroOrdinate_pos i; positivity)
      (fun _ ↦ pow_nonneg hr_nonneg _)) fun ⟨i, m⟩ ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [Function.uncurry, evenPowerGridTerm]
    exact abs_even_power_term_le firstZeroOrdinate_pos
      (firstZeroOrdinate_le_zeroOrdinate_of_rh hRH i) m
  have hrow :
      ∀ i : Complex.UpperHalfZetaZeroIdx,
        HasSum (evenPowerGridTerm x i) (singleZeroLog (zeroOrdinate i) x) :=
    fun i ↦ hasSum_singleZeroLog_even_power (zeroOrdinate_pos i)
      (lt_of_lt_of_le hx (firstZeroOrdinate_le_zeroOrdinate_of_rh hRH i))
  have hcol : ∀ m : ℕ, HasSum (fun i : Complex.UpperHalfZetaZeroIdx ↦ evenPowerGridTerm x i m)
      ((-1 : ℝ) ^ (m + 2) * (secondaryZetaReal (2 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
        x ^ (2 * (m + 1))) := fun m ↦ by
    have hp : (1 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * (m + 1) by omega)
    have hZ :
        HasSum (fun i : Complex.UpperHalfZetaZeroIdx ↦ (zeroOrdinate i) ^ (-((2 * (m + 1) : ℕ) :
          ℝ))) (secondaryZetaReal (2 * (m + 1))) := by
      rw [secondaryZetaReal_def]
      simpa [Nat.cast_mul, Nat.cast_add] using (summable_zeroOrdinate_rpow hp).hasSum
    have hmul := hZ.mul_left ((-1 : ℝ) ^ (m + 2) * (x ^ (2 * (m + 1)) / ((m + 1 : ℕ) : ℝ)))
    have hrhs : (-1 : ℝ) ^ (m + 2) * (x ^ (2 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
        secondaryZetaReal (2 * (m + 1)) =
        (-1 : ℝ) ^ (m + 2) * (secondaryZetaReal (2 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
          x ^ (2 * (m + 1)) := by ring
    rw [hrhs] at hmul; refine hmul.congr_fun fun i ↦ ?_
    rw [Real.rpow_neg (zeroOrdinate_pos i).le, Real.rpow_natCast]; dsimp [evenPowerGridTerm]; ring
  have hcomm :
      (∑' (m : ℕ) (i : Complex.UpperHalfZetaZeroIdx), evenPowerGridTerm x i m) =
        centeredLogXi x := by
    rw [hsum_prod.tsum_comm' (fun i ↦ (hrow i).summable) (fun m ↦ (hcol m).summable),
      centeredLogXi_eq_tsum_singleZeroLog_of_rh hRH x]; exact tsum_congr fun i ↦ (hrow i).tsum_eq
  rw [← hcomm]; exact (hsum_prod.prod_symm.prod.hasSum).congr_fun fun m ↦ (hcol m).tsum_eq.symm

/-- Even power series expansion `\label{eq:Lseries}` in `HasSum` form for $|x| < \gamma_1$
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem hasSum_centeredLogXi_even_power {x : ℝ} (hx : |x| < firstZeroOrdinate) :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ (m + 2) * (secondaryZetaReal (2 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
        x ^ (2 * (m + 1))) (centeredLogXi x) :=
  hasSum_centeredLogXi_even_power_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-- Even power series expansion `\label{eq:Lseries}` (explicit RH hypothesis form):
$L(x) = \sum_{m=1}^\infty (-1)^{m+1} \frac{Z(2m)}{m} x^{2m}$ for $|x| < \gamma_1$. -/
theorem centeredLogXi_eq_tsum_even_power_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : |x| < firstZeroOrdinate) :
    centeredLogXi x = ∑' m : ℕ, (-1 : ℝ) ^ (m + 2) *
      (secondaryZetaReal (2 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) * x ^ (2 * (m + 1)) :=
  (hasSum_centeredLogXi_even_power_of_rh hRH hx).tsum_eq.symm

/-- Even power series expansion `\label{eq:Lseries}`:
$L(x) = \sum_{m=1}^\infty (-1)^{m+1} \frac{Z(2m)}{m} x^{2m}$ for $|x| < \gamma_1$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem centeredLogXi_eq_tsum_even_power {x : ℝ} (hx : |x| < firstZeroOrdinate) :
    centeredLogXi x = ∑' m : ℕ, (-1 : ℝ) ^ (m + 2) *
      (secondaryZetaReal (2 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) * x ^ (2 * (m + 1)) :=
  centeredLogXi_eq_tsum_even_power_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hx

/-! ### 3. Even secondary zeta values from central derivatives -/

private noncomputable def evenLogCoeff (k : ℕ) : ℝ := if k = 0 ∨ k % 2 = 1 then 0
  else (-1 : ℝ) ^ (k / 2 + 1) * (secondaryZetaReal k / ((k / 2 : ℕ) : ℝ))

private lemma hasSum_evenLogCoeff (hRH : RiemannHypothesis) {x : ℝ}
    (hx : |x| < firstZeroOrdinate) :
    HasSum (fun k : ℕ ↦ evenLogCoeff k * x ^ k) (centeredLogXi x) := by
  let a : ℕ → ℝ := fun k ↦ evenLogCoeff k * x ^ k
  have hshift : HasSum (fun m : ℕ ↦ a (2 * (m + 1))) (centeredLogXi x) := by
    refine (hasSum_centeredLogXi_even_power_of_rh hRH hx).congr_fun fun m ↦ ?_
    simp [a, evenLogCoeff, (by omega : (2 * (m + 1)) / 2 = m + 1)]
  have heven : HasSum (fun k : ℕ ↦ a (2 * k)) (centeredLogXi x) := by
    have h1 := (hasSum_nat_add_iff (f := fun k : ℕ ↦ a (2 * k)) 1).mp hshift
    have ha0 : a 0 = 0 := by simp [a, evenLogCoeff]
    simpa only [Finset.sum_range_one, ha0, add_zero] using h1
  have hodd : HasSum (fun k : ℕ ↦ a (2 * k + 1)) 0 :=
    hasSum_zero.congr_fun fun k ↦ by simp [a, evenLogCoeff, (by omega : (2 * k + 1) % 2 = 1)]
  simpa only [add_zero] using heven.even_add_odd hodd

private lemma taylor_isLittleO_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f)
    (n : ℕ) :
    (fun x : ℝ ↦ f x -
      ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (k.factorial : ℝ)) * x ^ k)
      =o[𝓝 0] (fun x : ℝ ↦ x ^ n) := by
  induction n generalizing f with
  | zero =>
    rw [Asymptotics.isLittleO_iff_tendsto' (by simp)]
    simpa [sub_self] using (hf.continuous.continuousAt (x := 0)).sub_const (f 0)
  | succ n ih =>
    have hf' : ContDiff ℝ (⊤ : WithTop ℕ∞) (deriv f) :=
      ((contDiff_succ_iff_deriv (n := (⊤ : WithTop ℕ∞))).mp (by simpa using hf)).2.2
    have ih' := ih hf'; rw [Asymptotics.isLittleO_iff] at ih' ⊢; intro c hc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp (ih' hc)
    refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    let g : ℝ → ℝ := fun t ↦
      f t - ∑ k ∈ Finset.range (n + 2), (iteratedDeriv k f 0 / (k.factorial : ℝ)) * t ^ k
    have hg0 : g 0 = 0 := by simp [g, Finset.sum_range_succ']
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv f t - ∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv k (deriv f) 0 / (k.factorial : ℝ)) * t ^ k) t := fun t ↦ by
      have hdf := (hf.differentiable (by decide)).differentiableAt.hasDerivAt (x := t)
      have h_split_fn : (fun u : ℝ ↦ ∑ k ∈ Finset.range (n + 2),
          (iteratedDeriv k f 0 / (k.factorial : ℝ)) * u ^ k) =
          fun u : ℝ ↦ (∑ k ∈ Finset.range (n + 1), (iteratedDeriv (k + 1) f 0 /
            ((k + 1).factorial : ℝ)) * u ^ (k + 1)) +
              iteratedDeriv 0 f 0 / ((0 : ℕ).factorial : ℝ) :=
        funext fun u ↦ by rw [Finset.sum_range_succ', pow_zero, mul_one]
      have hsum : HasDerivAt (fun u : ℝ ↦ ∑ k ∈ Finset.range (n + 2),
          (iteratedDeriv k f 0 / (k.factorial : ℝ)) * u ^ k) (∑ k ∈ Finset.range (n + 1),
            (iteratedDeriv k (deriv f) 0 / (k.factorial : ℝ)) * t ^ k) t := by
        rw [h_split_fn]
        have hd_terms : HasDerivAt (fun u : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
            (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℝ)) * u ^ (k + 1))
            (∑ k ∈ Finset.range (n + 1), (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℝ)) *
              (((k + 1 : ℕ) : ℝ) * t ^ k)) t :=
          HasDerivAt.fun_sum fun k _ ↦ by
            simpa using ((hasDerivAt_pow (k + 1) t).const_mul
              (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℝ)))
        refine (hd_terms.add_const (iteratedDeriv 0 f 0 / ((0 : ℕ).factorial : ℝ))).congr_deriv ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
        field_simp [(by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]
      exact hdf.sub hsum
    have hbound : ∀ t ∈ segment ℝ 0 x, ‖deriv f t - ∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv k (deriv f) 0 / (k.factorial : ℝ)) * t ^ k‖ ≤ c * ‖x‖ ^ n := by
      intro t ht; rw [segment_eq_image] at ht; rcases ht with ⟨s, hs, rfl⟩
      simp only [smul_zero, zero_add]; have hst : ‖s • x‖ ≤ ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]; exact mul_le_of_le_one_left (norm_nonneg x) hs.2
      have ht_mem : s • x ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right] at hx ⊢; exact hst.trans_lt hx
      calc ‖deriv f (s • x) - ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k (deriv f) 0 /
            (k.factorial : ℝ)) * (s • x) ^ k‖
          ≤ c * ‖s • x‖ ^ n := by simpa [norm_pow] using hδ (s • x) ht_mem
        _ ≤ c * ‖x‖ ^ n := by gcongr
    have hmvt := (convex_segment (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) hbound (right_mem_segment ℝ 0 x)
      (left_mem_segment ℝ 0 x)
    rw [hg0, zero_sub, norm_neg, zero_sub, norm_neg] at hmvt
    simpa [g, pow_succ, mul_assoc] using hmvt

private lemma evenLogCoeff_eq_iteratedDeriv (hRH : RiemannHypothesis) (n : ℕ) :
    iteratedDeriv n centeredLogXi 0 / (n.factorial : ℝ) = evenLogCoeff n := by
  let c : ℕ → ℝ := fun k ↦ iteratedDeriv k centeredLogXi 0 / (k.factorial : ℝ) - evenLogCoeff k
  suffices h : ∀ k ≤ n, c k = 0 from sub_eq_zero.mp (h n le_rfl)
  intro k hk; induction k using Nat.strongRecOn with
  | ind k ih =>
    have h_taylor := taylor_isLittleO_of_contDiff contDiff_centeredLogXi n
    have h_tail : (fun x : ℝ ↦ centeredLogXi x - ∑ j ∈ Finset.range (n + 1), evenLogCoeff j * x ^ j)
        =o[𝓝 0] (fun x : ℝ ↦ x ^ n) := by
      let r : ℝ := firstZeroOrdinate / 2; have hr_pos : 0 < r := half_pos firstZeroOrdinate_pos
      have hr_lt : r < firstZeroOrdinate := half_lt_self firstZeroOrdinate_pos
      have hsum_r : Summable (fun j : ℕ ↦ evenLogCoeff j * r ^ j) :=
        (hasSum_evenLogCoeff hRH (by rwa [abs_of_pos hr_pos])).summable
      have h_eq : ∀ᶠ x in 𝓝 (0 : ℝ), centeredLogXi x - ∑ j ∈ Finset.range (n + 1),
          evenLogCoeff j * x ^ j = x ^ (n + 1) * ∑' j : ℕ, evenLogCoeff (j + (n + 1)) * x ^ j := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with x hx
        have hx_abs : |x| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
        have hx_sum := hasSum_evenLogCoeff hRH (hx_abs.trans hr_lt)
        have h_split := hx_sum.summable.sum_add_tsum_nat_add (n + 1); rw [hx_sum.tsum_eq] at h_split
        have h_factor : (∑' j : ℕ, evenLogCoeff (j + (n + 1)) * x ^ (j + (n + 1))) =
            x ^ (n + 1) * ∑' j : ℕ, evenLogCoeff (j + (n + 1)) * x ^ j := by
          rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by rw [pow_add]; ring
        rw [← h_split, add_sub_cancel_left, h_factor]
      have hsum_shift : Summable (fun j : ℕ ↦ ‖evenLogCoeff (j + (n + 1)) * r ^ j‖) := by
        have h1 := hsum_r.comp_injective (add_left_injective (n + 1))
        refine (h1.mul_left ((r ^ (n + 1))⁻¹)).congr (fun j ↦ ?_) |>.norm
        dsimp only [Function.comp_def]; rw [pow_add _ j (n + 1), mul_comm ((r ^ (n + 1))⁻¹),
          mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero (n + 1) hr_pos.ne')]
      have h_cont_rem : ContinuousAt
          (fun x : ℝ ↦ ∑' j : ℕ, evenLogCoeff (j + (n + 1)) * x ^ j) 0 := by
        have h_on : ContinuousOn (fun x : ℝ ↦ ∑' j : ℕ, evenLogCoeff (j + (n + 1)) * x ^ j)
            (Metric.closedBall 0 r) :=
          continuousOn_tsum (f := fun (j : ℕ) (x : ℝ) ↦ evenLogCoeff (j + (n + 1)) * x ^ j)
            (u := fun j : ℕ ↦ ‖evenLogCoeff (j + (n + 1)) * r ^ j‖) (fun j ↦ continuousOn_const.mul
              (continuousOn_pow j)) hsum_shift fun j x hx ↦ by
                rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
                simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr_pos]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx j)
                  (abs_nonneg _)
        exact (h_on 0 (Metric.mem_closedBall_self hr_pos.le)).continuousAt
          (Metric.closedBall_mem_nhds 0 hr_pos)
      have h_bigO : (fun x : ℝ ↦ x ^ (n + 1) * ∑' j : ℕ, evenLogCoeff (j + (n + 1)) * x ^ j)
          =O[𝓝 0] (fun x : ℝ ↦ x ^ (n + 1)) := by
        simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ (n + 1)) (𝓝 0)).mul h_cont_rem.isBigO
      have h_pow_o : (fun x : ℝ ↦ x ^ (n + 1)) =o[𝓝 0] (fun x : ℝ ↦ x ^ n) := by
        rw [Asymptotics.isLittleO_iff]; intro ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
        have hx_abs : |x| < ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ]
        exact (mul_le_mul_of_nonneg_left hx_abs.le (pow_nonneg (abs_nonneg x) n)).trans_eq
          (mul_comm _ _)
      exact (h_bigO.trans_isLittleO h_pow_o).congr' (h_eq.mono fun x hx ↦ hx.symm) EventuallyEq.rfl
    let P : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (n + 1), c j * x ^ j
    have h_poly_o : P =o[𝓝 0] (fun x : ℝ ↦ x ^ n) := by
      refine (h_tail.sub h_taylor).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      simp only [P, c, sub_mul, Finset.sum_sub_distrib]; ring
    have h_poly_ok : P =o[𝓝 0] (fun x : ℝ ↦ x ^ k) := by
      refine h_poly_o.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
      have hx_le : |x| ≤ 1 := (by simpa [Real.dist_eq] using Metric.mem_ball.mp hx : |x| < 1).le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
      exact pow_le_pow_of_le_one (abs_nonneg x) hx_le hk
    have h_tend0 : Tendsto (fun x : ℝ ↦ P x / x ^ k) (𝓝[≠] 0) (𝓝 0) :=
      h_poly_ok.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
    have h_tend_ck : Tendsto (fun x : ℝ ↦ P x / x ^ k) (𝓝[≠] 0) (𝓝 (c k)) := by
      let Q : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Ico (k + 1) (n + 1), c j * x ^ (j - k)
      have h_poly_cont : ContinuousAt Q 0 := (by fun_prop : Continuous Q).continuousAt
      have h_lim : Tendsto (fun x : ℝ ↦ c k + Q x) (𝓝[≠] 0) (𝓝 (c k)) := by
        have h_sum0 : Q 0 = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hjk : 1 ≤ j - k := by have := (Finset.mem_Ico.mp hj).1; omega
          simp [zero_pow (by omega : j - k ≠ 0)]
        simpa [h_sum0] using (h_poly_cont.tendsto.mono_left nhdsWithin_le_nhds).const_add (c k)
      refine h_lim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      have hxk : x ^ k ≠ 0 := pow_ne_zero k hx
      have hsplit_sum : P x = (∑ j ∈ Finset.range k, c j * x ^ j) +
          (c k * x ^ k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), c j * x ^ j) := by
        dsimp only [P]
        rw [← Finset.sum_range_add_sum_Ico (fun j ↦ c j * x ^ j) (show k ≤ n + 1 by omega),
          add_right_inj, Finset.sum_Ico_eq_sum_range (fun j ↦ c j * x ^ j) k (n + 1),
          Finset.sum_Ico_eq_sum_range (fun j ↦ c j * x ^ j) (k + 1) (n + 1),
          show n + 1 - k = (n - k) + 1 by omega, show n + 1 - (k + 1) = n - k by omega,
          Finset.sum_range_succ', add_zero, add_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show k + (j + 1) = k + 1 + j by omega]
      have hzero_head : ∑ j ∈ Finset.range k, c j * x ^ j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hk), zero_mul]
      rw [hsplit_sum]; dsimp only [Q]
      rw [hzero_head, zero_add, add_div, mul_div_cancel_right₀ _ hxk]
      congr 1; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : k ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      rw [show x ^ j = x ^ (j - k) * x ^ k by rw [← pow_add, Nat.sub_add_cancel hjk],
        mul_div_assoc, mul_div_cancel_right₀ _ hxk]
    exact tendsto_nhds_unique h_tend_ck h_tend0

/-- Central derivative formula `\label{eq:Zevenxi}` in terms of $L^{(2m)}(0)$ (explicit RH
hypothesis form): $Z(2m) = \frac{(-1)^{m+1}}{2(2m-1)!} L^{(2m)}(0)$ for all $m \ge 1$. -/
theorem secondaryZetaReal_two_mul_eq_iteratedDeriv_centeredLogXi_of_rh (hRH : RiemannHypothesis)
    {m : ℕ} (hm : 1 ≤ m) :
    secondaryZetaReal (2 * m) = (-1 : ℝ) ^ (m + 1) / (2 * ((2 * m - 1).factorial : ℝ)) *
      iteratedDeriv (2 * m) centeredLogXi 0 := by
  have h := evenLogCoeff_eq_iteratedDeriv hRH (2 * m); have hne0 : 2 * m ≠ 0 := by omega
  have hmod : (2 * m) % 2 ≠ 1 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [evenLogCoeff, hne0, hmod, or_self, ↓reduceIte, hdiv] at h; push_cast at h
  have hfac : ((2 * m).factorial : ℝ) = (2 * (m : ℝ)) * ((2 * m - 1).factorial : ℝ) := by
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [h2m, Nat.factorial_succ, Nat.cast_mul]
    rw [show (((2 * m - 1 + 1 : ℕ) : ℝ)) = 2 * (m : ℝ) by
      rw [show 2 * m - 1 + 1 = 2 * m by omega]; push_cast; rfl]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hfac_ne : ((2 * m - 1).factorial : ℝ) ≠ 0 := by positivity
  have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← pow_add, show m + 1 + (m + 1) = 2 * (m + 1) by ring, pow_mul, neg_one_sq, one_pow]
  rw [hfac] at h
  have h' : (-1 : ℝ) ^ (m + 1) * secondaryZetaReal (2 * m) =
      iteratedDeriv (2 * m) centeredLogXi 0 / (2 * ((2 * m - 1).factorial : ℝ)) := by
    field_simp [hm_ne, hfac_ne] at h ⊢; linarith
  have h1 : secondaryZetaReal (2 * m) =
      ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * secondaryZetaReal (2 * m) := by
    rw [hsign, one_mul]
  rw [h1, mul_assoc, h']; ring

/-- Central derivative formula `\label{eq:Zevenxi}` in terms of $L^{(2m)}(0)$:
$Z(2m) = \frac{(-1)^{m+1}}{2(2m-1)!} L^{(2m)}(0)$ for all $m \ge 1$ (discharging `RiemannHypothesis`
via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_mul_eq_iteratedDeriv_centeredLogXi {m : ℕ} (hm : 1 ≤ m) :
    secondaryZetaReal (2 * m) = (-1 : ℝ) ^ (m + 1) / (2 * ((2 * m - 1).factorial : ℝ)) *
      iteratedDeriv (2 * m) centeredLogXi 0 :=
  secondaryZetaReal_two_mul_eq_iteratedDeriv_centeredLogXi_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hm

/-- Central derivative formula `\label{eq:Zevenxi}` in terms of
$\left.\frac{\mathrm{d}^{2m}}{\mathrm{d}s^{2m}}\log\xi(s)\right|_{s=1/2}$ for $m \ge 1$
(explicit RH hypothesis form). -/
theorem secondaryZetaReal_two_mul_eq_iteratedDeriv_log_riemannXi_of_rh (hRH : RiemannHypothesis)
    {m : ℕ} (hm : 1 ≤ m) :
    secondaryZetaReal (2 * m) = (-1 : ℝ) ^ (m + 1) / (2 * ((2 * m - 1).factorial : ℝ)) *
      iteratedDeriv (2 * m) (fun s : ℝ ↦ Real.log (riemannXi (s : ℂ)).re) (1 / 2) := by
  rw [secondaryZetaReal_two_mul_eq_iteratedDeriv_centeredLogXi_of_rh hRH hm]; congr 1
  let f : ℝ → ℝ := fun s ↦ Real.log (riemannXi (s : ℂ)).re
  have hrel : centeredLogXi = fun x : ℝ ↦ f (x + 1 / 2) - Real.log (riemannXi (1 / 2)).re := by
    ext x; rw [centeredLogXi_def, xiRatio_def, Real.log_div]
    · dsimp [f]; congr 2; push_cast; rfl
    · have h := riemannXi_ofReal_pos (x + 1 / 2); push_cast at h; exact h.ne'
    · exact riemannXi_half_re_pos.ne'
  have hiter : ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun t : ℝ ↦ f (t + 1 / 2)) x = iteratedDeriv k f (x + 1 / 2) := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
      exact deriv_comp_add_const (iteratedDeriv k f) (1 / 2 : ℝ) x
  have hsub_c : ∀ (j : ℕ) (v : ℝ),
      iteratedDeriv j (fun w : ℝ ↦ f (w + 1 / 2) - Real.log (riemannXi (1 / 2)).re) v =
        iteratedDeriv j (fun w : ℝ ↦ f (w + 1 / 2)) v - (if j = 0 then Real.log (riemannXi (1 /
          2)).re else 0) := by
    intro j; induction j with
    | zero => intro v; simp
    | succ j ih =>
      intro v; rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih, deriv_sub_const]; simp
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  have hne0 : 2 * m - 1 ≠ 0 := by omega
  rw [hrel, h2m, iteratedDeriv_succ]
  have hconst : deriv (fun t : ℝ ↦
      iteratedDeriv (2 * m - 1) (fun u : ℝ ↦ f (u + 1 / 2) - Real.log (riemannXi (1 / 2)).re) t) 0
        =
      deriv (fun t : ℝ ↦ iteratedDeriv (2 * m - 1) (fun u : ℝ ↦ f (u + 1 / 2)) t) 0 := by
    congr 1; ext t; rw [hsub_c (2 * m - 1) t, ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
      sub_zero]
  rw [hconst, ← iteratedDeriv_succ, hiter ((2 * m - 1) + 1) 0, zero_add]

/-- Central derivative formula `\label{eq:Zevenxi}` in terms of
$\left.\frac{\mathrm{d}^{2m}}{\mathrm{d}s^{2m}}\log\xi(s)\right|_{s=1/2}$ for $m \ge 1$
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_mul_eq_iteratedDeriv_log_riemannXi {m : ℕ} (hm : 1 ≤ m) :
    secondaryZetaReal (2 * m) = (-1 : ℝ) ^ (m + 1) / (2 * ((2 * m - 1).factorial : ℝ)) *
      iteratedDeriv (2 * m) (fun s : ℝ ↦ Real.log (riemannXi (s : ℂ)).re) (1 / 2) :=
  secondaryZetaReal_two_mul_eq_iteratedDeriv_log_riemannXi_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hm

/-! ### 4. Voros functional-equation identity -/

private lemma mem_ball_half_props {s : ℂ} {r : ℝ} (hr : r ≤ 1 / 4)
    (hs : s ∈ Metric.ball (1 / 2 : ℂ) r) :
    1 / 4 < s.re ∧ s.re < 3 / 4 ∧ s ≠ 0 ∧ s ≠ 1 ∧ 1 - s ≠ 0 ∧
      (∀ n : ℕ, s / 2 ≠ -(n : ℂ)) ∧ (∀ n : ℕ, 1 + s / 2 ≠ -(n : ℂ)) := by
  have hs_dist : ‖s - 1 / 2‖ < 1 / 4 :=
    (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs : ‖s - 1 / 2‖ < r).trans_le hr
  have hlt : |s.re - (1 / 2 : ℂ).re| < 1 / 4 :=
    (by simpa using Complex.abs_re_le_norm (s - 1 / 2) :
      |s.re - (1 / 2 : ℂ).re| ≤ ‖s - 1 / 2‖).trans_lt hs_dist
  simp only [div_ofNat_re, one_re] at hlt; rw [abs_lt] at hlt
  have hs_re1 : 1 / 4 < s.re := by linarith
  have hs_re2 : s.re < 3 / 4 := by linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re1; linarith
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re2; linarith
  have hs2_re : 0 < (s / 2).re := by simp only [div_ofNat_re]; linarith
  have hs12_re : 0 < (1 + s / 2).re := by simp only [add_re, one_re, div_ofNat_re]; linarith
  have hnot : ∀ {z : ℂ}, 0 < z.re → ∀ n : ℕ, z ≠ -(n : ℂ) := fun hz n h ↦ by
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨hs_re1, hs_re2, hs0, hs1, sub_ne_zero.mpr hs1.symm, hnot hs2_re, hnot hs12_re⟩


/-- Voros's functional-equation representation `\label{eq:VorosEvenFunctional}` (explicit RH
hypothesis form):
$Z(2m) = (-1)^m \left[-\frac{D_{2m}}{2(2m-1)!} - \frac{1}{4}\bigl((2^{2m}-1)\zeta(2m) +
  2^{2m}\beta(2m)\bigr) + 2^{2m}\right]$. -/
theorem vorosEvenFunctional_of_rh (hRH : RiemannHypothesis) {m : ℕ} (hm : 1 ≤ m) :
    (secondaryZetaReal (2 * m) : ℂ) = (-1 : ℂ) ^ m * (-zetaLogDerivIter m /
      (2 * ((2 * m - 1).factorial : ℂ)) - (1 / 4 : ℂ) * (((2 : ℂ) ^ (2 * m) - 1) *
        riemannZeta (2 * m) + (2 : ℂ) ^ (2 * m) * dirichletBeta (2 * m)) +
      (2 : ℂ) ^ (2 * m)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
    ((isOpen_ne.preimage continuous_riemannXi).mem_nhds riemannXi_half_ne_zero)
  let r : ℝ := min (1 / 4) δ
  have hr_pos : 0 < r := lt_min (by norm_num) hδ_pos
  have hr_le : r ≤ 1 / 4 := min_le_left _ _
  let U : Set ℂ := Metric.ball (1 / 2 : ℂ) r
  let d : ℕ := 2 * m - 1
  have hζ_ne_of_ball : ∀ s ∈ U, riemannZeta s ≠ 0 := by
    intro s hs; obtain ⟨_, _, hs0, hs1, _, hs_neg, _⟩ := mem_ball_half_props hr_le hs
    have hξ_ne : riemannXi s ≠ 0 := hδ s (Metric.ball_subset_ball (min_le_right _ _) hs)
    rw [riemannXi_eq_mul_Gamma_mul_riemannZeta hs0 hs1 hs_neg] at hξ_ne
    exact right_ne_zero_of_mul hξ_ne
  have h_logDeriv_eq : ∀ s ∈ U, logDeriv riemannXi s = -(1 - s)⁻¹ +
      -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) + s⁻¹ +
      (deriv riemannZeta s / riemannZeta s) := by
    intro s hs; obtain ⟨_, _, hs0, hs1, _, hs_neg, hs_neg'⟩ := mem_ball_half_props hr_le hs
    have hs_sub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hpipow_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hpi_ne]; exact Complex.exp_ne_zero _
    have hG_ne : Complex.Gamma (1 + s / 2) ≠ 0 := Complex.Gamma_ne_zero hs_neg'
    have hζ_ne : riemannZeta s ≠ 0 := hζ_ne_of_ball s hs
    have h_fn_eq : riemannXi =ᶠ[𝓝 s] fun z : ℂ ↦
        ((z - 1) * (Real.pi : ℂ) ^ (-z / 2)) * (Complex.Gamma (1 + z / 2) * riemannZeta z) := by
      refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hs) fun z hz ↦ ?_
      obtain ⟨_, _, hz0, hz1, _, hz_neg, _⟩ := mem_ball_half_props hr_le hz
      rw [riemannXi_eq_mul_Gamma_mul_riemannZeta hz0 hz1 hz_neg]; ring
    have hd_pi : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2))
        ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) s := by
      have h1 : HasDerivAt (fun z : ℂ ↦ -z / 2) (-1 / 2) s := by
        simpa using (hasDerivAt_id s).neg.div_const 2
      simpa [mul_assoc] using h1.const_cpow (Or.inl hpi_ne)
    have hd_G : HasDerivAt (fun z : ℂ ↦ 1 + z / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id s).div_const 2).const_add 1
    have h_dig : Complex.digamma (1 + s / 2) = Complex.digamma (s / 2) + (s / 2)⁻¹ := by
      rw [add_comm (1 : ℂ), Complex.digamma_apply_add_one (s / 2) hs_neg]
    have h_inv_sub : (1 : ℂ) / (s - 1) = -(1 - s)⁻¹ := by rw [one_div, ← inv_neg, neg_sub]
    have h_ld_eq : logDeriv riemannXi s = logDeriv (fun z : ℂ ↦
        ((z - 1) * (Real.pi : ℂ) ^ (-z / 2)) * (Complex.Gamma (1 + z / 2) * riemannZeta z)) s := by
      rw [logDeriv_apply, logDeriv_apply, h_fn_eq.deriv_eq, h_fn_eq.self_of_nhds]
    rw [h_ld_eq, logDeriv_fun_mul (f := fun z : ℂ ↦ (z - 1) * (Real.pi : ℂ) ^ (-z / 2))
        (g := fun z : ℂ ↦ Complex.Gamma (1 + z / 2) * riemannZeta z) s
        (mul_ne_zero hs_sub1 hpipow_ne) (mul_ne_zero hG_ne hζ_ne)
        ((differentiableAt_id.sub_const 1).mul hd_pi.differentiableAt)
        (((Complex.differentiableAt_Gamma _ hs_neg').comp s hd_G.differentiableAt).mul
          (differentiableAt_riemannZeta hs1)),
      logDeriv_fun_mul (f := fun z : ℂ ↦ z - 1) (g := fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s
        hs_sub1 hpipow_ne (differentiableAt_id.sub_const 1) hd_pi.differentiableAt,
      logDeriv_fun_mul (f := fun z : ℂ ↦ Complex.Gamma (1 + z / 2)) (g := riemannZeta) s
        hG_ne hζ_ne ((Complex.differentiableAt_Gamma _ hs_neg').comp s hd_G.differentiableAt)
        (differentiableAt_riemannZeta hs1),
      logDeriv_apply (fun z : ℂ ↦ z - 1), deriv_sub_const, deriv_id'',
      logDeriv_apply (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)), hd_pi.deriv,
      mul_assoc ((Real.pi : ℂ) ^ (-s / 2)), mul_div_cancel_left₀ _ hpipow_ne,
      hd_G.logDeriv_Gamma hs_neg', h_dig, logDeriv_apply riemannZeta, h_inv_sub]
    field_simp [hs0]; ring
  have hev_ball : logDeriv riemannXi =ᶠ[𝓝 (1 / 2 : ℂ)] fun s : ℂ ↦ -(1 - s)⁻¹ +
      -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) + s⁻¹ +
      (deriv riemannZeta s / riemannZeta s) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (1 / 2 : ℂ) hr_pos) h_logDeriv_eq
  have h_an_xi_ld : AnalyticOnNhd ℂ (logDeriv riemannXi) U := by
    intro z hz; have hξ_an : AnalyticAt ℂ riemannXi z := analyticOnNhd_riemannXi z trivial
    have hne : riemannXi z ≠ 0 := hδ z (Metric.ball_subset_ball (min_le_right _ _) hz)
    rw [show logDeriv riemannXi = fun w ↦ deriv riemannXi w / riemannXi w from
      funext (logDeriv_apply riemannXi)]
    exact hξ_an.deriv.div hξ_an hne
  have h_lhs : iteratedDeriv d (logDeriv riemannXi) (1 / 2) =
      ((iteratedDeriv (2 * m) centeredLogXi 0 : ℝ) : ℂ) := by
    have hiter : ∀ (k : ℕ) (x : ℝ), |x| < r →
        iteratedDeriv k (fun t : ℝ ↦ ((deriv centeredLogXi t : ℝ) : ℂ)) x =
          iteratedDeriv k (logDeriv riemannXi) ((x : ℂ) + 1 / 2) := by
      intro k; induction k with
      | zero => intro x _; simp [ofReal_deriv_centeredLogXi]
      | succ k ih =>
        intro x hx
        have hev_x : (fun t : ℝ ↦ iteratedDeriv k (fun u : ℝ ↦ ((deriv centeredLogXi u : ℝ) : ℂ)) t)
            =ᶠ[𝓝 x] fun t : ℝ ↦ iteratedDeriv k (logDeriv riemannXi) ((t : ℂ) + 1 / 2) :=
          Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x (sub_pos.mpr hx)) fun t ht ↦ by
            have htx : |t - x| < r - |x| := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
            have htri : |t| ≤ |t - x| + |x| := by simpa using abs_add_le (t - x) x
            exact ih t (by linarith)
        have hx_mem : (x : ℂ) + 1 / 2 ∈ U := by
          rw [Metric.mem_ball, dist_eq_norm]; simpa using hx
        have hdiff_k :=
          differentiableAt_iteratedDeriv_of_analyticAt (h_an_xi_ld ((x : ℂ) + 1 / 2) hx_mem) k
        have hshift : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + 1 / 2) (1 : ℂ) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (1 / 2 : ℂ)
        rw [iteratedDeriv_succ, iteratedDeriv_succ, hev_x.deriv_eq]
        simpa [Function.comp_def] using ((hdiff_k.hasDerivAt).scomp x hshift).deriv
    have hdiff_d :
        ∀ (j : ℕ) (t : ℝ), DifferentiableAt ℝ (iteratedDeriv j (deriv centeredLogXi)) t := by
      intro j t; rw [← iteratedDeriv_succ']
      exact (ContDiff.differentiable_iteratedDeriv (j + 1) contDiff_centeredLogXi
        (by simp)).differentiableAt
    have h0 := hiter d 0 (by simpa using hr_pos)
    rw [iteratedDeriv_ofReal_comp hdiff_d d 0, Complex.ofReal_zero, zero_add] at h0
    have h2m : 2 * m = d + 1 := by omega
    conv_rhs => rw [h2m]; rw [iteratedDeriv_succ', h0]
  have h_an_zeta : AnalyticOnNhd ℂ riemannZeta {w : ℂ | w ≠ 1} := DifferentiableOn.analyticOnNhd
    (fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne
  have hc : ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g U → ContDiffAt ℂ (d : ℕ) g (1 / 2) :=
    fun hg ↦ (hg (1 / 2) (Metric.mem_ball_self hr_pos)).contDiffAt (n := (d : ℕ))
  have hc1 := hc (g := fun s : ℂ ↦ -(1 - s)⁻¹) fun s hs ↦
    ((analyticAt_const.sub analyticAt_id).inv (mem_ball_half_props hr_le hs).2.2.2.2.1).neg
  have hc2 := hc (g := fun _ : ℂ ↦ -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)) fun _ _ ↦
    analyticAt_const
  have hc3 := hc (g := fun s : ℂ ↦ (1 / 2 : ℂ) * Complex.digamma (s / 2)) fun s hs ↦ by
    have hs2 : s / 2 ∈ {w : ℂ | 0 < w.re} := by
      change 0 < (s / 2).re; simp only [div_ofNat_re]; linarith [(mem_ball_half_props hr_le hs).1]
    exact analyticAt_const.mul (AnalyticAt.comp (analyticOnNhd_digamma (s / 2) hs2)
      (analyticAt_id.div analyticAt_const two_ne_zero))
  have hc4 := hc (g := fun s : ℂ ↦ s⁻¹) fun s hs ↦
    analyticAt_id.inv (mem_ball_half_props hr_le hs).2.2.1
  have hc5 := hc (g := fun s : ℂ ↦ deriv riemannZeta s / riemannZeta s) fun s hs ↦
    (h_an_zeta s (mem_ball_half_props hr_le hs).2.2.2.1).deriv.div
      (h_an_zeta s (mem_ball_half_props hr_le hs).2.2.2.1) (hζ_ne_of_ball s hs)
  have h_rhs_split : iteratedDeriv d (fun s : ℂ ↦ -(1 - s)⁻¹ +
      -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) + s⁻¹ +
      (deriv riemannZeta s / riemannZeta s)) (1 / 2) =
      iteratedDeriv d (fun s : ℂ ↦ -(1 - s)⁻¹) (1 / 2) +
      iteratedDeriv d (fun _ : ℂ ↦ -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)) (1 / 2) +
      iteratedDeriv d (fun s : ℂ ↦ (1 / 2 : ℂ) * Complex.digamma (s / 2)) (1 / 2) +
      iteratedDeriv d (fun s : ℂ ↦ s⁻¹) (1 / 2) +
      iteratedDeriv d (fun s : ℂ ↦ deriv riemannZeta s / riemannZeta s) (1 / 2) := by
    rw [iteratedDeriv_fun_add (((hc1.add hc2).add hc3).add hc4) hc5,
      iteratedDeriv_fun_add ((hc1.add hc2).add hc3) hc4,
      iteratedDeriv_fun_add (hc1.add hc2) hc3, iteratedDeriv_fun_add hc1 hc2]
  have hr_add : d + 1 = 2 * m := by omega
  have h_term1 : iteratedDeriv d (fun s : ℂ ↦ -(1 - s)⁻¹) (1 / 2) =
      -((d.factorial : ℂ) * (2 : ℂ) ^ (2 * m)) := by
    rw [iteratedDeriv_fun_neg, iteratedDeriv_inv_one_sub (1 / 2) (by norm_num) d, hr_add,
      show 1 - (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num, inv_pow, inv_inv]
  have h_term3 : iteratedDeriv d (fun s : ℂ ↦ (1 / 2 : ℂ) * Complex.digamma (s / 2)) (1 / 2) =
      (d.factorial : ℂ) * (1 / 2 : ℂ) * (((2 : ℂ) ^ (2 * m) - 1) * riemannZeta (2 * m) +
        (2 : ℂ) ^ (2 * m) * dirichletBeta (2 * m)) := by
    change iteratedDeriv d ((1 / 2 : ℂ) • fun s : ℂ ↦ Complex.digamma (s / 2)) (1 / 2) = _
    rw [iteratedDeriv_const_smul_field, smul_eq_mul,
      iteratedDeriv_digamma_div_two d (by norm_num),
      show (1 / 2 : ℂ) / 2 = (1 / 4 : ℂ) by norm_num,
      iteratedDeriv_digamma_one_fourth hm, tsum_one_fourth_add_nat_cpow hm]
    have hpow_cancel : (1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ d * (2 : ℂ) ^ d) = 1 / 2 := by
      rw [← mul_pow, one_div_mul_cancel two_ne_zero, one_pow, mul_one]
    linear_combination ((d.factorial : ℂ) * (((2 : ℂ) ^ (2 * m) - 1) * riemannZeta (2 * m) +
      (2 : ℂ) ^ (2 * m) * dirichletBeta (2 * m))) * hpow_cancel
  have h_term4 : iteratedDeriv d (fun s : ℂ ↦ s⁻¹) (1 / 2) =
      -((d.factorial : ℂ) * (2 : ℂ) ^ (2 * m)) := by
    have hsign : (-1 : ℂ) ^ d * (-1 : ℂ) = 1 := by
      rw [← pow_succ, hr_add, pow_mul, neg_one_sq, one_pow]
    rw [show (fun s : ℂ ↦ s⁻¹) = fun s : ℂ ↦ (s + 0)⁻¹ by ext s; rw [add_zero],
      iteratedDeriv_inv_add_const 0 (1 / 2) (by norm_num) d, add_zero, hr_add,
      show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num, inv_pow, inv_inv]
    linear_combination -((d.factorial : ℂ) * (2 : ℂ) ^ (2 * m)) * hsign
  have hZ_complex : (secondaryZetaReal (2 * m) : ℂ) = (-1 : ℂ) ^ (m + 1) /
      (2 * (d.factorial : ℂ)) * (zetaLogDerivIter m -
        2 * (d.factorial : ℂ) * (2 : ℂ) ^ (2 * m) + (d.factorial : ℂ) * (1 / 2 : ℂ) *
          (((2 : ℂ) ^ (2 * m) - 1) * riemannZeta (2 * m) +
            (2 : ℂ) ^ (2 * m) * dirichletBeta (2 * m))) := by
    have h0 : (secondaryZetaReal (2 * m) : ℂ) = (-1 : ℂ) ^ (m + 1) /
        (2 * (d.factorial : ℂ)) * ((iteratedDeriv (2 * m) centeredLogXi 0 : ℝ) : ℂ) := by
      exact_mod_cast secondaryZetaReal_two_mul_eq_iteratedDeriv_centeredLogXi_of_rh hRH hm
    rw [h0, ← h_lhs, hev_ball.iteratedDeriv_eq d, h_rhs_split,
      h_term1, iteratedDeriv_const_eq_zero _ (by omega : 1 ≤ d) (1 / 2), h_term3, h_term4,
      (zetaLogDerivIter_def m).symm]; ring
  have hfac_ne : ((2 * m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hZ_complex, pow_succ]; dsimp only [d]; field_simp [hfac_ne]; ring

/-- Voros's functional-equation representation `\label{eq:VorosEvenFunctional}`:
$Z(2m) = (-1)^m \left[-\frac{D_{2m}}{2(2m-1)!} - \frac{1}{4}\bigl((2^{2m}-1)\zeta(2m) +
  2^{2m}\beta(2m)\bigr) + 2^{2m}\right]$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem vorosEvenFunctional {m : ℕ} (hm : 1 ≤ m) :
    (secondaryZetaReal (2 * m) : ℂ) = (-1 : ℂ) ^ m * (-zetaLogDerivIter m /
      (2 * ((2 * m - 1).factorial : ℂ)) - (1 / 4 : ℂ) * (((2 : ℂ) ^ (2 * m) - 1) *
        riemannZeta (2 * m) + (2 : ℂ) ^ (2 * m) * dirichletBeta (2 * m)) +
      (2 : ℂ) ^ (2 * m)) :=
  vorosEvenFunctional_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hm

end Papers.arxiv_2610_19175
