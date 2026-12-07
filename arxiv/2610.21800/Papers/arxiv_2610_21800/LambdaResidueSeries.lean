module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, "A number field
   extension of Ramanujan's identity and its integral representation via the generalized Riemann
   Xi-function", arXiv:2610.21800, https://arxiv.org/abs/2610.21800v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21800.FuncEqAndBounds

import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates

/-!
# Residue Series Expansion of $\lambda_K$ (Lemma 3.2) and Rational Specialization (Remark 1)

This module proves the residue series expansion of $\lambda_K(y)$ and its specialization to
$\mathbb{Q}$ from Section 3 of Bansal (`arXiv:2610.21800`) under standard Lean axioms:
1. Explicit `iteratedDeriv` formulas for the residues of the $\lambda_K$-integrand at
   $s = 0$, $s = 1$, and $s = -(k + 1)$.
2. The residue series expansion of $\lambda_K(y)$ for $\mathrm{Re}(y) > 0$, $|y| < 1$
   (repaired sharp Lemma 3.2).
3. The rational specialization $\lambda_{\mathbb{Q}}(y) = -\lambda(y) / \pi$ for all
   $\mathrm{Re}(y) > 0$ (Remark 1), via the Gauss series Taylor expansion of $\psi(y + 1)$
   and analytic continuation from $\{0 < \mathrm{Re}(y), |y| < 1\}$.

## Source correspondence

* `Number_field_extension_of_Ramanujan_id._Bansal.tex` (`arXiv:2610.21800v2`):
  - Lemma 3.2 (`...:415–427`): `numberFieldLambda_hasSum_residues`,
    `numberFieldLambda_eq_residue_sum`, `lambdaIntegrand_residue_*_eq_iteratedDeriv`
  - Remark 1 (`...:444–467`), Eq. (3.6) (`...:460`): `digamma_add_one_eq_tsum`,
    `numberFieldLambda_rat_residue_*`, `numberFieldLambda_rat_eq`
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.Hecke NumberField.InfinitePlace Set
  TauCeti.Contour Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2610_21800

/-! ### Part 1: Pole Regularization and `iteratedDeriv` Residue Formulas -/

private def invSinDslope (n : ℤ) (s : ℂ) : ℂ :=
  (dslope (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) (n : ℂ) s)⁻¹

private lemma invSinDslope_apply_of_ne {n : ℤ} {s : ℂ} (hs : s ≠ (n : ℂ)) :
    invSinDslope n s = (s - (n : ℂ)) / Complex.sin ((Real.pi : ℂ) * s) := by
  rw [invSinDslope, dslope_of_ne _ hs, slope_def_field,
    show Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = 0 by
      rw [mul_comm]; exact Complex.sin_int_mul_pi n,
    sub_zero, inv_div]

private lemma invSinDslope_self (n : ℤ) :
    invSinDslope n (n : ℂ) = ((-1 : ℂ) ^ n * (Real.pi : ℂ))⁻¹ := by
  rw [invSinDslope, dslope_same]
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w))
      (Complex.cos ((Real.pi : ℂ) * (n : ℂ)) * (Real.pi : ℂ)) (n : ℂ) := by
    simpa [Function.comp_def, mul_one] using
      (Complex.hasDerivAt_sin ((Real.pi : ℂ) * (n : ℂ))).comp
        (n : ℂ) ((hasDerivAt_id (n : ℂ)).const_mul (Real.pi : ℂ))
  rw [hd.deriv, show Complex.cos ((Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n by
    rw [mul_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      Real.cos_int_mul_pi]; push_cast; rfl]

private lemma differentiableOn_invSinDslope (n : ℤ) :
    DifferentiableOn ℂ (invSinDslope n)
      {s : ℂ | (n : ℝ) - 1 < s.re ∧ s.re < (n : ℝ) + 1} := by
  have hsin_ent : DifferentiableOn ℂ (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) univ :=
    (Complex.differentiable_sin.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
  refine (((Complex.differentiableOn_dslope Filter.univ_mem).mpr hsin_ent).mono
    (subset_univ _)).inv fun s hs ↦ ?_
  by_cases hsn : s = (n : ℂ)
  · subst hsn; have hval := invSinDslope_self n; rw [invSinDslope] at hval
    have hne : ((-1 : ℂ) ^ n * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero n (by norm_num)) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    intro h0; rw [h0, inv_zero] at hval; exact inv_ne_zero hne hval.symm
  · rw [dslope_of_ne _ hsn, slope_def_field, show Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = 0 by
      rw [mul_comm]; exact Complex.sin_int_mul_pi n, sub_zero]
    refine div_ne_zero (fun h0 ↦ ?_) (sub_ne_zero.mpr hsn)
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    have hsk : s = (k : ℂ) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk]; ring)
    have hre : s.re = (k : ℝ) := by simp [hsk]
    have hlo : (n : ℤ) - 1 < k := by exact_mod_cast (hre ▸ hs.1)
    have hhi : k < (n : ℤ) + 1 := by exact_mod_cast (hre ▸ hs.2)
    exact hsn (by rw [hsk]; exact_mod_cast (by omega : k = n))

private lemma pole_holo_residue_and_shift {F g : ℂ → ℂ} {a b : ℝ} {s₀ : ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hs₀_lo : a < s₀.re) (hs₀_hi : s₀.re < b) (hs₀_im : s₀.im = 0)
    (hdiff : DifferentiableOn ℂ g {s : ℂ | a - 1 / 4 < s.re ∧ s.re < b + 1 / 4})
    (heq : ∀ s : ℂ, a - 1 / 4 < s.re → s.re < b + 1 / 4 → s ≠ s₀ →
      g s / (s - s₀) ^ m = F s) :
    (AnalyticAt ℂ g s₀ ∧ (∀ᶠ s in 𝓝[≠] s₀, g s = (s - s₀) ^ m * F s) ∧
      TauCeti.Contour.residue F s₀ =
        ((m - 1).factorial : ℂ)⁻¹ * iteratedDeriv (m - 1) g s₀) ∧
    ((∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧ ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
        ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B / (1 + t ^ 2)) →
      verticalLineIntegral b F = TauCeti.Contour.residue F s₀ + verticalLineIntegral a F) := by
  have hopen := isOpen_re_strip (a - 1 / 4) (b + 1 / 4)
  have hs₀_mem : s₀ ∈ {s : ℂ | a - 1 / 4 < s.re ∧ s.re < b + 1 / 4} :=
    ⟨by linarith, by linarith⟩
  have han : AnalyticAt ℂ g s₀ := (hdiff.analyticOnNhd hopen) s₀ hs₀_mem
  have hcongr : F =ᶠ[𝓝[≠] s₀] fun s ↦ g s / (s - s₀) ^ m := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs₀_mem), self_mem_nhdsWithin] with
      s hs hne
    exact (heq s hs.1 hs.2 hne).symm
  have hres_form : TauCeti.Contour.residue F s₀ =
      ((m - 1).factorial : ℂ)⁻¹ * iteratedDeriv (m - 1) g s₀ := by
    have hcongr' : F =ᶠ[𝓝[≠] s₀] fun s ↦ g s / (s - s₀) ^ (m - 1 + 1) := by
      simpa [Nat.sub_add_cancel hm] using hcongr
    rw [TauCeti.Contour.residue_congr_nhdsNE hcongr',
      TauCeti.Contour.residue_div_sub_pow_of_analyticAt han (m - 1), div_eq_inv_mul]
  refine ⟨⟨han, ?_, hres_form⟩, fun ⟨B, T₀, hB, hT₀, hdec⟩ ↦ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs₀_mem), self_mem_nhdsWithin] with
      s hs hne
    rw [← heq s hs.1 hs.2 hne, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hne))]
  · have hsh := vertical_contour_shift_pole (g := g) (a := a) (b := b) (ε := 1 / 4) (s₀ := s₀)
      (m := m) hm (by norm_num) hs₀_lo hs₀_hi hdiff
      ⟨B, T₀, hB, by simpa [hs₀_im] using hT₀, fun σ t hσ ht ↦ by
        have hne : ((σ : ℂ) + (t : ℂ) * I) ≠ s₀ := fun h ↦ by
          have him : t = 0 := by simpa [hs₀_im] using congrArg Complex.im h
          subst him; simp at ht; linarith
        rw [heq _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) hne]
        exact hdec σ t hσ ht⟩
    have hline (c : ℝ) (h1 : a - 1 / 4 < c) (h2 : c < b + 1 / 4) (hne : c ≠ s₀.re) :
        verticalLineIntegral c (fun s ↦ g s / (s - s₀) ^ m) = verticalLineIntegral c F := by
      rw [verticalLineIntegral_def, verticalLineIntegral_def]; congr 1
      exact integral_congr_ae (Eventually.of_forall fun t ↦ heq _ (by simpa using h1)
        (by simpa using h2) (fun h ↦ hne (by simpa using congrArg Complex.re h)))
    rw [hline b (by linarith) (by linarith) hs₀_hi.ne',
      hline a (by linarith) (by linarith) hs₀_lo.ne,
      ← TauCeti.Contour.residue_congr_nhdsNE hcongr] at hsh
    exact hsh.2.2

private lemma lambdaIntegrand_pole_zero_holo (K : Type*) [Field K] [NumberField K]
    {y : ℂ} (hy : y ≠ 0) :
    DifferentiableOn ℂ (fun s ↦ (-dedekindZetaMulSubOne K (1 - s)) *
      invSinDslope 0 s ^ Module.finrank ℚ K * y ^ (-s))
      {s : ℂ | (-1 / 2 : ℝ) - 1 / 4 < s.re ∧ s.re < (1 / 2 : ℝ) + 1 / 4} ∧
    ∀ s : ℂ, (-1 / 2 : ℝ) - 1 / 4 < s.re → s.re < (1 / 2 : ℝ) + 1 / 4 → s ≠ 0 →
      ((-dedekindZetaMulSubOne K (1 - s)) * invSinDslope 0 s ^ Module.finrank ℚ K * y ^ (-s)) /
        (s - 0) ^ (Module.finrank ℚ K + 1) =
        dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s) := by
  refine ⟨?_, fun s _ _ hs0 ↦ ?_⟩
  · let S : Set ℂ := {s : ℂ | (-1 / 2 : ℝ) - 1 / 4 < s.re ∧ s.re < (1 / 2 : ℝ) + 1 / 4}
    have h1 : DifferentiableOn ℂ (fun s ↦ -dedekindZetaMulSubOne K (1 - s)) S :=
      (NumberField.Hecke.differentiableOn_dedekindZetaMulSubOne.comp
        ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id) fun s hs ↦ by
          change 0 < (1 - s).re; simp; linarith [hs.2]).neg
    have h2 : DifferentiableOn ℂ (fun s ↦ invSinDslope 0 s ^ Module.finrank ℚ K) S :=
      ((differentiableOn_invSinDslope 0).mono fun s hs ↦ by
        simp only [mem_ofPred_eq, Int.cast_zero, zero_sub, zero_add] at hs ⊢
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩).pow (Module.finrank ℚ K)
    exact (h1.mul h2).mul (differentiable_cpow_neg hy).differentiableOn
  · have h1s0 : 1 - s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have h1s1 : 1 - s ≠ 1 := fun h ↦ hs0 (by linear_combination -h)
    rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul (K := K) h1s0 h1s1,
      invSinDslope_apply_of_ne (by simpa using hs0), sub_zero, Int.cast_zero, sub_zero,
      div_pow, pow_succ]
    field_simp [hs0, pow_ne_zero (Module.finrank ℚ K) hs0]; ring

private lemma lambdaIntegrand_pole_one_holo (K : Type*) [Field K] [NumberField K]
    {y : ℂ} (hy : y ≠ 0) :
    let φR : ℂ → ℂ := dslope (fun w ↦ (Complex.Gammaℝ w)⁻¹) 0
    let φC : ℂ → ℂ := dslope (fun w ↦ (Complex.Gammaℂ w)⁻¹) 0
    let ψ : ℂ → ℂ := fun w ↦ w * completedDedekindZeta₀ K w -
      (2 * zetaKernelConst K : ℂ) + (2 * zetaKernelConst K : ℂ) * w / (w - 1)
    let g₁ : ℂ → ℂ := fun s ↦ (absDiscr K : ℂ) ^ (-(1 - s) / 2) *
      (-1 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
      φR (1 - s) ^ nrRealPlaces K * φC (1 - s) ^ nrComplexPlaces K *
      ψ (1 - s) * invSinDslope 1 s ^ Module.finrank ℚ K * y ^ (-s)
    DifferentiableOn ℂ g₁ {s : ℂ | (1 / 2 : ℝ) - 1 / 4 < s.re ∧ s.re < (3 / 2 : ℝ) + 1 / 4} ∧
    ∀ s : ℂ, (1 / 2 : ℝ) - 1 / 4 < s.re → s.re < (3 / 2 : ℝ) + 1 / 4 → s ≠ 1 →
      g₁ s / (s - 1) ^ (nrComplexPlaces K + 1) =
        dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s) := by
  intro φR φC ψ g₁
  have hd := finrank_eq_nrRealPlaces_add_two_mul_nrComplexPlaces K
  have hr12 : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
    have := Module.finrank_pos (R := ℚ) (M := K); omega
  have hD0 : (absDiscr K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absDiscr_pos K).ne'
  refine ⟨?_, fun s _ _ hs1 ↦ ?_⟩
  · have h1sub : Differentiable ℂ (fun s : ℂ ↦ (1 : ℂ) - s) :=
      (differentiable_const _).sub differentiable_id
    have hD_diff : Differentiable ℂ (fun s : ℂ ↦ (absDiscr K : ℂ) ^ (-(1 - s) / 2)) := by
      rw [show (fun s : ℂ ↦ (absDiscr K : ℂ) ^ (-(1 - s) / 2)) =
          fun s : ℂ ↦ Complex.exp (Complex.log (absDiscr K : ℂ) * (-(1 - s) / 2)) from
        funext fun s ↦ Complex.cpow_def_of_ne_zero hD0 _]
      exact ((differentiable_const _).mul (h1sub.neg.div_const 2)).cexp
    have hφR : Differentiable ℂ φR := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_Gammaℝ_inv.differentiableOn)
    have hφC : Differentiable ℂ φC := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_Gammaℂ_inv.differentiableOn)
    have hψ : DifferentiableOn ℂ (fun s ↦ ψ (1 - s))
        {s : ℂ | (1 / 2 : ℝ) - 1 / 4 < s.re ∧ s.re < (3 / 2 : ℝ) + 1 / 4} := by
      refine ((h1sub.mul
        (NumberField.Hecke.differentiable_completedDedekindZeta₀.comp h1sub)).sub
        (differentiable_const _)).differentiableOn.add
        (((differentiable_const _).mul h1sub).differentiableOn.div
          (h1sub.sub (differentiable_const _)).differentiableOn fun s hs h0 ↦ ?_)
      have := congrArg Complex.re h0; simp at this; linarith [hs.1]
    have hsin_d : DifferentiableOn ℂ (fun s ↦ invSinDslope 1 s ^ Module.finrank ℚ K)
        {s : ℂ | (1 / 2 : ℝ) - 1 / 4 < s.re ∧ s.re < (3 / 2 : ℝ) + 1 / 4} :=
      ((differentiableOn_invSinDslope 1).mono fun s hs ↦ by
        simp only [mem_ofPred_eq, Int.cast_one] at hs ⊢
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩).pow (Module.finrank ℚ K)
    exact (((((hD_diff.differentiableOn.mul (differentiableOn_const _)).mul
      ((hφR.comp h1sub).pow _).differentiableOn).mul
      ((hφC.comp h1sub).pow _).differentiableOn).mul hψ).mul hsin_d).mul
      (differentiable_cpow_neg hy).differentiableOn
  · have hw0 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hw1 : (1 : ℂ) - s ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hφR_eq : (Complex.Gammaℝ (1 - s))⁻¹ = (1 - s) * φR (1 - s) := by
      dsimp [φR]; rw [dslope_of_ne _ hw0, slope_def_field, sub_zero,
        show (Complex.Gammaℝ 0)⁻¹ = 0 by
          rw [Complex.Gammaℝ_def, zero_div, Complex.Gamma_zero, mul_zero, inv_zero],
        sub_zero, mul_div_cancel₀ _ hw0]
    have hφC_eq : (Complex.Gammaℂ (1 - s))⁻¹ = (1 - s) * φC (1 - s) := by
      dsimp [φC]; rw [dslope_of_ne _ hw0, slope_def_field, sub_zero,
        show (Complex.Gammaℂ 0)⁻¹ = 0 by
          rw [Complex.Gammaℂ_def, Complex.Gamma_zero, mul_zero, inv_zero],
        sub_zero, mul_div_cancel₀ _ hw0]
    have hψ_eq : (1 - s) * completedDedekindZeta K (1 - s) = ψ (1 - s) := by
      dsimp [ψ]; rw [completedDedekindZeta_eq_add_poles]
      field_simp [hw0, sub_ne_zero.mpr hw1]
    have hζ_eq : dedekindZetaCont K (1 - s) =
        (absDiscr K : ℂ) ^ (-(1 - s) / 2) * (1 - s) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
          φR (1 - s) ^ nrRealPlaces K * φC (1 - s) ^ nrComplexPlaces K * ψ (1 - s) := by
      rw [dedekindZetaCont_def, ← absDiscr_def, hφR_eq, hφC_eq, mul_pow, mul_pow]
      have hp : (1 - s) ^ nrRealPlaces K * (1 - s) ^ nrComplexPlaces K =
          (1 - s) ^ (nrRealPlaces K + nrComplexPlaces K - 1) * (1 - s) := by
        rw [← pow_add, ← pow_succ, Nat.sub_add_cancel hr12]
      calc (absDiscr K : ℂ) ^ (-(1 - s) / 2) *
            ((1 - s) ^ nrRealPlaces K * φR (1 - s) ^ nrRealPlaces K) *
            ((1 - s) ^ nrComplexPlaces K * φC (1 - s) ^ nrComplexPlaces K) *
            completedDedekindZeta K (1 - s)
          = (absDiscr K : ℂ) ^ (-(1 - s) / 2) *
              ((1 - s) ^ nrRealPlaces K * (1 - s) ^ nrComplexPlaces K) *
              φR (1 - s) ^ nrRealPlaces K * φC (1 - s) ^ nrComplexPlaces K *
              completedDedekindZeta K (1 - s) := by ring
        _ = (absDiscr K : ℂ) ^ (-(1 - s) / 2) *
              (1 - s) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
              φR (1 - s) ^ nrRealPlaces K * φC (1 - s) ^ nrComplexPlaces K *
              ((1 - s) * completedDedekindZeta K (1 - s)) := by rw [hp]; ring
        _ = _ := by rw [hψ_eq]
    have hd_split : Module.finrank ℚ K =
        (nrRealPlaces K + nrComplexPlaces K - 1) + (nrComplexPlaces K + 1) := by omega
    dsimp only [g₁]
    rw [hζ_eq, invSinDslope_apply_of_ne (by simpa using hs1), Int.cast_one, div_pow,
      show (1 - s) ^ (nrRealPlaces K + nrComplexPlaces K - 1) =
        (-1 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
          (s - 1) ^ (nrRealPlaces K + nrComplexPlaces K - 1) by
        rw [← mul_pow]; congr 1; ring,
      show (s - 1) ^ Module.finrank ℚ K =
        (s - 1) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
          (s - 1) ^ (nrComplexPlaces K + 1) by
        rw [← pow_add, hd_split]]
    field_simp [pow_ne_zero (nrComplexPlaces K + 1) (sub_ne_zero.mpr hs1)]

private lemma lambdaIntegrand_pole_neg_nat_holo (K : Type*) [Field K] [NumberField K]
    {y : ℂ} (hy : y ≠ 0) (k : ℕ) :
    DifferentiableOn ℂ (fun s ↦ dedekindZetaCont K (1 - s) *
      invSinDslope (-(k + 1 : ℤ)) s ^ Module.finrank ℚ K * y ^ (-s))
      {s : ℂ | (-((k + 1 : ℕ) : ℝ) - 1 / 2) - 1 / 4 < s.re ∧
        s.re < (-(k : ℝ) - 1 / 2) + 1 / 4} ∧
    ∀ s : ℂ, (-((k + 1 : ℕ) : ℝ) - 1 / 2) - 1 / 4 < s.re →
      s.re < (-(k : ℝ) - 1 / 2) + 1 / 4 → s ≠ -(k + 1 : ℂ) →
      (dedekindZetaCont K (1 - s) * invSinDslope (-(k + 1 : ℤ)) s ^ Module.finrank ℚ K *
        y ^ (-s)) / (s - -(k + 1 : ℂ)) ^ Module.finrank ℚ K =
        dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s) := by
  refine ⟨?_, fun s _ _ hs0 ↦ ?_⟩
  · have h1 : DifferentiableOn ℂ (fun s ↦ dedekindZetaCont K (1 - s))
        {s : ℂ | (-((k + 1 : ℕ) : ℝ) - 1 / 2) - 1 / 4 < s.re ∧
          s.re < (-(k : ℝ) - 1 / 2) + 1 / 4} := fun s hs ↦ by
      have han :=
        NumberField.Hecke.analyticOnNhd_dedekindZetaCont_re_pos_ne_one (K := K) (1 - s)
          ⟨by simp; linarith [hs.2], fun h ↦ by
            have := congrArg Complex.re h; simp at this; linarith [hs.2]⟩
      exact (han.differentiableAt.comp s
        ((differentiableAt_const _).sub differentiableAt_id)).differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun s ↦ invSinDslope (-(k + 1 : ℤ)) s ^ Module.finrank ℚ K)
        {s : ℂ | (-((k + 1 : ℕ) : ℝ) - 1 / 2) - 1 / 4 < s.re ∧
          s.re < (-(k : ℝ) - 1 / 2) + 1 / 4} :=
      ((differentiableOn_invSinDslope (-(k + 1 : ℤ))).mono fun s hs ↦ by
        simp only [mem_ofPred_eq] at hs ⊢; push_cast at hs ⊢
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩).pow (Module.finrank ℚ K)
    exact (h1.mul h2).mul (differentiable_cpow_neg hy).differentiableOn
  · have hcast : ((-(k + 1 : ℤ) : ℤ) : ℂ) = -(k + 1 : ℂ) := by push_cast; ring
    rw [invSinDslope_apply_of_ne (by rwa [hcast]), hcast, div_pow]
    field_simp [pow_ne_zero (Module.finrank ℚ K) (sub_ne_zero.mpr hs0)]

/-- Explicit `iteratedDeriv` formula for the residue of the $\lambda_K$-integrand at $s = 0$
(order $d + 1$, Lemma 3.2, `Number_field_extension_of_Ramanujan_id._Bansal.tex:423`). -/
theorem lambdaIntegrand_residue_zero_eq_iteratedDeriv (K : Type*) [Field K] [NumberField K]
    {y : ℂ} (hy : y ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), g s = s ^ (Module.finrank ℚ K + 1) *
        (dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s))) ∧
      TauCeti.Contour.residue (fun s ↦ dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)) 0 =
        ((Module.finrank ℚ K).factorial : ℂ)⁻¹ * iteratedDeriv (Module.finrank ℚ K) g 0 := by
  obtain ⟨hdiff, heq⟩ := lambdaIntegrand_pole_zero_holo K hy
  have h := (pole_holo_residue_and_shift (m := Module.finrank ℚ K + 1) (Nat.succ_pos _)
    (by norm_num) (by norm_num) (by simp) hdiff heq).1
  exact ⟨_, h.1, by simpa only [sub_zero] using h.2.1, by simpa using h.2.2⟩

/-- Explicit `iteratedDeriv` formula for the residue of the $\lambda_K$-integrand at $s = 1$
(order $r_2 + 1$, Lemma 3.2, `Number_field_extension_of_Ramanujan_id._Bansal.tex:424`). -/
theorem lambdaIntegrand_residue_one_eq_iteratedDeriv (K : Type*) [Field K] [NumberField K]
    {y : ℂ} (hy : y ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      (∀ᶠ s in 𝓝[≠] (1 : ℂ), g s = (s - 1) ^ (nrComplexPlaces K + 1) *
        (dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s))) ∧
      TauCeti.Contour.residue (fun s ↦ dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)) 1 =
        ((nrComplexPlaces K).factorial : ℂ)⁻¹ * iteratedDeriv (nrComplexPlaces K) g 1 := by
  obtain ⟨hdiff, heq⟩ := lambdaIntegrand_pole_one_holo K hy
  have h := (pole_holo_residue_and_shift (m := nrComplexPlaces K + 1) (Nat.succ_pos _)
    (by norm_num) (by norm_num) (by simp) hdiff heq).1
  exact ⟨_, h.1, h.2.1, by simpa using h.2.2⟩

/-- Explicit `iteratedDeriv` formula for the residue of the $\lambda_K$-integrand at
$s = -(k + 1)$ (order $d$, Lemma 3.2, `Number_field_extension_of_Ramanujan_id._Bansal.tex:425`). -/
theorem lambdaIntegrand_residue_neg_nat_eq_iteratedDeriv (K : Type*) [Field K] [NumberField K]
    {y : ℂ} (hy : y ≠ 0) (k : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (-(k + 1 : ℂ)) ∧
      (∀ᶠ s in 𝓝[≠] (-(k + 1 : ℂ)), g s = (s + (k + 1 : ℂ)) ^ Module.finrank ℚ K *
        (dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s))) ∧
      TauCeti.Contour.residue (fun s ↦ dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)) (-(k + 1 : ℂ)) =
        ((Module.finrank ℚ K - 1).factorial : ℂ)⁻¹ *
          iteratedDeriv (Module.finrank ℚ K - 1) g (-(k + 1 : ℂ)) := by
  obtain ⟨hdiff, heq⟩ := lambdaIntegrand_pole_neg_nat_holo K hy k
  have h := (pole_holo_residue_and_shift (m := Module.finrank ℚ K) Module.finrank_pos
    (by simp; linarith) (by simp; linarith) (by simp) hdiff heq).1
  exact ⟨_, h.1, by simpa only [sub_neg_eq_add] using h.2.1, h.2.2⟩

/-! ### Part 2: Residue Series Expansion of $\lambda_K$ (Lemma 3.2) -/

private lemma norm_dedekindZetaCont_le_of_three_halves_le_re
    (K : Type*) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, (3 / 2 : ℝ) ≤ w.re → ‖dedekindZetaCont K w‖ ≤ M := by
  let f : ℕ → ℂ := fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)
  have hsum : LSeriesSummable f (3 / 2 : ℂ) :=
    (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff (K := K)).mpr (by norm_num)
  refine ⟨∑' n : ℕ, ‖LSeries.term f (3 / 2 : ℂ) n‖,
    tsum_nonneg fun _ ↦ norm_nonneg _, fun w hw ↦ ?_⟩
  have hw1 : 1 < w.re := by linarith
  rw [dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hw1,
    TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  have hsum_w : Summable (fun n ↦ ‖LSeries.term f w n‖) :=
    ((TauCeti.LSeriesSummable_dedekindZetaCoeff_iff (K := K)).mpr hw1).norm
  refine (norm_tsum_le_tsum_norm hsum_w).trans
    (Summable.tsum_le_tsum (fun n ↦ ?_) hsum_w hsum.norm)
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, norm_div]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((3 / 2 : ℂ)).re = (3 / 2 : ℝ) by norm_num]
    exact div_le_div_of_nonneg_left (norm_nonneg _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hw)

private lemma norm_sin_pi_neg_half_int_ge (N : ℕ) (t : ℝ) :
    (1 / 2 : ℝ) * Real.exp (Real.pi * |t|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ := by
  have harg : (Real.pi : ℂ) * (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      ((Real.pi : ℂ) * ((t : ℂ) * I) - (Real.pi : ℂ) / 2) - (N : ℂ) * (Real.pi : ℂ) := by
    push_cast; ring
  have hcos_pi : Complex.cos ((N : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ N := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      show (N : ℝ) * Real.pi = ((N : ℤ) : ℝ) * Real.pi by norm_cast, Real.cos_int_mul_pi]
    push_cast; rfl
  have hsin_sub : Complex.sin (((Real.pi : ℂ) * ((t : ℂ) * I) - (Real.pi : ℂ) / 2) -
      (N : ℂ) * (Real.pi : ℂ)) =
      -Complex.cos ((Real.pi : ℂ) * ((t : ℂ) * I)) * (-1 : ℂ) ^ N := by
    rw [Complex.sin_sub, Complex.sin_nat_mul_pi, mul_zero, sub_zero,
      Complex.sin_sub_pi_div_two, hcos_pi]
  have hcos : Complex.cos ((Real.pi : ℂ) * ((t : ℂ) * I)) =
      (Real.cosh (Real.pi * t) : ℂ) := by
    rw [show (Real.pi : ℂ) * ((t : ℂ) * I) = ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [harg, hsin_sub, hcos, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(Real.pi * t))]
  · rw [abs_of_neg ht, mul_neg]; linarith [Real.exp_pos (Real.pi * t)]

private lemma norm_verticalLineIntegral_neg_half_int_le (K : Type*) [Field K] [NumberField K]
    {y : ℂ} (hy : 0 < y.re) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ N : ℕ,
      ‖verticalLineIntegral (-(N : ℝ) - 1 / 2) (fun s ↦
        dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s))‖ ≤
        K₀ * ‖y‖ ^ N := by
  set d := Module.finrank ℚ K
  have hy0 : y ≠ 0 := fun h ↦ hy.ne' (by simp [h])
  have harg : |y.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  set c : ℝ := (d : ℝ) * Real.pi - |y.arg|
  have hc : 0 < c := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < d)
    nlinarith [Real.pi_pos]
  obtain ⟨M, hM, hζ⟩ := norm_dedekindZetaCont_le_of_three_halves_le_re K
  have hint_exp := integrable_exp_neg_mul_abs hc
  set Iexp : ℝ := ∫ t : ℝ, Real.exp (-c * |t|)
  have hIexp : 0 ≤ Iexp := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨(1 / (2 * Real.pi)) * (M * 2 ^ d * ‖y‖ ^ (1 / 2 : ℝ) * Iexp), by positivity,
    fun N ↦ ?_⟩
  set σN : ℝ := -(N : ℝ) - 1 / 2
  rw [verticalLineIntegral_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hpt (t : ℝ) :
      ‖dedekindZetaCont K (1 - ((σN : ℂ) + (t : ℂ) * I)) /
        Complex.sin ((Real.pi : ℂ) * ((σN : ℂ) + (t : ℂ) * I)) ^ d *
        y ^ (-((σN : ℂ) + (t : ℂ) * I))‖ ≤
        M * 2 ^ d * ‖y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ N * Real.exp (-c * |t|) := by
    have h1 : ‖dedekindZetaCont K (1 - ((σN : ℂ) + (t : ℂ) * I))‖ ≤ M :=
      hζ _ (by simp [σN]; linarith [Nat.cast_nonneg (α := ℝ) N])
    have h2 : (1 / 2 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|) ≤
        ‖Complex.sin ((Real.pi : ℂ) * ((σN : ℂ) + (t : ℂ) * I))‖ ^ d := by
      calc (1 / 2 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|)
          = ((1 / 2 : ℝ) * Real.exp (Real.pi * |t|)) ^ d := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (norm_sin_pi_neg_half_int_ge N t) d
    have h3 : ‖y ^ (-((σN : ℂ) + (t : ℂ) * I))‖ ≤
        ‖y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ N * Real.exp (|y.arg| * |t|) := by
      rw [Complex.norm_cpow_of_ne_zero hy0,
        show (-((σN : ℂ) + (t : ℂ) * I)).re = (N : ℝ) + 1 / 2 by simp [σN]; ring,
        show (-((σN : ℂ) + (t : ℂ) * I)).im = -t by simp,
        Real.rpow_add (norm_pos_iff.mpr hy0), Real.rpow_natCast, mul_neg, Real.exp_neg,
        div_inv_eq_mul, mul_comm (‖y‖ ^ N)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [← abs_mul]; exact le_abs_self _
    rw [norm_mul, norm_div, norm_pow]
    have hden_pos : 0 < (1 / 2 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|) := by positivity
    calc ‖dedekindZetaCont K (1 - ((σN : ℂ) + (t : ℂ) * I))‖ /
          ‖Complex.sin ((Real.pi : ℂ) * ((σN : ℂ) + (t : ℂ) * I))‖ ^ d *
          ‖y ^ (-((σN : ℂ) + (t : ℂ) * I))‖
        ≤ M / ((1 / 2 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|)) *
            (‖y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ N * Real.exp (|y.arg| * |t|)) := by gcongr
      _ = M * 2 ^ d * ‖y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ N * Real.exp (-c * |t|) := by
          rw [show (1 / 2 : ℝ) ^ d = (2 ^ d : ℝ)⁻¹ by rw [one_div, inv_pow],
            div_mul_eq_div_div, div_inv_eq_mul, div_eq_mul_inv, ← Real.exp_neg]
          have hex : Real.exp (-((d : ℝ) * Real.pi * |t|)) * Real.exp (|y.arg| * |t|) =
              Real.exp (-c * |t|) := by rw [← Real.exp_add]; congr 1; dsimp [c]; ring
          rw [← hex]; ring
  have hint_bd : ‖∫ t : ℝ, dedekindZetaCont K (1 - ((σN : ℂ) + (t : ℂ) * I)) /
      Complex.sin ((Real.pi : ℂ) * ((σN : ℂ) + (t : ℂ) * I)) ^ d *
      y ^ (-((σN : ℂ) + (t : ℂ) * I))‖ ≤
      M * 2 ^ d * ‖y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ N * Iexp :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hint_exp.const_mul _) (Eventually.of_forall hpt)).trans_eq (integral_const_mul _ _))
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, _‖
      ≤ (1 / (2 * Real.pi)) * (M * 2 ^ d * ‖y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ N * Iexp) := by gcongr
    _ = (1 / (2 * Real.pi)) * (M * 2 ^ d * ‖y‖ ^ (1 / 2 : ℝ) * Iexp) * ‖y‖ ^ N := by ring

/-- **Lemma 3.2 (`HasSum` form)**: for $0 < \delta < 1$,
$\mathrm{Re}(y) > 0$, and $|y| < 1$, the negative-integer residues of the
$\lambda_K$-integrand sum unconditionally to
$\lambda_K(y) - \mathrm{Res}_{s=0} - \mathrm{Res}_{s=1}$. -/
theorem numberFieldLambda_hasSum_residues (K : Type*) [Field K] [NumberField K]
    {y : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y.re) (hy_norm : ‖y‖ < 1) :
    HasSum
      (fun k : ℕ ↦ TauCeti.Contour.residue (fun s ↦ dedekindZetaCont K (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)) (-(k + 1 : ℂ)))
      (numberFieldLambda K y δ -
        TauCeti.Contour.residue (fun s ↦ dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)) 0 -
        TauCeti.Contour.residue (fun s ↦ dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)) 1) := by
  set F : ℂ → ℂ := fun s ↦ dedekindZetaCont K (1 - s) /
    Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)
  have hy0 : y ≠ 0 := fun h ↦ hy.ne' (by simp [h])
  have hlam : numberFieldLambda K y δ = verticalLineIntegral (3 / 2) F := by
    rw [numberFieldLambda_indep_delta K hy hδ0 hδ1 (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num),
      numberFieldLambda_def, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  have hshift1 : verticalLineIntegral (3 / 2) F =
      TauCeti.Contour.residue F 1 + verticalLineIntegral (1 / 2) F := by
    obtain ⟨hdiff, heq⟩ := lambdaIntegrand_pole_one_holo K hy0
    exact (pole_holo_residue_and_shift (m := nrComplexPlaces K + 1) (Nat.succ_pos _)
      (by norm_num) (by norm_num) (by simp) hdiff heq).2
      (exists_norm_lambdaIntegrand_le_strip K (1 / 2) (3 / 2) hy)
  have hshift0 : verticalLineIntegral (1 / 2) F =
      TauCeti.Contour.residue F 0 + verticalLineIntegral (-1 / 2) F := by
    obtain ⟨hdiff, heq⟩ := lambdaIntegrand_pole_zero_holo K hy0
    exact (pole_holo_residue_and_shift (m := Module.finrank ℚ K + 1) (Nat.succ_pos _)
      (by norm_num) (by norm_num) (by simp) hdiff heq).2
      (exists_norm_lambdaIntegrand_le_strip K (-1 / 2) (1 / 2) hy)
  have hstep (k : ℕ) : verticalLineIntegral (-(k : ℝ) - 1 / 2) F =
      TauCeti.Contour.residue F (-(k + 1 : ℂ)) +
        verticalLineIntegral (-((k + 1 : ℕ) : ℝ) - 1 / 2) F := by
    obtain ⟨hdiff, heq⟩ := lambdaIntegrand_pole_neg_nat_holo K hy0 k
    exact (pole_holo_residue_and_shift (m := Module.finrank ℚ K) Module.finrank_pos
      (by simp; linarith) (by simp; linarith) (by simp) hdiff heq).2
      (exists_norm_lambdaIntegrand_le_strip K (-((k + 1 : ℕ) : ℝ) - 1 / 2)
        (-(k : ℝ) - 1 / 2) hy)
  have htele (N : ℕ) :
      ∑ k ∈ Finset.range N, TauCeti.Contour.residue F (-(k + 1 : ℂ)) =
        (numberFieldLambda K y δ - TauCeti.Contour.residue F 0 - TauCeti.Contour.residue F 1) -
          verticalLineIntegral (-(N : ℝ) - 1 / 2) F := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, neg_zero, zero_sub]
      rw [hlam, hshift1, hshift0, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]; ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hstep N]
      simp only [Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨K₀, _, htail⟩ := norm_verticalLineIntegral_neg_half_int_le K hy
  have htail_tend :
      Tendsto (fun N : ℕ ↦ verticalLineIntegral (-(N : ℝ) - 1 / 2) F) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hgeom : Tendsto (fun N : ℕ ↦ K₀ * ‖y‖ ^ N) atTop (𝓝 (K₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg y) hy_norm)
    rw [mul_zero] at hgeom
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall htail)
  have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        TauCeti.Contour.residue F (-(k + 1 : ℂ))) atTop
      (𝓝 (numberFieldLambda K y δ - TauCeti.Contour.residue F 0 -
        TauCeti.Contour.residue F 1)) := by
    simp_rw [htele]; simpa using tendsto_const_nhds.sub htail_tend
  have hsummable : Summable (fun k : ℕ ↦ TauCeti.Contour.residue F (-(k + 1 : ℂ))) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ K₀ * (1 + ‖y‖) * ‖y‖ ^ k)
      ((summable_geometric_of_lt_one (norm_nonneg y) hy_norm).mul_left _) fun k ↦ ?_
    have heq : TauCeti.Contour.residue F (-(k + 1 : ℂ)) =
        verticalLineIntegral (-(k : ℝ) - 1 / 2) F -
          verticalLineIntegral (-((k + 1 : ℕ) : ℝ) - 1 / 2) F := by rw [hstep k]; ring
    rw [heq]
    calc ‖verticalLineIntegral (-(k : ℝ) - 1 / 2) F -
            verticalLineIntegral (-((k + 1 : ℕ) : ℝ) - 1 / 2) F‖
        ≤ ‖verticalLineIntegral (-(k : ℝ) - 1 / 2) F‖ +
            ‖verticalLineIntegral (-((k + 1 : ℕ) : ℝ) - 1 / 2) F‖ := norm_sub_le _ _
      _ ≤ K₀ * ‖y‖ ^ k + K₀ * ‖y‖ ^ (k + 1) := add_le_add (htail k) (htail (k + 1))
      _ = K₀ * (1 + ‖y‖) * ‖y‖ ^ k := by rw [pow_succ]; ring
  exact hsummable.hasSum_iff_tendsto_nat.mpr hsum_tend

/-- **Lemma 3.2**: residue series representation of
$\lambda_K(y)$ for $0 < \delta < 1$, $\mathrm{Re}(y) > 0$, and $|y| < 1$. -/
theorem numberFieldLambda_eq_residue_sum (K : Type*) [Field K] [NumberField K]
    {y : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y.re) (hy_norm : ‖y‖ < 1) :
    numberFieldLambda K y δ =
      TauCeti.Contour.residue (fun s ↦ dedekindZetaCont K (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)) 0 +
      TauCeti.Contour.residue (fun s ↦ dedekindZetaCont K (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)) 1 +
      ∑' k : ℕ, TauCeti.Contour.residue (fun s ↦ dedekindZetaCont K (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s)) (-(k + 1 : ℂ)) := by
  have h := (numberFieldLambda_hasSum_residues K hδ0 hδ1 hy hy_norm).tsum_eq
  linear_combination -h

/-! ### Part 3: Digamma Power Series and Remark 1 ($\mathbb{F} = \mathbb{Q}$) -/

private lemma digamma_row_hasSum {y : ℂ} (hy : ‖y‖ < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * y ^ (k + 1) / ((n + 1 : ℕ) : ℂ) ^ (k + 2))
      (1 / (y + 1 + (n : ℂ)) - 1 / ((n : ℂ) + 1)) := by
  have hm0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hm_norm : (1 : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n
  have hq : ‖-y / ((n + 1 : ℕ) : ℂ)‖ < 1 := by
    rw [norm_div, norm_neg]; exact (div_le_self (norm_nonneg y) hm_norm).trans_lt hy
  have hgs := (hasSum_geometric_of_norm_lt_one hq).mul_left
    ((-y / ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ))⁻¹)
  have hmy0 : ((n + 1 : ℕ) : ℂ) + y ≠ 0 := fun h0 ↦ by
    have : ‖y‖ = ‖((n + 1 : ℕ) : ℂ)‖ := by
      rw [show y = -((n + 1 : ℕ) : ℂ) by linear_combination h0, norm_neg]
    linarith
  have hterm (k : ℕ) :
      (-y / ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ))⁻¹ * (-y / ((n + 1 : ℕ) : ℂ)) ^ k =
        (-1 : ℂ) ^ (k + 1) * y ^ (k + 1) / ((n + 1 : ℕ) : ℂ) ^ (k + 2) := by
    rw [div_pow, show -y = (-1 : ℂ) * y by ring, mul_pow, pow_succ' (-1 : ℂ), pow_succ' y,
      pow_add ((n + 1 : ℕ) : ℂ) k 2]
    field_simp [hm0]
  have hsum : (-y / ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ))⁻¹ *
      (1 - (-y / ((n + 1 : ℕ) : ℂ)))⁻¹ = 1 / (y + 1 + (n : ℂ)) - 1 / ((n : ℂ) + 1) := by
    have hden : 1 - (-y / ((n + 1 : ℕ) : ℂ)) = (((n + 1 : ℕ) : ℂ) + y) / ((n + 1 : ℕ) : ℂ) := by
      field_simp [hm0]; ring
    rw [hden, show y + 1 + (n : ℂ) = ((n + 1 : ℕ) : ℂ) + y by push_cast; ring,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl]
    field_simp [hm0, hmy0]; ring
  rw [← hsum]
  exact hgs.congr_fun fun k ↦ (hterm k).symm

private lemma digamma_double_summable {y : ℂ} (hy : ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦
      (-1 : ℂ) ^ (p.2 + 1) * y ^ (p.2 + 1) / ((p.1 + 1 : ℕ) : ℂ) ^ (p.2 + 2)) := by
  rw [← summable_norm_iff, summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  have hfnorm (n k : ℕ) :
      ‖(-1 : ℂ) ^ (k + 1) * y ^ (k + 1) / ((n + 1 : ℕ) : ℂ) ^ (k + 2)‖ =
        (‖y‖ / ((n + 1 : ℕ) : ℝ) ^ 2) * (‖y‖ / ((n + 1 : ℕ) : ℝ)) ^ k := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, div_pow, pow_succ' ‖y‖, pow_add _ k 2]
    have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hm]
  simp_rw [hfnorm]
  have hq (n : ℕ) : ‖y‖ / ((n + 1 : ℕ) : ℝ) < 1 :=
    (div_le_self (norm_nonneg y) (by exact_mod_cast Nat.succ_pos n :
      (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))).trans_lt hy
  refine ⟨fun n ↦ (summable_geometric_of_lt_one (by positivity) (hq n)).mul_left _, ?_⟩
  have h2 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun n ↦ ?_)
    (h2.mul_left (‖y‖ / (1 - ‖y‖)))
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (hq n)]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hinv : (1 - ‖y‖ / ((n + 1 : ℕ) : ℝ))⁻¹ ≤ (1 - ‖y‖)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith [div_le_self (norm_nonneg y) h1])
  calc (‖y‖ / ((n + 1 : ℕ) : ℝ) ^ 2) * (1 - ‖y‖ / ((n + 1 : ℕ) : ℝ))⁻¹
      ≤ (‖y‖ / ((n + 1 : ℕ) : ℝ) ^ 2) * (1 - ‖y‖)⁻¹ := by gcongr
    _ = (‖y‖ / (1 - ‖y‖)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring

/-- Power series expansion of the digamma function $\psi(y + 1)$ on the open unit disk $|y| < 1$. -/
theorem digamma_add_one_eq_tsum {y : ℂ} (hy : ‖y‖ < 1) :
    Complex.digamma (y + 1) =
      -(Real.eulerMascheroniConstant : ℂ) -
        ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * riemannZeta (k + 2) * y ^ (k + 1) := by
  have hne : ∀ m : ℕ, y + 1 ≠ -(m : ℂ) := fun m h ↦ by
    have hnorm : ‖y‖ = ((m + 1 : ℕ) : ℝ) := by
      rw [show y = -((m + 1 : ℕ) : ℂ) by push_cast; linear_combination h, norm_neg,
        Complex.norm_natCast]
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  rw [Complex.digamma_eq_gaussSeries hne]
  let f : ℕ → ℕ → ℂ := fun n k ↦
    (-1 : ℂ) ^ (k + 1) * y ^ (k + 1) / ((n + 1 : ℕ) : ℂ) ^ (k + 2)
  have hrow (n : ℕ) : 1 / ((n : ℂ) + 1) - 1 / (y + 1 + (n : ℂ)) = -(∑' k : ℕ, f n k) := by
    rw [(digamma_row_hasSum hy n).tsum_eq]; ring
  have hprod : Summable (Function.uncurry f) := digamma_double_summable hy
  have hcol (k : ℕ) :
      ∑' n : ℕ, f n k = (-1 : ℂ) ^ (k + 1) * riemannZeta (k + 2) * y ^ (k + 1) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_cast; omega : 1 < ((k + 2 : ℂ)).re)]
    have hrew (n : ℕ) : f n k =
        (-1 : ℂ) ^ (k + 1) * y ^ (k + 1) * (1 / ((n : ℂ) + 1) ^ (k + 2 : ℂ)) := by
      dsimp only [f]
      rw [show (k + 2 : ℂ) = ((k + 2 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]
      push_cast; ring
    simp_rw [hrew, tsum_mul_left]; ring
  simp_rw [hrow]
  rw [tsum_neg, ← hprod.tsum_comm]
  simp_rw [hcol]; ring

/-- Explicit residue at $s = 0$ in Remark 1 ($\mathbb{F} = \mathbb{Q}$):
$R_0^{(2)}(y) = \frac{1}{\pi}(\gamma + \log y)$. -/
theorem numberFieldLambda_rat_residue_zero {y : ℂ} (hy : y ≠ 0) :
    TauCeti.Contour.residue (fun s ↦ dedekindZetaCont ℚ (1 - s) /
      Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * y ^ (-s)) 0 =
      ((Real.eulerMascheroniConstant : ℂ) + Complex.log y) / (Real.pi : ℂ) := by
  let g₀ : ℂ → ℂ := fun s ↦ (-riemannZeta₁ (1 - s)) * invSinDslope 0 s * y ^ (-s)
  have hcongr : (fun s ↦ dedekindZetaCont ℚ (1 - s) /
      Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * y ^ (-s)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s ↦ g₀ s / (s - 0) ^ (1 + 1) := by
    have hnhd : {s : ℂ | s ≠ 1} ∈ 𝓝 (0 : ℂ) := isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhd, self_mem_nhdsWithin] with s hs1 hs0
    have hs0' : s ≠ 0 := hs0
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have h1s1 : 1 - s ≠ 1 := fun h ↦ hs0' (by linear_combination -h)
    dsimp only [g₀]
    rw [Module.finrank_self, pow_one,
      NumberField.IdelicZeta.dedekindZetaCont_rat_eq_riemannZeta_of_ne_zero_ne_one h1s0 h1s1,
      riemannZeta_eq_inv_sub_mul h1s1, invSinDslope_apply_of_ne (by simpa using hs0'), sub_zero,
      Int.cast_zero, sub_zero, show (1 : ℂ) - s - 1 = -s by ring, pow_two]
    field_simp [hs0']
  have h1sub : Differentiable ℂ (fun s : ℂ ↦ (1 : ℂ) - s) :=
    (differentiable_const _).sub differentiable_id
  have hg₀_diff : DifferentiableOn ℂ g₀ {s : ℂ | (-1 : ℝ) < s.re ∧ s.re < 1} :=
    ((differentiable_riemannZeta₁.comp h1sub).neg.differentiableOn.mul
      (by simpa using differentiableOn_invSinDslope 0)).mul
      (differentiable_cpow_neg hy).differentiableOn
  have hg₀_an : AnalyticAt ℂ g₀ 0 :=
    (hg₀_diff.analyticOnNhd (isOpen_re_strip (-1) 1)) 0 (by simp)
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg₀_an 1, Nat.factorial_one, Nat.cast_one,
    div_one, iteratedDeriv_one]
  have hd1 : HasDerivAt (fun s : ℂ ↦ -riemannZeta₁ (1 - s))
      (Real.eulerMascheroniConstant : ℂ) 0 := by
    have h : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) (1 - (0 : ℂ)) := by
      rw [sub_zero, ← deriv_riemannZeta₁_one]
      exact (differentiable_riemannZeta₁ 1).hasDerivAt
    have hsub : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 0 := by
      have h0 : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (0 - 1) 0 :=
        (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))
      rwa [zero_sub] at h0
    have hcomp : HasDerivAt (fun s : ℂ ↦ -riemannZeta₁ (1 - s))
        (-((Real.eulerMascheroniConstant : ℂ) * (-1))) 0 := (h.comp (0 : ℂ) hsub).neg
    rwa [mul_neg_one, neg_neg] at hcomp
  have hsin_even (s : ℂ) : invSinDslope 0 s = invSinDslope 0 (-s) := by
    by_cases hs : s = 0
    · subst hs; simp
    · rw [invSinDslope_apply_of_ne (by simpa using neg_ne_zero.mpr hs),
        invSinDslope_apply_of_ne (by simpa using hs), Int.cast_zero, sub_zero, sub_zero,
        mul_neg, Complex.sin_neg, neg_div_neg_eq]
  have hd2_diff : DifferentiableAt ℂ (invSinDslope 0) 0 := by
    have hm : (0 : ℂ) ∈ {s : ℂ | (-1 : ℝ) < s.re ∧ s.re < 1} := by simp
    exact ((differentiableOn_invSinDslope 0).mono (fun s hs ↦ by simpa using hs) 0
      hm).differentiableAt ((isOpen_re_strip (-1) 1).mem_nhds hm)
  have hd2_eq0 : deriv (invSinDslope 0) 0 = 0 := by
    have h0 : HasDerivAt (invSinDslope 0) (deriv (invSinDslope 0) 0) (-0 : ℂ) := by
      simpa using hd2_diff.hasDerivAt
    have hcomp : HasDerivAt (invSinDslope 0) (deriv (invSinDslope 0) 0 * -1) 0 :=
      (h0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall hsin_even)
    have heq := hd2_diff.hasDerivAt.unique hcomp
    linear_combination heq / 2
  have hd2 : HasDerivAt (invSinDslope 0) 0 0 := by
    simpa [hd2_eq0] using hd2_diff.hasDerivAt
  have hd3 : HasDerivAt (fun s : ℂ ↦ y ^ (-s)) (-Complex.log y) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hy)
  have hdg₀ : HasDerivAt g₀ _ 0 := (hd1.mul hd2).mul hd3
  rw [hdg₀.deriv, Pi.mul_apply, sub_zero, riemannZeta₁_one,
    show invSinDslope 0 (0 : ℂ) = (Real.pi : ℂ)⁻¹ by simpa using invSinDslope_self 0]
  have h0neg : (-0 : ℂ) = 0 := neg_zero
  rw [h0neg, Complex.cpow_zero]
  ring

/-- Explicit residue at $s = 1$ in Remark 1 ($\mathbb{F} = \mathbb{Q}$):
$R_1(y) = \frac{1}{2 \pi y}$. -/
theorem numberFieldLambda_rat_residue_one {y : ℂ} (hy : y ≠ 0) :
    TauCeti.Contour.residue (fun s ↦ dedekindZetaCont ℚ (1 - s) /
      Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * y ^ (-s)) 1 =
      1 / (2 * (Real.pi : ℂ) * y) := by
  let g₁ : ℂ → ℂ := fun s ↦ riemannZeta (1 - s) * invSinDslope 1 s * y ^ (-s)
  have hcongr : (fun s ↦ dedekindZetaCont ℚ (1 - s) /
      Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * y ^ (-s)) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s ↦ g₁ s / (s - 1) ^ (0 + 1) := by
    have hnhd : {s : ℂ | s ≠ 0} ∈ 𝓝 (1 : ℂ) := isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhd, self_mem_nhdsWithin] with s hs0 hs1
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have h1s1 : 1 - s ≠ 1 := fun h ↦ hs0 (by linear_combination -h)
    dsimp only [g₁]
    rw [Module.finrank_self, pow_one, pow_one,
      NumberField.IdelicZeta.dedekindZetaCont_rat_eq_riemannZeta_of_ne_zero_ne_one h1s0 h1s1,
      invSinDslope_apply_of_ne (by simpa using hs1), Int.cast_one]
    field_simp [sub_ne_zero.mpr hs1]
  have hg₁_an : AnalyticAt ℂ g₁ 1 := by
    have hζ : AnalyticAt ℂ (fun s ↦ riemannZeta (1 - s)) 1 :=
      (analyticOn_riemannZeta (1 - (1 : ℂ)) (by norm_num)).comp_of_eq
        (analyticAt_const.sub analyticAt_id) rfl
    have hm : (1 : ℂ) ∈ {s : ℂ | ((1 : ℤ) : ℝ) - 1 < s.re ∧ s.re < ((1 : ℤ) : ℝ) + 1} := by
      simp
    have hsin := ((differentiableOn_invSinDslope 1).analyticOnNhd
      (isOpen_re_strip _ _)) 1 hm
    have hpow := ((differentiable_cpow_neg hy).differentiableOn.analyticOnNhd isOpen_univ)
      1 (mem_univ _)
    exact (hζ.mul hsin).mul hpow
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg₁_an 0, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  dsimp only [g₁]
  rw [sub_self, riemannZeta_zero, show invSinDslope 1 (1 : ℂ) = -((Real.pi : ℂ)⁻¹) by
    simpa [inv_neg] using invSinDslope_self 1, Complex.cpow_neg_one]
  ring

/-- Explicit residue at $s = -(k + 1)$ in Remark 1 ($\mathbb{F} = \mathbb{Q}$):
$R_{-(k + 1)}(y) = \frac{(-1)^{k + 1} \zeta(k + 2) y^{k + 1}}{\pi}$. -/
theorem numberFieldLambda_rat_residue_neg_nat {y : ℂ} (hy : y ≠ 0) (k : ℕ) :
    TauCeti.Contour.residue (fun s ↦ dedekindZetaCont ℚ (1 - s) /
      Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * y ^ (-s)) (-(k + 1 : ℂ)) =
      (-1 : ℂ) ^ (k + 1) * riemannZeta (k + 2) * y ^ (k + 1) / (Real.pi : ℂ) := by
  let s₀ : ℂ := -(k + 1 : ℂ)
  let g : ℂ → ℂ := fun s ↦ riemannZeta (1 - s) * invSinDslope (-(k + 1 : ℤ)) s * y ^ (-s)
  have hcast : ((-(k + 1 : ℤ) : ℤ) : ℂ) = s₀ := by dsimp [s₀]; push_cast; ring
  have hcongr : (fun s ↦ dedekindZetaCont ℚ (1 - s) /
      Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * y ^ (-s)) =ᶠ[𝓝[≠] s₀]
      fun s ↦ g s / (s - s₀) ^ (0 + 1) := by
    have hs₀_re : s₀.re < 0 := by simp [s₀]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnhd : {s : ℂ | s.re < 0} ∈ 𝓝 s₀ := (Complex.isOpen_re_lt 0).mem_nhds hs₀_re
    filter_upwards [nhdsWithin_le_nhds hnhd, self_mem_nhdsWithin] with s hs_lt hne
    have hs0 : 1 - s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hs1 : 1 - s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    dsimp only [g]
    rw [Module.finrank_self, pow_one, pow_one,
      NumberField.IdelicZeta.dedekindZetaCont_rat_eq_riemannZeta_of_ne_zero_ne_one hs0 hs1,
      invSinDslope_apply_of_ne (by rwa [hcast]), hcast]
    field_simp [sub_ne_zero.mpr hne]
  have hg_an : AnalyticAt ℂ g s₀ := by
    have h1s : 1 - s₀ ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp [s₀] at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hζ : AnalyticAt ℂ (fun s ↦ riemannZeta (1 - s)) s₀ :=
      (analyticOn_riemannZeta (1 - s₀) h1s).comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
    have hm : s₀ ∈ {s : ℂ | ((-(k + 1 : ℤ) : ℤ) : ℝ) - 1 < s.re ∧
        s.re < ((-(k + 1 : ℤ) : ℤ) : ℝ) + 1} := by simp [s₀]; linarith
    have hsin := ((differentiableOn_invSinDslope (-(k + 1 : ℤ))).analyticOnNhd
      (isOpen_re_strip _ _)) s₀ hm
    have hpow := ((differentiable_cpow_neg hy).differentiableOn.analyticOnNhd isOpen_univ)
      s₀ (mem_univ _)
    exact (hζ.mul hsin).mul hpow
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  dsimp only [g]
  have h1s₀ : 1 - s₀ = (k : ℂ) + 2 := by dsimp [s₀]; ring
  have hinv_sin : invSinDslope (-(k + 1 : ℤ)) s₀ = (-1 : ℂ) ^ (k + 1) / (Real.pi : ℂ) := by
    rw [← hcast, invSinDslope_self, mul_inv,
      show ((-1 : ℂ) ^ (-(k + 1 : ℤ)))⁻¹ = (-1 : ℂ) ^ (k + 1) by
        rw [← zpow_neg, neg_neg, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast]]
    ring
  have hy_pow : y ^ (-s₀) = y ^ (k + 1) := by
    rw [show -s₀ = ((k + 1 : ℕ) : ℂ) by dsimp [s₀]; push_cast; ring, Complex.cpow_natCast]
  rw [h1s₀, hinv_sin, hy_pow]; ring

private lemma differentiableOn_numberFieldLambda_rat {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    DifferentiableOn ℂ (fun y ↦ numberFieldLambda ℚ y δ) {y : ℂ | 0 < y.re} := by
  intro y₀ hy₀
  have hy₀_re : 0 < y₀.re := hy₀
  set r : ℝ := y₀.re / 2 with hr_def
  have hr : 0 < r := half_pos hy₀_re
  have hball_re (y : ℂ) (hy : y ∈ Metric.ball y₀ r) : r < y.re ∧ r < ‖y‖ := by
    have hre : y₀.re - y.re < r := (Complex.re_le_norm (y₀ - y)).trans_lt (by
      simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hy)
    have hyre : r < y.re := by linarith [hr_def]
    exact ⟨hyre, hyre.trans_le (Complex.re_le_norm y)⟩
  let s : ℝ → ℂ := fun t ↦ ((1 + δ : ℝ) : ℂ) + (t : ℂ) * I
  let K0 : ℝ → ℂ := fun t ↦ dedekindZetaCont ℚ (1 - s t) /
    Complex.sin ((Real.pi : ℂ) * s t) ^ Module.finrank ℚ ℚ
  let F : ℂ → ℝ → ℂ := fun y t ↦ K0 t * y ^ (-s t)
  let F' : ℂ → ℝ → ℂ := fun y t ↦ K0 t * ((-s t) * y ^ (-s t - 1))
  have hc : ∀ k : ℤ, (1 + δ) ≠ (k : ℝ) := fun k h ↦ by
    have h1 : (1 : ℤ) < k := by exact_mod_cast (show (1 : ℝ) < k by linarith)
    have h2 : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by linarith)
    omega
  have hK0_cont : Continuous K0 := by
    have h1 := continuous_lambdaIntegrand_line ℚ hc one_ne_zero
    simpa [K0, s] using h1
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) volume := by
    filter_upwards [Metric.ball_mem_nhds y₀ hr] with y hy
    have hy0 : y ≠ 0 := fun h ↦ by have := (hball_re y hy).1; simp [h] at this; linarith
    simpa [F, K0, s] using (continuous_lambdaIntegrand_line ℚ hc hy0).aestronglyMeasurable
  have hF_int : Integrable (F y₀) volume := by
    simpa [F, K0, s] using integrable_lambdaIntegrand ℚ hc hy₀_re
  have hF'_meas : AEStronglyMeasurable (F' y₀) volume := by
    have hs_cont : Continuous s :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hpow_cont : Continuous (fun t : ℝ ↦ y₀ ^ (-s t - 1)) := by
      have hy₀0 : y₀ ≠ 0 := fun h ↦ by simp [h] at hy₀_re
      rw [show (fun t : ℝ ↦ y₀ ^ (-s t - 1)) =
          fun t : ℝ ↦ Complex.exp (Complex.log y₀ * (-s t - 1)) from
        funext fun t ↦ Complex.cpow_def_of_ne_zero hy₀0 _]
      exact (continuous_const.mul (hs_cont.neg.sub continuous_const)).cexp
    exact (hK0_cont.mul (hs_cont.neg.mul hpow_cont)).aestronglyMeasurable
  obtain ⟨Cζ, hCζ, Aζ, hAζ, hζ⟩ := exists_norm_dedekindZetaCont_le_strip ℚ (-δ) (-δ)
  obtain ⟨Btail, hBtail, hpoly⟩ := exists_poly_mul_exp_le_inv_one_add_sq (c := Real.pi / 2)
    (by positivity) (Cζ * 4 * (2 * r ^ (-(2 + δ)))) (Aζ + 1) (by positivity)
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hK0_cont.mul
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg).continuousOn
  set B : ℝ := max Btail (max M1 0 * (r ^ (-(2 + δ)) * Real.exp (Real.pi / 2)) * 2)
  have h_bound : ∀ᵐ t : ℝ, ∀ y ∈ Metric.ball y₀ r, ‖F' y t‖ ≤ B * (1 + t ^ 2)⁻¹ := by
    refine Eventually.of_forall fun t y hy ↦ ?_
    obtain ⟨hyre, hynorm⟩ := hball_re y hy
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hyre; linarith
    have harg : |y.arg| ≤ Real.pi / 2 :=
      (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hr.trans hyre))).le
    have hpow_bd : ‖y ^ (-s t - 1)‖ ≤ r ^ (-(2 + δ)) * Real.exp ((Real.pi / 2) * |t|) := by
      rw [Complex.norm_cpow_of_ne_zero hy0,
        show (-s t - 1).re = -(2 + δ) by simp [s]; ring,
        show (-s t - 1).im = -t by simp [s], mul_neg, Real.exp_neg, div_inv_eq_mul]
      have h1 : ‖y‖ ^ (-(2 + δ)) ≤ r ^ (-(2 + δ)) :=
        Real.rpow_le_rpow_of_nonpos hr hynorm.le (by linarith)
      have h2 : Real.exp (y.arg * t) ≤ Real.exp ((Real.pi / 2) * |t|) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right harg (abs_nonneg t)))
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    rw [show F' y t = K0 t * (-s t) * y ^ (-s t - 1) by dsimp [F']; ring, norm_mul]
    by_cases ht : 1 ≤ |t|
    · have hK0_bd : ‖K0 t‖ ≤ Cζ * 4 * (1 + |t|) ^ Aζ * Real.exp (-Real.pi * |t|) := by
        have hζt := hζ (-δ) (-t) ⟨le_rfl, le_rfl⟩ (by simpa using ht)
        have hsin := norm_sin_pi_ge_exp (σ := 1 + δ) ht
        dsimp only [K0]
        rw [Module.finrank_self, pow_one, norm_div]
        have h1s : 1 - s t = ((-δ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
          simp [s]; ring
        have hsin_pos : 0 < (1 / 4 : ℝ) * Real.exp (Real.pi * |t|) := by positivity
        calc ‖dedekindZetaCont ℚ (1 - s t)‖ / ‖Complex.sin ((Real.pi : ℂ) * s t)‖
            ≤ (Cζ * (1 + |t|) ^ Aζ) / ((1 / 4 : ℝ) * Real.exp (Real.pi * |t|)) := by
              gcongr; simpa [h1s, abs_neg] using hζt
          _ = Cζ * 4 * (1 + |t|) ^ Aζ * Real.exp (-Real.pi * |t|) := by
              rw [div_mul_eq_div_div, div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg]; ring
      have hs_bd : ‖-s t‖ ≤ 2 * (1 + |t|) := by
        rw [norm_neg]
        calc ‖s t‖ ≤ ‖((1 + δ : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = (1 + δ) + |t| := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
              Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          _ ≤ 2 * (1 + |t|) := by linarith [abs_nonneg t]
      have hex : Real.exp (-Real.pi * |t|) * Real.exp ((Real.pi / 2) * |t|) =
          Real.exp (-(Real.pi / 2) * |t|) := by rw [← Real.exp_add]; congr 1; ring
      calc ‖K0 t * (-s t)‖ * ‖y ^ (-s t - 1)‖
          = ‖K0 t‖ * ‖-s t‖ * ‖y ^ (-s t - 1)‖ := by rw [norm_mul]
        _ ≤ (Cζ * 4 * (1 + |t|) ^ Aζ * Real.exp (-Real.pi * |t|)) * (2 * (1 + |t|)) *
              (r ^ (-(2 + δ)) * Real.exp ((Real.pi / 2) * |t|)) := by gcongr
        _ = Cζ * 4 * (2 * r ^ (-(2 + δ))) * (1 + |t|) ^ (Aζ + 1) *
              Real.exp (-(Real.pi / 2) * |t|) := by
            rw [Real.rpow_add_one (by positivity), ← hex]; ring
        _ ≤ Btail / (1 + t ^ 2) := hpoly t ht
        _ ≤ B * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]; gcongr; exact le_max_left _ _
    · push Not at ht
      have hsq : 1 + t ^ 2 ≤ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      have h1div : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact hsq
      have hexp_le : Real.exp ((Real.pi / 2) * |t|) ≤ Real.exp (Real.pi / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      calc ‖K0 t * (-s t)‖ * ‖y ^ (-s t - 1)‖
          ≤ max M1 0 * (r ^ (-(2 + δ)) * Real.exp (Real.pi / 2)) := by
            refine mul_le_mul ((hM1 t (abs_le.mp ht.le)).trans (le_max_left _ _))
              (hpow_bd.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
              (norm_nonneg _) (le_max_right _ _)
        _ ≤ max M1 0 * (r ^ (-(2 + δ)) * Real.exp (Real.pi / 2)) * (2 * (1 + t ^ 2)⁻¹) :=
            le_mul_of_one_le_right (by positivity) h1div
        _ ≤ B * (1 + t ^ 2)⁻¹ := by
            rw [← mul_assoc]; gcongr; exact le_max_right _ _
  have h_diff : ∀ᵐ t : ℝ, ∀ y ∈ Metric.ball y₀ r, HasDerivAt (F · t) (F' y t) y := by
    refine Eventually.of_forall fun t y hy ↦ ?_
    have hyslit : y ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hr.trans (hball_re y hy).1))
    simpa [F, F'] using ((hasDerivAt_id y).cpow_const hyslit (c := -s t)).const_mul (K0 t)
  obtain ⟨_, hd_int⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y₀ hr)
      hF_meas hF_int hF'_meas h_bound (integrable_inv_one_add_sq.const_mul B) h_diff
  have hlam_eq : (fun y : ℂ ↦ numberFieldLambda ℚ y δ) =
      fun y : ℂ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F y t := by
    funext y; rw [numberFieldLambda_def, verticalLineIntegral_def]
  rw [hlam_eq]
  exact (hd_int.const_mul _).differentiableAt.differentiableWithinAt

/-- **Remark 1** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:444–467`, Eq. (3.6)):
for all $0 < \delta < 1$ and $\mathrm{Re}(y) > 0$,
$\lambda_{\mathbb{Q}}(y) = -\lambda(y) / \pi$. -/
theorem numberFieldLambda_rat_eq {y : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y.re) :
    numberFieldLambda ℚ y δ = -ramanujanLambda y / (Real.pi : ℂ) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := Complex.isOpen_re_gt 0
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hlam_an : AnalyticOnNhd ℂ (fun w ↦ numberFieldLambda ℚ w δ) U :=
    (differentiableOn_numberFieldLambda_rat hδ0 hδ1).analyticOnNhd hU_open
  have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun z hz ↦
    (Complex.differentiableAt_log hz).differentiableWithinAt
  have hlog_an : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
    hlog_diff.analyticOnNhd Complex.isOpen_slitPlane
  have hrhs_an : AnalyticOnNhd ℂ (fun w ↦ -ramanujanLambda w / (Real.pi : ℂ)) U := by
    intro w hw
    have hw_re : 0 < w.re := hw
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    have hne : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
      have := congrArg Complex.re h; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m, hw_re]
    have hdig : AnalyticAt ℂ Complex.digamma w := by
      rw [show Complex.digamma = fun z ↦ deriv Complex.Gamma z / Complex.Gamma z from
        funext fun z ↦ by rw [Complex.digamma_def, logDeriv_apply]]
      exact (Complex.analyticAt_Gamma hne).deriv.div (Complex.analyticAt_Gamma hne)
        (Complex.Gamma_ne_zero_of_re_pos hw_re)
    have hram : AnalyticAt ℂ ramanujanLambda w := by
      rw [show ramanujanLambda = fun z ↦ Complex.digamma z + (2 * z)⁻¹ - Complex.log z from
        funext ramanujanLambda_def]
      exact (hdig.add ((analyticAt_const.mul analyticAt_id).inv
        (mul_ne_zero two_ne_zero hw0))).sub
        (hlog_an w (Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)))
    exact (hram.neg).div analyticAt_const (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hloc : ∀ w ∈ Metric.ball (1 / 2 : ℂ) (1 / 2),
      numberFieldLambda ℚ w δ = -ramanujanLambda w / (Real.pi : ℂ) := by
    intro w hw
    have hw_dist : ‖w - (1 / 2 : ℂ)‖ < 1 / 2 := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hw_re : 0 < w.re := by
      have hre : ((1 / 2 : ℂ) - w).re ≤ ‖(1 / 2 : ℂ) - w‖ := Complex.re_le_norm _
      rw [Complex.sub_re, show ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) by norm_num, norm_sub_rev] at hre
      linarith
    have hw_norm : ‖w‖ < 1 := by
      calc ‖w‖ = ‖(w - (1 / 2 : ℂ)) + (1 / 2 : ℂ)‖ := by ring_nf
        _ ≤ ‖w - (1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ < 1 / 2 + 1 / 2 := by norm_num at hw_dist ⊢; linarith
        _ = 1 := by norm_num
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    have hw_ne : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
      have := congrArg Complex.re h; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m, hw_re]
    rw [numberFieldLambda_eq_residue_sum ℚ hδ0 hδ1 hw_re hw_norm,
      numberFieldLambda_rat_residue_zero hw0, numberFieldLambda_rat_residue_one hw0]
    simp_rw [numberFieldLambda_rat_residue_neg_nat hw0, div_eq_mul_inv]
    rw [tsum_mul_right,
      show ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * riemannZeta (k + 2) * w ^ (k + 1) =
        -(Real.eulerMascheroniConstant : ℂ) - Complex.digamma (w + 1) by
      rw [digamma_add_one_eq_tsum hw_norm]; ring,
      Complex.digamma_apply_add_one w hw_ne, ramanujanLambda_def]
    field_simp [hw0, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  exact hlam_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hU_conn
    (by change (0 : ℝ) < ((1 / 2 : ℂ)).re; norm_num : (1 / 2 : ℂ) ∈ U)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds _ (by norm_num)) hloc) hy

end Papers.arxiv_2610_21800
