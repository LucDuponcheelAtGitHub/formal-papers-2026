module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_05804.BoundaryProfiles
public import Papers.arxiv_2610_05804.SpecialIntegrals

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Moments of the Single-Ancestor Multi-Type Branching Diffusion

This module formalizes Section 5 of Conrad J. Burden, *Multi-type
branching diffusions with small mutation rates* (`arXiv:2610.05804`), under standard Lean axioms.

## Main declarations

* `momentUii`, `momentUij`, `momentUiij`:
  closed-form first-order moments of the rescaled single-ancestor distribution $\mathbf{U}(t)$
  for self-type, mutant-type, and two-type cross monomials.
* `integrable_monomialProd_mul_surfaceProfile`:
  product integrability of `monomialProd n * surfaceProfile` on `(0, ∞) × (0, ∞)` for every
  multi-index `n : Fin d → ℕ`, `θ > 0`, `j ≠ i`, and uniformly positive bounded exponents `lam`.
* `integral_Ioi_ancestralZeroProfile`, `integral_Ioi_lineParProfile`,
  `sum_integral_Ioi_linePerpProfile`, `isBigO_sum_integral_surfaceProfile_zero`,
  `isBigO_oneAncestorUBoundaryIntegral_const_one`,
  `isBigO_oneAncestorZBoundaryIntegral_const_one`:
  individual normalization integrals and total-mass normalization $1 + \mathcal{O}(\theta^2)$.
* `oneAncestorUBoundaryIntegral_monomialProd_eq_zero_of_two_off_diag`,
  `oneAncestorXBoundaryMoment_eq_zero_of_two_off_diag`:
  exact vanishing of all multi-index moments supported on two distinct non-ancestral alleles.
* `isBigO_oneAncestorUMoment_self`, `isBigO_oneAncestorUMoment_other`,
  `isBigO_oneAncestorUMoment_cross`, `isBigO_oneAncestorXMoment_self`,
  `isBigO_oneAncestorXMoment_other`, `isBigO_oneAncestorXMoment_cross`:
  first-order $\mathbf{U}(t)$ and $\mathbf{X}(t)$ moment asymptotic theorems.
* `momentUij_eq_eulerHypergeom`, `momentUiij_eq_eulerHypergeom`,
  `momentUij_eq_ordinaryHypergeometric`, `momentUiij_eq_ordinaryHypergeometric`:
  unconditional Euler-integral and unit-disk `ordinaryHypergeometric` moment representations.
* `tendsto_momentUii_zero`, `tendsto_momentUij_zero`, `tendsto_momentUiij_zero`,
  `tendsto_momentXii_zero`, `tendsto_momentXij_zero`, `tendsto_momentXiij_zero`:
  critical-case ($\alpha \to 0$) moment limits for $\mathbf{U}(t)$ and $\mathbf{X}(t)$.
* `moments_finTwoAsymmGenerator_nonvacuity`:
  concrete non-vacuity instantiation on `finTwoAsymmGenerator` with `α = 1`, `t = 1`, `m = 1`,
  `n = 1`.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Section 5 (lines 489–565):
  - Lines 505–522 (normalization): `integral_Ioi_ancestralZeroProfile`,
    `integral_Ioi_lineParProfile`, `sum_integral_Ioi_linePerpProfile`,
    `isBigO_sum_integral_surfaceProfile_zero`, `isBigO_oneAncestorUBoundaryIntegral_const_one`,
    `isBigO_oneAncestorZBoundaryIntegral_const_one`.
  - Lines 524–525 (vanishing off-plane moments):
    `oneAncestorUBoundaryIntegral_monomialProd_eq_zero_of_two_off_diag`,
    `oneAncestorXBoundaryMoment_eq_zero_of_two_off_diag`.
  - Lines 526–546:
    `momentUii`, `momentUij`, `momentUiij`, `isBigO_oneAncestorUMoment_self`,
    `isBigO_oneAncestorUMoment_other`, `isBigO_oneAncestorUMoment_cross`.
  - Lines 547–553 (hypergeometric forms): `momentUij_eq_eulerHypergeom`,
    `momentUiij_eq_eulerHypergeom`, `momentUij_eq_ordinaryHypergeometric`,
    `momentUiij_eq_ordinaryHypergeometric`.
  - Lines 555–564 (critical $\alpha \to 0$ limits and Eq. (20)):
    `tendsto_momentUii_zero`, `tendsto_momentUij_zero`, `tendsto_momentUiij_zero`,
    `isBigO_oneAncestorXMoment_self`, `isBigO_oneAncestorXMoment_other`,
    `isBigO_oneAncestorXMoment_cross`, `tendsto_momentXii_zero`, `tendsto_momentXij_zero`,
    `tendsto_momentXiij_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05804

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Nat Topology

/-! ## Section 1: Closed-Form First-Order Moment Formulas -/

section MomentDefs

/-- First-order ancestral self-type moment $\mathbb{E}[U_i(t)^m \mid \mathcal{E}_i]$. -/
noncomputable def momentUii (α t θ Qii : ℝ) (m : ℕ) : ℝ :=
  (m ! : ℝ) * (1 + (θ / (2 * α)) * Qii *
    ((1 - (m : ℝ) * Real.exp (α * t)) / (1 - Real.exp (α * t)) * (α * t) - (m : ℝ) + 1))

/-- Definitional expansion of `momentUii`. -/
theorem momentUii_def (α t θ Qii : ℝ) (m : ℕ) :
    momentUii α t θ Qii m =
      (m ! : ℝ) * (1 + (θ / (2 * α)) * Qii *
        ((1 - (m : ℝ) * Real.exp (α * t)) / (1 - Real.exp (α * t)) * (α * t) - (m : ℝ) + 1)) := by
  rfl

/-- First-order mutant-type moment $\mathbb{E}[U_j(t)^n \mid \mathcal{E}_i]$ for $j \ne i$. -/
noncomputable def momentUij (α t θ Qij : ℝ) (n : ℕ) : ℝ :=
  (θ / (2 * α)) * Qij * (Real.exp (α * t) - 1) * ((n - 1)! : ℝ) *
    (1 - (n : ℝ) / (1 - Real.exp (α * t)) ^ n *
      (α * t + ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ)))

/-- Definitional expansion of `momentUij`. -/
theorem momentUij_def (α t θ Qij : ℝ) (n : ℕ) :
    momentUij α t θ Qij n =
      (θ / (2 * α)) * Qij * (Real.exp (α * t) - 1) * ((n - 1)! : ℝ) *
        (1 - (n : ℝ) / (1 - Real.exp (α * t)) ^ n *
          (α * t + ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ))) := by rfl

/-- First-order two-allele cross moment $\mathbb{E}[U_i(t)^m U_j(t)^n \mid \mathcal{E}_i]$ for
$j \ne i$. -/
noncomputable def momentUiij (α t θ Qij : ℝ) (m n : ℕ) : ℝ :=
  (θ / (2 * α)) * Qij * ((n - 1)! : ℝ) * (m ! : ℝ) *
    (((m : ℝ) + 1) * Real.exp (α * t) - ((m : ℝ) + 2 * (n : ℝ) + 1) / ((n : ℝ) + 1) -
      (2 - ((m : ℝ) + 1) * Real.exp (α * t)) *
        ((n : ℝ) * Real.exp (α * t) / (1 - Real.exp (α * t)) ^ (n + 1)) *
        (α * t + ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ)))

/-- Definitional expansion of `momentUiij`. -/
theorem momentUiij_def (α t θ Qij : ℝ) (m n : ℕ) :
    momentUiij α t θ Qij m n =
      (θ / (2 * α)) * Qij * ((n - 1)! : ℝ) * (m ! : ℝ) *
        (((m : ℝ) + 1) * Real.exp (α * t) - ((m : ℝ) + 2 * (n : ℝ) + 1) / ((n : ℝ) + 1) -
          (2 - ((m : ℝ) + 1) * Real.exp (α * t)) *
            ((n : ℝ) * Real.exp (α * t) / (1 - Real.exp (α * t)) ^ (n + 1)) *
            (α * t + ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ))) := by rfl

end MomentDefs

/-! ## Section 2: Elementary Gamma Integrals and Product Integrability of `surfaceProfile` -/

section ProductIntegrability

private lemma one_sub_exp_ne_zero {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    1 - Real.exp (α * t) ≠ 0 := by
  intro h
  have h1 : Real.exp (α * t) = 1 := by linarith
  have h2 := congrArg Real.log h1
  rw [Real.log_exp, Real.log_one] at h2
  exact mul_ne_zero hα ht.ne' h2

private lemma sum_erase_eq_neg_diag {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsMarkovGenerator) (i : Fin d) :
    (∑ j ∈ Finset.univ.erase i, Q i j) = -Q i i := by
  have hrow := hQ.row_sum i
  have hsplit : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j = 0 := by
    rw [Finset.add_sum_erase _ (fun j ↦ Q i j) (Finset.mem_univ i)]
    exact hrow
  linarith

private lemma integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-u)) (Set.Ioi 0) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (k : ℝ) + 1)
    (by positivity) zero_lt_one le_rfl).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast, one_mul]

private lemma integral_Ioi_pow_mul_exp_neg (k : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u) = (k ! : ℝ) := by
  have h := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (s := (k : ℝ) + 1) (c := 1)
    (by positivity) zero_lt_one
  rw [Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast, one_mul]

private lemma integrableOn_rpow_sub_one_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) (Set.Ioi 0) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs zero_lt_one le_rfl).congr_fun
    (fun _ _ ↦ by dsimp only; rw [one_mul]) measurableSet_Ioi

private lemma integrableOn_pow_mul_exp_neg_div_lam {d : ℕ} {lam : Fin d → Fin d → ℝ → ℝ}
    {i j : Fin d} (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-u) / lam i j u) (Set.Ioi 0) := by
  obtain ⟨c₁, c₂, hc₁, _, hbd⟩ := (isUniformPosBounded_iff).mp hlam
  obtain ⟨hmeas, hIcc⟩ := hbd j hij
  refine ((integrableOn_pow_mul_exp_neg_Ioi k).const_mul c₁⁻¹).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hlu : 0 < lam i j u := hc₁.trans_le (hIcc u hu).1
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hu.le k) (Real.exp_nonneg _)) hlu.le),
    div_eq_mul_inv, mul_comm c₁⁻¹]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ hlu hc₁).mpr (hIcc u hu).1)
    (mul_nonneg (pow_nonneg hu.le k) (Real.exp_nonneg _))

private lemma rpow_le_add_of_mem_Icc {u a b x : ℝ} (hu : 0 < u) (hx : x ∈ Set.Icc a b) :
    u ^ x ≤ u ^ a + u ^ b := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have h1 : u ^ x ≤ u ^ a := Real.rpow_le_rpow_of_exponent_ge hu hu1 hx.1
    linarith [Real.rpow_nonneg hu.le b]
  · have h2 : u ^ x ≤ u ^ b := Real.rpow_le_rpow_of_exponent_le hu1.le hx.2
    linarith [Real.rpow_nonneg hu.le a]

private lemma integrable_surface_term1 {d : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {lam : Fin d → Fin d → ℝ → ℝ} {i j : Fin d} (hij : j ≠ i)
    (hlam : IsUniformPosBounded lam i) (m k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦
        (p.1 ^ (m + 1) * Real.exp (-p.1)) *
          (p.2 ^ k * (p.2 ^ (lam i j p.1 * θ - 1) * Real.exp (-p.2))))
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := (isUniformPosBounded_iff).mp hlam
  obtain ⟨hmeas, hIcc⟩ := hbd j hij
  set μ₀ : Measure ℝ := Measure.restrict volume (Set.Ioi (0 : ℝ))
  have hf : Integrable (fun u : ℝ ↦ u ^ (m + 1) * Real.exp (-u)) μ₀ :=
    integrableOn_pow_mul_exp_neg_Ioi (m + 1)
  have hg1 : Integrable (fun u : ℝ ↦ u ^ (c₁ * θ + (k : ℝ) - 1) * Real.exp (-u)) μ₀ :=
    integrableOn_rpow_sub_one_mul_exp_neg_Ioi (by positivity)
  have hg2 : Integrable (fun u : ℝ ↦ u ^ (c₂ * θ + (k : ℝ) - 1) * Real.exp (-u)) μ₀ := by
    have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
    exact integrableOn_rpow_sub_one_mul_exp_neg_Ioi (by positivity)
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (p.1 ^ (m + 1) * Real.exp (-p.1)) *
        ((p.2 ^ (c₁ * θ + (k : ℝ) - 1) * Real.exp (-p.2)) +
          (p.2 ^ (c₂ * θ + (k : ℝ) - 1) * Real.exp (-p.2)))) (μ₀.prod μ₀) :=
    hf.mul_prod (hg1.add hg2)
  have hmeas_fn : Measurable (fun p : ℝ × ℝ ↦
      (p.1 ^ (m + 1) * Real.exp (-p.1)) *
        (p.2 ^ k * (p.2 ^ (lam i j p.1 * θ - 1) * Real.exp (-p.2)))) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ p.1 ^ (m + 1) * Real.exp (-p.1)) := by fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦ lam i j p.1 * θ - 1) :=
      ((hmeas.comp measurable_fst).mul_const θ).sub_const 1
    have h3 : Measurable (fun p : ℝ × ℝ ↦ p.2 ^ (lam i j p.1 * θ - 1)) :=
      measurable_snd.pow h2
    exact h1.mul ((measurable_snd.pow_const k).mul (h3.mul (by fun_prop)))
  refine hdom.mono' hmeas_fn.aestronglyMeasurable ?_
  have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 0 < p.1 ∧ 0 < p.2 := by
    have hprod : μ₀.prod μ₀ =
        (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      Measure.prod_restrict (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ))
    rw [hprod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    exact hp
  filter_upwards [hmem] with p ⟨hp1, hp2⟩
  have hl := hIcc p.1 hp1
  have hpow : p.2 ^ k * p.2 ^ (lam i j p.1 * θ - 1) = p.2 ^ (lam i j p.1 * θ + (k : ℝ) - 1) := by
    rw [← Real.rpow_natCast p.2 k, ← Real.rpow_add hp2]; congr 1; ring
  have hle : p.2 ^ (lam i j p.1 * θ + (k : ℝ) - 1) ≤
      p.2 ^ (c₁ * θ + (k : ℝ) - 1) + p.2 ^ (c₂ * θ + (k : ℝ) - 1) :=
    rpow_le_add_of_mem_Icc hp2 ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
  have hnn : 0 ≤ (p.1 ^ (m + 1) * Real.exp (-p.1)) *
      (p.2 ^ k * (p.2 ^ (lam i j p.1 * θ - 1) * Real.exp (-p.2))) := by
    have h1 : 0 ≤ p.1 ^ (m + 1) * Real.exp (-p.1) := by positivity
    have h2 : 0 ≤ p.2 ^ k := by positivity
    have h3 : 0 ≤ p.2 ^ (lam i j p.1 * θ - 1) := Real.rpow_nonneg hp2.le _
    have h4 : 0 ≤ Real.exp (-p.2) := Real.exp_nonneg _
    positivity
  rw [Real.norm_of_nonneg hnn]
  have hrw : p.2 ^ k * (p.2 ^ (lam i j p.1 * θ - 1) * Real.exp (-p.2)) =
      p.2 ^ (lam i j p.1 * θ + (k : ℝ) - 1) * Real.exp (-p.2) := by
    rw [← mul_assoc, hpow]
  rw [hrw]
  have hmul_le : p.2 ^ (lam i j p.1 * θ + (k : ℝ) - 1) * Real.exp (-p.2) ≤
      p.2 ^ (c₁ * θ + (k : ℝ) - 1) * Real.exp (-p.2) +
        p.2 ^ (c₂ * θ + (k : ℝ) - 1) * Real.exp (-p.2) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
  exact mul_le_mul_of_nonneg_left hmul_le (by positivity)

private lemma integrable_surface_term2 (α t : ℝ) (m k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦
        (p.1 ^ m * (p.1 * Real.exp (α * t) - 2) * Real.exp (-p.1)) *
          (p.2 ^ k * Real.exp ((Real.exp (α * t) - 1) * p.2) *
            Real.expIntegralE1 (p.2 * Real.exp (α * t))))
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := by
  set μ₀ : Measure ℝ := Measure.restrict volume (Set.Ioi (0 : ℝ))
  have hf : Integrable (fun u : ℝ ↦ u ^ m * (u * Real.exp (α * t) - 2) * Real.exp (-u)) μ₀ := by
    have h1 := (integrableOn_pow_mul_exp_neg_Ioi (m + 1)).const_mul (Real.exp (α * t))
    have h2 := (integrableOn_pow_mul_exp_neg_Ioi m).const_mul (2 : ℝ)
    exact IntegrableOn.congr_fun (h1.sub h2)
      (fun u _ ↦ by dsimp only [Pi.sub_apply]; rw [pow_succ]; ring) measurableSet_Ioi
  have hg : Integrable (fun u : ℝ ↦ u ^ k * Real.exp ((Real.exp (α * t) - 1) * u) *
      Real.expIntegralE1 (u * Real.exp (α * t))) μ₀ :=
    IntegrableOn.congr_fun
      (integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi k (Real.exp_pos (α * t)))
      (fun u _ ↦ by rw [mul_comm u (Real.exp (α * t))]) measurableSet_Ioi
  exact hf.mul_prod hg

private lemma integrable_surface_term3 (m k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦
        (p.1 ^ m * (p.1 - 2) * Real.exp (-p.1)) * (p.2 ^ k * Real.expIntegralE1 p.2))
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := by
  set μ₀ : Measure ℝ := Measure.restrict volume (Set.Ioi (0 : ℝ))
  have hf : Integrable (fun u : ℝ ↦ u ^ m * (u - 2) * Real.exp (-u)) μ₀ := by
    have h1 := integrableOn_pow_mul_exp_neg_Ioi (m + 1)
    have h2 := (integrableOn_pow_mul_exp_neg_Ioi m).const_mul (2 : ℝ)
    exact IntegrableOn.congr_fun (h1.sub h2)
      (fun u _ ↦ by dsimp only [Pi.sub_apply]; rw [pow_succ]; ring) measurableSet_Ioi
  exact hf.mul_prod (integrableOn_pow_mul_expIntegralE1_Ioi k)

/-- Product integrability of `u_i^m u_j^k F_j^{surface}(u_i, u_j)` on `(0, ∞) × (0, ∞)` for every
`m k : ℕ`, `θ > 0`, `j ≠ i`, and uniformly positive bounded exponents `lam`. -/
theorem integrable_pow_mul_pow_mul_surfaceProfile {d : ℕ} (α t : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ} {i j : Fin d} (hij : j ≠ i)
    (hlam : IsUniformPosBounded lam i) (m k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ k * surfaceProfile α t θ Q lam i j p.1 p.2)
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := by
  have h1 := (integrable_surface_term1 hθ hij hlam m k).const_mul (Real.exp (α * t) - 1)
  have h2 := (integrable_surface_term2 α t m k).const_mul (Real.exp (α * t))
  have h3 := integrable_surface_term3 m k
  have hcomb := ((h1.sub h2).add h3).const_mul ((1 / (2 * α)) * Q i j)
  refine hcomb.congr (Eventually.of_forall fun p ↦ ?_)
  simp only [surfaceProfile_apply, Pi.sub_apply, Pi.add_apply]
  rw [pow_succ]
  ring

/-- Product integrability of `monomialProd n * surfaceProfile` on `(0, ∞) × (0, ∞)` for every
multi-index `n : Fin d → ℕ`, `θ > 0`, `j ≠ i`, and uniformly positive bounded exponents `lam`. -/
theorem integrable_monomialProd_mul_surfaceProfile {d : ℕ} (α t : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ} {i j : Fin d} (hij : j ≠ i)
    (hlam : IsUniformPosBounded lam i) (n : Fin d → ℕ) :
    Integrable (fun p : ℝ × ℝ ↦
        monomialProd n (Pi.single i p.1 + Pi.single j p.2) *
          surfaceProfile α t θ Q lam i j p.1 p.2)
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := by
  by_cases hsupp : ∀ k : Fin d, k ≠ i → k ≠ j → n k = 0
  · refine (integrable_pow_mul_pow_mul_surfaceProfile α t hθ Q hij hlam (n i) (n j)).congr
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [monomialProd_piSingle_add_of_forall_ne_zero hij hsupp]
  · push Not at hsupp
    obtain ⟨k, hki, hkj, hnk⟩ := hsupp
    have hzero : (fun p : ℝ × ℝ ↦ monomialProd n (Pi.single i p.1 + Pi.single j p.2) *
        surfaceProfile α t θ Q lam i j p.1 p.2) = 0 := by
      ext p
      rw [monomialProd_piSingle_add_eq_zero_of_ne hki hkj hnk, zero_mul, Pi.zero_apply]
    rw [hzero]
    exact integrable_zero _ _ _

end ProductIntegrability

/-! ## Section 3: Component Integral Evaluations and Surface Integral Asymptotics -/

section ComponentIntegrals

private lemma integral_Ioi_pow_mul_ancestralZeroProfile {d : ℕ} (α t : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ} {i : Fin d}
    (hlam : IsUniformPosBounded lam i) (m : ℕ) :
    ∫ ui in Set.Ioi (0 : ℝ), ui ^ m * ancestralZeroProfile α t Q lam i ui =
      (m ! : ℝ) - fellerBeta α t * ∑ j ∈ Finset.univ.erase i,
        Q i j * ∫ ui in Set.Ioi (0 : ℝ), ui ^ (m + 1) * Real.exp (-ui) / lam i j ui := by
  have hint1 : IntegrableOn (fun ui : ℝ ↦ ui ^ m * Real.exp (-ui)) (Set.Ioi 0) :=
    integrableOn_pow_mul_exp_neg_Ioi m
  have hint_term : ∀ j ∈ Finset.univ.erase i,
      IntegrableOn (fun ui : ℝ ↦ Q i j * (ui ^ (m + 1) * Real.exp (-ui) / lam i j ui))
        (Set.Ioi 0) := fun j hj ↦
    (integrableOn_pow_mul_exp_neg_div_lam (Finset.ne_of_mem_erase hj) hlam (m + 1)).const_mul _
  have hint2 : IntegrableOn (fun ui : ℝ ↦ fellerBeta α t *
      ∑ j ∈ Finset.univ.erase i, Q i j * (ui ^ (m + 1) * Real.exp (-ui) / lam i j ui))
      (Set.Ioi 0) :=
    (integrable_finsetSum (Finset.univ.erase i) hint_term).const_mul (fellerBeta α t)
  have hcongr : ∫ ui in Set.Ioi (0 : ℝ), ui ^ m * ancestralZeroProfile α t Q lam i ui =
      ∫ ui in Set.Ioi (0 : ℝ), (ui ^ m * Real.exp (-ui) - fellerBeta α t *
        ∑ j ∈ Finset.univ.erase i, Q i j * (ui ^ (m + 1) * Real.exp (-ui) / lam i j ui)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦ ?_
    simp only [ancestralZeroProfile_apply, Finset.mul_sum, pow_succ]
    ring_nf
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcongr, integral_sub hint1 hint2, integral_Ioi_pow_mul_exp_neg m, integral_const_mul,
    integral_finsetSum (Finset.univ.erase i) hint_term]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

private lemma integral_Ioi_pow_mul_lineParProfile {d : ℕ} (α t : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (m : ℕ) :
    ∫ ui in Set.Ioi (0 : ℝ), ui ^ m * lineParProfile α t Q i ui =
      (1 / (2 * α)) * Q i i * (m ! : ℝ) *
        (α * t * (1 - ((m : ℝ) + 1) * Real.exp (α * t)) +
          (1 - Real.exp (α * t)) * Real.eulerMascheroniConstant * ((m : ℝ) + 1)) := by
  have h1 := (integrableOn_pow_mul_exp_neg_Ioi m).const_mul (α * t)
  have h2 := (integrableOn_pow_mul_exp_neg_Ioi (m + 1)).const_mul
    ((1 - Real.exp (α * t)) * Real.eulerMascheroniConstant - α * t * Real.exp (α * t))
  have hcongr : ∫ ui in Set.Ioi (0 : ℝ), ui ^ m * lineParProfile α t Q i ui =
      ∫ ui in Set.Ioi (0 : ℝ), ((1 / (2 * α)) * Q i i) *
        ((α * t) * (ui ^ m * Real.exp (-ui)) +
          ((1 - Real.exp (α * t)) * Real.eulerMascheroniConstant - α * t * Real.exp (α * t)) *
            (ui ^ (m + 1) * Real.exp (-ui))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦ ?_
    simp only [lineParProfile_apply, pow_succ]
    ring
  rw [hcongr, integral_const_mul, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_Ioi_pow_mul_exp_neg m, integral_Ioi_pow_mul_exp_neg (m + 1)]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma integral_Ioi_pow_mul_linePerpProfile {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (Q : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (n : ℕ) :
    ∫ uj in Set.Ioi (0 : ℝ), uj ^ n * linePerpProfile α t Q i j uj =
      (1 / (2 * α)) * Q i j *
        ((n ! : ℝ) / ((n : ℝ) + 1) +
          (n ! : ℝ) / (1 - Real.exp (α * t)) ^ (n + 1) *
            (α * t + ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ))) := by
  have hint1 : IntegrableOn (fun uj : ℝ ↦ uj ^ n * Real.expIntegralE1 uj) (Set.Ioi 0) :=
    integrableOn_pow_mul_expIntegralE1_Ioi n
  have hint2 : IntegrableOn (fun uj : ℝ ↦ uj ^ n * Real.exp ((Real.exp (α * t) - 1) * uj) *
      Real.expIntegralE1 (uj * Real.exp (α * t))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi n (Real.exp_pos (α * t))).congr_fun
      (fun u _ ↦ by dsimp only; rw [mul_comm u (Real.exp (α * t))]) measurableSet_Ioi
  have hcongr : ∫ uj in Set.Ioi (0 : ℝ), uj ^ n * linePerpProfile α t Q i j uj =
      ∫ uj in Set.Ioi (0 : ℝ), ((1 / (2 * α)) * Q i j) *
        (uj ^ n * Real.expIntegralE1 uj -
          uj ^ n * Real.exp ((Real.exp (α * t) - 1) * uj) *
            Real.expIntegralE1 (uj * Real.exp (α * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ ?_
    simp only [linePerpProfile_apply]
    ring
  rw [hcongr, integral_const_mul, integral_sub hint1 hint2, integral_Ioi_pow_mul_expIntegralE1 n,
    integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_sum n (mul_ne_zero hα ht.ne')]
  ring

private lemma integral_surfaceProfile_split {d : ℕ} {α t θ : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hθ : 0 < θ) (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ} {i j : Fin d}
    (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) (m k : ℕ) :
    ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
        ui ^ m * uj ^ k * surfaceProfile α t θ Q lam i j ui uj =
      (1 / (2 * α)) * Q i j *
        ((Real.exp (α * t) - 1) *
            (∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
              ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ + (k : ℝ) - 1) * Real.exp (-uj)) +
          Real.exp (α * t) * (((m : ℝ) + 1) * Real.exp (α * t) - 2) * (m ! : ℝ) *
            ((k ! : ℝ) / (1 - Real.exp (α * t)) ^ (k + 1) *
              (α * t + ∑ l ∈ Finset.Icc 1 k, (1 - Real.exp (α * t)) ^ l / (l : ℝ))) +
          ((m : ℝ) - 1) * (m ! : ℝ) * ((k ! : ℝ) / ((k : ℝ) + 1))) := by
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := (isUniformPosBounded_iff).mp hlam
  obtain ⟨_, hIcc⟩ := hbd j hij
  let f1 : ℝ → ℝ → ℝ := fun ui uj ↦ (Real.exp (α * t) - 1) *
    ((ui ^ (m + 1) * Real.exp (-ui)) * (uj ^ k * (uj ^ (lam i j ui * θ - 1) * Real.exp (-uj))))
  let f2 : ℝ → ℝ → ℝ := fun ui uj ↦ Real.exp (α * t) *
    ((ui ^ m * (ui * Real.exp (α * t) - 2) * Real.exp (-ui)) *
      (uj ^ k * Real.exp ((Real.exp (α * t) - 1) * uj) *
        Real.expIntegralE1 (uj * Real.exp (α * t))))
  let f3 : ℝ → ℝ → ℝ := fun ui uj ↦
    (ui ^ m * (ui - 2) * Real.exp (-ui)) * (uj ^ k * Real.expIntegralE1 uj)
  have ho1 : IntegrableOn (fun ui ↦ ∫ uj in Set.Ioi (0 : ℝ), f1 ui uj) (Set.Ioi 0) :=
    ((integrable_surface_term1 hθ hij hlam m k).const_mul (Real.exp (α * t) - 1)).integral_prod_left
  have ho2 : IntegrableOn (fun ui ↦ ∫ uj in Set.Ioi (0 : ℝ), f2 ui uj) (Set.Ioi 0) :=
    ((integrable_surface_term2 α t m k).const_mul (Real.exp (α * t))).integral_prod_left
  have ho3 : IntegrableOn (fun ui ↦ ∫ uj in Set.Ioi (0 : ℝ), f3 ui uj) (Set.Ioi 0) :=
    (integrable_surface_term3 m k).integral_prod_left
  have ho12 : IntegrableOn (fun ui ↦
      (∫ uj in Set.Ioi (0 : ℝ), f1 ui uj) - ∫ uj in Set.Ioi (0 : ℝ), f2 ui uj) (Set.Ioi 0) :=
    ho1.sub ho2
  have hinner : ∀ ui ∈ Set.Ioi (0 : ℝ),
      ∫ uj in Set.Ioi (0 : ℝ), ui ^ m * uj ^ k * surfaceProfile α t θ Q lam i j ui uj =
        ((1 / (2 * α)) * Q i j) *
          (((∫ uj in Set.Ioi (0 : ℝ), f1 ui uj) - ∫ uj in Set.Ioi (0 : ℝ), f2 ui uj) +
            ∫ uj in Set.Ioi (0 : ℝ), f3 ui uj) := by
    intro ui (hui : 0 < ui)
    have hlu : 0 < lam i j ui := hc₁.trans_le (hIcc ui hui).1
    have hj1 : IntegrableOn (f1 ui) (Set.Ioi 0) := by
      refine (IntegrableOn.congr_fun
        ((integrableOn_rpow_sub_one_mul_exp_neg_Ioi (s := lam i j ui * θ + (k : ℝ))
          (by positivity)).const_mul (ui ^ (m + 1) * Real.exp (-ui)))
        (fun uj (huj : 0 < uj) ↦ ?_) measurableSet_Ioi).const_mul (Real.exp (α * t) - 1)
      congr 1; rw [← mul_assoc (uj ^ k), ← Real.rpow_natCast uj k, ← Real.rpow_add huj]
      congr 2; ring
    have hj2 : IntegrableOn (f2 ui) (Set.Ioi 0) :=
      ((IntegrableOn.congr_fun
        (integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi k (Real.exp_pos (α * t)))
        (fun u _ ↦ by rw [mul_comm u (Real.exp (α * t))]) measurableSet_Ioi).const_mul _).const_mul
        (Real.exp (α * t))
    have hj3 : IntegrableOn (f3 ui) (Set.Ioi 0) :=
      (integrableOn_pow_mul_expIntegralE1_Ioi k).const_mul _
    have hj12 : IntegrableOn (fun uj ↦ f1 ui uj - f2 ui uj) (Set.Ioi 0) := hj1.sub hj2
    have hcongr_j : ∫ uj in Set.Ioi (0 : ℝ),
          ui ^ m * uj ^ k * surfaceProfile α t θ Q lam i j ui uj =
        ∫ uj in Set.Ioi (0 : ℝ), ((1 / (2 * α)) * Q i j) * (f1 ui uj - f2 ui uj + f3 ui uj) :=
      setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ by
        simp only [surfaceProfile_apply, f1, f2, f3, pow_succ]; ring
    rw [hcongr_j, integral_const_mul, integral_add hj12 hj3, integral_sub hj1 hj2]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    integral_add ho12 ho3, integral_sub ho1 ho2]
  have hlin : ∀ a : ℝ, ∫ ui in Set.Ioi (0 : ℝ), ui ^ m * (ui * a - 2) * Real.exp (-ui) =
      (((m : ℝ) + 1) * a - 2) * (m ! : ℝ) := fun a ↦ by
    have hf1 := (integrableOn_pow_mul_exp_neg_Ioi (m + 1)).const_mul a
    have hf2 := (integrableOn_pow_mul_exp_neg_Ioi m).const_mul (2 : ℝ)
    rw [show (∫ ui in Set.Ioi (0 : ℝ), ui ^ m * (ui * a - 2) * Real.exp (-ui)) =
        ∫ ui in Set.Ioi (0 : ℝ), (a * (ui ^ (m + 1) * Real.exp (-ui)) -
          2 * (ui ^ m * Real.exp (-ui))) from
      setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦ by rw [pow_succ]; ring,
      integral_sub hf1 hf2, integral_const_mul, integral_const_mul,
      integral_Ioi_pow_mul_exp_neg (m + 1), integral_Ioi_pow_mul_exp_neg m,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hI1 : ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ), f1 ui uj =
      (Real.exp (α * t) - 1) * ∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
        ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ + (k : ℝ) - 1) * Real.exp (-uj) := by
    simp only [f1]; simp_rw [integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦ congrArg _ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun uj (huj : 0 < uj) ↦ ?_
    rw [← mul_assoc (uj ^ k), ← Real.rpow_natCast uj k, ← Real.rpow_add huj]; congr 2; ring
  have hI2 : ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ), f2 ui uj =
      Real.exp (α * t) * ((((m : ℝ) + 1) * Real.exp (α * t) - 2) * (m ! : ℝ)) *
        (-(k ! : ℝ) / (1 - Real.exp (α * t)) ^ (k + 1) *
          (α * t + ∑ l ∈ Finset.Icc 1 k, (1 - Real.exp (α * t)) ^ l / (l : ℝ))) := by
    simp only [f2]; simp_rw [integral_const_mul, integral_mul_const]
    rw [hlin (Real.exp (α * t)),
      integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_sum k (mul_ne_zero hα ht.ne')]; ring
  have hI3 : ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ), f3 ui uj =
      ((m : ℝ) - 1) * (m ! : ℝ) * ((k ! : ℝ) / ((k : ℝ) + 1)) := by
    simp only [f3]; simp_rw [integral_const_mul, integral_mul_const]
    rw [show (∫ ui in Set.Ioi (0 : ℝ), ui ^ m * (ui - 2) * Real.exp (-ui)) =
        ∫ ui in Set.Ioi (0 : ℝ), ui ^ m * (ui * 1 - 2) * Real.exp (-ui) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      hlin 1, integral_Ioi_pow_mul_expIntegralE1 k]; ring
  rw [hI1, hI2, hI3]; ring

private lemma abs_integral_sub_mul_le {m : ℕ} {f g : ℝ → ℝ} {K : ℝ}
    (hf : IntegrableOn (fun u : ℝ ↦ (u ^ (m + 1) * Real.exp (-u)) * f u) (Set.Ioi 0))
    (hg : IntegrableOn (fun u : ℝ ↦ (u ^ (m + 1) * Real.exp (-u)) * g u) (Set.Ioi 0))
    (hfg : ∀ u > 0, |f u - g u| ≤ K) :
    |∫ u in Set.Ioi (0 : ℝ), ((u ^ (m + 1) * Real.exp (-u)) * f u -
        (u ^ (m + 1) * Real.exp (-u)) * g u)| ≤ K * (((m + 1)! : ℝ)) := by
  have hbound : ‖∫ u in Set.Ioi (0 : ℝ), ((u ^ (m + 1) * Real.exp (-u)) * f u -
        (u ^ (m + 1) * Real.exp (-u)) * g u)‖ ≤
      ∫ u in Set.Ioi (0 : ℝ), K * (u ^ (m + 1) * Real.exp (-u)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hf.sub hg).norm
      ((integrableOn_pow_mul_exp_neg_Ioi (m + 1)).const_mul K) measurableSet_Ioi
      fun u (hu : 0 < u) ↦ ?_
    rw [← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg hu.le (m + 1)) (Real.exp_nonneg _)), mul_comm K]
    exact mul_le_mul_of_nonneg_left (hfg u hu) (by positivity)
  rwa [integral_const_mul, integral_Ioi_pow_mul_exp_neg (m + 1), Real.norm_eq_abs] at hbound

private lemma isBigO_surface_term1_zero {d : ℕ} {lam : Fin d → Fin d → ℝ → ℝ} {i j : Fin d}
    (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) (m : ℕ) :
    (fun θ : ℝ ↦
        θ * (∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
            ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ - 1) * Real.exp (-uj)) -
          ((∫ ui in Set.Ioi (0 : ℝ), ui ^ (m + 1) * Real.exp (-ui) / lam i j ui) -
            θ * Real.eulerMascheroniConstant * (((m + 1)! : ℝ)))) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := (isUniformPosBounded_iff).mp hlam
  obtain ⟨_, hIcc⟩ := hbd j hij
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨C, hC0, hC⟩ := exists_integral_Ioi_rpow_sub_one_mul_exp_neg_sub_le
  refine IsBigO.of_bound (C * c₂ * (((m + 1)! : ℝ))) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hc₂)] with θ hθ
  have hθ0 : 0 < θ := hθ.1
  have hθ_hi : c₂ * θ < 1 / 2 := (lt_div_iff₀' hc₂).mp hθ.2
  have hint_main : IntegrableOn (fun ui : ℝ ↦ (ui ^ (m + 1) * Real.exp (-ui)) *
      ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ - 1) * Real.exp (-uj)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (integrable_surface_term1 hθ0 hij hlam m 0).integral_prod_left
      (fun ui _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [integral_const_mul]
    exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ by simp)
  have h1 := (integrableOn_pow_mul_exp_neg_div_lam hij hlam (m + 1)).const_mul θ⁻¹
  have h2 := (integrableOn_pow_mul_exp_neg_Ioi (m + 1)).const_mul Real.eulerMascheroniConstant
  have hint_lead : IntegrableOn (fun ui : ℝ ↦ (ui ^ (m + 1) * Real.exp (-ui)) *
      (1 / (lam i j ui * θ) - Real.eulerMascheroniConstant)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (h1.sub h2) (fun ui _ ↦ by
      dsimp only [Pi.sub_apply]; field_simp [hθ0.ne']) measurableSet_Ioi
  have hlead_val : θ * (∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
        (1 / (lam i j ui * θ) - Real.eulerMascheroniConstant)) =
      (∫ ui in Set.Ioi (0 : ℝ), ui ^ (m + 1) * Real.exp (-ui) / lam i j ui) -
        θ * Real.eulerMascheroniConstant * (((m + 1)! : ℝ)) := by
    rw [show (∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
          (1 / (lam i j ui * θ) - Real.eulerMascheroniConstant)) =
        ∫ ui in Set.Ioi (0 : ℝ), (θ⁻¹ * (ui ^ (m + 1) * Real.exp (-ui) / lam i j ui) -
          Real.eulerMascheroniConstant * (ui ^ (m + 1) * Real.exp (-ui))) from
      setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦ by field_simp [hθ0.ne'],
      integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_Ioi_pow_mul_exp_neg (m + 1)]
    field_simp [hθ0.ne']
  rw [← hlead_val, ← mul_sub, ← integral_sub hint_main hint_lead, Real.norm_eq_abs,
    Real.norm_of_nonneg (sq_nonneg θ), abs_mul, abs_of_pos hθ0]
  have hbound := abs_integral_sub_mul_le hint_main hint_lead (K := C * c₂ * θ) fun ui hui ↦ by
    have hl := hIcc ui hui
    have hh : lam i j ui * θ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      ⟨mul_pos (hc₁.trans_le hl.1) hθ0, (mul_le_mul_of_nonneg_right hl.2 hθ0.le).trans_lt hθ_hi⟩
    nlinarith [hC (lam i j ui * θ) hh, hl.2, mul_nonneg hC0 hθ0.le]
  exact (mul_le_mul_of_nonneg_left hbound hθ0.le).trans_eq (by ring)

private lemma isBigO_surface_term1_pos {d : ℕ} {lam : Fin d → Fin d → ℝ → ℝ} {i j : Fin d}
    (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (fun θ : ℝ ↦
        θ * (∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
            ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ + (n : ℝ) - 1) * Real.exp (-uj)) -
          θ * (((m + 1)! : ℝ) * ((n - 1)! : ℝ))) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := (isUniformPosBounded_iff).mp hlam
  obtain ⟨_, hIcc⟩ := hbd j hij
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨C, hC0, hC⟩ := exists_integral_Ioi_rpow_add_nat_sub_one_mul_exp_neg_sub_le hn
  refine IsBigO.of_bound (C * c₂ * (((m + 1)! : ℝ))) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hc₂)] with θ hθ
  have hθ0 : 0 < θ := hθ.1
  have hθ_hi : c₂ * θ < 1 / 2 := (lt_div_iff₀' hc₂).mp hθ.2
  have hint_main : IntegrableOn (fun ui : ℝ ↦ (ui ^ (m + 1) * Real.exp (-ui)) *
      ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ + (n : ℝ) - 1) * Real.exp (-uj))
      (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (integrable_surface_term1 hθ0 hij hlam m n).integral_prod_left
      (fun ui _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [integral_const_mul]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun uj (huj : 0 < uj) ↦ ?_)
    rw [← mul_assoc (uj ^ n), ← Real.rpow_natCast uj n, ← Real.rpow_add huj]; congr 2; ring
  have hint_lead : IntegrableOn (fun ui : ℝ ↦ (ui ^ (m + 1) * Real.exp (-ui)) * ((n - 1)! : ℝ))
      (Set.Ioi 0) := (integrableOn_pow_mul_exp_neg_Ioi (m + 1)).mul_const _
  have hlead_val : ∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) * ((n - 1)! : ℝ) =
      (((m + 1)! : ℝ) * ((n - 1)! : ℝ)) := by
    rw [integral_mul_const, integral_Ioi_pow_mul_exp_neg (m + 1)]
  rw [← hlead_val, ← mul_sub, ← integral_sub hint_main hint_lead, Real.norm_eq_abs,
    Real.norm_of_nonneg (sq_nonneg θ), abs_mul, abs_of_pos hθ0]
  have hbound := abs_integral_sub_mul_le hint_main hint_lead (K := C * c₂ * θ) fun ui hui ↦ by
    have hl := hIcc ui hui
    have hh : lam i j ui * θ ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨(mul_pos (hc₁.trans_le hl.1) hθ0).le,
        (mul_le_mul_of_nonneg_right hl.2 hθ0.le).trans hθ_hi.le⟩
    nlinarith [hC (lam i j ui * θ) hh, hl.2, mul_nonneg hC0 hθ0.le]
  exact (mul_le_mul_of_nonneg_left hbound hθ0.le).trans_eq (by ring)

private lemma isBigO_sum_integral_surfaceProfile_pow_zero {d : ℕ} {α t : ℝ} (hα : α ≠ 0)
    (ht : 0 < t) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator)
    {lam : Fin d → Fin d → ℝ → ℝ} {i : Fin d} (hlam : IsUniformPosBounded lam i) (m : ℕ) :
    (fun θ : ℝ ↦
        (θ * ∑ j ∈ Finset.univ.erase i,
            ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
              ui ^ m * uj ^ 0 * surfaceProfile α t θ Q lam i j ui uj) -
          (fellerBeta α t * (∑ j ∈ Finset.univ.erase i,
              Q i j * ∫ ui in Set.Ioi (0 : ℝ), ui ^ (m + 1) * Real.exp (-ui) / lam i j ui) +
            θ * Q i i * ((Real.exp (α * t) - 1) / (2 * α)) * Real.eulerMascheroniConstant *
              (((m + 1)! : ℝ)) -
            (θ / (2 * α)) * Q i i * (m ! : ℝ) *
              (Real.exp (α * t) * (((m : ℝ) + 1) * Real.exp (α * t) - 2) *
                ((α * t) / (1 - Real.exp (α * t))) + ((m : ℝ) - 1)))) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  let rem : Fin d → ℝ → ℝ := fun j θ ↦
    ((1 / (2 * α)) * Q i j * (Real.exp (α * t) - 1)) *
      (θ * (∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
          ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ - 1) * Real.exp (-uj)) -
        ((∫ ui in Set.Ioi (0 : ℝ), ui ^ (m + 1) * Real.exp (-ui) / lam i j ui) -
          θ * Real.eulerMascheroniConstant * (((m + 1)! : ℝ))))
  have hsum_O : (fun θ : ℝ ↦ ∑ j ∈ Finset.univ.erase i, rem j θ) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
    have h := IsBigO.sum (s := Finset.univ.erase i) (A := rem) fun j hj ↦
      (isBigO_surface_term1_zero (Finset.ne_of_mem_erase hj) hlam m).const_mul_left _
    exact h.congr' (Eventually.of_forall fun θ ↦ Finset.sum_apply θ _ _) EventuallyEq.rfl
  refine hsum_O.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hsplit : ∀ j ∈ Finset.univ.erase i,
      ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
          ui ^ m * uj ^ 0 * surfaceProfile α t θ Q lam i j ui uj =
        (1 / (2 * α)) * Q i j *
          ((Real.exp (α * t) - 1) *
              (∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
                ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ - 1) * Real.exp (-uj)) +
            Real.exp (α * t) * (((m : ℝ) + 1) * Real.exp (α * t) - 2) * (m ! : ℝ) *
              ((α * t) / (1 - Real.exp (α * t))) +
            ((m : ℝ) - 1) * (m ! : ℝ)) := fun j hj ↦ by
    rw [integral_surfaceProfile_split hα ht hθ Q (Finset.ne_of_mem_erase hj) hlam m 0]
    have hempty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := rfl
    simp only [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      hempty, Finset.sum_empty, div_one, mul_one]
    ring
  rw [Finset.sum_congr rfl hsplit, fellerBeta_of_ne_zero hα]
  have hpart : ∀ j ∈ Finset.univ.erase i,
      rem j θ =
        θ * ((1 / (2 * α)) * Q i j *
          ((Real.exp (α * t) - 1) *
              (∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
                ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ - 1) * Real.exp (-uj)) +
            Real.exp (α * t) * (((m : ℝ) + 1) * Real.exp (α * t) - 2) * (m ! : ℝ) *
              ((α * t) / (1 - Real.exp (α * t))) +
            ((m : ℝ) - 1) * (m ! : ℝ))) -
        ((Real.exp (α * t) - 1) / (2 * α) *
            (Q i j * ∫ ui in Set.Ioi (0 : ℝ), ui ^ (m + 1) * Real.exp (-ui) / lam i j ui)) +
        Q i j * (θ * (1 / (2 * α)) *
          ((Real.exp (α * t) - 1) * Real.eulerMascheroniConstant * (((m + 1)! : ℝ)) -
            Real.exp (α * t) * (((m : ℝ) + 1) * Real.exp (α * t) - 2) * (m ! : ℝ) *
              ((α * t) / (1 - Real.exp (α * t))) -
            ((m : ℝ) - 1) * (m ! : ℝ))) := fun j _ ↦ by
    dsimp only [rem]; ring
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sum_erase_eq_neg_diag hQ i]
  set S₁ : ℝ := ∑ j ∈ Finset.univ.erase i, (1 / (2 * α)) * Q i j *
    ((Real.exp (α * t) - 1) *
        (∫ ui in Set.Ioi (0 : ℝ), (ui ^ (m + 1) * Real.exp (-ui)) *
          ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ - 1) * Real.exp (-uj)) +
      Real.exp (α * t) * (((m : ℝ) + 1) * Real.exp (α * t) - 2) * (m ! : ℝ) *
        ((α * t) / (1 - Real.exp (α * t))) + ((m : ℝ) - 1) * (m ! : ℝ))
  set S₂ : ℝ := ∑ j ∈ Finset.univ.erase i,
    Q i j * ∫ ui in Set.Ioi (0 : ℝ), ui ^ (m + 1) * Real.exp (-ui) / lam i j ui
  field_simp [hα, he]; ring

end ComponentIntegrals

/-! ## Section 4: Total-Mass Normalization (`n = 0`) -/

section Normalization

/-- Component integral of `ancestralZeroProfile` over `(0, ∞)`. -/
theorem integral_Ioi_ancestralZeroProfile {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → Fin d → ℝ → ℝ} {i : Fin d} (hlam : IsUniformPosBounded lam i) :
    ∫ ui in Set.Ioi (0 : ℝ), ancestralZeroProfile α t Q lam i ui =
      1 - fellerBeta α t * ∑ j ∈ Finset.univ.erase i,
        Q i j * ∫ ui in Set.Ioi (0 : ℝ), ui * Real.exp (-ui) / lam i j ui := by
  simpa using integral_Ioi_pow_mul_ancestralZeroProfile α t Q hlam 0

/-- Component integral of `θ * lineParProfile` over `(0, ∞)`. -/
theorem integral_Ioi_lineParProfile {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    θ * ∫ ui in Set.Ioi (0 : ℝ), lineParProfile α t Q i ui =
      (θ / (2 * α)) * Q i i * (1 - Real.exp (α * t)) *
        (α * t + Real.eulerMascheroniConstant) := by
  have h := integral_Ioi_pow_mul_lineParProfile α t Q i 0
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
    mul_one] at h
  rw [h]; ring

/-- Summed off-diagonal component integral of `θ * linePerpProfile` over `(0, ∞)`. -/
theorem sum_integral_Ioi_linePerpProfile {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) (θ : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) (i : Fin d) :
    θ * ∑ j ∈ Finset.univ.erase i, ∫ uj in Set.Ioi (0 : ℝ), linePerpProfile α t Q i j uj =
      (θ / (2 * α)) * Q i i * (1 / (Real.exp (α * t) - 1) * (α * t) - 1) := by
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  have he' : Real.exp (α * t) - 1 ≠ 0 := by intro h; exact he (by linarith)
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ∫ uj in Set.Ioi (0 : ℝ), linePerpProfile α t Q i j uj =
        (1 / (2 * α)) * Q i j * (1 + (α * t) / (1 - Real.exp (α * t))) := fun j _ ↦ by
    have h := integral_Ioi_pow_mul_linePerpProfile hα ht Q i j 0
    have hempty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := rfl
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
      div_one, pow_one, hempty, Finset.sum_empty, add_zero] at h
    rw [h]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_erase_eq_neg_diag hQ i]
  field_simp [he, he']; ring

/-- Asymptotic evaluation of the summed off-diagonal `surfaceProfile` normalization integral. -/
theorem isBigO_sum_integral_surfaceProfile_zero {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {lam : Fin d → Fin d → ℝ → ℝ}
    {i : Fin d} (hlam : IsUniformPosBounded lam i) :
    (fun θ : ℝ ↦
        (θ * ∑ j ∈ Finset.univ.erase i,
            ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
              surfaceProfile α t θ Q lam i j ui uj) -
          (fellerBeta α t * (∑ j ∈ Finset.univ.erase i,
              Q i j * ∫ ui in Set.Ioi (0 : ℝ), ui * Real.exp (-ui) / lam i j ui) +
            θ * Q i i * ((Real.exp (α * t) - 1) / (2 * α)) * Real.eulerMascheroniConstant -
            (θ / (2 * α)) * Q i i *
              (Real.exp (α * t) * (2 - Real.exp (α * t)) / (Real.exp (α * t) - 1) *
                (α * t) - 1))) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  have he' : Real.exp (α * t) - 1 ≠ 0 := by intro h; exact he (by linarith)
  refine (isBigO_sum_integral_surfaceProfile_pow_zero hα ht hQ hlam 0).congr'
    (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp only [pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_zero, Nat.cast_one, mul_one]
  field_simp [hα, he, he']; ring

/-- Total-mass normalization of `oneAncestorUBoundaryIntegral` to order $\mathcal{O}(\theta^2)$
as $\theta \to 0^+$. -/
theorem isBigO_oneAncestorUBoundaryIntegral_const_one {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {lam : Fin d → Fin d → ℝ → ℝ}
    {i : Fin d} (hlam : IsUniformPosBounded lam i) :
    (fun θ : ℝ ↦ oneAncestorUBoundaryIntegral α t θ Q lam i (fun _ ↦ 1) - 1) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  have he' : Real.exp (α * t) - 1 ≠ 0 := by intro h; exact he (by linarith)
  refine (isBigO_sum_integral_surfaceProfile_zero hα ht hQ hlam).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hsurf : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun p : ℝ × ℝ ↦
          (1 : ℝ) * surfaceProfile α t θ Q lam i j p.1 p.2)
        ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
          (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := fun j hj ↦ by
    simpa only [monomialProd_zero] using
      integrable_monomialProd_mul_surfaceProfile α t hθ Q (Finset.ne_of_mem_erase hj) hlam 0
  rw [oneAncestorUBoundaryIntegral_eq_setIntegrals α t θ Q lam i hsurf]
  simp only [one_mul, mul_add]
  rw [integral_Ioi_ancestralZeroProfile α t Q hlam, integral_Ioi_lineParProfile α t θ Q i,
    sum_integral_Ioi_linePerpProfile hα ht θ hQ i]
  field_simp [hα, he, he']
  ring

/-- Total-mass normalization of `oneAncestorZBoundaryIntegral` to order $\mathcal{O}(\theta^2)$
as $\theta \to 0^+$. -/
theorem isBigO_oneAncestorZBoundaryIntegral_const_one {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {lam : Fin d → Fin d → ℝ → ℝ}
    {i : Fin d} (hlam : IsUniformPosBounded lam i) :
    (fun θ : ℝ ↦ oneAncestorZBoundaryIntegral α t θ Q lam i (fun _ ↦ 1) - 1) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  simpa only [oneAncestorZBoundaryIntegral_const_one] using
    isBigO_oneAncestorUBoundaryIntegral_const_one hα ht hQ hlam

end Normalization

/-! ## Section 5: Vanishing Off-Plane Moments and Main Moment Theorems -/

section MainMoments

/-- Exact vanishing of all rescaled single-ancestor moments `oneAncestorUBoundaryIntegral` whose
multi-index `n` is nonzero on two distinct non-ancestral alleles `k₁, k₂ ≠ i`. -/
theorem oneAncestorUBoundaryIntegral_monomialProd_eq_zero_of_two_off_diag {d : ℕ} (α t θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) (n : Fin d → ℕ)
    (h : ∃ k₁ k₂ : Fin d, k₁ ≠ i ∧ k₂ ≠ i ∧ k₁ ≠ k₂ ∧ n k₁ ≠ 0 ∧ n k₂ ≠ 0) :
    oneAncestorUBoundaryIntegral α t θ Q lam i (monomialProd n) = 0 := by
  obtain ⟨k₁, k₂, hk₁i, hk₂i, hk₁₂, hnk₁, hnk₂⟩ := h
  have hsurf : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun p : ℝ × ℝ ↦
          monomialProd n (Pi.single i p.1 + Pi.single j p.2) *
            surfaceProfile α t θ Q lam i j p.1 p.2)
        ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
          (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := fun j _ ↦ by
    have hzero : (fun p : ℝ × ℝ ↦ monomialProd n (Pi.single i p.1 + Pi.single j p.2) *
        surfaceProfile α t θ Q lam i j p.1 p.2) = 0 := by
      ext p
      by_cases hj1 : k₁ = j
      · have hkj : k₂ ≠ j := hj1 ▸ hk₁₂.symm
        rw [monomialProd_piSingle_add_eq_zero_of_ne hk₂i hkj hnk₂, zero_mul, Pi.zero_apply]
      · rw [monomialProd_piSingle_add_eq_zero_of_ne hk₁i hj1 hnk₁, zero_mul, Pi.zero_apply]
    rw [hzero]
    exact integrable_zero _ _ _
  rw [oneAncestorUBoundaryIntegral_eq_setIntegrals α t θ Q lam i hsurf]
  have h1 : ∀ ui : ℝ, monomialProd n (Pi.single i ui) = 0 :=
    fun ui ↦ monomialProd_piSingle_eq_zero_of_ne hk₁i hnk₁ ui
  have h2 : ∀ j ∈ Finset.univ.erase i, ∀ uj : ℝ, monomialProd n (Pi.single j uj) = 0 := by
    intro j _ uj
    by_cases hj1 : k₁ = j
    · exact monomialProd_piSingle_eq_zero_of_ne (hj1 ▸ hk₁₂.symm) hnk₂ uj
    · exact monomialProd_piSingle_eq_zero_of_ne hj1 hnk₁ uj
  have h3 : ∀ j ∈ Finset.univ.erase i, ∀ ui uj : ℝ,
      monomialProd n (Pi.single i ui + Pi.single j uj) = 0 := by
    intro j _ ui uj
    by_cases hj1 : k₁ = j
    · exact monomialProd_piSingle_add_eq_zero_of_ne hk₂i (hj1 ▸ hk₁₂.symm) hnk₂ ui uj
    · exact monomialProd_piSingle_add_eq_zero_of_ne hk₁i hj1 hnk₁ ui uj
  simp only [h1, zero_mul, integral_zero, zero_add]
  have hp : (∑ j ∈ Finset.univ.erase i,
      ∫ uj in Set.Ioi (0 : ℝ), monomialProd n (Pi.single j uj) *
        linePerpProfile α t Q i j uj) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [h2 j hj]
  have hs : (∑ j ∈ Finset.univ.erase i,
      ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
        monomialProd n (Pi.single i ui + Pi.single j uj) *
          surfaceProfile α t θ Q lam i j ui uj) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [h3 j hj]
  rw [hp, hs]; ring

/-- Exact vanishing of all unscaled population moments `oneAncestorXBoundaryMoment` whose
multi-index `n` is nonzero on two distinct non-ancestral alleles `k₁, k₂ ≠ i`. -/
theorem oneAncestorXBoundaryMoment_eq_zero_of_two_off_diag {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    (θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d)
    (n : Fin d → ℕ)
    (h : ∃ k₁ k₂ : Fin d, k₁ ≠ i ∧ k₂ ≠ i ∧ k₁ ≠ k₂ ∧ n k₁ ≠ 0 ∧ n k₂ ≠ 0) :
    oneAncestorXBoundaryMoment α t θ Q lam i n = 0 := by
  rw [oneAncestorXBoundaryMoment_eq_fellerBeta_pow_mul α ht,
    oneAncestorUBoundaryIntegral_monomialProd_eq_zero_of_two_off_diag α t θ Q lam i n h, mul_zero]

/-- First-order ancestral self-type moment $\mathbb{E}[U_i(t)^m \mid \mathcal{E}_i]$:
all undetermined exponents `lam i j` and Euler–Mascheroni terms cancel identically. -/
theorem isBigO_oneAncestorUMoment_self {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {lam : Fin d → Fin d → ℝ → ℝ}
    {i : Fin d} (hlam : IsUniformPosBounded lam i) {m : ℕ} (hm : 1 ≤ m) :
    (fun θ : ℝ ↦
        oneAncestorUBoundaryIntegral α t θ Q lam i (monomialProd (Pi.single i m)) -
          momentUii α t θ (Q i i) m) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  have hm0 : m ≠ 0 := by omega
  refine (isBigO_sum_integral_surfaceProfile_pow_zero hα ht hQ hlam m).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hsurf : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun p : ℝ × ℝ ↦
          monomialProd (Pi.single i m) (Pi.single i p.1 + Pi.single j p.2) *
            surfaceProfile α t θ Q lam i j p.1 p.2)
        ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
          (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := fun j hj ↦
    integrable_monomialProd_mul_surfaceProfile α t hθ Q (Finset.ne_of_mem_erase hj) hlam _
  rw [oneAncestorUBoundaryIntegral_eq_setIntegrals α t θ Q lam i hsurf]
  have hev_i : ∀ ui : ℝ, monomialProd (Pi.single i m) (Pi.single i ui) = ui ^ m := fun ui ↦ by
    rw [monomialProd_piSingle_of_forall_ne_zero (fun k hki ↦ by simp [Pi.single_eq_of_ne hki]),
      Pi.single_eq_same]
  have hperp0 : (∑ j ∈ Finset.univ.erase i, ∫ uj in Set.Ioi (0 : ℝ),
      monomialProd (Pi.single i m) (Pi.single j uj) * linePerpProfile α t Q i j uj) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hz : ∀ uj : ℝ, monomialProd (Pi.single i m) (Pi.single j uj) = 0 := fun uj ↦
        monomialProd_piSingle_eq_zero_of_ne (Finset.ne_of_mem_erase hj).symm
          (by simpa [Pi.single_eq_same] using hm0) uj
      simp [hz]
  have hsurf_eq : (∑ j ∈ Finset.univ.erase i, ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
      monomialProd (Pi.single i m) (Pi.single i ui + Pi.single j uj) *
        surfaceProfile α t θ Q lam i j ui uj) =
      ∑ j ∈ Finset.univ.erase i, ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
        ui ^ m * uj ^ 0 * surfaceProfile α t θ Q lam i j ui uj :=
    Finset.sum_congr rfl fun j hj ↦
      setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ by
          rw [monomialProd_piSingle_add_of_forall_ne_zero (Finset.ne_of_mem_erase hj)
              (fun k hki _ ↦ by simp [Pi.single_eq_of_ne hki]),
            Pi.single_eq_same, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hev_i]
  rw [hperp0, add_zero, hsurf_eq, integral_Ioi_pow_mul_ancestralZeroProfile α t Q hlam m,
    integral_Ioi_pow_mul_lineParProfile α t Q i m, momentUii_def,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hα, he]
  ring

/-- First-order mutant-type moment $\mathbb{E}[U_j(t)^n \mid \mathcal{E}_i]$ for $j \ne i$. -/
theorem isBigO_oneAncestorUMoment_other {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ}
    {i j : Fin d} (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) {n : ℕ} (hn : 1 ≤ n) :
    (fun θ : ℝ ↦
        oneAncestorUBoundaryIntegral α t θ Q lam i (monomialProd (Pi.single j n)) -
          momentUij α t θ (Q i j) n) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  have hn0 : n ≠ 0 := by omega
  have hfac_n : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn0).symm
  have hbase := (isBigO_surface_term1_pos hij hlam 0 hn).const_mul_left
    ((1 / (2 * α)) * Q i j * (Real.exp (α * t) - 1))
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hsurf : ∀ k ∈ Finset.univ.erase i,
      Integrable (fun p : ℝ × ℝ ↦
          monomialProd (Pi.single j n) (Pi.single i p.1 + Pi.single k p.2) *
            surfaceProfile α t θ Q lam i k p.1 p.2)
        ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
          (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := fun k hk ↦
    integrable_monomialProd_mul_surfaceProfile α t hθ Q (Finset.ne_of_mem_erase hk) hlam _
  rw [oneAncestorUBoundaryIntegral_eq_setIntegrals α t θ Q lam i hsurf]
  have hev_i : ∀ ui : ℝ, monomialProd (Pi.single j n) (Pi.single i ui) = 0 := fun ui ↦
    monomialProd_piSingle_eq_zero_of_ne hij (by simpa [Pi.single_eq_same] using hn0) ui
  have hperp_eq : (∑ k ∈ Finset.univ.erase i, ∫ uk in Set.Ioi (0 : ℝ),
        monomialProd (Pi.single j n) (Pi.single k uk) * linePerpProfile α t Q i k uk) =
      ∫ uj in Set.Ioi (0 : ℝ), uj ^ n * linePerpProfile α t Q i j uj := by
    rw [Finset.sum_eq_single j]
    · refine setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ ?_
      rw [monomialProd_piSingle_of_forall_ne_zero (fun l hlj ↦ by simp [Pi.single_eq_of_ne hlj]),
        Pi.single_eq_same]
    · intro k _ hkj
      have hz : ∀ uk : ℝ, monomialProd (Pi.single j n) (Pi.single k uk) = 0 := fun uk ↦
        monomialProd_piSingle_eq_zero_of_ne (Ne.symm hkj)
          (by simpa [Pi.single_eq_same] using hn0) uk
      simp [hz]
    · intro hj_mem; exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) hj_mem
  have hsurf_eq : (∑ k ∈ Finset.univ.erase i, ∫ ui in Set.Ioi (0 : ℝ), ∫ uk in Set.Ioi (0 : ℝ),
        monomialProd (Pi.single j n) (Pi.single i ui + Pi.single k uk) *
          surfaceProfile α t θ Q lam i k ui uk) =
      ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
        ui ^ 0 * uj ^ n * surfaceProfile α t θ Q lam i j ui uj := by
    rw [Finset.sum_eq_single j]
    · refine setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ ?_
      rw [monomialProd_piSingle_add_of_forall_ne_zero hij
          (fun l _ hlj ↦ by simp [Pi.single_eq_of_ne hlj]),
        Pi.single_eq_of_ne hij.symm, Pi.single_eq_same]
    · intro k _ hkj
      have hz : ∀ ui uk : ℝ,
          monomialProd (Pi.single j n) (Pi.single i ui + Pi.single k uk) = 0 := fun ui uk ↦
        monomialProd_piSingle_add_eq_zero_of_ne hij (Ne.symm hkj)
          (by simpa [Pi.single_eq_same] using hn0) ui uk
      simp [hz]
    · intro hj_mem; exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) hj_mem
  simp only [hev_i, zero_mul, integral_zero, zero_add]
  rw [hperp_eq, hsurf_eq, integral_Ioi_pow_mul_linePerpProfile hα ht Q i j n,
    integral_surfaceProfile_split hα ht hθ Q hij hlam 0 n, momentUij_def]
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    one_mul, zero_sub, neg_one_mul]
  rw [hfac_n, pow_succ (1 - Real.exp (α * t)) n]
  field_simp [hα, he, pow_ne_zero n he]
  ring

/-- First-order two-allele cross moment $\mathbb{E}[U_i(t)^m U_j(t)^n \mid \mathcal{E}_i]$ for
$j \ne i$. -/
theorem isBigO_oneAncestorUMoment_cross {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ}
    {i j : Fin d} (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    (fun θ : ℝ ↦
        oneAncestorUBoundaryIntegral α t θ Q lam i
            (monomialProd (Pi.single i m + Pi.single j n)) -
          momentUiij α t θ (Q i j) m n) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hfac_n : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn0).symm
  have hbase := (isBigO_surface_term1_pos hij hlam m hn).const_mul_left
    ((1 / (2 * α)) * Q i j * (Real.exp (α * t) - 1))
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hsurf : ∀ k ∈ Finset.univ.erase i,
      Integrable (fun p : ℝ × ℝ ↦
          monomialProd (Pi.single i m + Pi.single j n) (Pi.single i p.1 + Pi.single k p.2) *
            surfaceProfile α t θ Q lam i k p.1 p.2)
        ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
          (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := fun k hk ↦
    integrable_monomialProd_mul_surfaceProfile α t hθ Q (Finset.ne_of_mem_erase hk) hlam _
  rw [oneAncestorUBoundaryIntegral_eq_setIntegrals α t θ Q lam i hsurf]
  have hval_i : (Pi.single i m + Pi.single j n : Fin d → ℕ) i = m := by
    simp [Pi.single_eq_of_ne hij.symm]
  have hval_j : (Pi.single i m + Pi.single j n : Fin d → ℕ) j = n := by
    simp [Pi.single_eq_of_ne hij]
  have hev_i : ∀ ui : ℝ,
      monomialProd (Pi.single i m + Pi.single j n) (Pi.single i ui) = 0 := fun ui ↦
    monomialProd_piSingle_eq_zero_of_ne hij (by rw [hval_j]; exact hn0) ui
  have hperp0 : (∑ k ∈ Finset.univ.erase i, ∫ uk in Set.Ioi (0 : ℝ),
      monomialProd (Pi.single i m + Pi.single j n) (Pi.single k uk) *
        linePerpProfile α t Q i k uk) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hz : ∀ uk : ℝ,
          monomialProd (Pi.single i m + Pi.single j n) (Pi.single k uk) = 0 := fun uk ↦
        monomialProd_piSingle_eq_zero_of_ne (Finset.ne_of_mem_erase hk).symm
          (by rw [hval_i]; exact hm0) uk
      simp [hz]
  have hsurf_eq : (∑ k ∈ Finset.univ.erase i, ∫ ui in Set.Ioi (0 : ℝ), ∫ uk in Set.Ioi (0 : ℝ),
        monomialProd (Pi.single i m + Pi.single j n) (Pi.single i ui + Pi.single k uk) *
          surfaceProfile α t θ Q lam i k ui uk) =
      ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
        ui ^ m * uj ^ n * surfaceProfile α t θ Q lam i j ui uj := by
    rw [Finset.sum_eq_single j]
    · refine setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ ?_
      rw [monomialProd_piSingle_add_of_forall_ne_zero hij (fun l hli hlj ↦ by
          simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]),
        hval_i, hval_j]
    · intro k _ hkj
      have hz : ∀ ui uk : ℝ,
          monomialProd (Pi.single i m + Pi.single j n) (Pi.single i ui + Pi.single k uk) = 0 :=
        fun ui uk ↦ monomialProd_piSingle_add_eq_zero_of_ne hij (Ne.symm hkj)
          (by rw [hval_j]; exact hn0) ui uk
      simp [hz]
    · intro hj_mem; exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) hj_mem
  simp only [hev_i, zero_mul, integral_zero, zero_add]
  rw [hperp0, zero_add, hsurf_eq, integral_surfaceProfile_split hα ht hθ Q hij hlam m n,
    momentUiij_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hfac_n]
  field_simp [hα, he, show (n : ℝ) + 1 ≠ 0 by positivity, pow_ne_zero (n + 1) he]
  ring

/-- First-order ancestral self-type $\mathbf{X}(t)$-moment $\mathbb{E}[X_i(t)^m \mid \mathcal{E}_i]$
scaled by $\beta(t)^m$. -/
theorem isBigO_oneAncestorXMoment_self {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {lam : Fin d → Fin d → ℝ → ℝ}
    {i : Fin d} (hlam : IsUniformPosBounded lam i) {m : ℕ} (hm : 1 ≤ m) :
    (fun θ : ℝ ↦
        oneAncestorXBoundaryMoment α t θ Q lam i (Pi.single i m) -
          (fellerBeta α t) ^ m * momentUii α t θ (Q i i) m) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have hdeg : multiIndexDeg (Pi.single i m : Fin d → ℕ) = m := by simp [multiIndexDeg_def]
  have h := (isBigO_oneAncestorUMoment_self hα ht hQ hlam hm).const_mul_left ((fellerBeta α t) ^ m)
  refine h.congr' (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [oneAncestorXBoundaryMoment_eq_fellerBeta_pow_mul α ht, hdeg]; ring

/-- First-order mutant-type $\mathbf{X}(t)$-moment $\mathbb{E}[X_j(t)^n \mid \mathcal{E}_i]$ for
$j \ne i$ scaled by $\beta(t)^n$. -/
theorem isBigO_oneAncestorXMoment_other {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ}
    {i j : Fin d} (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) {n : ℕ} (hn : 1 ≤ n) :
    (fun θ : ℝ ↦
        oneAncestorXBoundaryMoment α t θ Q lam i (Pi.single j n) -
          (fellerBeta α t) ^ n * momentUij α t θ (Q i j) n) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have hdeg : multiIndexDeg (Pi.single j n : Fin d → ℕ) = n := by simp [multiIndexDeg_def]
  have h := (isBigO_oneAncestorUMoment_other hα ht Q hij hlam hn).const_mul_left
    ((fellerBeta α t) ^ n)
  refine h.congr' (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [oneAncestorXBoundaryMoment_eq_fellerBeta_pow_mul α ht, hdeg]; ring

/-- First-order two-allele cross $\mathbf{X}(t)$-moment
$\mathbb{E}[X_i(t)^m X_j(t)^n \mid \mathcal{E}_i]$ for $j \ne i$ scaled by $\beta(t)^{m + n}$. -/
theorem isBigO_oneAncestorXMoment_cross {d : ℕ} {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ}
    {i j : Fin d} (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    (fun θ : ℝ ↦
        oneAncestorXBoundaryMoment α t θ Q lam i (Pi.single i m + Pi.single j n) -
          (fellerBeta α t) ^ (m + n) * momentUiij α t θ (Q i j) m n) =O[𝓝[>] 0]
      (fun θ : ℝ ↦ θ ^ 2) := by
  have hdeg : multiIndexDeg (Pi.single i m + Pi.single j n : Fin d → ℕ) = m + n := by
    simp [multiIndexDeg_def, Finset.sum_add_distrib]
  have h := (isBigO_oneAncestorUMoment_cross hα ht Q hij hlam hm hn).const_mul_left
    ((fellerBeta α t) ^ (m + n))
  refine h.congr' (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [oneAncestorXBoundaryMoment_eq_fellerBeta_pow_mul α ht, hdeg]; ring

end MainMoments

/-! ## Section 6: Alternative Hypergeometric Representations -/

section HypergeometricForms

private lemma harmonic_tail_eq_eulerHypergeom {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) (n : ℕ) :
    α * t + ∑ l ∈ Finset.Icc 1 n, (1 - Real.exp (α * t)) ^ l / (l : ℝ) =
      -((1 - Real.exp (α * t)) ^ (n + 1) / ((n : ℝ) + 1)) *
        eulerHypergeomOneNat n (1 - Real.exp (α * t)) := by
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  have hz : 1 - Real.exp (α * t) < 1 := sub_lt_self 1 (Real.exp_pos (α * t))
  have h := eulerHypergeomOneNat_eq_sum_of_lt_one n hz he
  rw [sub_sub_cancel, Real.log_exp] at h
  have hpow : (1 - Real.exp (α * t)) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) he
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [h]; field_simp [hpow, hn1]

/-- Unconditional Euler-integral hypergeometric representation of `momentUij` for `1 ≤ n`. -/
theorem momentUij_eq_eulerHypergeom {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) (θ Qij : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    momentUij α t θ Qij n =
      (θ / (2 * α)) * Qij * (Real.exp (α * t) - 1) * ((n - 1)! : ℝ) *
        (1 - (n : ℝ) / ((n : ℝ) + 1) * (Real.exp (α * t) - 1) *
          eulerHypergeomOneNat n (1 - Real.exp (α * t))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  rw [momentUij_def, harmonic_tail_eq_eulerHypergeom hα ht (k + 1), pow_succ]
  field_simp [hα, he, pow_ne_zero (k + 1) he, show ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 by positivity]
  ring

/-- Unconditional Euler-integral hypergeometric representation of `momentUiij` for `1 ≤ m` and
`1 ≤ n`. -/
theorem momentUiij_eq_eulerHypergeom {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) (θ Qij : ℝ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    momentUiij α t θ Qij m n =
      (θ / (2 * α)) * Qij * (((n - 1)! : ℝ) * (m ! : ℝ) / ((n : ℝ) + 1)) *
        (((m : ℝ) + 1) * ((n : ℝ) + 1) * Real.exp (α * t) - (m : ℝ) - 2 * (n : ℝ) - 1 +
          (2 - ((m : ℝ) + 1) * Real.exp (α * t)) * (n : ℝ) * Real.exp (α * t) *
            eulerHypergeomOneNat n (1 - Real.exp (α * t))) := by
  obtain ⟨jm, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  obtain ⟨kn, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  rw [momentUiij_def, harmonic_tail_eq_eulerHypergeom hα ht (kn + 1)]
  field_simp [hα, he, pow_ne_zero (kn + 2) he, show ((kn + 1 : ℕ) : ℝ) + 1 ≠ 0 by positivity]
  ring

/-- Mathlib `ordinaryHypergeometric` representation of `momentUij` on the unit-disk region
`|1 - exp (α * t)| < 1` for `1 ≤ n`. -/
theorem momentUij_eq_ordinaryHypergeometric {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (h : |1 - Real.exp (α * t)| < 1) (θ Qij : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    momentUij α t θ Qij n =
      (θ / (2 * α)) * Qij * (Real.exp (α * t) - 1) * ((n - 1)! : ℝ) *
        (1 - (n : ℝ) / ((n : ℝ) + 1) * (Real.exp (α * t) - 1) *
          ordinaryHypergeometric (1 : ℝ) ((n : ℝ) + 1) ((n : ℝ) + 2) (1 - Real.exp (α * t))) := by
  rw [momentUij_eq_eulerHypergeom hα ht θ Qij hn,
    eulerHypergeomOneNat_eq_ordinaryHypergeometric n h]

/-- Mathlib `ordinaryHypergeometric` representation of `momentUiij` on the unit-disk region
`|1 - exp (α * t)| < 1` for `1 ≤ m` and `1 ≤ n`. -/
theorem momentUiij_eq_ordinaryHypergeometric {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (h : |1 - Real.exp (α * t)| < 1) (θ Qij : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    momentUiij α t θ Qij m n =
      (θ / (2 * α)) * Qij * (((n - 1)! : ℝ) * (m ! : ℝ) / ((n : ℝ) + 1)) *
        (((m : ℝ) + 1) * ((n : ℝ) + 1) * Real.exp (α * t) - (m : ℝ) - 2 * (n : ℝ) - 1 +
          (2 - ((m : ℝ) + 1) * Real.exp (α * t)) * (n : ℝ) * Real.exp (α * t) *
            ordinaryHypergeometric (1 : ℝ) ((n : ℝ) + 1) ((n : ℝ) + 2)
              (1 - Real.exp (α * t))) := by
  rw [momentUiij_eq_eulerHypergeom hα ht θ Qij hm hn,
    eulerHypergeomOneNat_eq_ordinaryHypergeometric n h]

end HypergeometricForms

/-! ## Section 7: Critical-Case Limits ($\alpha \to 0$) -/

section CriticalLimits

private lemma tendsto_exp_sub_one_div_zero :
    Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simpa [smul_eq_mul, div_eq_inv_mul] using h

private lemma tendsto_exp_sub_one_sub_div_sq_zero :
    Tendsto (fun x : ℝ ↦ (Real.exp x - 1 - x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x ↦ Real.exp x - 1) (g' := fun x ↦ 2 * x)
    (Eventually.of_forall fun x ↦ ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x))
    (Eventually.of_forall fun x ↦ by simpa using hasDerivAt_pow 2 x)
    (eventually_nhdsWithin_of_forall fun x hx ↦ mul_ne_zero two_ne_zero hx) ?_ ?_ ?_
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp x - 1 - x).continuousAt
        (x := 0)).tendsto)
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).continuousAt (x := 0)).tendsto)
  · have h := tendsto_exp_sub_one_div_zero.div_const (2 : ℝ)
    simpa only [div_div, mul_comm _ (2 : ℝ)] using h

private lemma tendsto_mul_const_nhdsNE_zero {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun α : ℝ ↦ α * t) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using ((by fun_prop : Continuous fun α : ℝ ↦ α * t).continuousAt
          (x := 0)).tendsto),
      eventually_nhdsWithin_of_forall fun α (hα : α ≠ 0) ↦ mul_ne_zero hα ht⟩

private lemma tendsto_exp_mul_nhdsNE_zero (t : ℝ) :
    Tendsto (fun α : ℝ ↦ Real.exp (α * t)) (𝓝[≠] 0) (𝓝 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using ((by fun_prop : Continuous fun α : ℝ ↦ Real.exp (α * t)).continuousAt
      (x := 0)).tendsto)

/-- Critical-case ($\alpha \to 0$) limit of `momentUii`. -/
theorem tendsto_momentUii_zero {t : ℝ} (ht : 0 < t) (θ Qii : ℝ) (m : ℕ) :
    Tendsto (fun α ↦ momentUii α t θ Qii m) (𝓝[≠] 0)
      (𝓝 ((m ! : ℝ) * (1 + (1 / 4) * θ * Qii * ((m : ℝ) + 1) * t))) := by
  have h1 : Tendsto (fun α : ℝ ↦ (Real.exp (α * t) - 1) / (α * t)) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_exp_sub_one_div_zero.comp (tendsto_mul_const_nhdsNE_zero ht.ne')
  have h2 : Tendsto (fun α : ℝ ↦ (Real.exp (α * t) - 1 - α * t) / (α * t) ^ 2) (𝓝[≠] 0)
      (𝓝 (1 / 2)) :=
    tendsto_exp_sub_one_sub_div_sq_zero.comp (tendsto_mul_const_nhdsNE_zero ht.ne')
  have hnum : Tendsto (fun α : ℝ ↦
      -(m : ℝ) * ((Real.exp (α * t) - 1) / (α * t)) +
        ((m : ℝ) - 1) * ((Real.exp (α * t) - 1 - α * t) / (α * t) ^ 2)) (𝓝[≠] 0)
      (𝓝 (-(m : ℝ) * 1 + ((m : ℝ) - 1) * (1 / 2))) :=
    (h1.const_mul (-(m : ℝ))).add (h2.const_mul ((m : ℝ) - 1))
  have hden : Tendsto (fun α : ℝ ↦ (1 - Real.exp (α * t)) / (α * t)) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa only [← neg_div, neg_sub] using h1.neg
  have hquot := (hnum.div hden (by norm_num : (-1 : ℝ) ≠ 0)).const_mul (θ * Qii * t / 2)
  have hfull := ((tendsto_const_nhds (x := (1 : ℝ))).add hquot).const_mul (m ! : ℝ)
  have hlim : (m ! : ℝ) * (1 + θ * Qii * t / 2 * ((-(m : ℝ) * 1 + ((m : ℝ) - 1) * (1 / 2)) / -1)) =
      (m ! : ℝ) * (1 + (1 / 4) * θ * Qii * ((m : ℝ) + 1) * t) := by ring
  rw [hlim] at hfull
  refine hfull.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
  have he : 1 - Real.exp (α * t) ≠ 0 := one_sub_exp_ne_zero hα ht
  dsimp only [Pi.div_apply]
  rw [momentUii_def]
  field_simp [hα, ht.ne', he]
  field_simp [he]
  ring

/-- Critical-case ($\alpha \to 0$) limit of `momentUij` for `1 ≤ n`. -/
theorem tendsto_momentUij_zero {t : ℝ} (ht : 0 < t) (θ Qij : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun α ↦ momentUij α t θ Qij n) (𝓝[≠] 0)
      (𝓝 ((1 / 2) * θ * Qij * ((n - 1)! : ℝ) * t)) := by
  have hbeta : Tendsto (fun α : ℝ ↦ fellerBeta α t) (𝓝[≠] 0) (𝓝 (t / 2)) := by
    simpa only [fellerBeta_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_fellerBeta_zero t)
  have hexp0 : Tendsto (fun α : ℝ ↦ Real.exp (α * t) - 1) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_exp_mul_nhdsNE_zero t).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hz0 : Tendsto (fun α : ℝ ↦ 1 - Real.exp (α * t)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hexp0.neg
  have hH : Tendsto (fun α : ℝ ↦ eulerHypergeomOneNat n (1 - Real.exp (α * t))) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def, eulerHypergeomOneNat_zero] using
      (continuousAt_eulerHypergeomOneNat n (by norm_num : (0 : ℝ) < 1)).tendsto.comp hz0
  have hbr : Tendsto (fun α : ℝ ↦
      1 - (n : ℝ) / ((n : ℝ) + 1) * (Real.exp (α * t) - 1) *
        eulerHypergeomOneNat n (1 - Real.exp (α * t))) (𝓝[≠] 0) (𝓝 1) := by
    have hm := ((hexp0.const_mul ((n : ℝ) / ((n : ℝ) + 1))).mul hH)
    simpa using tendsto_const_nhds.sub hm
  have hprod := ((hbeta.mul hbr).const_mul (θ * Qij * ((n - 1)! : ℝ)))
  have hlim : θ * Qij * ((n - 1)! : ℝ) * (t / 2 * 1) =
      (1 / 2) * θ * Qij * ((n - 1)! : ℝ) * t := by ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
  rw [momentUij_eq_eulerHypergeom hα ht θ Qij hn, fellerBeta_of_ne_zero hα]
  ring

/-- Critical-case ($\alpha \to 0$) limit of `momentUiij` for `1 ≤ m` and `1 ≤ n`. -/
theorem tendsto_momentUiij_zero {t : ℝ} (ht : 0 < t) (θ Qij : ℝ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Tendsto (fun α ↦ momentUiij α t θ Qij m n) (𝓝[≠] 0)
      (𝓝 (θ * Qij * (m ! : ℝ) * ((n - 1)! : ℝ) *
        (((m : ℝ) + (n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * t)) := by
  have hbeta : Tendsto (fun α : ℝ ↦ fellerBeta α t) (𝓝[≠] 0) (𝓝 (t / 2)) := by
    simpa only [fellerBeta_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_fellerBeta_zero t)
  have hexp1 := tendsto_exp_mul_nhdsNE_zero t
  have hexp0 : Tendsto (fun α : ℝ ↦ Real.exp (α * t) - 1) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_self] using hexp1.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hz0 : Tendsto (fun α : ℝ ↦ 1 - Real.exp (α * t)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hexp0.neg
  have habs : Tendsto (fun α : ℝ ↦ |1 - Real.exp (α * t)|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using hz0.abs
  have hpoly : Tendsto (fun α : ℝ ↦
      fellerBeta α t *
        (2 * ((m : ℝ) + (n : ℝ) + 1) / ((n : ℝ) + 2) +
          (n : ℝ) * ((m : ℝ) * (n : ℝ) - (n : ℝ) - 2) / ((n : ℝ) + 2) * (Real.exp (α * t) - 1) +
          (n : ℝ) * ((m : ℝ) + 1) * ((n : ℝ) + 1) / ((n : ℝ) + 2) *
            (Real.exp (α * t) - 1) ^ 2)) (𝓝[≠] 0)
      (𝓝 (t / 2 * (2 * ((m : ℝ) + (n : ℝ) + 1) / ((n : ℝ) + 2)))) := by
    have hq : Tendsto (fun α : ℝ ↦
        2 * ((m : ℝ) + (n : ℝ) + 1) / ((n : ℝ) + 2) +
          (n : ℝ) * ((m : ℝ) * (n : ℝ) - (n : ℝ) - 2) / ((n : ℝ) + 2) * (Real.exp (α * t) - 1) +
          (n : ℝ) * ((m : ℝ) + 1) * ((n : ℝ) + 1) / ((n : ℝ) + 2) *
            (Real.exp (α * t) - 1) ^ 2) (𝓝[≠] 0)
        (𝓝 (2 * ((m : ℝ) + (n : ℝ) + 1) / ((n : ℝ) + 2))) := by
      simpa using (tendsto_const_nhds.add (hexp0.const_mul _)).add ((hexp0.pow 2).const_mul _)
    exact hbeta.mul hq
  have hrem0 : Tendsto (fun α : ℝ ↦
      (eulerHypergeomOneNat n (1 - Real.exp (α * t)) -
          (1 + ((n : ℝ) + 1) / ((n : ℝ) + 2) * (1 - Real.exp (α * t)))) / (2 * α)) (𝓝[≠] 0)
      (𝓝 0) := by
    have hdom : Tendsto (fun α : ℝ ↦
        2 * ((n : ℝ) + 1) * |fellerBeta α t| * |1 - Real.exp (α * t)|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hbeta.abs.const_mul (2 * ((n : ℝ) + 1))).mul habs)
    refine squeeze_zero_norm' ?_ hdom
    have hsmall : ∀ᶠ α : ℝ in 𝓝[≠] 0, |1 - Real.exp (α * t)| ≤ 1 / 2 :=
      habs.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [self_mem_nhdsWithin, hsmall] with α (hα : α ≠ 0) hle
    rw [Real.norm_eq_abs, abs_div]
    have hbd := eulerHypergeomOneNat_sub_linear_le n hle
    have hpos : 0 < |2 * α| := abs_pos.mpr (mul_ne_zero two_ne_zero hα)
    calc |eulerHypergeomOneNat n (1 - Real.exp (α * t)) -
            (1 + ((n : ℝ) + 1) / ((n : ℝ) + 2) * (1 - Real.exp (α * t)))| / |2 * α|
      _ ≤ (2 * ((n : ℝ) + 1) * (1 - Real.exp (α * t)) ^ 2) / |2 * α| :=
        div_le_div_of_nonneg_right hbd hpos.le
      _ = 2 * ((n : ℝ) + 1) * |fellerBeta α t| * |1 - Real.exp (α * t)| := by
        rw [fellerBeta_of_ne_zero hα, abs_div, abs_sub_comm (Real.exp (α * t)) 1,
          ← sq_abs (1 - Real.exp (α * t)), sq]
        ring
  have hrem_full : Tendsto (fun α : ℝ ↦
      (2 - ((m : ℝ) + 1) * Real.exp (α * t)) * (n : ℝ) * Real.exp (α * t) *
        ((eulerHypergeomOneNat n (1 - Real.exp (α * t)) -
          (1 + ((n : ℝ) + 1) / ((n : ℝ) + 2) * (1 - Real.exp (α * t)))) / (2 * α)))
      (𝓝[≠] 0) (𝓝 0) := by
    have hfac : Tendsto (fun α : ℝ ↦
        (2 - ((m : ℝ) + 1) * Real.exp (α * t)) * (n : ℝ) * Real.exp (α * t)) (𝓝[≠] 0)
        (𝓝 ((2 - ((m : ℝ) + 1) * 1) * (n : ℝ) * 1)) :=
      ((tendsto_const_nhds.sub (hexp1.const_mul _)).mul tendsto_const_nhds).mul hexp1
    simpa using hfac.mul hrem0
  have hsum := (hpoly.add hrem_full).const_mul
    (θ * Qij * (((n - 1)! : ℝ) * (m ! : ℝ) / ((n : ℝ) + 1)))
  have hlim : θ * Qij * (((n - 1)! : ℝ) * (m ! : ℝ) / ((n : ℝ) + 1)) *
        (t / 2 * (2 * ((m : ℝ) + (n : ℝ) + 1) / ((n : ℝ) + 2)) + 0) =
      θ * Qij * (m ! : ℝ) * ((n - 1)! : ℝ) *
        (((m : ℝ) + (n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * t := by
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
    ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
  rw [momentUiij_eq_eulerHypergeom hα ht θ Qij hm hn, fellerBeta_of_ne_zero hα]
  field_simp [hα, show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
  ring

/-- Critical-case ($\alpha \to 0$) limit of the self-type $\mathbf{X}(t)$-moment
$\beta(t)^m \mathbb{E}[U_i(t)^m \mid \mathcal{E}_i]$. -/
theorem tendsto_momentXii_zero {t : ℝ} (ht : 0 < t) (θ Qii : ℝ) (m : ℕ) :
    Tendsto (fun α ↦ (fellerBeta α t) ^ m * momentUii α t θ Qii m) (𝓝[≠] 0)
      (𝓝 ((t / 2) ^ m * ((m ! : ℝ) * (1 + (1 / 4) * θ * Qii * ((m : ℝ) + 1) * t)))) := by
  have hbeta : Tendsto (fun α : ℝ ↦ (fellerBeta α t) ^ m) (𝓝[≠] 0) (𝓝 ((t / 2) ^ m)) := by
    simpa only [fellerBeta_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_fellerBeta_zero t)).pow m
  exact hbeta.mul (tendsto_momentUii_zero ht θ Qii m)

/-- Critical-case ($\alpha \to 0$) limit of the mutant-type $\mathbf{X}(t)$-moment
$\beta(t)^n \mathbb{E}[U_j(t)^n \mid \mathcal{E}_i]$ for `1 ≤ n`. -/
theorem tendsto_momentXij_zero {t : ℝ} (ht : 0 < t) (θ Qij : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun α ↦ (fellerBeta α t) ^ n * momentUij α t θ Qij n) (𝓝[≠] 0)
      (𝓝 ((t / 2) ^ n * ((1 / 2) * θ * Qij * ((n - 1)! : ℝ) * t))) := by
  have hbeta : Tendsto (fun α : ℝ ↦ (fellerBeta α t) ^ n) (𝓝[≠] 0) (𝓝 ((t / 2) ^ n)) := by
    simpa only [fellerBeta_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_fellerBeta_zero t)).pow n
  exact hbeta.mul (tendsto_momentUij_zero ht θ Qij hn)

/-- Critical-case ($\alpha \to 0$) limit of the two-allele cross $\mathbf{X}(t)$-moment
$\beta(t)^{m + n} \mathbb{E}[U_i(t)^m U_j(t)^n \mid \mathcal{E}_i]$ for `1 ≤ m` and `1 ≤ n`. -/
theorem tendsto_momentXiij_zero {t : ℝ} (ht : 0 < t) (θ Qij : ℝ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Tendsto (fun α ↦ (fellerBeta α t) ^ (m + n) * momentUiij α t θ Qij m n) (𝓝[≠] 0)
      (𝓝 ((t / 2) ^ (m + n) * (θ * Qij * (m ! : ℝ) * ((n - 1)! : ℝ) *
        (((m : ℝ) + (n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * t))) := by
  have hbeta : Tendsto (fun α : ℝ ↦ (fellerBeta α t) ^ (m + n)) (𝓝[≠] 0)
      (𝓝 ((t / 2) ^ (m + n))) := by
    simpa only [fellerBeta_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_fellerBeta_zero t)).pow (m + n)
  exact hbeta.mul (tendsto_momentUiij_zero ht θ Qij hm hn)

end CriticalLimits

/-! ## Section 8: Non-Vacuity Sanity Check -/

section NonVacuity

/-- Concrete non-vacuity instantiation of the normalization and first-order moment asymptotics on
`finTwoAsymmGenerator` with `lam := fun _ _ _ ↦ 1`, `α = 1`, `t = 1`, `m = 1`, `n = 1`. -/
theorem moments_finTwoAsymmGenerator_nonvacuity :
    ((fun θ : ℝ ↦
        oneAncestorUBoundaryIntegral 1 1 θ finTwoAsymmGenerator (fun _ _ _ ↦ 1) 0 (fun _ ↦ 1) - 1)
      =O[𝓝[>] 0] (fun θ : ℝ ↦ θ ^ 2)) ∧
    ((fun θ : ℝ ↦
        oneAncestorUBoundaryIntegral 1 1 θ finTwoAsymmGenerator (fun _ _ _ ↦ 1) 0
          (monomialProd (Pi.single 0 1)) - momentUii 1 1 θ (finTwoAsymmGenerator 0 0) 1)
      =O[𝓝[>] 0] (fun θ : ℝ ↦ θ ^ 2)) ∧
    ((fun θ : ℝ ↦
        oneAncestorUBoundaryIntegral 1 1 θ finTwoAsymmGenerator (fun _ _ _ ↦ 1) 0
          (monomialProd (Pi.single 1 1)) - momentUij 1 1 θ (finTwoAsymmGenerator 0 1) 1)
      =O[𝓝[>] 0] (fun θ : ℝ ↦ θ ^ 2)) ∧
    ((fun θ : ℝ ↦
        oneAncestorUBoundaryIntegral 1 1 θ finTwoAsymmGenerator (fun _ _ _ ↦ 1) 0
          (monomialProd (Pi.single 0 1 + Pi.single 1 1)) -
          momentUiij 1 1 θ (finTwoAsymmGenerator 0 1) 1 1)
      =O[𝓝[>] 0] (fun θ : ℝ ↦ θ ^ 2)) := by
  have hQ : finTwoAsymmGenerator.IsMarkovGenerator :=
    (isNormalizedMutationGenerator_iff.mp finTwoAsymmGenerator_witness.1).1
  have hlam : IsUniformPosBounded (fun _ _ _ ↦ (1 : ℝ)) (0 : Fin 2) :=
    isUniformPosBounded_const (0 : Fin 2) zero_lt_one
  refine ⟨isBigO_oneAncestorUBoundaryIntegral_const_one one_ne_zero zero_lt_one hQ hlam,
    isBigO_oneAncestorUMoment_self one_ne_zero zero_lt_one hQ hlam le_rfl,
    isBigO_oneAncestorUMoment_other one_ne_zero zero_lt_one finTwoAsymmGenerator
      (by decide : (1 : Fin 2) ≠ 0) hlam le_rfl,
    isBigO_oneAncestorUMoment_cross one_ne_zero zero_lt_one finTwoAsymmGenerator
      (by decide : (1 : Fin 2) ≠ 0) hlam le_rfl le_rfl⟩

end NonVacuity

end Papers.arxiv_2610_05804
