module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Rahuldev Ghorai, "A
   structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
   PDEs", arXiv:2609.05939, https://arxiv.org/abs/2609.05939. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Equiv.Defs
public import Papers.arxiv_2609_05939.AsymptoticLimits

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Asymptotic Flux Operator Invertibility and Consistency (`arXiv:2609.05939`)

This module formalizes the elliptic flux operator
$I - r \mathcal{M} \Delta_h + s \mathcal{M} \nabla_h^+ \Delta_h \nabla_h^- \cdot$, its weighted
summation-by-parts coercivity and bijectivity, inverse stability, and the
$\mathcal{O}(\Delta x) + \mathcal{O}(\epsilon)$ flux consistency estimate from Section 3.2
(`main.tex:931-1040`) of Barthwal and Ghorai, *"A
structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order PDEs"*
(`arXiv:2609.05939`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_05939.apFluxOp`, `Papers.arxiv_2609_05939.apFluxLinearMap`,
  `Papers.arxiv_2609_05939.discreteVecInner_invM_apFluxOp`,
  `Papers.arxiv_2609_05939.apFluxOp_weighted_l2_le`,
  `Papers.arxiv_2609_05939.apFluxOp_injective`,
  `Papers.arxiv_2609_05939.apFluxLinearMap_bijective`,
  `Papers.arxiv_2609_05939.apFluxEquiv`,
  `Papers.arxiv_2609_05939.apFluxEquiv_symm_norm_le`: SBP coercivity, invertibility, and inverse
  stability of the asymptotic flux operator.
* `Papers.arxiv_2609_05939.limit_flux_inverse_consistency`,
  `Papers.arxiv_2609_05939.limit_flux_inverse_leading`,
  `Papers.arxiv_2609_05939.limit_flux_consistency_O_dx_eps`: $\mathcal{O}(\epsilon)$ inverse
  flux consistency and $\mathcal{O}(\Delta x) + \mathcal{O}(\epsilon)$ flux consistency.

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Eq. (3.19) (`main.tex:1023-1031`): `apFluxOp`, `apFluxEquiv`,
    `limit_flux_inverse_consistency`, `limit_flux_inverse_leading`,
    `limit_flux_consistency_O_dx_eps`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### Private Convergence Helper Lemmas -/

section Helpers

private lemma eq_zero_of_nonneg_le_mul_eps {a : ℝ} (K eps0 : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (heps0 : 0 < eps0) (h : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → a ≤ K * eps) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  let eps := min eps0 (a / (2 * (K + 1)))
  have h1 : 0 < eps := lt_min heps0 (div_pos hpos (by linarith))
  have hbound := h h1 (min_le_left _ _)
  have h3 : eps ≤ a / (2 * (K + 1)) := min_le_right _ _
  have hden : 0 < 2 * (K + 1) := by linarith
  have hlt : K * eps < a :=
    (mul_le_mul_of_nonneg_left h3 hK).trans_lt
      (by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith)
  linarith

private lemma eq_zero_of_norm_le_mul_eps {E : Type*} [SeminormedAddCommGroup E]
    {x : E} (K eps0 : ℝ) (hK : 0 ≤ K) (heps0 : 0 < eps0)
    (h : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ‖x‖ ≤ K * eps) : ‖x‖ = 0 :=
  eq_zero_of_nonneg_le_mul_eps K eps0 (norm_nonneg x) hK heps0 h

end Helpers

/-! ### Asymptotic Flux Operator Invertibility & Consistency -/

section FluxOperator

variable {d N : ℕ}

/-- Asymptotic-limit flux operator
$(I - r \mathcal{M} \Delta_h + s \mathcal{M} \nabla_h^+ \Delta_h \nabla_h^- \cdot) \mathbf{q}$
from Eq. (3.19) (`main.tex:1024-1030`). -/
@[expose] noncomputable def apFluxOp (M : (Fin d → ZMod N) → ℝ) (dx r s : ℝ)
    (q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) (j : Fin d → ZMod N) :
    EuclideanSpace ℝ (Fin d) :=
  q j - r • (M j • vecLaplacian dx q j) +
    s • (M j • gradFwd dx (laplacian dx (divBwd dx q)) j)

/-- Explicit defining formula for `apFluxOp`. -/
lemma apFluxOp_def (M : (Fin d → ZMod N) → ℝ) (dx r s : ℝ)
    (q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    apFluxOp M dx r s q = fun j ↦
      q j - r • (M j • vecLaplacian dx q j) +
        s • (M j • gradFwd dx (laplacian dx (divBwd dx q)) j) := rfl

/-- Pointwise evaluation of `apFluxOp`. -/
@[simp] lemma apFluxOp_apply (M : (Fin d → ZMod N) → ℝ) (dx r s : ℝ)
    (q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) (j : Fin d → ZMod N) :
    apFluxOp M dx r s q j =
      q j - r • (M j • vecLaplacian dx q j) +
        s • (M j • gradFwd dx (laplacian dx (divBwd dx q)) j) := rfl

/-- Additivity of `apFluxOp` in the flux `q`. -/
lemma apFluxOp_add (M : (Fin d → ZMod N) → ℝ) (dx r s : ℝ)
    (q₁ q₂ : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    apFluxOp M dx r s (q₁ + q₂) = apFluxOp M dx r s q₁ + apFluxOp M dx r s q₂ := by
  ext j α
  have h1 : divBwd dx (q₁ + q₂) = divBwd dx q₁ + divBwd dx q₂ := funext (divBwd_add dx q₁ q₂)
  have h2 : laplacian dx (divBwd dx q₁ + divBwd dx q₂) =
      laplacian dx (divBwd dx q₁) + laplacian dx (divBwd dx q₂) :=
    funext (laplacian_add dx _ _)
  simp only [apFluxOp_apply, Pi.add_apply, vecLaplacian_add, h1, h2, gradFwd_add,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `apFluxOp` in the flux `q`. -/
lemma apFluxOp_smul (M : (Fin d → ZMod N) → ℝ) (dx r s c : ℝ)
    (q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    apFluxOp M dx r s (c • q) = c • apFluxOp M dx r s q := by
  ext j α
  have h1 : divBwd dx (c • q) = c • divBwd dx q := funext (divBwd_smul dx c q)
  have h2 : laplacian dx (c • divBwd dx q) = c • laplacian dx (divBwd dx q) :=
    funext (laplacian_smul dx c _)
  simp only [apFluxOp_apply, Pi.smul_apply, vecLaplacian_smul, h1, h2, gradFwd_smul,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The asymptotic flux operator `apFluxOp M dx r s` bundled as an `ℝ`-linear map. -/
@[expose] noncomputable def apFluxLinearMap (M : (Fin d → ZMod N) → ℝ) (dx r s : ℝ) :
    ((Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      ((Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) where
  toFun := apFluxOp M dx r s
  map_add' := apFluxOp_add M dx r s
  map_smul' c q := apFluxOp_smul M dx r s c q

@[simp] lemma apFluxLinearMap_apply (M : (Fin d → ZMod N) → ℝ) (dx r s : ℝ)
    (q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    apFluxLinearMap M dx r s q = apFluxOp M dx r s q := rfl

/-- Weighted summation-by-parts energy identity for `apFluxOp`:
$\langle \mathcal{M}^{-1} \mathbf{q}, (I - r \mathcal{M} \Delta_h +
s \mathcal{M} \nabla_h^+ \Delta_h \nabla_h^- \cdot) \mathbf{q} \rangle_\Delta =
\Delta x^d \sum_{\mathbf{j}} \frac{|\mathbf{q}_{\mathbf{j}}|^2}{\mathcal{M}_{\mathbf{j}}}
+ r \|\nabla_h^+ \mathbf{q}\|_{2,\Delta}^2
+ s \|\nabla_h^+ (\nabla_h^- \cdot \mathbf{q})\|_{2,\Delta}^2$. -/
theorem discreteVecInner_invM_apFluxOp [NeZero N] {M : (Fin d → ZMod N) → ℝ} {dx r s : ℝ}
    (hM : ∀ j : Fin d → ZMod N, M j ≠ 0)
    (q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecInner dx (fun j ↦ (1 / M j) • q j) (apFluxOp M dx r s q) =
      dx ^ d * ∑ j : Fin d → ZMod N, (1 / M j) * ‖q j‖ ^ 2 +
        r * discreteVecGradNormSq dx q + s * discreteGradNormSq dx (divBwd dx q) := by
  have hpt : ∀ j : Fin d → ZMod N,
      ⟪(1 / M j) • q j, apFluxOp M dx r s q j⟫ =
        (1 / M j) * ‖q j‖ ^ 2 - r * ⟪q j, vecLaplacian dx q j⟫ +
          s * ⟪q j, gradFwd dx (laplacian dx (divBwd dx q)) j⟫ := fun j ↦ by
    simp only [apFluxOp_apply, inner_add_right, inner_sub_right, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
    field_simp [hM j]
  rw [discreteVecInner_def]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : dx ^ d * (r * ∑ j : Fin d → ZMod N, ⟪q j, vecLaplacian dx q j⟫) =
      -r * discreteVecGradNormSq dx q := by
    have hsym : discreteVecInner dx q (vecLaplacian dx q) =
        discreteVecInner dx (vecLaplacian dx q) q := by
      simp only [discreteVecInner_def, real_inner_comm]
    have hlap := discreteVecInner_laplacian_self (N := N) dx q
    rw [← hsym, discreteVecInner_def] at hlap
    rw [show dx ^ d * (r * ∑ j : Fin d → ZMod N, ⟪q j, vecLaplacian dx q j⟫) =
        r * (dx ^ d * ∑ j : Fin d → ZMod N, ⟪q j, vecLaplacian dx q j⟫) by ring, hlap]; ring
  have h3 : dx ^ d * (s * ∑ j : Fin d → ZMod N,
        ⟪q j, gradFwd dx (laplacian dx (divBwd dx q)) j⟫) =
      s * discreteGradNormSq dx (divBwd dx q) := by
    have hsbp := discreteInner_divBwd_eq_neg_gradFwd (N := N) dx q (laplacian dx (divBwd dx q))
    have hcomm : discreteInner dx (divBwd dx q) (laplacian dx (divBwd dx q)) =
        discreteInner dx (laplacian dx (divBwd dx q)) (divBwd dx q) := by
      simp only [discreteInner_def, mul_comm]
    rw [hcomm, discreteInner_laplacian_self] at hsbp
    have hvec : discreteVecInner dx q (gradFwd dx (laplacian dx (divBwd dx q))) =
        discreteGradNormSq dx (divBwd dx q) := by linarith
    rw [discreteVecInner_def] at hvec
    rw [show dx ^ d * (s * ∑ j : Fin d → ZMod N,
          ⟪q j, gradFwd dx (laplacian dx (divBwd dx q)) j⟫) =
        s * (dx ^ d * ∑ j : Fin d → ZMod N,
          ⟪q j, gradFwd dx (laplacian dx (divBwd dx q)) j⟫) by ring, hvec]
  rw [mul_add, mul_sub, h2, h3]; ring

/-- Weighted $L^2_\Delta$ coercivity bound:
$\Delta x^d \sum_{\mathbf{j}} \frac{|\mathbf{q}_{\mathbf{j}}|^2}{\mathcal{M}_{\mathbf{j}}} \le
\Delta x^d \sum_{\mathbf{j}} \frac{|(A \mathbf{q})_{\mathbf{j}}|^2}{\mathcal{M}_{\mathbf{j}}}$. -/
theorem apFluxOp_weighted_l2_le [NeZero N] {M : (Fin d → ZMod N) → ℝ} {dx r s : ℝ}
    (hdx : 0 < dx) (hM : ∀ j : Fin d → ZMod N, 0 < M j) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    dx ^ d * ∑ j : Fin d → ZMod N, (1 / M j) * ‖q j‖ ^ 2 ≤
      dx ^ d * ∑ j : Fin d → ZMod N, (1 / M j) * ‖apFluxOp M dx r s q j‖ ^ 2 := by
  have hid :=
    discreteVecInner_invM_apFluxOp (dx := dx) (r := r) (s := s) (fun j ↦ (hM j).ne') q
  have hr_nn : 0 ≤ r * discreteVecGradNormSq dx q :=
    mul_nonneg hr (Finset.sum_nonneg fun β _ ↦ discreteGradNormSq_nonneg hdx.le _)
  have hs_nn : 0 ≤ s * discreteGradNormSq dx (divBwd dx q) :=
    mul_nonneg hs (discreteGradNormSq_nonneg hdx.le _)
  have hcoerc : dx ^ d * ∑ j : Fin d → ZMod N, (1 / M j) * ‖q j‖ ^ 2 ≤
      discreteVecInner dx (fun j ↦ (1 / M j) • q j) (apFluxOp M dx r s q) := by linarith
  have hcs : discreteVecInner dx (fun j ↦ (1 / M j) • q j) (apFluxOp M dx r s q) ≤
      (1 / 2 : ℝ) * (dx ^ d * ∑ j : Fin d → ZMod N, (1 / M j) * ‖q j‖ ^ 2) +
        (1 / 2 : ℝ) * (dx ^ d * ∑ j : Fin d → ZMod N,
          (1 / M j) * ‖apFluxOp M dx r s q j‖ ^ 2) := by
    rw [discreteVecInner_def]
    have hpt : ∀ j : Fin d → ZMod N,
        ⟪(1 / M j) • q j, apFluxOp M dx r s q j⟫ ≤
          (1 / 2 : ℝ) * ((1 / M j) * ‖q j‖ ^ 2) +
            (1 / 2 : ℝ) * ((1 / M j) * ‖apFluxOp M dx r s q j‖ ^ 2) := fun j ↦ by
      have ha : 0 < 1 / M j := one_div_pos.mpr (hM j)
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      have h2 := real_inner_le_norm (q j) (apFluxOp M dx r s q j)
      have h3 : ‖q j‖ * ‖apFluxOp M dx r s q j‖ ≤
          (1 / 2 : ℝ) * ‖q j‖ ^ 2 + (1 / 2 : ℝ) * ‖apFluxOp M dx r s q j‖ ^ 2 := by
        nlinarith [sq_nonneg (‖q j‖ - ‖apFluxOp M dx r s q j‖)]
      nlinarith [h2.trans h3]
    calc _ ≤ dx ^ d * ∑ j : Fin d → ZMod N,
            ((1 / 2 : ℝ) * ((1 / M j) * ‖q j‖ ^ 2) +
              (1 / 2 : ℝ) * ((1 / M j) * ‖apFluxOp M dx r s q j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (pow_nonneg hdx.le d)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  linarith

/-- Kernel triviality and injectivity of `apFluxOp M dx r s` for `dx > 0`, `M > 0`, `r, s ≥ 0`. -/
theorem apFluxOp_injective [NeZero N] {M : (Fin d → ZMod N) → ℝ} {dx r s : ℝ}
    (hdx : 0 < dx) (hM : ∀ j : Fin d → ZMod N, 0 < M j) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Function.Injective (apFluxOp M dx r s) := by
  intro q₁ q₂ heq
  have hdiff : apFluxOp M dx r s (q₁ - q₂) = 0 := by
    have h := (apFluxLinearMap M dx r s).map_sub q₁ q₂
    simpa [apFluxLinearMap_apply, heq] using h
  have hbound := apFluxOp_weighted_l2_le hdx hM hr hs (q₁ - q₂)
  rw [hdiff] at hbound
  simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    Finset.sum_const_zero] at hbound
  have hsum_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin d → ZMod N)),
      0 ≤ (1 / M j) * ‖(q₁ - q₂) j‖ ^ 2 := fun j _ ↦
    mul_nonneg (one_div_pos.mpr (hM j)).le (sq_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).mp
    (le_antisymm (nonpos_of_mul_nonpos_right hbound (pow_pos hdx d))
      (Finset.sum_nonneg hsum_nonneg))
  ext j α
  rcases mul_eq_zero.mp (hzero j (Finset.mem_univ j)) with hinv | hnorm
  · exact absurd hinv (one_div_ne_zero (hM j).ne')
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α)
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))

/-- Bijectivity of `apFluxLinearMap M dx r s` on the finite-dimensional periodic grid space. -/
theorem apFluxLinearMap_bijective [NeZero N] {M : (Fin d → ZMod N) → ℝ} {dx r s : ℝ}
    (hdx : 0 < dx) (hM : ∀ j : Fin d → ZMod N, 0 < M j) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Function.Bijective (apFluxLinearMap M dx r s) :=
  ⟨apFluxOp_injective hdx hM hr hs,
    LinearMap.injective_iff_surjective.mp (apFluxOp_injective hdx hM hr hs)⟩

/-- Invertible linear equivalence representing
$(I - r \mathcal{M} \Delta_h + s \mathcal{M} \nabla_h^+ \Delta_h \nabla_h^- \cdot)$
on the periodic vector grid space. -/
@[expose] noncomputable def apFluxEquiv [NeZero N] (M : (Fin d → ZMod N) → ℝ) (dx r s : ℝ)
    (hdx : 0 < dx) (hM : ∀ j : Fin d → ZMod N, 0 < M j) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ((Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      ((Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :=
  LinearEquiv.ofBijective (apFluxLinearMap M dx r s) (apFluxLinearMap_bijective hdx hM hr hs)

@[simp] lemma apFluxEquiv_apply [NeZero N] (M : (Fin d → ZMod N) → ℝ) (dx r s : ℝ)
    (hdx : 0 < dx) (hM : ∀ j : Fin d → ZMod N, 0 < M j) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    apFluxEquiv M dx r s hdx hM hr hs q = apFluxOp M dx r s q := rfl

/-- Pointwise stability bound for the inverse asymptotic flux operator `(apFluxEquiv ...).symm`. -/
theorem apFluxEquiv_symm_norm_le [NeZero N] {M : (Fin d → ZMod N) → ℝ}
    {dx r s M_low M_high B : ℝ}
    (hdx : 0 < dx) (hM_low : 0 < M_low) (hM : ∀ j, M_low ≤ M j) (hM_hi : ∀ j, M j ≤ M_high)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hB : 0 ≤ B)
    {f : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)} (hf : ∀ j, ‖f j‖ ≤ B)
    (j : Fin d → ZMod N) :
    ‖(apFluxEquiv M dx r s hdx (fun k ↦ lt_of_lt_of_le hM_low (hM k)) hr hs).symm f j‖ ≤
      Real.sqrt ((M_high / M_low) * (N : ℝ) ^ d) * B := by
  have hMpos : ∀ k, 0 < M k := fun k ↦ lt_of_lt_of_le hM_low (hM k)
  have hM_high_pos : 0 < M_high := lt_of_lt_of_le (hMpos j) (hM_hi j)
  let q := (apFluxEquiv M dx r s hdx hMpos hr hs).symm f
  have hAq : apFluxOp M dx r s q = f := by
    rw [← apFluxEquiv_apply M dx r s hdx hMpos hr hs q]
    exact (apFluxEquiv M dx r s hdx hMpos hr hs).apply_symm_apply f
  have hl2 := apFluxOp_weighted_l2_le hdx hMpos hr hs q; rw [hAq] at hl2
  have hsum_le : ∑ k : Fin d → ZMod N, (1 / M k) * ‖q k‖ ^ 2 ≤
      ∑ k : Fin d → ZMod N, (1 / M k) * ‖f k‖ ^ 2 := le_of_mul_le_mul_left hl2 (pow_pos hdx d)
  have hlhs : (1 / M_high) * ‖q j‖ ^ 2 ≤ ∑ k : Fin d → ZMod N, (1 / M k) * ‖q k‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (hMpos j) (hM_hi j))
      (sq_nonneg _)).trans (Finset.single_le_sum (f := fun k ↦ (1 / M k) * ‖q k‖ ^ 2)
        (fun k _ ↦ mul_nonneg (one_div_pos.mpr (hMpos k)).le (sq_nonneg _)) (Finset.mem_univ j))
  have hrhs : ∑ k : Fin d → ZMod N, (1 / M k) * ‖f k‖ ^ 2 ≤
      ((N : ℝ) ^ d / M_low) * B ^ 2 := by
    calc _ ≤ ∑ _k : Fin d → ZMod N, (1 / M_low) * B ^ 2 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul (one_div_le_one_div_of_le hM_low (hM k))
            ((sq_le_sq₀ (norm_nonneg _) hB).mpr (hf k)) (sq_nonneg _) (one_div_pos.mpr hM_low).le
      _ = ((N : ℝ) ^ d / M_low) * B ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            ZMod.card, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]; ring
  have hsq : ‖q j‖ ^ 2 ≤ ((M_high / M_low) * (N : ℝ) ^ d) * B ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hlhs.trans (hsum_le.trans hrhs)) hM_high_pos.le
    rw [show M_high * ((1 / M_high) * ‖q j‖ ^ 2) = ‖q j‖ ^ 2 by
      field_simp [hM_high_pos.ne']] at hmul
    exact hmul.trans_eq (by ring)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB), mul_pow,
    Real.sq_sqrt (by positivity)]
  exact hsq

/-- First line of Eq. (3.19) (`main.tex:1027-1028`):
$\mathbf{q}^{*,n} = (I - r \mathcal{M}^{n,(0)} \Delta_h +
s \mathcal{M}^{n,(0)} \nabla_h^+ \Delta_h \nabla_h^- \cdot)^{-1}
\{-\mathcal{M}^{n,(0)} \nabla_h^+(\Pi^{n,(0)} - \gamma \nabla_h^- \cdot \mathbf{p}^{n,(0)})\}
+ \mathcal{O}(\epsilon)$. -/
theorem limit_flux_inverse_consistency {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N}
    {C eps0 L_M L_P M_low : ℝ}
    (heps0_le : eps0 ≤ 1) (hLM : 0 ≤ L_M) (hLP : 0 ≤ L_P) (hM_low : 0 < M_low)
    (hM_lip : ∀ a b : ℝ, |P.M a - P.M b| ≤ L_M * |a - b|)
    (hP_lip : ∀ a b : ℝ, |P.pressure a - P.pressure b| ≤ L_P * |a - b|)
    (hM0 : ∀ j : Fin d → ZMod N, M_low ≤ P.M (Un0.u j))
    (hMeps : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      M_low ≤ P.M ((Un eps).u j))
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    let _ := S.neZeroN
    let hM0_pos : ∀ j, 0 < P.M (Un0.u j) := fun j ↦ lt_of_lt_of_le hM_low (hM0 j)
    let rhs : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d) := fun k ↦
      -P.M (Un0.u k) • gradFwd S.dx (fun m ↦ P.pressure (Un0.u m) -
        S.gamma * divBwd S.dx Un0.p m) k
    ∃ C_inv : ℝ, 0 ≤ C_inv ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖(Ustar eps).q j -
          (apFluxEquiv (fun k ↦ P.M (Un0.u k)) S.dx S.r S.s S.dx_pos hM0_pos
            S.r_pos.le S.s_pos.le).symm rhs j‖ ≤ C_inv * eps := by
  let _ := S.neZeroN
  have hM0_pos : ∀ j, 0 < P.M (Un0.u j) := fun j ↦ lt_of_lt_of_le hM_low (hM0 j)
  let M_high := discreteLinftyNorm (fun k ↦ P.M (Un0.u k))
  have hM_hi : ∀ k, P.M (Un0.u k) ≤ M_high := fun k ↦
    (le_abs_self _).trans (abs_le_discreteLinftyNorm (fun m ↦ P.M (Un0.u m)) k)
  have hM_high_nn : 0 ≤ M_high := discreteLinftyNorm_nonneg _
  obtain ⟨C3, hC3_nn, hq3⟩ :=
    limit_scheme_q_elim_w heps0_le hLM hLP hM_low hM_lip hP_lip hM0 hMeps hStep hUn hUstar hUnext
  let rhs : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d) := fun k ↦
    -P.M (Un0.u k) • gradFwd S.dx (fun m ↦ P.pressure (Un0.u m) -
      S.gamma * divBwd S.dx Un0.p m) k
  let e := apFluxEquiv (fun k ↦ P.M (Un0.u k)) S.dx S.r S.s S.dx_pos hM0_pos
    S.r_pos.le S.s_pos.le
  let C_inv := Real.sqrt ((M_high / M_low) * (N : ℝ) ^ d) * (M_high * C3)
  refine ⟨C_inv, by positivity, fun {eps} hpos hle j ↦ ?_⟩
  let res : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d) := fun k ↦
    apFluxOp (fun m ↦ P.M (Un0.u m)) S.dx S.r S.s (Ustar eps).q k - rhs k
  have hres_bdd : ∀ k, ‖res k‖ ≤ (M_high * C3) * eps := fun k ↦ by
    have hrew : res k = P.M (Un0.u k) •
        ((1 / P.M (Un0.u k)) • (Ustar eps).q k -
          (-gradFwd S.dx (fun m ↦ P.pressure (Un0.u m) -
              S.gamma * divBwd S.dx Un0.p m +
              S.s * laplacian S.dx (divBwd S.dx (Ustar eps).q) m) k +
            S.r • vecLaplacian S.dx (Ustar eps).q k)) := by
      ext α
      simp only [res, rhs, apFluxOp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul, gradFwd_apply, diffFwd_apply]
      field_simp [(hM0_pos k).ne']; ring
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (hM0_pos k)]
    exact (mul_le_mul (hM_hi k) (hq3 hpos hle k) (norm_nonneg _) hM_high_nn).trans_eq (by ring)
  have hsymm_eq : (Ustar eps).q - e.symm rhs = e.symm res := by
    apply e.injective; rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
    ext k α; simp only [e, apFluxEquiv_apply, res, Pi.sub_apply]
  change ‖((Ustar eps).q - e.symm rhs) j‖ ≤ C_inv * eps
  rw [hsymm_eq]
  exact (apFluxEquiv_symm_norm_le S.dx_pos hM_low hM0 hM_hi S.r_pos.le S.s_pos.le
    (by positivity) hres_bdd j).trans_eq (by simp only [C_inv]; ring)

/-- Exact leading-order flux identity as $\epsilon \to 0$:
$\mathbf{q}^{*,(0)} = (I - r \mathcal{M}^{n,(0)} \Delta_h +
s \mathcal{M}^{n,(0)} \nabla_h^+ \Delta_h \nabla_h^- \cdot)^{-1}
\{-\mathcal{M}^{n,(0)} \nabla_h^+(\Pi^{n,(0)} - \gamma \nabla_h^- \cdot \mathbf{p}^{n,(0)})\}$. -/
theorem limit_flux_inverse_leading {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N}
    {C eps0 L_M L_P M_low : ℝ}
    (heps0_le : eps0 ≤ 1) (hLM : 0 ≤ L_M) (hLP : 0 ≤ L_P) (hM_low : 0 < M_low)
    (hM_lip : ∀ a b : ℝ, |P.M a - P.M b| ≤ L_M * |a - b|)
    (hP_lip : ∀ a b : ℝ, |P.pressure a - P.pressure b| ≤ L_P * |a - b|)
    (hM0 : ∀ j : Fin d → ZMod N, M_low ≤ P.M (Un0.u j))
    (hMeps : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      M_low ≤ P.M ((Un eps).u j))
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) (j : Fin d → ZMod N) :
    let _ := S.neZeroN
    let hM0_pos : ∀ k, 0 < P.M (Un0.u k) := fun k ↦ lt_of_lt_of_le hM_low (hM0 k)
    let rhs : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d) := fun k ↦
      -P.M (Un0.u k) • gradFwd S.dx (fun m ↦ P.pressure (Un0.u m) -
        S.gamma * divBwd S.dx Un0.p m) k
    Ustar0.q j =
      (apFluxEquiv (fun k ↦ P.M (Un0.u k)) S.dx S.r S.s S.dx_pos hM0_pos
        S.r_pos.le S.s_pos.le).symm rhs j := by
  let _ := S.neZeroN
  have hM0_pos : ∀ k, 0 < P.M (Un0.u k) := fun k ↦ lt_of_lt_of_le hM_low (hM0 k)
  let rhs : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d) := fun k ↦
    -P.M (Un0.u k) • gradFwd S.dx (fun m ↦ P.pressure (Un0.u m) -
      S.gamma * divBwd S.dx Un0.p m) k
  let e := apFluxEquiv (fun k ↦ P.M (Un0.u k)) S.dx S.r S.s S.dx_pos hM0_pos
    S.r_pos.le S.s_pos.le
  obtain ⟨C_inv, hC_inv_nn, hinv⟩ := limit_flux_inverse_consistency heps0_le hLM hLP hM_low
    hM_lip hP_lip hM0 hMeps hStep hUn hUstar hUnext
  have hnorm0 : ‖Ustar0.q j - e.symm rhs j‖ = 0 := by
    refine eq_zero_of_norm_le_mul_eps (C + C_inv) eps0 (add_nonneg hUstar.C_nonneg hC_inv_nn)
      hUstar.eps0_pos fun {eps} hpos hle ↦ ?_
    rw [show Ustar0.q j - e.symm rhs j =
        (Ustar0.q j - (Ustar eps).q j) + ((Ustar eps).q j - e.symm rhs j) by abel]
    have h1 : ‖Ustar0.q j - (Ustar eps).q j‖ ≤ C * eps := by
      rw [norm_sub_rev]; exact hUstar.q_bound hpos hle j
    exact (norm_add_le _ _).trans (by linarith [hinv hpos hle j])
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Second line of Eq. (3.19) (`main.tex:1023-1031`): assuming $\Delta_h \mathbf{q}^{*,n}$
and $\nabla_h^+ \Delta_h (\nabla_h^- \cdot \mathbf{q}^{*,n})$ remain bounded by `K_der`,
$\mathbf{q}^{*,n}_{\mathbf{j}} = -\mathcal{M}^{n,(0)}_{\mathbf{j}} \nabla_h^+(\Pi^{n,(0)} -
\gamma \nabla_h^- \cdot \mathbf{p}^{n,(0)})_{\mathbf{j}} +
\mathcal{O}(\Delta x) + \mathcal{O}(\epsilon)$, with explicit $\Delta x$-coefficient
`(S.cq + S.cw) * M_high * K_der`. -/
theorem limit_flux_consistency_O_dx_eps {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N}
    {C eps0 L_M L_P M_low M_high K_der : ℝ}
    (heps0_le : eps0 ≤ 1) (hLM : 0 ≤ L_M) (hLP : 0 ≤ L_P) (hM_low : 0 < M_low)
    (hM_lip : ∀ a b : ℝ, |P.M a - P.M b| ≤ L_M * |a - b|)
    (hP_lip : ∀ a b : ℝ, |P.pressure a - P.pressure b| ≤ L_P * |a - b|)
    (hM0 : ∀ j : Fin d → ZMod N, M_low ≤ P.M (Un0.u j))
    (hM_hi : ∀ j : Fin d → ZMod N, P.M (Un0.u j) ≤ M_high)
    (hMeps : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      M_low ≤ P.M ((Un eps).u j))
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0)
    (hLap_q : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖vecLaplacian S.dx (Ustar eps).q j‖ ≤ K_der)
    (hGradLapDiv_q : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖gradFwd S.dx (laplacian S.dx (divBwd S.dx (Ustar eps).q)) j‖ ≤ K_der) :
    ∃ C_eps : ℝ, 0 ≤ C_eps ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖(Ustar eps).q j -
          (-P.M (Un0.u j) • gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) -
              S.gamma * divBwd S.dx Un0.p k) j)‖ ≤
        ((S.cq + S.cw) * M_high * K_der) * S.dx + C_eps * eps := by
  let _ := S.neZeroN
  have hM_high_nn : 0 ≤ M_high :=
    le_trans (lt_of_lt_of_le hM_low (hM0 (fun _ ↦ 0))).le (hM_hi (fun _ ↦ 0))
  obtain ⟨C3, hC3_nn, hq3⟩ :=
    limit_scheme_q_elim_w heps0_le hLM hLP hM_low hM_lip hP_lip hM0 hMeps hStep hUn hUstar hUnext
  refine ⟨M_high * C3, mul_nonneg hM_high_nn hC3_nn, fun {eps} hpos hle j ↦ ?_⟩
  have hM0j : 0 < P.M (Un0.u j) := lt_of_lt_of_le hM_low (hM0 j)
  let res_j := P.M (Un0.u j) •
    ((1 / P.M (Un0.u j)) • (Ustar eps).q j -
      (-gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - S.gamma * divBwd S.dx Un0.p k +
          S.s * laplacian S.dx (divBwd S.dx (Ustar eps).q) k) j +
        S.r • vecLaplacian S.dx (Ustar eps).q j))
  rw [show (Ustar eps).q j -
        (-P.M (Un0.u j) • gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) -
            S.gamma * divBwd S.dx Un0.p k) j) =
      res_j + (S.r * P.M (Un0.u j)) • vecLaplacian S.dx (Ustar eps).q j -
        (S.s * P.M (Un0.u j)) • gradFwd S.dx (laplacian S.dx (divBwd S.dx (Ustar eps).q)) j by
    ext α; simp only [res_j, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, gradFwd_apply, diffFwd_apply]; field_simp [hM0j.ne']; ring]
  have hres : ‖res_j‖ ≤ (M_high * C3) * eps := by
    simp only [res_j, norm_smul, Real.norm_eq_abs, abs_of_pos hM0j]
    exact (mul_le_mul (hM_hi j) (hq3 hpos hle j) (norm_nonneg _) hM_high_nn).trans_eq (by ring)
  have hterm_r : ‖(S.r * P.M (Un0.u j)) • vecLaplacian S.dx (Ustar eps).q j‖ ≤
      (S.cq * M_high * K_der) * S.dx := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos S.r_pos hM0j), SchemeParams.r_def]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hM_hi j) (mul_pos S.cq_pos S.dx_pos).le)
      (hLap_q hpos hle j) (norm_nonneg _)
      (mul_nonneg (mul_pos S.cq_pos S.dx_pos).le hM_high_nn)).trans_eq (by ring)
  have hterm_s : ‖(S.s * P.M (Un0.u j)) •
      gradFwd S.dx (laplacian S.dx (divBwd S.dx (Ustar eps).q)) j‖ ≤
      (S.cw * M_high * K_der) * S.dx := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos S.s_pos hM0j), SchemeParams.s_def]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hM_hi j) (mul_pos S.cw_pos S.dx_pos).le)
      (hGradLapDiv_q hpos hle j) (norm_nonneg _)
      (mul_nonneg (mul_pos S.cw_pos S.dx_pos).le hM_high_nn)).trans_eq (by ring)
  have ht1 := norm_sub_le (res_j + (S.r * P.M (Un0.u j)) • vecLaplacian S.dx (Ustar eps).q j)
    ((S.s * P.M (Un0.u j)) • gradFwd S.dx (laplacian S.dx (divBwd S.dx (Ustar eps).q)) j)
  have ht2 := norm_add_le res_j ((S.r * P.M (Un0.u j)) • vecLaplacian S.dx (Ustar eps).q j)
  linarith

end FluxOperator

end Papers.arxiv_2609_05939
