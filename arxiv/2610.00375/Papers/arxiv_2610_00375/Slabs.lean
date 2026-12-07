module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Optimal discrepancy for
   triangles", arXiv:2610.00375, https://arxiv.org/abs/2610.00375. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00375.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fisher Cost of Intersecting Slabs

This module formalizes Section 2 of Gleb Smirnov, *Optimal discrepancy for
triangles* (`arXiv:2610.00375`, `arXiv:2610.00375v2`), proved under standard Lean axioms:

1. **Quadratic partitions of unity and product additivity** (`IsQuadraticPartitionOfUnity`,
   `IsQuadraticPartitionOfUnity.prod`, `IsQuadraticPartitionOfUnity.tsum_norm_gradient_prod_sq`,
   `IsQuadraticPartitionOfUnity.finProd`,
   `IsQuadraticPartitionOfUnity.tsum_norm_gradient_finProd_sq`): locally finite smooth families
   `A_a` with `∑_a A_a² = 1`, binary and finite-product closure, and pointwise additivity of summed
   squared gradient norms.
2. **One-dimensional translation-invariant partition and slab partitions** (`slabBumpZero`,
   `slabBump`, `slabEta`, `slabDerivEnergy`, `slabLocalizeConst`, `slabFactor`, `slabProd`,
   `slabCell`): smooth bump partition `η_k` on `[3k/4 - 1/2, 3k/4 + 1/2]`, `3/4`-periodic
   derivative-squared profile `D(t) = ∑_k |η̇_k(t)|²` vanishing on `(-1/4, 1/4)` with finite
   positive supremum `C₀ = slabLocalizeConst`, and multidimensional slab product partitions `P_α`.
3. **IMS localization for slab bodies** (`slab_ims_localization_integral`,
   `slab_ims_localization`): smooth compactly supported test function `ψ` supported in a bounded
   slab intersection `K` with `∫ ψ² = 1` and gradient energy bounded via `C₀` and slab-tail mass.
4. **Gaussian Fisher cost of intersecting slabs** (`gaussianSqrtDensity`, `slabFisherConst`,
   `exists_smooth_compactSupport_slabBody_le`, `prop_slabs`): specialization to the square-root
   standard Gaussian density `ϕ(z) = (2π)^{-n/4} e^{-‖z‖²/4}` yielding energy `n/4 + C ∑ r_j⁻²
   e^{-r_j²/32}`.

## Main declarations

* `Papers.arxiv_2610_00375.IsQuadraticPartitionOfUnity`
* `Papers.arxiv_2610_00375.IsQuadraticPartitionOfUnity.prod`
* `Papers.arxiv_2610_00375.IsQuadraticPartitionOfUnity.tsum_norm_gradient_prod_sq`
* `Papers.arxiv_2610_00375.slabEta`, `Papers.arxiv_2610_00375.slabDerivEnergy`,
  `Papers.arxiv_2610_00375.slabLocalizeConst`
* `Papers.arxiv_2610_00375.slab_ims_localization_integral`,
  `Papers.arxiv_2610_00375.slab_ims_localization`
* `Papers.arxiv_2610_00375.slabFisherConst`,
  `Papers.arxiv_2610_00375.exists_smooth_compactSupport_slabBody_le`,
  `Papers.arxiv_2610_00375.prop_slabs`

## Source correspondence

Corresponds to Section 2 (`main.tex`, lines 169–385,
`arXiv:2610.00375v2`):
* Proposition 2.1 (, , `main.tex:181-199, 364-384`):
  `exists_smooth_compactSupport_slabBody_le`, `prop_slabs`.
* 1D quadratic partition `η_k` and `D(t)` (`main.tex:204-220, 267-274, 343-346`):
  `slabBumpZero`, `slabBump`, `slabEta`, `slabDerivEnergy`, `slabLocalizeConst`.
* Lemma 2.2 (, `main.tex:221-255`):
  `IsQuadraticPartitionOfUnity.prod`, `IsQuadraticPartitionOfUnity.tsum_norm_gradient_prod_sq`,
  `IsQuadraticPartitionOfUnity.finProd`,
  `IsQuadraticPartitionOfUnity.tsum_norm_gradient_finProd_sq`.
* Slab partitions and  (`main.tex:257-286`):
  `slabFactor`, `slabProd`, `slabCell`, `tsum_norm_gradient_slabProd_sq`.
* Lemma 2.3 (, `main.tex:288-362`):
  `slab_ims_localization_integral`, `slab_ims_localization`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff RealInnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2610_00375

noncomputable section

/-! ### 1. Quadratic Partitions of Unity and Product Energy Additivity (`main.tex:221-255`) -/

/-- A *quadratic partition of unity* on `ℝⁿ` is a locally finite family `A` of smooth functions
satisfying `∑' a, (A a z)² = 1` at every point `z`. -/
def IsQuadraticPartitionOfUnity {ι : Type*} {n : ℕ}
    (A : ι → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyFinite (fun a ↦ Function.support (A a)) ∧
    (∀ a, ContDiff ℝ ∞ (A a)) ∧ ∀ z, ∑' a, (A a z) ^ 2 = 1

lemma isQuadraticPartitionOfUnity_def {ι : Type*} {n : ℕ}
    (A : ι → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsQuadraticPartitionOfUnity A = (LocallyFinite (fun a ↦ Function.support (A a)) ∧
      (∀ a, ContDiff ℝ ∞ (A a)) ∧ ∀ z, ∑' a, (A a z) ^ 2 = 1) := by rfl

@[simp]
lemma isQuadraticPartitionOfUnity_iff {ι : Type*} {n : ℕ}
    {A : ι → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsQuadraticPartitionOfUnity A ↔ LocallyFinite (fun a ↦ Function.support (A a)) ∧
      (∀ a, ContDiff ℝ ∞ (A a)) ∧ ∀ z, ∑' a, (A a z) ^ 2 = 1 := by rfl

private lemma hasGradientAt_mul_real {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' z : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f f' z)
    (hg : HasGradientAt g g' z) :
    HasGradientAt (fun w ↦ f w * g w) (g z • f' + f z • g') z := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  refine (hf.mul hg).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring

private lemma gradient_mul_real {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    gradient (fun w ↦ f w * g w) z = g z • gradient f z + f z • gradient g z :=
  (hasGradientAt_mul_real hf.hasGradientAt hg.hasGradientAt).gradient

private lemma hasGradientAt_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {f' : ι → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) z) :
    HasGradientAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, f' i) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (HasFDerivAt.fun_sum fun i hi ↦ hasGradientAt_iff_hasFDerivAt.mp (hf i hi)).congr_fderiv
    (by ext v; simp [map_sum])

private lemma local_finset_of_isQuadraticPartitionOfUnity {ι : Type*} {n : ℕ}
    {A : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hA : IsQuadraticPartitionOfUnity A)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ (FA : Finset ι) (U : Set (EuclideanSpace ℝ (Fin n))), U ∈ nhds z ∧
      (∀ a, a ∉ FA → ∀ w ∈ U, A a w = 0) ∧ (∀ a, a ∉ FA → gradient (A a) z = 0) ∧
      (∑ a ∈ FA, (A a z) ^ 2 = 1) ∧ (∑ a ∈ FA, A a z • gradient (A a) z = 0) ∧
      (∑' a, ‖gradient (A a) z‖ ^ 2 = ∑ a ∈ FA, ‖gradient (A a) z‖ ^ 2) := by
  rcases hA with ⟨hlf, hsmooth, hsum⟩
  rcases hlf z with ⟨U, hU, hfin⟩
  let FA := hfin.toFinset
  have hzero : ∀ a, a ∉ FA → ∀ w ∈ U, A a w = 0 := fun a ha w hwU ↦ by
    by_contra hne; exact ha (hfin.mem_toFinset.mpr ⟨w, Function.mem_support.mpr hne, hwU⟩)
  have hgrad_zero : ∀ a, a ∉ FA → gradient (A a) z = 0 := fun a ha ↦ by
    have hev : A a =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := eventually_of_mem hU (hzero a ha)
    rw [hev.gradient_eq, gradient_fun_const]
  have hsum_on_U : ∀ w ∈ U, ∑ a ∈ FA, (A a w) ^ 2 = 1 := fun w hwU ↦ by
    rw [← hsum w]; symm; exact tsum_eq_sum fun a ha ↦ by rw [hzero a ha w hwU, sq, zero_mul]
  have hgrad_sum : HasGradientAt (fun w ↦ ∑ a ∈ FA, (A a w) ^ 2)
      (∑ a ∈ FA, (2 : ℝ) • (A a z • gradient (A a) z)) z := by
    refine (hasGradientAt_finset_sum FA fun a _ ↦ ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ Finset.sum_congr rfl fun a _ ↦ sq (A a w))
    have hd := ((hsmooth a).differentiable (by simp) z).hasGradientAt
    simpa [← two_smul ℝ (A a z • gradient (A a) z)] using hasGradientAt_mul_real hd hd
  have hev_const : (fun w ↦ ∑ a ∈ FA, (A a w) ^ 2) =ᶠ[nhds z] fun _ ↦ (1 : ℝ) :=
    eventually_of_mem hU hsum_on_U
  have hgrad_eq_zero : ∑ a ∈ FA, (2 : ℝ) • (A a z • gradient (A a) z) = 0 := by
    have h1 := hgrad_sum.gradient
    rwa [hev_const.gradient_eq, gradient_fun_const, eq_comm] at h1
  rw [← Finset.smul_sum] at hgrad_eq_zero
  exact ⟨FA, U, hU, hzero, hgrad_zero, hsum_on_U z (mem_of_mem_nhds hU),
    (smul_eq_zero.mp hgrad_eq_zero).resolve_left two_ne_zero,
    tsum_eq_sum fun a ha ↦ by rw [hgrad_zero a ha, norm_zero, sq, zero_mul]⟩

/-- The pointwise product `(a, b) ↦ A a * B b` of two quadratic partitions of unity on `ℝⁿ` is
again a quadratic partition of unity. -/
theorem IsQuadraticPartitionOfUnity.prod {α β : Type*} {n : ℕ}
    {A : α → EuclideanSpace ℝ (Fin n) → ℝ} {B : β → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : IsQuadraticPartitionOfUnity A) (hB : IsQuadraticPartitionOfUnity B) :
    IsQuadraticPartitionOfUnity (fun p : α × β ↦ fun z ↦ A p.1 z * B p.2 z) := by
  refine ⟨fun z ↦ ?_, fun p ↦ (hA.2.1 p.1).mul (hB.2.1 p.2), fun z ↦ ?_⟩
  · obtain ⟨FA, UA, hUA, hA0, _, _, _, _⟩ := local_finset_of_isQuadraticPartitionOfUnity hA z
    obtain ⟨FB, UB, hUB, hB0, _, _, _, _⟩ := local_finset_of_isQuadraticPartitionOfUnity hB z
    refine ⟨UA ∩ UB, Filter.inter_mem hUA hUB, (FA ×ˢ FB).finite_toSet.subset fun p hp ↦ ?_⟩
    rcases hp with ⟨w, hw_supp, hwA, hwB⟩
    rw [Function.mem_support] at hw_supp; dsimp only at hw_supp
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨by by_contra ha; exact hw_supp (by rw [hA0 p.1 ha w hwA, zero_mul]),
       by by_contra hb; exact hw_supp (by rw [hB0 p.2 hb w hwB, mul_zero])⟩)
  · obtain ⟨FA, UA, hUA, hA0, _, hAsum, _, _⟩ := local_finset_of_isQuadraticPartitionOfUnity hA z
    obtain ⟨FB, UB, hUB, hB0, _, hBsum, _, _⟩ := local_finset_of_isQuadraticPartitionOfUnity hB z
    rw [tsum_eq_sum (s := FA ×ˢ FB)]
    · simp_rw [mul_pow, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, hAsum, hBsum,
        one_mul]
    · intro p hp; dsimp only; rw [Finset.mem_product, not_and_or] at hp
      rcases hp with ha | hb
      · rw [hA0 p.1 ha z (mem_of_mem_nhds hUA), zero_mul, zero_pow two_ne_zero]
      · rw [hB0 p.2 hb z (mem_of_mem_nhds hUB), mul_zero, zero_pow two_ne_zero]

/-- Pointwise gradient-energy additivity for the product of two quadratic partitions of unity on
`ℝⁿ`. -/
theorem IsQuadraticPartitionOfUnity.tsum_norm_gradient_prod_sq {α β : Type*} {n : ℕ}
    {A : α → EuclideanSpace ℝ (Fin n) → ℝ} {B : β → EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : IsQuadraticPartitionOfUnity A) (hB : IsQuadraticPartitionOfUnity B)
    (z : EuclideanSpace ℝ (Fin n)) :
    (∑' p : α × β, ‖gradient (fun w ↦ A p.1 w * B p.2 w) z‖ ^ 2) =
      (∑' a : α, ‖gradient (A a) z‖ ^ 2) + ∑' b : β, ‖gradient (B b) z‖ ^ 2 := by
  obtain ⟨FA, UA, hUA, hA0, _, hAsum, _, hAgrad⟩ :=
    local_finset_of_isQuadraticPartitionOfUnity hA z
  obtain ⟨FB, UB, hUB, hB0, _, hBsum, hBorth, hBgrad⟩ :=
    local_finset_of_isQuadraticPartitionOfUnity hB z
  rw [tsum_eq_sum (s := FA ×ˢ FB)]
  · have hterm : ∀ p : α × β, ‖gradient (fun w ↦ A p.1 w * B p.2 w) z‖ ^ 2 =
        (B p.2 z) ^ 2 * ‖gradient (A p.1) z‖ ^ 2 + (A p.1 z) ^ 2 * ‖gradient (B p.2) z‖ ^ 2 +
          2 * ⟪A p.1 z • gradient (A p.1) z, B p.2 z • gradient (B p.2) z⟫ := fun p ↦ by
      rw [gradient_mul_real ((hA.2.1 p.1).differentiable (by simp) z)
          ((hB.2.1 p.2).differentiable (by simp) z),
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ p ∈ FA ×ˢ FB, (B p.2 z) ^ 2 * ‖gradient (A p.1) z‖ ^ 2 =
        ∑' a : α, ‖gradient (A a) z‖ ^ 2 := by
      rw [Finset.sum_product]; simp_rw [← Finset.sum_mul, hBsum, one_mul]; exact hAgrad.symm
    have h2 : ∑ p ∈ FA ×ˢ FB, (A p.1 z) ^ 2 * ‖gradient (B p.2) z‖ ^ 2 =
        ∑' b : β, ‖gradient (B b) z‖ ^ 2 := by
      rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hAsum, one_mul]
      exact hBgrad.symm
    have h3 : ∑ p ∈ FA ×ˢ FB,
        2 * ⟪A p.1 z • gradient (A p.1) z, B p.2 z • gradient (B p.2) z⟫ = 0 := by
      rw [← Finset.mul_sum, Finset.sum_product]
      simp_rw [← inner_sum, hBorth, inner_zero_right, Finset.sum_const_zero, mul_zero]
    rw [h1, h2, h3, add_zero]
  · intro p hp; rw [Finset.mem_product, not_and_or] at hp
    have hev : (fun w ↦ A p.1 w * B p.2 w) =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Filter.inter_mem hUA hUB] with w hw
      rcases hp with ha | hb
      · rw [hA0 p.1 ha w hw.1, zero_mul]
      · rw [hB0 p.2 hb w hw.2, mul_zero]
    rw [hev.gradient_eq, gradient_fun_const, norm_zero, zero_pow two_ne_zero]

private lemma isQuadraticPartitionOfUnity_reindex {ι κ : Type*} {n : ℕ}
    {A : ι → EuclideanSpace ℝ (Fin n) → ℝ} (e : κ ≃ ι) (hA : IsQuadraticPartitionOfUnity A) :
    IsQuadraticPartitionOfUnity (fun k ↦ A (e k)) :=
  ⟨hA.1.comp_injective e.injective, fun k ↦ hA.2.1 (e k),
    fun z ↦ (e.tsum_eq fun i ↦ (A i z) ^ 2).trans (hA.2.2 z)⟩

/-- Finite-product closure for quadratic partitions of unity indexed over `Fin M`. -/
theorem IsQuadraticPartitionOfUnity.finProd {M : ℕ} {ι : Fin M → Type*} {n : ℕ}
    {Q : ∀ j : Fin M, ι j → EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ : ∀ j, IsQuadraticPartitionOfUnity (Q j)) :
    IsQuadraticPartitionOfUnity (fun (α : ∀ j, ι j) z ↦ ∏ j : Fin M, Q j (α j) z) := by
  induction M with
  | zero =>
    exact ⟨locallyFinite_of_finite _, fun _ ↦ by simpa using contDiff_const,
      fun z ↦ by rw [tsum_fintype]; simp⟩
  | succ M ih =>
    let e : (∀ j : Fin (M + 1), ι j) ≃ ι 0 × (∀ j : Fin M, ι j.succ) := (Fin.consEquiv ι).symm
    convert isQuadraticPartitionOfUnity_reindex e ((hQ 0).prod (ih fun j ↦ hQ j.succ)) using 1
    ext α z; simp [e, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

/-- Pointwise gradient-energy additivity for finite products of quadratic partitions of unity. -/
theorem IsQuadraticPartitionOfUnity.tsum_norm_gradient_finProd_sq {M : ℕ} {ι : Fin M → Type*}
    {n : ℕ} {Q : ∀ j : Fin M, ι j → EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ : ∀ j, IsQuadraticPartitionOfUnity (Q j)) (z : EuclideanSpace ℝ (Fin n)) :
    (∑' α : (∀ j, ι j), ‖gradient (fun w ↦ ∏ j : Fin M, Q j (α j) w) z‖ ^ 2) =
      ∑ j : Fin M, ∑' k : ι j, ‖gradient (Q j k) z‖ ^ 2 := by
  induction M with
  | zero => rw [tsum_fintype]; simp [gradient_fun_const]
  | succ M ih =>
    let P' : (∀ j : Fin M, ι j.succ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun α' w ↦ ∏ j : Fin M, Q j.succ (α' j) w
    let e : (∀ j : Fin (M + 1), ι j) ≃ ι 0 × (∀ j : Fin M, ι j.succ) := (Fin.consEquiv ι).symm
    have heq : ∀ α : ∀ j : Fin (M + 1), ι j, (fun w ↦ ∏ j : Fin (M + 1), Q j (α j) w) =
        fun w ↦ Q 0 (e α).1 w * P' (e α).2 w := fun α ↦ by
      ext w; simp [P', e, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]
    simp_rw [heq]
    rw [e.tsum_eq (fun p : ι 0 × (∀ j : Fin M, ι j.succ) ↦
      ‖gradient (fun w ↦ Q 0 p.1 w * P' p.2 w) z‖ ^ 2),
      (hQ 0).tsum_norm_gradient_prod_sq (finProd fun j ↦ hQ j.succ) z,
      ih fun j ↦ hQ j.succ, Fin.sum_univ_succ]

private lemma tsum_norm_gradient_mul_partition_sq {ι : Type*} {n : ℕ}
    {P : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsQuadraticPartitionOfUnity P)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (∑' α : ι, ‖gradient (fun w ↦ ϕ w * P α w) z‖ ^ 2) =
      ‖gradient ϕ z‖ ^ 2 + ϕ z ^ 2 * ∑' α : ι, ‖gradient (P α) z‖ ^ 2 := by
  obtain ⟨FP, UP, hUP, hP0, _, hPsum, hPorth, hPgrad⟩ :=
    local_finset_of_isQuadraticPartitionOfUnity hP z
  rw [tsum_eq_sum (s := FP)]
  · have hterm : ∀ α : ι, ‖gradient (fun w ↦ ϕ w * P α w) z‖ ^ 2 =
        (P α z) ^ 2 * ‖gradient ϕ z‖ ^ 2 + ϕ z ^ 2 * ‖gradient (P α) z‖ ^ 2 +
          2 * ⟪ϕ z • gradient ϕ z, P α z • gradient (P α) z⟫ := fun α ↦ by
      rw [gradient_mul_real (hϕ.differentiable (by simp) z)
          ((hP.2.1 α).differentiable (by simp) z),
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, ← inner_sum, hPsum, one_mul, hPorth, inner_zero_right, mul_zero,
      add_zero, hPgrad]
  · intro α hα
    have hev : (fun w ↦ ϕ w * P α w) =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hUP] with w hw; rw [hP0 α hα w hw, mul_zero]
    rw [hev.gradient_eq, gradient_fun_const, norm_zero, zero_pow two_ne_zero]

/-! ### 2. 1D Translation-Invariant Partition `η_k` and Slab Partitions (`main.tex:204-286`) -/

private def slabBumpAux : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth bump function `β₀ ∈ C^∞(ℝ)` equal to `1` on `[-1/4, 1/4]` and supported on
`(-1/2, 1/2)`. -/
def slabBumpZero (t : ℝ) : ℝ := slabBumpAux t

private lemma slabBumpZero_eq_aux : slabBumpZero = fun t ↦ slabBumpAux t := rfl

lemma contDiff_slabBumpZero : ContDiff ℝ ∞ slabBumpZero := slabBumpAux.contDiff

lemma support_slabBumpZero : Function.support slabBumpZero = Set.Ioo (-1 / 2) (1 / 2) := by
  rw [slabBumpZero_eq_aux, slabBumpAux.support_eq]; ext t
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, slabBumpAux, Set.mem_Ioo, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

lemma tsupport_slabBumpZero : tsupport slabBumpZero = Set.Icc (-1 / 2) (1 / 2) := by
  rw [slabBumpZero_eq_aux, slabBumpAux.tsupport_eq]; ext t
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, slabBumpAux, Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

private lemma slabBumpZero_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 4) : slabBumpZero t = 1 :=
  slabBumpAux.one_of_mem_closedBall
    (by simpa [Metric.mem_closedBall, Real.dist_eq, slabBumpAux] using ht)

private lemma slabBumpZero_pos_of_abs_lt {t : ℝ} (ht : |t| < 1 / 2) : 0 < slabBumpZero t :=
  slabBumpAux.pos_of_mem_ball (by simpa [Metric.mem_ball, Real.dist_eq, slabBumpAux] using ht)

private lemma slabBumpZero_eq_zero_of_le_abs {t : ℝ} (ht : 1 / 2 ≤ |t|) : slabBumpZero t = 0 :=
  slabBumpAux.zero_of_le_dist (by simpa [Real.dist_eq, slabBumpAux] using ht)

/-- Translated smooth bumps `β_k(t) = β₀(t - 3k/4)` for `k ∈ ℤ`. -/
def slabBump (k : ℤ) (t : ℝ) : ℝ := slabBumpZero (t - 3 * (k : ℝ) / 4)

lemma slabBump_def (k : ℤ) : slabBump k = fun t ↦ slabBumpZero (t - 3 * (k : ℝ) / 4) := by rfl

@[simp]
lemma slabBump_apply (k : ℤ) (t : ℝ) : slabBump k t = slabBumpZero (t - 3 * (k : ℝ) / 4) := by rfl

private def localSlabFinset (t₀ : ℝ) : Finset ℤ := Finset.Icc (⌊4 * t₀ / 3⌋ - 1) (⌊4 * t₀ / 3⌋ + 2)

private lemma slabBump_eq_zero_of_notMem_localSlabFinset {t₀ w : ℝ}
    (hw : w ∈ Set.Ioo (t₀ - 1 / 4) (t₀ + 1 / 4)) {k : ℤ} (hk : k ∉ localSlabFinset t₀) :
    slabBump k w = 0 := by
  rw [slabBump_apply]; apply slabBumpZero_eq_zero_of_le_abs
  rw [localSlabFinset, Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hfl_le : (⌊4 * t₀ / 3⌋ : ℝ) ≤ 4 * t₀ / 3 := Int.floor_le _
  have hlt_fl : 4 * t₀ / 3 < (⌊4 * t₀ / 3⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rcases hw with ⟨hw1, hw2⟩
  rcases hk with hk_lt | hk_gt
  · have hk_le : (k : ℝ) ≤ (⌊4 * t₀ / 3⌋ : ℝ) - 2 := by exact_mod_cast (by omega : k ≤ _ - 2)
    exact le_trans (by linarith) (le_abs_self _)
  · have hk_ge : (⌊4 * t₀ / 3⌋ : ℝ) + 3 ≤ (k : ℝ) := by exact_mod_cast (by omega : _ + 3 ≤ k)
    exact le_trans (by linarith) (neg_le_abs _)

private lemma locallyFinite_support_slabBump :
    LocallyFinite (fun k : ℤ ↦ Function.support (slabBump k)) := fun t₀ ↦
  ⟨Set.Ioo (t₀ - 1 / 4) (t₀ + 1 / 4), Ioo_mem_nhds (by linarith) (by linarith),
    (localSlabFinset t₀).finite_toSet.subset fun _ ⟨_, hw_supp, hw_mem⟩ ↦ Finset.mem_coe.mpr
      (by by_contra hnot; exact hw_supp (slabBump_eq_zero_of_notMem_localSlabFinset hw_mem hnot))⟩

/-- Strict positivity of the denominator `∑' ℓ : ℤ, (β_ℓ t)² > 0` for all `t ∈ ℝ`. -/
lemma tsum_slabBump_sq_pos (t : ℝ) : 0 < ∑' ℓ : ℤ, (slabBump ℓ t) ^ 2 := by
  let k₀ : ℤ := ⌊4 * t / 3 + 1 / 2⌋
  have hk_le : (k₀ : ℝ) ≤ 4 * t / 3 + 1 / 2 := Int.floor_le _
  have hk_lt : 4 * t / 3 + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have hpos : 0 < slabBump k₀ t :=
    slabBumpZero_pos_of_abs_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have ht_mem : t ∈ Set.Ioo (t - 1 / 4) (t + 1 / 4) := ⟨by linarith, by linarith⟩
  rw [tsum_eq_sum (s := insert k₀ (localSlabFinset t)) fun ℓ hℓ ↦ by
    rw [slabBump_eq_zero_of_notMem_localSlabFinset ht_mem
      (fun h ↦ hℓ (Finset.mem_insert_of_mem h)), zero_pow two_ne_zero]]
  exact lt_of_lt_of_le (sq_pos_of_pos hpos)
    (Finset.single_le_sum (f := fun ℓ ↦ (slabBump ℓ t) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_insert_self k₀ _))

private lemma contDiff_tsum_slabBump_sq :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∑' ℓ : ℤ, (slabBump ℓ t) ^ 2) := by
  refine contDiff_iff_contDiffAt.mpr fun t₀ ↦ ?_
  have hev : (fun w ↦ ∑' ℓ : ℤ, (slabBump ℓ w) ^ 2) =ᶠ[nhds t₀]
      fun w ↦ ∑ ℓ ∈ localSlabFinset t₀, (slabBump ℓ w) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (show t₀ - 1 / 4 < t₀ by linarith)
      (show t₀ < t₀ + 1 / 4 by linarith)] with w hw
    exact tsum_eq_sum fun ℓ hℓ ↦ by
      rw [slabBump_eq_zero_of_notMem_localSlabFinset hw hℓ, zero_pow two_ne_zero]
  exact (ContDiff.sum (n := ∞) fun ℓ _ ↦
    (contDiff_slabBumpZero.comp (contDiff_id.sub contDiff_const)).pow 2).contDiffAt
      |>.congr_of_eventuallyEq hev

/-- Translation-invariant 1D smooth quadratic partition of unity
`η_k(t) = β_k(t) / √(∑_ℓ β_ℓ(t)²)`. -/
def slabEta (k : ℤ) (t : ℝ) : ℝ := slabBump k t / Real.sqrt (∑' ℓ : ℤ, (slabBump ℓ t) ^ 2)

lemma slabEta_def (k : ℤ) :
    slabEta k = fun t ↦ slabBump k t / Real.sqrt (∑' ℓ : ℤ, (slabBump ℓ t) ^ 2) := by rfl

@[simp]
lemma slabEta_apply (k : ℤ) (t : ℝ) :
    slabEta k t = slabBump k t / Real.sqrt (∑' ℓ : ℤ, (slabBump ℓ t) ^ 2) := by rfl

lemma contDiff_slabEta (k : ℤ) : ContDiff ℝ ∞ (slabEta k) :=
  (contDiff_slabBumpZero.comp (contDiff_id.sub contDiff_const)).div
    (contDiff_iff_contDiffAt.mpr fun t ↦ (Real.contDiffAt_sqrt (tsum_slabBump_sq_pos t).ne').comp t
      contDiff_tsum_slabBump_sq.contDiffAt)
    fun t ↦ (Real.sqrt_pos.mpr (tsum_slabBump_sq_pos t)).ne'

/-- Translation invariance `η_k(t) = η_0(t - 3k/4)` for all `k ∈ ℤ` and `t ∈ ℝ`. -/
lemma slabEta_eq_slabEta_zero_sub (k : ℤ) (t : ℝ) :
    slabEta k t = slabEta 0 (t - 3 * (k : ℝ) / 4) := by
  simp only [slabEta_apply, slabBump_apply, Int.cast_zero, mul_zero, zero_div, sub_zero]
  congr 2; rw [← (Equiv.addRight k).tsum_eq]; congr 1 with ℓ
  change slabBumpZero (t - 3 * ((ℓ + k : ℤ) : ℝ) / 4) ^ 2 = _; push_cast; congr 2; ring

private lemma slabEta_add_int_mul (k m : ℤ) (t : ℝ) :
    slabEta (k + m) (t + 3 * (m : ℝ) / 4) = slabEta k t := by
  rw [slabEta_eq_slabEta_zero_sub (k + m), slabEta_eq_slabEta_zero_sub k]; congr 1; push_cast; ring

/-- Each `η_k` is supported inside `I_k = [3k/4 - 1/2, 3k/4 + 1/2]`. -/
lemma tsupport_slabEta_subset (k : ℤ) :
    tsupport (slabEta k) ⊆ Set.Icc (3 * (k : ℝ) / 4 - 1 / 2) (3 * (k : ℝ) / 4 + 1 / 2) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support, slabEta_apply] at ht
  have hmem : t - 3 * (k : ℝ) / 4 ∈ Function.support slabBumpZero :=
    fun h0 ↦ ht (by rw [slabBump_apply, h0, zero_div])
  rw [support_slabBumpZero, Set.mem_Ioo] at hmem; exact ⟨by linarith, by linarith⟩

private lemma locallyFinite_support_slabEta :
    LocallyFinite (fun k : ℤ ↦ Function.support (slabEta k)) :=
  locallyFinite_support_slabBump.subset fun k _ ht h0 ↦ ht (by rw [slabEta_apply, h0, zero_div])

/-- Quadratic partition identity `∑' k : ℤ, (η_k t)² = 1` for all `t ∈ ℝ`. -/
lemma tsum_slabEta_sq (t : ℝ) : ∑' k : ℤ, (slabEta k t) ^ 2 = 1 := by
  have hpos := tsum_slabBump_sq_pos t
  simp_rw [slabEta_apply, div_pow, Real.sq_sqrt hpos.le, tsum_div_const]; exact div_self hpos.ne'

private lemma slabBump_eq_zero_of_ne_zero_of_mem_Ioo {k : ℤ} (hk : k ≠ 0) {w : ℝ}
    (hw : w ∈ Set.Ioo (-(1 / 4)) (1 / 4)) : slabBump k w = 0 := by
  rw [slabBump_apply]; apply slabBumpZero_eq_zero_of_le_abs
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rcases hw with ⟨hw1, hw2⟩
  rcases le_total 0 (k : ℝ) with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg] at h1; exact le_trans (by linarith) (neg_le_abs _)
  · rw [abs_of_nonpos hnonpos] at h1; exact le_trans (by linarith) (le_abs_self _)

/-- On `(-1/4, 1/4)`, `η_0` is locally identically `1`. -/
lemma eventuallyEq_slabEta_zero_of_abs_lt {t : ℝ} (ht : |t| < 1 / 4) :
    slabEta 0 =ᶠ[nhds t] 1 := by
  rw [abs_lt] at ht
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with w hw
  have hb0 : slabBump 0 w = 1 := by
    rw [slabBump_apply, Int.cast_zero, mul_zero, zero_div, sub_zero]
    exact slabBumpZero_eq_one_of_abs_le (abs_le.mpr ⟨hw.1.le, hw.2.le⟩)
  have htsum : ∑' ℓ : ℤ, (slabBump ℓ w) ^ 2 = 1 := by
    rw [tsum_eq_single 0 fun ℓ hℓ ↦ by
      rw [slabBump_eq_zero_of_ne_zero_of_mem_Ioo hℓ hw, zero_pow two_ne_zero], hb0, one_pow]
  rw [Pi.one_apply, slabEta_apply, hb0, htsum, Real.sqrt_one, div_one]

/-- On `(-1/4, 1/4)`, `η_k` is locally identically `0` for every `k ≠ 0`. -/
lemma eventuallyEq_slabEta_of_ne_zero_of_abs_lt {k : ℤ} (hk : k ≠ 0) {t : ℝ} (ht : |t| < 1 / 4) :
    slabEta k =ᶠ[nhds t] 0 := by
  rw [abs_lt] at ht
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with w hw
  rw [Pi.zero_apply, slabEta_apply, slabBump_eq_zero_of_ne_zero_of_mem_Ioo hk hw, zero_div]

/-- Summed squared derivative profile `D(t) = ∑' k : ℤ, (deriv (η_k) t)²`. -/
def slabDerivEnergy (t : ℝ) : ℝ := ∑' k : ℤ, (deriv (slabEta k) t) ^ 2

lemma slabDerivEnergy_def : slabDerivEnergy = fun t ↦ ∑' k : ℤ, (deriv (slabEta k) t) ^ 2 := by rfl

@[simp]
lemma slabDerivEnergy_apply (t : ℝ) :
    slabDerivEnergy t = ∑' k : ℤ, (deriv (slabEta k) t) ^ 2 := by rfl

lemma slabDerivEnergy_nonneg (t : ℝ) : 0 ≤ slabDerivEnergy t := tsum_nonneg fun _ ↦ sq_nonneg _

lemma continuous_slabDerivEnergy : Continuous slabDerivEnergy := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - 1 / 4) (t₀ + 1 / 4) := ⟨by linarith, by linarith⟩
  have hev : slabDerivEnergy =ᶠ[nhds t₀]
      fun w ↦ ∑ k ∈ localSlabFinset t₀, (deriv (slabEta k) w) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with w hw
    rw [slabDerivEnergy_apply]; refine tsum_eq_sum fun k hk ↦ ?_
    have hev_k : slabEta k =ᶠ[nhds w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with u hu
      rw [slabEta_apply, slabBump_eq_zero_of_notMem_localSlabFinset hu hk, zero_div]
    rw [hev_k.deriv_eq, deriv_const, zero_pow two_ne_zero]
  exact ((ContDiff.sum (n := 0) fun k _ ↦
    (((contDiff_slabEta k).of_le (by simp : (0 + 1 : WithTop ℕ∞) ≤ ∞)).deriv').pow 2).continuous)
    |>.continuousAt.congr_of_eventuallyEq hev

private lemma slabDerivEnergy_add_int_mul (t : ℝ) (m : ℤ) :
    slabDerivEnergy (t + 3 * (m : ℝ) / 4) = slabDerivEnergy t := by
  simp only [slabDerivEnergy_apply]; rw [← (Equiv.addRight m).tsum_eq]; congr 1 with k
  change (deriv (slabEta (k + m)) (t + 3 * (m : ℝ) / 4)) ^ 2 = _
  have hcomp : (fun w ↦ slabEta (k + m) (w + 3 * (m : ℝ) / 4)) = slabEta k :=
    funext (slabEta_add_int_mul k m)
  rw [← hcomp, deriv_comp_add_const]

/-- Periodicity `D(t + 3/4) = D(t)`. -/
lemma slabDerivEnergy_add_three_quarters (t : ℝ) :
    slabDerivEnergy (t + 3 / 4) = slabDerivEnergy t := by
  simpa using slabDerivEnergy_add_int_mul t 1

/-- Vanishing of `D(t)` on `(-1/4, 1/4)`. -/
lemma slabDerivEnergy_eq_zero_of_abs_lt {t : ℝ} (ht : |t| < 1 / 4) : slabDerivEnergy t = 0 := by
  rw [slabDerivEnergy_apply]
  have hzero : ∀ k : ℤ, (deriv (slabEta k) t) ^ 2 = 0 := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; rw [(eventuallyEq_slabEta_zero_of_abs_lt ht).deriv_eq]; simp
    · rw [(eventuallyEq_slabEta_of_ne_zero_of_abs_lt hk ht).deriv_eq]; simp
  simp_rw [hzero, tsum_zero]

private lemma bddAbove_range_slabDerivEnergy : BddAbove (Set.range slabDerivEnergy) := by
  have hcompact : IsCompact (slabDerivEnergy '' Set.Icc 0 (3 / 4)) :=
    isCompact_Icc.image continuous_slabDerivEnergy
  refine hcompact.bddAbove.mono ?_
  rintro _ ⟨t, rfl⟩
  let m : ℤ := ⌊4 * t / 3⌋
  have h1 : (m : ℝ) ≤ 4 * t / 3 := Int.floor_le _
  have h2 : 4 * t / 3 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨t - 3 * (m : ℝ) / 4, ⟨by linarith, by linarith⟩, ?_⟩
  have hshift := slabDerivEnergy_add_int_mul (t - 3 * (m : ℝ) / 4) m
  ring_nf at hshift ⊢; exact hshift.symm

/-- Supremum constant `C₀ = sup_{t ∈ ℝ} D(t)` bounding the 1D partition derivative energy. -/
def slabLocalizeConst : ℝ := sSup (Set.range slabDerivEnergy)

lemma slabLocalizeConst_def : slabLocalizeConst = sSup (Set.range slabDerivEnergy) := by rfl

lemma slabLocalizeConst_pos : 0 < slabLocalizeConst := by
  obtain ⟨c, _, hc_eq⟩ := exists_deriv_eq_slope (slabEta 0) (by norm_num : (0 : ℝ) < 3 / 4)
    (contDiff_slabEta 0).continuous.continuousOn
    ((contDiff_slabEta 0).differentiable (by simp)).differentiableOn
  have heta0 : slabEta 0 0 = 1 :=
    (eventuallyEq_slabEta_zero_of_abs_lt (by norm_num : |(0 : ℝ)| < 1 / 4)).eq_of_nhds
  have heta34 : slabEta 0 (3 / 4) = 0 := by
    rw [slabEta_apply, slabBump_apply, Int.cast_zero, mul_zero, zero_div, sub_zero,
      slabBumpZero_eq_zero_of_le_abs (by norm_num), zero_div]
  rw [heta0, heta34] at hc_eq
  have hpos_sq : 0 < (deriv (slabEta 0) c) ^ 2 := by rw [hc_eq]; norm_num
  have hc_in : c ∈ Set.Ioo (c - 1 / 4) (c + 1 / 4) := ⟨by linarith, by linarith⟩
  have hle_D : (deriv (slabEta 0) c) ^ 2 ≤ slabDerivEnergy c := by
    rw [slabDerivEnergy_apply, tsum_eq_sum (s := insert 0 (localSlabFinset c))]
    · exact Finset.single_le_sum (f := fun k : ℤ ↦ (deriv (slabEta k) c) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_insert_self 0 _)
    · intro k hk
      have hev_k : slabEta k =ᶠ[nhds c] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hc_in] with u hu
        rw [slabEta_apply, slabBump_eq_zero_of_notMem_localSlabFinset hu
          (fun h ↦ hk (Finset.mem_insert_of_mem h)), zero_div]
      rw [hev_k.deriv_eq, deriv_const, zero_pow two_ne_zero]
  exact lt_of_lt_of_le hpos_sq
    (le_trans hle_D (le_csSup bddAbove_range_slabDerivEnergy (Set.mem_range_self c)))

/-- Indicator bound `D(t) ≤ C₀ · 𝟏_{|t| ≥ 1/4}` for all `t ∈ ℝ`. -/
lemma slabDerivEnergy_le_ite (t : ℝ) :
    slabDerivEnergy t ≤ if 1 / 4 ≤ |t| then slabLocalizeConst else 0 := by
  split_ifs with h
  · exact le_csSup bddAbove_range_slabDerivEnergy (Set.mem_range_self t)
  · rw [slabDerivEnergy_eq_zero_of_abs_lt (not_le.mp h)]

/-- Directional slab partition factor `Q_{j,k}(z) = η_k(⟪v_j, z⟫ / r_j)`. -/
def slabFactor {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ)
    (j : Fin M) (k : ℤ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  slabEta k (⟪v j, z⟫ / r j)

lemma slabFactor_def {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ)
    (j : Fin M) (k : ℤ) :
    slabFactor v r j k = fun z ↦ slabEta k (⟪v j, z⟫ / r j) := by rfl

@[simp]
lemma slabFactor_apply {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ)
    (j : Fin M) (k : ℤ) (z : EuclideanSpace ℝ (Fin n)) :
    slabFactor v r j k z = slabEta k (⟪v j, z⟫ / r j) := by rfl

lemma isQuadraticPartitionOfUnity_slabFactor {n M : ℕ}
    (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ) (j : Fin M) :
    IsQuadraticPartitionOfUnity (slabFactor v r j) :=
  ⟨locallyFinite_support_slabEta.preimage_continuous
      ((continuous_const.inner continuous_id).div_const (r j)),
    fun k ↦ (contDiff_slabEta k).comp ((contDiff_const.inner ℝ contDiff_id).div_const (r j)),
    fun _ ↦ tsum_slabEta_sq _⟩

private lemma hasGradientAt_inner_div {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : HasGradientAt (fun w ↦ ⟪u, w⟫ / c) (c⁻¹ • u) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
    (c⁻¹ • u)).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [InnerProductSpace.toDual_apply_apply, div_eq_inv_mul])

private lemma tsum_norm_gradient_slabFactor_sq {n M : ℕ}
    {v : Fin M → EuclideanSpace ℝ (Fin n)} {r : Fin M → ℝ} {j : Fin M}
    (hv : ‖v j‖ = 1) (hr : 0 < r j) (z : EuclideanSpace ℝ (Fin n)) :
    (∑' k : ℤ, ‖gradient (slabFactor v r j k) z‖ ^ 2) =
      slabDerivEnergy (⟪v j, z⟫ / r j) / (r j) ^ 2 := by
  have hterm : ∀ k : ℤ, ‖gradient (slabFactor v r j k) z‖ ^ 2 =
      (deriv (slabEta k) (⟪v j, z⟫ / r j)) ^ 2 / (r j) ^ 2 := fun k ↦ by
    have hg : HasGradientAt (slabFactor v r j k)
        (deriv (slabEta k) (⟪v j, z⟫ / r j) • ((r j)⁻¹ • v j)) z :=
      HasDerivAt.comp_hasGradientAt (g := fun w ↦ ⟪v j, w⟫ / r j) (x := z)
        (((contDiff_slabEta k).differentiable (by simp) _).hasDerivAt)
        (hasGradientAt_inner_div (v j) (r j) z)
    rw [hg.gradient, norm_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, abs_of_pos hr, mul_pow, sq_abs]; ring
  simp_rw [hterm, tsum_div_const, slabDerivEnergy_apply]

/-- Multidimensional slab product partition `P_α(z) = ∏_{j=1}^M Q_{j, α_j}(z)`. -/
def slabProd {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ)
    (α : Fin M → ℤ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ j : Fin M, slabFactor v r j (α j) z

lemma slabProd_def {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ)
    (α : Fin M → ℤ) : slabProd v r α = fun z ↦ ∏ j : Fin M, slabFactor v r j (α j) z := by rfl

@[simp]
lemma slabProd_apply {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ)
    (α : Fin M → ℤ) (z : EuclideanSpace ℝ (Fin n)) :
    slabProd v r α z = ∏ j : Fin M, slabFactor v r j (α j) z := by rfl

/-- Shifted slab cell `L_α = {z ∈ ℝⁿ | ∀ j, |⟪v_j, z⟫ - (3/4) α_j r_j| ≤ r_j / 2}`. -/
def slabCell {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ)
    (α : Fin M → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ j : Fin M, |⟪v j, z⟫ - 3 * (α j : ℝ) / 4 * r j| ≤ r j / 2}

lemma slabCell_def {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ)
    (α : Fin M → ℤ) :
    slabCell v r α = {z | ∀ j : Fin M, |⟪v j, z⟫ - 3 * (α j : ℝ) / 4 * r j| ≤ r j / 2} := by rfl

@[simp]
lemma mem_slabCell_iff {n M : ℕ} {v : Fin M → EuclideanSpace ℝ (Fin n)} {r : Fin M → ℝ}
    {α : Fin M → ℤ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ slabCell v r α ↔ ∀ j : Fin M, |⟪v j, z⟫ - 3 * (α j : ℝ) / 4 * r j| ≤ r j / 2 := by rfl

lemma isQuadraticPartitionOfUnity_slabProd {n M : ℕ}
    (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ) :
    IsQuadraticPartitionOfUnity (slabProd v r) :=
  IsQuadraticPartitionOfUnity.finProd (ι := fun _ : Fin M ↦ ℤ)
    (fun j ↦ isQuadraticPartitionOfUnity_slabFactor v r j)

lemma tsum_norm_gradient_slabProd_sq {n M : ℕ}
    {v : Fin M → EuclideanSpace ℝ (Fin n)} {r : Fin M → ℝ}
    (hv : ∀ j, ‖v j‖ = 1) (hr : ∀ j, 0 < r j) (z : EuclideanSpace ℝ (Fin n)) :
    (∑' α : Fin M → ℤ, ‖gradient (slabProd v r α) z‖ ^ 2) =
      ∑ j : Fin M, slabDerivEnergy (⟪v j, z⟫ / r j) / (r j) ^ 2 :=
  (IsQuadraticPartitionOfUnity.tsum_norm_gradient_finProd_sq
    (ι := fun _ : Fin M ↦ ℤ) (fun j ↦ isQuadraticPartitionOfUnity_slabFactor v r j) z).trans
    (Finset.sum_congr rfl fun j _ ↦ tsum_norm_gradient_slabFactor_sq (hv j) (hr j) z)

private lemma isClosed_slabCell {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n))
    (r : Fin M → ℝ) (α : Fin M → ℤ) : IsClosed (slabCell v r α) := by
  have heq : slabCell v r α =
      ⋂ j : Fin M, {z | |⟪v j, z⟫ - 3 * (α j : ℝ) / 4 * r j| ≤ r j / 2} := by ext z; simp
  rw [heq]; exact isClosed_iInter fun _ ↦ isClosed_le
    (continuous_abs.comp ((continuous_const.inner continuous_id).sub continuous_const))
    continuous_const

lemma tsupport_slabProd_subset_slabCell {n M : ℕ}
    {v : Fin M → EuclideanSpace ℝ (Fin n)} {r : Fin M → ℝ} (hr : ∀ j, 0 < r j) (α : Fin M → ℤ) :
    tsupport (slabProd v r α) ⊆ slabCell v r α := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_slabCell v r α)
  rw [Function.mem_support, slabProd_apply, Finset.prod_ne_zero_iff] at hz
  refine mem_slabCell_iff.mpr fun j ↦ ?_
  obtain ⟨h1, h2⟩ := tsupport_slabEta_subset (α j)
    (subset_tsupport _ (Function.mem_support.mpr (hz j (Finset.mem_univ j))))
  rw [le_div_iff₀ (hr j)] at h1; rw [div_le_iff₀ (hr j)] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Difference inclusion `L_α - L_α ⊆ K` for every cell index `α ∈ ℤ^M`. -/
lemma sub_mem_slabBody_of_mem_slabCell {n M : ℕ}
    {v : Fin M → EuclideanSpace ℝ (Fin n)} {r : Fin M → ℝ} {α : Fin M → ℤ}
    {z z' : EuclideanSpace ℝ (Fin n)} (hz : z ∈ slabCell v r α) (hz' : z' ∈ slabCell v r α) :
    z - z' ∈ slabBody v r := by
  refine mem_slabBody_iff.mpr fun j ↦ ?_; rw [inner_sub_right]
  calc |⟪v j, z⟫ - ⟪v j, z'⟫|
      = |(⟪v j, z⟫ - 3 * (α j : ℝ) / 4 * r j) - (⟪v j, z'⟫ - 3 * (α j : ℝ) / 4 * r j)| := by
          ring_nf
    _ ≤ |⟪v j, z⟫ - 3 * (α j : ℝ) / 4 * r j| + |⟪v j, z'⟫ - 3 * (α j : ℝ) / 4 * r j| :=
          abs_sub _ _
    _ ≤ r j / 2 + r j / 2 := add_le_add (mem_slabCell_iff.mp hz j) (mem_slabCell_iff.mp hz' j)
    _ = r j := add_halves _

private lemma isCompact_slabCell {n M : ℕ} {v : Fin M → EuclideanSpace ℝ (Fin n)}
    {r : Fin M → ℝ} (hK : Bornology.IsBounded (slabBody v r)) (α : Fin M → ℤ) :
    IsCompact (slabCell v r α) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_slabCell v r α) ?_
  by_cases hne : (slabCell v r α).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK
    refine (Metric.isBounded_iff_subset_closedBall z₀).mpr ⟨R, fun z hz ↦ ?_⟩
    have hmem := hR (sub_mem_slabBody_of_mem_slabCell hz hz₀)
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] at hmem
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Bornology.isBounded_empty

/-! ### 3. IMS Localization Formula (`main.tex:288-362`) -/

private lemma measurableSet_slabTail {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin n) | c ≤ |⟪u, z⟫|} :=
  (isClosed_le continuous_const
    (continuous_abs.comp (continuous_const.inner continuous_id))).measurableSet

private lemma integrable_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tsum_integral_eq_of_nonneg {ι : Type*} [Countable ι] {n : ℕ}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf_nonneg : ∀ α z, 0 ≤ f α z)
    (hf_int : ∀ α, Integrable (f α)) (hf_sum : ∀ z, Summable (fun α ↦ f α z))
    (hg_int : Integrable (fun z ↦ ∑' α, f α z)) :
    Summable (fun α ↦ ∫ z, f α z) ∧ (∑' α, ∫ z, f α z) = ∫ z, ∑' α, f α z := by
  have hl_each : ∀ α, ∫⁻ z, ENNReal.ofReal (f α z) = ENNReal.ofReal (∫ z, f α z) := fun α ↦
    (ofReal_integral_eq_lintegral_ofReal (hf_int α) (Eventually.of_forall (hf_nonneg α))).symm
  have hl_sum : ∫⁻ z, ENNReal.ofReal (∑' α, f α z) = ENNReal.ofReal (∫ z, ∑' α, f α z) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun z ↦ tsum_nonneg fun α ↦ hf_nonneg α z)).symm
  have h_enn : ∑' α, ENNReal.ofReal (∫ z, f α z) = ENNReal.ofReal (∫ z, ∑' α, f α z) := by
    simp_rw [← hl_each]
    rw [← lintegral_tsum fun α ↦ (hf_int α).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    exact (lintegral_congr fun z ↦
      (ENNReal.ofReal_tsum_of_nonneg (fun α ↦ hf_nonneg α z) (hf_sum z)).symm).trans hl_sum
  have ha_nonneg : ∀ α, 0 ≤ ∫ z, f α z := fun α ↦ integral_nonneg (hf_nonneg α)
  have hg_nonneg : 0 ≤ ∫ z, ∑' α, f α z :=
    integral_nonneg fun z ↦ tsum_nonneg fun α ↦ hf_nonneg α z
  have hsum_int : Summable (fun α ↦ ∫ z, f α z) :=
    summable_of_sum_le (c := ∫ z, ∑' α, f α z) ha_nonneg fun s ↦
      (ENNReal.ofReal_le_ofReal_iff hg_nonneg).mp <| by
        rw [ENNReal.ofReal_sum_of_nonneg fun α _ ↦ ha_nonneg α, ← h_enn]; exact sum_le_tsum s
  have h1 := ENNReal.ofReal_tsum_of_nonneg ha_nonneg hsum_int; rw [h_enn] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (tsum_nonneg ha_nonneg), ENNReal.toReal_ofReal hg_nonneg] at h2
  exact ⟨hsum_int, h2⟩

/-- Density-integral form of IMS localization for bounded slab intersections `K`. -/
theorem slab_ims_localization_integral {n M : ℕ}
    {v : Fin M → EuclideanSpace ℝ (Fin n)} {r : Fin M → ℝ}
    (hv : ∀ j, ‖v j‖ = 1) (hr : ∀ j, 0 < r j) (hK : Bornology.IsBounded (slabBody v r))
    {ϕ : EuclideanSpace ℝ (Fin n) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ)
    (hint_sq : ∫ z, ϕ z ^ 2 = 1) (hEϕ : Integrable (fun z ↦ ‖gradient ϕ z‖ ^ 2)) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ z, ψ z ^ 2 = 1) ∧
      tsupport ψ ⊆ slabBody v r ∧
      gradEnergy ψ ≤ gradEnergy ϕ +
        slabLocalizeConst *
          ∑ j : Fin M, 1 / (r j) ^ 2 * ∫ z in {z | r j / 4 ≤ |⟪v j, z⟫|}, ϕ z ^ 2 := by
  have hϕ_sq_int : Integrable (fun z ↦ ϕ z ^ 2) := by
    by_contra hnot; rw [integral_undef hnot] at hint_sq; norm_num at hint_sq
  have hP := isQuadraticPartitionOfUnity_slabProd v r
  let h : (Fin M → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ := fun α z ↦ ϕ z * slabProd v r α z
  have hh_smooth : ∀ α, ContDiff ℝ ∞ (h α) := fun α ↦ hϕ.mul (hP.2.1 α)
  have hh_tsupp : ∀ α, tsupport (h α) ⊆ slabCell v r α := fun α ↦
    closure_minimal (fun z hz ↦ tsupport_slabProd_subset_slabCell hr α
      (subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
        hz (by dsimp [h]; rw [h0, mul_zero])))) (isClosed_slabCell v r α)
  have hh_compact : ∀ α, HasCompactSupport (h α) := fun α ↦
    IsCompact.of_isClosed_subset (isCompact_slabCell hK α) (isClosed_tsupport _) (hh_tsupp α)
  have hh_sq_int : ∀ α, Integrable (fun z ↦ (h α z) ^ 2) := fun α ↦
    integrable_sq_of_contDiff_hasCompactSupport (hh_smooth α) (hh_compact α)
  have hh_grad_int : ∀ α, Integrable (fun z ↦ ‖gradient (h α) z‖ ^ 2) := fun α ↦
    integrable_norm_gradient_sq_of_contDiff_hasCompactSupport (hh_smooth α) (hh_compact α)
  have hpt_sq_sum : ∀ z, Summable (fun α ↦ (h α z) ^ 2) := fun z ↦ by
    obtain ⟨FP, UP, hUP, hP0, _, _, _, _⟩ := local_finset_of_isQuadraticPartitionOfUnity hP z
    exact summable_of_ne_finset_zero (s := FP) fun α hα ↦ by
      dsimp [h]; rw [hP0 α hα z (mem_of_mem_nhds hUP), mul_zero, zero_pow two_ne_zero]
  have hpt_sq : ∀ z, (∑' α, (h α z) ^ 2) = ϕ z ^ 2 := fun z ↦ by
    simp_rw [h, mul_pow, tsum_mul_left, hP.2.2 z, mul_one]
  have hpt_grad_sum : ∀ z, Summable (fun α ↦ ‖gradient (h α) z‖ ^ 2) := fun z ↦ by
    obtain ⟨FP, UP, hUP, hP0, _, _, _, _⟩ := local_finset_of_isQuadraticPartitionOfUnity hP z
    refine summable_of_ne_finset_zero (s := FP) fun α hα ↦ ?_
    have hev : h α =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hUP] with w hw; dsimp [h]; rw [hP0 α hα w hw, mul_zero]
    rw [hev.gradient_eq, gradient_fun_const, norm_zero, zero_pow two_ne_zero]
  have hpt_grad : ∀ z, (∑' α, ‖gradient (h α) z‖ ^ 2) = ‖gradient ϕ z‖ ^ 2 +
      ϕ z ^ 2 * ∑ j : Fin M, slabDerivEnergy (⟪v j, z⟫ / r j) / (r j) ^ 2 := fun z ↦ by
    rw [tsum_norm_gradient_mul_partition_sq hP hϕ z, tsum_norm_gradient_slabProd_sq hv hr z]
  have hD_term_int : ∀ j : Fin M,
      Integrable (fun z ↦ ϕ z ^ 2 * (slabDerivEnergy (⟪v j, z⟫ / r j) / (r j) ^ 2)) := fun j ↦ by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
        slabDerivEnergy (⟪v j, z⟫ / r j) / (r j) ^ 2) :=
      (continuous_slabDerivEnergy.comp
        ((continuous_const.inner continuous_id).div_const (r j))).div_const _
    have hbdd : ∀ z : EuclideanSpace ℝ (Fin n),
        ‖slabDerivEnergy (⟪v j, z⟫ / r j) / (r j) ^ 2‖ ≤ slabLocalizeConst / (r j) ^ 2 := fun z ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (slabDerivEnergy_nonneg _) (sq_nonneg _))]
      exact div_le_div_of_nonneg_right
        (le_csSup bddAbove_range_slabDerivEnergy (Set.mem_range_self _)) (sq_nonneg _)
    simpa [mul_comm] using hϕ_sq_int.bdd_mul hcont.aestronglyMeasurable (Eventually.of_forall hbdd)
  have hsum_D_int := integrable_finset_sum_aux Finset.univ fun j _ ↦ hD_term_int j
  obtain ⟨hsum_w, htsum_w⟩ := tsum_integral_eq_of_nonneg (fun _ _ ↦ sq_nonneg _) hh_sq_int
    hpt_sq_sum (by simpa [hpt_sq] using hϕ_sq_int)
  simp_rw [hpt_sq] at htsum_w; rw [hint_sq] at htsum_w
  obtain ⟨hsum_E, htsum_E⟩ := tsum_integral_eq_of_nonneg (fun _ _ ↦ sq_nonneg _) hh_grad_int
    hpt_grad_sum (by simp_rw [hpt_grad, Finset.mul_sum]; exact hEϕ.add hsum_D_int)
  let B : ℝ := gradEnergy ϕ +
    ∑ j : Fin M, 1 / (r j) ^ 2 * ∫ z, ϕ z ^ 2 * slabDerivEnergy (⟪v j, z⟫ / r j)
  have hB_eq : (∑' α, gradEnergy (h α)) = B := by
    simp_rw [gradEnergy_def] at htsum_E ⊢
    rw [htsum_E]; simp_rw [hpt_grad, Finset.mul_sum]
    rw [integral_add hEϕ hsum_D_int, ← gradEnergy_def,
      integral_finset_sum_aux _ fun j _ ↦ hD_term_int j]
    dsimp only [B]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun z ↦ ϕ z ^ 2 * (slabDerivEnergy (⟪v j, z⟫ / r j) / (r j) ^ 2)) =
        fun z ↦ 1 / (r j) ^ 2 * (ϕ z ^ 2 * slabDerivEnergy (⟪v j, z⟫ / r j)) := by ext z; ring
    rw [heq, integral_const_mul]
  have hzero_imp : ∀ α, (∫ z, (h α z) ^ 2 = 0) → gradEnergy (h α) = 0 := fun α h0 ↦ by
    have hall := (Continuous.ae_eq_iff_eq volume ((hh_smooth α).continuous.pow 2)
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))).mp
        ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hh_sq_int α)).mp h0)
    have hh0 : h α = fun _ ↦ (0 : ℝ) := funext fun z ↦ sq_eq_zero_iff.mp (congrFun hall z)
    rw [gradEnergy_def, hh0]; simp
  obtain ⟨α, hα_pos, hα_E⟩ : ∃ α : Fin M → ℤ, 0 < ∫ z, (h α z) ^ 2 ∧
      gradEnergy (h α) ≤ B * ∫ z, (h α z) ^ 2 := by
    by_contra hnone; push Not at hnone
    obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Fin M → ℤ, 0 < ∫ z, (h α₀ z) ^ 2 := by
      by_contra hall0; push Not at hall0
      have hall_eq : ∀ α, ∫ z, (h α z) ^ 2 = 0 := fun α ↦
        le_antisymm (hall0 α) (integral_nonneg fun _ ↦ sq_nonneg _)
      simp_rw [hall_eq, tsum_zero] at htsum_w; norm_num at htsum_w
    have hle_all : ∀ α, B * ∫ z, (h α z) ^ 2 ≤ gradEnergy (h α) := fun α ↦ by
      rcases eq_or_lt_of_le (integral_nonneg fun z ↦ sq_nonneg (h α z)) with h0 | hpos
      · rw [← h0, mul_zero, hzero_imp α h0.symm]
      · exact (hnone α hpos).le
    have hlt := Summable.tsum_lt_tsum (i := α₀) hle_all (hnone α₀ hα₀)
      (hsum_w.mul_left B) (by simpa [gradEnergy_def] using hsum_E)
    rw [tsum_mul_left, htsum_w, mul_one, hB_eq] at hlt; exact lt_irrefl B hlt
  obtain ⟨z₀, hz₀⟩ : (slabCell v r α).Nonempty := by
    by_contra hemp; have hsub := hh_tsupp α
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.subset_empty_iff, tsupport_eq_empty_iff] at hsub
    rw [hsub] at hα_pos; simp at hα_pos
  let c : ℝ := Real.sqrt (∫ z, (h α z) ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hα_pos
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ c⁻¹ * h α z
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ f (z + z₀)
  have hψ_tsupp : tsupport ψ ⊆ slabBody v r := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_slabBody v r)
    have hzne : h α (z + z₀) ≠ 0 := fun h0 ↦ hz (by dsimp [ψ, f]; rw [h0, mul_zero])
    simpa using sub_mem_slabBody_of_mem_slabCell
      (hh_tsupp α (subset_tsupport _ (Function.mem_support.mpr hzne))) hz₀
  have hψ_sq : ∫ z, ψ z ^ 2 = 1 := by
    have hf_sq : ∫ z, f z ^ 2 = 1 := by
      have heq : (fun z ↦ f z ^ 2) = fun z ↦ (c ^ 2)⁻¹ * (h α z) ^ 2 := by ext z; dsimp [f]; ring
      rw [heq, integral_const_mul, Real.sq_sqrt hα_pos.le, inv_mul_cancel₀ hα_pos.ne']
    simpa [ψ] using (integral_add_right_eq_self (fun z ↦ f z ^ 2) z₀).trans hf_sq
  have hψ_E_le_B : gradEnergy ψ ≤ B := by
    have hf_E : gradEnergy f = (c ^ 2)⁻¹ * gradEnergy (h α) := by
      rw [gradEnergy_def, gradEnergy_def]
      have hg_eq : ∀ z, ‖gradient f z‖ ^ 2 = (c ^ 2)⁻¹ * ‖gradient (h α) z‖ ^ 2 := fun z ↦ by
        have hf_smul : f = c⁻¹ • h α := rfl
        rw [hf_smul, TauCeti.gradient_const_smul, RCLike.conj_to_real, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos, mul_pow, inv_pow]
      simp_rw [hg_eq]; exact integral_const_mul _ _
    rw [show gradEnergy ψ = gradEnergy f from gradEnergy_comp_add_right f z₀, hf_E,
      Real.sq_sqrt hα_pos.le]
    exact (inv_mul_le_iff₀ hα_pos).mpr (by linarith)
  have hB_le : B ≤ gradEnergy ϕ +
      slabLocalizeConst *
        ∑ j : Fin M, 1 / (r j) ^ 2 * ∫ z in {z | r j / 4 ≤ |⟪v j, z⟫|}, ϕ z ^ 2 := by
    dsimp [B]; rw [Finset.mul_sum]; refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    have hSj_meas := measurableSet_slabTail (v j) (r j / 4)
    have hint1 : Integrable (fun z ↦ ϕ z ^ 2 * slabDerivEnergy (⟪v j, z⟫ / r j)) := by
      have heq : (fun z ↦ ϕ z ^ 2 * slabDerivEnergy (⟪v j, z⟫ / r j)) =
          fun z ↦ (r j) ^ 2 * (ϕ z ^ 2 * (slabDerivEnergy (⟪v j, z⟫ / r j) / (r j) ^ 2)) := by
        ext z; rw [← mul_assoc, mul_comm ((r j) ^ 2), mul_assoc,
          mul_div_cancel₀ _ (pow_ne_zero 2 (hr j).ne')]
      rw [heq]; exact (hD_term_int j).const_mul _
    have hint2 := (hϕ_sq_int.const_mul slabLocalizeConst).indicator hSj_meas
    have hint_le : (∫ z, ϕ z ^ 2 * slabDerivEnergy (⟪v j, z⟫ / r j)) ≤
        slabLocalizeConst * ∫ z in {z | r j / 4 ≤ |⟪v j, z⟫|}, ϕ z ^ 2 := by
      rw [← integral_const_mul, ← integral_indicator hSj_meas]
      refine integral_mono hint1 hint2 fun z ↦ ?_
      have hD := slabDerivEnergy_le_ite (⟪v j, z⟫ / r j)
      have hiff : 1 / 4 ≤ |⟪v j, z⟫ / r j| ↔ r j / 4 ≤ |⟪v j, z⟫| := by
        rw [abs_div, abs_of_pos (hr j), le_div_iff₀ (hr j)]
        constructor <;> intro h <;> linarith
      by_cases hz : r j / 4 ≤ |⟪v j, z⟫|
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hiff.mpr hz) hnot] at hD
        rw [Set.indicator_of_mem hz, mul_comm]; exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hz] at hD
        rw [Set.indicator_of_notMem hz]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD
    calc 1 / (r j) ^ 2 * ∫ z, ϕ z ^ 2 * slabDerivEnergy (⟪v j, z⟫ / r j)
        ≤ 1 / (r j) ^ 2 * (slabLocalizeConst * ∫ z in {z | r j / 4 ≤ |⟪v j, z⟫|}, ϕ z ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = slabLocalizeConst *
            (1 / (r j) ^ 2 * ∫ z in {z | r j / 4 ≤ |⟪v j, z⟫|}, ϕ z ^ 2) := by ring
  exact ⟨ψ, (contDiff_const.mul (hh_smooth α)).comp (contDiff_id.add contDiff_const),
    IsCompact.of_isClosed_subset
      (Metric.isCompact_of_isClosed_isBounded (isClosed_slabBody v r) hK)
      (isClosed_tsupport _) hψ_tsupp,
    hψ_sq, hψ_tsupp, le_trans hψ_E_le_B hB_le⟩

/-- Probabilistic IMS localization formula for a random vector `Z` with density `ϕ²` on `ℝⁿ`. -/
theorem slab_ims_localization {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n M : ℕ} {v : Fin M → EuclideanSpace ℝ (Fin n)} {r : Fin M → ℝ}
    (hv : ∀ j, ‖v j‖ = 1) (hr : ∀ j, 0 < r j) (hK : Bornology.IsBounded (slabBody v r))
    {ϕ : EuclideanSpace ℝ (Fin n) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ)
    (hint_sq : ∫ z, ϕ z ^ 2 = 1) (hEϕ : Integrable (fun z ↦ ‖gradient ϕ z‖ ^ 2))
    {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measure.map Z μ = volume.withDensity (fun z ↦ ENNReal.ofReal (ϕ z ^ 2))) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ z, ψ z ^ 2 = 1) ∧
      tsupport ψ ⊆ slabBody v r ∧
      gradEnergy ψ ≤ gradEnergy ϕ +
        slabLocalizeConst *
          ∑ j : Fin M, 1 / (r j) ^ 2 * μ.real {s : Ω | r j / 4 ≤ |⟪v j, Z s⟫|} := by
  have hϕ_sq_int : Integrable (fun z ↦ ϕ z ^ 2) := by
    by_contra hnot; rw [integral_undef hnot] at hint_sq; norm_num at hint_sq
  have hZ_aem : AEMeasurable Z μ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show Z = fun _ ↦ 0 from funext fun _ ↦ Subsingleton.elim _ _]
      exact measurable_const.aemeasurable
    · have hμ_ne : μ ≠ 0 := by
        rintro rfl
        have huniv := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ν Set.univ) hZ
        simp only [Measure.map_zero, FunLike.coe_zero, Pi.zero_apply,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
        rw [← ofReal_integral_eq_lintegral_ofReal hϕ_sq_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _), hint_sq] at huniv
        simp at huniv
      by_contra hnot
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ_ne] at hZ
      let x₀ : EuclideanSpace ℝ (Fin n) := Classical.ofNonempty
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hsing := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ν {x₀}) hZ
      rw [Measure.dirac_apply' x₀ (MeasurableSet.singleton x₀), Set.indicator_of_mem rfl,
        Pi.one_apply, withDensity_apply _ (MeasurableSet.singleton x₀),
        Measure.restrict_eq_zero.mpr (measure_singleton x₀), lintegral_zero_measure] at hsing
      exact one_ne_zero hsing
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ :=
    slab_ims_localization_integral hv hr hK hϕ hint_sq hEϕ
  refine ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5.trans_eq ?_⟩
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hSj := measurableSet_slabTail (v j) (r j / 4)
  have hpre : {s : Ω | r j / 4 ≤ |⟪v j, Z s⟫|} =
      Z ⁻¹' {z : EuclideanSpace ℝ (Fin n) | r j / 4 ≤ |⟪v j, z⟫|} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hZ_aem hSj, hZ,
    withDensity_apply _ hSj,
    ← ofReal_integral_eq_lintegral_ofReal hϕ_sq_int.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-! ### 4. Fisher Cost of Intersecting Slabs (`main.tex:181-199, 364-384`) -/

/-- Square-root standard Gaussian density `ϕ(z) = (2π)^{-n/4} exp(-‖z‖² / 4)` on `ℝⁿ`. -/
def gaussianSqrtDensity (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 4) * Real.exp (-‖z‖ ^ 2 / 4)

lemma gaussianSqrtDensity_def (n : ℕ) :
    gaussianSqrtDensity n = fun z : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi) ^ (-(n : ℝ) / 4) * Real.exp (-‖z‖ ^ 2 / 4) := by rfl

@[simp]
lemma gaussianSqrtDensity_apply (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    gaussianSqrtDensity n z = (2 * Real.pi) ^ (-(n : ℝ) / 4) * Real.exp (-‖z‖ ^ 2 / 4) := by rfl

lemma contDiff_gaussianSqrtDensity (n : ℕ) : ContDiff ℝ ∞ (gaussianSqrtDensity n) :=
  contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const 4))

private lemma gaussianSqrtDensity_sq_eq_prod_pdf (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    (gaussianSqrtDensity n z) ^ 2 =
      ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (z i) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  simp_rw [gaussianSqrtDensity_apply, TauCeti.Probability.gaussianPDFReal_zero_one, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul h2pi.le, ← Real.rpow_mul h2pi.le]
    congr 1; push_cast; ring
  · rw [← Real.exp_nat_mul, EuclideanSpace.norm_sq_eq]; congr 1
    simp_rw [Real.norm_eq_abs, sq_abs]; push_cast
    calc 2 * (-(∑ i : Fin n, z i ^ 2) / 4) = (-1 / 2 : ℝ) * ∑ i : Fin n, z i ^ 2 := by ring
      _ = ∑ i : Fin n, (-1 / 2 : ℝ) * z i ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, -(z i ^ 2 / 2) := Finset.sum_congr rfl fun _ _ ↦ by ring

lemma integral_gaussianSqrtDensity_sq (n : ℕ) : ∫ z, (gaussianSqrtDensity n z) ^ 2 = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  simp_rw [gaussianSqrtDensity_sq_eq_prod_pdf]
  change ∫ x : Fin n → ℝ, ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (x i) = 1
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_pow]

private lemma norm_gradient_gaussianSqrtDensity_sq (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (gaussianSqrtDensity n) z‖ ^ 2 =
      (1 / 4) * ‖z‖ ^ 2 * (gaussianSqrtDensity n z) ^ 2 := by
  have hexp : HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖w‖ ^ 2 / 4))
      (Real.exp (-‖z‖ ^ 2 / 4) • ((-1 / 2 : ℝ) • z)) z :=
    HasDerivAt.comp_hasGradientAt (g := fun w : EuclideanSpace ℝ (Fin n) ↦ -‖w‖ ^ 2 / 4) (x := z)
      (Real.hasDerivAt_exp (-‖z‖ ^ 2 / 4))
      ((TauCeti.hasGradientAt_mul_norm_sq_add (-1 / 2) 0 z).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by ring))
  have hg : gradient (gaussianSqrtDensity n) z =
      (2 * Real.pi) ^ (-(n : ℝ) / 4) • (Real.exp (-‖z‖ ^ 2 / 4) • ((-1 / 2 : ℝ) • z)) := by
    have hsmul : gaussianSqrtDensity n =
        (2 * Real.pi) ^ (-(n : ℝ) / 4) • fun w ↦ Real.exp (-‖w‖ ^ 2 / 4) := rfl
    rw [hsmul, TauCeti.gradient_const_smul, RCLike.conj_to_real, hexp.gradient]
  rw [hg, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    gaussianSqrtDensity_apply]; ring

private lemma integrable_sq_mul_gaussianPDFReal :
    Integrable (fun t : ℝ ↦ t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
  have hm : Integrable (fun t : ℝ ↦ t ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal (2 : NNReal) (μ := 0) (v := 1)).integrable_sq
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hm
  exact hm.congr (Eventually.of_forall fun _ ↦ by simp only [ProbabilityTheory.toReal_gaussianPDF])

private lemma integral_sq_mul_gaussianPDFReal :
    ∫ t : ℝ, t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 t = 1 := by
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  simp only [sub_zero, NNReal.coe_one] at hvar
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero] at hvar
  simpa [smul_eq_mul, mul_comm] using hvar

private def gaussianGradFactor {n : ℕ} (i j : Fin n) (t : ℝ) : ℝ :=
  if j = i then t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 t
  else ProbabilityTheory.gaussianPDFReal 0 1 t

private lemma norm_gradient_gaussianSqrtDensity_comp_toLp (n : ℕ) (x : Fin n → ℝ) :
    ‖gradient (gaussianSqrtDensity n) (WithLp.toLp 2 x)‖ ^ 2 =
      ∑ i : Fin n, (1 / 4 : ℝ) * ∏ j : Fin n, gaussianGradFactor i j (x j) := by
  rw [norm_gradient_gaussianSqrtDensity_sq, gaussianSqrtDensity_sq_eq_prod_pdf,
    EuclideanSpace.norm_sq_eq]
  change (1 / 4 : ℝ) * (∑ i : Fin n, ‖x i‖ ^ 2) *
      (∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (x i)) = _
  simp_rw [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc]; congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ gaussianGradFactor i j (x j))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ ProbabilityTheory.gaussianPDFReal 0 1 (x j))
      (Finset.mem_univ i)]
  have hdiag : gaussianGradFactor i i (x i) =
      (x i) ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 (x i) := by simp [gaussianGradFactor]
  rw [hdiag, mul_assoc]; congr 2; refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp [gaussianGradFactor, Finset.ne_of_mem_erase hj]

private lemma integrable_gaussian_grad_coord (n : ℕ) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ (1 / 4 : ℝ) * ∏ j : Fin n, gaussianGradFactor i j (x j)) := by
  rw [MeasureTheory.volume_pi]
  refine (MeasureTheory.Integrable.fintype_prod (f := gaussianGradFactor i)
    (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) fun j ↦ ?_).const_mul _
  by_cases hj : j = i
  · rw [show gaussianGradFactor i j = fun t : ℝ ↦ t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 t
      from funext fun t ↦ by simp [gaussianGradFactor, hj]]
    exact integrable_sq_mul_gaussianPDFReal
  · rw [show gaussianGradFactor i j = ProbabilityTheory.gaussianPDFReal 0 1
      from funext fun t ↦ by simp [gaussianGradFactor, hj]]
    exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

lemma integrable_norm_gradient_gaussianSqrtDensity_sq (n : ℕ) :
    Integrable (fun z ↦ ‖gradient (gaussianSqrtDensity n) z‖ ^ 2) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding,
    show ((fun z ↦ ‖gradient (gaussianSqrtDensity n) z‖ ^ 2) ∘ @WithLp.toLp 2 (Fin n → ℝ)) =
      fun x : Fin n → ℝ ↦ ∑ i : Fin n, (1 / 4 : ℝ) * ∏ j : Fin n, gaussianGradFactor i j (x j)
      from funext (norm_gradient_gaussianSqrtDensity_comp_toLp n)]
  exact integrable_finset_sum_aux _ fun i _ ↦ integrable_gaussian_grad_coord n i

lemma gradEnergy_gaussianSqrtDensity (n : ℕ) :
    gradEnergy (gaussianSqrtDensity n) = (n : ℝ) / 4 := by
  rw [gradEnergy_def, ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  simp_rw [norm_gradient_gaussianSqrtDensity_comp_toLp]
  rw [integral_finset_sum_aux _ fun i _ ↦ integrable_gaussian_grad_coord n i]
  have hterm : ∀ i : Fin n, (∫ x : Fin n → ℝ,
      (1 / 4 : ℝ) * ∏ j : Fin n, gaussianGradFactor i j (x j)) = 1 / 4 := fun i ↦ by
    rw [integral_const_mul,
      MeasureTheory.integral_fintype_prod_volume_eq_prod (gaussianGradFactor i)]
    have hprod : (∏ j : Fin n, ∫ t : ℝ, gaussianGradFactor i j t) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        dsimp [gaussianGradFactor]; split_ifs
        · exact integral_sq_mul_gaussianPDFReal
        · exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [hprod, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Standard Gaussian slab-complement tail bound for unit normal `u` and positive slab half-width
`r`. -/
lemma setIntegral_gaussianSqrtDensity_sq_slab_compl_le {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    ∫ z in {z | r / 4 ≤ |⟪u, z⟫|}, (gaussianSqrtDensity n z) ^ 2 ≤
      2 * Real.exp (-r ^ 2 / 32) := by
  have hn : 0 < n := by
    by_contra h0; obtain rfl := Nat.eq_zero_of_not_pos h0
    rw [Subsingleton.elim u 0, norm_zero] at hu; norm_num at hu
  let i₀ : Fin n := ⟨0, hn⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ u) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj; subst hi hj; simp [hu]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)) horth
  have hbi₀ : b i₀ = u := hb i₀ (Set.mem_singleton i₀)
  let R : ℝ := r / 4
  have hR : 0 ≤ R := by positivity
  rw [← integral_indicator (measurableSet_slabTail u R),
    ← b.measurePreserving_measurableEquiv.symm.integral_comp']
  have hrot : ∀ w : EuclideanSpace ℝ (Fin n),
      ({z : EuclideanSpace ℝ (Fin n) | R ≤ |⟪u, z⟫|}).indicator
        (fun z ↦ (gaussianSqrtDensity n z) ^ 2) (b.measurableEquiv.symm w) =
      ({w : EuclideanSpace ℝ (Fin n) | R ≤ |w i₀|}).indicator
        (fun w ↦ (gaussianSqrtDensity n w) ^ 2) w := fun w ↦ by
    have hinner : ⟪u, b.repr.symm w⟫ = w i₀ := by
      rw [← hbi₀, ← b.repr_apply_apply (b.repr.symm w) i₀, b.repr.apply_symm_apply]
    change ({z : EuclideanSpace ℝ (Fin n) | R ≤ |⟪u, z⟫|}).indicator _ (b.repr.symm w) = _
    by_cases hw : R ≤ |w i₀|
    · rw [Set.indicator_of_mem (by simpa [hinner] using hw), Set.indicator_of_mem hw,
        gaussianSqrtDensity_apply, gaussianSqrtDensity_apply, b.repr.symm.norm_map w]
    · rw [Set.indicator_of_notMem (by simpa [hinner] using hw), Set.indicator_of_notMem hw]
  simp_rw [hrot]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  let gTail : Fin n → ℝ → ℝ := fun i t ↦
    if i = i₀ then ({s : ℝ | R ≤ |s|}).indicator (ProbabilityTheory.gaussianPDFReal 0 1) t
    else ProbabilityTheory.gaussianPDFReal 0 1 t
  have hprod_eq : ∀ x : Fin n → ℝ,
      ({w : EuclideanSpace ℝ (Fin n) | R ≤ |w i₀|}).indicator
        (fun w ↦ (gaussianSqrtDensity n w) ^ 2) (WithLp.toLp 2 x) =
      ∏ i : Fin n, gTail i (x i) := fun x ↦ by
    by_cases hx : x i₀ ∈ {s : ℝ | R ≤ |s|}
    · rw [Set.indicator_of_mem (show WithLp.toLp 2 x ∈ _ from hx),
        gaussianSqrtDensity_sq_eq_prod_pdf]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [gTail, Set.indicator_of_mem hx]
      · simp [gTail, hi]
    · rw [Set.indicator_of_notMem (show WithLp.toLp 2 x ∉ _ from hx)]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [gTail, Set.indicator_of_notMem hx])
  simp_rw [hprod_eq]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod gTail,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    show gTail i₀ = ({s : ℝ | R ≤ |s|}).indicator (ProbabilityTheory.gaussianPDFReal 0 1)
      from funext fun t ↦ by simp [gTail]]
  have herase : (∏ i ∈ Finset.univ.erase i₀, ∫ t : ℝ, gTail i t) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [show gTail i = ProbabilityTheory.gaussianPDFReal 0 1
        from funext fun t ↦ by simp [gTail, Finset.ne_of_mem_erase hi]]
      exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have h1d_meas : MeasurableSet {t : ℝ | R ≤ |t|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  rw [herase, mul_one, integral_indicator h1d_meas,
    show (∫ t in {t : ℝ | R ≤ |t|}, ProbabilityTheory.gaussianPDFReal 0 1 t) =
      (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | R ≤ |t|} by
      rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (setIntegral_nonneg h1d_meas fun t _ ↦
          ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)]]
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have h1d_le : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | R ≤ |t|} ≤
      Real.exp (-R ^ 2 / 2) := by
    calc (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | R ≤ |t|}
        ≤ (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici R ∪ Set.Iic (-R)) :=
          measureReal_mono fun t ht ↦ (le_abs.mp ht).imp id fun h ↦ Set.mem_Iic.mpr (by linarith)
      _ ≤ (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici R) +
            (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-R)) := measureReal_union_le _ _
      _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi R) +
            (ProbabilityTheory.gaussianReal 0 1).real (Set.Iio (-R)) := by
          rw [measureReal_def, measureReal_def, ← Ioi_ae_eq_Ici.measure_eq,
            ← Iio_ae_eq_Iic.measure_eq, ← measureReal_def, ← measureReal_def]
      _ ≤ Real.exp (-R ^ 2 / 2) / 2 + Real.exp (-R ^ 2 / 2) / 2 :=
          add_le_add (Discrepancy.gaussianReal_real_Ioi_le hR)
            (Discrepancy.gaussianReal_real_Iio_neg_le hR)
      _ = Real.exp (-R ^ 2 / 2) := add_halves _
  rw [show -R ^ 2 / 2 = -r ^ 2 / 32 by dsimp [R]; ring] at h1d_le
  linarith [Real.exp_pos (-r ^ 2 / 32)]

/-- Explicit positive constant `C = 2 C₀` in the slab Fisher-cost bound. -/
def slabFisherConst : ℝ := 2 * slabLocalizeConst

lemma slabFisherConst_def : slabFisherConst = 2 * slabLocalizeConst := by rfl

lemma slabFisherConst_pos : 0 < slabFisherConst := mul_pos two_pos slabLocalizeConst_pos

/-- Explicit-constant Fisher cost bound for bounded intersections of symmetric slabs. -/
theorem exists_smooth_compactSupport_slabBody_le {n M : ℕ}
    {v : Fin M → EuclideanSpace ℝ (Fin n)} {r : Fin M → ℝ}
    (hv : ∀ j, ‖v j‖ = 1) (hr : ∀ j, 0 < r j) (hK : Bornology.IsBounded (slabBody v r)) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ z, ψ z ^ 2 = 1) ∧
      tsupport ψ ⊆ slabBody v r ∧
      gradEnergy ψ ≤ (n : ℝ) / 4 +
        slabFisherConst * ∑ j : Fin M, 1 / (r j) ^ 2 * Real.exp (-(r j) ^ 2 / 32) := by
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ :=
    slab_ims_localization_integral hv hr hK (contDiff_gaussianSqrtDensity n)
      (integral_gaussianSqrtDensity_sq n) (integrable_norm_gradient_gaussianSqrtDensity_sq n)
  refine ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5.trans ?_⟩
  rw [gradEnergy_gaussianSqrtDensity n, slabFisherConst_def, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
  have hpos_c : 0 ≤ slabLocalizeConst * (1 / (r j) ^ 2) :=
    mul_nonneg slabLocalizeConst_pos.le (by positivity)
  calc slabLocalizeConst *
        (1 / (r j) ^ 2 * ∫ z in {z | r j / 4 ≤ |⟪v j, z⟫|}, (gaussianSqrtDensity n z) ^ 2)
      = (slabLocalizeConst * (1 / (r j) ^ 2)) *
          ∫ z in {z | r j / 4 ≤ |⟪v j, z⟫|}, (gaussianSqrtDensity n z) ^ 2 := by ring
    _ ≤ (slabLocalizeConst * (1 / (r j) ^ 2)) * (2 * Real.exp (-(r j) ^ 2 / 32)) :=
        mul_le_mul_of_nonneg_left (setIntegral_gaussianSqrtDensity_sq_slab_compl_le (hv j) (hr j))
          hpos_c
    _ = 2 * slabLocalizeConst * (1 / (r j) ^ 2 * Real.exp (-(r j) ^ 2 / 32)) := by ring

/-- Fisher cost of intersecting slabs: there exists an absolute constant `C > 0` such that every
bounded intersection `K = {z ∈ ℝⁿ | ∀ j, |⟪v_j, z⟫| ≤ r_j}` of unit-normal slabs admits a smooth
compactly supported function `ψ` supported in `K` with `∫ ψ² = 1` and gradient energy bounded by
`n / 4 + C ∑_j r_j⁻² exp(-r_j² / 32)`. -/
theorem prop_slabs :
    ∃ C > 0, ∀ (n M : ℕ) (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ),
      (∀ j, ‖v j‖ = 1) → (∀ j, 0 < r j) → Bornology.IsBounded (slabBody v r) →
      ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ z, ψ z ^ 2 = 1) ∧
        tsupport ψ ⊆ slabBody v r ∧
        gradEnergy ψ ≤ (n : ℝ) / 4 +
          C * ∑ j : Fin M, 1 / (r j) ^ 2 * Real.exp (-(r j) ^ 2 / 32) :=
  ⟨slabFisherConst, slabFisherConst_pos, fun _ _ _ _ hv hr hK ↦
    exists_smooth_compactSupport_slabBody_le hv hr hK⟩

end

end Papers.arxiv_2610_00375
