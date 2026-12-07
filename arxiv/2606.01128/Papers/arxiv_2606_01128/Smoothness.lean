module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tehila Dahan, Bassel Hamoud, Roie Reshef,
   Martin Jaggi, Kfir Y. Levy, "Local MixVR: Breaking the Communication-Sample Dependence in
   Distributed Learning", arXiv:2606.01128v1, https://arxiv.org/abs/2606.01128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv
public import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothness implications and auxiliary inequalities (`arXiv:2606.01128v1`, Sections A & C)

This module formalizes Appendix A (implications of random-function `L`-smoothness, unbiasedness
and `L`-smoothness of the expected objective `f(x) = E_{z ∼ D}[f(x; z)]`, bounded smoothness
variance `σ_L ∈ [0, L]`, and Lemma A.1 `lem:smooth-functions`) together with the co-coercivity
identity at a global minimizer, Appendix C auxiliary inequalities (Lemma C.1 `lem:Generic` and
Lemma C.2 `lem:average`), and Hilbert-space variance identities used throughout the proofs.

## Main results

* `Papers.arxiv_2606_01128.hasGradientAt_trueRisk`, `gradient_trueRisk`,
  `lipschitzWith_gradient_trueRisk`: expected objective differentiability, gradient unbiasedness,
  and `L`-smoothness (`main.tex:374`).
* `Papers.arxiv_2606_01128.bounded_smoothness_variance_of_lipschitz`: `eq:Main` implies
  `eq:sigmal` for `σ_L = L ∈ [0, L]` (`main.tex:695-702`).
* `Papers.arxiv_2606_01128.lemma_smooth_functions`: **Lemma A.1** (`lem:smooth-functions`,
  `main.tex:704-719`), `‖∇ f x‖² ≤ 2 L (f x - f xStar)`.
* `Papers.arxiv_2606_01128.cocoercive_at_min`: co-coercivity at a global minimizer.
* `Papers.arxiv_2606_01128.lemma_generic`: **Lemma C.1** (`lem:Generic`, `main.tex:746-763`).
* `Papers.arxiv_2606_01128.lemma_average`: **Lemma C.2** (`lem:average`, `main.tex:765-776`).
* Hilbert norm-squared helpers including `norm_sub_sq_le_two`, `norm_add_sq_le_param`, and
  `avg_norm_sq_sub_eq_add`.
-/

public section

open MeasureTheory Finset InnerProductSpace Cslib.MachineLearning
open scoped RealInnerProductSpace NNReal Gradient

namespace Papers.arxiv_2606_01128

/-! ### Hilbert-space averaging and variance identities -/

section HilbertAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex combination norm-squared identity in an inner-product space:
`‖γ a + (1 - γ) b‖² + γ (1 - γ) ‖a - b‖² = γ ‖a‖² + (1 - γ) ‖b‖²`. -/
theorem norm_sq_convex_comb_add (γ : ℝ) (a b : E) :
    ‖γ • a + (1 - γ) • b‖ ^ 2 + γ * (1 - γ) * ‖a - b‖ ^ 2 =
      γ * ‖a‖ ^ 2 + (1 - γ) * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- Parametric Young inequality for norm squared: for any `c > 0`,
`‖a + b‖² ≤ (1 + c) ‖a‖² + (1 + c⁻¹) ‖b‖²`. -/
theorem norm_add_sq_le_param {c : ℝ} (hc : 0 < c) (a b : E) :
    ‖a + b‖ ^ 2 ≤ (1 + c) * ‖a‖ ^ 2 + (1 + c⁻¹) * ‖b‖ ^ 2 := by
  have h : 0 ≤ ‖(√c) • a - (√c)⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, Real.sq_sqrt hc.le, inv_pow, Real.sq_sqrt hc.le,
    real_inner_smul_left, real_inner_smul_right] at h
  have hsqrt : √c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hmid : 2 * √c * ((√c)⁻¹ * ⟪a, b⟫) = 2 * ⟪a, b⟫ := by field_simp
  rw [norm_add_sq_real]
  linarith

/-- Elementary parallelogram upper bound `‖a + b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. -/
theorem norm_add_sq_le_two (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_sq_le_param (c := 1) zero_lt_one a b
  norm_num at this
  exact this

/-- Elementary difference upper bound `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. -/
theorem norm_sub_sq_le_two (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two a (-b)

/-- Young's inequality in a real inner product space:
`-⟪a, b⟫ ≤ (λ / 2) ‖a‖² + (1 / (2 λ)) ‖b‖²` for `λ > 0`. -/
theorem neg_inner_le_young {lam : ℝ} (hlam : 0 < lam) (a b : E) :
    -⟪a, b⟫ ≤ (lam / 2) * ‖a‖ ^ 2 + (1 / (2 * lam)) * ‖b‖ ^ 2 := by
  have h : 0 ≤ ‖(√lam) • a + (√lam)⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, Real.sq_sqrt hlam.le, inv_pow, Real.sq_sqrt hlam.le,
    real_inner_smul_left, real_inner_smul_right] at h
  have hsqrt : √lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
  have hmid : 2 * √lam * ((√lam)⁻¹ * ⟪a, b⟫) = 2 * ⟪a, b⟫ := by field_simp
  have hinv : (1 : ℝ) / (2 * lam) = lam⁻¹ / 2 := by field_simp
  rw [hinv]
  linarith

/-- Finite variance decomposition around the empirical mean `avg = (1 / M) ∑_i v_i`:
`(1 / M) ∑_i ‖v_i - c‖² = (1 / M) ∑_i ‖v_i - avg‖² + ‖avg - c‖²`. -/
theorem avg_norm_sq_sub_eq_add {M : ℕ} (hM : 0 < M) (v : Fin M → E) (c : E) :
    (M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - c‖ ^ 2 =
      (M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - (M : ℝ)⁻¹ • ∑ j : Fin M, v j‖ ^ 2 +
        ‖(M : ℝ)⁻¹ • ∑ j : Fin M, v j - c‖ ^ 2 := by
  set avg : E := (M : ℝ)⁻¹ • ∑ j : Fin M, v j
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsum_zero : ∑ i : Fin M, (v i - avg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ M avg]
    simp only [avg, smul_smul, mul_inv_cancel₀ hMr, one_smul, sub_self]
  have hexp : ∀ i : Fin M,
      ‖v i - c‖ ^ 2 = ‖v i - avg‖ ^ 2 + 2 * ⟪v i - avg, avg - c⟫ + ‖avg - c‖ ^ 2 := by
    intro i
    have : v i - c = (v i - avg) + (avg - c) := by abel
    rw [this, norm_add_sq_real]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_zero,
    inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hMr, one_mul]

/-- Jensen's inequality for squared norm on uniform averages:
`‖(1 / M) ∑_i v_i‖² ≤ (1 / M) ∑_i ‖v_i‖²`. -/
theorem norm_sq_avg_le {M : ℕ} (hM : 0 < M) (v : Fin M → E) :
    ‖(M : ℝ)⁻¹ • ∑ i : Fin M, v i‖ ^ 2 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i‖ ^ 2 := by
  have h := avg_norm_sq_sub_eq_add hM v 0
  simp only [sub_zero] at h
  have hnonneg : 0 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - (M : ℝ)⁻¹ • ∑ j : Fin M, v j‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Finite variance upper bound: `(1 / M) ∑_i ‖v_i - avg‖² ≤ (1 / M) ∑_i ‖v_i - c‖²`. -/
theorem avg_norm_sq_sub_avg_le {M : ℕ} (hM : 0 < M) (v : Fin M → E) (c : E) :
    (M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - (M : ℝ)⁻¹ • ∑ j : Fin M, v j‖ ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - c‖ ^ 2 := by
  have h := avg_norm_sq_sub_eq_add hM v c
  have hnonneg : 0 ≤ ‖(M : ℝ)⁻¹ • ∑ j : Fin M, v j - c‖ ^ 2 := sq_nonneg _
  linarith

/-- Weighted Jensen's inequality for squared norm: for nonnegative weights `w i` with
`W = ∑_{i ∈ s} w i > 0`, `‖∑_{i ∈ s} w i • v i‖² ≤ W * ∑_{i ∈ s} w i * ‖v i‖²`. -/
theorem norm_sq_sum_smul_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → E)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
  set W := ∑ i ∈ s, w i
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg hw
  by_cases hW : W = 0
  · have hzero : ∀ i ∈ s, w i = 0 := fun i hi =>
      le_antisymm (by
        have hsum : ∑ j ∈ s, w j = 0 := hW
        have hle := Finset.single_le_sum hw hi
        linarith) (hw i hi)
    have hvec : ∑ i ∈ s, w i • v i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hzero i hi]
    simp [hvec, hW]
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW)
    set avg : E := W⁻¹ • ∑ i ∈ s, w i • v i
    have h0 : 0 ≤ ∑ i ∈ s, w i * ‖v i - avg‖ ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    have hexp : ∀ i ∈ s,
        w i * ‖v i - avg‖ ^ 2 =
          w i * ‖v i‖ ^ 2 - 2 * ⟪w i • v i, avg⟫ + w i * ‖avg‖ ^ 2 := fun i _ => by
      rw [norm_sub_sq_real, real_inner_smul_left]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← sum_inner, ← Finset.sum_mul] at h0
    have hinner : ⟪∑ i ∈ s, w i • v i, avg⟫ = W * ‖avg‖ ^ 2 := by
      have : ∑ i ∈ s, w i • v i = W • avg := by
        simp [avg, smul_smul, mul_inv_cancel₀ hW_pos.ne']
      rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hinner] at h0
    have hnorm : ‖∑ i ∈ s, w i • v i‖ ^ 2 = W ^ 2 * ‖avg‖ ^ 2 := by
      have : ∑ i ∈ s, w i • v i = W • avg := by
        simp [avg, smul_smul, mul_inv_cancel₀ hW_pos.ne']
      rw [this, norm_smul, Real.norm_of_nonneg hW_pos.le, mul_pow]
    rw [hnorm]
    nlinarith

/-- Hilbert-space variance identity for Bochner integrals:
`∫ ‖X - ∫ X‖² = ∫ ‖X‖² - ‖∫ X‖²`. -/
theorem integral_norm_sq_sub_integral [CompleteSpace E] {Z : Type*} [MeasurableSpace Z]
    {D : Measure Z} [IsProbabilityMeasure D] {X : Z → E} (hX : MemLp X 2 D) :
    ∫ z, ‖X z - ∫ w, X w ∂D‖ ^ 2 ∂D = (∫ z, ‖X z‖ ^ 2 ∂D) - ‖∫ w, X w ∂D‖ ^ 2 := by
  set m : E := ∫ w, X w ∂D
  have hXint : Integrable X D := hX.integrable one_le_two
  have hsq : Integrable (fun z => ‖X z‖ ^ 2) D := hX.integrable_norm_pow (by norm_num)
  have hinner_int : Integrable (fun z => ⟪X z, m⟫) D := by
    have h1 := (innerSL ℝ m).integrable_comp hXint
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h1
  have hinner_eq : ∫ z, ⟪X z, m⟫ ∂D = ‖m‖ ^ 2 := by
    have h1 := (innerSL ℝ m).integral_comp_comm hXint
    simp only [innerSL_apply_apply, real_inner_comm] at h1
    rw [h1]
    exact real_inner_self_eq_norm_sq m
  have hexp : (fun z => ‖X z - m‖ ^ 2) = fun z => (‖X z‖ ^ 2 - 2 * ⟪X z, m⟫) + ‖m‖ ^ 2 := by
    ext z; exact norm_sub_sq_real (X z) m
  have hsub_int : Integrable (fun z => ‖X z‖ ^ 2 - 2 * ⟪X z, m⟫) D :=
    hsq.sub (hinner_int.const_mul 2)
  rw [hexp, integral_add hsub_int (integrable_const _),
    integral_sub hsq (hinner_int.const_mul 2), integral_const_mul, hinner_eq,
    integral_const, probReal_univ, one_smul]
  ring

end HilbertAux

/-! ### Section A: Smoothness and Lemma A.1 (`lem:smooth-functions`) -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Quadratic upper bound for an `L`-smooth function** (gradient form of
`CslibFrontier`'s `image_le_of_lipschitzWith_hasFDerivAt`). -/
theorem image_le_of_lipschitzWith_gradient {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f)) (x y : E) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  have hfd : ∀ u, HasFDerivAt f (toDual ℝ E (∇ f u)) u := fun u =>
    hasGradientAt_iff_hasFDerivAt.1 (hf u).hasGradientAt
  have hLip' : LipschitzWith L (fun u => toDual ℝ E (∇ f u)) := by
    simpa [Function.comp_def] using (toDual ℝ E).isometry.lipschitzWith.comp hLip
  have h := image_le_of_lipschitzWith_hasFDerivAt hfd hLip' x y
  rwa [toDual_apply_apply] at h

/-- **Lemma A.1 (`lem:smooth-functions`, `main.tex:704-719`)**:
If `f : E → ℝ` is `L`-smooth with global minimizer `xStar`, then for every `x : E`,
`‖∇ f x‖² ≤ 2 L (f x - f xStar)`. -/
theorem lemma_smooth_functions {f : E → ℝ} {L : ℝ≥0} {xStar : E}
    (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f))
    (hmin : ∀ y, f xStar ≤ f y) (x : E) :
    ‖∇ f x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f xStar) := by
  set g : E → ℝ := fun y => f y - f xStar
  have hgd : ∀ u, HasFDerivAt g (toDual ℝ E (∇ f u)) u := fun u =>
    (hasGradientAt_iff_hasFDerivAt.1 (hf u).hasGradientAt).sub_const (f xStar)
  have hLip' : LipschitzWith L (fun u => toDual ℝ E (∇ f u)) := by
    simpa [Function.comp_def] using (toDual ℝ E).isometry.lipschitzWith.comp hLip
  have hg0 : ∀ u, 0 ≤ g u := fun u => sub_nonneg.2 (hmin u)
  have h := norm_sq_le_of_lipschitzWith_hasFDerivAt hgd hLip' hg0 x
  rwa [LinearIsometryEquiv.norm_map] at h

/-- **Co-coercivity at a global minimizer** (standard consequence of convexity + `L`-smoothness):
for convex `L`-smooth `f` (`L > 0`) with global minimizer `xStar`,
`f x - f xStar + (1 / (2 L)) ‖∇ f x‖² ≤ ⟪∇ f x, x - xStar⟫`. -/
theorem cocoercive_at_min {f : E → ℝ} {L : ℝ≥0} {xStar : E}
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hLip : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y) (x : E) :
    f x - f xStar + (2 * (L : ℝ))⁻¹ * ‖∇ f x‖ ^ 2 ≤ ⟪∇ f x, x - xStar⟫ := by
  -- Apply Lemma A.1 to the auxiliary `L`-smooth function `h(u) = f(u) - ⟪∇ f x, u⟫`,
  -- whose global minimizer is `x` by convexity of `f`.
  set h : E → ℝ := fun u => f u - ⟪∇ f x, u⟫
  have hh_diff : Differentiable ℝ h :=
    hf.sub ((innerSL ℝ (∇ f x)).differentiable)
  have hh_grad : ∀ u, HasGradientAt h (∇ f u - ∇ f x) u := fun u => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hasGradientAt_iff_hasFDerivAt.1 (hf u).hasGradientAt
    have h2 : HasFDerivAt (fun v => ⟪∇ f x, v⟫) (toDual ℝ E (∇ f x)) u := by
      have hfd := (innerSL ℝ (∇ f x)).hasFDerivAt (x := u)
      have heq : innerSL ℝ (∇ f x) = toDual ℝ E (∇ f x) := by
        ext v; simp [innerSL_apply_apply]
      rwa [← heq]
    have hsub := h1.sub h2
    rwa [← map_sub] at hsub
  have hh_grad_eq : ∇ h = fun u => ∇ f u - ∇ f x := gradient_eq hh_grad
  have hh_Lip : LipschitzWith L (∇ h) := by
    rw [hh_grad_eq]
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hLip.dist_le_mul u v
  have hh_min : ∀ u, h x ≤ h u := fun u => by
    have hcx := hconv.add_inner_le_of_hasGradientAt (Set.mem_univ x) (Set.mem_univ u)
      (hf x).hasGradientAt
    simp only [h]
    rw [inner_sub_right] at hcx
    linarith
  have hgrad_min : ∇ f xStar = 0 := by
    have h0 : ‖∇ f xStar‖ ^ 2 ≤ 2 * (L : ℝ) * (f xStar - f xStar) :=
      lemma_smooth_functions hf hLip hmin xStar
    simp only [sub_self, mul_zero] at h0
    have : ‖∇ f xStar‖ = 0 := by nlinarith [norm_nonneg (∇ f xStar)]
    exact norm_eq_zero.1 this
  have hbound := lemma_smooth_functions hh_diff hh_Lip hh_min xStar
  simp only [hh_grad_eq, hgrad_min, zero_sub, norm_neg, h] at hbound
  have hsub : f xStar - ⟪∇ f x, xStar⟫ - (f x - ⟪∇ f x, x⟫) =
      ⟪∇ f x, x - xStar⟫ - (f x - f xStar) := by
    rw [inner_sub_right]; ring
  rw [hsub] at hbound
  have h2L : 0 < 2 * (L : ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ h2L]
  have hmul : 2 * (L : ℝ) * (f x - f xStar + (2 * (L : ℝ))⁻¹ * ‖∇ f x‖ ^ 2) =
      2 * (L : ℝ) * (f x - f xStar) + ‖∇ f x‖ ^ 2 := by
    field_simp
  linarith

section ExpectedObjective

variable {Z : Type*} [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Under random-function `L`-smoothness (`eq:Main`) and `L²` integrability of the stochastic
gradient at a single basepoint `x₀`, the stochastic gradient at every `x` lies in `L²(D)`. -/
theorem memLp_stochGrad_of_lipschitz {D : Measure Z} [IsProbabilityMeasure D]
    {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ : E}
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D) (x : E) :
    MemLp (fun z => ∇ (fun u => f_stoch u z) x) 2 D := by
  have hm : AEStronglyMeasurable (fun z => ∇ (fun u => f_stoch u z) x) D :=
    (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hdom : MemLp (fun z => ‖∇ (fun u => f_stoch u z) x₀‖ + (L : ℝ) * ‖x - x₀‖) 2 D :=
    hg0.norm.add (memLp_const _)
  refine hdom.mono' hm (Filter.Eventually.of_forall fun z => ?_)
  have hdist : ‖∇ (fun u => f_stoch u z) x - ∇ (fun u => f_stoch u z) x₀‖ ≤
      (L : ℝ) * ‖x - x₀‖ := by
    simpa [dist_eq_norm] using (hLip z).dist_le_mul x x₀
  calc ‖∇ (fun u => f_stoch u z) x‖
      = ‖∇ (fun u => f_stoch u z) x₀ +
          (∇ (fun u => f_stoch u z) x - ∇ (fun u => f_stoch u z) x₀)‖ := by abel_nf
    _ ≤ ‖∇ (fun u => f_stoch u z) x₀‖ +
          ‖∇ (fun u => f_stoch u z) x - ∇ (fun u => f_stoch u z) x₀‖ := norm_add_le _ _
    _ ≤ ‖∇ (fun u => f_stoch u z) x₀‖ + (L : ℝ) * ‖x - x₀‖ := by linarith

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Under random-function `L`-smoothness (`eq:Main`) and integrability at a single point `x₀`,
`z ↦ f_stoch x z` is `D`-integrable at every `x : E`. -/
theorem integrable_stochLoss_of_lipschitz {D : Measure Z} [IsProbabilityMeasure D]
    {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ : E}
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D) (x : E) :
    Integrable (fun z => f_stoch x z) D := by
  have hm : AEStronglyMeasurable (fun z => f_stoch x z) D :=
    (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hg0_int : Integrable (fun z => ‖∇ (fun u => f_stoch u z) x₀‖) D :=
    (hg0.integrable one_le_two).norm
  have hdom : Integrable (fun z => |f_stoch x₀ z| + ‖∇ (fun u => f_stoch u z) x₀‖ * ‖x - x₀‖ +
      (L : ℝ) / 2 * ‖x - x₀‖ ^ 2) D :=
    (hf0.abs.add (hg0_int.mul_const _)).add (integrable_const _)
  refine hdom.mono' hm (Filter.Eventually.of_forall fun z => ?_)
  have hub := image_le_of_lipschitzWith_gradient (hdiff z) (hLip z) x₀ x
  have hcs1 : |⟪∇ (fun u => f_stoch u z) x₀, x - x₀⟫| ≤
      ‖∇ (fun u => f_stoch u z) x₀‖ * ‖x - x₀‖ := abs_real_inner_le_norm _ _
  have h1 : f_stoch x z ≤ |f_stoch x₀ z| + ‖∇ (fun u => f_stoch u z) x₀‖ * ‖x - x₀‖ +
      (L : ℝ) / 2 * ‖x - x₀‖ ^ 2 := by
    linarith [le_abs_self (f_stoch x₀ z), (abs_le.1 hcs1).2]
  have hneg_diff : Differentiable ℝ (fun u => -f_stoch u z) := (hdiff z).neg
  have hneg_grad : ∇ (fun u => -f_stoch u z) = fun u => -∇ (fun u => f_stoch u z) u := by
    refine gradient_eq fun u => ?_
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (hasGradientAt_iff_hasFDerivAt.1 (hdiff z u).hasGradientAt).neg
  have hneg_Lip : LipschitzWith L (∇ (fun u => -f_stoch u z)) := by
    rw [hneg_grad]
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have h := (hLip z).dist_le_mul u v
    rw [dist_eq_norm, dist_eq_norm] at h ⊢
    have heq : -∇ (fun w => f_stoch w z) u - -∇ (fun w => f_stoch w z) v =
        -(∇ (fun w => f_stoch w z) u - ∇ (fun w => f_stoch w z) v) := by abel
    rwa [heq, norm_neg]
  have hneg_ub := image_le_of_lipschitzWith_gradient hneg_diff hneg_Lip x₀ x
  rw [hneg_grad, inner_neg_left] at hneg_ub
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (f_stoch x₀ z), (abs_le.1 hcs1).1]
  · exact h1

/-- **Differentiability and gradient unbiasedness of `f(x) = E_{z ∼ D}[f(x; z)]`**:
under random-function `L`-smoothness (`eq:Main`), `trueRisk f_stoch D` has gradient
`∫ z, ∇ (f_stoch · z) x ∂D` at every `x : E`. -/
theorem hasGradientAt_trueRisk {D : Measure Z} [IsProbabilityMeasure D]
    {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ : E}
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D) (x : E) :
    HasGradientAt (trueRisk f_stoch D) (∫ z, ∇ (fun u => f_stoch u z) x ∂D) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf_eq : trueRisk f_stoch D = fun u => ∫ z, f_stoch u z ∂D := by
    ext u; exact trueRisk_def f_stoch D u
  rw [hf_eq]
  have hs : Metric.ball x 1 ∈ nhds x := Metric.ball_mem_nhds x zero_lt_one
  have hF_meas : ∀ᶠ u in nhds x, AEStronglyMeasurable (fun z => f_stoch u z) D :=
    Filter.Eventually.of_forall fun u =>
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hF_int : Integrable (fun z => f_stoch x z) D :=
    integrable_stochLoss_of_lipschitz hf_meas hdiff hLip hf0 hg0 x
  set F' : E → Z → E →L[ℝ] ℝ := fun u z => toDual ℝ E (∇ (fun w => f_stoch w z) u)
  have hF'_meas : AEStronglyMeasurable (F' x) D :=
    (toDual ℝ E).continuous.comp_aestronglyMeasurable
      (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hbound_int : Integrable (fun z => ‖∇ (fun w => f_stoch w z) x‖ + (L : ℝ)) D :=
    ((memLp_stochGrad_of_lipschitz hg_meas hLip hg0 x).integrable one_le_two).norm.add
      (integrable_const _)
  have hbound : ∀ᵐ z ∂D, ∀ u ∈ Metric.ball x 1,
      ‖F' u z‖ ≤ ‖∇ (fun w => f_stoch w z) x‖ + (L : ℝ) :=
    Filter.Eventually.of_forall fun z u hu => by
      simp only [F', LinearIsometryEquiv.norm_map]
      have hdist : ‖∇ (fun w => f_stoch w z) u - ∇ (fun w => f_stoch w z) x‖ ≤
          (L : ℝ) * ‖u - x‖ := by
        simpa [dist_eq_norm] using (hLip z).dist_le_mul u x
      have hu1 : ‖u - x‖ ≤ 1 := by
        have := Metric.mem_ball.1 hu
        rw [dist_eq_norm] at this
        exact this.le
      have hmul : (L : ℝ) * ‖u - x‖ ≤ (L : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hu1 (NNReal.coe_nonneg L)
      calc ‖∇ (fun w => f_stoch w z) u‖
          = ‖∇ (fun w => f_stoch w z) x +
              (∇ (fun w => f_stoch w z) u - ∇ (fun w => f_stoch w z) x)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith
  have hdiff_ae : ∀ᵐ z ∂D, ∀ u ∈ Metric.ball x 1, HasFDerivAt (fun w => f_stoch w z) (F' u z) u :=
    Filter.Eventually.of_forall fun z u _ =>
      hasGradientAt_iff_hasFDerivAt.1 (hdiff z u).hasGradientAt
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff_ae
  have hgx_int : Integrable (fun z => ∇ (fun w => f_stoch w z) x) D :=
    (memLp_stochGrad_of_lipschitz hg_meas hLip hg0 x).integrable one_le_two
  have hcomm : ∫ z, F' x z ∂D = toDual ℝ E (∫ z, ∇ (fun w => f_stoch w z) x ∂D) :=
    (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hgx_int
  rwa [hcomm] at hfd

/-- Differentiability of `f = trueRisk f_stoch D`. -/
theorem differentiable_trueRisk {D : Measure Z} [IsProbabilityMeasure D]
    {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ : E}
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D) :
    Differentiable ℝ (trueRisk f_stoch D) := fun x =>
  (hasGradientAt_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0 x).differentiableAt

/-- Unbiasedness of the stochastic gradient:
`∇ (trueRisk f_stoch D) x = ∫ z, ∇ (f_stoch · z) x ∂D`. -/
theorem gradient_trueRisk {D : Measure Z} [IsProbabilityMeasure D]
    {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ : E}
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D) (x : E) :
    ∇ (trueRisk f_stoch D) x = ∫ z, ∇ (fun u => f_stoch u z) x ∂D :=
  (hasGradientAt_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0 x).gradient

/-- **Implied `L`-smoothness of the expected objective (`main.tex:374`)**:
random-function `L`-smoothness (`eq:Main`) implies `trueRisk f_stoch D` is `L`-smooth. -/
theorem lipschitzWith_gradient_trueRisk {D : Measure Z} [IsProbabilityMeasure D]
    {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ : E}
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D) :
    LipschitzWith L (∇ (trueRisk f_stoch D)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm,
    gradient_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0 x,
    gradient_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0 y]
  have hx := (memLp_stochGrad_of_lipschitz hg_meas hLip hg0 x).integrable one_le_two
  have hy := (memLp_stochGrad_of_lipschitz hg_meas hLip hg0 y).integrable one_le_two
  rw [← integral_sub hx hy]
  calc ‖∫ z, (∇ (fun u => f_stoch u z) x - ∇ (fun u => f_stoch u z) y) ∂D‖
      ≤ ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (fun u => f_stoch u z) y‖ ∂D :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _z, (L : ℝ) * ‖x - y‖ ∂D := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun z => ?_)
        simpa [dist_eq_norm] using (hLip z).dist_le_mul x y
    _ = (L : ℝ) * ‖x - y‖ := by simp [integral_const, probReal_univ]

/-- **Section A (`main.tex:695-702`)**: random-function `L`-smoothness (`eq:Main`) implies
bounded smoothness variance (`eq:sigmal`) with `σ_L = L ∈ [0, L]`. -/
theorem bounded_smoothness_variance_of_lipschitz {D : Measure Z} [IsProbabilityMeasure D]
    {f_stoch : E → Z → ℝ} {L : ℝ≥0} {x₀ : E}
    (hf_meas : Measurable (Function.uncurry f_stoch))
    (hg_meas : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x))
    (hdiff : ∀ z, Differentiable ℝ (fun u => f_stoch u z))
    (hLip : ∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x))
    (hf0 : Integrable (fun z => f_stoch x₀ z) D)
    (hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D) (x y : E) :
    ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
        (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
      (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
  have hx := memLp_stochGrad_of_lipschitz hg_meas hLip hg0 x
  have hy := memLp_stochGrad_of_lipschitz hg_meas hLip hg0 y
  set X : Z → E := fun z => ∇ (fun u => f_stoch u z) x - ∇ (fun u => f_stoch u z) y
  have hX : MemLp X 2 D := hx.sub hy
  have hmean : ∫ z, X z ∂D = ∇ (trueRisk f_stoch D) x - ∇ (trueRisk f_stoch D) y := by
    rw [integral_sub (hx.integrable one_le_two) (hy.integrable one_le_two),
      gradient_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0 x,
      gradient_trueRisk hf_meas hg_meas hdiff hLip hf0 hg0 y]
  have hre : ∀ z,
      (∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
        (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y) = X z - ∫ w, X w ∂D := by
    intro z; rw [hmean]; simp only [X]; abel
  simp_rw [hre]
  rw [integral_norm_sq_sub_integral hX]
  have hnonneg : 0 ≤ ‖∫ w, X w ∂D‖ ^ 2 := sq_nonneg _
  have hle : ∫ z, ‖X z‖ ^ 2 ∂D ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
    calc ∫ z, ‖X z‖ ^ 2 ∂D
        ≤ ∫ _z, (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 ∂D := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun z => ?_)
          have hdist : ‖X z‖ ≤ (L : ℝ) * ‖x - y‖ := by
            simpa [X, dist_eq_norm] using (hLip z).dist_le_mul x y
          calc ‖X z‖ ^ 2 ≤ ((L : ℝ) * ‖x - y‖) ^ 2 := by gcongr
            _ = (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by ring
      _ = (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by simp [integral_const, probReal_univ]
  linarith

end ExpectedObjective

end Smoothness

/-! ### Section C: Auxiliary inequalities (`lem:Generic` and `lem:average`) -/

section AuxiliaryInequalities

/-- Parameterized self-bounding inequality: if `0 ≤ ρ < 1` and for every `t ∈ {1, ..., T}`,
`A t ≤ B + (ρ / T) ∑_{τ=1}^T A τ`, then `A t ≤ B / (1 - ρ)` for every `t ∈ {1, ..., T}`. -/
theorem lemma_generic_factor {T : ℕ} {A : ℕ → ℝ} {B ρ : ℝ} (hT : 1 ≤ T) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1)
    (hrec : ∀ t ∈ Finset.Icc 1 T, A t ≤ B + (ρ / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, A τ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    A t ≤ B / (1 - ρ) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set S := ∑ τ ∈ Finset.Icc 1 T, A τ
  have hsum : S ≤ (T : ℝ) * B + ρ * S := by
    have h1 := Finset.sum_le_sum hrec
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    have hmul : (T : ℝ) * (B + ρ / (T : ℝ) * S) = (T : ℝ) * B + ρ * S := by
      field_simp
    linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ
  have hS : S ≤ (T : ℝ) * B / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ]
    linarith
  have hstep := hrec t ht
  have hdiv : ρ / (T : ℝ) * S ≤ ρ / (T : ℝ) * ((T : ℝ) * B / (1 - ρ)) :=
    mul_le_mul_of_nonneg_left hS (div_nonneg hρ0 hTpos.le)
  have hsimp : B + ρ / (T : ℝ) * ((T : ℝ) * B / (1 - ρ)) = B / (1 - ρ) := by
    field_simp
    ring
  linarith

/-- **Lemma C.1 (`lem:Generic`, `main.tex:746-763`)**:
If `A t ≤ B + (1 / (2 T)) ∑_{τ=1}^T A τ` for every `t ∈ {1, ..., T}`, then `A t ≤ 2 B` for
every `t ∈ {1, ..., T}`. -/
theorem lemma_generic {T : ℕ} {A : ℕ → ℝ} {B : ℝ} (hT : 1 ≤ T)
    (hrec : ∀ t ∈ Finset.Icc 1 T, A t ≤ B + (1 / (2 * (T : ℝ))) * ∑ τ ∈ Finset.Icc 1 T, A τ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    A t ≤ 2 * B := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set S := ∑ τ ∈ Finset.Icc 1 T, A τ
  have hsum : S ≤ (T : ℝ) * B + (1 / 2 : ℝ) * S := by
    have h1 := Finset.sum_le_sum hrec
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    have hmul : (T : ℝ) * (B + 1 / (2 * (T : ℝ)) * S) = (T : ℝ) * B + 1 / 2 * S := by
      field_simp
    linarith
  have hS : S ≤ 2 * (T : ℝ) * B := by linarith
  have hstep := hrec t ht
  have hmul2 : 1 / (2 * (T : ℝ)) * S ≤ 1 / (2 * (T : ℝ)) * (2 * (T : ℝ) * B) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have hsimp : 1 / (2 * (T : ℝ)) * (2 * (T : ℝ) * B) = B := by field_simp
  linarith

/-- **Lemma C.2 (`lem:average`, `main.tex:765-776`)**:
For convex `f : E → ℝ`, `x̄_t = (1 / M) ∑_i x̄_t^(i)`, `Δ_t = f(x̄_t) - f(xStar)`, and
`Δ_t^(i) = f(x̄_t^(i)) - f(xStar)`, we have `Δ_t ≤ (1 / M) ∑_i Δ_t^(i)`. -/
theorem lemma_average {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {M : ℕ} (hM : 0 < M)
    (hconv : ConvexOn ℝ Set.univ f) (bx : Fin M → E) (xStar : E) :
    f ((M : ℝ)⁻¹ • ∑ i : Fin M, bx i) - f xStar ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M, (f (bx i) - f xStar) := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsum1 : ∑ _i : Fin M, (M : ℝ)⁻¹ = 1 := by
    simp [hMr]
  have hjensen : f (∑ i : Fin M, (M : ℝ)⁻¹ • bx i) ≤ ∑ i : Fin M, (M : ℝ)⁻¹ * f (bx i) := by
    simpa only [smul_eq_mul] using
      hconv.map_sum_le (t := Finset.univ) (w := fun _ => (M : ℝ)⁻¹) (p := bx)
        (fun _ _ => by positivity) hsum1 (fun _ _ => Set.mem_univ _)
  rw [← Finset.smul_sum, ← Finset.mul_sum] at hjensen
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hMr, one_mul]
  linarith

end AuxiliaryInequalities

end Papers.arxiv_2606_01128
