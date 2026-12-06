module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Alexa, "The Discrete Harmonic Center
   of a Quadrilateral", arXiv:2609.00917, https://arxiv.org/abs/2609.00917. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2609_00917.HigherDimPolytopes

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cofactor, Ridge, and Jensen-Equality Identities on `(d + 2)`-Polytopes

Support infrastructure for `strictConvexOn_optStarPolytopeEnergy`
(`HigherDimPolytopeUniqueness.lean`), under standard Lean axioms:

* Minimum dimension `2 ≤ d` of a `BoundaryCycle`, base cofactor inner-product identities for
  `coneDet`, Jensen-equality gradient transfer across arbitrary boundary data
  (`jensen_eq_transfers_to_all`), interior positive convex combinations
  (`exists_pos_convex_comb_of_interior`), ridge-partner vertex non-membership
  (`partner_missed_mem`), and ridge-determinant decompositions
  (`inner_baseCofactor_eq_sum_ridgeDet`, `ridgeDet_partner_eq_neg`).

## Main declarations

* `Papers.arxiv_2609_00917.two_le_of_boundaryCycle`
* `Papers.arxiv_2609_00917.jensen_eq_transfers_to_all`
* `Papers.arxiv_2609_00917.exists_pos_convex_comb_of_interior`
* `Papers.arxiv_2609_00917.partner_missed_mem`
* `Papers.arxiv_2609_00917.ridgeMatrix`
* `Papers.arxiv_2609_00917.inner_baseCofactor_eq_sum_ridgeDet`
* `Papers.arxiv_2609_00917.beta_eq_ratio_mul_alpha`

## Source correspondence

* `rippa_insertion.tex` (Section 9, Discussion line `889`): polyhedral cofactor and Jensen-equality
  lemmas underlying strict convexity of `optStarPolytopeEnergy`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_00917

/-- Any non-empty `BoundaryCycle d V` forces `2 ≤ d` (since `0`-ridges have trivial permutations
and cannot reverse orientation). -/
theorem two_le_of_boundaryCycle {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) : 2 ≤ d := by
  by_contra hlt
  have hd1 : d = 1 := by have := NeZero.pos d; omega
  subst hd1
  have hs := C.partner_sign (⟨0, C.numFacets_pos⟩, 0)
  have hperm : C.perm (⟨0, C.numFacets_pos⟩, 0) = 1 := Equiv.ext fun i ↦ i.elim0
  rw [hperm] at hs
  simp [Fin.eq_zero] at hs

private lemma local_adjugate_mulVec_ones {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets) :
    WithLp.toLp 2 ((coneEdgeMatrix C x k).adjugate *ᵥ fun _ ↦ (1 : ℝ)) = baseCofactor C k := by
  ext l
  simp only [baseCofactor_apply, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  let Mx := (coneEdgeMatrix C x k).updateCol l (fun _ ↦ (1 : ℝ))
  let M0 := (coneEdgeMatrix C 0 k).updateCol l (fun _ ↦ (1 : ℝ))
  let U : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun c' c ↦ if c' = c then 1 else if c' = l then x c else 0
  have hprod : Mx * U = M0 := by
    ext j c
    rw [Matrix.mul_apply]
    by_cases hcl : c = l
    · subst hcl
      have hcol : ∀ c' : Fin d, Mx j c' * U c' c = if c' = c then 1 else 0 := fun c' ↦ by
        by_cases hc' : c' = c
        · subst hc'; simp [Mx, U]
        · simp [U, hc']
      rw [Finset.sum_congr rfl fun c' _ ↦ hcol c']
      simp [M0]
    · have hcol : ∀ c' : Fin d, Mx j c' * U c' c =
          (if c' = c then V (C.facets k j) c - x c else 0) +
            (if c' = l then x c else 0) := fun c' ↦ by
        by_cases hc' : c' = c
        · subst hc'; simp [Mx, U, coneEdgeMatrix_apply, hcl]
        · by_cases hl' : c' = l
          · subst hl'; simp [Mx, U, Ne.symm hcl]
          · simp [U, hc', hl']
      rw [Finset.sum_congr rfl fun c' _ ↦ hcol c', Finset.sum_add_distrib]
      simp [M0, coneEdgeMatrix_apply, hcl]
  let σ : Equiv.Perm (Fin d) := Equiv.swap 0 l
  let U' := U.submatrix σ σ
  have htri : U'.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := hij.ne.symm
    have hi0 : i ≠ 0 := fun h0 ↦ by rw [h0] at hij; exact Fin.not_lt_zero _ hij
    have hσne : σ i ≠ σ j := σ.injective.ne hne
    have hσl : σ i ≠ l := fun h ↦ hi0 (σ.injective (by simpa [σ] using h))
    simp [U', U, hσne, hσl]
  have hdetU' : U'.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U', U]
  have hdetU : U.det = 1 := by
    rw [← Matrix.det_reindex_self σ U]; exact hdetU'
  have hdet : (Mx * U).det = M0.det := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hdetU, mul_one] at hdet
  exact hdet

private lemma local_gradNum_eq_sub_smul {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) :
    gradNum C x u f k = gradNum C x 0 f k - u • baseCofactor C k := by
  rw [← local_adjugate_mulVec_ones C x k]; ext l
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradNum_apply]
  have hvec : (fun j ↦ f (C.facets k j) - u) =
      (fun j ↦ f (C.facets k j) - 0) - u • (fun _ ↦ (1 : ℝ)) := by ext j; simp
  rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul]; rfl

/-- Signed cone determinant `coneDet C x k` equals `⟪V (C.facets k 0) - x, baseCofactor C k⟫`. -/
theorem coneDet_eq_inner_baseCofactor {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets) :
    coneDet C x k = ⟪V (C.facets k 0) - x, baseCofactor C k⟫ := by
  have hmul :
      (coneEdgeMatrix C x k * (coneEdgeMatrix C x k).adjugate) *ᵥ (fun _ : Fin d ↦ (1 : ℝ)) =
      coneDet C x k • (fun _ : Fin d ↦ (1 : ℝ)) := by
    rw [Matrix.mul_adjugate, coneDet_def, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h0 := congrFun hmul 0
  rw [← Matrix.mulVec_mulVec] at h0
  have hvec := local_adjugate_mulVec_ones C x k
  have hdot : (coneEdgeMatrix C x k *ᵥ ((coneEdgeMatrix C x k).adjugate *ᵥ fun _ ↦ (1 : ℝ))) 0 =
      ⟪V (C.facets k 0) - x, baseCofactor C k⟫ := by
    rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : baseCofactor C k c = ((coneEdgeMatrix C x k).adjugate *ᵥ fun _ ↦ (1 : ℝ)) c :=
      congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w c) hvec |>.symm
    change coneEdgeMatrix C x k 0 c * ((coneEdgeMatrix C x k).adjugate *ᵥ fun _ ↦ (1 : ℝ)) c =
      RCLike.re (star (baseCofactor C k c) * (V (C.facets k 0) c - x c))
    rw [coneEdgeMatrix_apply, ← hc, RCLike.re_to_real, star_trivial, mul_comm]
  rw [hdot] at h0
  simpa using h0.symm

/-- Affine directional derivative formula for `coneDet`:
`coneDet C (x + t • v) k = coneDet C x k - t * ⟪v, baseCofactor C k⟫`. -/
theorem coneDet_add_smul {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) (k : Fin C.numFacets) :
    coneDet C (x + t • v) k = coneDet C x k - t * ⟪v, baseCofactor C k⟫ := by
  rw [coneDet_eq_inner_baseCofactor, coneDet_eq_inner_baseCofactor,
    show V (C.facets k 0) - (x + t • v) = (V (C.facets k 0) - x) - t • v by abel,
    inner_sub_left, real_inner_smul_left]

/-- Weighted sum identity for `coneDet C (V i) k` over all vertices. -/
theorem coneDet_sum_weights {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (w : Fin (d + 2) → ℝ) (k : Fin C.numFacets) :
    ∑ i : Fin (d + 2), w i * coneDet C (V i) k =
      (∑ i : Fin (d + 2), w i) * coneDet C 0 k -
        ⟪∑ i : Fin (d + 2), w i • V i, baseCofactor C k⟫ := by
  have h1 : ∀ i, coneDet C (V i) k = coneDet C 0 k - ⟪V i, baseCofactor C k⟫ := fun i ↦ by
    rw [coneDet_eq_inner_baseCofactor, coneDet_eq_inner_baseCofactor, sub_zero, inner_sub_left]
  simp_rw [h1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  rw [real_inner_comm, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, real_inner_smul_right]

/-- Affine-combination identity for `coneDet`: for weights summing to `1`,
`coneDet C (∑ i, w i • V i) k = ∑ i, w i * coneDet C (V i) k`. -/
theorem coneDet_convex_comb {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    {w : Fin (d + 2) → ℝ} (hw : ∑ i : Fin (d + 2), w i = 1) (k : Fin C.numFacets) :
    coneDet C (∑ i : Fin (d + 2), w i • V i) k = ∑ i : Fin (d + 2), w i * coneDet C (V i) k := by
  rw [coneDet_sum_weights C, hw, one_mul, coneDet_eq_inner_baseCofactor C,
    coneDet_eq_inner_baseCofactor C, sub_zero, inner_sub_left]

/-- `coneDet C (V (C.facets k j)) k = 0` for every vertex `C.facets k j` of facet `k`. -/
theorem coneDet_eq_zero_of_mem_facets {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    {k : Fin C.numFacets} {j : Fin d} : coneDet C (V (C.facets k j)) k = 0 := by
  rw [coneDet_def]
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  subst hd'
  rw [Matrix.det_succ_row _ j]
  exact Finset.sum_eq_zero fun c _ ↦ by simp [coneEdgeMatrix_apply]

/-- A nondegenerate cone determinant `coneDet C x k ≠ 0` implies `baseCofactor C k ≠ 0`. -/
theorem baseCofactor_ne_zero_of_coneDet_ne_zero {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    {x : EuclideanSpace ℝ (Fin d)} {k : Fin C.numFacets} (hdet : coneDet C x k ≠ 0) :
    baseCofactor C k ≠ 0 := fun h0 ↦ by
  have := coneDet_eq_inner_baseCofactor C x k
  rw [h0, inner_zero_right] at this
  exact hdet this

private lemma riesz_of_affineMap {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ∃ a : EuclideanSpace ℝ (Fin d), ∀ x : EuclideanSpace ℝ (Fin d), L x = ⟪a, x⟫ + L 0 := by
  refine ⟨WithLp.toLp 2 (fun j : Fin d ↦ L.linear (EuclideanSpace.single j 1)), fun x ↦ ?_⟩
  have hx : x = ∑ j : Fin d, x j • EuclideanSpace.single j 1 := by ext i; simp [Pi.single_apply]
  have hmap : L x - L 0 = L.linear x := by
    simpa only [vsub_eq_sub, sub_zero] using (L.linear_apply_vsub x 0).symm
  have hlin : L.linear x = ∑ j : Fin d, x j * L.linear (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hx]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]; linarith

private lemma gradNum_linear {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (u₁ u₂ : ℝ) (f₁ f₂ : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) :
    gradNum C x (u₁ + u₂) (f₁ + f₂) k = gradNum C x u₁ f₁ k + gradNum C x u₂ f₂ k := by
  ext c; simp only [gradNum_apply, PiLp.add_apply, Pi.add_apply]
  have hvec : (fun j ↦ f₁ (C.facets k j) + f₂ (C.facets k j) - (u₁ + u₂)) =
      (fun j ↦ f₁ (C.facets k j) - u₁) + (fun j ↦ f₂ (C.facets k j) - u₂) := by
    ext j; simp; ring
  rw [hvec, Matrix.mulVec_add]; rfl

private lemma gradNum_smul {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (c u : ℝ) (f : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) :
    gradNum C x (c * u) (c • f) k = c • gradNum C x u f k := by
  ext l; simp only [gradNum_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]
  have hvec : (fun j ↦ c * f (C.facets k j) - c * u) = c • (fun j ↦ f (C.facets k j) - u) := by
    ext j; simp [mul_sub]
  rw [hvec, Matrix.mulVec_smul]; rfl

private lemma optStarPolytopeValue_add {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (f₁ f₂ : Fin (d + 2) → ℝ) :
    optStarPolytopeValue C x (f₁ + f₂) =
      optStarPolytopeValue C x f₁ + optStarPolytopeValue C x f₂ := by
  simp only [optStarPolytopeValue_def, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hadd := gradNum_linear C x 0 0 f₁ f₂ k
  rw [add_zero] at hadd
  rw [hadd, inner_add_right, add_div]

private lemma optStarPolytopeValue_smul {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) (f : Fin (d + 2) → ℝ) :
    optStarPolytopeValue C x (c • f) = c * optStarPolytopeValue C x f := by
  simp only [optStarPolytopeValue_def, mul_div_assoc']
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs := gradNum_smul C x c 0 f k
  rw [mul_zero] at hs
  rw [hs, real_inner_smul_right, mul_div_assoc]

private lemma coneSimplexGrad_affine {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C)
    (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (k : Fin C.numFacets) :
    ∃ a : EuclideanSpace ℝ (Fin d), (∀ y, L y = ⟪a, y⟫ + L 0) ∧
      coneSimplexGrad C x (L x) (fun i ↦ L (V i)) k = a := by
  obtain ⟨a, ha⟩ := riesz_of_affineMap L
  refine ⟨a, ha, (eq_coneSimplexGrad_of_inner C (L x) (fun i ↦ L (V i))
    (mem_polytopeKernel_iff.mp hx k).ne' fun j ↦ ?_).symm⟩
  rw [ha (V (C.facets k j)), ha x, add_sub_add_right_eq_sub, ← inner_sub_right]

private lemma optStarPolytopeValue_affine {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C)
    (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    optStarPolytopeValue C x (fun i ↦ L (V i)) = L x := by
  obtain ⟨a, ha⟩ := riesz_of_affineMap L
  have hgrad : ∀ k : Fin C.numFacets,
      gradNum C x 0 (fun i ↦ L (V i)) k = coneDet C x k • a + L x • baseCofactor C k := fun k ↦ by
    have h0 := local_gradNum_eq_sub_smul C x (L x) (fun i ↦ L (V i)) k
    have hdetk := (mem_polytopeKernel_iff.mp hx k).ne'
    have hg : coneSimplexGrad C x (L x) (fun i ↦ L (V i)) k = a :=
      (eq_coneSimplexGrad_of_inner C (L x) (fun i ↦ L (V i)) hdetk fun j ↦ by
        rw [ha (V (C.facets k j)), ha x, add_sub_add_right_eq_sub, ← inner_sub_right]).symm
    have hgn : gradNum C x (L x) (fun i ↦ L (V i)) k = coneDet C x k • a := by
      rw [← hg, coneSimplexGrad_def, smul_smul, mul_inv_cancel₀ hdetk, one_smul]
    rw [hgn] at h0
    rw [sub_eq_iff_eq_add.mp h0.symm]
  rw [optStarPolytopeValue_def]
  have hnum : ∑ k : Fin C.numFacets,
      ⟪baseCofactor C k, gradNum C x 0 (fun i ↦ L (V i)) k⟫ /
        ((Nat.factorial d : ℝ) * coneDet C x k) =
      L x * polytopeWeightSum C x := by
    have hterm : ∀ k : Fin C.numFacets,
        ⟪baseCofactor C k, gradNum C x 0 (fun i ↦ L (V i)) k⟫ /
          ((Nat.factorial d : ℝ) * coneDet C x k) =
        ⟪baseCofactor C k, a⟫ / (Nat.factorial d : ℝ) +
          L x * (‖baseCofactor C k‖ ^ 2 / ((Nat.factorial d : ℝ) * coneDet C x k)) := fun k ↦ by
      rw [hgrad, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hdk := (mem_polytopeKernel_iff.mp hx k).ne'
      have hdf : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      field_simp [hdk, hdf]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hzero_a : ∑ k : Fin C.numFacets, ⟪baseCofactor C k, a⟫ = 0 := by
      have hcomm : ∑ k : Fin C.numFacets, ⟪baseCofactor C k, a⟫ =
          ∑ k : Fin C.numFacets, ⟪a, baseCofactor C k⟫ :=
        Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
      rw [hcomm, ← inner_sum, sum_baseCofactor_eq_zero, inner_zero_right]
    rw [← Finset.sum_div, hzero_a, zero_div, zero_add, ← Finset.mul_sum, ← polytopeWeightSum_def]
  rw [hnum, mul_div_cancel_right₀ _ (polytopeWeightSum_pos hx).ne']

/-- Barycentric basis weights `α i = optStarPolytopeValue C x (Pi.single i 1)` reproduce `x` with
sum `1` and satisfy `optStarPolytopeValue C x f = ∑ i, α i * f i`. -/
theorem sum_optBasisWeights {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) :
    let α : Fin (d + 2) → ℝ := fun i ↦ optStarPolytopeValue C x (Pi.single i 1)
    (∀ f : Fin (d + 2) → ℝ, optStarPolytopeValue C x f = ∑ i, α i * f i) ∧
      (∑ i, α i = 1) ∧ (∑ i, α i • V i = x) := by
  intro α
  have hlin : ∀ f : Fin (d + 2) → ℝ, optStarPolytopeValue C x f = ∑ i, α i * f i := by
    intro f
    have hf : f = ∑ i : Fin (d + 2), f i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hf]
    clear hf
    induction (Finset.univ : Finset (Fin (d + 2))) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : optStarPolytopeValue C x (0 : Fin (d + 2) → ℝ) = 0 := by
        simpa using optStarPolytopeValue_smul C x 0 0
      exact h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, optStarPolytopeValue_add, Finset.sum_insert ha, ih,
        optStarPolytopeValue_smul, mul_comm (f a) (α a)]
  have h1 : ∑ i, α i = 1 := by
    have := optStarPolytopeValue_affine C hx (AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) 1)
    rw [hlin] at this
    simpa using this
  have hV : ∑ i, α i • V i = x := by
    ext c
    have := optStarPolytopeValue_affine C hx (innerAffineMap (EuclideanSpace.single c 1) 0)
    rw [hlin] at this
    simpa [EuclideanSpace.inner_single_left] using this
  exact ⟨hlin, h1, hV⟩

/-- Because the non-affine energy quotient is rank-1, equality in Jensen's inequality for one
non-affine datum `f` forces all cone simplex gradients to agree between `x₁` and `x₂` for every
datum `f'`. -/
theorem jensen_eq_transfers_to_all {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (hspan : affineSpan ℝ (Set.range V) = ⊤)
    {f : Fin (d + 2) → ℝ} (hf : WithLp.toLp 2 f ∉ affineSubspaceHD d V)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ polytopeKernel C) (hx₂ : x₂ ∈ polytopeKernel C)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (heq : optStarPolytopeEnergy C (s • x₁ + t • x₂) f =
      s * optStarPolytopeEnergy C x₁ f + t * optStarPolytopeEnergy C x₂ f)
    (f' : Fin (d + 2) → ℝ) (k : Fin C.numFacets) :
    coneSimplexGrad C x₁ (optStarPolytopeValue C x₁ f') f' k =
      coneSimplexGrad C x₂ (optStarPolytopeValue C x₂ f') f' k := by
  by_cases hf' : WithLp.toLp 2 f' ∈ affineSubspaceHD d V
  · obtain ⟨L, hL⟩ := mem_affineSubspaceHD_iff.mp hf'
    have hf'_eq : f' = fun i ↦ L (V i) := funext hL
    rw [hf'_eq, optStarPolytopeValue_affine C hx₁ L, optStarPolytopeValue_affine C hx₂ L]
    obtain ⟨a, _, ha1⟩ := coneSimplexGrad_affine C hx₁ L k
    obtain ⟨a', ha'L, ha2⟩ := coneSimplexGrad_affine C hx₂ L k
    have ha_eq : a = a' := by
      obtain ⟨w, haL, haw⟩ := coneSimplexGrad_affine C hx₁ L k
      have hin : ∀ y : EuclideanSpace ℝ (Fin d), ⟪w - a', y⟫ = 0 := fun y ↦ by
        have h1 := haL y; have h2 := ha'L y
        rw [inner_sub_left]; linarith
      have hwa' : w = a' := sub_eq_zero.mp (by
        have := hin (w - a')
        rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this)
      rw [← ha1, haw, hwa']
    rw [ha1, ha2, ha_eq]
  · have horth_rank := (finrank_ortho_affineEvalHD d hspan).2.1
    have hnt : Nontrivial (affineSubspaceHD d V)ᗮ := Module.nontrivial_of_finrank_eq_succ horth_rank
    obtain ⟨ν_sub, hν_ne⟩ := exists_ne (0 : (affineSubspaceHD d V)ᗮ)
    set ν : EuclideanSpace ℝ (Fin (d + 2)) := ν_sub.1
    have hν0 : ν ≠ 0 := fun h ↦ hν_ne (Subtype.ext h)
    have hν_sq : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.mpr hν0) 2
    have hsub : Submodule.span ℝ ({ν_sub} : Set (affineSubspaceHD d V)ᗮ) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [horth_rank, finrank_span_singleton hν_ne])
    have hdecomp : ∀ g : Fin (d + 2) → ℝ, WithLp.toLp 2 g ∉ affineSubspaceHD d V →
        ∃ (c : ℝ) (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
          c ≠ 0 ∧ g = c • ν.ofLp + fun i ↦ L (V i) := fun g hg ↦ by
      let c : ℝ := ⟪ν, WithLp.toLp 2 g⟫ / ‖ν‖ ^ 2
      let p := WithLp.toLp 2 g - c • ν
      have hp_mem : p ∈ affineSubspaceHD d V := by
        rw [← Submodule.orthogonal_orthogonal (affineSubspaceHD d V), Submodule.mem_orthogonal]
        intro w hw
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
          (by rw [hsub]; trivial : (⟨w, hw⟩ : (affineSubspaceHD d V)ᗮ) ∈ Submodule.span ℝ {ν_sub})
        have hwr : w = r • ν := (congrArg Subtype.val hr).symm
        rw [hwr, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        dsimp [c]; field_simp [hν_sq.ne']; ring
      have hc0 : c ≠ 0 := fun h0 ↦ hg (by simpa [p, h0] using hp_mem)
      obtain ⟨L, hL⟩ := mem_affineSubspaceHD_iff.mp hp_mem
      refine ⟨c, L, hc0, funext fun i ↦ ?_⟩
      have hi : g i - c * ν i = L (V i) := hL i
      change g i = c * ν i + L (V i); linarith
    obtain ⟨c, L, hc, rfl⟩ := hdecomp f hf
    obtain ⟨c', L', hc', rfl⟩ := hdecomp f' hf'
    have hxm : s • x₁ + t • x₂ ∈ polytopeKernel C :=
      convex_polytopeKernel C hx₁ hx₂ hs.le ht.le hst
    have hrel : ∀ (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ polytopeKernel C)
        (a : ℝ) (M : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
        optStarPolytopeEnergy C y (a • ν.ofLp + fun i ↦ M (V i)) -
          optStarPolytopeEnergy C x₁ (a • ν.ofLp + fun i ↦ M (V i)) =
          a ^ 2 * (optStarPolytopeEnergy C y ν.ofLp - optStarPolytopeEnergy C x₁ ν.ofLp) := by
      intro y hy a M
      rw [optStarPolytopeEnergy_add_affine C hy hx₁ (a • ν.ofLp) M,
        optStarPolytopeEnergy_smul, optStarPolytopeEnergy_smul]; ring
    have heq_ν : optStarPolytopeEnergy C (s • x₁ + t • x₂) ν.ofLp =
        s * optStarPolytopeEnergy C x₁ ν.ofLp + t * optStarPolytopeEnergy C x₂ ν.ofLp := by
      have h1 := hrel (s • x₁ + t • x₂) hxm c L
      have h2 := hrel x₂ hx₂ c L
      have hcomb : c ^ 2 * (optStarPolytopeEnergy C (s • x₁ + t • x₂) ν.ofLp -
            optStarPolytopeEnergy C x₁ ν.ofLp) =
          c ^ 2 * (t * (optStarPolytopeEnergy C x₂ ν.ofLp -
            optStarPolytopeEnergy C x₁ ν.ofLp)) := by
        linear_combination heq - h1 + t * h2 +
          (optStarPolytopeEnergy C x₁ (c • ν.ofLp + fun i ↦ L (V i))) * hst
      have hdiv := mul_left_cancel₀ (pow_ne_zero 2 hc) hcomb
      linear_combination hdiv + (optStarPolytopeEnergy C x₁ ν.ofLp) * hst.symm
    have heq' : optStarPolytopeEnergy C (s • x₁ + t • x₂) (c' • ν.ofLp + fun i ↦ L' (V i)) =
        s * optStarPolytopeEnergy C x₁ (c' • ν.ofLp + fun i ↦ L' (V i)) +
          t * optStarPolytopeEnergy C x₂ (c' • ν.ofLp + fun i ↦ L' (V i)) := by
      have h1 := hrel (s • x₁ + t • x₂) hxm c' L'
      have h2 := hrel x₂ hx₂ c' L'
      linear_combination h1 - t * h2 + c' ^ 2 * heq_ν +
        (optStarPolytopeEnergy C x₁ (c' • ν.ofLp + fun i ↦ L' (V i))) * hst.symm +
        (c' ^ 2 * optStarPolytopeEnergy C x₁ ν.ofLp) * hst
    exact (eq_coneSimplexGrad_and_optValue_of_convex_eq C _ hx₁ hx₂ hs ht hst heq').2 k

private lemma isOpen_polytopeKernel {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V) :
    IsOpen (polytopeKernel C) := by
  have heq : polytopeKernel C = ⋂ k : Fin C.numFacets, {x | 0 < coneDet C x k} := by
    ext x; simp only [Set.mem_iInter, mem_polytopeKernel_iff]; rfl
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ by
    simp_rw [coneDet_eq_inner_baseCofactor]
    exact isOpen_lt continuous_const (Continuous.inner (continuous_const.sub continuous_id)
      continuous_const)

/-- Every point `x ∈ polytopeKernel C` (when `polytopeKernel C ⊆ convexHull ℝ (Set.range V)`) is
a strictly positive convex combination of all `d + 2` vertices `V`. -/
theorem exists_pos_convex_comb_of_interior {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (hker : polytopeKernel C ⊆ convexHull ℝ (Set.range V))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) :
    ∃ μ : Fin (d + 2) → ℝ, (∀ i, 0 < μ i) ∧ (∑ i, μ i = 1) ∧ (∑ i, μ i • V i = x) := by
  have hx_int : x ∈ interior (convexHull ℝ (Set.range V)) :=
    interior_maximal hker (isOpen_polytopeKernel C) hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  let n : ℝ := d + 2
  have hn : 0 < n := by dsimp [n]; positivity
  let c : EuclideanSpace ℝ (Fin d) := (n⁻¹) • ∑ i : Fin (d + 2), V i
  have hc_hull : c ∈ convexHull ℝ (Set.range V) := by
    have hsum_eq : ∑ i : Fin (d + 2), (n⁻¹ : ℝ) • V i = c := by rw [← Finset.smul_sum]
    have hsum_w : ∑ _i : Fin (d + 2), (n⁻¹ : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [n]; push_cast; field_simp [hn.ne']
    rw [← hsum_eq]
    exact (convex_convexHull ℝ (Set.range V)).sum_mem (fun _ _ ↦ by positivity) hsum_w
      (fun i _ ↦ subset_convexHull ℝ (Set.range V) (Set.mem_range_self i))
  let t : ℝ := r / (2 * (‖x - c‖ + 1))
  have ht : 0 < t := by positivity
  let y : EuclideanSpace ℝ (Fin d) := x + t • (x - c)
  have hy_dist : dist y x < r := by
    rw [dist_eq_norm, show y - x = t • (x - c) by dsimp [y]; abel, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hlt : t * ‖x - c‖ < r / 2 := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg (x - c)]
    linarith
  have hy_hull : y ∈ convexHull ℝ (Set.range V) := interior_subset (hball hy_dist)
  obtain ⟨ι, _, w, z, hw0, hw1, hzs, hwy⟩ := mem_convexHull_iff_exists_fintype.mp hy_hull
  choose idx hidx using hzs
  let w' : Fin (d + 2) → ℝ := fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), w j
  have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hw0 j
  have hw'1 : ∑ i : Fin (d + 2), w' i = 1 := by
    simpa [w', Finset.sum_fiberwise] using hw1
  have hw'y : ∑ i : Fin (d + 2), w' i • V i = y := by
    calc ∑ i : Fin (d + 2), (∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), w j) • V i
        = ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), w j • V (idx j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j hj ↦ by
              rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ j : ι, w j • z j := by
        simp_rw [hidx]; exact Finset.sum_fiberwise Finset.univ idx (fun j ↦ w j • z j)
      _ = y := hwy
  let μ : Fin (d + 2) → ℝ := fun i ↦ w' i / (1 + t) + t / ((1 + t) * n)
  have h1t : 0 < 1 + t := by linarith
  refine ⟨μ, fun i ↦ ?_, ?_, ?_⟩
  · have hpos1 : 0 ≤ w' i / (1 + t) := div_nonneg (hw'0 i) h1t.le
    have hpos2 : 0 < t / ((1 + t) * n) := by positivity
    linarith
  · simp_rw [μ, Finset.sum_add_distrib, ← Finset.sum_div, hw'1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; dsimp [n]
    have hn' : (d : ℝ) + 2 ≠ 0 := by linarith
    field_simp [h1t.ne', hn']
  · have hsumV : ∑ i : Fin (d + 2), (t / ((1 + t) * n)) • V i = (t / (1 + t)) • c := by
      rw [← Finset.smul_sum]; simp only [c, smul_smul]; congr 1
      field_simp [h1t.ne', hn.ne']
    have hw_term : ∀ i : Fin (d + 2), (w' i / (1 + t)) • V i = (1 + t)⁻¹ • (w' i • V i) :=
      fun i ↦ by rw [smul_smul, div_eq_inv_mul]
    simp_rw [μ, add_smul, Finset.sum_add_distrib, hsumV, hw_term, ← Finset.smul_sum, hw'y]
    dsimp [y]
    rw [smul_add, smul_smul]
    have hA : (1 + t)⁻¹ + (1 + t)⁻¹ * t = 1 := by field_simp [h1t.ne']
    have hB : t / (1 + t) - (1 + t)⁻¹ * t = 0 := by field_simp [h1t.ne']; ring
    calc (1 + t)⁻¹ • x + ((1 + t)⁻¹ * t) • (x - c) + (t / (1 + t)) • c
        = ((1 + t)⁻¹ + (1 + t)⁻¹ * t) • x + (t / (1 + t) - (1 + t)⁻¹ * t) • c := by module
      _ = x := by rw [hA, hB]; simp

/-- Every facet index map `C.facets k` is injective when `polytopeKernel C` is nonempty. -/
theorem facets_injective_of_mem_kernel {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {C : BoundaryCycle d V}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) (k : Fin C.numFacets) :
    Function.Injective (C.facets k) := by
  intro j₁ j₂ heq
  by_contra hne
  have hrow : (coneEdgeMatrix C x k) j₁ = (coneEdgeMatrix C x k) j₂ := by
    ext c; simp [coneEdgeMatrix_apply, heq]
  have hdet0 : coneDet C x k = 0 := by rw [coneDet_def]; exact Matrix.det_zero_of_row_eq hne hrow
  exact (mem_polytopeKernel_iff.mp hx k).ne' hdet0

private lemma partner_new_vertex_ne {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {C : BoundaryCycle d V}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) (k : Fin C.numFacets) (r : Fin d) :
    C.facets (C.partner (k, r)).1 (C.partner (k, r)).2 ≠ C.facets k r := by
  intro heq
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  set p := (k, r)
  set q := C.partner p
  have hdet_neg : coneDet C x q.1 = -coneDet C x k := by
    rw [coneDet_def, coneDet_def, Matrix.det_succ_row (coneEdgeMatrix C x q.1) q.2,
      Matrix.det_succ_row (coneEdgeMatrix C x k) r]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hent : coneEdgeMatrix C x q.1 q.2 j = coneEdgeMatrix C x k r j := by
      simp [coneEdgeMatrix_apply, heq]
    have hsub : (coneEdgeMatrix C x q.1).submatrix q.2.succAbove j.succAbove =
        ((coneEdgeMatrix C x k).submatrix r.succAbove j.succAbove).submatrix (C.perm p) id := by
      ext i c
      simp only [Matrix.submatrix_apply, id_eq, coneEdgeMatrix_apply]
      have hg := C.partner_gluing p i
      simp only [Fin.cast_refl, id_eq] at hg
      rw [hg]
    rw [hent, hsub, Matrix.det_permute]
    have hsgn : (-1 : ℝ) ^ (q.2 : ℕ) * (Equiv.Perm.sign (C.perm p) : ℝ) =
        -((-1 : ℝ) ^ (r : ℕ)) := by exact_mod_cast C.partner_sign p
    have hpow : (-1 : ℝ) ^ (q.2.1 + j.1) = (-1 : ℝ) ^ (q.2 : ℕ) * (-1 : ℝ) ^ (j : ℕ) := by
      rw [pow_add]
    have hpow' : (-1 : ℝ) ^ (r.1 + j.1) = (-1 : ℝ) ^ (r : ℕ) * (-1 : ℝ) ^ (j : ℕ) := by
      rw [pow_add]
    rw [hpow, hpow']
    calc ((-1 : ℝ) ^ (q.2 : ℕ) * (-1 : ℝ) ^ (j : ℕ)) * coneEdgeMatrix C x k r j *
          ((Equiv.Perm.sign (C.perm p) : ℝ) *
            ((coneEdgeMatrix C x k).submatrix r.succAbove j.succAbove).det)
        = ((-1 : ℝ) ^ (q.2 : ℕ) * (Equiv.Perm.sign (C.perm p) : ℝ)) *
            ((-1 : ℝ) ^ (j : ℕ) * coneEdgeMatrix C x k r j *
              ((coneEdgeMatrix C x k).submatrix r.succAbove j.succAbove).det) := by ring
      _ = -((-1 : ℝ) ^ (r : ℕ)) * ((-1 : ℝ) ^ (j : ℕ) * coneEdgeMatrix C x k r j *
            ((coneEdgeMatrix C x k).submatrix r.succAbove j.succAbove).det) := by rw [hsgn]
      _ = -(((-1 : ℝ) ^ (r : ℕ) * (-1 : ℝ) ^ (j : ℕ)) * coneEdgeMatrix C x k r j *
            ((coneEdgeMatrix C x k).submatrix r.succAbove j.succAbove).det) := by ring
  linarith [mem_polytopeKernel_iff.mp hx q.1, mem_polytopeKernel_iff.mp hx k]

private lemma partner_missed_mem_left {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {C : BoundaryCycle d V}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) (k : Fin C.numFacets) (r : Fin d) :
    C.facets (C.partner (k, r)).1 (C.partner (k, r)).2 ∉ Set.range (C.facets k) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  set p := (k, r)
  set q := C.partner p
  have hne := partner_new_vertex_ne hx k r
  have hinj_q := facets_injective_of_mem_kernel hx q.1
  rintro ⟨j, hj⟩
  have hjr : j ≠ r := fun h ↦ hne (hj.symm.trans (congrArg (C.facets k) h))
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjr
  let i' : Fin d' := (C.perm p).symm i
  have hgl := C.partner_gluing p i'
  simp only [Fin.cast_refl, id_eq] at hgl
  have hi' : (C.perm p) i' = i := (C.perm p).apply_symm_apply i
  rw [hi', hi, hj] at hgl
  exact Fin.succAbove_ne q.2 i' (hinj_q hgl)

/-- Across any ridge `(k, r)`, each paired facet misses the opposite vertex of the pair. -/
theorem partner_missed_mem {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {C : BoundaryCycle d V}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) (k : Fin C.numFacets) (r : Fin d) :
    C.facets (C.partner (k, r)).1 (C.partner (k, r)).2 ∉ Set.range (C.facets k) ∧
      C.facets k r ∉ Set.range (C.facets (C.partner (k, r)).1) := by
  refine ⟨partner_missed_mem_left hx k r, ?_⟩
  have h := partner_missed_mem_left hx (C.partner (k, r)).1 (C.partner (k, r)).2
  simpa [C.partner_involutive (k, r)] using h

/-- Augmented matrix with row `0` equal to `v` and rows `1..d'` equal to the ridge spokes
`V (C.facets k (r.succAbove i)) - x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ridgeMatrix {d' : ℕ}
    {V : Fin (d' + 1 + 2) → EuclideanSpace ℝ (Fin (d' + 1))}
    (C : BoundaryCycle (d' + 1) V) (x v : EuclideanSpace ℝ (Fin (d' + 1)))
    (k : Fin C.numFacets) (r : Fin (d' + 1)) : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ :=
  Matrix.of (Fin.cons v.ofLp fun i c ↦ V (C.facets k (r.succAbove i)) c - x c)

/-- Row `0` of `ridgeMatrix C x v k r` equals `v.ofLp`. -/
@[simp]
theorem ridgeMatrix_zero {d' : ℕ}
    {V : Fin (d' + 1 + 2) → EuclideanSpace ℝ (Fin (d' + 1))}
    (C : BoundaryCycle (d' + 1) V) (x v : EuclideanSpace ℝ (Fin (d' + 1)))
    (k : Fin C.numFacets) (r : Fin (d' + 1)) :
    ridgeMatrix C x v k r 0 = v.ofLp := rfl

/-- Row `j.succ` of `ridgeMatrix C x v k r` equals `(V (C.facets k (r.succAbove j)) - x).ofLp`. -/
@[simp]
theorem ridgeMatrix_succ {d' : ℕ}
    {V : Fin (d' + 1 + 2) → EuclideanSpace ℝ (Fin (d' + 1))}
    (C : BoundaryCycle (d' + 1) V) (x v : EuclideanSpace ℝ (Fin (d' + 1)))
    (k : Fin C.numFacets) (r : Fin (d' + 1)) (j : Fin d') :
    ridgeMatrix C x v k r j.succ = (V (C.facets k (r.succAbove j)) - x).ofLp := rfl

/-- Ridge expansion of `⟪v, baseCofactor C k⟫`:
`⟪v, baseCofactor C k⟫ = ∑ r, (-1)^r * (ridgeMatrix C x v k r).det`. -/
theorem inner_baseCofactor_eq_sum_ridgeDet {d' : ℕ}
    {V : Fin (d' + 1 + 2) → EuclideanSpace ℝ (Fin (d' + 1))}
    (C : BoundaryCycle (d' + 1) V) (x v : EuclideanSpace ℝ (Fin (d' + 1)))
    (k : Fin C.numFacets) :
    ⟪v, baseCofactor C k⟫ =
      ∑ r : Fin (d' + 1), (-1 : ℝ) ^ (r : ℕ) * (ridgeMatrix C x v k r).det := by
  have hvec := local_adjugate_mulVec_ones C x k
  have hinner : ⟪v, baseCofactor C k⟫ =
      ∑ r : Fin (d' + 1), ∑ c : Fin (d' + 1), v c * (coneEdgeMatrix C x k).adjugate c r := by
    rw [PiLp.inner_apply]
    have hcomp : ∀ c : Fin (d' + 1),
        baseCofactor C k c = ∑ r : Fin (d' + 1), (coneEdgeMatrix C x k).adjugate c r := fun c ↦ by
      have hc : ((coneEdgeMatrix C x k).adjugate *ᵥ fun _ ↦ (1 : ℝ)) c = baseCofactor C k c :=
        congrArg (fun w : EuclideanSpace ℝ (Fin (d' + 1)) ↦ w c) hvec
      rw [← hc, Matrix.mulVec, dotProduct]
      change ∑ r : Fin (d' + 1), (coneEdgeMatrix C x k).adjugate c r * 1 = _
      simp
    simp only [RCLike.inner_apply, conj_trivial, hcomp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hinner]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let A := coneEdgeMatrix C x k
  have hcramer : ∑ c : Fin (d' + 1), v c * A.adjugate c r = (A.updateRow r v.ofLp).det := by
    have h : (Aᵀ.adjugate *ᵥ v.ofLp) r = ∑ c : Fin (d' + 1), v c * A.adjugate c r := by
      rw [Matrix.mulVec, dotProduct, ← Matrix.adjugate_transpose]
      refine Finset.sum_congr rfl fun c _ ↦ by simp [mul_comm]
    rw [← h, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply,
      ← Matrix.det_transpose, Matrix.updateCol_transpose, Matrix.transpose_transpose]
  rw [hcramer, Matrix.det_succ_row (A.updateRow r v.ofLp) r,
    Matrix.det_succ_row_zero (ridgeMatrix C x v k r), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hent : (A.updateRow r v.ofLp) r c = v c := by simp
  have hent0 : (ridgeMatrix C x v k r) 0 c = v c := rfl
  have hsub : (A.updateRow r v.ofLp).submatrix r.succAbove c.succAbove =
      (ridgeMatrix C x v k r).submatrix Fin.succ c.succAbove := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.succAbove_ne r i,
      ridgeMatrix, A, coneEdgeMatrix_apply]
  rw [hent, hent0, hsub, pow_add]
  ring

/-- Paired ridges cancel with opposite sign in `(-1)^r * (ridgeMatrix C x v k r).det`. -/
theorem ridgeDet_partner_eq_neg {d' : ℕ}
    {V : Fin (d' + 1 + 2) → EuclideanSpace ℝ (Fin (d' + 1))}
    (C : BoundaryCycle (d' + 1) V) (x v : EuclideanSpace ℝ (Fin (d' + 1)))
    (p : Fin C.numFacets × Fin (d' + 1)) :
    (-1 : ℝ) ^ ((C.partner p).2 : ℕ) * (ridgeMatrix C x v (C.partner p).1 (C.partner p).2).det =
      -((-1 : ℝ) ^ (p.2 : ℕ) * (ridgeMatrix C x v p.1 p.2).det) := by
  set q := C.partner p
  rw [Matrix.det_succ_row_zero (ridgeMatrix C x v q.1 q.2),
    Matrix.det_succ_row_zero (ridgeMatrix C x v p.1 p.2), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsub : (ridgeMatrix C x v q.1 q.2).submatrix Fin.succ c.succAbove =
      ((ridgeMatrix C x v p.1 p.2).submatrix Fin.succ c.succAbove).submatrix (C.perm p) id := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, ridgeMatrix, Matrix.of_apply, Fin.cons_succ]
    have hg := C.partner_gluing p i
    simp only [Fin.cast_refl, id_eq] at hg
    rw [hg]
  have hsgn : (-1 : ℝ) ^ (q.2 : ℕ) * (Equiv.Perm.sign (C.perm p) : ℝ) =
      -((-1 : ℝ) ^ (p.2 : ℕ)) := by exact_mod_cast C.partner_sign p
  have hent_q : ridgeMatrix C x v q.1 q.2 0 c = v c := rfl
  have hent_p : ridgeMatrix C x v p.1 p.2 0 c = v c := rfl
  rw [hsub, Matrix.det_permute, hent_q, hent_p]
  calc (-1 : ℝ) ^ (q.2 : ℕ) * ((-1 : ℝ) ^ (c : ℕ) * v c *
        ((Equiv.Perm.sign (C.perm p) : ℝ) *
          ((ridgeMatrix C x v p.1 p.2).submatrix Fin.succ c.succAbove).det))
      = ((-1 : ℝ) ^ (q.2 : ℕ) * (Equiv.Perm.sign (C.perm p) : ℝ)) *
          ((-1 : ℝ) ^ (c : ℕ) * v c *
            ((ridgeMatrix C x v p.1 p.2).submatrix Fin.succ c.succAbove).det) := by ring
    _ = -((-1 : ℝ) ^ (p.2 : ℕ) * ((-1 : ℝ) ^ (c : ℕ) * v c *
          ((ridgeMatrix C x v p.1 p.2).submatrix Fin.succ c.succAbove).det)) := by
        rw [hsgn]; ring

/-- Any square matrix containing a subset `I` of rows inside a submodule `S` of strictly smaller
rank than `I.card` has zero determinant. -/
theorem det_eq_zero_of_row_subset_finrank_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (I : Finset (Fin n)) (S : Submodule ℝ (Fin n → ℝ))
    (hfin : Module.finrank ℝ S < I.card) (hmem : ∀ i ∈ I, M i ∈ S) : M.det = 0 := by
  have hnot : ¬ LinearIndependent ℝ (fun i : I ↦ (⟨M i.1, hmem i.1 i.2⟩ : S)) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hg0, i₀, hi₀⟩ := hnot
  let c : Fin n → ℝ := fun i ↦ if h : i ∈ I then g ⟨i, h⟩ else 0
  have hc0 : c ≠ 0 := fun h ↦ hi₀ (by
    have := congrFun h i₀.1
    simpa [c, i₀.2] using this)
  have hmul : Mᵀ *ᵥ c = 0 := by
    ext j
    have hsum : ∑ i : Fin n, c i • M i = 0 := by
      calc ∑ i : Fin n, c i • M i
          = ∑ i ∈ I, c i • M i := by
            symm
            exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [c, hi]
        _ = ∑ i : I, g i • M i.1 := by
            rw [← Finset.sum_coe_sort I fun i ↦ c i • M i]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [c, i.2]
        _ = (∑ i : I, g i • (⟨M i.1, hmem i.1 i.2⟩ : S)).1 := by simp
        _ = 0 := by rw [hg0]; rfl
    rw [Matrix.mulVec, dotProduct]
    have hj := congrFun hsum j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
  have hadj : (Mᵀ).adjugate *ᵥ (Mᵀ *ᵥ c) = (Mᵀ).det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hmul, Matrix.mulVec_zero] at hadj
  have hdetT : (Mᵀ).det = 0 := (smul_eq_zero.mp hadj.symm).resolve_right hc0
  rwa [Matrix.det_transpose] at hdetT

/-- Two distinct kernel points `x₁ ≠ x₂` cannot have equal cone determinants on all facets when
`polytopeKernel C ⊆ convexHull ℝ (Set.range V)`. -/
theorem kernel_bounded_line_absurd {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {C : BoundaryCycle d V}
    (hker : polytopeKernel C ⊆ convexHull ℝ (Set.range V))
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ polytopeKernel C) (hne : x₁ ≠ x₂)
    (hdet : ∀ k : Fin C.numFacets, coneDet C x₂ k = coneDet C x₁ k) : False := by
  have hline : ∀ r : ℝ, x₁ + r • (x₂ - x₁) ∈ polytopeKernel C := fun r ↦
    mem_polytopeKernel_iff.mpr fun k ↦ by
      have h1 : coneDet C (x₁ + r • (x₂ - x₁)) k =
          coneDet C x₁ k - r * ⟪x₂ - x₁, baseCofactor C k⟫ := coneDet_add_smul C x₁ (x₂ - x₁) r k
      have h2 : coneDet C x₂ k = coneDet C x₁ k - 1 * ⟪x₂ - x₁, baseCofactor C k⟫ := by
        have := coneDet_add_smul C x₁ (x₂ - x₁) 1 k
        simpa using this
      have hzero : ⟪x₂ - x₁, baseCofactor C k⟫ = 0 := by linarith [hdet k]
      rw [h1, hzero, mul_zero, sub_zero]
      exact mem_polytopeKernel_iff.mp hx₁ k
  let M : ℝ := ∑ i : Fin (d + 2), ‖V i‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbound : ∀ y ∈ convexHull ℝ (Set.range V), ‖y‖ ≤ M := fun y hy ↦ by
    rw [convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hy
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    calc ‖∑ i ∈ s, w i • V i‖
        ≤ ∑ i ∈ s, ‖w i • V i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, w i * ‖V i‖ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i hi)]
      _ ≤ ∑ i ∈ s, 1 * ‖V i‖ := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc w i ≤ ∑ j ∈ s, w j := Finset.single_le_sum hw0 hi
            _ = 1 := hw1
      _ ≤ ∑ i : Fin (d + 2), ‖V i‖ := by
          simpa using Finset.sum_le_univ_sum_of_nonneg (fun i ↦ norm_nonneg (V i)) (s := s)
      _ = M := rfl
  have hdiff_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnorm_pos : 0 < ‖x₂ - x₁‖ := norm_pos_iff.mpr hdiff_ne
  let r : ℝ := (M + ‖x₁‖ + 1) / ‖x₂ - x₁‖
  have hr_nonneg : 0 ≤ r := div_nonneg (by linarith [norm_nonneg x₁]) hnorm_pos.le
  have hmem := hbound _ (hker (hline r))
  have hlow : M + 1 ≤ ‖x₁ + r • (x₂ - x₁)‖ := by
    have htri := norm_sub_le (x₁ + r • (x₂ - x₁)) x₁
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nonneg] at htri
    have hmul : r * ‖x₂ - x₁‖ = M + ‖x₁‖ + 1 := by dsimp [r]; field_simp [hnorm_pos.ne']
    linarith
  linarith

/-- Under Jensen equality between `x₁` and `x₂`, any vertex `i` missed by facet `k` satisfies
`β i = (coneDet C x₂ k / coneDet C x₁ k) * α i`. -/
theorem beta_eq_ratio_mul_alpha {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (hspan : affineSpan ℝ (Set.range V) = ⊤)
    {f : Fin (d + 2) → ℝ} (hf : WithLp.toLp 2 f ∉ affineSubspaceHD d V)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ polytopeKernel C) (hx₂ : x₂ ∈ polytopeKernel C)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (heq : optStarPolytopeEnergy C (s • x₁ + t • x₂) f =
      s * optStarPolytopeEnergy C x₁ f + t * optStarPolytopeEnergy C x₂ f)
    {k : Fin C.numFacets} {i : Fin (d + 2)} (hi : i ∉ Set.range (C.facets k)) :
    optStarPolytopeValue C x₂ (Pi.single i 1) =
      (coneDet C x₂ k / coneDet C x₁ k) * optStarPolytopeValue C x₁ (Pi.single i 1) := by
  set αi := optStarPolytopeValue C x₁ (Pi.single i 1)
  set βi := optStarPolytopeValue C x₂ (Pi.single i 1)
  have hdet1 : coneDet C x₁ k ≠ 0 := (mem_polytopeKernel_iff.mp hx₁ k).ne'
  have hdet2 : coneDet C x₂ k ≠ 0 := (mem_polytopeKernel_iff.mp hx₂ k).ne'
  have hgrad := jensen_eq_transfers_to_all C hspan hf hx₁ hx₂ hs ht hst heq (Pi.single i 1) k
  have hinner_base : ∀ (x : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      ⟪baseCofactor C k, V (C.facets k j) - x⟫ = coneDet C x k := fun x j ↦ by
    have h1 := coneDet_add_smul C 0 x 1 k
    have h2 := coneDet_add_smul C 0 (V (C.facets k j)) 1 k
    rw [zero_add, one_smul] at h1 h2
    rw [coneDet_eq_zero_of_mem_facets] at h2
    rw [real_inner_comm, inner_sub_left]; linarith
  have hmiss : ∀ j : Fin d, (Pi.single i (1 : ℝ) : Fin (d + 2) → ℝ) (C.facets k j) = 0 :=
    fun j ↦ Pi.single_eq_of_ne (fun h ↦ hi ⟨j, h⟩) _
  have hg1 : coneSimplexGrad C x₁ αi (Pi.single i 1) k =
      (-(αi / coneDet C x₁ k)) • baseCofactor C k := by
    refine (eq_coneSimplexGrad_of_inner C αi (Pi.single i 1) hdet1 fun j ↦ ?_).symm
    rw [real_inner_smul_left, hinner_base, hmiss j, zero_sub]
    field_simp [hdet1]
  have hg2 : coneSimplexGrad C x₂ βi (Pi.single i 1) k =
      (-(βi / coneDet C x₂ k)) • baseCofactor C k := by
    refine (eq_coneSimplexGrad_of_inner C βi (Pi.single i 1) hdet2 fun j ↦ ?_).symm
    rw [real_inner_smul_left, hinner_base, hmiss j, zero_sub]
    field_simp [hdet2]
  rw [hg1, hg2] at hgrad
  have hb0 := baseCofactor_ne_zero_of_coneDet_ne_zero C hdet1
  have hzero : (-(αi / coneDet C x₁ k) - -(βi / coneDet C x₂ k)) • baseCofactor C k = 0 := by
    rw [sub_smul, hgrad, sub_self]
  rcases smul_eq_zero.mp hzero with hcoeff | hbc
  · have heq_div : βi / coneDet C x₂ k = αi / coneDet C x₁ k := by linarith
    calc βi = coneDet C x₂ k * (βi / coneDet C x₂ k) := by field_simp [hdet2]
      _ = coneDet C x₂ k * (αi / coneDet C x₁ k) := by rw [heq_div]
      _ = (coneDet C x₂ k / coneDet C x₁ k) * αi := by ring
  · exact False.elim (hb0 hbc)

/-- When `polytopeKernel C` is nonempty, every facet misses exactly `2` of the `d + 2` vertices. -/
theorem missed_finset_card_eq_two {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {C : BoundaryCycle d V}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) (k : Fin C.numFacets) :
    (Finset.univ.filter (fun i : Fin (d + 2) ↦ i ∉ Set.range (C.facets k))).card = 2 := by
  have hinj := facets_injective_of_mem_kernel hx k
  have hcompl : Finset.univ.filter (fun i : Fin (d + 2) ↦ i ∉ Set.range (C.facets k)) =
      (Finset.univ.image (C.facets k))ᶜ := by
    ext i; simp [Set.mem_range]
  rw [hcompl, Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

end Papers.arxiv_2609_00917
