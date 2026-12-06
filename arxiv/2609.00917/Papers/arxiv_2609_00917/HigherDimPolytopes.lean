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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Higher-Dimensional `(d + 2)`-Polytopes: Co-Rank `1` and Data-Independence

Formalization of the higher-dimensional `(d + 2)`-polytope star-triangulation theory in Section 9
of Marc Alexa's *"The Discrete Harmonic Center of a Quadrilateral"* (`arXiv:2609.00917`), under
standard Lean axioms:

* **Co-rank `1` of affine vertex data**: For any `d + 2` vertices affinely spanning `ℝ^d`, the
  subspace `affineSubspaceHD d V` of affine vertex evaluations has dimension `d + 1` and its
  orthogonal complement has dimension `1` and consists of the signed affine dependencies of `V`
  (`finrank_ortho_affineEvalHD`).
* **Closed triangulated boundary cycles and star energy**: Combinatorial oriented `(d - 1)`-cycles
  `BoundaryCycle`, cone `d`-simplex volumes `coneVol`, piecewise-linear simplex gradients
  `coneSimplexGrad` (`inner_coneSimplexGrad_sub`), discrete divergence theorems (`sum_coneVol_eq`,
  `sum_gradNum_eq`, `sum_baseCofactor_eq_zero`), optimal center value `optStarPolytopeValue`,
  reduced energy `optStarPolytopeEnergy`, convexity (`convexOn_optStarPolytopeEnergy`), affine
  shift invariance (`optStarPolytopeEnergy_add_affine`), and data-independence of minimizers for
  non-affine boundary data (`optStarPolytopeEnergy_min_iff_of_nonAffine`).

## Main declarations

* `Papers.arxiv_2609_00917.innerAffineMap`, `Papers.arxiv_2609_00917.affineEvalMapHD`,
  `Papers.arxiv_2609_00917.affineSubspaceHD`,
  `Papers.arxiv_2609_00917.mem_ortho_affineSubspaceHD_iff`,
  `Papers.arxiv_2609_00917.finrank_ortho_affineEvalHD`.
* `Papers.arxiv_2609_00917.BoundaryCycle`, `Papers.arxiv_2609_00917.polytopeKernel`,
  `Papers.arxiv_2609_00917.coneSimplexGrad`,
  `Papers.arxiv_2609_00917.inner_coneSimplexGrad_sub`,
  `Papers.arxiv_2609_00917.starPolytopeEnergy`, `Papers.arxiv_2609_00917.optStarPolytopeValue`,
  `Papers.arxiv_2609_00917.optStarPolytopeEnergy`,
  `Papers.arxiv_2609_00917.convexOn_optStarPolytopeEnergy`,
  `Papers.arxiv_2609_00917.eq_coneSimplexGrad_and_optValue_of_convex_eq`,
  `Papers.arxiv_2609_00917.optStarPolytopeEnergy_add_affine`,
  `Papers.arxiv_2609_00917.optStarPolytopeEnergy_min_iff_of_nonAffine`.

## Source correspondence

* `rippa_insertion.tex` (Section 9, compiled lines `889–890`): `finrank_ortho_affineEvalHD`,
  `BoundaryCycle`, `starPolytopeEnergy`, `optStarPolytopeEnergy`,
  `convexOn_optStarPolytopeEnergy`, and `optStarPolytopeEnergy_min_iff_of_nonAffine`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_00917

private lemma normSq_div_convex_comb_sub {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v w : E) {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s * (‖v‖ ^ 2 / a) + t * (‖w‖ ^ 2 / b)) - ‖s • v + t • w‖ ^ 2 / (s * a + t * b) =
      s * t * ‖b • v - a • w‖ ^ 2 / (a * b * (s * a + t * b)) := by
  have hden : 0 < s * a + t * b := by
    rcases hs.eq_or_lt with rfl | hs'
    · simpa [show t = 1 by linarith] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' ha) (mul_nonneg ht hb.le)
  have hlin : ∀ (α β : ℝ) (x y : E), ‖α • x + β • y‖ ^ 2 =
      α ^ 2 * ‖x‖ ^ 2 + 2 * α * β * ⟪x, y⟫ + β ^ 2 * ‖y‖ ^ 2 := fun α β x y ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  have hsub : ‖b • v - a • w‖ ^ 2 = b ^ 2 * ‖v‖ ^ 2 - 2 * a * b * ⟪v, w⟫ + a ^ 2 * ‖w‖ ^ 2 := by
    rw [sub_eq_add_neg, ← neg_smul, hlin b (-a) v w]; ring
  field_simp [ha.ne', hb.ne', hden.ne']
  rw [hlin s t v w, hsub, show t = 1 - s by linarith]; ring

/-- Real affine function `x ↦ ⟪a, x⟫ + b` on `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def innerAffineMap {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ where
  toFun x := ⟪a, x⟫ + b
  linear :=
    { toFun := fun x ↦ ⟪a, x⟫
      map_add' := fun x y ↦ inner_add_right a x y
      map_smul' := fun _ _ ↦ by simp [real_inner_smul_right] }
  map_vadd' p v := by change ⟪a, v + p⟫ + b = ⟪a, v⟫ + (⟪a, p⟫ + b); rw [inner_add_right]; ring

/-- Evaluation formula for `innerAffineMap`. -/
@[simp]
theorem innerAffineMap_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    innerAffineMap a b x = ⟪a, x⟫ + b := by rfl

private noncomputable def affineMapEquivProd (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun L := (WithLp.toLp 2 (fun j : Fin d ↦ L.linear (EuclideanSpace.single j 1)), L 0)
  invFun p := innerAffineMap p.1 p.2
  map_add' _ _ := Prod.ext (by ext j; simp) rfl
  map_smul' _ _ := Prod.ext (by ext j; simp) rfl
  left_inv L := by
    ext x
    change ⟪WithLp.toLp 2 (fun j : Fin d ↦ L.linear (EuclideanSpace.single j 1)), x⟫ + L 0 = L x
    have hx : x = ∑ j : Fin d, x j • EuclideanSpace.single j 1 := by ext i; simp [Pi.single_apply]
    have hmap : L x - L 0 = L.linear x := by
      simpa only [vsub_eq_sub, sub_zero] using (L.linear_apply_vsub x 0).symm
    have hlin : L.linear x = ∑ j : Fin d, x j * L.linear (EuclideanSpace.single j 1) := by
      conv_lhs => rw [hx]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]; linarith
  right_inv p := by
    refine Prod.ext (by ext j; simp [innerAffineMap, PiLp.inner_apply]) (by simp)

private lemma finrank_affineMap_euclidean (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) = d + 1 := by
  rw [(affineMapEquivProd d).finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin,
    Module.finrank_self]

private noncomputable def affineEvalMapGen (d m : ℕ) (V : Fin m → EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun L := WithLp.toLp 2 (fun i ↦ L (V i))
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private lemma injective_affineEvalMapGen {d m : ℕ} {V : Fin m → EuclideanSpace ℝ (Fin d)}
    (hspan : affineSpan ℝ (Set.range V) = ⊤) :
    Function.Injective (affineEvalMapGen d m V) := by
  rw [injective_iff_map_eq_zero]; intro L hL
  have hzero : ∀ i : Fin m, L (V i) = 0 := fun i ↦ by
    simpa [affineEvalMapGen] using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hL
  obtain ⟨_, ⟨i₀, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ _ _ hspan
  have hvspan := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hspan
  have hker : vectorSpan ℝ (Set.range V) ≤ LinearMap.ker L.linear := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, L.linear_apply_vsub, vsub_eq_sub, hzero i, hzero j,
      sub_self]
  ext x
  have hx : L x - L (V i₀) = L.linear (x -ᵥ V i₀) := (L.linear_apply_vsub x (V i₀)).symm
  have hv : x -ᵥ V i₀ ∈ vectorSpan ℝ (Set.range V) := by rw [hvspan]; trivial
  rw [show L.linear (x -ᵥ V i₀) = 0 from hker hv, hzero i₀, sub_zero] at hx; exact hx


/-! ### Higher-Dimensional `(d + 2)`-Polytopes: Co-Rank `1` and Data-Independence -/

/-- Linear evaluation map sending `L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ` to its vertex values on
`V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)` in `EuclideanSpace ℝ (Fin (d + 2))`. -/
@[nolint defsWithUnderscore]
noncomputable def affineEvalMapHD (d : ℕ) (V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  affineEvalMapGen d (d + 2) V

/-- Evaluation formula for `affineEvalMapHD`. -/
@[simp]
theorem affineEvalMapHD_apply (d : ℕ) (V : Fin (d + 2) → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (i : Fin (d + 2)) :
    affineEvalMapHD d V L i = L (V i) := by rfl

/-- Subspace of affine vertex evaluations on `V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def affineSubspaceHD (d : ℕ) (V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (d + 2))) :=
  LinearMap.range (affineEvalMapHD d V)

/-- Definitional unfolding of `affineSubspaceHD`. -/
theorem affineSubspaceHD_def (d : ℕ) (V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) :
    affineSubspaceHD d V = LinearMap.range (affineEvalMapHD d V) := by rfl

/-- Membership criterion for `affineSubspaceHD`. -/
@[simp]
theorem mem_affineSubspaceHD_iff {d : ℕ} {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin (d + 2))} :
    v ∈ affineSubspaceHD d V ↔
      ∃ L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ i : Fin (d + 2), v i = L (V i) := by
  rw [affineSubspaceHD_def, LinearMap.mem_range]
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨L, fun i ↦ by rw [← hL, affineEvalMapHD_apply]⟩,
    fun ⟨L, hL⟩ ↦ ⟨L, by ext i; rw [affineEvalMapHD_apply, hL i]⟩⟩

/-- Characterization of the orthogonal complement `(affineSubspaceHD d V)ᗮ` as the space of
signed affine dependencies of the `d + 2` vertices `V`. -/
theorem mem_ortho_affineSubspaceHD_iff (d : ℕ) (V : Fin (d + 2) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin (d + 2))) :
    w ∈ (affineSubspaceHD d V)ᗮ ↔
      (∑ i : Fin (d + 2), w i = 0) ∧ (∑ i : Fin (d + 2), w i • V i = 0) := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro horth
    have h1 : ∑ i : Fin (d + 2), w i = 0 := by
      have hc := horth (affineEvalMapHD d V (innerAffineMap 0 1)) ⟨innerAffineMap 0 1, rfl⟩
      rw [PiLp.inner_apply] at hc; simpa using hc
    set s := ∑ i : Fin (d + 2), w i • V i
    have hs := horth (affineEvalMapHD d V (innerAffineMap s 0)) ⟨innerAffineMap s 0, rfl⟩
    rw [PiLp.inner_apply] at hs
    simp only [affineEvalMapHD_apply, innerAffineMap_apply,
      RCLike.inner_apply, conj_trivial, add_zero] at hs
    have hnorm : ⟪s, s⟫ = ∑ i : Fin (d + 2), w i * ⟪s, V i⟫ := by
      rw [show ⟪s, s⟫ = ⟪s, ∑ i : Fin (d + 2), w i • V i⟫ from rfl, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right s (V i) (w i)
    exact ⟨h1, inner_self_eq_zero.mp (hnorm.trans hs)⟩
  · rintro ⟨h1, h2⟩ u hu
    obtain ⟨L, hL⟩ := mem_affineSubspaceHD_iff.mp hu
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have hexp : ∀ i : Fin (d + 2), w i * u i = w i * L 0 + L.linear (w i • V i) := fun i ↦ by
      have hLi : L (V i) = L 0 + L.linear (V i) := by
        simpa only [vsub_eq_sub, sub_zero] using
          eq_add_of_sub_eq' (L.linear_apply_vsub (V i) 0).symm
      rw [hL i, hLi, mul_add, map_smul, smul_eq_mul]
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, h1, h2, zero_mul,
      map_zero, add_zero]

/-- Exact co-rank `1` theorem for `(d + 2)`-polytopes: when `V : Fin (d + 2) → ℝ^d` affinely spans
`ℝ^d`, `affineSubspaceHD d V` has dimension `d + 1` and its orthogonal complement has dimension `1`
and consists of the signed affine dependencies of `V`. -/
theorem finrank_ortho_affineEvalHD (d : ℕ) {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (hspan : affineSpan ℝ (Set.range V) = ⊤) :
    Module.finrank ℝ (affineSubspaceHD d V) = d + 1 ∧
      Module.finrank ℝ (affineSubspaceHD d V)ᗮ = 1 ∧
      ∀ w : EuclideanSpace ℝ (Fin (d + 2)),
        w ∈ (affineSubspaceHD d V)ᗮ ↔
          (∑ i : Fin (d + 2), w i = 0) ∧ (∑ i : Fin (d + 2), w i • V i = 0) := by
  have hdim : Module.finrank ℝ (affineSubspaceHD d V) = d + 1 := by
    rw [affineSubspaceHD_def, affineEvalMapHD,
      LinearMap.finrank_range_of_inj (injective_affineEvalMapGen hspan),
      finrank_affineMap_euclidean]
  have hortho := Submodule.finrank_add_finrank_orthogonal (affineSubspaceHD d V)
  rw [hdim, finrank_euclideanSpace_fin] at hortho
  exact ⟨hdim, by omega, mem_ortho_affineSubspaceHD_iff d V⟩

/-- Closed oriented triangulated boundary `(d - 1)`-cycle on vertices
`V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)`, specified combinatorially by `numFacets > 0`
oriented `(d - 1)`-simplices glued in opposite-orientation pairs along all `(d - 2)`-ridges. -/
structure BoundaryCycle (d : ℕ) [NeZero d] (V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) where
  /-- Number of boundary `(d - 1)`-simplices. -/
  numFacets : ℕ
  /-- The boundary cycle has at least one facet. -/
  numFacets_pos : 0 < numFacets
  /-- Ordered `d`-tuples of vertex indices for each boundary facet. -/
  facets : Fin numFacets → Fin d → Fin (d + 2)
  /-- Ridge-gluing involution pairing `(facet, omitted-vertex)` pairs. -/
  partner : Fin numFacets × Fin d → Fin numFacets × Fin d
  /-- `partner` is an involution. -/
  partner_involutive : Function.Involutive partner
  /-- Vertex-identification permutation between paired `(d - 2)`-ridges. -/
  perm : Fin numFacets × Fin d → Equiv.Perm (Fin (d - 1))
  /-- Paired ridges have identical vertices up to `perm`. -/
  partner_gluing :
    let hd : d = d - 1 + 1 := (Nat.succ_pred_eq_of_ne_zero (NeZero.ne d)).symm
    ∀ p : Fin numFacets × Fin d, ∀ i : Fin (d - 1),
      facets (partner p).1 ((((partner p).2.cast hd).succAbove i).cast hd.symm) =
        facets p.1 (((p.2.cast hd).succAbove (perm p i)).cast hd.symm)
  /-- Paired ridges induce opposite boundary orientations. -/
  partner_sign :
    ∀ p : Fin numFacets × Fin d,
      (-1 : ℤ) ^ ((partner p).2 : ℕ) * (Equiv.Perm.sign (perm p) : ℤ) = -((-1 : ℤ) ^ (p.2 : ℕ))

attribute [nolint defsWithUnderscore]
  BoundaryCycle.numFacets BoundaryCycle.facets BoundaryCycle.partner BoundaryCycle.perm

/-- Edge matrix of cone `d`-simplex `k` with apex `x`, whose `j`-th row is
`V (C.facets k j) - x`. -/
@[nolint defsWithUnderscore]
def coneEdgeMatrix {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j c ↦ V (C.facets k j) c - x c

/-- Definitional unfolding of `coneEdgeMatrix`. -/
theorem coneEdgeMatrix_def {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets) :
    coneEdgeMatrix C x k = Matrix.of fun j c ↦ V (C.facets k j) c - x c := by rfl

/-- Entry formula for `coneEdgeMatrix`. -/
@[simp]
theorem coneEdgeMatrix_apply {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets)
    (j c : Fin d) :
    coneEdgeMatrix C x k j c = V (C.facets k j) c - x c := by rfl

/-- Oriented determinant of cone `d`-simplex `k` with apex `x`. -/
@[nolint defsWithUnderscore]
noncomputable def coneDet {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets) : ℝ :=
  (coneEdgeMatrix C x k).det

/-- Definitional unfolding of `coneDet`. -/
theorem coneDet_def {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets) :
    coneDet C x k = (coneEdgeMatrix C x k).det := by rfl

/-- Oriented Euclidean `d`-volume `coneDet / d!` of cone `d`-simplex `k`. -/
@[nolint defsWithUnderscore]
noncomputable def coneVol {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets) : ℝ :=
  coneDet C x k / (Nat.factorial d : ℝ)

/-- Definitional unfolding of `coneVol`. -/
theorem coneVol_def {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets) :
    coneVol C x k = coneDet C x k / (Nat.factorial d : ℝ) := by rfl

/-- Open polytope kernel `{x ∈ ℝ^d | ∀ k, 0 < coneDet C x k}` of valid interior star centers. -/
@[nolint defsWithUnderscore]
def polytopeKernel {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin C.numFacets, 0 < coneDet C x k}

/-- Definitional unfolding of `polytopeKernel`. -/
theorem polytopeKernel_def {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) :
    polytopeKernel C = {x | ∀ k : Fin C.numFacets, 0 < coneDet C x k} := by rfl

/-- Membership criterion for `polytopeKernel`. -/
@[simp]
theorem mem_polytopeKernel_iff {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    {C : BoundaryCycle d V} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ polytopeKernel C ↔ ∀ k : Fin C.numFacets, 0 < coneDet C x k := by rfl

/-- Outward facet cofactor vector of facet `k`. -/
@[nolint defsWithUnderscore]
noncomputable def baseCofactor {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (k : Fin C.numFacets) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((coneEdgeMatrix C 0 k).adjugate *ᵥ fun _ ↦ 1)

/-- Definitional unfolding of `baseCofactor`. -/
theorem baseCofactor_def {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (k : Fin C.numFacets) :
    baseCofactor C k = WithLp.toLp 2 ((coneEdgeMatrix C 0 k).adjugate *ᵥ fun _ ↦ 1) := by rfl

/-- Coordinate formula for `baseCofactor`. -/
@[simp]
theorem baseCofactor_apply {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (k : Fin C.numFacets) (c : Fin d) :
    baseCofactor C k c = ((coneEdgeMatrix C 0 k).adjugate *ᵥ fun _ ↦ 1) c := by rfl

/-- Unnormalized numerator `(coneEdgeMatrix C x k).adjugate *ᵥ (f_k - u)` of the piecewise-linear
gradient on cone `d`-simplex `k`. -/
@[nolint defsWithUnderscore]
noncomputable def gradNum {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((coneEdgeMatrix C x k).adjugate *ᵥ fun j ↦ f (C.facets k j) - u)

/-- Definitional unfolding of `gradNum`. -/
theorem gradNum_def {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) :
    gradNum C x u f k =
      WithLp.toLp 2 ((coneEdgeMatrix C x k).adjugate *ᵥ fun j ↦ f (C.facets k j) - u) := by rfl

/-- Coordinate formula for `gradNum`. -/
@[simp]
theorem gradNum_apply {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) (c : Fin d) :
    gradNum C x u f k c =
      ((coneEdgeMatrix C x k).adjugate *ᵥ fun j ↦ f (C.facets k j) - u) c := by rfl

/-- Exact piecewise-linear gradient on cone `d`-simplex
`(x, V (facets k 0), ..., V (facets k (d - 1)))` for center value `u` and boundary values `f`. -/
@[nolint defsWithUnderscore]
noncomputable def coneSimplexGrad {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) : EuclideanSpace ℝ (Fin d) :=
  (coneDet C x k)⁻¹ • gradNum C x u f k

/-- Definitional unfolding of `coneSimplexGrad`. -/
theorem coneSimplexGrad_def {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) :
    coneSimplexGrad C x u f k = (coneDet C x k)⁻¹ • gradNum C x u f k := by rfl

/-- Exact geometric characterization of `coneSimplexGrad`: on any nondegenerate cone `d`-simplex,
its inner product with every spoke `V (facets k j) - x` equals `f (facets k j) - u`. -/
theorem inner_coneSimplexGrad_sub {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) {x : EuclideanSpace ℝ (Fin d)} (u : ℝ) (f : Fin (d + 2) → ℝ)
    {k : Fin C.numFacets} (hdet : coneDet C x k ≠ 0) (j : Fin d) :
    ⟪coneSimplexGrad C x u f k, V (C.facets k j) - x⟫ = f (C.facets k j) - u := by
  rw [coneSimplexGrad_def, real_inner_smul_left, PiLp.inner_apply]
  simp only [gradNum_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  have hmul : ∑ c : Fin d, (V (C.facets k j) c - x c) *
      ((coneEdgeMatrix C x k).adjugate *ᵥ fun i ↦ f (C.facets k i) - u) c =
      ((coneEdgeMatrix C x k * (coneEdgeMatrix C x k).adjugate) *ᵥ
        fun i ↦ f (C.facets k i) - u) j := by rw [← Matrix.mulVec_mulVec]; rfl
  rw [hmul, Matrix.mul_adjugate, ← coneDet_def, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hdet]

/-- Uniqueness of the simplex gradient: any vector `g ∈ ℝ^d` matching all spoke differences
`⟪g, V (facets k j) - x⟫ = f (facets k j) - u` equals `coneSimplexGrad C x u f k`. -/
theorem eq_coneSimplexGrad_of_inner {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    {x : EuclideanSpace ℝ (Fin d)} (u : ℝ) (f : Fin (d + 2) → ℝ) {k : Fin C.numFacets}
    (hdet : coneDet C x k ≠ 0) {g : EuclideanSpace ℝ (Fin d)}
    (hg : ∀ j : Fin d, ⟪g, V (C.facets k j) - x⟫ = f (C.facets k j) - u) :
    g = coneSimplexGrad C x u f k := by
  have hmv : coneEdgeMatrix C x k *ᵥ g.ofLp = fun j ↦ f (C.facets k j) - u := by
    ext j; have hj := hg j; rw [PiLp.inner_apply] at hj
    simpa [coneEdgeMatrix_apply, mulVec, dotProduct, RCLike.inner_apply] using hj
  have hadj := congrArg ((coneEdgeMatrix C x k).adjugate *ᵥ ·) hmv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, ← coneDet_def, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hadj
  ext c
  simpa [coneSimplexGrad_def, gradNum_apply, inv_mul_cancel_left₀ hdet] using
    congrArg (fun v : Fin d → ℝ ↦ (coneDet C x k)⁻¹ * v c) hadj

private def diffMatrix {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (r₀ : Fin d → ℝ) (R : Fin (d + 2) → Fin d → ℝ)
    (k : Fin C.numFacets) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j c ↦ R (C.facets k j) c - r₀ c

private def augDiffMatrix {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (r₀ : Fin d → ℝ) (R : Fin (d + 2) → Fin d → ℝ)
    (k : Fin C.numFacets) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 r₀) fun j ↦ Fin.cons 1 (R (C.facets k j)))

private lemma det_diffMatrix_eq_det_aug {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (r₀ : Fin d → ℝ) (R : Fin (d + 2) → Fin d → ℝ) (k : Fin C.numFacets) :
    (diffMatrix C r₀ R k).det = (augDiffMatrix C r₀ R k).det := by
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of (Fin.cons (Fin.cons 1 0) fun j ↦ Fin.cons (-1) (Pi.single j 1))
  have hlt : E.IsLowerTriangular := by
    intro i j
    refine i.cases ?_ (fun i' ↦ ?_) <;> refine j.cases ?_ (fun j' ↦ ?_) <;> intro hij
    · exact False.elim (lt_irrefl _ hij)
    · rfl
    · exact False.elim (Fin.not_lt_zero _ hij)
    · have hne : i' ≠ j' := (Fin.succ_lt_succ_iff.mp hij).ne
      simp [E, hne.symm]
  have hdetE : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hlt]
    exact Finset.prod_eq_one fun i _ ↦ Fin.cases rfl (fun _ ↦ by simp [E]) i
  have hprod : (E * augDiffMatrix C r₀ R k).det = (diffMatrix C r₀ R k).det := by
    rw [Matrix.det_succ_column_zero]
    have h00 : (E * augDiffMatrix C r₀ R k) 0 0 = 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [E, augDiffMatrix]
    have hj0 : ∀ j : Fin d, (E * augDiffMatrix C r₀ R k) j.succ 0 = 0 := fun j ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [E, augDiffMatrix]
    rw [Fin.sum_univ_succ, h00]
    simp only [Fin.val_zero, pow_zero, one_mul, hj0, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
    congr 1; ext j c
    simp only [Matrix.submatrix_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [E, augDiffMatrix, diffMatrix, Pi.single_apply, sub_eq_neg_add]
  rw [Matrix.det_mul, hdetE, one_mul] at hprod; exact hprod.symm

private lemma det_diffMatrix_affine {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    {s t : ℝ} (hst : s + t = 1) (r₁ r₂ : Fin d → ℝ) (R : Fin (d + 2) → Fin d → ℝ)
    (k : Fin C.numFacets) :
    (diffMatrix C (s • r₁ + t • r₂) R k).det =
      s * (diffMatrix C r₁ R k).det + t * (diffMatrix C r₂ R k).det := by
  rw [det_diffMatrix_eq_det_aug, det_diffMatrix_eq_det_aug, det_diffMatrix_eq_det_aug]
  let M₀ := augDiffMatrix C 0 R k
  have hup : ∀ r : Fin d → ℝ, augDiffMatrix C r R k = M₀.updateRow 0 (Fin.cons 1 r) := fun r ↦ by
    ext i c; exact Fin.cases (by simp [augDiffMatrix, M₀]) (fun _ ↦ by simp [augDiffMatrix, M₀]) i
  have hcomb : Fin.cons (1 : ℝ) (s • r₁ + t • r₂) = s • Fin.cons 1 r₁ + t • Fin.cons 1 r₂ := by
    ext c; exact Fin.cases (by simp [hst]) (fun _ ↦ by simp) c
  rw [hup (s • r₁ + t • r₂), hcomb, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_smul, ← hup r₁, ← hup r₂]

private lemma sum_ridge_det_eq_zero {d' : ℕ}
    {V : Fin (d' + 1 + 2) → EuclideanSpace ℝ (Fin (d' + 1))}
    (C : BoundaryCycle (d' + 1) V) (ψ : Fin (d' + 1 + 2) → Fin d' → ℝ) :
    ∑ k : Fin C.numFacets, ∑ r : Fin (d' + 1),
      (-1 : ℝ) ^ (r : ℕ) * (Matrix.of fun i q ↦ ψ (C.facets k (r.succAbove i)) q).det = 0 := by
  let term : Fin C.numFacets × Fin (d' + 1) → ℝ := fun p ↦
    (-1 : ℝ) ^ (p.2 : ℕ) * (Matrix.of fun i q ↦ ψ (C.facets p.1 (p.2.succAbove i)) q).det
  suffices hS : ∑ p : Fin C.numFacets × Fin (d' + 1), term p = 0 by
    simpa [Fintype.sum_prod_type, term] using hS
  have hinv := Fintype.sum_equiv C.partner_involutive.toPerm (fun p ↦ term (C.partner p)) term
    fun _ ↦ rfl
  have hneg : ∀ p, term (C.partner p) = -term p := fun p ↦ by
    dsimp only [term]
    have hgl : (Matrix.of fun i q ↦ ψ (C.facets (C.partner p).1 ((C.partner p).2.succAbove i)) q) =
        (Matrix.of fun i q ↦ ψ (C.facets p.1 (p.2.succAbove i)) q).submatrix (C.perm p) id := by
      ext i q; dsimp; exact congrArg (fun v ↦ ψ v q) (C.partner_gluing p i)
    have hsgn : (-1 : ℝ) ^ ((C.partner p).2 : ℕ) * (Equiv.Perm.sign (C.perm p) : ℝ) =
        -((-1 : ℝ) ^ (p.2 : ℕ)) := by exact_mod_cast C.partner_sign p
    rw [hgl, Matrix.det_permute, ← mul_assoc, hsgn, neg_mul]
  simp_rw [hneg, Finset.sum_neg_distrib] at hinv; linarith

private lemma sum_det_diffMatrix_eq {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (r₀ : Fin d → ℝ) (R : Fin (d + 2) → Fin d → ℝ) :
    ∑ k : Fin C.numFacets, (diffMatrix C r₀ R k).det =
      ∑ k : Fin C.numFacets, (Matrix.of fun j c ↦ R (C.facets k j) c).det := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hexp : ∀ k : Fin C.numFacets, (diffMatrix C r₀ R k).det =
      (Matrix.of fun j c ↦ R (C.facets k j) c).det +
      ∑ c : Fin (d' + 1), (-1 : ℝ) ^ (c.succ : ℕ) * r₀ c *
        ∑ r : Fin (d' + 1), (-1 : ℝ) ^ (r : ℕ) *
          (Matrix.of fun i q ↦ R (C.facets k (r.succAbove i)) (c.succAbove q)).det := fun k ↦ by
    rw [det_diffMatrix_eq_det_aug, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [augDiffMatrix, Matrix.of_apply, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero]
    refine congrArg₂ (· + ·) (by congr 1)
      (Finset.sum_congr rfl fun c _ ↦ ?_)
    congr 1; rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcol0 : ((Matrix.of (Fin.cons (Fin.cons 1 r₀) fun j ↦
        Fin.cons 1 (R (C.facets k j)))).submatrix Fin.succ c.succ.succAbove) r 0 = 1 := by simp
    rw [hcol0, mul_one]; congr 2; ext i q; simp [Fin.succ_succAbove_succ]
  simp_rw [hexp, Finset.sum_add_distrib]
  suffices hzero : ∑ x : Fin C.numFacets, ∑ c : Fin (d' + 1), (-1 : ℝ) ^ (c.succ : ℕ) * r₀ c *
      ∑ r : Fin (d' + 1), (-1 : ℝ) ^ (r : ℕ) *
        (Matrix.of fun i q ↦ R (C.facets x (r.succAbove i)) (c.succAbove q)).det = 0 by
    rw [hzero, add_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun c _ ↦ by
    rw [← Finset.mul_sum, sum_ridge_det_eq_zero C (fun v q ↦ R v (c.succAbove q)), mul_zero]

private lemma gradNum_apply_eq_det_diffMatrix {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) (l : Fin d) :
    gradNum C x u f k l =
      (diffMatrix C (Function.update x.ofLp l u)
        (fun v ↦ Function.update (V v).ofLp l (f v)) k).det := by
  rw [gradNum_apply, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  congr 1; ext j c
  by_cases hcl : c = l
  · subst hcl; simp [diffMatrix]
  · simp [diffMatrix, coneEdgeMatrix_apply, hcl]

/-- Total star-triangulation volume `∑ k, coneVol C x k` is independent of the center `x`. -/
theorem sum_coneVol_eq {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin C.numFacets, coneVol C x k = ∑ k : Fin C.numFacets, coneVol C y k := by
  simp only [coneVol_def, ← Finset.sum_div]; congr 1
  change ∑ k, (diffMatrix C x.ofLp (fun v ↦ (V v).ofLp) k).det =
    ∑ k, (diffMatrix C y.ofLp (fun v ↦ (V v).ofLp) k).det
  rw [sum_det_diffMatrix_eq, sum_det_diffMatrix_eq]

/-- Discrete divergence theorem: `∑ k, gradNum C x u f k` is independent of `(x, u)`. -/
theorem sum_gradNum_eq {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x y : EuclideanSpace ℝ (Fin d)) (u w : ℝ)
    (f : Fin (d + 2) → ℝ) :
    ∑ k : Fin C.numFacets, gradNum C x u f k = ∑ k : Fin C.numFacets, gradNum C y w f k := by
  ext l
  change (∑ k, gradNum C x u f k).ofLp l = (∑ k, gradNum C y w f k).ofLp l
  simp only [WithLp.ofLp_sum, Finset.sum_apply, gradNum_apply_eq_det_diffMatrix]
  rw [sum_det_diffMatrix_eq, sum_det_diffMatrix_eq]

private lemma baseCofactor_eq_gradNum {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin C.numFacets) :
    baseCofactor C k = gradNum C x (-1) 0 k := by
  ext l
  have h1 : baseCofactor C k l = gradNum C 0 (-1) 0 k l := by simp
  rw [h1, gradNum_apply_eq_det_diffMatrix, gradNum_apply_eq_det_diffMatrix,
    det_diffMatrix_eq_det_aug, det_diffMatrix_eq_det_aug]
  have hexp : ∀ y : EuclideanSpace ℝ (Fin d),
      (augDiffMatrix C (Function.update y.ofLp l (-1))
        (fun v ↦ Function.update (V v).ofLp l 0) k).det =
      (-1 : ℝ) ^ (0 + (l.succ : ℕ)) * (-1) *
        (Matrix.of fun (i c : Fin d) ↦
          @Fin.cons d (fun _ ↦ ℝ) 1 (V (C.facets k i)).ofLp (l.succ.succAbove c)).det :=
    fun y ↦ by
      rw [Matrix.det_succ_column _ l.succ, Fin.sum_univ_succ]
      have h0 : augDiffMatrix C (Function.update y.ofLp l (-1))
          (fun v ↦ Function.update (V v).ofLp l 0) k 0 l.succ = -1 := by simp [augDiffMatrix]
      have hj : ∀ j : Fin d, augDiffMatrix C (Function.update y.ofLp l (-1))
          (fun v ↦ Function.update (V v).ofLp l 0) k j.succ l.succ = 0 := fun j ↦ by
        simp [augDiffMatrix]
      rw [h0]; simp only [Fin.val_zero, hj, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      congr 2; ext i c; simp [augDiffMatrix]
  simp only [Pi.zero_apply]; rw [hexp 0, hexp x]

/-- Closedness of the boundary `(d - 1)`-cycle: outward facet cofactor vectors sum to zero. -/
theorem sum_baseCofactor_eq_zero {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) : ∑ k : Fin C.numFacets, baseCofactor C k = 0 := by
  simp_rw [baseCofactor_eq_gradNum C 0]
  rw [sum_gradNum_eq C 0 0 (-1) 0 0]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  ext l; simp [← Pi.zero_def]

private lemma gradNum_eq_sub_smul {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ)
    (k : Fin C.numFacets) :
    gradNum C x u f k = gradNum C x 0 f k - u • baseCofactor C k := by
  rw [baseCofactor_eq_gradNum C x k]; ext l
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradNum_apply]
  have hvec : (fun j ↦ f (C.facets k j) - u) =
      (fun j ↦ f (C.facets k j) - 0) - u • (fun _ ↦ (0 : ℝ) - (-1)) := by ext j; simp
  rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul]; rfl

/-- Piecewise-linear star-triangulation Dirichlet energy `∑ k, coneVol_k ‖coneSimplexGrad_k‖^2`. -/
@[nolint defsWithUnderscore]
noncomputable def starPolytopeEnergy {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ) : ℝ :=
  ∑ k : Fin C.numFacets, coneVol C x k * ‖coneSimplexGrad C x u f k‖ ^ 2

/-- Definitional unfolding of `starPolytopeEnergy`. -/
theorem starPolytopeEnergy_def {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (f : Fin (d + 2) → ℝ) :
    starPolytopeEnergy C x u f =
      ∑ k : Fin C.numFacets, coneVol C x k * ‖coneSimplexGrad C x u f k‖ ^ 2 := by rfl

/-- Center stiffness weight `A(x) = ∑ k, ‖baseCofactor_k‖^2 / (d! * coneDet_k(x))` governing the
quadratic dependence of `starPolytopeEnergy` on `u`. -/
@[nolint defsWithUnderscore]
noncomputable def polytopeWeightSum {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin C.numFacets, ‖baseCofactor C k‖ ^ 2 / ((Nat.factorial d : ℝ) * coneDet C x k)

/-- Definitional unfolding of `polytopeWeightSum`. -/
theorem polytopeWeightSum_def {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) :
    polytopeWeightSum C x =
      ∑ k : Fin C.numFacets,
        ‖baseCofactor C k‖ ^ 2 / ((Nat.factorial d : ℝ) * coneDet C x k) := by
  have _ := C.numFacets_pos
  exact rfl

/-- Optimal harmonic center value `u^*(x; f)` minimizing `u ↦ starPolytopeEnergy C x u f`. -/
@[nolint defsWithUnderscore]
noncomputable def optStarPolytopeValue {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (f : Fin (d + 2) → ℝ) : ℝ :=
  (∑ k : Fin C.numFacets,
    ⟪baseCofactor C k, gradNum C x 0 f k⟫ / ((Nat.factorial d : ℝ) * coneDet C x k)) /
    polytopeWeightSum C x

/-- Definitional unfolding of `optStarPolytopeValue`. -/
theorem optStarPolytopeValue_def {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (f : Fin (d + 2) → ℝ) :
    optStarPolytopeValue C x f =
      (∑ k : Fin C.numFacets,
        ⟪baseCofactor C k, gradNum C x 0 f k⟫ / ((Nat.factorial d : ℝ) * coneDet C x k)) /
        polytopeWeightSum C x := by rfl

/-- Reduced star-triangulation Dirichlet energy `E^*(x; f) = E(x, u^*(x; f); f)`. -/
@[nolint defsWithUnderscore]
noncomputable def optStarPolytopeEnergy {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (f : Fin (d + 2) → ℝ) : ℝ :=
  starPolytopeEnergy C x (optStarPolytopeValue C x f) f

/-- Definitional unfolding of `optStarPolytopeEnergy`. -/
theorem optStarPolytopeEnergy_def {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (f : Fin (d + 2) → ℝ) :
    optStarPolytopeEnergy C x f = starPolytopeEnergy C x (optStarPolytopeValue C x f) f := by rfl

/-- Positivity of `polytopeWeightSum C x` on `polytopeKernel C`. -/
theorem polytopeWeightSum_pos {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    {C : BoundaryCycle d V} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) :
    0 < polytopeWeightSum C x := by
  rw [polytopeWeightSum_def]
  refine Finset.sum_pos (fun k _ ↦ ?_)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.numFacets_pos))
  have hbc : baseCofactor C k ≠ 0 := fun h0 ↦ by
    have hmul : coneEdgeMatrix C x k *ᵥ (baseCofactor C k).ofLp = fun _ ↦ coneDet C x k := by
      rw [baseCofactor_eq_gradNum C x k, gradNum_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, ← coneDet_def, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext; simp
    rw [h0] at hmul
    have h0app := congrFun hmul (0 : Fin d)
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply] at h0app
    exact (hx k).ne' h0app.symm
  exact div_pos (pow_pos (norm_pos_iff.mpr hbc) 2)
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) (hx k))

private lemma starPolytopeEnergy_eq_sum_gradNum {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {C : BoundaryCycle d V}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) (u : ℝ) (f : Fin (d + 2) → ℝ) :
    starPolytopeEnergy C x u f =
      ∑ k : Fin C.numFacets, ‖gradNum C x u f k‖ ^ 2 / ((Nat.factorial d : ℝ) * coneDet C x k) := by
  rw [starPolytopeEnergy_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd : coneDet C x k ≠ 0 := (hx k).ne'
  have hf' : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [coneVol_def, coneSimplexGrad_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  field_simp [hd, hf']

/-- Exact quadratic completion of `starPolytopeEnergy` around `optStarPolytopeValue`. -/
theorem starPolytopeEnergy_eq_opt_add {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {C : BoundaryCycle d V}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) (u : ℝ) (f : Fin (d + 2) → ℝ) :
    starPolytopeEnergy C x u f =
      optStarPolytopeEnergy C x f +
        polytopeWeightSum C x * (u - optStarPolytopeValue C x f) ^ 2 := by
  have hquad : ∀ v : ℝ, starPolytopeEnergy C x v f =
      polytopeWeightSum C x * v ^ 2 -
        2 * v * (∑ k : Fin C.numFacets,
          ⟪baseCofactor C k, gradNum C x 0 f k⟫ / ((Nat.factorial d : ℝ) * coneDet C x k)) +
        starPolytopeEnergy C x 0 f := fun v ↦ by
    rw [starPolytopeEnergy_eq_sum_gradNum hx v f, starPolytopeEnergy_eq_sum_gradNum hx 0 f,
      polytopeWeightSum_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnsq : ‖gradNum C x v f k‖ ^ 2 =
        ‖gradNum C x 0 f k‖ ^ 2 - 2 * v * ⟪baseCofactor C k, gradNum C x 0 f k⟫ +
          v ^ 2 * ‖baseCofactor C k‖ ^ 2 := by
      rw [gradNum_eq_sub_smul C x v f k, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, real_inner_smul_right, real_inner_comm (baseCofactor C k)]; ring
    rw [hnsq]; ring
  have hu : polytopeWeightSum C x * optStarPolytopeValue C x f = ∑ k : Fin C.numFacets,
      ⟪baseCofactor C k, gradNum C x 0 f k⟫ / ((Nat.factorial d : ℝ) * coneDet C x k) := by
    rw [optStarPolytopeValue_def]; exact mul_div_cancel₀ _ (polytopeWeightSum_pos hx).ne'
  rw [optStarPolytopeEnergy_def, hquad u, hquad (optStarPolytopeValue C x f)]
  linear_combination 2 * (u - optStarPolytopeValue C x f) * hu

/-- `optStarPolytopeValue C x f` uniquely minimizes `u ↦ starPolytopeEnergy C x u f`. -/
theorem starPolytopeEnergy_ge_opt {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {C : BoundaryCycle d V}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) (u : ℝ) (f : Fin (d + 2) → ℝ) :
    optStarPolytopeEnergy C x f ≤ starPolytopeEnergy C x u f := by
  rw [starPolytopeEnergy_eq_opt_add hx u f]
  nlinarith [polytopeWeightSum_pos hx, sq_nonneg (u - optStarPolytopeValue C x f)]

/-- Linear precision and affine shift invariance of `optStarPolytopeEnergy`: adding affine vertex
values `L ∘ V` shifts `optStarPolytopeEnergy C x` by an `x`-independent constant across
`polytopeKernel C`. -/
theorem optStarPolytopeEnergy_add_affine {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytopeKernel C) (hy : y ∈ polytopeKernel C)
    (f : Fin (d + 2) → ℝ) (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    optStarPolytopeEnergy C x (f + fun i ↦ L (V i)) -
      optStarPolytopeEnergy C y (f + fun i ↦ L (V i)) =
      optStarPolytopeEnergy C x f - optStarPolytopeEnergy C y f := by
  set p := affineMapEquivProd d L
  set a : EuclideanSpace ℝ (Fin d) := p.1
  have hL_eq : L = innerAffineMap a p.2 := ((affineMapEquivProd d).left_inv L).symm
  have hdiff_L : ∀ z w : EuclideanSpace ℝ (Fin d), ⟪a, w - z⟫ = L w - L z := fun z w ↦ by
    rw [hL_eq]; change ⟪a, w - z⟫ = (⟪a, w⟫ + p.2) - (⟪a, z⟫ + p.2); rw [inner_sub_right]; ring
  set fL : Fin (d + 2) → ℝ := fun i ↦ L (V i)
  have hshift : ∀ z ∈ polytopeKernel C,
      optStarPolytopeEnergy C z (f + fL) - optStarPolytopeEnergy C z f =
        (∑ k : Fin C.numFacets, coneVol C z k) * ‖a‖ ^ 2 +
          (2 / (Nat.factorial d : ℝ)) * ⟪a, ∑ k : Fin C.numFacets, gradNum C z 0 f k⟫ := by
    intro z hz
    have hg_aff : ∀ k, coneSimplexGrad C z (L z) fL k = a := fun k ↦
      (eq_coneSimplexGrad_of_inner C (L z) fL (hz k).ne' fun j ↦ hdiff_L z (V (C.facets k j))).symm
    have hE_u : ∀ u : ℝ, starPolytopeEnergy C z (u + L z) (f + fL) =
        starPolytopeEnergy C z u f + ((∑ k : Fin C.numFacets, coneVol C z k) * ‖a‖ ^ 2 +
          (2 / (Nat.factorial d : ℝ)) * ⟪a, ∑ k : Fin C.numFacets, gradNum C z 0 f k⟫) :=
      fun u ↦ by
        have hg_sum : ∀ k, coneSimplexGrad C z (u + L z) (f + fL) k =
            coneSimplexGrad C z u f k + a := fun k ↦ by
          rw [← hg_aff k, coneSimplexGrad_def, coneSimplexGrad_def, coneSimplexGrad_def, ← smul_add]
          congr 1; ext l
          simp only [PiLp.add_apply, gradNum_apply]
          rw [← Pi.add_apply, ← Matrix.mulVec_add]; congr 1; ext j; simp [Pi.add_apply]; ring
        have hflux : ∑ k : Fin C.numFacets, 2 * coneVol C z k * ⟪a, coneSimplexGrad C z u f k⟫ =
            (2 / (Nat.factorial d : ℝ)) * ⟪a, ∑ k : Fin C.numFacets, gradNum C z 0 f k⟫ := by
          have hterm : ∀ k, 2 * coneVol C z k * ⟪a, coneSimplexGrad C z u f k⟫ =
              (2 / (Nat.factorial d : ℝ)) * ⟪a, gradNum C z u f k⟫ := fun k ↦ by
            have hd := (hz k).ne'
            rw [coneVol_def, coneSimplexGrad_def, real_inner_smul_right]; field_simp [hd]
          simp_rw [hterm, ← Finset.mul_sum, ← inner_sum, sum_gradNum_eq C z z u 0 f]
        rw [starPolytopeEnergy_def, starPolytopeEnergy_def, Finset.sum_mul, ← hflux,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hg_sum k, norm_add_sq_real, real_inner_comm (coneSimplexGrad C z u f k) a]; ring
    have hle : optStarPolytopeEnergy C z (f + fL) ≤ optStarPolytopeEnergy C z f +
        ((∑ k, coneVol C z k) * ‖a‖ ^ 2 + (2 / (Nat.factorial d : ℝ)) *
          ⟪a, ∑ k, gradNum C z 0 f k⟫) :=
      (starPolytopeEnergy_ge_opt hz (optStarPolytopeValue C z f + L z) (f + fL)).trans_eq
        (hE_u (optStarPolytopeValue C z f))
    have hge : optStarPolytopeEnergy C z f +
        ((∑ k, coneVol C z k) * ‖a‖ ^ 2 + (2 / (Nat.factorial d : ℝ)) *
          ⟪a, ∑ k, gradNum C z 0 f k⟫) ≤ optStarPolytopeEnergy C z (f + fL) := by
      have h := hE_u (optStarPolytopeValue C z (f + fL) - L z)
      rw [sub_add_cancel, ← optStarPolytopeEnergy_def] at h
      linarith [starPolytopeEnergy_ge_opt hz (optStarPolytopeValue C z (f + fL) - L z) f]
    linarith
  have h1 := hshift x hx; have h2 := hshift y hy
  rw [sum_coneVol_eq C x y, sum_gradNum_eq C x y 0 0 f] at h1; linarith

/-- Homogeneity `optStarPolytopeEnergy C x (c • f) = c ^ 2 * optStarPolytopeEnergy C x f`. -/
theorem optStarPolytopeEnergy_smul {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) (f : Fin (d + 2) → ℝ) :
    optStarPolytopeEnergy C x (c • f) = c ^ 2 * optStarPolytopeEnergy C x f := by
  have hgn0 : ∀ k, gradNum C x 0 (c • f) k = c • gradNum C x 0 f k := fun k ↦ by
    ext l; simp only [PiLp.smul_apply, smul_eq_mul, gradNum_apply]
    have hv : (fun j ↦ (c • f) (C.facets k j) - 0) = c • fun j ↦ f (C.facets k j) - 0 := by
      ext j; simp
    rw [hv, Matrix.mulVec_smul]; rfl
  have hu : optStarPolytopeValue C x (c • f) = c * optStarPolytopeValue C x f := by
    simp only [optStarPolytopeValue_def, hgn0, real_inner_smul_right]
    have hsum : ∑ k : Fin C.numFacets,
        (c * ⟪baseCofactor C k, gradNum C x 0 f k⟫) / ((Nat.factorial d : ℝ) * coneDet C x k) =
        c * ∑ k : Fin C.numFacets,
          ⟪baseCofactor C k, gradNum C x 0 f k⟫ / ((Nat.factorial d : ℝ) * coneDet C x k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, mul_div_assoc]
  have hg : ∀ k, coneSimplexGrad C x (c * optStarPolytopeValue C x f) (c • f) k =
      c • coneSimplexGrad C x (optStarPolytopeValue C x f) f k := fun k ↦ by
    rw [coneSimplexGrad_def, coneSimplexGrad_def,
      gradNum_eq_sub_smul C x (c * optStarPolytopeValue C x f) (c • f) k,
      gradNum_eq_sub_smul C x (optStarPolytopeValue C x f) f k, hgn0 k, mul_smul, ← smul_sub,
      smul_comm]
  rw [optStarPolytopeEnergy_def, hu, starPolytopeEnergy_def, optStarPolytopeEnergy_def,
    starPolytopeEnergy_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hg k, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Convexity of `polytopeKernel C`. -/
theorem convex_polytopeKernel {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) : Convex ℝ (polytopeKernel C) := by
  intro x₁ hx₁ x₂ hx₂ s t hs ht hst k
  have haff : coneDet C (s • x₁ + t • x₂) k = s * coneDet C x₁ k + t * coneDet C x₂ k :=
    det_diffMatrix_affine C hst x₁.ofLp x₂.ofLp (fun v ↦ (V v).ofLp) k
  rw [haff]
  rcases hs.eq_or_lt with rfl | hs'
  · simpa [show t = 1 by linarith] using hx₂ k
  · exact add_pos_of_pos_of_nonneg (mul_pos hs' (hx₁ k)) (mul_nonneg ht (hx₂ k).le)

private lemma optStarPolytopeEnergy_convex_comb_diff {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V) (f : Fin (d + 2) → ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ polytopeKernel C) (hx₂ : x₂ ∈ polytopeKernel C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s * optStarPolytopeEnergy C x₁ f + t * optStarPolytopeEnergy C x₂ f) -
      optStarPolytopeEnergy C (s • x₁ + t • x₂) f =
      polytopeWeightSum C (s • x₁ + t • x₂) *
        (s * optStarPolytopeValue C x₁ f + t * optStarPolytopeValue C x₂ f -
          optStarPolytopeValue C (s • x₁ + t • x₂) f) ^ 2 +
      ∑ k : Fin C.numFacets, s * t *
        ‖((Nat.factorial d : ℝ) * coneDet C x₂ k) •
            gradNum C x₁ (optStarPolytopeValue C x₁ f) f k -
          ((Nat.factorial d : ℝ) * coneDet C x₁ k) •
            gradNum C x₂ (optStarPolytopeValue C x₂ f) f k‖ ^ 2 /
        (((Nat.factorial d : ℝ) * coneDet C x₁ k) * ((Nat.factorial d : ℝ) * coneDet C x₂ k) *
          ((Nat.factorial d : ℝ) * coneDet C (s • x₁ + t • x₂) k)) := by
  have hx := convex_polytopeKernel C hx₁ hx₂ hs ht hst
  set u₁ := optStarPolytopeValue C x₁ f; set u₂ := optStarPolytopeValue C x₂ f
  have hopt := starPolytopeEnergy_eq_opt_add hx (s * u₁ + t * u₂) f
  suffices hsum : (s * optStarPolytopeEnergy C x₁ f + t * optStarPolytopeEnergy C x₂ f) -
      starPolytopeEnergy C (s • x₁ + t • x₂) (s * u₁ + t * u₂) f =
      ∑ k : Fin C.numFacets, s * t *
        ‖((Nat.factorial d : ℝ) * coneDet C x₂ k) • gradNum C x₁ u₁ f k -
          ((Nat.factorial d : ℝ) * coneDet C x₁ k) • gradNum C x₂ u₂ f k‖ ^ 2 /
        (((Nat.factorial d : ℝ) * coneDet C x₁ k) * ((Nat.factorial d : ℝ) * coneDet C x₂ k) *
          ((Nat.factorial d : ℝ) * coneDet C (s • x₁ + t • x₂) k)) by linarith
  rw [optStarPolytopeEnergy_def, optStarPolytopeEnergy_def, starPolytopeEnergy_eq_sum_gradNum hx₁,
    starPolytopeEnergy_eq_sum_gradNum hx₂, starPolytopeEnergy_eq_sum_gradNum hx, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hgn : gradNum C (s • x₁ + t • x₂) (s * u₁ + t * u₂) f k =
      s • gradNum C x₁ u₁ f k + t • gradNum C x₂ u₂ f k := by
    ext l
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradNum_apply_eq_det_diffMatrix]
    have hupd : Function.update (s • x₁ + t • x₂).ofLp l (s * u₁ + t * u₂) =
        s • Function.update x₁.ofLp l u₁ + t • Function.update x₂.ofLp l u₂ := by
      ext c; by_cases hcl : c = l <;> simp [Function.update, hcl]
    rw [hupd]; exact det_diffMatrix_affine C hst _ _ _ k
  have hdet : (Nat.factorial d : ℝ) * coneDet C (s • x₁ + t • x₂) k =
      s * ((Nat.factorial d : ℝ) * coneDet C x₁ k) +
        t * ((Nat.factorial d : ℝ) * coneDet C x₂ k) := by
    have ha : coneDet C (s • x₁ + t • x₂) k = s * coneDet C x₁ k + t * coneDet C x₂ k :=
      det_diffMatrix_affine C hst x₁.ofLp x₂.ofLp (fun v ↦ (V v).ofLp) k
    rw [ha]; ring
  have hfac : (0 : ℝ) < Nat.factorial d := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [hgn, hdet]
  exact normSq_div_convex_comb_sub (gradNum C x₁ u₁ f k) (gradNum C x₂ u₂ f k)
    (mul_pos hfac (hx₁ k)) (mul_pos hfac (hx₂ k)) hs ht hst

/-- Convexity of `x ↦ optStarPolytopeEnergy C x f` on `polytopeKernel C`. -/
theorem convexOn_optStarPolytopeEnergy {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V) (f : Fin (d + 2) → ℝ) :
    ConvexOn ℝ (polytopeKernel C) (fun x ↦ optStarPolytopeEnergy C x f) := by
  refine ⟨convex_polytopeKernel C, fun x₁ hx₁ x₂ hx₂ s t hs ht hst ↦ ?_⟩
  have hx := convex_polytopeKernel C hx₁ hx₂ hs ht hst
  have hdiff := optStarPolytopeEnergy_convex_comb_diff C f hx₁ hx₂ hs ht hst
  have hpw := polytopeWeightSum_pos hx
  have hsum_nn : 0 ≤ ∑ k : Fin C.numFacets, s * t *
      ‖((Nat.factorial d : ℝ) * coneDet C x₂ k) •
          gradNum C x₁ (optStarPolytopeValue C x₁ f) f k -
        ((Nat.factorial d : ℝ) * coneDet C x₁ k) •
          gradNum C x₂ (optStarPolytopeValue C x₂ f) f k‖ ^ 2 /
      (((Nat.factorial d : ℝ) * coneDet C x₁ k) * ((Nat.factorial d : ℝ) * coneDet C x₂ k) *
        ((Nat.factorial d : ℝ) * coneDet C (s • x₁ + t • x₂) k)) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hfac : (0 : ℝ) < Nat.factorial d := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have h1 := hx₁ k; have h2 := hx₂ k; have h3 := hx k
    positivity
  simp only [smul_eq_mul]; nlinarith [sq_nonneg (s * optStarPolytopeValue C x₁ f +
    t * optStarPolytopeValue C x₂ f - optStarPolytopeValue C (s • x₁ + t • x₂) f)]

/-- Equality condition in Jensen's inequality for `optStarPolytopeEnergy`: when a strict convex
combination `s • x₁ + t • x₂` (`0 < s`, `0 < t`, `s + t = 1`) achieves equality in convexity on
`polytopeKernel C`, the optimal center value is affine along the segment and all cone simplex
gradients at `x₁` and `x₂` coincide. -/
theorem eq_coneSimplexGrad_and_optValue_of_convex_eq {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V) (f : Fin (d + 2) → ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ polytopeKernel C) (hx₂ : x₂ ∈ polytopeKernel C)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (heq : optStarPolytopeEnergy C (s • x₁ + t • x₂) f =
      s * optStarPolytopeEnergy C x₁ f + t * optStarPolytopeEnergy C x₂ f) :
    optStarPolytopeValue C (s • x₁ + t • x₂) f =
      s * optStarPolytopeValue C x₁ f + t * optStarPolytopeValue C x₂ f ∧
    ∀ k : Fin C.numFacets, coneSimplexGrad C x₁ (optStarPolytopeValue C x₁ f) f k =
      coneSimplexGrad C x₂ (optStarPolytopeValue C x₂ f) f k := by
  have hx := convex_polytopeKernel C hx₁ hx₂ hs.le ht.le hst
  have hdiff := optStarPolytopeEnergy_convex_comb_diff C f hx₁ hx₂ hs.le ht.le hst
  rw [heq, sub_self] at hdiff
  have hfac : (0 : ℝ) < Nat.factorial d := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin C.numFacets)), 0 ≤ s * t *
      ‖((Nat.factorial d : ℝ) * coneDet C x₂ k) •
          gradNum C x₁ (optStarPolytopeValue C x₁ f) f k -
        ((Nat.factorial d : ℝ) * coneDet C x₁ k) •
          gradNum C x₂ (optStarPolytopeValue C x₂ f) f k‖ ^ 2 /
      (((Nat.factorial d : ℝ) * coneDet C x₁ k) * ((Nat.factorial d : ℝ) * coneDet C x₂ k) *
        ((Nat.factorial d : ℝ) * coneDet C (s • x₁ + t • x₂) k)) := fun k _ ↦ by
    have h1 := hx₁ k; have h2 := hx₂ k; have h3 := hx k; positivity
  have hsum_nn := Finset.sum_nonneg hnn
  have hpw := polytopeWeightSum_pos hx
  have hsq0 : (s * optStarPolytopeValue C x₁ f + t * optStarPolytopeValue C x₂ f -
      optStarPolytopeValue C (s • x₁ + t • x₂) f) ^ 2 = 0 := by nlinarith
  have hsum0 : ∑ k : Fin C.numFacets, s * t *
      ‖((Nat.factorial d : ℝ) * coneDet C x₂ k) •
          gradNum C x₁ (optStarPolytopeValue C x₁ f) f k -
        ((Nat.factorial d : ℝ) * coneDet C x₁ k) •
          gradNum C x₂ (optStarPolytopeValue C x₂ f) f k‖ ^ 2 /
      (((Nat.factorial d : ℝ) * coneDet C x₁ k) * ((Nat.factorial d : ℝ) * coneDet C x₂ k) *
        ((Nat.factorial d : ℝ) * coneDet C (s • x₁ + t • x₂) k)) = 0 := by
    rw [hsq0, mul_zero, zero_add] at hdiff; exact hdiff.symm
  refine ⟨by linarith [sq_eq_zero_iff.mp hsq0], fun k ↦ ?_⟩
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k (Finset.mem_univ k)
  have hden : (((Nat.factorial d : ℝ) * coneDet C x₁ k) *
      ((Nat.factorial d : ℝ) * coneDet C x₂ k) *
      ((Nat.factorial d : ℝ) * coneDet C (s • x₁ + t • x₂) k)) ≠ 0 := by
    have h1 := hx₁ k; have h2 := hx₂ k; have h3 := hx k; positivity
  rw [div_eq_zero_iff] at hk0
  have hnum0 := hk0.resolve_right hden
  have hst0 : s * t ≠ 0 := mul_ne_zero hs.ne' ht.ne'
  have hvec0 : ((Nat.factorial d : ℝ) * coneDet C x₂ k) •
      gradNum C x₁ (optStarPolytopeValue C x₁ f) f k -
      ((Nat.factorial d : ℝ) * coneDet C x₁ k) •
      gradNum C x₂ (optStarPolytopeValue C x₂ f) f k = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum0).resolve_left hst0))
  have heq_smul := sub_eq_zero.mp hvec0
  have hc := congrArg
    ((((Nat.factorial d : ℝ) * coneDet C x₁ k * coneDet C x₂ k)⁻¹) • ·) heq_smul
  simp only [smul_smul] at hc
  have hd1 := (hx₁ k).ne'; have hd2 := (hx₂ k).ne'; have hdf := hfac.ne'
  have hc1 : ((Nat.factorial d : ℝ) * coneDet C x₁ k * coneDet C x₂ k)⁻¹ *
      ((Nat.factorial d : ℝ) * coneDet C x₂ k) = (coneDet C x₁ k)⁻¹ := by
    field_simp [hd1, hd2, hdf]
  have hc2 : ((Nat.factorial d : ℝ) * coneDet C x₁ k * coneDet C x₂ k)⁻¹ *
      ((Nat.factorial d : ℝ) * coneDet C x₁ k) = (coneDet C x₂ k)⁻¹ := by
    field_simp [hd1, hd2, hdf]
  rw [hc1, hc2] at hc; rw [coneSimplexGrad_def, coneSimplexGrad_def]; exact hc

/-- Data-independence of optimal insertion locations for `(d + 2)`-polytopes in `ℝ^d`: when the
vertices `V` affinely span `ℝ^d`, any two non-affine boundary data vectors `f₁, f₂` have the exact
same set of minimizers on `polytopeKernel C`. -/
theorem optStarPolytopeEnergy_min_iff_of_nonAffine {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (hspan : affineSpan ℝ (Set.range V) = ⊤) {f₁ f₂ : Fin (d + 2) → ℝ}
    (hf₁ : WithLp.toLp 2 f₁ ∉ affineSubspaceHD d V)
    (hf₂ : WithLp.toLp 2 f₂ ∉ affineSubspaceHD d V)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ polytopeKernel C) :
    IsMinOn (fun x ↦ optStarPolytopeEnergy C x f₁) (polytopeKernel C) x₀ ↔
      IsMinOn (fun x ↦ optStarPolytopeEnergy C x f₂) (polytopeKernel C) x₀ := by
  have horth_rank := (finrank_ortho_affineEvalHD d hspan).2.1
  have hnt : Nontrivial (affineSubspaceHD d V)ᗮ := Module.nontrivial_of_finrank_eq_succ horth_rank
  obtain ⟨ν_sub, hν_ne⟩ := exists_ne (0 : (affineSubspaceHD d V)ᗮ)
  set ν : EuclideanSpace ℝ (Fin (d + 2)) := ν_sub.1
  have hν0 : ν ≠ 0 := fun h ↦ hν_ne (Subtype.ext h)
  have hν_sq : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.mpr hν0) 2
  have hsub : Submodule.span ℝ ({ν_sub} : Set (affineSubspaceHD d V)ᗮ) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [horth_rank, finrank_span_singleton hν_ne])
  have hdecomp : ∀ (f : Fin (d + 2) → ℝ), WithLp.toLp 2 f ∉ affineSubspaceHD d V →
      ∃ (c : ℝ) (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
        c ≠ 0 ∧ f = c • ν.ofLp + fun i ↦ L (V i) := fun f hf ↦ by
    let c : ℝ := ⟪ν, WithLp.toLp 2 f⟫ / ‖ν‖ ^ 2
    let p := WithLp.toLp 2 f - c • ν
    have hp_mem : p ∈ affineSubspaceHD d V := by
      rw [← Submodule.orthogonal_orthogonal (affineSubspaceHD d V), Submodule.mem_orthogonal]
      intro w hw
      have hw_mem : (⟨w, hw⟩ : (affineSubspaceHD d V)ᗮ) ∈ Submodule.span ℝ {ν_sub} := by
        rw [hsub]; trivial
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw_mem
      have hwr : w = r • ν := (congrArg Subtype.val hr).symm
      rw [hwr, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      dsimp [c]; field_simp [hν_sq.ne']; ring
    have hc0 : c ≠ 0 := fun h0 ↦ hf (by simpa [p, h0] using hp_mem)
    obtain ⟨L, hL⟩ := mem_affineSubspaceHD_iff.mp hp_mem
    refine ⟨c, L, hc0, funext fun i ↦ ?_⟩
    have hi : f i - c * ν i = L (V i) := hL i
    change f i = c * ν i + L (V i); linarith
  obtain ⟨c₁, L₁, hc₁, rfl⟩ := hdecomp f₁ hf₁
  obtain ⟨c₂, L₂, hc₂, rfl⟩ := hdecomp f₂ hf₂
  have hc₁_pos : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁
  have hc₂_pos : 0 < c₂ ^ 2 := sq_pos_of_ne_zero hc₂
  have hrel : ∀ x ∈ polytopeKernel C, ∀ (c : ℝ) (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
      optStarPolytopeEnergy C x (c • ν.ofLp + fun i ↦ L (V i)) -
        optStarPolytopeEnergy C x₀ (c • ν.ofLp + fun i ↦ L (V i)) =
        c ^ 2 * (optStarPolytopeEnergy C x ν.ofLp - optStarPolytopeEnergy C x₀ ν.ofLp) :=
    fun x hx c L ↦ by
      rw [optStarPolytopeEnergy_add_affine C hx hx₀ (c • ν.ofLp) L, optStarPolytopeEnergy_smul,
        optStarPolytopeEnergy_smul]; ring
  refine ⟨fun hmin x hx ↦ ?_, fun hmin x hx ↦ ?_⟩
  · have h1 := sub_nonneg.mpr (hmin hx); rw [hrel x hx c₁ L₁] at h1
    have h2 := hrel x hx c₂ L₂
    change optStarPolytopeEnergy C x₀ _ ≤ optStarPolytopeEnergy C x _; nlinarith
  · have h2 := sub_nonneg.mpr (hmin hx); rw [hrel x hx c₂ L₂] at h2
    have h1 := hrel x hx c₁ L₁
    change optStarPolytopeEnergy C x₀ _ ≤ optStarPolytopeEnergy C x _; nlinarith


end Papers.arxiv_2609_00917
