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

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Papers.arxiv_2609_00917.MobiusInvolution

/-!
# Fan Circumcircles and Tangency Characterizations

Formalization of the first half of Section 7 (circumcircle tangency) of Marc Alexa's
*"The Discrete Harmonic Center of a Quadrilateral"* (`arXiv:2609.00917`):

* **2D plane isometry bridge and sphere tangency**: affine isometry equivalence
  `complexPlaneEquiv : ℂ ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)`, orientation/area-form correspondence,
  strictly positive convexity characterization `isStrictlyPosConvex_complexToPlane_iff`, and 2D
  sphere tangency equivalences via `orthRadius`, collinearity of centers, and `conj (o₁ - z) *
  (o₂ - z)`.
* **Fan circumcircles**: explicit circumcenter/circumradius formulas `fanCircumcenterOffset`,
  `fanCircumcenter`, `fanCircumsphere` for the fan triangles `(z, z_k, z_{k+1})`, exact agreement
  with `Affine.Triangle.circumsphere`, and inverted-corner circumcenter offset formula.
* **Canonical parallelogram tangency and general fixed-point corollary**: repaired canonical
  parallelogram `(1, q, -1, -q)` tangency dichotomy `v = 0 ∨ (‖q‖ = 1 ∧ ‖v‖ = 1)`, sharp `‖q‖ ≠ 1`
  and `‖q‖ = 1` characterizations, explicit `q = Complex.I`, `v = 3/5 + 4/5 * Complex.I`
  counterexample to the unguarded statement, and general fixed-point circumcircle tangency for
  injective and simple quadrilaterals.

## Main declarations

* `Papers.arxiv_2609_00917.complexPlaneEquiv`,
  `Papers.arxiv_2609_00917.isStrictlyPosConvex_complexToPlane_iff`,
  `Papers.arxiv_2609_00917.fanCircumcenterOffset`,
  `Papers.arxiv_2609_00917.fanCircumcenter`,
  `Papers.arxiv_2609_00917.fanCircumsphere`,
  `Papers.arxiv_2609_00917.fanTri`,
  `Papers.arxiv_2609_00917.fanTri_circumsphere_eq`,
  `Papers.arxiv_2609_00917.fanCircumcenterOffset_eq_invertedCorner`.
* `Papers.arxiv_2609_00917.canonicalParallelogram`,
  `Papers.arxiv_2609_00917.canonicalParallelogram_tangency_iff_dichotomy`,
  `Papers.arxiv_2609_00917.canonicalParallelogram_tangency_iff_eq_zero`,
  `Papers.arxiv_2609_00917.canonicalParallelogram_tangency_iff_eq_zero_of_norm_eq_one`,
  `Papers.arxiv_2609_00917.canonicalParallelogram_tangency_counterexample`,
  `Papers.arxiv_2609_00917.fanCircumsphere_orthRadius_eq_of_fixedPoint`,
  `Papers.arxiv_2609_00917.isSimple_fixedPoint_fanCircumsphere_tangent`.

## Source correspondence

* `rippa_insertion.tex` (Section 7, compiled lines `584–616`):
  - Fan circumcircles and canonical parallelogram tangency lemma (lines `588–612`):
    `fanCircumsphere`, `fanTri_circumsphere_eq`, `canonicalParallelogram`,
    `canonicalParallelogram_tangency_counterexample`,
    `canonicalParallelogram_tangency_iff_dichotomy`,
    `canonicalParallelogram_tangency_iff_eq_zero`,
    `canonicalParallelogram_tangency_iff_eq_zero_of_norm_eq_one`.
  - Circumcircle tangency corollary (lines `614–616`):
    `fanCircumsphere_orthRadius_eq_of_fixedPoint`, `isSimple_fixedPoint_fanCircumsphere_tangent`,
    `isSimple_fixedPoint_mem_kernel_fanCircumsphere_tangent`.

## Formalization Notes

* **`rippa_insertion.tex` Lemma (lines `607–612`)**: The compiled statement asserts that the
  circumcircles of `(v, 1, q)` and `(v, -1, -q)`, and of `(v, q, -1)` and `(v, -q, 1)`, meet
  with tangency at `v` iff `v ∈ {0, ∞}`, omitting the non-cyclic condition `‖q‖ ≠ 1` (as well
  as standard non-degeneracy hypotheses `q.im ≠ 0` and non-collinearity of the fan triangles).
  When `‖q‖ = 1` (e.g. `q = Complex.I`), all four corners lie on the unit circle, so for every
  `v` on the unit circle distinct from the corners (e.g. `v = 3/5 + 4/5 * Complex.I`) all four
  fan triangles are non-degenerate and all four circumcircles coincide with the unit circle,
  hence meet with tangency at `v` despite `v ∉ {0, ∞}`
  (`canonicalParallelogram_tangency_counterexample`). Adding `‖q‖ ≠ 1` (with `q.im ≠ 0` and
  non-collinear fan triangles) yields the sharp equivalence `v = 0`
  (`canonicalParallelogram_tangency_iff_eq_zero`), and
  `canonicalParallelogram_tangency_iff_dichotomy` gives the full dichotomy
  `v = 0 ∨ (‖q‖ = 1 ∧ ‖v‖ = 1)`.
-/

public section

open Complex
open scoped Affine ComplexConjugate EuclideanGeometry MatrixGroups OnePoint RealInnerProductSpace

namespace Papers.arxiv_2609_00917

private lemma im_conj_mul_self_zero (w : ℂ) : (star w * w).im = 0 := by
  simp [Complex.mul_im]; ring

private lemma im_conj_mul_eq_det' (u v : ℂ) :
    (star u * v).im = u.re * v.im - u.im * v.re := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma re_conj_mul_eq_dot (u v : ℂ) :
    (star u * v).re = u.re * v.re + u.im * v.im := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma star_mul_self_eq_norm_sq (w : ℂ) :
    star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-! ### Section 7.0: Plane Isometry Bridge and Circle Tangency -/

private noncomputable def planeToComplexLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  map_add' _ _ := Complex.ext rfl rfl
  map_smul' r p := by
    apply Complex.ext <;> simp [Complex.real_smul]

/-- Canonical affine isometry equivalence `ℂ ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)` agreeing with
`complexToPlane`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def complexPlaneEquiv : ℂ ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.toAffineIsometryEquiv
    { toFun := complexToPlane
      invFun := fun p => ⟨p 0, p 1⟩
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp
      left_inv := fun _ => Complex.ext (by simp) (by simp)
      right_inv := fun _ => by ext i; fin_cases i <;> simp
      norm_map' := fun z => by
        change ‖complexToPlane z‖ = ‖z‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Real.norm_eq_abs, sq] }

@[simp]
theorem complexPlaneEquiv_apply (z : ℂ) : complexPlaneEquiv z = complexToPlane z := by rfl

theorem complexToPlane_injective : Function.Injective complexToPlane := fun _ _ h =>
  complexPlaneEquiv.injective (by simpa using h)

@[simp]
theorem dist_complexToPlane (x y : ℂ) :
    dist (complexToPlane x) (complexToPlane y) = dist x y := by
  simpa only [complexPlaneEquiv_apply] using complexPlaneEquiv.dist_map x y

@[simp]
theorem inner_complexToPlane (u v : ℂ) :
    ⟪complexToPlane u, complexToPlane v⟫ = (star u * v).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [Complex.mul_re, mul_comm]

@[simp]
theorem complexToPlane_sub (a b : ℂ) :
    complexToPlane a - complexToPlane b = complexToPlane (a - b) := by
  ext i
  fin_cases i <;> simp

theorem complexToPlane_vsub (a b : ℂ) :
    complexToPlane a -ᵥ complexToPlane b = complexToPlane (a - b) := by
  simp [vsub_eq_sub]

theorem inner_vsub_complexToPlane (a b c d : ℂ) :
    ⟪complexToPlane a -ᵥ complexToPlane b, complexToPlane c -ᵥ complexToPlane d⟫ =
      (star (a - b) * (c - d)).re := by
  rw [complexToPlane_vsub, complexToPlane_vsub, inner_complexToPlane]

theorem stdPlaneOrientation_areaForm_complexToPlane (u v : ℂ) :
    EuclideanGeometry.stdPlaneOrientation.areaForm (complexToPlane u) (complexToPlane v) =
      (star u * v).im := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  simp [Complex.mul_im]; ring

theorem collinear_complexToPlane_image_iff {s : Set ℂ} :
    Collinear ℝ (complexToPlane '' s) ↔ Collinear ℝ s := by
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · simp [collinear_empty]
    · rw [collinear_iff_of_mem (Set.mem_image_of_mem complexToPlane hz₀)] at h
      obtain ⟨v, hv⟩ := h
      rw [collinear_iff_of_mem hz₀]
      refine ⟨planeToComplexLM v, fun z hz => ?_⟩
      obtain ⟨r, hr⟩ := hv (complexToPlane z) (Set.mem_image_of_mem complexToPlane hz)
      refine ⟨r, complexToPlane_injective ?_⟩
      have hrv : complexToPlane (r • planeToComplexLM v +ᵥ z₀) = r • v +ᵥ complexToPlane z₀ := by
        ext i
        fin_cases i <;> simp [planeToComplexLM, Complex.real_smul, vadd_eq_add]
      exact hr.trans hrv.symm
  · intro h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
    obtain ⟨z₀, v, hv⟩ := h
    refine ⟨complexToPlane z₀, complexToPlane v, fun p hp => ?_⟩
    rcases hp with ⟨z, hz, rfl⟩
    obtain ⟨r, rfl⟩ := hv z hz
    refine ⟨r, ?_⟩
    ext i
    fin_cases i <;> simp [Complex.real_smul, vadd_eq_add]

theorem two_mul_triSignedArea_eq_areaForm (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    2 * triSignedArea Q z k =
      EuclideanGeometry.stdPlaneOrientation.areaForm
        (complexToPlane (Q k) -ᵥ complexToPlane z)
        (complexToPlane (Q (k + 1)) -ᵥ complexToPlane z) := by
  rw [triSignedArea_def, complexToPlane_vsub, complexToPlane_vsub,
    stdPlaneOrientation_areaForm_complexToPlane, spokeVec_def, spokeVec_def]
  ring

theorem affineIndependent_fanTriPts {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    AffineIndependent ℝ ![complexToPlane z, complexToPlane (Q k), complexToPlane (Q (k + 1))] := by
  rw [← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
    ← two_mul_triSignedArea_eq_areaForm]
  exact mul_ne_zero two_ne_zero hAk

/-- Explicit determinant characterization for strict positive convexity of `Q.map complexToPlane`.
-/
theorem isStrictlyPosConvex_complexToPlane_iff (Q : Polygon ℂ 4) :
    (Q.map complexToPlane).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ↔
      ∀ i k : Fin 4, k ≠ i → k ≠ finRotate 4 i →
        0 < ((Q (finRotate 4 i) - Q i).re * (Q k - Q i).im -
          (Q (finRotate 4 i) - Q i).im * (Q k - Q i).re) := by
  constructor
  · intro ⟨_, h⟩ i k hki hkr
    have hk := h i k hki hkr
    rwa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
      Polygon.map_apply, Polygon.map_apply, complexToPlane_vsub, complexToPlane_vsub,
      stdPlaneOrientation_areaForm_complexToPlane, im_conj_mul_eq_det'] at hk
  · intro h
    refine ⟨by norm_num, fun i k hki hkr => ?_⟩
    have hk := h i k hki hkr
    rwa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
      Polygon.map_apply, Polygon.map_apply, complexToPlane_vsub, complexToPlane_vsub,
      stdPlaneOrientation_areaForm_complexToPlane, im_conj_mul_eq_det']

section SphereTangency2D

open AffineSubspace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Two spheres passing through `p` with nonzero radii share the same `orthRadius p` iff they
share a one-dimensional tangent line at `p`. -/
theorem orthRadius_eq_orthRadius_iff_exists_tangent (hdimV : Module.finrank ℝ V = 2)
    {s₁ s₂ : Sphere P} {p : P}
    (hp₁ : p ∈ s₁) (hp₂ : p ∈ s₂) (hr₁ : s₁.radius ≠ 0) (hr₂ : s₂.radius ≠ 0) :
    s₁.orthRadius p = s₂.orthRadius p ↔
      ∃ L : AffineSubspace ℝ P,
        Module.finrank ℝ L.direction = 1 ∧ s₁.IsTangentAt p L ∧ s₂.IsTangentAt p L := by
  have : Fact (Module.finrank ℝ V = 2) := ⟨hdimV⟩
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  constructor
  · intro heq
    have hp₁c : p ≠ s₁.center := fun h => hr₁ (s₁.center_mem_iff.mp (h ▸ hp₁))
    have hfin : Module.finrank ℝ (s₁.orthRadius p).direction = 1 := by
      have h := Sphere.finrank_orthRadius hp₁c
      rw [hdimV] at h
      omega
    refine ⟨s₁.orthRadius p, hfin, Sphere.isTangentAt_orthRadius_iff_mem.mpr hp₁, ?_⟩
    rw [heq]
    exact Sphere.isTangentAt_orthRadius_iff_mem.mpr hp₂
  · rintro ⟨L, hfin, ht₁, ht₂⟩
    have hdim : Module.finrank ℝ L.direction + 1 = Module.finrank ℝ V := by
      rw [hfin, hdimV]
    exact (ht₁.eq_orthRadius_of_finrank_add_one_eq hr₁ hdim).symm.trans
      (ht₂.eq_orthRadius_of_finrank_add_one_eq hr₂ hdim)

/-- Two spheres passing through `p` with nonzero radii share the same tangent line at `p` iff `p`
and the two centers are collinear. -/
theorem orthRadius_eq_orthRadius_iff_collinear {s₁ s₂ : Sphere P} {p : P}
    (hp₁ : p ∈ s₁) (hp₂ : p ∈ s₂) (hr₁ : s₁.radius ≠ 0) (hr₂ : s₂.radius ≠ 0) :
    s₁.orthRadius p = s₂.orthRadius p ↔ Collinear ℝ ({p, s₁.center, s₂.center} : Set P) := by
  have hp₁c : p -ᵥ s₁.center ≠ 0 :=
    vsub_ne_zero.mpr (fun h => hr₁ (s₁.center_mem_iff.mp (h ▸ hp₁)))
  have hp₂c : p -ᵥ s₂.center ≠ 0 :=
    vsub_ne_zero.mpr (fun h => hr₂ (s₂.center_mem_iff.mp (h ▸ hp₂)))
  constructor
  · intro heq
    have hdir : (s₁.orthRadius p).direction = (s₂.orthRadius p).direction := congrArg direction heq
    simp only [Sphere.direction_orthRadius,
      Submodule.orthogonalComplement_eq_orthogonalComplement,
      Submodule.span_singleton_eq_span_singleton] at hdir
    obtain ⟨u, hu⟩ := hdir
    have hu' : (u : ℝ) • (p -ᵥ s₁.center) = p -ᵥ s₂.center := by
      simpa [Units.smul_def] using hu
    have hc₂ : ((u : ℝ) • (s₁.center -ᵥ p)) +ᵥ p = s₂.center := by
      rw [← neg_vsub_eq_vsub_rev p s₁.center, smul_neg, hu', neg_vsub_eq_vsub_rev, vsub_vadd]
    rw [collinear_iff_of_mem (Set.mem_insert p _)]
    refine ⟨s₁.center -ᵥ p, fun x hx => ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨(u : ℝ), hc₂.symm⟩
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r₁, hr₁v⟩ := hv s₁.center (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨r₂, hr₂v⟩ := hv s₂.center (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hr1_ne : r₁ ≠ 0 := fun h => hp₁c (by
      rw [← neg_vsub_eq_vsub_rev s₁.center p, hr₁v, h, zero_smul, vadd_vsub, neg_zero])
    have hr2_ne : r₂ ≠ 0 := fun h => hp₂c (by
      rw [← neg_vsub_eq_vsub_rev s₂.center p, hr₂v, h, zero_smul, vadd_vsub, neg_zero])
    have hspan : ℝ ∙ (p -ᵥ s₁.center) = ℝ ∙ (p -ᵥ s₂.center) := by
      have hs1 : p -ᵥ s₁.center = (-r₁) • v := by
        rw [hr₁v, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, neg_smul]
      have hs2 : p -ᵥ s₂.center = (-r₂) • v := by
        rw [hr₂v, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, neg_smul]
      rw [hs1, hs2, Submodule.span_singleton_smul_eq (neg_ne_zero.mpr hr1_ne).isUnit,
        Submodule.span_singleton_smul_eq (neg_ne_zero.mpr hr2_ne).isUnit]
    refine eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p, s₁.self_mem_orthRadius p⟩ ?_
    · simp only [Sphere.direction_orthRadius, hspan]
    · intro x hx
      rw [Sphere.mem_orthRadius_iff_inner_left] at hx ⊢
      have hv_orth : x -ᵥ p ∈ (ℝ ∙ (p -ᵥ s₁.center))ᗮ :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr hx
      rw [hspan] at hv_orth
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hv_orth

/-- For spheres with distinct centers passing through `p` with nonzero radii, their tangent lines at
`p` coincide iff `p ∈ line[ℝ, s₁.center, s₂.center]`. -/
theorem orthRadius_eq_orthRadius_iff_mem_line {s₁ s₂ : Sphere P} {p : P}
    (hp₁ : p ∈ s₁) (hp₂ : p ∈ s₂) (hr₁ : s₁.radius ≠ 0) (hr₂ : s₂.radius ≠ 0)
    (hc : s₁.center ≠ s₂.center) :
    s₁.orthRadius p = s₂.orthRadius p ↔ p ∈ line[ℝ, s₁.center, s₂.center] := by
  rw [orthRadius_eq_orthRadius_iff_collinear hp₁ hp₂ hr₁ hr₂]
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem p (Set.mem_insert _ _))] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r₂, hr₂v⟩ := hv s₂.center (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    obtain ⟨rp, hrpv⟩ := hv p (Set.mem_insert _ _)
    have hr₂_ne : r₂ ≠ 0 := fun h => hc (by rw [hr₂v, h, zero_smul, zero_vadd])
    have hp_eq : p = AffineMap.lineMap s₁.center s₂.center (rp / r₂) := by
      rw [AffineMap.lineMap_apply, hrpv, hr₂v, vadd_vsub, smul_smul,
        div_mul_cancel₀ _ hr₂_ne]
    rw [hp_eq]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · intro hmem
    have hset : ({p, s₁.center, s₂.center} : Set P) = insert p ({s₁.center, s₂.center} : Set P) :=
      rfl
    rw [hset]
    exact collinear_insert_of_mem_affineSpan_pair hmem

/-- Two spheres passing through `p` with nonzero radii share the same tangent line at `p` iff they
are externally or internally tangent at `p`. -/
theorem orthRadius_eq_orthRadius_iff_extOrIntTangent {s₁ s₂ : Sphere P} {p : P}
    (hp₁ : p ∈ s₁) (hp₂ : p ∈ s₂) (hr₁ : s₁.radius ≠ 0) (hr₂ : s₂.radius ≠ 0) :
    s₁.orthRadius p = s₂.orthRadius p ↔
      s₁.IsExtTangentAt s₂ p ∨ s₁.IsIntTangentAt s₂ p ∨ s₂.IsIntTangentAt s₁ p := by
  constructor
  · intro heq
    have hdir : (s₁.orthRadius p).direction = (s₂.orthRadius p).direction := congrArg direction heq
    simp only [Sphere.direction_orthRadius,
      Submodule.orthogonalComplement_eq_orthogonalComplement,
      Submodule.span_singleton_eq_span_singleton] at hdir
    obtain ⟨u, hu⟩ := hdir
    have hu' : p -ᵥ s₂.center = (u : ℝ) • (p -ᵥ s₁.center) := by
      simpa [Units.smul_def] using hu.symm
    have hu_ne : (u : ℝ) ≠ 0 := u.ne_zero
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · left
      refine ⟨hp₁, hp₂, ?_⟩
      have h1u : 0 < 1 - (u : ℝ) := by linarith
      refine ⟨1 / (1 - (u : ℝ)), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one h1u]; linarith
      · rw [AffineMap.lineMap_apply]
        have hs : s₂.center -ᵥ s₁.center = (1 - (u : ℝ)) • (p -ᵥ s₁.center) := by
          rw [← vsub_add_vsub_cancel s₂.center p s₁.center, ← neg_vsub_eq_vsub_rev p s₂.center,
            hu']
          module
        rw [hs, smul_smul, one_div, inv_mul_cancel₀ h1u.ne', one_smul, vsub_vadd]
    · rcases le_or_gt (u : ℝ) 1 with hu_le | hu_gt
      · right; right
        refine ⟨hp₂, hp₁, ?_⟩
        refine ⟨1 - (u : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
        rw [AffineMap.lineMap_apply, sub_smul, one_smul, ← hu', vsub_sub_vsub_cancel_left,
          vsub_vadd]
      · right; left
        refine ⟨hp₁, hp₂, ?_⟩
        refine ⟨1 - (u : ℝ)⁻¹, ⟨?_, ?_⟩, ?_⟩
        · rw [sub_nonneg, inv_le_one₀ hu_pos]; exact hu_gt.le
        · have : 0 < (u : ℝ)⁻¹ := inv_pos.mpr hu_pos
          linarith
        · rw [AffineMap.lineMap_apply, sub_smul, one_smul]
          have hinv : (u : ℝ)⁻¹ • (p -ᵥ s₂.center) = p -ᵥ s₁.center := by
            rw [hu', smul_smul, inv_mul_cancel₀ hu_pos.ne', one_smul]
          rw [hinv, vsub_sub_vsub_cancel_left, vsub_vadd]
  · intro htan
    rw [orthRadius_eq_orthRadius_iff_collinear hp₁ hp₂ hr₁ hr₂]
    rcases htan with h | h | h
    · have hmem : p ∈ line[ℝ, s₁.center, s₂.center] := h.wbtw.mem_affineSpan
      exact collinear_insert_of_mem_affineSpan_pair hmem
    · have hmem : s₁.center ∈ line[ℝ, s₂.center, p] := h.wbtw.mem_affineSpan
      have hcol := collinear_insert_of_mem_affineSpan_pair hmem
      refine hcol.subset (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
    · have hmem : s₂.center ∈ line[ℝ, s₁.center, p] := h.wbtw.mem_affineSpan
      have hcol := collinear_insert_of_mem_affineSpan_pair hmem
      refine hcol.subset (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)

end SphereTangency2D

theorem orthRadius_eq_orthRadius_iff_im_conj_mul_eq_zero
    {s₁ s₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {o₁ o₂ z : ℂ} (hc₁ : s₁.center = complexToPlane o₁) (hc₂ : s₂.center = complexToPlane o₂)
    (hp₁ : complexToPlane z ∈ s₁) (hp₂ : complexToPlane z ∈ s₂)
    (hr₁ : s₁.radius ≠ 0) (hr₂ : s₂.radius ≠ 0) :
    s₁.orthRadius (complexToPlane z) = s₂.orthRadius (complexToPlane z) ↔
      (star (o₁ - z) * (o₂ - z)).im = 0 := by
  rw [orthRadius_eq_orthRadius_iff_collinear hp₁ hp₂ hr₁ hr₂, hc₁, hc₂]
  have himg : ({complexToPlane z, complexToPlane o₁, complexToPlane o₂} :
      Set (EuclideanSpace ℝ (Fin 2))) = complexToPlane '' ({z, o₁, o₂} : Set ℂ) := by
    ext p; simp [Set.mem_insert_iff]
  rw [himg, collinear_complexToPlane_image_iff]
  have ho₁z : o₁ - z ≠ 0 := sub_ne_zero.mpr (fun h =>
    hr₁ (s₁.center_mem_iff.mp (hc₁.symm ▸ (h ▸ hp₁))))
  have ho₂z : o₂ - z ≠ 0 := sub_ne_zero.mpr (fun h =>
    hr₂ (s₂.center_mem_iff.mp (hc₂.symm ▸ (h ▸ hp₂))))
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert z _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r₁, hr₁v⟩ := hv o₁ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨r₂, hr₂v⟩ := hv o₂ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hs1 : o₁ - z = (r₁ : ℂ) * v := by
      rw [hr₁v, vadd_eq_add, add_sub_cancel_right, Complex.real_smul]
    have hs2 : o₂ - z = (r₂ : ℂ) * v := by
      rw [hr₂v, vadd_eq_add, add_sub_cancel_right, Complex.real_smul]
    have hprod : star ((r₁ : ℂ) * v) * ((r₂ : ℂ) * v) =
        ((r₁ * r₂ : ℝ) : ℂ) * (star v * v) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hs1, hs2, hprod, Complex.im_ofReal_mul, im_conj_mul_self_zero, mul_zero]
  · intro him
    have hlin : o₂ - z = (((star (o₁ - z) * (o₂ - z)).re / ‖o₁ - z‖ ^ 2 : ℝ) : ℂ) *
        (o₁ - z) := by
      have hm : star (o₁ - z) * (o₂ - z) = ((star (o₁ - z) * (o₂ - z)).re : ℂ) :=
        Complex.ext rfl (by simpa using him)
      have hng : ((‖o₁ - z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ho₁z))
      have hcancel : (o₁ - z) * star (o₁ - z) = ((‖o₁ - z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, star_mul_self_eq_norm_sq]
      calc o₂ - z
          = ((o₁ - z) * (star (o₁ - z) * (o₂ - z))) / ((‖o₁ - z‖ ^ 2 : ℝ) : ℂ) := by
            rw [← mul_assoc, hcancel, mul_div_cancel_left₀ _ hng]
        _ = ((o₁ - z) * ((star (o₁ - z) * (o₂ - z)).re : ℂ)) / ((‖o₁ - z‖ ^ 2 : ℝ) : ℂ) := by
            nth_rw 1 [hm]
        _ = _ := by rw [Complex.ofReal_div, Complex.ofReal_pow]; ring
    rw [collinear_iff_of_mem (Set.mem_insert z _)]
    refine ⟨o₁ - z, fun x hx => ?_⟩
    rcases hx with rfl | rfl | hxo
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨(star (o₁ - z) * (o₂ - z)).re / ‖o₁ - z‖ ^ 2, ?_⟩
      rw [hxo, vadd_eq_add, Complex.real_smul, ← hlin]; ring

/-! ### Section 7.1: Fan Triangle Circumcenters and Circumcircles -/

/-- Complex offset `ρ_k = i * s_k * s_{k+1} * conj(e_k) / (4 * A_k)` from `z` to the
circumcenter of fan triangle `(z, Q k, Q (k + 1))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fanCircumcenterOffset (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) : ℂ :=
  Complex.I * spokeVec Q z k * spokeVec Q z (k + 1) * star (edgeVec Q k) /
    (4 * (triSignedArea Q z k : ℂ))

theorem fanCircumcenterOffset_def (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    fanCircumcenterOffset Q z k =
      Complex.I * spokeVec Q z k * spokeVec Q z (k + 1) * star (edgeVec Q k) /
        (4 * (triSignedArea Q z k : ℂ)) := rfl

/-- Complex circumcenter `o_k = z + ρ_k` of fan triangle `(z, Q k, Q (k + 1))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fanCircumcenter (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) : ℂ :=
  z + fanCircumcenterOffset Q z k

theorem fanCircumcenter_def (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    fanCircumcenter Q z k = z + fanCircumcenterOffset Q z k := rfl

/-- Circumcircle `C_k` of fan triangle `(z, Q k, Q (k + 1))` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fanCircumsphere (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨complexToPlane (fanCircumcenter Q z k), ‖fanCircumcenterOffset Q z k‖⟩

theorem fanCircumsphere_def (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    fanCircumsphere Q z k =
      ⟨complexToPlane (fanCircumcenter Q z k), ‖fanCircumcenterOffset Q z k‖⟩ := rfl

@[simp]
theorem fanCircumsphere_center (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    (fanCircumsphere Q z k).center = complexToPlane (fanCircumcenter Q z k) := rfl

@[simp]
theorem fanCircumsphere_radius (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    (fanCircumsphere Q z k).radius = ‖fanCircumcenterOffset Q z k‖ := rfl

/-- The `k`-th fan triangle `(z, Q k, Q (k + 1))` as an `Affine.Triangle` in
`EuclideanSpace ℝ (Fin 2)` whenever `triSignedArea Q z k ≠ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def fanTri (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) (hAk : triSignedArea Q z k ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![complexToPlane z, complexToPlane (Q k), complexToPlane (Q (k + 1))],
    affineIndependent_fanTriPts hAk⟩

private lemma re_div_ofReal (w : ℂ) (r : ℝ) : (w / (r : ℂ)).re = w.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, div_eq_mul_inv]

theorem re_conj_spokeVec_mul_fanCircumcenterOffset {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    (star (spokeVec Q z k) * fanCircumcenterOffset Q z k).re = ‖spokeVec Q z k‖ ^ 2 / 2 := by
  rw [fanCircumcenterOffset_def, ← spokeVec_succ_sub_spokeVec Q z k, star_sub]
  set s₀ := spokeVec Q z k
  set s₁ := spokeVec Q z (k + 1)
  set A := triSignedArea Q z k
  have hmul : star s₀ * (Complex.I * s₀ * s₁ * (star s₁ - star s₀) / (4 * (A : ℂ))) =
      (((‖s₀‖ ^ 2 : ℝ) : ℂ) * (Complex.I * ((‖s₁‖ ^ 2 : ℝ) : ℂ) - Complex.I * (s₁ * star s₀))) /
        ((4 * A : ℝ) : ℂ) := by
    have hs0 : star s₀ * s₀ = ((‖s₀‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq s₀
    have hs1 : s₁ * star s₁ = ((‖s₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]; exact star_mul_self_eq_norm_sq s₁
    calc star s₀ * (Complex.I * s₀ * s₁ * (star s₁ - star s₀) / (4 * (A : ℂ)))
        = (star s₀ * s₀) * (Complex.I * (s₁ * star s₁) - Complex.I * (s₁ * star s₀)) /
            (4 * (A : ℂ)) := by ring
      _ = _ := by rw [hs0, hs1]; push_cast; ring
  rw [hmul, re_div_ofReal, Complex.re_ofReal_mul, Complex.sub_re]
  have h1 : (Complex.I * ((‖s₁‖ ^ 2 : ℝ) : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have h2 : (Complex.I * (s₁ * star s₀)).re = -(2 * A) := by
    have him : (s₁ * star s₀).im = 2 * A := by
      dsimp only [s₀, s₁, A]
      rw [mul_comm, triSignedArea_def]; ring
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, him]; ring
  rw [h1, h2]
  field_simp [hAk]
  ring

theorem re_conj_spokeVec_succ_mul_fanCircumcenterOffset {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    (star (spokeVec Q z (k + 1)) * fanCircumcenterOffset Q z k).re =
      ‖spokeVec Q z (k + 1)‖ ^ 2 / 2 := by
  rw [fanCircumcenterOffset_def, ← spokeVec_succ_sub_spokeVec Q z k, star_sub]
  set s₀ := spokeVec Q z k
  set s₁ := spokeVec Q z (k + 1)
  set A := triSignedArea Q z k
  have hmul : star s₁ * (Complex.I * s₀ * s₁ * (star s₁ - star s₀) / (4 * (A : ℂ))) =
      (((‖s₁‖ ^ 2 : ℝ) : ℂ) * (Complex.I * (s₀ * star s₁) - Complex.I * ((‖s₀‖ ^ 2 : ℝ) : ℂ))) /
        ((4 * A : ℝ) : ℂ) := by
    have hs0 : s₀ * star s₀ = ((‖s₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]; exact star_mul_self_eq_norm_sq s₀
    have hs1 : star s₁ * s₁ = ((‖s₁‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq s₁
    calc star s₁ * (Complex.I * s₀ * s₁ * (star s₁ - star s₀) / (4 * (A : ℂ)))
        = (star s₁ * s₁) * (Complex.I * (s₀ * star s₁) - Complex.I * (s₀ * star s₀)) /
            (4 * (A : ℂ)) := by ring
      _ = _ := by rw [hs0, hs1]; push_cast; ring
  rw [hmul, re_div_ofReal, Complex.re_ofReal_mul, Complex.sub_re]
  have h1 : (Complex.I * ((‖s₀‖ ^ 2 : ℝ) : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have h2 : (Complex.I * (s₀ * star s₁)).re = 2 * A := by
    have him : (s₀ * star s₁).im = -(2 * A) := by
      dsimp only [s₀, s₁, A]
      rw [triSignedArea_def]
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, him]; ring
  rw [h1, h2]
  field_simp [hAk]
  ring

private lemma norm_sub_sq_eq_complex (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (star a * b).re + ‖b‖ ^ 2 := by
  have h : ‖a - b‖ ^ 2 = (star (a - b) * (a - b)).re := by
    rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
  have hsp : star (a - b) * (a - b) =
      star a * a - star a * b - star b * a + star b * b := by
    rw [star_sub]; ring
  have hcomm : (star b * a).re = (star a * b).re := by
    rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star]
  rw [h, hsp, Complex.add_re, Complex.sub_re, Complex.sub_re, hcomm, star_mul_self_eq_norm_sq,
    star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re]
  ring

theorem norm_spokeVec_sub_fanCircumcenterOffset {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    ‖spokeVec Q z k - fanCircumcenterOffset Q z k‖ = ‖fanCircumcenterOffset Q z k‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_eq_complex,
    re_conj_spokeVec_mul_fanCircumcenterOffset hAk]
  ring

theorem norm_spokeVec_succ_sub_fanCircumcenterOffset {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    ‖spokeVec Q z (k + 1) - fanCircumcenterOffset Q z k‖ = ‖fanCircumcenterOffset Q z k‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_eq_complex,
    re_conj_spokeVec_succ_mul_fanCircumcenterOffset hAk]
  ring

/-- The circumcenter of `fanTri Q z k hAk` equals `complexToPlane (fanCircumcenter Q z k)`. -/
theorem fanTri_circumcenter_eq {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    (fanTri Q z k hAk).circumcenter = complexToPlane (fanCircumcenter Q z k) := by
  symm
  refine (fanTri Q z k hAk).eq_circumcenter_of_dist_eq
    (r := ‖fanCircumcenterOffset Q z k‖) ?_ ?_
  · have htop : affineSpan ℝ (Set.range (fanTri Q z k hAk).points) = ⊤ :=
      (fanTri Q z k hAk).independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simp)
    rw [htop]
    trivial
  · intro i
    fin_cases i
    · change dist (complexToPlane z) (complexToPlane (fanCircumcenter Q z k)) =
          ‖fanCircumcenterOffset Q z k‖
      rw [dist_complexToPlane, Complex.dist_eq, fanCircumcenter_def, sub_add_cancel_left, norm_neg]
    · change dist (complexToPlane (Q k)) (complexToPlane (fanCircumcenter Q z k)) =
          ‖fanCircumcenterOffset Q z k‖
      rw [dist_complexToPlane, Complex.dist_eq, fanCircumcenter_def,
        show Q k - (z + fanCircumcenterOffset Q z k) =
          spokeVec Q z k - fanCircumcenterOffset Q z k by simp [spokeVec_def]; ring]
      exact norm_spokeVec_sub_fanCircumcenterOffset hAk
    · change dist (complexToPlane (Q (k + 1))) (complexToPlane (fanCircumcenter Q z k)) =
          ‖fanCircumcenterOffset Q z k‖
      rw [dist_complexToPlane, Complex.dist_eq, fanCircumcenter_def,
        show Q (k + 1) - (z + fanCircumcenterOffset Q z k) =
          spokeVec Q z (k + 1) - fanCircumcenterOffset Q z k by simp [spokeVec_def]; ring]
      exact norm_spokeVec_succ_sub_fanCircumcenterOffset hAk

/-- The circumradius of `fanTri Q z k hAk` equals `‖fanCircumcenterOffset Q z k‖`. -/
theorem fanTri_circumradius_eq {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    (fanTri Q z k hAk).circumradius = ‖fanCircumcenterOffset Q z k‖ := by
  have h := (fanTri Q z k hAk).dist_circumcenter_eq_circumradius 0
  rw [fanTri_circumcenter_eq hAk] at h
  change dist (complexToPlane z) (complexToPlane (fanCircumcenter Q z k)) = _ at h
  rw [dist_complexToPlane, Complex.dist_eq, fanCircumcenter_def, sub_add_cancel_left, norm_neg] at h
  exact h.symm

/-- The circumsphere of `fanTri Q z k hAk` equals `fanCircumsphere Q z k`. -/
theorem fanTri_circumsphere_eq {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    (fanTri Q z k hAk).circumsphere = fanCircumsphere Q z k :=
  EuclideanGeometry.Sphere.ext (fanTri_circumcenter_eq hAk) (fanTri_circumradius_eq hAk)

theorem complexToPlane_mem_fanCircumsphere {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4} :
    complexToPlane z ∈ fanCircumsphere Q z k := by
  rw [EuclideanGeometry.mem_sphere, fanCircumsphere_center, fanCircumsphere_radius,
    dist_complexToPlane, Complex.dist_eq, fanCircumcenter_def, sub_add_cancel_left, norm_neg]

theorem complexToPlane_vertex_mem_fanCircumsphere {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    complexToPlane (Q k) ∈ fanCircumsphere Q z k := by
  rw [← fanTri_circumsphere_eq hAk]
  exact (fanTri Q z k hAk).mem_circumsphere 1

theorem complexToPlane_vertex_succ_mem_fanCircumsphere {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    complexToPlane (Q (k + 1)) ∈ fanCircumsphere Q z k := by
  rw [← fanTri_circumsphere_eq hAk]
  exact (fanTri Q z k hAk).mem_circumsphere 2

theorem fanCircumsphere_radius_pos {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    0 < (fanCircumsphere Q z k).radius := by
  rw [← fanTri_circumsphere_eq hAk]
  exact (fanTri Q z k hAk).circumradius_pos

theorem fanCircumcenterOffset_ne_zero {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) : fanCircumcenterOffset Q z k ≠ 0 := by
  simpa only [fanCircumsphere_radius, norm_pos_iff] using fanCircumsphere_radius_pos hAk

theorem fanCircumcenter_ne_self {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) : fanCircumcenter Q z k ≠ z := fun h => by
  rw [fanCircumcenter_def, add_eq_left] at h
  exact fanCircumcenterOffset_ne_zero hAk h

private lemma vertex_ne_of_triSignedArea_ne_zero {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) : Q k ≠ z ∧ Q (k + 1) ≠ z :=
  ⟨fun h => hAk (by simp [triSignedArea_def, spokeVec_def, h]),
   fun h => hAk (by simp [triSignedArea_def, spokeVec_def, h])⟩

/-- Inverted-corner expression for `2 * triSignedArea Q z k`:
`4 * A_k = -2 * Im(conj(w_k) * w_{k+1}) / (‖w_k‖^2 * ‖w_{k+1}‖^2)`. -/
theorem four_mul_triSignedArea_eq_invertedCorner {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hzk : Q k ≠ z) (hzk1 : Q (k + 1) ≠ z) :
    4 * triSignedArea Q z k =
      -2 * (star (invertedCorner Q z k) * invertedCorner Q z (k + 1)).im /
        (‖invertedCorner Q z k‖ ^ 2 * ‖invertedCorner Q z (k + 1)‖ ^ 2) := by
  set w := invertedCorner Q z
  have hwk_ne : w k ≠ 0 := by simp [w, invertedCorner_def, sub_ne_zero.mpr hzk]
  have hwk1_ne : w (k + 1) ≠ 0 := by simp [w, invertedCorner_def, sub_ne_zero.mpr hzk1]
  have hinv_s : ∀ j : Fin 4, w j ≠ 0 → spokeVec Q z j = star (w j) / ((‖w j‖ ^ 2 : ℝ) : ℂ) :=
    fun j hj => by
      have hc : w j * star (w j) = ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm]; exact star_mul_self_eq_norm_sq (w j)
      have hs : spokeVec Q z j = (w j)⁻¹ := by
        rw [spokeVec_def, show w j = 1 / (Q j - z) from rfl, one_div, inv_inv]
      have hn2 : ((‖w j‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj))
      rw [hs, eq_div_iff hn2, ← hc, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
  rw [triSignedArea_def, hinv_s k hwk_ne, hinv_s (k + 1) hwk1_ne, star_div₀, star_star,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have hdiv : (w k / ((‖w k‖ ^ 2 : ℝ) : ℂ)) *
        (star (w (k + 1)) / ((‖w (k + 1)‖ ^ 2 : ℝ) : ℂ)) =
      (w k * star (w (k + 1))) / ((‖w k‖ ^ 2 * ‖w (k + 1)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hdiv, show (w k * star (w (k + 1)) / ((‖w k‖ ^ 2 * ‖w (k + 1)‖ ^ 2 : ℝ) : ℂ)).im =
      (w k * star (w (k + 1))).im / (‖w k‖ ^ 2 * ‖w (k + 1)‖ ^ 2) by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.im_mul_ofReal, div_eq_mul_inv]]
  have him : (w k * star (w (k + 1))).im = -(star (w k) * w (k + 1)).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [him]; ring

theorem im_conj_invertedCorner_ne_zero {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    (star (invertedCorner Q z k) * invertedCorner Q z (k + 1)).im ≠ 0 := by
  obtain ⟨hzk, hzk1⟩ := vertex_ne_of_triSignedArea_ne_zero hAk
  have h := four_mul_triSignedArea_eq_invertedCorner hzk hzk1
  intro him0
  rw [him0, mul_zero, zero_div] at h
  exact hAk (by linarith)

/-- Exact inverted-corner formula for the circumcenter offset:
`ρ_k = i * conj(w_{k+1} - w_k) / (2 * Im(conj(w_k) * w_{k+1}))`. -/
theorem fanCircumcenterOffset_eq_invertedCorner {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    fanCircumcenterOffset Q z k =
      Complex.I * star (invertedCorner Q z (k + 1) - invertedCorner Q z k) /
        (2 * ((star (invertedCorner Q z k) * invertedCorner Q z (k + 1)).im : ℂ)) := by
  obtain ⟨hzk, hzk1⟩ := vertex_ne_of_triSignedArea_ne_zero hAk
  set w := invertedCorner Q z
  have hwk_ne : w k ≠ 0 := by simp [w, invertedCorner_def, sub_ne_zero.mpr hzk]
  have hwk1_ne : w (k + 1) ≠ 0 := by simp [w, invertedCorner_def, sub_ne_zero.mpr hzk1]
  have hs : ∀ j : Fin 4, spokeVec Q z j = 1 / w j := fun j => by
    rw [spokeVec_def, show w j = 1 / (Q j - z) from rfl, one_div, one_div, inv_inv]
  have hwk : w k * star (w k) = (‖w k‖ : ℂ) ^ 2 := by
    rw [mul_comm, star_mul_self_eq_norm_sq, Complex.ofReal_pow]
  have hwk1 : w (k + 1) * star (w (k + 1)) = (‖w (k + 1)‖ : ℂ) ^ 2 := by
    rw [mul_comm, star_mul_self_eq_norm_sq, Complex.ofReal_pow]
  have hnum : Complex.I * spokeVec Q z k * spokeVec Q z (k + 1) * star (edgeVec Q k) =
      -(Complex.I * star (w (k + 1) - w k)) / ((‖w k‖ : ℂ) ^ 2 * (‖w (k + 1)‖ : ℂ) ^ 2) := by
    rw [← spokeVec_succ_sub_spokeVec Q z k, hs k, hs (k + 1)]
    have he_w : 1 / w (k + 1) - 1 / w k = (-(w (k + 1) - w k)) / (w k * w (k + 1)) := by
      field_simp [hwk_ne, hwk1_ne]; ring
    rw [he_w, star_div₀, star_mul, star_neg, ← hwk, ← hwk1]
    field_simp [hwk_ne, hwk1_ne, star_ne_zero.mpr hwk_ne, star_ne_zero.mpr hwk1_ne]
  have hden : (4 * (triSignedArea Q z k : ℂ)) =
      (-2 * ((star (w k) * w (k + 1)).im : ℂ)) / ((‖w k‖ : ℂ) ^ 2 * (‖w (k + 1)‖ : ℂ) ^ 2) := by
    have h4 := congrArg (fun r : ℝ => (r : ℂ)) (four_mul_triSignedArea_eq_invertedCorner hzk hzk1)
    push_cast at h4
    exact h4
  have him_ne : (star (w k) * w (k + 1)).im ≠ 0 := im_conj_invertedCorner_ne_zero hAk
  have hwk_c : (‖w k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwk_ne)
  have hwk1_c : (‖w (k + 1)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwk1_ne)
  have him_c : ((star (w k) * w (k + 1)).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him_ne
  rw [fanCircumcenterOffset_def, hnum, hden]
  field_simp [hwk_c, hwk1_c, him_c]

/-! ### Section 7.2: Canonical Parallelogram Lemma, Erratum Counterexample, and Corollary -/

/-- Canonical normalized parallelogram `(1, q, -1, -q)`. -/
@[expose, nolint defsWithUnderscore] def canonicalParallelogram (q : ℂ) : Polygon ℂ 4 :=
  ⟨![1, q, -1, -q]⟩

theorem canonicalParallelogram_def (q : ℂ) :
    canonicalParallelogram q = ⟨![1, q, -1, -q]⟩ := rfl

@[simp]
theorem canonicalParallelogram_zero (q : ℂ) : canonicalParallelogram q 0 = 1 := rfl

@[simp]
theorem canonicalParallelogram_one (q : ℂ) : canonicalParallelogram q 1 = q := rfl

@[simp]
theorem canonicalParallelogram_two (q : ℂ) : canonicalParallelogram q 2 = -1 := rfl

@[simp]
theorem canonicalParallelogram_three (q : ℂ) : canonicalParallelogram q 3 = -q := rfl

theorem isParallelogram_canonicalParallelogram (q : ℂ) :
    IsParallelogram (canonicalParallelogram q) := by
  rw [isParallelogram_def]
  simp [canonicalParallelogram]

theorem canonicalParallelogram_injective {q : ℂ} (hq : q.im ≠ 0) :
    Function.Injective (canonicalParallelogram q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [canonicalParallelogram] at hij
  all_goals first
    | rfl
    | exact absurd (by
        have him := congrArg Complex.im hij
        simp only [Complex.one_im, Complex.neg_im, neg_zero] at him
        linarith : q.im = 0) hq
    | (exfalso; norm_num at hij)

theorem involutionGL_canonicalParallelogram_fixedPoint_iff {q : ℂ} (hq : q.im ≠ 0)
    (w : OnePoint ℂ) :
    involutionGL (canonicalParallelogram_injective hq) • w = w ↔ w = (0 : ℂ) ∨ w = ∞ := by
  induction w using OnePoint.rec with
  | infty =>
    simp [involutionGL_smul_infty_eq_infty_iff, isParallelogram_canonicalParallelogram]
  | coe v =>
    rw [involutionGL_smul_coe_eq_self_iff]
    simp only [canonicalParallelogram_zero, canonicalParallelogram_one, canonicalParallelogram_two,
      canonicalParallelogram_three, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
    have halg : (((q - -1) + (-q - 1)) * v ^ 2 -
        2 * (q * (-q - 1) + 1 * (q - -1)) * v +
        (q * -1 * (-q - 1) + 1 * -q * (q - -1))) = 2 * (q ^ 2 - 1) * v := by ring
    rw [halg, mul_eq_zero, mul_eq_zero]
    have hq2 : q ^ 2 - 1 ≠ 0 := fun h => by
      have hfac : (q - 1) * (q + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h1
      · have h1i := congrArg Complex.im h1
        simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.zero_im] at h1i
        exact hq h1i
      · have h1i := congrArg Complex.im h1
        simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at h1i
        exact hq h1i
    simp [hq2]

theorem canonicalParallelogram_inversion_iff_eq_zero {q : ℂ} (hq : q.im ≠ 0) {v : ℂ}
    (hv : ∀ k : Fin 4, canonicalParallelogram q k ≠ v) :
    IsParallelogram (invertedPolygon (canonicalParallelogram q) v) ↔ v = 0 := by
  rw [← involutionGL_fixedPoint_iff_isParallelogram_invertedPolygon
    (canonicalParallelogram_injective hq) hv, involutionGL_canonicalParallelogram_fixedPoint_iff hq]
  simp

private lemma im_conj_offset_canonicalParallelogram_zero_two (q v : ℂ)
    (hA0 : triSignedArea (canonicalParallelogram q) v 0 ≠ 0)
    (hA2 : triSignedArea (canonicalParallelogram q) v 2 ≠ 0) :
    (star (fanCircumcenterOffset (canonicalParallelogram q) v 0) *
        fanCircumcenterOffset (canonicalParallelogram q) v 2).im =
      -(‖q - 1‖ ^ 2 / (8 * triSignedArea (canonicalParallelogram q) v 0 *
        triSignedArea (canonicalParallelogram q) v 2)) *
        ((1 - ‖v‖ ^ 2) * (star q * v).im + (‖q‖ ^ 2 - ‖v‖ ^ 2) * v.im) := by
  set Q := canonicalParallelogram q
  have he0 : edgeVec Q 0 = q - 1 := by simp [Q, edgeVec_def]
  have he2 : edgeVec Q 2 = -(q - 1) := by simp [Q, edgeVec_def]; ring
  have hs0 : spokeVec Q v 0 = 1 - v := by simp [Q, spokeVec_def]
  have hs1 : spokeVec Q v 1 = q - v := by simp [Q, spokeVec_def]
  have hs2 : spokeVec Q v 2 = -(1 + v) := by simp [Q, spokeVec_def]; ring
  have hs3 : spokeVec Q v 3 = -(q + v) := by simp [Q, spokeVec_def]; ring
  set A0 := triSignedArea Q v 0
  set A2 := triSignedArea Q v 2
  have hprod : star (fanCircumcenterOffset Q v 0) * fanCircumcenterOffset Q v 2 =
      ((-‖q - 1‖ ^ 2 : ℝ) : ℂ) *
        (star (1 - v) * (1 + v) * (star (q - v) * (q + v))) /
        ((16 * A0 * A2 : ℝ) : ℂ) := by
    have hnorm : (q - 1) * (starRingEnd ℂ) (q - 1) = (‖q - 1‖ : ℂ) ^ 2 := by
      rw [mul_comm, ← Complex.star_def, star_mul_self_eq_norm_sq, Complex.ofReal_pow]
    rw [fanCircumcenterOffset_def, fanCircumcenterOffset_def,
      show (2 : Fin 4) + 1 = 3 by rfl, show (0 : Fin 4) + 1 = 1 by rfl,
      he0, he2, hs0, hs1, hs2, hs3]
    simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_conj, map_neg, map_ofNat]
    push_cast
    rw [← hnorm]
    ring_nf
    rw [Complex.I_sq]
    ring
  have him_prod : (star (1 - v) * (1 + v) * (star (q - v) * (q + v))).im =
      2 * ((1 - ‖v‖ ^ 2) * (star q * v).im + (‖q‖ ^ 2 - ‖v‖ ^ 2) * v.im) := by
    have hnormv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnormq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnormv, hnormq]
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    ring
  rw [hprod, show (((-‖q - 1‖ ^ 2 : ℝ) : ℂ) *
      (star (1 - v) * (1 + v) * (star (q - v) * (q + v))) / ((16 * A0 * A2 : ℝ) : ℂ)).im =
      (-‖q - 1‖ ^ 2 * (star (1 - v) * (1 + v) * (star (q - v) * (q + v))).im) /
        (16 * A0 * A2) by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.im_mul_ofReal, Complex.im_ofReal_mul]
    ring]
  rw [him_prod]
  field_simp [hA0, hA2]
  ring

private lemma im_conj_offset_canonicalParallelogram_one_three (q v : ℂ)
    (hA1 : triSignedArea (canonicalParallelogram q) v 1 ≠ 0)
    (hA3 : triSignedArea (canonicalParallelogram q) v 3 ≠ 0) :
    (star (fanCircumcenterOffset (canonicalParallelogram q) v 1) *
        fanCircumcenterOffset (canonicalParallelogram q) v 3).im =
      -(‖q + 1‖ ^ 2 / (8 * triSignedArea (canonicalParallelogram q) v 1 *
        triSignedArea (canonicalParallelogram q) v 3)) *
        ((1 - ‖v‖ ^ 2) * (star q * v).im - (‖q‖ ^ 2 - ‖v‖ ^ 2) * v.im) := by
  set Q := canonicalParallelogram q
  have he1 : edgeVec Q 1 = -(q + 1) := by simp [Q, edgeVec_def]; ring
  have he3 : edgeVec Q 3 = q + 1 := by simp [Q, edgeVec_def]; ring
  have hs0 : spokeVec Q v 0 = 1 - v := by simp [Q, spokeVec_def]
  have hs1 : spokeVec Q v 1 = q - v := by simp [Q, spokeVec_def]
  have hs2 : spokeVec Q v 2 = -(1 + v) := by simp [Q, spokeVec_def]; ring
  have hs3 : spokeVec Q v 3 = -(q + v) := by simp [Q, spokeVec_def]; ring
  set A1 := triSignedArea Q v 1
  set A3 := triSignedArea Q v 3
  have hprod : star (fanCircumcenterOffset Q v 1) * fanCircumcenterOffset Q v 3 =
      ((-‖q + 1‖ ^ 2 : ℝ) : ℂ) *
        (star (q - v) * (q + v) * (star (1 + v) * (1 - v))) /
        ((16 * A1 * A3 : ℝ) : ℂ) := by
    have hnorm : (q + 1) * (starRingEnd ℂ) (q + 1) = (‖q + 1‖ : ℂ) ^ 2 := by
      rw [mul_comm, ← Complex.star_def, star_mul_self_eq_norm_sq, Complex.ofReal_pow]
    rw [fanCircumcenterOffset_def, fanCircumcenterOffset_def,
      show (1 : Fin 4) + 1 = 2 by rfl, show (3 : Fin 4) + 1 = 0 by rfl,
      he1, he3, hs0, hs1, hs2, hs3]
    simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_conj, map_neg, map_ofNat]
    push_cast
    rw [← hnorm]
    ring_nf
    rw [Complex.I_sq]
    ring
  have him_prod : (star (q - v) * (q + v) * (star (1 + v) * (1 - v))).im =
      2 * ((1 - ‖v‖ ^ 2) * (star q * v).im - (‖q‖ ^ 2 - ‖v‖ ^ 2) * v.im) := by
    have hnormv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnormq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnormv, hnormq]
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    ring
  rw [hprod, show (((-‖q + 1‖ ^ 2 : ℝ) : ℂ) *
      (star (q - v) * (q + v) * (star (1 + v) * (1 - v))) / ((16 * A1 * A3 : ℝ) : ℂ)).im =
      (-‖q + 1‖ ^ 2 * (star (q - v) * (q + v) * (star (1 + v) * (1 - v))).im) /
        (16 * A1 * A3) by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.im_mul_ofReal, Complex.im_ofReal_mul]
    ring]
  rw [him_prod]
  field_simp [hA1, hA3]
  ring

/-- Full dichotomy for opposite fan circumcircle tangency on `canonicalParallelogram q`:
opposite circumcircles meet with tangency at `v` iff `v = 0` or `‖q‖ = 1 ∧ ‖v‖ = 1`. -/
theorem canonicalParallelogram_tangency_iff_dichotomy {q v : ℂ} (hq : q.im ≠ 0)
    (hA : ∀ k : Fin 4, triSignedArea (canonicalParallelogram q) v k ≠ 0) :
    ((fanCircumsphere (canonicalParallelogram q) v 0).orthRadius (complexToPlane v) =
        (fanCircumsphere (canonicalParallelogram q) v 2).orthRadius (complexToPlane v) ∧
      (fanCircumsphere (canonicalParallelogram q) v 1).orthRadius (complexToPlane v) =
        (fanCircumsphere (canonicalParallelogram q) v 3).orthRadius (complexToPlane v)) ↔
      v = 0 ∨ (‖q‖ = 1 ∧ ‖v‖ = 1) := by
  set Q := canonicalParallelogram q
  have h0 := orthRadius_eq_orthRadius_iff_im_conj_mul_eq_zero
    (fanCircumsphere_center Q v 0) (fanCircumsphere_center Q v 2)
    complexToPlane_mem_fanCircumsphere complexToPlane_mem_fanCircumsphere
    (fanCircumsphere_radius_pos (hA 0)).ne' (fanCircumsphere_radius_pos (hA 2)).ne'
  have h1 := orthRadius_eq_orthRadius_iff_im_conj_mul_eq_zero
    (fanCircumsphere_center Q v 1) (fanCircumsphere_center Q v 3)
    complexToPlane_mem_fanCircumsphere complexToPlane_mem_fanCircumsphere
    (fanCircumsphere_radius_pos (hA 1)).ne' (fanCircumsphere_radius_pos (hA 3)).ne'
  have hs : ∀ k : Fin 4, fanCircumcenter Q v k - v = fanCircumcenterOffset Q v k := fun k => by
    rw [fanCircumcenter_def]; ring
  rw [h0, h1, hs 0, hs 2, hs 1, hs 3,
    im_conj_offset_canonicalParallelogram_zero_two q v (hA 0) (hA 2),
    im_conj_offset_canonicalParallelogram_one_three q v (hA 1) (hA 3)]
  have hqm1 : ‖q - 1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (fun h => by
    have him := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [Complex.one_im] at him
    exact hq him))
  have hqp1 : ‖q + 1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (fun h => by
    have him := congrArg Complex.im (add_eq_zero_iff_eq_neg.mp h)
    simp only [Complex.neg_im, Complex.one_im, neg_zero] at him
    exact hq him))
  have hc02 : -(‖q - 1‖ ^ 2 / (8 * triSignedArea Q v 0 * triSignedArea Q v 2)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hqm1 (mul_ne_zero (mul_ne_zero (by norm_num) (hA 0)) (hA 2)))
  have hc13 : -(‖q + 1‖ ^ 2 / (8 * triSignedArea Q v 1 * triSignedArea Q v 3)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hqp1 (mul_ne_zero (mul_ne_zero (by norm_num) (hA 1)) (hA 3)))
  rw [mul_eq_zero, or_iff_right_iff_imp.mpr (fun h => absurd h hc02),
    mul_eq_zero, or_iff_right_iff_imp.mpr (fun h => absurd h hc13)]
  constructor
  · rintro ⟨hplus, hminus⟩
    have hprod1 : (1 - ‖v‖ ^ 2) * (star q * v).im = 0 := by linarith
    have hprod2 : (‖q‖ ^ 2 - ‖v‖ ^ 2) * v.im = 0 := by linarith
    have hv_ne : ∀ k : Fin 4, Q k ≠ v := fun k h =>
      spokeVec_ne_zero_of_triSignedArea_ne_zero hA k (by rw [spokeVec_def, h, sub_self])
    rcases mul_eq_zero.mp hprod1 with hv1 | hqv
    · rcases mul_eq_zero.mp hprod2 with hqv_norm | hvim
      · right
        have hv_norm : ‖v‖ = 1 :=
          (sq_eq_one_iff.mp (by linarith)).resolve_right (by linarith [norm_nonneg v])
        have hq_norm : ‖q‖ = 1 :=
          (sq_eq_one_iff.mp (by linarith)).resolve_right (by linarith [norm_nonneg q])
        exact ⟨hq_norm, hv_norm⟩
      · exfalso
        have hv_re : v.re ^ 2 = 1 := by
          have hnormv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [hvim] at hnormv; norm_num at hnormv; linarith
        rcases sq_eq_one_iff.mp hv_re with hr | hr
        · exact hv_ne 0 (Complex.ext (by simp [Q, hr]) (by simp [Q, hvim]))
        · exact hv_ne 2 (Complex.ext (by simp [Q, hr]) (by simp [Q, hvim]))
    · rcases mul_eq_zero.mp hprod2 with hqv_norm | hvim
      · exfalso
        have hq0 : q ≠ 0 := fun h => hq (by simp [h])
        have hrel : ∃ t : ℝ, v = (t : ℂ) * q := by
          refine ⟨(star q * v).re / ‖q‖ ^ 2, ?_⟩
          have hm : star q * v = ((star q * v).re : ℂ) := Complex.ext rfl (by simpa using hqv)
          have hng : ((‖q‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq0))
          have hcancel : q * star q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm]; exact star_mul_self_eq_norm_sq q
          calc (v : ℂ) = (q * (star q * v)) / ((‖q‖ ^ 2 : ℝ) : ℂ) := by
                rw [← mul_assoc, hcancel, mul_div_cancel_left₀ _ hng]
            _ = (q * ((star q * v).re : ℂ)) / ((‖q‖ ^ 2 : ℝ) : ℂ) := by nth_rw 1 [hm]
            _ = _ := by rw [Complex.ofReal_div, Complex.ofReal_pow]; ring
        obtain ⟨t, ht⟩ := hrel
        have ht2 : t ^ 2 = 1 := by
          have hn : ‖v‖ ^ 2 = t ^ 2 * ‖q‖ ^ 2 := by
            rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          have hqn : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq0)
          nlinarith [sq_pos_iff.mpr hqn]
        rcases sq_eq_one_iff.mp ht2 with rfl | rfl
        · exact hv_ne 1 (by simpa [Q] using ht.symm)
        · exact hv_ne 3 (by simpa [Q] using ht.symm)
      · left
        have him_eq : (star q * v).im = -q.im * v.re := by
          rw [im_conj_mul_eq_det', hvim]; ring
        rw [him_eq, neg_mul, neg_eq_zero, mul_eq_zero] at hqv
        have hvre : v.re = 0 := hqv.resolve_left hq
        exact Complex.ext hvre hvim
  · rintro (rfl | ⟨hq1, hv1⟩)
    · simp
    · simp [hq1, hv1]

/-- Sharp repaired canonical parallelogram tangency lemma: for `q.im ≠ 0`, `‖q‖ ≠ 1`, and
non-degenerate fan triangles, opposite circumcircles meet with tangency at `v` iff `v = 0`. -/
theorem canonicalParallelogram_tangency_iff_eq_zero {q v : ℂ} (hq : q.im ≠ 0) (hq1 : ‖q‖ ≠ 1)
    (hA : ∀ k : Fin 4, triSignedArea (canonicalParallelogram q) v k ≠ 0) :
    ((fanCircumsphere (canonicalParallelogram q) v 0).orthRadius (complexToPlane v) =
        (fanCircumsphere (canonicalParallelogram q) v 2).orthRadius (complexToPlane v) ∧
      (fanCircumsphere (canonicalParallelogram q) v 1).orthRadius (complexToPlane v) =
        (fanCircumsphere (canonicalParallelogram q) v 3).orthRadius (complexToPlane v)) ↔
      v = 0 := by
  rw [canonicalParallelogram_tangency_iff_dichotomy hq hA]
  simp [hq1]

/-- Cyclic canonical parallelogram specialization (`‖q‖ = 1`, `q.im ≠ 0`): opposite circumcircles
meet with tangency at `v` iff `v = 0 ∨ ‖v‖ = 1`. -/
theorem canonicalParallelogram_tangency_iff_eq_zero_of_norm_eq_one {q v : ℂ} (hq : q.im ≠ 0)
    (hq1 : ‖q‖ = 1) (hA : ∀ k : Fin 4, triSignedArea (canonicalParallelogram q) v k ≠ 0) :
    ((fanCircumsphere (canonicalParallelogram q) v 0).orthRadius (complexToPlane v) =
        (fanCircumsphere (canonicalParallelogram q) v 2).orthRadius (complexToPlane v) ∧
      (fanCircumsphere (canonicalParallelogram q) v 1).orthRadius (complexToPlane v) =
        (fanCircumsphere (canonicalParallelogram q) v 3).orthRadius (complexToPlane v)) ↔
      v = 0 ∨ ‖v‖ = 1 := by
  rw [canonicalParallelogram_tangency_iff_dichotomy hq hA]
  simp [hq1]

/-- Erratum counterexample for the canonical parallelogram tangency lemma: taking `q = i`
(cyclic unit diamond) and `v = 3/5 + 4/5 * i` gives a strictly simple parallelogram with all four
fan triangles non-degenerate and all four circumcircles equal to the unit circle (hence meeting with
tangency at `v`), yet `v ≠ 0`. -/
theorem canonicalParallelogram_tangency_counterexample :
    let q : ℂ := Complex.I
    let v : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
    let Q := canonicalParallelogram q
    q.im ≠ 0 ∧ Q.IsSimple ℝ ∧ ‖q‖ = 1 ∧ ‖v‖ = 1 ∧
      (∀ k : Fin 4, Q k ≠ v) ∧
      (∀ k : Fin 4, triSignedArea Q v k ≠ 0) ∧
      (∀ k : Fin 4, fanCircumsphere Q v k = ⟨0, 1⟩) ∧
      (∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        Module.finrank ℝ L.direction = 1 ∧
        (fanCircumsphere Q v 0).IsTangentAt (complexToPlane v) L ∧
        (fanCircumsphere Q v 2).IsTangentAt (complexToPlane v) L ∧
        (fanCircumsphere Q v 1).IsTangentAt (complexToPlane v) L ∧
        (fanCircumsphere Q v 3).IsTangentAt (complexToPlane v) L) ∧
      v ≠ 0 := by
  let q : ℂ := Complex.I
  let v : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
  let Q := canonicalParallelogram q
  have hS : Q.IsSimple ℝ := by
    have hpos : (Q.map complexToPlane).IsStrictlyPosConvex
        EuclideanGeometry.stdPlaneOrientation := by
      rw [isStrictlyPosConvex_complexToPlane_iff]
      intro i k hki hkr
      fin_cases i <;> fin_cases k <;> simp_all [Q, q, canonicalParallelogram]
    exact (Polygon.isSimple_map_iff complexToPlane_injective).mp hpos.isSimple
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp [v]; norm_num
  have hv_ne : ∀ k : Fin 4, Q k ≠ v := fun k h => by
    fin_cases k <;> dsimp [Q, q, v] at h
    · exact absurd (congrArg Complex.re h) (by norm_num)
    · exact absurd (congrArg Complex.re h) (by norm_num)
    · exact absurd (congrArg Complex.re h) (by norm_num)
    · exact absurd (congrArg Complex.re h) (by norm_num)
  have hA : ∀ k : Fin 4, triSignedArea Q v k ≠ 0 := fun k h => by
    have h2 : 2 * triSignedArea Q v k = 0 := by linarith
    rw [two_mul_triSignedArea_eq] at h2
    fin_cases k <;> simp [Q, q, v] at h2 <;> norm_num at h2
  have hcirc : ∀ k : Fin 4, fanCircumsphere Q v k = ⟨0, 1⟩ := fun k => by
    rw [← fanTri_circumsphere_eq (hA k)]
    symm
    refine ((fanTri Q v k (hA k)).circumsphere_unique_dist_eq.2 ⟨0, 1⟩ ⟨?_, ?_⟩)
    · have htop : affineSpan ℝ (Set.range (fanTri Q v k (hA k)).points) = ⊤ :=
        (fanTri Q v k (hA k)).independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
          (by simp)
      rw [htop]; trivial
    · rintro p ⟨i, rfl⟩
      have h0_eq : (0 : EuclideanSpace ℝ (Fin 2)) = complexToPlane 0 := by
        ext j; fin_cases j <;> simp
      change dist ((fanTri Q v k (hA k)).points i) 0 = 1
      rw [h0_eq]
      fin_cases i
      · change dist (complexToPlane v) (complexToPlane 0) = 1
        rw [dist_complexToPlane, Complex.dist_eq, sub_zero]; exact hv_norm
      · change dist (complexToPlane (Q k)) (complexToPlane 0) = 1
        rw [dist_complexToPlane, Complex.dist_eq, sub_zero]
        fin_cases k <;> (dsimp [Q, q]; norm_num)
      · change dist (complexToPlane (Q (k + 1))) (complexToPlane 0) = 1
        rw [dist_complexToPlane, Complex.dist_eq, sub_zero]
        fin_cases k <;> (dsimp [Q, q]; norm_num)
  refine ⟨by simp, hS, by simp, hv_norm, hv_ne, hA, hcirc, ?_, ?_⟩
  · let s0 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨0, 1⟩
    have hv0 : complexToPlane v ∈ s0 := by
      dsimp only [s0]; rw [← hcirc 0]; exact complexToPlane_mem_fanCircumsphere
    have hpc : complexToPlane v ≠ s0.center := by
      intro h
      have h0 : s0.center = complexToPlane 0 := by ext i; fin_cases i <;> simp [s0]
      rw [h0] at h
      have := complexToPlane_injective h
      have hre := congrArg Complex.re this
      norm_num [v] at hre
    have hfin : Module.finrank ℝ (s0.orthRadius (complexToPlane v)).direction = 1 := by
      have h := EuclideanGeometry.Sphere.finrank_orthRadius hpc
      rw [finrank_euclideanSpace_fin] at h
      omega
    refine ⟨s0.orthRadius (complexToPlane v), hfin, ?_⟩
    have ht := EuclideanGeometry.Sphere.isTangentAt_orthRadius_iff_mem.mpr hv0
    dsimp only [s0] at ht
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rwa [hcirc]
  · intro h
    have hre := congrArg Complex.re h
    norm_num [v] at hre

/-- At any finite fixed point `v` of `σ = involutionGL hQ` where all four fan triangles are
non-degenerate, opposite fan circumspheres share the same tangent line at `complexToPlane v`. -/
theorem fanCircumsphere_orthRadius_eq_of_fixedPoint {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {v : ℂ} (hfix : involutionGL hQ • (v : OnePoint ℂ) = v)
    (hA : ∀ k : Fin 4, triSignedArea Q v k ≠ 0) (k : Fin 4) :
    (fanCircumsphere Q v k).orthRadius (complexToPlane v) =
      (fanCircumsphere Q v (k + 2)).orthRadius (complexToPlane v) := by
  have hv : ∀ j : Fin 4, Q j ≠ v := fun j h =>
    spokeVec_ne_zero_of_triSignedArea_ne_zero hA j (by rw [spokeVec_def, h, sub_self])
  have hP : IsParallelogram (invertedPolygon Q v) :=
    (involutionGL_fixedPoint_iff_isParallelogram_invertedPolygon hQ hv).mp hfix
  set w := invertedCorner Q v
  have hP' : w 0 + w 2 = w 1 + w 3 := by simpa [isParallelogram_def, w] using hP
  have hedge : w (k + 2 + 1) - w (k + 2) = -(w (k + 1) - w k) := by
    fin_cases k
    · change w 3 - w 2 = -(w 1 - w 0); linear_combination -hP'
    · change w 0 - w 3 = -(w 2 - w 1); linear_combination hP'
    · change w 1 - w 0 = -(w 3 - w 2); linear_combination -hP'
    · change w 2 - w 1 = -(w 0 - w 3); linear_combination hP'
  rw [orthRadius_eq_orthRadius_iff_im_conj_mul_eq_zero
    (fanCircumsphere_center Q v k) (fanCircumsphere_center Q v (k + 2))
    complexToPlane_mem_fanCircumsphere complexToPlane_mem_fanCircumsphere
    (fanCircumsphere_radius_pos (hA k)).ne' (fanCircumsphere_radius_pos (hA (k + 2))).ne']
  rw [show fanCircumcenter Q v k - v = fanCircumcenterOffset Q v k by
      rw [fanCircumcenter_def]; ring,
    show fanCircumcenter Q v (k + 2) - v = fanCircumcenterOffset Q v (k + 2) by
      rw [fanCircumcenter_def]; ring,
    fanCircumcenterOffset_eq_invertedCorner (hA k),
    fanCircumcenterOffset_eq_invertedCorner (hA (k + 2)), hedge, star_neg]
  set ak := (star (w k) * w (k + 1)).im
  set ak2 := (star (w (k + 2)) * w (k + 2 + 1)).im
  have hak : ak ≠ 0 := im_conj_invertedCorner_ne_zero (hA k)
  have hak2 : ak2 ≠ 0 := im_conj_invertedCorner_ne_zero (hA (k + 2))
  have hnorm : (w (k + 1) - w k) * (starRingEnd ℂ) (w (k + 1) - w k) =
      (‖w (k + 1) - w k‖ : ℂ) ^ 2 := by
    rw [mul_comm, ← Complex.star_def, star_mul_self_eq_norm_sq, Complex.ofReal_pow]
  have hmul : star (Complex.I * star (w (k + 1) - w k) / (2 * (ak : ℂ))) *
      (Complex.I * -star (w (k + 1) - w k) / (2 * (ak2 : ℂ))) =
      ((-‖w (k + 1) - w k‖ ^ 2 : ℝ) : ℂ) / ((4 * ak * ak2 : ℝ) : ℂ) := by
    simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_conj, map_ofNat]
    push_cast
    rw [← hnorm]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hmul, div_eq_mul_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- For a simple quadrilateral `Q` and a finite fixed point `v` of `σ = involutionGL hS.injective`
where all fan triangles are non-degenerate, opposite pairs of fan circumcircles meet with tangency
at `complexToPlane v`, and the inverted edges form a non-degenerate parallelogram with parallel
opposite lines. -/
theorem isSimple_fixedPoint_fanCircumsphere_tangent {Q : Polygon ℂ 4} (hS : Q.IsSimple ℝ)
    {v : ℂ} (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v)
    (hA : ∀ k : Fin 4, triSignedArea Q v k ≠ 0) :
    (∃ L₀₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ L₀₂.direction = 1 ∧
      (fanCircumsphere Q v 0).IsTangentAt (complexToPlane v) L₀₂ ∧
      (fanCircumsphere Q v 2).IsTangentAt (complexToPlane v) L₀₂) ∧
    (∃ L₁₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ L₁₃.direction = 1 ∧
      (fanCircumsphere Q v 1).IsTangentAt (complexToPlane v) L₁₃ ∧
      (fanCircumsphere Q v 3).IsTangentAt (complexToPlane v) L₁₃) ∧
    (IsParallelogram (invertedPolygon Q v) ∧
      ¬ Collinear ℝ (Set.range (invertedCorner Q v)) ∧
      ∀ k : Fin 4,
        line[ℝ, complexToPlane (invertedCorner Q v k),
            complexToPlane (invertedCorner Q v (k + 1))] ∥
          line[ℝ, complexToPlane (invertedCorner Q v (k + 2)),
            complexToPlane (invertedCorner Q v (k + 2 + 1))]) := by
  have hv : ∀ j : Fin 4, Q j ≠ v := fun j h =>
    spokeVec_ne_zero_of_triSignedArea_ne_zero hA j (by rw [spokeVec_def, h, sub_self])
  have hP : IsParallelogram (invertedPolygon Q v) :=
    (involutionGL_fixedPoint_iff_isParallelogram_invertedPolygon hS.injective hv).mp hfix
  have hnoncol := not_collinear_invertedCorner_of_isSimple hS hv hfix
  have ht02 := (orthRadius_eq_orthRadius_iff_exists_tangent (finrank_euclideanSpace_fin)
    complexToPlane_mem_fanCircumsphere complexToPlane_mem_fanCircumsphere
    (fanCircumsphere_radius_pos (hA 0)).ne'
    (fanCircumsphere_radius_pos (hA 2)).ne').mp
    (fanCircumsphere_orthRadius_eq_of_fixedPoint hS.injective hfix hA 0)
  have ht13 := (orthRadius_eq_orthRadius_iff_exists_tangent (finrank_euclideanSpace_fin)
    complexToPlane_mem_fanCircumsphere complexToPlane_mem_fanCircumsphere
    (fanCircumsphere_radius_pos (hA 1)).ne'
    (fanCircumsphere_radius_pos (hA 3)).ne').mp
    (fanCircumsphere_orthRadius_eq_of_fixedPoint hS.injective hfix hA 1)
  refine ⟨ht02, ht13, hP, hnoncol, fun k => ?_⟩
  have hP' : invertedCorner Q v 0 + invertedCorner Q v 2 =
      invertedCorner Q v 1 + invertedCorner Q v 3 := by simpa [isParallelogram_def] using hP
  have hedge : invertedCorner Q v (k + 2 + 1) - invertedCorner Q v (k + 2) =
      -(invertedCorner Q v (k + 1) - invertedCorner Q v k) := by
    fin_cases k
    · change invertedCorner Q v 3 - invertedCorner Q v 2 =
        -(invertedCorner Q v 1 - invertedCorner Q v 0); linear_combination -hP'
    · change invertedCorner Q v 0 - invertedCorner Q v 3 =
        -(invertedCorner Q v 2 - invertedCorner Q v 1); linear_combination hP'
    · change invertedCorner Q v 1 - invertedCorner Q v 0 =
        -(invertedCorner Q v 3 - invertedCorner Q v 2); linear_combination -hP'
    · change invertedCorner Q v 2 - invertedCorner Q v 1 =
        -(invertedCorner Q v 0 - invertedCorner Q v 3); linear_combination hP'
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨?_, ?_⟩
  · simp only [direction_affineSpan, vectorSpan_pair_rev, complexToPlane_vsub, hedge]
    have hneg : complexToPlane (-(invertedCorner Q v (k + 1) - invertedCorner Q v k)) =
        (-1 : ℝ) • complexToPlane (invertedCorner Q v (k + 1) - invertedCorner Q v k) := by
      ext i; fin_cases i <;> simp
    rw [hneg, Submodule.span_singleton_smul_eq (by norm_num)]
  · have hne : ∀ a b : EuclideanSpace ℝ (Fin 2), line[ℝ, a, b] ≠ ⊥ := fun a b h =>
      AffineSubspace.notMem_bot _ _ a (h ▸ left_mem_affineSpan_pair ℝ a b)
    exact iff_of_false (hne _ _) (hne _ _)

/-- Kernel specialization of `isSimple_fixedPoint_fanCircumsphere_tangent`: for `v ∈ kernel Q`,
all four fan triangle signed areas are strictly positive, so opposite fan circumspheres meet with
tangency at `complexToPlane v`. -/
theorem isSimple_fixedPoint_mem_kernel_fanCircumsphere_tangent {Q : Polygon ℂ 4}
    (hS : Q.IsSimple ℝ) {v : ℂ} (hvK : v ∈ kernel Q)
    (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v) :
    (fanCircumsphere Q v 0).orthRadius (complexToPlane v) =
        (fanCircumsphere Q v 2).orthRadius (complexToPlane v) ∧
      (fanCircumsphere Q v 1).orthRadius (complexToPlane v) =
        (fanCircumsphere Q v 3).orthRadius (complexToPlane v) :=
  ⟨fanCircumsphere_orthRadius_eq_of_fixedPoint hS.injective hfix
      (fun k => (mem_kernel_iff.mp hvK k).ne') 0,
    fanCircumsphere_orthRadius_eq_of_fixedPoint hS.injective hfix
      (fun k => (mem_kernel_iff.mp hvK k).ne') 1⟩


end Papers.arxiv_2609_00917
