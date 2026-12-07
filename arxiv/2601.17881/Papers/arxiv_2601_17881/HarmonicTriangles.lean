module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, Francisco Javier García
   Capitán, "Some Geometric Properties of the Yff Points of a Triangle", arXiv:2601.17881 (v2),
   https://arxiv.org/abs/2601.17881. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17881.YffPoints

/-!
# Harmonic Triangles and the Line $Y_1 Y_2$ (Section 5)

Formalization of Section 5 (*Harmonic Triangles*) of Rabinowitz and García Capitán,
*Some Geometric Properties of the Yff Points of a Triangle* (`arXiv:2601.17881v2`), proving under
standard Lean axioms:

* `IsHarmonicTriangle`, `oppSide`, `prevSide`, `oppMidpoint`: harmonic-mean side predicate and
  cyclic vertex helpers.
* Theorem 5.1: `firstYffPoint_secondYffPoint_vertexB_collinear` and
  `firstYffPoint_secondYffPoint_vertex_collinear`.
* Theorem 5.2: `firstYffPoint_median_ratio` (with open-segment
  membership) and `firstYffPoint_median_ratio_vertex`.
* Corollary 5.3: `firstYffPoint_eq_midpoint_median_sides` (including `3--4--6` similarity) and
  `firstYffPoint_eq_midpoint_median_similar_346`.
* Theorem 5.4: `secondYffPoint_median_ratio` (with open-segment membership) and
  `secondYffPoint_median_ratio_vertex`.
* Theorem 5.5: `yffLineTriple_snd_fst_eq_zero_iff`,
  `harmonic_sideB_iff_vertexB_mem_yffLine`, and `harmonic_iff_exists_vertex_mem_yffLine`.
* Theorem 5.6: `harmonic_iff_centroidCenter_mem_yffLine`.
* Theorem 5.7: `harmonic_iff_midpoint_mem_yffLine`.

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 5, Theorems 5.1–5.7 (`\label{thm:medial}` through `\label{thm:X2}` and side
    bisection).

## Formalization Notes
None.
-/

public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section HarmonicDefs

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- A triangle is *harmonic* if one side length is the harmonic mean of the other two side
lengths: $2/a = 1/b + 1/c$, $2/b = 1/c + 1/a$, or $2/c = 1/a + 1/b$. -/
def IsHarmonicTriangle (T : Affine.Triangle ℝ P) : Prop :=
  2 / sideA T = 1 / sideB T + 1 / sideC T ∨
    2 / sideB T = 1 / sideC T + 1 / sideA T ∨
    2 / sideC T = 1 / sideA T + 1 / sideB T

/-- Definitional unfolding of `IsHarmonicTriangle`. -/
theorem isHarmonicTriangle_def (T : Affine.Triangle ℝ P) :
    IsHarmonicTriangle T =
      (2 / sideA T = 1 / sideB T + 1 / sideC T ∨
        2 / sideB T = 1 / sideC T + 1 / sideA T ∨
        2 / sideC T = 1 / sideA T + 1 / sideB T) := by rfl

/-- Characterization of `IsHarmonicTriangle` as a disjunction over the three sides. -/
@[simp]
theorem isHarmonicTriangle_iff (T : Affine.Triangle ℝ P) :
    IsHarmonicTriangle T ↔
      2 / sideA T = 1 / sideB T + 1 / sideC T ∨
        2 / sideB T = 1 / sideC T + 1 / sideA T ∨
        2 / sideC T = 1 / sideA T + 1 / sideB T := Iff.rfl

/-- Length of the side opposite vertex `i` (`0 ↦ a`, `1 ↦ b`, `2 ↦ c`). -/
noncomputable def oppSide (T : Affine.Triangle ℝ P) (i : Fin 3) : ℝ :=
  match i with
  | 0 => sideA T
  | 1 => sideB T
  | 2 => sideC T

/-- Length of the side preceding vertex `i` in the cyclic order `(A, B, C)`
(`0 ↦ c`, `1 ↦ a`, `2 ↦ b`). -/
noncomputable def prevSide (T : Affine.Triangle ℝ P) (i : Fin 3) : ℝ :=
  match i with
  | 0 => sideC T
  | 1 => sideA T
  | 2 => sideB T

/-- Midpoint of the side opposite vertex `i` (`0 ↦ M_A`, `1 ↦ M_B`, `2 ↦ M_C`). -/
noncomputable def oppMidpoint (T : Affine.Triangle ℝ P) (i : Fin 3) : P :=
  match i with
  | 0 => midpoint ℝ (T.points 1) (T.points 2)
  | 1 => midpoint ℝ (T.points 2) (T.points 0)
  | 2 => midpoint ℝ (T.points 0) (T.points 1)

@[simp] theorem oppSide_zero (T : Affine.Triangle ℝ P) : oppSide T 0 = sideA T := by rfl
@[simp] theorem oppSide_one (T : Affine.Triangle ℝ P) : oppSide T 1 = sideB T := by rfl
@[simp] theorem oppSide_two (T : Affine.Triangle ℝ P) : oppSide T 2 = sideC T := by rfl

@[simp] theorem prevSide_zero (T : Affine.Triangle ℝ P) : prevSide T 0 = sideC T := by rfl
@[simp] theorem prevSide_one (T : Affine.Triangle ℝ P) : prevSide T 1 = sideA T := by rfl
@[simp] theorem prevSide_two (T : Affine.Triangle ℝ P) : prevSide T 2 = sideB T := by rfl

@[simp] theorem oppMidpoint_zero (T : Affine.Triangle ℝ P) :
    oppMidpoint T 0 = midpoint ℝ (T.points 1) (T.points 2) := by rfl
@[simp] theorem oppMidpoint_one (T : Affine.Triangle ℝ P) :
    oppMidpoint T 1 = midpoint ℝ (T.points 2) (T.points 0) := by rfl
@[simp] theorem oppMidpoint_two (T : Affine.Triangle ℝ P) :
    oppMidpoint T 2 = midpoint ℝ (T.points 0) (T.points 1) := by rfl

end HarmonicDefs

section HarmonicHelpers

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem mem_line_baryPoint_iff_baryDet3_eq_zero {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ}
    (hs₁ : x₁ + y₁ + z₁ ≠ 0) (hs₂ : x₂ + y₂ + z₂ ≠ 0) (hs₃ : x₃ + y₃ + z₃ ≠ 0)
    (hne : baryPoint A B C x₁ y₁ z₁ ≠ baryPoint A B C x₂ y₂ z₂) :
    baryPoint A B C x₃ y₃ z₃ ∈ line[ℝ, baryPoint A B C x₁ y₁ z₁, baryPoint A B C x₂ y₂ z₂] ↔
      baryDet3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ = 0 := by
  set c := baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)
  rw [← baryLine_baryCross_eq_line h hs₁ hs₂ hne,
    baryPoint_mem_baryLine_iff h hs₃ c.1 c.2.1 c.2.2]
  simp only [c, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]
  exact ⟨fun h0 ↦ by linear_combination h0, fun h0 ↦ by linear_combination h0⟩

private theorem line_eq_of_mem_of_ne {A B X Y : P} (hXY : X ≠ Y)
    (hX : X ∈ line[ℝ, A, B]) (hY : Y ∈ line[ℝ, A, B]) : line[ℝ, A, B] = line[ℝ, X, Y] := by
  have hAB : A ≠ B := fun h0 ↦ by
    subst h0; rw [Set.pair_eq_singleton] at hX hY
    exact hXY ((by simpa using hX : X = A).trans (by simpa using hY : Y = A).symm)
  have : FiniteDimensional ℝ (line[ℝ, A, B]).direction := by
    rw [direction_affineSpan, vectorSpan_pair_rev]; infer_instance
  have hdir : line[ℝ, X, Y].direction = (line[ℝ, A, B]).direction := by
    apply Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hX hY))
    rw [direction_affineSpan, vectorSpan_pair_rev, direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr hXY.symm),
      finrank_span_singleton (vsub_ne_zero.mpr hAB.symm)]
  exact ((AffineSubspace.eq_iff_direction_eq_of_mem
    (left_mem_affineSpan_pair ℝ X Y) hX).mpr hdir).symm

private theorem baryPoint_cycle_left (A B C : P) {x y z : ℝ} (hxyz : x + y + z ≠ 0) :
    baryPoint B C A y z x = baryPoint A B C x y z := by
  have hyzx : y + z + x ≠ 0 := fun h0 ↦ hxyz (by linarith)
  rw [← vsub_eq_zero_iff_eq, ← vsub_sub_vsub_cancel_right _ _ C,
    baryPoint_vsub_right B C A C hyzx, baryPoint_vsub_right A B C C hxyz]
  have hinv : (y + z + x)⁻¹ = (x + y + z)⁻¹ := congrArg Inv.inv (by ring)
  simp only [vsub_self, smul_zero, add_zero, hinv]; module

private theorem midpoint_CA_eq_baryPoint (T : Affine.Triangle ℝ P) :
    midpoint ℝ (T.points 2) (T.points 0) =
      baryPoint (T.points 0) (T.points 1) (T.points 2) 1 0 1 := by
  rw [← vsub_eq_zero_iff_eq, ← vsub_sub_vsub_cancel_right _ _ (T.points 2),
    midpoint_vsub_left, baryPoint_vsub_right _ _ _ _ (by norm_num : (1 : ℝ) + 0 + 1 ≠ 0)]
  norm_num

private theorem vertexB_ne_baryPoint (T : Affine.Triangle ℝ P) {x y z : ℝ}
    (hx : x ≠ 0) (hxyz : x + y + z ≠ 0) :
    T.points 1 ≠ baryPoint (T.points 0) (T.points 1) (T.points 2) x y z := fun heq ↦ by
  rcases (baryPoint_eq_baryPoint_iff (triangle_affineIndependent T) (by norm_num) hxyz).mp
    ((baryPoint_zero_one_zero _ _ _).trans heq) with ⟨k, hk, hk1, _, _⟩
  exact mul_ne_zero hk hx hk1.symm

private theorem vertexB_mem_line_baryPoint_iff {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {x₂ y₂ z₂ x₃ y₃ z₃ : ℝ}
    (hs₂ : x₂ + y₂ + z₂ ≠ 0) (hs₃ : x₃ + y₃ + z₃ ≠ 0) (hne : B ≠ baryPoint A B C x₂ y₂ z₂) :
    baryPoint A B C x₃ y₃ z₃ ∈ line[ℝ, B, baryPoint A B C x₂ y₂ z₂] ↔
      baryDet3 0 1 0 x₂ y₂ z₂ x₃ y₃ z₃ = 0 := by
  have hB := baryPoint_zero_one_zero A B C
  suffices baryPoint A B C x₃ y₃ z₃ ∈
      line[ℝ, baryPoint A B C 0 1 0, baryPoint A B C x₂ y₂ z₂] ↔
      baryDet3 0 1 0 x₂ y₂ z₂ x₃ y₃ z₃ = 0 by rwa [hB] at this
  exact mem_line_baryPoint_iff_baryDet3_eq_zero h (by norm_num) hs₂ hs₃ (by rwa [hB])

private theorem vertexB_ne_midpoint_CA (T : Affine.Triangle ℝ P) :
    T.points 1 ≠ midpoint ℝ (T.points 2) (T.points 0) := by
  rw [midpoint_CA_eq_baryPoint]; exact vertexB_ne_baryPoint T one_ne_zero (by norm_num)

private noncomputable def cycleTriangle (T : Affine.Triangle ℝ P) : Affine.Triangle ℝ P where
  points := ![T.points 1, T.points 2, T.points 0]
  independent := by
    convert T.independent.comp_embedding ⟨![1, 2, 0], by decide⟩; ext i; fin_cases i <;> rfl

private theorem cycleTriangle_points_zero (T : Affine.Triangle ℝ P) :
    (cycleTriangle T).points 0 = T.points 1 := by rfl
private theorem cycleTriangle_points_one (T : Affine.Triangle ℝ P) :
    (cycleTriangle T).points 1 = T.points 2 := by rfl
private theorem cycleTriangle_points_two (T : Affine.Triangle ℝ P) :
    (cycleTriangle T).points 2 = T.points 0 := by rfl

private theorem cycleTriangle_sideA (T : Affine.Triangle ℝ P) :
    sideA (cycleTriangle T) = sideB T := by rfl
private theorem cycleTriangle_sideB (T : Affine.Triangle ℝ P) :
    sideB (cycleTriangle T) = sideC T := by rfl
private theorem cycleTriangle_sideC (T : Affine.Triangle ℝ P) :
    sideC (cycleTriangle T) = sideA T := by rfl

private theorem cycleTriangle_yffParam (T : Affine.Triangle ℝ P) :
    yffParam (cycleTriangle T) = yffParam T := by
  refine yffParam_eq_of_cubed_eq T ?_
  have h := yffParam_cubed (cycleTriangle T)
  rw [cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC] at h; linear_combination h

private theorem cycleTriangle_firstYffPoint (T : Affine.Triangle ℝ P) :
    firstYffPoint (cycleTriangle T) = firstYffPoint T := by
  rw [firstYffPoint_eq_baryPoint_rpow, firstYffPoint_eq_baryPoint_rpow,
    cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC, cycleTriangle_yffParam]
  have := sideA_sub_yffParam_pos T; have := sideB_sub_yffParam_pos T
  have := sideC_sub_yffParam_pos T
  exact baryPoint_cycle_left (T.points 0) (T.points 1) (T.points 2) (by positivity)

private theorem cycleTriangle_secondYffPoint (T : Affine.Triangle ℝ P) :
    secondYffPoint (cycleTriangle T) = secondYffPoint T := by
  rw [secondYffPoint_eq_baryPoint_rpow, secondYffPoint_eq_baryPoint_rpow,
    cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC, cycleTriangle_yffParam]
  have := sideA_sub_yffParam_pos T; have := sideB_sub_yffParam_pos T
  have := sideC_sub_yffParam_pos T
  exact baryPoint_cycle_left (T.points 0) (T.points 1) (T.points 2) (by positivity)

end HarmonicHelpers

section HarmonicTheorems

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem median_B_mem_and_ratio_of_baryPoint (T : Affine.Triangle ℝ P) {Y : P}
    {wA wB : ℝ} (hwA : 0 < wA) (hwB : 0 < wB)
    (hY : Y = baryPoint (T.points 0) (T.points 1) (T.points 2) wA wB wA) :
    Y ∈ AffineMap.lineMap (T.points 1) (midpoint ℝ (T.points 2) (T.points 0)) '' Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points 1) Y / dist Y (midpoint ℝ (T.points 2) (T.points 0)) = 2 * wA / wB := by
  set M := midpoint ℝ (T.points 2) (T.points 0)
  have hsum : 0 < wA + wB + wA := by positivity
  have hMB : M -ᵥ T.points 1 =
      (1 / 2 : ℝ) • (T.points 0 -ᵥ T.points 2) - (T.points 1 -ᵥ T.points 2) := by
    dsimp [M]; rw [midpoint_CA_eq_baryPoint,
      ← vsub_sub_vsub_cancel_right _ (T.points 1) (T.points 2),
      baryPoint_vsub_right _ _ _ _ (by norm_num : (1 : ℝ) + 0 + 1 ≠ 0)]; norm_num
  have hBY : Y -ᵥ T.points 1 = (2 * wA / (wA + wB + wA)) • (M -ᵥ T.points 1) := by
    rw [hY, hMB, ← vsub_sub_vsub_cancel_right _ (T.points 1) (T.points 2),
      baryPoint_vsub_right _ _ _ _ hsum.ne']; simp only [vsub_self, smul_zero, add_zero]
    have hc1 : (wA + wB + wA)⁻¹ * wA = 2 * wA / (wA + wB + wA) * (1 / 2 : ℝ) := by
      field_simp [hsum.ne']
    have hc2 : (wA + wB + wA)⁻¹ * wB = 1 - 2 * wA / (wA + wB + wA) := by
      field_simp [hsum.ne']; ring
    rw [hc1, hc2]; module
  have hYM : M -ᵥ Y = (wB / (wA + wB + wA)) • (M -ᵥ T.points 1) := by
    rw [← vsub_sub_vsub_cancel_right M Y (T.points 1), hBY]
    have h1 : (1 : ℝ) - 2 * wA / (wA + wB + wA) = wB / (wA + wB + wA) := by
      field_simp [hsum.ne']; ring
    rw [← h1]; module
  have hmem : Y ∈ AffineMap.lineMap (T.points 1) M '' Set.Ioo (0 : ℝ) 1 := by
    refine ⟨2 * wA / (wA + wB + wA), ⟨by positivity, (div_lt_one hsum).mpr (by linarith)⟩, ?_⟩
    rw [AffineMap.lineMap_apply, ← hBY, vsub_vadd]
  refine ⟨hmem, ?_⟩
  have hdM : dist (T.points 1) M ≠ 0 := dist_ne_zero.mpr (vertexB_ne_midpoint_CA T)
  rw [dist_comm (T.points 1) Y, dist_eq_norm_vsub V, hBY, norm_smul,
    Real.norm_of_nonneg (by positivity), dist_comm Y M, dist_eq_norm_vsub V, hYM, norm_smul,
    Real.norm_of_nonneg (by positivity), ← dist_eq_norm_vsub V, dist_comm M (T.points 1)]
  field_simp [hdM, hsum.ne', hwB.ne']

/-- Theorem 5.1 at vertex $B$: if the line $Y_1 Y_2$ passes through
vertex $B$, then $u = b / 2$, $E_1$ and $E_2$ both coincide with the midpoint $M_B$ of side $CA$,
$M_B \in Y_1 Y_2$, and $Y_1 Y_2 = B M_B$. -/
theorem firstYffPoint_secondYffPoint_vertexB_collinear (T : Affine.Triangle ℝ P)
    (hcol : T.points 1 ∈ line[ℝ, firstYffPoint T, secondYffPoint T]) :
    yffParam T = sideB T / 2 ∧
      yffSideE1 T = midpoint ℝ (T.points 2) (T.points 0) ∧
      yffSideE2 T = midpoint ℝ (T.points 2) (T.points 0) ∧
      midpoint ℝ (T.points 2) (T.points 0) ∈ line[ℝ, firstYffPoint T, secondYffPoint T] ∧
      line[ℝ, firstYffPoint T, secondYffPoint T] =
        line[ℝ, T.points 1, midpoint ℝ (T.points 2) (T.points 0)] := by
  have hind := triangle_affineIndependent T
  have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hs1 := (firstYffWeightSum_pos T).ne'; have hs2 := (secondYffWeightSum_pos T).ne'
  have hBneY1 := vertexB_ne_baryPoint T (pow_ne_zero 2 hu.ne') hs1
  have hBneY2 := vertexB_ne_baryPoint T (mul_ne_zero hau.ne' hbu.ne') hs2
  have hBneY1' : T.points 1 ≠ firstYffPoint T := by rw [firstYffPoint_def]; exact hBneY1
  have hne : firstYffPoint T ≠ secondYffPoint T := fun heq ↦ by
    rw [heq, Set.pair_eq_singleton] at hcol
    exact hBneY2 (by rw [← secondYffPoint_def]; simpa using hcol)
  have hcol' : baryPoint (T.points 0) (T.points 1) (T.points 2) 0 1 0 ∈
      line[ℝ, firstYffPoint T, secondYffPoint T] := by rw [baryPoint_zero_one_zero]; exact hcol
  rw [firstYffPoint_def, secondYffPoint_def] at hcol' hne
  rw [mem_line_baryPoint_iff_baryDet3_eq_zero hind hs1 hs2 (by norm_num) hne,
    baryDet3_apply] at hcol'
  have hfac : yffParam T * sideB T * (sideA T - yffParam T) * (sideB T - 2 * yffParam T) = 0 := by
    convert hcol' using 1; ring
  have hub : yffParam T = sideB T / 2 := by
    have h0 := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero hu.ne' (sideB_pos T).ne') hau.ne')
    linarith
  have hb2 : sideB T / 2 ≠ 0 := div_ne_zero (sideB_pos T).ne' two_ne_zero
  have hb_half : sideB T - sideB T / 2 = sideB T / 2 := by ring
  have hE1 : yffSideE1 T = midpoint ℝ (T.points 2) (T.points 0) := by
    rw [yffSideE1_def, midpoint_CA_eq_baryPoint, hub, hb_half]
    simpa [mul_one, mul_zero] using
      baryPoint_smul (T.points 0) (T.points 1) (T.points 2) hb2 1 0 1
  have hE2 : yffSideE2 T = midpoint ℝ (T.points 2) (T.points 0) := by
    rw [yffSideE2_def, midpoint_CA_eq_baryPoint, hub, hb_half]
    simpa [mul_one, mul_zero] using
      baryPoint_smul (T.points 0) (T.points 1) (T.points 2) hb2 1 0 1
  have hline :
      line[ℝ, firstYffPoint T, secondYffPoint T] =
        line[ℝ, T.points 1, midpoint ℝ (T.points 2) (T.points 0)] := by
    have hcev := (firstYffPoint_mem_cevians T).2.1; rw [hE1] at hcev
    exact (line_eq_of_mem_of_ne hBneY1' hcol (left_mem_affineSpan_pair _ _ _)).trans
      (line_eq_of_mem_of_ne hBneY1' (left_mem_affineSpan_pair _ _ _) hcev).symm
  have hM : midpoint ℝ (T.points 2) (T.points 0) ∈
      line[ℝ, firstYffPoint T, secondYffPoint T] := by
    rw [hline]; exact right_mem_affineSpan_pair _ _ _
  exact ⟨hub, hE1, hE2, hM, hline⟩

/-- Theorem 5.1, general vertex version: if the line $Y_1 Y_2$ passes
through any vertex `T.points i`, then `yffParam T = oppSide T i / 2`, the opposite side
midpoint `oppMidpoint T i` lies on $Y_1 Y_2$, and $Y_1 Y_2$ is the median line from `T.points i`. -/
theorem firstYffPoint_secondYffPoint_vertex_collinear (T : Affine.Triangle ℝ P) (i : Fin 3)
    (hcol : T.points i ∈ line[ℝ, firstYffPoint T, secondYffPoint T]) :
    yffParam T = oppSide T i / 2 ∧
      oppMidpoint T i ∈ line[ℝ, firstYffPoint T, secondYffPoint T] ∧
      line[ℝ, firstYffPoint T, secondYffPoint T] = line[ℝ, T.points i, oppMidpoint T i] := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change T.points 0 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] at hcol
    change yffParam T = oppSide T 0 / 2 ∧
      oppMidpoint T 0 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] ∧
      line[ℝ, firstYffPoint T, secondYffPoint T] = line[ℝ, T.points 0, oppMidpoint T 0]
    have hcol' : (cycleTriangle (cycleTriangle T)).points 1 ∈
        line[ℝ, firstYffPoint (cycleTriangle (cycleTriangle T)),
          secondYffPoint (cycleTriangle (cycleTriangle T))] := by
      rwa [cycleTriangle_points_one, cycleTriangle_points_two,
        cycleTriangle_firstYffPoint, cycleTriangle_firstYffPoint,
        cycleTriangle_secondYffPoint, cycleTriangle_secondYffPoint]
    obtain ⟨hu, _, _, hM, hL⟩ :=
      firstYffPoint_secondYffPoint_vertexB_collinear (cycleTriangle (cycleTriangle T)) hcol'
    rw [cycleTriangle_sideB, cycleTriangle_sideC, cycleTriangle_yffParam,
      cycleTriangle_yffParam] at hu
    have hp0 : (cycleTriangle (cycleTriangle T)).points 0 = T.points 2 := by
      rw [cycleTriangle_points_zero, cycleTriangle_points_one]
    have hp1 : (cycleTriangle (cycleTriangle T)).points 1 = T.points 0 := by
      rw [cycleTriangle_points_one, cycleTriangle_points_two]
    have hp2 : (cycleTriangle (cycleTriangle T)).points 2 = T.points 1 := by
      rw [cycleTriangle_points_two, cycleTriangle_points_zero]
    rw [hp2, hp0, cycleTriangle_firstYffPoint, cycleTriangle_firstYffPoint,
      cycleTriangle_secondYffPoint, cycleTriangle_secondYffPoint] at hM
    rw [hp1, hp2, hp0, cycleTriangle_firstYffPoint, cycleTriangle_firstYffPoint,
      cycleTriangle_secondYffPoint, cycleTriangle_secondYffPoint] at hL
    rw [oppSide_zero, oppMidpoint_zero]
    exact ⟨hu, hM, hL⟩
  · change T.points 1 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] at hcol
    change yffParam T = oppSide T 1 / 2 ∧
      oppMidpoint T 1 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] ∧
      line[ℝ, firstYffPoint T, secondYffPoint T] = line[ℝ, T.points 1, oppMidpoint T 1]
    obtain ⟨hu, _, _, hM, hL⟩ := firstYffPoint_secondYffPoint_vertexB_collinear T hcol
    rw [oppSide_one, oppMidpoint_one]
    exact ⟨hu, hM, hL⟩
  · change T.points 2 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] at hcol
    change yffParam T = oppSide T 2 / 2 ∧
      oppMidpoint T 2 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] ∧
      line[ℝ, firstYffPoint T, secondYffPoint T] = line[ℝ, T.points 2, oppMidpoint T 2]
    have hcol' : (cycleTriangle T).points 1 ∈
        line[ℝ, firstYffPoint (cycleTriangle T), secondYffPoint (cycleTriangle T)] := by
      rwa [cycleTriangle_points_one, cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint]
    obtain ⟨hu, _, _, hM, hL⟩ :=
      firstYffPoint_secondYffPoint_vertexB_collinear (cycleTriangle T) hcol'
    rw [cycleTriangle_sideB, cycleTriangle_yffParam] at hu
    rw [cycleTriangle_points_two, cycleTriangle_points_zero,
      cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint] at hM
    rw [cycleTriangle_points_one, cycleTriangle_points_two, cycleTriangle_points_zero,
      cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint] at hL
    rw [oppSide_two, oppMidpoint_two]
    exact ⟨hu, hM, hL⟩
  · exfalso; omega

/-- Theorem 5.2 at vertex $B$: if $B Y_1$ is a median (passing through
the midpoint $M_B$ of $CA$), then $u = b / 2$, $Y_1$ lies on the open segment $B M_B$, and $Y_1$
divides the median $B M_B$ in the ratio $2b : 2a - b$. -/
theorem firstYffPoint_median_ratio (T : Affine.Triangle ℝ P)
    (hmed : midpoint ℝ (T.points 2) (T.points 0) ∈ line[ℝ, T.points 1, firstYffPoint T]) :
    yffParam T = sideB T / 2 ∧
      firstYffPoint T ∈
        AffineMap.lineMap (T.points 1) (midpoint ℝ (T.points 2) (T.points 0)) ''
          Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points 1) (firstYffPoint T) /
        dist (firstYffPoint T) (midpoint ℝ (T.points 2) (T.points 0)) =
      2 * sideB T / (2 * sideA T - sideB T) := by
  have hind := triangle_affineIndependent T
  have hu := yffParam_pos T; have hs1 := (firstYffWeightSum_pos T).ne'
  have hBneY := vertexB_ne_baryPoint T (pow_ne_zero 2 hu.ne') hs1
  rw [midpoint_CA_eq_baryPoint, firstYffPoint_def,
    vertexB_mem_line_baryPoint_iff hind hs1 (by norm_num) hBneY, baryDet3_apply] at hmed
  have hfac : yffParam T * (sideB T - 2 * yffParam T) = 0 := by convert hmed using 1; ring
  have hub : yffParam T = sideB T / 2 := by linarith [(mul_eq_zero.mp hfac).resolve_left hu.ne']
  have hb := sideB_pos T
  have h2ab : 0 < 2 * sideA T - sideB T := by have := yffParam_lt_sideA T; linarith
  have hratio := median_B_mem_and_ratio_of_baryPoint T (Y := firstYffPoint T) hb h2ab (by
    rw [firstYffPoint_def, hub, ← baryPoint_smul (T.points 0) (T.points 1) (T.points 2)
      (div_ne_zero hb.ne' (by norm_num : (4 : ℝ) ≠ 0)) (sideB T) (2 * sideA T - sideB T) (sideB T)]
    congr 1 <;> ring)
  exact ⟨hub, hratio.1, hratio.2⟩

/-- Theorem 5.2, general vertex version: if the cevian from vertex
`T.points i` through $Y_1$ is a median, then `yffParam T = oppSide T i / 2`, $Y_1$ lies strictly
between `T.points i` and `oppMidpoint T i`, and $Y_1$ divides the median in the ratio
`2 * oppSide T i : 2 * prevSide T i - oppSide T i`. -/
theorem firstYffPoint_median_ratio_vertex (T : Affine.Triangle ℝ P) (i : Fin 3)
    (hmed : oppMidpoint T i ∈ line[ℝ, T.points i, firstYffPoint T]) :
    yffParam T = oppSide T i / 2 ∧
      firstYffPoint T ∈
        AffineMap.lineMap (T.points i) (oppMidpoint T i) '' Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points i) (firstYffPoint T) / dist (firstYffPoint T) (oppMidpoint T i) =
        2 * oppSide T i / (2 * prevSide T i - oppSide T i) := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change oppMidpoint T 0 ∈ line[ℝ, T.points 0, firstYffPoint T] at hmed
    change yffParam T = oppSide T 0 / 2 ∧
      firstYffPoint T ∈ AffineMap.lineMap (T.points 0) (oppMidpoint T 0) '' Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points 0) (firstYffPoint T) / dist (firstYffPoint T) (oppMidpoint T 0) =
        2 * oppSide T 0 / (2 * prevSide T 0 - oppSide T 0)
    rw [oppMidpoint_zero] at hmed
    rw [oppSide_zero, oppMidpoint_zero, prevSide_zero]
    have hmed' : midpoint ℝ ((cycleTriangle (cycleTriangle T)).points 2)
        ((cycleTriangle (cycleTriangle T)).points 0) ∈
        line[ℝ, (cycleTriangle (cycleTriangle T)).points 1,
          firstYffPoint (cycleTriangle (cycleTriangle T))] := by
      rwa [cycleTriangle_points_two, cycleTriangle_points_zero, cycleTriangle_points_zero,
        cycleTriangle_points_one, cycleTriangle_points_one, cycleTriangle_points_two,
        cycleTriangle_firstYffPoint, cycleTriangle_firstYffPoint]
    have hres := firstYffPoint_median_ratio (cycleTriangle (cycleTriangle T)) hmed'
    rw [cycleTriangle_sideB, cycleTriangle_sideC, cycleTriangle_yffParam,
      cycleTriangle_yffParam, cycleTriangle_sideA, cycleTriangle_sideB] at hres
    rwa [cycleTriangle_points_two, cycleTriangle_points_zero, cycleTriangle_points_zero,
      cycleTriangle_points_one, cycleTriangle_points_one, cycleTriangle_points_two,
      cycleTriangle_firstYffPoint, cycleTriangle_firstYffPoint] at hres
  · change oppMidpoint T 1 ∈ line[ℝ, T.points 1, firstYffPoint T] at hmed
    change yffParam T = oppSide T 1 / 2 ∧
      firstYffPoint T ∈ AffineMap.lineMap (T.points 1) (oppMidpoint T 1) '' Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points 1) (firstYffPoint T) / dist (firstYffPoint T) (oppMidpoint T 1) =
        2 * oppSide T 1 / (2 * prevSide T 1 - oppSide T 1)
    rw [oppMidpoint_one] at hmed
    rw [oppSide_one, oppMidpoint_one, prevSide_one]
    exact firstYffPoint_median_ratio T hmed
  · change oppMidpoint T 2 ∈ line[ℝ, T.points 2, firstYffPoint T] at hmed
    change yffParam T = oppSide T 2 / 2 ∧
      firstYffPoint T ∈ AffineMap.lineMap (T.points 2) (oppMidpoint T 2) '' Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points 2) (firstYffPoint T) / dist (firstYffPoint T) (oppMidpoint T 2) =
        2 * oppSide T 2 / (2 * prevSide T 2 - oppSide T 2)
    rw [oppMidpoint_two] at hmed
    rw [oppSide_two, oppMidpoint_two, prevSide_two]
    have hmed' : midpoint ℝ ((cycleTriangle T).points 2) ((cycleTriangle T).points 0) ∈
        line[ℝ, (cycleTriangle T).points 1, firstYffPoint (cycleTriangle T)] := by
      rwa [cycleTriangle_points_two, cycleTriangle_points_zero, cycleTriangle_points_one,
        cycleTriangle_firstYffPoint]
    have hres := firstYffPoint_median_ratio (cycleTriangle T) hmed'
    rw [cycleTriangle_sideB, cycleTriangle_sideA, cycleTriangle_yffParam] at hres
    rwa [cycleTriangle_points_two, cycleTriangle_points_zero, cycleTriangle_points_one,
      cycleTriangle_firstYffPoint] at hres
  · exfalso; omega

/-- Corollary 5.3: if $Y_1$ is the midpoint of median $B M_B$, then $2a = 3b$ and $4c = 3b$, so
$\triangle ABC$ is similar to a $3\text{--}4\text{--}6$ triangle. -/
theorem firstYffPoint_eq_midpoint_median_sides (T : Affine.Triangle ℝ P)
    (hmid : firstYffPoint T =
      midpoint ℝ (T.points 1) (midpoint ℝ (T.points 2) (T.points 0))) :
    2 * sideA T = 3 * sideB T ∧ 4 * sideC T = 3 * sideB T ∧
      ∃ k : ℝ, 0 < k ∧ ({sideA T, sideB T, sideC T} : Set ℝ) = {3 * k, 4 * k, 6 * k} := by
  set M := midpoint ℝ (T.points 2) (T.points 0)
  have hmed : M ∈ line[ℝ, T.points 1, firstYffPoint T] := by
    have hm : firstYffPoint T ∈ line[ℝ, T.points 1, M] := by
      rw [hmid, ← vsub_vadd (midpoint ℝ (T.points 1) M) (T.points 1), midpoint_vsub_left]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
          (right_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _)))
        (left_mem_affineSpan_pair ℝ _ _)
    have hBneY : T.points 1 ≠ firstYffPoint T := fun heq ↦ by
      apply vertexB_ne_midpoint_CA T; have hv := congrArg (· -ᵥ T.points 1) (heq.trans hmid)
      simp only [vsub_self, midpoint_vsub_left] at hv
      exact (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp hv.symm).resolve_left (by norm_num))).symm
    rw [← line_eq_of_mem_of_ne hBneY (left_mem_affineSpan_pair _ _ _) hm]
    exact right_mem_affineSpan_pair _ _ _
  obtain ⟨hub, _, hrat⟩ := firstYffPoint_median_ratio T hmed
  have hd_eq : dist (T.points 1) (firstYffPoint T) = dist (firstYffPoint T) M := by
    rw [hmid, dist_left_midpoint, dist_midpoint_right]
  have hd_ne : dist (firstYffPoint T) M ≠ 0 := by
    have hne := dist_ne_zero.mpr (vertexB_ne_midpoint_CA T); rw [hmid, dist_midpoint_right]
    exact mul_ne_zero (by norm_num) hne
  have h2ab : 0 < 2 * sideA T - sideB T := by have := yffParam_lt_sideA T; linarith
  rw [hd_eq, div_self hd_ne] at hrat
  have h3b2a : 2 * sideA T = 3 * sideB T := by
    have := (div_eq_iff h2ab.ne').mp hrat.symm; linarith
  have hcub := yffParam_cubed T; rw [hub] at hcub
  have hmul : sideB T ^ 2 * (4 * sideC T - 3 * sideB T) = 0 := by
    linear_combination -8 * hcub - (sideB T * (2 * sideC T - sideB T)) * h3b2a
  have h4c3b : 4 * sideC T = 3 * sideB T := by
    linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (sideB_pos T).ne')]
  refine ⟨h3b2a, h4c3b, sideB T / 4, div_pos (sideB_pos T) (by norm_num), ?_⟩
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor <;> rintro (rfl | rfl | rfl) <;> first
    | exact Or.inl (by linarith)
    | exact Or.inr (Or.inl (by linarith))
    | exact Or.inr (Or.inr (by linarith))

/-- Corollary 5.3, general vertex version: if $Y_1$ is the midpoint of any median of $\triangle
ABC$, then $\triangle ABC$ is similar to a $3\text{--}4\text{--}6$ triangle. -/
theorem firstYffPoint_eq_midpoint_median_similar_346 (T : Affine.Triangle ℝ P) (i : Fin 3)
    (hmid : firstYffPoint T = midpoint ℝ (T.points i) (oppMidpoint T i)) :
    ∃ k : ℝ, 0 < k ∧ ({sideA T, sideB T, sideC T} : Set ℝ) = {3 * k, 4 * k, 6 * k} := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change firstYffPoint T = midpoint ℝ (T.points 0) (oppMidpoint T 0) at hmid
    rw [oppMidpoint_zero] at hmid
    have hmid' : firstYffPoint (cycleTriangle (cycleTriangle T)) =
        midpoint ℝ ((cycleTriangle (cycleTriangle T)).points 1)
          (midpoint ℝ ((cycleTriangle (cycleTriangle T)).points 2)
            ((cycleTriangle (cycleTriangle T)).points 0)) := by
      rwa [cycleTriangle_points_one, cycleTriangle_points_two,
        cycleTriangle_points_two, cycleTriangle_points_zero,
        cycleTriangle_points_zero, cycleTriangle_points_one,
        cycleTriangle_firstYffPoint, cycleTriangle_firstYffPoint]
    obtain ⟨_, _, k, hk, hset⟩ :=
      firstYffPoint_eq_midpoint_median_sides (cycleTriangle (cycleTriangle T)) hmid'
    refine ⟨k, hk, ?_⟩
    rw [cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC,
      cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC] at hset
    rw [← hset]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · change firstYffPoint T = midpoint ℝ (T.points 1) (oppMidpoint T 1) at hmid
    rw [oppMidpoint_one] at hmid
    exact (firstYffPoint_eq_midpoint_median_sides T hmid).2.2
  · change firstYffPoint T = midpoint ℝ (T.points 2) (oppMidpoint T 2) at hmid
    rw [oppMidpoint_two] at hmid
    have hmid' : firstYffPoint (cycleTriangle T) =
        midpoint ℝ ((cycleTriangle T).points 1)
          (midpoint ℝ ((cycleTriangle T).points 2) ((cycleTriangle T).points 0)) := by
      rwa [cycleTriangle_points_one, cycleTriangle_points_two, cycleTriangle_points_zero,
        cycleTriangle_firstYffPoint]
    obtain ⟨_, _, k, hk, hset⟩ := firstYffPoint_eq_midpoint_median_sides (cycleTriangle T) hmid'
    refine ⟨k, hk, ?_⟩
    rw [cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC] at hset
    rw [← hset]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · exfalso; omega

/-- Theorem 5.4 at vertex $B$: if $B Y_2$ is a median (passing through the midpoint $M_B$ of
$CA$), then $u = b / 2$, $Y_2$ lies on the open segment $B M_B$, and $Y_2$ divides the median
$B M_B$ in the ratio $2(2a - b) : b$. -/
theorem secondYffPoint_median_ratio (T : Affine.Triangle ℝ P)
    (hmed : midpoint ℝ (T.points 2) (T.points 0) ∈ line[ℝ, T.points 1, secondYffPoint T]) :
    yffParam T = sideB T / 2 ∧
      secondYffPoint T ∈
        AffineMap.lineMap (T.points 1) (midpoint ℝ (T.points 2) (T.points 0)) ''
          Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points 1) (secondYffPoint T) /
        dist (secondYffPoint T) (midpoint ℝ (T.points 2) (T.points 0)) =
      2 * (2 * sideA T - sideB T) / sideB T := by
  have hind := triangle_affineIndependent T
  have hau := sideA_sub_yffParam_pos T; have hbu := sideB_sub_yffParam_pos T
  have hs2 := (secondYffWeightSum_pos T).ne'
  have hBneY := vertexB_ne_baryPoint T (mul_ne_zero hau.ne' hbu.ne') hs2
  rw [midpoint_CA_eq_baryPoint, secondYffPoint_def,
    vertexB_mem_line_baryPoint_iff hind hs2 (by norm_num) hBneY, baryDet3_apply] at hmed
  have hfac : (sideA T - yffParam T) * (2 * yffParam T - sideB T) = 0 := by
    convert hmed using 1; ring
  have hub : yffParam T = sideB T / 2 := by linarith [(mul_eq_zero.mp hfac).resolve_left hau.ne']
  have hb := sideB_pos T
  have h2ab : 0 < 2 * sideA T - sideB T := by have := yffParam_lt_sideA T; linarith
  have hratio := median_B_mem_and_ratio_of_baryPoint T (Y := secondYffPoint T) h2ab hb (by
    rw [secondYffPoint_def, hub, ← baryPoint_smul (T.points 0) (T.points 1) (T.points 2)
      (div_ne_zero hb.ne' (by norm_num : (4 : ℝ) ≠ 0))
      (2 * sideA T - sideB T) (sideB T) (2 * sideA T - sideB T)]
    congr 1 <;> ring)
  exact ⟨hub, hratio.1, hratio.2⟩

/-- Theorem 5.4, general vertex version: if the cevian from vertex `T.points i` through $Y_2$ is
a median, then `yffParam T = oppSide T i / 2`, $Y_2$ lies strictly between `T.points i` and
`oppMidpoint T i`, and $Y_2$ divides the median in the ratio
`2 * (2 * prevSide T i - oppSide T i) : oppSide T i`. -/
theorem secondYffPoint_median_ratio_vertex (T : Affine.Triangle ℝ P) (i : Fin 3)
    (hmed : oppMidpoint T i ∈ line[ℝ, T.points i, secondYffPoint T]) :
    yffParam T = oppSide T i / 2 ∧
      secondYffPoint T ∈
        AffineMap.lineMap (T.points i) (oppMidpoint T i) '' Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points i) (secondYffPoint T) / dist (secondYffPoint T) (oppMidpoint T i) =
        2 * (2 * prevSide T i - oppSide T i) / oppSide T i := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change oppMidpoint T 0 ∈ line[ℝ, T.points 0, secondYffPoint T] at hmed
    change yffParam T = oppSide T 0 / 2 ∧
      secondYffPoint T ∈ AffineMap.lineMap (T.points 0) (oppMidpoint T 0) '' Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points 0) (secondYffPoint T) / dist (secondYffPoint T) (oppMidpoint T 0) =
        2 * (2 * prevSide T 0 - oppSide T 0) / oppSide T 0
    rw [oppMidpoint_zero] at hmed
    rw [oppSide_zero, oppMidpoint_zero, prevSide_zero]
    have hmed' : midpoint ℝ ((cycleTriangle (cycleTriangle T)).points 2)
        ((cycleTriangle (cycleTriangle T)).points 0) ∈
        line[ℝ, (cycleTriangle (cycleTriangle T)).points 1,
          secondYffPoint (cycleTriangle (cycleTriangle T))] := by
      rwa [cycleTriangle_points_two, cycleTriangle_points_zero, cycleTriangle_points_zero,
        cycleTriangle_points_one, cycleTriangle_points_one, cycleTriangle_points_two,
        cycleTriangle_secondYffPoint, cycleTriangle_secondYffPoint]
    have hres := secondYffPoint_median_ratio (cycleTriangle (cycleTriangle T)) hmed'
    rw [cycleTriangle_sideB, cycleTriangle_sideC, cycleTriangle_yffParam,
      cycleTriangle_yffParam, cycleTriangle_sideA, cycleTriangle_sideB] at hres
    rwa [cycleTriangle_points_two, cycleTriangle_points_zero, cycleTriangle_points_zero,
      cycleTriangle_points_one, cycleTriangle_points_one, cycleTriangle_points_two,
      cycleTriangle_secondYffPoint, cycleTriangle_secondYffPoint] at hres
  · change oppMidpoint T 1 ∈ line[ℝ, T.points 1, secondYffPoint T] at hmed
    change yffParam T = oppSide T 1 / 2 ∧
      secondYffPoint T ∈ AffineMap.lineMap (T.points 1) (oppMidpoint T 1) '' Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points 1) (secondYffPoint T) / dist (secondYffPoint T) (oppMidpoint T 1) =
        2 * (2 * prevSide T 1 - oppSide T 1) / oppSide T 1
    rw [oppMidpoint_one] at hmed
    rw [oppSide_one, oppMidpoint_one, prevSide_one]
    exact secondYffPoint_median_ratio T hmed
  · change oppMidpoint T 2 ∈ line[ℝ, T.points 2, secondYffPoint T] at hmed
    change yffParam T = oppSide T 2 / 2 ∧
      secondYffPoint T ∈ AffineMap.lineMap (T.points 2) (oppMidpoint T 2) '' Set.Ioo (0 : ℝ) 1 ∧
      dist (T.points 2) (secondYffPoint T) / dist (secondYffPoint T) (oppMidpoint T 2) =
        2 * (2 * prevSide T 2 - oppSide T 2) / oppSide T 2
    rw [oppMidpoint_two] at hmed
    rw [oppSide_two, oppMidpoint_two, prevSide_two]
    have hmed' : midpoint ℝ ((cycleTriangle T).points 2) ((cycleTriangle T).points 0) ∈
        line[ℝ, (cycleTriangle T).points 1, secondYffPoint (cycleTriangle T)] := by
      rwa [cycleTriangle_points_two, cycleTriangle_points_zero, cycleTriangle_points_one,
        cycleTriangle_secondYffPoint]
    have hres := secondYffPoint_median_ratio (cycleTriangle T) hmed'
    rw [cycleTriangle_sideB, cycleTriangle_sideA, cycleTriangle_yffParam] at hres
    rwa [cycleTriangle_points_two, cycleTriangle_points_zero, cycleTriangle_points_one,
      cycleTriangle_secondYffPoint] at hres
  · exfalso; omega

private theorem yffParam_eq_half_sideB_iff_harmonic (T : Affine.Triangle ℝ P) :
    yffParam T = sideB T / 2 ↔ 2 / sideB T = 1 / sideA T + 1 / sideC T := by
  have ha := (sideA_pos T).ne'; have hb := (sideB_pos T).ne'; have hc := (sideC_pos T).ne'
  refine ⟨fun hub ↦ ?_, fun hharm ↦ ?_⟩
  · have hcub := yffParam_cubed T; rw [hub] at hcub
    have hmul : -2 * sideB T * (sideA T * sideB T + sideB T * sideC T - 2 * sideA T * sideC T) =
        0 := by linear_combination -8 * hcub
    have h0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hb)
    field_simp [ha, hb, hc]; linarith
  · have h0 : sideA T * sideB T + sideB T * sideC T - 2 * sideA T * sideC T = 0 := by
      field_simp [ha, hb, hc] at hharm; linarith
    refine (yffParam_eq_of_cubed_eq T ?_).symm; linear_combination (1 / 4 : ℝ) * sideB T * h0

/-- Homogeneous barycentric form of Theorem 5.5: the second coordinate of
`yffLineTriple T` vanishes if and only if $b$ is the harmonic mean of $a$ and $c$. -/
theorem yffLineTriple_snd_fst_eq_zero_iff (T : Affine.Triangle ℝ P) :
    (yffLineTriple T).2.1 = 0 ↔ 2 / sideB T = 1 / sideA T + 1 / sideC T := by
  have hb := (sideB_pos T).ne'
  have hau := (sideA_sub_yffParam_pos T).ne'; have hcu := (sideC_sub_yffParam_pos T).ne'
  rw [yffLineTriple_def, ← yffParam_eq_half_sideB_iff_harmonic]
  refine ⟨fun h0 ↦ ?_, fun hub ↦ by rw [hub]; ring⟩
  have h1 := ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hau)).resolve_right hcu)
  linarith [(mul_eq_zero.mp h1).resolve_left hb]

/-- Theorem 5.5 at vertex $B$: when $Y_1 \ne Y_2$, side $b$ is the
harmonic mean of $a$ and $c$ if and only if the line $Y_1 Y_2$ passes through vertex $B$. -/
theorem harmonic_sideB_iff_vertexB_mem_yffLine (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    2 / sideB T = 1 / sideA T + 1 / sideC T ↔
      T.points 1 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] := by
  rw [← yffParam_eq_half_sideB_iff_harmonic]
  have hind := triangle_affineIndependent T
  have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
  have hs1 := (firstYffWeightSum_pos T).ne'; have hs2 := (secondYffWeightSum_pos T).ne'
  rw [firstYffPoint_def, secondYffPoint_def] at hY ⊢
  have hiff := mem_line_baryPoint_iff_baryDet3_eq_zero hind hs1 hs2
    (by norm_num : (0 : ℝ) + 1 + 0 ≠ 0) hY
  rw [baryPoint_zero_one_zero] at hiff; rw [hiff]
  rw [show baryDet3 (yffParam T ^ 2) ((sideA T - yffParam T) * (sideB T - yffParam T))
      (yffParam T * (sideB T - yffParam T)) ((sideA T - yffParam T) * (sideB T - yffParam T))
      (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T)) 0 1 0 =
      yffParam T * sideB T * (sideA T - yffParam T) * (sideB T - 2 * yffParam T) by
    rw [baryDet3_apply]; ring]
  exact ⟨fun hub ↦ by rw [hub]; ring, fun h0 ↦ by
    have h1 := (mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (mul_ne_zero hu.ne' (sideB_pos T).ne') hau.ne')
    linarith⟩

/-- Theorem 5.5: when $Y_1 \ne Y_2$, a triangle is harmonic if and only
if the line $Y_1 Y_2$ passes through one of its vertices. -/
theorem harmonic_iff_exists_vertex_mem_yffLine (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    IsHarmonicTriangle T ↔
      ∃ i : Fin 3, T.points i ∈ line[ℝ, firstYffPoint T, secondYffPoint T] := by
  have hY1 : firstYffPoint (cycleTriangle T) ≠ secondYffPoint (cycleTriangle T) := by
    rwa [cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint]
  have hY2 : firstYffPoint (cycleTriangle (cycleTriangle T)) ≠
      secondYffPoint (cycleTriangle (cycleTriangle T)) := by
    rwa [cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint]
  have hA := harmonic_sideB_iff_vertexB_mem_yffLine (cycleTriangle (cycleTriangle T)) hY2
  rw [cycleTriangle_sideB, cycleTriangle_sideC, cycleTriangle_sideA,
    cycleTriangle_sideC, cycleTriangle_sideA, cycleTriangle_sideB,
    cycleTriangle_points_one, cycleTriangle_points_two,
    cycleTriangle_firstYffPoint, cycleTriangle_firstYffPoint,
    cycleTriangle_secondYffPoint, cycleTriangle_secondYffPoint,
    add_comm (1 / sideC T) (1 / sideB T)] at hA
  have hB := harmonic_sideB_iff_vertexB_mem_yffLine T hY
  rw [add_comm (1 / sideA T) (1 / sideC T)] at hB
  have hC := harmonic_sideB_iff_vertexB_mem_yffLine (cycleTriangle T) hY1
  rw [cycleTriangle_sideB, cycleTriangle_sideC, cycleTriangle_sideA,
    cycleTriangle_points_one, cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint,
    add_comm (1 / sideB T) (1 / sideA T)] at hC
  have hex :
      (∃ i : Fin 3, T.points i ∈ line[ℝ, firstYffPoint T, secondYffPoint T]) ↔
        T.points 0 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] ∨
        T.points 1 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] ∨
        T.points 2 ∈ line[ℝ, firstYffPoint T, secondYffPoint T] := by
    constructor
    · rintro ⟨i, hi⟩
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
      · exfalso; omega
    · rintro (h | h | h)
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  rw [isHarmonicTriangle_iff, hex]
  exact or_congr hA (or_congr hB hC)

/-- Theorem 5.6: a triangle is harmonic if and only if the line $Y_1 Y_2$
passes through the centroid $X_2$. -/
theorem harmonic_iff_centroidCenter_mem_yffLine (T : Affine.Triangle ℝ P) :
    IsHarmonicTriangle T ↔ centroidCenter T ∈ line[ℝ, firstYffPoint T, secondYffPoint T] := by
  rw [isHarmonicTriangle_iff]
  have hharmA : 2 / sideA T = 1 / sideB T + 1 / sideC T ↔ yffParam T = sideA T / 2 := by
    have h := (yffParam_eq_half_sideB_iff_harmonic (cycleTriangle (cycleTriangle T))).symm
    simpa only [cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC,
      cycleTriangle_yffParam, add_comm (1 / sideC T) (1 / sideB T)] using h
  have hharmB : 2 / sideB T = 1 / sideC T + 1 / sideA T ↔ yffParam T = sideB T / 2 := by
    rw [add_comm (1 / sideC T) (1 / sideA T)]; exact (yffParam_eq_half_sideB_iff_harmonic T).symm
  have hharmC : 2 / sideC T = 1 / sideA T + 1 / sideB T ↔ yffParam T = sideC T / 2 := by
    have h := (yffParam_eq_half_sideB_iff_harmonic (cycleTriangle T)).symm
    rw [cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC,
      cycleTriangle_yffParam, add_comm (1 / sideB T) (1 / sideA T)] at h; exact h
  have hharmC_alg : yffParam T = sideC T / 2 ↔
      sideB T * yffParam T - sideA T * sideB T + sideA T * yffParam T = 0 := by
    have ha := sideA_pos T; have hb := sideB_pos T; have hc := sideC_pos T
    have hab : sideA T + sideB T ≠ 0 := by positivity
    have hcub := yffParam_cubed T
    set a := sideA T; set b := sideB T; set c := sideC T; set u := yffParam T
    refine ⟨fun hu2 ↦ ?_, fun h ↦ ?_⟩
    · have h0 : 2 * c * (2 * a * b - 2 * (a + b) * u) = 0 := by
        linear_combination -8 * hcub +
          (8 * u ^ 2 - 4 * (a + b) * u + 2 * (2 * a * b + (a + b) * c) - 2 * c * (a + b)) *
            (by linarith : 2 * u - c = 0)
      linarith [(mul_eq_zero.mp h0).resolve_left (by positivity)]
    · have hh : (a + b) * u - a * b = 0 := by linear_combination h
      have h0 : -a ^ 2 * b ^ 2 * (a + b) * (2 * u - c) = 0 := by
        linear_combination -(a + b) ^ 3 * hcub +
          (6 * a ^ 2 * b ^ 2 + 3 * a * b * ((a + b) * u - a * b) +
            ((a + b) * u - a * b) ^ 2 - 4 * a ^ 2 * b ^ 2 +
            (a + b) * (a ^ 2 + b ^ 2 - ((a + b) * u - a * b)) * (c - u)) * hh
      have hpos : -a ^ 2 * b ^ 2 * (a + b) ≠ 0 := mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha.ne')) (pow_ne_zero 2 hb.ne')) hab
      linarith [(mul_eq_zero.mp h0).resolve_left hpos]
  by_cases hY : firstYffPoint T = secondYffPoint T
  · have hind := triangle_affineIndependent T
    have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
    have hbu := sideB_sub_yffParam_pos T
    have hs1 := (firstYffWeightSum_pos T).ne'; have hs2 := (secondYffWeightSum_pos T).ne'
    have hY' := hY
    rw [firstYffPoint_def, secondYffPoint_def, baryPoint_eq_baryPoint_iff hind hs1 hs2] at hY'
    rcases hY' with ⟨k, hk, hk1, hk2, hk3⟩
    have hk_sq : 1 = k ^ 2 :=
      mul_right_cancel₀ (pow_ne_zero 2 hu.ne') (by linear_combination hk1 + k * hk2)
    have hk_pos : 0 < k := by
      have hpos : 0 < k * ((sideA T - yffParam T) * (sideB T - yffParam T)) := by
        rw [← hk1]; exact pow_pos hu 2
      exact ((mul_pos_iff.mp hpos).resolve_right (fun h ↦ by linarith [mul_pos hau hbu])).1
    have hk_one : k = 1 := by nlinarith
    have hab : sideA T = sideB T := by
      have h3 : yffParam T * (sideB T - yffParam T) = yffParam T * (sideA T - yffParam T) := by
        rw [hk3, hk_one, one_mul]
      linarith [mul_left_cancel₀ hu.ne' h3]
    have ha2u : sideA T = 2 * yffParam T := by rw [hk_one, one_mul, hab] at hk1; nlinarith
    have hb2u : sideB T = 2 * yffParam T := by rw [← hab]; exact ha2u
    have hY_X2 : firstYffPoint T = centroidCenter T := by
      rw [firstYffPoint_def, centroidCenter_eq_baryPoint, hab, hb2u,
        ← baryPoint_smul (T.points 0) (T.points 1) (T.points 2) (pow_ne_zero 2 hu.ne') 1 1 1]
      congr 1 <;> ring
    exact ⟨fun _ ↦ hY_X2 ▸ left_mem_affineSpan_pair _ _ _,
      fun _ ↦ Or.inr (Or.inl (hharmB.mpr (by linarith)))⟩
  · have hind := triangle_affineIndependent T
    have hs1 := (firstYffWeightSum_pos T).ne'; have hs2 := (secondYffWeightSum_pos T).ne'
    rw [firstYffPoint_def, secondYffPoint_def] at hY
    rw [hharmA, hharmB, hharmC.trans hharmC_alg, firstYffPoint_def, secondYffPoint_def]
    rw [centroidCenter_eq_baryPoint,
      mem_line_baryPoint_iff_baryDet3_eq_zero hind hs1 hs2 (by norm_num) hY]
    rw [show baryDet3 (yffParam T ^ 2) ((sideA T - yffParam T) * (sideB T - yffParam T))
        (yffParam T * (sideB T - yffParam T)) ((sideA T - yffParam T) * (sideB T - yffParam T))
        (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T)) 1 1 1 =
        (sideA T - 2 * yffParam T) * (sideB T - 2 * yffParam T) *
        (sideB T * yffParam T - sideA T * sideB T + sideA T * yffParam T) by
      rw [baryDet3_apply]; ring]
    rw [mul_eq_zero, mul_eq_zero]
    exact ⟨by rintro (hA | hB | hC); · exact Or.inl (Or.inl (by linarith))
              · exact Or.inl (Or.inr (by linarith))
              · exact Or.inr hC,
      by rintro ((hA | hB) | hC); · exact Or.inl (by linarith)
         · exact Or.inr (Or.inl (by linarith))
         · exact Or.inr (Or.inr hC)⟩

private theorem harmonic_sideB_iff_midpoint_CA_mem_yffLine (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    2 / sideB T = 1 / sideC T + 1 / sideA T ↔
      midpoint ℝ (T.points 2) (T.points 0) ∈ line[ℝ, firstYffPoint T, secondYffPoint T] := by
  rw [add_comm (1 / sideC T) (1 / sideA T), ← yffParam_eq_half_sideB_iff_harmonic]
  have hind := triangle_affineIndependent T
  have hu := yffParam_pos T; have hau := sideA_sub_yffParam_pos T
  have hbu := sideB_sub_yffParam_pos T
  have hs1 := (firstYffWeightSum_pos T).ne'; have hs2 := (secondYffWeightSum_pos T).ne'
  rw [firstYffPoint_def, secondYffPoint_def] at hY ⊢
  rw [midpoint_CA_eq_baryPoint,
    mem_line_baryPoint_iff_baryDet3_eq_zero hind hs1 hs2 (by norm_num) hY]
  rw [show baryDet3 (yffParam T ^ 2) ((sideA T - yffParam T) * (sideB T - yffParam T))
      (yffParam T * (sideB T - yffParam T)) ((sideA T - yffParam T) * (sideB T - yffParam T))
      (yffParam T ^ 2) (yffParam T * (sideA T - yffParam T)) 1 0 1 =
      (2 * yffParam T - sideB T) *
      ((sideB T - yffParam T) * (sideA T - yffParam T) ^ 2 + yffParam T ^ 3) by
    rw [baryDet3_apply]; ring]
  have hpos : 0 < (sideB T - yffParam T) * (sideA T - yffParam T) ^ 2 + yffParam T ^ 3 := by
    positivity
  exact ⟨fun hub ↦ by rw [hub]; ring,
    fun h0 ↦ by linarith [(mul_eq_zero.mp h0).resolve_right hpos.ne']⟩

/-- Theorem 5.7: when $Y_1 \ne Y_2$, a triangle is harmonic if and only if the line $Y_1 Y_2$
bisects one of the sides of the triangle. -/
theorem harmonic_iff_midpoint_mem_yffLine (T : Affine.Triangle ℝ P)
    (hY : firstYffPoint T ≠ secondYffPoint T) :
    IsHarmonicTriangle T ↔
      (midpoint ℝ (T.points 1) (T.points 2) ∈ line[ℝ, firstYffPoint T, secondYffPoint T] ∨
        midpoint ℝ (T.points 2) (T.points 0) ∈ line[ℝ, firstYffPoint T, secondYffPoint T] ∨
        midpoint ℝ (T.points 0) (T.points 1) ∈ line[ℝ, firstYffPoint T, secondYffPoint T]) := by
  rw [isHarmonicTriangle_iff]
  have hY1 : firstYffPoint (cycleTriangle T) ≠ secondYffPoint (cycleTriangle T) := by
    rwa [cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint]
  have hY2 : firstYffPoint (cycleTriangle (cycleTriangle T)) ≠
      secondYffPoint (cycleTriangle (cycleTriangle T)) := by
    rwa [cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint]
  have h1 := harmonic_sideB_iff_midpoint_CA_mem_yffLine (cycleTriangle (cycleTriangle T)) hY2
  simp only [cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC,
    cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint] at h1
  have h2 := harmonic_sideB_iff_midpoint_CA_mem_yffLine T hY
  have h3 := harmonic_sideB_iff_midpoint_CA_mem_yffLine (cycleTriangle T) hY1
  simp only [cycleTriangle_sideA, cycleTriangle_sideB, cycleTriangle_sideC,
    cycleTriangle_firstYffPoint, cycleTriangle_secondYffPoint] at h3
  exact or_congr h1 (or_congr h2 h3)

end HarmonicTheorems

end Papers.arxiv_2601_17881
