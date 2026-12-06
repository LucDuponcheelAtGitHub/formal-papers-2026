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

public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_00917.ParallelogramCenter

/-!
# Möbius Involution Characterization of the Discrete Harmonic Center

Formalization of the second half of Section 6 of Marc Alexa's *"The Discrete Harmonic Center of a
Quadrilateral"* (`arXiv:2609.00917`), building on
`Papers.arxiv_2609_00917.ParallelogramCenter`:

* **Inversion closure and parallelogram characterization (Lemmas 4–5, Proposition 5)**:
  `invertedCorner`, closure `∑ k, τ_k * w_k(z) = 0`, equivalence between `σ • v = v` and
  `w k = 1 / (Q k - v)` forming a parallelogram, and proof that collinear `w k` force `v` and
  `Q k` onto a common circle (or line in the collinear case) with `Q` non-simple.
* **Vanishing discrete Hopf differential (Corollary 2, Theorem 1, Remarks 1–2)**: alternating spoke
  currents `τ_k = μ (-1)^k`, vanishing `hopfDiff Q f v = 0` and Fréchet criticality
  `fderiv_optEnergy_eq_zero_of_fixedPoint`, directional derivative `hasDerivAt_optEnergy_line`
  yielding global minimality when `v ∈ kernel Q`, degeneracy `cotWeightSum Q v = 0`, an explicit
  convex simple obtuse cyclic quadrilateral witness whose fixed points both lie outside `kernel Q`,
  and `PGL(2, ℂ)`/`PSL(2, ℂ)` covariance.

## Main declarations

* `Papers.arxiv_2609_00917.invertedCorner`, `Papers.arxiv_2609_00917.invertedPolygon`,
  `Papers.arxiv_2609_00917.spokeVec_ne_zero_of_triSignedArea_ne_zero`,
  `Papers.arxiv_2609_00917.sum_spokeCurrent_mul_invertedCorner`,
  `Papers.arxiv_2609_00917.involutionPGL_fixedPoint_iff_isParallelogram_invertedPolygon`,
  `Papers.arxiv_2609_00917.involutionGL_fixedPoint_iff_isParallelogram_invertedPolygon`,
  `Papers.arxiv_2609_00917.collinear_invertedPolygon_circle_or_line`,
  `Papers.arxiv_2609_00917.prop_degenerate`,
  `Papers.arxiv_2609_00917.not_collinear_invertedCorner_of_isSimple`.
* `Papers.arxiv_2609_00917.spokeCurrent_eq_alternating_of_fixedPoint`,
  `Papers.arxiv_2609_00917.hopfDiff_eq_zero_of_fixedPoint`,
  `Papers.arxiv_2609_00917.hasFDerivAt_optEnergy_zero_of_fixedPoint`,
  `Papers.arxiv_2609_00917.fderiv_optEnergy_eq_zero_of_fixedPoint`,
  `Papers.arxiv_2609_00917.hasDerivAt_optEnergy_line`,
  `Papers.arxiv_2609_00917.optEnergy_min_of_fixedPoint_mem_kernel`,
  `Papers.arxiv_2609_00917.cotWeightSum_eq_zero_of_degenerate`,
  `Papers.arxiv_2609_00917.obtuseCyclicQuad`,
  `Papers.arxiv_2609_00917.isStrictlyPosConvex_obtuseCyclicQuad`,
  `Papers.arxiv_2609_00917.isSimple_obtuseCyclicQuad`,
  `Papers.arxiv_2609_00917.exists_convex_isSimple_fixedPoints_notMem_kernel`,
  `Papers.arxiv_2609_00917.involutionPGL_smul`,
  `Papers.arxiv_2609_00917.involutionPGL_smul_fixedPoint_iff`,
  `Papers.arxiv_2609_00917.involutionPSL_smul`,
  `Papers.arxiv_2609_00917.involutionPSL_smul_fixedPoint_iff`.

## Source correspondence

* `rippa_insertion.tex` (Section 6, second half): `Lemma 4`
  (`sum_spokeCurrent_mul_invertedCorner`), `Lemma 5`
  (`involutionPGL_fixedPoint_iff_isParallelogram_invertedPolygon`), `Proposition 5`
  (`collinear_invertedPolygon_circle_or_line`, `prop_degenerate`), `Corollary 2`
  (`spokeCurrent_eq_alternating_of_fixedPoint`), Theorem 1 (`hopfDiff_eq_zero_of_fixedPoint`,
  `hasDerivAt_optEnergy_line`, `optEnergy_min_of_fixedPoint_mem_kernel`), Remarks 1–2
  (`cotWeightSum_eq_zero_of_degenerate`, `exists_convex_isSimple_fixedPoints_notMem_kernel`,
  `involutionPGL_smul`, `involutionPSL_smul`).

## Formalization Notes

None for Section 6. Note that in Proposition 5, since the source works
in $\hat{\mathbb{C}}$, a common generalized circle includes the collinear case (a line through
$\infty$); both `collinear_invertedPolygon_circle_or_line` and the non-collinear Euclidean-circle
specialization `prop_degenerate` are proved.
-/

public section

open Complex Matrix
open scoped EuclideanGeometry MatrixGroups OnePoint

namespace Papers.arxiv_2609_00917

private lemma im_conj_mul_self (z : ℂ) : (star z * z).im = 0 := by
  simp [Complex.mul_im]; ring

private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp] private lemma mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl
@[simp] private lemma mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl
@[simp] private lemma mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl
@[simp] private lemma mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

private lemma mat2_det (a b c d : ℂ) : (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; simp

/-! ### Inverted Corners, Closure, and Parallelogram Equivalence -/

/-- The `k`-th corner inverted at `z`: `w_k(z) = 1 / (Q k - z)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def invertedCorner (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) : ℂ :=
  1 / (Q k - z)

theorem invertedCorner_def (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    invertedCorner Q z k = 1 / (Q k - z) := rfl

/-- Polygon of corners inverted at `z`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def invertedPolygon (Q : Polygon ℂ 4) (z : ℂ) : Polygon ℂ 4 :=
  ⟨invertedCorner Q z⟩

@[simp]
theorem invertedPolygon_apply (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    invertedPolygon Q z k = invertedCorner Q z k := rfl

/-- If all four fan triangles at `z` have nonzero signed area, every spoke vector `Q k - z` is
nonzero. -/
theorem spokeVec_ne_zero_of_triSignedArea_ne_zero {Q : Polygon ℂ 4} {z : ℂ}
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (k : Fin 4) : spokeVec Q z k ≠ 0 := fun hs =>
  hA k (by rw [triSignedArea_def, hs, star_zero, zero_mul, Complex.zero_im, mul_zero])

/-- Whenever all fan triangle signed areas at `z` are nonzero, the spoke currents satisfy
`∑ k, τ_k * (1 / (Q k - z)) = 0`. -/
theorem sum_spokeCurrent_mul_invertedCorner {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) :
    ∑ k : Fin 4, (spokeCurrent Q z u f k : ℂ) * invertedCorner Q z k = 0 := by
  have htel : ∑ k : Fin 4, (triGrad Q z u f k - triGrad Q z u f (k - 1)) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((Equiv.subRight (1 : Fin 4)).sum_comp (triGrad Q z u f)).symm
  have hdiff : ∀ k : Fin 4, triGrad Q z u f k - triGrad Q z u f (k - 1) =
      Complex.I * ((spokeCurrent Q z u f k : ℂ) / star (spokeVec Q z k)) := fun k => by
    have hs : star (spokeVec Q z k) ≠ 0 :=
      star_ne_zero.mpr (spokeVec_ne_zero_of_triSignedArea_ne_zero hA k)
    have hmul := conj_spokeVec_mul_sub_triGrad u f (hA k) (hA (k - 1))
    calc triGrad Q z u f k - triGrad Q z u f (k - 1)
        = (star (spokeVec Q z k) * (triGrad Q z u f k - triGrad Q z u f (k - 1))) /
            star (spokeVec Q z k) := (mul_div_cancel_left₀ _ hs).symm
      _ = _ := by rw [hmul]; ring
  simp_rw [hdiff, ← Finset.mul_sum] at htel
  have hconj : star (∑ k : Fin 4, (spokeCurrent Q z u f k : ℂ) / star (spokeVec Q z k)) = 0 := by
    rw [(mul_eq_zero.mp htel).resolve_left Complex.I_ne_zero, star_zero]
  rw [star_sum] at hconj
  refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans hconj
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_star,
    invertedCorner_def, spokeVec_def, div_eq_mul_inv, one_div]

/-- Inversion `w ↦ 1 / (w - v)` sends the corners of `Q` to a parallelogram if and only if `v` is a
fixed point of `σ`. -/
theorem involutionPGL_fixedPoint_iff_isParallelogram_invertedPolygon {Q : Polygon ℂ 4}
    (hQ : Function.Injective Q) {v : ℂ} (hv : ∀ k : Fin 4, Q k ≠ v) :
    involutionPGL (polygonEmb hQ) • (v : OnePoint ℂ) = v ↔
      IsParallelogram (invertedPolygon Q v) := by
  have hinv_det : (mat2 0 1 1 (-v)).det ≠ 0 := by rw [mat2_det]; simp
  let ι : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero (mat2 0 1 1 (-v)) hinv_det
  have hι_coe : (ι : Matrix (Fin 2) (Fin 2) ℂ) = mat2 0 1 1 (-v) :=
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _
  have hι_v : ι • (v : OnePoint ℂ) = ∞ := by
    rw [OnePoint.smul_some_eq_infty_iff, hι_coe]; simp
  have hι_Q : ∀ k : Fin 4, ι • (Q k : OnePoint ℂ) = (invertedCorner Q v k : OnePoint ℂ) := by
    intro k
    have hden : Q k - v ≠ 0 := sub_ne_zero.mpr (hv k)
    rw [OnePoint.smul_some_eq_ite, ite_eq_right (by simpa [hι_coe, sub_eq_add_neg] using hden)]
    congr 1; simp [hι_coe, invertedCorner_def, sub_eq_add_neg]
  let ιP : PGL(2, ℂ) := ProjGenLinGroup.mk ι
  have hιP_v : ιP • (v : OnePoint ℂ) = ∞ := by simpa [ιP] using hι_v
  have hιP_Q : ∀ k : Fin 4, ιP • (Q k : OnePoint ℂ) = (invertedCorner Q v k : OnePoint ℂ) :=
    fun k => by simpa [ιP] using hι_Q k
  have hw_inj : Function.Injective (invertedCorner Q v) := fun i j hij => by
    have hsub : Q i - v = Q j - v := by simpa [invertedCorner_def] using congrArg Inv.inv hij
    exact hQ (sub_left_inj.mp hsub)
  constructor
  · intro hfix
    set σ' := ιP * involutionPGL (polygonEmb hQ) * ιP⁻¹
    have hσ'_inf : σ' • (∞ : OnePoint ℂ) = ∞ := by
      simp only [σ', mul_smul]; rw [← hιP_v, inv_smul_smul, hfix, hιP_v]
    have hσ'_w : ∀ k : Fin 4, σ' • (invertedCorner Q v k : OnePoint ℂ) =
        (invertedCorner Q v (k + 2) : OnePoint ℂ) := fun k => by
      simp only [σ', mul_smul]
      rw [← hιP_Q k, inv_smul_smul, ← polygonEmb_apply hQ k, involutionPGL_smul_apply,
        polygonEmb_apply, hιP_Q (k + 2)]
    obtain ⟨M, hM⟩ := Matrix.ProjGenLinGroup.mk_surjective σ'
    have hM10 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      rw [← OnePoint.smul_infty_eq_self_iff, ← OnePoint.pglMk_smul, hM]; exact hσ'_inf
    have hM11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := fun h0 => M.det_ne_zero (by
      rw [Matrix.det_fin_two, hM10, h0]; ring)
    set α := (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    set β := (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    have haff : ∀ x : ℂ, σ' • (x : OnePoint ℂ) = ((α * x + β : ℂ) : OnePoint ℂ) := fun x => by
      rw [← hM, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite,
        ite_eq_right (by simpa [hM10] using hM11)]
      congr 1; simp only [hM10, zero_mul, zero_add, α, β]; ring
    have heq0 := OnePoint.coe_eq_coe.mp ((haff _).symm.trans (hσ'_w 0))
    have heq2 := OnePoint.coe_eq_coe.mp ((haff _).symm.trans (hσ'_w 2))
    have heq1 := OnePoint.coe_eq_coe.mp ((haff _).symm.trans (hσ'_w 1))
    change α * invertedCorner Q v 0 + β = invertedCorner Q v 2 at heq0
    change α * invertedCorner Q v 2 + β = invertedCorner Q v 0 at heq2
    change α * invertedCorner Q v 1 + β = invertedCorner Q v 3 at heq1
    have hα : α = -1 := by
      have hdiff : (α + 1) * (invertedCorner Q v 0 - invertedCorner Q v 2) = 0 := by
        linear_combination heq0 - heq2
      linear_combination
        (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (hw_inj.ne (by decide)))
    rw [isParallelogram_def, invertedPolygon_apply, invertedPolygon_apply, invertedPolygon_apply,
      invertedPolygon_apply]
    have hα' : α + 1 = 0 := by linear_combination hα
    linear_combination -(heq0 - heq1) + (invertedCorner Q v 0 - invertedCorner Q v 1) * hα'
  · intro hP
    set P2 : ℂ := invertedCorner Q v 0 + invertedCorner Q v 2
    have hρ_det : (mat2 (-1) P2 0 1).det ≠ 0 := by rw [mat2_det]; simp
    let ρ : PGL(2, ℂ) := ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hρ_det)
    have hρ_inf : ρ • (∞ : OnePoint ℂ) = ∞ := by
      rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff]
      simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
    have hρ_coe : ∀ x : ℂ, ρ • (x : OnePoint ℂ) = ((P2 - x : ℂ) : OnePoint ℂ) := fun x => by
      rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite,
        ite_eq_right (by simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero])]
      congr 1; simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero]; ring
    have hP' : invertedCorner Q v 0 + invertedCorner Q v 2 =
        invertedCorner Q v 1 + invertedCorner Q v 3 := by simpa [isParallelogram_def] using hP
    have hconj : ιP⁻¹ * ρ * ιP = involutionPGL (polygonEmb hQ) := by
      refine involutionPGL_unique fun k => ?_
      rw [mul_smul, mul_smul, polygonEmb_apply, hιP_Q k, hρ_coe]
      have hsub : P2 - invertedCorner Q v k = invertedCorner Q v (k + 2) := by
        fin_cases k
        · change P2 - invertedCorner Q v 0 = invertedCorner Q v 2; simp only [P2]; ring
        · change P2 - invertedCorner Q v 1 = invertedCorner Q v 3; simp only [P2]
          linear_combination hP'
        · change P2 - invertedCorner Q v 2 = invertedCorner Q v 0; simp only [P2]; ring
        · change P2 - invertedCorner Q v 3 = invertedCorner Q v 1; simp only [P2]
          linear_combination hP'
      rw [hsub, ← hιP_Q (k + 2), inv_smul_smul, polygonEmb_apply]
    rw [← hconj, mul_smul, mul_smul, hιP_v, hρ_inf, ← hιP_v, inv_smul_smul]

theorem involutionGL_fixedPoint_iff_isParallelogram_invertedPolygon {Q : Polygon ℂ 4}
    (hQ : Function.Injective Q) {v : ℂ} (hv : ∀ k : Fin 4, Q k ≠ v) :
    involutionGL hQ • (v : OnePoint ℂ) = v ↔ IsParallelogram (invertedPolygon Q v) := by
  simpa [involutionPGL_eq_mk_involutionGL hQ, OnePoint.pglMk_smul] using
    involutionPGL_fixedPoint_iff_isParallelogram_invertedPolygon hQ hv

/-! ### Degeneracy of Collinear Inverted Corners -/

private lemma not_isSimple_of_collinear_of_injective {Q : Polygon ℂ 4}
    (hQ : Function.Injective Q) (hcol : Collinear ℝ (Set.range Q)) : ¬ Q.IsSimple ℝ := by
  intro hS
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 4))] at hcol
  obtain ⟨u, hu⟩ := hcol
  choose t ht using fun k : Fin 4 => hu (Q k) (Set.mem_range_self k)
  have ht_inj : Function.Injective t := fun i j hij => hQ (by rw [ht i, ht j, hij])
  have hu0 : u ≠ 0 := fun h =>
    hQ.ne (by decide : (0 : Fin 4) ≠ 1) (by rw [ht 0, ht 1, h, smul_zero, smul_zero])
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have hk_prev : k₀ - 1 ≠ k₀ := by fin_cases k₀ <;> decide
  have hk_succ : k₀ + 1 ≠ k₀ := by fin_cases k₀ <;> decide
  have hp_lt : t (k₀ - 1) < t k₀ :=
    lt_of_le_of_ne (hk₀ _ (Finset.mem_univ _)) (ht_inj.ne hk_prev)
  have hn_lt : t (k₀ + 1) < t k₀ :=
    lt_of_le_of_ne (hk₀ _ (Finset.mem_univ _)) (ht_inj.ne hk_succ)
  set m := max (t (k₀ - 1)) (t (k₀ + 1))
  have hm_lt : m < t k₀ := max_lt hp_lt hn_lt
  set x : ℂ := m • u +ᵥ Q 0
  have hx1 : x ∈ Q.edgeSet ℝ (k₀ - 1) := by
    rw [Polygon.edgeSet, finRotate_apply, show k₀ - 1 + 1 = k₀ by abel, affineSegment_eq_segment]
    set s := (m - t (k₀ - 1)) / (t k₀ - t (k₀ - 1))
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_pos.mpr hp_lt).le
    have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith) (sub_pos.mpr hp_lt).le
    refine ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, sub_add_cancel 1 s, ?_⟩
    rw [ht (k₀ - 1), ht k₀, vadd_eq_add, vadd_eq_add]
    simp only [x, vadd_eq_add, Complex.real_smul, s]; push_cast
    have hne : (t k₀ : ℂ) - (t (k₀ - 1) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hp_lt.ne'
    field_simp [hne]; ring
  have hx2 : x ∈ Q.edgeSet ℝ k₀ := by
    rw [Polygon.edgeSet, finRotate_apply, affineSegment_eq_segment]
    set s := (m - t k₀) / (t (k₀ + 1) - t k₀)
    have hs_eq : s = (t k₀ - m) / (t k₀ - t (k₀ + 1)) := by
      dsimp [s]; rw [← neg_div_neg_eq]; ring
    have hs0 : 0 ≤ s := by
      rw [hs_eq]
      exact div_nonneg (sub_nonneg.mpr hm_lt.le) (sub_pos.mpr hn_lt).le
    have hs1 : s ≤ 1 := by
      rw [hs_eq]
      exact div_le_one_of_le₀ (by linarith [le_max_right (t (k₀ - 1)) (t (k₀ + 1))])
        (sub_pos.mpr hn_lt).le
    refine ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, sub_add_cancel 1 s, ?_⟩
    rw [ht k₀, ht (k₀ + 1), vadd_eq_add, vadd_eq_add]
    simp only [x, vadd_eq_add, Complex.real_smul, s]; push_cast
    have hne : (t (k₀ + 1) : ℂ) - (t k₀ : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hn_lt.ne
    field_simp [hne]; ring
  have hx_eq : x = Q k₀ := by
    rcases hS.eq_vertex_of_mem_edgeSet hk_prev hx1 hx2 with ⟨_, h⟩ | ⟨hrot, _⟩
    · exact h
    · exfalso; rw [finRotate_apply] at hrot
      have : (k₀ - 1 : Fin 4) ≠ k₀ + 1 := by fin_cases k₀ <;> decide
      exact this hrot
  rw [ht k₀] at hx_eq
  simp only [x, vadd_eq_add] at hx_eq
  have hsub_u : (m - t k₀ : ℝ) • u = 0 := by
    rw [sub_smul, sub_eq_zero]; exact add_right_cancel hx_eq
  exact absurd (sub_eq_zero.mp ((smul_eq_zero.mp hsub_u).resolve_right hu0)) hm_lt.ne

private lemma segment_inter_segment_of_opposite_sides {a b c d : ℂ}
    (hab : (star (b - a) * (c - a)).im * (star (b - a) * (d - a)).im < 0)
    (hcd : (star (d - c) * (a - c)).im * (star (d - c) * (b - c)).im < 0) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  set u₁ := (star (b - a) * (c - a)).im; set u₂ := (star (b - a) * (d - a)).im
  set v₁ := (star (d - c) * (a - c)).im; set v₂ := (star (d - c) * (b - c)).im
  have hdu : u₁ - u₂ ≠ 0 := fun h0 => by
    rw [sub_eq_zero.mp h0, ← sq] at hab; linarith [sq_nonneg u₂]
  have hdv : v₁ - v₂ ≠ 0 := fun h0 => by
    rw [sub_eq_zero.mp h0, ← sq] at hcd; linarith [sq_nonneg v₂]
  set t := u₁ / (u₁ - u₂); set s := v₁ / (v₁ - v₂)
  have ht0 : 0 ≤ t := by
    rw [show t = u₁ * (u₁ - u₂) / (u₁ - u₂) ^ 2 by dsimp [t]; field_simp [hdu]]
    exact div_nonneg (by nlinarith [sq_nonneg u₁, hab]) (sq_nonneg _)
  have ht1 : t ≤ 1 := by
    rw [← sub_nonneg, show 1 - t = -u₂ * (u₁ - u₂) / (u₁ - u₂) ^ 2 by
      dsimp [t]; field_simp [hdu]; ring]
    exact div_nonneg (by nlinarith [sq_nonneg u₂, hab]) (sq_nonneg _)
  have hs0 : 0 ≤ s := by
    rw [show s = v₁ * (v₁ - v₂) / (v₁ - v₂) ^ 2 by dsimp [s]; field_simp [hdv]]
    exact div_nonneg (by nlinarith [sq_nonneg v₁, hcd]) (sq_nonneg _)
  have hs1 : s ≤ 1 := by
    rw [← sub_nonneg, show 1 - s = -v₂ * (v₁ - v₂) / (v₁ - v₂) ^ 2 by
      dsimp [s]; field_simp [hdv]; ring]
    exact div_nonneg (by nlinarith [sq_nonneg v₂, hcd]) (sq_nonneg _)
  set y := (1 - s) • a + s • b; set x := (1 - t) • c + t • d; set w := y - x
  have hxy : y = x := by
    have hw1 : (star (b - a) * w).im = 0 := by
      have hy_im : (star (b - a) * (y - a)).im = 0 := by
        have h1 : y - a = s • (b - a) := by simp only [y, Complex.real_smul]; push_cast; ring
        rw [h1, mul_comm (star (b - a)), Complex.real_smul, mul_assoc, mul_comm _ (star (b - a)),
          Complex.im_ofReal_mul, im_conj_mul_self, mul_zero]
      have hx_im : (star (b - a) * (x - a)).im = 0 := by
        have h1 : x - a = (1 - t) • (c - a) + t • (d - a) := by
          simp only [x, Complex.real_smul]; push_cast; ring
        rw [h1, mul_add, Complex.add_im]
        have hm : ∀ (r : ℝ) (q : ℂ), (star (b - a) * (r • q)).im = r * (star (b - a) * q).im :=
          fun r q => by simp [Complex.real_smul]; ring
        rw [hm, hm]; change (1 - t) * u₁ + t * u₂ = 0; simp only [t]; field_simp [hdu]; ring
      rw [show w = (y - a) - (x - a) by ring, mul_sub, Complex.sub_im, hy_im, hx_im, sub_zero]
    have hw2 : (star (d - c) * w).im = 0 := by
      have hx_im : (star (d - c) * (x - c)).im = 0 := by
        have h1 : x - c = t • (d - c) := by simp only [x, Complex.real_smul]; push_cast; ring
        rw [h1, Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul, im_conj_mul_self, mul_zero]
      have hy_im : (star (d - c) * (y - c)).im = 0 := by
        have h1 : y - c = (1 - s) • (a - c) + s • (b - c) := by
          simp only [y, Complex.real_smul]; push_cast; ring
        rw [h1, mul_add, Complex.add_im]
        have hm : ∀ (r : ℝ) (q : ℂ), (star (d - c) * (r • q)).im = r * (star (d - c) * q).im :=
          fun r q => by simp [Complex.real_smul]; ring
        rw [hm, hm]; change (1 - s) * v₁ + s * v₂ = 0; simp only [s]; field_simp [hdv]; ring
      rw [show w = (y - c) - (x - c) by ring, mul_sub, Complex.sub_im, hy_im, hx_im, sub_zero]
    have hdet : (b - a).re * (d - c).im - (b - a).im * (d - c).re ≠ 0 := by
      have hid : (star (b - a) * (d - c)).im = u₂ - u₁ := by
        simp only [u₁, u₂, mul_sub, Complex.sub_im]; ring
      have hid' : (star (b - a) * (d - c)).im =
          (b - a).re * (d - c).im - (b - a).im * (d - c).re := by
        simp [Complex.mul_im]; ring
      rw [← hid', hid]; exact neg_ne_zero.mp (by simpa [neg_sub] using hdu)
    have hid1 : (b - a).re * w.im - (b - a).im * w.re = 0 := by
      have h := hw1; simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        at h; linarith
    have hid2 : (d - c).re * w.im - (d - c).im * w.re = 0 := by
      have h := hw2; simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        at h; linarith
    exact sub_eq_zero.mp (Complex.ext
      ((mul_eq_zero.mp (by linear_combination (d - c).re * hid1 - (b - a).re * hid2)).resolve_left
        hdet)
      ((mul_eq_zero.mp (by linear_combination (d - c).im * hid1 - (b - a).im * hid2)).resolve_left
        hdet))
  exact ⟨y, ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, sub_add_cancel 1 s, rfl⟩,
    hxy ▸ ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩⟩

private lemma inv_one_add_mul_I (r : ℝ) :
    1 / (1 + (r : ℂ) * Complex.I) =
      ((1 / (1 + r ^ 2) : ℝ) : ℂ) - ((r / (1 + r ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hn : (1 + (r : ℂ) * Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have hd : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hn]
  apply Complex.ext <;> simp only [Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> field_simp [hd] <;> ring

private lemma circle_im_triple (a b c : ℝ) :
    (star (1 / (1 + (b : ℂ) * Complex.I) - 1 / (1 + (a : ℂ) * Complex.I)) *
      (1 / (1 + (c : ℂ) * Complex.I) - 1 / (1 + (a : ℂ) * Complex.I))).im =
    (a - b) * (a - c) * (b - c) / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) := by
  rw [inv_one_add_mul_I a, inv_one_add_mul_I b, inv_one_add_mul_I c]
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  have ha : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 + b ^ 2 : ℝ) ≠ 0 := by positivity
  have hc : (1 + c ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [ha, hb, hc]; ring

private lemma not_isSimple_of_circle_param {t : Fin 4 → ℝ} (ht_inj : Function.Injective t)
    (ht_sum : t 0 + t 2 = t 1 + t 3) :
    ¬ (⟨fun k => 1 / (1 + (t k : ℂ) * Complex.I)⟩ : Polygon ℂ 4).IsSimple ℝ := by
  intro hS
  set p : Fin 4 → ℂ := fun k => 1 / (1 + (t k : ℂ) * Complex.I)
  set P : Polygon ℂ 4 := ⟨p⟩
  set m := (t 0 + t 2) / 2; set α := (t 2 - t 0) / 2; set β := (t 3 - t 1) / 2
  have hα : α ≠ 0 := fun h =>
    ht_inj.ne (by decide : (0 : Fin 4) ≠ 2) (by simp only [α] at h; linarith)
  have hβ : β ≠ 0 := fun h =>
    ht_inj.ne (by decide : (1 : Fin 4) ≠ 3) (by simp only [β] at h; linarith)
  have hαβ1 : α + β ≠ 0 := fun h =>
    ht_inj.ne (by decide : (0 : Fin 4) ≠ 3) (by simp only [α, β] at h; linarith)
  have hαβ2 : α - β ≠ 0 := fun h =>
    ht_inj.ne (by decide : (0 : Fin 4) ≠ 1) (by simp only [α, β] at h; linarith)
  have ht0 : t 0 = m - α := by simp [m, α]; ring
  have ht2 : t 2 = m + α := by simp [m, α]; ring
  have ht1 : t 1 = m - β := by simp only [m, β]; linarith
  have ht3 : t 3 = m + β := by simp only [m, β]; linarith
  have him_quad : ∀ i j k l : Fin 4,
      (star (p j - p i) * (p k - p i)).im * (star (p j - p i) * (p l - p i)).im =
        ((t i - t j) ^ 2 / ((1 + t i ^ 2) ^ 2 * (1 + t j ^ 2) ^ 2 * (1 + t k ^ 2) *
          (1 + t l ^ 2))) * ((t i - t k) * (t j - t k) * (t i - t l) * (t j - t l)) := by
    intro i j k l
    simp only [p, circle_im_triple]
    have hi : (1 + t i ^ 2 : ℝ) ≠ 0 := by positivity
    have hj : (1 + t j ^ 2 : ℝ) ≠ 0 := by positivity
    have hk : (1 + t k ^ 2 : ℝ) ≠ 0 := by positivity
    have hl : (1 + t l ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hi, hj, hk, hl]
  have hprod : (4 * α * β * (α + β) ^ 2) * (-4 * α * β * (α - β) ^ 2) < 0 := by
    rw [show (4 * α * β * (α + β) ^ 2) * (-4 * α * β * (α - β) ^ 2) =
      -(16 * α ^ 2 * β ^ 2 * (α + β) ^ 2 * (α - β) ^ 2) by ring]
    exact neg_lt_zero.mpr (by positivity)
  have h02 : (t 0 - t 2) * (t 1 - t 2) * (t 0 - t 3) * (t 1 - t 3) = 4 * α * β * (α + β) ^ 2 := by
    rw [ht0, ht1, ht2, ht3]; ring
  have h20 : (t 2 - t 0) * (t 3 - t 0) * (t 2 - t 1) * (t 3 - t 1) = 4 * α * β * (α + β) ^ 2 := by
    rw [ht0, ht1, ht2, ht3]; ring
  have h13 : (t 1 - t 3) * (t 2 - t 3) * (t 1 - t 0) * (t 2 - t 0) = -4 * α * β * (α - β) ^ 2 := by
    rw [ht0, ht1, ht2, ht3]; ring
  have h31 : (t 3 - t 1) * (t 0 - t 1) * (t 3 - t 2) * (t 0 - t 2) = -4 * α * β * (α - β) ^ 2 := by
    rw [ht0, ht1, ht2, ht3]; ring
  rcases mul_neg_iff.mp hprod with ⟨_, hneg2⟩ | ⟨hneg1, _⟩
  · obtain ⟨x, hx1, hx3⟩ := segment_inter_segment_of_opposite_sides
      (by rw [him_quad 1 2 3 0, h13]; exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero
        (sub_ne_zero.mpr (ht_inj.ne (by decide)))) (by positivity)) hneg2)
      (by rw [him_quad 3 0 1 2, h31]; exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero
        (sub_ne_zero.mpr (ht_inj.ne (by decide)))) (by positivity)) hneg2)
    have he1 : x ∈ P.edgeSet ℝ 1 := by
      rwa [Polygon.edgeSet, finRotate_apply, affineSegment_eq_segment]
    have he3 : x ∈ P.edgeSet ℝ 3 := by
      rwa [Polygon.edgeSet, finRotate_apply, affineSegment_eq_segment]
    rcases hS.eq_vertex_of_mem_edgeSet (by decide : (1 : Fin 4) ≠ 3) he1 he3 with
      ⟨h, _⟩ | ⟨h, _⟩ <;> simp [finRotate_apply] at h
  · obtain ⟨x, hx0, hx2⟩ := segment_inter_segment_of_opposite_sides
      (by rw [him_quad 0 1 2 3, h02]; exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero
        (sub_ne_zero.mpr (ht_inj.ne (by decide)))) (by positivity)) hneg1)
      (by rw [him_quad 2 3 0 1, h20]; exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero
        (sub_ne_zero.mpr (ht_inj.ne (by decide)))) (by positivity)) hneg1)
    have he0 : x ∈ P.edgeSet ℝ 0 := by
      rwa [Polygon.edgeSet, finRotate_apply, affineSegment_eq_segment]
    have he2 : x ∈ P.edgeSet ℝ 2 := by
      rwa [Polygon.edgeSet, finRotate_apply, affineSegment_eq_segment]
    rcases hS.eq_vertex_of_mem_edgeSet (by decide : (0 : Fin 4) ≠ 2) he0 he2 with
      ⟨h, _⟩ | ⟨h, _⟩ <;> simp [finRotate_apply] at h

private lemma collinear_inverted_line_data {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {v : ℂ} (hv : ∀ k : Fin 4, Q k ≠ v) (hcol : Collinear ℝ (Set.range (invertedCorner Q v))) :
    (0 ∈ affineSpan ℝ (Set.range (invertedCorner Q v)) ∧
      Collinear ℝ (insert v (Set.range Q))) ∨
    (∃ a : ℂ, a ≠ 0 ∧ ∀ k : Fin 4, (star a * invertedCorner Q v k).re = 1) := by
  set w := invertedCorner Q v
  have hw_inj : Function.Injective w := fun i j hij => by
    have hsub : Q i - v = Q j - v := by simpa [w, invertedCorner_def] using congrArg Inv.inv hij
    exact hQ (sub_left_inj.mp hsub)
  have hw01 : w 0 ≠ w 1 := hw_inj.ne (by decide)
  by_cases h0 : (0 : ℂ) ∈ affineSpan ℝ (Set.range w)
  · left; refine ⟨h0, ?_⟩
    have hcol0 : Collinear ℝ (insert (0 : ℂ) (Set.range w)) :=
      (collinear_insert_iff_of_mem_affineSpan h0).mpr hcol
    rw [collinear_iff_of_mem (Set.mem_insert (0 : ℂ) _)] at hcol0
    obtain ⟨u, hu⟩ := hcol0
    choose t ht using fun k : Fin 4 => hu (w k) (Set.mem_insert_of_mem _ (Set.mem_range_self k))
    have hu0 : u ≠ 0 := fun h => by
      have hw0 : w 0 ≠ 0 := by simp [w, invertedCorner_def, sub_ne_zero.mpr (hv 0)]
      apply hw0; simp [ht 0, h, vadd_eq_add]
    rw [collinear_iff_of_mem (Set.mem_insert v _)]
    refine ⟨1 / u, fun x hx => ?_⟩
    rcases hx with rfl | ⟨k, rfl⟩
    · exact ⟨0, by simp⟩
    · have htk : t k ≠ 0 := fun h => by
        have hwk : w k ≠ 0 := by simp [w, invertedCorner_def, sub_ne_zero.mpr (hv k)]
        apply hwk; simp [ht k, h, vadd_eq_add]
      refine ⟨(t k)⁻¹, ?_⟩
      have hwk : w k = (t k : ℂ) * u := by simpa [Complex.real_smul] using ht k
      have hQk : Q k - v = ((t k)⁻¹ : ℝ) • (1 / u) := by
        rw [← one_div_one_div (Q k - v), ← invertedCorner_def, show invertedCorner Q v k = w k
          from rfl, hwk, Complex.real_smul]; push_cast; field_simp [htk, hu0]
      rw [vadd_eq_add, ← hQk]; ring
  · right
    set d := w 1 - w 0
    have hd : d ≠ 0 := sub_ne_zero.mpr hw01.symm
    set r₀ := (star (Complex.I * d) * w 0).re
    have hr₀ : r₀ ≠ 0 := fun hr => h0 (by
      have him_d : (star (w 0) * d).im = 0 := by
        have hid : r₀ = -(star (w 0) * d).im := by
          simp only [r₀, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
            Complex.conj_im, Complex.I_re, Complex.I_im]; ring
        linarith
      have hw0_ne : w 0 ≠ 0 := by simp [w, invertedCorner_def, sub_ne_zero.mpr (hv 0)]
      have hc_eq : d = (((star (w 0) * d).re / ‖w 0‖ ^ 2 : ℝ) : ℂ) * w 0 := by
        have hm : star (w 0) * d = ((star (w 0) * d).re : ℂ) := by
          apply Complex.ext
          · rfl
          · rw [Complex.ofReal_im]; exact him_d
        have hng : (‖w 0‖ ^ 2 : ℂ) ≠ 0 := by
          exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0_ne)
        have hcancel : w 0 * star (w 0) = (‖w 0‖ ^ 2 : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        calc d = (w 0 * (star (w 0) * d)) / (‖w 0‖ ^ 2 : ℂ) := by
              rw [← mul_assoc, hcancel, mul_div_cancel_left₀ _ hng]
          _ = (w 0 * ((star (w 0) * d).re : ℂ)) / (‖w 0‖ ^ 2 : ℂ) := by nth_rw 1 [hm]
          _ = _ := by rw [Complex.ofReal_div, Complex.ofReal_pow]; ring
      set c := (star (w 0) * d).re / ‖w 0‖ ^ 2
      have hc0 : c ≠ 0 := fun hc0 => hd (by rw [hc_eq, hc0, Complex.ofReal_zero, zero_mul])
      have h0_line : AffineMap.lineMap (w 0) (w 1) (-1 / c) = 0 := by
        rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul,
          show w 1 = w 0 + d from by simp [d], hc_eq]
        push_cast; field_simp [hc0]; ring
      rw [← h0_line]
      exact affineSpan_mono ℝ (by rintro _ (rfl | rfl) <;> exact Set.mem_range_self _)
        (AffineMap.lineMap_mem_affineSpan_pair (-1 / c) (w 0) (w 1)))
    set a : ℂ := ((1 / r₀ : ℝ) : ℂ) * (Complex.I * d)
    refine ⟨a, mul_ne_zero (Complex.ofReal_ne_zero.mpr (one_div_ne_zero hr₀))
      (mul_ne_zero Complex.I_ne_zero hd), fun k => ?_⟩
    have hcol' := hcol
    rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 4))] at hcol'
    obtain ⟨u, hu⟩ := hcol'
    obtain ⟨t₁, ht₁⟩ := hu (w 1) (Set.mem_range_self 1)
    obtain ⟨tk, htk⟩ := hu (w k) (Set.mem_range_self k)
    have ht1_ne : t₁ ≠ 0 := fun h => by
      have h10 : w 1 = w 0 := by rw [ht₁, h, zero_smul, zero_vadd]
      exact hw01 h10.symm
    have hwk : w k = w 0 + ((tk / t₁ : ℝ) • d) := by
      simp only [show d = w 1 - w 0 from rfl, htk, ht₁, vadd_eq_add, Complex.real_smul]
      push_cast; field_simp [ht1_ne]; ring
    rw [hwk, mul_add, Complex.add_re]
    have ha0 : (star a * w 0).re = 1 := by
      have hs : star a = ((1 / r₀ : ℝ) : ℂ) * star (Complex.I * d) := by
        simp only [a, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      rw [hs, mul_assoc, Complex.re_ofReal_mul]
      change (1 / r₀) * r₀ = 1
      exact one_div_mul_cancel hr₀
    have had : (star a * ((tk / t₁ : ℝ) • d)).re = 0 := by
      have hs : star a = ((1 / r₀ : ℝ) : ℂ) * star (Complex.I * d) := by
        simp only [a, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      rw [hs, Complex.real_smul, mul_left_comm, mul_assoc, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      have him0 : (star (Complex.I * d) * d).re = 0 := by
        simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re,
          Complex.conj_im]
        ring
      rw [him0, mul_zero, mul_zero]
    rw [ha0, had, add_zero]

/-- Generalized-circle degeneracy theorem: if `w_k = 1 / (Q k - v)` are collinear for a fixed
point `v` of `σ`, then `v` and all `Q k` lie on a common Euclidean circle or a common line, and `Q`
is non-simple. -/
theorem collinear_invertedPolygon_circle_or_line {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {v : ℂ} (hv : ∀ k : Fin 4, Q k ≠ v) (hfix : involutionGL hQ • (v : OnePoint ℂ) = v)
    (hcol : Collinear ℝ (Set.range (invertedCorner Q v))) :
    ((∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ‖v - c‖ = r ∧ ∀ k : Fin 4, ‖Q k - c‖ = r) ∨
      Collinear ℝ (insert v (Set.range Q))) ∧ ¬ Q.IsSimple ℝ := by
  have hP := (involutionGL_fixedPoint_iff_isParallelogram_invertedPolygon hQ hv).mp hfix
  rcases collinear_inverted_line_data hQ hv hcol with ⟨_, hcolQ⟩ | ⟨a, ha0, ha⟩
  · exact ⟨Or.inr hcolQ, not_isSimple_of_collinear_of_injective hQ
      (hcolQ.subset (Set.subset_insert _ _))⟩
  · set c := v + (1 / 2 : ℝ) • star a; set r := ‖a‖ / 2
    have hr : 0 < r := half_pos (norm_pos_iff.mpr ha0)
    have hvc : ‖v - c‖ = r := by
      have h1 : v - c = (-1 / 2 : ℝ) • star a := by
        simp only [c, Complex.real_smul]; push_cast; ring
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), norm_star]
      simp only [r]; ring
    have hQc : ∀ k : Fin 4, ‖Q k - c‖ = r := fun k => by
      have hne : Q k - v ≠ 0 := sub_ne_zero.mpr (hv k)
      have hn_eq : (a * (Q k - v)).re = ‖Q k - v‖ ^ 2 := by
        have hk := ha k
        rw [invertedCorner_def, one_div] at hk
        have hinv : (Q k - v)⁻¹ = star (Q k - v) / ((‖Q k - v‖ ^ 2 : ℝ) : ℂ) := by
          have hcancel : star (Q k - v) * (Q k - v) = ((‖Q k - v‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow]
          have hng : ((‖Q k - v‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
          rw [eq_div_iff hng, ← hcancel, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
        rw [hinv, div_eq_mul_inv, mul_comm (star (Q k - v)), ← mul_assoc, mul_comm (star a),
          ← Complex.ofReal_inv, mul_assoc, Complex.re_ofReal_mul] at hk
        have hre : (star a * star (Q k - v)).re = (a * (Q k - v)).re := by
          rw [← star_mul, Complex.star_def, Complex.conj_re, mul_comm]
        rw [hre] at hk
        have hn2 : 0 < ‖Q k - v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
        field_simp [hn2.ne'] at hk
        rw [mul_comm] at hk; exact hk
      have hsq : ‖Q k - c‖ ^ 2 = r ^ 2 := by
        have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hc_eq : Q k - c = (Q k - v) - (1 / 2 : ℝ) • star a := by simp only [c]; ring
        rw [hnorm, hc_eq]
        rw [hnorm] at hn_eq
        have hnorm_a := hnorm a
        have hre_a : (a * (Q k - v)).re = a.re * (Q k - v).re - a.im * (Q k - v).im := by
          simp [Complex.mul_re]
        simp only [r, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul, Complex.star_def, Complex.conj_re, Complex.conj_im]
          at hn_eq hre_a ⊢
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
    refine ⟨Or.inl ⟨c, r, hr, hvc, hQc⟩, fun hS => ?_⟩
    set f : ℂ →ᵃ[ℝ] ℂ := simAffineMap (1 / star a) (-v / star a)
    have hf_inj : Function.Injective f := fun x y h => by
      simp only [f, simAffineMap_apply] at h
      exact mul_left_cancel₀ (one_div_ne_zero (star_ne_zero.mpr ha0)) (by linear_combination h)
    have hf_S : (Q.map f).IsSimple ℝ := (Polygon.isSimple_map_iff hf_inj).mpr hS
    set t : Fin 4 → ℝ := fun k => (star a * invertedCorner Q v k).im
    have hp_eq : Q.map f = ⟨fun k => 1 / (1 + (t k : ℂ) * Complex.I)⟩ := by
      ext k
      have hk1 : star a * invertedCorner Q v k = 1 + (t k : ℂ) * Complex.I :=
        Complex.ext (by rw [ha k]; simp) (by simp [t])
      simp only [Polygon.map_apply, f, simAffineMap_apply, ← hk1, invertedCorner_def]
      field_simp [star_ne_zero.mpr ha0, sub_ne_zero.mpr (hv k)]; ring
    have ht_inj : Function.Injective t := fun i j hij => by
      apply hQ
      have h1 : star a * invertedCorner Q v i = star a * invertedCorner Q v j :=
        Complex.ext (by rw [ha i, ha j]) hij
      have h2 := mul_left_cancel₀ (star_ne_zero.mpr ha0) h1
      have hsub : Q i - v = Q j - v := by
        simpa [invertedCorner_def] using congrArg Inv.inv h2
      exact sub_left_inj.mp hsub
    have ht_sum : t 0 + t 2 = t 1 + t 3 := by
      have hP' : invertedCorner Q v 0 + invertedCorner Q v 2 =
          invertedCorner Q v 1 + invertedCorner Q v 3 := by simpa [isParallelogram_def] using hP
      have hm := congrArg (fun x => (star a * x).im) hP'
      simp only [mul_add, Complex.add_im] at hm; exact hm
    rw [hp_eq] at hf_S
    exact not_isSimple_of_circle_param ht_inj ht_sum hf_S

/-- For a non-collinear quadrilateral `Q` with pairwise distinct corners, if `w k = 1 / (Q k - v)`
are collinear for a fixed point `v` of `σ`, then `v` and all `Q k` lie on a common Euclidean
circle and `Q` is non-simple. -/
theorem prop_degenerate {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    (hnoncol : ¬ Collinear ℝ (Set.range Q)) {v : ℂ} (hv : ∀ k : Fin 4, Q k ≠ v)
    (hfix : involutionGL hQ • (v : OnePoint ℂ) = v)
    (hcol : Collinear ℝ (Set.range (invertedCorner Q v))) :
    (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ‖v - c‖ = r ∧ ∀ k : Fin 4, ‖Q k - c‖ = r) ∧ ¬ Q.IsSimple ℝ := by
  rcases collinear_invertedPolygon_circle_or_line hQ hv hfix hcol with ⟨hc | hline, hnS⟩
  · exact ⟨hc, hnS⟩
  · exact absurd (hline.subset (Set.subset_insert _ _)) hnoncol

/-- If `Q` is simple, the inverted corners `w k = 1 / (Q k - v)` at any finite fixed point `v` of
`σ` (with `v ≠ Q k`) are never collinear. -/
theorem not_collinear_invertedCorner_of_isSimple {Q : Polygon ℂ 4} (hS : Q.IsSimple ℝ)
    {v : ℂ} (hv : ∀ k : Fin 4, Q k ≠ v)
    (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v) :
    ¬ Collinear ℝ (Set.range (invertedCorner Q v)) := fun hcol =>
  (collinear_invertedPolygon_circle_or_line hS.injective hv hfix hcol).2 hS

/-! ### Alternating Spoke Currents and Discrete Hopf Differential -/

/-- For a simple quadrilateral `Q`, at a finite fixed point `v` of `σ` where all fan triangle signed
areas and `cotWeightSum Q v` are nonzero, the optimal spoke currents satisfy `τ_k = μ (-1)^k` with
`μ = spokeCurrent Q v (optValue Q v f) f 0`. -/
theorem spokeCurrent_eq_alternating_of_fixedPoint {Q : Polygon ℂ 4} (hS : Q.IsSimple ℝ)
    {v : ℂ} (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v)
    (hA : ∀ k : Fin 4, triSignedArea Q v k ≠ 0) (hℓ : cotWeightSum Q v ≠ 0) (f : Fin 4 → ℝ) :
    ∃ μ : ℝ, ∀ k : Fin 4,
      spokeCurrent Q v (optValue Q v f) f k = μ * (-1 : ℝ) ^ k.val := by
  have hv : ∀ k : Fin 4, Q k ≠ v := fun k h =>
    spokeVec_ne_zero_of_triSignedArea_ne_zero hA k (by rw [spokeVec_def, h, sub_self])
  have hnoncol := not_collinear_invertedCorner_of_isSimple hS hv hfix
  have hP := (involutionGL_fixedPoint_iff_isParallelogram_invertedPolygon
    hS.injective hv).mp hfix
  set w := invertedCorner Q v; set τ := spokeCurrent Q v (optValue Q v f) f
  have hτ_sum : τ 0 + τ 1 + τ 2 + τ 3 = 0 := by
    rw [← Fin.sum_univ_four]; exact (sum_spokeCurrent_eq_zero_iff _ f hℓ).mpr rfl
  have hτw : (τ 0 : ℂ) * w 0 + (τ 1 : ℂ) * w 1 + (τ 2 : ℂ) * w 2 + (τ 3 : ℂ) * w 3 = 0 := by
    have hs := sum_spokeCurrent_mul_invertedCorner (optValue Q v f) f hA
    rwa [Fin.sum_univ_four] at hs
  have hw3 : w 3 = w 0 + w 2 - w 1 := by
    have hP' : w 0 + w 2 = w 1 + w 3 := by simpa [isParallelogram_def, w] using hP
    linear_combination -hP'
  have hdet_ne : (star (w 0 - w 2) * (w 1 - w 2)).im ≠ 0 := by
    intro him0; apply hnoncol
    have h02 : w 0 ≠ w 2 := fun h => by
      have hsub : Q 0 - v = Q 2 - v := by simpa [w, invertedCorner_def] using congrArg Inv.inv h
      exact hS.injective.ne (by decide : (0 : Fin 4) ≠ 2) (sub_left_inj.mp hsub)
    have hsub : w 1 - w 2 = (((star (w 0 - w 2) * (w 1 - w 2)).re / ‖w 0 - w 2‖ ^ 2 : ℝ) : ℂ) *
        (w 0 - w 2) := by
      have hm : star (w 0 - w 2) * (w 1 - w 2) =
          ((star (w 0 - w 2) * (w 1 - w 2)).re : ℂ) := by
        apply Complex.ext
        · rfl
        · rw [Complex.ofReal_im]; exact him0
      have hng : (‖w 0 - w 2‖ ^ 2 : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h02))
      have hcancel : (w 0 - w 2) * star (w 0 - w 2) = (‖w 0 - w 2‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc w 1 - w 2 = ((w 0 - w 2) * (star (w 0 - w 2) * (w 1 - w 2))) /
            (‖w 0 - w 2‖ ^ 2 : ℂ) := by
            rw [← mul_assoc, hcancel, mul_div_cancel_left₀ _ hng]
        _ = ((w 0 - w 2) * ((star (w 0 - w 2) * (w 1 - w 2)).re : ℂ)) /
              (‖w 0 - w 2‖ ^ 2 : ℂ) := by nth_rw 1 [hm]
        _ = (((star (w 0 - w 2) * (w 1 - w 2)).re / ‖w 0 - w 2‖ ^ 2 : ℝ) : ℂ) *
              (w 0 - w 2) := by
            rw [Complex.ofReal_div, Complex.ofReal_pow]; ring
    set r := (star (w 0 - w 2) * (w 1 - w 2)).re / ‖w 0 - w 2‖ ^ 2
    rw [collinear_iff_of_mem (Set.mem_range_self (2 : Fin 4))]
    refine ⟨w 0 - w 2, fun x hx => ?_⟩
    rcases hx with ⟨k, rfl⟩
    rcases (by fin_cases k <;> tauto : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
      rfl | rfl | rfl | rfl
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · exact ⟨r, by rw [vadd_eq_add, Complex.real_smul]; linear_combination hsub⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1 - r, by
        rw [vadd_eq_add, hw3, Complex.real_smul]; push_cast; linear_combination -hsub⟩
  have hlin : ((τ 0 + τ 3 : ℝ) : ℂ) * (w 0 - w 2) + ((τ 1 - τ 3 : ℝ) : ℂ) * (w 1 - w 2) = 0 := by
    have hτ2 : τ 2 = -(τ 0 + τ 1 + τ 3) := by linarith
    rw [hw3, hτ2] at hτw; push_cast at hτw ⊢; linear_combination hτw
  have hc1 : τ 1 - τ 3 = 0 := by
    have hm := congrArg (fun x => (star (w 0 - w 2) * x).im) hlin
    rw [mul_zero, Complex.zero_im, mul_add, Complex.add_im, mul_left_comm, Complex.im_ofReal_mul,
      mul_left_comm, Complex.im_ofReal_mul, im_conj_mul_self, mul_zero, zero_add] at hm
    exact (mul_eq_zero.mp hm).resolve_right hdet_ne
  have hc0 : τ 0 + τ 3 = 0 := by
    have hm := congrArg (fun x => (star (w 1 - w 2) * x).im) hlin
    rw [mul_zero, Complex.zero_im, mul_add, Complex.add_im, mul_left_comm, Complex.im_ofReal_mul,
      mul_left_comm, Complex.im_ofReal_mul, im_conj_mul_self, mul_zero, add_zero] at hm
    have hdet' : (star (w 1 - w 2) * (w 0 - w 2)).im ≠ 0 := fun h => hdet_ne (by
      have hsym : (star (w 1 - w 2) * (w 0 - w 2)).im = -(star (w 0 - w 2) * (w 1 - w 2)).im := by
        simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      linarith)
    exact (mul_eq_zero.mp hm).resolve_right hdet'
  refine ⟨τ 0, fun k => ?_⟩
  fin_cases k <;> norm_num <;> linarith

/-- Criticality at fixed points of `σ`: for a simple quadrilateral `Q`, every finite fixed point
`v` of `σ` where all fan triangle signed areas and `cotWeightSum Q v` are nonzero satisfies
`hopfDiff Q f v = 0` for every `f`. -/
theorem hopfDiff_eq_zero_of_fixedPoint {Q : Polygon ℂ 4} (hS : Q.IsSimple ℝ)
    {v : ℂ} (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v)
    (hA : ∀ k : Fin 4, triSignedArea Q v k ≠ 0) (hℓ : cotWeightSum Q v ≠ 0) (f : Fin 4 → ℝ) :
    hopfDiff Q f v = 0 := by
  obtain ⟨μ, hμ⟩ := spokeCurrent_eq_alternating_of_fixedPoint hS hfix hA hℓ f
  rw [hopfDiff_def]; simp_rw [hμ]; rw [Fin.sum_univ_four]
  norm_num [show (0 : Fin 4) - 1 = 3 by rfl, show (1 : Fin 4) - 1 = 0 by rfl,
    show (2 : Fin 4) - 1 = 1 by rfl, show (3 : Fin 4) - 1 = 2 by rfl]; ring

/-- At any finite fixed point `v` of `σ` for a simple quadrilateral `Q` where all fan triangle
signed areas and `cotWeightSum Q v` are nonzero (so `u^*` is defined), `optEnergy Q · f` has zero
real Fréchet derivative at `v`, even if `v ∉ kernel Q`. -/
theorem hasFDerivAt_optEnergy_zero_of_fixedPoint {Q : Polygon ℂ 4} (hS : Q.IsSimple ℝ)
    {v : ℂ} (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v)
    (hA : ∀ k : Fin 4, triSignedArea Q v k ≠ 0) (hℓ : cotWeightSum Q v ≠ 0) (f : Fin 4 → ℝ) :
    HasFDerivAt (fun w ↦ optEnergy Q w f) (0 : ℂ →L[ℝ] ℝ) v := by
  refine (hasFDerivAt_optEnergy_of_ne_zero f hA hℓ).congr_fderiv ?_
  rw [hopfDiff_eq_zero_of_fixedPoint hS hfix hA hℓ f]
  ext d; simp [hopfGradMap_apply]

/-- Vanishing of `fderiv ℝ (fun w ↦ optEnergy Q w f) v` at any finite fixed point `v` of `σ` for
a simple quadrilateral `Q` where all fan triangle signed areas and `cotWeightSum Q v` are nonzero.
-/
theorem fderiv_optEnergy_eq_zero_of_fixedPoint {Q : Polygon ℂ 4} (hS : Q.IsSimple ℝ)
    {v : ℂ} (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v)
    (hA : ∀ k : Fin 4, triSignedArea Q v k ≠ 0) (hℓ : cotWeightSum Q v ≠ 0) (f : Fin 4 → ℝ) :
    fderiv ℝ (fun w ↦ optEnergy Q w f) v = 0 :=
  (hasFDerivAt_optEnergy_zero_of_fixedPoint hS hfix hA hℓ f).fderiv

/-- Directional derivative of `t ↦ optEnergy Q (v + t • d) f` at `t = 0` for `v ∈ kernel Q`:
it equals `(1 / 2) * Re(hopfDiff Q f v * conj d)`. -/
theorem hasDerivAt_optEnergy_line {Q : Polygon ℂ 4} {v : ℂ} (hv : v ∈ kernel Q) (d : ℂ)
    (f : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => optEnergy Q (v + t • d) f)
      ((1 / 2 : ℝ) * (hopfDiff Q f v * star d).re) 0 := by
  have hline : HasDerivAt (fun t : ℝ => v + t • d) d 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) v).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const d)
  have h0 : v + (0 : ℝ) • d = v := by simp
  have hderiv : HasFDerivAt (fun w => optEnergy Q w f) (hopfGradMap (hopfDiff Q f v))
      (v + (0 : ℝ) • d) := by
    simpa [h0] using hasFDerivAt_optEnergy hv f
  have hcomp := hderiv.comp_hasDerivAt (0 : ℝ) hline
  refine hcomp.congr_deriv ?_
  change (hopfGradMap (hopfDiff Q f v)) d = (1 / 2 : ℝ) * (hopfDiff Q f v * star d).re
  rw [hopfGradMap_apply, ← Complex.conj_re, ← Complex.star_def, star_mul, star_star,
    mul_comm (star d)]

/-- Global optimality when `v ∈ kernel Q` is a fixed point of `σ`: for a simple quadrilateral
`Q`, `v` minimizes `optEnergy Q · f` over the entire kernel `kernel Q` for every `f`. -/
theorem optEnergy_min_of_fixedPoint_mem_kernel {Q : Polygon ℂ 4} (hS : Q.IsSimple ℝ)
    {v : ℂ} (hv : v ∈ kernel Q)
    (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v)
    (f : Fin 4 → ℝ) {z : ℂ} (hz : z ∈ kernel Q) :
    optEnergy Q v f ≤ optEnergy Q z f :=
  (isMinOn_optEnergy_iff_hopfDiff_eq_zero hv f).mpr
    (hopfDiff_eq_zero_of_fixedPoint hS hfix (fun k => (mem_kernel_iff.mp hv k).ne')
      (cotWeightSum_pos_of_mem_kernel hv).ne' f) hz

/-! ### Degenerate `ℓ = 0`, Convex Outside Witness, and Möbius Covariance -/

/-- In the collinear degenerate case (in particular at a degenerate fixed point `v` of `σ`),
`cotWeightSum Q v = 0`. -/
theorem cotWeightSum_eq_zero_of_degenerate {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {v : ℂ} (hv : ∀ k : Fin 4, Q k ≠ v)
    (hcol : Collinear ℝ (Set.range (invertedCorner Q v))) :
    cotWeightSum Q v = 0 := by
  rcases collinear_inverted_line_data hQ hv hcol with ⟨_, hcolQ⟩ | ⟨a, ha0, ha⟩
  · have hA0 : ∀ k : Fin 4, triSignedArea Q v k = 0 := fun k => by
      rw [collinear_iff_of_mem (Set.mem_insert v _)] at hcolQ
      obtain ⟨u, hu⟩ := hcolQ
      obtain ⟨r₁, hr₁⟩ := hu (Q k) (Set.mem_insert_of_mem _ (Set.mem_range_self k))
      obtain ⟨r₂, hr₂⟩ := hu (Q (k + 1)) (Set.mem_insert_of_mem _ (Set.mem_range_self (k + 1)))
      rw [triSignedArea_def, spokeVec_def, spokeVec_def, hr₁, hr₂, vadd_eq_add, vadd_eq_add,
        add_sub_cancel_right, add_sub_cancel_right, Complex.real_smul, Complex.real_smul]
      have hrew : star ((r₁ : ℂ) * u) * ((r₂ : ℂ) * u) =
          ((r₁ * r₂ : ℝ) : ℂ) * (star u * u) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        push_cast; ring
      rw [hrew, Complex.im_ofReal_mul, im_conj_mul_self, mul_zero, mul_zero]
    simp [cotWeightSum_def, spokeWeight_def, hA0]
  · set t : Fin 4 → ℝ := fun k => (star a * invertedCorner Q v k).im
    have hsp : ∀ k : Fin 4, spokeVec Q v k = star a / (1 + (t k : ℂ) * Complex.I) := fun k => by
      have hk1 : star a * invertedCorner Q v k = 1 + (t k : ℂ) * Complex.I :=
        Complex.ext (by rw [ha k]; simp) (by simp [t])
      have h1t : 1 + (t k : ℂ) * Complex.I ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this
      rw [spokeVec_def, eq_div_iff h1t]
      rw [invertedCorner_def, one_div] at hk1
      calc (Q k - v) * (1 + (t k : ℂ) * Complex.I)
          = (Q k - v) * (star a * (Q k - v)⁻¹) := by rw [hk1]
        _ = star a * ((Q k - v) * (Q k - v)⁻¹) := by ring
        _ = star a := by rw [mul_inv_cancel₀ (sub_ne_zero.mpr (hv k)), mul_one]
    have hna : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha0)
    have ha_mul : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have him : ∀ j : Fin 4,
        2 * triSignedArea Q v j = ‖a‖ ^ 2 * (t j - t (j + 1)) /
          ((1 + t j ^ 2) * (1 + t (j + 1) ^ 2)) := fun j => by
      rw [triSignedArea_def, hsp j, hsp (j + 1), ← mul_assoc, mul_one_div_cancel (two_ne_zero' ℝ),
        one_mul]
      have hfac : star (star a / (1 + (t j : ℂ) * Complex.I)) *
          (star a / (1 + (t (j + 1) : ℂ) * Complex.I)) =
          ((‖a‖ ^ 2 : ℝ) : ℂ) * (star (1 / (1 + (t j : ℂ) * Complex.I)) *
            (1 / (1 + (t (j + 1) : ℂ) * Complex.I))) := by
        rw [star_div₀, star_star, star_div₀, star_one, ← ha_mul]; ring
      rw [hfac, Complex.im_ofReal_mul, inv_one_add_mul_I (t j), inv_one_add_mul_I (t (j + 1))]
      simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      have hj : (1 + t j ^ 2 : ℝ) ≠ 0 := by positivity
      have hj1 : (1 + t (j + 1) ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hj, hj1]; ring
    rw [cotWeightSum_eq_sum_normSq]
    have hterm : ∀ j : Fin 4, ‖edgeVec Q j‖ ^ 2 / (4 * triSignedArea Q v j) =
        (t j - t (j + 1)) / 2 := fun j => by
      have hedge : ‖edgeVec Q j‖ ^ 2 =
          ‖a‖ ^ 2 * (t j - t (j + 1)) ^ 2 / ((1 + t j ^ 2) * (1 + t (j + 1) ^ 2)) := by
        rw [← spokeVec_succ_sub_spokeVec Q v j, hsp j, hsp (j + 1)]
        set x := t j; set y := t (j + 1)
        have hx : (1 + (x : ℂ) * Complex.I) ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this
        have hy : (1 + (y : ℂ) * Complex.I) ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this
        have hsub : star a / (1 + (y : ℂ) * Complex.I) - star a / (1 + (x : ℂ) * Complex.I) =
            star a * (((x - y : ℝ) : ℂ) * Complex.I) /
              ((1 + (x : ℂ) * Complex.I) * (1 + (y : ℂ) * Complex.I)) := by
          rw [div_sub_div _ _ hy hx, div_eq_div_iff (mul_ne_zero hy hx) (mul_ne_zero hx hy),
            Complex.ofReal_sub]
          ring
        rw [hsub]
        simp only [norm_div, norm_mul, norm_star, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
        have hnx : ‖1 + (x : ℂ) * Complex.I‖ ^ 2 = 1 + x ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        have hny : ‖1 + (y : ℂ) * Complex.I‖ ^ 2 = 1 + y ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [hnx, hny]
      have ht_ne : t j - t (j + 1) ≠ 0 := fun h => by
        have hj_ne : j ≠ j + 1 := by fin_cases j <;> decide
        apply hQ.ne hj_ne
        have h1 : star a * invertedCorner Q v j = star a * invertedCorner Q v (j + 1) :=
          Complex.ext (by rw [ha j, ha (j + 1)]) (sub_eq_zero.mp h)
        have h2 := mul_left_cancel₀ (star_ne_zero.mpr ha0) h1
        have hsub : Q j - v = Q (j + 1) - v := by
          simpa [invertedCorner_def] using congrArg Inv.inv h2
        exact sub_left_inj.mp hsub
      have hA_eq : 4 * triSignedArea Q v j =
          2 * (‖a‖ ^ 2 * (t j - t (j + 1)) / ((1 + t j ^ 2) * (1 + t (j + 1) ^ 2))) := by
        rw [← him j]; ring
      rw [hedge, hA_eq]
      have hd_ne : (1 + t j ^ 2) * (1 + t (j + 1) ^ 2) ≠ 0 := by positivity
      field_simp [hna.ne', ht_ne, hd_ne]
    simp_rw [hterm, Fin.sum_univ_four]
    norm_num [show (0 : Fin 4) + 1 = 1 by rfl, show (1 : Fin 4) + 1 = 2 by rfl,
      show (2 : Fin 4) + 1 = 3 by rfl, show (3 : Fin 4) + 1 = 0 by rfl]; ring

/-- Explicit convex simple obtuse cyclic quadrilateral with vertices `20 ± 15i, 24 ± 7i` on
`|z| = 25`, whose Möbius fixed points both lie outside `kernel obtuseCyclicQuad`. -/
@[expose, nolint defsWithUnderscore] def obtuseCyclicQuad : Polygon ℂ 4 :=
  ⟨![20 - 15 * Complex.I, 24 - 7 * Complex.I, 24 + 7 * Complex.I, 20 + 15 * Complex.I]⟩

/-- `obtuseCyclicQuad` is strictly positively convex. -/
theorem isStrictlyPosConvex_obtuseCyclicQuad :
    (obtuseCyclicQuad.map complexToPlane).IsStrictlyPosConvex
      EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨by norm_num, fun i k hki hkr => ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
    Polygon.map_apply, Polygon.map_apply, vsub_eq_sub, vsub_eq_sub,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  simp only [finRotate_apply, PiLp.sub_apply, complexToPlane_apply]
  fin_cases i <;> fin_cases k <;> simp_all [obtuseCyclicQuad] <;> norm_num

/-- `obtuseCyclicQuad` is simple. -/
theorem isSimple_obtuseCyclicQuad : obtuseCyclicQuad.IsSimple ℝ := by
  have hinj : Function.Injective complexToPlane := fun x y h => Complex.ext
    (by simpa [complexToPlane_apply] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h)
    (by simpa [complexToPlane_apply] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h)
  exact (Polygon.isSimple_map_iff hinj).mp isStrictlyPosConvex_obtuseCyclicQuad.isSimple

/-- `obtuseCyclicQuad` is convex and simple with nonempty kernel (`22 ∈ kernel`), yet neither
fixed point of `σ` lies in `kernel obtuseCyclicQuad`. -/
theorem exists_convex_isSimple_fixedPoints_notMem_kernel :
    (obtuseCyclicQuad.map complexToPlane).IsStrictlyPosConvex
        EuclideanGeometry.stdPlaneOrientation ∧
      obtuseCyclicQuad.IsSimple ℝ ∧
      (22 : ℂ) ∈ kernel obtuseCyclicQuad ∧
      ∀ v : ℂ, involutionGL isSimple_obtuseCyclicQuad.injective • (v : OnePoint ℂ) = v →
        v ∉ kernel obtuseCyclicQuad := by
  refine ⟨isStrictlyPosConvex_obtuseCyclicQuad, isSimple_obtuseCyclicQuad, ?_, ?_⟩
  · rw [mem_kernel_iff]
    intro k
    rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), two_mul_triSignedArea_eq]
    fin_cases k <;> norm_num [obtuseCyclicQuad]
  · intro v hfix hvK
    rw [involutionGL_smul_coe_eq_self_iff] at hfix
    have hpoly : v ^ 2 - 55 * v + 625 = 0 := by
      have hv0 : obtuseCyclicQuad 0 = 20 - 15 * Complex.I := rfl
      have hv1 : obtuseCyclicQuad 1 = 24 - 7 * Complex.I := rfl
      have hv2 : obtuseCyclicQuad 2 = 24 + 7 * Complex.I := rfl
      have hv3 : obtuseCyclicQuad 3 = 20 + 15 * Complex.I := rfl
      have hcoef2 : (24 - 7 * Complex.I) - (24 + 7 * Complex.I) +
          (20 + 15 * Complex.I - (20 - 15 * Complex.I)) = 16 * Complex.I := by ring
      have hcoef1 : (24 - 7 * Complex.I) * (20 + 15 * Complex.I - (20 - 15 * Complex.I)) +
          (20 - 15 * Complex.I) * (24 - 7 * Complex.I - (24 + 7 * Complex.I)) =
          440 * Complex.I := by ring
      have hcoef0 : (24 - 7 * Complex.I) * (24 + 7 * Complex.I) *
            (20 + 15 * Complex.I - (20 - 15 * Complex.I)) +
          (20 - 15 * Complex.I) * (20 + 15 * Complex.I) *
            (24 - 7 * Complex.I - (24 + 7 * Complex.I)) = 10000 * Complex.I := by
        apply Complex.ext <;> norm_num
      rw [hv0, hv1, hv2, hv3, hcoef2, hcoef1, hcoef0] at hfix
      have h16 : (16 * Complex.I) * (v ^ 2 - 55 * v + 625) = 0 := by linear_combination hfix
      exact (mul_eq_zero.mp h16).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have him := congrArg Complex.im hpoly
    simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_im,
      show (55 : ℂ).im = 0 by simp, show (55 : ℂ).re = 55 by simp,
      show (625 : ℂ).im = 0 by simp] at him
    rcases mul_eq_zero.mp (by linarith : (2 * v.re - 55) * v.im = 0) with hre | him0
    · have hA1 := mem_kernel_iff.mp hvK 1
      rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), two_mul_triSignedArea_eq] at hA1
      have hv1 : obtuseCyclicQuad 1 = 24 - 7 * Complex.I := rfl
      have hv2 : obtuseCyclicQuad ((1 : Fin 4) + 1) = 24 + 7 * Complex.I := rfl
      rw [hv1, hv2] at hA1; norm_num at hA1; linarith
    · have hre := congrArg Complex.re hpoly
      simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, him0, mul_zero, sub_zero,
        show (55 : ℂ).re = 55 by simp, show (55 : ℂ).im = 0 by simp,
        show (625 : ℂ).re = 625 by simp, Complex.zero_re] at hre
      have hA1 := mem_kernel_iff.mp hvK 1; have hA3 := mem_kernel_iff.mp hvK 3
      rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), two_mul_triSignedArea_eq]
        at hA1 hA3
      have hv1 : obtuseCyclicQuad 1 = 24 - 7 * Complex.I := rfl
      have hv2 : obtuseCyclicQuad ((1 : Fin 4) + 1) = 24 + 7 * Complex.I := rfl
      have hv3 : obtuseCyclicQuad 3 = 20 + 15 * Complex.I := rfl
      have hv0 : obtuseCyclicQuad ((3 : Fin 4) + 1) = 20 - 15 * Complex.I := rfl
      rw [hv1, hv2] at hA1; rw [hv3, hv0] at hA3
      norm_num at hA1 hA3; nlinarith

/-- Möbius covariance in `PGL(2, ℂ)`: transporting the quadruple by `g : PGL(2, ℂ)` conjugates
`involutionPGL` by `g`. -/
theorem involutionPGL_smul (g : PGL(2, ℂ)) (z : Fin 4 ↪ OnePoint ℂ) :
    involutionPGL (g • z) = g * involutionPGL z * g⁻¹ := by
  refine (involutionPGL_unique fun k => ?_).symm
  rw [mul_smul, mul_smul, smul_apply, inv_smul_smul, involutionPGL_smul_apply,
    smul_apply]

/-- Fixed points of `involutionPGL` are `PGL(2, ℂ)`-covariant. -/
theorem involutionPGL_smul_fixedPoint_iff (g : PGL(2, ℂ)) (z : Fin 4 ↪ OnePoint ℂ)
    (w : OnePoint ℂ) :
    involutionPGL (g • z) • (g • w) = g • w ↔ involutionPGL z • w = w := by
  rw [involutionPGL_smul, mul_smul, mul_smul, inv_smul_smul]
  exact ⟨fun h => (MulAction.injective g) h, fun h => congrArg (g • ·) h⟩

/-- Möbius covariance in `PSL(2, ℂ)`: transporting by `g : PSL(2, ℂ)` conjugates `involutionPSL`
by `g`. -/
theorem involutionPSL_smul (g : PSL(2, ℂ)) (z : Fin 4 ↪ OnePoint ℂ) :
    involutionPSL (g • z) = g * involutionPSL z * g⁻¹ := by
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  rw [map_mul, map_mul, map_inv, involutionPSL_toPGL, involutionPSL_toPGL]
  have hsmul : g • z = Matrix.ProjectiveSpecialLinearGroup.toPGL g • z := by
    ext k; exact (Matrix.ProjectiveSpecialLinearGroup.toPGL_smul g (z k)).symm
  rw [hsmul, involutionPGL_smul]

/-- Fixed points of `involutionPSL` are `PSL(2, ℂ)`-covariant. -/
theorem involutionPSL_smul_fixedPoint_iff (g : PSL(2, ℂ)) (z : Fin 4 ↪ OnePoint ℂ)
    (w : OnePoint ℂ) :
    involutionPSL (g • z) • (g • w) = g • w ↔ involutionPSL z • w = w := by
  rw [involutionPSL_smul, mul_smul, mul_smul, inv_smul_smul]
  exact ⟨fun h => (MulAction.injective g) h, fun h => congrArg (g • ·) h⟩

end Papers.arxiv_2609_00917
