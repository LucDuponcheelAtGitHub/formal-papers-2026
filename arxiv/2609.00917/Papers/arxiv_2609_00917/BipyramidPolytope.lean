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


public import Papers.arxiv_2609_00917.HigherDimPolytopes

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Papers.arxiv_2609_00917.HigherDimPolytopeUniqueness

/-!
# 3D Triangular Bipyramid Center and Non-Existence of Universal `5`-Data

Formalization of the concrete 3D `(d + 2)`-polytope instantiation (`d = 3`, `5` vertices) and the
obstruction to canonical data vectors in Section 9 of Marc Alexa's *"The Discrete Harmonic Center
of a Quadrilateral"* (`arXiv:2609.00917`), under standard Lean axioms:

* **3D triangular bipyramid (`bipyramid3D`, `bipyramidCycle`)**: Explicit `5`-vertex bipyramid in
  `ℝ^3` with `6` oriented boundary facets, nonempty star kernel
  (`zero_mem_polytopeKernel_bipyramid`), and proof that `0` is the unique global minimizer of
  `optStarPolytopeEnergy` on `polytopeKernel bipyramidCycle` for every non-affine boundary datum
  (`isMinOn_bipyramid_zero`, `isMinOn_bipyramid_iff_eq_zero`).
* **No universal non-affine `5`-tuple in `ℝ^3`**: Unlike `(1, -1, 1, -1)` for planar
  quadrilaterals, every `f : Fin 5 → ℝ` is realized by a real affine function on some affinely
  spanning `5`-tuple of distinct points in `ℝ^3` (`no_universal_nonaffine_five_vertices`,
  `not_exists_universal_nonaffine_five`).

## Main declarations

* `Papers.arxiv_2609_00917.bipyramid3D`, `Papers.arxiv_2609_00917.injective_bipyramid3D`,
  `Papers.arxiv_2609_00917.affineSpan_bipyramid3D`,
  `Papers.arxiv_2609_00917.bipyramidCycle`,
  `Papers.arxiv_2609_00917.zero_mem_polytopeKernel_bipyramid`,
  `Papers.arxiv_2609_00917.isMinOn_bipyramid_zero`,
  `Papers.arxiv_2609_00917.isMinOn_bipyramid_iff_eq_zero`.
* `Papers.arxiv_2609_00917.no_universal_nonaffine_five_vertices`,
  `Papers.arxiv_2609_00917.not_exists_universal_nonaffine_five`.

## Source correspondence

* `rippa_insertion.tex` (Section 9, compiled lines `889–890`): `bipyramid3D`, `bipyramidCycle`,
  `isMinOn_bipyramid_iff_eq_zero`, `no_universal_nonaffine_five_vertices`, and
  `not_exists_universal_nonaffine_five`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_00917

/-! ### 3D Triangular Bipyramid Instantiation and Non-Existence of Universal `5`-Data -/

private noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

@[simp] private lemma vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] private lemma vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] private lemma vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl

/-- Symmetric 3D triangular bipyramid in `ℝ^3` with equilateral equatorial vertices
`(2, 0, 0)`, `(-1, √3, 0)`, `(-1, -√3, 0)` and polar vertices `(0, 0, 1)`, `(0, 0, -1)`. -/
@[nolint defsWithUnderscore]
noncomputable def bipyramid3D : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 2 0 0, vec3 (-1) (Real.sqrt 3) 0, vec3 (-1) (-Real.sqrt 3) 0, vec3 0 0 1, vec3 0 0 (-1)]

/-- Definitional unfolding of `bipyramid3D`. -/
theorem bipyramid3D_def :
    bipyramid3D =
      ![WithLp.toLp 2 ![2, 0, 0], WithLp.toLp 2 ![-1, Real.sqrt 3, 0],
        WithLp.toLp 2 ![-1, -Real.sqrt 3, 0], WithLp.toLp 2 ![0, 0, 1],
        WithLp.toLp 2 ![0, 0, -1]] := by rfl

/-- The `5` vertices of `bipyramid3D` are pairwise distinct. -/
theorem injective_bipyramid3D : Function.Injective bipyramid3D := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (have h0 := congrArg (fun v ↦ v 0) hij
       have h1 := congrArg (fun v ↦ v 1) hij
       have h2 := congrArg (fun v ↦ v 2) hij
       simp [bipyramid3D] at h0 h1 h2
       first | done | linarith)

/-- The `5` vertices of `bipyramid3D` affinely span `ℝ^3`. -/
theorem affineSpan_bipyramid3D : affineSpan ℝ (Set.range bipyramid3D) = ⊤ := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    (Set.range_nonempty _), eq_top_iff]
  intro v _
  have h03 := vsub_mem_vectorSpan ℝ (s := Set.range bipyramid3D)
    (Set.mem_range_self 0) (Set.mem_range_self 3)
  have h12 := vsub_mem_vectorSpan ℝ (s := Set.range bipyramid3D)
    (Set.mem_range_self 1) (Set.mem_range_self 2)
  have h34 := vsub_mem_vectorSpan ℝ (s := Set.range bipyramid3D)
    (Set.mem_range_self 3) (Set.mem_range_self 4)
  have hv : v = (v 0 / 2) • (bipyramid3D 0 -ᵥ bipyramid3D 3) +
      (v 1 / (2 * Real.sqrt 3)) • (bipyramid3D 1 -ᵥ bipyramid3D 2) +
      ((v 0 + 2 * v 2) / 4) • (bipyramid3D 3 -ᵥ bipyramid3D 4) := by
    ext c; fin_cases c <;> simp [bipyramid3D] <;> field_simp [hs3] <;> ring
  rw [hv]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ h03) (Submodule.smul_mem _ _ h12))
    (Submodule.smul_mem _ _ h34)

/-- Closed oriented boundary `2`-cycle of `6` triangular facets on `bipyramid3D`. -/
@[expose, nolint defsWithUnderscore]
def bipyramidCycle : BoundaryCycle 3 bipyramid3D where
  numFacets := 6
  numFacets_pos := by decide
  facets := ![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![1, 0, 4], ![2, 1, 4], ![0, 2, 4]]
  partner p :=
    (![![(1, 1), (2, 0), (3, 2)],
       ![(2, 1), (0, 0), (4, 2)],
       ![(0, 1), (1, 0), (5, 2)],
       ![(5, 1), (4, 0), (0, 2)],
       ![(3, 1), (5, 0), (1, 2)],
       ![(4, 1), (3, 0), (2, 2)]] : Fin 6 → Fin 3 → Fin 6 × Fin 3) p.1 p.2
  partner_involutive := by intro p; revert p; decide
  perm p := if p.2 = 2 then Equiv.swap 0 1 else 1
  partner_gluing := by decide
  partner_sign := by decide

private lemma bipyramidCycle_numFacets_eq : bipyramidCycle.numFacets = 6 := rfl

private scoped instance instNeZeroBipyramidNumFacets : NeZero bipyramidCycle.numFacets :=
  ⟨bipyramidCycle.numFacets_pos.ne'⟩

private noncomputable def linIsoOfMat (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Q *ᵥ x.ofLp)

private noncomputable def matR : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-1 / 2, -Real.sqrt 3 / 2, 0], ![Real.sqrt 3 / 2, -1 / 2, 0], ![0, 0, 1]]

private def matS : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]]

private def permVR : Equiv.Perm (Fin 5) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
private def permFR : Equiv.Perm (Fin bipyramidCycle.numFacets) :=
  (Equiv.swap 0 1).trans ((Equiv.swap 0 2).trans ((Equiv.swap 3 4).trans (Equiv.swap 3 5)))
private def permVS : Equiv.Perm (Fin 5) := (Equiv.swap 1 2).trans (Equiv.swap 3 4)
private def permFS : Equiv.Perm (Fin bipyramidCycle.numFacets) :=
  (Equiv.swap 0 5).trans ((Equiv.swap 1 4).trans (Equiv.swap 2 3))

private lemma bipyramid_sym {Q : Matrix (Fin 3) (Fin 3) ℝ} {πV : Equiv.Perm (Fin 5)}
    {πF : Equiv.Perm (Fin bipyramidCycle.numFacets)} (hdet : Q.det = 1)
    (horth : ∀ a b : EuclideanSpace ℝ (Fin 3), ⟪linIsoOfMat Q a, linIsoOfMat Q b⟫ = ⟪a, b⟫)
    (hV : ∀ i : Fin 5, linIsoOfMat Q (bipyramid3D i) = bipyramid3D (πV i))
    (hF : ∀ (k : Fin bipyramidCycle.numFacets) (j : Fin 3),
      πV (bipyramidCycle.facets k j) = bipyramidCycle.facets (πF k) j) :
    (∀ (x : EuclideanSpace ℝ (Fin 3)) (k : Fin bipyramidCycle.numFacets),
      coneDet bipyramidCycle (linIsoOfMat Q x) (πF k) = coneDet bipyramidCycle x k) ∧
    (∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ polytopeKernel bipyramidCycle → linIsoOfMat Q x ∈ polytopeKernel bipyramidCycle) ∧
    (∀ {f : Fin 5 → ℝ}, (∀ i, f (πV i) = f i) → ∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ polytopeKernel bipyramidCycle →
      (∀ (u : ℝ) (k : Fin bipyramidCycle.numFacets),
        coneSimplexGrad bipyramidCycle (linIsoOfMat Q x) u f (πF k) =
          linIsoOfMat Q (coneSimplexGrad bipyramidCycle x u f k)) ∧
      optStarPolytopeEnergy bipyramidCycle (linIsoOfMat Q x) f =
        optStarPolytopeEnergy bipyramidCycle x f ∧
      optStarPolytopeValue bipyramidCycle (linIsoOfMat Q x) f =
        optStarPolytopeValue bipyramidCycle x f) := by
  have hcd : ∀ (x : EuclideanSpace ℝ (Fin 3)) (k : Fin bipyramidCycle.numFacets),
      coneDet bipyramidCycle (linIsoOfMat Q x) (πF k) = coneDet bipyramidCycle x k := fun x k ↦ by
    have hmat : coneEdgeMatrix bipyramidCycle (linIsoOfMat Q x) (πF k) =
        coneEdgeMatrix bipyramidCycle x k * Qᵀ := by
      ext j c
      have hvi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v c)
        (hV (bipyramidCycle.facets k j))
      rw [hF k j] at hvi
      rw [coneEdgeMatrix_apply, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, coneEdgeMatrix_apply]
      dsimp only [linIsoOfMat, WithLp.ofLp_toLp] at hvi ⊢
      rw [← hvi]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    rw [coneDet_def, hmat, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one, ← coneDet_def]
  have hmem : ∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ polytopeKernel bipyramidCycle → linIsoOfMat Q x ∈ polytopeKernel bipyramidCycle :=
    fun hx ↦ mem_polytopeKernel_iff.mpr fun k ↦ by
      obtain ⟨k₀, rfl⟩ := πF.surjective k; rw [hcd]; exact mem_polytopeKernel_iff.mp hx k₀
  refine ⟨hcd, hmem, fun {f} hf {x} hx ↦ ?_⟩
  have hTx := hmem hx
  have hgrad : ∀ (u : ℝ) (k : Fin bipyramidCycle.numFacets),
      coneSimplexGrad bipyramidCycle (linIsoOfMat Q x) u f (πF k) =
        linIsoOfMat Q (coneSimplexGrad bipyramidCycle x u f k) := fun u k ↦ by
    refine (eq_coneSimplexGrad_of_inner bipyramidCycle u f
      (mem_polytopeKernel_iff.mp hTx (πF k)).ne' fun j ↦ ?_).symm
    have hsub : bipyramid3D (bipyramidCycle.facets (πF k) j) - linIsoOfMat Q x =
        linIsoOfMat Q (bipyramid3D (bipyramidCycle.facets k j) - x) := by
      rw [← hF k j, ← hV]; ext c
      change (Q *ᵥ (bipyramid3D _).ofLp) c - (Q *ᵥ x.ofLp) c =
        (Q *ᵥ ((bipyramid3D _).ofLp - x.ofLp)) c
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
    rw [hsub, horth]
    exact (inner_coneSimplexGrad_sub bipyramidCycle u f
      (mem_polytopeKernel_iff.mp hx k).ne' j).trans (by rw [← hF k j, hf])
  have hstar : ∀ u : ℝ, starPolytopeEnergy bipyramidCycle (linIsoOfMat Q x) u f =
      starPolytopeEnergy bipyramidCycle x u f := fun u ↦ by
    rw [starPolytopeEnergy_def, starPolytopeEnergy_def]
    refine (Fintype.sum_equiv πF _ _ fun k ↦ ?_).symm
    have hnorm : ‖linIsoOfMat Q (coneSimplexGrad bipyramidCycle x u f k)‖ ^ 2 =
        ‖coneSimplexGrad bipyramidCycle x u f k‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, horth, real_inner_self_eq_norm_sq]
    rw [coneVol_def, coneVol_def, hcd x k, hgrad u k, hnorm]
  have hopt : optStarPolytopeEnergy bipyramidCycle (linIsoOfMat Q x) f =
      optStarPolytopeEnergy bipyramidCycle x f := by
    refine le_antisymm ?_ ?_
    · exact (starPolytopeEnergy_ge_opt hTx (optStarPolytopeValue bipyramidCycle x f) f).trans_eq
        ((hstar (optStarPolytopeValue bipyramidCycle x f)).trans
          (optStarPolytopeEnergy_def _ _ _).symm)
    · exact (starPolytopeEnergy_ge_opt hx
        (optStarPolytopeValue bipyramidCycle (linIsoOfMat Q x) f) f).trans_eq
        ((hstar (optStarPolytopeValue bipyramidCycle (linIsoOfMat Q x) f)).symm.trans
          (optStarPolytopeEnergy_def _ _ _).symm)
  have hval : optStarPolytopeValue bipyramidCycle (linIsoOfMat Q x) f =
      optStarPolytopeValue bipyramidCycle x f := by
    have hq := starPolytopeEnergy_eq_opt_add hx
      (optStarPolytopeValue bipyramidCycle (linIsoOfMat Q x) f) f
    rw [← hstar, ← optStarPolytopeEnergy_def, hopt] at hq
    have hpw := polytopeWeightSum_pos hx
    have hsq0 : (optStarPolytopeValue bipyramidCycle (linIsoOfMat Q x) f -
        optStarPolytopeValue bipyramidCycle x f) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq0]
  exact ⟨hgrad, hopt, hval⟩

private lemma bipyramid_orthR (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪linIsoOfMat matR a, linIsoOfMat matR b⟫ = ⟪a, b⟫ := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [PiLp.inner_apply, Fin.sum_univ_three, linIsoOfMat,
    Matrix.mulVec, dotProduct, Fin.isValue, RCLike.inner_apply, conj_trivial, matR,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((1 / 4 : ℝ) * (a 0 * b 0 + a 1 * b 1)) * hs3

private lemma bipyramid_orthS (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪linIsoOfMat matS a, linIsoOfMat matS b⟫ = ⟪a, b⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, linIsoOfMat,
    Matrix.mulVec, dotProduct, Fin.isValue, RCLike.inner_apply, conj_trivial, matS,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma bipyramid_symR :
    (∀ (x : EuclideanSpace ℝ (Fin 3)) (k : Fin bipyramidCycle.numFacets),
      coneDet bipyramidCycle (linIsoOfMat matR x) (permFR k) = coneDet bipyramidCycle x k) ∧
    (∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ polytopeKernel bipyramidCycle → linIsoOfMat matR x ∈ polytopeKernel bipyramidCycle) ∧
    (∀ {f : Fin 5 → ℝ}, (∀ i, f (permVR i) = f i) → ∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ polytopeKernel bipyramidCycle →
      (∀ (u : ℝ) (k : Fin bipyramidCycle.numFacets),
        coneSimplexGrad bipyramidCycle (linIsoOfMat matR x) u f (permFR k) =
          linIsoOfMat matR (coneSimplexGrad bipyramidCycle x u f k)) ∧
      optStarPolytopeEnergy bipyramidCycle (linIsoOfMat matR x) f =
        optStarPolytopeEnergy bipyramidCycle x f ∧
      optStarPolytopeValue bipyramidCycle (linIsoOfMat matR x) f =
        optStarPolytopeValue bipyramidCycle x f) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine bipyramid_sym ?_ bipyramid_orthR (fun i ↦ ?_) (by decide)
  · rw [Matrix.det_fin_three]; simp [matR]; linear_combination (1 / 4 : ℝ) * hs3
  · have hmat : ∀ v : EuclideanSpace ℝ (Fin 3), linIsoOfMat matR v =
        vec3 (-v 0 / 2 - Real.sqrt 3 * v 1 / 2) (Real.sqrt 3 * v 0 / 2 - v 1 / 2) (v 2) :=
      fun v ↦ by
        ext c; fin_cases c
        · simp [linIsoOfMat, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        · simp [linIsoOfMat, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        · simp [linIsoOfMat, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hmat (bipyramid3D i)]
    fin_cases i
    · ext c; fin_cases c <;> simp [bipyramid3D, permVR, Equiv.swap_apply_def]
    · ext c; fin_cases c
      · simp [bipyramid3D, permVR]; norm_num
      · simp [bipyramid3D, permVR]; ring
      · simp [bipyramid3D, permVR]
    · ext c; fin_cases c
      · simp [bipyramid3D, permVR, Equiv.swap_apply_def]; norm_num
      · simp [bipyramid3D, permVR, Equiv.swap_apply_def]
      · simp [bipyramid3D, permVR, Equiv.swap_apply_def]
    · ext c; fin_cases c <;> simp [bipyramid3D, permVR, Equiv.swap_apply_def]
    · ext c; fin_cases c <;> simp [bipyramid3D, permVR, Equiv.swap_apply_def]

private lemma bipyramid_symS :
    (∀ (x : EuclideanSpace ℝ (Fin 3)) (k : Fin bipyramidCycle.numFacets),
      coneDet bipyramidCycle (linIsoOfMat matS x) (permFS k) = coneDet bipyramidCycle x k) ∧
    (∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ polytopeKernel bipyramidCycle → linIsoOfMat matS x ∈ polytopeKernel bipyramidCycle) ∧
    (∀ {f : Fin 5 → ℝ}, (∀ i, f (permVS i) = f i) → ∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ polytopeKernel bipyramidCycle →
      (∀ (u : ℝ) (k : Fin bipyramidCycle.numFacets),
        coneSimplexGrad bipyramidCycle (linIsoOfMat matS x) u f (permFS k) =
          linIsoOfMat matS (coneSimplexGrad bipyramidCycle x u f k)) ∧
      optStarPolytopeEnergy bipyramidCycle (linIsoOfMat matS x) f =
        optStarPolytopeEnergy bipyramidCycle x f ∧
      optStarPolytopeValue bipyramidCycle (linIsoOfMat matS x) f =
        optStarPolytopeValue bipyramidCycle x f) := by
  refine bipyramid_sym (by rw [Matrix.det_fin_three]; simp [matS]) bipyramid_orthS
    (fun i ↦ ?_) (by decide)
  fin_cases i
  all_goals ext c; fin_cases c
  all_goals
    simp [linIsoOfMat, matS, bipyramid3D, permVS, Equiv.swap_apply_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]

private lemma permFR_zero : permFR 0 = 1 := by decide
private lemma permFR_one : permFR 1 = 2 := by decide
private lemma permFS_zero : permFS 0 = 5 := by decide
private lemma permFS_one : permFS 1 = 4 := by decide
private lemma permFS_two : permFS 2 = 3 := by decide

private lemma coneDet_bipyramid_zero (k : Fin bipyramidCycle.numFacets) :
    coneDet bipyramidCycle 0 k = 2 * Real.sqrt 3 := by
  have hcdR := bipyramid_symR.1 0
  have hcdS := bipyramid_symS.1 0
  have hT0R : linIsoOfMat matR 0 = 0 := by ext c; simp [linIsoOfMat]
  have hT0S : linIsoOfMat matS 0 = 0 := by ext c; simp [linIsoOfMat]
  rw [hT0R] at hcdR; rw [hT0S] at hcdS
  have hc0 : coneDet bipyramidCycle 0 0 = 2 * Real.sqrt 3 := by
    rw [coneDet_def, Matrix.det_fin_three]
    simp only [coneEdgeMatrix_apply]
    simp [bipyramidCycle, bipyramid3D]
  have hc1 : coneDet bipyramidCycle 0 1 = 2 * Real.sqrt 3 := by
    simpa only [permFR_zero] using (hcdR 0).trans hc0
  have hc2 : coneDet bipyramidCycle 0 2 = 2 * Real.sqrt 3 := by
    simpa only [permFR_one] using (hcdR 1).trans hc1
  have hc3 : coneDet bipyramidCycle 0 3 = 2 * Real.sqrt 3 := by
    simpa only [permFS_two] using (hcdS 2).trans hc2
  have hc4 : coneDet bipyramidCycle 0 4 = 2 * Real.sqrt 3 := by
    simpa only [permFS_one] using (hcdS 1).trans hc1
  have hc5 : coneDet bipyramidCycle 0 5 = 2 * Real.sqrt 3 := by
    simpa only [permFS_zero] using (hcdS 0).trans hc0
  fin_cases k
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3
  · exact hc4
  · exact hc5

/-- The origin `0` lies in the open star-triangulation kernel `polytopeKernel bipyramidCycle`. -/
theorem zero_mem_polytopeKernel_bipyramid :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ polytopeKernel bipyramidCycle := by
  rw [mem_polytopeKernel_iff]; intro k
  rw [coneDet_bipyramid_zero k]
  exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (by norm_num))

private def bipyramidNu : Fin 5 → ℝ := ![2, 2, 2, -3, -3]

private lemma bipyramidNu_permVR (i : Fin 5) : bipyramidNu (permVR i) = bipyramidNu i := by
  fin_cases i <;> rfl

private lemma bipyramidNu_permVS (i : Fin 5) : bipyramidNu (permVS i) = bipyramidNu i := by
  fin_cases i <;> rfl

private lemma bipyramidNu_not_mem_affine :
    WithLp.toLp 2 bipyramidNu ∉ affineSubspaceHD 3 bipyramid3D := by
  have horth : WithLp.toLp 2 bipyramidNu ∈ (affineSubspaceHD 3 bipyramid3D)ᗮ := by
    rw [mem_ortho_affineSubspaceHD_iff, Fin.sum_univ_five, Fin.sum_univ_five]
    refine ⟨by simp [bipyramidNu]; norm_num, ?_⟩
    ext c; fin_cases c
    · simp [bipyramidNu, bipyramid3D]; norm_num
    · simp [bipyramidNu, bipyramid3D]
    · simp [bipyramidNu, bipyramid3D]
  intro hmem
  rw [Submodule.mem_orthogonal] at horth
  have h0 := horth _ hmem
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) h0
  simp [bipyramidNu] at hc0

/-- For every boundary datum `f : Fin 5 → ℝ`, the origin `0` is a global minimizer of
`optStarPolytopeEnergy bipyramidCycle · f` on `polytopeKernel bipyramidCycle`. -/
theorem isMinOn_bipyramid_zero (f : Fin 5 → ℝ) :
    IsMinOn (fun x ↦ optStarPolytopeEnergy bipyramidCycle x f)
      (polytopeKernel bipyramidCycle) 0 := by
  by_cases hf : WithLp.toLp 2 f ∈ affineSubspaceHD 3 bipyramid3D
  · obtain ⟨L, hL⟩ := mem_affineSubspaceHD_iff.mp hf
    intro x hx
    have hf_eq : f = (0 : Fin 5 → ℝ) + fun i ↦ L (bipyramid3D i) := by
      ext i; simpa using hL i
    have hdiff := optStarPolytopeEnergy_add_affine bipyramidCycle hx
      zero_mem_polytopeKernel_bipyramid 0 L
    have h0_zero : ∀ z : EuclideanSpace ℝ (Fin 3),
        optStarPolytopeEnergy bipyramidCycle z 0 = 0 := fun z ↦ by
      have hg0 : ∀ k, gradNum bipyramidCycle z 0 0 k = 0 := fun k ↦ by
        ext c; simp [← Pi.zero_def]
      have hu0 : optStarPolytopeValue bipyramidCycle z 0 = 0 := by
        simp [optStarPolytopeValue_def, hg0]
      simp [optStarPolytopeEnergy_def, hu0, starPolytopeEnergy_def, coneSimplexGrad_def, hg0]
    rw [h0_zero x, h0_zero 0, sub_zero] at hdiff
    change optStarPolytopeEnergy bipyramidCycle 0 f ≤ optStarPolytopeEnergy bipyramidCycle x f
    rw [hf_eq]; linarith
  · rw [optStarPolytopeEnergy_min_iff_of_nonAffine bipyramidCycle affineSpan_bipyramid3D hf
      bipyramidNu_not_mem_affine zero_mem_polytopeKernel_bipyramid]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hconv := convexOn_optStarPolytopeEnergy bipyramidCycle bipyramidNu
    intro x hx
    have hRx := bipyramid_symR.2.1 hx
    have hRRx := bipyramid_symR.2.1 hRx
    set m := (1 / 2 : ℝ) • linIsoOfMat matR x + (1 / 2 : ℝ) • linIsoOfMat matR (linIsoOfMat matR x)
    have hm_mem : m ∈ polytopeKernel bipyramidCycle :=
      hconv.1 hRx hRRx (by norm_num) (by norm_num) (by norm_num)
    set p := (1 / 3 : ℝ) • x + (2 / 3 : ℝ) • m
    have hp_mem : p ∈ polytopeKernel bipyramidCycle :=
      hconv.1 hx hm_mem (by norm_num) (by norm_num) (by norm_num)
    have hSp_mem := bipyramid_symS.2.1 hp_mem
    have h0_eq : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • linIsoOfMat matS p = 0 := by
      ext c; fin_cases c
      · simp [p, m, linIsoOfMat, matR, matS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring_nf; rw [hs3]; ring
      · simp [p, m, linIsoOfMat, matR, matS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      · simp [p, m, linIsoOfMat, matR, matS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
    have hEm := hconv.2 hRx hRRx
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hEp := hconv.2 hx hm_mem
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    have hE0 := hconv.2 hp_mem hSp_mem
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only [smul_eq_mul] at hEm hEp hE0
    rw [h0_eq, (bipyramid_symS.2.2 bipyramidNu_permVS hp_mem).2.1] at hE0
    rw [(bipyramid_symR.2.2 bipyramidNu_permVR hx).2.1,
      (bipyramid_symR.2.2 bipyramidNu_permVR hRx).2.1,
      (bipyramid_symR.2.2 bipyramidNu_permVR hx).2.1] at hEm
    change optStarPolytopeEnergy bipyramidCycle 0 bipyramidNu ≤
      optStarPolytopeEnergy bipyramidCycle x bipyramidNu
    linarith

private lemma starPolytopeEnergy_bipyramid_zero (u : ℝ) :
    starPolytopeEnergy bipyramidCycle 0 u bipyramidNu =
      2 * Real.sqrt 3 * (2 * u ^ 2 + 2 * u + 13) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz0 := zero_mem_polytopeKernel_bipyramid
  have hT0R : linIsoOfMat matR 0 = 0 := by ext c; simp [linIsoOfMat]
  have hT0S : linIsoOfMat matS 0 = 0 := by ext c; simp [linIsoOfMat]
  have hg0 : coneSimplexGrad bipyramidCycle 0 u bipyramidNu 0 =
      vec3 ((2 - u) / 2) (Real.sqrt 3 * (2 - u) / 2) (-3 - u) := by
    refine (eq_coneSimplexGrad_of_inner bipyramidCycle u bipyramidNu
      (mem_polytopeKernel_iff.mp hz0 0).ne' fun j ↦ ?_).symm
    fin_cases j
    · simp [PiLp.inner_apply, Fin.sum_univ_three, bipyramidCycle, bipyramid3D, bipyramidNu]
      ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three, bipyramidCycle, bipyramid3D, bipyramidNu]
      ring_nf; rw [hs3]; ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three, bipyramidCycle, bipyramid3D, bipyramidNu]
  have hnorm0 : ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu 0‖ ^ 2 =
      2 * u ^ 2 + 2 * u + 13 := by
    rw [hg0, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
    linear_combination ((2 - u) ^ 2 / 4) * hs3
  have hvol : ∀ k : Fin bipyramidCycle.numFacets,
      coneVol bipyramidCycle 0 k = Real.sqrt 3 / 3 := fun k ↦ by
    rw [coneVol_def, coneDet_bipyramid_zero k]; norm_num; ring
  have hnorm_all : ∀ k : Fin bipyramidCycle.numFacets,
      ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu k‖ ^ 2 = 2 * u ^ 2 + 2 * u + 13 := by
    have hgrR := (bipyramid_symR.2.2 bipyramidNu_permVR hz0).1 u; rw [hT0R] at hgrR
    have hgrS := (bipyramid_symS.2.2 bipyramidNu_permVS hz0).1 u; rw [hT0S] at hgrS
    have hnR : ∀ k : Fin bipyramidCycle.numFacets,
        ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu (permFR k)‖ ^ 2 =
          ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu k‖ ^ 2 := fun k ↦ by
      rw [hgrR k, ← real_inner_self_eq_norm_sq, bipyramid_orthR, real_inner_self_eq_norm_sq]
    have hnS : ∀ k : Fin bipyramidCycle.numFacets,
        ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu (permFS k)‖ ^ 2 =
          ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu k‖ ^ 2 := fun k ↦ by
      rw [hgrS k, ← real_inner_self_eq_norm_sq, bipyramid_orthS, real_inner_self_eq_norm_sq]
    have hn1 : ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu 1‖ ^ 2 =
        2 * u ^ 2 + 2 * u + 13 := by
      simpa only [permFR_zero] using (hnR 0).trans hnorm0
    have hn2 : ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu 2‖ ^ 2 =
        2 * u ^ 2 + 2 * u + 13 := by
      simpa only [permFR_one] using (hnR 1).trans hn1
    have hn3 : ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu 3‖ ^ 2 =
        2 * u ^ 2 + 2 * u + 13 := by
      simpa only [permFS_two] using (hnS 2).trans hn2
    have hn4 : ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu 4‖ ^ 2 =
        2 * u ^ 2 + 2 * u + 13 := by
      simpa only [permFS_one] using (hnS 1).trans hn1
    have hn5 : ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu 5‖ ^ 2 =
        2 * u ^ 2 + 2 * u + 13 := by
      simpa only [permFS_zero] using (hnS 0).trans hnorm0
    intro k; fin_cases k
    · exact hnorm0
    · exact hn1
    · exact hn2
    · exact hn3
    · exact hn4
    · exact hn5
  rw [starPolytopeEnergy_def]
  have hsum6 : (∑ k : Fin bipyramidCycle.numFacets,
      coneVol bipyramidCycle 0 k * ‖coneSimplexGrad bipyramidCycle 0 u bipyramidNu k‖ ^ 2) =
      ∑ k : Fin bipyramidCycle.numFacets, (Real.sqrt 3 / 3) * (2 * u ^ 2 + 2 * u + 13) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hvol k, hnorm_all k]
  rw [hsum6, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    bipyramidCycle_numFacets_eq]
  norm_num; ring

/-- Uniqueness of the discrete harmonic center of the 3D triangular bipyramid: for every non-affine
boundary datum `f : Fin 5 → ℝ`, `x` minimizes `optStarPolytopeEnergy bipyramidCycle · f` on
`polytopeKernel bipyramidCycle` if and only if `x = 0`. -/
theorem isMinOn_bipyramid_iff_eq_zero {f : Fin 5 → ℝ}
    (hf : WithLp.toLp 2 f ∉ affineSubspaceHD 3 bipyramid3D)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ polytopeKernel bipyramidCycle) :
    IsMinOn (fun y ↦ optStarPolytopeEnergy bipyramidCycle y f)
      (polytopeKernel bipyramidCycle) x ↔ x = 0 := by
  refine ⟨fun hmin ↦ ?_, fun h0 ↦ h0 ▸ isMinOn_bipyramid_zero f⟩
  rw [optStarPolytopeEnergy_min_iff_of_nonAffine bipyramidCycle affineSpan_bipyramid3D hf
    bipyramidNu_not_mem_affine hx] at hmin
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz0 := zero_mem_polytopeKernel_bipyramid
  have hEx0 : optStarPolytopeEnergy bipyramidCycle x bipyramidNu =
      optStarPolytopeEnergy bipyramidCycle 0 bipyramidNu :=
    le_antisymm (hmin hz0) (isMinOn_bipyramid_zero bipyramidNu hx)
  have hsymR := bipyramid_symR; have hsymS := bipyramid_symS
  have hfR := bipyramidNu_permVR; have hfS := bipyramidNu_permVS
  have hconv := convexOn_optStarPolytopeEnergy bipyramidCycle bipyramidNu
  have hRx := hsymR.2.1 hx; have hRRx := hsymR.2.1 hRx
  set m := (1 / 2 : ℝ) • linIsoOfMat matR x + (1 / 2 : ℝ) • linIsoOfMat matR (linIsoOfMat matR x)
  have hm_mem : m ∈ polytopeKernel bipyramidCycle :=
    hconv.1 hRx hRRx (by norm_num) (by norm_num) (by norm_num)
  set p := (1 / 3 : ℝ) • x + (2 / 3 : ℝ) • m
  have hp_mem : p ∈ polytopeKernel bipyramidCycle :=
    hconv.1 hx hm_mem (by norm_num) (by norm_num) (by norm_num)
  have hSp_mem := hsymS.2.1 hp_mem
  have hp_coords : p = vec3 0 0 (x 2) := by
    ext c; fin_cases c
    · simp [p, m, linIsoOfMat, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring_nf; rw [hs3]; ring
    · simp [p, m, linIsoOfMat, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring_nf; rw [hs3]; ring
    · simp [p, m, linIsoOfMat, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  have hSp_coords : linIsoOfMat matS p = vec3 0 0 (-x 2) := by
    rw [hp_coords]; ext c; fin_cases c <;>
      simp [linIsoOfMat, matS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h0_eq : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • linIsoOfMat matS p = 0 := by
    rw [hSp_coords, hp_coords]; ext c; fin_cases c <;> simp
  have hEm_le := hconv.2 hRx hRRx
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hEp_le := hconv.2 hx hm_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have hE0_le := hconv.2 hp_mem hSp_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hEm_le hEp_le hE0_le
  rw [h0_eq] at hE0_le
  have hERx := (hsymR.2.2 hfR hx).2.1
  have hERRx := (hsymR.2.2 hfR hRx).2.1
  have hESp := (hsymS.2.2 hfS hp_mem).2.1
  have hge_m : optStarPolytopeEnergy bipyramidCycle 0 bipyramidNu ≤
      optStarPolytopeEnergy bipyramidCycle m bipyramidNu :=
    isMinOn_bipyramid_zero bipyramidNu hm_mem
  have hge_p : optStarPolytopeEnergy bipyramidCycle 0 bipyramidNu ≤
      optStarPolytopeEnergy bipyramidCycle p bipyramidNu :=
    isMinOn_bipyramid_zero bipyramidNu hp_mem
  have heq_pS : optStarPolytopeEnergy bipyramidCycle
      ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • linIsoOfMat matS p) bipyramidNu =
      (1 / 2 : ℝ) * optStarPolytopeEnergy bipyramidCycle p bipyramidNu +
        (1 / 2 : ℝ) * optStarPolytopeEnergy bipyramidCycle (linIsoOfMat matS p) bipyramidNu := by
    rw [h0_eq]; linarith
  obtain ⟨hu_0p, hg_pS⟩ := eq_coneSimplexGrad_and_optValue_of_convex_eq bipyramidCycle bipyramidNu
    hp_mem hSp_mem (by norm_num) (by norm_num) (by norm_num) heq_pS
  rw [h0_eq, (hsymS.2.2 hfS hp_mem).2.2] at hu_0p
  have hu_0_ne : optStarPolytopeValue bipyramidCycle 0 bipyramidNu ≠ -3 ∧
      optStarPolytopeValue bipyramidCycle 0 bipyramidNu ≠ 2 := by
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hbound := (starPolytopeEnergy_ge_opt hz0 0 bipyramidNu).trans_eq
      (starPolytopeEnergy_bipyramid_zero 0)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      (have h50 : optStarPolytopeEnergy bipyramidCycle 0 bipyramidNu = 50 * Real.sqrt 3 := by
         rw [optStarPolytopeEnergy_def, h, starPolytopeEnergy_bipyramid_zero]; ring
       nlinarith)
  have hx2 : x 2 = 0 := by
    by_contra hx2_ne
    set gp := coneSimplexGrad bipyramidCycle p (optStarPolytopeValue bipyramidCycle p bipyramidNu)
      bipyramidNu 0
    have hin1 := inner_coneSimplexGrad_sub bipyramidCycle
      (optStarPolytopeValue bipyramidCycle p bipyramidNu) bipyramidNu
      (mem_polytopeKernel_iff.mp hp_mem 0).ne' 2
    have hin2 := inner_coneSimplexGrad_sub bipyramidCycle
      (optStarPolytopeValue bipyramidCycle (linIsoOfMat matS p) bipyramidNu) bipyramidNu
      (mem_polytopeKernel_iff.mp hSp_mem 0).ne' 2
    rw [← hg_pS 0, (hsymS.2.2 hfS hp_mem).2.2] at hin2
    change ⟪gp, bipyramid3D 3 - p⟫ = -3 - optStarPolytopeValue bipyramidCycle p bipyramidNu at hin1
    change ⟪gp, bipyramid3D 3 - linIsoOfMat matS p⟫ =
      -3 - optStarPolytopeValue bipyramidCycle p bipyramidNu at hin2
    have hb3 : bipyramid3D 3 = vec3 0 0 1 := rfl
    nth_rw 1 [hb3, hp_coords] at hin1; nth_rw 1 [hb3, hSp_coords] at hin2
    simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply, Fin.isValue,
      vec3_zero, vec3_one, vec3_two, sub_zero, RCLike.inner_apply, conj_trivial] at hin1 hin2
    have hup : optStarPolytopeValue bipyramidCycle p bipyramidNu =
        optStarPolytopeValue bipyramidCycle 0 bipyramidNu := by linarith
    have hprod_z : (-2 * x 2) * gp 2 = 0 := by linarith
    have h2x : (-2 * x 2) ≠ 0 := by intro h; apply hx2_ne; linarith
    have hgp2 : gp 2 = 0 := (mul_eq_zero.mp hprod_z).resolve_left h2x
    rw [hgp2] at hin1
    rw [hup] at hin1
    exact hu_0_ne.1 (by linarith)
  have heq_m : optStarPolytopeEnergy bipyramidCycle m bipyramidNu =
      (1 / 2 : ℝ) * optStarPolytopeEnergy bipyramidCycle (linIsoOfMat matR x) bipyramidNu +
        (1 / 2 : ℝ) * optStarPolytopeEnergy bipyramidCycle
          (linIsoOfMat matR (linIsoOfMat matR x)) bipyramidNu := by linarith
  have heq_p : optStarPolytopeEnergy bipyramidCycle p bipyramidNu =
      (1 / 3 : ℝ) * optStarPolytopeEnergy bipyramidCycle x bipyramidNu +
        (2 / 3 : ℝ) * optStarPolytopeEnergy bipyramidCycle m bipyramidNu := by linarith
  have hu_m := (eq_coneSimplexGrad_and_optValue_of_convex_eq bipyramidCycle bipyramidNu
    hRx hRRx (by norm_num) (by norm_num) (by norm_num) heq_m).1
  have hu_p := (eq_coneSimplexGrad_and_optValue_of_convex_eq bipyramidCycle bipyramidNu
    hx hm_mem (by norm_num) (by norm_num) (by norm_num) heq_p).1
  rw [(hsymR.2.2 hfR hx).2.2, (hsymR.2.2 hfR hRx).2.2, (hsymR.2.2 hfR hx).2.2] at hu_m
  have hu_0x : optStarPolytopeValue bipyramidCycle 0 bipyramidNu =
      optStarPolytopeValue bipyramidCycle x bipyramidNu := by linarith
  set q := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • linIsoOfMat matR x
  have hq_mem : q ∈ polytopeKernel bipyramidCycle :=
    hconv.1 hx hRx (by norm_num) (by norm_num) (by norm_num)
  have hEq_le := hconv.2 hx hRx
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hEq_le
  have hge_q := isMinOn_bipyramid_zero bipyramidNu hq_mem
  have hEq_ge : optStarPolytopeEnergy bipyramidCycle 0 bipyramidNu ≤
      optStarPolytopeEnergy bipyramidCycle q bipyramidNu := hge_q
  have heq_q : optStarPolytopeEnergy bipyramidCycle q bipyramidNu =
      (1 / 2 : ℝ) * optStarPolytopeEnergy bipyramidCycle x bipyramidNu +
        (1 / 2 : ℝ) * optStarPolytopeEnergy bipyramidCycle (linIsoOfMat matR x) bipyramidNu := by
    linarith
  have hg_xR := (eq_coneSimplexGrad_and_optValue_of_convex_eq bipyramidCycle bipyramidNu
    hx hRx (by norm_num) (by norm_num) (by norm_num) heq_q).2
  have hx01 : x 0 = 0 ∧ x 1 = 0 := by
    by_contra hne01
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases not_and_or.mp hne01 with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    set ux := optStarPolytopeValue bipyramidCycle x bipyramidNu
    set g₀ := coneSimplexGrad bipyramidCycle x ux bipyramidNu 0
    have hg1_eq : coneSimplexGrad bipyramidCycle x ux bipyramidNu 1 = linIsoOfMat matR g₀ := by
      have h1 := hg_xR 1
      rw [(hsymR.2.2 hfR hx).2.2] at h1
      have hcov : coneSimplexGrad bipyramidCycle (linIsoOfMat matR x) ux bipyramidNu 1 =
          linIsoOfMat matR g₀ := by simpa only [permFR_zero] using (hsymR.2.2 hfR hx).1 ux 0
      exact h1.trans hcov
    have hd0 : ⟪g₀, linIsoOfMat matR x - x⟫ = 0 := by
      have ha := inner_coneSimplexGrad_sub bipyramidCycle ux bipyramidNu
        (mem_polytopeKernel_iff.mp hx 0).ne' 0
      have hb := inner_coneSimplexGrad_sub bipyramidCycle
        (optStarPolytopeValue bipyramidCycle (linIsoOfMat matR x) bipyramidNu)
        bipyramidNu (mem_polytopeKernel_iff.mp hRx 0).ne' 0
      rw [← hg_xR 0, (hsymR.2.2 hfR hx).2.2] at hb
      have hdiff := sub_eq_zero.mpr (ha.trans hb.symm)
      rw [← inner_sub_right] at hdiff
      convert hdiff using 2; abel
    have hd1 : ⟪linIsoOfMat matR g₀, linIsoOfMat matR x - x⟫ = 0 := by
      have ha := inner_coneSimplexGrad_sub bipyramidCycle ux bipyramidNu
        (mem_polytopeKernel_iff.mp hx 1).ne' 0
      have hb := inner_coneSimplexGrad_sub bipyramidCycle
        (optStarPolytopeValue bipyramidCycle (linIsoOfMat matR x) bipyramidNu)
        bipyramidNu (mem_polytopeKernel_iff.mp hRx 1).ne' 0
      rw [← hg_xR 1, (hsymR.2.2 hfR hx).2.2] at hb
      have hdiff := sub_eq_zero.mpr (ha.trans hb.symm)
      rw [← inner_sub_right, hg1_eq] at hdiff
      convert hdiff using 2; abel
    set w₀ := (linIsoOfMat matR x - x) 0; set w₁ := (linIsoOfMat matR x - x) 1
    have hw2 : (linIsoOfMat matR x - x) 2 = 0 := by
      simp [linIsoOfMat, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hw_sq : w₀ ^ 2 + w₁ ^ 2 = 3 * (x 0 ^ 2 + x 1 ^ 2) := by
      dsimp only [w₀, w₁]
      simp only [PiLp.sub_apply, linIsoOfMat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.isValue, matR, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring_nf; rw [hs3]; ring
    rw [PiLp.inner_apply, Fin.sum_univ_three, hw2] at hd0 hd1
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial] at hd0 hd1
    have hRg : (linIsoOfMat matR g₀) 0 = -g₀ 0 / 2 - Real.sqrt 3 * g₀ 1 / 2 ∧
        (linIsoOfMat matR g₀) 1 = Real.sqrt 3 * g₀ 0 / 2 - g₀ 1 / 2 := by
      refine ⟨?_, ?_⟩ <;>
        (simp [linIsoOfMat, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
    rw [hRg.1, hRg.2] at hd1
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have horth2 : -g₀ 1 * w₀ + g₀ 0 * w₁ = 0 := by
      have hcomb : Real.sqrt 3 * (-g₀ 1 * w₀ + g₀ 0 * w₁) = 0 := by
        linear_combination hd0 + 2 * hd1
      exact (mul_eq_zero.mp hcomb).resolve_left hs3_ne
    have hprod0 : (g₀ 0 ^ 2 + g₀ 1 ^ 2) * (w₀ ^ 2 + w₁ ^ 2) = 0 := by
      linear_combination (w₀ * g₀ 0 + w₁ * g₀ 1) * hd0 + (-g₀ 1 * w₀ + g₀ 0 * w₁) * horth2
    have hg01_sq : g₀ 0 ^ 2 + g₀ 1 ^ 2 = 0 :=
      (mul_eq_zero.mp hprod0).resolve_right (by linarith)
    have hg00 : g₀ 0 = 0 := by
      have h1 : g₀ 0 ^ 2 ≤ 0 := by linarith [sq_nonneg (g₀ 1)]
      exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    have hg01 : g₀ 1 = 0 := by
      have h1 : g₀ 1 ^ 2 ≤ 0 := by linarith [sq_nonneg (g₀ 0)]
      exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    have hv0 := inner_coneSimplexGrad_sub bipyramidCycle ux bipyramidNu
      (mem_polytopeKernel_iff.mp hx 0).ne' 0
    change ∑ c : Fin 3, RCLike.re (starRingEnd ℝ ((bipyramid3D 0 - x) c) * g₀ c) = 2 - ux at hv0
    rw [Fin.sum_univ_three] at hv0
    simp only [Fin.isValue, PiLp.sub_apply, bipyramid3D, Matrix.cons_val_zero, vec3_zero, vec3_one,
      vec3_two, hx2, sub_self, hg00, hg01, mul_zero, conj_trivial,
      zero_mul, map_zero, add_zero] at hv0
    exact hu_0_ne.2 (by linarith)
  ext c; fin_cases c
  · exact hx01.1
  · exact hx01.2
  · exact hx2

/-- For every `5`-tuple of real values `f : Fin 5 → ℝ`, there exist `5` pairwise distinct vertices
`V : Fin 5 → EuclideanSpace ℝ (Fin 3)` affinely spanning `ℝ^3` and an affine function
`L : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ` such that `f i = L (V i)` for all `i : Fin 5`. -/
theorem no_universal_nonaffine_five_vertices (f : Fin 5 → ℝ) :
    ∃ (V : Fin 5 → EuclideanSpace ℝ (Fin 3)) (L : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ),
      Function.Injective V ∧ affineSpan ℝ (Set.range V) = ⊤ ∧ ∀ i : Fin 5, f i = L (V i) := by
  by_cases hconst : ∀ i : Fin 5, f i = f 0
  · exact ⟨bipyramid3D, AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (f 0),
      injective_bipyramid3D, affineSpan_bipyramid3D, fun i ↦ hconst i⟩
  · push Not at hconst
    obtain ⟨i₁, hi₁⟩ := hconst
    have hi₁0 : i₁ ≠ 0 := fun h ↦ hi₁ (h ▸ rfl)
    let σ : Equiv.Perm (Fin 5) := Equiv.swap i₁ 1
    let g : Fin 5 → ℝ := f ∘ σ.symm
    have hg0 : g 0 = f 0 := by
      change f ((Equiv.swap i₁ 1) 0) = f 0
      rw [Equiv.swap_apply_of_ne_of_ne hi₁0.symm (by decide)]
    have hg1 : g 1 = f i₁ := by change f ((Equiv.swap i₁ 1) 1) = f i₁; simp
    have hg10 : g 1 ≠ g 0 := by rw [hg1, hg0]; exact hi₁
    let W : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
      ![vec3 (g 0) 0 0, vec3 (g 1) 0 0, vec3 (g 2) 1 0, vec3 (g 3) 0 1, vec3 (g 4) 1 1]
    have hW_inj : Function.Injective W := by
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals first
        | rfl
        | (have h0 := congrArg (fun v ↦ v 0) hab
           have h1 := congrArg (fun v ↦ v 1) hab
           have h2 := congrArg (fun v ↦ v 2) hab
           dsimp [W, vec3] at h0 h1 h2
           first
             | (exfalso; linarith)
             | exact False.elim (hg10 h0.symm)
             | exact False.elim (hg10 h0))
    have hW_span : affineSpan ℝ (Set.range W) = ⊤ := by
      have hne10 : g 1 - g 0 ≠ 0 := sub_ne_zero.mpr hg10
      rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
        (Set.range_nonempty _), eq_top_iff]
      intro v _
      have h1 := vsub_mem_vectorSpan ℝ (s := Set.range W)
        (Set.mem_range_self 1) (Set.mem_range_self 0)
      have h2 := vsub_mem_vectorSpan ℝ (s := Set.range W)
        (Set.mem_range_self 2) (Set.mem_range_self 0)
      have h3 := vsub_mem_vectorSpan ℝ (s := Set.range W)
        (Set.mem_range_self 3) (Set.mem_range_self 0)
      have hv : v = ((v 0 - v 1 * (g 2 - g 0) - v 2 * (g 3 - g 0)) / (g 1 - g 0)) • (W 1 -ᵥ W 0) +
          v 1 • (W 2 -ᵥ W 0) + v 2 • (W 3 -ᵥ W 0) := by
        ext c; fin_cases c
        · simp [W]; field_simp [hne10]; ring
        · simp [W]
        · simp [W]
      rw [hv]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
        (Submodule.smul_mem _ _ h3)
    refine ⟨W ∘ σ, innerAffineMap (vec3 1 0 0) 0, hW_inj.comp σ.injective, ?_, fun i ↦ ?_⟩
    · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hW_span]
    · have hW0 : ∀ k : Fin 5, (W k) 0 = g k := fun k ↦ by fin_cases k <;> rfl
      simp only [Function.comp_apply, innerAffineMap_apply, PiLp.inner_apply, Fin.sum_univ_three,
        Fin.isValue, vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial, mul_one,
        mul_zero, add_zero, hW0]
      simp [g]

/-- Corollary: unlike the quadrilateral sign vector `(1, -1, 1, -1)` in `ℝ^2` (which is non-affine
on every strictly convex quadrilateral), there is no fixed data vector `f : Fin 5 → ℝ` that lies
outside `affineSubspaceHD 3 V` for every affinely spanning `5`-tuple `V` of distinct points in
`ℝ^3`. -/
theorem not_exists_universal_nonaffine_five :
    ¬ ∃ f : Fin 5 → ℝ, ∀ V : Fin 5 → EuclideanSpace ℝ (Fin 3),
      Function.Injective V → affineSpan ℝ (Set.range V) = ⊤ →
        WithLp.toLp 2 f ∉ affineSubspaceHD 3 V := by
  rintro ⟨f, hf⟩
  obtain ⟨V, L, hinj, hspan, hL⟩ := no_universal_nonaffine_five_vertices f
  exact hf V hinj hspan (mem_affineSubspaceHD_iff.mpr ⟨L, hL⟩)

private lemma coneDet_bipyramid_0 (x : EuclideanSpace ℝ (Fin 3)) :
    coneDet bipyramidCycle x 0 =
      2 * Real.sqrt 3 - Real.sqrt 3 * x 0 - 3 * x 1 - 2 * Real.sqrt 3 * x 2 := by
  rw [coneDet_def, Matrix.det_fin_three]
  simp only [coneEdgeMatrix_apply]
  simp [bipyramidCycle, bipyramid3D]; ring

private lemma coneDet_bipyramid_1 (x : EuclideanSpace ℝ (Fin 3)) :
    coneDet bipyramidCycle x 1 =
      2 * Real.sqrt 3 + 2 * Real.sqrt 3 * x 0 - 2 * Real.sqrt 3 * x 2 := by
  rw [coneDet_def, Matrix.det_fin_three]
  simp only [coneEdgeMatrix_apply]
  simp [bipyramidCycle, bipyramid3D]; ring

private lemma coneDet_bipyramid_2 (x : EuclideanSpace ℝ (Fin 3)) :
    coneDet bipyramidCycle x 2 =
      2 * Real.sqrt 3 - Real.sqrt 3 * x 0 + 3 * x 1 - 2 * Real.sqrt 3 * x 2 := by
  rw [coneDet_def, Matrix.det_fin_three]
  simp only [coneEdgeMatrix_apply]
  simp [bipyramidCycle, bipyramid3D]; ring

private lemma coneDet_bipyramid_3 (x : EuclideanSpace ℝ (Fin 3)) :
    coneDet bipyramidCycle x 3 =
      2 * Real.sqrt 3 - Real.sqrt 3 * x 0 - 3 * x 1 + 2 * Real.sqrt 3 * x 2 := by
  rw [coneDet_def, Matrix.det_fin_three]
  simp only [coneEdgeMatrix_apply]
  simp [bipyramidCycle, bipyramid3D]; ring

private lemma coneDet_bipyramid_4 (x : EuclideanSpace ℝ (Fin 3)) :
    coneDet bipyramidCycle x 4 =
      2 * Real.sqrt 3 + 2 * Real.sqrt 3 * x 0 + 2 * Real.sqrt 3 * x 2 := by
  rw [coneDet_def, Matrix.det_fin_three]
  simp only [coneEdgeMatrix_apply]
  simp [bipyramidCycle, bipyramid3D]; ring

private lemma coneDet_bipyramid_5 (x : EuclideanSpace ℝ (Fin 3)) :
    coneDet bipyramidCycle x 5 =
      2 * Real.sqrt 3 - Real.sqrt 3 * x 0 + 3 * x 1 + 2 * Real.sqrt 3 * x 2 := by
  rw [coneDet_def, Matrix.det_fin_three]
  simp only [coneEdgeMatrix_apply]
  simp [bipyramidCycle, bipyramid3D]; ring

private lemma bipyramid_hconv (i : Fin 5) (k : Fin bipyramidCycle.numFacets) :
    0 ≤ coneDet bipyramidCycle (bipyramid3D i) k := by
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h0 : ∀ j : Fin 5, 0 ≤ coneDet bipyramidCycle (bipyramid3D j) 0 := fun j ↦ by
    rw [coneDet_bipyramid_0]; (fin_cases j <;> simp [bipyramid3D]); all_goals linarith
  have h1 : ∀ j : Fin 5, 0 ≤ coneDet bipyramidCycle (bipyramid3D j) 1 := fun j ↦ by
    rw [coneDet_bipyramid_1]; (fin_cases j <;> simp [bipyramid3D]); linarith
  have h2 : ∀ j : Fin 5, 0 ≤ coneDet bipyramidCycle (bipyramid3D j) 2 := fun j ↦ by
    rw [coneDet_bipyramid_2]; (fin_cases j <;> simp [bipyramid3D]); all_goals linarith
  have h3 : ∀ j : Fin 5, 0 ≤ coneDet bipyramidCycle (bipyramid3D j) 3 := fun j ↦ by
    rw [coneDet_bipyramid_3]; (fin_cases j <;> simp [bipyramid3D]); all_goals linarith
  have h4 : ∀ j : Fin 5, 0 ≤ coneDet bipyramidCycle (bipyramid3D j) 4 := fun j ↦ by
    rw [coneDet_bipyramid_4]; (fin_cases j <;> simp [bipyramid3D]); linarith
  have h5 : ∀ j : Fin 5, 0 ≤ coneDet bipyramidCycle (bipyramid3D j) 5 := fun j ↦ by
    rw [coneDet_bipyramid_5]; (fin_cases j <;> simp [bipyramid3D]); all_goals linarith
  fin_cases k
  · exact h0 i
  · exact h1 i
  · exact h2 i
  · exact h3 i
  · exact h4 i
  · exact h5 i

private lemma bipyramid_hconn : IsConnectedCycle bipyramidCycle := by
  have hadj : ∀ a b : Fin bipyramidCycle.numFacets,
      (∃ r : Fin 3, (bipyramidCycle.partner (a, r)).1 = b) →
      Relation.ReflTransGen (fun u v ↦ ∃ r : Fin 3, (bipyramidCycle.partner (u, r)).1 = v) a b :=
    fun _ _ h ↦ Relation.ReflTransGen.single h
  have h01 := hadj 0 1 ⟨0, by decide⟩
  have h12 := hadj 1 2 ⟨0, by decide⟩
  have h03 := hadj 0 3 ⟨2, by decide⟩
  have h14 := hadj 1 4 ⟨2, by decide⟩
  have h25 := hadj 2 5 ⟨2, by decide⟩
  have h10 := hadj 1 0 ⟨1, by decide⟩
  have h21 := hadj 2 1 ⟨1, by decide⟩
  have h30 := hadj 3 0 ⟨2, by decide⟩
  have h41 := hadj 4 1 ⟨2, by decide⟩
  have h52 := hadj 5 2 ⟨2, by decide⟩
  have hfrom0 : ∀ k : Fin bipyramidCycle.numFacets, Relation.ReflTransGen
      (fun u v ↦ ∃ r : Fin 3, (bipyramidCycle.partner (u, r)).1 = v) 0 k := fun k ↦ by
    fin_cases k
    · exact Relation.ReflTransGen.refl
    · exact h01
    · exact h01.trans h12
    · exact h03
    · exact h01.trans h14
    · exact (h01.trans h12).trans h25
  have hto0 : ∀ k : Fin bipyramidCycle.numFacets, Relation.ReflTransGen
      (fun u v ↦ ∃ r : Fin 3, (bipyramidCycle.partner (u, r)).1 = v) k 0 := fun k ↦ by
    fin_cases k
    · exact Relation.ReflTransGen.refl
    · exact h10
    · exact h21.trans h10
    · exact h30
    · exact h41.trans h10
    · exact h52.trans (h21.trans h10)
  rw [isConnectedCycle_iff]
  intro k₁ k₂
  exact (hto0 k₁).trans (hfrom0 k₂)

private lemma bipyramid_hker :
    polytopeKernel bipyramidCycle ⊆ convexHull ℝ (Set.range bipyramid3D) := by
  intro x hx
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hdet_pos : ∀ k : Fin bipyramidCycle.numFacets, 0 < coneDet bipyramidCycle x k :=
    mem_polytopeKernel_iff.mp hx
  have hmem_of : ∀ (w : Fin 5 → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∑ i, w i • bipyramid3D i = x → x ∈ convexHull ℝ (Set.range bipyramid3D) :=
    fun w hw_nn hw_sum hw_pt ↦ by
      rw [← hw_pt]
      exact (convex_convexHull ℝ (Set.range bipyramid3D)).sum_mem
        (fun i _ ↦ hw_nn i) hw_sum
        (fun i _ ↦ subset_convexHull ℝ (Set.range bipyramid3D) (Set.mem_range_self i))
  rcases le_total 0 (x 2) with hx2 | hx2
  · let w : Fin 5 → ℝ :=
      ![coneDet bipyramidCycle x 1 / (6 * Real.sqrt 3),
        coneDet bipyramidCycle x 2 / (6 * Real.sqrt 3),
        coneDet bipyramidCycle x 0 / (6 * Real.sqrt 3), x 2, 0]
    refine hmem_of w (fun i ↦ ?_) ?_ ?_
    · fin_cases i
      · exact div_nonneg (hdet_pos 1).le (by positivity)
      · exact div_nonneg (hdet_pos 2).le (by positivity)
      · exact div_nonneg (hdet_pos 0).le (by positivity)
      · exact hx2
      · exact le_rfl
    · rw [Fin.sum_univ_five]
      dsimp [w]
      rw [coneDet_bipyramid_1, coneDet_bipyramid_2, coneDet_bipyramid_0]
      field_simp [hs3_ne]
      ring
    · ext c
      change (∑ i : Fin 5, w i • bipyramid3D i) c = x c
      rw [Fin.sum_univ_five]
      dsimp [w]
      rw [coneDet_bipyramid_1, coneDet_bipyramid_2, coneDet_bipyramid_0]
      fin_cases c
      · simp [bipyramid3D]; field_simp [hs3_ne]; ring
      · simp [bipyramid3D]; field_simp [hs3_ne]; ring
      · simp [bipyramid3D]
  · let w : Fin 5 → ℝ :=
      ![coneDet bipyramidCycle x 4 / (6 * Real.sqrt 3),
        coneDet bipyramidCycle x 5 / (6 * Real.sqrt 3),
        coneDet bipyramidCycle x 3 / (6 * Real.sqrt 3), 0, -x 2]
    refine hmem_of w (fun i ↦ ?_) ?_ ?_
    · fin_cases i
      · exact div_nonneg (hdet_pos 4).le (by positivity)
      · exact div_nonneg (hdet_pos 5).le (by positivity)
      · exact div_nonneg (hdet_pos 3).le (by positivity)
      · exact le_rfl
      · dsimp [w]; linarith
    · rw [Fin.sum_univ_five]
      dsimp [w]
      rw [coneDet_bipyramid_4, coneDet_bipyramid_5, coneDet_bipyramid_3]
      field_simp [hs3_ne]
      ring
    · ext c
      change (∑ i : Fin 5, w i • bipyramid3D i) c = x c
      rw [Fin.sum_univ_five]
      dsimp [w]
      rw [coneDet_bipyramid_4, coneDet_bipyramid_5, coneDet_bipyramid_3]
      fin_cases c
      · simp [bipyramid3D]; field_simp [hs3_ne]; ring
      · simp [bipyramid3D]; field_simp [hs3_ne]; ring
      · simp [bipyramid3D]

private lemma bipyramid_hused (i : Fin 5) :
    ∃ k : Fin bipyramidCycle.numFacets, i ∈ Set.range (bipyramidCycle.facets k) := by
  fin_cases i
  · exact ⟨0, 0, rfl⟩
  · exact ⟨0, 1, rfl⟩
  · exact ⟨1, 1, rfl⟩
  · exact ⟨0, 2, rfl⟩
  · exact ⟨3, 2, rfl⟩

/-- Non-vacuity witness showing that `bipyramidCycle` satisfies all hypotheses of the
general-dimension strict convexity theorem `strictConvexOn_optStarPolytopeEnergy`. -/
theorem strictConvexOn_bipyramid {f : Fin 5 → ℝ}
    (hf : WithLp.toLp 2 f ∉ affineSubspaceHD 3 bipyramid3D) :
    StrictConvexOn ℝ (polytopeKernel bipyramidCycle)
      (fun x ↦ optStarPolytopeEnergy bipyramidCycle x f) :=
  strictConvexOn_optStarPolytopeEnergy bipyramidCycle affineSpan_bipyramid3D
    bipyramid_hconv bipyramid_hconn bipyramid_hker bipyramid_hused hf

end Papers.arxiv_2609_00917

