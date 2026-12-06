module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.RadialProjection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2608_10476.CurveProjections
public import Papers.arxiv_2608_10476.Defs
public import Papers.arxiv_2608_10476.FoldStability

import PaperLib.Topology.MetricSpace.BiLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2608_10476.DifferentialGeometry

/-!
# Pinned Distances and Planar Radial Projections

This module formalizes the two motivating projection families of `arXiv:2608.10476v1`:
Euclidean pinned distances (`sec:pinneddistances-examples`) and planar radial projections
(`sec:radialprojections-examples`), using `EuclideanSpace.radialProj` from
`PaperLib.MeasureTheory.RadialProjection.Basic`.

## Main declarations

- `pinnedSqDist`, `pinnedDist`, `pinnedSqDist_contDiff`, `pinnedSqDist_joint_contDiff`:
  pinned distance and squared-distance functions and smoothness.
- `exists_unit_normal_vectorSpan`, `pinnedSqDist_jacobianDet`, `pinnedSqDist_criticalSet`,
  `pinnedSqDist_tangentSubspace`, `pinnedSqDist_isCriticalHypersurface`,
  `pinnedSqDist_isTangentialImmersionOn`, `pinnedSqDist_isFoldNondegenerate`,
  `pinnedSqDist_isAdmissible`: critical geometry, fold non-degeneracy, and admissibility of
  affinely independent pinned squared distances (`prop:pinneddistanceadmissible-examples`).
- `hausdorffMeasure_pinnedDist_pos_iff_pinnedSqDist`,
  `badParameters_pinnedDist_eq_pinnedSqDist`, `pinnedDist_finiteWitness`,
  `pinnedDist_badSet_subset_affineSubspace`: countable localization, finite witnesses, and
  `(d - 2)` exceptional-pin bound (`cor:pinneddistancefinitewitness-examples`).
- `isOpen_affineIndependent_fin`, `stablePinnedDistWitnesses`: openness of affine
  independence and global stable witness neighbourhoods
  (`cor:stablepinneddistancewitnesses-examples`).
- `IsRadialAngleLiftOn`, `exists_isRadialAngleLiftOn`,
  `exists_common_radialAngleLiftOn`, `fderiv_isRadialAngleLiftOn`: planar radial projections,
  explicit `arctan` angle charts, and differentials.
- `radialAngle_jacobianDet`, `radialAngle_criticalSetOn`,
  `radialAngle_isCriticalHypersurfaceOn`, `radialAngle_tangentialRank_zero`,
  `radialAngle_not_isTangentialImmersionOn`, `radialAngle_not_isFoldNondegenerateAt`:
  critical-line failure of tangential immersion and fold non-degeneracy
  (`prop:radialprojectioncriticalgeometry-examples`).
- `radialProj_image_subset_pair_of_subset_affineSpan`,
  `radialProj_hausdorffMeasure_zero_of_subset_affineSpan`,
  `radialProj_goodWitness_of_pos_sdiff_affineSpan`, `stableRadialWitnesses`: stable radial
  witnesses away from the critical line (`prop:stableradialwitnesses-examples`) and sharp
  collinear dichotomy.

## Source correspondence

- `main.tex:307–430` (`prop:pinneddistanceadmissible-examples`,
  `eq:pinneddistancerowreduction-examples`, `eq:pinneddistancejacobian-examples`).
- `main.tex:434–460` (`cor:pinneddistancefinitewitness-examples`).
- `main.tex:462–500` (`cor:stablepinneddistancewitnesses-examples`).
- `main.tex:502–588` (`prop:radialprojectioncriticalgeometry-examples`,
  `eq:radialprojectionjacobian-examples`).
- `main.tex:592–635` (`prop:stableradialwitnesses-examples`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold NNReal Real RealInnerProductSpace Topology

/-! ### Section 2: Pinned distances and squared distances -/

section PinnedDistances

/-- The **pinned squared-distance function** `φ_p(x) = ‖x - p‖ ^ 2` on `Euc d`. -/
noncomputable def pinnedSqDist {d : ℕ} (p x : Euc d) : ℝ :=
  ‖x - p‖ ^ 2

theorem pinnedSqDist_def {d : ℕ} (p x : Euc d) :
    pinnedSqDist p x = ‖x - p‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem pinnedSqDist_apply {d : ℕ} (p x : Euc d) :
    pinnedSqDist p x = ‖x - p‖ ^ 2 :=
  rfl

/-- The **pinned distance function** `d_p(x) = ‖x - p‖` on `Euc d`. -/
noncomputable def pinnedDist {d : ℕ} (p x : Euc d) : ℝ :=
  ‖x - p‖

theorem pinnedDist_def {d : ℕ} (p x : Euc d) :
    pinnedDist p x = ‖x - p‖ :=
  rfl

@[simp, grind =]
theorem pinnedDist_apply {d : ℕ} (p x : Euc d) :
    pinnedDist p x = ‖x - p‖ :=
  rfl

/-- Joint `C^∞` regularity of `(p, x) ↦ pinnedSqDist p x` on `Euc d × Euc d`. -/
theorem pinnedSqDist_joint_contDiff {d : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun q : Euc d × Euc d => pinnedSqDist q.1 q.2) := by
  have hfun : (fun q : Euc d × Euc d => pinnedSqDist q.1 q.2) =
      fun q => ⟪q.2 - q.1, q.2 - q.1⟫ :=
    funext fun q => (real_inner_self_eq_norm_sq (q.2 - q.1)).symm
  rw [hfun]
  exact (contDiff_snd.sub contDiff_fst).inner ℝ (contDiff_snd.sub contDiff_fst)

/-- Smoothness (`C^∞`) of `pinnedSqDist p` for any pin `p : Euc d`. -/
theorem pinnedSqDist_contDiff {d : ℕ} (p : Euc d) :
    ContDiff ℝ (⊤ : ℕ∞ω) (pinnedSqDist p) := by
  have hfun : pinnedSqDist p = fun x => ⟪x - p, x - p⟫ :=
    funext fun x => (real_inner_self_eq_norm_sq (x - p)).symm
  rw [hfun]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

private lemma hasFDerivAt_pinnedSqDist {d : ℕ} (p x : Euc d) :
    HasFDerivAt (pinnedSqDist p) ((2 : ℝ) • innerSL ℝ (x - p)) x := by
  have hfun : pinnedSqDist p = fun y => ‖y - p‖ ^ 2 := funext (pinnedSqDist_apply p)
  rw [hfun]
  exact (((hasFDerivAt_id x).sub_const p).norm_sq).congr_fderiv (by ext v; simp)

private lemma fderiv_pinnedSqDist {d : ℕ} (p x : Euc d) :
    fderiv ℝ (pinnedSqDist p) x = (2 : ℝ) • innerSL ℝ (x - p) :=
  (hasFDerivAt_pinnedSqDist p x).fderiv

private lemma finrank_vectorSpan_fin {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = d - 1 :=
  hp.finrank_vectorSpan (by rw [Fintype.card_fin]; omega)

private lemma span_vsub_left_eq_vectorSpan {d : ℕ} (hd : 1 ≤ d) (p : Fin d → Euc d) :
    Submodule.span ℝ (Set.range fun j : {j : Fin d // j ≠ ⟨0, hd⟩} => p ⟨0, hd⟩ - p j.1) =
      vectorSpan ℝ (Set.range p) := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i₀) (Set.mem_range_self j.1)
  · rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have hmem : ∀ k : Fin d, p i₀ - p k ∈
        Submodule.span ℝ (Set.range fun r : {r : Fin d // r ≠ i₀} => p i₀ - p r.1) := fun k => by
      by_cases hk : k = i₀
      · subst hk; rw [sub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, show p i - p j = (p i₀ - p j) - (p i₀ - p i) by abel]
    exact Submodule.sub_mem _ (hmem j) (hmem i)

private lemma orthogonal_span_singleton_eq_vectorSpan {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) {n : Euc d} (hn_norm : ‖n‖ = 1)
    (hn_orth : ∀ v ∈ vectorSpan ℝ (Set.range p), ⟪v, n⟫ = 0) :
    (Submodule.span ℝ {n})ᗮ = vectorSpan ℝ (Set.range p) := by
  let L := vectorSpan ℝ (Set.range p)
  have hn_mem : n ∈ Lᗮ := (Submodule.mem_orthogonal L n).mpr hn_orth
  have hsum := Submodule.finrank_add_finrank_orthogonal L
  rw [finrank_vectorSpan_fin hd hp, finrank_euclideanSpace_fin] at hsum
  have hn_ne : n ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn_norm; norm_num at hn_norm
  have hsp_eq : Submodule.span ℝ {n} = Lᗮ := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn_mem))
    (by rw [finrank_span_singleton hn_ne]; omega)
  rw [hsp_eq, Submodule.orthogonal_orthogonal]

private lemma mem_affineSpan_iff_inner_normal_eq_zero {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) {n : Euc d} (hn_norm : ‖n‖ = 1)
    (hn_orth : ∀ v ∈ vectorSpan ℝ (Set.range p), ⟪v, n⟫ = 0) (x : Euc d) :
    x ∈ affineSpan ℝ (Set.range p) ↔ ⟪x - p ⟨0, hd⟩, n⟫ = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hmem0 : p i₀ ∈ affineSpan ℝ (Set.range p) :=
    subset_affineSpan ℝ (Set.range p) (Set.mem_range_self i₀)
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hmem0, direction_affineSpan,
    ← orthogonal_span_singleton_eq_vectorSpan hd hp hn_norm hn_orth,
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  rfl

/-- Existence of a unit normal vector `n` orthogonal to `vectorSpan ℝ (Set.range p)` for any
affinely independent `d`-tuple in `Euc d` (`1 ≤ d`). -/
theorem exists_unit_normal_vectorSpan {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) :
    ∃ n : Euc d, ‖n‖ = 1 ∧ ∀ v ∈ vectorSpan ℝ (Set.range p), ⟪v, n⟫ = 0 := by
  let L := vectorSpan ℝ (Set.range p)
  have hsum := Submodule.finrank_add_finrank_orthogonal L
  rw [finrank_vectorSpan_fin hd hp, finrank_euclideanSpace_fin] at hsum
  have hbot : Lᗮ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hsum; omega
  obtain ⟨n₀, hn₀, hn₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hn₀_pos : ‖n₀‖ ≠ 0 := norm_ne_zero_iff.mpr hn₀_ne
  refine ⟨‖n₀‖⁻¹ • n₀, ?_, (Submodule.mem_orthogonal L _).mp (Lᗮ.smul_mem _ hn₀)⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn₀_pos]

private lemma sum_subtype_ne_eq_sum_erase {M : Type*} [AddCommMonoid M] {d : ℕ} (i₀ : Fin d)
    (f : Fin d → M) :
    (∑ k : {k : Fin d // k ≠ i₀}, f k.1) = ∑ k ∈ Finset.univ.erase i₀, f k := by
  rw [← Finset.sum_coe_sort (Finset.univ.erase i₀)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun _ => rfl

/-- **Jacobian Determinant of Pinned Squared Distances (`eq:pinneddistancejacobian-examples`)**:
for an affinely independent `d`-tuple of pins (`1 ≤ d`) with unit normal `n` to
`vectorSpan ℝ (Set.range p)`,
`jacobianDet (fun j => pinnedSqDist (p j)) x = c * ⟪x - p ⟨0, hd⟩, n⟫` for some `c ≠ 0`. -/
theorem pinnedSqDist_jacobianDet {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) {n : Euc d} (hn_norm : ‖n‖ = 1)
    (hn_orth : ∀ v ∈ vectorSpan ℝ (Set.range p), ⟪v, n⟫ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      ∀ x : Euc d, jacobianDet (fun j => pinnedSqDist (p j)) x = c * ⟪x - p ⟨0, hd⟩, n⟫ := by
  classical
  let φ : Fin d → Euc d → ℝ := fun j => pinnedSqDist (p j)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let i₀ : Fin d := ⟨0, hd⟩
  let U : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i k => (if i = k then 1 else 0) - if i ≠ i₀ ∧ k = i₀ then 1 else 0
  have hU_low : U.IsLowerTriangular := fun i j hij => by
    have hij' : i.1 < j.1 := hij
    have hj0 : j ≠ i₀ := fun h => by subst h; exact Nat.not_lt_zero i.1 hij'
    have hij_ne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl i.1 hij'
    simp [U, hij_ne, hj0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_low]; simp [U]
  let v : Fin d → Euc d := fun i => if i = i₀ then (2 : ℝ) • n else (2 : ℝ) • (p i₀ - p i)
  let C : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => ⟪v i, e j⟫
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have ha0 : a i₀ = 0 := by
      have h0 : ⟪∑ k, a k • v k, n⟫ = 0 := by rw [ha, inner_zero_left]
      rw [sum_inner] at h0
      have hsum : ∑ k, ⟪a k • v k, n⟫ = 2 * a i₀ := by
        refine (Finset.sum_eq_single i₀ (fun k _ hk => ?_) (by simp)).trans ?_
        · have hk_orth : ⟪p i₀ - p k, n⟫ = 0 := hn_orth _ (by
            rw [← vsub_eq_sub]
            exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i₀) (Set.mem_range_self k))
          simp [v, hk, real_inner_smul_left, hk_orth]
        · simp [v, real_inner_smul_left, hn_norm]; ring
      linarith
    by_cases hi : i = i₀
    · exact hi ▸ ha0
    · have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p i₀).mp hp
      have hsub : ∑ k : {k : Fin d // k ≠ i₀}, (-2 * a k.1) • (p k.1 - p i₀) = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun k => a k • v k) (Finset.mem_univ i₀)
        rw [ha, ha0, zero_smul, zero_add] at hsplit
        rw [sum_subtype_ne_eq_sum_erase i₀ (fun k => (-2 * a k) • (p k - p i₀)), ← hsplit]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [v, Finset.ne_of_mem_erase hk, ↓reduceIte, smul_sub]; module
      have hzero := (Fintype.linearIndependent_iff.mp hli) (fun k => -2 * a k.1) hsub ⟨i, hi⟩
      linarith
  have hC_det : C.det ≠ 0 := by
    let iso := EuclideanSpace.equiv (Fin d) ℝ
    have hCrow : C.row = iso ∘ v := by
      ext i j
      simp [Matrix.row, C, iso, e, EuclideanSpace.basisFun_apply, PiLp.inner_apply,
        PiLp.single_apply]
    have hli_row : LinearIndependent ℝ C.row := by
      rw [hCrow, Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : ∑ k, c k • v k = 0 := iso.injective <| by
        simpa only [map_sum, map_smul, map_zero, Function.comp_apply] using hc
      exact (Fintype.linearIndependent_iff.mp hv_li) c h0 i
    rw [ne_eq, ← Matrix.exists_vecMul_eq_zero_iff]
    rintro ⟨w, hw0, hw⟩
    apply hw0
    ext i
    exact (Fintype.linearIndependent_iff.mp hli_row) w
      (by ext j; simpa [Matrix.vecMul, dotProduct] using congrFun hw j) i
  refine ⟨C.det, hC_det, fun x => ?_⟩
  have hdiff : ∀ j, DifferentiableAt ℝ (φ j) x :=
    fun j => (hasFDerivAt_pinnedSqDist (p j) x).differentiableAt
  rw [jacobianDet_eq_det_fderiv hdiff]
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => fderiv ℝ (φ i) x (e j)
  have hA_eq (i j : Fin d) : A i j = 2 * ⟪x - p i, e j⟫ := by
    simp only [A, φ, fderiv_pinnedSqDist, smul_apply, innerSL_apply_apply, Matrix.of_apply,
      smul_eq_mul]
  let B : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j => if i = i₀ then 2 * ⟪x - p i₀, e j⟫ else 2 * ⟪p i₀ - p i, e j⟫
  have hUA : U * A = B := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, U, sub_mul, one_mul, zero_mul, ite_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hi : i = i₀
    · simp [hi, B, hA_eq]
    · have hs : (∑ k : Fin d, if i ≠ i₀ ∧ k = i₀ then A k j else 0) = A i₀ j := by
        simp [hi, Finset.sum_ite_eq']
      rw [hs]
      simp only [B, Matrix.of_apply, hi, ↓reduceIte, hA_eq, ← mul_sub, ← inner_sub_left]
      congr 2; abel
  have hAdet : A.det = B.det := by
    rw [← one_mul A.det, ← hU_det, ← Matrix.det_mul, hUA]
  let w : Euc d := (x - p i₀) - ⟪x - p i₀, n⟫ • n
  have hw_mem : w ∈ vectorSpan ℝ (Set.range p) := by
    rw [← orthogonal_span_singleton_eq_vectorSpan hd hp hn_norm hn_orth,
      Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [w, inner_sub_left, real_inner_smul_left, hn_norm]
  rw [← span_vsub_left_eq_vectorSpan hd p, Submodule.mem_span_range_iff_exists_fun] at hw_mem
  obtain ⟨a, ha⟩ := hw_mem
  let a' : Fin d → ℝ := fun i => if h : i = i₀ then 0 else a ⟨i, h⟩
  have ha'0 : a' i₀ = 0 := by simp [a']
  have hx_decomp : x - p i₀ =
      ⟪x - p i₀, n⟫ • n + ∑ i ∈ Finset.univ.erase i₀, a' i • (p i₀ - p i) := by
    have hsum_eq : ∑ i ∈ Finset.univ.erase i₀, a' i • (p i₀ - p i) = w := by
      rw [← sum_subtype_ne_eq_sum_erase i₀ (fun i => a' i • (p i₀ - p i)), ← ha]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [a', k.2, ↓reduceDIte]; rfl
    rw [hsum_eq]; simp [w]
  have hsum_erase : ∑ i : Fin d, a' i • (p i₀ - p i) =
      ∑ i ∈ Finset.univ.erase i₀, a' i • (p i₀ - p i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ha'0, zero_smul, zero_add]
  have hB_eq_C : B = C.updateRow i₀
      (⟪x - p i₀, n⟫ • C i₀ + ∑ i : Fin d, a' i • C i) := by
    ext i j
    by_cases hi : i = i₀
    · subst hi
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, B, Matrix.of_apply, ↓reduceIte, C]
      have hvec : (2 : ℝ) • (x - p i₀) =
          ⟪x - p i₀, n⟫ • v i₀ + ∑ k : Fin d, a' k • v k := by
        conv_lhs => rw [hx_decomp, ← hsum_erase]
        rw [smul_add, smul_comm, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i₀
        · subst hk; simp [ha'0]
        · simp only [v, hk, ↓reduceIte]; rw [smul_comm]
      rw [← real_inner_smul_left, hvec, inner_add_left, real_inner_smul_left, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left]
    · simp [B, C, v, hi, real_inner_smul_left]
  change A.det = C.det * ⟪x - p i₀, n⟫
  rw [hAdet, hB_eq_C, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, Matrix.det_updateRow_sum, ha'0, zero_smul, add_zero, mul_comm]

/-- **Critical Set of Pinned Squared Distances (`prop:pinneddistanceadmissible-examples`)**:
`criticalSet (fun j => pinnedSqDist (p j)) = affineSpan ℝ (Set.range p)`. -/
theorem pinnedSqDist_criticalSet {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) :
    criticalSet (fun j => pinnedSqDist (p j)) = (affineSpan ℝ (Set.range p) : Set (Euc d)) := by
  obtain ⟨n, hn_norm, hn_orth⟩ := exists_unit_normal_vectorSpan hd hp
  obtain ⟨c, hc, hdet⟩ := pinnedSqDist_jacobianDet hd hp hn_norm hn_orth
  ext x
  rw [mem_criticalSet_iff_jacobianDet_eq_zero hd, hdet x, mul_eq_zero, or_iff_right hc,
    SetLike.mem_coe, mem_affineSpan_iff_inner_normal_eq_zero hd hp hn_norm hn_orth x]

private lemma pinnedSqDist_submanifold_and_tangent {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 (d - 1)
        (affineSpan ℝ (Set.range p) : Set (Euc d)) ∧
      ∀ x ∈ (affineSpan ℝ (Set.range p) : Set (Euc d)),
        tangentSubspace (affineSpan ℝ (Set.range p) : Set (Euc d)) x =
          vectorSpan ℝ (Set.range p) := by
  obtain ⟨n, hn_norm, hn_orth⟩ := exists_unit_normal_vectorSpan hd hp
  let i₀ : Fin d := ⟨0, hd⟩
  let J : Euc d → ℝ := fun x => ⟪x - p i₀, n⟫
  have hJ_cd : ContDiff ℝ 1 J := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hJ_fd : ∀ y : Euc d, fderiv ℝ J y = innerSL ℝ n := fun y =>
    (((hasFDerivAt_id y).sub_const (p i₀)).inner ℝ (hasFDerivAt_const n y)).fderiv.trans
      (by ext v; simp [real_inner_comm])
  have hJ_reg : ∀ y ∈ {z ∈ (Set.univ : Set (Euc d)) | J z = 0}, fderiv ℝ J y ≠ 0 :=
    fun y _ h0 => by
      have h1 := congrArg (fun L : Euc d →L[ℝ] ℝ => L n) h0
      rw [hJ_fd y] at h1
      simp [hn_norm] at h1
  obtain ⟨hsub, htan⟩ := regularLevelSet_submanifold_on hd isOpen_univ hJ_cd.contDiffOn hJ_reg
  have hset : {z ∈ (Set.univ : Set (Euc d)) | J z = 0} =
      (affineSpan ℝ (Set.range p) : Set (Euc d)) := by
    ext x
    simp only [mem_univ, true_and, mem_ofPred_eq, SetLike.mem_coe]
    exact (mem_affineSpan_iff_inner_normal_eq_zero hd hp hn_norm hn_orth x).symm
  rw [hset] at hsub htan
  refine ⟨hsub, fun x hx => ?_⟩
  rw [htan x hx, hJ_fd x]
  have hker : LinearMap.ker (innerSL ℝ n).toLinearMap = (Submodule.span ℝ {n})ᗮ := by
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
  rw [hker, orthogonal_span_singleton_eq_vectorSpan hd hp hn_norm hn_orth]

/-- The intrinsic tangent space of `affineSpan ℝ (Set.range p)` at any point `x` in it equals
`vectorSpan ℝ (Set.range p)`. -/
theorem pinnedSqDist_tangentSubspace {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) {x : Euc d}
    (hx : x ∈ (affineSpan ℝ (Set.range p) : Set (Euc d))) :
    tangentSubspace (affineSpan ℝ (Set.range p) : Set (Euc d)) x = vectorSpan ℝ (Set.range p) :=
  (pinnedSqDist_submanifold_and_tangent hd hp).2 x hx

/-- **Critical-Hypersurface Property of Pinned Squared Distances
(`prop:pinneddistanceadmissible-examples`)**. -/
theorem pinnedSqDist_isCriticalHypersurface {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) :
    IsCriticalHypersurface (fun j => pinnedSqDist (p j))
      (affineSpan ℝ (Set.range p) : Set (Euc d)) :=
  isCriticalHypersurface_iff.2
    ⟨(pinnedSqDist_submanifold_and_tangent hd hp).1, pinnedSqDist_criticalSet hd hp ▸ Subset.rfl⟩

/-- **Tangential-Immersion Property of Pinned Squared Distances
(`prop:pinneddistanceadmissible-examples`)**. -/
theorem pinnedSqDist_isTangentialImmersionOn {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) :
    IsTangentialImmersionOn (fun j => pinnedSqDist (p j))
      (affineSpan ℝ (Set.range p) : Set (Euc d)) := by
  rw [isTangentialImmersionOn_iff]
  intro x hx
  let T := (fderiv ℝ (canonicalEncoding (fun j => pinnedSqDist (p j))) x).toLinearMap.domRestrict
    (tangentSubspace (affineSpan ℝ (Set.range p) : Set (Euc d)) x)
  have hT : tangentSubspace (affineSpan ℝ (Set.range p) : Set (Euc d)) x =
      vectorSpan ℝ (Set.range p) := pinnedSqDist_tangentSubspace hd hp hx
  have hker : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hTv
    apply Subtype.ext
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe] at hTv
    change v = 0
    have hdiff : ∀ j, DifferentiableAt ℝ (pinnedSqDist (p j)) x :=
      fun j => (hasFDerivAt_pinnedSqDist (p j) x).differentiableAt
    have hinner_eq : ∀ j : Fin d, ⟪x - p j, v⟫ = 0 := fun j => by
      have hj := congrFun (congrArg WithLp.ofLp hTv) j
      change fderiv ℝ (canonicalEncoding (fun i => pinnedSqDist (p i))) x v j = 0 at hj
      rw [fderiv_canonicalEncoding_apply hdiff j, fderiv_pinnedSqDist] at hj
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at hj
      linarith
    let i₀ : Fin d := ⟨0, hd⟩
    have hvL : v ∈ vectorSpan ℝ (Set.range p) := hT ▸ hv
    rw [← span_vsub_left_eq_vectorSpan hd p, Submodule.mem_span_range_iff_exists_fun] at hvL
    obtain ⟨c, hc⟩ := hvL
    refine (inner_self_eq_zero (𝕜 := ℝ) (E := Euc d)).mp ?_
    calc ⟪v, v⟫ = ⟪∑ j, c j • (p i₀ - p j.1), v⟫ := by rw [hc]
      _ = ∑ j, c j * ⟪p i₀ - p j.1, v⟫ := by simp only [sum_inner, real_inner_smul_left]
      _ = 0 := Finset.sum_eq_zero fun j _ => by
        rw [show p i₀ - p j.1 = (x - p j.1) - (x - p i₀) by abel, inner_sub_left,
          hinner_eq j.1, hinner_eq i₀, sub_zero, mul_zero]
  have hsum := LinearMap.finrank_range_add_finrank_ker T
  rw [hker, finrank_bot, add_zero] at hsum
  exact hsum.trans (hT ▸ finrank_vectorSpan_fin hd hp)

/-- **Fold Non-Degeneracy of Pinned Squared Distances
(`prop:pinneddistanceadmissible-examples`)**. -/
theorem pinnedSqDist_isFoldNondegenerate {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) :
    IsFoldNondegenerateOn Set.univ (fun j => pinnedSqDist (p j)) := by
  rw [isFoldNondegenerateOn_iff]
  obtain ⟨n, hn_norm, hn_orth⟩ := exists_unit_normal_vectorSpan hd hp
  obtain ⟨c, hc, hdet⟩ := pinnedSqDist_jacobianDet hd hp hn_norm hn_orth
  let φ : Fin d → Euc d → ℝ := fun j => pinnedSqDist (p j)
  let M : Set (Euc d) := affineSpan ℝ (Set.range p)
  have hcrit_eq : criticalSet φ = M := pinnedSqDist_criticalSet hd hp
  have htan := pinnedSqDist_isTangentialImmersionOn hd hp
  intro x ⟨_, hxC⟩
  have hxM : x ∈ M := hcrit_eq ▸ hxC
  have hdom_rk : Module.finrank ℝ (LinearMap.range
      ((fderiv ℝ (canonicalEncoding φ) x).toLinearMap.domRestrict (tangentSubspace M x))) =
      d - 1 := isTangentialImmersionOn_iff.mp htan x hxM
  have hrk_ge : d - 1 ≤
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) :=
    hdom_rk ▸ Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact ⟨v.1, rfl⟩)
  rw [isFoldNondegenerateAt_iff]
  refine ⟨le_antisymm (mem_criticalSet_iff.mp hxC) hrk_ge, fun v hv_ker hv0 hzero => ?_⟩
  have hdJ : fderiv ℝ (jacobianDet φ) x = c • innerSL ℝ n := by
    rw [show jacobianDet φ = fun y => c * ⟪y - p ⟨0, hd⟩, n⟫ from funext hdet]
    have h1 := ((hasFDerivAt_id x).sub_const (p ⟨0, hd⟩)).inner ℝ (hasFDerivAt_const n x)
    exact ((h1.const_mul c).congr_fderiv (by ext w; simp [real_inner_comm])).fderiv
  rw [hdJ, smul_apply, innerSL_apply_apply, smul_eq_mul] at hzero
  have hvL : v ∈ vectorSpan ℝ (Set.range p) := by
    rw [← orthogonal_span_singleton_eq_vectorSpan hd hp hn_norm hn_orth,
      Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    exact (mul_eq_zero.mp hzero).resolve_left hc
  have hvT : v ∈ tangentSubspace M x := (pinnedSqDist_tangentSubspace hd hp hxM).symm ▸ hvL
  let T := (fderiv ℝ (canonicalEncoding φ) x).toLinearMap.domRestrict (tangentSubspace M x)
  have hkerT : LinearMap.ker T = ⊥ := by
    have hsum := LinearMap.finrank_range_add_finrank_ker T
    have hdimT : Module.finrank ℝ (tangentSubspace M x) = d - 1 := by
      rw [pinnedSqDist_tangentSubspace hd hp hxM, finrank_vectorSpan_fin hd hp]
    rw [hdom_rk, hdimT] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hv_mem : (⟨v, hvT⟩ : tangentSubspace M x) ∈ LinearMap.ker T := hv_ker
  rw [hkerT, Submodule.mem_bot] at hv_mem
  exact hv0 (congrArg Subtype.val hv_mem)

/-- **Admissibility of Pinned Squared Distances (`prop:pinneddistanceadmissible-examples`)**. -/
theorem pinnedSqDist_isAdmissible {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) :
    IsAdmissible (fun j => pinnedSqDist (p j)) :=
  isAdmissible_iff.mpr
    ⟨affineSpan ℝ (Set.range p), pinnedSqDist_isCriticalHypersurface hd hp,
      pinnedSqDist_isTangentialImmersionOn hd hp⟩

/-! ### Countable bi-Lipschitz localization between distance and squared distance -/

private lemma hausdorffMeasure_sq_image_eq_zero_iff {S : Set ℝ} (hS : ∀ t ∈ S, 0 ≤ t) :
    μH[1] S = 0 ↔ μH[1] ((fun t : ℝ => t ^ 2) '' S) = 0 := by
  let I : ℕ → Set ℝ := fun k => Icc (1 / (k + 1 : ℝ)) (k + 1 : ℝ)
  have hI_cov : Ioi (0 : ℝ) ⊆ ⋃ k : ℕ, I k := fun t ht => by
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt ht
    obtain ⟨k₂, hk₂⟩ := exists_nat_ge t
    refine mem_iUnion.mpr ⟨max k₁ k₂,
      le_trans (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left k₁ k₂))
        hk₁.le, hk₂.trans (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ _))⟩
  have hS_cov : S ⊆ {0} ∪ ⋃ k : ℕ, (S ∩ I k) := fun t ht => by
    rcases (hS t ht).eq_or_lt with rfl | ht_pos
    · exact Or.inl rfl
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (hI_cov ht_pos)
      exact Or.inr (mem_iUnion.mpr ⟨k, ht, hk⟩)
  have hSq_cov : (fun t : ℝ => t ^ 2) '' S ⊆
      {0} ∪ ⋃ k : ℕ, ((fun t : ℝ => t ^ 2) '' (S ∩ I k)) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases hS_cov ht with h0 | hk
    · rw [mem_singleton_iff.mp h0]; exact Or.inl (by norm_num)
    · obtain ⟨k, htk⟩ := mem_iUnion.mp hk
      exact Or.inr (mem_iUnion.mpr ⟨k, t, htk, rfl⟩)
  have hlip_sq (k : ℕ) : LipschitzOnWith (2 * ((k : ℝ≥0) + 1)) (fun t : ℝ => t ^ 2) (I k) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have hab0 : 0 ≤ a + b :=
      add_nonneg (le_trans (by positivity) ha.1) (le_trans (by positivity) hb.1)
    rw [Real.dist_eq, Real.dist_eq, show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul,
      abs_of_nonneg hab0]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [ha.2, hb.2]) (abs_nonneg _)
  have hlip_sqrt (k : ℕ) : LipschitzOnWith (((k : ℝ≥0) + 1) / 2) Real.sqrt
      ((fun t : ℝ => t ^ 2) '' (S ∩ I k)) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [Real.sqrt_sq (le_trans (by positivity) ha.2.1),
      Real.sqrt_sq (le_trans (by positivity) hb.2.1)]
    have hab_lo : 2 / ((k : ℝ) + 1) ≤ a + b := by
      have h := add_le_add ha.2.1 hb.2.1
      rwa [← add_div, one_add_one_eq_two] at h
    have hab_pos : 0 < a + b := lt_of_lt_of_le (by positivity) hab_lo
    have hsq : dist (a ^ 2) (b ^ 2) = (a + b) * dist a b := by
      rw [Real.dist_eq, Real.dist_eq, show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul,
        abs_of_nonneg hab_pos.le]
    rw [show dist a b = (a + b)⁻¹ * dist (a ^ 2) (b ^ 2) by
      rw [hsq, inv_mul_cancel_left₀ hab_pos.ne']]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    push_cast
    calc (a + b)⁻¹ ≤ (2 / ((k : ℝ) + 1))⁻¹ := inv_anti₀ (by positivity) hab_lo
      _ = ((k : ℝ) + 1) / 2 := by rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hzero0 : μH[1] ({0} : Set ℝ) = 0 := by
    rw [MeasureTheory.hausdorffMeasure_real, Real.volume_singleton]
  constructor
  · intro hS0
    refine measure_mono_null hSq_cov (measure_union_null hzero0 (measure_iUnion_null fun k => ?_))
    have hle := ((hlip_sq k).mono (inter_subset_right : S ∩ I k ⊆ I k)).hausdorffMeasure_image_le
      zero_le_one
    rw [measure_mono_null inter_subset_left hS0, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  · intro hSq0
    refine measure_mono_null hS_cov (measure_union_null hzero0 (measure_iUnion_null fun k => ?_))
    have himg : Real.sqrt '' ((fun t : ℝ => t ^ 2) '' (S ∩ I k)) = S ∩ I k := by
      ext t
      simp only [mem_image, mem_inter_iff, exists_exists_and_eq_and]
      exact ⟨fun ⟨a, ha, h⟩ =>
        h ▸ by rw [Real.sqrt_sq (le_trans (by positivity) ha.2.1)]; exact ha,
        fun ht => ⟨t, ht, Real.sqrt_sq (le_trans (by positivity) ht.2.1)⟩⟩
    have hle := (hlip_sqrt k).hausdorffMeasure_image_le zero_le_one
    rw [himg, measure_mono_null (image_mono inter_subset_left) hSq0, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle

/-- **Countable Bi-Lipschitz Localization (`cor:pinneddistancefinitewitness-examples`)**:
`0 < μH[1] (pinnedDist p '' E) ↔ 0 < μH[1] (pinnedSqDist p '' E)`. -/
theorem hausdorffMeasure_pinnedDist_pos_iff_pinnedSqDist {d : ℕ} (p : Euc d) (E : Set (Euc d)) :
    0 < μH[1] (pinnedDist p '' E) ↔ 0 < μH[1] (pinnedSqDist p '' E) := by
  have himg : (fun t : ℝ => t ^ 2) '' (pinnedDist p '' E) = pinnedSqDist p '' E := by
    ext y; simp only [mem_image, pinnedDist_apply, pinnedSqDist_apply, exists_exists_and_eq_and]
  have hnonneg : ∀ t ∈ pinnedDist p '' E, 0 ≤ t := by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _
  rw [pos_iff_ne_zero, pos_iff_ne_zero, ← himg]
  exact not_congr (hausdorffMeasure_sq_image_eq_zero_iff hnonneg)

/-- Equality of bad pin parameter sets for `pinnedDist` and `pinnedSqDist`. -/
theorem badParameters_pinnedDist_eq_pinnedSqDist {d : ℕ} (A E : Set (Euc d)) :
    badParameters pinnedDist A E = badParameters pinnedSqDist A E := by
  ext p
  simp only [mem_badParameters_iff]
  refine and_congr_right fun _ => ?_
  have hpos := hausdorffMeasure_pinnedDist_pos_iff_pinnedSqDist p E
  rw [pos_iff_ne_zero, pos_iff_ne_zero] at hpos
  exact not_iff_not.mp hpos

/-- **Pinned-Distance Finite Witnesses (`cor:pinneddistancefinitewitness-examples`, Part 1)**:
for any affinely independent `d`-tuple `p` (`1 ≤ d`) and Borel `1`-rectifiable `E` with
`0 < μH[1] E`, some pin `p j` gives `0 < μH[1] (pinnedDist (p j) '' E)`. -/
theorem pinnedDist_finiteWitness {d : ℕ} (hd : 1 ≤ d) {p : Fin d → Euc d}
    (hp : AffineIndependent ℝ p) {E : Set (Euc d)} (hEm : MeasurableSet E)
    (hEr : TauCeti.CountablyRectifiable 1 E) (hpos : 0 < μH[1] E) :
    ∃ j : Fin d, 0 < μH[1] (pinnedDist (p j) '' E) := by
  obtain ⟨j, hj⟩ := goodWitness_of_isAdmissible
    (fun j => (pinnedSqDist_contDiff (p j)).of_le le_top) (pinnedSqDist_isAdmissible hd hp)
    hEm hEr hpos
  exact ⟨j, (hausdorffMeasure_pinnedDist_pos_iff_pinnedSqDist (p j) E).mpr hj⟩

/-- **Exceptional Pinned-Distance Pins (`cor:pinneddistancefinitewitness-examples`, Part 2)**:
for `2 ≤ d` and any Borel `1`-rectifiable `E ⊆ Euc d` with `0 < μH[1] E`,
`badParameters pinnedDist Set.univ E` lies in an affine subspace of dimension at most `d - 2`. -/
theorem pinnedDist_badSet_subset_affineSubspace {d : ℕ} (hd : 2 ≤ d) {E : Set (Euc d)}
    (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) (hpos : 0 < μH[1] E) :
    ∃ V : AffineSubspace ℝ (Euc d),
      (V : Set (Euc d)).Nonempty ∧
      badParameters pinnedDist Set.univ E ⊆ (V : Set (Euc d)) ∧
      Module.finrank ℝ V.direction + 2 ≤ d := by
  rw [badParameters_pinnedDist_eq_pinnedSqDist]
  exact badParameters_subset_affineSubspace hd pinnedSqDist Set.univ
    (fun p _ => (pinnedSqDist_contDiff p).of_le le_top)
    (fun p _ hp => pinnedSqDist_isAdmissible (by omega) hp) hEm hEr hpos

/-! ### Openness of affine independence and stable pinned-distance witnesses -/

/-- Openness of `{p : Fin k → Euc d | AffineIndependent ℝ p}` in the product topology. -/
theorem isOpen_affineIndependent_fin (k d : ℕ) :
    IsOpen {p : Fin k → Euc d | AffineIndependent ℝ p} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have huniv : {p : Fin 0 → Euc d | AffineIndependent ℝ p} = Set.univ := by
      ext p; simp [affineIndependent_of_subsingleton]
    rw [huniv]; exact isOpen_univ
  · let i₀ : Fin k := ⟨0, hk⟩
    let G : (Fin k → Euc d) → ℝ := fun p =>
      (Matrix.gram ℝ (fun i : {i : Fin k // i ≠ i₀} => p i.1 - p i₀)).det
    have hG_cont : Continuous G := Continuous.matrix_det (continuous_matrix fun i j => by
      simp only [Matrix.gram_apply]
      exact ((continuous_apply i.1).sub (continuous_apply i₀)).inner
        ((continuous_apply j.1).sub (continuous_apply i₀)))
    have hset : {p : Fin k → Euc d | AffineIndependent ℝ p} = G ⁻¹' {t : ℝ | t ≠ 0} := by
      ext p
      simp only [mem_ofPred_eq, mem_preimage, G]
      rw [affineIndependent_iff_linearIndependent_vsub ℝ p i₀,
        ← Matrix.det_gram_ne_zero_iff_linearIndependent]
      rfl
    rw [hset]
    exact isOpen_ne.preimage hG_cont

/-- **Stable Pinned-Distance Witnesses (`cor:stablepinneddistancewitnesses-examples`)**:
near any affinely independent `p₀ : Fin d → Euc d` (`1 ≤ d`), there exist open neighborhoods
`U j ∋ p₀ j` such that every `p ∈ ∏ U j` is affinely independent and globally fold
non-degenerate, and every Borel `1`-rectifiable `E` of positive length has some `j` for which all
`p ∈ U j` are good pinned-distance witnesses for `E`. -/
theorem stablePinnedDistWitnesses {d : ℕ} (hd : 1 ≤ d) {p₀ : Fin d → Euc d}
    (hp₀ : AffineIndependent ℝ p₀) :
    ∃ U : Fin d → Set (Euc d),
      (∀ j, IsOpen (U j)) ∧ (∀ j, p₀ j ∈ U j) ∧
      (∀ p, (∀ j, p j ∈ U j) →
        AffineIndependent ℝ p ∧ IsFoldNondegenerateOn Set.univ (fun j => pinnedSqDist (p j))) ∧
      ∀ E : Set (Euc d),
        MeasurableSet E → TauCeti.CountablyRectifiable 1 E → 0 < μH[1] E →
          ∃ j : Fin d, ∀ p ∈ U j, 0 < μH[1] (pinnedDist p '' E) := by
  let V : Set (Fin d → Euc d) := {p | AffineIndependent ℝ p}
  have hV_open : IsOpen V := isOpen_affineIndependent_fin d d
  obtain ⟨W, hWo, hWsub⟩ := isOpen_pi_iff'.mp hV_open p₀ hp₀
  obtain ⟨U_p, hUm, hUo, -, hgood⟩ := globalStableGoodWitnessNeighbourhoods
    (pinnedSqDist_joint_contDiff.of_le le_top).contDiffOn hV_open (fun _ _ _ => mem_univ _) hp₀
    (fun _ hp => pinnedSqDist_isFoldNondegenerate hd hp)
  refine ⟨fun j => U_p j ∩ W j, fun j => (hUo j).inter (hWo j).1,
    fun j => ⟨hUm j, (hWo j).2⟩, fun p hp => ?_, fun E hEm hEr hEpos => ?_⟩
  · have hp_ind : AffineIndependent ℝ p := hWsub fun j _ => (hp j).2
    exact ⟨hp_ind, pinnedSqDist_isFoldNondegenerate hd hp_ind⟩
  · obtain ⟨j, hj⟩ := hgood E hEm hEr hEpos
    exact ⟨j, fun p hpU =>
      (hausdorffMeasure_pinnedDist_pos_iff_pinnedSqDist p E).mpr (hj p hpU.1)⟩

end PinnedDistances

/-! ### Section 3: Planar radial projections and radial angle maps -/

section PlanarRadialProjections

/-- A function `φ : Euc 2 → ℝ` is a **`C^2` planar radial angle lift** for
`EuclideanSpace.radialProj q` on an open set `U ⊆ Euc 2` if `q ∉ U`, `ContDiffOn ℝ 2 φ U`, and
`EuclideanSpace.radialProj q x = (cos (φ x), sin (φ x))` for every `x ∈ U`. -/
def IsRadialAngleLiftOn (φ : Euc 2 → ℝ) (q : Euc 2) (U : Set (Euc 2)) : Prop :=
  IsOpen U ∧ q ∉ U ∧ ContDiffOn ℝ 2 φ U ∧
    ∀ x ∈ U, EuclideanSpace.radialProj q x = WithLp.toLp 2 ![Real.cos (φ x), Real.sin (φ x)]

theorem isRadialAngleLiftOn_def (φ : Euc 2 → ℝ) (q : Euc 2) (U : Set (Euc 2)) :
    IsRadialAngleLiftOn φ q U =
      (IsOpen U ∧ q ∉ U ∧ ContDiffOn ℝ 2 φ U ∧
        ∀ x ∈ U,
          EuclideanSpace.radialProj q x = WithLp.toLp 2 ![Real.cos (φ x), Real.sin (φ x)]) :=
  rfl

@[simp, grind =]
theorem isRadialAngleLiftOn_iff {φ : Euc 2 → ℝ} {q : Euc 2} {U : Set (Euc 2)} :
    IsRadialAngleLiftOn φ q U ↔
      IsOpen U ∧ q ∉ U ∧ ContDiffOn ℝ 2 φ U ∧
        ∀ x ∈ U,
          EuclideanSpace.radialProj q x = WithLp.toLp 2 ![Real.cos (φ x), Real.sin (φ x)] :=
  Iff.rfl

private def halfPlaneChart (k : Fin 4) (q : Euc 2) : Set (Euc 2) :=
  match k with
  | 0 => {x : Euc 2 | 0 < (x - q) 0}
  | 1 => {x : Euc 2 | (x - q) 0 < 0}
  | 2 => {x : Euc 2 | 0 < (x - q) 1}
  | 3 => {x : Euc 2 | (x - q) 1 < 0}

private noncomputable def halfPlaneAngle (k : Fin 4) (q x : Euc 2) : ℝ :=
  match k with
  | 0 => Real.arctan ((x - q) 1 / (x - q) 0)
  | 1 => Real.arctan ((x - q) 1 / (x - q) 0) + π
  | 2 => π / 2 - Real.arctan ((x - q) 0 / (x - q) 1)
  | 3 => -(π / 2) - Real.arctan ((x - q) 0 / (x - q) 1)

private noncomputable def halfPlaneStart (k : Fin 4) : ℝ :=
  match k with | 0 => -(π / 2) | 1 => π / 2 | 2 => 0 | 3 => -π

private lemma contDiff_coord_sub (q : Euc 2) (i : Fin 2) :
    ContDiff ℝ (2 : ℕ∞) (fun x : Euc 2 => (x - q) i) :=
  (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).contDiff.comp (contDiff_id.sub contDiff_const)

private lemma isOpen_halfPlaneChart (k : Fin 4) (q : Euc 2) :
    IsOpen (halfPlaneChart k q) := by
  have hc := fun i => (contDiff_coord_sub q i).continuous
  fin_cases k
  · exact isOpen_lt continuous_const (hc 0)
  · exact isOpen_lt (hc 0) continuous_const
  · exact isOpen_lt continuous_const (hc 1)
  · exact isOpen_lt (hc 1) continuous_const

private lemma notMem_halfPlaneChart (k : Fin 4) (q : Euc 2) :
    q ∉ halfPlaneChart k q := by
  fin_cases k <;> simp [halfPlaneChart]

private lemma euc2_ext {u v : Euc 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext j
  fin_cases j
  · exact h0
  · exact h1

private lemma mem_iUnion_halfPlaneChart {q x : Euc 2} (hx : x ≠ q) :
    ∃ k : Fin 4, x ∈ halfPlaneChart k q := by
  have hne : (x - q) 0 ≠ 0 ∨ (x - q) 1 ≠ 0 := by
    by_contra h0
    rw [not_or, not_ne_iff, not_ne_iff] at h0
    exact hx (sub_eq_zero.mp (euc2_ext (by simpa using h0.1) (by simpa using h0.2)))
  rcases hne with h0 | h1
  · rcases lt_or_gt_of_ne h0 with h | h <;> [exact ⟨1, h⟩; exact ⟨0, h⟩]
  · rcases lt_or_gt_of_ne h1 with h | h <;> [exact ⟨3, h⟩; exact ⟨2, h⟩]

private lemma cos_sin_arctan_div_pair {a b r : ℝ} (hr : 0 < r) (hsq : a ^ 2 + b ^ 2 = r ^ 2)
    (ha : a ≠ 0) :
    Real.cos (Real.arctan (b / a)) = |a| / r ∧
      Real.sin (Real.arctan (b / a)) = b * |a| / (a * r) := by
  have hsqrt : √(1 + (b / a) ^ 2) = r / |a| := by
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have h1 : 1 + (b / a) ^ 2 = (r / |a|) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]; field_simp [ha2]; exact hsq
    rw [h1, Real.sqrt_sq (div_nonneg hr.le (abs_nonneg a))]
  refine ⟨by rw [Real.cos_arctan, hsqrt, one_div_div],
    by rw [Real.sin_arctan, hsqrt]; field_simp [ha, hr.ne', abs_ne_zero.mpr ha]⟩

private lemma halfPlaneAngle_isRadialAngleLiftOn (k : Fin 4) (q : Euc 2) :
    IsRadialAngleLiftOn (halfPlaneAngle k q) q (halfPlaneChart k q) := by
  have hcd0 : ContDiffOn ℝ (2 : ℕ∞) (fun x : Euc 2 => (x - q) 0) (halfPlaneChart k q) :=
    (contDiff_coord_sub q 0).contDiffOn
  have hcd1 : ContDiffOn ℝ (2 : ℕ∞) (fun x : Euc 2 => (x - q) 1) (halfPlaneChart k q) :=
    (contDiff_coord_sub q 1).contDiffOn
  refine ⟨isOpen_halfPlaneChart k q, notMem_halfPlaneChart k q, ?_, fun x hx => ?_⟩
  · fin_cases k
    · exact (hcd1.div hcd0 fun _ h => h.ne').arctan
    · exact (hcd1.div hcd0 fun _ h => h.ne).arctan.add contDiffOn_const
    · exact contDiffOn_const.sub (hcd0.div hcd1 fun _ h => h.ne').arctan
    · exact contDiffOn_const.sub (hcd0.div hcd1 fun _ h => h.ne).arctan
  · have hr : 0 < ‖x - q‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => notMem_halfPlaneChart k q (h ▸ hx))
    have hsq : (x - q) 0 ^ 2 + (x - q) 1 ^ 2 = ‖x - q‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsq' : (x - q) 1 ^ 2 + (x - q) 0 ^ 2 = ‖x - q‖ ^ 2 := by linarith
    fin_cases k
    · dsimp only [Fin.isValue, halfPlaneChart, mem_ofPred_eq] at hx
      obtain ⟨hc, hs⟩ := cos_sin_arctan_div_pair hr hsq hx.ne'
      rw [abs_of_pos hx] at hc hs
      refine euc2_ext ?_ ?_ <;>
        simp only [EuclideanSpace.radialProj_def, PiLp.smul_apply, smul_eq_mul, halfPlaneAngle,
          Matrix.cons_val_zero, Matrix.cons_val_one, hc, hs] <;>
        field_simp [hx.ne', hr.ne']
    · dsimp only [Fin.isValue, halfPlaneChart, mem_ofPred_eq] at hx
      have hne : (x - q).ofLp 0 ≠ 0 := hx.ne
      obtain ⟨hc, hs⟩ := cos_sin_arctan_div_pair hr hsq hne
      rw [abs_of_neg hx] at hc hs
      refine euc2_ext ?_ ?_ <;>
        simp only [EuclideanSpace.radialProj_def, PiLp.smul_apply, smul_eq_mul, halfPlaneAngle,
          Real.cos_add_pi, Real.sin_add_pi, Matrix.cons_val_zero, Matrix.cons_val_one, hc, hs] <;>
        field_simp [hne, hr.ne']
    · dsimp only [Fin.isValue, halfPlaneChart, mem_ofPred_eq] at hx
      obtain ⟨hc, hs⟩ := cos_sin_arctan_div_pair hr hsq' hx.ne'
      rw [abs_of_pos hx] at hc hs
      refine euc2_ext ?_ ?_ <;>
        simp only [EuclideanSpace.radialProj_def, PiLp.smul_apply, smul_eq_mul, halfPlaneAngle,
          Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Matrix.cons_val_zero,
          Matrix.cons_val_one, hc, hs] <;>
        field_simp [hx.ne', hr.ne']
    · dsimp only [Fin.isValue, halfPlaneChart, mem_ofPred_eq] at hx
      have hne : (x - q).ofLp 1 ≠ 0 := hx.ne
      obtain ⟨hc, hs⟩ := cos_sin_arctan_div_pair hr hsq' hne
      rw [abs_of_neg hx] at hc hs
      have hcos : Real.cos (-(π / 2) - Real.arctan ((x - q) 0 / (x - q) 1)) =
          -Real.sin (Real.arctan ((x - q) 0 / (x - q) 1)) := by
        rw [show -(π / 2) - Real.arctan ((x - q) 0 / (x - q) 1) =
          -(Real.arctan ((x - q) 0 / (x - q) 1) + π / 2) by ring,
          Real.cos_neg, Real.cos_add_pi_div_two]
      have hsin : Real.sin (-(π / 2) - Real.arctan ((x - q) 0 / (x - q) 1)) =
          -Real.cos (Real.arctan ((x - q) 0 / (x - q) 1)) := by
        rw [show -(π / 2) - Real.arctan ((x - q) 0 / (x - q) 1) =
          -(Real.arctan ((x - q) 0 / (x - q) 1) + π / 2) by ring,
          Real.sin_neg, Real.sin_add_pi_div_two]
      refine euc2_ext ?_ ?_ <;>
        simp only [EuclideanSpace.radialProj_def, PiLp.smul_apply, smul_eq_mul, halfPlaneAngle,
          hcos, hsin, Matrix.cons_val_zero, Matrix.cons_val_one, hc, hs] <;>
        field_simp [hne, hr.ne']

private lemma halfPlaneAngle_mapsTo (k : Fin 4) (q : Euc 2) :
    Set.MapsTo (halfPlaneAngle k q) (halfPlaneChart k q)
      (Ioo (halfPlaneStart k) (halfPlaneStart k + π)) := fun x _ => by
  have h1 := Real.neg_pi_div_two_lt_arctan ((x - q) 1 / (x - q) 0)
  have h2 := Real.arctan_lt_pi_div_two ((x - q) 1 / (x - q) 0)
  have h3 := Real.neg_pi_div_two_lt_arctan ((x - q) 0 / (x - q) 1)
  have h4 := Real.arctan_lt_pi_div_two ((x - q) 0 / (x - q) 1)
  fin_cases k <;> constructor <;> simp only [halfPlaneAngle, halfPlaneStart] <;> linarith

private lemma halfPlaneIntersection_lifts (q : Fin 2 → Euc 2) (k₀ k₁ : Fin 4) :
    (∀ j, IsRadialAngleLiftOn
        ((![halfPlaneAngle k₀ (q 0), halfPlaneAngle k₁ (q 1)] : Fin 2 → Euc 2 → ℝ) j)
        (q j) (halfPlaneChart k₀ (q 0) ∩ halfPlaneChart k₁ (q 1))) ∧
      ∀ j, Set.MapsTo
        ((![halfPlaneAngle k₀ (q 0), halfPlaneAngle k₁ (q 1)] : Fin 2 → Euc 2 → ℝ) j)
        (halfPlaneChart k₀ (q 0) ∩ halfPlaneChart k₁ (q 1))
        (Ioo ((![halfPlaneStart k₀, halfPlaneStart k₁] : Fin 2 → ℝ) j)
          ((![halfPlaneStart k₀, halfPlaneStart k₁] : Fin 2 → ℝ) j + π)) := by
  have hU : IsOpen (halfPlaneChart k₀ (q 0) ∩ halfPlaneChart k₁ (q 1)) :=
    (isOpen_halfPlaneChart k₀ (q 0)).inter (isOpen_halfPlaneChart k₁ (q 1))
  refine ⟨fun j => ?_, fun j => ?_⟩
  · fin_cases j
    · obtain ⟨_, hnot, hcd, hl⟩ := halfPlaneAngle_isRadialAngleLiftOn k₀ (q 0)
      exact ⟨hU, fun h => hnot h.1, hcd.mono inter_subset_left, fun x hx => hl x hx.1⟩
    · obtain ⟨_, hnot, hcd, hl⟩ := halfPlaneAngle_isRadialAngleLiftOn k₁ (q 1)
      exact ⟨hU, fun h => hnot h.2, hcd.mono inter_subset_right, fun x hx => hl x hx.2⟩
  · fin_cases j
    · exact (halfPlaneAngle_mapsTo k₀ (q 0)).mono_left inter_subset_left
    · exact (halfPlaneAngle_mapsTo k₁ (q 1)).mono_left inter_subset_right

/-- Explicit local `C^2` radial angle lift near any `x₀ ≠ q`, taking values in an open interval
`(a, a + π)` of length `π`. -/
theorem exists_isRadialAngleLiftOn (q x₀ : Euc 2) (hx₀ : x₀ ≠ q) :
    ∃ (U : Set (Euc 2)) (φ : Euc 2 → ℝ) (a : ℝ),
      x₀ ∈ U ∧ IsRadialAngleLiftOn φ q U ∧ Set.MapsTo φ U (Ioo a (a + π)) := by
  obtain ⟨k, hk⟩ := mem_iUnion_halfPlaneChart hx₀
  exact ⟨halfPlaneChart k q, halfPlaneAngle k q, halfPlaneStart k, hk,
    halfPlaneAngle_isRadialAngleLiftOn k q, halfPlaneAngle_mapsTo k q⟩

/-- Simultaneous common open angle-chart domain and `C^2` angle lifts for `q 0, q 1` near any
`x₀ ∉ {q 0, q 1}`. -/
theorem exists_common_radialAngleLiftOn (q : Fin 2 → Euc 2) (x₀ : Euc 2)
    (h0 : x₀ ≠ q 0) (h1 : x₀ ≠ q 1) :
    ∃ (U : Set (Euc 2)) (φ : Fin 2 → Euc 2 → ℝ) (a : Fin 2 → ℝ),
      x₀ ∈ U ∧ (∀ j, IsRadialAngleLiftOn (φ j) (q j) U) ∧
        ∀ j, Set.MapsTo (φ j) U (Ioo (a j) (a j + π)) := by
  obtain ⟨k₀, hk₀⟩ := mem_iUnion_halfPlaneChart h0
  obtain ⟨k₁, hk₁⟩ := mem_iUnion_halfPlaneChart h1
  obtain ⟨hl, hm⟩ := halfPlaneIntersection_lifts q k₀ k₁
  exact ⟨halfPlaneChart k₀ (q 0) ∩ halfPlaneChart k₁ (q 1), _, _, ⟨hk₀, hk₁⟩, hl, hm⟩

/-- **Differential of a Planar Radial Angle Lift (`main.tex:556–562`)**: for any
`IsRadialAngleLiftOn φ q U` and `x ∈ U`,
`fderiv ℝ φ x v = (-(x - q) 1 * v 0 + (x - q) 0 * v 1) / ‖x - q‖ ^ 2`. -/
theorem fderiv_isRadialAngleLiftOn {φ : Euc 2 → ℝ} {q : Euc 2} {U : Set (Euc 2)}
    (hlift : IsRadialAngleLiftOn φ q U) {x : Euc 2} (hx : x ∈ U) (v : Euc 2) :
    fderiv ℝ φ x v = (-(x - q) 1 * v 0 + (x - q) 0 * v 1) / ‖x - q‖ ^ 2 := by
  obtain ⟨hU, hqU, hcd, heq⟩ := isRadialAngleLiftOn_iff.mp hlift
  have hnorm_ne : ‖x - q‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hqU (h ▸ hx))
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (hcd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  let g₀ : Euc 2 → ℝ := fun y => (y - q) 0
  let g₁ : Euc 2 → ℝ := fun y => (y - q) 1
  let F : Euc 2 → ℝ := fun y => g₀ y * Real.sin (φ y) - g₁ y * Real.cos (φ y)
  have hF0 : ∀ y ∈ U, F y = 0 := fun y hy => by
    have hy0 := congrFun (congrArg WithLp.ofLp (heq y hy)) 0
    have hy1 := congrFun (congrArg WithLp.ofLp (heq y hy)) 1
    simp only [EuclideanSpace.radialProj_def, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hy0 hy1
    simp only [F, g₀, g₁, ← hy0, ← hy1]; ring
  have hg₀ : HasFDerivAt g₀ (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const q)
  have hg₁ : HasFDerivAt g₁ (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const q)
  have hF_deriv : HasFDerivAt F
      ((g₀ x • (Real.cos (φ x) • fderiv ℝ φ x) +
          Real.sin (φ x) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)) -
        (g₁ x • ((-Real.sin (φ x)) • fderiv ℝ φ x) +
          Real.cos (φ x) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ))) x :=
    (hg₀.mul hφ_diff.hasFDerivAt.sin).sub (hg₁.mul hφ_diff.hasFDerivAt.cos)
  have hF_zero : HasFDerivAt F (0 : Euc 2 →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) hF0)
  have hder0 := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) (hF_deriv.unique hF_zero)
  have hx0 : Real.cos (φ x) = ‖x - q‖⁻¹ * (x - q) 0 := by
    simpa [EuclideanSpace.radialProj_def] using
      (congrFun (congrArg WithLp.ofLp (heq x hx)) 0).symm
  have hx1 : Real.sin (φ x) = ‖x - q‖⁻¹ * (x - q) 1 := by
    simpa [EuclideanSpace.radialProj_def] using
      (congrFun (congrArg WithLp.ofLp (heq x hx)) 1).symm
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, zero_apply] at hder0
  have hsq : (x - q) 0 ^ 2 + (x - q) 1 ^ 2 = ‖x - q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hx0, hx1] at hder0
  have heq_mul : ((x - q) 0 ^ 2 + (x - q) 1 ^ 2) * ‖x - q‖⁻¹ * fderiv ℝ φ x v =
      (-(x - q) 1 * v 0 + (x - q) 0 * v 1) * ‖x - q‖⁻¹ := by
    dsimp only [g₀, g₁] at hder0; linarith
  rw [hsq] at heq_mul
  have hmul : ‖x - q‖ ^ 2 * fderiv ℝ φ x v = -(x - q) 1 * v 0 + (x - q) 0 * v 1 :=
    mul_right_cancel₀ (inv_ne_zero hnorm_ne) (by linarith)
  exact eq_div_of_mul_eq (pow_ne_zero 2 hnorm_ne) (by rw [mul_comm]; exact hmul)

private lemma vectorSpan_pair_eq_span (q : Fin 2 → Euc 2) :
    vectorSpan ℝ (Set.range q) = Submodule.span ℝ {q 1 - q 0} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (vsub_mem_vectorSpan ℝ (Set.mem_range_self 1) (Set.mem_range_self 0))))
  rw [vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
  have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl
  rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl <;> simp only [vsub_self]
  · exact Submodule.zero_mem _
  · rw [vsub_eq_sub, show q 0 - q 1 = -(q 1 - q 0) by abel]
    exact Submodule.neg_mem _ (Submodule.subset_span (mem_singleton _))
  · exact Submodule.subset_span (mem_singleton _)
  · exact Submodule.zero_mem _

private lemma mem_affineSpan_pair_iff {q : Fin 2 → Euc 2} (hq : q 0 ≠ q 1) (x : Euc 2) :
    x ∈ (affineSpan ℝ (Set.range q) : Set (Euc 2)) ↔
      (x - q 0) 0 * (x - q 1) 1 - (x - q 0) 1 * (x - q 1) 0 = 0 := by
  have hmem0 : q 0 ∈ affineSpan ℝ (Set.range q) :=
    subset_affineSpan ℝ (Set.range q) (Set.mem_range_self 0)
  rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hmem0,
    direction_affineSpan, vectorSpan_pair_eq_span, Submodule.mem_span_singleton]
  have hid : (x - q 0) 0 * (x - q 1) 1 - (x - q 0) 1 * (x - q 1) 0 =
      (x - q 0) 1 * (q 1 - q 0) 0 - (x - q 0) 0 * (q 1 - q 0) 1 := by
    simp only [PiLp.sub_apply]; ring
  rw [hid]
  constructor
  · rintro ⟨t, ht⟩
    have ht0 := congrArg (fun z : Euc 2 => z 0) ht
    have ht1 := congrArg (fun z : Euc 2 => z 1) ht
    simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub] at ht0 ht1
    rw [← ht0, ← ht1]; ring
  · intro heq
    have hne : (q 1 - q 0) 0 ≠ 0 ∨ (q 1 - q 0) 1 ≠ 0 := by
      by_contra h0
      rw [not_or, not_ne_iff, not_ne_iff] at h0
      exact hq (sub_eq_zero.mp (euc2_ext (by simpa using h0.1) (by simpa using h0.2))).symm
    rcases hne with h0 | h1
    · refine ⟨(x - q 0) 0 / (q 1 - q 0) 0, euc2_ext ?_ ?_⟩ <;>
        simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub]
      · rw [div_mul_cancel₀ _ h0]
      · simp only [PiLp.sub_apply] at heq h0 ⊢; field_simp [h0]; linarith
    · refine ⟨(x - q 0) 1 / (q 1 - q 0) 1, euc2_ext ?_ ?_⟩ <;>
        simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub]
      · simp only [PiLp.sub_apply] at heq h1 ⊢; field_simp [h1]; linarith
      · rw [div_mul_cancel₀ _ h1]

/-- **Jacobian Determinant of Planar Radial Angle Maps
(`eq:radialprojectionjacobian-examples`)**. -/
theorem radialAngle_jacobianDet {q : Fin 2 → Euc 2} {U : Set (Euc 2)} {φ : Fin 2 → Euc 2 → ℝ}
    (hφ : ∀ j, IsRadialAngleLiftOn (φ j) (q j) U) {x : Euc 2} (hx : x ∈ U) :
    jacobianDet φ x =
      ((x - q 0) 0 * (x - q 1) 1 - (x - q 0) 1 * (x - q 1) 0) /
        (‖x - q 0‖ ^ 2 * ‖x - q 1‖ ^ 2) := by
  have hdiff : ∀ j : Fin 2, DifferentiableAt ℝ (φ j) x := fun j =>
    let ⟨hU, _, hcd, _⟩ := isRadialAngleLiftOn_iff.mp (hφ j)
    (hcd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  rw [jacobianDet_eq_det_fderiv hdiff, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  rw [fderiv_isRadialAngleLiftOn (hφ 0) hx, fderiv_isRadialAngleLiftOn (hφ 0) hx,
    fderiv_isRadialAngleLiftOn (hφ 1) hx, fderiv_isRadialAngleLiftOn (hφ 1) hx]
  simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq]
  ring

/-- **Critical Set of Planar Radial Angle Maps
(`prop:radialprojectioncriticalgeometry-examples`)**:
`criticalSetOn U φ = (affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U`. -/
theorem radialAngle_criticalSetOn {q : Fin 2 → Euc 2} (hq : q 0 ≠ q 1) {U : Set (Euc 2)}
    {φ : Fin 2 → Euc 2 → ℝ} (hφ : ∀ j, IsRadialAngleLiftOn (φ j) (q j) U) :
    criticalSetOn U φ = (affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U := by
  ext x
  rw [mem_criticalSetOn_iff_jacobianDet_eq_zero (by norm_num : 1 ≤ 2), mem_inter_iff]
  refine ⟨fun ⟨hxU, hdet⟩ => ⟨?_, hxU⟩, fun ⟨hxL, hxU⟩ => ⟨hxU, ?_⟩⟩
  · rw [radialAngle_jacobianDet hφ hxU] at hdet
    have hxq0 : x ≠ q 0 := fun h => (isRadialAngleLiftOn_iff.mp (hφ 0)).2.1 (h ▸ hxU)
    have hxq1 : x ≠ q 1 := fun h => (isRadialAngleLiftOn_iff.mp (hφ 1)).2.1 (h ▸ hxU)
    have hden : ‖x - q 0‖ ^ 2 * ‖x - q 1‖ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxq0)))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxq1)))
    rw [div_eq_zero_iff, or_iff_left hden] at hdet
    exact (mem_affineSpan_pair_iff hq x).mpr hdet
  · rw [radialAngle_jacobianDet hφ hxU, (mem_affineSpan_pair_iff hq x).mp hxL, zero_div]

private lemma radialAngle_submanifold_and_tangent {q : Fin 2 → Euc 2} (hq : q 0 ≠ q 1)
    {U : Set (Euc 2)} (hU : IsOpen U) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc 2) 1 (2 - 1)
        ((affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) ∧
      ∀ x ∈ (affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U,
        tangentSubspace ((affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) x =
          Submodule.span ℝ {q 1 - q 0} := by
  let J : Euc 2 → ℝ := fun x => (x - q 0) 0 * (x - q 1) 1 - (x - q 0) 1 * (x - q 1) 0
  have hJ_alt : J = fun x => (x - q 0) 1 * (q 1 - q 0) 0 - (x - q 0) 0 * (q 1 - q 0) 1 :=
    funext fun x => by simp only [J, PiLp.sub_apply]; ring
  let dJ : Euc 2 →L[ℝ] ℝ :=
    ((q 1 - q 0) 0) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ) -
      ((q 1 - q 0) 1) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
  have hJ_cd : ContDiff ℝ 1 J := by
    rw [hJ_alt]
    exact (((contDiff_coord_sub (q 0) 1).of_le one_le_two).mul contDiff_const).sub
      (((contDiff_coord_sub (q 0) 0).of_le one_le_two).mul contDiff_const)
  have hJ_fd : ∀ y : Euc 2, fderiv ℝ J y = dJ := fun y => by
    have hp0 := (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (q 0))
    have hp1 := (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (q 0))
    rw [hJ_alt]
    exact ((hp1.mul_const ((q 1 - q 0) 0)).sub (hp0.mul_const ((q 1 - q 0) 1))).congr_fderiv
      (by ext v; simp [dJ, mul_comm]) |>.fderiv
  have hdJ_ne : dJ ≠ 0 := by
    intro h0
    have h00 := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) h0
    have h01 := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) h0
    simp only [dJ, sub_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, zero_apply, Fin.isValue] at h00 h01
    norm_num at h00 h01
    exact hq (sub_eq_zero.mp (euc2_ext
      (by simp only [PiLp.sub_apply, PiLp.zero_apply]; linarith)
      (by simp only [PiLp.sub_apply, PiLp.zero_apply]; linarith))).symm
  obtain ⟨hsub, htan⟩ := regularLevelSet_submanifold_on (by norm_num : 1 ≤ 2) hU hJ_cd.contDiffOn
    fun y _ => (hJ_fd y).symm ▸ hdJ_ne
  have hset : {z ∈ U | J z = 0} = (affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, J]
    rw [mem_affineSpan_pair_iff hq x, and_comm]
  rw [hset] at hsub htan
  refine ⟨hsub, fun x hx => ?_⟩
  rw [htan x hx, hJ_fd x]
  refine (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) ?_).symm
  · change dJ (q 1 - q 0) = 0
    simp only [dJ, sub_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
  · have hsum := LinearMap.finrank_range_add_finrank_ker dJ.toLinearMap
    have hne_bot : LinearMap.range dJ.toLinearMap ≠ ⊥ := fun hbot => hdJ_ne <| by
      ext v
      have hv : dJ v ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ LinearMap.mem_range_self _ v
      simpa using hv
    have hrk1 : Module.finrank ℝ (LinearMap.range dJ.toLinearMap) = 1 := by
      have hle : Module.finrank ℝ (LinearMap.range dJ.toLinearMap) ≤ 1 :=
        (Submodule.finrank_le _).trans (by simp)
      have hpos : 0 < Module.finrank ℝ (LinearMap.range dJ.toLinearMap) :=
        pos_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hne_bot)
      omega
    rw [finrank_euclideanSpace_fin, hrk1] at hsum
    rw [finrank_span_singleton (sub_ne_zero.mpr hq.symm)]
    omega

/-- **Critical-Hypersurface Property of Radial Angle Maps
(`prop:radialprojectioncriticalgeometry-examples`)**. -/
theorem radialAngle_isCriticalHypersurfaceOn {q : Fin 2 → Euc 2} (hq : q 0 ≠ q 1)
    {U : Set (Euc 2)} {φ : Fin 2 → Euc 2 → ℝ} (hφ : ∀ j, IsRadialAngleLiftOn (φ j) (q j) U) :
    IsCriticalHypersurfaceOn U φ ((affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) :=
  isCriticalHypersurfaceOn_iff.2 ⟨inter_subset_right,
    (radialAngle_submanifold_and_tangent hq (isRadialAngleLiftOn_iff.mp (hφ 0)).1).1,
    (radialAngle_criticalSetOn hq hφ).le⟩

/-- **Failure of Tangential Immersion (`prop:radialprojectioncriticalgeometry-examples`)**:
at every `x ∈ (affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U`, `D_x H_Q(x)|_{T_x L_Q} = 0` and
has rank `0`. -/
theorem radialAngle_tangentialRank_zero {q : Fin 2 → Euc 2} (hq : q 0 ≠ q 1)
    {U : Set (Euc 2)} {φ : Fin 2 → Euc 2 → ℝ} (hφ : ∀ j, IsRadialAngleLiftOn (φ j) (q j) U)
    {x : Euc 2} (hx : x ∈ (affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) :
    (fderiv ℝ (canonicalEncoding φ) x).toLinearMap.domRestrict
        (tangentSubspace ((affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) x) = 0 ∧
      Module.finrank ℝ (LinearMap.range
        ((fderiv ℝ (canonicalEncoding φ) x).toLinearMap.domRestrict
          (tangentSubspace ((affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) x))) = 0 := by
  have hT := (radialAngle_submanifold_and_tangent hq (isRadialAngleLiftOn_iff.mp (hφ 0)).1).2 x hx
  have hdiff : ∀ j : Fin 2, DifferentiableAt ℝ (φ j) x := fun j =>
    let ⟨hUj, _, hcd, _⟩ := isRadialAngleLiftOn_iff.mp (hφ j)
    (hcd.differentiableOn (by norm_num)).differentiableAt (hUj.mem_nhds hx.2)
  have hvanish : ∀ j : Fin 2, fderiv ℝ (φ j) x (q 1 - q 0) = 0 := fun j => by
    rw [fderiv_isRadialAngleLiftOn (hφ j) hx.2]
    have hdet0 := (mem_affineSpan_pair_iff hq x).mp hx.1
    have hnum : -(x - q j) 1 * (q 1 - q 0) 0 + (x - q j) 0 * (q 1 - q 0) 1 = 0 := by
      have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl
      simp only [PiLp.sub_apply] at hdet0 ⊢
      rcases hj01 with rfl | rfl <;> linarith
    rw [hnum, zero_div]
  have hdom : (fderiv ℝ (canonicalEncoding φ) x).toLinearMap.domRestrict
      (tangentSubspace ((affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) x) = 0 := by
    ext ⟨v, hv⟩ j
    rw [hT, Submodule.mem_span_singleton] at hv
    obtain ⟨t, rfl⟩ := hv
    change fderiv ℝ (canonicalEncoding φ) x (t • (q 1 - q 0)) j = 0
    rw [fderiv_canonicalEncoding_apply hdiff j, map_smul, smul_eq_mul, hvanish j, mul_zero]
  exact ⟨hdom, by rw [hdom, LinearMap.range_zero, finrank_bot]⟩

/-- Negation of `IsTangentialImmersionOn` along `(affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U`
when nonempty. -/
theorem radialAngle_not_isTangentialImmersionOn {q : Fin 2 → Euc 2} (hq : q 0 ≠ q 1)
    {U : Set (Euc 2)} {φ : Fin 2 → Euc 2 → ℝ} (hφ : ∀ j, IsRadialAngleLiftOn (φ j) (q j) U)
    (hne : ((affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U).Nonempty) :
    ¬ IsTangentialImmersionOn φ ((affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) := by
  intro htan
  obtain ⟨x, hx⟩ := hne
  have h0 := (radialAngle_tangentialRank_zero hq hφ hx).2
  have h1 := isTangentialImmersionOn_iff.mp htan x hx
  omega

/-- **Failure of Fold Non-Degeneracy (`prop:radialprojectioncriticalgeometry-examples`)**:
at every `x ∈ (affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U`, `¬ IsFoldNondegenerateAt φ x`. -/
theorem radialAngle_not_isFoldNondegenerateAt {q : Fin 2 → Euc 2} (hq : q 0 ≠ q 1)
    {U : Set (Euc 2)} {φ : Fin 2 → Euc 2 → ℝ} (hφ : ∀ j, IsRadialAngleLiftOn (φ j) (q j) U)
    {x : Euc 2} (hx : x ∈ (affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) :
    ¬ IsFoldNondegenerateAt φ x := by
  intro hfold
  rw [isFoldNondegenerateAt_iff] at hfold
  let v : Euc 2 := q 1 - q 0
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hq.symm
  have hU : IsOpen U := (isRadialAngleLiftOn_iff.mp (hφ 0)).1
  have hT := (radialAngle_submanifold_and_tangent hq hU).2 x hx
  have hvT : v ∈ tangentSubspace ((affineSpan ℝ (Set.range q) : Set (Euc 2)) ∩ U) x :=
    hT ▸ Submodule.subset_span (mem_singleton v)
  have hv_ker : v ∈ LinearMap.ker (fderiv ℝ (canonicalEncoding φ) x).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact congrArg (fun L => L ⟨v, hvT⟩) (radialAngle_tangentialRank_zero hq hφ hx).1
  have hcd2 : ∀ j, ContDiffOn ℝ 2 (φ j) U := fun j => (isRadialAngleLiftOn_iff.mp (hφ j)).2.2.1
  have hJ_diff : DifferentiableAt ℝ (jacobianDet φ) x :=
    ((jacobianDet_contDiffOn hU hcd2).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hx.2)
  have hline : ∀ t : ℝ, x + t • v ∈ U → jacobianDet φ (x + t • v) = 0 := fun t htU => by
    rw [radialAngle_jacobianDet hφ htU]
    have hxL : x + t • v ∈ (affineSpan ℝ (Set.range q) : Set (Euc 2)) := by
      have h0 : q 0 ∈ affineSpan ℝ (Set.range q) :=
        subset_affineSpan ℝ (Set.range q) (Set.mem_range_self 0)
      have hx1 := hx.1
      rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem h0,
        direction_affineSpan] at hx1 ⊢
      rw [vsub_eq_sub, show x + t • v - q 0 = (x - q 0) + t • (q 1 - q 0) by abel]
      exact Submodule.add_mem _ hx1 (Submodule.smul_mem _ t
        (vsub_mem_vectorSpan ℝ (Set.mem_range_self 1) (Set.mem_range_self 0)))
    rw [(mem_affineSpan_pair_iff hq _).mp hxL, zero_div]
  have hev : (fun t : ℝ => jacobianDet φ (x + t • v)) =ᶠ[𝓝 0] 0 := by
    have hcont : Continuous fun t : ℝ => x + t • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hx.2))]
      with t ht
    exact hline t ht
  have hder1 : HasDerivAt (fun t : ℝ => jacobianDet φ (x + t • v))
      (fderiv ℝ (jacobianDet φ) x v) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp := (show HasFDerivAt (jacobianDet φ) (fderiv ℝ (jacobianDet φ) x) (x + (0 : ℝ) • v)
      from by simpa using hJ_diff.hasFDerivAt).comp_hasDerivAt 0 hpath
    exact hcomp
  have hder0 : HasDerivAt (fun t : ℝ => jacobianDet φ (x + t • v)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hev
  exact hfold.2 v hv_ker hv0 (hder1.unique hder0)

/-! ### Bi-Lipschitz circle angle chart inverse and stable radial witnesses -/

private noncomputable def circleParam (θ : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma antilipschitzOnWith_circleParam_Icc (a : ℝ) :
    AntilipschitzOnWith (Real.toNNReal (π / 2)) circleParam (Icc a (a + π)) := by
  refine AntilipschitzOnWith.of_le_mul_dist fun θ₁ h₁ θ₂ h₂ => ?_
  have hdiff_le : |(θ₁ - θ₂) / 2| ≤ π / 2 := by
    rw [abs_div, Nat.abs_ofNat, div_le_div_iff_of_pos_right zero_lt_two, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hdist_sq : dist (circleParam θ₁) (circleParam θ₂) ^ 2 =
      (2 * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [circleParam, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcos_sub := Real.cos_sub θ₁ θ₂
    have htwo : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring, Real.cos_sq'] at h2
      linarith
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    rw [mul_pow, sq_abs]
    nlinarith
  have hdist_eq : dist (circleParam θ₁) (circleParam θ₂) = 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
    have hl : 0 ≤ dist (circleParam θ₁) (circleParam θ₂) := dist_nonneg
    have hr : 0 ≤ 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by positivity
    nlinarith [hdist_sq]
  have hjordan := Real.mul_abs_le_abs_sin hdiff_le
  rw [abs_div, Nat.abs_ofNat] at hjordan
  have hmul : (2 / π) * |θ₁ - θ₂| ≤ 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by linarith
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, hdist_eq]
  calc |θ₁ - θ₂| = (π / 2) * ((2 / π) * |θ₁ - θ₂|) := by field_simp [Real.pi_pos.ne']
    _ ≤ (π / 2) * (2 * |Real.sin ((θ₁ - θ₂) / 2)|) := by gcongr

private lemma hausdorffMeasure_pos_image_of_antilipschitzOnWith {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {K : ℝ≥0} {f : X → Y} {s : Set X} (hf : AntilipschitzOnWith K f s)
    (hpos : 0 < μH[1] s) :
    0 < μH[1] (f '' s) := by
  classical
  rcases eq_empty_or_nonempty s with rfl | ⟨x₀, _⟩
  · simp at hpos
  let g : Y → X := fun y => if h : ∃ x ∈ s, f x = y then h.choose else x₀
  have hg_mem : ∀ y ∈ f '' s, g y ∈ s ∧ f (g y) = y := fun y hy => by
    dsimp only [g]
    split_ifs with h
    · exact h.choose_spec
    · exact absurd hy h
  have hg_img : g '' (f '' s) = s := by
    ext x
    refine ⟨fun ⟨_, ⟨x', hx', rfl⟩, h⟩ => h ▸ (hg_mem _ ⟨x', hx', rfl⟩).1, fun hx => ?_⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, hf.injOn (hg_mem _ ⟨x, hx, rfl⟩).1 hx (hg_mem _ ⟨x, hx, rfl⟩).2⟩
  have hg_lip : LipschitzOnWith K g (f '' s) := fun y₁ hy₁ y₂ hy₂ => by
    have h1 := hg_mem y₁ hy₁; have h2 := hg_mem y₂ hy₂
    have hle := hf h1.1 h2.1
    rwa [h1.2, h2.2] at hle
  have hle := hg_lip.hausdorffMeasure_image_le zero_le_one
  rw [hg_img, ENNReal.rpow_one] at hle
  by_contra h0
  rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), mul_zero] at hle
  exact hpos.not_ge hle

/-- **First Half of Sharp Radial Dichotomy (`main.tex:629–630`)**: if `q 0 ≠ q 1` and
`E ⊆ affineSpan ℝ (Set.range q)`, then `EuclideanSpace.radialProj (q j) '' (E \ {q j})` lies
in `{u, -u}` for some unit vector `u`. -/
theorem radialProj_image_subset_pair_of_subset_affineSpan {q : Fin 2 → Euc 2} (hq : q 0 ≠ q 1)
    {E : Set (Euc 2)} (hE : E ⊆ (affineSpan ℝ (Set.range q) : Set (Euc 2))) (j : Fin 2) :
    ∃ u : Euc 2, ‖u‖ = 1 ∧ EuclideanSpace.radialProj (q j) '' (E \ {q j}) ⊆ {u, -u} := by
  let u : Euc 2 := ‖q 1 - q 0‖⁻¹ • (q 1 - q 0)
  have hq_ne : ‖q 1 - q 0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq.symm)
  refine ⟨u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hq_ne], ?_⟩
  rintro _ ⟨x, ⟨hxE, hxq⟩, rfl⟩
  have hv : x - q j ∈ vectorSpan ℝ (Set.range q) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (hE hxE)
      (subset_affineSpan ℝ (Set.range q) (Set.mem_range_self j))
  rw [vectorSpan_pair_eq_span, Submodule.mem_span_singleton] at hv
  obtain ⟨t, ht⟩ := hv
  have ht0 : t ≠ 0 := fun h0 => hxq (sub_eq_zero.mp (by rw [← ht, h0, zero_smul]))
  have hnorm : ‖x - q j‖ = |t| * ‖q 1 - q 0‖ := by rw [← ht, norm_smul, Real.norm_eq_abs]
  simp only [EuclideanSpace.radialProj_def, mem_insert_iff, mem_singleton_iff]
  rw [hnorm, ← ht, smul_smul]
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · right; rw [abs_of_neg hneg]; simp only [u, ← neg_smul]
    congr 1; field_simp [hq_ne, hneg.ne]
  · left; rw [abs_of_pos hpos]; simp only [u]; congr 1; field_simp [hq_ne, hpos.ne']

/-- **First Half of Sharp Radial Dichotomy (`main.tex:629–630`)**: if `q 0 ≠ q 1` and
`E ⊆ affineSpan ℝ (Set.range q)`, then
`μH[1] (EuclideanSpace.radialProj (q j) '' (E \ {q j})) = 0`. -/
theorem radialProj_hausdorffMeasure_zero_of_subset_affineSpan {q : Fin 2 → Euc 2}
    (hq : q 0 ≠ q 1) {E : Set (Euc 2)} (hE : E ⊆ (affineSpan ℝ (Set.range q) : Set (Euc 2))) :
    ∀ j : Fin 2, μH[1] (EuclideanSpace.radialProj (q j) '' (E \ {q j})) = 0 := fun j => by
  obtain ⟨u, _, hsub⟩ := radialProj_image_subset_pair_of_subset_affineSpan hq hE j
  have hns : NullSingletonClass (μH[1] : Measure (Euc 2)) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff (Euc 2) zero_lt_one
  refine measure_mono_null hsub ?_
  rw [insert_eq, measure_union_null (@MeasureTheory.measure_singleton (Euc 2) _ μH[1] hns u)
    (@MeasureTheory.measure_singleton (Euc 2) _ μH[1] hns (-u))]

/-- **Second Half of Sharp Radial Dichotomy (`main.tex:630–633`)**: if `q 0 ≠ q 1` and `E` is
Borel `1`-rectifiable with `0 < μH[1] (E \ affineSpan ℝ (Set.range q))`, then some `q j` gives
`0 < μH[1] (EuclideanSpace.radialProj (q j) '' E)`. -/
theorem radialProj_goodWitness_of_pos_sdiff_affineSpan {q : Fin 2 → Euc 2} (hq : q 0 ≠ q 1)
    {E : Set (Euc 2)} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hpos : 0 < μH[1] (E \ (affineSpan ℝ (Set.range q) : Set (Euc 2)))) :
    ∃ j : Fin 2, 0 < μH[1] (EuclideanSpace.radialProj (q j) '' E) := by
  let L : Set (Euc 2) := (affineSpan ℝ (Set.range q) : Set (Euc 2))
  let E' : Set (Euc 2) := E \ L
  have hL_closed : IsClosed L := by
    have hcont : Continuous fun x : Euc 2 =>
        (x - q 0) 0 * (x - q 1) 1 - (x - q 0) 1 * (x - q 1) 0 :=
      (((contDiff_coord_sub (q 0) 0).continuous.mul (contDiff_coord_sub (q 1) 1).continuous)).sub
        ((contDiff_coord_sub (q 0) 1).continuous.mul (contDiff_coord_sub (q 1) 0).continuous)
    have hpre : L = (fun x : Euc 2 =>
        (x - q 0) 0 * (x - q 1) 1 - (x - q 0) 1 * (x - q 1) 0) ⁻¹' {0} :=
      Set.ext fun x => mem_affineSpan_pair_iff hq x
    exact hpre ▸ isClosed_singleton.preimage hcont
  have hE'_cov : E' ⊆ ⋃ p : Fin 4 × Fin 4, halfPlaneChart p.1 (q 0) ∩ halfPlaneChart p.2 (q 1) :=
    fun x hx => by
      obtain ⟨k₀, hk₀⟩ := mem_iUnion_halfPlaneChart (q := q 0) (x := x) fun h =>
        hx.2 (by rw [h]; exact subset_affineSpan ℝ (Set.range q) (Set.mem_range_self 0))
      obtain ⟨k₁, hk₁⟩ := mem_iUnion_halfPlaneChart (q := q 1) (x := x) fun h =>
        hx.2 (by rw [h]; exact subset_affineSpan ℝ (Set.range q) (Set.mem_range_self 1))
      exact mem_iUnion.mpr ⟨(k₀, k₁), hk₀, hk₁⟩
  have hex_patch : ∃ p : Fin 4 × Fin 4,
      0 < μH[1] (E' ∩ (halfPlaneChart p.1 (q 0) ∩ halfPlaneChart p.2 (q 1))) := by
    by_contra h0; push Not at h0
    have hcov2 : E' ⊆ ⋃ p : Fin 4 × Fin 4,
        E' ∩ (halfPlaneChart p.1 (q 0) ∩ halfPlaneChart p.2 (q 1)) := by
      rw [← inter_iUnion]; exact subset_inter Subset.rfl hE'_cov
    exact hpos.ne' (measure_mono_null hcov2 (measure_iUnion_null fun p =>
      nonpos_iff_eq_zero.mp (h0 p)))
  obtain ⟨⟨k₀, k₁⟩, hpatch_pos⟩ := hex_patch
  let U : Set (Euc 2) := halfPlaneChart k₀ (q 0) ∩ halfPlaneChart k₁ (q 1)
  let E'' : Set (Euc 2) := E' ∩ U
  have hU_open : IsOpen U :=
    (isOpen_halfPlaneChart k₀ (q 0)).inter (isOpen_halfPlaneChart k₁ (q 1))
  let φ : Fin 2 → Euc 2 → ℝ := ![halfPlaneAngle k₀ (q 0), halfPlaneAngle k₁ (q 1)]
  obtain ⟨hφ_lift, hφ_maps⟩ := halfPlaneIntersection_lifts q k₀ k₁
  have hsdiff : E'' \ criticalSetOn U φ = E'' := by
    rw [radialAngle_criticalSetOn hq hφ_lift]
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, E'', E']
    exact ⟨fun h => h.1, fun ⟨⟨hxE, hxL⟩, hxU⟩ => ⟨⟨⟨hxE, hxL⟩, hxU⟩, fun ⟨hL', _⟩ => hxL hL'⟩⟩
  obtain ⟨j, hj_pos⟩ := dCurvesProjectionOn hU_open
    (fun i => (isRadialAngleLiftOn_iff.mp (hφ_lift i)).2.2.1.of_le one_le_two)
    inter_subset_right ((hEm.diff hL_closed.measurableSet).inter hU_open.measurableSet)
    ((hEr.mono Set.sdiff_subset).mono inter_subset_left) (hsdiff ▸ hpatch_pos)
  let a : Fin 2 → ℝ := ![halfPlaneStart k₀, halfPlaneStart k₁]
  have hsub_Icc : φ j '' E'' ⊆ Icc (a j) (a j + π) := by
    rintro _ ⟨x, hxE'', rfl⟩; exact Ioo_subset_Icc_self (hφ_maps j hxE''.2)
  have hcirc_pos : 0 < μH[1] (circleParam '' (φ j '' E'')) :=
    hausdorffMeasure_pos_image_of_antilipschitzOnWith
      ((antilipschitzOnWith_circleParam_Icc (a j)).mono hsub_Icc) hj_pos
  have himg_sub : circleParam '' (φ j '' E'') ⊆ EuclideanSpace.radialProj (q j) '' E := by
    rintro _ ⟨_, ⟨x, hxE'', rfl⟩, rfl⟩
    dsimp only [circleParam, φ]
    exact ⟨x, hxE''.1.1, (isRadialAngleLiftOn_iff.mp (hφ_lift j)).2.2.2 x hxE''.2⟩
  exact ⟨j, hcirc_pos.trans_le (measure_mono himg_sub)⟩

/-- **Stable Radial Witnesses Away from the Critical Line
(`prop:stableradialwitnesses-examples`)**: given distinct `q₀ 0, q₀ 1 : Euc 2` and compact `K`
disjoint from `affineSpan ℝ (Set.range q₀)`, there exist open neighborhoods `U j ∋ q₀ j` such
that every `q` with `∀ j, q j ∈ U j` satisfies `q 0 ≠ q 1` and
`Disjoint K (affineSpan ℝ (Set.range q))`, and every Borel `1`-rectifiable `E ⊆ K` with
`0 < μH[1] E` has some `j : Fin 2` with `0 < μH[1] (EuclideanSpace.radialProj q '' E)` for all
`q ∈ U j`. -/
theorem stableRadialWitnesses {q₀ : Fin 2 → Euc 2} (hq₀ : q₀ 0 ≠ q₀ 1) {K : Set (Euc 2)}
    (hK : IsCompact K) (hdisj : Disjoint K (affineSpan ℝ (Set.range q₀) : Set (Euc 2))) :
    ∃ U : Fin 2 → Set (Euc 2),
      (∀ j, IsOpen (U j)) ∧ (∀ j, q₀ j ∈ U j) ∧
      (∀ q : Fin 2 → Euc 2, (∀ j, q j ∈ U j) →
        q 0 ≠ q 1 ∧ Disjoint K (affineSpan ℝ (Set.range q) : Set (Euc 2))) ∧
      ∀ E : Set (Euc 2),
        E ⊆ K → MeasurableSet E → TauCeti.CountablyRectifiable 1 E → 0 < μH[1] E →
          ∃ j : Fin 2, ∀ q ∈ U j, 0 < μH[1] (EuclideanSpace.radialProj q '' E) := by
  classical
  let detNum : (Euc 2 × Euc 2) × Euc 2 → ℝ := fun p =>
    (p.2 - p.1.1) 0 * (p.2 - p.1.2) 1 - (p.2 - p.1.1) 1 * (p.2 - p.1.2) 0
  have hdet_cont : Continuous detNum := by
    have hc : ∀ (f : (Euc 2 × Euc 2) × Euc 2 → Euc 2) (i : Fin 2),
        Continuous f → Continuous fun p => (f p) i :=
      fun f i hf => (EuclideanSpace.proj i).continuous.comp hf
    exact ((hc _ 0 (continuous_snd.sub (continuous_fst.comp continuous_fst))).mul
      (hc _ 1 (continuous_snd.sub (continuous_snd.comp continuous_fst)))).sub
      ((hc _ 1 (continuous_snd.sub (continuous_fst.comp continuous_fst))).mul
        (hc _ 0 (continuous_snd.sub (continuous_snd.comp continuous_fst))))
  have hloc : ∀ x : K, ∃ (A B W : Set (Euc 2)),
      IsOpen A ∧ q₀ 0 ∈ A ∧ IsOpen B ∧ q₀ 1 ∈ B ∧ IsOpen W ∧ x.1 ∈ W ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ y ∈ W, detNum ((a, b), y) ≠ 0 := fun ⟨x, hxK⟩ => by
    have hx_ne : detNum ((q₀ 0, q₀ 1), x) ≠ 0 := by
      have hnot : x ∉ (affineSpan ℝ (Set.range q₀) : Set (Euc 2)) :=
        Set.disjoint_left.mp hdisj hxK
      rwa [mem_affineSpan_pair_iff hq₀ x] at hnot
    obtain ⟨Vab, W, hVab, hqab, hW, hxW, hsub⟩ :=
      mem_nhds_prod_iff'.mp ((isOpen_ne.preimage hdet_cont).mem_nhds hx_ne)
    obtain ⟨A, B, hA, hq0A, hB, hq1B, hABsub⟩ := mem_nhds_prod_iff'.mp (hVab.mem_nhds hqab)
    exact ⟨A, B, W, hA, hq0A, hB, hq1B, hW, hxW,
      fun a ha b hb y hy => hsub (mk_mem_prod (hABsub (mk_mem_prod ha hb)) hy)⟩
  choose A B W hAop hq0A hBop hq1B hWop hxW hdet_ne using hloc
  obtain ⟨tK, htK⟩ := hK.elim_finite_subcover (fun x : K => W x) hWop
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  let r : ℝ := dist (q₀ 0) (q₀ 1) / 3
  have hr : 0 < r := div_pos (dist_pos.mpr hq₀) (by norm_num)
  let U : Fin 2 → Set (Euc 2) :=
    ![Metric.ball (q₀ 0) r ∩ ⋂ x ∈ tK, A x, Metric.ball (q₀ 1) r ∩ ⋂ x ∈ tK, B x]
  have hU_open : ∀ j, IsOpen (U j) := fun j => by
    fin_cases j
    · exact Metric.isOpen_ball.inter (isOpen_biInter_finset fun x _ => hAop x)
    · exact Metric.isOpen_ball.inter (isOpen_biInter_finset fun x _ => hBop x)
  have hU_mem : ∀ j, q₀ j ∈ U j := fun j => by
    fin_cases j
    · exact ⟨Metric.mem_ball_self hr, mem_iInter₂.mpr fun x _ => hq0A x⟩
    · exact ⟨Metric.mem_ball_self hr, mem_iInter₂.mpr fun x _ => hq1B x⟩
  have hU_disj : ∀ q : Fin 2 → Euc 2, (∀ j, q j ∈ U j) →
      q 0 ≠ q 1 ∧ Disjoint K (affineSpan ℝ (Set.range q) : Set (Euc 2)) := fun q hq => by
    have hq_ne : q 0 ≠ q 1 := fun heq => by
      have h0 : dist (q 0) (q₀ 0) < r := (hq 0).1
      have h1 : dist (q 1) (q₀ 1) < r := (hq 1).1
      have htri : dist (q₀ 0) (q₀ 1) ≤ dist (q₀ 0) (q 0) + dist (q 1) (q₀ 1) := by
        simpa only [heq] using dist_triangle (q₀ 0) (q 1) (q₀ 1)
      rw [dist_comm (q₀ 0) (q 0)] at htri
      dsimp only [r] at h0 h1
      linarith [dist_pos.mpr hq₀]
    refine ⟨hq_ne, Set.disjoint_left.mpr fun y hyK hyL => ?_⟩
    obtain ⟨x, hx_tK, hyWx⟩ := mem_iUnion₂.mp (htK hyK)
    exact hdet_ne x (q 0) (mem_iInter₂.mp (hq 0).2 x hx_tK)
      (q 1) (mem_iInter₂.mp (hq 1).2 x hx_tK) y hyWx ((mem_affineSpan_pair_iff hq_ne y).mp hyL)
  refine ⟨U, hU_open, hU_mem, hU_disj, fun E hEK hEm hEr hpos => ?_⟩
  by_contra hnone; push Not at hnone
  choose p hpU hple using hnone
  have hdisj_p := hU_disj p hpU
  have hsdiff_eq : E \ (affineSpan ℝ (Set.range p) : Set (Euc 2)) = E :=
    sdiff_eq_self_iff_disjoint.mpr (hdisj_p.2.mono_left hEK).symm
  obtain ⟨j, hj⟩ := radialProj_goodWitness_of_pos_sdiff_affineSpan hdisj_p.1 hEm hEr
    (by rwa [hsdiff_eq])
  exact hj.ne' (nonpos_iff_eq_zero.mp (hple j))

end PlanarRadialProjections

end Papers.arxiv_2608_10476
