module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Leventidis, Evangelos Melas, "A
   Differential-Geometric Framework for Risk-Optimal Asset Reallocation", arXiv:2609.22459v1,
   https://arxiv.org/abs/2609.22459v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.Geometry.Riemannian.MatrixMetric
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Energy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The Open Allocation Simplex Manifold, Global Chart, Softmax, and Open Matrix Metrics

This module formalizes the geometric setup of the open probability simplex manifold
$\Delta^{n-1} \subset \mathbb{R}^n$, its global $(n-1)$-dimensional coordinate chart
$U = \{u \in \mathbb{R}^{n-1} : u_i > 0,\ \sum_i u_i < 1\}$, the affine embedding $w(u)$ and
its constant Jacobian $J$, the tangent-space characterization
$T_w \Delta^{n-1} = \{v : \mathbf{1}^\top v = 0\}$, the softmax parametrization
$\mathrm{softmax}(z) \in \Delta^{n-1}$, and smooth matrix-valued Riemannian metrics on arbitrary
open subsets $U \subseteq \mathbb{R}^d$.

## Main declarations

* `Papers.«arxiv-2609.22459».openSimplexWeights`, `Papers.«arxiv-2609.22459».centroid`:
  the open probability simplex $\Delta^{n-1}$ and its uniform centroid $(1/n, \dots, 1/n)$.
* `Papers.«arxiv-2609.22459».simplexChartSet`, `Papers.«arxiv-2609.22459».simplexChartOpens`:
  the global open convex chart domain $U \subseteq \mathbb{R}^{n-1}$ identified with
  $\mathrm{int}(E_{n-1})$.
* `Papers.«arxiv-2609.22459».simplexEmbed`, `Papers.«arxiv-2609.22459».simplexProject`,
  `Papers.«arxiv-2609.22459».simplexJacobian`: the affine embedding $u \mapsto w(u)$, coordinate
  projection, constant Jacobian $J$, and budget-neutral tangent-space characterization.
* `Papers.«arxiv-2609.22459».softmax`: the smooth softmax map $\mathbb{R}^n \to \Delta^{n-1}$.
* `Papers.«arxiv-2609.22459».openMatrixRiemannianMetric`: smooth (`C^m`) Riemannian metric on an
  open subset $U \subseteq \mathbb{R}^d$ induced by a symmetric positive-definite matrix field on
  $U$, with `TauCeti.WithMetric` topology/metric/Riemannian instances and coordinate-velocity
  reading lemmas.

## Source correspondence

* `paper.tex`:
  * Section 3.1 (`The allocation simplex as a manifold`, lines 193–208):
    `openSimplexWeights`, `simplexChartSet`, `simplexChartOpens`, `simplexEmbed`,
    `simplexProject`, `simplexJacobian`, `fderiv_simplexEmbed_apply`,
    `mem_range_toEuclideanLin_simplexJacobian_iff`.
  * Section 5 (`Computational methodology`, lines 459–460):
    `softmax`, `softmax_mem_openSimplexWeights`, `contDiff_softmax`.
  * Section 6.6 (`The centroid as a "fixed point"`, line 640):
    `centroid`, `centroid_mem_openSimplexWeights`, `centroid_mem_simplexChartOpens`.
-/

@[expose] public section
noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace Papers.arxiv_2609_22459

/-! ### 1. Open Probability Simplex & Centroid -/

section OpenSimplexAndCentroid

/-- The open probability simplex $\Delta^{n-1}$ of strictly positive weights summing to $1$ in
$\mathbb{R}^n$. -/
def openSimplexWeights (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}

/-- Definitional unfolding of `openSimplexWeights`. -/
theorem openSimplexWeights_def (n : ℕ) :
    openSimplexWeights n = {w : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} :=
  rfl

/-- Membership characterization for `openSimplexWeights`. -/
@[simp, grind =]
theorem mem_openSimplexWeights_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ openSimplexWeights n ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 :=
  Iff.rfl

/-- The open probability simplex `openSimplexWeights n` is convex. -/
theorem convex_openSimplexWeights (n : ℕ) : Convex ℝ (openSimplexWeights n) := by
  rintro x hx y hy a b ha hb hab
  rw [mem_openSimplexWeights_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hy.1 i
    · have hx_pos : 0 < a * x i := mul_pos ha_pos (hx.1 i)
      have hy_nonneg : 0 ≤ b * y i := mul_nonneg hb (hy.1 i).le
      linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one]
    exact hab

/-- The uniform portfolio centroid $(1/n, \dots, 1/n) \in \mathbb{R}^n$. -/
def centroid (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (n : ℝ)⁻¹)

/-- Definitional unfolding of `centroid`. -/
theorem centroid_def (n : ℕ) :
    centroid n = WithLp.toLp 2 (fun _ : Fin n ↦ (n : ℝ)⁻¹) :=
  rfl

/-- Coordinate evaluation of `centroid`. -/
@[simp, grind =]
theorem centroid_apply (n : ℕ) (i : Fin n) : centroid n i = (n : ℝ)⁻¹ :=
  rfl

/-- For `n ≠ 0`, the coordinates of `centroid n` sum to `1`. -/
theorem sum_centroid_eq_one (n : ℕ) [NeZero n] : ∑ i : Fin n, centroid n i = 1 := by
  simp only [centroid_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))

/-- For `n ≠ 0`, `centroid n` lies in the open probability simplex `openSimplexWeights n`. -/
theorem centroid_mem_openSimplexWeights (n : ℕ) [NeZero n] :
    centroid n ∈ openSimplexWeights n :=
  ⟨fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)), sum_centroid_eq_one n⟩

end OpenSimplexAndCentroid

/-! ### 2. Global Chart `U` and Affine Embedding `w(u)` + Jacobian `J` -/

section GlobalChartAndEmbedding

/-- The global open coordinate chart domain for $\Delta^{n-1}$ in $\mathbb{R}^{n-1}$, consisting
of vectors with strictly positive coordinates whose sum is strictly less than $1$. -/
def simplexChartSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

/-- Definitional unfolding of `simplexChartSet`. -/
theorem simplexChartSet_def (n : ℕ) :
    simplexChartSet n =
      {u : EuclideanSpace ℝ (Fin (n - 1)) | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} :=
  rfl

/-- Membership characterization for `simplexChartSet`. -/
@[simp, grind =]
theorem mem_simplexChartSet_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin (n - 1))} :
    u ∈ simplexChartSet n ↔ (∀ i, 0 < u i) ∧ ∑ i, u i < 1 :=
  Iff.rfl

/-- The chart set `simplexChartSet n` equals the interior of `TauCeti.fullSimplex (n - 1)`. -/
theorem simplexChartSet_eq_interior_fullSimplex (n : ℕ) :
    simplexChartSet n = interior (TauCeti.fullSimplex (n - 1)) :=
  (TauCeti.interior_fullSimplex (n - 1)).symm

/-- `simplexChartSet n` is open in `EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem isOpen_simplexChartSet (n : ℕ) : IsOpen (simplexChartSet n) := by
  rw [simplexChartSet_eq_interior_fullSimplex]
  exact isOpen_interior

/-- `simplexChartSet n` is convex in `EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem convex_simplexChartSet (n : ℕ) : Convex ℝ (simplexChartSet n) := by
  rw [simplexChartSet_eq_interior_fullSimplex]
  exact (TauCeti.convex_fullSimplex (n - 1)).interior

/-- The global chart `simplexChartSet n` as an open set of `EuclideanSpace ℝ (Fin (n - 1))`. -/
def simplexChartOpens (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
  ⟨simplexChartSet n, isOpen_simplexChartSet n⟩

/-- Definitional unfolding of `simplexChartOpens`. -/
theorem simplexChartOpens_def (n : ℕ) :
    simplexChartOpens n = ⟨simplexChartSet n, isOpen_simplexChartSet n⟩ :=
  rfl

/-- Coercing `simplexChartOpens n` to a set yields `simplexChartSet n`. -/
@[simp, grind =]
theorem coe_simplexChartOpens (n : ℕ) : (simplexChartOpens n : Set _) = simplexChartSet n :=
  rfl

/-- Membership characterization for `simplexChartOpens`. -/
@[simp, grind =]
theorem mem_simplexChartOpens_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin (n - 1))} :
    u ∈ simplexChartOpens n ↔ (∀ i, 0 < u i) ∧ ∑ i, u i < 1 :=
  Iff.rfl

/-- The affine embedding $w : \mathbb{R}^{n-1} \to \mathbb{R}^n$ sending
$(u_1, \dots, u_{n-1})$ to $(u_1, \dots, u_{n-1}, 1 - \sum_{i < n} u_i)$. -/
def simplexEmbed (n : ℕ) (u : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if h : (i : ℕ) < n - 1 then u ⟨i, h⟩ else 1 - ∑ j : Fin (n - 1), u j

/-- Definitional unfolding of `simplexEmbed`. -/
theorem simplexEmbed_def (n : ℕ) (u : EuclideanSpace ℝ (Fin (n - 1))) :
    simplexEmbed n u =
      WithLp.toLp 2 (fun i : Fin n ↦
        if h : (i : ℕ) < n - 1 then u ⟨i, h⟩ else 1 - ∑ j : Fin (n - 1), u j) :=
  rfl

/-- Evaluation of `simplexEmbed` at any coordinate `i` with `i < n - 1`. -/
theorem simplexEmbed_apply_lt {n : ℕ} (u : EuclideanSpace ℝ (Fin (n - 1))) {i : Fin n}
    (hi : (i : ℕ) < n - 1) :
    simplexEmbed n u i = u ⟨i, hi⟩ := by
  simp only [simplexEmbed, hi, ↓reduceDIte]

/-- Evaluation of `simplexEmbed` at the last coordinate `i = n - 1` (for `n ≠ 0`). -/
theorem simplexEmbed_apply_last {n : ℕ} (u : EuclideanSpace ℝ (Fin (n - 1)))
    {i : Fin n} (hi : (i : ℕ) = n - 1) :
    simplexEmbed n u i = 1 - ∑ j : Fin (n - 1), u j := by
  have hnot : ¬ (i : ℕ) < n - 1 := by omega
  simp only [simplexEmbed, hnot, ↓reduceDIte]

/-- The coordinate projection $\mathbb{R}^n \to_L \mathbb{R}^{n-1}$ retaining the first $n - 1$
coordinates. -/
def simplexProject (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun i : Fin (n - 1) ↦ w (Fin.castLE (Nat.sub_le n 1) i)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

/-- Definitional unfolding of `simplexProject`. -/
theorem simplexProject_def (n : ℕ) :
    simplexProject n =
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ WithLp.toLp 2 fun i : Fin (n - 1) ↦ w (Fin.castLE (Nat.sub_le n 1) i)
          map_add' := fun _ _ ↦ by ext i; simp
          map_smul' := fun _ _ ↦ by ext i; simp } :=
  rfl

/-- Coordinate evaluation of `simplexProject`. -/
@[simp, grind =]
theorem simplexProject_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    simplexProject n w i = w (Fin.castLE (Nat.sub_le n 1) i) :=
  rfl

/-- Evaluation of `simplexProject (m + 1)` at `i : Fin m` agrees with `w i.castSucc`. -/
theorem simplexProject_castSucc {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    simplexProject (m + 1) w i = w i.castSucc :=
  rfl

/-- Projecting the centroid onto the first $n - 1$ coordinates gives the constant vector $1/n$. -/
@[simp]
theorem simplexProject_centroid (n : ℕ) :
    simplexProject n (centroid n) = WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ (n : ℝ)⁻¹) := by
  ext i
  rfl

/-- For `n ≠ 0`, the projected centroid lies in the global chart `simplexChartOpens n`. -/
theorem centroid_mem_simplexChartOpens (n : ℕ) [NeZero n] :
    simplexProject n (centroid n) ∈ simplexChartOpens n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [mem_simplexChartOpens_iff]
  refine ⟨fun _ ↦ inv_pos.mpr hn, ?_⟩
  simp only [simplexProject_centroid, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← div_eq_mul_inv, div_lt_one hn]
  exact Nat.cast_lt.mpr (Nat.sub_lt (NeZero.pos n) one_pos)

/-- The chart domain `simplexChartOpens n` is nonempty for every `n : ℕ`. -/
instance nonempty_simplexChartOpens (n : ℕ) : Nonempty (simplexChartOpens n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨⟨0, ⟨fun i ↦ Fin.elim0 i, by simp⟩⟩⟩
  · have : NeZero n := ⟨hn⟩
    exact ⟨⟨simplexProject n (centroid n), centroid_mem_simplexChartOpens n⟩⟩

/-- The chart domain `simplexChartOpens n` is connected for every `n : ℕ`. -/
instance connectedSpace_simplexChartOpens (n : ℕ) : ConnectedSpace (simplexChartOpens n) where
  toPreconnectedSpace :=
    isPreconnected_iff_preconnectedSpace.mp (convex_simplexChartSet n).isPreconnected
  toNonempty := nonempty_simplexChartOpens n

/-- `simplexChartOpens n` is a regular topological space. -/
theorem regularSpace_simplexChartOpens (n : ℕ) : RegularSpace (simplexChartOpens n) :=
  inferInstance

/-- `simplexChartOpens n` is Hausdorff (`T2Space`). -/
theorem t2Space_simplexChartOpens (n : ℕ) : T2Space (simplexChartOpens n) :=
  inferInstance

/-- For `n ≠ 0`, the coordinates of `simplexEmbed n u` always sum to `1`. -/
@[simp, grind =]
theorem sum_simplexEmbed_eq_one (n : ℕ) [NeZero n] (u : EuclideanSpace ℝ (Fin (n - 1))) :
    ∑ i : Fin n, simplexEmbed n u i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin m, simplexEmbed (m + 1) u i.castSucc = u i := fun i ↦
    (simplexEmbed_apply_lt u (by simp [Fin.val_castSucc])).trans (congrArg u (Fin.ext rfl))
  have hlast : simplexEmbed (m + 1) u (Fin.last m) = 1 - ∑ j : Fin m, u j :=
    simplexEmbed_apply_last u (by simp)
  rw [Finset.sum_congr rfl (fun i _ ↦ hcast i), hlast]
  ring

/-- For `n ≠ 0`, `simplexEmbed n u` lies in the open simplex `openSimplexWeights n` if and only
if `u` lies in the global chart `simplexChartOpens n`. -/
@[grind =]
theorem simplexEmbed_mem_openSimplexWeights_iff {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin (n - 1))} :
    simplexEmbed n u ∈ openSimplexWeights n ↔ u ∈ simplexChartOpens n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [mem_openSimplexWeights_iff, mem_simplexChartOpens_iff]
  simp only [sum_simplexEmbed_eq_one, and_true]
  have hcast : ∀ i : Fin m, simplexEmbed (m + 1) u i.castSucc = u i := fun i ↦
    (simplexEmbed_apply_lt u (by simp [Fin.val_castSucc])).trans (congrArg u (Fin.ext rfl))
  have hlast : simplexEmbed (m + 1) u (Fin.last m) = 1 - ∑ j : Fin m, u j :=
    simplexEmbed_apply_last u (by simp)
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, sub_pos.mp (hlast ▸ h (Fin.last m))⟩
    exact hcast i ▸ h i.castSucc
  · rintro ⟨hpos, hsum⟩ i
    cases i using Fin.lastCases with
    | last => exact hlast ▸ sub_pos.mpr hsum
    | cast j => exact hcast j ▸ hpos j

/-- Projecting after embedding recovers `u`. -/
@[simp, grind =]
theorem simplexProject_simplexEmbed (n : ℕ) (u : EuclideanSpace ℝ (Fin (n - 1))) :
    simplexProject n (simplexEmbed n u) = u := by
  ext i
  rw [simplexProject_apply, simplexEmbed_apply_lt u (by simp)]
  exact congrArg u (Fin.ext rfl)

/-- Embedding the projection of a vector `w` whose coordinates sum to `1` recovers `w`. -/
theorem simplexEmbed_simplexProject_of_sum_eq_one {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∑ i, w i = 1) :
    simplexEmbed n (simplexProject n w) = w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  ext i
  cases i using Fin.lastCases with
  | last =>
    rw [simplexEmbed_apply_last _ (by simp)]
    have hsum : (∑ j : Fin (m.succ - 1), (simplexProject m.succ w) j) =
        ∑ j : Fin m, w j.castSucc := rfl
    rw [hsum]
    rw [Fin.sum_univ_castSucc] at hw
    linarith
  | cast j =>
    rw [simplexEmbed_apply_lt _ (by simp [Fin.val_castSucc])]
    rfl

/-- The constant Jacobian $J \in \mathbb{R}^{n \times (n-1)}$ of `simplexEmbed n`, given by
$I_{n-1}$ stacked above $-\mathbf{1}^\top$. -/
def simplexJacobian (n : ℕ) : Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin (n - 1)) ↦
    if (i : ℕ) < n - 1 then (if (i : ℕ) = (j : ℕ) then 1 else 0) else -1

/-- Definitional unfolding of `simplexJacobian`. -/
theorem simplexJacobian_def (n : ℕ) :
    simplexJacobian n =
      Matrix.of fun (i : Fin n) (j : Fin (n - 1)) ↦
        if (i : ℕ) < n - 1 then (if (i : ℕ) = (j : ℕ) then 1 else 0) else -1 :=
  rfl

/-- Entrywise evaluation of `Matrix.toEuclideanLin (simplexJacobian n) v` for `i < n - 1`. -/
theorem toEuclideanLin_simplexJacobian_apply_lt {n : ℕ} (v : EuclideanSpace ℝ (Fin (n - 1)))
    {i : Fin n} (hi : (i : ℕ) < n - 1) :
    (Matrix.toEuclideanLin (simplexJacobian n) v) i = v ⟨i, hi⟩ := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    simplexJacobian, Matrix.of_apply, hi, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hj
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entrywise evaluation of `Matrix.toEuclideanLin (simplexJacobian n) v` at the last coordinate
`i = n - 1` (for `n ≠ 0`). -/
theorem toEuclideanLin_simplexJacobian_apply_last {n : ℕ}
    (v : EuclideanSpace ℝ (Fin (n - 1))) {i : Fin n} (hi : (i : ℕ) = n - 1) :
    (Matrix.toEuclideanLin (simplexJacobian n) v) i = -∑ j : Fin (n - 1), v j := by
  have hnot : ¬ (i : ℕ) < n - 1 := by omega
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, simplexJacobian, hnot,
    Finset.sum_neg_distrib]

/-- Affine decomposition `simplexEmbed n u = simplexEmbed n 0 + J u`. -/
theorem simplexEmbed_eq_zero_add_toEuclideanLin (n : ℕ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    simplexEmbed n u = simplexEmbed n 0 + Matrix.toEuclideanLin (simplexJacobian n) u := by
  rcases eq_or_ne n 0 with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨hn⟩
    ext i
    simp only [PiLp.add_apply]
    by_cases hi : (i : ℕ) < n - 1
    · rw [simplexEmbed_apply_lt u hi, simplexEmbed_apply_lt 0 hi,
        toEuclideanLin_simplexJacobian_apply_lt u hi]
      simp
    · have hlast : (i : ℕ) = n - 1 := by omega
      rw [simplexEmbed_apply_last u hlast, simplexEmbed_apply_last 0 hlast,
        toEuclideanLin_simplexJacobian_apply_last u hlast]
      simp [sub_eq_add_neg]

/-- Fréchet differentiability of `simplexEmbed n` with constant derivative
`Matrix.toEuclideanLin (simplexJacobian n)`. -/
theorem hasFDerivAt_simplexEmbed (n : ℕ) (u : EuclideanSpace ℝ (Fin (n - 1))) :
    HasFDerivAt (simplexEmbed n)
      (Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap u := by
  have hfun : simplexEmbed n =
      fun x ↦ simplexEmbed n 0 +
        (Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap x := by
    funext x
    exact simplexEmbed_eq_zero_add_toEuclideanLin n x
  rw [hfun]
  simpa using
    ((Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap.hasFDerivAt
      (x := u)).const_add (simplexEmbed n 0)

/-- The affine embedding `simplexEmbed n` is `C^∞` everywhere. -/
theorem contDiff_simplexEmbed (n : ℕ) : ContDiff ℝ ∞ (simplexEmbed n) := by
  have hfun : simplexEmbed n =
      fun x ↦ simplexEmbed n 0 +
        (Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap x := by
    funext x
    exact simplexEmbed_eq_zero_add_toEuclideanLin n x
  rw [hfun]
  exact contDiff_const.add
    (Matrix.toEuclideanLin (simplexJacobian n)).toContinuousLinearMap.contDiff

/-- The Fréchet derivative of `simplexEmbed n` at any point `u` applied to `v` equals `J v`. -/
@[simp, grind =]
theorem fderiv_simplexEmbed_apply (n : ℕ) (u v : EuclideanSpace ℝ (Fin (n - 1))) :
    fderiv ℝ (simplexEmbed n) u v = Matrix.toEuclideanLin (simplexJacobian n) v := by
  rw [(hasFDerivAt_simplexEmbed n u).fderiv]
  rfl

/-- Every vector in the image of `J` is budget-neutral: its coordinates sum to `0`. -/
theorem sum_toEuclideanLin_simplexJacobian_eq_zero (n : ℕ)
    (v : EuclideanSpace ℝ (Fin (n - 1))) :
    ∑ i : Fin n, (Matrix.toEuclideanLin (simplexJacobian n) v) i = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m,
        (Matrix.toEuclideanLin (simplexJacobian (m + 1)) v) i.castSucc = v i := fun i ↦
      (toEuclideanLin_simplexJacobian_apply_lt v (by simp [Fin.val_castSucc])).trans
        (congrArg v (Fin.ext rfl))
    have hlast :
        (Matrix.toEuclideanLin (simplexJacobian (m + 1)) v) (Fin.last m) =
          -∑ j : Fin m, v j :=
      toEuclideanLin_simplexJacobian_apply_last v (by simp)
    rw [Finset.sum_congr rfl (fun i _ ↦ hcast i), hlast, add_neg_cancel]

/-- The Jacobian linear map `Matrix.toEuclideanLin (simplexJacobian n)` is injective. -/
theorem injective_toEuclideanLin_simplexJacobian (n : ℕ) :
    Function.Injective (Matrix.toEuclideanLin (simplexJacobian n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro u v _
    ext j
    exact Fin.elim0 j
  · intro u v huv
    ext j
    have hj : (j : ℕ) < n - 1 := j.isLt
    have h1 := toEuclideanLin_simplexJacobian_apply_lt u (i := ⟨j, by omega⟩) hj
    have h2 := toEuclideanLin_simplexJacobian_apply_lt v (i := ⟨j, by omega⟩) hj
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w ⟨j, by omega⟩) huv
    simpa [h1, h2] using h3

/-- Characterization of the tangent space
$T_w \Delta^{n-1} = \{v \in \mathbb{R}^n : \mathbf{1}^\top v = 0\}$ as the range of the Jacobian
$J$. -/
theorem mem_range_toEuclideanLin_simplexJacobian_iff (n : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ LinearMap.range (Matrix.toEuclideanLin (simplexJacobian n)) ↔ ∑ i, v i = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact sum_toEuclideanLin_simplexJacobian_eq_zero n u
  · intro hv
    refine ⟨simplexProject n v, ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · ext i; exact Fin.elim0 i
    · have : NeZero n := ⟨hn⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      ext i
      cases i using Fin.lastCases with
      | last =>
        rw [toEuclideanLin_simplexJacobian_apply_last _ (by simp)]
        have hsum : (∑ j : Fin (m.succ - 1), (simplexProject m.succ v) j) =
            ∑ j : Fin m, v j.castSucc := rfl
        rw [hsum]
        rw [Fin.sum_univ_castSucc] at hv
        linarith
      | cast j =>
        rw [toEuclideanLin_simplexJacobian_apply_lt _ (by simp [Fin.val_castSucc])]
        rfl

/-- The affine embedding `simplexEmbed n` is injective. -/
theorem simplexEmbed_injective (n : ℕ) : Function.Injective (simplexEmbed n) :=
  fun u v h ↦ by simpa using congrArg (simplexProject n) h

/-- For `n ≠ 0`, `simplexEmbed n` maps `simplexChartOpens n` bijectively onto
`openSimplexWeights n`. -/
theorem bijOn_simplexEmbed (n : ℕ) [NeZero n] :
    Set.BijOn (simplexEmbed n) (simplexChartOpens n : Set _) (openSimplexWeights n) := by
  refine ⟨fun u hu ↦ simplexEmbed_mem_openSimplexWeights_iff.mpr hu,
    (simplexEmbed_injective n).injOn, fun w hw ↦ ?_⟩
  have hw_mem := (mem_openSimplexWeights_iff).mp hw
  refine ⟨simplexProject n w, ?_, simplexEmbed_simplexProject_of_sum_eq_one hw_mem.2⟩
  rw [coe_simplexChartOpens, mem_simplexChartSet_iff, ← mem_simplexChartOpens_iff,
    ← simplexEmbed_mem_openSimplexWeights_iff,
    simplexEmbed_simplexProject_of_sum_eq_one hw_mem.2]
  exact hw

/-- For `n ≠ 0`, `simplexProject n` maps every point of `openSimplexWeights n` into
`simplexChartOpens n`. -/
theorem simplexProject_mem_simplexChartOpens {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    simplexProject n w ∈ simplexChartOpens n := by
  rw [← simplexEmbed_mem_openSimplexWeights_iff,
    simplexEmbed_simplexProject_of_sum_eq_one ((mem_openSimplexWeights_iff).mp hw).2]
  exact hw

/-- The affine embedding `simplexEmbed n` is continuous. -/
theorem continuous_simplexEmbed (n : ℕ) : Continuous (simplexEmbed n) :=
  (contDiff_simplexEmbed n).continuous

end GlobalChartAndEmbedding

/-! ### 3. Softmax Map -/

section Softmax

/-- The softmax map $\mathbb{R}^n \to \mathbb{R}^n$, defined componentwise by
$\mathrm{softmax}(z)_i = \exp(z_i) / \sum_{j=1}^n \exp(z_j)$. -/
def softmax {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ Real.exp (z i) / ∑ j : Fin n, Real.exp (z j))

/-- Definitional unfolding of `softmax`. -/
theorem softmax_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    softmax z = WithLp.toLp 2 (fun i : Fin n ↦ Real.exp (z i) / ∑ j : Fin n, Real.exp (z j)) :=
  rfl

/-- Coordinate evaluation of `softmax`. -/
@[simp, grind =]
theorem softmax_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    softmax z i = Real.exp (z i) / ∑ j : Fin n, Real.exp (z j) :=
  rfl

/-- Every coordinate of `softmax z` is strictly positive. -/
theorem softmax_pos {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 < softmax z i := by
  have hsum : 0 < ∑ j : Fin n, Real.exp (z j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) ⟨i, Finset.mem_univ i⟩
  exact div_pos (Real.exp_pos (z i)) hsum

/-- For `n ≠ 0`, the coordinates of `softmax z` sum to `1`. -/
@[grind =]
theorem sum_softmax_eq_one {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, softmax z i = 1 := by
  have hsum : 0 < ∑ j : Fin n, Real.exp (z j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) ⟨0, Finset.mem_univ 0⟩
  simp only [softmax_apply, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- For `n ≠ 0`, `softmax z` lies in the open probability simplex `openSimplexWeights n`. -/
theorem softmax_mem_openSimplexWeights {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    softmax z ∈ openSimplexWeights n :=
  ⟨fun i ↦ softmax_pos z i, sum_softmax_eq_one z⟩

/-- The softmax map is `C^∞` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_softmax {n : ℕ} : ContDiff ℝ ∞ (softmax (n := n)) := by
  have hcoord : ∀ j : Fin n, ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) :=
    fun j ↦ by
      change ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) z)
      exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  have hcomp : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ Real.exp (z i) / ∑ j : Fin n, Real.exp (z j)) := by
    rw [contDiff_pi]
    intro i
    have hnum : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (z i)) :=
      Real.contDiff_exp.comp (hcoord i)
    have hden : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, Real.exp (z j)) :=
      ContDiff.sum fun j _ ↦ Real.contDiff_exp.comp (hcoord j)
    have hne : ∀ z : EuclideanSpace ℝ (Fin n), (∑ j : Fin n, Real.exp (z j)) ≠ 0 := fun z ↦
      (Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) ⟨i, Finset.mem_univ i⟩).ne'
    exact hnum.div hden hne
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp hcomp

/-- The softmax map is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_softmax {n : ℕ} : Continuous (softmax (n := n)) :=
  contDiff_softmax.continuous

end Softmax

/-! ### 4. Matrix-Valued Riemannian Metric on an Open Subset of Euclidean Space -/

section OpenMatrixRiemannianMetric

private def ambientMatrixBilinear {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ :=
  let e := NormedSpace.fromTangentSpace x
  (e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
    (TauCeti.Manifold.matrixBilinearForm (g x))

private theorem contMDiffAt_ambientMatrixBilinear {d : ℕ} {m : ℕ∞ω}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun x ↦ g x i j) U)
    (x₀ : U) :
    ContMDiffAt (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) m
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y (ambientMatrixBilinear g y))
      (x₀ : EuclideanSpace ℝ (Fin d)) := by
  rw [contMDiffAt_section_iff]
  have hmat : ContDiffAt ℝ m (fun y ↦ TauCeti.Manifold.matrixBilinearForm (g y)) x₀.1 := by
    simpa [TauCeti.Manifold.matrixBilinearForm_def] using
      ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
        ((hg_smooth i j).contDiffAt (U.isOpen.mem_nhds x₀.2)).smul contDiffAt_const
  refine hmat.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  ext v w
  dsimp only
  rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := x₀.1) (x := y) (by simp)]
  have hcc (z : EuclideanSpace ℝ (Fin d)) :
      tangentCoordChange (𝓡 d) x₀.1 y y z = z :=
    tangentCoordChange_self (I := 𝓡 d) (x := y) (by simp)
  rw [hcc v, hcc w]
  rfl

/-- A `C^m` Riemannian metric on an open subset `U` of `EuclideanSpace ℝ (Fin d)`, induced by a
matrix-valued field `g` whose entries are `C^m` on `U` and whose values on `U` are symmetric
positive-definite matrices. -/
def openMatrixRiemannianMetric {d : ℕ} {m : ℕ∞ω}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun x ↦ g x i j) U)
    (hg_pos : ∀ x ∈ U, (g x).PosDef) :
    Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x) where
  inner x :=
    let e := tangentSpaceCastModel (𝓡 d) x
    (e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
      (TauCeti.Manifold.matrixBilinearForm (g x.1))
  symm x v w := by
    simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.refl_apply]
    exact TauCeti.Manifold.matrixBilinearForm_symm (hg_pos x.1 x.2).isHermitian _ _
  pos x v hv := by
    simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.refl_apply, TauCeti.Manifold.matrixBilinearForm_apply]
    exact ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos (g x.1)).1
      (hg_pos x.1 x.2)).2 _ ((tangentSpaceCastModel (𝓡 d) x).map_ne_zero_iff.mpr hv)
  isVonNBounded x := by
    have hE : Bornology.IsVonNBounded ℝ
        {v : EuclideanSpace ℝ (Fin d) | TauCeti.Manifold.matrixBilinearForm (g x.1) v v < 1} :=
      (TauCeti.Manifold.matrixBilinearForm (g x.1)).isVonNBounded_setOf_lt_one_of_pos
        fun v hv ↦ by
          simpa only [TauCeti.Manifold.matrixBilinearForm_apply] using
            ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos (g x.1)).1
              (hg_pos x.1 x.2)).2 v hv
    refine (hE.image (tangentSpaceCastModel (𝓡 d) x).symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨tangentSpaceCastModel (𝓡 d) x v, ?_, by simp⟩
    simpa [ContinuousLinearEquiv.arrowCongr_apply] using hv
  contMDiff x := by
    refine (TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
      (contMDiffAt_ambientMatrixBilinear U g hg_smooth x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    congr 1
    ext v w
    simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, ambientMatrixBilinear,
      ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.refl_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    rfl

/-- Definitional unfolding of the fiberwise bilinear form of `openMatrixRiemannianMetric`. -/
theorem openMatrixRiemannianMetric_def {d : ℕ} {m : ℕ∞ω}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun x ↦ g x i j) U)
    (hg_pos : ∀ x ∈ U, (g x).PosDef) (x : U) :
    (openMatrixRiemannianMetric U g hg_smooth hg_pos).inner x =
      ((tangentSpaceCastModel (𝓡 d) x).symm.arrowCongr
        ((tangentSpaceCastModel (𝓡 d) x).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
        (TauCeti.Manifold.matrixBilinearForm (g x.1)) :=
  rfl

/-- Evaluation of `openMatrixRiemannianMetric` via `matrixBilinearForm`. -/
theorem openMatrixRiemannianMetric_apply {d : ℕ} {m : ℕ∞ω}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun x ↦ g x i j) U)
    (hg_pos : ∀ x ∈ U, (g x).PosDef) (x : U) (v w : TangentSpace (𝓡 d) x) :
    (openMatrixRiemannianMetric U g hg_smooth hg_pos).inner x v w =
      TauCeti.Manifold.matrixBilinearForm (g x.1)
        (tangentSpaceCastModel (𝓡 d) x v) (tangentSpaceCastModel (𝓡 d) x w) :=
  rfl

/-- Coordinate inner-product formula for `openMatrixRiemannianMetric`. -/
@[simp, grind =]
theorem openMatrixRiemannianMetric_inner {d : ℕ} {m : ℕ∞ω}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun x ↦ g x i j) U)
    (hg_pos : ∀ x ∈ U, (g x).PosDef) (x : U) (v w : TangentSpace (𝓡 d) x) :
    (openMatrixRiemannianMetric U g hg_smooth hg_pos).inner x v w =
      ∑ i : Fin d, ∑ j : Fin d,
        g x.1 i j * (tangentSpaceCastModel (𝓡 d) x v) i *
          (tangentSpaceCastModel (𝓡 d) x w) j := by
  rw [openMatrixRiemannianMetric_apply]
  exact TauCeti.Manifold.matrixBilinearForm_apply (g x.1) _ _

/-- Evaluation of `openMatrixRiemannianMetric` in terms of `Matrix.toEuclideanLin`. -/
theorem openMatrixRiemannianMetric_inner_eq_inner_toEuclideanLin {d : ℕ} {m : ℕ∞ω}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hg_smooth : ∀ i j, ContDiffOn ℝ m (fun x ↦ g x i j) U)
    (hg_pos : ∀ x ∈ U, (g x).PosDef) (x : U) (v w : TangentSpace (𝓡 d) x) :
    (openMatrixRiemannianMetric U g hg_smooth hg_pos).inner x v w =
      inner ℝ (tangentSpaceCastModel (𝓡 d) x v)
        (Matrix.toEuclideanLin (g x.1) (tangentSpaceCastModel (𝓡 d) x w)) := by
  rw [openMatrixRiemannianMetric_apply]
  exact TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin (g x.1) _ _

section WithMetricOpen

variable {d : ℕ} {m : ℕ∞ω}
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ m (fun x ↦ g x i j) U}
  {hg_pos : ∀ x ∈ U, (g x).PosDef}

/-- `WithMetric (openMatrixRiemannianMetric ...)` is regular (`RegularSpace`). -/
instance instRegularSpaceWithMetricOpen :
    RegularSpace (TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) :=
  (TauCeti.WithMetric.homeomorph _).isInducing.regularSpace

/-- `WithMetric (openMatrixRiemannianMetric ...)` is `T₀`. -/
instance instT0SpaceWithMetricOpen :
    T0Space (TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t0Space

/-- `WithMetric (openMatrixRiemannianMetric ...)` is Hausdorff (`T2Space`). -/
instance instT2SpaceWithMetricOpen :
    T2Space (TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t2Space

/-- `WithMetric (openMatrixRiemannianMetric ...)` is preconnected when `U` is preconnected. -/
instance instPreconnectedSpaceWithMetricOpen [PreconnectedSpace U] :
    PreconnectedSpace (TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) :=
  preconnectedSpace_iff_univ.mpr <| by
    simpa only [← (TauCeti.WithMetric.homeomorph _).symm.surjective.range_eq, image_univ] using
      isPreconnected_univ.image _ (TauCeti.WithMetric.homeomorph _).symm.continuous.continuousOn

/-- `WithMetric (openMatrixRiemannianMetric ...)` is connected when `U` is connected. -/
instance instConnectedSpaceWithMetricOpen [ConnectedSpace U] :
    ConnectedSpace (TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) :=
  (TauCeti.WithMetric.homeomorph _).symm.surjective.connectedSpace
    (TauCeti.WithMetric.homeomorph _).symm.continuous

/-- The Riemannian metric space structure on `WithMetric (openMatrixRiemannianMetric ...)` when `U`
is preconnected, sharing the manifold topology definitionally. -/
@[reducible]
instance instMetricSpaceWithMetricOpen [PreconnectedSpace U] :
    MetricSpace (TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 d) _

/-- `WithMetric (openMatrixRiemannianMetric ...)` equipped with its induced Riemannian metric space
structure satisfies `IsRiemannianManifold` when `U` is preconnected. -/
instance instIsRiemannianManifoldWithMetricOpen [PreconnectedSpace U] :
    IsRiemannianManifold (𝓡 d)
      (TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) :=
  inferInstance

private lemma tangentSpaceCastModel_mfderiv_ofWithMetric
    (p : TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos))
    (v : TangentSpace (𝓡 d) p) :
    tangentSpaceCastModel (𝓡 d) p.ofWithMetric
        (mfderiv (𝓡 d) (𝓡 d) TauCeti.WithMetric.ofWithMetric p v) =
      tangentSpaceCastModel (𝓡 d) p v := by
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

/-- Fiberwise Riemannian inner product on `WithMetric (openMatrixRiemannianMetric ...)` read
through `tangentSpaceCastModel`. -/
@[simp, grind =]
theorem inner_withMetric_openMatrixRiemannianMetric
    (p : TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos))
    (v w : TangentSpace (𝓡 d) p) :
    inner ℝ v w =
      ∑ i : Fin d, ∑ j : Fin d,
        g p.ofWithMetric.1 i j *
          (tangentSpaceCastModel (𝓡 d) p v) i *
          (tangentSpaceCastModel (𝓡 d) p w) j := by
  rw [TauCeti.WithMetric.inner_def, openMatrixRiemannianMetric_inner,
    tangentSpaceCastModel_mfderiv_ofWithMetric, tangentSpaceCastModel_mfderiv_ofWithMetric]

/-- Squared Riemannian norm on `WithMetric (openMatrixRiemannianMetric ...)` read through
`tangentSpaceCastModel`. -/
@[simp, grind =]
theorem norm_sq_withMetric_openMatrixRiemannianMetric
    (p : TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos))
    (v : TangentSpace (𝓡 d) p) :
    ‖v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        g p.ofWithMetric.1 i j *
          (tangentSpaceCastModel (𝓡 d) p v) i *
          (tangentSpaceCastModel (𝓡 d) p v) j := by
  rw [← real_inner_self_eq_norm_sq, inner_withMetric_openMatrixRiemannianMetric]

/-- Reading a curve in `WithMetric (openMatrixRiemannianMetric ...)` in charts recovers its ambient
coordinate curve in `EuclideanSpace ℝ (Fin d)`. -/
theorem writtenInExtChartAt_withMetric_open
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) (t : ℝ) :
    writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 d) t γ =
      Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ := by
  funext r
  simp [writtenInExtChartAt, extChartAt, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_coe]

/-- Within-set manifold differentiability of a curve in
`WithMetric (openMatrixRiemannianMetric ...)` is equivalent to Fréchet differentiability of its
ambient coordinate curve. -/
theorem mdifferentiableWithinAt_withMetric_open_iff
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos))
    (s : Set ℝ) (t : ℝ) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 d) γ s t ↔
      DifferentiableWithinAt ℝ (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t := by
  let gM := openMatrixRiemannianMetric U g hg_smooth hg_pos
  constructor
  · intro h
    have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 d)
        (TauCeti.WithMetric.ofWithMetric ∘ γ) s t :=
      (TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiable one_ne_zero
        (γ t)).comp_mdifferentiableWithinAt t h
    have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 d)
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t :=
      (contMDiff_subtype_val.mdifferentiable one_ne_zero _).comp_mdifferentiableWithinAt t h1
    exact mdifferentiableWithinAt_iff_differentiableWithinAt.mp h2
  · intro hd
    have hcont_sub : ContinuousWithinAt (TauCeti.WithMetric.ofWithMetric ∘ γ) s t :=
      Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hd.continuousWithinAt
    have hcont : ContinuousWithinAt γ s t := by
      simpa [Function.comp_def, TauCeti.WithMetric.toWithMetric_ofWithMetric] using
        (TauCeti.WithMetric.continuous_toWithMetric (g := gM)).continuousAt.comp_continuousWithinAt
          hcont_sub
    rw [mdifferentiableWithinAt_iff]
    refine ⟨hcont, ?_⟩
    change DifferentiableWithinAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 d) t γ) _ _
    rw [writtenInExtChartAt_withMetric_open]
    simpa [extChartAt] using hd

/-- Smoothness (`C^k`) on a set `s` of a curve in `WithMetric (openMatrixRiemannianMetric ...)` is
equivalent to ambient `ContDiffOn ℝ k` of its coordinate curve. -/
theorem contMDiffOn_withMetric_open_iff {k : ℕ∞ω}
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos))
    (s : Set ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) k γ s ↔
      ContDiffOn ℝ k (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s := by
  let gM := openMatrixRiemannianMetric U g hg_smooth hg_pos
  rw [← contMDiffOn_iff_contDiffOn]
  constructor
  · intro h
    exact contMDiff_subtype_val.comp_contMDiffOn
      (TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn h)
  · intro h
    have hsub : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) k (TauCeti.WithMetric.ofWithMetric ∘ γ) s :=
      (TauCeti.ContMDiffOn.subtypeVal_comp_iff U
        (TauCeti.WithMetric.ofWithMetric ∘ γ) s).mp h
    simpa [Function.comp_def, TauCeti.WithMetric.toWithMetric_ofWithMetric] using
      (TauCeti.WithMetric.contMDiff_toWithMetric (g := gM)).comp_contMDiffOn hsub

/-- Lifting a curve `c : ℝ → U` into `WithMetric (openMatrixRiemannianMetric ...)` is `C^k` on `s`
if and only if `Subtype.val ∘ c` is `ContDiffOn ℝ k` on `s`. -/
theorem contMDiffOn_toWithMetric_comp_iff {k : ℕ∞ω} (c : ℝ → U) (s : Set ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) k
        (TauCeti.WithMetric.toWithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos) ∘ c)
        s ↔
      ContDiffOn ℝ k (Subtype.val ∘ c) s := by
  simpa [Function.comp_def] using
    contMDiffOn_withMetric_open_iff (U := U) (g := g) (hg_smooth := hg_smooth)
      (hg_pos := hg_pos)
      (TauCeti.WithMetric.toWithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos) ∘ c) s

/-- Coordinate reading lemma for `mfderivWithin` of a curve in
`WithMetric (openMatrixRiemannianMetric ...)`. -/
theorem tangentSpaceCastModel_mfderivWithin_withMetric_open
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos))
    (s : Set ℝ) (t : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    tangentSpaceCastModel (𝓡 d) (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 d) γ s t v) =
      fderivWithin ℝ (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) t v) := by
  have hcomp : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 d) t γ =
      Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ :=
    writtenInExtChartAt_withMetric_open γ t
  have hset : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' s ∩ range 𝓘(ℝ, ℝ) = s := by
    simp [extChartAt]
  by_cases h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 d) γ s t
  · simp only [mfderivWithin, h, ↓reduceIte, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [hcomp, hset]
    rfl
  · have h' : ¬ DifferentiableWithinAt ℝ
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t :=
      (mdifferentiableWithinAt_withMetric_open_iff γ s t).not.mp h
    rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt h,
      fderivWithin_zero_of_not_differentiableWithinAt h']
    simp

/-- Coordinate reading lemma for `TauCeti.Manifold.curveVelocityWithin` of a curve in
`WithMetric (openMatrixRiemannianMetric ...)`. -/
theorem tangentSpaceCastModel_curveVelocityWithin_withMetric_open
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos))
    (s : Set ℝ) (t : ℝ) :
    tangentSpaceCastModel (𝓡 d) (γ t) (TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ s t) =
      derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t := by
  rw [TauCeti.Manifold.curveVelocityWithin_apply]
  change tangentSpaceCastModel (𝓡 d) (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 d) γ s t
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (1 : ℝ))) = _
  rw [tangentSpaceCastModel_mfderivWithin_withMetric_open,
    (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).apply_symm_apply, fderivWithin_derivWithin]

/-- Coordinate reading lemma for `TauCeti.Manifold.curveVelocity` of a curve in
`WithMetric (openMatrixRiemannianMetric ...)`. -/
theorem tangentSpaceCastModel_curveVelocity_withMetric_open
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) (t : ℝ) :
    tangentSpaceCastModel (𝓡 d) (γ t) (TauCeti.Manifold.curveVelocity (𝓡 d) γ t) =
      deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t := by
  rw [← TauCeti.Manifold.curveVelocityWithin_univ,
    tangentSpaceCastModel_curveVelocityWithin_withMetric_open, derivWithin_univ]

/-- Squared Riemannian speed of a curve `γ` in `WithMetric (openMatrixRiemannianMetric ...)`
expressed in ambient coordinates via `derivWithin`. -/
theorem norm_sq_curveVelocityWithin_withMetric_open
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos))
    (s : Set ℝ) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ s t‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        g (γ t).ofWithMetric.1 i j *
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t) i *
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t) j := by
  rw [norm_sq_withMetric_openMatrixRiemannianMetric,
    tangentSpaceCastModel_curveVelocityWithin_withMetric_open]

/-- Squared Riemannian speed of a curve `γ` in `WithMetric (openMatrixRiemannianMetric ...)`
expressed in ambient coordinates via `deriv`. -/
theorem norm_sq_curveVelocity_withMetric_open
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (𝓡 d) γ t‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        g (γ t).ofWithMetric.1 i j *
          (deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t) i *
          (deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t) j := by
  rw [norm_sq_withMetric_openMatrixRiemannianMetric,
    tangentSpaceCastModel_curveVelocity_withMetric_open]

/-- The metric coefficient functions on `WithMetric (openMatrixRiemannianMetric ...)` are `C^m` on
every subset of the manifold. -/
theorem contMDiffOn_chartMetric_openMatrixRiemannianMetric
    (s : Set (TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos)))
    (i j : Fin d) :
    ContMDiffOn (𝓡 d) 𝓘(ℝ) m
      (fun x : TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos) ↦
        g x.ofWithMetric.1 i j) s := by
  have hU : ContMDiffOn (𝓡 d) 𝓘(ℝ) m (fun x : U ↦ g x.1 i j) Set.univ := by
    have hcont : ContMDiffOn (𝓡 d) 𝓘(ℝ) m (fun x : EuclideanSpace ℝ (Fin d) ↦ g x i j) U :=
      contMDiffOn_iff_contDiffOn.mpr (hg_smooth i j)
    exact hcont.comp (contMDiff_subtype_val (I := 𝓡 d) (U := U)).contMDiffOn
      fun x _ ↦ x.2
  have hW : ContMDiff (𝓡 d) 𝓘(ℝ) m
      (fun x : TauCeti.WithMetric (openMatrixRiemannianMetric U g hg_smooth hg_pos) ↦
        g x.ofWithMetric.1 i j) :=
    (contMDiffOn_univ.mp hU).comp TauCeti.WithMetric.contMDiff_ofWithMetric
  exact hW.contMDiffOn

end WithMetricOpen

end OpenMatrixRiemannianMetric

end Papers.arxiv_2609_22459

end
end
