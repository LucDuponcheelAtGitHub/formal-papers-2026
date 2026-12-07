module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2604_02354.BregmanDefs
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Papers.arxiv_2604_02354.Firewall
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Bregman-Voronoi Tessellations, $\varepsilon$-Interiors, Hessian Matrices, and Zador Constants

Shared non-`@[expose]` definitions and API bridges for the existence and asymptotic quantization
theorems of Boutoille and Pagès (*Zador Theorem for optimal quantization with respect to Bregman
divergences*, `arXiv:2604.02354`):

1. **Real-valued Bregman quantization wrappers and `n`-tuple distortion `G_{r,n}`**: real-valued
   distortion and error (`realBregmanQuantDistortion`, `realBregmanQuantError`,
   `realBregmanOptQuantDistortion`, `realBregmanOptQuantError`), tuple distortion
   `bregmanTupleDistortion` / `realBregmanTupleDistortion`, and equivalence of infima over `U^n`
   and finite codebooks `Γ ⊆ U` of size `≤ n`.
2. **Bregman-Voronoi cells**: closed (`bregmanVoronoiClosed`), open (`bregmanVoronoiOpen`), and
   lexicographic Borel (`bregmanVoronoiCell`) Voronoi partitions in `U`, affine bisector identity,
   gradient injectivity under strict convexity, exact characterization
   `interior (bregmanVoronoiClosed F U x i) = bregmanVoronoiOpen F U x i`, and containment of
   `frontier (bregmanVoronoiCell F U x i) ∩ U` in pairwise bisectors `W_i(x) ∩ W_j(x)`.
3. **$\varepsilon$-interiors and compact exhaustion**: `epsInterior U ε` (defined via `infEdist` to
   handle `U = Set.univ` cleanly without junk `infDist x ∅ = 0`), openness, convexity, closure
   nesting `closure (epsInterior U ε) ⊆ epsInterior U ε'`, and monotone compact exhaustion
   `compactExhaustion U k` of open `U`.
4. **Hessian matrix, Bregman Zador constant, and matrix-field quantization**: `hessianMatrix F x`,
   positivity/positive-definiteness and strict-convexity bridges, `bregmanZadorConst` /
   `realBregmanZadorConst`, and Section 6 matrix-field quantization carriers (`matrixFieldCost`,
   `matrixFieldSqrtDist`, `matrixFieldQuantDistortion`, `matrixFieldQuantError`,
   `matrixFieldOptQuantDistortion`, `matrixFieldOptQuantError`, `realMatrixFieldOptQuantError`,
   `matrixFieldZadorConst`, `realMatrixFieldZadorConst`).

## Main declarations

- `Papers.«arxiv-2604.02354».realBregmanQuantDistortion`,
  `Papers.«arxiv-2604.02354».realBregmanQuantError`,
  `Papers.«arxiv-2604.02354».realBregmanOptQuantDistortion`,
  `Papers.«arxiv-2604.02354».realBregmanOptQuantError`,
  `Papers.«arxiv-2604.02354».bregmanTupleDistortion`,
  `Papers.«arxiv-2604.02354».realBregmanTupleDistortion`
- `Papers.«arxiv-2604.02354».bregmanVoronoiClosed`,
  `Papers.«arxiv-2604.02354».bregmanVoronoiOpen`,
  `Papers.«arxiv-2604.02354».bregmanVoronoiCell`,
  `Papers.«arxiv-2604.02354».interior_bregmanVoronoiClosed_eq`,
  `Papers.«arxiv-2604.02354».frontier_bregmanVoronoiCell_inter_subset`
- `Papers.«arxiv-2604.02354».epsInterior`,
  `Papers.«arxiv-2604.02354».convex_epsInterior`,
  `Papers.«arxiv-2604.02354».closure_epsInterior_subset_of_lt`,
  `Papers.«arxiv-2604.02354».compactExhaustion`
- `Papers.«arxiv-2604.02354».hessianMatrix`,
  `Papers.«arxiv-2604.02354».strictConvexOn_of_hessianMatrix_posDef`,
  `Papers.«arxiv-2604.02354».bregmanZadorConst`,
  `Papers.«arxiv-2604.02354».realBregmanZadorConst`
- `Papers.«arxiv-2604.02354».matrixFieldCost`,
  `Papers.«arxiv-2604.02354».matrixFieldOptQuantError`,
  `Papers.«arxiv-2604.02354».matrixFieldZadorConst`,
  `Papers.«arxiv-2604.02354».realMatrixFieldZadorConst`

## Source correspondence

- Tuple distortion `G_{r,n}` and Bregman-Voronoi partitions: Section 3.1.
- `epsInterior`, `hessianMatrix`, and `bregmanZadorConst`: Section 4.1 and Section 5.2 (Step 8).
- `matrixFieldCost`, `matrixFieldOptQuantError`, and `matrixFieldZadorConst`: Section 6.

## Formalization notes

None for the definitions and bridges in this module; note that `epsInterior U ε` uses extended
metric distance `Metric.infEdist x Uᶜ` so that `U = Set.univ` satisfies
`epsInterior Set.univ ε = Set.univ` rather than collapsing under real `Metric.infDist x ∅ = 0`.
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Real Bregman Quantization Wrappers and Tuple Distortion -/

section RealAndTupleDistortion

variable {d : ℕ}

/-- Real-valued `r`-th power Bregman quantization distortion. -/
def realBregmanQuantDistortion (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (bregmanQuantDistortion F P r Γ).toReal

theorem realBregmanQuantDistortion_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    realBregmanQuantDistortion F P r Γ = (bregmanQuantDistortion F P r Γ).toReal := by rfl

@[simp]
theorem realBregmanQuantDistortion_nonneg (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    0 ≤ realBregmanQuantDistortion F P r Γ :=
  ENNReal.toReal_nonneg

/-- Real-valued `(r, φ_F)`-mean Bregman quantization error. -/
def realBregmanQuantError (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (bregmanQuantError F P r Γ).toReal

theorem realBregmanQuantError_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    realBregmanQuantError F P r Γ = (bregmanQuantError F P r Γ).toReal := by rfl

@[simp]
theorem realBregmanQuantError_nonneg (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    0 ≤ realBregmanQuantError F P r Γ :=
  ENNReal.toReal_nonneg

/-- Real-valued optimal `n`-point `r`-th power Bregman quantization distortion over `U`. -/
def realBregmanOptQuantDistortion (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) : ℝ :=
  (bregmanOptQuantDistortion F P U r n).toReal

theorem realBregmanOptQuantDistortion_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    realBregmanOptQuantDistortion F P U r n =
      (bregmanOptQuantDistortion F P U r n).toReal := by rfl

@[simp]
theorem realBregmanOptQuantDistortion_nonneg (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    0 ≤ realBregmanOptQuantDistortion F P U r n :=
  ENNReal.toReal_nonneg

/-- Real-valued optimal `n`-point `(r, φ_F)`-mean Bregman quantization error over `U`. -/
def realBregmanOptQuantError (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) : ℝ :=
  (bregmanOptQuantError F P U r n).toReal

theorem realBregmanOptQuantError_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    realBregmanOptQuantError F P U r n = (bregmanOptQuantError F P U r n).toReal := by rfl

@[simp]
theorem realBregmanOptQuantError_nonneg (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    0 ≤ realBregmanOptQuantError F P U r n :=
  ENNReal.toReal_nonneg

theorem realBregmanOptQuantError_rpow (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    realBregmanOptQuantError F P U r n ^ r = realBregmanOptQuantDistortion F P U r n := by
  rw [realBregmanOptQuantError_def, realBregmanOptQuantDistortion_def,
    ENNReal.toReal_rpow, bregmanOptQuantError_rpow F P U hr.ne' n]

theorem realBregmanOptQuantError_eq_rpow_distortion (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    realBregmanOptQuantError F P U r n =
      realBregmanOptQuantDistortion F P U r n ^ (1 / r) := by
  rw [realBregmanOptQuantError_def, realBregmanOptQuantDistortion_def,
    bregmanOptQuantError_def, optQuantizationError_def, bregmanOptQuantDistortion_def,
    ← ENNReal.toReal_rpow]

/-- Extended `n`-tuple Bregman quantization distortion `G_{r,n}(x_1, ..., x_n)`. -/
def bregmanTupleDistortion (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  bregmanQuantDistortion F P r (Finset.univ.image x)

theorem bregmanTupleDistortion_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bregmanTupleDistortion F P r x = bregmanQuantDistortion F P r (Finset.univ.image x) := by rfl

/-- Real-valued `n`-tuple Bregman quantization distortion `G_{r,n}(x_1, ..., x_n)`. -/
def realBregmanTupleDistortion (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (bregmanTupleDistortion F P r x).toReal

theorem realBregmanTupleDistortion_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    realBregmanTupleDistortion F P r x = (bregmanTupleDistortion F P r x).toReal := by rfl

@[simp]
theorem realBregmanTupleDistortion_nonneg (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ realBregmanTupleDistortion F P r x :=
  ENNReal.toReal_nonneg

/-- For `1 ≤ n`, the infimum of `bregmanTupleDistortion` over `n`-tuples in `U^n` coincides with
`bregmanOptQuantDistortion F P U r n`. -/
theorem iInf_bregmanTupleDistortion_eq_bregmanOptQuantDistortion
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (P : Measure (EuclideanSpace ℝ (Fin d)))
    (U : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (⨅ (x : Fin n → EuclideanSpace ℝ (Fin d)) (_ : ∀ i, x i ∈ U),
      bregmanTupleDistortion F P r x) = bregmanOptQuantDistortion F P U r n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine le_antisymm ?_ ?_
  · rw [bregmanOptQuantDistortion_def, optQuantizationDistortion_def]
    refine le_iInf fun Γ ↦ le_iInf fun hΓU ↦ le_iInf fun hΓne ↦ le_iInf fun hΓcard ↦ ?_
    obtain ⟨a₀, ha₀⟩ := hΓne
    let e := Γ.equivFin
    let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
      if hi : (i : ℕ) < Γ.card then (e.symm ⟨i, hi⟩ : EuclideanSpace ℝ (Fin d)) else a₀
    have hxU : ∀ i, x i ∈ U := fun i ↦ by
      dsimp only [x]
      split_ifs with hi
      · exact hΓU (e.symm ⟨i, hi⟩).2
      · exact hΓU ha₀
    have himg : Finset.univ.image x = Γ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        dsimp only [x]
        split_ifs with hi
        · exact (e.symm ⟨i, hi⟩).2
        · exact ha₀
      · intro hy
        let k := e ⟨y, hy⟩
        refine ⟨⟨k.1, k.2.trans_le hΓcard⟩, ?_⟩
        simp only [x, k.2, ↓reduceDIte]
        have hkeq : (⟨k.1, k.2⟩ : Fin Γ.card) = k := Fin.ext rfl
        rw [hkeq, Equiv.symm_apply_apply]
    refine iInf₂_le_of_le x hxU ?_
    rw [bregmanTupleDistortion_def, himg, bregmanQuantDistortion_def]
  · refine le_iInf fun x ↦ le_iInf fun hxU ↦ ?_
    have hsub : ((Finset.univ.image x : Finset _) : Set _) ⊆ U := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact hxU i
    have hne : (Finset.univ.image x).Nonempty :=
      Finset.univ_nonempty.image x
    have hcard : (Finset.univ.image x).card ≤ n :=
      Finset.card_image_le.trans_eq (by simp)
    exact bregmanOptQuantDistortion_le_of_subset F P U r hsub hne hcard

end RealAndTupleDistortion

/-! ### 2. Bregman-Voronoi Tessellations -/

section BregmanVoronoi

variable {d : ℕ}

/-- Affine bisector identity: `bregmanDiv F ξ a - bregmanDiv F ξ b` is affine in `ξ`. -/
theorem bregmanDiv_sub_bregmanDiv_eq (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ a b : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv F ξ a - bregmanDiv F ξ b =
      F b - F a + ⟪gradient F a, a⟫_ℝ - ⟪gradient F b, b⟫_ℝ +
        ⟪gradient F b - gradient F a, ξ⟫_ℝ := by
  rw [bregmanDiv_def, bregmanDiv_def]
  simp only [inner_sub_left, inner_sub_right]
  ring

/-- Under strict convexity on an open set `U`, `gradient F` is injective on `U`. -/
theorem gradient_ne_of_strictConvexOn {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : StrictConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {a b : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    gradient F a ≠ gradient F b := by
  intro hEq
  have h1 : 0 < bregmanDiv F a b := bregmanDiv_pos_of_strictConvexOn hF hU hFd ha hb hab
  have h2 : 0 < bregmanDiv F b a := bregmanDiv_pos_of_strictConvexOn hF hU hFd hb ha hab.symm
  have hsum : bregmanDiv F a b + bregmanDiv F b a = ⟪gradient F a - gradient F b, a - b⟫_ℝ := by
    rw [bregmanDiv_def, bregmanDiv_def]
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [hEq, sub_self, inner_zero_left] at hsum
  linarith

/-- Closed Bregman-Voronoi region `W_i(x) = {ξ ∈ U | ∀ j, φ_F(ξ, x_i) ≤ φ_F(ξ, x_j)}`. -/
def bregmanVoronoiClosed (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ ∈ U | ∀ j, bregmanDiv F ξ (x i) ≤ bregmanDiv F ξ (x j)}

theorem bregmanVoronoiClosed_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    bregmanVoronoiClosed F U x i =
      {ξ ∈ U | ∀ j, bregmanDiv F ξ (x i) ≤ bregmanDiv F ξ (x j)} := by rfl

@[simp]
theorem mem_bregmanVoronoiClosed_iff {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ bregmanVoronoiClosed F U x i ↔
      ξ ∈ U ∧ ∀ j, bregmanDiv F ξ (x i) ≤ bregmanDiv F ξ (x j) := by rfl

/-- Strict open Bregman-Voronoi region
`{ξ ∈ U | ∀ j, x j ≠ x i → φ_F(ξ, x_i) < φ_F(ξ, x_j)}`. -/
def bregmanVoronoiOpen (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ ∈ U | ∀ j, x j ≠ x i → bregmanDiv F ξ (x i) < bregmanDiv F ξ (x j)}

theorem bregmanVoronoiOpen_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    bregmanVoronoiOpen F U x i =
      {ξ ∈ U | ∀ j, x j ≠ x i → bregmanDiv F ξ (x i) < bregmanDiv F ξ (x j)} := by rfl

@[simp]
theorem mem_bregmanVoronoiOpen_iff {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ bregmanVoronoiOpen F U x i ↔
      ξ ∈ U ∧ ∀ j, x j ≠ x i → bregmanDiv F ξ (x i) < bregmanDiv F ξ (x j) := by rfl

/-- Canonical lexicographic Borel Bregman-Voronoi partition `C_i(x)` of `U`. -/
def bregmanVoronoiCell (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ ∈ U | (∀ j < i, bregmanDiv F ξ (x i) < bregmanDiv F ξ (x j)) ∧
    (∀ j, i ≤ j → bregmanDiv F ξ (x i) ≤ bregmanDiv F ξ (x j))}

theorem bregmanVoronoiCell_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    bregmanVoronoiCell F U x i =
      {ξ ∈ U | (∀ j < i, bregmanDiv F ξ (x i) < bregmanDiv F ξ (x j)) ∧
        (∀ j, i ≤ j → bregmanDiv F ξ (x i) ≤ bregmanDiv F ξ (x j))} := by rfl

@[simp]
theorem mem_bregmanVoronoiCell_iff {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ bregmanVoronoiCell F U x i ↔
      ξ ∈ U ∧ (∀ j < i, bregmanDiv F ξ (x i) < bregmanDiv F ξ (x j)) ∧
        (∀ j, i ≤ j → bregmanDiv F ξ (x i) ≤ bregmanDiv F ξ (x j)) := by rfl

theorem bregmanVoronoiCell_subset_closed (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    bregmanVoronoiCell F U x i ⊆ bregmanVoronoiClosed F U x i := by
  intro ξ hξ
  refine ⟨hξ.1, fun j ↦ ?_⟩
  rcases lt_or_ge j i with hlt | hge
  · exact (hξ.2.1 j hlt).le
  · exact hξ.2.2 j hge

theorem bregmanVoronoiClosed_subset (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    bregmanVoronoiClosed F U x i ⊆ U := fun _ h ↦ h.1

theorem convex_bregmanVoronoiClosed {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : Convex ℝ U) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Convex ℝ (bregmanVoronoiClosed F U x i) := by
  intro ξ hξ ζ hζ a b ha hb hab
  refine ⟨hU hξ.1 hζ.1 ha hb hab, fun j ↦ ?_⟩
  let c : ℝ := F (x j) - F (x i) + ⟪gradient F (x i), x i⟫_ℝ - ⟪gradient F (x j), x j⟫_ℝ
  let v : EuclideanSpace ℝ (Fin d) := gradient F (x j) - gradient F (x i)
  have h1 : c + ⟪v, ξ⟫_ℝ ≤ 0 := by
    simpa [c, v, bregmanDiv_sub_bregmanDiv_eq] using sub_nonpos.mpr (hξ.2 j)
  have h2 : c + ⟪v, ζ⟫_ℝ ≤ 0 := by
    simpa [c, v, bregmanDiv_sub_bregmanDiv_eq] using sub_nonpos.mpr (hζ.2 j)
  rw [← sub_nonpos, bregmanDiv_sub_bregmanDiv_eq]
  change c + ⟪v, a • ξ + b • ζ⟫_ℝ ≤ 0
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hlin : c + (a * ⟪v, ξ⟫_ℝ + b * ⟪v, ζ⟫_ℝ) =
      a * (c + ⟪v, ξ⟫_ℝ) + b * (c + ⟪v, ζ⟫_ℝ) := by
    calc c + (a * ⟪v, ξ⟫_ℝ + b * ⟪v, ζ⟫_ℝ)
      _ = (a + b) * c + (a * ⟪v, ξ⟫_ℝ + b * ⟪v, ζ⟫_ℝ) := by rw [hab, one_mul]
      _ = a * (c + ⟪v, ξ⟫_ℝ) + b * (c + ⟪v, ζ⟫_ℝ) := by ring
  rw [hlin]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h1) (mul_nonpos_of_nonneg_of_nonpos hb h2)

theorem measurableSet_bregmanVoronoiClosed (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    MeasurableSet (bregmanVoronoiClosed F U x i) := by
  have heq : bregmanVoronoiClosed F U x i =
      U ∩ ⋂ j : Fin n, {ξ | bregmanDiv F ξ (x i) - bregmanDiv F ξ (x j) ≤ 0} := by
    ext ξ
    simp [bregmanVoronoiClosed]
  rw [heq]
  refine hU.inter (MeasurableSet.iInter fun j ↦ ?_)
  have hcont : Continuous fun ξ ↦ bregmanDiv F ξ (x i) - bregmanDiv F ξ (x j) := by
    simp_rw [bregmanDiv_sub_bregmanDiv_eq]
    fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

theorem measurableSet_bregmanVoronoiCell (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    MeasurableSet (bregmanVoronoiCell F U x i) := by
  have heq : bregmanVoronoiCell F U x i =
      U ∩ (⋂ (j : Fin n) (_ : j < i), {ξ | bregmanDiv F ξ (x i) - bregmanDiv F ξ (x j) < 0}) ∩
        (⋂ (j : Fin n) (_ : i ≤ j), {ξ | bregmanDiv F ξ (x i) - bregmanDiv F ξ (x j) ≤ 0}) := by
    ext ξ
    simp only [mem_bregmanVoronoiCell_iff, Set.mem_inter_iff, Set.mem_iInter, mem_ofPred_eq,
      sub_neg, sub_nonpos]
    tauto
  rw [heq]
  refine (hU.inter ?_).inter ?_
  · refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hcont : Continuous fun ξ ↦ bregmanDiv F ξ (x i) - bregmanDiv F ξ (x j) := by
      simp_rw [bregmanDiv_sub_bregmanDiv_eq]
      fun_prop
    exact isOpen_lt hcont continuous_const |>.measurableSet
  · refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hcont : Continuous fun ξ ↦ bregmanDiv F ξ (x i) - bregmanDiv F ξ (x j) := by
      simp_rw [bregmanDiv_sub_bregmanDiv_eq]
      fun_prop
    exact isClosed_le hcont continuous_const |>.measurableSet

theorem pairwiseDisjoint_bregmanVoronoiCell (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Pairwise (Disjoint on bregmanVoronoiCell F U x) := by
  intro i j hij
  change Disjoint (bregmanVoronoiCell F U x i) (bregmanVoronoiCell F U x j)
  rw [Set.disjoint_left]
  intro ξ hξi hξj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_lt_of_ge (hξi.2.2 j hlt.le) (hξj.2.1 i hlt)
  · exact not_lt_of_ge (hξj.2.2 i hgt.le) (hξi.2.1 j hgt)

theorem iUnion_bregmanVoronoiCell_eq (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (⋃ i, bregmanVoronoiCell F U x i) = U := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  ext ξ
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨i, hi⟩ ↦ hi.1, fun hξ ↦ ?_⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ bregmanDiv F ξ (x j))
  let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ bregmanDiv F ξ (x j) = m)
  have hSne : S.Nonempty := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ bregmanDiv F ξ (x j))
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀.symm⟩⟩
  let i₀ : Fin n := S.min' hSne
  have hi₀_eq : bregmanDiv F ξ (x i₀) = m := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  refine ⟨i₀, hξ, fun j hj ↦ ?_, fun j _ ↦ ?_⟩
  · have hle : m ≤ bregmanDiv F ξ (x j) :=
      Finset.inf'_le (fun k ↦ bregmanDiv F ξ (x k)) (Finset.mem_univ j)
    rw [hi₀_eq]
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩
    exact not_le_of_gt hj (S.min'_le j hjS)
  · rw [hi₀_eq]
    exact Finset.inf'_le (fun k ↦ bregmanDiv F ξ (x k)) (Finset.mem_univ j)

theorem bregmanVoronoiCell_eq_empty_of_eq_lt (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {j i : Fin n} (hji : j < i) (heq : x j = x i) :
    bregmanVoronoiCell F U x i = ∅ := by
  ext ξ
  simp only [mem_bregmanVoronoiCell_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hlt _
  have h := hlt j hji
  rw [heq] at h
  exact (lt_irrefl _ h).elim

theorem bregmanVoronoiOpen_subset_cell_of_ne_lt (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {i : Fin n} (hne : ∀ j < i, x j ≠ x i) :
    bregmanVoronoiOpen F U x i ⊆ bregmanVoronoiCell F U x i := by
  intro ξ hξ
  refine ⟨hξ.1, fun j hj ↦ hξ.2 j (hne j hj), fun j _ ↦ ?_⟩
  by_cases hxj : x j = x i
  · rw [hxj]
  · exact (hξ.2 j hxj).le

/-- Exact topological interior of a closed Bregman-Voronoi cell in `U` under strict convexity. -/
theorem interior_bregmanVoronoiClosed_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : StrictConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, x k ∈ U) (i : Fin n) :
    interior (bregmanVoronoiClosed F U x i) = bregmanVoronoiOpen F U x i := by
  refine Set.Subset.antisymm ?_ ?_
  · intro ξ hξ
    have hξW : ξ ∈ bregmanVoronoiClosed F U x i := interior_subset hξ
    refine ⟨hξW.1, fun j hne ↦ lt_of_le_of_ne (hξW.2 j) fun hEq ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hξ)
    let v : EuclideanSpace ℝ (Fin d) := gradient F (x j) - gradient F (x i)
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr
      (gradient_ne_of_strictConvexOn hF hU hFd (hx j) (hx i) hne)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let t : ℝ := r / (2 * ‖v‖)
    have ht_pos : 0 < t := by positivity
    have hmem : ξ + t • v ∈ Metric.ball ξ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hcalc : t * ‖v‖ = r / 2 := by
        dsimp [t]
        field_simp [hv_pos.ne']
      linarith
    have hW' := (hball hmem).2 j
    have hdiff := bregmanDiv_sub_bregmanDiv_eq F (ξ + t • v) (x i) (x j)
    have hdiff0 := bregmanDiv_sub_bregmanDiv_eq F ξ (x i) (x j)
    rw [hEq, sub_self] at hdiff0
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hdiff
    have hpos_diff : 0 < bregmanDiv F (ξ + t • v) (x i) - bregmanDiv F (ξ + t • v) (x j) := by
      have ht_sq : 0 < t * ‖v‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hv_pos)
      linarith [hdiff, hdiff0]
    linarith [hW']
  · have hopen : IsOpen (bregmanVoronoiOpen F U x i) := by
      have heq : bregmanVoronoiOpen F U x i =
          U ∩ ⋂ (j : Fin n) (_ : x j ≠ x i),
            {ξ | bregmanDiv F ξ (x i) - bregmanDiv F ξ (x j) < 0} := by
        ext ξ
        simp [bregmanVoronoiOpen]
      rw [heq]
      refine hU.inter (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ ?_)
      have hcont : Continuous fun ξ ↦ bregmanDiv F ξ (x i) - bregmanDiv F ξ (x j) := by
        simp_rw [bregmanDiv_sub_bregmanDiv_eq]
        fun_prop
      exact isOpen_lt hcont continuous_const
    refine interior_maximal (fun ξ hξ ↦ ⟨hξ.1, fun j ↦ ?_⟩) hopen
    by_cases hxj : x j = x i
    · rw [hxj]
    · exact (hξ.2 j hxj).le

/-- Inside `U`, the topological boundary of `bregmanVoronoiCell F U x i` is covered by the pairwise
bisectors `W_i(x) ∩ W_j(x)` for `x j ≠ x i`. -/
theorem frontier_bregmanVoronoiCell_inter_subset {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : StrictConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, x k ∈ U) (i : Fin n) :
    frontier (bregmanVoronoiCell F U x i) ∩ U ⊆
      ⋃ (j : Fin n) (_ : x j ≠ x i),
        (bregmanVoronoiClosed F U x i ∩ bregmanVoronoiClosed F U x j) := by
  by_cases hdup : ∃ j < i, x j = x i
  · rcases hdup with ⟨j, hji, heq⟩
    rw [bregmanVoronoiCell_eq_empty_of_eq_lt F U x hji heq, frontier_empty, Set.empty_inter]
    exact Set.empty_subset _
  · push Not at hdup
    intro ξ ⟨hξfr, hξU⟩
    have hclW : closure (bregmanVoronoiClosed F U x i) ∩ U ⊆ bregmanVoronoiClosed F U x i := by
      intro ζ ⟨hζcl, hζU⟩
      refine ⟨hζU, fun j ↦ ?_⟩
      have hclosed : IsClosed {y | bregmanDiv F y (x i) - bregmanDiv F y (x j) ≤ 0} := by
        have hcont : Continuous fun y ↦ bregmanDiv F y (x i) - bregmanDiv F y (x j) := by
          simp_rw [bregmanDiv_sub_bregmanDiv_eq]
          fun_prop
        exact isClosed_le hcont continuous_const
      have hsub : bregmanVoronoiClosed F U x i ⊆
          {y | bregmanDiv F y (x i) - bregmanDiv F y (x j) ≤ 0} :=
        fun y hy ↦ sub_nonpos.mpr (hy.2 j)
      exact sub_nonpos.mp (closure_minimal hsub hclosed hζcl)
    have hξW : ξ ∈ bregmanVoronoiClosed F U x i :=
      hclW ⟨closure_mono (bregmanVoronoiCell_subset_closed F U x i) hξfr.1, hξU⟩
    have hnot_open : ξ ∉ bregmanVoronoiOpen F U x i := by
      intro hξopen
      have hopen_V : IsOpen (bregmanVoronoiOpen F U x i) := by
        rw [← interior_bregmanVoronoiClosed_eq hF hU hFd hx i]
        exact isOpen_interior
      have hint_sub : bregmanVoronoiOpen F U x i ⊆ interior (bregmanVoronoiCell F U x i) :=
        interior_maximal (bregmanVoronoiOpen_subset_cell_of_ne_lt F U x hdup) hopen_V
      exact hξfr.2 (hint_sub hξopen)
    rw [mem_bregmanVoronoiOpen_iff, not_and_or] at hnot_open
    rcases hnot_open with hnotU | hnotlt
    · exact (hnotU hξU).elim
    · push Not at hnotlt
      rcases hnotlt with ⟨j, hne, hjle⟩
      have hEq : bregmanDiv F ξ (x i) = bregmanDiv F ξ (x j) := le_antisymm (hξW.2 j) hjle
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, hξW, hξU, fun k ↦ ?_⟩⟩
      rw [← hEq]
      exact hξW.2 k

end BregmanVoronoi

/-! ### 3. $\varepsilon$-Interiors and Compact Exhaustion -/

section EpsInterior

variable {d : ℕ}

/-- The open `ε`-interior `{x ∈ U | ENNReal.ofReal ε < Metric.infEDist x Uᶜ}` of `U ⊆ ℝ^d`. -/
def epsInterior (U : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ U | ENNReal.ofReal ε < Metric.infEDist x Uᶜ}

theorem epsInterior_def (U : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    epsInterior U ε = {x ∈ U | ENNReal.ofReal ε < Metric.infEDist x Uᶜ} := by rfl

@[simp]
theorem mem_epsInterior_iff {U : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ epsInterior U ε ↔ x ∈ U ∧ ENNReal.ofReal ε < Metric.infEDist x Uᶜ := by rfl

theorem epsInterior_subset (U : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    epsInterior U ε ⊆ U := fun _ h ↦ h.1

@[simp]
theorem epsInterior_univ (ε : ℝ) :
    epsInterior (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ε = Set.univ := by
  ext x
  simp [epsInterior, ENNReal.ofReal_lt_top]

theorem epsInterior_eq_self_of_nonpos {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {ε : ℝ} (hε : ε ≤ 0) :
    epsInterior U ε = U := by
  ext x
  simp only [mem_epsInterior_iff, ENNReal.ofReal_of_nonpos hε, and_iff_left_iff_imp]
  intro hx
  rw [pos_iff_ne_zero]
  intro hzero
  have hcl : x ∈ closure Uᶜ := Metric.mem_closure_iff_infEDist_zero.mpr hzero
  rw [hU.isClosed_compl.closure_eq] at hcl
  exact hcl hx

@[simp]
theorem epsInterior_zero {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    epsInterior U 0 = U :=
  epsInterior_eq_self_of_nonpos hU le_rfl

theorem epsInterior_anti {U : Set (EuclideanSpace ℝ (Fin d))} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    epsInterior U ε₂ ⊆ epsInterior U ε₁ :=
  fun _ hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal h).trans_lt hx.2⟩

theorem isOpen_epsInterior {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (ε : ℝ) :
    IsOpen (epsInterior U ε) :=
  hU.inter (isOpen_lt continuous_const (Metric.continuous_infEDist (s := Uᶜ)))

theorem ball_subset_of_mem_epsInterior {U : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ epsInterior U ε) :
    ∃ r > ε, Metric.ball x r ⊆ U := by
  rcases lt_or_ge ε 0 with hneg | hnn
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_compl_iff.mpr isClosed_closure) x
      (fun hcl ↦ (zero_le.trans_lt hx.2).ne' (Metric.mem_closure_iff_infEDist_zero.mp hcl))
    exact ⟨r, hneg.trans hr, fun y hy ↦ Set.notMem_compl_iff.mp (fun hyc ↦
      hball hy (subset_closure hyc))⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_between hx.2
    have hq_top : q ≠ ⊤ := ne_top_of_lt (hq2.trans_le le_top)
    have hq_pos : 0 < q.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hq_top).mpr hq1
      rw [ENNReal.toReal_ofReal hnn] at this
      exact hnn.trans_lt this
    refine ⟨q.toReal, ?_, fun y hy ↦ ?_⟩
    · have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hq_top).mpr hq1
      rwa [ENNReal.toReal_ofReal hnn] at this
    · by_contra hyU
      have hed : Metric.infEDist x Uᶜ ≤ edist x y := Metric.infEDist_le_edist_of_mem hyU
      have hlt : edist x y < q := by
        rw [edist_dist, dist_comm, ← ENNReal.ofReal_toReal hq_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hy
      exact not_lt_of_ge hed (hlt.trans hq2)

/-- If `U` is open and convex, then `epsInterior U ε` is convex for every `ε : ℝ`. -/
theorem convex_epsInterior {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hUconv : Convex ℝ U) (ε : ℝ) :
    Convex ℝ (epsInterior U ε) := by
  rcases le_or_gt ε 0 with hle | hpos
  · rw [epsInterior_eq_self_of_nonpos hU hle]
    exact hUconv
  · intro x hx y hy a b ha hb hab
    obtain ⟨rx, hrx, hbx⟩ := ball_subset_of_mem_epsInterior hx
    obtain ⟨ry, hry, hby⟩ := ball_subset_of_mem_epsInterior hy
    let r : ℝ := min rx ry
    have hr_gt : ε < r := lt_min hrx hry
    have hr_pos : 0 < r := hpos.trans hr_gt
    refine ⟨hUconv hx.1 hy.1 ha hb hab, ?_⟩
    have hball_sub : Metric.ball (a • x + b • y) r ⊆ U := by
      intro z hz
      let v : EuclideanSpace ℝ (Fin d) := z - (a • x + b • y)
      have hv : ‖v‖ < r := by simpa [v, Metric.mem_ball, dist_eq_norm] using hz
      have hxv : x + v ∈ U := hbx (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hv.trans_le (min_le_left _ _))
      have hyv : y + v ∈ U := hby (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hv.trans_le (min_le_right _ _))
      have hcomb : a • (x + v) + b • (y + v) = z := by
        calc a • (x + v) + b • (y + v)
          _ = (a • x + b • y) + (a + b) • v := by module
          _ = (a • x + b • y) + v := by rw [hab, one_smul]
          _ = z := add_sub_cancel _ _
      rw [← hcomb]
      exact hUconv hxv hyv ha hb hab
    have hle_inf : ENNReal.ofReal r ≤ Metric.infEDist (a • x + b • y) Uᶜ := by
      rw [Metric.le_infEDist]
      intro w hw
      by_contra hlt
      push Not at hlt
      have hw_ball : w ∈ Metric.ball (a • x + b • y) r := by
        rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal]
        exact hlt
      exact hw (hball_sub hw_ball)
    exact ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr_gt).trans_le hle_inf

/-- For `ε' < ε` with `0 < ε`, `closure (epsInterior U ε) ⊆ epsInterior U ε'`. -/
theorem closure_epsInterior_subset_of_lt {U : Set (EuclideanSpace ℝ (Fin d))}
    {ε' ε : ℝ} (hlt : ε' < ε) (hε : 0 < ε) :
    closure (epsInterior U ε) ⊆ epsInterior U ε' := by
  have hclosed :
      IsClosed {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal ε ≤ Metric.infEDist x Uᶜ} :=
    isClosed_le continuous_const (Metric.continuous_infEDist (s := Uᶜ))
  have hsub : epsInterior U ε ⊆ {x | ENNReal.ofReal ε ≤ Metric.infEDist x Uᶜ} :=
    fun _ hx ↦ hx.2.le
  intro x hxcl
  have hge : ENNReal.ofReal ε ≤ Metric.infEDist x Uᶜ := closure_minimal hsub hclosed hxcl
  have hpos_inf : 0 < Metric.infEDist x Uᶜ := (ENNReal.ofReal_pos.mpr hε).trans_le hge
  have hxU : x ∈ U := by
    by_contra hxnotU
    exact hpos_inf.ne' (Metric.infEDist_zero_of_mem hxnotU)
  exact ⟨hxU, ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt).trans_le hge⟩

/-- Monotone compact exhaustion `symmBox d k ∩ closure (epsInterior U (1 / (k + 1)))` of open
`U`. -/
def compactExhaustion (U : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  symmBox d (k : ℝ) ∩ closure (epsInterior U (1 / ((k : ℝ) + 1)))

theorem compactExhaustion_def (U : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    compactExhaustion U k =
      symmBox d (k : ℝ) ∩ closure (epsInterior U (1 / ((k : ℝ) + 1))) := by rfl

theorem isCompact_compactExhaustion (U : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    IsCompact (compactExhaustion U k) := by
  rw [compactExhaustion_def, symmBox_eq_boxClosed]
  exact (isCompact_boxClosed _ _).inter_right isClosed_closure

theorem compactExhaustion_subset (U : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    compactExhaustion U k ⊆ U := by
  intro x hx
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  exact (closure_epsInterior_subset_of_lt hpos hpos hx.2).1

theorem monotone_compactExhaustion (U : Set (EuclideanSpace ℝ (Fin d))) :
    Monotone (compactExhaustion U) := by
  intro j k hjk x hx
  refine ⟨?_, closure_mono (epsInterior_anti ?_) hx.2⟩
  · intro i
    have hcast : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
    exact ⟨by linarith [(hx.1 i).1], by linarith [(hx.1 i).2]⟩
  · gcongr

theorem iUnion_compactExhaustion_eq {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    (⋃ k : ℕ, compactExhaustion U k) = U := by
  ext x
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨k, hk⟩ ↦ compactExhaustion_subset U k hk, fun hxU ↦ ?_⟩
  have hpos_inf : 0 < Metric.infEDist x Uᶜ := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hcl := Metric.mem_closure_iff_infEDist_zero.mpr hzero
    rw [hU.isClosed_compl.closure_eq] at hcl
    exact hcl hxU
  obtain ⟨δ, hδpos, hδlt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < Metric.infEDist x Uᶜ := by
    by_cases htop : Metric.infEDist x Uᶜ = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · refine ⟨(Metric.infEDist x Uᶜ).toReal / 2, ?_, ?_⟩
      · exact half_pos (ENNReal.toReal_pos hpos_inf.ne' htop)
      · conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos_inf.ne' htop)).mpr
          (half_lt_self (ENNReal.toReal_pos hpos_inf.ne' htop))
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ‖x‖
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / δ)
  let k : ℕ := max k₁ k₂
  refine ⟨k, ?_, subset_closure ⟨hxU, ?_⟩⟩
  · intro i
    have hxi : |x i| ≤ ‖x‖ := by
      simpa using PiLp.norm_apply_le x i
    have hk_le : (k₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hlt_k : |x i| ≤ (k : ℝ) := hxi.trans (hk₁.le.trans hk_le)
    exact abs_le.mp hlt_k
  · have hk_gt : 1 / δ < (k : ℝ) + 1 := by
      have hk_le : (k₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have h1k : 1 / ((k : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδpos).mp hk_gt
      linarith
    exact ((ENNReal.ofReal_lt_ofReal_iff hδpos).mpr h1k).trans hδlt

end EpsInterior

/-! ### 4. Hessian Matrix, Bregman Zador Constant, and Matrix-Field Quantization -/

section HessianAndZadorConst

variable {d : ℕ}

/-- Coordinate `d × d` Hessian matrix representing `hessianOp F x` on `EuclideanSpace ℝ (Fin d)`. -/
def hessianMatrix (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (hessianOp F x)

theorem hessianMatrix_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix F x =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (hessianOp F x) := by rfl

@[simp]
theorem toEuclideanCLM_hessianMatrix (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix F x) = hessianOp F x :=
  StarAlgEquiv.apply_symm_apply _ _

@[simp]
theorem toEuclideanLin_hessianMatrix (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix F x).toEuclideanLin = (hessianOp F x).toLinearMap := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_hessianMatrix]

theorem inner_toEuclideanLin_hessianMatrix (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (hessianMatrix F x).toEuclideanLin v⟫_ℝ = ⟪u, hessianOp F x v⟫_ℝ := by
  rw [toEuclideanLin_hessianMatrix]
  rfl

@[simp]
theorem det_hessianMatrix (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix F x).det = (hessianOp F x).det := by
  rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ), toEuclideanCLM_hessianMatrix]

theorem continuousOn_hessianMatrix {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (hessianMatrix F) U := by
  have hcont_op : ContinuousOn (hessianOp F) U := fun y hy ↦
    ((hF.contDiffAt (hU.mem_nhds hy)).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
  exact Matrix.continuous_toEuclideanCLM_symm.comp_continuousOn hcont_op

theorem isHermitian_hessianMatrix {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hg : DifferentiableAt ℝ (gradient F) x) :
    (hessianMatrix F x).IsHermitian := by
  have hsym := isSymmetric_hessianOp hU hFd hx hg
  have hadj : ContinuousLinearMap.adjoint (hessianOp F x) = hessianOp F x := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (hsym v w).symm
  apply (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (star (hessianMatrix F x)) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix F x)
  rw [map_star, toEuclideanCLM_hessianMatrix, ContinuousLinearMap.star_eq_adjoint, hadj]

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    dotProduct (star v.ofLp) (S.mulVec v.ofLp) = ⟪v, S.toEuclideanLin v⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem posSemidef_hessianMatrix_of_convexOn {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hg : DifferentiableAt ℝ (gradient F) x) :
    (hessianMatrix F x).PosSemidef := by
  have hpos := isPositive_hessianOp_of_convexOn hFconv hU hFd hx hg
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_hessianMatrix hU hFd hx hg, fun w ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  have hvw : v.ofLp = w := rfl
  rw [← hvw, dotProduct_mulVec_eq_inner_toEuclideanLin, inner_toEuclideanLin_hessianMatrix,
    real_inner_comm]
  exact hpos.2 v

theorem posDef_hessianMatrix_iff {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hg : DifferentiableAt ℝ (gradient F) x) :
    (hessianMatrix F x).PosDef ↔ ∀ v ≠ 0, 0 < ⟪hessianOp F x v, v⟫_ℝ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_,
    fun hpos ↦ ⟨isHermitian_hessianMatrix hU hFd hx hg, fun {w} hw ↦ ?_⟩⟩
  · have hvw : v.ofLp ≠ 0 := fun h ↦ hv ((WithLp.ofLp_injective 2) h)
    have hd := hpos hvw
    rw [dotProduct_mulVec_eq_inner_toEuclideanLin, inner_toEuclideanLin_hessianMatrix,
      real_inner_comm] at hd
    exact hd
  · let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
    have hv : v ≠ 0 := fun h ↦ hw (by simpa [v] using congrArg (WithLp.ofLp (p := 2)) h)
    have hvw : v.ofLp = w := rfl
    rw [← hvw, dotProduct_mulVec_eq_inner_toEuclideanLin, inner_toEuclideanLin_hessianMatrix,
      real_inner_comm]
    exact hpos v hv

/-- If `F` is `C^2` on an open convex set `U` and `hessianMatrix F x` is positive definite for all
`x ∈ U`, then `F` is strictly convex on `U`. -/
theorem strictConvexOn_of_hessianMatrix_posDef {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef) :
    StrictConvexOn ℝ U F := by
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hpos_div : ∀ ξ ∈ U, ∀ x ∈ U, ξ ≠ x → 0 < bregmanDiv F ξ x := by
    intro ξ hξ x hx hne
    let K : Set (EuclideanSpace ℝ (Fin d)) :=
      (fun u : ℝ ↦ x + u • (ξ - x)) '' Set.Icc (0 : ℝ) 1
    have hKcomp : IsCompact K := isCompact_Icc.image (by fun_prop)
    have hKU : K ⊆ U := by
      rintro y ⟨u, hu, rfl⟩
      change x + u • (ξ - x) ∈ U
      have hlin : x + u • (ξ - x) = (1 - u) • x + u • ξ := by module
      rw [hlin]
      exact hUconv hx hξ (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
    have hPosOp : ∀ y ∈ K, ∀ v ≠ 0, 0 < ⟪hessianOp F y v, v⟫_ℝ := fun y hy ↦
      (posDef_hessianMatrix_iff hU hFd (hKU hy)
        (differentiableAt_gradient_of_contDiffOn hU hF (hKU hy))).mp (hPos y (hKU hy))
    obtain ⟨c₀, _, hc₀, _, hc₀_le, _⟩ :=
      exists_uniform_hessian_bounds hU hF hKcomp hKU hPosOp
    rw [bregmanDiv_eq_integral_one_sub hU hUconv hF hξ hx]
    have hcont_int : ContinuousOn
        (fun u : ℝ ↦ (1 - u) * ⟪hessianOp F (x + u • (ξ - x)) (ξ - x), ξ - x⟫_ℝ)
        (Set.Icc (0 : ℝ) 1) := by
      have hcont_H_U : ContinuousOn (hessianOp F) U := fun y hy ↦
        ((hF.contDiffAt (hU.mem_nhds hy)).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
      have hcont_H : ContinuousOn (fun u ↦ hessianOp F (x + u • (ξ - x))) (Set.Icc (0 : ℝ) 1) :=
        hcont_H_U.comp (by fun_prop : Continuous fun u : ℝ ↦ x + u • (ξ - x)).continuousOn
          (fun u hu ↦ hKU ⟨u, hu, rfl⟩)
      exact (continuousOn_const.sub continuousOn_id).mul
        (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
          (ξ - x)).continuous.comp_continuousOn hcont_H).inner continuousOn_const)
    have hint_lhs : IntervalIntegrable (fun u : ℝ ↦ (1 - u) * (c₀ * ‖ξ - x‖ ^ 2)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
    have hmono : (∫ u in (0 : ℝ)..1, (1 - u) * (c₀ * ‖ξ - x‖ ^ 2)) ≤
        ∫ u in (0 : ℝ)..1, (1 - u) * ⟪hessianOp F (x + u • (ξ - x)) (ξ - x), ξ - x⟫_ℝ := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_lhs
        (hcont_int.intervalIntegrable_of_Icc zero_le_one) fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left (hc₀_le _ ⟨u, hu, rfl⟩ (ξ - x)) (sub_nonneg.mpr hu.2)
    have hlhs : (∫ u in (0 : ℝ)..1, (1 - u) * (c₀ * ‖ξ - x‖ ^ 2)) =
        c₀ / 2 * ‖ξ - x‖ ^ 2 := by
      have hsub_int : (∫ u in (0 : ℝ)..1, (1 : ℝ) - u) = 1 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (f := fun _ ↦ (1 : ℝ)) (g := fun u ↦ u) (continuous_id.intervalIntegrable 0 1),
          intervalIntegral.integral_const, integral_id]
        ring
      rw [intervalIntegral.integral_mul_const, hsub_int]
      ring
    have hnorm_pos : 0 < ‖ξ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos_lhs : 0 < c₀ / 2 * ‖ξ - x‖ ^ 2 := by positivity
    linarith
  refine ⟨hUconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin d) := a • x + b • y
  have hzU : z ∈ U := hUconv hx hy ha.le hb.le hab
  have hxz : x ≠ z := by
    intro hEq
    have hsub : b • (x - y) = 0 := by
      calc b • (x - y) = (1 - a) • x - b • y := by
            rw [show b = 1 - a by linarith]
            module
        _ = x - (a • x + b • y) := by module
        _ = x - z := rfl
        _ = 0 := sub_eq_zero.mpr hEq
    exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hb.ne'))
  have hyz : y ≠ z := by
    intro hEq
    have hsub : a • (y - x) = 0 := by
      calc a • (y - x) = (1 - b) • y - a • x := by
            rw [show a = 1 - b by linarith]
            module
        _ = y - (a • x + b • y) := by module
        _ = y - z := rfl
        _ = 0 := sub_eq_zero.mpr hEq
    exact hxy.symm (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ha.ne'))
  have hzero : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z)
      _ = (a • x + b • y) - (a + b) • z := by module
      _ = z - (1 : ℝ) • z := by rw [hab]
      _ = 0 := by simp
  have hinner : a * ⟪gradient F z, x - z⟫_ℝ + b * ⟪gradient F z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hzero,
      inner_zero_right]
  have hcomb : a * F x + b * F y - F z = a * bregmanDiv F x z + b * bregmanDiv F y z := by
    rw [bregmanDiv_def, bregmanDiv_def]
    calc a * F x + b * F y - F z
      _ = a * F x + b * F y - (a + b) * F z -
            (a * ⟪gradient F z, x - z⟫_ℝ + b * ⟪gradient F z, y - z⟫_ℝ) := by
          rw [hab, one_mul, hinner, sub_zero]
      _ = a * (F x - F z - ⟪gradient F z, x - z⟫_ℝ) +
            b * (F y - F z - ⟪gradient F z, y - z⟫_ℝ) := by ring
  have hpos_sum : 0 < a * bregmanDiv F x z + b * bregmanDiv F y z :=
    add_pos (mul_pos ha (hpos_div x hx z hzU hxz)) (mul_pos hb (hpos_div y hy z hzU hyz))
  change F z < a * F x + b * F y
  linarith

/-- Extended Bregman Zador constant
`Q_r(φ_F, P) = 2^{-r/2} Q_r([0,1]^d) ‖det(∇²F)^{r/(2d)} · h‖_{d/(d+r)}` in `ℝ≥0∞`. -/
def bregmanZadorConst (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) *
    hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
    (∫⁻ ξ, (ENNReal.ofReal ((hessianMatrix F ξ).det) ^ (r / (2 * (d : ℝ))) *
      P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
      (((d : ℝ) + r) / (d : ℝ))

theorem bregmanZadorConst_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    bregmanZadorConst F P r =
      ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) *
        hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (∫⁻ ξ, (ENNReal.ofReal ((hessianMatrix F ξ).det) ^ (r / (2 * (d : ℝ))) *
          P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)) := by rfl

/-- Real-valued Bregman Zador constant `Q_r(φ_F, P)`. -/
def realBregmanZadorConst (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(r / 2)) *
    hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
    (∫ ξ, ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) *
      (P.rnDeriv volume ξ).toReal) ^ ((d : ℝ) / ((d : ℝ) + r))) ^
      (((d : ℝ) + r) / (d : ℝ))

theorem realBregmanZadorConst_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    realBregmanZadorConst F P r =
      (2 : ℝ) ^ (-(r / 2)) *
        hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (∫ ξ, ((hessianMatrix F ξ).det ^ (r / (2 * (d : ℝ))) *
          (P.rnDeriv volume ξ).toReal) ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / (d : ℝ)) := by rfl

/-- Pointwise quadratic dissimilarity `H_S(ξ, a) = ⟪ξ - a, S(a) (ξ - a)⟫` of a matrix field `S`
(Section 6). -/
def matrixFieldCost (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ξ a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪ξ - a, (S a).toEuclideanLin (ξ - a)⟫_ℝ

theorem matrixFieldCost_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ξ a : EuclideanSpace ℝ (Fin d)) :
    matrixFieldCost S ξ a = ⟪ξ - a, (S a).toEuclideanLin (ξ - a)⟫_ℝ := by rfl

@[simp]
theorem matrixFieldCost_self (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) :
    matrixFieldCost S a a = 0 := by
  simp [matrixFieldCost]

/-- Extended square-root dissimilarity `ENNReal.ofReal √(matrixFieldCost S ξ a)` for a matrix
field `S`. -/
def matrixFieldSqrtDist (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ξ a : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (matrixFieldCost S ξ a))

theorem matrixFieldSqrtDist_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ξ a : EuclideanSpace ℝ (Fin d)) :
    matrixFieldSqrtDist S ξ a = ENNReal.ofReal (Real.sqrt (matrixFieldCost S ξ a)) := by rfl

/-- Extended `r`-th power matrix-field quantization distortion. -/
def matrixFieldQuantDistortion (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  quantizationDistortion (matrixFieldSqrtDist S) P r Γ

theorem matrixFieldQuantDistortion_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    matrixFieldQuantDistortion S P r Γ =
      quantizationDistortion (matrixFieldSqrtDist S) P r Γ := by rfl

/-- Extended `L^r` matrix-field quantization error. -/
def matrixFieldQuantError (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  quantizationError (matrixFieldSqrtDist S) P r Γ

theorem matrixFieldQuantError_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) :
    matrixFieldQuantError S P r Γ = quantizationError (matrixFieldSqrtDist S) P r Γ := by rfl

/-- Extended optimal `n`-point `r`-th power matrix-field quantization distortion over `U`. -/
def matrixFieldOptQuantDistortion (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  optQuantizationDistortion (matrixFieldSqrtDist S) P U r n

theorem matrixFieldOptQuantDistortion_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    matrixFieldOptQuantDistortion S P U r n =
      optQuantizationDistortion (matrixFieldSqrtDist S) P U r n := by rfl

/-- Extended optimal `n`-point `L^r` matrix-field quantization error over `U`. -/
def matrixFieldOptQuantError (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  optQuantizationError (matrixFieldSqrtDist S) P U r n

theorem matrixFieldOptQuantError_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    matrixFieldOptQuantError S P U r n =
      optQuantizationError (matrixFieldSqrtDist S) P U r n := by rfl

/-- Real-valued optimal `n`-point `L^r` matrix-field quantization error over `U`. -/
def realMatrixFieldOptQuantError (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) : ℝ :=
  (matrixFieldOptQuantError S P U r n).toReal

theorem realMatrixFieldOptQuantError_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (n : ℕ) :
    realMatrixFieldOptQuantError S P U r n =
      (matrixFieldOptQuantError S P U r n).toReal := by rfl

/-- Extended matrix-field Zador constant `Q_r([0,1]^d) ‖det(S)^{r/(2d)} · h‖_{d/(d+r)}` in
`ℝ≥0∞`. -/
def matrixFieldZadorConst (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ≥0∞ :=
  hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
    (∫⁻ ξ, (ENNReal.ofReal ((S ξ).det) ^ (r / (2 * (d : ℝ))) *
      P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
      (((d : ℝ) + r) / (d : ℝ))

theorem matrixFieldZadorConst_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    matrixFieldZadorConst S P r =
      hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (∫⁻ ξ, (ENNReal.ofReal ((S ξ).det) ^ (r / (2 * (d : ℝ))) *
          P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)) := by rfl

/-- Real-valued matrix-field Zador constant `Q_r([0,1]^d) ‖det(S)^{r/(2d)} · h‖_{d/(d+r)}`. -/
def realMatrixFieldZadorConst (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
    (∫ ξ, ((S ξ).det ^ (r / (2 * (d : ℝ))) *
      (P.rnDeriv volume ξ).toReal) ^ ((d : ℝ) / ((d : ℝ) + r))) ^
      (((d : ℝ) + r) / (d : ℝ))

theorem realMatrixFieldZadorConst_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    realMatrixFieldZadorConst S P r =
      hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (∫ ξ, ((S ξ).det ^ (r / (2 * (d : ℝ))) *
          (P.rnDeriv volume ξ).toReal) ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / (d : ℝ)) := by rfl

/-- Relation `bregmanZadorConst F P r = 2^{-r/2} * matrixFieldZadorConst (hessianMatrix F) P r`. -/
theorem bregmanZadorConst_eq_two_rpow_mul_matrixFieldZadorConst
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    bregmanZadorConst F P r =
      ENNReal.ofReal ((2 : ℝ) ^ (-(r / 2))) * matrixFieldZadorConst (hessianMatrix F) P r := by
  rw [bregmanZadorConst_def, matrixFieldZadorConst_def, mul_assoc]

/-- Relation `realBregmanZadorConst F P r = 2^{-r/2} * realMatrixFieldZadorConst (hessianMatrix F)
P r`. -/
theorem realBregmanZadorConst_eq_two_rpow_mul_realMatrixFieldZadorConst
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    realBregmanZadorConst F P r =
      (2 : ℝ) ^ (-(r / 2)) * realMatrixFieldZadorConst (hessianMatrix F) P r := by
  rw [realBregmanZadorConst_def, realMatrixFieldZadorConst_def, mul_assoc]

end HessianAndZadorConst

end Papers.arxiv_2604_02354

end
