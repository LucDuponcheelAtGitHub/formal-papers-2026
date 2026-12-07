module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Wittenstein, Vincent Marks, Mario
   Ricchiuto, Hendrik Ranocha, "GPU-Accelerated Energy-Conserving Methods for the
   Two-Dimensional Hyperbolized Serre-Green-Naghdi Equations", arXiv:2601.02540 (v2),
   https://arxiv.org/abs/2601.02540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2601_02540.ConcreteOperators
public import Papers.arxiv_2601_02540.ReflectingConservation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete 2D Tensor-Product Reflecting SATs and Rectangular Multidimensional SBP Realization

Formalization of concrete 2D reflecting simultaneous approximation terms (SATs), rectangular
multidimensional summation-by-parts (SBP) operator verification, and intended-domain trajectory
conservation for `arXiv:2601.02540v2` under standard Lean axioms:

1. **Unconditional 2D Mattsson--Nordstrom SAT formulas and corner-node superposition**
   (`Hyp_SGN_2D__arXiv.tex:913-931`, Remark 4.4):
   `mattssonNordstrom2D_tensor_reflectingSAT_x_apply`,
   `mattssonNordstrom2D_tensor_reflectingSAT_y_apply`, and
   `mattssonNordstrom2D_tensor_reflectingSAT_corners`.
2. **Intended-domain `IsMultidimSBPOperator` realization on arbitrary 2D rectangles**
   (`Hyp_SGN_2D__arXiv.tex:428-471, 881-911`, Definition 2.3 and Remark 4.4):
   `rectDomain`, `rectBoundaryMeasure`, `rectOuterNormal`,
   `uniformGrid2D`, `rectBoundaryNodes`, `rectBoundaryNormals`,
   `mattssonNordstrom2D_boundary_isDiag`, and `isMultidimSBPOperator_mattssonNordstrom2D`.
3. **End-to-end reflecting conservation and $4 \times 4$ non-stationary trajectory witness**
   (`Hyp_SGN_2D__arXiv.tex:782-879, 1063-1065`, Theorem 4.3 and Eq. (6.1)):
   `conservation_mattssonNordstrom2D_reflecting`,
   `exists_mattssonNordstrom2D_reflecting_sgn_trajectory`, and
   `exists_concrete_4x4_reflecting_sgn_solution`.
-/

public section

namespace Papers.arxiv_2601_02540

open Matrix MeasureTheory
open scoped Kronecker
open NumericalAnalysis.SummationByParts (sbpBoundaryOp)

/-! ### Unconditional Tensor-Product Reflecting SAT Formulas and Corner-Node Sum -/

/-- Unconditional pointwise formula for the 2D $x$-direction reflecting SAT penalty
$(M^{-1} R^T B N_x R(\boldsymbol{h}\boldsymbol{u}))_{i, j}$ on the canonical Mattsson--Nordstrom
Kronecker grid. -/
theorem mattssonNordstrom2D_tensor_reflectingSAT_x_apply {Nx Ny : ℕ}
    (hNx : 2 ≤ Nx) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (h u : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    reflectingSAT (mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy)
        (tensorBoundaryRestriction Nx Ny)
        (tensorBoundaryMass (mattssonNordstromMass Nx dx) (mattssonNordstromMass Ny dy))
        (tensorNormalX Nx Ny) (h * u) (i, j) =
      if i.1 = 0 then -(2 / dx) * (h (⟨0, by omega⟩, j) * u (⟨0, by omega⟩, j))
      else if i.1 + 1 = Nx then
        (2 / dx) * (h (⟨Nx - 1, by omega⟩, j) * u (⟨Nx - 1, by omega⟩, j))
      else 0 := by
  simpa only [Pi.mul_apply] using mattssonNordstrom2D_reflectingSAT_x_apply hNx hdx hdy
    (tensor_lifted_boundary_eq _ _).1 (h * u) i j

/-- Unconditional pointwise formula for the 2D $y$-direction reflecting SAT penalty
$(M^{-1} R^T B N_y R(\boldsymbol{h}\boldsymbol{v}))_{i, j}$ on the canonical Mattsson--Nordstrom
Kronecker grid. -/
theorem mattssonNordstrom2D_tensor_reflectingSAT_y_apply {Nx Ny : ℕ}
    (hNy : 2 ≤ Ny) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (h v : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    reflectingSAT (mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy)
        (tensorBoundaryRestriction Nx Ny)
        (tensorBoundaryMass (mattssonNordstromMass Nx dx) (mattssonNordstromMass Ny dy))
        (tensorNormalY Nx Ny) (h * v) (i, j) =
      if j.1 = 0 then -(2 / dy) * (h (i, ⟨0, by omega⟩) * v (i, ⟨0, by omega⟩))
      else if j.1 + 1 = Ny then
        (2 / dy) * (h (i, ⟨Ny - 1, by omega⟩) * v (i, ⟨Ny - 1, by omega⟩))
      else 0 := by
  simpa only [Pi.mul_apply] using mattssonNordstrom2D_reflectingSAT_y_apply hNy hdx hdy
    (tensor_lifted_boundary_eq _ _).2 (h * v) i j

/-- Combined $x$- and $y$-direction reflecting SAT superposition at all four corner nodes
$(0, 0)$, $(0, N_y - 1)$, $(N_x - 1, 0)$, $(N_x - 1, N_y - 1)$ and exact vanishing at every
strictly interior node $(0 < i < N_x - 1,\; 0 < j < N_y - 1)$. -/
theorem mattssonNordstrom2D_tensor_reflectingSAT_corners {Nx Ny : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (h u v : Fin Nx × Fin Ny → ℝ) :
    let M := mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy
    let R := tensorBoundaryRestriction Nx Ny
    let B := tensorBoundaryMass (mattssonNordstromMass Nx dx) (mattssonNordstromMass Ny dy)
    let satSum : Fin Nx × Fin Ny → ℝ := fun p ↦
      reflectingSAT M R B (tensorNormalX Nx Ny) (h * u) p +
        reflectingSAT M R B (tensorNormalY Nx Ny) (h * v) p
    let i0 : Fin Nx := ⟨0, by omega⟩; let iR : Fin Nx := ⟨Nx - 1, by omega⟩
    let j0 : Fin Ny := ⟨0, by omega⟩; let jT : Fin Ny := ⟨Ny - 1, by omega⟩
    satSum (i0, j0) =
        -(2 / dx) * (h (i0, j0) * u (i0, j0)) - (2 / dy) * (h (i0, j0) * v (i0, j0)) ∧
      satSum (i0, jT) =
        -(2 / dx) * (h (i0, jT) * u (i0, jT)) + (2 / dy) * (h (i0, jT) * v (i0, jT)) ∧
      satSum (iR, j0) =
        (2 / dx) * (h (iR, j0) * u (iR, j0)) - (2 / dy) * (h (iR, j0) * v (iR, j0)) ∧
      satSum (iR, jT) =
        (2 / dx) * (h (iR, jT) * u (iR, jT)) + (2 / dy) * (h (iR, jT) * v (iR, jT)) ∧
      (∀ (i : Fin Nx) (j : Fin Ny), 0 < i.1 → i.1 + 1 < Nx → 0 < j.1 → j.1 + 1 < Ny →
        satSum (i, j) = 0) := by
  intro M R B satSum i0 iR j0 jT
  have hx := mattssonNordstrom2D_tensor_reflectingSAT_x_apply hNx hdx hdy h u
  have hy := mattssonNordstrom2D_tensor_reflectingSAT_y_apply hNy hdx hdy h v
  have hiR0 : iR.1 ≠ 0 := by dsimp [iR]; omega
  have hiRN : iR.1 + 1 = Nx := by dsimp [iR]; omega
  have hjT0 : jT.1 ≠ 0 := by dsimp [jT]; omega
  have hjTN : jT.1 + 1 = Ny := by dsimp [jT]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [satSum]; rw [hx i0 j0, hy i0 j0]; dsimp [i0, j0]; ring
  · dsimp only [satSum]; rw [hx i0 jT, hy i0 jT]; simp only [hjT0, hjTN, ↓reduceIte]; dsimp [i0, jT]
  · dsimp only [satSum]; rw [hx iR j0, hy iR j0]
    simp only [hiR0, hiRN, ↓reduceIte]; dsimp [iR, j0]; ring
  · dsimp only [satSum]; rw [hx iR jT, hy iR jT]
    simp only [hiR0, hiRN, hjT0, hjTN, ↓reduceIte]; dsimp [iR, jT]
  · intro i j hi0 hiN hj0 hjN
    dsimp only [satSum]; rw [hx i j, hy i j]; simp [hi0.ne', hiN.ne, hj0.ne', hjN.ne]

/-! ### Rectangular 2D Geometry and Intended-Domain `IsMultidimSBPOperator` Realization -/

/-- Closed axis-aligned 2D rectangle $[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}] \subseteq
\mathbb{R}^2$. -/
def rectDomain (xMin xMax yMin yMax : ℝ) : Set (Fin 2 → ℝ) :=
  {q : Fin 2 → ℝ | q 0 ∈ Set.Icc xMin xMax ∧ q 1 ∈ Set.Icc yMin yMax}

theorem rectDomain_def (xMin xMax yMin yMax : ℝ) :
    rectDomain xMin xMax yMin yMax =
      {q : Fin 2 → ℝ | q 0 ∈ Set.Icc xMin xMax ∧ q 1 ∈ Set.Icc yMin yMax} := by rfl

@[simp, grind =]
theorem mem_rectDomain_iff (xMin xMax yMin yMax : ℝ) (q : Fin 2 → ℝ) :
    q ∈ rectDomain xMin xMax yMin yMax ↔
      q 0 ∈ Set.Icc xMin xMax ∧ q 1 ∈ Set.Icc yMin yMax := by rfl

private def rectEdgeLeft (xMin t : ℝ) : Fin 2 → ℝ := ![xMin, t]
private def rectEdgeRight (xMax t : ℝ) : Fin 2 → ℝ := ![xMax, t]
private def rectEdgeBottom (yMin t : ℝ) : Fin 2 → ℝ := ![t, yMin]
private def rectEdgeTop (yMax t : ℝ) : Fin 2 → ℝ := ![t, yMax]

/-- One-dimensional arc-length boundary surface measure on the four open edges of
$\partial([x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}])$. -/
noncomputable def rectBoundaryMeasure (xMin xMax yMin yMax : ℝ) : Measure (Fin 2 → ℝ) :=
  Measure.map (rectEdgeLeft xMin) (volume.restrict (Set.Ioo yMin yMax)) +
    Measure.map (rectEdgeRight xMax) (volume.restrict (Set.Ioo yMin yMax)) +
    Measure.map (rectEdgeBottom yMin) (volume.restrict (Set.Ioo xMin xMax)) +
    Measure.map (rectEdgeTop yMax) (volume.restrict (Set.Ioo xMin xMax))

theorem rectBoundaryMeasure_def (xMin xMax yMin yMax : ℝ) :
    rectBoundaryMeasure xMin xMax yMin yMax =
      Measure.map (fun t : ℝ ↦ (![xMin, t] : Fin 2 → ℝ)) (volume.restrict (Set.Ioo yMin yMax)) +
        Measure.map (fun t : ℝ ↦ (![xMax, t] : Fin 2 → ℝ)) (volume.restrict (Set.Ioo yMin yMax)) +
        Measure.map (fun t : ℝ ↦ (![t, yMin] : Fin 2 → ℝ)) (volume.restrict (Set.Ioo xMin xMax)) +
        Measure.map (fun t : ℝ ↦ (![t, yMax] : Fin 2 → ℝ)) (volume.restrict (Set.Ioo xMin xMax)) :=
  by rfl

/-- Outward unit normal vector field along the four open edges of
$\partial([x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}])$. -/
noncomputable def rectOuterNormal (xMin xMax yMin yMax : ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if q 0 = xMin then ![-1, 0] else if q 0 = xMax then ![1, 0]
  else if q 1 = yMin then ![0, -1] else if q 1 = yMax then ![0, 1] else ![1, 0]

theorem rectOuterNormal_def (xMin xMax yMin yMax : ℝ) :
    rectOuterNormal xMin xMax yMin yMax = fun q ↦
      if q 0 = xMin then ![-1, 0] else if q 0 = xMax then ![1, 0]
      else if q 1 = yMin then ![0, -1] else if q 1 = yMax then ![0, 1] else ![1, 0] := by rfl

/-- Two-dimensional uniform Cartesian grid $(x_{\min} + i \Delta x,\; y_{\min} + j \Delta y)$ on
`Fin Nx × Fin Ny`. -/
def uniformGrid2D (xMin dx yMin dy : ℝ) (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) : Fin 2 → ℝ :=
  ![uniformGrid xMin dx Nx p.1, uniformGrid yMin dy Ny p.2]

theorem uniformGrid2D_def (xMin dx yMin dy : ℝ) (Nx Ny : ℕ) :
    uniformGrid2D xMin dx yMin dy Nx Ny =
      fun p ↦ ![uniformGrid xMin dx Nx p.1, uniformGrid yMin dy Ny p.2] := by rfl

@[simp, grind =]
theorem uniformGrid2D_apply (xMin dx yMin dy : ℝ) (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) :
    uniformGrid2D xMin dx yMin dy Nx Ny p =
      ![uniformGrid xMin dx Nx p.1, uniformGrid yMin dy Ny p.2] := by rfl

/-- Boundary quadrature node coordinates on the left/right faces (`Fin 2 × Fin Ny`) and
bottom/top faces (`Fin Nx × Fin 2`) of `uniformGrid2D`. -/
def rectBoundaryNodes (xMin dx yMin dy : ℝ) (Nx Ny : ℕ) :
    (Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2) → Fin 2 → ℝ
  | Sum.inl (s, ky) =>
      ![if s = 0 then xMin else xMin + ((Nx - 1 : ℕ) : ℝ) * dx, uniformGrid yMin dy Ny ky]
  | Sum.inr (kx, s) =>
      ![uniformGrid xMin dx Nx kx, if s = 0 then yMin else yMin + ((Ny - 1 : ℕ) : ℝ) * dy]

theorem rectBoundaryNodes_def (xMin dx yMin dy : ℝ) (Nx Ny : ℕ) :
    rectBoundaryNodes xMin dx yMin dy Nx Ny = fun b ↦ match b with
      | Sum.inl (s, ky) =>
          ![if s = 0 then xMin else xMin + ((Nx - 1 : ℕ) : ℝ) * dx, uniformGrid yMin dy Ny ky]
      | Sum.inr (kx, s) =>
          ![uniformGrid xMin dx Nx kx,
            if s = 0 then yMin else yMin + ((Ny - 1 : ℕ) : ℝ) * dy] := by rfl

/-- Discrete outward unit normal vectors $(\mp 1, 0)$ and $(0, \mp 1)$ on
`(Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2)`. -/
def rectBoundaryNormals (Nx Ny : ℕ) : (Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2) → Fin 2 → ℝ
  | Sum.inl (s, _) => ![if s = 0 then -1 else 1, 0]
  | Sum.inr (_, s) => ![0, if s = 0 then -1 else 1]

theorem rectBoundaryNormals_def (Nx Ny : ℕ) :
    rectBoundaryNormals Nx Ny = fun b ↦ match b with
      | Sum.inl (s, _) => ![if s = 0 then -1 else 1, 0]
      | Sum.inr (_, s) => ![0, if s = 0 then -1 else 1] := by rfl

private lemma sum_eq_add_of_two {α : Type*} [Fintype α] (f : α → ℝ)
    (a b : α) (hab : a ≠ b) (hzero : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : α, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}), Finset.sum_pair hab]
  intro x _ hx; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact hzero x hx.1 hx.2

private lemma sum_mattssonNordstromWeights {N : ℕ} (hN : 2 ≤ N) (dx : ℝ) :
    ∑ i : Fin N, mattssonNordstromWeights N dx i = ((N - 1 : ℕ) : ℝ) * dx := by
  have hpt : ∀ i : Fin N, mattssonNordstromWeights N dx i =
      dx - (if i.1 = 0 then dx / 2 else 0) - (if i.1 + 1 = N then dx / 2 else 0) := fun i ↦ by
    rw [mattssonNordstromWeights_apply]; have hi := i.2; split_ifs <;> first | omega | ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hs0 : (∑ i : Fin N, if i.1 = 0 then dx / 2 else 0) = dx / 2 :=
    (Finset.sum_eq_single ⟨0, by omega⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  have hsN : (∑ i : Fin N, if i.1 + 1 = N then dx / 2 else 0) = dx / 2 :=
    (Finset.sum_eq_single ⟨N - 1, by omega⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h)
  rw [hs0, hsN, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring

private lemma dotProduct_sbpEndpoint_kronecker_mass {Nx Ny : ℕ} (hNx : 2 ≤ Nx) (dy : ℝ)
    (u v : Fin Nx × Fin Ny → ℝ) :
    u ⬝ᵥ ((sbpEndpointMatrix Nx ⊗ₖ mattssonNordstromMass Ny dy) *ᵥ v) =
      ∑ jy : Fin Ny, mattssonNordstromWeights Ny dy jy *
        (u (⟨Nx - 1, by omega⟩, jy) * v (⟨Nx - 1, by omega⟩, jy) -
          u (⟨0, by omega⟩, jy) * v (⟨0, by omega⟩, jy)) := by
  rw [sbpEndpointMatrix_eq_sbpBoundaryOp,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_eq_diagonal hNx,
    mattssonNordstromMass_def, Matrix.diagonal_kronecker_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jy _ ↦ ?_
  let i0 : Fin Nx := ⟨0, by omega⟩; let iR : Fin Nx := ⟨Nx - 1, by omega⟩
  have hne : i0 ≠ iR := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [i0, iR] at hv; omega
  rw [sum_eq_add_of_two _ i0 iR hne]
  · have hR0 : iR.1 ≠ 0 := by dsimp [iR]; omega
    simp only [i0, iR, hR0, ↓reduceIte]; ring
  · intro ix hx0 hxR
    have h0 : ix.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
    have hR : ix.1 ≠ Nx - 1 := fun h ↦ hxR (Fin.ext h)
    simp [h0, hR]

private lemma dotProduct_mass_kronecker_sbpEndpoint {Nx Ny : ℕ} (hNy : 2 ≤ Ny) (dx : ℝ)
    (u v : Fin Nx × Fin Ny → ℝ) :
    u ⬝ᵥ ((mattssonNordstromMass Nx dx ⊗ₖ sbpEndpointMatrix Ny) *ᵥ v) =
      ∑ ix : Fin Nx, mattssonNordstromWeights Nx dx ix *
        (u (ix, ⟨Ny - 1, by omega⟩) * v (ix, ⟨Ny - 1, by omega⟩) -
          u (ix, ⟨0, by omega⟩) * v (ix, ⟨0, by omega⟩)) := by
  rw [sbpEndpointMatrix_eq_sbpBoundaryOp,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_eq_diagonal hNy,
    mattssonNordstromMass_def, Matrix.diagonal_kronecker_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ix _ ↦ ?_
  let j0 : Fin Ny := ⟨0, by omega⟩; let jT : Fin Ny := ⟨Ny - 1, by omega⟩
  have hne : j0 ≠ jT := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [j0, jT] at hv; omega
  rw [sum_eq_add_of_two _ j0 jT hne]
  · have hT0 : jT.1 ≠ 0 := by dsimp [jT]; omega
    simp only [j0, jT, hT0, ↓reduceIte]; ring
  · intro jy hy0 hyT
    have h0 : jy.1 ≠ 0 := fun h ↦ hy0 (Fin.ext h)
    have hT : jy.1 ≠ Ny - 1 := fun h ↦ hyT (Fin.ext h)
    simp [h0, hT]

private lemma mem_frontier_rectDomain {xMin xMax yMin yMax : ℝ} {q : Fin 2 → ℝ}
    (hq : q ∈ rectDomain xMin xMax yMin yMax)
    (hb : (q 0 = xMin ∨ q 0 = xMax) ∨ (q 1 = yMin ∨ q 1 = yMax)) :
    q ∈ frontier (rectDomain xMin xMax yMin yMax) := by
  refine ⟨subset_closure hq, fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hshift : ∀ (j : Fin 2) (δ : ℝ), |δ| < ε →
      Function.update q j (q j + δ) ∈ rectDomain xMin xMax yMin yMax := fun j δ hδ ↦
    hball <| Metric.mem_ball.mpr <| (dist_pi_lt_iff hε).mpr fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Real.dist_eq] using hδ
      · simp [hk, hε]
  rcases hb with (h0 | h0) | (h1 | h1)
  · have hm := (hshift 0 (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).1
    simp only [Function.update_self, h0] at hm; linarith [hm.1]
  · have hm := (hshift 0 (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)).1
    simp only [Function.update_self, h0] at hm; linarith [hm.2]
  · have hm := (hshift 1 (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).2
    simp only [Function.update_self, h1] at hm; linarith [hm.1]
  · have hm := (hshift 1 (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)).2
    simp only [Function.update_self, h1] at hm; linarith [hm.2]

private lemma mvPoly_deg_le_one (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ 1) :
    ∃ c0 c1 c2 : ℝ,
      (∀ q : Fin 2 → ℝ, MvPolynomial.eval q P = c0 + c1 * q 0 + c2 * q 1) ∧
      (∀ q : Fin 2 → ℝ, MvPolynomial.eval q (MvPolynomial.pderiv 0 P) = c1) ∧
      (∀ q : Fin 2 → ℝ, MvPolynomial.eval q (MvPolynomial.pderiv 1 P) = c2) := by
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (P.coeff 0) +
    MvPolynomial.C (P.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
    MvPolynomial.C (P.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1
  have hPQ : P = Q := by
    ext m
    have hQ : Q.coeff m = (if 0 = m then P.coeff 0 else 0) +
        (if Finsupp.single 0 1 = m then P.coeff (Finsupp.single 0 1) else 0) +
        (if Finsupp.single 1 1 = m then P.coeff (Finsupp.single 1 1) else 0) := by
      simp [Q, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
        MvPolynomial.coeff_X]
    rw [hQ]
    by_cases hgt : 1 < m 0 + m 1
    · have h0 : (0 : Fin 2 →₀ ℕ) ≠ m := fun h ↦ by rw [← h] at hgt; simp at hgt
      have h1 : Finsupp.single (0 : Fin 2) 1 ≠ m := fun h ↦ by rw [← h] at hgt; simp at hgt
      have h2 : Finsupp.single (1 : Fin 2) 1 ≠ m := fun h ↦ by rw [← h] at hgt; simp at hgt
      have hPm : P.coeff m = 0 := by
        by_contra hne
        have hdeg := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hP
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg; omega
      simp [h0, h1, h2, hPm]
    · rcases (by omega : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1)) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain rfl : m = 0 := by ext j; fin_cases j <;> simp [ha, hb]
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
      · obtain rfl : m = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp [ha, hb]
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
      · obtain rfl : m = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp [ha, hb]
        simp [Finsupp.ext_iff, Fin.forall_fin_two]
  refine ⟨P.coeff 0, P.coeff (Finsupp.single 0 1), P.coeff (Finsupp.single 1 1),
    fun q ↦ by conv_lhs => rw [hPQ]; simp [Q],
    fun q ↦ by
      conv_lhs => rw [hPQ]; simp [Q, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)],
    fun q ↦ by
      conv_lhs => rw [hPQ]; simp [Q, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]⟩

private lemma integral_Ioo_linear {a b : ℝ} (hab : a ≤ b) (A B : ℝ) :
    ∫ t in Set.Ioo a b, (A + B * t) = (b - a) * A + (B / 2) * (b ^ 2 - a ^ 2) := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ A * t + (B / 2) * t ^ 2) (A + B * x) x := fun x _ ↦
    (((hasDerivAt_id' x).const_mul A).fun_add
      (((hasDerivAt_id' x).pow 2).const_mul (B / 2))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)]; ring

private lemma tensorBoundaryMass_mattssonNordstrom_eq_diag (Nx Ny : ℕ) (dx dy : ℝ) :
    tensorBoundaryMass (mattssonNordstromMass Nx dx) (mattssonNordstromMass Ny dy) =
      Matrix.diagonal (Sum.elim (fun p : Fin 2 × Fin Ny ↦ mattssonNordstromWeights Ny dy p.2)
        (fun p : Fin Nx × Fin 2 ↦ mattssonNordstromWeights Nx dx p.1)) := by
  ext (⟨s1, k1⟩ | ⟨k1, s1⟩) (⟨s2, k2⟩ | ⟨k2, s2⟩) <;>
    simp [tensorBoundaryMass_def, mattssonNordstromMass_def, Matrix.diagonal_apply,
      Matrix.one_apply, Prod.ext_iff] <;> split_ifs <;> tauto

/-- Diagonality of the 2D Mattsson--Nordstrom volume mass matrix $M$, boundary mass matrix $B$,
and lifted boundary matrices $R^T B N_x R$ and $R^T B N_y R$. -/
theorem mattssonNordstrom2D_boundary_isDiag (Nx Ny : ℕ) (dx dy : ℝ) :
    let Mx := mattssonNordstromMass Nx dx
    let My := mattssonNordstromMass Ny dy
    let R := tensorBoundaryRestriction Nx Ny
    let B := tensorBoundaryMass Mx My
    (Mx ⊗ₖ My).IsDiag ∧ B.IsDiag ∧
      (Rᵀ * B * tensorNormalX Nx Ny * R).IsDiag ∧
      (Rᵀ * B * tensorNormalY Nx Ny * R).IsDiag := by
  intro Mx My R B
  obtain ⟨hx, hy⟩ := tensor_lifted_boundary_eq Mx My
  refine ⟨(mattssonNordstromMass_isDiag Nx dx).kronecker (mattssonNordstromMass_isDiag Ny dy),
    by rw [show B = tensorBoundaryMass _ _ from rfl,
      tensorBoundaryMass_mattssonNordstrom_eq_diag]; exact Matrix.isDiag_diagonal _,
    by rw [hx]; exact (sbpEndpointMatrix_isDiag Nx).kronecker (mattssonNordstromMass_isDiag Ny dy),
    by rw [hy]; exact (mattssonNordstromMass_isDiag Nx dx).kronecker (sbpEndpointMatrix_isDiag Ny)⟩

private lemma kronecker_left_mulVec {Nx Ny : ℕ} (Dx : Matrix (Fin Nx) (Fin Nx) ℝ)
    (u : Fin Nx × Fin Ny → ℝ) (ix : Fin Nx) (iy : Fin Ny) :
    ((Dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) *ᵥ u) (ix, iy) =
      (Dx *ᵥ fun jx ↦ u (jx, iy)) ix := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  exact Finset.sum_congr rfl fun jx _ ↦ (Finset.sum_eq_single iy
    (fun jy _ hjy ↦ by simp [hjy.symm])
    (fun hiy ↦ absurd (Finset.mem_univ iy) hiy)).trans (by simp)

private lemma kronecker_right_mulVec {Nx Ny : ℕ} (Dy : Matrix (Fin Ny) (Fin Ny) ℝ)
    (u : Fin Nx × Fin Ny → ℝ) (ix : Fin Nx) (iy : Fin Ny) :
    (((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy) *ᵥ u) (ix, iy) =
      (Dy *ᵥ fun jy ↦ u (ix, jy)) iy := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  exact (Finset.sum_eq_single ix (fun jx _ hjx ↦ by simp [hjx.symm])
    (fun hix ↦ absurd (Finset.mem_univ ix) hix)).trans (by simp)

private lemma mattssonNordstromDiff_mulVec_linear (xMin : ℝ) {N : ℕ} {dx : ℝ}
    (hN : 2 ≤ N) (hdx : dx ≠ 0) (a b : ℝ) :
    mattssonNordstromDiff N dx *ᵥ (fun ix ↦ a + b * uniformGrid xMin dx N ix) = fun _ ↦ b := by
  have hacc := (isAccurateDerivMatrix_iff _ _ _ _).mp
    (isAccurateDerivMatrix_mattssonNordstrom xMin hN hdx)
  have h0 : mattssonNordstromDiff N dx *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    have h := hacc 0 (by decide)
    change (mattssonNordstromDiff N dx *ᵥ fun j ↦ uniformGrid xMin dx N j ^ 0) =
      fun j ↦ ((0 : ℕ) : ℝ) * uniformGrid xMin dx N j ^ 0 at h
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using h
  have h1 : mattssonNordstromDiff N dx *ᵥ uniformGrid xMin dx N = fun _ ↦ (1 : ℝ) := by
    have h := hacc 1 (by decide)
    change (mattssonNordstromDiff N dx *ᵥ fun j ↦ uniformGrid xMin dx N j ^ 1) =
      fun j ↦ ((1 : ℕ) : ℝ) * uniformGrid xMin dx N j ^ 0 at h
    simpa only [pow_one, pow_zero, Nat.cast_one, one_mul] using h
  rw [show (fun ix ↦ a + b * uniformGrid xMin dx N ix) =
      a • (fun _ : Fin N ↦ (1 : ℝ)) + b • uniformGrid xMin dx N by ext; simp,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1]
  ext; simp

/-- On any $N_x \times N_y$ uniform grid ($N_x, N_y \ge 2$, $\Delta x, \Delta y > 0$) over the
rectangle $[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$ with
$x_{\max} = x_{\min} + (N_x - 1)\Delta x$ and $y_{\max} = y_{\min} + (N_y - 1)\Delta y$, the 2D
Kronecker Mattsson--Nordstrom tuple satisfies `IsMultidimSBPOperator` of polynomial order
$p = 1$. -/
theorem isMultidimSBPOperator_mattssonNordstrom2D (xMin yMin : ℝ) {Nx Ny : ℕ} {dx dy : ℝ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hdx : 0 < dx) (hdy : 0 < dy) :
    let xMax := xMin + ((Nx - 1 : ℕ) : ℝ) * dx; let yMax := yMin + ((Ny - 1 : ℕ) : ℝ) * dy
    IsMultidimSBPOperator (rectDomain xMin xMax yMin yMax)
      (rectBoundaryMeasure xMin xMax yMin yMax) (rectOuterNormal xMin xMax yMin yMax) 1
      (uniformGrid2D xMin dx yMin dy Nx Ny) (rectBoundaryNodes xMin dx yMin dy Nx Ny)
      (rectBoundaryNormals Nx Ny)
      ![mattssonNordstromDiff Nx dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ),
        (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ mattssonNordstromDiff Ny dy]
      (mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy)
      (tensorBoundaryRestriction Nx Ny)
      (tensorBoundaryMass (mattssonNordstromMass Nx dx) (mattssonNordstromMass Ny dy))
      ![tensorNormalX Nx Ny, tensorNormalY Nx Ny] := by
  intro xMax yMax
  have hx_grid := isClosedGrid_uniformGrid xMin hNx hdx
  have hy_grid := isClosedGrid_uniformGrid yMin hNy hdy
  have hx_lt : xMin < xMax := hx_grid.lt_endpoints
  have hy_lt : yMin < yMax := hy_grid.lt_endpoints
  have hcontL : Continuous (rectEdgeLeft xMin) :=
    continuous_pi <| Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩
  have hcontR : Continuous (rectEdgeRight xMax) :=
    continuous_pi <| Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩
  have hcontB : Continuous (rectEdgeBottom yMin) :=
    continuous_pi <| Fin.forall_fin_two.mpr ⟨continuous_id, continuous_const⟩
  have hcontT : Continuous (rectEdgeTop yMax) :=
    continuous_pi <| Fin.forall_fin_two.mpr ⟨continuous_id, continuous_const⟩
  have hmeas_nout : ∀ j : Fin 2,
      Measurable (fun q : Fin 2 → ℝ ↦ rectOuterNormal xMin xMax yMin yMax q j) := fun j ↦ by
    have heq : (fun q : Fin 2 → ℝ ↦ rectOuterNormal xMin xMax yMin yMax q j) = fun q ↦
        if q 0 = xMin then (![-1, 0] : Fin 2 → ℝ) j
        else if q 0 = xMax then (![1, 0] : Fin 2 → ℝ) j
        else if q 1 = yMin then (![0, -1] : Fin 2 → ℝ) j
        else if q 1 = yMax then (![0, 1] : Fin 2 → ℝ) j else (![1, 0] : Fin 2 → ℝ) j := by
      ext q; simp only [rectOuterNormal]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
      measurable_const (Measurable.ite
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const) measurable_const
        (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
          measurable_const (Measurable.ite
            (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
            measurable_const measurable_const)))
  obtain ⟨hlift_x, hlift_y⟩ :=
    tensor_lifted_boundary_eq (mattssonNordstromMass Nx dx) (mattssonNordstromMass Ny dy)
  rw [isMultidimSBPOperator_iff]
  refine ⟨fun ⟨kx, ky⟩ ↦ ⟨hx_grid.mem_Icc kx, hy_grid.mem_Icc ky⟩, ?_, ?_, ?_,
    (mattssonNordstromMass_isSymm Nx dx).kronecker (mattssonNordstromMass_isSymm Ny dy),
    (mattssonNordstromMass_posDef Nx hdx).kronecker (mattssonNordstromMass_posDef Ny hdy),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨s, ky⟩ | ⟨kx, s⟩) <;> fin_cases s
    · exact mem_frontier_rectDomain ⟨⟨le_rfl, hx_lt.le⟩, hy_grid.mem_Icc ky⟩ (Or.inl (Or.inl rfl))
    · exact mem_frontier_rectDomain ⟨⟨hx_lt.le, le_rfl⟩, hy_grid.mem_Icc ky⟩ (Or.inl (Or.inr rfl))
    · exact mem_frontier_rectDomain ⟨hx_grid.mem_Icc kx, ⟨le_rfl, hy_lt.le⟩⟩ (Or.inr (Or.inl rfl))
    · exact mem_frontier_rectDomain ⟨hx_grid.mem_Icc kx, ⟨hy_lt.le, le_rfl⟩⟩ (Or.inr (Or.inr rfl))
  · have hmset : MeasurableSet (frontier (rectDomain xMin xMax yMin yMax))ᶜ :=
      isClosed_frontier.measurableSet.compl
    have hedge0 : ∀ (a b : ℝ) (e : ℝ → Fin 2 → ℝ), Continuous e →
        (∀ t ∈ Set.Ioo a b, e t ∈ frontier (rectDomain xMin xMax yMin yMax)) →
        (Measure.map e (volume.restrict (Set.Ioo a b)))
          (frontier (rectDomain xMin xMax yMin yMax))ᶜ = 0 := fun a b e he hmem ↦ by
      rw [Measure.map_apply he.measurable hmset, Measure.restrict_apply (he.measurable hmset),
        show e ⁻¹' (frontier (rectDomain xMin xMax yMin yMax))ᶜ ∩ Set.Ioo a b = ∅ by
          ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
            Set.mem_empty_iff_false, iff_false, not_and]; exact fun hne ht ↦ hne (hmem t ht),
        measure_empty]
    simp only [rectBoundaryMeasure, FunLike.coe_add, Pi.add_apply]
    rw [hedge0 yMin yMax (rectEdgeLeft xMin) hcontL (fun t ht ↦ mem_frontier_rectDomain
        ⟨⟨le_rfl, hx_lt.le⟩, ⟨ht.1.le, ht.2.le⟩⟩ (Or.inl (Or.inl rfl))),
      hedge0 yMin yMax (rectEdgeRight xMax) hcontR (fun t ht ↦ mem_frontier_rectDomain
        ⟨⟨hx_lt.le, le_rfl⟩, ⟨ht.1.le, ht.2.le⟩⟩ (Or.inl (Or.inr rfl))),
      hedge0 xMin xMax (rectEdgeBottom yMin) hcontB (fun t ht ↦ mem_frontier_rectDomain
        ⟨⟨ht.1.le, ht.2.le⟩, ⟨le_rfl, hy_lt.le⟩⟩ (Or.inr (Or.inl rfl))),
      hedge0 xMin xMax (rectEdgeTop yMax) hcontT (fun t ht ↦ mem_frontier_rectDomain
        ⟨⟨ht.1.le, ht.2.le⟩, ⟨hy_lt.le, le_rfl⟩⟩ (Or.inr (Or.inr rfl)))]; simp
  · intro j φ hφ
    obtain ⟨c0, c1, c2, heval, hp0, hp1⟩ := mvPoly_deg_le_one φ hφ
    ext ⟨kx, ky⟩; rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · simp only [Matrix.cons_val_zero, kronecker_left_mulVec, heval, hp0, uniformGrid2D_apply,
        Matrix.cons_val_one]
      have harg : (fun jx ↦ c0 + c1 * uniformGrid xMin dx Nx jx +
          c2 * uniformGrid yMin dy Ny ky) =
          fun jx ↦ (c0 + c2 * uniformGrid yMin dy Ny ky) + c1 * uniformGrid xMin dx Nx jx := by
        ext; ring
      rw [harg, mattssonNordstromDiff_mulVec_linear xMin hNx hdx.ne']
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, kronecker_right_mulVec, heval, hp1,
        uniformGrid2D_apply]
      have harg : (fun jy ↦ c0 + c1 * uniformGrid xMin dx Nx kx +
          c2 * uniformGrid yMin dy Ny jy) =
          fun jy ↦ (c0 + c1 * uniformGrid xMin dx Nx kx) + c2 * uniformGrid yMin dy Ny jy := by
        ext; ring
      rw [harg, mattssonNordstromDiff_mulVec_linear yMin hNy hdy.ne']
  · rw [tensorBoundaryMass_mattssonNordstrom_eq_diag]; exact Matrix.isSymm_diagonal _
  · rw [tensorBoundaryMass_mattssonNordstrom_eq_diag, Matrix.posDef_diagonal_iff]
    rintro (⟨_, ky⟩ | ⟨kx, _⟩)
    · rw [Sum.elim_inl, mattssonNordstromWeights_apply]; split_ifs <;> linarith
    · rw [Sum.elim_inr, mattssonNordstromWeights_apply]; split_ifs <;> linarith
  · rintro (⟨s, _⟩ | ⟨_, s⟩) <;> fin_cases s <;> norm_num [rectBoundaryNormals, Fin.sum_univ_two]
  · exact Filter.Eventually.of_forall fun q ↦ by
      simp only [rectOuterNormal]; split_ifs <;> norm_num [Fin.sum_univ_two]
  · intro j; fin_cases j
    · ext (⟨s1, k1⟩ | ⟨k1, s1⟩) (⟨s2, k2⟩ | ⟨k2, s2⟩)
      · fin_cases s1 <;> fin_cases s2 <;> simp [tensorNormalX_def, rectBoundaryNormals,
          Matrix.diagonal_apply, Matrix.one_apply, Prod.ext_iff]
      · simp [tensorNormalX_def]
      · simp [tensorNormalX_def]
      · simp [tensorNormalX_def, rectBoundaryNormals, Matrix.diagonal_apply]
    · ext (⟨s1, k1⟩ | ⟨k1, s1⟩) (⟨s2, k2⟩ | ⟨k2, s2⟩)
      · simp [tensorNormalY_def, rectBoundaryNormals, Matrix.diagonal_apply]
      · simp [tensorNormalY_def]
      · simp [tensorNormalY_def]
      · fin_cases s1 <;> fin_cases s2 <;> simp [tensorNormalY_def, rectBoundaryNormals,
          Matrix.diagonal_apply, Matrix.one_apply, Prod.ext_iff]; split_ifs <;> norm_num
  · intro j φ ψ hdeg
    obtain ⟨c0, c1, c2, hc, _, _⟩ := mvPoly_deg_le_one (φ * ψ) hdeg
    have hmul_eq : ∀ q : Fin 2 → ℝ,
        MvPolynomial.eval q φ * MvPolynomial.eval q ψ = c0 + c1 * q 0 + c2 * q 1 :=
      fun q ↦ by rw [← MvPolynomial.eval_mul, hc q]
    let gfn : Fin 2 → (Fin 2 → ℝ) → ℝ := fun idx q ↦
      MvPolynomial.eval q φ * MvPolynomial.eval q ψ * rectOuterNormal xMin xMax yMin yMax q idx
    have hg_sm : ∀ idx : Fin 2, StronglyMeasurable (gfn idx) := fun idx ↦ by
      rw [show gfn idx = fun q ↦ (c0 + c1 * q 0 + c2 * q 1) *
          rectOuterNormal xMin xMax yMin yMax q idx by ext q; simp [gfn, hmul_eq q]]
      exact ((continuous_const.add (continuous_const.mul (continuous_apply 0))).add
        (continuous_const.mul (continuous_apply 1))).measurable.mul
          (hmeas_nout idx) |>.stronglyMeasurable
    have hedge_int : ∀ (idx : Fin 2) (a b : ℝ) (hab : a ≤ b) (e : ℝ → Fin 2 → ℝ) (A B : ℝ),
        Continuous e → (∀ t ∈ Set.Ioo a b, gfn idx (e t) = A + B * t) →
        Integrable (gfn idx) (Measure.map e (volume.restrict (Set.Ioo a b))) ∧
          ∫ q, gfn idx q ∂Measure.map e (volume.restrict (Set.Ioo a b)) =
            (b - a) * A + (B / 2) * (b ^ 2 - a ^ 2) := fun idx a b hab e A B he hae ↦ by
      have hlin_int : Integrable (fun t ↦ A + B * t) (volume.restrict (Set.Ioo a b)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      have hae_eq : (fun t ↦ A + B * t) =ᵐ[volume.restrict (Set.Ioo a b)] fun t ↦ gfn idx (e t) :=
        (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hae t ht).symm
      refine ⟨(integrable_map_measure (hg_sm idx).aestronglyMeasurable he.aemeasurable).mpr
        (hlin_int.congr hae_eq), ?_⟩
      rw [integral_map_of_stronglyMeasurable he.measurable (hg_sm idx),
        ← integral_congr_ae hae_eq, integral_Ioo_linear hab]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · obtain ⟨hiL, hvL⟩ := hedge_int 0 yMin yMax hy_lt.le (rectEdgeLeft xMin)
        (-(c0 + c1 * xMin)) (-c2) hcontL fun t _ ↦ by
          simp only [gfn, hmul_eq, rectEdgeLeft, rectOuterNormal, Matrix.cons_val_zero,
            Matrix.cons_val_one, ↓reduceIte]; ring
      obtain ⟨hiR, hvR⟩ := hedge_int 0 yMin yMax hy_lt.le (rectEdgeRight xMax)
        (c0 + c1 * xMax) c2 hcontR fun t _ ↦ by
          simp only [gfn, hmul_eq, rectEdgeRight, rectOuterNormal, Matrix.cons_val_zero,
            Matrix.cons_val_one, hx_lt.ne', ↓reduceIte]; ring
      obtain ⟨hiB, hvB⟩ := hedge_int 0 xMin xMax hx_lt.le (rectEdgeBottom yMin) 0 0 hcontB
        fun t ht ↦ by simp [gfn, hmul_eq, rectEdgeBottom, rectOuterNormal, ht.1.ne', ht.2.ne]
      obtain ⟨hiT, hvT⟩ := hedge_int 0 xMin xMax hx_lt.le (rectEdgeTop yMax) 0 0 hcontT fun t ht ↦
        by simp [gfn, hmul_eq, rectEdgeTop, rectOuterNormal, ht.1.ne', ht.2.ne, hy_lt.ne']
      have hrhs : ∫ q, gfn 0 q ∂rectBoundaryMeasure xMin xMax yMin yMax =
          c1 * (xMax - xMin) * (yMax - yMin) := by
        simp only [rectBoundaryMeasure]
        rw [integral_add_measure ((hiL.add_measure hiR).add_measure hiB) hiT,
          integral_add_measure (hiL.add_measure hiR) hiB,
          integral_add_measure hiL hiR, hvL, hvR, hvB, hvT]; ring
      change _ = ∫ q, gfn 0 q ∂rectBoundaryMeasure xMin xMax yMin yMax
      rw [hrhs, Matrix.cons_val_zero, hlift_x, dotProduct_sbpEndpoint_kronecker_mass hNx dy]
      have hdiff : ∀ jy : Fin Ny,
          MvPolynomial.eval (uniformGrid2D xMin dx yMin dy Nx Ny (⟨Nx - 1, by omega⟩, jy)) φ *
              MvPolynomial.eval (uniformGrid2D xMin dx yMin dy Nx Ny (⟨Nx - 1, by omega⟩, jy)) ψ -
            MvPolynomial.eval (uniformGrid2D xMin dx yMin dy Nx Ny (⟨0, by omega⟩, jy)) φ *
              MvPolynomial.eval (uniformGrid2D xMin dx yMin dy Nx Ny (⟨0, by omega⟩, jy)) ψ =
            c1 * (xMax - xMin) := fun jy ↦ by
        rw [hmul_eq, hmul_eq]; simp only [uniformGrid2D_apply, uniformGrid_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_mul, add_zero]
        dsimp only [xMax]; ring
      simp_rw [hdiff, ← Finset.sum_mul, sum_mattssonNordstromWeights hNy dy]
      dsimp only [yMax]; ring
    · obtain ⟨hiL, hvL⟩ := hedge_int 1 yMin yMax hy_lt.le (rectEdgeLeft xMin) 0 0 hcontL fun t _ ↦
        by simp [gfn, hmul_eq, rectEdgeLeft, rectOuterNormal]
      obtain ⟨hiR, hvR⟩ := hedge_int 1 yMin yMax hy_lt.le (rectEdgeRight xMax) 0 0 hcontR fun t _ ↦
        by simp [gfn, hmul_eq, rectEdgeRight, rectOuterNormal, hx_lt.ne']
      obtain ⟨hiB, hvB⟩ := hedge_int 1 xMin xMax hx_lt.le (rectEdgeBottom yMin)
        (-(c0 + c2 * yMin)) (-c1) hcontB fun t ht ↦ by
          simp only [gfn, hmul_eq, rectEdgeBottom, rectOuterNormal, Matrix.cons_val_zero,
            Matrix.cons_val_one, ht.1.ne', ht.2.ne, ↓reduceIte]; ring
      obtain ⟨hiT, hvT⟩ := hedge_int 1 xMin xMax hx_lt.le (rectEdgeTop yMax)
        (c0 + c2 * yMax) c1 hcontT fun t ht ↦ by
          simp only [gfn, hmul_eq, rectEdgeTop, rectOuterNormal, Matrix.cons_val_zero,
            Matrix.cons_val_one, ht.1.ne', ht.2.ne, hy_lt.ne', ↓reduceIte]; ring
      have hrhs : ∫ q, gfn 1 q ∂rectBoundaryMeasure xMin xMax yMin yMax =
          c2 * (xMax - xMin) * (yMax - yMin) := by
        simp only [rectBoundaryMeasure]
        rw [integral_add_measure ((hiL.add_measure hiR).add_measure hiB) hiT,
          integral_add_measure (hiL.add_measure hiR) hiB,
          integral_add_measure hiL hiR, hvL, hvR, hvB, hvT]; ring
      change _ = ∫ q, gfn 1 q ∂rectBoundaryMeasure xMin xMax yMin yMax
      rw [hrhs, Matrix.cons_val_one, Matrix.cons_val_zero, hlift_y,
        dotProduct_mass_kronecker_sbpEndpoint hNy dx]
      have hdiff : ∀ ix : Fin Nx,
          MvPolynomial.eval (uniformGrid2D xMin dx yMin dy Nx Ny (ix, ⟨Ny - 1, by omega⟩)) φ *
              MvPolynomial.eval (uniformGrid2D xMin dx yMin dy Nx Ny (ix, ⟨Ny - 1, by omega⟩)) ψ -
            MvPolynomial.eval (uniformGrid2D xMin dx yMin dy Nx Ny (ix, ⟨0, by omega⟩)) φ *
              MvPolynomial.eval (uniformGrid2D xMin dx yMin dy Nx Ny (ix, ⟨0, by omega⟩)) ψ =
            c2 * (yMax - yMin) := fun ix ↦ by
        rw [hmul_eq, hmul_eq]; simp only [uniformGrid2D_apply, uniformGrid_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_mul, add_zero]
        dsimp only [yMax]; ring
      simp_rw [hdiff, ← Finset.sum_mul, sum_mattssonNordstromWeights hNx dx]
      dsimp only [xMax]; ring
  · intro j; rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · simp only [Matrix.cons_val_zero]
      rw [kronecker_sbp_first, mattssonNordstrom_sbp_eq hNx hdx.ne', hlift_x]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [kronecker_sbp_second, mattssonNordstrom_sbp_eq hNy hdy.ne', hlift_y]

/-! ### End-to-End Reflecting Trajectory Conservation and $4 \times 4$ Non-Stationary Witness -/

/-- Interval conservation of discrete water mass and discrete total energy on the concrete 2D
Mattsson--Nordstrom reflecting Kronecker grid via `conservation_reflecting_tensor`. -/
theorem conservation_mattssonNordstrom2D_reflecting {Nx Ny : ℕ} {dx dy : ℝ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hdx : 0 < dx) (hdy : 0 < dy)
    (g lam : ℝ) (b : Fin Nx × Fin Ny → ℝ)
    {h u v w η ht ut vt wt ηt : ℝ → Fin Nx × Fin Ny → ℝ} {t₁ t₂ : ℝ}
    (hh0 : ∀ t ∈ Set.uIcc t₁ t₂, ∀ p, h t p ≠ 0)
    (hh : ∀ t ∈ Set.uIcc t₁ t₂, ∀ p, HasDerivAt (fun τ ↦ h τ p) (ht t p) t)
    (hu : ∀ t ∈ Set.uIcc t₁ t₂, ∀ p, HasDerivAt (fun τ ↦ u τ p) (ut t p) t)
    (hv : ∀ t ∈ Set.uIcc t₁ t₂, ∀ p, HasDerivAt (fun τ ↦ v τ p) (vt t p) t)
    (hw : ∀ t ∈ Set.uIcc t₁ t₂, ∀ p, HasDerivAt (fun τ ↦ w τ p) (wt t p) t)
    (hη : ∀ t ∈ Set.uIcc t₁ t₂, ∀ p, HasDerivAt (fun τ ↦ η τ p) (ηt t p) t)
    (hsol : ∀ t ∈ Set.uIcc t₁ t₂, SatisfiesReflectingSGNAt g lam
      (mattssonNordstromDiff Nx dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ))
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ mattssonNordstromDiff Ny dy)
      (mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy)
      (tensorBoundaryRestriction Nx Ny)
      (tensorBoundaryMass (mattssonNordstromMass Nx dx) (mattssonNordstromMass Ny dy))
      (tensorNormalX Nx Ny) (tensorNormalY Nx Ny)
      b (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) :
    let M2D := mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy
    discreteMass M2D (h t₂) = discreteMass M2D (h t₁) ∧
      discreteEnergy g lam M2D b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
        discreteEnergy g lam M2D b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁) :=
  conservation_reflecting_tensor
    (isFirstDerivSBPOperator_mattssonNordstrom 0 hNx hdx) (mattssonNordstromMass_isDiag Nx dx)
    (isFirstDerivSBPOperator_mattssonNordstrom 0 hNy hdy) (mattssonNordstromMass_isDiag Ny dy)
    g lam b hh0 hh hu hv hw hη hsol

/-- End-to-end concrete 2D reflecting trajectory existence and discrete mass/energy conservation on
`[xMin, xMax] × [yMin, yMax]` instantiating `isMultidimSBPOperator_mattssonNordstrom2D`,
`exists_conserving_reflecting_sgn_trajectory`, and `conservation_reflecting`. -/
theorem exists_mattssonNordstrom2D_reflecting_sgn_trajectory (xMin yMin g lam : ℝ)
    {Nx Ny : ℕ} {dx dy : ℝ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hdx : 0 < dx) (hdy : 0 < dy)
    (b h₀ u₀ v₀ w₀ η₀ : Fin Nx × Fin Ny → ℝ) (hh₀ : ∀ p, 0 < h₀ p) :
    let xMax := xMin + ((Nx - 1 : ℕ) : ℝ) * dx; let yMax := yMin + ((Ny - 1 : ℕ) : ℝ) * dy
    let Dx2D := mattssonNordstromDiff Nx dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)
    let Dy2D := (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ mattssonNordstromDiff Ny dy
    let M2D := mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy
    let R2D := tensorBoundaryRestriction Nx Ny
    let B2D := tensorBoundaryMass (mattssonNordstromMass Nx dx) (mattssonNordstromMass Ny dy)
    let Nx2D := tensorNormalX Nx Ny; let Ny2D := tensorNormalY Nx Ny
    IsMultidimSBPOperator (rectDomain xMin xMax yMin yMax)
        (rectBoundaryMeasure xMin xMax yMin yMax) (rectOuterNormal xMin xMax yMin yMax) 1
        (uniformGrid2D xMin dx yMin dy Nx Ny) (rectBoundaryNodes xMin dx yMin dy Nx Ny)
        (rectBoundaryNormals Nx Ny) ![Dx2D, Dy2D] M2D R2D B2D ![Nx2D, Ny2D] ∧
      (M2D.IsDiag ∧ B2D.IsDiag ∧
        (R2Dᵀ * B2D * Nx2D * R2D).IsDiag ∧ (R2Dᵀ * B2D * Ny2D * R2D).IsDiag) ∧
      ∃ ε > 0, ∃ h u v w η ht ut vt wt ηt : ℝ → Fin Nx × Fin Ny → ℝ,
        (h 0 = h₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ η 0 = η₀) ∧
        (∀ t ∈ Set.Icc (-ε) ε, ∀ p, 0 < h t p) ∧
        (∀ t ∈ Set.Icc (-ε) ε,
          (∀ p, HasDerivAt (fun τ ↦ h τ p) (ht t p) t) ∧
          (∀ p, HasDerivAt (fun τ ↦ u τ p) (ut t p) t) ∧
          (∀ p, HasDerivAt (fun τ ↦ v τ p) (vt t p) t) ∧
          (∀ p, HasDerivAt (fun τ ↦ w τ p) (wt t p) t) ∧
          (∀ p, HasDerivAt (fun τ ↦ η τ p) (ηt t p) t) ∧
          SatisfiesReflectingSGNAt g lam Dx2D Dy2D M2D R2D B2D Nx2D Ny2D b
            (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) ∧
        (∀ t₁ ∈ Set.Icc (-ε) ε, ∀ t₂ ∈ Set.Icc (-ε) ε,
          discreteMass M2D (h t₂) = discreteMass M2D (h t₁) ∧
          discreteEnergy g lam M2D b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
            discreteEnergy g lam M2D b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁)) := by
  intro xMax yMax Dx2D Dy2D M2D R2D B2D Nx2D Ny2D
  have hSBP := isMultidimSBPOperator_mattssonNordstrom2D xMin yMin hNx hNy hdx hdy
  obtain ⟨hM_d, hB_d, hEx_d, hEy_d⟩ := mattssonNordstrom2D_boundary_isDiag Nx Ny dx dy
  obtain ⟨ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt, hh0, hu0, hv0, hw0, hη0, hpos, hsol, _⟩ :=
    exists_conserving_reflecting_sgn_trajectory hSBP hM_d hEx_d hEy_d g lam b h₀ u₀ v₀ w₀ η₀ hh₀
  refine ⟨hSBP, ⟨hM_d, hB_d, hEx_d, hEy_d⟩, ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt,
    ⟨hh0, hu0, hv0, hw0, hη0⟩, hpos, hsol, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hsub : Set.uIcc t₁ t₂ ⊆ Set.Icc (-ε) ε := fun τ hτ ↦ by
    rcases Set.mem_uIcc.mp hτ with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [ht₁.1, ht₂.1], by linarith [ht₁.2, ht₂.2]⟩
  exact conservation_reflecting hSBP hM_d hEx_d hEy_d g lam b
    (fun t ht_m p ↦ (hpos t (hsub ht_m) p).ne')
    (fun t ht_m ↦ (hsol t (hsub ht_m)).1) (fun t ht_m ↦ (hsol t (hsub ht_m)).2.1)
    (fun t ht_m ↦ (hsol t (hsub ht_m)).2.2.1) (fun t ht_m ↦ (hsol t (hsub ht_m)).2.2.2.1)
    (fun t ht_m ↦ (hsol t (hsub ht_m)).2.2.2.2.1) (fun t ht_m ↦ (hsol t (hsub ht_m)).2.2.2.2.2)

/-- Concrete intended-domain non-vacuity and joint-satisfiability theorem on $[-1, 1]^2$ using a
$4 \times 4$ Mattsson--Nordstrom grid ($\Delta x = \Delta y = 2 / 3$), $g = 9.81$, $\lambda = 500$,
variable bathymetry $b$, positive depth $h_0 > 0$, non-zero velocities $(u_0, v_0)$, initialized
auxiliary variables $(\eta_0, w_0)$, genuinely non-stationary evolution ($h_t(0) \ne 0$), and
exact conservation of discrete mass and energy. -/
theorem exists_concrete_4x4_reflecting_sgn_solution :
    let Dx2D := mattssonNordstromDiff 4 (2 / 3) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let Dy2D := (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ mattssonNordstromDiff 4 (2 / 3)
    let M2D := mattssonNordstromMass 4 (2 / 3) ⊗ₖ mattssonNordstromMass 4 (2 / 3)
    let R2D := tensorBoundaryRestriction 4 4
    let B2D := tensorBoundaryMass (mattssonNordstromMass 4 (2 / 3))
      (mattssonNordstromMass 4 (2 / 3))
    let Nx2D := tensorNormalX 4 4; let Ny2D := tensorNormalY 4 4
    let b : Fin 4 × Fin 4 → ℝ := fun p ↦ (p.1.1 : ℝ) / 10 + (p.2.1 : ℝ) / 20
    let h₀ : Fin 4 × Fin 4 → ℝ := fun p ↦ 2 + (p.1.1 : ℝ)
    let u₀ : Fin 4 × Fin 4 → ℝ := fun p ↦ 1 + (p.1.1 : ℝ)
    let v₀ : Fin 4 × Fin 4 → ℝ := fun p ↦ 1 + (p.2.1 : ℝ)
    let w₀ : Fin 4 × Fin 4 → ℝ := initializedAuxiliaryW Dx2D Dy2D b h₀ u₀ v₀
    IsMultidimSBPOperator (rectDomain (-1) 1 (-1) 1) (rectBoundaryMeasure (-1) 1 (-1) 1)
        (rectOuterNormal (-1) 1 (-1) 1) 1 (uniformGrid2D (-1) (2 / 3) (-1) (2 / 3) 4 4)
        (rectBoundaryNodes (-1) (2 / 3) (-1) (2 / 3) 4 4) (rectBoundaryNormals 4 4)
        ![Dx2D, Dy2D] M2D R2D B2D ![Nx2D, Ny2D] ∧
      (M2D.IsDiag ∧ B2D.IsDiag ∧
        (R2Dᵀ * B2D * Nx2D * R2D).IsDiag ∧ (R2Dᵀ * B2D * Ny2D * R2D).IsDiag) ∧
      b (0, 0) ≠ b (1, 0) ∧
      (∃ ε > 0, ∃ h u v w η ht ut vt wt ηt : ℝ → Fin 4 × Fin 4 → ℝ,
        (h 0 = h₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ η 0 = h₀) ∧ ht 0 ≠ 0 ∧
        (∀ t ∈ Set.Icc (-ε) ε, ∀ p, 0 < h t p) ∧
        (∀ t ∈ Set.Icc (-ε) ε,
          (∀ p, HasDerivAt (fun τ ↦ h τ p) (ht t p) t) ∧
          (∀ p, HasDerivAt (fun τ ↦ u τ p) (ut t p) t) ∧
          (∀ p, HasDerivAt (fun τ ↦ v τ p) (vt t p) t) ∧
          (∀ p, HasDerivAt (fun τ ↦ w τ p) (wt t p) t) ∧
          (∀ p, HasDerivAt (fun τ ↦ η τ p) (ηt t p) t) ∧
          SatisfiesReflectingSGNAt (981 / 100) 500 Dx2D Dy2D M2D R2D B2D Nx2D Ny2D b
            (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) ∧
        (∀ t₁ ∈ Set.Icc (-ε) ε, ∀ t₂ ∈ Set.Icc (-ε) ε,
          discreteMass M2D (h t₂) = discreteMass M2D (h t₁) ∧
          discreteEnergy (981 / 100) 500 M2D b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
            discreteEnergy (981 / 100) 500 M2D b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁))) := by
  intro Dx2D Dy2D M2D R2D B2D Nx2D Ny2D b h₀ u₀ v₀ w₀
  obtain ⟨hSBP, hDiags, ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt, hinit, hpos, hsol, hcons⟩ :=
    exists_mattssonNordstrom2D_reflecting_sgn_trajectory (-1) (-1) (981 / 100) 500
      (by decide : 2 ≤ 4) (by decide : 2 ≤ 4)
      (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) < 2 / 3)
      b h₀ u₀ v₀ w₀ h₀ (fun p ↦ by dsimp [h₀]; positivity)
  have hxMax : (-1 : ℝ) + ((4 - 1 : ℕ) : ℝ) * (2 / 3 : ℝ) = 1 := by norm_num
  rw [hxMax] at hSBP
  refine ⟨hSBP, hDiags, by dsimp [b]; norm_num,
    ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt, hinit, ?_, hpos, hsol, hcons⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, by linarith⟩
  have hcont0 := ((satisfiesReflectingSGNAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    (hsol 0 h0_mem).2.2.2.2.2).1
  rcases hinit with ⟨hh0_eq, hu0_eq, hv0_eq, _, _⟩
  intro hht0
  rw [hh0_eq, hu0_eq, hv0_eq, hht0, zero_add] at hcont0
  have hp11 := congr_fun hcont0 (1, 1)
  rw [Pi.zero_apply, reflectingContSplit_def, Pi.sub_apply, Pi.sub_apply,
    mattssonNordstrom2D_tensor_reflectingSAT_x_apply (by decide : 2 ≤ 4)
      (by norm_num : (2 / 3 : ℝ) ≠ 0) (by norm_num : (2 / 3 : ℝ) ≠ 0),
    mattssonNordstrom2D_tensor_reflectingSAT_y_apply (by decide : 2 ≤ 4)
      (by norm_num : (2 / 3 : ℝ) ≠ 0) (by norm_num : (2 / 3 : ℝ) ≠ 0),
    periodicContSplit_apply, kronecker_left_mulVec, kronecker_left_mulVec,
    kronecker_right_mulVec, kronecker_right_mulVec] at hp11
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mattssonNordstromDiff_apply] at hp11
  norm_num [h₀, u₀, v₀] at hp11

end Papers.arxiv_2601_02540
