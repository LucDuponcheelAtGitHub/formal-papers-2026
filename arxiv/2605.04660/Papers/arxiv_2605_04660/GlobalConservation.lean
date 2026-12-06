module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04660.CellEvolutionAndHLLC
public import Papers.arxiv_2605_04660.NodalSolver

import PaperLib.NumericalAnalysis.FiniteVolume.PolytopalOscillation

/-!
# Closed Quadrilateral Mesh Global Momentum and Energy Conservation (Theorem 1)

Formalization of Theorem 1 (global momentum and energy conservation on closed quadrilateral
meshes) and the non-constant-pressure periodic $2 \times 2$ mesh conservation witness from
Section 4.4 of Zhang, Wang, Shen, and Yang, *A third-order multi-moment cell-centered Lagrangian
scheme for hydrodynamics with an accurate 2D nodal solver*
(`main.tex`).

## Main declarations

- **Closed quadrilateral mesh & residuals**:
  `Papers.arxiv_2605_04660.LagrangianMCV.ClosedQuadMesh`,
  `Papers.arxiv_2605_04660.LagrangianMCV.IsClosedQuadMesh`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isClosedQuadMesh_def`,
  `Papers.arxiv_2605_04660.LagrangianMCV.vertexForceResidual`,
  `Papers.arxiv_2605_04660.LagrangianMCV.vertexForceResidual_def`,
  `Papers.arxiv_2605_04660.LagrangianMCV.globalMomRHS`,
  `Papers.arxiv_2605_04660.LagrangianMCV.globalMomRHS_def`,
  `Papers.arxiv_2605_04660.LagrangianMCV.globalEnergyRHS`,
  `Papers.arxiv_2605_04660.LagrangianMCV.globalEnergyRHS_def`.
- **Theorem 1 (regrouping & conservation)**:
  `Papers.arxiv_2605_04660.LagrangianMCV.globalMomRHS_regroup`,
  `Papers.arxiv_2605_04660.LagrangianMCV.globalEnergyRHS_regroup`,
  `Papers.arxiv_2605_04660.LagrangianMCV.globalMomRHS_eq_zero`,
  `Papers.arxiv_2605_04660.LagrangianMCV.globalEnergyRHS_eq_zero`.
- **Concrete $2 \times 2$ periodic mesh witness**:
  `Papers.arxiv_2605_04660.LagrangianMCV.periodicTwoByTwoMesh`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isClosedQuadMesh_periodicTwoByTwoMesh`,
  `Papers.arxiv_2605_04660.LagrangianMCV.periodicTwoByTwoMesh_ans_conservation`.

## Source correspondence

- `main.tex`: Sec. 4.4 (Theorem 1, eqs. 1453, 1459, lines
  1447–1462).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open Euler2D IsoparametricMCV NumericalAnalysis.FiniteVolume

private lemma sum_e2_apply {α : Type*} (s : Finset α) (f : α → EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) : (∑ a ∈ s, f a) k = ∑ a ∈ s, (f a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Theorem 1: Closed Quadrilateral Mesh Global Conservation (Lines 1447–1462) -/

/-- Closed quadrilateral mesh topology pairing each oriented cell edge `(i, r) : ι × Fin 4`
with its oppositely oriented partner `edgePartner (i, r)` along shared lengths and normals. -/
@[ext]
structure ClosedQuadMesh (ι V : Type*) where
  /-- Vertex identifier of corner `r` in cell `i`. -/
  cellVert : ι → Fin 4 → V
  /-- Oriented edge partner `(i, r) ↦ (j, k)` mapping an edge to its opposite side. -/
  edgePartner : ι × Fin 4 → ι × Fin 4
  /-- Physical edge length `L_{i,r}` of edge `(i, r)`. -/
  edgeLength : ι × Fin 4 → ℝ
  /-- Unit outward normal `n_{i,r}` of edge `(i, r)`. -/
  outwardNormal : ι × Fin 4 → EuclideanSpace ℝ (Fin 2)

/-- Validity predicate for a `ClosedQuadMesh`: `edgePartner` is an involution reversing edge
orientation across shared vertices while preserving edge lengths and negating outward normals. -/
def IsClosedQuadMesh {ι V : Type*} (m : ClosedQuadMesh ι V) : Prop :=
  (∀ z, m.edgePartner (m.edgePartner z) = z) ∧ (∀ z : ι × Fin 4, let p := m.edgePartner z
    m.cellVert p.1 (p.2 + 1) = m.cellVert z.1 z.2 ∧
      m.cellVert p.1 p.2 = m.cellVert z.1 (z.2 + 1)) ∧
  (∀ z, m.edgeLength (m.edgePartner z) = m.edgeLength z) ∧
  (∀ z, m.outwardNormal (m.edgePartner z) = -m.outwardNormal z)

theorem isClosedQuadMesh_def {ι V : Type*} (m : ClosedQuadMesh ι V) : IsClosedQuadMesh m ↔
    (∀ z, m.edgePartner (m.edgePartner z) = z) ∧ (∀ z : ι × Fin 4, let p := m.edgePartner z
      m.cellVert p.1 (p.2 + 1) = m.cellVert z.1 z.2 ∧
        m.cellVert p.1 p.2 = m.cellVert z.1 (z.2 + 1)) ∧
    (∀ z, m.edgeLength (m.edgePartner z) = m.edgeLength z) ∧
    (∀ z, m.outwardNormal (m.edgePartner z) = -m.outwardNormal z) := by rfl

section ClosedMeshConservation

private lemma sum_edge_partner_mom_cancel {ι V : Type*} [Fintype ι]
    {m : ClosedQuadMesh ι V} (hm : IsClosedQuadMesh m) (P_R : ι → Fin 4 → ℝ) (k : Fin 2) :
    ∑ e : ι × Fin 4, (m.edgeLength e * P_R e.1 e.2 * m.outwardNormal e k +
      m.edgeLength e * P_R (m.edgePartner e).1 (m.edgePartner e).2 * m.outwardNormal e k) =
      0 := by
  refine sum_involution_antisym Finset.univ m.edgePartner hm.1 (fun _ _ ↦ Finset.mem_univ _) _
    fun e _ ↦ ?_
  have hL := hm.2.2.1 e; have hn := hm.2.2.2 e; have hp := hm.1 e
  have hn_k : m.outwardNormal (m.edgePartner e) k = -m.outwardNormal e k := by rw [hn]; rfl
  rw [hL, hn_k, hp]; ring

private lemma sum_edge_partner_energy_cancel {ι V : Type*} [Fintype ι]
    {m : ClosedQuadMesh ι V} (hm : IsClosedQuadMesh m) (P_R : ι → Fin 4 → ℝ)
    (v_tilde : V → EuclideanSpace ℝ (Fin 2)) : ∑ e : ι × Fin 4,
      (m.edgeLength e * P_R e.1 e.2 * inner ℝ (v_tilde (m.cellVert e.1 (e.2 + 1)))
        (m.outwardNormal e) + m.edgeLength e * P_R (m.edgePartner e).1 (m.edgePartner e).2 *
        inner ℝ (v_tilde (m.cellVert e.1 e.2)) (m.outwardNormal e)) = 0 := by
  refine sum_involution_antisym Finset.univ m.edgePartner hm.1 (fun _ _ ↦ Finset.mem_univ _) _
    fun e _ ↦ ?_
  have hL := hm.2.2.1 e; have hn := hm.2.2.2 e; have hv := hm.2.1 e; have hp := hm.1 e
  rw [hL, hn, hv.1, hv.2, hp, inner_neg_right, inner_neg_right]; ring

/-- Vertex-centered half-edge pressure balance vector around vertex `x : V`. -/
def vertexForceResidual {ι V : Type*} [Fintype ι] [DecidableEq V] (m : ClosedQuadMesh ι V)
    (P_L P_R : ι → Fin 4 → ℝ) (x : V) : EuclideanSpace ℝ (Fin 2) :=
  ∑ e ∈ Finset.univ.filter (fun e : ι × Fin 4 ↦ m.cellVert e.1 e.2 = x),
    (m.edgeLength e * (P_L e.1 e.2 - P_R (m.edgePartner e).1 (m.edgePartner e).2)) •
      m.outwardNormal e

theorem vertexForceResidual_def {ι V : Type*} [Fintype ι] [DecidableEq V] (m : ClosedQuadMesh ι V)
    (P_L P_R : ι → Fin 4 → ℝ) (x : V) : vertexForceResidual m P_L P_R x =
      ∑ e ∈ Finset.univ.filter (fun e : ι × Fin 4 ↦ m.cellVert e.1 e.2 = x),
        (m.edgeLength e * (P_L e.1 e.2 - P_R (m.edgePartner e).1 (m.edgePartner e).2)) •
          m.outwardNormal e := by rfl

/-- Total semi-discrete momentum right-hand side summed over all cells of `m`. -/
def globalMomRHS {ι V : Type*} [Fintype ι] (m : ClosedQuadMesh ι V) (P_L P_R : ι → Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ i : ι, viaMomRHS (fun r ↦ m.edgeLength (i, r)) (fun r ↦ m.outwardNormal (i, r)) (P_L i) (P_R i)

theorem globalMomRHS_def {ι V : Type*} [Fintype ι] (m : ClosedQuadMesh ι V)
    (P_L P_R : ι → Fin 4 → ℝ) : globalMomRHS m P_L P_R = ∑ i : ι,
      viaMomRHS (fun r ↦ m.edgeLength (i, r)) (fun r ↦ m.outwardNormal (i, r)) (P_L i) (P_R i) :=
  by rfl

/-- Total semi-discrete energy right-hand side summed over all cells of `m`. -/
def globalEnergyRHS {ι V : Type*} [Fintype ι] (m : ClosedQuadMesh ι V)
    (v_tilde : V → EuclideanSpace ℝ (Fin 2)) (P_L P_R : ι → Fin 4 → ℝ) : ℝ :=
  ∑ i : ι, viaEnergyRHS (fun r ↦ m.edgeLength (i, r))
    (fun r ↦ m.outwardNormal (i, r)) (fun r ↦ v_tilde (m.cellVert i r)) (P_L i) (P_R i)

theorem globalEnergyRHS_def {ι V : Type*} [Fintype ι] (m : ClosedQuadMesh ι V)
    (v_tilde : V → EuclideanSpace ℝ (Fin 2)) (P_L P_R : ι → Fin 4 → ℝ) :
    globalEnergyRHS m v_tilde P_L P_R = ∑ i : ι, viaEnergyRHS (fun r ↦ m.edgeLength (i, r))
      (fun r ↦ m.outwardNormal (i, r)) (fun r ↦ v_tilde (m.cellVert i r)) (P_L i) (P_R i) := by rfl

/-- Exact regrouping of `globalMomRHS` into a sum of `vertexForceResidual` over all mesh
vertices `x : V` without assuming balance (Theorem 1, eq. 1453). -/
theorem globalMomRHS_regroup {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {m : ClosedQuadMesh ι V} (hm : IsClosedQuadMesh m) (P_L P_R : ι → Fin 4 → ℝ) :
    globalMomRHS m P_L P_R = -(1 / 2 : ℝ) • ∑ x : V, vertexForceResidual m P_L P_R x := by
  ext k
  have hfiber : ∑ x : V, (vertexForceResidual m P_L P_R x) k = ∑ e : ι × Fin 4, (m.edgeLength e *
      (P_L e.1 e.2 - P_R (m.edgePartner e).1 (m.edgePartner e).2)) * m.outwardNormal e k := by
    simp_rw [vertexForceResidual_def, sum_e2_apply]; simp only [PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_fiberwise Finset.univ (fun e ↦ m.cellVert e.1 e.2)
      (fun e ↦ (m.edgeLength e *
        (P_L e.1 e.2 - P_R (m.edgePartner e).1 (m.edgePartner e).2)) * m.outwardNormal e k)
  have hcancel := sum_edge_partner_mom_cancel hm P_R k
  rw [globalMomRHS_def, PiLp.smul_apply, smul_eq_mul, sum_e2_apply, sum_e2_apply, hfiber]
  have hvia : (∑ a : ι, (viaMomRHS (fun r ↦ m.edgeLength (a, r))
        (fun r ↦ m.outwardNormal (a, r)) (P_L a) (P_R a)) k) = -(1 / 2 : ℝ) *
      ∑ e : ι × Fin 4, m.edgeLength e * (P_L e.1 e.2 + P_R e.1 e.2) * m.outwardNormal e k := by
    have hcell : ∀ a : ι, (viaMomRHS (fun r ↦ m.edgeLength (a, r))
          (fun r ↦ m.outwardNormal (a, r)) (P_L a) (P_R a)) k = -(1 / 2 : ℝ) *
        ∑ r : Fin 4, m.edgeLength (a, r) * (P_L a r + P_R a r) * m.outwardNormal (a, r) k :=
      fun a ↦ by rw [viaMomRHS_def, PiLp.smul_apply, smul_eq_mul, sum_e2_apply]; congr 1
    simp_rw [hcell, ← Finset.mul_sum, ← Fintype.sum_prod_type']
  have hsum : ∑ e : ι × Fin 4, m.edgeLength e * (P_L e.1 e.2 + P_R e.1 e.2) *
      m.outwardNormal e k = (∑ e : ι × Fin 4, m.edgeLength e *
        (P_L e.1 e.2 - P_R (m.edgePartner e).1 (m.edgePartner e).2) * m.outwardNormal e k) +
      ∑ e : ι × Fin 4, (m.edgeLength e * P_R e.1 e.2 * m.outwardNormal e k +
        m.edgeLength e * P_R (m.edgePartner e).1 (m.edgePartner e).2 * m.outwardNormal e k) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hvia]; linarith

/-- Exact regrouping of `globalEnergyRHS` into a vertex-weighted dot product against
`vertexForceResidual` without assuming balance (Theorem 1, eq. 1459). -/
theorem globalEnergyRHS_regroup {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {m : ClosedQuadMesh ι V} (hm : IsClosedQuadMesh m)
    (v_tilde : V → EuclideanSpace ℝ (Fin 2)) (P_L P_R : ι → Fin 4 → ℝ) :
    globalEnergyRHS m v_tilde P_L P_R =
      -(1 / 2 : ℝ) * ∑ x : V, inner ℝ (v_tilde x) (vertexForceResidual m P_L P_R x) := by
  have hfiber : ∑ x : V, inner ℝ (v_tilde x) (vertexForceResidual m P_L P_R x) =
      ∑ e : ι × Fin 4,
        m.edgeLength e * (P_L e.1 e.2 - P_R (m.edgePartner e).1 (m.edgePartner e).2) *
          inner ℝ (v_tilde (m.cellVert e.1 e.2)) (m.outwardNormal e) := by
    have hinner : ∀ x : V, inner ℝ (v_tilde x) (vertexForceResidual m P_L P_R x) =
        ∑ e ∈ Finset.univ.filter (fun e : ι × Fin 4 ↦ m.cellVert e.1 e.2 = x),
          m.edgeLength e * (P_L e.1 e.2 - P_R (m.edgePartner e).1 (m.edgePartner e).2) *
            inner ℝ (v_tilde (m.cellVert e.1 e.2)) (m.outwardNormal e) := fun x ↦ by
      rw [vertexForceResidual_def, inner_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [real_inner_smul_right, (Finset.mem_filter.mp he).2]
    simp_rw [hinner]
    exact Finset.sum_fiberwise Finset.univ (fun e ↦ m.cellVert e.1 e.2)
      (fun e ↦ m.edgeLength e * (P_L e.1 e.2 - P_R (m.edgePartner e).1 (m.edgePartner e).2) *
        inner ℝ (v_tilde (m.cellVert e.1 e.2)) (m.outwardNormal e))
  have hcancel := sum_edge_partner_energy_cancel hm P_R v_tilde
  rw [globalEnergyRHS_def, hfiber]
  simp only [viaEnergyRHS_def, ← Finset.mul_sum, ← Fintype.sum_prod_type']
  have hsplit : ∑ e : ι × Fin 4, m.edgeLength e * inner ℝ (P_L e.1 e.2 • v_tilde
      (m.cellVert e.1 e.2) + P_R e.1 e.2 • v_tilde (m.cellVert e.1 (e.2 + 1)))
      (m.outwardNormal e) =
      (∑ e : ι × Fin 4, m.edgeLength e * (P_L e.1 e.2 - P_R (m.edgePartner e).1
        (m.edgePartner e).2) * inner ℝ (v_tilde (m.cellVert e.1 e.2)) (m.outwardNormal e)) +
      ∑ e : ι × Fin 4, (m.edgeLength e * P_R e.1 e.2 * inner ℝ (v_tilde (m.cellVert e.1
        (e.2 + 1))) (m.outwardNormal e) + m.edgeLength e * P_R (m.edgePartner e).1
        (m.edgePartner e).2 * inner ℝ (v_tilde (m.cellVert e.1 e.2)) (m.outwardNormal e)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  linarith

/-- **Theorem 1 (Global Momentum Conservation, eq. 1453)**: when vertex balance holds,
`globalMomRHS = 0`. -/
theorem globalMomRHS_eq_zero {ι V : Type*} [Fintype ι] [Finite V] [DecidableEq V]
    {m : ClosedQuadMesh ι V} (hm : IsClosedQuadMesh m) (P_L P_R : ι → Fin 4 → ℝ)
    (hbal : ∀ x : V, vertexForceResidual m P_L P_R x = 0) : globalMomRHS m P_L P_R = 0 := by
  let _ := Fintype.ofFinite V
  rw [globalMomRHS_regroup hm P_L P_R, Finset.sum_eq_zero (fun x _ ↦ hbal x), smul_zero]

/-- **Theorem 1 (Global Energy Conservation, eq. 1459)**: when vertex balance holds,
`globalEnergyRHS = 0`. -/
theorem globalEnergyRHS_eq_zero {ι V : Type*} [Fintype ι] [Finite V] [DecidableEq V]
    {m : ClosedQuadMesh ι V} (hm : IsClosedQuadMesh m) (v_tilde : V → EuclideanSpace ℝ (Fin 2))
    (P_L P_R : ι → Fin 4 → ℝ) (hbal : ∀ x : V, vertexForceResidual m P_L P_R x = 0) :
    globalEnergyRHS m v_tilde P_L P_R = 0 := by
  let _ := Fintype.ofFinite V
  rw [globalEnergyRHS_regroup hm v_tilde P_L P_R,
    Finset.sum_eq_zero (fun x _ ↦ by rw [hbal x, inner_zero_right]), mul_zero]

/-- Non-degenerate $2 \times 2$ periodic rectangular mesh with `Fin 4` cells and `Fin 4`
vertices. -/
def periodicTwoByTwoMesh : ClosedQuadMesh (Fin 4) (Fin 4) where
  cellVert i r := ![![0, 1, 3, 2], ![1, 0, 2, 3], ![2, 3, 1, 0], ![3, 2, 0, 1]] i r
  edgePartner p :=
    ![![(2, 2), (1, 3), (2, 0), (1, 1)], ![(3, 2), (0, 3), (3, 0), (0, 1)],
      ![(0, 2), (3, 3), (0, 0), (3, 1)], ![(1, 2), (2, 3), (1, 0), (2, 1)]] p.1 p.2
  edgeLength p := ![2, 1, 2, 1] p.2
  outwardNormal p := ![WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, 0]] p.2

/-- Verification that `periodicTwoByTwoMesh` satisfies `IsClosedQuadMesh`. -/
theorem isClosedQuadMesh_periodicTwoByTwoMesh : IsClosedQuadMesh periodicTwoByTwoMesh := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rcases z with ⟨i, r⟩; fin_cases i <;> fin_cases r <;> rfl
  · rcases z with ⟨i, r⟩; fin_cases i <;> fin_cases r <;> exact ⟨rfl, rfl⟩
  · rcases z with ⟨i, r⟩; fin_cases i <;> fin_cases r <;> rfl
  · rcases z with ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      (ext j; fin_cases j <;> simp [periodicTwoByTwoMesh])

/-- Global momentum and energy conservation on `periodicTwoByTwoMesh` with non-constant cell
pressures `![1, 2, 3, 4]` and vertex velocities solved by `ansVel`. -/
theorem periodicTwoByTwoMesh_ans_conservation :
    (fun (m : ClosedQuadMesh (Fin 4) (Fin 4)) (P_cell α_cell : Fin 4 → ℝ)
        (v_cell : Fin 4 → EuclideanSpace ℝ (Fin 2))
        (edgeSet : Fin 4 → Finset (Fin 4 × Fin 4)) ↦
      (fun (v_tilde : Fin 4 → EuclideanSpace ℝ (Fin 2)) ↦
        (fun (P_L P_R : Fin 4 → Fin 4 → ℝ) ↦
          P_cell 0 ≠ P_cell 1 ∧ globalMomRHS m P_L P_R = 0 ∧
          globalEnergyRHS m v_tilde P_L P_R = 0)
        (fun i r ↦ ansHalfPressureLeft (P_cell i) (P_cell i) (α_cell i) (α_cell i)
          (v_cell i) (v_cell i) (v_cell i) (v_tilde (m.cellVert i r))
          (m.outwardNormal (i, r)))
        (fun i r ↦ ansHalfPressureRight (P_cell i) (P_cell i) (α_cell i) (α_cell i)
          (v_cell i) (v_cell i) (v_cell i) (v_tilde (m.cellVert i (r + 1)))
          (m.outwardNormal (i, r))))
      (fun x ↦ ansVel (edgeSet x) (fun e ↦ m.edgeLength e) (fun e ↦ m.outwardNormal e)
        (fun e ↦ P_cell e.1) (fun e ↦ P_cell e.1)
        (fun e ↦ P_cell (m.edgePartner e).1) (fun e ↦ P_cell (m.edgePartner e).1)
        (fun e ↦ α_cell e.1) (fun e ↦ α_cell e.1)
        (fun e ↦ α_cell (m.edgePartner e).1) (fun e ↦ α_cell (m.edgePartner e).1)
        (fun e ↦ v_cell e.1) (fun e ↦ v_cell e.1) (fun e ↦ v_cell e.1)
        (fun e ↦ v_cell (m.edgePartner e).1) (fun e ↦ v_cell (m.edgePartner e).1)
        (fun e ↦ v_cell (m.edgePartner e).1)))
    periodicTwoByTwoMesh ![1, 2, 3, 4] ![1, 1.5, 2, 2.5]
    ![WithLp.toLp 2 ![0.1, 0.2], WithLp.toLp 2 ![-0.2, 0.3],
      WithLp.toLp 2 ![0.3, -0.1], WithLp.toLp 2 ![-0.1, -0.2]]
    (fun x ↦ Finset.univ.filter (fun e : Fin 4 × Fin 4 ↦
      periodicTwoByTwoMesh.cellVert e.1 e.2 = x)) := by
  dsimp only
  let m := periodicTwoByTwoMesh
  let P_cell : Fin 4 → ℝ := ![1, 2, 3, 4]; let α_cell : Fin 4 → ℝ := ![1, 1.5, 2, 2.5]
  let v_cell : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0.1, 0.2],
    WithLp.toLp 2 ![-0.2, 0.3], WithLp.toLp 2 ![0.3, -0.1], WithLp.toLp 2 ![-0.1, -0.2]]
  let edgeSet (x : Fin 4) : Finset (Fin 4 × Fin 4) :=
    Finset.univ.filter (fun e : Fin 4 × Fin 4 ↦ m.cellVert e.1 e.2 = x)
  let v_tilde (x : Fin 4) : EuclideanSpace ℝ (Fin 2) := ansVel (edgeSet x)
    (fun e ↦ m.edgeLength e) (fun e ↦ m.outwardNormal e) (fun e ↦ P_cell e.1)
    (fun e ↦ P_cell e.1) (fun e ↦ P_cell (m.edgePartner e).1)
    (fun e ↦ P_cell (m.edgePartner e).1) (fun e ↦ α_cell e.1) (fun e ↦ α_cell e.1)
    (fun e ↦ α_cell (m.edgePartner e).1) (fun e ↦ α_cell (m.edgePartner e).1)
    (fun e ↦ v_cell e.1) (fun e ↦ v_cell e.1) (fun e ↦ v_cell e.1)
    (fun e ↦ v_cell (m.edgePartner e).1) (fun e ↦ v_cell (m.edgePartner e).1)
    (fun e ↦ v_cell (m.edgePartner e).1)
  let P_L (i r : Fin 4) : ℝ := ansHalfPressureLeft (P_cell i) (P_cell i) (α_cell i)
    (α_cell i) (v_cell i) (v_cell i) (v_cell i) (v_tilde (m.cellVert i r))
    (m.outwardNormal (i, r))
  let P_R (i r : Fin 4) : ℝ := ansHalfPressureRight (P_cell i) (P_cell i) (α_cell i)
    (α_cell i) (v_cell i) (v_cell i) (v_cell i) (v_tilde (m.cellVert i (r + 1)))
    (m.outwardNormal (i, r))
  have hm := isClosedQuadMesh_periodicTwoByTwoMesh
  have hbal : ∀ x : Fin 4, vertexForceResidual m P_L P_R x = 0 := by
    intro x
    have hL : ∀ e ∈ edgeSet x, 0 < m.edgeLength e := fun ⟨_, r⟩ _ ↦ by
      fin_cases r <;> simp [m, periodicTwoByTwoMesh]
    have hα : ∀ i : Fin 4, 0 < α_cell i := fun i ↦ by fin_cases i <;> simp [α_cell] <;> norm_num
    have hnc : ∃ e₁ ∈ edgeSet x, ∃ e₂ ∈ edgeSet x, m.outwardNormal e₁ 0 *
        m.outwardNormal e₂ 1 - m.outwardNormal e₁ 1 * m.outwardNormal e₂ 0 ≠ 0 := by
      fin_cases x
      · exact ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          (1, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          by simp [m, periodicTwoByTwoMesh]⟩
      · exact ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          (1, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          by simp [m, periodicTwoByTwoMesh]⟩
      · exact ⟨(0, 3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          (2, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          by simp [m, periodicTwoByTwoMesh]⟩
      · exact ⟨(0, 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          (1, 3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          by simp [m, periodicTwoByTwoMesh]⟩
    have hbal_ans := (ansBalance_iff_ansVel hL (fun e _ ↦ hα e.1) (fun e _ ↦ hα e.1)
      (fun e _ ↦ hα (m.edgePartner e).1) (fun e _ ↦ hα (m.edgePartner e).1) hnc
      _ _ _ _ _ _ (v_tilde x)).mpr rfl
    rw [← hbal_ans, vertexForceResidual_def, ansBalance_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hvx : m.cellVert e.1 e.2 = x := (Finset.mem_filter.mp he).2
    have hpx : m.cellVert (m.edgePartner e).1 ((m.edgePartner e).2 + 1) = x :=
      (hm.2.1 e).1.trans hvx
    have hpn : m.outwardNormal (m.edgePartner e) = -m.outwardNormal e := hm.2.2.2 e
    dsimp only [P_L, P_R]
    change (m.edgeLength e * (ansHalfPressureLeft _ _ _ _ _ _ _ (v_tilde (m.cellVert e.1 e.2))
        (m.outwardNormal e) - ansHalfPressureRight _ _ _ _ _ _ _
        (v_tilde (m.cellVert (m.edgePartner e).1 ((m.edgePartner e).2 + 1)))
        (m.outwardNormal (m.edgePartner e)))) • m.outwardNormal e = _
    rw [hvx, hpx, hpn]
    simp only [ansHalfPressureLeft_def, ansHalfPressureRight_def, ansVelCorrection_def]
  exact ⟨by simp,
    globalMomRHS_eq_zero hm P_L P_R hbal, globalEnergyRHS_eq_zero hm v_tilde P_L P_R hbal⟩

end ClosedMeshConservation

end LagrangianMCV

end Papers.arxiv_2605_04660

end
