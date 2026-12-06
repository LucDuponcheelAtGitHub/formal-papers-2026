module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa, "On Robust Alpha-Damping
   Viscous Scheme", arXiv:2608.17664, https://arxiv.org/abs/2608.17664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17664.FiniteVolumeScheme

import Mathlib.Algebra.BigOperators.Fin

/-!
# Section 5 Flow Boundary States, Jump Metrics, and 2D Mixed-Element Mesh Witness

This module formalizes the Section 5 constructions and concrete two-dimensional mixed-element
witnesses for `arXiv:2608.17664` (*On Robust Alpha-Damping Viscous Scheme*), proved in Lean with
standard Lean axioms:

1. **Weak no-slip isothermal wall boundary condition**: `PrimitiveFlowState`, `flatPlateGamma`,
   `flatPlateWallTemp`, `flatPlateWallTempNondim`, `weakWallRightState`, zero average wall velocity
   (`weakWallRightState_avg_velocity_eq_zero`), positive wall density, and the 2D witness
   `flatPlateWallWitness`.
2. **FC vs. EM jump comparison metrics**: facewise difference `jumpDiffAtFace`, larger-jump face
   count `fcLargerCount`, larger-jump face fraction `fcLargerFraction ∈ [0, 1]`, and affine
   vanishing (`jumpDiffAtFace_affine_eq_zero`, `fcLargerCount_affine_eq_zero`).
3. **2D non-orthogonal mixed-element mesh and 2-cell linearization**: concrete triangle +
   parallelogram grid `mixed2DMesh` satisfying `isNonInverted`, `isProperlyOriented`,
   `isCellClosed`, `faceCentroid 0 ≠ edgeMidpoint 0`, and non-orthogonality, together with
   explicit quadratic jump comparison, alpha-damping gradient evaluation, and unique solvability
   of `twoCellDiffusionLinearization`.

## Main declarations

* `Papers.arxiv_2608_17664.PrimitiveFlowState`, `Papers.arxiv_2608_17664.flatPlateGamma`,
  `Papers.arxiv_2608_17664.flatPlateWallTemp`, `Papers.arxiv_2608_17664.flatPlateWallTempNondim`,
  `Papers.arxiv_2608_17664.weakWallRightState`,
  `weakWallRightState_avg_velocity_eq_zero`, `weakWallRightState_density_pos`,
  `Papers.arxiv_2608_17664.flatPlateWallWitness`, `flatPlateWallWitness_properties`.
* `Papers.arxiv_2608_17664.jumpDiffAtFace`, `Papers.arxiv_2608_17664.fcLargerCount`,
  `Papers.arxiv_2608_17664.fcLargerFraction`, `fcLargerFraction_mem_Icc`,
  `jumpDiffAtFace_affine_eq_zero`, `fcLargerCount_affine_eq_zero`.
* `Papers.arxiv_2608_17664.mixed2DMesh`, `nonempty_cellCenteredGrid_two`,
  `mixed2DMesh_isNonInverted`, `mixed2DMesh_isProperlyOriented`,
  `mixed2DMesh_faceCentroid_ne_edgeMidpoint`, `mixed2DMesh_not_orthogonal`,
  `mixed2DMesh_isCellClosed`, `mixed2DMesh_fvmCellResidual_constFlux_eq_zero`,
  `mixed2DMesh_quadratic_jump_comparison`, `mixed2DMesh_alphaDamping_eval`,
  `Papers.arxiv_2608_17664.twoCellDiffusionLinearization`,
  `twoCellDiffusionLinearization_exists_unique`.

## Source correspondence

`main.tex` (`arXiv:2608.17664`, Sections 2 and 5):
* Weak no-slip isothermal wall boundary condition (`γ = 1.4`, `T_wall = 300 [K]`, nondimensional
  `T_wall = 1` at `main.tex:673`), FC vs. EM jump magnitude comparison metrics (`main.tex:677`),
  and concrete non-orthogonal mixed-element 2D mesh witness.

## Formalization Notes

In `main.tex:673`, the weak isothermal wall formula `γ p_L / T_wall` is stated in nondimensional
units while quoting the dimensional reference temperature `T_wall = 300 [K]`. We keep
`flatPlateWallTemp := 300` for the literal Kelvin parameter and introduce
`flatPlateWallTempNondim := 1` (normalized by `300 [K]`) to pair consistently with the
nondimensional interior state `flatPlateWallWitness` (`p_L = 1 / γ`) in
`flatPlateWallWitness_properties`.
-/

public section

noncomputable section

open InnerProductSpace

open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_17664

/-! ### 1. Weak No-Slip Isothermal Wall Boundary Condition -/

/-- Primitive compressible flow state `(ρ, v, p)` in `d` spatial dimensions. -/
@[ext]
structure PrimitiveFlowState (d : ℕ) where
  /-- Fluid mass density `ρ`. -/
  density : ℝ
  /-- Fluid velocity vector `v`. -/
  velocity : EuclideanSpace ℝ (Fin d)
  /-- Thermodynamic pressure `p`. -/
  pressure : ℝ

/-- Default ratio of specific heats `γ = 1.4` (`7 / 5`) used in the flat-plate test case. -/
def flatPlateGamma : ℝ := 7 / 5

/-- Unfolding lemma for `flatPlateGamma`. -/
theorem flatPlateGamma_def : flatPlateGamma = 7 / 5 := by rfl

/-- Default isothermal wall temperature `T_wall = 300` (in Kelvin) for the flat-plate case. -/
def flatPlateWallTemp : ℝ := 300

/-- Unfolding lemma for `flatPlateWallTemp`. -/
theorem flatPlateWallTemp_def : flatPlateWallTemp = 300 := by rfl

/-- Nondimensional isothermal wall temperature `T_wall = 1` (normalized by reference temperature
`300 [K]`) matching the nondimensional freestream equation of state `ρ_R = γ p_L / T_wall`. -/
def flatPlateWallTempNondim : ℝ := 1

/-- Unfolding lemma for `flatPlateWallTempNondim`. -/
theorem flatPlateWallTempNondim_def : flatPlateWallTempNondim = 1 := by rfl

/-- Weak no-slip isothermal wall boundary right state `w_R`: negated velocity, copied pressure,
and wall density `γ * p_L / T_wall`. -/
def weakWallRightState {d : ℕ} (γ T_wall : ℝ) (w_L : PrimitiveFlowState d) :
    PrimitiveFlowState d where
  density := γ * w_L.pressure / T_wall
  velocity := -w_L.velocity
  pressure := w_L.pressure

/-- Unfolding definition for `weakWallRightState`. -/
theorem weakWallRightState_def {d : ℕ} (γ T_wall : ℝ) (w_L : PrimitiveFlowState d) :
    weakWallRightState γ T_wall w_L = ⟨γ * w_L.pressure / T_wall, -w_L.velocity, w_L.pressure⟩ :=
  by rfl

/-- Density projection for `weakWallRightState`. -/
@[simp, grind =]
theorem weakWallRightState_density {d : ℕ} (γ T_wall : ℝ) (w_L : PrimitiveFlowState d) :
    (weakWallRightState γ T_wall w_L).density = γ * w_L.pressure / T_wall := by rfl

/-- Velocity projection for `weakWallRightState`. -/
@[simp, grind =]
theorem weakWallRightState_velocity {d : ℕ} (γ T_wall : ℝ) (w_L : PrimitiveFlowState d) :
    (weakWallRightState γ T_wall w_L).velocity = -w_L.velocity := by rfl

/-- Pressure projection for `weakWallRightState`. -/
@[simp, grind =]
theorem weakWallRightState_pressure {d : ℕ} (γ T_wall : ℝ) (w_L : PrimitiveFlowState d) :
    (weakWallRightState γ T_wall w_L).pressure = w_L.pressure := by rfl

/-- Weak no-slip enforcement: the average of interior and ghost wall velocities is zero. -/
theorem weakWallRightState_avg_velocity_eq_zero {d : ℕ} (γ T_wall : ℝ)
    (w_L : PrimitiveFlowState d) :
    (1 / 2 : ℝ) • (w_L.velocity + (weakWallRightState γ T_wall w_L).velocity) = 0 := by
  rw [weakWallRightState_velocity, add_neg_cancel, smul_zero]

/-- Wall ghost density is strictly positive whenever `γ`, `T_wall`, and `p_L` are positive. -/
theorem weakWallRightState_density_pos {d : ℕ} {γ T_wall : ℝ}
    (hγ : 0 < γ) (hTw : 0 < T_wall) {w_L : PrimitiveFlowState d} (hp : 0 < w_L.pressure) :
    0 < (weakWallRightState γ T_wall w_L).density :=
  div_pos (mul_pos hγ hp) hTw

/-- Non-degenerate 2D nondimensional interior state witness (`ρ_∞ = 1`, `M_∞ = 0.15`,
`p_∞ = 1 / γ`) for the flat-plate weak no-slip wall condition. -/
def flatPlateWallWitness : PrimitiveFlowState 2 where
  density := 1
  velocity := !₂[3 / 20, 1 / 100]
  pressure := 1 / (7 / 5 : ℝ)

/-- Unfolding lemma for `flatPlateWallWitness`. -/
theorem flatPlateWallWitness_def :
    flatPlateWallWitness = ⟨1, !₂[3 / 20, 1 / 100], 1 / (7 / 5 : ℝ)⟩ := by rfl

/-- Flat-plate weak wall state (using nondimensional `T_wall = 1` paired with nondimensional
`p_L = 1 / γ`) has ghost density `1 > 0` and zero average velocity. -/
theorem flatPlateWallWitness_properties :
    (weakWallRightState flatPlateGamma flatPlateWallTempNondim
        flatPlateWallWitness).density = 1 ∧
    0 < (weakWallRightState flatPlateGamma flatPlateWallTempNondim
        flatPlateWallWitness).density ∧
    (1 / 2 : ℝ) • (flatPlateWallWitness.velocity +
      (weakWallRightState flatPlateGamma flatPlateWallTempNondim
        flatPlateWallWitness).velocity) = 0 :=
  ⟨by rw [weakWallRightState_density, flatPlateGamma_def, flatPlateWallTempNondim_def,
      flatPlateWallWitness_def]; norm_num,
   weakWallRightState_density_pos (by rw [flatPlateGamma_def]; norm_num)
    (by rw [flatPlateWallTempNondim_def]; norm_num)
    (by rw [flatPlateWallWitness_def]; norm_num),
   weakWallRightState_avg_velocity_eq_zero _ _ _⟩

/-! ### 2. FC vs. EM Jump Comparison Metrics -/

/-- Difference `|Δu_FC| - |Δu_EM|` between FC and EM solution jump magnitudes at face `f`. -/
def jumpDiffAtFace {d : ℕ} (g : CellCenteredGrid d)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d)) (f : g.IntFace) : ℝ :=
  |faceCentroidJump (g.faceCentroid f) (g.cellCenter (g.leftCell f))
    (g.cellCenter (g.rightCell f)) (u (g.leftCell f)) (u (g.rightCell f))
    (gradU (g.leftCell f)) (gradU (g.rightCell f))| -
  |edgeMidpointJump (g.cellCenter (g.leftCell f)) (g.cellCenter (g.rightCell f))
    (u (g.leftCell f)) (u (g.rightCell f)) (gradU (g.leftCell f)) (gradU (g.rightCell f))|

/-- Unfolding definition for `jumpDiffAtFace`. -/
theorem jumpDiffAtFace_def {d : ℕ} (g : CellCenteredGrid d)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d)) (f : g.IntFace) :
    jumpDiffAtFace g u gradU f =
      |faceCentroidJump (g.faceCentroid f) (g.cellCenter (g.leftCell f))
        (g.cellCenter (g.rightCell f)) (u (g.leftCell f)) (u (g.rightCell f))
        (gradU (g.leftCell f)) (gradU (g.rightCell f))| -
      |edgeMidpointJump (g.cellCenter (g.leftCell f)) (g.cellCenter (g.rightCell f))
        (u (g.leftCell f)) (u (g.rightCell f)) (gradU (g.leftCell f)) (gradU (g.rightCell f))| :=
  by rfl

/-- Simp normal form for `jumpDiffAtFace`. -/
@[simp, grind =]
theorem jumpDiffAtFace_apply {d : ℕ} (g : CellCenteredGrid d)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d)) (f : g.IntFace) :
    jumpDiffAtFace g u gradU f =
      |faceCentroidJump (g.faceCentroid f) (g.cellCenter (g.leftCell f))
        (g.cellCenter (g.rightCell f)) (u (g.leftCell f)) (u (g.rightCell f))
        (gradU (g.leftCell f)) (gradU (g.rightCell f))| -
      |edgeMidpointJump (g.cellCenter (g.leftCell f)) (g.cellCenter (g.rightCell f))
        (u (g.leftCell f)) (u (g.rightCell f)) (gradU (g.leftCell f)) (gradU (g.rightCell f))| :=
  by rfl

/-- Count of interior faces where `|Δu_FC| > |Δu_EM|`. -/
def fcLargerCount {d : ℕ} (g : CellCenteredGrid d)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d)) : ℕ :=
  (@Finset.filter g.IntFace (fun f ↦ 0 < jumpDiffAtFace g u gradU f)
    (Classical.decPred _) (@Finset.univ g.IntFace g.intFaceFintype)).card

/-- Unfolding definition for `fcLargerCount`. -/
theorem fcLargerCount_def {d : ℕ} (g : CellCenteredGrid d)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d)) :
    fcLargerCount g u gradU =
      (@Finset.filter g.IntFace (fun f ↦ 0 < jumpDiffAtFace g u gradU f)
        (Classical.decPred _) (@Finset.univ g.IntFace g.intFaceFintype)).card := by rfl

/-- Fraction of interior faces where `|Δu_FC| > |Δu_EM|`. -/
def fcLargerFraction {d : ℕ} (g : CellCenteredGrid d)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (fcLargerCount g u gradU : ℝ) / (@Fintype.card g.IntFace g.intFaceFintype : ℝ)

/-- Unfolding definition for `fcLargerFraction`. -/
theorem fcLargerFraction_def {d : ℕ} (g : CellCenteredGrid d)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d)) :
    fcLargerFraction g u gradU =
      (fcLargerCount g u gradU : ℝ) / (@Fintype.card g.IntFace g.intFaceFintype : ℝ) := by rfl

/-- `fcLargerFraction` lies in `[0, 1]` whenever the grid has at least one interior face. -/
theorem fcLargerFraction_mem_Icc {d : ℕ} (g : CellCenteredGrid d)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d))
    (hcard : 0 < @Fintype.card g.IntFace g.intFaceFintype) :
    fcLargerFraction g u gradU ∈ Set.Icc (0 : ℝ) 1 := by
  let _ := g.intFaceFintype
  have hle : fcLargerCount g u gradU ≤ Fintype.card g.IntFace := by
    rw [fcLargerCount_def]
    exact Finset.card_le_univ _
  have hpos : (0 : ℝ) < (Fintype.card g.IntFace : ℝ) := by exact_mod_cast hcard
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
  rw [fcLargerFraction_def, div_le_one hpos]; exact_mod_cast hle

/-- On any affine scalar field with exact gradients, `jumpDiffAtFace = 0`. -/
theorem jumpDiffAtFace_affine_eq_zero {d : ℕ} (g : CellCenteredGrid d) (u₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (f : g.IntFace) :
    jumpDiffAtFace g (fun j ↦ u₀ + ⟪v, g.cellCenter j⟫) (fun _ ↦ v) f = 0 := by
  rw [jumpDiffAtFace_def, faceCentroidJump_def, edgeMidpointJump_def,
    solutionJumpAt_affine_eq_zero u₀ v (g.faceCentroid f) (g.cellCenter (g.leftCell f))
      (g.cellCenter (g.rightCell f)),
    solutionJumpAt_affine_eq_zero u₀ v
      (edgeMidpoint (g.cellCenter (g.leftCell f)) (g.cellCenter (g.rightCell f)))
      (g.cellCenter (g.leftCell f)) (g.cellCenter (g.rightCell f)),
    abs_zero, sub_self]

/-- On any affine scalar field with exact gradients, `fcLargerCount` and `fcLargerFraction`
are zero. -/
theorem fcLargerCount_affine_eq_zero {d : ℕ} (g : CellCenteredGrid d) (u₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fcLargerCount g (fun j ↦ u₀ + ⟪v, g.cellCenter j⟫) (fun _ ↦ v) = 0 ∧
      fcLargerFraction g (fun j ↦ u₀ + ⟪v, g.cellCenter j⟫) (fun _ ↦ v) = 0 := by
  let _ := g.intFaceFintype
  have hzero : fcLargerCount g (fun j ↦ u₀ + ⟪v, g.cellCenter j⟫) (fun _ ↦ v) = 0 := by
    rw [fcLargerCount_def]
    simp only [jumpDiffAtFace_affine_eq_zero, lt_self_iff_false, Finset.filter_false,
      Finset.card_empty]
  refine ⟨hzero, ?_⟩
  rw [fcLargerFraction_def, hzero, Nat.cast_zero, zero_div]

/-! ### 3. Concrete 2D Mixed-Element Mesh Witness and 2-Cell Linearization -/

/-- Concrete 2D mixed-element grid: triangle cell `(0,0)-(0,3)-(-3,0)` (centroid `(-1,1)`,
area `9/2`) and quadrilateral parallelogram cell `(0,0)-(3,3)-(3,6)-(0,3)` (centroid `(3/2,3)`,
area `9`) sharing the skewed interior face from `(0,0)` to `(0,3)`. -/
abbrev mixed2DMesh : CellCenteredGrid 2 where
  Cell := Fin 2
  IntFace := Fin 1
  BndFace := Fin 5
  cellFintype := inferInstance
  cellDecidableEq := inferInstance
  cellNonempty := ⟨0⟩
  intFaceFintype := inferInstance
  bndFaceFintype := inferInstance
  cellCenter j := if j = 0 then !₂[(-1 : ℝ), 1] else !₂[(3 / 2 : ℝ), 3]
  cellVolume j := if j = 0 then (9 / 2 : ℝ) else 9
  cellVolume_ne_zero j := by fin_cases j <;> norm_num
  intFace _ :=
    { leftCell := 0, rightCell := 1, leftCell_ne_rightCell := by decide
      scaledNormal := !₂[(3 : ℝ), 0]
      scaledNormal_ne_zero := (by intro h; have h0 := congrArg (· 0) h; norm_num at h0)
      faceCentroid := !₂[(0 : ℝ), 3 / 2] }
  bndFace b :=
    ![{ ownerCell := 0, scaledNormal := !₂[(-3 : ℝ), 3],
        scaledNormal_ne_zero := (by intro h; have h0 := congrArg (· 0) h; norm_num at h0),
        faceCentroid := !₂[(-3 / 2 : ℝ), 3 / 2] },
      { ownerCell := 0, scaledNormal := !₂[(0 : ℝ), -3],
        scaledNormal_ne_zero := (by intro h; have h1 := congrArg (· 1) h; norm_num at h1),
        faceCentroid := !₂[(-3 / 2 : ℝ), 0] },
      { ownerCell := 1, scaledNormal := !₂[(3 : ℝ), -3],
        scaledNormal_ne_zero := (by intro h; have h0 := congrArg (· 0) h; norm_num at h0),
        faceCentroid := !₂[(3 / 2 : ℝ), 3 / 2] },
      { ownerCell := 1, scaledNormal := !₂[(3 : ℝ), 0],
        scaledNormal_ne_zero := (by intro h; have h0 := congrArg (· 0) h; norm_num at h0),
        faceCentroid := !₂[(3 : ℝ), 9 / 2] },
      { ownerCell := 1, scaledNormal := !₂[(-3 : ℝ), 3],
        scaledNormal_ne_zero := (by intro h; have h0 := congrArg (· 0) h; norm_num at h0),
        faceCentroid := !₂[(3 / 2 : ℝ), 9 / 2] }] b

/-- The 2D cell-centered grid type `CellCenteredGrid 2` is non-vacuously inhabited. -/
theorem nonempty_cellCenteredGrid_two : Nonempty (CellCenteredGrid 2) := ⟨mixed2DMesh⟩

/-- The concrete 2D mixed-element mesh has strictly positive cell volumes on both cells. -/
theorem mixed2DMesh_isNonInverted : mixed2DMesh.isNonInverted := by
  rw [CellCenteredGrid.isNonInverted_iff]
  intro j; fin_cases j <;> norm_num

private lemma mixed2DMesh_unitNormal_eq : mixed2DMesh.intUnitNormal 0 = !₂[(1 : ℝ), 0] := by
  have hnorm : ‖mixed2DMesh.scaledNormal 0‖ = 3 := by
    have hsq : ‖mixed2DMesh.scaledNormal 0‖ ^ 2 = (3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, CellCenteredGrid.scaledNormal_def]
      norm_num
    have hnonneg : 0 ≤ ‖mixed2DMesh.scaledNormal 0‖ := norm_nonneg _
    nlinarith
  rw [CellCenteredGrid.intUnitNormal_def, MeshFace.unitNormal_def, unitNormal_def,
    ← CellCenteredGrid.scaledNormal_def, hnorm]
  ext i; fin_cases i <;> norm_num [CellCenteredGrid.scaledNormal_def]

/-- The concrete 2D mixed-element mesh is properly oriented (`0 < ⟪x_k - x_j, n̂⟫ = 5 / 2`). -/
theorem mixed2DMesh_isProperlyOriented :
    mixed2DMesh.isProperlyOriented ∧
      ⟪mixed2DMesh.cellCenter (mixed2DMesh.rightCell 0) -
        mixed2DMesh.cellCenter (mixed2DMesh.leftCell 0),
        mixed2DMesh.intUnitNormal 0⟫ = (5 / 2 : ℝ) := by
  have hdot :
      ⟪mixed2DMesh.cellCenter (mixed2DMesh.rightCell 0) -
        mixed2DMesh.cellCenter (mixed2DMesh.leftCell 0),
        mixed2DMesh.intUnitNormal 0⟫ = (5 / 2 : ℝ) := by
    rw [mixed2DMesh_unitNormal_eq, PiLp.inner_apply, Fin.sum_univ_two,
      CellCenteredGrid.leftCell_def, CellCenteredGrid.rightCell_def]
    norm_num
  refine ⟨?_, hdot⟩
  rw [CellCenteredGrid.isProperlyOriented_iff]
  intro f
  have hf : f = 0 := Subsingleton.elim f 0
  subst hf; rw [hdot]; norm_num

/-- On `mixed2DMesh`, the face centroid `(0, 3/2)` differs from the edge midpoint `(1/4, 2)`. -/
theorem mixed2DMesh_faceCentroid_ne_edgeMidpoint :
    mixed2DMesh.faceCentroid 0 ≠ mixed2DMesh.edgeMidpoint 0 := by
  intro heq
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
  rw [CellCenteredGrid.faceCentroid_def, CellCenteredGrid.edgeMidpoint_def,
    CellCenteredGrid.leftCell_def, CellCenteredGrid.rightCell_def] at h0
  norm_num at h0

/-- On `mixed2DMesh`, the cell-center vector `x_1 - x_0 = (5/2, 2)` is not parallel to `n̂`. -/
theorem mixed2DMesh_not_orthogonal :
    ¬ ∃ c : ℝ,
      mixed2DMesh.cellCenter (mixed2DMesh.rightCell 0) -
        mixed2DMesh.cellCenter (mixed2DMesh.leftCell 0) =
      c • mixed2DMesh.intUnitNormal 0 := by
  rintro ⟨c, hc⟩
  rw [mixed2DMesh_unitNormal_eq, CellCenteredGrid.leftCell_def, CellCenteredGrid.rightCell_def]
    at hc
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
  norm_num at h1

/-- Both cells of `mixed2DMesh` satisfy exact discrete normal-sum closure (`isCellClosed`). -/
theorem mixed2DMesh_isCellClosed : ∀ j : mixed2DMesh.Cell, mixed2DMesh.isCellClosed j := by
  intro j
  fin_cases j <;>
  · rw [CellCenteredGrid.isCellClosed_iff]
    ext i
    fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.sub_apply, Fin.sum_univ_one, Fin.sum_univ_five,
        CellCenteredGrid.leftCell_def, CellCenteredGrid.rightCell_def,
        CellCenteredGrid.scaledNormal_def, CellCenteredGrid.bndOwner_def,
        CellCenteredGrid.bndScaledNormal_def, Matrix.cons_val_zero]
      norm_num

/-- Free-stream preservation holds identically on both cells of `mixed2DMesh`. -/
theorem mixed2DMesh_fvmCellResidual_constFlux_eq_zero {m : ℕ}
    (q : Fin m → EuclideanSpace ℝ (Fin 2)) (j : mixed2DMesh.Cell) :
    fvmCellResidual mixed2DMesh
      (fun f c ↦ ⟪q c, mixed2DMesh.intUnitNormal f⟫) 0
      (fun b c ↦ ⟪q c, mixed2DMesh.bndUnitNormal b⟫) j = 0 :=
  fvmCellResidual_constFlux_eq_zero_of_closed mixed2DMesh j (mixed2DMesh_isCellClosed j) q

/-- On `mixed2DMesh` with `u(x) = ‖x‖^2` and `g(x) = 2 • x`, the edge-midpoint jump vanishes,
the face-centroid jump is `-13/4`, and `fcLargerCount = 1`, `fcLargerFraction = 1`. -/
theorem mixed2DMesh_quadratic_jump_comparison :
    let u : mixed2DMesh.Cell → ℝ := fun j ↦ ‖mixed2DMesh.cellCenter j‖ ^ 2
    let gradU : mixed2DMesh.Cell → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (2 : ℝ) • mixed2DMesh.cellCenter j
    edgeMidpointJump (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
      (u 0) (u 1) (gradU 0) (gradU 1) = 0 ∧
    faceCentroidJump (mixed2DMesh.faceCentroid 0) (mixed2DMesh.cellCenter 0)
      (mixed2DMesh.cellCenter 1) (u 0) (u 1) (gradU 0) (gradU 1) = -(13 / 4 : ℝ) ∧
    jumpDiffAtFace mixed2DMesh u gradU 0 = (13 / 4 : ℝ) ∧
    fcLargerCount mixed2DMesh u gradU = 1 ∧
    fcLargerFraction mixed2DMesh u gradU = 1 := by
  dsimp only
  have hu0 : ‖mixed2DMesh.cellCenter 0‖ ^ 2 = (2 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hu1 : ‖mixed2DMesh.cellCenter 1‖ ^ 2 = (45 / 4 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hem : edgeMidpointJump (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
      (‖mixed2DMesh.cellCenter 0‖ ^ 2) (‖mixed2DMesh.cellCenter 1‖ ^ 2)
      ((2 : ℝ) • mixed2DMesh.cellCenter 0) ((2 : ℝ) • mixed2DMesh.cellCenter 1) = 0 := by
    simpa using edgeMidpointJump_quadratic_normSq_eq_zero 0 1 0
      (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
  have hfc : faceCentroidJump (mixed2DMesh.faceCentroid 0) (mixed2DMesh.cellCenter 0)
      (mixed2DMesh.cellCenter 1) (‖mixed2DMesh.cellCenter 0‖ ^ 2)
      (‖mixed2DMesh.cellCenter 1‖ ^ 2) ((2 : ℝ) • mixed2DMesh.cellCenter 0)
      ((2 : ℝ) • mixed2DMesh.cellCenter 1) = -(13 / 4 : ℝ) := by
    rw [faceCentroidJump_def, solutionJumpAt_apply, hu0, hu1, PiLp.inner_apply,
      PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, CellCenteredGrid.faceCentroid_def]
    norm_num
  have hdiff : jumpDiffAtFace mixed2DMesh (fun j ↦ ‖mixed2DMesh.cellCenter j‖ ^ 2)
      (fun j ↦ (2 : ℝ) • mixed2DMesh.cellCenter j) 0 = (13 / 4 : ℝ) := by
    rw [jumpDiffAtFace_def, CellCenteredGrid.leftCell_def, CellCenteredGrid.rightCell_def,
      hfc, hem]
    norm_num
  have hcnt : fcLargerCount mixed2DMesh (fun j ↦ ‖mixed2DMesh.cellCenter j‖ ^ 2)
      (fun j ↦ (2 : ℝ) • mixed2DMesh.cellCenter j) = 1 := by
    rw [fcLargerCount_def]
    have hfilt : @Finset.filter mixed2DMesh.IntFace (fun f ↦ 0 < jumpDiffAtFace mixed2DMesh
        (fun j ↦ ‖mixed2DMesh.cellCenter j‖ ^ 2)
        (fun j ↦ (2 : ℝ) • mixed2DMesh.cellCenter j) f)
        (Classical.decPred _) (@Finset.univ _ mixed2DMesh.intFaceFintype) =
        ({0} : Finset (Fin 1)) := by
      ext f
      have hf : f = 0 := Subsingleton.elim f 0
      subst hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      rw [hdiff]; norm_num
    rw [hfilt]; rfl
  refine ⟨hem, hfc, hdiff, hcnt, ?_⟩
  rw [fcLargerFraction_def, hcnt]; norm_num

/-- Explicit evaluation of `alphaDampingFaceGrad` on `mixed2DMesh`: exact gradient `v` on any
linear field `u₀ + ⟪v, x⟫`, exact gradient `!₂[1/2, 4]` at the edge midpoint for `‖x‖^2`, and
`!₂[-37/30, 4]` at the face centroid when `α = 4/3`. -/
theorem mixed2DMesh_alphaDamping_eval (α u₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    alphaDampingFaceGrad α (mixed2DMesh.cellCenter 0) (mixed2DMesh.cellCenter 1)
      (mixed2DMesh.intUnitNormal 0) (u₀ + ⟪v, mixed2DMesh.cellCenter 0⟫)
      (u₀ + ⟪v, mixed2DMesh.cellCenter 1⟫) v v (mixed2DMesh.faceCentroid 0) = v ∧
    alphaDampingFaceGrad defaultDampingCoeff (mixed2DMesh.cellCenter 0)
      (mixed2DMesh.cellCenter 1) (mixed2DMesh.intUnitNormal 0)
      (‖mixed2DMesh.cellCenter 0‖ ^ 2) (‖mixed2DMesh.cellCenter 1‖ ^ 2)
      ((2 : ℝ) • mixed2DMesh.cellCenter 0) ((2 : ℝ) • mixed2DMesh.cellCenter 1)
      (mixed2DMesh.edgeMidpoint 0) = !₂[(1 / 2 : ℝ), 4] ∧
    alphaDampingFaceGrad defaultDampingCoeff (mixed2DMesh.cellCenter 0)
      (mixed2DMesh.cellCenter 1) (mixed2DMesh.intUnitNormal 0)
      (‖mixed2DMesh.cellCenter 0‖ ^ 2) (‖mixed2DMesh.cellCenter 1‖ ^ 2)
      ((2 : ℝ) • mixed2DMesh.cellCenter 0) ((2 : ℝ) • mixed2DMesh.cellCenter 1)
      (mixed2DMesh.faceCentroid 0) = !₂[-(37 / 30 : ℝ), 4] := by
  have hlin := alphaDampingFaceGrad_affine_eq α u₀ (mixed2DMesh.cellCenter 0)
    (mixed2DMesh.cellCenter 1) (mixed2DMesh.intUnitNormal 0) v (mixed2DMesh.faceCentroid 0)
  have hquad := mixed2DMesh_quadratic_jump_comparison
  have hdot := mixed2DMesh_isProperlyOriented.2
  rw [CellCenteredGrid.leftCell_def, CellCenteredGrid.rightCell_def] at hdot
  have havg : (1 / 2 : ℝ) • ((2 : ℝ) • mixed2DMesh.cellCenter 0 +
      (2 : ℝ) • mixed2DMesh.cellCenter 1) = !₂[(1 / 2 : ℝ), 4] := by
    ext i; fin_cases i <;> norm_num
  have hem_jump : solutionJumpAt (mixed2DMesh.edgeMidpoint 0) (mixed2DMesh.cellCenter 0)
      (mixed2DMesh.cellCenter 1) (‖mixed2DMesh.cellCenter 0‖ ^ 2)
      (‖mixed2DMesh.cellCenter 1‖ ^ 2) ((2 : ℝ) • mixed2DMesh.cellCenter 0)
      ((2 : ℝ) • mixed2DMesh.cellCenter 1) = 0 := by
    have hq1 := hquad.1
    rw [edgeMidpointJump_def, edgeMidpoint_def] at hq1
    rw [CellCenteredGrid.edgeMidpoint_def, CellCenteredGrid.leftCell_def,
      CellCenteredGrid.rightCell_def]
    exact hq1
  have hfc_jump : solutionJumpAt (mixed2DMesh.faceCentroid 0) (mixed2DMesh.cellCenter 0)
      (mixed2DMesh.cellCenter 1) (‖mixed2DMesh.cellCenter 0‖ ^ 2)
      (‖mixed2DMesh.cellCenter 1‖ ^ 2) ((2 : ℝ) • mixed2DMesh.cellCenter 0)
      ((2 : ℝ) • mixed2DMesh.cellCenter 1) = -(13 / 4 : ℝ) := by
    have hq2 := hquad.2.1
    rwa [faceCentroidJump_def] at hq2
  refine ⟨hlin, ?_, ?_⟩
  · rw [alphaDampingFaceGrad_def, hem_jump, mul_zero, zero_smul, add_zero, havg]
  · rw [alphaDampingFaceGrad_def, havg, hfc_jump, hdot, defaultDampingCoeff_def,
      mixed2DMesh_unitNormal_eq]
    ext i; fin_cases i <;> norm_num

/-- Two-cell scalar diffusion defect-correction linearization on `mixed2DMesh` with interior
damping coupling `c = α / (5/2) * 3` and strictly positive inverse pseudotime `dtInv > 0`. -/
def twoCellDiffusionLinearization (α : ℝ) (dtInv : Fin 2 → ℝ)
    (res : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : DefectCorrectionLinearization 2 where
  residual := res
  lowOrderJacobian _ :=
    let c := (α / (5 / 2 : ℝ)) * 3
    pseudotimeJacobian dtInv (Matrix.of fun i j : Fin 2 ↦ if i = j then c else -c)

/-- Unfolding definition for `twoCellDiffusionLinearization`. -/
theorem twoCellDiffusionLinearization_def (α : ℝ) (dtInv : Fin 2 → ℝ)
    (res : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    twoCellDiffusionLinearization α dtInv res =
      { residual := res
        lowOrderJacobian := fun _ ↦
          let c := (α / (5 / 2 : ℝ)) * 3
          pseudotimeJacobian dtInv (Matrix.of fun i j : Fin 2 ↦ if i = j then c else -c) } :=
  by rfl

/-- Residual projection for `twoCellDiffusionLinearization`. -/
@[simp, grind =]
theorem twoCellDiffusionLinearization_residual (α : ℝ) (dtInv : Fin 2 → ℝ)
    (res : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u : Fin 2 → ℝ) :
    (twoCellDiffusionLinearization α dtInv res).residual u = res u := by rfl

/-- Low-order Jacobian projection for `twoCellDiffusionLinearization`. -/
@[simp, grind =]
theorem twoCellDiffusionLinearization_lowOrderJacobian (α : ℝ) (dtInv : Fin 2 → ℝ)
    (res : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u : Fin 2 → ℝ) :
    (twoCellDiffusionLinearization α dtInv res).lowOrderJacobian u =
      pseudotimeJacobian dtInv
        (Matrix.of fun i j : Fin 2 ↦
          if i = j then (α / (5 / 2 : ℝ)) * 3 else -((α / (5 / 2 : ℝ)) * 3)) :=
  by rfl

/-- With `α > 0` and `dtInv > 0`, the two-cell defect-correction Jacobian is invertible and
admits a unique update `u_next`. -/
theorem twoCellDiffusionLinearization_exists_unique {α : ℝ} (hα : 0 < α)
    {dtInv : Fin 2 → ℝ} (hdt : ∀ i, 0 < dtInv i)
    (res : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u_n : Fin 2 → ℝ) :
    ∃! u_next : Fin 2 → ℝ,
      (twoCellDiffusionLinearization α dtInv res).step u_n u_next := by
  let c := (α / (5 / 2 : ℝ)) * 3
  have hc : 0 < c := by positivity
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdet_pos : 0 < ((twoCellDiffusionLinearization α dtInv res).lowOrderJacobian u_n).det := by
    rw [Matrix.det_fin_two, twoCellDiffusionLinearization_lowOrderJacobian]
    simp only [pseudotimeJacobian_apply, Matrix.of_apply, ite_true, ite_false, zero_add, h01, h10]
    have h0 := hdt 0
    have h1 := hdt 1
    nlinarith
  exact (twoCellDiffusionLinearization α dtInv res).step_exists_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet_pos.ne'.isUnit)

attribute [nolint defsWithUnderscore] PrimitiveFlowState.density PrimitiveFlowState.velocity
  PrimitiveFlowState.pressure flatPlateGamma flatPlateWallTemp flatPlateWallTempNondim
  weakWallRightState flatPlateWallWitness jumpDiffAtFace fcLargerCount fcLargerFraction
  mixed2DMesh twoCellDiffusionLinearization

end Papers.arxiv_2608_17664
