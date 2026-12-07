module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie Favreau, Yan Gerard, Pascal
   Lafourcade, Léo Robert, "Lozenge Tiling by Computing Distances", arXiv:2603.02476,
   https://arxiv.org/abs/2603.02476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Cubic Grid, Triangular Grid, Lozenges, and Tiling Problems

This module formalizes the foundational geometry of *Lozenge Tiling by Computing Distances*
(`arXiv:2603.02476`, Sections 3.1 and 4.1):

- the 3-dimensional cubic lattice $\square^3 \cong \mathbb{Z}^3$ (`Cube`), heights $x + y + z$,
  and $(1,1,1)$-translations (`Cube.shift`);
- the projection $\varphi : \mathbb{Z}^3 \to \triangle^0$ along $(1,1,1)$ onto the triangular
  grid $\triangle$ (`TriVertex`, `Cube.proj`), its three positive directions (`Dir`),
  positively oriented edges (`PosEdge`, in bijection with undirected edges $\triangle^1$),
  unit triangles (`TriFace`), and lateral vertices;
- square faces of $\square^2$ (`SquareFace`) and their projection to lozenges (Remark `remark`);
- regions $R \subseteq \triangle$ (`Region`), lozenge tilings (`Tiling`), the generic
  constrained tiling problem `Tiling(R, X₁, X₂)` (`IsSolution`, `TilingSolution`), the full
  triangular grid $\triangle$ (`fullTriGrid`), and the regular hexagons $\varhexagon_n$
  (`hexagon`).

## Main definitions

- `Papers.arxiv_2603_02476.Dir`: the three positive lattice directions.
- `Papers.arxiv_2603_02476.Cube`: integer base coordinates of unit cubes in $\square^3$.
- `Papers.arxiv_2603_02476.TriVertex`: vertices $\triangle^0$ of the triangular grid.
- `Papers.arxiv_2603_02476.PosEdge`: edges $\triangle^1$ canonically given their positive
  orientation.
- `Papers.arxiv_2603_02476.TriFace`: unit triangles $\triangle^2$.
- `Papers.arxiv_2603_02476.SquareFace`: unit square faces $\square^2$.
- `Papers.arxiv_2603_02476.Region`: simplicial regions of $\triangle$.
- `Papers.arxiv_2603_02476.Tiling` and `Papers.arxiv_2603_02476.TilingSolution`: lozenge
  tilings and solutions of `Tiling(R, X₁, X₂)`.
- `Papers.arxiv_2603_02476.fullTriGrid` and `Papers.arxiv_2603_02476.hexagon`: $\triangle$
  and $\varhexagon_n$.

## Main results

- `Papers.arxiv_2603_02476.SquareFace.proj_corners_eq`: Remark `remark` (`main.tex:617-623`).
- `Papers.arxiv_2603_02476.hexagon_triangles_card`,
  `Papers.arxiv_2603_02476.hexagon_vertices_card`,
  `Papers.arxiv_2603_02476.hexagon_boundary_card`: exact cardinalities $6n^2$, $3n^2+3n+1$,
  and $6n$ of $\varhexagon_n$.
-/

public section

namespace Papers.arxiv_2603_02476

/-! ### Lattice directions -/

/-- The three positive directions of the cubic lattice `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`,
projecting to the 12, 4, and 8 o'clock directions of the triangular grid `△`. -/
inductive Dir : Type
  | e1
  | e2
  | e3
  deriving DecidableEq, Repr

namespace Dir

/-- Cyclic successor among the three positive directions (`e1 → e2 → e3 → e1`). -/
@[expose] def next : Dir → Dir
  | e1 => e2
  | e2 => e3
  | e3 => e1

/-- Cyclic predecessor among the three positive directions (`e1 → e3 → e2 → e1`). -/
@[expose] def prev : Dir → Dir
  | e1 => e3
  | e2 => e1
  | e3 => e2

instance : Fintype Dir where
  elems := {.e1, .e2, .e3}
  complete d := by cases d <;> simp

@[simp] theorem next_prev (d : Dir) : d.prev.next = d := by cases d <;> rfl
@[simp] theorem prev_next (d : Dir) : d.next.prev = d := by cases d <;> rfl
@[simp] theorem next_next (d : Dir) : d.next.next = d.prev := by cases d <;> rfl
@[simp] theorem prev_prev (d : Dir) : d.prev.prev = d.next := by cases d <;> rfl
@[simp] theorem next_ne (d : Dir) : d.next ≠ d := by cases d <;> decide
@[simp] theorem prev_ne (d : Dir) : d.prev ≠ d := by cases d <;> decide
@[simp] theorem next_ne_prev (d : Dir) : d.next ≠ d.prev := by cases d <;> decide

theorem eq_or_eq_next_or_eq_prev (d d' : Dir) : d' = d ∨ d' = d.next ∨ d' = d.prev := by
  cases d <;> cases d' <;> simp [next, prev]

end Dir

/-! ### Cubic lattice `□³` and triangular grid vertices `△⁰` -/

/-- A unit cube `(x, y, z) + [0, 1]³` of the cubic lattice `□³`, identified with its base
coordinate `(x, y, z) ∈ ℤ³`. -/
@[ext]
structure Cube : Type where
  /-- First cubic coordinate. -/
  x : ℤ
  /-- Second cubic coordinate. -/
  y : ℤ
  /-- Third cubic coordinate. -/
  z : ℤ
  deriving DecidableEq, Repr

/-- A vertex of the triangular grid `△⁰ ≅ ℤ³ / ℤ(1, 1, 1)`, represented in reduced coordinates
`(a, b) = (x - z, y - z)`. -/
@[ext]
structure TriVertex : Type where
  /-- First reduced coordinate `x - z`. -/
  a : ℤ
  /-- Second reduced coordinate `y - z`. -/
  b : ℤ
  deriving DecidableEq, Repr

namespace Cube

/-- The height `x + y + z` of a cube (depth in the `(1, 1, 1)` direction). -/
@[expose] def height (c : Cube) : ℤ := c.x + c.y + c.z

/-- Translation of a cube by `(k, k, k)` along the diagonal direction `𝟙 = (1, 1, 1)`. -/
@[expose] def shift (c : Cube) (k : ℤ) : Cube := ⟨c.x + k, c.y + k, c.z + k⟩

/-- Step from a cube to its upper face-adjacent neighbor in direction `d`. -/
@[expose] def step (c : Cube) : Dir → Cube
  | .e1 => ⟨c.x + 1, c.y, c.z⟩
  | .e2 => ⟨c.x, c.y + 1, c.z⟩
  | .e3 => ⟨c.x, c.y, c.z + 1⟩

/-- Step from a cube to its lower face-adjacent neighbor opposite to direction `d`. -/
@[expose] def stepBack (c : Cube) : Dir → Cube
  | .e1 => ⟨c.x - 1, c.y, c.z⟩
  | .e2 => ⟨c.x, c.y - 1, c.z⟩
  | .e3 => ⟨c.x, c.y, c.z - 1⟩

/-- Projection `φ : □³ → △⁰` along `(1, 1, 1)`. -/
@[expose] def proj (c : Cube) : TriVertex := ⟨c.x - c.z, c.y - c.z⟩

@[simp] theorem height_shift (c : Cube) (k : ℤ) : (c.shift k).height = c.height + 3 * k := by
  simp only [height, shift]; omega

@[simp] theorem shift_zero (c : Cube) : c.shift 0 = c := by
  ext <;> simp [shift]

@[simp] theorem shift_shift (c : Cube) (k₁ k₂ : ℤ) :
    (c.shift k₁).shift k₂ = c.shift (k₁ + k₂) := by
  ext <;> simp [shift, add_assoc]

@[simp] theorem height_step (c : Cube) (d : Dir) : (c.step d).height = c.height + 1 := by
  cases d <;> simp only [height, step] <;> omega

@[simp] theorem height_stepBack (c : Cube) (d : Dir) : (c.stepBack d).height = c.height - 1 := by
  cases d <;> simp only [height, stepBack] <;> omega

@[simp] theorem stepBack_step (c : Cube) (d : Dir) : (c.step d).stepBack d = c := by
  cases d <;> ext <;> simp [step, stepBack]

@[simp] theorem step_stepBack (c : Cube) (d : Dir) : (c.stepBack d).step d = c := by
  cases d <;> ext <;> simp [step, stepBack]

@[simp] theorem step_shift (c : Cube) (k : ℤ) (d : Dir) :
    (c.shift k).step d = (c.step d).shift k := by
  cases d <;> ext <;> simp only [shift, step] <;> omega

@[simp] theorem stepBack_shift (c : Cube) (k : ℤ) (d : Dir) :
    (c.shift k).stepBack d = (c.stepBack d).shift k := by
  cases d <;> ext <;> simp only [shift, stepBack] <;> omega

theorem step_comm (c : Cube) (d₁ d₂ : Dir) : (c.step d₁).step d₂ = (c.step d₂).step d₁ := by
  cases d₁ <;> cases d₂ <;> ext <;> simp [step]

theorem step_cycle (c : Cube) (d : Dir) :
    ((c.step d).step d.next).step d.prev = c.shift 1 := by
  cases d <;> ext <;> simp [step, shift, Dir.next, Dir.prev]

theorem step_cycle_rev (c : Cube) (d : Dir) :
    ((c.step d).step d.prev).step d.next = c.shift 1 := by
  cases d <;> ext <;> simp [step, shift, Dir.next, Dir.prev]

@[simp] theorem proj_shift (c : Cube) (k : ℤ) : (c.shift k).proj = c.proj := by
  ext <;> simp [proj, shift]

theorem proj_eq_iff (c₁ c₂ : Cube) : c₁.proj = c₂.proj ↔ ∃ k : ℤ, c₂ = c₁.shift k := by
  constructor
  · intro h
    refine ⟨c₂.z - c₁.z, ?_⟩
    have ha : c₁.x - c₁.z = c₂.x - c₂.z := congrArg TriVertex.a h
    have hb : c₁.y - c₁.z = c₂.y - c₂.z := congrArg TriVertex.b h
    ext <;> simp only [shift] <;> omega
  · rintro ⟨k, rfl⟩
    exact (proj_shift c₁ k).symm

theorem eq_of_proj_eq_of_height_eq {c₁ c₂ : Cube} (hp : c₁.proj = c₂.proj)
    (hh : c₁.height = c₂.height) : c₁ = c₂ := by
  obtain ⟨k, rfl⟩ := (proj_eq_iff c₁ c₂).mp hp
  rw [height_shift] at hh
  have hk : k = 0 := by omega
  simp [hk]

end Cube

namespace TriVertex

/-- Canonical base height `a + b` of a vertex `(a, b) = φ(a, b, 0)`. Every cube in `φ⁻¹(v)` has
height congruent to `v.baseHeight` modulo `3`. -/
@[expose] def baseHeight (v : TriVertex) : ℤ := v.a + v.b

/-- The cube `(a + k, b + k, k) ∈ φ⁻¹(v)` at vertical index `k`. -/
@[expose] def lift (v : TriVertex) (k : ℤ) : Cube := ⟨v.a + k, v.b + k, k⟩

/-- Step from a triangular grid vertex along positive direction `d`. -/
@[expose] def step (v : TriVertex) : Dir → TriVertex
  | .e1 => ⟨v.a + 1, v.b⟩
  | .e2 => ⟨v.a, v.b + 1⟩
  | .e3 => ⟨v.a - 1, v.b - 1⟩

/-- Step from a triangular grid vertex opposite to positive direction `d`. -/
@[expose] def stepBack (v : TriVertex) : Dir → TriVertex
  | .e1 => ⟨v.a - 1, v.b⟩
  | .e2 => ⟨v.a, v.b - 1⟩
  | .e3 => ⟨v.a + 1, v.b + 1⟩

/-- The unique cube in `φ⁻¹(v)` at height `h` whenever `h ≡ v.baseHeight [ZMOD 3]`. -/
@[expose] def liftAtHeight (v : TriVertex) (h : ℤ) : Cube :=
  v.lift ((h - v.baseHeight) / 3)

@[simp] theorem proj_lift (v : TriVertex) (k : ℤ) : (v.lift k).proj = v := by
  ext <;> simp [lift, Cube.proj]

@[simp] theorem height_lift (v : TriVertex) (k : ℤ) :
    (v.lift k).height = v.baseHeight + 3 * k := by
  simp only [lift, Cube.height, baseHeight]; omega

@[simp] theorem lift_proj_z (c : Cube) : c.proj.lift c.z = c := by
  ext <;> simp [lift, Cube.proj]

theorem height_modEq_baseHeight (c : Cube) : c.height ≡ c.proj.baseHeight [ZMOD 3] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-c.z, by simp only [Cube.height, Cube.proj, baseHeight]; omega⟩

@[simp] theorem proj_liftAtHeight (v : TriVertex) (h : ℤ) :
    (v.liftAtHeight h).proj = v :=
  proj_lift v _

theorem height_liftAtHeight {v : TriVertex} {h : ℤ} (hm : h ≡ v.baseHeight [ZMOD 3]) :
    (v.liftAtHeight h).height = h := by
  rw [liftAtHeight, height_lift]
  rw [Int.modEq_iff_dvd] at hm
  obtain ⟨k, hk⟩ := hm
  have hsub : h - v.baseHeight = 3 * (-k) := by omega
  rw [hsub, Int.mul_ediv_cancel_left _ (by decide)]
  omega

@[simp] theorem liftAtHeight_height (c : Cube) :
    c.proj.liftAtHeight c.height = c :=
  Cube.eq_of_proj_eq_of_height_eq (proj_liftAtHeight _ _)
    (height_liftAtHeight (height_modEq_baseHeight c))

@[simp] theorem proj_step (c : Cube) (d : Dir) : (c.step d).proj = c.proj.step d := by
  cases d <;> ext <;> simp only [Cube.step, Cube.proj, step] <;> omega

@[simp] theorem proj_stepBack (c : Cube) (d : Dir) :
    (c.stepBack d).proj = c.proj.stepBack d := by
  cases d <;> ext <;> simp only [Cube.stepBack, Cube.proj, stepBack] <;> omega

@[simp] theorem stepBack_step (v : TriVertex) (d : Dir) : (v.step d).stepBack d = v := by
  cases d <;> ext <;> simp [step, stepBack]

@[simp] theorem step_stepBack (v : TriVertex) (d : Dir) : (v.stepBack d).step d = v := by
  cases d <;> ext <;> simp [step, stepBack]

theorem step_comm (v : TriVertex) (d₁ d₂ : Dir) : (v.step d₁).step d₂ = (v.step d₂).step d₁ := by
  cases d₁ <;> cases d₂ <;> ext <;> simp only [step] <;> omega

theorem step_cycle (v : TriVertex) (d : Dir) : ((v.step d).step d.next).step d.prev = v := by
  cases d <;> ext <;> simp only [step, Dir.next, Dir.prev] <;> omega

theorem step_cycle_rev (v : TriVertex) (d : Dir) :
    ((v.step d).step d.prev).step d.next = v := by
  cases d <;> ext <;> simp only [step, Dir.next, Dir.prev] <;> omega

theorem step_next_eq_stepBack_prev (v : TriVertex) (d : Dir) :
    (v.step d).step d.next = v.stepBack d.prev := by
  cases d <;> ext <;> simp only [step, stepBack, Dir.next, Dir.prev] <;> omega

theorem step_prev_eq_stepBack_next (v : TriVertex) (d : Dir) :
    (v.step d).step d.prev = v.stepBack d.next := by
  cases d <;> ext <;> simp only [step, stepBack, Dir.next, Dir.prev] <;> omega

theorem baseHeight_step_modEq (v : TriVertex) (d : Dir) :
    (v.step d).baseHeight ≡ v.baseHeight + 1 [ZMOD 3] := by
  rw [Int.modEq_iff_dvd]
  cases d
  · exact ⟨0, by simp [baseHeight, step]; omega⟩
  · exact ⟨0, by simp [baseHeight, step]; omega⟩
  · exact ⟨1, by simp [baseHeight, step]; omega⟩

theorem step_injective_dir {v : TriVertex} {d₁ d₂ : Dir} (h : v.step d₁ = v.step d₂) :
    d₁ = d₂ := by
  have ha := congrArg TriVertex.a h
  have hb := congrArg TriVertex.b h
  cases d₁ <;> cases d₂ <;> simp only [step] at ha hb <;> first | rfl | omega

theorem step_ne_self (v : TriVertex) (d : Dir) : v.step d ≠ v := by
  intro h
  have ha := congrArg TriVertex.a h
  have hb := congrArg TriVertex.b h
  cases d <;> simp only [step] at ha hb <;> omega

theorem step_ne_stepBack (v : TriVertex) (d₁ d₂ : Dir) : v.step d₁ ≠ v.stepBack d₂ := by
  intro h
  have ha := congrArg TriVertex.a h
  have hb := congrArg TriVertex.b h
  cases d₁ <;> cases d₂ <;> simp only [step, stepBack] at ha hb <;> omega

end TriVertex

/-! ### Positively oriented edges `△¹` and unit triangles `△²` -/

/-- A positively oriented edge of the triangular grid `△¹`, specified by its source vertex and
positive direction. Every undirected edge of `△` has a unique positive orientation. -/
@[ext]
structure PosEdge : Type where
  /-- Source vertex of the positively oriented edge. -/
  src : TriVertex
  /-- Positive direction of the edge. -/
  dir : Dir
  deriving DecidableEq, Repr

/-- Orientation of a unit triangle in the triangular grid `△²`. -/
inductive TriOrient : Type
  | up
  | down
  deriving DecidableEq, Repr

/-- A unit triangle of the triangular grid `△²`. -/
@[ext]
structure TriFace : Type where
  /-- Base vertex of the triangle. -/
  base : TriVertex
  /-- Whether the triangle is upward- or downward-oriented. -/
  orient : TriOrient
  deriving DecidableEq, Repr

namespace PosEdge

/-- Target vertex of a positively oriented edge. -/
@[expose] def tgt (e : PosEdge) : TriVertex := e.src.step e.dir

/-- The left lateral vertex adjacent to both endpoints of `e` (the projection of `L_k`). -/
@[expose] def leftVertex (e : PosEdge) : TriVertex := e.src.stepBack e.dir.prev

/-- The right lateral vertex adjacent to both endpoints of `e` (the projection of `R_k`). -/
@[expose] def rightVertex (e : PosEdge) : TriVertex := e.src.stepBack e.dir.next

/-- The upward unit triangle incident to `e`. -/
@[expose] def upTriangle (e : PosEdge) : TriFace :=
  match e.dir with
  | .e1 => ⟨e.src, .up⟩
  | .e2 => ⟨e.src.stepBack .e1, .up⟩
  | .e3 => ⟨e.tgt, .up⟩

/-- The downward unit triangle incident to `e`. -/
@[expose] def downTriangle (e : PosEdge) : TriFace :=
  match e.dir with
  | .e1 => ⟨e.src.stepBack .e2, .down⟩
  | .e2 => ⟨e.src, .down⟩
  | .e3 => ⟨e.tgt, .down⟩

@[simp] theorem upTriangle_orient (e : PosEdge) : e.upTriangle.orient = .up := by
  cases e with | mk v d => cases d <;> rfl

@[simp] theorem downTriangle_orient (e : PosEdge) : e.downTriangle.orient = .down := by
  cases e with | mk v d => cases d <;> rfl

@[simp] theorem leftVertex_step_prev (e : PosEdge) :
    e.leftVertex.step e.dir.prev = e.src :=
  TriVertex.step_stepBack e.src e.dir.prev

@[simp] theorem rightVertex_step_next (e : PosEdge) :
    e.rightVertex.step e.dir.next = e.src :=
  TriVertex.step_stepBack e.src e.dir.next

@[simp] theorem tgt_step_next (e : PosEdge) : e.tgt.step e.dir.next = e.leftVertex :=
  TriVertex.step_next_eq_stepBack_prev e.src e.dir

@[simp] theorem tgt_step_prev (e : PosEdge) : e.tgt.step e.dir.prev = e.rightVertex :=
  TriVertex.step_prev_eq_stepBack_next e.src e.dir

theorem leftVertex_ne_rightVertex (e : PosEdge) : e.leftVertex ≠ e.rightVertex := by
  cases e with | mk v d =>
  cases d <;> intro h <;> have ha := congrArg TriVertex.a h <;>
    have hb := congrArg TriVertex.b h <;>
    simp only [leftVertex, rightVertex, Dir.prev, Dir.next, TriVertex.stepBack] at ha hb <;> omega

theorem baseHeight_leftVertex_modEq_rightVertex (e : PosEdge) :
    e.leftVertex.baseHeight ≡ e.rightVertex.baseHeight [ZMOD 3] := by
  have h1 := TriVertex.baseHeight_step_modEq e.leftVertex e.dir.prev
  have h2 := TriVertex.baseHeight_step_modEq e.rightVertex e.dir.next
  rw [leftVertex_step_prev] at h1
  rw [rightVertex_step_next] at h2
  have h3 : e.leftVertex.baseHeight + 1 ≡ e.rightVertex.baseHeight + 1 [ZMOD 3] :=
    h1.symm.trans h2
  rw [Int.modEq_iff_dvd] at h3 ⊢
  simpa using h3

theorem upTriangle_ne_downTriangle (e : PosEdge) : e.upTriangle ≠ e.downTriangle := by
  cases e with | mk v d =>
  cases d <;> simp [upTriangle, downTriangle]

end PosEdge

namespace TriFace

/-- The unique edge of triangle `t` in positive direction `d`. -/
@[expose] def edge (t : TriFace) (d : Dir) : PosEdge :=
  match t.orient, d with
  | .up, .e1 => ⟨t.base, .e1⟩
  | .up, .e2 => ⟨t.base.step .e1, .e2⟩
  | .up, .e3 => ⟨(t.base.step .e1).step .e2, .e3⟩
  | .down, .e1 => ⟨t.base.step .e2, .e1⟩
  | .down, .e2 => ⟨t.base, .e2⟩
  | .down, .e3 => ⟨(t.base.step .e2).step .e1, .e3⟩

/-- The three vertices of a unit triangle `t`. -/
@[expose] def vertices (t : TriFace) : Finset TriVertex :=
  match t.orient with
  | .up => {t.base, t.base.step .e1, (t.base.step .e1).step .e2}
  | .down => {t.base, t.base.step .e2, (t.base.step .e2).step .e1}

/-- The three positively oriented edges of a unit triangle `t`. -/
@[expose] def edges (t : TriFace) : Finset PosEdge :=
  {t.edge .e1, t.edge .e2, t.edge .e3}

@[simp] theorem edge_dir (t : TriFace) (d : Dir) : (t.edge d).dir = d := by
  cases t with | mk v o => cases o <;> cases d <;> rfl

@[simp] theorem upTriangle_edge (e : PosEdge) : e.upTriangle.edge e.dir = e := by
  cases e with | mk v d =>
  cases d <;> ext <;> simp [PosEdge.upTriangle, PosEdge.tgt, edge, TriVertex.step,
    TriVertex.stepBack]

@[simp] theorem downTriangle_edge (e : PosEdge) : e.downTriangle.edge e.dir = e := by
  cases e with | mk v d =>
  cases d <;> ext <;> simp [PosEdge.downTriangle, PosEdge.tgt, edge, TriVertex.step,
    TriVertex.stepBack]

theorem upTriangle_eq_iff (e : PosEdge) (t : TriFace) :
    e.upTriangle = t ↔ t.orient = .up ∧ t.edge e.dir = e := by
  constructor
  · rintro rfl
    exact ⟨e.upTriangle_orient, upTriangle_edge e⟩
  · rintro ⟨ho, he⟩
    cases t with | mk v o =>
    cases ho
    cases e with | mk u d =>
    cases d <;> simp only [edge, PosEdge.mk.injEq, and_true] at he <;>
      subst he <;> ext <;>
      simp [PosEdge.upTriangle, PosEdge.tgt, TriVertex.step, TriVertex.stepBack]

theorem downTriangle_eq_iff (e : PosEdge) (t : TriFace) :
    e.downTriangle = t ↔ t.orient = .down ∧ t.edge e.dir = e := by
  constructor
  · rintro rfl
    exact ⟨e.downTriangle_orient, downTriangle_edge e⟩
  · rintro ⟨ho, he⟩
    cases t with | mk v o =>
    cases ho
    cases e with | mk u d =>
    cases d <;> simp only [edge, PosEdge.mk.injEq, and_true] at he <;>
      subst he <;> ext <;>
      simp [PosEdge.downTriangle, PosEdge.tgt, TriVertex.step, TriVertex.stepBack]

theorem incident_iff (e : PosEdge) (t : TriFace) :
    (e.upTriangle = t ∨ e.downTriangle = t) ↔ t.edge e.dir = e := by
  rw [upTriangle_eq_iff e t, downTriangle_eq_iff e t]
  cases t.orient <;> simp

theorem mem_edges_iff (e : PosEdge) (t : TriFace) :
    e ∈ t.edges ↔ e.upTriangle = t ∨ e.downTriangle = t := by
  rw [incident_iff]
  simp only [edges, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp
  · intro h
    cases hd : e.dir <;> rw [hd] at h <;> simp [h]

theorem upTriangle_edge_next (e : PosEdge) :
    e.upTriangle.edge e.dir.next = ⟨e.tgt, e.dir.next⟩ := by
  cases e with | mk v d =>
  cases d <;> ext <;> simp [PosEdge.upTriangle, PosEdge.tgt, edge, Dir.next, TriVertex.step,
    TriVertex.stepBack]

theorem upTriangle_edge_prev (e : PosEdge) :
    e.upTriangle.edge e.dir.prev = ⟨e.leftVertex, e.dir.prev⟩ := by
  cases e with | mk v d =>
  cases d <;> ext <;> simp [PosEdge.upTriangle, PosEdge.tgt, PosEdge.leftVertex, edge, Dir.prev,
    TriVertex.step, TriVertex.stepBack]

theorem downTriangle_edge_prev (e : PosEdge) :
    e.downTriangle.edge e.dir.prev = ⟨e.tgt, e.dir.prev⟩ := by
  cases e with | mk v d =>
  cases d <;> ext <;> simp [PosEdge.downTriangle, PosEdge.tgt, edge, Dir.prev, TriVertex.step,
    TriVertex.stepBack]

theorem downTriangle_edge_next (e : PosEdge) :
    e.downTriangle.edge e.dir.next = ⟨e.rightVertex, e.dir.next⟩ := by
  cases e with | mk v d =>
  cases d <;> ext <;> simp [PosEdge.downTriangle, PosEdge.tgt, PosEdge.rightVertex, edge, Dir.next,
    TriVertex.step, TriVertex.stepBack]

theorem upTriangle_vertices (e : PosEdge) :
    e.upTriangle.vertices = {e.src, e.tgt, e.leftVertex} := by
  cases e with | mk v d =>
  cases d <;> ext w <;> simp only [PosEdge.upTriangle, PosEdge.tgt, PosEdge.leftVertex, vertices,
    Dir.prev, TriVertex.step, TriVertex.stepBack, Finset.mem_insert, Finset.mem_singleton] <;>
    constructor <;> rintro (h | h | h) <;> simp [h, TriVertex.ext_iff]

theorem downTriangle_vertices (e : PosEdge) :
    e.downTriangle.vertices = {e.src, e.tgt, e.rightVertex} := by
  cases e with | mk v d =>
  cases d <;> ext w <;> simp only [PosEdge.downTriangle, PosEdge.tgt, PosEdge.rightVertex, vertices,
    Dir.next, TriVertex.step, TriVertex.stepBack, Finset.mem_insert, Finset.mem_singleton] <;>
    constructor <;> rintro (h | h | h) <;> simp [h, TriVertex.ext_iff]

theorem mem_vertices_iff (t : TriFace) (v : TriVertex) :
    v ∈ t.vertices ↔ ∃ d : Dir, v = (t.edge d).src ∨ v = (t.edge d).tgt := by
  cases t with | mk u o =>
  cases o <;> simp only [vertices, Finset.mem_insert, Finset.mem_singleton]
  · constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨.e1, Or.inl rfl⟩
      · exact ⟨.e1, Or.inr rfl⟩
      · exact ⟨.e2, Or.inr rfl⟩
    · rintro ⟨d, h | h⟩ <;> cases d <;> simp [edge, PosEdge.tgt, TriVertex.step] at h ⊢ <;>
        rcases v with ⟨va, vb⟩ <;> rcases u with ⟨ua, ub⟩ <;>
        simp [TriVertex.ext_iff] at h ⊢ <;> omega
  · constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨.e2, Or.inl rfl⟩
      · exact ⟨.e2, Or.inr rfl⟩
      · exact ⟨.e1, Or.inr rfl⟩
    · rintro ⟨d, h | h⟩ <;> cases d <;> simp [edge, PosEdge.tgt, TriVertex.step] at h ⊢ <;>
        rcases v with ⟨va, vb⟩ <;> rcases u with ⟨ua, ub⟩ <;>
        simp [TriVertex.ext_iff] at h ⊢ <;> omega

theorem edge_cycle_up (v : TriVertex) :
    ((TriFace.mk v .up).edge .e1).tgt = ((TriFace.mk v .up).edge .e2).src ∧
    ((TriFace.mk v .up).edge .e2).tgt = ((TriFace.mk v .up).edge .e3).src ∧
    ((TriFace.mk v .up).edge .e3).tgt = ((TriFace.mk v .up).edge .e1).src := by
  refine ⟨rfl, rfl, ?_⟩
  simp [edge, PosEdge.tgt, TriVertex.step]

theorem edge_cycle_down (v : TriVertex) :
    ((TriFace.mk v .down).edge .e2).tgt = ((TriFace.mk v .down).edge .e1).src ∧
    ((TriFace.mk v .down).edge .e1).tgt = ((TriFace.mk v .down).edge .e3).src ∧
    ((TriFace.mk v .down).edge .e3).tgt = ((TriFace.mk v .down).edge .e2).src := by
  refine ⟨rfl, rfl, ?_⟩
  simp [edge, PosEdge.tgt, TriVertex.step]

end TriFace

/-! ### Square faces `□²` and Remark `remark` (`main.tex:617-623`) -/

/-- A unit square face of the cubical 2-complex `□²`, separating the cube `base + [0, 1]³` from
its upper neighbor `(base.step dir) + [0, 1]³` in normal direction `dir`. -/
@[ext]
structure SquareFace : Type where
  /-- Base coordinates of the lower adjacent cube. -/
  base : Cube
  /-- Normal direction of the face (`(1, 0, 0)`, `(0, 1, 0)`, or `(0, 0, 1)`). -/
  dir : Dir
  deriving DecidableEq, Repr

namespace SquareFace

/-- The four integer corner vertices of the unit square face separating `base + [0, 1]³` and
`(base.step dir) + [0, 1]³`. -/
@[expose] def corners (f : SquareFace) : Finset Cube :=
  {f.base.step f.dir, (f.base.step f.dir).step f.dir.next,
   (f.base.step f.dir).step f.dir.prev, f.base.shift 1}

/-- The triangular grid edge overlapped by the lozenge obtained by projecting `f` under `φ`. -/
@[expose] def projEdge (f : SquareFace) : PosEdge := ⟨f.base.proj, f.dir⟩

/-- Translation of a square face along `(k, k, k)`. -/
@[expose] def shift (f : SquareFace) (k : ℤ) : SquareFace := ⟨f.base.shift k, f.dir⟩

@[simp] theorem projEdge_shift (f : SquareFace) (k : ℤ) :
    (f.shift k).projEdge = f.projEdge :=
  PosEdge.ext (Cube.proj_shift f.base k) rfl

/-- **Remark `remark` (`main.tex:617-623`)**: the projection under `φ` of the square face
separating `c + [0, 1]³` and `(c.step d) + [0, 1]³` has vertices precisely equal to the four
vertices of the lozenge overlapping the edge `φ(c) → φ(c.step d)`. -/
theorem proj_corners_eq (f : SquareFace) :
    f.corners.image Cube.proj =
      f.projEdge.upTriangle.vertices ∪ f.projEdge.downTriangle.vertices := by
  rw [TriFace.upTriangle_vertices, TriFace.downTriangle_vertices]
  ext v
  simp only [corners, projEdge, Finset.mem_image, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, PosEdge.tgt, PosEdge.leftVertex, PosEdge.rightVertex]
  constructor
  · rintro ⟨c, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inr (Or.inl (TriVertex.proj_step _ _)))
    · exact Or.inl (Or.inr (Or.inr (by
        rw [TriVertex.proj_step, TriVertex.proj_step, TriVertex.step_next_eq_stepBack_prev])))
    · exact Or.inr (Or.inr (Or.inr (by
        rw [TriVertex.proj_step, TriVertex.proj_step, TriVertex.step_prev_eq_stepBack_next])))
    · exact Or.inl (Or.inl (Cube.proj_shift _ _))
  · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
    · exact ⟨f.base.shift 1, Or.inr (Or.inr (Or.inr rfl)), Cube.proj_shift _ _⟩
    · exact ⟨f.base.step f.dir, Or.inl rfl, TriVertex.proj_step _ _⟩
    · exact ⟨(f.base.step f.dir).step f.dir.next, Or.inr (Or.inl rfl), by
        rw [TriVertex.proj_step, TriVertex.proj_step, TriVertex.step_next_eq_stepBack_prev]⟩
    · exact ⟨f.base.shift 1, Or.inr (Or.inr (Or.inr rfl)), Cube.proj_shift _ _⟩
    · exact ⟨f.base.step f.dir, Or.inl rfl, TriVertex.proj_step _ _⟩
    · exact ⟨(f.base.step f.dir).step f.dir.prev, Or.inr (Or.inr (Or.inl rfl)), by
        rw [TriVertex.proj_step, TriVertex.proj_step, TriVertex.step_prev_eq_stepBack_next]⟩

end SquareFace

/-! ### Regions, lozenge tilings, and `Tiling(R, X₁, X₂)` -/

/-- A pure 2-dimensional region `R ⊆ △` of the triangular grid, specified by its set of unit
triangles `R²`. Its edges `R¹`, interior edges, boundary `∂R`, and vertices `R⁰` are induced by
`R²`. -/
@[ext]
structure Region : Type where
  /-- The set `R²` of unit triangles belonging to the region. -/
  triangles : Set TriFace

namespace Region

/-- The set `R¹` of edges belonging to at least one triangle of `R`. -/
@[expose] def edges (R : Region) : Set PosEdge :=
  {e | e.upTriangle ∈ R.triangles ∨ e.downTriangle ∈ R.triangles}

/-- The set of interior edges of `R` (those shared by two triangles of `R`). -/
@[expose] def intEdges (R : Region) : Set PosEdge :=
  {e | e.upTriangle ∈ R.triangles ∧ e.downTriangle ∈ R.triangles}

/-- The set `∂R` of boundary edges of `R` (edges in `R¹` incident to exactly one triangle
of `R`). -/
@[expose] def boundaryEdges (R : Region) : Set PosEdge :=
  {e | e ∈ R.edges ∧ e ∉ R.intEdges}

/-- The set `R⁰` of vertices belonging to at least one triangle of `R`. -/
@[expose] def vertices (R : Region) : Set TriVertex :=
  {v | ∃ t ∈ R.triangles, v ∈ t.vertices}

/-- The set of boundary vertices of `R` (endpoints of edges in `∂R`). -/
@[expose] def boundaryVertices (R : Region) : Set TriVertex :=
  {v | ∃ e ∈ R.boundaryEdges, v = e.src ∨ v = e.tgt}

/-- The set `□_R³` of cubes whose base points project into `R⁰`. -/
@[expose] def cubes (R : Region) : Set Cube :=
  {c | c.proj ∈ R.vertices}

/-- A region is finite (bounded) when its set of triangles `R²` is finite. -/
@[expose] def IsFinite (R : Region) : Prop := R.triangles.Finite

theorem mem_edges_iff {R : Region} {e : PosEdge} :
    e ∈ R.edges ↔ e.upTriangle ∈ R.triangles ∨ e.downTriangle ∈ R.triangles :=
  Iff.rfl

theorem mem_intEdges_iff {R : Region} {e : PosEdge} :
    e ∈ R.intEdges ↔ e.upTriangle ∈ R.triangles ∧ e.downTriangle ∈ R.triangles :=
  Iff.rfl

theorem mem_boundaryEdges_iff {R : Region} {e : PosEdge} :
    e ∈ R.boundaryEdges ↔ e ∈ R.edges ∧ e ∉ R.intEdges :=
  Iff.rfl

theorem intEdges_subset_edges (R : Region) : R.intEdges ⊆ R.edges :=
  fun _ h => Or.inl h.1

theorem boundaryEdges_subset_edges (R : Region) : R.boundaryEdges ⊆ R.edges :=
  fun _ h => h.1

theorem edge_mem_edges_of_mem_triangles {R : Region} {t : TriFace} (ht : t ∈ R.triangles)
    (d : Dir) : t.edge d ∈ R.edges := by
  have hi : (t.edge d).upTriangle = t ∨ (t.edge d).downTriangle = t :=
    (TriFace.incident_iff (t.edge d) t).mpr (by rw [TriFace.edge_dir])
  rcases hi with h | h
  · exact Or.inl (by rw [h]; exact ht)
  · exact Or.inr (by rw [h]; exact ht)

theorem src_mem_vertices_of_mem_edges {R : Region} {e : PosEdge} (he : e ∈ R.edges) :
    e.src ∈ R.vertices := by
  rcases he with hu | hd
  · exact ⟨e.upTriangle, hu, by simp [TriFace.upTriangle_vertices]⟩
  · exact ⟨e.downTriangle, hd, by simp [TriFace.downTriangle_vertices]⟩

theorem tgt_mem_vertices_of_mem_edges {R : Region} {e : PosEdge} (he : e ∈ R.edges) :
    e.tgt ∈ R.vertices := by
  rcases he with hu | hd
  · exact ⟨e.upTriangle, hu, by simp [TriFace.upTriangle_vertices]⟩
  · exact ⟨e.downTriangle, hd, by simp [TriFace.downTriangle_vertices]⟩

theorem leftVertex_mem_vertices_of_mem_intEdges {R : Region} {e : PosEdge} (he : e ∈ R.intEdges) :
    e.leftVertex ∈ R.vertices :=
  ⟨e.upTriangle, he.1, by simp [TriFace.upTriangle_vertices]⟩

theorem rightVertex_mem_vertices_of_mem_intEdges {R : Region} {e : PosEdge}
    (he : e ∈ R.intEdges) : e.rightVertex ∈ R.vertices :=
  ⟨e.downTriangle, he.2, by simp [TriFace.downTriangle_vertices]⟩

theorem mem_vertices_iff_exists_edge {R : Region} {v : TriVertex} :
    v ∈ R.vertices ↔ ∃ e ∈ R.edges, v = e.src ∨ v = e.tgt := by
  constructor
  · rintro ⟨t, ht, hv⟩
    obtain ⟨d, h⟩ := (TriFace.mem_vertices_iff t v).mp hv
    exact ⟨t.edge d, edge_mem_edges_of_mem_triangles ht d, h⟩
  · rintro ⟨e, he, rfl | rfl⟩
    · exact src_mem_vertices_of_mem_edges he
    · exact tgt_mem_vertices_of_mem_edges he

theorem boundaryVertices_subset_vertices (R : Region) : R.boundaryVertices ⊆ R.vertices := by
  rintro v ⟨e, he, rfl | rfl⟩
  · exact src_mem_vertices_of_mem_edges he.1
  · exact tgt_mem_vertices_of_mem_edges he.1

theorem edges_finite_of_isFinite {R : Region} (hR : R.IsFinite) : R.edges.Finite := by
  have hsub : R.edges ⊆ ⋃ t ∈ R.triangles, (t.edges : Set PosEdge) := by
    intro e he
    simp only [Set.mem_iUnion, Finset.mem_coe, TriFace.mem_edges_iff]
    rcases he with hu | hd
    · exact ⟨e.upTriangle, hu, Or.inl rfl⟩
    · exact ⟨e.downTriangle, hd, Or.inr rfl⟩
  exact (Set.Finite.biUnion hR fun t _ => t.edges.finite_toSet).subset hsub

theorem intEdges_finite_of_isFinite {R : Region} (hR : R.IsFinite) : R.intEdges.Finite :=
  (edges_finite_of_isFinite hR).subset R.intEdges_subset_edges

theorem boundaryEdges_finite_of_isFinite {R : Region} (hR : R.IsFinite) :
    R.boundaryEdges.Finite :=
  (edges_finite_of_isFinite hR).subset R.boundaryEdges_subset_edges

theorem vertices_finite_of_isFinite {R : Region} (hR : R.IsFinite) : R.vertices.Finite := by
  have hsub : R.vertices ⊆ ⋃ t ∈ R.triangles, (t.vertices : Set TriVertex) := by
    intro v ⟨t, ht, hv⟩
    exact Set.mem_iUnion₂.mpr ⟨t, ht, hv⟩
  exact (Set.Finite.biUnion hR fun t _ => t.vertices.finite_toSet).subset hsub

theorem boundaryVertices_finite_of_isFinite {R : Region} (hR : R.IsFinite) :
    R.boundaryVertices.Finite :=
  (vertices_finite_of_isFinite hR).subset R.boundaryVertices_subset_vertices

end Region

/-- A lozenge tiling `T` of a region `R`, represented by the set `tiles` of interior edges of `R`
overlapped by its lozenges (each lozenge is uniquely identified by its shared interior edge). -/
@[ext]
structure Tiling (R : Region) : Type where
  /-- The interior edges of `R` overlapped by the lozenges of the tiling. -/
  tiles : Set PosEdge
  /-- Every lozenge lies entirely inside `R` (both of its triangles belong to `R²`). -/
  subset_intEdges : tiles ⊆ R.intEdges
  /-- Every unit triangle of `R` is covered by a unique lozenge in `tiles`. -/
  cover_unique : ∀ t ∈ R.triangles, ∃! e, e ∈ tiles ∧ (e.upTriangle = t ∨ e.downTriangle = t)

namespace Tiling

/-- The unique lozenge (represented by its overlapped interior edge) covering a triangle
`t ∈ R.triangles`. -/
noncomputable def tileOf {R : Region} (T : Tiling R) {t : TriFace} (ht : t ∈ R.triangles) :
    PosEdge :=
  (T.cover_unique t ht).choose

theorem tileOf_mem {R : Region} (T : Tiling R) {t : TriFace} (ht : t ∈ R.triangles) :
    T.tileOf ht ∈ T.tiles :=
  (T.cover_unique t ht).choose_spec.1.1

theorem tileOf_covers {R : Region} (T : Tiling R) {t : TriFace} (ht : t ∈ R.triangles) :
    (T.tileOf ht).upTriangle = t ∨ (T.tileOf ht).downTriangle = t :=
  (T.cover_unique t ht).choose_spec.1.2

theorem tileOf_eq_of_mem {R : Region} (T : Tiling R) {t : TriFace} (ht : t ∈ R.triangles)
    {e : PosEdge} (he : e ∈ T.tiles) (hc : e.upTriangle = t ∨ e.downTriangle = t) :
    e = T.tileOf ht :=
  (T.cover_unique t ht).choose_spec.2 e ⟨he, hc⟩

theorem tileOf_eq_edge {R : Region} (T : Tiling R) {t : TriFace} (ht : t ∈ R.triangles) :
    t.edge (T.tileOf ht).dir = T.tileOf ht :=
  (TriFace.incident_iff (T.tileOf ht) t).mp (T.tileOf_covers ht)

theorem unique_overlapped_edge_of_triangle {R : Region} (T : Tiling R) {t : TriFace}
    (ht : t ∈ R.triangles) : ∃! d : Dir, t.edge d ∈ T.tiles := by
  refine ⟨(T.tileOf ht).dir, ?_, ?_⟩
  · dsimp only
    rw [T.tileOf_eq_edge ht]
    exact T.tileOf_mem ht
  · intro d hd
    have hc : (t.edge d).upTriangle = t ∨ (t.edge d).downTriangle = t :=
      (TriFace.incident_iff (t.edge d) t).mpr (by rw [TriFace.edge_dir])
    have heq := T.tileOf_eq_of_mem ht hd hc
    rw [← TriFace.edge_dir t d, heq]

/-- Predicate expressing that a lozenge tiling `T` of `R` solves `Tiling(R, X₁, X₂)`:
(i) no edge of `X₁ ∪ X₂` is overlapped by a lozenge (non-overlapping constraint), and
(ii) for every interior edge `e ∈ X₂`, the two lozenges covering `e.upTriangle` and
`e.downTriangle` have distinct orientations (saliency constraint). -/
@[expose] def IsSolution (R : Region) (X₁ X₂ : Set PosEdge) (T : Tiling R) : Prop :=
  (∀ e ∈ X₁ ∪ X₂, e ∉ T.tiles) ∧
  (∀ e ∈ X₂, ∀ (hu : e.upTriangle ∈ R.triangles) (hd : e.downTriangle ∈ R.triangles),
    (T.tileOf hu).dir ≠ (T.tileOf hd).dir)

end Tiling

/-- Solutions of the generic tiling problem `Tiling(R, X₁, X₂)` (`main.tex:304-311`). -/
abbrev TilingSolution (R : Region) (X₁ X₂ : Set PosEdge) : Type :=
  {T : Tiling R // T.IsSolution R X₁ X₂}

/-! ### The infinite triangular grid `△` and regular hexagons `⬡_n` -/

/-- The full infinite triangular grid `△` (every unit triangle of `△²`). -/
@[expose] def fullTriGrid : Region := ⟨Set.univ⟩

@[simp] theorem fullTriGrid_triangles : fullTriGrid.triangles = Set.univ := by
  simp [fullTriGrid]

@[simp] theorem fullTriGrid_edges : fullTriGrid.edges = Set.univ := by
  ext e; simp [Region.edges]

@[simp] theorem fullTriGrid_intEdges : fullTriGrid.intEdges = Set.univ := by
  ext e; simp [Region.intEdges]

@[simp] theorem fullTriGrid_boundaryEdges : fullTriGrid.boundaryEdges = ∅ := by
  ext e; simp [Region.boundaryEdges]

@[simp] theorem fullTriGrid_vertices : fullTriGrid.vertices = Set.univ := by
  ext v
  simp only [Region.vertices, fullTriGrid_triangles, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    iff_true]
  exact ⟨⟨v, .up⟩, by simp [TriFace.vertices]⟩

/-- A triangular grid vertex `v = (a, b)` lies in the regular hexagon `⬡_n` of side length `n`
iff `|a| ≤ n`, `|b| ≤ n`, and `|a - b| ≤ n` (equivalently `v ∈ φ([0, n]³)`). -/
@[expose] def InHexagonVert (n : ℕ) (v : TriVertex) : Prop :=
  -(n : ℤ) ≤ v.a ∧ v.a ≤ n ∧ -(n : ℤ) ≤ v.b ∧ v.b ≤ n ∧ -(n : ℤ) ≤ v.a - v.b ∧ v.a - v.b ≤ n

instance (n : ℕ) (v : TriVertex) : Decidable (InHexagonVert n v) := by
  unfold InHexagonVert; infer_instance

/-- The regular hexagonal region `⬡_n` of side length `n` (`main.tex:275, 535-543`), consisting
of all unit triangles whose three vertices lie in `φ([0, n]³)`. -/
@[expose] def hexagon (n : ℕ) : Region :=
  ⟨{t | ∀ v ∈ t.vertices, InHexagonVert n v}⟩

theorem mem_hexagon_triangles_iff (n : ℕ) (t : TriFace) :
    t ∈ (hexagon n).triangles ↔ ∀ v ∈ t.vertices, InHexagonVert n v := by rfl

instance (n : ℕ) (t : TriFace) : Decidable (t ∈ (hexagon n).triangles) := by
  rw [mem_hexagon_triangles_iff]; infer_instance

theorem mem_hexagon_up_iff (n : ℕ) (v : TriVertex) :
    TriFace.mk v .up ∈ (hexagon n).triangles ↔
      -(n : ℤ) ≤ v.a ∧ v.a + 1 ≤ n ∧ -(n : ℤ) ≤ v.b ∧ v.b + 1 ≤ n ∧
      -(n : ℤ) ≤ v.a - v.b ∧ v.a + 1 - v.b ≤ n := by
  simp only [mem_hexagon_triangles_iff, TriFace.vertices, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, TriVertex.step, InHexagonVert]
  omega

theorem mem_hexagon_down_iff (n : ℕ) (v : TriVertex) :
    TriFace.mk v .down ∈ (hexagon n).triangles ↔
      -(n : ℤ) ≤ v.a ∧ v.a + 1 ≤ n ∧ -(n : ℤ) ≤ v.b ∧ v.b + 1 ≤ n ∧
      -(n : ℤ) ≤ v.a - (v.b + 1) ∧ v.a - v.b ≤ n := by
  simp only [mem_hexagon_triangles_iff, TriFace.vertices, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, TriVertex.step, InHexagonVert]
  omega

theorem mem_hexagon_vertices_iff {n : ℕ} (hn : 1 ≤ n) (v : TriVertex) :
    v ∈ (hexagon n).vertices ↔ InHexagonVert n v := by
  constructor
  · rintro ⟨t, ht, hv⟩
    exact ht v hv
  · intro hv
    rcases v with ⟨a, b⟩
    simp only [InHexagonVert] at hv
    by_cases h1 : a + 1 ≤ n ∧ b + 1 ≤ n ∧ a + 1 - b ≤ n
    · refine ⟨⟨⟨a, b⟩, .up⟩, ?_, by simp [TriFace.vertices]⟩
      rw [mem_hexagon_up_iff]; dsimp only; omega
    · by_cases h2 : a + 1 ≤ n ∧ b + 1 ≤ n ∧ -(n : ℤ) ≤ a - (b + 1)
      · refine ⟨⟨⟨a, b⟩, .down⟩, ?_, by simp [TriFace.vertices]⟩
        rw [mem_hexagon_down_iff]; dsimp only; omega
      · by_cases h3 : -(n : ℤ) ≤ a - 1 ∧ b + 1 ≤ n ∧ -(n : ℤ) ≤ (a - 1) - b
        · refine ⟨⟨⟨a - 1, b⟩, .up⟩, ?_, ?_⟩
          · rw [mem_hexagon_up_iff]; dsimp only; omega
          · simp [TriFace.vertices, TriVertex.step]
        · by_cases h4 : -(n : ℤ) ≤ a - 1 ∧ -(n : ℤ) ≤ b - 1 ∧ a - b ≤ n
          · refine ⟨⟨⟨a - 1, b - 1⟩, .up⟩, ?_, ?_⟩
            · rw [mem_hexagon_up_iff]; dsimp only; omega
            · simp [TriFace.vertices, TriVertex.step]
          · by_cases h5 : -(n : ℤ) ≤ a - 1 ∧ -(n : ℤ) ≤ b - 1 ∧ -(n : ℤ) ≤ a - b
            · refine ⟨⟨⟨a - 1, b - 1⟩, .down⟩, ?_, ?_⟩
              · rw [mem_hexagon_down_iff]; dsimp only; omega
              · simp [TriFace.vertices, TriVertex.step]
            · refine ⟨⟨⟨a, b - 1⟩, .down⟩, ?_, ?_⟩
              · rw [mem_hexagon_down_iff]; dsimp only; omega
              · simp [TriFace.vertices, TriVertex.step]

/-- Explicit `Finset` of unit triangles in `⬡_n`. -/
def hexagonTrianglesFinset (n : ℕ) : Finset TriFace :=
  let coords : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  ((coords ×ˢ coords).image (fun p => TriFace.mk ⟨p.1, p.2⟩ .up) ∪
   (coords ×ˢ coords).image (fun p => TriFace.mk ⟨p.1, p.2⟩ .down)).filter
    (fun t => t ∈ (hexagon n).triangles)

theorem mem_hexagonTrianglesFinset (n : ℕ) (t : TriFace) :
    t ∈ hexagonTrianglesFinset n ↔ t ∈ (hexagon n).triangles := by
  simp only [hexagonTrianglesFinset, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_Icc, Prod.exists, and_iff_right_iff_imp]
  intro ht
  rcases t with ⟨⟨a, b⟩, o⟩
  cases o
  · rw [mem_hexagon_up_iff] at ht
    dsimp only at ht
    exact Or.inl ⟨a, b, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩
  · rw [mem_hexagon_down_iff] at ht
    dsimp only at ht
    exact Or.inr ⟨a, b, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩

theorem hexagon_isFinite (n : ℕ) : (hexagon n).IsFinite := by
  have heq : (hexagon n).triangles = (hexagonTrianglesFinset n : Set TriFace) := by
    ext t; exact (mem_hexagonTrianglesFinset n t).symm
  rw [Region.IsFinite, heq]
  exact (hexagonTrianglesFinset n).finite_toSet

theorem hexagon_nonempty {n : ℕ} (hn : 1 ≤ n) : (hexagon n).triangles.Nonempty := by
  refine ⟨⟨⟨0, 0⟩, .up⟩, ?_⟩
  rw [mem_hexagon_up_iff]
  dsimp only
  omega

/-- Explicit `Finset` of vertices in `⬡_n`. -/
def hexagonVerticesFinset (n : ℕ) : Finset TriVertex :=
  let coords : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  ((coords ×ˢ coords).image (fun p => TriVertex.mk p.1 p.2)).filter (InHexagonVert n)

theorem mem_hexagonVerticesFinset {n : ℕ} (hn : 1 ≤ n) (v : TriVertex) :
    v ∈ hexagonVerticesFinset n ↔ v ∈ (hexagon n).vertices := by
  rw [mem_hexagon_vertices_iff hn]
  simp only [hexagonVerticesFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc, Prod.exists, and_iff_right_iff_imp]
  intro hv
  rcases v with ⟨a, b⟩
  simp only [InHexagonVert] at hv
  exact ⟨a, b, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩

/-- Explicit `Finset` of boundary edges of `⬡_n` (six sides of length `n`). -/
@[expose] def hexagonBoundaryFinset (n : ℕ) : Finset PosEdge :=
  (Finset.range n).image (fun (i : ℕ) => PosEdge.mk ⟨-(n : ℤ) + (i : ℤ), -(n : ℤ)⟩ .e1) ∪
  (Finset.range n).image (fun (i : ℕ) => PosEdge.mk ⟨(i : ℤ), (n : ℤ)⟩ .e1) ∪
  (Finset.range n).image (fun (i : ℕ) => PosEdge.mk ⟨-(n : ℤ), -(n : ℤ) + (i : ℤ)⟩ .e2) ∪
  (Finset.range n).image (fun (i : ℕ) => PosEdge.mk ⟨(n : ℤ), (i : ℤ)⟩ .e2) ∪
  (Finset.range n).image (fun (i : ℕ) => PosEdge.mk ⟨(i : ℤ) + 1, (i : ℤ) + 1 - (n : ℤ)⟩ .e3) ∪
  (Finset.range n).image (fun (i : ℕ) => PosEdge.mk ⟨-(i : ℤ), (n : ℤ) - (i : ℤ)⟩ .e3)

theorem mem_hexagonBoundaryFinset (n : ℕ) (e : PosEdge) :
    e ∈ hexagonBoundaryFinset n ↔ e ∈ (hexagon n).boundaryEdges := by
  rcases e with ⟨⟨a, b⟩, d⟩
  simp only [Region.boundaryEdges, Region.edges, Region.intEdges, Set.mem_ofPred_eq,
    PosEdge.upTriangle, PosEdge.downTriangle, PosEdge.tgt, TriVertex.step, TriVertex.stepBack,
    hexagonBoundaryFinset, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  cases d
  · simp only [PosEdge.mk.injEq, TriVertex.mk.injEq, reduceCtorEq, and_false, exists_false,
      or_false, and_true, mem_hexagon_up_iff, mem_hexagon_down_iff]
    constructor
    · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
      · exact ⟨Or.inl (by omega), fun h => by omega⟩
      · exact ⟨Or.inr (by omega), fun h => by omega⟩
    · rintro ⟨hu | hd, hni⟩
      · by_cases hb : b = -(n : ℤ)
        · left; refine ⟨(a + n).toNat, by omega, by omega, by omega⟩
        · exfalso; apply hni; exact ⟨hu, by omega⟩
      · by_cases hb : b = (n : ℤ)
        · right; refine ⟨a.toNat, by omega, by omega, by omega⟩
        · exfalso; apply hni; exact ⟨by omega, hd⟩
  · simp only [PosEdge.mk.injEq, TriVertex.mk.injEq, reduceCtorEq, and_false, exists_false,
      or_false, false_or, and_true, mem_hexagon_up_iff, mem_hexagon_down_iff]
    constructor
    · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
      · exact ⟨Or.inr (by omega), fun h => by omega⟩
      · exact ⟨Or.inl (by omega), fun h => by omega⟩
    · rintro ⟨hu | hd, hni⟩
      · by_cases ha : a = (n : ℤ)
        · right; refine ⟨b.toNat, by omega, by omega, by omega⟩
        · exfalso; apply hni; exact ⟨hu, by omega⟩
      · by_cases ha : a = -(n : ℤ)
        · left; refine ⟨(b + n).toNat, by omega, by omega, by omega⟩
        · exfalso; apply hni; exact ⟨by omega, hd⟩
  · simp only [PosEdge.mk.injEq, TriVertex.mk.injEq, reduceCtorEq, and_false, exists_false,
      false_or, and_true, mem_hexagon_up_iff, mem_hexagon_down_iff]
    constructor
    · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
      · exact ⟨Or.inr (by omega), fun h => by omega⟩
      · exact ⟨Or.inl (by omega), fun h => by omega⟩
    · rintro ⟨hu | hd, hni⟩
      · by_cases hab : a - b = -(n : ℤ)
        · right; refine ⟨(-a).toNat, by omega, by omega, by omega⟩
        · exfalso; apply hni; exact ⟨hu, by omega⟩
      · by_cases hab : a - b = (n : ℤ)
        · left; refine ⟨(a - 1).toNat, by omega, by omega, by omega⟩
        · exfalso; apply hni; exact ⟨by omega, hd⟩

/-- The regular hexagon `⬡_n` has exactly `6 * n` boundary edges. -/
theorem hexagon_boundary_card (n : ℕ) : (hexagonBoundaryFinset n).card = 6 * n := by
  have hdisj : ∀ (A B : Finset PosEdge), Disjoint A B → (A ∪ B).card = A.card + B.card :=
    fun _ _ h => Finset.card_union_of_disjoint h
  have h1 : ((Finset.range n).image
      (fun (i : ℕ) => PosEdge.mk ⟨-(n : ℤ) + (i : ℤ), -(n : ℤ)⟩ .e1)).card = n := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h; simp only [PosEdge.mk.injEq, TriVertex.mk.injEq] at h; omega
  have h2 : ((Finset.range n).image
      (fun (i : ℕ) => PosEdge.mk ⟨(i : ℤ), (n : ℤ)⟩ .e1)).card = n := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h; simp only [PosEdge.mk.injEq, TriVertex.mk.injEq] at h; omega
  have h3 : ((Finset.range n).image
      (fun (i : ℕ) => PosEdge.mk ⟨-(n : ℤ), -(n : ℤ) + (i : ℤ)⟩ .e2)).card = n := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h; simp only [PosEdge.mk.injEq, TriVertex.mk.injEq] at h; omega
  have h4 : ((Finset.range n).image
      (fun (i : ℕ) => PosEdge.mk ⟨(n : ℤ), (i : ℤ)⟩ .e2)).card = n := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h; simp only [PosEdge.mk.injEq, TriVertex.mk.injEq] at h; omega
  have h5 : ((Finset.range n).image
      (fun (i : ℕ) => PosEdge.mk ⟨(i : ℤ) + 1, (i : ℤ) + 1 - (n : ℤ)⟩ .e3)).card = n := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h; simp only [PosEdge.mk.injEq, TriVertex.mk.injEq] at h; omega
  have h6 : ((Finset.range n).image
      (fun (i : ℕ) => PosEdge.mk ⟨-(i : ℤ), (n : ℤ) - (i : ℤ)⟩ .e3)).card = n := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h; simp only [PosEdge.mk.injEq, TriVertex.mk.injEq] at h; omega
  unfold hexagonBoundaryFinset
  rw [hdisj, hdisj, hdisj, hdisj, hdisj, h1, h2, h3, h4, h5, h6]
  · omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_range]
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, heq⟩
    simp only [PosEdge.mk.injEq, TriVertex.mk.injEq] at heq; omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_image]
    rintro _ (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) ⟨j, _, heq⟩ <;> simp at heq
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rintro _ ((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, hi, rfl⟩) ⟨j, hj, heq⟩
    · simp at heq
    · simp at heq
    · simp only [PosEdge.mk.injEq, TriVertex.mk.injEq] at heq; omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_image]
    rintro _ (((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) ⟨j, _, heq⟩ <;>
      simp at heq
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rintro _ ((((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, hi, rfl⟩)
      ⟨j, hj, heq⟩
    · simp at heq
    · simp at heq
    · simp at heq
    · simp at heq
    · simp only [PosEdge.mk.injEq, TriVertex.mk.injEq] at heq; omega

/-- The regular hexagon `⬡_n` has exactly `6 * n ^ 2` unit triangles. -/
theorem hexagon_triangles_card (n : ℕ) : (hexagonTrianglesFinset n).card = 6 * n ^ 2 := by
  have hup_eq : (hexagonTrianglesFinset n).filter (fun t => t.orient = .up) =
      ((Finset.range n ×ˢ Finset.range n).image
          (fun p => TriFace.mk ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ .up) ∪
       (Finset.range n ×ˢ Finset.range n).image
          (fun p => TriFace.mk ⟨-(p.1 : ℤ) - 1, (p.2 : ℤ) - (p.1 : ℤ)⟩ .up)) ∪
      (Finset.range n ×ˢ Finset.range n).image
          (fun p => TriFace.mk ⟨(p.1 : ℤ) - (p.2 : ℤ) - 1, -(p.2 : ℤ) - 1⟩ .up) := by
    ext t
    simp only [Finset.mem_filter, mem_hexagonTrianglesFinset, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, Finset.mem_range, Prod.exists]
    rcases t with ⟨⟨a, b⟩, o⟩
    cases o
    · simp only [and_true, mem_hexagon_up_iff, TriFace.mk.injEq, TriVertex.mk.injEq]
      constructor
      · intro h
        by_cases ha : 0 ≤ a
        · by_cases hb : 0 ≤ b
          · exact Or.inl (Or.inl ⟨a.toNat, b.toNat, ⟨by omega, by omega⟩, by omega, by omega⟩)
          · exact Or.inr ⟨(a - b).toNat, (-1 - b).toNat, ⟨by omega, by omega⟩, by omega, by omega⟩
        · by_cases hba : a < b
          · exact Or.inl (Or.inr ⟨(-1 - a).toNat, (b - a - 1).toNat, ⟨by omega, by omega⟩,
              by omega, by omega⟩)
          · exact Or.inr ⟨(a - b).toNat, (-1 - b).toNat, ⟨by omega, by omega⟩, by omega, by omega⟩
      · rintro ((⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩ | ⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩) |
          ⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩) <;> omega
    · simp
  have hdown_eq : (hexagonTrianglesFinset n).filter (fun t => t.orient = .down) =
      ((Finset.range n ×ˢ Finset.range n).image
          (fun p => TriFace.mk ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ .down) ∪
       (Finset.range n ×ˢ Finset.range n).image
          (fun p => TriFace.mk ⟨(p.1 : ℤ) - (p.2 : ℤ), -(p.2 : ℤ) - 1⟩ .down)) ∪
      (Finset.range n ×ˢ Finset.range n).image
          (fun p => TriFace.mk ⟨-(p.1 : ℤ) - 1, (p.2 : ℤ) - (p.1 : ℤ) - 1⟩ .down) := by
    ext t
    simp only [Finset.mem_filter, mem_hexagonTrianglesFinset, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, Finset.mem_range, Prod.exists]
    rcases t with ⟨⟨a, b⟩, o⟩
    cases o
    · simp
    · simp only [and_true, mem_hexagon_down_iff, TriFace.mk.injEq, TriVertex.mk.injEq]
      constructor
      · intro h
        by_cases ha : 0 ≤ a
        · by_cases hb : 0 ≤ b
          · exact Or.inl (Or.inl ⟨a.toNat, b.toNat, ⟨by omega, by omega⟩, by omega, by omega⟩)
          · exact Or.inl (Or.inr ⟨(a - b - 1).toNat, (-1 - b).toNat, ⟨by omega, by omega⟩,
              by omega, by omega⟩)
        · by_cases hab : b < a
          · exact Or.inl (Or.inr ⟨(a - b - 1).toNat, (-1 - b).toNat, ⟨by omega, by omega⟩,
              by omega, by omega⟩)
          · exact Or.inr ⟨(-1 - a).toNat, (b - a).toNat, ⟨by omega, by omega⟩, by omega, by omega⟩
      · rintro ((⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩ | ⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩) |
          ⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩) <;> omega
  have hsplit : (hexagonTrianglesFinset n).card =
      ((hexagonTrianglesFinset n).filter (fun t => t.orient = .up)).card +
      ((hexagonTrianglesFinset n).filter (fun t => t.orient = .down)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext t
      rcases t with ⟨v, o⟩
      cases o <;> simp
    · rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      cases h2.2
  have hcard_prod : (Finset.range n ×ˢ Finset.range n).card = n ^ 2 := by
    rw [Finset.card_product, Finset.card_range, sq]
  have hup_card : ((hexagonTrianglesFinset n).filter (fun t => t.orient = .up)).card =
      3 * n ^ 2 := by
    rw [hup_eq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective, Finset.card_image_of_injective,
      Finset.card_image_of_injective, hcard_prod]
    · omega
    · intro p q h; simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at h; ext <;> omega
    · intro p q h; simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at h; ext <;> omega
    · intro p q h; simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at h; ext <;> omega
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      rintro _ ⟨i, j, _, rfl⟩ ⟨i', j', _, heq⟩
      simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at heq; omega
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
        Prod.exists]
      rintro _ (⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩) ⟨i', j', _, heq⟩ <;>
        (simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at heq; omega)
  have hdown_card : ((hexagonTrianglesFinset n).filter (fun t => t.orient = .down)).card =
      3 * n ^ 2 := by
    rw [hdown_eq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective, Finset.card_image_of_injective,
      Finset.card_image_of_injective, hcard_prod]
    · omega
    · intro p q h; simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at h; ext <;> omega
    · intro p q h; simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at h; ext <;> omega
    · intro p q h; simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at h; ext <;> omega
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      rintro _ ⟨i, j, _, rfl⟩ ⟨i', j', _, heq⟩
      simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at heq; omega
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
        Prod.exists]
      rintro _ (⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩) ⟨i', j', _, heq⟩ <;>
        (simp only [TriFace.mk.injEq, TriVertex.mk.injEq] at heq; omega)
  omega

/-- The regular hexagon `⬡_n` has exactly `3 * n ^ 2 + 3 * n + 1` vertices. -/
theorem hexagon_vertices_card (n : ℕ) :
    (hexagonVerticesFinset n).card = 3 * n ^ 2 + 3 * n + 1 := by
  have heq : hexagonVerticesFinset n =
      ({TriVertex.mk 0 0} ∪
       (Finset.range n ×ˢ Finset.range (n + 1)).image
         (fun p => TriVertex.mk ((p.1 : ℤ) + 1) (p.2 : ℤ))) ∪
      ((Finset.range n ×ˢ Finset.range (n + 1)).image
         (fun p => TriVertex.mk (-(p.2 : ℤ)) ((p.1 : ℤ) + 1 - (p.2 : ℤ))) ∪
       (Finset.range n ×ˢ Finset.range (n + 1)).image
         (fun p => TriVertex.mk ((p.2 : ℤ) - (p.1 : ℤ) - 1) (-(p.1 : ℤ) - 1))) := by
    ext v
    simp only [hexagonVerticesFinset, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Finset.mem_singleton, Prod.exists,
      InHexagonVert]
    rcases v with ⟨a, b⟩
    simp only [TriVertex.mk.injEq]
    constructor
    · rintro ⟨_, ha1, ha2, hb1, hb2, hab1, hab2⟩
      by_cases h0 : a = 0 ∧ b = 0
      · exact Or.inl (Or.inl h0)
      · by_cases h1 : 0 < a ∧ 0 ≤ b
        · exact Or.inl (Or.inr ⟨(a - 1).toNat, b.toNat, ⟨by omega, by omega⟩, by omega, by omega⟩)
        · by_cases h2 : a ≤ 0 ∧ a < b
          · exact Or.inr (Or.inl ⟨(b - a - 1).toNat, (-a).toNat, ⟨by omega, by omega⟩,
              by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨(-b - 1).toNat, (a - b).toNat, ⟨by omega, by omega⟩,
              by omega, by omega⟩)
    · rintro ((⟨rfl, rfl⟩ | ⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩) |
        (⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩ | ⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩)) <;>
        exact ⟨⟨_, _, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl, rfl⟩,
          by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hprod : (Finset.range n ×ˢ Finset.range (n + 1)).card = n * (n + 1) := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  rw [heq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_singleton, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Finset.card_image_of_injective, hprod]
  · nlinarith
  · intro p q h; simp only [TriVertex.mk.injEq] at h; ext <;> omega
  · intro p q h; simp only [TriVertex.mk.injEq] at h; ext <;> omega
  · intro p q h; simp only [TriVertex.mk.injEq] at h; ext <;> omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    rintro _ ⟨i, j, _, rfl⟩ ⟨i', j', _, heq⟩
    simp only [TriVertex.mk.injEq] at heq; omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists]
    rintro _ rfl ⟨i, j, _, heq⟩
    simp only [TriVertex.mk.injEq] at heq; omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    rintro _ (rfl | ⟨i, j, _, rfl⟩) (⟨i', j', _, heq⟩ | ⟨i', j', _, heq⟩) <;>
      (simp only [TriVertex.mk.injEq] at heq; omega)

/-! ### Semantic Projection & Constructor API -/

@[simp] theorem Dir.next_e1 : Dir.e1.next = .e2 := rfl
@[simp] theorem Dir.next_e2 : Dir.e2.next = .e3 := rfl
@[simp] theorem Dir.next_e3 : Dir.e3.next = .e1 := rfl
@[simp] theorem Dir.prev_e1 : Dir.e1.prev = .e3 := rfl
@[simp] theorem Dir.prev_e2 : Dir.e2.prev = .e1 := rfl
@[simp] theorem Dir.prev_e3 : Dir.e3.prev = .e2 := rfl

@[simp] theorem Cube.shift_x (c : Cube) (k : ℤ) : (c.shift k).x = c.x + k := rfl
@[simp] theorem Cube.shift_y (c : Cube) (k : ℤ) : (c.shift k).y = c.y + k := rfl
@[simp] theorem Cube.shift_z (c : Cube) (k : ℤ) : (c.shift k).z = c.z + k := rfl
@[simp] theorem Cube.step_e1 (c : Cube) : c.step .e1 = ⟨c.x + 1, c.y, c.z⟩ := rfl
@[simp] theorem Cube.step_e2 (c : Cube) : c.step .e2 = ⟨c.x, c.y + 1, c.z⟩ := rfl
@[simp] theorem Cube.step_e3 (c : Cube) : c.step .e3 = ⟨c.x, c.y, c.z + 1⟩ := rfl
@[simp] theorem Cube.stepBack_e1 (c : Cube) : c.stepBack .e1 = ⟨c.x - 1, c.y, c.z⟩ := rfl
@[simp] theorem Cube.stepBack_e2 (c : Cube) : c.stepBack .e2 = ⟨c.x, c.y - 1, c.z⟩ := rfl
@[simp] theorem Cube.stepBack_e3 (c : Cube) : c.stepBack .e3 = ⟨c.x, c.y, c.z - 1⟩ := rfl
@[simp] theorem Cube.proj_a (c : Cube) : c.proj.a = c.x - c.z := rfl
@[simp] theorem Cube.proj_b (c : Cube) : c.proj.b = c.y - c.z := rfl

theorem TriVertex.baseHeight_eq_add (v : TriVertex) : v.baseHeight = v.a + v.b := rfl
@[simp] theorem TriVertex.lift_x (v : TriVertex) (k : ℤ) : (v.lift k).x = v.a + k := rfl
@[simp] theorem TriVertex.lift_y (v : TriVertex) (k : ℤ) : (v.lift k).y = v.b + k := rfl
@[simp] theorem TriVertex.lift_z (v : TriVertex) (k : ℤ) : (v.lift k).z = k := rfl
@[simp] theorem TriVertex.step_e1 (v : TriVertex) : v.step .e1 = ⟨v.a + 1, v.b⟩ := rfl
@[simp] theorem TriVertex.step_e2 (v : TriVertex) : v.step .e2 = ⟨v.a, v.b + 1⟩ := rfl
@[simp] theorem TriVertex.step_e3 (v : TriVertex) : v.step .e3 = ⟨v.a - 1, v.b - 1⟩ := rfl
@[simp] theorem TriVertex.stepBack_e1 (v : TriVertex) : v.stepBack .e1 = ⟨v.a - 1, v.b⟩ := rfl
@[simp] theorem TriVertex.stepBack_e2 (v : TriVertex) : v.stepBack .e2 = ⟨v.a, v.b - 1⟩ := rfl
@[simp] theorem TriVertex.stepBack_e3 (v : TriVertex) :
    v.stepBack .e3 = ⟨v.a + 1, v.b + 1⟩ := rfl

theorem PosEdge.tgt_eq_step (e : PosEdge) : e.tgt = e.src.step e.dir := rfl
@[simp] theorem PosEdge.tgt_mk (v : TriVertex) (d : Dir) :
    (PosEdge.mk v d).tgt = v.step d := rfl
theorem PosEdge.leftVertex_eq_stepBack (e : PosEdge) :
    e.leftVertex = e.src.stepBack e.dir.prev := rfl
theorem PosEdge.rightVertex_eq_stepBack (e : PosEdge) :
    e.rightVertex = e.src.stepBack e.dir.next := rfl
@[simp] theorem PosEdge.leftVertex_mk (v : TriVertex) (d : Dir) :
    (PosEdge.mk v d).leftVertex = v.stepBack d.prev := rfl
@[simp] theorem PosEdge.rightVertex_mk (v : TriVertex) (d : Dir) :
    (PosEdge.mk v d).rightVertex = v.stepBack d.next := rfl
@[simp] theorem PosEdge.upTriangle_e1 (v : TriVertex) :
    (PosEdge.mk v .e1).upTriangle = ⟨v, .up⟩ := rfl
@[simp] theorem PosEdge.upTriangle_e2 (v : TriVertex) :
    (PosEdge.mk v .e2).upTriangle = ⟨⟨v.a - 1, v.b⟩, .up⟩ := rfl
@[simp] theorem PosEdge.upTriangle_e3 (v : TriVertex) :
    (PosEdge.mk v .e3).upTriangle = ⟨⟨v.a - 1, v.b - 1⟩, .up⟩ := rfl
@[simp] theorem PosEdge.downTriangle_e1 (v : TriVertex) :
    (PosEdge.mk v .e1).downTriangle = ⟨⟨v.a, v.b - 1⟩, .down⟩ := rfl
@[simp] theorem PosEdge.downTriangle_e2 (v : TriVertex) :
    (PosEdge.mk v .e2).downTriangle = ⟨v, .down⟩ := rfl
@[simp] theorem PosEdge.downTriangle_e3 (v : TriVertex) :
    (PosEdge.mk v .e3).downTriangle = ⟨⟨v.a - 1, v.b - 1⟩, .down⟩ := rfl

@[simp] theorem TriFace.edge_up_e1 (v : TriVertex) :
    (TriFace.mk v .up).edge .e1 = ⟨v, .e1⟩ := rfl
@[simp] theorem TriFace.edge_up_e2 (v : TriVertex) :
    (TriFace.mk v .up).edge .e2 = ⟨⟨v.a + 1, v.b⟩, .e2⟩ := rfl
@[simp] theorem TriFace.edge_up_e3 (v : TriVertex) :
    (TriFace.mk v .up).edge .e3 = ⟨⟨v.a + 1, v.b + 1⟩, .e3⟩ := rfl
@[simp] theorem TriFace.edge_down_e1 (v : TriVertex) :
    (TriFace.mk v .down).edge .e1 = ⟨⟨v.a, v.b + 1⟩, .e1⟩ := rfl
@[simp] theorem TriFace.edge_down_e2 (v : TriVertex) :
    (TriFace.mk v .down).edge .e2 = ⟨v, .e2⟩ := rfl
@[simp] theorem TriFace.edge_down_e3 (v : TriVertex) :
    (TriFace.mk v .down).edge .e3 = ⟨⟨v.a + 1, v.b + 1⟩, .e3⟩ := rfl
theorem TriFace.vertices_up (v : TriVertex) :
    (TriFace.mk v .up).vertices = {v, v.step .e1, (v.step .e1).step .e2} := rfl
theorem TriFace.vertices_down (v : TriVertex) :
    (TriFace.mk v .down).vertices = {v, v.step .e2, (v.step .e2).step .e1} := rfl
theorem TriFace.edges_eq_finset (t : TriFace) :
    t.edges = {t.edge .e1, t.edge .e2, t.edge .e3} := rfl

theorem SquareFace.corners_eq_finset (f : SquareFace) :
    f.corners = {f.base.step f.dir, (f.base.step f.dir).step f.dir.next,
      (f.base.step f.dir).step f.dir.prev, f.base.shift 1} := rfl
@[simp] theorem SquareFace.projEdge_mk (c : Cube) (d : Dir) :
    (SquareFace.mk c d).projEdge = ⟨c.proj, d⟩ := rfl
theorem SquareFace.projEdge_eq_mk (f : SquareFace) :
    f.projEdge = ⟨f.base.proj, f.dir⟩ := rfl
@[simp] theorem SquareFace.shift_base (f : SquareFace) (k : ℤ) :
    (f.shift k).base = f.base.shift k := rfl
@[simp] theorem SquareFace.shift_dir (f : SquareFace) (k : ℤ) :
    (f.shift k).dir = f.dir := rfl

@[simp] theorem Region.mem_cubes_iff (R : Region) (c : Cube) :
    c ∈ R.cubes ↔ c.proj ∈ R.vertices := by rfl

theorem inHexagonVert_iff (n : ℕ) (v : TriVertex) :
    InHexagonVert n v ↔
      -(n : ℤ) ≤ v.a ∧ v.a ≤ n ∧ -(n : ℤ) ≤ v.b ∧ v.b ≤ n ∧
      -(n : ℤ) ≤ v.a - v.b ∧ v.a - v.b ≤ n := by rfl

theorem mem_hexagon_boundaryEdges_iff (n : ℕ) (e : PosEdge) :
    e ∈ (hexagon n).boundaryEdges ↔
      (∃ k < n, e = ⟨⟨-(n : ℤ) + k, -(n : ℤ)⟩, .e1⟩) ∨
      (∃ k < n, e = ⟨⟨k, n⟩, .e1⟩) ∨
      (∃ k < n, e = ⟨⟨-(n : ℤ), -(n : ℤ) + k⟩, .e2⟩) ∨
      (∃ k < n, e = ⟨⟨n, k⟩, .e2⟩) ∨
      (∃ k < n, e = ⟨⟨(k : ℤ) + 1, (k : ℤ) + 1 - n⟩, .e3⟩) ∨
      (∃ k < n, e = ⟨⟨-(k : ℤ), (n : ℤ) - k⟩, .e3⟩) := by
  rw [← mem_hexagonBoundaryFinset]
  simp only [hexagonBoundaryFinset, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    or_assoc]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
        ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩))))
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
        ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩))))

end Papers.arxiv_2603_02476
