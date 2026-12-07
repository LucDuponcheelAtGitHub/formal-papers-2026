module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Mullhaupt, "An A-B-C Coordinate
   Encoding for Exact Boundary-Cycle Extraction on Hexagonal Lattices", arXiv:2610.25451,
   https://arxiv.org/abs/2610.25451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpinGlassConformalKPZ.HexDomains
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2610_25451.RecordsAndNeighbors

/-!
# Primal--Dual Isomorphism and Role-Qualified Hexagonal Incidence

Formalization of the bijection between staggered-row cell coordinates and Eisenstein triangular
lattice coordinates, the six Voronoi dual directed edges per cell, the graph isomorphism between
the role-qualified A--B--C bipartite incidence graph and `ProbabilityTheory.hexGraph`, exact
Voronoi cell and edge correspondences, and degree-four failure under role collapse.

## Main declarations

- `staggeredToTri`, `triToStaggered`, `staggeredToTriEquiv`,
  `staggeredToTri_add_neighborOffset`, `staggeredAdj_iff_triangularAdj`: staggered-to-triangular
  bijection.
- `cellHexEdge`, `hexLeft_cellHexEdge`, `hexRight_cellHexEdge`, `hexRev_cellHexEdge`,
  `cellHexEdge_injective`, `hexLeft_eq_iff_exists_cellHexEdge`, `bdryNext_cellHexEdge`: six
  Voronoi directed dual edges per cell.
- `abcBipartiteGraph`, `abcBipartiteGraph_colorable`, `roleVertexToHexVertex`,
  `hexVertexToRoleVertex`, `roleVertexToHexVertexEquiv`,
  `edgeRecordSym2_map_roleVertexToHexVertex`, `abcToHexGraphIso`: role-qualified graph isomorphism
  to `hexGraph`.
- `abcNeighbors`, `abcBipartiteGraph_neighborSet_ncard`,
  `mem_incidentCells_iff_hexEmbed_mem_voronoi`, `IsHexEdgeRecord`,
  `ncard_edgeRecord_cells_eq_two`, `abcEdgeEquiv`, `abcEdgeToHexEdgeEquiv`,
  `voronoi_inter_eq_dualSeg`, `dualSeg_cellHexEdge_eq_voronoi_inter`,
  `dualSeg_subset_voronoi_iff`, `mem_cellRecordsFinset_iff_dualSeg_subset_voronoi`,
  `mem_edgeRecordSym2_iff_hexEmbed_mem_dualSeg`: trivalence, two-cell edge uniqueness, edge
  bijections, cell--edge and edge--vertex incidence correspondences.
- `unqualifiedCellGraph`, `unqualifiedCellSelfNeighbors`,
  `ncard_neighborSet_unqualifiedCellGraph_self`, `unqualifiedCellGraph_degree_self`: role-collapse
  degree-4 witness.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section 6 ("Global endpoint incidence",
  Theorem 6.1 and Remark 6.2, `hexagones_boundary.tex:122-136`): all main declarations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25451

section StaggeredToTriangular

/-- Map from staggered-row cell coordinates `(x, y)` to Eisenstein triangular lattice
coordinates `(x + ⌊(y + 1) / 2⌋, y)`. -/
@[expose]
def staggeredToTri (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + (p.2 + 1) / 2, p.2)

theorem staggeredToTri_def (p : ℤ × ℤ) :
    staggeredToTri p = (p.1 + (p.2 + 1) / 2, p.2) := by rfl
@[simp] theorem staggeredToTri_mk (x y : ℤ) :
    staggeredToTri (x, y) = (x + (y + 1) / 2, y) := by rfl
@[simp] theorem staggeredToTri_fst (p : ℤ × ℤ) :
    (staggeredToTri p).1 = p.1 + (p.2 + 1) / 2 := by rfl
@[simp] theorem staggeredToTri_snd (p : ℤ × ℤ) : (staggeredToTri p).2 = p.2 := by rfl

/-- Evaluation of `staggeredToTri` on even rows `y % 2 = 0`. -/
theorem staggeredToTri_even (x y : ℤ) (hy : y % 2 = 0) :
    staggeredToTri (x, y) = (x + y / 2, y) := by
  rw [staggeredToTri_mk]
  exact Prod.ext (by omega) rfl

/-- Evaluation of `staggeredToTri` on odd rows `y % 2 = 1`. -/
theorem staggeredToTri_odd (x y : ℤ) (hy : y % 2 = 1) :
    staggeredToTri (x, y) = (x + y / 2 + 1, y) := by
  rw [staggeredToTri_mk]
  exact Prod.ext (by omega) rfl

/-- Inverse map from Eisenstein triangular lattice coordinates `(u, v)` to staggered-row cell
coordinates `(u - ⌊(v + 1) / 2⌋, v)`. -/
@[expose]
def triToStaggered (q : ℤ × ℤ) : ℤ × ℤ :=
  (q.1 - (q.2 + 1) / 2, q.2)

theorem triToStaggered_def (q : ℤ × ℤ) :
    triToStaggered q = (q.1 - (q.2 + 1) / 2, q.2) := by rfl
@[simp] theorem triToStaggered_mk (u v : ℤ) :
    triToStaggered (u, v) = (u - (v + 1) / 2, v) := by rfl
@[simp] theorem triToStaggered_fst (q : ℤ × ℤ) :
    (triToStaggered q).1 = q.1 - (q.2 + 1) / 2 := by rfl
@[simp] theorem triToStaggered_snd (q : ℤ × ℤ) : (triToStaggered q).2 = q.2 := by rfl

@[simp] theorem triToStaggered_staggeredToTri (p : ℤ × ℤ) :
    triToStaggered (staggeredToTri p) = p := by rcases p with ⟨x, y⟩; simp

@[simp] theorem staggeredToTri_triToStaggered (q : ℤ × ℤ) :
    staggeredToTri (triToStaggered q) = q := by rcases q with ⟨u, v⟩; simp

/-- Bijection between staggered-row cell coordinates and Eisenstein triangular lattice
coordinates. -/
@[expose]
def staggeredToTriEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := staggeredToTri
  invFun := triToStaggered
  left_inv := triToStaggered_staggeredToTri
  right_inv := staggeredToTri_triToStaggered

theorem staggeredToTriEquiv_def : ⇑staggeredToTriEquiv = staggeredToTri := by rfl
@[simp] theorem staggeredToTriEquiv_apply (p : ℤ × ℤ) :
    staggeredToTriEquiv p = staggeredToTri p := by rfl
@[simp] theorem staggeredToTriEquiv_symm_apply (q : ℤ × ℤ) :
    staggeredToTriEquiv.symm q = triToStaggered q := by rfl

/-- `staggeredToTri` carries the parity-dependent `neighborOffset` steps to the six uniform
unit steps of the Eisenstein triangular lattice. -/
theorem staggeredToTri_add_neighborOffset (x y : ℤ) (i : Fin 6) :
    staggeredToTri ((x, y) + neighborOffset y i) =
      staggeredToTri (x, y) + match i with
        | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1)
        | 3 => (-1, 0) | 4 => (-1, -1) | 5 => (0, -1) := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · fin_cases i <;> simp [neighborOffset_even y hy] <;> omega
  · fin_cases i <;> simp [neighborOffset_odd y hy] <;> omega

/-- Staggered-row neighbor adjacency corresponds under `staggeredToTri` to adjacency in
`SimpleGraph.triangularLatticeGraph`. -/
theorem staggeredAdj_iff_triangularAdj (p q : ℤ × ℤ) :
    (∃ i : Fin 6, q = p + neighborOffset p.2 i) ↔
      SimpleGraph.triangularLatticeGraph.Adj (staggeredToTri p) (staggeredToTri q) := by
  rcases p with ⟨x, y⟩
  rw [← SimpleGraph.mem_triangularNeighbors, SimpleGraph.triangularNeighbors_def]
  constructor
  · rintro ⟨i, rfl⟩
    rw [staggeredToTri_add_neighborOffset]
    fin_cases i <;> simp [sub_eq_add_neg]
  · intro hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    have hstep : ∀ i : Fin 6,
        staggeredToTri q = staggeredToTri ((x, y) + neighborOffset y i) →
          ∃ j : Fin 6, q = (x, y) + neighborOffset y j := fun i hi ↦
      ⟨i, staggeredToTriEquiv.injective hi⟩
    rcases hq with h0 | h3 | h2 | h5 | h1 | h4
    · exact hstep 0
        (by rw [h0, staggeredToTri_add_neighborOffset]; exact Prod.ext (by simp) (by simp))
    · exact hstep 3
        (by rw [h3, staggeredToTri_add_neighborOffset]; exact Prod.ext (by simp; omega) (by simp))
    · exact hstep 2
        (by rw [h2, staggeredToTri_add_neighborOffset]; exact Prod.ext (by simp) (by simp))
    · exact hstep 5
        (by rw [h5, staggeredToTri_add_neighborOffset]; exact Prod.ext (by simp) (by simp; omega))
    · exact hstep 1
        (by rw [h1, staggeredToTri_add_neighborOffset]; exact Prod.ext (by simp) (by simp))
    · exact hstep 4 (by
        rw [h4, staggeredToTri_add_neighborOffset]
        exact Prod.ext (by simp; omega) (by simp; omega))

end StaggeredToTriangular

section CellVoronoiEdges

/-- The six counterclockwise Voronoi directed dual edges surrounding triangular lattice cell `p`,
indexed so `0..5` match local cell records `e_1..e_6`. -/
@[expose]
def cellHexEdge (p : ℤ × ℤ) (i : Fin 6) : ProbabilityTheory.HexDirEdge :=
  match i with
  | 0 => ProbabilityTheory.hexEdge1 p
  | 1 => ProbabilityTheory.hexEdge2 p
  | 2 => ProbabilityTheory.hexEdge3 p
  | 3 => ProbabilityTheory.hexEdge4 p
  | 4 => ProbabilityTheory.hexEdge5 p
  | 5 => ProbabilityTheory.hexEdge0 p

theorem cellHexEdge_def (p : ℤ × ℤ) (i : Fin 6) :
    cellHexEdge p i = match i with
      | 0 => ProbabilityTheory.hexEdge1 p
      | 1 => ProbabilityTheory.hexEdge2 p
      | 2 => ProbabilityTheory.hexEdge3 p
      | 3 => ProbabilityTheory.hexEdge4 p
      | 4 => ProbabilityTheory.hexEdge5 p
      | 5 => ProbabilityTheory.hexEdge0 p := by rfl

@[simp] theorem cellHexEdge_zero (p : ℤ × ℤ) :
    cellHexEdge p 0 = ProbabilityTheory.hexEdge1 p := by rfl
@[simp] theorem cellHexEdge_one (p : ℤ × ℤ) :
    cellHexEdge p 1 = ProbabilityTheory.hexEdge2 p := by rfl
@[simp] theorem cellHexEdge_two (p : ℤ × ℤ) :
    cellHexEdge p 2 = ProbabilityTheory.hexEdge3 p := by rfl
@[simp] theorem cellHexEdge_three (p : ℤ × ℤ) :
    cellHexEdge p 3 = ProbabilityTheory.hexEdge4 p := by rfl
@[simp] theorem cellHexEdge_four (p : ℤ × ℤ) :
    cellHexEdge p 4 = ProbabilityTheory.hexEdge5 p := by rfl
@[simp] theorem cellHexEdge_five (p : ℤ × ℤ) :
    cellHexEdge p 5 = ProbabilityTheory.hexEdge0 p := by rfl

@[simp] theorem hexLeft_cellHexEdge (p : ℤ × ℤ) (i : Fin 6) :
    ProbabilityTheory.hexLeft (cellHexEdge p i) = p := by
  fin_cases i <;> simp

/-- The right-hand Voronoi cell across `cellHexEdge (staggeredToTri (x, y)) i` corresponds via
`staggeredToTri` to the staggered neighbor `(x, y) + neighborOffset y i`. -/
theorem hexRight_cellHexEdge (x y : ℤ) (i : Fin 6) :
    ProbabilityTheory.hexRight (cellHexEdge (staggeredToTri (x, y)) i) =
      staggeredToTri ((x, y) + neighborOffset y i) := by
  rw [staggeredToTri_add_neighborOffset]
  fin_cases i <;> simp [sub_eq_add_neg]

private lemma hexRev_eq_of_eval {e₁ e₂ : ProbabilityTheory.HexDirEdge}
    {p₁ p₂ : ℤ × ℤ} {b₁ b₂ : Bool} {j₁ j₂ : Fin 3}
    (h₁ : e₁ = ((p₁, b₁), j₁)) (h₂ : e₂ = ((p₂, b₂), j₂))
    (hn : ProbabilityTheory.hexNeighbor (p₁, b₁) j₁ = (p₂, b₂))
    (hr : ProbabilityTheory.hexRevIdx (p₁, b₁) j₁ = j₂) :
    ProbabilityTheory.hexRev e₁ = e₂ := by
  rw [h₁, h₂, ProbabilityTheory.hexRev_def, hn, hr]

/-- Reversing `cellHexEdge p i` yields `cellHexEdge` of the right-hand cell at opposite index
`i + 3`. -/
theorem hexRev_cellHexEdge (p : ℤ × ℤ) (i : Fin 6) :
    ProbabilityTheory.hexRev (cellHexEdge p i) =
      cellHexEdge (ProbabilityTheory.hexRight (cellHexEdge p i)) (i + 3) := by
  rcases p with ⟨x, y⟩
  match i with
  | 0 =>
    rw [cellHexEdge_zero, ProbabilityTheory.hexRight_hexEdge1]
    exact hexRev_eq_of_eval rfl rfl (by simp) (by simp)
  | 1 =>
    rw [cellHexEdge_one, ProbabilityTheory.hexRight_hexEdge2]
    exact hexRev_eq_of_eval rfl rfl (by simp) (by simp)
  | 2 =>
    rw [cellHexEdge_two, ProbabilityTheory.hexRight_hexEdge3]
    exact hexRev_eq_of_eval rfl rfl (by simp [sub_eq_add_neg]) (by simp)
  | 3 =>
    rw [cellHexEdge_three, ProbabilityTheory.hexRight_hexEdge4]
    exact hexRev_eq_of_eval rfl rfl (by simp [sub_eq_add_neg]) (by simp)
  | 4 =>
    rw [cellHexEdge_four, ProbabilityTheory.hexRight_hexEdge5]
    exact hexRev_eq_of_eval rfl rfl (by simp) (by simp)
  | 5 =>
    rw [cellHexEdge_five, ProbabilityTheory.hexRight_hexEdge0]
    exact hexRev_eq_of_eval rfl rfl (by simp) (by simp)

/-- The six directed dual edges around a fixed cell `p` are pairwise distinct. -/
theorem cellHexEdge_injective (p : ℤ × ℤ) : Function.Injective (cellHexEdge p) := by
  intro i j hij
  have hR := congrArg ProbabilityTheory.hexRight hij
  fin_cases i <;> fin_cases j <;> simp at hR <;> first | rfl | omega

/-- A directed dual edge `e` has `hexLeft e = p` if and only if `e` is one of the six local
edges `cellHexEdge p i`. -/
theorem hexLeft_eq_iff_exists_cellHexEdge (e : ProbabilityTheory.HexDirEdge) (p : ℤ × ℤ) :
    ProbabilityTheory.hexLeft e = p ↔ ∃ i : Fin 6, cellHexEdge p i = e := by
  constructor
  · rcases e with ⟨⟨⟨m, n⟩, b⟩, j⟩
    intro h
    rw [ProbabilityTheory.hexLeft_def] at h
    cases b
    · match j with
      | 0 => refine ⟨4, ?_⟩; change (((p.1 - 1, p.2 - 1), false), 0) = _; rw [← h]; simp
      | 1 => refine ⟨0, ?_⟩; change (((p.1, p.2 - 1), false), 1) = _; rw [← h]; simp
      | 2 => refine ⟨2, ?_⟩; change (((p.1, p.2), false), 2) = _; rw [← h]; simp
    · match j with
      | 0 => refine ⟨5, ?_⟩; change (((p.1 - 1, p.2 - 1), true), 0) = _; rw [← h]; simp
      | 1 => refine ⟨1, ?_⟩; change (((p.1, p.2), true), 1) = _; rw [← h]; simp
      | 2 => refine ⟨3, ?_⟩; change (((p.1 - 1, p.2), true), 2) = _; rw [← h]; simp
  · rintro ⟨i, rfl⟩
    exact hexLeft_cellHexEdge p i

/-- Uniform counterclockwise boundary-transition rule along `cellHexEdge p i` for any finite
cell domain `D`. -/
theorem bdryNext_cellHexEdge (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (i : Fin 6) :
    ProbabilityTheory.bdryNext D (cellHexEdge p i) =
      if ProbabilityTheory.hexRight (cellHexEdge p (i + 1)) ∈ D then
        cellHexEdge (ProbabilityTheory.hexRight (cellHexEdge p (i + 1))) (i + 5)
      else
        cellHexEdge p (i + 1) := by
  match i with
  | 0 => simp [ProbabilityTheory.bdryNext_hexEdge1]
  | 1 => simp [ProbabilityTheory.bdryNext_hexEdge2]
  | 2 => simp [ProbabilityTheory.bdryNext_hexEdge3]
  | 3 => simp [ProbabilityTheory.bdryNext_hexEdge4]
  | 4 => simp [ProbabilityTheory.bdryNext_hexEdge5]
  | 5 => simp [ProbabilityTheory.bdryNext_hexEdge0]

end CellVoronoiEdges

section IncidenceGraphAndIsomorphism

/-- The global role-qualified bipartite incidence graph generated by all local edge records
`cellRecord x y i`. -/
def abcBipartiteGraph : SimpleGraph RoleVertex :=
  SimpleGraph.fromEdgeSet
    (Set.range fun t : (ℤ × ℤ) × Fin 6 ↦ edgeRecordSym2 (cellRecord t.1.1 t.1.2 t.2))

theorem abcBipartiteGraph_def :
    abcBipartiteGraph =
      SimpleGraph.fromEdgeSet
        (Set.range fun t : (ℤ × ℤ) × Fin 6 ↦ edgeRecordSym2 (cellRecord t.1.1 t.1.2 t.2)) := by
  rfl

@[simp] theorem abcBipartiteGraph_adj_iff (u v : RoleVertex) :
    abcBipartiteGraph.Adj u v ↔
      ∃ (x y : ℤ) (i : Fin 6), s(u, v) = edgeRecordSym2 (cellRecord x y i) := by
  rw [abcBipartiteGraph_def, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨⟨⟨x, y⟩, i⟩, hi⟩, _⟩
    exact ⟨x, y, i, hi.symm⟩
  · rintro ⟨x, y, i, hi⟩
    refine ⟨⟨((x, y), i), hi.symm⟩, fun huv ↦ ?_⟩
    subst huv
    exact not_isDiag_edgeRecordSym2 (cellRecord x y i) (hi ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- Adjacent vertices in `abcBipartiteGraph` have opposite endpoint roles (`point` vs `tail`). -/
theorem abcBipartiteGraph_ne_role_of_adj {u v : RoleVertex}
    (h : abcBipartiteGraph.Adj u v) : u.role ≠ v.role := by
  rw [abcBipartiteGraph_adj_iff] at h
  rcases h with ⟨x, y, i, hi⟩
  rw [edgeRecordSym2_def, Sym2.eq_iff] at hi
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- `abcBipartiteGraph` is properly 2-colorable by endpoint role. -/
theorem abcBipartiteGraph_colorable : abcBipartiteGraph.Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun w ↦ match w.role with | .point => 0 | .tail => 1) ?_⟩
  intro u v huv
  have hne := abcBipartiteGraph_ne_role_of_adj huv
  cases hru : u.role <;> cases hrv : v.role <;> simp_all

/-- Map from role-qualified vertices to dual vertices of the hexagonal Voronoi tiling. -/
@[expose]
def roleVertexToHexVertex (w : RoleVertex) : ProbabilityTheory.HexVertex :=
  match w.role with
  | .point => (staggeredToTri w.coord, false)
  | .tail => (staggeredToTri w.coord - (1, 1), true)

theorem roleVertexToHexVertex_def (w : RoleVertex) :
    roleVertexToHexVertex w = match w.role with
      | .point => (staggeredToTri w.coord, false)
      | .tail => (staggeredToTri w.coord - (1, 1), true) := by rfl

@[simp] theorem roleVertexToHexVertex_point (p : ℤ × ℤ) :
    roleVertexToHexVertex (pointVertex p) = (staggeredToTri p, false) := by rfl

@[simp] theorem roleVertexToHexVertex_tail (p : ℤ × ℤ) :
    roleVertexToHexVertex (tailVertex p) = (staggeredToTri p - (1, 1), true) := by rfl

/-- Inverse map from dual hexagonal vertices to role-qualified vertices. -/
@[expose]
def hexVertexToRoleVertex (z : ProbabilityTheory.HexVertex) : RoleVertex :=
  match z with
  | (q, false) => pointVertex (triToStaggered q)
  | (q, true) => tailVertex (triToStaggered (q + (1, 1)))

theorem hexVertexToRoleVertex_def (z : ProbabilityTheory.HexVertex) :
    hexVertexToRoleVertex z = match z with
      | (q, false) => pointVertex (triToStaggered q)
      | (q, true) => tailVertex (triToStaggered (q + (1, 1))) := by rfl

@[simp] theorem hexVertexToRoleVertex_false (q : ℤ × ℤ) :
    hexVertexToRoleVertex (q, false) = pointVertex (triToStaggered q) := by rfl

@[simp] theorem hexVertexToRoleVertex_true (q : ℤ × ℤ) :
    hexVertexToRoleVertex (q, true) = tailVertex (triToStaggered (q + (1, 1))) := by rfl

@[simp] theorem hexVertexToRoleVertex_roleVertexToHexVertex (w : RoleVertex) :
    hexVertexToRoleVertex (roleVertexToHexVertex w) = w := by
  rcases w with ⟨_ | _, p⟩
  · change hexVertexToRoleVertex (roleVertexToHexVertex (pointVertex p)) = pointVertex p
    simp
  · change hexVertexToRoleVertex (roleVertexToHexVertex (tailVertex p)) = tailVertex p
    simp

@[simp] theorem roleVertexToHexVertex_hexVertexToRoleVertex (z : ProbabilityTheory.HexVertex) :
    roleVertexToHexVertex (hexVertexToRoleVertex z) = z := by
  rcases z with ⟨q, _ | _⟩ <;> simp

/-- Explicit bijection between `RoleVertex` and `ProbabilityTheory.HexVertex`. -/
@[expose]
def roleVertexToHexVertexEquiv : RoleVertex ≃ ProbabilityTheory.HexVertex where
  toFun := roleVertexToHexVertex
  invFun := hexVertexToRoleVertex
  left_inv := hexVertexToRoleVertex_roleVertexToHexVertex
  right_inv := roleVertexToHexVertex_hexVertexToRoleVertex

theorem roleVertexToHexVertexEquiv_def :
    ⇑roleVertexToHexVertexEquiv = roleVertexToHexVertex := by rfl

@[simp] theorem roleVertexToHexVertexEquiv_apply (w : RoleVertex) :
    roleVertexToHexVertexEquiv w = roleVertexToHexVertex w := by rfl

@[simp] theorem roleVertexToHexVertexEquiv_symm_apply (z : ProbabilityTheory.HexVertex) :
    roleVertexToHexVertexEquiv.symm z = hexVertexToRoleVertex z := by rfl

private lemma cellHexEdge_endpoints (p : ℤ × ℤ) (i : Fin 6) :
    s((cellHexEdge p i).1, ProbabilityTheory.hexTarget (cellHexEdge p i)) =
      match i with
      | 0 => s(((p.1, p.2 - 1), false), ((p.1, p.2), true))
      | 1 => s(((p.1, p.2), true), ((p.1, p.2), false))
      | 2 => s(((p.1, p.2), false), ((p.1 - 1, p.2), true))
      | 3 => s(((p.1 - 1, p.2), true), ((p.1 - 1, p.2 - 1), false))
      | 4 => s(((p.1 - 1, p.2 - 1), false), ((p.1 - 1, p.2 - 1), true))
      | 5 => s(((p.1 - 1, p.2 - 1), true), ((p.1, p.2 - 1), false)) := by
  rcases p with ⟨x, y⟩
  rw [ProbabilityTheory.hexTarget_def]
  match i with
  | 0 => have he : cellHexEdge (x, y) 0 = (((x, y - 1), false), 1) := rfl
         rw [he, ProbabilityTheory.hexNeighbor_false_one]; simp
  | 1 => have he : cellHexEdge (x, y) 1 = (((x, y), true), 1) := rfl
         rw [he, ProbabilityTheory.hexNeighbor_true_one]
  | 2 => have he : cellHexEdge (x, y) 2 = (((x, y), false), 2) := rfl
         rw [he, ProbabilityTheory.hexNeighbor_false_two]; simp [sub_eq_add_neg]
  | 3 => have he : cellHexEdge (x, y) 3 = (((x - 1, y), true), 2) := rfl
         rw [he, ProbabilityTheory.hexNeighbor_true_two]; simp [sub_eq_add_neg]
  | 4 => have he : cellHexEdge (x, y) 4 = (((x - 1, y - 1), false), 0) := rfl
         rw [he, ProbabilityTheory.hexNeighbor_false_zero]
  | 5 => have he : cellHexEdge (x, y) 5 = (((x - 1, y - 1), true), 0) := rfl
         rw [he, ProbabilityTheory.hexNeighbor_true_zero]; simp

private lemma hex_ft {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℤ}
    (h1 : a₁ + (a₂ + 1) / 2 = c₁) (h2 : a₂ = c₂)
    (h3 : b₁ + (b₂ + 1) / 2 - 1 = d₁) (h4 : b₂ - 1 = d₂) :
    s(roleVertexToHexVertexEquiv (pointVertex (a₁, a₂)),
      roleVertexToHexVertexEquiv (tailVertex (b₁, b₂))) =
      s(((c₁, c₂), false), ((d₁, d₂), true)) := by
  rw [roleVertexToHexVertexEquiv_apply, roleVertexToHexVertexEquiv_apply,
    roleVertexToHexVertex_point, roleVertexToHexVertex_tail, staggeredToTri_mk, staggeredToTri_mk,
    ← h1, ← h2, ← h3, ← h4]
  rfl

private lemma hex_tf {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℤ}
    (h1 : a₁ + (a₂ + 1) / 2 = d₁) (h2 : a₂ = d₂)
    (h3 : b₁ + (b₂ + 1) / 2 - 1 = c₁) (h4 : b₂ - 1 = c₂) :
    s(roleVertexToHexVertexEquiv (pointVertex (a₁, a₂)),
      roleVertexToHexVertexEquiv (tailVertex (b₁, b₂))) =
      s(((c₁, c₂), true), ((d₁, d₂), false)) :=
  (hex_ft h1 h2 h3 h4).trans Sym2.eq_swap

/-- Under `roleVertexToHexVertexEquiv`, the unordered edge of `cellRecord x y i` maps to the
endpoints of the Voronoi dual directed edge `cellHexEdge (staggeredToTri (x, y)) i`. -/
theorem edgeRecordSym2_map_roleVertexToHexVertex (x y : ℤ) (i : Fin 6) :
    Sym2.map roleVertexToHexVertexEquiv (edgeRecordSym2 (cellRecord x y i)) =
      s((cellHexEdge (staggeredToTri (x, y)) i).1,
        ProbabilityTheory.hexTarget (cellHexEdge (staggeredToTri (x, y)) i)) := by
  rw [edgeRecordSym2_def, Sym2.map_mk, staggeredToTri_mk, cellHexEdge_endpoints]
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · rw [cellRecord_even x y hy i]
    match i with
    | 0 => exact hex_ft (by omega) rfl (by omega) (by omega)
    | 1 => exact hex_tf rfl rfl (by omega) (by omega)
    | 2 => exact hex_ft rfl rfl (by omega) (by omega)
    | 3 => exact hex_tf (by omega) rfl (by omega) (by omega)
    | 4 => exact hex_ft (by omega) rfl (by omega) rfl
    | 5 => exact hex_tf (by omega) rfl (by omega) rfl
  · rw [cellRecord_odd x y hy i]
    match i with
    | 0 => exact hex_ft (by omega) rfl (by omega) (by omega)
    | 1 => exact hex_tf rfl rfl (by omega) (by omega)
    | 2 => exact hex_ft rfl rfl (by omega) (by omega)
    | 3 => exact hex_tf (by omega) rfl (by omega) (by omega)
    | 4 => exact hex_ft (by omega) rfl (by omega) rfl
    | 5 => exact hex_tf (by omega) rfl (by omega) rfl

/-- Combinatorial graph isomorphism between the role-qualified A--B--C incidence graph
`abcBipartiteGraph` and the dual hexagonal lattice graph `ProbabilityTheory.hexGraph`. -/
def abcToHexGraphIso : abcBipartiteGraph ≃g ProbabilityTheory.hexGraph where
  toEquiv := roleVertexToHexVertexEquiv
  map_rel_iff' := by
    intro u v
    constructor
    · rw [ProbabilityTheory.hexGraph_adj]
      rintro ⟨j, hj⟩
      let e : ProbabilityTheory.HexDirEdge := (roleVertexToHexVertexEquiv u, j)
      let p : ℤ × ℤ := ProbabilityTheory.hexLeft e
      obtain ⟨i, hi⟩ := (hexLeft_eq_iff_exists_cellHexEdge e p).mp rfl
      have hst : cellHexEdge (staggeredToTri (triToStaggered p)) i = e := by
        rw [staggeredToTri_triToStaggered, hi]
      have hmap : Sym2.map roleVertexToHexVertexEquiv
          (edgeRecordSym2 (cellRecord (triToStaggered p).1 (triToStaggered p).2 i)) =
          Sym2.map roleVertexToHexVertexEquiv s(u, v) := by
        rw [edgeRecordSym2_map_roleVertexToHexVertex, hst, Sym2.map_mk,
          ProbabilityTheory.hexTarget_def]
        exact congrArg (fun z ↦ s(roleVertexToHexVertexEquiv u, z)) hj
      exact (abcBipartiteGraph_adj_iff u v).mpr
        ⟨(triToStaggered p).1, (triToStaggered p).2, i,
          (Sym2.map.injective roleVertexToHexVertexEquiv.injective hmap).symm⟩
    · intro huv
      rw [abcBipartiteGraph_adj_iff] at huv
      rcases huv with ⟨x, y, i, hi⟩
      have hm := congrArg (Sym2.map roleVertexToHexVertexEquiv) hi
      rw [Sym2.map_mk, edgeRecordSym2_map_roleVertexToHexVertex, Sym2.eq_iff] at hm
      set e := cellHexEdge (staggeredToTri (x, y)) i
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ProbabilityTheory.hexGraph_adj]
        exact ⟨e.2, by rw [h1, h2, ← ProbabilityTheory.hexTarget_def]⟩
      · refine SimpleGraph.Adj.symm ?_
        rw [ProbabilityTheory.hexGraph_adj]
        exact ⟨e.2, by rw [h2, h1, ← ProbabilityTheory.hexTarget_def]⟩

theorem abcToHexGraphIso_def :
    (abcToHexGraphIso : RoleVertex → ProbabilityTheory.HexVertex) =
      roleVertexToHexVertexEquiv := by rfl

@[simp] theorem abcToHexGraphIso_apply (w : RoleVertex) :
    abcToHexGraphIso w = roleVertexToHexVertexEquiv w := by rfl

@[simp] theorem abcToHexGraphIso_symm_apply (z : ProbabilityTheory.HexVertex) :
    abcToHexGraphIso.symm z = roleVertexToHexVertexEquiv.symm z := by rfl

/-- The explicit three-element neighbor finset of a role-qualified vertex `w` in
`abcBipartiteGraph`. -/
def abcNeighbors (w : RoleVertex) : Finset RoleVertex :=
  (incidentEdgeRecords w).image fun e ↦
    match w.role with
    | .point => tailVertex e.tail
    | .tail => pointVertex e.point

theorem abcNeighbors_def (w : RoleVertex) :
    abcNeighbors w = (incidentEdgeRecords w).image fun e ↦
      match w.role with
      | .point => tailVertex e.tail
      | .tail => pointVertex e.point := by rfl

@[simp] theorem mem_abcNeighbors_iff (w u : RoleVertex) :
    u ∈ abcNeighbors w ↔ abcBipartiteGraph.Adj w u := by
  rw [abcNeighbors_def, Finset.mem_image, abcBipartiteGraph_adj_iff]
  rcases w with ⟨_ | _, p⟩
  · rw [← pointVertex_def p, pointVertex_role]
    refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun ⟨x, y, i, hi⟩ ↦ ?_⟩
    · subst h
      obtain ⟨x, y, i, rfl, hw⟩ := (mem_incidentEdgeRecords_iff (pointVertex p) e).mp he
      have hp := (pointVertex_mem_edgeRecordSym2_iff p (cellRecord x y i)).mp hw
      exact ⟨x, y, i, by rw [edgeRecordSym2_def, hp]⟩
    · have hw : pointVertex p ∈ edgeRecordSym2 (cellRecord x y i) := hi ▸ Sym2.mem_mk_left _ _
      have hu : u ∈ edgeRecordSym2 (cellRecord x y i) := hi ▸ Sym2.mem_mk_right _ _
      have hp : (cellRecord x y i).point = p :=
        ((pointVertex_mem_edgeRecordSym2_iff p (cellRecord x y i)).mp hw).symm
      have hne : u ≠ pointVertex (cellRecord x y i).point := by
        intro heq; rw [heq, hp] at hi
        exact not_isDiag_edgeRecordSym2 (cellRecord x y i) (hi ▸ Sym2.mk_isDiag_iff.mpr rfl)
      rw [mem_edgeRecordSym2_iff] at hu
      exact ⟨cellRecord x y i,
        (mem_incidentEdgeRecords_iff (pointVertex p) _).mpr ⟨x, y, i, rfl, hw⟩,
        (hu.resolve_left hne).symm⟩
  · rw [← tailVertex_def p, tailVertex_role]
    refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun ⟨x, y, i, hi⟩ ↦ ?_⟩
    · subst h
      obtain ⟨x, y, i, rfl, hw⟩ := (mem_incidentEdgeRecords_iff (tailVertex p) e).mp he
      have hp := (tailVertex_mem_edgeRecordSym2_iff p (cellRecord x y i)).mp hw
      exact ⟨x, y, i, by rw [edgeRecordSym2_def, hp, Sym2.eq_swap]⟩
    · have hw : tailVertex p ∈ edgeRecordSym2 (cellRecord x y i) := hi ▸ Sym2.mem_mk_left _ _
      have hu : u ∈ edgeRecordSym2 (cellRecord x y i) := hi ▸ Sym2.mem_mk_right _ _
      have hp : (cellRecord x y i).tail = p :=
        ((tailVertex_mem_edgeRecordSym2_iff p (cellRecord x y i)).mp hw).symm
      have hne : u ≠ tailVertex (cellRecord x y i).tail := by
        intro heq; rw [heq, hp] at hi
        exact not_isDiag_edgeRecordSym2 (cellRecord x y i) (hi ▸ Sym2.mk_isDiag_iff.mpr rfl)
      rw [mem_edgeRecordSym2_iff] at hu
      exact ⟨cellRecord x y i,
        (mem_incidentEdgeRecords_iff (tailVertex p) _).mpr ⟨x, y, i, rfl, hw⟩,
        (hu.resolve_right hne).symm⟩

/-- Every role-qualified vertex has exactly three neighbors in `abcNeighbors`. -/
@[simp] theorem card_abcNeighbors (w : RoleVertex) : (abcNeighbors w).card = 3 := by
  rw [abcNeighbors_def, Finset.card_image_of_injOn]
  · exact card_incidentEdgeRecords w
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_coe, mem_incidentEdgeRecords_iff] at he₁ he₂
    rcases he₁ with ⟨_, _, _, rfl, hw₁⟩
    rcases he₂ with ⟨_, _, _, rfl, hw₂⟩
    rcases w with ⟨_ | _, p⟩
    · have hp₁ := (pointVertex_mem_edgeRecordSym2_iff p _).mp hw₁
      have hp₂ := (pointVertex_mem_edgeRecordSym2_iff p _).mp hw₂
      dsimp only at heq
      rw [tailVertex_inj] at heq
      exact EdgeRecord.ext (hp₁.symm.trans hp₂) heq
    · have hp₁ := (tailVertex_mem_edgeRecordSym2_iff p _).mp hw₁
      have hp₂ := (tailVertex_mem_edgeRecordSym2_iff p _).mp hw₂
      dsimp only at heq
      rw [pointVertex_inj] at heq
      exact EdgeRecord.ext heq (hp₁.symm.trans hp₂)

/-- Every vertex in `abcBipartiteGraph` has a finite three-element neighbor set enumerated by
`abcNeighbors`. -/
instance instFintypeAbcBipartiteGraphNeighborSet (w : RoleVertex) :
    Fintype (abcBipartiteGraph.neighborSet w) :=
  Fintype.ofFinset (abcNeighbors w) fun _ ↦ mem_abcNeighbors_iff w _

@[simp] theorem abcBipartiteGraph_neighborFinset (w : RoleVertex) :
    abcBipartiteGraph.neighborFinset w = abcNeighbors w := by
  ext u
  exact (SimpleGraph.mem_neighborFinset _ w u).trans (mem_abcNeighbors_iff w u).symm

@[simp] theorem abcBipartiteGraph_degree (w : RoleVertex) :
    abcBipartiteGraph.degree w = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, abcBipartiteGraph_neighborFinset w,
    card_abcNeighbors w]

/-- The neighbor set of `w` in `abcBipartiteGraph` coincides with `(abcNeighbors w : Set _)`. -/
theorem abcBipartiteGraph_neighborSet_eq (w : RoleVertex) :
    abcBipartiteGraph.neighborSet w = (abcNeighbors w : Set RoleVertex) := by
  ext u
  exact (SimpleGraph.mem_neighborSet _ w u).trans (mem_abcNeighbors_iff w u).symm

/-- Every role-qualified vertex has exactly three neighbors in `abcBipartiteGraph`. -/
theorem abcBipartiteGraph_neighborSet_ncard (w : RoleVertex) :
    (abcBipartiteGraph.neighborSet w).ncard = 3 := by
  rw [abcBipartiteGraph_neighborSet_eq w, Set.ncard_coe_finset, card_abcNeighbors w]

/-- Cell `c` is incident to role-qualified vertex `w` if and only if the dual embedding of `w`
lies in the unit Voronoi cell of `staggeredToTri c`. -/
theorem mem_incidentCells_iff_hexEmbed_mem_voronoi (w : RoleVertex) (c : ℤ × ℤ) :
    c ∈ incidentCells w ↔
      ProbabilityTheory.hexEmbed (roleVertexToHexVertexEquiv w) ∈
        ProbabilityTheory.triangularVoronoiCell 1 (staggeredToTri c) := by
  rw [roleVertexToHexVertexEquiv_apply, ProbabilityTheory.hexEmbed_mem_voronoi_iff,
    incidentCells_def, Finset.mem_image]
  have hst : ∀ a : Fin 3, ((incidentCellSides w a).1 = c ↔
      staggeredToTri c = staggeredToTri (incidentCellSides w a).1) :=
    fun a ↦ eq_comm.trans staggeredToTriEquiv.injective.eq_iff.symm
  have hex3 : ∀ P : Fin 3 → Prop, (∃ a : Fin 3, P a) ↔ P 0 ∨ P 1 ∨ P 2 := fun P ↦
    ⟨fun ⟨a, ha⟩ ↦
      match a with | 0 => Or.inl ha | 1 => Or.inr (Or.inl ha) | 2 => Or.inr (Or.inr ha),
     by rintro (h | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]⟩
  simp only [Finset.mem_univ, true_and, hst, hex3]
  rcases w with ⟨_ | _, ⟨u, v⟩⟩ <;> rcases Int.emod_two_eq_zero_or_one v with hv | hv
  · rw [← pointVertex_def (u, v), roleVertexToHexVertex_point]
    have h0 : staggeredToTri (incidentCellSides (pointVertex (u, v)) 0).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v), false) 2 := by simp [hv]
    have h1 : staggeredToTri (incidentCellSides (pointVertex (u, v)) 1).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v), false) 0 := by simp [hv]; omega
    have h2 : staggeredToTri (incidentCellSides (pointVertex (u, v)) 2).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v), false) 1 := by simp [hv]; omega
    rw [h0, h1, h2]; tauto
  · rw [← pointVertex_def (u, v), roleVertexToHexVertex_point]
    have h0 : staggeredToTri (incidentCellSides (pointVertex (u, v)) 0).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v), false) 2 := by simp [hv]
    have h1 : staggeredToTri (incidentCellSides (pointVertex (u, v)) 1).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v), false) 1 := by simp [hv]; omega
    have h2 : staggeredToTri (incidentCellSides (pointVertex (u, v)) 2).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v), false) 0 := by simp [hv]; omega
    rw [h0, h1, h2]; tauto
  · rw [← tailVertex_def (u, v), roleVertexToHexVertex_tail]
    have h0 : staggeredToTri (incidentCellSides (tailVertex (u, v)) 0).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v) - (1, 1), true) 0 := by simp [hv]
    have h1 : staggeredToTri (incidentCellSides (tailVertex (u, v)) 1).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v) - (1, 1), true) 2 := by simp [hv]; omega
    have h2 : staggeredToTri (incidentCellSides (tailVertex (u, v)) 2).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v) - (1, 1), true) 1 := by simp [hv]; omega
    rw [h0, h1, h2]; tauto
  · rw [← tailVertex_def (u, v), roleVertexToHexVertex_tail]
    have h0 : staggeredToTri (incidentCellSides (tailVertex (u, v)) 0).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v) - (1, 1), true) 0 := by simp [hv]
    have h1 : staggeredToTri (incidentCellSides (tailVertex (u, v)) 1).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v) - (1, 1), true) 1 := by simp [hv]; omega
    have h2 : staggeredToTri (incidentCellSides (tailVertex (u, v)) 2).1 =
        ProbabilityTheory.hexFace (staggeredToTri (u, v) - (1, 1), true) 2 := by simp [hv]; omega
    rw [h0, h1, h2]

/-- Predicate asserting that an ordered `EdgeRecord` arises as one of the six local records of
some hexagonal cell `(x, y)`. -/
@[expose]
def IsHexEdgeRecord (e : EdgeRecord) : Prop :=
  ∃ (x y : ℤ) (i : Fin 6), cellRecord x y i = e

theorem isHexEdgeRecord_def (e : EdgeRecord) :
    IsHexEdgeRecord e = ∃ (x y : ℤ) (i : Fin 6), cellRecord x y i = e := by rfl

theorem isHexEdgeRecord_iff (e : EdgeRecord) :
    IsHexEdgeRecord e ↔ ∃ (x y : ℤ) (i : Fin 6), cellRecord x y i = e := by rfl

/-- The set of cells generating `cellRecord x₀ y₀ i₀` equals the two-element pair consisting of
`(x₀, y₀)` and its neighbor across side `i₀`. -/
theorem edgeRecord_cells_eq_pair (x₀ y₀ : ℤ) (i₀ : Fin 6) :
    {c : ℤ × ℤ | ∃ i : Fin 6, cellRecord c.1 c.2 i = cellRecord x₀ y₀ i₀} =
      {(x₀, y₀), (x₀, y₀) + neighborOffset y₀ i₀} := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [eq_comm, cellRecord_eq_iff] at hi
    rcases hi with ⟨hc, _⟩ | ⟨hc, _⟩
    · exact Or.inl hc
    · exact Or.inr hc
  · rintro (rfl | rfl)
    · exact ⟨i₀, rfl⟩
    · exact ⟨i₀ + 3, (cellRecord_neighbor x₀ y₀ i₀).symm⟩

/-- Every realized hexagonal edge record is generated by exactly two primal cells. -/
theorem ncard_edgeRecord_cells_eq_two {e : EdgeRecord} (he : IsHexEdgeRecord e) :
    {c : ℤ × ℤ | ∃ i : Fin 6, cellRecord c.1 c.2 i = e}.ncard = 2 := by
  rcases he with ⟨x₀, y₀, i₀, rfl⟩
  rw [edgeRecord_cells_eq_pair]
  refine Set.ncard_pair fun h ↦ neighborOffset_ne_zero y₀ i₀ ?_
  have h' := congrArg (· - (x₀, y₀)) h.symm
  ext
  · simpa using congrArg Prod.fst h'
  · simpa using congrArg Prod.snd h'

private lemma mem_segment_of_voronoi_bisector {z' d w₁ w₂ u' v' : ℂ}
    (hd : w₁ + w₂ = d) (hdet : w₁.re * w₂.im - w₁.im * w₂.re ≠ 0)
    (hu1 : 2 * (u'.re * w₁.re + u'.im * w₁.im) = 1)
    (hv1 : 2 * (v'.re * w₁.re + v'.im * w₁.im) = 0)
    (hu2 : 2 * (u'.re * w₂.re + u'.im * w₂.im) = 0)
    (hv2 : 2 * (v'.re * w₂.re + v'.im * w₂.im) = 1)
    (hzd : 2 * (z'.re * d.re + z'.im * d.im) = 1)
    (hzw1 : 2 * (z'.re * w₁.re + z'.im * w₁.im) ≤ 1)
    (hzw2 : 2 * (z'.re * w₂.re + z'.im * w₂.im) ≤ 1) :
    z' ∈ segment ℝ u' v' := by
  set a := 2 * (z'.re * w₁.re + z'.im * w₁.im)
  set b := 2 * (z'.re * w₂.re + z'.im * w₂.im)
  have ha_def : 2 * (z'.re * w₁.re + z'.im * w₁.im) = a := rfl
  have hb_def : 2 * (z'.re * w₂.re + z'.im * w₂.im) = b := rfl
  have hab : a + b = 1 := by
    have hre : d.re = w₁.re + w₂.re := by rw [← hd]; simp
    have him : d.im = w₁.im + w₂.im := by rw [← hd]; simp
    rw [hre, him] at hzd
    linarith
  refine ⟨a, b, by linarith, by linarith, hab, ?_⟩
  set err := a • u' + b • v' - z'
  have h1 : err.re * w₁.re + err.im * w₁.im = 0 := by
    simp only [err, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination (a / 2) * hu1 + (b / 2) * hv1 - (1 / 2) * ha_def
  have h2 : err.re * w₂.re + err.im * w₂.im = 0 := by
    simp only [err, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination (a / 2) * hu2 + (b / 2) * hv2 - (1 / 2) * hb_def
  have hre0 : err.re * (w₁.re * w₂.im - w₁.im * w₂.re) = 0 := by
    linear_combination w₂.im * h1 - w₁.im * h2
  have him0 : err.im * (w₁.re * w₂.im - w₁.im * w₂.re) = 0 := by
    linear_combination -w₂.re * h1 + w₁.re * h2
  have herr : err = 0 := Complex.ext
    ((mul_eq_zero.mp hre0).resolve_right hdet)
    ((mul_eq_zero.mp him0).resolve_right hdet)
  exact sub_eq_zero.mp herr

private lemma hexEmbed_sub_left_mem_segment (e : ProbabilityTheory.HexDirEdge) {z' : ℂ}
    (hz0 : z' ∈ ProbabilityTheory.triangularVoronoiCell 1 0)
    (hzd : z' ∈ ProbabilityTheory.triangularVoronoiCell 1
      (ProbabilityTheory.hexRight e - ProbabilityTheory.hexLeft e)) :
    z' ∈ segment ℝ
      (ProbabilityTheory.hexEmbed e.1 -
        ProbabilityTheory.triangularEmbed (ProbabilityTheory.hexLeft e))
      (ProbabilityTheory.hexEmbed (ProbabilityTheory.hexTarget e) -
        ProbabilityTheory.triangularEmbed (ProbabilityTheory.hexLeft e)) := by
  set d := ProbabilityTheory.hexRight e - ProbabilityTheory.hexLeft e
  have hadj : SimpleGraph.triangularLatticeGraph.Adj 0 d := by
    have h := ProbabilityTheory.hexLeft_adj_hexRight e
    rw [ProbabilityTheory.triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one] at h ⊢
    simpa [d, Complex.dist_eq, ProbabilityTheory.triangularEmbed_sub, norm_sub_rev] using h
  have hle_d : 2 * (z'.re * (ProbabilityTheory.triangularEmbed d).re +
      z'.im * (ProbabilityTheory.triangularEmbed d).im) ≤ 1 :=
    ProbabilityTheory.mem_triangularVoronoiCell_one_zero_iff.mp hz0 d
      (SimpleGraph.mem_triangularNeighbors.mpr hadj)
  have hge_d : 1 ≤ 2 * (z'.re * (ProbabilityTheory.triangularEmbed d).re +
      z'.im * (ProbabilityTheory.triangularEmbed d).im) := by
    have h := hzd 0
    simp only [Complex.ofReal_one, one_mul, ProbabilityTheory.triangularEmbed_zero,
      Complex.dist_eq, sub_zero] at h
    have hsq : ‖z' - ProbabilityTheory.triangularEmbed d‖ ^ 2 ≤ ‖z'‖ ^ 2 := by
      nlinarith [norm_nonneg z', norm_nonneg (z' - ProbabilityTheory.triangularEmbed d)]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im] at hsq
    have hn := (ProbabilityTheory.triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one
      0 d).mp hadj
    have hd_sq : (ProbabilityTheory.triangularEmbed d).re ^ 2 +
        (ProbabilityTheory.triangularEmbed d).im ^ 2 = 1 := by
      have hsq2 := congrArg (· ^ 2)
        (by simpa [Complex.dist_eq] using hn : ‖ProbabilityTheory.triangularEmbed d‖ = 1)
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq2
      linarith
    nlinarith
  have heq_d : 2 * (z'.re * (ProbabilityTheory.triangularEmbed d).re +
      z'.im * (ProbabilityTheory.triangularEmbed d).im) = 1 := le_antisymm hle_d hge_d
  have hsqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases e with ⟨⟨p, b⟩, j⟩
  let wPair : Bool → Fin 3 → (ℤ × ℤ) × (ℤ × ℤ)
    | false, 0 => ((-1, 0), (0, -1)) | false, 1 => ((0, -1), (1, 1))
    | false, 2 => ((1, 1), (-1, 0)) | true, 0 => ((-1, -1), (1, 0))
    | true, 1 => ((1, 0), (0, 1)) | true, 2 => ((0, 1), (-1, -1))
  have hw₁ : (wPair b j).1 ∈ SimpleGraph.triangularNeighbors 0 := by
    cases b <;> fin_cases j <;> simp [wPair, SimpleGraph.triangularNeighbors_def]
  have hw₂ : (wPair b j).2 ∈ SimpleGraph.triangularNeighbors 0 := by
    cases b <;> fin_cases j <;> simp [wPair, SimpleGraph.triangularNeighbors_def]
  refine mem_segment_of_voronoi_bisector
    (d := ProbabilityTheory.triangularEmbed d)
    (w₁ := ProbabilityTheory.triangularEmbed (wPair b j).1)
    (w₂ := ProbabilityTheory.triangularEmbed (wPair b j).2)
    ?_ ?_ ?_ ?_ ?_ ?_ heq_d
    (ProbabilityTheory.mem_triangularVoronoiCell_one_zero_iff.mp hz0 _ hw₁)
    (ProbabilityTheory.mem_triangularVoronoiCell_one_zero_iff.mp hz0 _ hw₂)
  · rw [← ProbabilityTheory.triangularEmbed_add]
    congr 1
    cases b <;> fin_cases j <;>
      simp [wPair, d, ProbabilityTheory.hexRight_def, ProbabilityTheory.hexLeft_def]
  · suffices (ProbabilityTheory.triangularEmbed (wPair b j).1).re *
        (ProbabilityTheory.triangularEmbed (wPair b j).2).im -
        (ProbabilityTheory.triangularEmbed (wPair b j).1).im *
        (ProbabilityTheory.triangularEmbed (wPair b j).2).re = Real.sqrt 3 / 2 by
      rw [this]; positivity
    cases b <;> fin_cases j <;> simp [wPair]
    all_goals ring
  · cases b <;> fin_cases j <;> simp [wPair, ProbabilityTheory.hexLeft_def]
    all_goals field_simp
    all_goals nlinarith [hsqrt3]
  · cases b <;> fin_cases j <;>
      simp [wPair, ProbabilityTheory.hexTarget_def, ProbabilityTheory.hexLeft_def]
    all_goals field_simp
    all_goals nlinarith [hsqrt3]
  · cases b <;> fin_cases j <;> simp [wPair, ProbabilityTheory.hexLeft_def]
    all_goals field_simp
    all_goals nlinarith [hsqrt3]
  · cases b <;> fin_cases j <;>
      simp [wPair, ProbabilityTheory.hexTarget_def, ProbabilityTheory.hexLeft_def]
    all_goals field_simp
    all_goals nlinarith [hsqrt3]

/-- The intersection of the two unit Voronoi cells bordering `e` equals the dual edge segment
`dualSeg e`. -/
theorem voronoi_inter_eq_dualSeg (e : ProbabilityTheory.HexDirEdge) :
    ProbabilityTheory.triangularVoronoiCell 1 (ProbabilityTheory.hexLeft e) ∩
      ProbabilityTheory.triangularVoronoiCell 1 (ProbabilityTheory.hexRight e) =
      ProbabilityTheory.dualSeg e := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzL, hzR⟩
    set cL := ProbabilityTheory.triangularEmbed (ProbabilityTheory.hexLeft e)
    set z' := z - cL
    have hz0 : z' ∈ ProbabilityTheory.triangularVoronoiCell 1 0 :=
      (ProbabilityTheory.mem_triangularVoronoiCell_add 1 0 (ProbabilityTheory.hexLeft e) z').mp
        (by simpa [z', cL] using hzL)
    have hzd : z' ∈ ProbabilityTheory.triangularVoronoiCell 1
        (ProbabilityTheory.hexRight e - ProbabilityTheory.hexLeft e) :=
      (ProbabilityTheory.mem_triangularVoronoiCell_add 1
        (ProbabilityTheory.hexRight e - ProbabilityTheory.hexLeft e)
        (ProbabilityTheory.hexLeft e) z').mp (by simpa [z', cL] using hzR)
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hexEmbed_sub_left_mem_segment e hz0 hzd
    rw [ProbabilityTheory.dualSeg_def]
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have hsum : a • ProbabilityTheory.hexEmbed e.1 +
        b • ProbabilityTheory.hexEmbed (ProbabilityTheory.hexTarget e) =
        (a • (ProbabilityTheory.hexEmbed e.1 - cL) +
          b • (ProbabilityTheory.hexEmbed (ProbabilityTheory.hexTarget e) - cL)) +
          (a + b) • cL := by
      simp only [smul_sub, add_smul]
      abel
    rw [hsum, hcomb, hab, one_smul]
    exact sub_add_cancel z cL
  · exact Set.subset_inter (ProbabilityTheory.dualSeg_subset_voronoi_left e)
      (ProbabilityTheory.dualSeg_subset_voronoi_right e)

/-- The Voronoi dual segment of `cellHexEdge (staggeredToTri (x, y)) i` equals the common side
of the Voronoi cells of `(x, y)` and its neighbor `(x, y) + neighborOffset y i`. -/
theorem dualSeg_cellHexEdge_eq_voronoi_inter (x y : ℤ) (i : Fin 6) :
    ProbabilityTheory.dualSeg (cellHexEdge (staggeredToTri (x, y)) i) =
      ProbabilityTheory.triangularVoronoiCell 1 (staggeredToTri (x, y)) ∩
        ProbabilityTheory.triangularVoronoiCell 1
          (staggeredToTri ((x, y) + neighborOffset y i)) := by
  rw [← voronoi_inter_eq_dualSeg, hexLeft_cellHexEdge, hexRight_cellHexEdge]

/-- Subset form of the Voronoi common-side correspondence for `cellHexEdge`. -/
theorem dualSeg_cellHexEdge_subset_voronoi_inter (x y : ℤ) (i : Fin 6) :
    ProbabilityTheory.dualSeg (cellHexEdge (staggeredToTri (x, y)) i) ⊆
      ProbabilityTheory.triangularVoronoiCell 1 (staggeredToTri (x, y)) ∩
        ProbabilityTheory.triangularVoronoiCell 1
          (staggeredToTri ((x, y) + neighborOffset y i)) :=
  (dualSeg_cellHexEdge_eq_voronoi_inter x y i).subset

/-- `edgeRecordSym2 e` belongs to `abcBipartiteGraph.edgeSet` iff `IsHexEdgeRecord e`. -/
@[simp] theorem edgeRecordSym2_mem_abcBipartiteGraph_edgeSet_iff (e : EdgeRecord) :
    edgeRecordSym2 e ∈ abcBipartiteGraph.edgeSet ↔ IsHexEdgeRecord e := by
  rw [abcBipartiteGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨fun ⟨⟨t, ht⟩, _⟩ ↦ ⟨t.1.1, t.1.2, t.2, edgeRecordSym2_injective ht⟩,
    fun ⟨x, y, i, h⟩ ↦ ⟨⟨((x, y), i), h ▸ rfl⟩, not_isDiag_edgeRecordSym2 e⟩⟩

/-- Every unordered edge of `abcBipartiteGraph` arises from a unique realized `EdgeRecord`. -/
theorem mem_abcBipartiteGraph_edgeSet_iff (s : Sym2 RoleVertex) :
    s ∈ abcBipartiteGraph.edgeSet ↔
      ∃ e : EdgeRecord, IsHexEdgeRecord e ∧ edgeRecordSym2 e = s := by
  rw [abcBipartiteGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨⟨⟨⟨x, y⟩, i⟩, rfl⟩, _⟩
    exact ⟨cellRecord x y i, ⟨x, y, i, rfl⟩, rfl⟩
  · rintro ⟨e, ⟨x, y, i, rfl⟩, rfl⟩
    exact ⟨⟨((x, y), i), rfl⟩, not_isDiag_edgeRecordSym2 (cellRecord x y i)⟩

/-- Explicit bijection between realized hexagonal edge records and unordered edges of
`abcBipartiteGraph`. -/
noncomputable def abcEdgeEquiv :
    {e : EdgeRecord // IsHexEdgeRecord e} ≃ abcBipartiteGraph.edgeSet where
  toFun e := ⟨edgeRecordSym2 e.1,
    (edgeRecordSym2_mem_abcBipartiteGraph_edgeSet_iff e.1).mpr e.2⟩
  invFun s :=
    ⟨Classical.choose ((mem_abcBipartiteGraph_edgeSet_iff s.1).mp s.2),
      (Classical.choose_spec ((mem_abcBipartiteGraph_edgeSet_iff s.1).mp s.2)).1⟩
  left_inv e := Subtype.ext (edgeRecordSym2_injective
    (Classical.choose_spec ((mem_abcBipartiteGraph_edgeSet_iff (edgeRecordSym2 e.1)).mp
      ((edgeRecordSym2_mem_abcBipartiteGraph_edgeSet_iff e.1).mpr e.2))).2)
  right_inv s := Subtype.ext
    (Classical.choose_spec ((mem_abcBipartiteGraph_edgeSet_iff s.1).mp s.2)).2

@[simp] theorem abcEdgeEquiv_apply_val (e : {e : EdgeRecord // IsHexEdgeRecord e}) :
    (abcEdgeEquiv e : Sym2 RoleVertex) = edgeRecordSym2 e.1 := by rfl

/-- Explicit bijection between realized hexagonal edge records and edges of
`ProbabilityTheory.hexGraph`. -/
noncomputable def abcEdgeToHexEdgeEquiv :
    {e : EdgeRecord // IsHexEdgeRecord e} ≃ ProbabilityTheory.hexGraph.edgeSet :=
  abcEdgeEquiv.trans
    { toFun := fun s ↦ ⟨Sym2.map abcToHexGraphIso s.1, by
        rcases s with ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
          exact abcToHexGraphIso.map_adj_iff.mpr he⟩
      invFun := fun t ↦ ⟨Sym2.map abcToHexGraphIso.symm t.1, by
        rcases t with ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
          exact abcToHexGraphIso.symm.map_adj_iff.mpr he⟩
      left_inv := fun s ↦ Subtype.ext <| by simp [Sym2.map_map]
      right_inv := fun t ↦ Subtype.ext <| by simp [Sym2.map_map] }

@[simp] theorem abcEdgeToHexEdgeEquiv_cellRecord (x y : ℤ) (i : Fin 6) :
    (abcEdgeToHexEdgeEquiv
      ⟨cellRecord x y i, (isHexEdgeRecord_iff _).mpr ⟨x, y, i, rfl⟩⟩ :
        Sym2 ProbabilityTheory.HexVertex) =
        s((cellHexEdge (staggeredToTri (x, y)) i).1,
          ProbabilityTheory.hexTarget (cellHexEdge (staggeredToTri (x, y)) i)) := by
  exact edgeRecordSym2_map_roleVertexToHexVertex x y i

/-- `dualSeg e` lies in unit Voronoi cell `triangularVoronoiCell 1 q` iff `q` is `hexLeft e` or
`hexRight e`. -/
theorem dualSeg_subset_voronoi_iff (e : ProbabilityTheory.HexDirEdge) (q : ℤ × ℤ) :
    ProbabilityTheory.dualSeg e ⊆ ProbabilityTheory.triangularVoronoiCell 1 q ↔
      q = ProbabilityTheory.hexLeft e ∨ q = ProbabilityTheory.hexRight e := by
  constructor
  · intro hsub
    have hmid_open : ProbabilityTheory.hexMidpoint e ∈
        openSegment ℝ (ProbabilityTheory.hexEmbed e.1)
          (ProbabilityTheory.hexEmbed (ProbabilityTheory.hexTarget e)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        simp [ProbabilityTheory.hexMidpoint_def, smul_add]⟩
    have hmid_seg : ProbabilityTheory.hexMidpoint e ∈ ProbabilityTheory.dualSeg e :=
      openSegment_subset_segment ℝ _ _ hmid_open
    exact (ProbabilityTheory.openDualSeg_mem_voronoi_iff e hmid_open q).mp (hsub hmid_seg)
  · rintro (rfl | rfl)
    · exact ProbabilityTheory.dualSeg_subset_voronoi_left e
    · exact ProbabilityTheory.dualSeg_subset_voronoi_right e

/-- Combinatorial cell--edge incidence preservation and reflection: a cell `c` generates
`cellRecord x y i` iff `staggeredToTri c` is `staggeredToTri (x, y)` or its neighbor across edge
`cellHexEdge (staggeredToTri (x, y)) i`. -/
theorem mem_cellRecordsFinset_iff_tri (x y : ℤ) (i : Fin 6) (c : ℤ × ℤ) :
    cellRecord x y i ∈ cellRecordsFinset c.1 c.2 ↔
      staggeredToTri c = staggeredToTri (x, y) ∨
        staggeredToTri c =
          ProbabilityTheory.hexRight (cellHexEdge (staggeredToTri (x, y)) i) := by
  rw [mem_cellRecordsFinset_iff]
  have hmem : (∃ j : Fin 6, cellRecord c.1 c.2 j = cellRecord x y i) ↔
      c ∈ ({c : ℤ × ℤ | ∃ j : Fin 6, cellRecord c.1 c.2 j = cellRecord x y i} :
        Set (ℤ × ℤ)) := Iff.rfl
  rw [hmem, edgeRecord_cells_eq_pair, Set.mem_insert_iff, Set.mem_singleton_iff,
    hexRight_cellHexEdge]
  exact or_congr staggeredToTriEquiv.injective.eq_iff.symm
    staggeredToTriEquiv.injective.eq_iff.symm

/-- Geometric cell--edge incidence preservation and reflection: cell `c` generates
`cellRecord x y i` iff the Voronoi dual segment of `cellHexEdge (staggeredToTri (x, y)) i` lies in
the Voronoi hexagon `triangularVoronoiCell 1 (staggeredToTri c)`. -/
theorem mem_cellRecordsFinset_iff_dualSeg_subset_voronoi (x y : ℤ) (i : Fin 6) (c : ℤ × ℤ) :
    cellRecord x y i ∈ cellRecordsFinset c.1 c.2 ↔
      ProbabilityTheory.dualSeg (cellHexEdge (staggeredToTri (x, y)) i) ⊆
        ProbabilityTheory.triangularVoronoiCell 1 (staggeredToTri c) := by
  rw [mem_cellRecordsFinset_iff_tri, dualSeg_subset_voronoi_iff, hexLeft_cellHexEdge]

/-- A hexagonal dual vertex embedding `hexEmbed z` lies on `dualSeg e` iff `z` is one of the two
endpoints of `e`. -/
theorem hexEmbed_mem_dualSeg_iff (z : ProbabilityTheory.HexVertex)
    (e : ProbabilityTheory.HexDirEdge) :
    ProbabilityTheory.hexEmbed z ∈ ProbabilityTheory.dualSeg e ↔
      z = e.1 ∨ z = ProbabilityTheory.hexTarget e := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, heq⟩
    by_cases ha0 : a = 0
    · right
      have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_smul, zero_add, one_smul] at heq
      exact ProbabilityTheory.hexEmbed_injective heq.symm
    · by_cases hb0 : b = 0
      · left
        have ha1 : a = 1 := by linarith
        rw [ha1, hb0, one_smul, zero_smul, add_zero] at heq
        exact ProbabilityTheory.hexEmbed_injective heq.symm
      · exfalso
        have hopen : ProbabilityTheory.hexEmbed z ∈
            openSegment ℝ (ProbabilityTheory.hexEmbed e.1)
              (ProbabilityTheory.hexEmbed (ProbabilityTheory.hexTarget e)) :=
          ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0), hab, heq⟩
        have hsub : (Finset.univ.image (ProbabilityTheory.hexFace z) : Finset (ℤ × ℤ)) ⊆
            {ProbabilityTheory.hexLeft e, ProbabilityTheory.hexRight e} := by
          intro c hc
          rw [Finset.mem_image] at hc
          obtain ⟨k, -, rfl⟩ := hc
          have hk := (ProbabilityTheory.openDualSeg_mem_voronoi_iff e hopen _).mp
            (ProbabilityTheory.hexEmbed_mem_voronoi_hexFace z k)
          simpa [Finset.mem_insert, Finset.mem_singleton] using hk
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (ProbabilityTheory.hexFace_injective z),
          Finset.card_fin] at hcard
        have htwo : ({ProbabilityTheory.hexLeft e, ProbabilityTheory.hexRight e} :
            Finset (ℤ × ℤ)).card ≤ 2 := Finset.card_le_two
        omega
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- Geometric edge--vertex incidence preservation and reflection: role-qualified vertex `w` is an
endpoint of `cellRecord x y i` iff `hexEmbed (roleVertexToHexVertexEquiv w)` lies on
`dualSeg (cellHexEdge (staggeredToTri (x, y)) i)`. -/
theorem mem_edgeRecordSym2_iff_hexEmbed_mem_dualSeg (w : RoleVertex) (x y : ℤ) (i : Fin 6) :
    w ∈ edgeRecordSym2 (cellRecord x y i) ↔
      ProbabilityTheory.hexEmbed (roleVertexToHexVertexEquiv w) ∈
        ProbabilityTheory.dualSeg (cellHexEdge (staggeredToTri (x, y)) i) := by
  rw [hexEmbed_mem_dualSeg_iff, ← Sym2.mem_iff, ← edgeRecordSym2_map_roleVertexToHexVertex,
    Sym2.mem_map]
  exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨u, hu, heq⟩ ↦ roleVertexToHexVertexEquiv.injective heq ▸ hu⟩

end IncidenceGraphAndIsomorphism

section RoleCollapseCounterexample

/-- Single-cell graph obtained by identifying point-role and tail-role vertices sharing the same
integer coordinate pair `(u, v)`. -/
def unqualifiedCellGraph (x y : ℤ) : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromEdgeSet
    (Set.range fun i : Fin 6 ↦ s((cellRecord x y i).point, (cellRecord x y i).tail))

theorem unqualifiedCellGraph_def (x y : ℤ) :
    unqualifiedCellGraph x y =
      SimpleGraph.fromEdgeSet
        (Set.range fun i : Fin 6 ↦ s((cellRecord x y i).point, (cellRecord x y i).tail)) := by
  rfl

@[simp] theorem unqualifiedCellGraph_adj_iff (x y : ℤ) (p q : ℤ × ℤ) :
    (unqualifiedCellGraph x y).Adj p q ↔
      p ≠ q ∧ ∃ i : Fin 6, s(p, q) = s((cellRecord x y i).point, (cellRecord x y i).tail) := by
  rw [unqualifiedCellGraph_def, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨i, hi⟩, hpq⟩
    exact ⟨hpq, i, hi.symm⟩
  · rintro ⟨hpq, i, hi⟩
    exact ⟨⟨i, hi.symm⟩, hpq⟩

/-- The explicit four-element neighbor set of `(x, y)` in `unqualifiedCellGraph x y`. -/
def unqualifiedCellSelfNeighbors (x y : ℤ) : Finset (ℤ × ℤ) :=
  if y % 2 = 0 then {(x, y + 1), (x - 1, y + 1), (x - 1, y - 1), (x, y - 1)}
  else {(x + 1, y + 1), (x, y + 1), (x, y - 1), (x + 1, y - 1)}

theorem unqualifiedCellSelfNeighbors_def (x y : ℤ) :
    unqualifiedCellSelfNeighbors x y =
      if y % 2 = 0 then {(x, y + 1), (x - 1, y + 1), (x - 1, y - 1), (x, y - 1)}
      else {(x + 1, y + 1), (x, y + 1), (x, y - 1), (x + 1, y - 1)} := by rfl

/-- Evaluation of `unqualifiedCellSelfNeighbors` on even rows. -/
theorem unqualifiedCellSelfNeighbors_even (x y : ℤ) (hy : y % 2 = 0) :
    unqualifiedCellSelfNeighbors x y =
      {(x, y + 1), (x - 1, y + 1), (x - 1, y - 1), (x, y - 1)} := by
  rw [unqualifiedCellSelfNeighbors_def]
  simp [hy]

/-- Evaluation of `unqualifiedCellSelfNeighbors` on odd rows. -/
theorem unqualifiedCellSelfNeighbors_odd (x y : ℤ) (hy : y % 2 = 1) :
    unqualifiedCellSelfNeighbors x y =
      {(x + 1, y + 1), (x, y + 1), (x, y - 1), (x + 1, y - 1)} := by
  rw [unqualifiedCellSelfNeighbors_def]
  simp [show y % 2 ≠ 0 by omega]

@[simp] theorem mem_unqualifiedCellSelfNeighbors_iff (x y : ℤ) (q : ℤ × ℤ) :
    q ∈ unqualifiedCellSelfNeighbors x y ↔ (unqualifiedCellGraph x y).Adj (x, y) q := by
  rw [unqualifiedCellGraph_adj_iff]
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · rw [unqualifiedCellSelfNeighbors_even x y hy]
    simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by simp [Prod.ext_iff], 1, by simp [cellRecord_even x y hy]⟩
      · exact ⟨by simp [Prod.ext_iff], 2, by simp [cellRecord_even x y hy]⟩
      · exact ⟨by simp [Prod.ext_iff]; omega, 4, by simp [cellRecord_even x y hy, Sym2.eq_swap]⟩
      · exact ⟨by simp [Prod.ext_iff]; omega, 5, by simp [cellRecord_even x y hy, Sym2.eq_swap]⟩
    · rintro ⟨_, i, hi⟩
      rw [cellRecord_even x y hy i] at hi
      rw [Sym2.eq_iff] at hi
      fin_cases i <;>
        (rcases hi with ⟨h1, rfl⟩ | ⟨h1, rfl⟩) <;>
        (simp only [Prod.mk.injEq] at h1;
          first | (exfalso; obtain ⟨_, _⟩ := h1; omega) | simp)
  · rw [unqualifiedCellSelfNeighbors_odd x y hy]
    simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by simp [Prod.ext_iff], 1, by simp [cellRecord_odd x y hy]⟩
      · exact ⟨by simp [Prod.ext_iff], 2, by simp [cellRecord_odd x y hy]⟩
      · exact ⟨by simp [Prod.ext_iff]; omega, 4, by simp [cellRecord_odd x y hy, Sym2.eq_swap]⟩
      · exact ⟨by simp [Prod.ext_iff], 5, by simp [cellRecord_odd x y hy, Sym2.eq_swap]⟩
    · rintro ⟨_, i, hi⟩
      rw [cellRecord_odd x y hy i] at hi
      rw [Sym2.eq_iff] at hi
      fin_cases i <;>
        (rcases hi with ⟨h1, rfl⟩ | ⟨h1, rfl⟩) <;>
        (simp only [Prod.mk.injEq] at h1;
          first | (exfalso; obtain ⟨_, _⟩ := h1; omega) | simp)

@[simp] theorem card_unqualifiedCellSelfNeighbors (x y : ℤ) :
    (unqualifiedCellSelfNeighbors x y).card = 4 := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · rw [unqualifiedCellSelfNeighbors_even x y hy]
    repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
    rfl
  · rw [unqualifiedCellSelfNeighbors_odd x y hy]
    repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
    rfl

/-- Explicit neighbor set of `(x, y)` in `unqualifiedCellGraph x y`. -/
theorem unqualifiedCellGraph_neighborSet_self (x y : ℤ) :
    (unqualifiedCellGraph x y).neighborSet (x, y) =
      (unqualifiedCellSelfNeighbors x y : Set (ℤ × ℤ)) := by ext q; simp

/-- Collapsing point and tail roles produces a degree-four vertex at `(x, y)` even within a
single cell. -/
theorem ncard_neighborSet_unqualifiedCellGraph_self (x y : ℤ) :
    ((unqualifiedCellGraph x y).neighborSet (x, y)).ncard = 4 := by
  rw [unqualifiedCellGraph_neighborSet_self, Set.ncard_coe_finset,
    card_unqualifiedCellSelfNeighbors]

/-- Finite neighbor set instance for `unqualifiedCellGraph x y` at every vertex `p`. -/
instance instFintypeUnqualifiedCellGraphNeighborSet (x y : ℤ) (p : ℤ × ℤ) :
    Fintype ((unqualifiedCellGraph x y).neighborSet p) :=
  Fintype.ofFinset
    ((Finset.univ.biUnion fun i : Fin 6 ↦
        {(cellRecord x y i).point, (cellRecord x y i).tail}).filter
      fun q ↦ p ≠ q ∧ ∃ i : Fin 6,
        s(p, q) = s((cellRecord x y i).point, (cellRecord x y i).tail))
    fun q ↦ by
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborSet,
        unqualifiedCellGraph_adj_iff, and_iff_right_iff_imp]
      rintro ⟨_, i, hi⟩
      have hmem : q ∈ s((cellRecord x y i).point, (cellRecord x y i).tail) := by
        rw [← hi]; exact Sym2.mem_mk_right _ _
      exact ⟨i, Sym2.mem_iff.mp hmem⟩

/-- Under role collapse, cell center `(x, y)` has graph degree four in
`unqualifiedCellGraph x y`. -/
theorem unqualifiedCellGraph_degree_self (x y : ℤ) :
    (unqualifiedCellGraph x y).degree (x, y) = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show (unqualifiedCellGraph x y).neighborFinset
      (x, y) = unqualifiedCellSelfNeighbors x y by ext q; simp, card_unqualifiedCellSelfNeighbors]

end RoleCollapseCounterexample

end Papers.arxiv_2610_25451
