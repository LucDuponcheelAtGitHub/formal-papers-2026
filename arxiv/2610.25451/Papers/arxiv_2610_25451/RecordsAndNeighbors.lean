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

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2610_25451.Coordinates

import Mathlib.Tactic.FinCases

/-!
# Role-Qualified Edge Records, Single-Cell Cycles, and Neighbor Matching

Formalization of the local hexagonal record construction, parity-complete coordinate formulas,
no-within-role-identification lemma, single-cell simple six-cycles, exact six-neighbor record
identities with uniqueness, and full-lattice role-qualified vertex-incidence tables.

## Main declarations

- `RoleTag`, `RoleVertex`, `pointVertex`, `tailVertex`, `EdgeRecord`, `edgeRecordSym2`:
  role-qualified vertices $\mathsf{P}(u, v), \mathsf{T}(u, v)$ and ordered edge records $(P, T)$
  with injective `Sym2 RoleVertex` embedding.
- `auxTriple`, `cellAuxCoord`, `cellRecord`, `cellRecordsFinset`: auxiliary A--B--C triples
  $U_0, \dots, U_4$, decoded pairs $D_j = D(U_j)$, and six local records $e_1, \dots, e_6$ per
  cell $(x, y)$.
- `cellAuxCoord_even`, `cellAuxCoord_odd`, `cellRecord_even`, `cellRecord_odd`,
  `point_coords_nodup`, `tail_coords_nodup`, `cellRecord_injective_side`: parity-complete closed
  forms and no-within-role-identification lemma.
- `cellGraph`, `cellCycleWalk`, `cellCycleWalk_isCycle`: single-cell bipartite graph and explicit
  simple six-cycle traversal.
- `neighborOffset`, `neighborOffset_involutive`, `cellRecord_neighbor`, `cellRecord_eq_iff`,
  `cellRecord_unique_partner`: six-neighbor matching and uniqueness.
- `incidentCellSides`, `incidentCells`, `incidentEdgeRecords`, `mem_cellRecord_vertex_iff`,
  `card_incidentCells`, `card_incidentEdgeRecords`: endpoint-incidence tables proving degree three
  and paired shared edges at every vertex.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`):
  - Section "Six coordinate records per cell":
    `RoleTag`, `RoleVertex`, `pointVertex`, `tailVertex`, `EdgeRecord`, `edgeRecordSym2`,
    `auxTriple`, `cellAuxCoord`, `cellRecord`, `cellRecordsFinset`.
  - Lemma "Single-cell six-cycle":
    `cellGraph`, `cellVertices_nodup`, `cellCycleWalk`, `cellCycleWalk_isCycle`,
    `cellCycleWalk_edgeSet`.
  - Section "Exact neighbor matching":
    `neighborOffset`, `neighborOffset_involutive`, `cellRecord_neighbor`, `cellRecord_eq_iff`,
    `cellRecord_unique_partner`.
  - Appendix A ("Derivation of all six local formulas", Tables 1--2, Lemma A.1,
    `hexagones_boundary.tex:381-457`):
    `cellAuxCoord_even`, `cellAuxCoord_odd`, `cellRecord_even`, `cellRecord_odd`,
    `point_coords_nodup`, `tail_coords_nodup`, `cellRecord_injective_side`.
  - Appendix B ("Full endpoint-incidence tables", `hexagones_boundary.tex:459`):
    `incidentCellSides`, `mem_cellRecord_vertex_iff`, `incidentCells_nodup`,
    `paired_records_point_even`, `paired_records_point_odd`, `paired_records_tail_even`,
    `paired_records_tail_odd`, `incidentCells`, `card_incidentCells`, `incidentEdgeRecords`,
    `card_incidentEdgeRecords`.
  - Appendix C ("All twelve neighbor identities", `hexagones_boundary.tex:506`):
    `cellRecord_even_neighbor_0`--`cellRecord_even_neighbor_5` and
    `cellRecord_odd_neighbor_0`--`cellRecord_odd_neighbor_5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25451

section RoleVerticesAndRecords

/-- Role tag distinguishing point-role and tail-role endpoints in the hexagonal incidence graph. -/
inductive RoleTag : Type
  | point
  | tail
  deriving DecidableEq, Repr, Hashable

/-- Finite enumeration of the two endpoint roles. -/
instance instFintypeRoleTag : Fintype RoleTag where
  elems := {.point, .tail}
  complete r := by cases r <;> simp

/-- A role-qualified vertex $(\mathsf{P}, p)$ or $(\mathsf{T}, p)$ with integer coordinate pair
$p \in \mathbb{Z}^2$. -/
@[ext]
structure RoleVertex where
  /-- Endpoint role (`point` or `tail`). -/
  role : RoleTag
  /-- Integer coordinate pair $(u, v) \in \mathbb{Z}^2$. -/
  coord : ℤ × ℤ
  deriving DecidableEq, Repr, Hashable

/-- Construct a point-role vertex $\mathsf{P}(p)$. -/
@[expose]
def pointVertex (p : ℤ × ℤ) : RoleVertex := ⟨.point, p⟩

theorem pointVertex_def (p : ℤ × ℤ) : pointVertex p = ⟨.point, p⟩ := by rfl
@[simp] theorem pointVertex_role (p : ℤ × ℤ) : (pointVertex p).role = .point := by rfl
@[simp] theorem pointVertex_coord (p : ℤ × ℤ) : (pointVertex p).coord = p := by rfl

/-- Construct a tail-role vertex $\mathsf{T}(p)$. -/
@[expose]
def tailVertex (p : ℤ × ℤ) : RoleVertex := ⟨.tail, p⟩

theorem tailVertex_def (p : ℤ × ℤ) : tailVertex p = ⟨.tail, p⟩ := by rfl
@[simp] theorem tailVertex_role (p : ℤ × ℤ) : (tailVertex p).role = .tail := by rfl
@[simp] theorem tailVertex_coord (p : ℤ × ℤ) : (tailVertex p).coord = p := by rfl

@[simp] theorem pointVertex_ne_tailVertex (p q : ℤ × ℤ) : pointVertex p ≠ tailVertex q := by
  intro h; have hr := congrArg RoleVertex.role h; simp at hr

/-- `pointVertex` is injective. -/
theorem pointVertex_injective : Function.Injective pointVertex := fun _ _ h ↦
  by simpa [pointVertex_def] using congrArg RoleVertex.coord h

/-- `tailVertex` is injective. -/
theorem tailVertex_injective : Function.Injective tailVertex := fun _ _ h ↦
  by simpa [tailVertex_def] using congrArg RoleVertex.coord h

@[simp] theorem pointVertex_inj {p q : ℤ × ℤ} : pointVertex p = pointVertex q ↔ p = q :=
  pointVertex_injective.eq_iff

@[simp] theorem tailVertex_inj {p q : ℤ × ℤ} : tailVertex p = tailVertex q ↔ p = q :=
  tailVertex_injective.eq_iff

private lemma roleVertex_cases {P : RoleVertex → Prop}
    (hp : ∀ u v, P (pointVertex (u, v))) (ht : ∀ u v, P (tailVertex (u, v)))
    (w : RoleVertex) : P w := by
  rcases w with ⟨_ | _, ⟨u, v⟩⟩
  · exact hp u v
  · exact ht u v

/-- An ordered hexagonal edge record $(P, T)$ storing a point-role pair and a tail-role pair. -/
@[ext]
structure EdgeRecord where
  /-- Point-role endpoint coordinate pair. -/
  point : ℤ × ℤ
  /-- Tail-role endpoint coordinate pair. -/
  tail : ℤ × ℤ
  deriving DecidableEq, Repr, Hashable

/-- The unordered role-qualified edge $s(\mathsf{P}(\mathrm{point}), \mathsf{T}(\mathrm{tail}))$
associated to an `EdgeRecord`. -/
@[expose]
def edgeRecordSym2 (e : EdgeRecord) : Sym2 RoleVertex :=
  s(pointVertex e.point, tailVertex e.tail)

theorem edgeRecordSym2_def (e : EdgeRecord) :
    edgeRecordSym2 e = s(pointVertex e.point, tailVertex e.tail) := by rfl

/-- No `edgeRecordSym2 e` lies on the diagonal because point and tail roles differ. -/
theorem not_isDiag_edgeRecordSym2 (e : EdgeRecord) : ¬(edgeRecordSym2 e).IsDiag := by
  rw [edgeRecordSym2_def, Sym2.mk_isDiag_iff]
  exact pointVertex_ne_tailVertex e.point e.tail

/-- Distinct ordered `EdgeRecord`s determine distinct unordered edges in `Sym2 RoleVertex`. -/
theorem edgeRecordSym2_injective : Function.Injective edgeRecordSym2 := by
  intro e₁ e₂ h
  rw [edgeRecordSym2_def, edgeRecordSym2_def, Sym2.eq_iff] at h
  rcases h with ⟨hp, ht⟩ | ⟨hp, _⟩
  · exact EdgeRecord.ext (pointVertex_injective hp) (tailVertex_injective ht)
  · exact absurd hp (pointVertex_ne_tailVertex _ _)

@[simp] theorem edgeRecordSym2_inj {e₁ e₂ : EdgeRecord} :
    edgeRecordSym2 e₁ = edgeRecordSym2 e₂ ↔ e₁ = e₂ :=
  edgeRecordSym2_injective.eq_iff

@[simp] theorem mem_edgeRecordSym2_iff (w : RoleVertex) (e : EdgeRecord) :
    w ∈ edgeRecordSym2 e ↔ w = pointVertex e.point ∨ w = tailVertex e.tail := by
  rw [edgeRecordSym2_def e, Sym2.mem_iff (a := w)]

/-- A point-role vertex belongs to `edgeRecordSym2 e` iff its coordinates match `e.point`. -/
theorem pointVertex_mem_edgeRecordSym2_iff (p : ℤ × ℤ) (e : EdgeRecord) :
    pointVertex p ∈ edgeRecordSym2 e ↔ p = e.point := by
  simp [mem_edgeRecordSym2_iff (pointVertex p) e]

/-- A tail-role vertex belongs to `edgeRecordSym2 e` iff its coordinates match `e.tail`. -/
theorem tailVertex_mem_edgeRecordSym2_iff (p : ℤ × ℤ) (e : EdgeRecord) :
    tailVertex p ∈ edgeRecordSym2 e ↔ p = e.tail := by
  simp [mem_edgeRecordSym2_iff (tailVertex p) e, eq_comm]

end RoleVerticesAndRecords

section LocalRecords

/-- The five auxiliary A--B--C triples $U_0, \dots, U_4$ generated from $u = (A, B, C)$. -/
@[expose]
def auxTriple (u : AbcTriple) (j : Fin 5) : AbcTriple :=
  match j with
  | 0 => u | 1 => ⟨u.a + 1, u.b + 1, u.c⟩ | 2 => ⟨u.a + 1, u.b, u.c + 1⟩
  | 3 => ⟨u.a, u.b + 1, u.c⟩ | 4 => ⟨u.a, u.b, u.c + 1⟩

theorem auxTriple_def (u : AbcTriple) (j : Fin 5) :
    auxTriple u j = match j with
      | 0 => u | 1 => ⟨u.a + 1, u.b + 1, u.c⟩ | 2 => ⟨u.a + 1, u.b, u.c + 1⟩
      | 3 => ⟨u.a, u.b + 1, u.c⟩ | 4 => ⟨u.a, u.b, u.c + 1⟩ := by rfl

@[simp] theorem auxTriple_zero (u : AbcTriple) : auxTriple u 0 = u := by rfl
@[simp] theorem auxTriple_one (u : AbcTriple) : auxTriple u 1 = ⟨u.a + 1, u.b + 1, u.c⟩ := by
  rfl
@[simp] theorem auxTriple_two (u : AbcTriple) : auxTriple u 2 = ⟨u.a + 1, u.b, u.c + 1⟩ := by
  rfl
@[simp] theorem auxTriple_three (u : AbcTriple) : auxTriple u 3 = ⟨u.a, u.b + 1, u.c⟩ := by
  rfl
@[simp] theorem auxTriple_four (u : AbcTriple) : auxTriple u 4 = ⟨u.a, u.b, u.c + 1⟩ := by
  rfl

/-- The decoded integer pair $D_j = D(U_j)$ for cell $(x, y)$ and index $j \in \mathrm{Fin}\,5$. -/
@[expose]
def cellAuxCoord (x y : ℤ) (j : Fin 5) : ℤ × ℤ :=
  decodeABC (auxTriple (forwardABC x y) j)

theorem cellAuxCoord_def (x y : ℤ) (j : Fin 5) :
    cellAuxCoord x y j = decodeABC (auxTriple (forwardABC x y) j) := by rfl

/-- The base decoded coordinate $D_0 = D(U_0)$ equals $(x, y)$. -/
theorem cellAuxCoord_zero (x y : ℤ) : cellAuxCoord x y 0 = (x, y) := by
  rw [cellAuxCoord_def, auxTriple_zero, decodeABC_forwardABC]

/-- The six ordered local edge records $e_1, \dots, e_6$ (indexed `0..5`) of cell $(x, y)$. -/
@[expose]
def cellRecord (x y : ℤ) (i : Fin 6) : EdgeRecord :=
  match i with
  | 0 => ⟨cellAuxCoord x y 2, cellAuxCoord x y 1⟩
  | 1 => ⟨cellAuxCoord x y 0, cellAuxCoord x y 1⟩
  | 2 => ⟨cellAuxCoord x y 0, cellAuxCoord x y 3⟩
  | 3 => ⟨cellAuxCoord x y 4, cellAuxCoord x y 3⟩
  | 4 => ⟨cellAuxCoord x y 4, cellAuxCoord x y 0⟩
  | 5 => ⟨cellAuxCoord x y 2, cellAuxCoord x y 0⟩

theorem cellRecord_def (x y : ℤ) (i : Fin 6) :
    cellRecord x y i = match i with
      | 0 => ⟨cellAuxCoord x y 2, cellAuxCoord x y 1⟩
      | 1 => ⟨cellAuxCoord x y 0, cellAuxCoord x y 1⟩
      | 2 => ⟨cellAuxCoord x y 0, cellAuxCoord x y 3⟩
      | 3 => ⟨cellAuxCoord x y 4, cellAuxCoord x y 3⟩
      | 4 => ⟨cellAuxCoord x y 4, cellAuxCoord x y 0⟩
      | 5 => ⟨cellAuxCoord x y 2, cellAuxCoord x y 0⟩ := by rfl

@[simp] theorem cellRecord_zero (x y : ℤ) :
    cellRecord x y 0 = ⟨cellAuxCoord x y 2, cellAuxCoord x y 1⟩ := by rfl
@[simp] theorem cellRecord_one (x y : ℤ) :
    cellRecord x y 1 = ⟨cellAuxCoord x y 0, cellAuxCoord x y 1⟩ := by rfl
@[simp] theorem cellRecord_two (x y : ℤ) :
    cellRecord x y 2 = ⟨cellAuxCoord x y 0, cellAuxCoord x y 3⟩ := by rfl
@[simp] theorem cellRecord_three (x y : ℤ) :
    cellRecord x y 3 = ⟨cellAuxCoord x y 4, cellAuxCoord x y 3⟩ := by rfl
@[simp] theorem cellRecord_four (x y : ℤ) :
    cellRecord x y 4 = ⟨cellAuxCoord x y 4, cellAuxCoord x y 0⟩ := by rfl
@[simp] theorem cellRecord_five (x y : ℤ) :
    cellRecord x y 5 = ⟨cellAuxCoord x y 2, cellAuxCoord x y 0⟩ := by rfl

end LocalRecords

section ParityFormulas

/-- Closed-form evaluation of `cellAuxCoord x y j` for even rows $y \equiv 0 \pmod 2$. -/
theorem cellAuxCoord_even (x y : ℤ) (hy : y % 2 = 0) (j : Fin 5) :
    cellAuxCoord x y j = match j with
      | 0 => (x, y) | 1 => (x, y + 1) | 2 => (x, y - 1)
      | 3 => (x - 1, y + 1) | 4 => (x - 1, y - 1) := by
  rw [cellAuxCoord_def, decodeABC_eq_reverseABC, reverseABC_def, auxTriple_def, forwardABC_def]
  fin_cases j <;> ext <;> dsimp <;> omega

/-- Closed-form evaluation of `cellAuxCoord x y j` for odd rows $y \equiv 1 \pmod 2$. -/
theorem cellAuxCoord_odd (x y : ℤ) (hy : y % 2 = 1) (j : Fin 5) :
    cellAuxCoord x y j = match j with
      | 0 => (x, y) | 1 => (x + 1, y + 1) | 2 => (x + 1, y - 1)
      | 3 => (x, y + 1) | 4 => (x, y - 1) := by
  rw [cellAuxCoord_def, decodeABC_eq_reverseABC, reverseABC_def, auxTriple_def, forwardABC_def]
  fin_cases j <;> ext <;> dsimp <;> omega

/-- Even-row evaluation of `cellAuxCoord` under `Even y`. -/
theorem cellAuxCoord_even_of_even (x y : ℤ) (hy : Even y) (j : Fin 5) :
    cellAuxCoord x y j = match j with
      | 0 => (x, y) | 1 => (x, y + 1) | 2 => (x, y - 1)
      | 3 => (x - 1, y + 1) | 4 => (x - 1, y - 1) :=
  cellAuxCoord_even x y (Int.even_iff.mp hy) j

/-- Odd-row evaluation of `cellAuxCoord` under `Odd y`. -/
theorem cellAuxCoord_odd_of_odd (x y : ℤ) (hy : Odd y) (j : Fin 5) :
    cellAuxCoord x y j = match j with
      | 0 => (x, y) | 1 => (x + 1, y + 1) | 2 => (x + 1, y - 1)
      | 3 => (x, y + 1) | 4 => (x, y - 1) :=
  cellAuxCoord_odd x y (Int.odd_iff.mp hy) j

/-- Closed-form evaluation of `cellRecord x y i` for even rows $y \equiv 0 \pmod 2$. -/
theorem cellRecord_even (x y : ℤ) (hy : y % 2 = 0) (i : Fin 6) :
    cellRecord x y i = match i with
      | 0 => ⟨(x, y - 1), (x, y + 1)⟩ | 1 => ⟨(x, y), (x, y + 1)⟩
      | 2 => ⟨(x, y), (x - 1, y + 1)⟩ | 3 => ⟨(x - 1, y - 1), (x - 1, y + 1)⟩
      | 4 => ⟨(x - 1, y - 1), (x, y)⟩ | 5 => ⟨(x, y - 1), (x, y)⟩ := by
  fin_cases i <;> simp [cellAuxCoord_even x y hy]

/-- Closed-form evaluation of `cellRecord x y i` for odd rows $y \equiv 1 \pmod 2$. -/
theorem cellRecord_odd (x y : ℤ) (hy : y % 2 = 1) (i : Fin 6) :
    cellRecord x y i = match i with
      | 0 => ⟨(x + 1, y - 1), (x + 1, y + 1)⟩ | 1 => ⟨(x, y), (x + 1, y + 1)⟩
      | 2 => ⟨(x, y), (x, y + 1)⟩ | 3 => ⟨(x, y - 1), (x, y + 1)⟩
      | 4 => ⟨(x, y - 1), (x, y)⟩ | 5 => ⟨(x + 1, y - 1), (x, y)⟩ := by
  fin_cases i <;> simp [cellAuxCoord_odd x y hy]

theorem cellRecord_even_0 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 0 = ⟨(x, y - 1), (x, y + 1)⟩ := cellRecord_even x y hy 0
theorem cellRecord_even_1 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 1 = ⟨(x, y), (x, y + 1)⟩ := cellRecord_even x y hy 1
theorem cellRecord_even_2 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 2 = ⟨(x, y), (x - 1, y + 1)⟩ := cellRecord_even x y hy 2
theorem cellRecord_even_3 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 3 = ⟨(x - 1, y - 1), (x - 1, y + 1)⟩ := cellRecord_even x y hy 3
theorem cellRecord_even_4 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 4 = ⟨(x - 1, y - 1), (x, y)⟩ := cellRecord_even x y hy 4
theorem cellRecord_even_5 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 5 = ⟨(x, y - 1), (x, y)⟩ := cellRecord_even x y hy 5

theorem cellRecord_odd_0 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 0 = ⟨(x + 1, y - 1), (x + 1, y + 1)⟩ := cellRecord_odd x y hy 0
theorem cellRecord_odd_1 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 1 = ⟨(x, y), (x + 1, y + 1)⟩ := cellRecord_odd x y hy 1
theorem cellRecord_odd_2 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 2 = ⟨(x, y), (x, y + 1)⟩ := cellRecord_odd x y hy 2
theorem cellRecord_odd_3 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 3 = ⟨(x, y - 1), (x, y + 1)⟩ := cellRecord_odd x y hy 3
theorem cellRecord_odd_4 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 4 = ⟨(x, y - 1), (x, y)⟩ := cellRecord_odd x y hy 4
theorem cellRecord_odd_5 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 5 = ⟨(x + 1, y - 1), (x, y)⟩ := cellRecord_odd x y hy 5

/-- No within-role identification (point endpoints): $D_2, D_0, D_4$ are pairwise distinct. -/
theorem point_coords_nodup (x y : ℤ) :
    [cellAuxCoord x y 2, cellAuxCoord x y 0, cellAuxCoord x y 4].Nodup := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · simp [cellAuxCoord_even x y hy, Prod.ext_iff]; omega
  · simp [cellAuxCoord_odd x y hy, Prod.ext_iff]; omega

/-- No within-role identification (tail endpoints): $D_1, D_3, D_0$ are pairwise distinct. -/
theorem tail_coords_nodup (x y : ℤ) :
    [cellAuxCoord x y 1, cellAuxCoord x y 3, cellAuxCoord x y 0].Nodup := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · simp [cellAuxCoord_even x y hy, Prod.ext_iff]; omega
  · simp [cellAuxCoord_odd x y hy, Prod.ext_iff]

/-- The six local edge records of a single cell $(x, y)$ are pairwise distinct. -/
theorem cellRecord_injective_side (x y : ℤ) : Function.Injective (cellRecord x y) := by
  intro i j hij
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · rw [cellRecord_even x y hy i, cellRecord_even x y hy j] at hij
    fin_cases i <;> fin_cases j <;> simp only [EdgeRecord.mk.injEq, Prod.mk.injEq] at hij <;>
      first | rfl | omega
  · rw [cellRecord_odd x y hy i, cellRecord_odd x y hy j] at hij
    fin_cases i <;> fin_cases j <;> simp only [EdgeRecord.mk.injEq, Prod.mk.injEq] at hij <;>
      first | rfl | omega

/-- The finite set of six ordered edge records generated by cell $(x, y)$. -/
@[expose]
def cellRecordsFinset (x y : ℤ) : Finset EdgeRecord :=
  Finset.univ.image (cellRecord x y)

theorem cellRecordsFinset_def (x y : ℤ) :
    cellRecordsFinset x y = Finset.univ.image (cellRecord x y) := by rfl

@[simp] theorem mem_cellRecordsFinset_iff (x y : ℤ) (e : EdgeRecord) :
    e ∈ cellRecordsFinset x y ↔ ∃ i : Fin 6, cellRecord x y i = e := by
  rcases e with ⟨pt, tl⟩
  simp [cellRecordsFinset_def]

/-- Every cell generates exactly six distinct edge records. -/
@[simp] theorem cellRecordsFinset_card (x y : ℤ) : (cellRecordsFinset x y).card = 6 := by
  rw [cellRecordsFinset_def, Finset.card_image_of_injective _ (cellRecord_injective_side x y),
    Finset.card_fin]

end ParityFormulas

section CellCycle

/-- The simple bipartite graph on `RoleVertex` formed by the six records of cell $(x, y)$. -/
def cellGraph (x y : ℤ) : SimpleGraph RoleVertex :=
  SimpleGraph.fromEdgeSet (Set.range fun i : Fin 6 ↦ edgeRecordSym2 (cellRecord x y i))

theorem cellGraph_def (x y : ℤ) :
    cellGraph x y =
      SimpleGraph.fromEdgeSet (Set.range fun i : Fin 6 ↦ edgeRecordSym2 (cellRecord x y i)) := by
  rfl

@[simp] theorem cellGraph_adj_iff (x y : ℤ) (u v : RoleVertex) :
    (cellGraph x y).Adj u v ↔ ∃ i : Fin 6, s(u, v) = edgeRecordSym2 (cellRecord x y i) := by
  rw [cellGraph_def, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩; exact ⟨i, hi.symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨i, hi.symm⟩, fun huv ↦ ?_⟩
    subst huv
    exact not_isDiag_edgeRecordSym2 (cellRecord x y i) (hi ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- The edge set of `cellGraph x y` consists exactly of the six unordered cell records. -/
theorem cellGraph_edgeSet_eq (x y : ℤ) :
    (cellGraph x y).edgeSet = Set.range fun i : Fin 6 ↦ edgeRecordSym2 (cellRecord x y i) := by
  rw [cellGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
  refine sdiff_eq_left.mpr ?_
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩
  exact not_isDiag_edgeRecordSym2 (cellRecord x y i)

/-- The six role-qualified vertices of cell $(x, y)$ in cyclic order are pairwise distinct. -/
theorem cellVertices_nodup (x y : ℤ) :
    [pointVertex (cellAuxCoord x y 2), tailVertex (cellAuxCoord x y 1),
      pointVertex (cellAuxCoord x y 0), tailVertex (cellAuxCoord x y 3),
      pointVertex (cellAuxCoord x y 4), tailVertex (cellAuxCoord x y 0)].Nodup := by
  have hp := point_coords_nodup x y
  have ht := tail_coords_nodup x y
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hp ht ⊢
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [hp.1.1, hp.1.2, hp.2, ht.1.1, ht.1.2, ht.2, Ne.symm]

/-- Explicit closed walk of length six traversing the boundary of cell $(x, y)$ in order
$e_1, e_2, e_3, e_4, e_5, e_6$. -/
def cellCycleWalk (x y : ℤ) :
    (cellGraph x y).Walk (pointVertex (cellAuxCoord x y 2))
      (pointVertex (cellAuxCoord x y 2)) :=
  .cons (u := pointVertex (cellAuxCoord x y 2)) (v := tailVertex (cellAuxCoord x y 1))
    ((cellGraph_adj_iff x y _ _).mpr ⟨0, by simp [edgeRecordSym2_def]⟩) <|
  .cons (v := pointVertex (cellAuxCoord x y 0))
    ((cellGraph_adj_iff x y _ _).mpr ⟨1, by simp [edgeRecordSym2_def, Sym2.eq_swap]⟩) <|
  .cons (v := tailVertex (cellAuxCoord x y 3))
    ((cellGraph_adj_iff x y _ _).mpr ⟨2, by simp [edgeRecordSym2_def]⟩) <|
  .cons (v := pointVertex (cellAuxCoord x y 4))
    ((cellGraph_adj_iff x y _ _).mpr ⟨3, by simp [edgeRecordSym2_def, Sym2.eq_swap]⟩) <|
  .cons (v := tailVertex (cellAuxCoord x y 0))
    ((cellGraph_adj_iff x y _ _).mpr ⟨4, by simp [edgeRecordSym2_def]⟩) <|
  .cons (v := pointVertex (cellAuxCoord x y 2))
    ((cellGraph_adj_iff x y _ _).mpr ⟨5, by simp [edgeRecordSym2_def, Sym2.eq_swap]⟩) .nil

theorem cellCycleWalk_def (x y : ℤ) :
    cellCycleWalk x y =
      .cons (u := pointVertex (cellAuxCoord x y 2)) (v := tailVertex (cellAuxCoord x y 1))
        ((cellGraph_adj_iff x y _ _).mpr ⟨0, by simp [edgeRecordSym2_def]⟩)
      (.cons (v := pointVertex (cellAuxCoord x y 0))
        ((cellGraph_adj_iff x y _ _).mpr ⟨1, by simp [edgeRecordSym2_def, Sym2.eq_swap]⟩)
      (.cons (v := tailVertex (cellAuxCoord x y 3))
        ((cellGraph_adj_iff x y _ _).mpr ⟨2, by simp [edgeRecordSym2_def]⟩)
      (.cons (v := pointVertex (cellAuxCoord x y 4))
        ((cellGraph_adj_iff x y _ _).mpr ⟨3, by simp [edgeRecordSym2_def, Sym2.eq_swap]⟩)
      (.cons (v := tailVertex (cellAuxCoord x y 0))
        ((cellGraph_adj_iff x y _ _).mpr ⟨4, by simp [edgeRecordSym2_def]⟩)
      (.cons (v := pointVertex (cellAuxCoord x y 2))
        ((cellGraph_adj_iff x y _ _).mpr ⟨5, by simp [edgeRecordSym2_def, Sym2.eq_swap]⟩)
        .nil))))) := by rfl

@[simp] theorem cellCycleWalk_length (x y : ℤ) : (cellCycleWalk x y).length = 6 := by rfl

/-- The seven-vertex support list visited by `cellCycleWalk x y`. -/
theorem cellCycleWalk_support (x y : ℤ) :
    (cellCycleWalk x y).support =
      [pointVertex (cellAuxCoord x y 2), tailVertex (cellAuxCoord x y 1),
       pointVertex (cellAuxCoord x y 0), tailVertex (cellAuxCoord x y 3),
       pointVertex (cellAuxCoord x y 4), tailVertex (cellAuxCoord x y 0),
       pointVertex (cellAuxCoord x y 2)] := by rfl

/-- The list of six edges traversed by `cellCycleWalk x y`. -/
theorem cellCycleWalk_edges (x y : ℤ) :
    (cellCycleWalk x y).edges =
      [edgeRecordSym2 (cellRecord x y 0), edgeRecordSym2 (cellRecord x y 1),
       edgeRecordSym2 (cellRecord x y 2), edgeRecordSym2 (cellRecord x y 3),
       edgeRecordSym2 (cellRecord x y 4), edgeRecordSym2 (cellRecord x y 5)] := by
  change [s(pointVertex (cellAuxCoord x y 2), tailVertex (cellAuxCoord x y 1)),
    s(tailVertex (cellAuxCoord x y 1), pointVertex (cellAuxCoord x y 0)),
    s(pointVertex (cellAuxCoord x y 0), tailVertex (cellAuxCoord x y 3)),
    s(tailVertex (cellAuxCoord x y 3), pointVertex (cellAuxCoord x y 4)),
    s(pointVertex (cellAuxCoord x y 4), tailVertex (cellAuxCoord x y 0)),
    s(tailVertex (cellAuxCoord x y 0), pointVertex (cellAuxCoord x y 2))] = _
  simp [edgeRecordSym2_def]

/-- `cellCycleWalk x y` is a simple six-cycle on the six role-qualified vertices of cell
$(x, y)$. -/
theorem cellCycleWalk_isCycle (x y : ℤ) : (cellCycleWalk x y).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  have hv := cellVertices_nodup x y
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [cellCycleWalk_edges]
    have hinj : Function.Injective fun i : Fin 6 ↦ edgeRecordSym2 (cellRecord x y i) :=
      edgeRecordSym2_injective.comp (cellRecord_injective_side x y)
    exact List.Nodup.map hinj (by decide : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Nodup)
  · intro h
    have hl := congrArg SimpleGraph.Walk.length h
    simp [cellCycleWalk_length] at hl
  · rw [cellCycleWalk_support, List.tail_cons]
    exact hv.perm (List.perm_append_comm (l₁ := [_]))

/-- The edge set of `cellCycleWalk x y` coincides with the full edge set of `cellGraph x y`. -/
theorem cellCycleWalk_edgeSet (x y : ℤ) :
    (cellCycleWalk x y).edgeSet = (cellGraph x y).edgeSet := by
  rw [cellGraph_edgeSet_eq]
  ext e
  rw [SimpleGraph.Walk.mem_edgeSet, cellCycleWalk_edges]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
        exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

end CellCycle

section NeighborMatching

/-- Neighbor cell offset $(\Delta x, \Delta y)$ across local edge $i \in \mathrm{Fin}\,6$ from a
cell in row $y$. -/
@[expose]
def neighborOffset (y : ℤ) (i : Fin 6) : ℤ × ℤ :=
  if y % 2 = 0 then match i with
    | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (-1, -1) | 5 => (0, -1)
  else match i with
    | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (1, -1)

theorem neighborOffset_def (y : ℤ) (i : Fin 6) :
    neighborOffset y i = if y % 2 = 0 then match i with
      | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (-1, -1) | 5 => (0, -1)
    else match i with
      | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (1, -1) := by
  rfl

/-- Evaluation of `neighborOffset` on even rows $y \equiv 0 \pmod 2$. -/
theorem neighborOffset_even (y : ℤ) (hy : y % 2 = 0) (i : Fin 6) :
    neighborOffset y i = match i with
      | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (-1, -1) | 5 => (0, -1) := by
  rw [neighborOffset_def]; simp [hy]

/-- Evaluation of `neighborOffset` on odd rows $y \equiv 1 \pmod 2$. -/
theorem neighborOffset_odd (y : ℤ) (hy : y % 2 = 1) (i : Fin 6) :
    neighborOffset y i = match i with
      | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (1, -1) := by
  rw [neighborOffset_def]; simp [show y % 2 ≠ 0 by omega]

@[simp] theorem neighborOffset_even_0 (y : ℤ) (hy : y % 2 = 0) :
    neighborOffset y 0 = (1, 0) := neighborOffset_even y hy 0
@[simp] theorem neighborOffset_even_1 (y : ℤ) (hy : y % 2 = 0) :
    neighborOffset y 1 = (0, 1) := neighborOffset_even y hy 1
@[simp] theorem neighborOffset_even_2 (y : ℤ) (hy : y % 2 = 0) :
    neighborOffset y 2 = (-1, 1) := neighborOffset_even y hy 2
@[simp] theorem neighborOffset_even_3 (y : ℤ) (hy : y % 2 = 0) :
    neighborOffset y 3 = (-1, 0) := neighborOffset_even y hy 3
@[simp] theorem neighborOffset_even_4 (y : ℤ) (hy : y % 2 = 0) :
    neighborOffset y 4 = (-1, -1) := neighborOffset_even y hy 4
@[simp] theorem neighborOffset_even_5 (y : ℤ) (hy : y % 2 = 0) :
    neighborOffset y 5 = (0, -1) := neighborOffset_even y hy 5

@[simp] theorem neighborOffset_odd_0 (y : ℤ) (hy : y % 2 = 1) :
    neighborOffset y 0 = (1, 0) := neighborOffset_odd y hy 0
@[simp] theorem neighborOffset_odd_1 (y : ℤ) (hy : y % 2 = 1) :
    neighborOffset y 1 = (1, 1) := neighborOffset_odd y hy 1
@[simp] theorem neighborOffset_odd_2 (y : ℤ) (hy : y % 2 = 1) :
    neighborOffset y 2 = (0, 1) := neighborOffset_odd y hy 2
@[simp] theorem neighborOffset_odd_3 (y : ℤ) (hy : y % 2 = 1) :
    neighborOffset y 3 = (-1, 0) := neighborOffset_odd y hy 3
@[simp] theorem neighborOffset_odd_4 (y : ℤ) (hy : y % 2 = 1) :
    neighborOffset y 4 = (0, -1) := neighborOffset_odd y hy 4
@[simp] theorem neighborOffset_odd_5 (y : ℤ) (hy : y % 2 = 1) :
    neighborOffset y 5 = (1, -1) := neighborOffset_odd y hy 5

/-- Every neighbor offset is nonzero. -/
theorem neighborOffset_ne_zero (y : ℤ) (i : Fin 6) : neighborOffset y i ≠ (0, 0) := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy <;> fin_cases i <;> simp [hy]

/-- Stepping across edge `i` and back across edge `i + 3` is an involution on $\mathbb{Z}^2$. -/
theorem neighborOffset_involutive (x y : ℤ) (i : Fin 6) :
    ((x, y) + neighborOffset y i) + neighborOffset ((x, y) + neighborOffset y i).2 (i + 3) =
      (x, y) := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · have h1 : (y + 1) % 2 = 1 := by omega
    have h2 : (y + -1) % 2 = 1 := by omega
    fin_cases i <;> simp only [Prod.mk_add_mk, Int.add_zero,
      neighborOffset_even, neighborOffset_odd, hy, h1, h2] <;> ext <;> dsimp <;> omega
  · have h1 : (y + 1) % 2 = 0 := by omega
    have h2 : (y + -1) % 2 = 0 := by omega
    fin_cases i <;> simp only [Prod.mk_add_mk, Int.add_zero,
      neighborOffset_odd, neighborOffset_even, hy, h1, h2] <;> ext <;> dsimp <;> omega

/-- Exact neighbor matching: local record `i` of cell $(x, y)$ equals local record `i + 3` of
its neighbor across side `i`. -/
theorem cellRecord_neighbor (x y : ℤ) (i : Fin 6) :
    cellRecord x y i =
      cellRecord ((x, y) + neighborOffset y i).1 ((x, y) + neighborOffset y i).2 (i + 3) := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · have h1 : (y + 1) % 2 = 1 := by omega
    have h2 : (y + -1) % 2 = 1 := by omega
    fin_cases i <;> simp only [neighborOffset_even, Prod.fst_add, Prod.snd_add, Int.add_zero,
      cellRecord_even, cellRecord_odd, hy, h1, h2] <;> ext <;> dsimp <;> omega
  · have h1 : (y + 1) % 2 = 0 := by omega
    have h2 : (y + -1) % 2 = 0 := by omega
    fin_cases i <;> simp only [neighborOffset_odd, Prod.fst_add, Prod.snd_add, Int.add_zero,
      cellRecord_odd, cellRecord_even, hy, h1, h2] <;> ext <;> dsimp <;> omega

/-- Even-row neighbor identity for $e_1$ (index `0`). -/
theorem cellRecord_even_neighbor_0 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 0 = cellRecord (x + 1) y 3 := by simpa [hy] using cellRecord_neighbor x y 0
/-- Even-row neighbor identity for $e_2$ (index `1`). -/
theorem cellRecord_even_neighbor_1 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 1 = cellRecord x (y + 1) 4 := by simpa [hy] using cellRecord_neighbor x y 1
/-- Even-row neighbor identity for $e_3$ (index `2`). -/
theorem cellRecord_even_neighbor_2 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 2 = cellRecord (x - 1) (y + 1) 5 := by
  simpa [hy, sub_eq_add_neg] using cellRecord_neighbor x y 2
/-- Even-row neighbor identity for $e_4$ (index `3`). -/
theorem cellRecord_even_neighbor_3 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 3 = cellRecord (x - 1) y 0 := by
  simpa [hy, sub_eq_add_neg] using cellRecord_neighbor x y 3
/-- Even-row neighbor identity for $e_5$ (index `4`). -/
theorem cellRecord_even_neighbor_4 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 4 = cellRecord (x - 1) (y - 1) 1 := by
  simpa [hy, sub_eq_add_neg] using cellRecord_neighbor x y 4
/-- Even-row neighbor identity for $e_6$ (index `5`). -/
theorem cellRecord_even_neighbor_5 (x y : ℤ) (hy : y % 2 = 0) :
    cellRecord x y 5 = cellRecord x (y - 1) 2 := by
  simpa [hy, sub_eq_add_neg] using cellRecord_neighbor x y 5

/-- Odd-row neighbor identity for $e_1$ (index `0`). -/
theorem cellRecord_odd_neighbor_0 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 0 = cellRecord (x + 1) y 3 := by simpa [hy] using cellRecord_neighbor x y 0
/-- Odd-row neighbor identity for $e_2$ (index `1`). -/
theorem cellRecord_odd_neighbor_1 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 1 = cellRecord (x + 1) (y + 1) 4 := by
  simpa [hy] using cellRecord_neighbor x y 1
/-- Odd-row neighbor identity for $e_3$ (index `2`). -/
theorem cellRecord_odd_neighbor_2 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 2 = cellRecord x (y + 1) 5 := by simpa [hy] using cellRecord_neighbor x y 2
/-- Odd-row neighbor identity for $e_4$ (index `3`). -/
theorem cellRecord_odd_neighbor_3 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 3 = cellRecord (x - 1) y 0 := by
  simpa [hy, sub_eq_add_neg] using cellRecord_neighbor x y 3
/-- Odd-row neighbor identity for $e_5$ (index `4`). -/
theorem cellRecord_odd_neighbor_4 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 4 = cellRecord x (y - 1) 1 := by
  simpa [hy, sub_eq_add_neg] using cellRecord_neighbor x y 4
/-- Odd-row neighbor identity for $e_6$ (index `5`). -/
theorem cellRecord_odd_neighbor_5 (x y : ℤ) (hy : y % 2 = 1) :
    cellRecord x y 5 = cellRecord (x + 1) (y - 1) 2 := by
  simpa [hy, sub_eq_add_neg] using cellRecord_neighbor x y 5

/-- Exact characterization of matching edge records: two cells produce the same ordered record
if and only if they are the same cell and side, or they are neighbors across that side. -/
theorem cellRecord_eq_iff (x₁ y₁ : ℤ) (i₁ : Fin 6) (x₂ y₂ : ℤ) (i₂ : Fin 6) :
    cellRecord x₁ y₁ i₁ = cellRecord x₂ y₂ i₂ ↔
      ((x₂, y₂) = (x₁, y₁) ∧ i₂ = i₁) ∨
        ((x₂, y₂) = (x₁, y₁) + neighborOffset y₁ i₁ ∧ i₂ = i₁ + 3) := by
  constructor
  · intro h
    rcases Int.emod_two_eq_zero_or_one y₁ with hy₁ | hy₁ <;>
      rcases Int.emod_two_eq_zero_or_one y₂ with hy₂ | hy₂ <;>
      first
      | rw [cellRecord_even x₁ y₁ hy₁ i₁, cellRecord_even x₂ y₂ hy₂ i₂] at h
      | rw [cellRecord_even x₁ y₁ hy₁ i₁, cellRecord_odd x₂ y₂ hy₂ i₂] at h
      | rw [cellRecord_odd x₁ y₁ hy₁ i₁, cellRecord_even x₂ y₂ hy₂ i₂] at h
      | rw [cellRecord_odd x₁ y₁ hy₁ i₁, cellRecord_odd x₂ y₂ hy₂ i₂] at h
    all_goals
      fin_cases i₁ <;> fin_cases i₂ <;>
        simp only [EdgeRecord.mk.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        first
        | exact Or.inl ⟨Prod.ext (by omega) (by omega), rfl⟩
        | (refine Or.inr ⟨?_, ?_⟩
           · first | rw [neighborOffset_even y₁ hy₁] | rw [neighborOffset_odd y₁ hy₁]
             ext <;> dsimp <;> omega
           · decide)
        | (exfalso; omega)
  · rintro (⟨hxy, rfl⟩ | ⟨hxy, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; rfl
    · rw [Prod.ext_iff] at hxy; rcases hxy with ⟨rfl, rfl⟩; exact cellRecord_neighbor x₁ y₁ i₁

/-- No third cell generates the same ordered edge record. -/
theorem cellRecord_unique_partner (x y : ℤ) (i : Fin 6) :
    ∀ c : ℤ × ℤ, c ≠ (x, y) → c ≠ (x, y) + neighborOffset y i →
      ∀ j : Fin 6, cellRecord c.1 c.2 j ≠ cellRecord x y i := by
  intro c hc₁ hc₂ j hj
  rw [eq_comm, cellRecord_eq_iff] at hj
  rcases hj with ⟨hc, _⟩ | ⟨hc, _⟩
  · exact hc₁ hc
  · exact hc₂ hc

end NeighborMatching

section VertexIncidence

/-- For a role-qualified vertex $w$, returns the three incident `(cell, (side₁, side₂))`
entries indexed by `Fin 3`. -/
def incidentCellSides (w : RoleVertex) (a : Fin 3) : (ℤ × ℤ) × (Fin 6 × Fin 6) :=
  let u := w.coord.1; let v := w.coord.2
  match w.role with
  | .point => if v % 2 = 0 then match a with
      | 0 => ((u, v), (1, 2)) | 1 => ((u, v + 1), (3, 4)) | 2 => ((u - 1, v + 1), (0, 5))
    else match a with
      | 0 => ((u, v), (1, 2)) | 1 => ((u, v + 1), (0, 5)) | 2 => ((u + 1, v + 1), (3, 4))
  | .tail => if v % 2 = 0 then match a with
      | 0 => ((u, v), (4, 5)) | 1 => ((u, v - 1), (2, 3)) | 2 => ((u - 1, v - 1), (0, 1))
    else match a with
      | 0 => ((u, v), (4, 5)) | 1 => ((u, v - 1), (0, 1)) | 2 => ((u + 1, v - 1), (2, 3))

theorem incidentCellSides_def (w : RoleVertex) (a : Fin 3) :
    incidentCellSides w a =
      let u := w.coord.1; let v := w.coord.2
      match w.role with
      | .point => if v % 2 = 0 then match a with
          | 0 => ((u, v), (1, 2)) | 1 => ((u, v + 1), (3, 4)) | 2 => ((u - 1, v + 1), (0, 5))
        else match a with
          | 0 => ((u, v), (1, 2)) | 1 => ((u, v + 1), (0, 5)) | 2 => ((u + 1, v + 1), (3, 4))
      | .tail => if v % 2 = 0 then match a with
          | 0 => ((u, v), (4, 5)) | 1 => ((u, v - 1), (2, 3)) | 2 => ((u - 1, v - 1), (0, 1))
        else match a with
          | 0 => ((u, v), (4, 5)) | 1 => ((u, v - 1), (0, 1)) | 2 => ((u + 1, v - 1), (2, 3)) := by
  rfl

@[simp] theorem incidentCellSides_point_even (u v : ℤ) (hv : v % 2 = 0) (a : Fin 3) :
    incidentCellSides (pointVertex (u, v)) a = match a with
      | 0 => ((u, v), (1, 2)) | 1 => ((u, v + 1), (3, 4)) | 2 => ((u - 1, v + 1), (0, 5)) := by
  rw [incidentCellSides_def, pointVertex_role, pointVertex_coord]; simp [hv]

@[simp] theorem incidentCellSides_point_odd (u v : ℤ) (hv : v % 2 = 1) (a : Fin 3) :
    incidentCellSides (pointVertex (u, v)) a = match a with
      | 0 => ((u, v), (1, 2)) | 1 => ((u, v + 1), (0, 5)) | 2 => ((u + 1, v + 1), (3, 4)) := by
  rw [incidentCellSides_def, pointVertex_role, pointVertex_coord]; simp [show v % 2 ≠ 0 by omega]

@[simp] theorem incidentCellSides_tail_even (u v : ℤ) (hv : v % 2 = 0) (a : Fin 3) :
    incidentCellSides (tailVertex (u, v)) a = match a with
      | 0 => ((u, v), (4, 5)) | 1 => ((u, v - 1), (2, 3)) | 2 => ((u - 1, v - 1), (0, 1)) := by
  rw [incidentCellSides_def, tailVertex_role, tailVertex_coord]; simp [hv]

@[simp] theorem incidentCellSides_tail_odd (u v : ℤ) (hv : v % 2 = 1) (a : Fin 3) :
    incidentCellSides (tailVertex (u, v)) a = match a with
      | 0 => ((u, v), (4, 5)) | 1 => ((u, v - 1), (0, 1)) | 2 => ((u + 1, v - 1), (2, 3)) := by
  rw [incidentCellSides_def, tailVertex_role, tailVertex_coord]; simp [show v % 2 ≠ 0 by omega]

/-- Exhaustiveness of the endpoint-incidence tables: a role-qualified vertex $w$ belongs to
`edgeRecordSym2 (cellRecord x y i)` if and only if $((x, y), i)$ appears in
`incidentCellSides w`. -/
theorem mem_cellRecord_vertex_iff (w : RoleVertex) (x y : ℤ) (i : Fin 6) :
    w ∈ edgeRecordSym2 (cellRecord x y i) ↔
      ∃ a : Fin 3, (incidentCellSides w a).1 = (x, y) ∧
        (i = (incidentCellSides w a).2.1 ∨ i = (incidentCellSides w a).2.2) := by
  have hpe := incidentCellSides_point_even; have hpo := incidentCellSides_point_odd
  have hte := incidentCellSides_tail_even; have hto := incidentCellSides_tail_odd
  induction w using roleVertex_cases with
  | hp u v =>
    constructor
    · intro hw
      rw [pointVertex_mem_edgeRecordSym2_iff] at hw
      rcases Int.emod_two_eq_zero_or_one y with hy | hy
      · have hy' : (y - 1) % 2 = 1 := by omega
        rw [cellRecord_even x y hy i] at hw
        fin_cases i <;> simp only [Prod.mk.injEq] at hw <;> rcases hw with ⟨rfl, rfl⟩ <;>
          first
          | (refine ⟨0, ?_, ?_⟩ <;> (solve | simp [hpe _ _ hy]))
          | (refine ⟨1, ?_, ?_⟩ <;> (solve | simp [hpo _ _ hy']))
          | (refine ⟨2, ?_, ?_⟩ <;> (solve | simp [hpo _ _ hy']))
      · have hy' : (y - 1) % 2 = 0 := by omega
        rw [cellRecord_odd x y hy i] at hw
        fin_cases i <;> simp only [Prod.mk.injEq] at hw <;> rcases hw with ⟨rfl, rfl⟩ <;>
          first
          | (refine ⟨0, ?_, ?_⟩ <;> (solve | simp [hpo _ _ hy]))
          | (refine ⟨1, ?_, ?_⟩ <;> (solve | simp [hpe _ _ hy']))
          | (refine ⟨2, ?_, ?_⟩ <;> (solve | simp [hpe _ _ hy']))
    · rintro ⟨a, ha, hi⟩
      rw [pointVertex_mem_edgeRecordSym2_iff]
      rcases Int.emod_two_eq_zero_or_one v with hv | hv
      · have hv' : (v + 1) % 2 = 1 := by omega
        fin_cases a <;> simp only [hpe u v hv, Prod.mk.injEq] at ha hi <;>
          rcases ha with ⟨hx, hy⟩ <;> rcases hi with rfl | rfl <;>
          simp only [← hx, ← hy, cellRecord_even _ _ hv, cellRecord_odd _ _ hv'] <;>
          ext <;> dsimp <;> omega
      · have hv' : (v + 1) % 2 = 0 := by omega
        fin_cases a <;> simp only [hpo u v hv, Prod.mk.injEq] at ha hi <;>
          rcases ha with ⟨hx, hy⟩ <;> rcases hi with rfl | rfl <;>
          simp only [← hx, ← hy, cellRecord_odd _ _ hv, cellRecord_even _ _ hv'] <;>
          ext <;> dsimp <;> omega
  | ht u v =>
    constructor
    · intro hw
      rw [tailVertex_mem_edgeRecordSym2_iff] at hw
      rcases Int.emod_two_eq_zero_or_one y with hy | hy
      · have hy' : (y + 1) % 2 = 1 := by omega
        rw [cellRecord_even x y hy i] at hw
        fin_cases i <;> simp only [Prod.mk.injEq] at hw <;> rcases hw with ⟨rfl, rfl⟩ <;>
          first
          | (refine ⟨0, ?_, ?_⟩ <;> (solve | simp [hte _ _ hy]))
          | (refine ⟨1, ?_, ?_⟩ <;> (solve | simp [hto _ _ hy']))
          | (refine ⟨2, ?_, ?_⟩ <;> (solve | simp [hto _ _ hy']))
      · have hy' : (y + 1) % 2 = 0 := by omega
        rw [cellRecord_odd x y hy i] at hw
        fin_cases i <;> simp only [Prod.mk.injEq] at hw <;> rcases hw with ⟨rfl, rfl⟩ <;>
          first
          | (refine ⟨0, ?_, ?_⟩ <;> (solve | simp [hto _ _ hy]))
          | (refine ⟨1, ?_, ?_⟩ <;> (solve | simp [hte _ _ hy']))
          | (refine ⟨2, ?_, ?_⟩ <;> (solve | simp [hte _ _ hy']))
    · rintro ⟨a, ha, hi⟩
      rw [tailVertex_mem_edgeRecordSym2_iff]
      rcases Int.emod_two_eq_zero_or_one v with hv | hv
      · have hv' : (v - 1) % 2 = 1 := by omega
        fin_cases a <;> simp only [hte u v hv, Prod.mk.injEq] at ha hi <;>
          rcases ha with ⟨hx, hy⟩ <;> rcases hi with rfl | rfl <;>
          simp only [← hx, ← hy, cellRecord_even _ _ hv, cellRecord_odd _ _ hv'] <;>
          ext <;> dsimp <;> omega
      · have hv' : (v - 1) % 2 = 0 := by omega
        fin_cases a <;> simp only [hto u v hv, Prod.mk.injEq] at ha hi <;>
          rcases ha with ⟨hx, hy⟩ <;> rcases hi with rfl | rfl <;>
          simp only [← hx, ← hy, cellRecord_odd _ _ hv, cellRecord_even _ _ hv'] <;>
          ext <;> dsimp <;> omega

/-- The three cells incident to any role-qualified vertex $w$ are pairwise distinct. -/
theorem incidentCells_nodup (w : RoleVertex) :
    [(incidentCellSides w 0).1, (incidentCellSides w 1).1, (incidentCellSides w 2).1].Nodup := by
  induction w using roleVertex_cases with
  | hp u v =>
    rcases Int.emod_two_eq_zero_or_one v with hv | hv <;> simp [hv, Prod.ext_iff]; omega
  | ht u v =>
    rcases Int.emod_two_eq_zero_or_one v with hv | hv <;> simp [hv, Prod.ext_iff] <;> omega

/-- Paired local edges and pairwise distinctness at an even-row point vertex $\mathsf{P}(u, v)$. -/
theorem paired_records_point_even (u v : ℤ) (hv : v % 2 = 0) :
    cellRecord u v 1 = cellRecord u (v + 1) 4 ∧
      cellRecord u v 2 = cellRecord (u - 1) (v + 1) 5 ∧
      cellRecord u (v + 1) 3 = cellRecord (u - 1) (v + 1) 0 ∧
      [cellRecord u v 1, cellRecord u v 2, cellRecord u (v + 1) 3].Nodup := by
  have hv1 : (v + 1) % 2 = 1 := by omega
  simp [cellRecord_even u v hv, cellRecord_odd u (v + 1) hv1,
    cellRecord_odd (u - 1) (v + 1) hv1, EdgeRecord.ext_iff, Prod.ext_iff]
  omega

/-- Paired local edges and pairwise distinctness at an odd-row point vertex $\mathsf{P}(u, v)$. -/
theorem paired_records_point_odd (u v : ℤ) (hv : v % 2 = 1) :
    cellRecord u v 1 = cellRecord (u + 1) (v + 1) 4 ∧
      cellRecord u v 2 = cellRecord u (v + 1) 5 ∧
      cellRecord u (v + 1) 0 = cellRecord (u + 1) (v + 1) 3 ∧
      [cellRecord u v 1, cellRecord u v 2, cellRecord u (v + 1) 0].Nodup := by
  have hv1 : (v + 1) % 2 = 0 := by omega
  simp [cellRecord_odd u v hv, cellRecord_even u (v + 1) hv1,
    cellRecord_even (u + 1) (v + 1) hv1, EdgeRecord.ext_iff, Prod.ext_iff]

/-- Paired local edges and pairwise distinctness at an even-row tail vertex $\mathsf{T}(u, v)$. -/
theorem paired_records_tail_even (u v : ℤ) (hv : v % 2 = 0) :
    cellRecord u v 4 = cellRecord (u - 1) (v - 1) 1 ∧
      cellRecord u v 5 = cellRecord u (v - 1) 2 ∧
      cellRecord u (v - 1) 3 = cellRecord (u - 1) (v - 1) 0 ∧
      [cellRecord u v 4, cellRecord u v 5, cellRecord u (v - 1) 3].Nodup := by
  have hv1 : (v - 1) % 2 = 1 := by omega
  simp [cellRecord_even u v hv, cellRecord_odd u (v - 1) hv1,
    cellRecord_odd (u - 1) (v - 1) hv1, EdgeRecord.ext_iff, Prod.ext_iff]
  omega

/-- Paired local edges and pairwise distinctness at an odd-row tail vertex $\mathsf{T}(u, v)$. -/
theorem paired_records_tail_odd (u v : ℤ) (hv : v % 2 = 1) :
    cellRecord u v 4 = cellRecord u (v - 1) 1 ∧
      cellRecord u v 5 = cellRecord (u + 1) (v - 1) 2 ∧
      cellRecord u (v - 1) 0 = cellRecord (u + 1) (v - 1) 3 ∧
      [cellRecord u v 4, cellRecord u v 5, cellRecord u (v - 1) 0].Nodup := by
  have hv1 : (v - 1) % 2 = 0 := by omega
  simp [cellRecord_odd u v hv, cellRecord_even u (v - 1) hv1,
    cellRecord_even (u + 1) (v - 1) hv1, EdgeRecord.ext_iff, Prod.ext_iff]
  omega

/-- The finite set of three primal cells incident to role-qualified vertex $w$. -/
def incidentCells (w : RoleVertex) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun a : Fin 3 ↦ (incidentCellSides w a).1

theorem incidentCells_def (w : RoleVertex) :
    incidentCells w = Finset.univ.image fun a : Fin 3 ↦ (incidentCellSides w a).1 := by rfl

/-- A cell $c$ belongs to `incidentCells w` iff one of its six edges contains $w$. -/
theorem mem_incidentCells_iff (w : RoleVertex) (c : ℤ × ℤ) :
    c ∈ incidentCells w ↔ ∃ i : Fin 6, w ∈ edgeRecordSym2 (cellRecord c.1 c.2 i) := by
  simp only [incidentCells_def, Finset.mem_image, Finset.mem_univ, true_and,
    mem_cellRecord_vertex_iff]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨(incidentCellSides w a).2.1, a, ha, Or.inl rfl⟩
  · rintro ⟨i, a, ha, _⟩; exact ⟨a, ha⟩

/-- Every role-qualified vertex is incident to exactly three cells. -/
@[simp] theorem card_incidentCells (w : RoleVertex) : (incidentCells w).card = 3 := by
  have hnd := incidentCells_nodup w
  rw [incidentCells_def]
  have himg : (Finset.univ.image fun a : Fin 3 ↦ (incidentCellSides w a).1) =
      [(incidentCellSides w 0).1, (incidentCellSides w 1).1,
       (incidentCellSides w 2).1].toFinset := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨a, rfl⟩; fin_cases a <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [himg, List.toFinset_card_of_nodup hnd]; rfl

/-- The finite set of ordered edge records incident to role-qualified vertex $w$. -/
def incidentEdgeRecords (w : RoleVertex) : Finset EdgeRecord :=
  Finset.univ.biUnion fun a : Fin 3 ↦
    {cellRecord (incidentCellSides w a).1.1 (incidentCellSides w a).1.2
       (incidentCellSides w a).2.1,
     cellRecord (incidentCellSides w a).1.1 (incidentCellSides w a).1.2
       (incidentCellSides w a).2.2}

theorem incidentEdgeRecords_def (w : RoleVertex) :
    incidentEdgeRecords w = Finset.univ.biUnion fun a : Fin 3 ↦
      {cellRecord (incidentCellSides w a).1.1 (incidentCellSides w a).1.2
         (incidentCellSides w a).2.1,
       cellRecord (incidentCellSides w a).1.1 (incidentCellSides w a).1.2
         (incidentCellSides w a).2.2} := by rfl

/-- Characterization of `incidentEdgeRecords w` as all cell records containing $w$. -/
theorem mem_incidentEdgeRecords_iff (w : RoleVertex) (e : EdgeRecord) :
    e ∈ incidentEdgeRecords w ↔
      ∃ x y : ℤ, ∃ i : Fin 6, cellRecord x y i = e ∧ w ∈ edgeRecordSym2 e := by
  simp only [incidentEdgeRecords_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl⟩
    · exact ⟨_, _, _, rfl, (mem_cellRecord_vertex_iff w _ _ _).mpr ⟨a, by simp, Or.inl rfl⟩⟩
    · exact ⟨_, _, _, rfl, (mem_cellRecord_vertex_iff w _ _ _).mpr ⟨a, by simp, Or.inr rfl⟩⟩
  · rintro ⟨x, y, i, rfl, hw⟩
    obtain ⟨a, ha, hi⟩ := (mem_cellRecord_vertex_iff w x y i).mp hw
    refine ⟨a, ?_⟩
    have hx : (incidentCellSides w a).1.1 = x := by rw [ha]
    have hy : (incidentCellSides w a).1.2 = y := by rw [ha]
    rcases hi with rfl | rfl
    · left; rw [hx, hy]
    · right; rw [hx, hy]

private lemma card_triple_finset {α : Type*} [DecidableEq α] {r₀ r₁ r₂ : α}
    (h : [r₀, r₁, r₂].Nodup) : ({r₀, r₁, r₂} : Finset α).card = 3 := by
  have h1 : ({r₀, r₁, r₂} : Finset α) = [r₀, r₁, r₂].toFinset := by ext x; simp
  rw [h1, List.toFinset_card_of_nodup h]; rfl

private lemma card_incidentEdgeRecords_of_table {w : RoleVertex}
    {g : Fin 3 → (ℤ × ℤ) × (Fin 6 × Fin 6)} {r₀ r₁ r₂ : EdgeRecord}
    (hw : ∀ a, incidentCellSides w a = g a) (hnd : [r₀, r₁, r₂].Nodup)
    (h01 : cellRecord (g 0).1.1 (g 0).1.2 (g 0).2.1 = r₀)
    (h02 : cellRecord (g 0).1.1 (g 0).1.2 (g 0).2.2 = r₁)
    (h11 : cellRecord (g 1).1.1 (g 1).1.2 (g 1).2.1 = r₀ ∨
      cellRecord (g 1).1.1 (g 1).1.2 (g 1).2.1 = r₁ ∨
      cellRecord (g 1).1.1 (g 1).1.2 (g 1).2.1 = r₂)
    (h12 : cellRecord (g 1).1.1 (g 1).1.2 (g 1).2.2 = r₀ ∨
      cellRecord (g 1).1.1 (g 1).1.2 (g 1).2.2 = r₁ ∨
      cellRecord (g 1).1.1 (g 1).1.2 (g 1).2.2 = r₂)
    (h21 : cellRecord (g 2).1.1 (g 2).1.2 (g 2).2.1 = r₀ ∨
      cellRecord (g 2).1.1 (g 2).1.2 (g 2).2.1 = r₁ ∨
      cellRecord (g 2).1.1 (g 2).1.2 (g 2).2.1 = r₂)
    (h22 : cellRecord (g 2).1.1 (g 2).1.2 (g 2).2.2 = r₀ ∨
      cellRecord (g 2).1.1 (g 2).1.2 (g 2).2.2 = r₁ ∨
      cellRecord (g 2).1.1 (g 2).1.2 (g 2).2.2 = r₂)
    (hr₂ : r₂ = cellRecord (g 1).1.1 (g 1).1.2 (g 1).2.1 ∨
      r₂ = cellRecord (g 1).1.1 (g 1).1.2 (g 1).2.2) :
    (incidentEdgeRecords w).card = 3 := by
  have heq : incidentEdgeRecords w = {r₀, r₁, r₂} := by
    ext e
    simp only [incidentEdgeRecords_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hw]
    constructor
    · rintro ⟨a, rfl | rfl⟩
      · fin_cases a
        · exact Or.inl h01
        · exact h11
        · exact h21
      · fin_cases a
        · exact Or.inr (Or.inl h02)
        · exact h12
        · exact h22
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl h01.symm⟩
      · exact ⟨0, Or.inr h02.symm⟩
      · rcases hr₂ with rfl | rfl
        · exact ⟨1, Or.inl rfl⟩
        · exact ⟨1, Or.inr rfl⟩
  rw [heq]; exact card_triple_finset hnd

/-- Every role-qualified vertex is incident to exactly three distinct full-lattice edge records. -/
@[simp] theorem card_incidentEdgeRecords (w : RoleVertex) : (incidentEdgeRecords w).card = 3 := by
  induction w using roleVertex_cases with
  | hp u v =>
    rcases Int.emod_two_eq_zero_or_one v with hv | hv
    · obtain ⟨h1, h2, h3, hnd⟩ := paired_records_point_even u v hv
      exact card_incidentEdgeRecords_of_table (incidentCellSides_point_even u v hv) hnd
        rfl rfl (Or.inr (Or.inr rfl)) (Or.inl h1.symm)
        (Or.inr (Or.inr h3.symm)) (Or.inr (Or.inl h2.symm)) (Or.inl rfl)
    · obtain ⟨h1, h2, h3, hnd⟩ := paired_records_point_odd u v hv
      exact card_incidentEdgeRecords_of_table (incidentCellSides_point_odd u v hv) hnd
        rfl rfl (Or.inr (Or.inr rfl)) (Or.inr (Or.inl h2.symm))
        (Or.inr (Or.inr h3.symm)) (Or.inl h1.symm) (Or.inl rfl)
  | ht u v =>
    rcases Int.emod_two_eq_zero_or_one v with hv | hv
    · obtain ⟨h1, h2, h3, hnd⟩ := paired_records_tail_even u v hv
      exact card_incidentEdgeRecords_of_table (incidentCellSides_tail_even u v hv) hnd
        rfl rfl (Or.inr (Or.inl h2.symm)) (Or.inr (Or.inr rfl))
        (Or.inr (Or.inr h3.symm)) (Or.inl h1.symm) (Or.inr rfl)
    · obtain ⟨h1, h2, h3, hnd⟩ := paired_records_tail_odd u v hv
      exact card_incidentEdgeRecords_of_table (incidentCellSides_tail_odd u v hv) hnd
        rfl rfl (Or.inr (Or.inr rfl)) (Or.inl h1.symm)
        (Or.inr (Or.inl h2.symm)) (Or.inr (Or.inr h3.symm)) (Or.inl rfl)

end VertexIncidence

end Papers.arxiv_2610_25451
