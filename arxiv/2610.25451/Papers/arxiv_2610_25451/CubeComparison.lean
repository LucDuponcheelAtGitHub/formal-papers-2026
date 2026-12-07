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

public import Papers.arxiv_2610_25451.BoundaryCycles

/-!
# Equivalence with Cube-Coordinate Half-Edge Hashing

Formalization of the flattened axial/cube coordinate bijection on staggered-row cells, sorted
three-cell cube corner identifiers, oriented cube half-edge records via the local adjacency table,
and the combinatorial isomorphism showing that A--B--C point/tail records and cube-triple records
yield identical boundary edge sets and closed-cycle decompositions for every finite cell set.

## Main declarations

- `staggeredToCubeTriple`, `staggeredToCube`, `cubeToStaggered`, `staggeredToCubeEquiv`:
  bijection from staggered-row cell labels $(x, y) \in \mathbb{Z}^2$ to the integer cube plane
  $\{ (q, r, s) \in \mathbb{Z}^3 \mid q + r + s = 0 \}$.
- `CubeTriple3`, `sort3`, `cubeVertexOfCells`, `cubeCorner`: canonical sorted triple of cube
  coordinates identifying a hexagonal corner.
- `cubePointAdj`, `cubeTailAdj`, `CubeHalfEdge`, `cubeHalfEdge`: oriented cube half-edge records
  $h_i(f) = (V_{i, p(i)}(f), V_{i, t(i)}(f))$.
- `roleVertexToCubeCorner`, `roleVertexToCubeCorner_injective`, `cubeHalfEdge_eq_roleVertex`:
  injective correspondence mapping role-qualified vertices to sorted cube-coordinate triples and
  intertwining `cellRecord` with `cubeHalfEdge`.
- `cubeHalfEdge_eq_iff`, `cubeRecordsFinset`, `cubeRecordMultiset`, `cubeBoundaryRecords`,
  `cubeBoundaryRecords_eq_image_boundaryRecords`, `cubeHalfEdge_mem_cubeBoundaryRecords_iff`,
  `cubeBoundaryGraph`, `cubeBoundaryGraph_map_iff`, `exists_cube_disjoint_cycle_decomposition`:
  exact equivalence of incidence graphs, independent pair-cancelled cube boundary edges, and
  closed-cycle decompositions for every finite cell set $R \subset \mathbb{Z}^2$.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section "Comparison
  with cube-coordinate half-edge hashing":
  - Flattened cube coordinates: `staggeredToCubeTriple`, `staggeredToCube`,
    `cubeToStaggered`, `staggeredToCubeEquiv`.
  - Sorted cube corner triples: `CubeTriple3`, `sort3`,
    `cubeVertexOfCells`, `cubeCorner`.
  - Oriented half-edge records and adjacency table:
    `cubePointAdj`, `cubeTailAdj`, `CubeHalfEdge`, `cubeHalfEdge`.
  - Proposition "Equivalence of exact incidence encodings":
    `roleVertexToCubeCorner`, `roleVertexToCubeCorner_injective`, `cubeHalfEdge_eq_roleVertex`,
    `cubeHalfEdge_eq_iff`, `cubeBoundaryRecords`, `cubeBoundaryGraph`,
    `cubeBoundaryGraph_map_iff`, `exists_cube_disjoint_cycle_decomposition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25451

section CubeCoordinatesMap

/-- Flattened cube coordinate triple $(q, r, s) \in \mathbb{Z}^3$ for staggered-row cell $(x, y)$,
defined by $q = x - \lfloor (y - (y \bmod 2)) / 2 \rfloor$, $r = y$, and $s = -q - r$. -/
def staggeredToCubeTriple (p : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let q := p.1 - (p.2 - p.2 % 2) / 2
  (q, p.2, -q - p.2)

theorem staggeredToCubeTriple_def (p : ℤ × ℤ) :
    staggeredToCubeTriple p =
      (p.1 - (p.2 - p.2 % 2) / 2, p.2, -(p.1 - (p.2 - p.2 % 2) / 2) - p.2) := by rfl

/-- Every flattened cube triple lies on the sum-zero cube plane $q + r + s = 0$. -/
theorem staggeredToCubeTriple_mem (p : ℤ × ℤ) :
    staggeredToCubeTriple p ∈ cubePlaneSubmodule := by
  rw [mem_cubePlaneSubmodule_iff, staggeredToCubeTriple_def]
  dsimp only
  omega

/-- Map from staggered-row cell coordinates $(x, y)$ into `cubePlaneSubmodule`. -/
def staggeredToCube (p : ℤ × ℤ) : cubePlaneSubmodule :=
  ⟨staggeredToCubeTriple p, staggeredToCubeTriple_mem p⟩

theorem staggeredToCube_def (p : ℤ × ℤ) :
    staggeredToCube p = ⟨staggeredToCubeTriple p, staggeredToCubeTriple_mem p⟩ := by rfl

/-- Inverse map from `cubePlaneSubmodule` back to staggered-row cell coordinates $(x, y)$. -/
def cubeToStaggered (q : cubePlaneSubmodule) : ℤ × ℤ :=
  (q.1.1 + (q.1.2.1 - q.1.2.1 % 2) / 2, q.1.2.1)

theorem cubeToStaggered_def (q : cubePlaneSubmodule) :
    cubeToStaggered q = (q.1.1 + (q.1.2.1 - q.1.2.1 % 2) / 2, q.1.2.1) := by rfl

@[simp] theorem cubeToStaggered_staggeredToCube (p : ℤ × ℤ) :
    cubeToStaggered (staggeredToCube p) = p := by
  rcases p with ⟨x, y⟩
  dsimp only [cubeToStaggered, staggeredToCube, staggeredToCubeTriple]
  exact Prod.ext (by omega) rfl

@[simp] theorem staggeredToCube_cubeToStaggered (q : cubePlaneSubmodule) :
    staggeredToCube (cubeToStaggered q) = q := by
  have hq := (mem_cubePlaneSubmodule_iff q.1).mp q.2
  ext <;> simp only [staggeredToCube_def, staggeredToCubeTriple_def, cubeToStaggered_def] <;> omega

/-- Bijection between staggered-row cell coordinates $\mathbb{Z}^2$ and the integer cube plane
$q + r + s = 0$. -/
def staggeredToCubeEquiv : (ℤ × ℤ) ≃ cubePlaneSubmodule where
  toFun := staggeredToCube
  invFun := cubeToStaggered
  left_inv := cubeToStaggered_staggeredToCube
  right_inv := staggeredToCube_cubeToStaggered

theorem staggeredToCubeTriple_injective : Function.Injective staggeredToCubeTriple := by
  intro p₁ p₂ h
  exact staggeredToCubeEquiv.injective (Subtype.ext h)

@[simp] theorem staggeredToCubeTriple_inj {p₁ p₂ : ℤ × ℤ} :
    staggeredToCubeTriple p₁ = staggeredToCubeTriple p₂ ↔ p₁ = p₂ :=
  staggeredToCubeTriple_injective.eq_iff

/-- Relation between flattened cube coordinates and Eisenstein triangular coordinates:
`staggeredToTri (x, y) = (q + r, r)`. -/
theorem staggeredToTri_eq_cube_add (p : ℤ × ℤ) :
    staggeredToTri p =
      ((staggeredToCubeTriple p).1 + (staggeredToCubeTriple p).2.1,
        (staggeredToCubeTriple p).2.1) := by
  rcases p with ⟨x, y⟩
  simp only [staggeredToTri_def, staggeredToCubeTriple_def]
  exact Prod.ext (by omega) rfl

end CubeCoordinatesMap

section SortedCubeTriples

/-- A sorted triple of integer cube coordinates $(Q_1, Q_2, Q_3)$ identifying a hexagonal corner
by its three incident cell centers. -/
abbrev CubeTriple3 : Type := (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)

/-- Lexicographic comparison on integer cube-coordinate triples. -/
def cubeLexLe (u v : ℤ × ℤ × ℤ) : Bool :=
  decide (u.1 < v.1 ∨ (u.1 = v.1 ∧ (u.2.1 < v.2.1 ∨ (u.2.1 = v.2.1 ∧ u.2.2 ≤ v.2.2))))

/-- Two-element comparator network sorting a pair of cube-coordinate triples lexicographically. -/
def sort2 (a b : ℤ × ℤ × ℤ) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  if cubeLexLe a b then (a, b) else (b, a)

/-- Canonical sorting network on three cube-coordinate triples. -/
def sort3 (a b c : ℤ × ℤ × ℤ) : CubeTriple3 :=
  let p1 := sort2 a b
  let p2 := sort2 p1.2 c
  let p3 := sort2 p1.1 p2.1
  (p3.1, p3.2, p2.2)

private lemma cubeLexLe_refl (a : ℤ × ℤ × ℤ) : cubeLexLe a a = true := by
  simp [cubeLexLe]

private lemma cubeLexLe_trans {a b c : ℤ × ℤ × ℤ}
    (h1 : cubeLexLe a b = true) (h2 : cubeLexLe b c = true) :
    cubeLexLe a c = true := by
  simp only [cubeLexLe, decide_eq_true_eq] at h1 h2 ⊢
  omega

private lemma cubeLexLe_antisymm {a b : ℤ × ℤ × ℤ}
    (h1 : cubeLexLe a b = true) (h2 : cubeLexLe b a = true) :
    a = b := by
  simp only [cubeLexLe, decide_eq_true_eq] at h1 h2
  ext <;> omega

private lemma cubeLexLe_total (a b : ℤ × ℤ × ℤ) :
    cubeLexLe a b = true ∨ cubeLexLe b a = true := by
  simp only [cubeLexLe, decide_eq_true_eq]
  omega

private def isSorted3 (t : CubeTriple3) : Prop :=
  cubeLexLe t.1 t.2.1 = true ∧ cubeLexLe t.2.1 t.2.2 = true

private def tripleMultiset (t : CubeTriple3) : Multiset (ℤ × ℤ × ℤ) :=
  ({t.1, t.2.1, t.2.2} : Multiset (ℤ × ℤ × ℤ))

private lemma sort2_sorted (a b : ℤ × ℤ × ℤ) :
    cubeLexLe (sort2 a b).1 (sort2 a b).2 = true := by
  dsimp only [sort2]
  split_ifs with h
  · exact h
  · exact (cubeLexLe_total a b).resolve_left h

private lemma sort2_multiset (a b : ℤ × ℤ × ℤ) :
    ({(sort2 a b).1, (sort2 a b).2} : Multiset (ℤ × ℤ × ℤ)) = {a, b} := by
  dsimp only [sort2]
  split_ifs
  · rfl
  · exact Multiset.pair_comm b a

private lemma sort3_isSorted3 (a b c : ℤ × ℤ × ℤ) : isSorted3 (sort3 a b c) := by
  dsimp only [sort3, isSorted3]
  set p1 := sort2 a b
  set p2 := sort2 p1.2 c
  set p3 := sort2 p1.1 p2.1
  have h1 : cubeLexLe p1.1 p1.2 = true := sort2_sorted a b
  have h2 : cubeLexLe p2.1 p2.2 = true := sort2_sorted p1.2 c
  have h3 : cubeLexLe p3.1 p3.2 = true := sort2_sorted p1.1 p2.1
  refine ⟨h3, ?_⟩
  have hp1_le_p22 : cubeLexLe p1.1 p2.2 = true := by
    by_cases hc : cubeLexLe p1.2 c = true
    · simp only [p2, sort2, hc, ↓reduceIte]; exact cubeLexLe_trans h1 hc
    · simp only [p2, sort2, hc, Bool.false_eq_true, ↓reduceIte]; exact h1
  by_cases hp : cubeLexLe p1.1 p2.1 = true
  · simp only [p3, sort2, hp, ↓reduceIte]; exact h2
  · simp only [p3, sort2, hp, Bool.false_eq_true, ↓reduceIte]; exact hp1_le_p22

private lemma sort3_multiset (a b c : ℤ × ℤ × ℤ) :
    tripleMultiset (sort3 a b c) = {a, b, c} := by
  dsimp only [sort3, tripleMultiset]
  set p1 := sort2 a b
  set p2 := sort2 p1.2 c
  set p3 := sort2 p1.1 p2.1
  have hm3 : ({p3.1, p3.2} : Multiset _) = {p1.1, p2.1} := sort2_multiset p1.1 p2.1
  have hm2 : ({p2.1, p2.2} : Multiset _) = {p1.2, c} := sort2_multiset p1.2 c
  have hm1 : ({p1.1, p1.2} : Multiset _) = {a, b} := sort2_multiset a b
  calc ({p3.1, p3.2, p2.2} : Multiset _)
      = ({p3.1, p3.2} : Multiset _) + {p2.2} := by
          simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    _ = ({p1.1, p2.1} : Multiset _) + {p2.2} := by rw [hm3]
    _ = p1.1 ::ₘ ({p2.1, p2.2} : Multiset _) := by
          simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    _ = p1.1 ::ₘ ({p1.2, c} : Multiset _) := by rw [hm2]
    _ = ({p1.1, p1.2} : Multiset _) + {c} := by
          simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    _ = ({a, b} : Multiset _) + {c} := by rw [hm1]
    _ = {a, b, c} := by
          simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

private lemma eq_of_isSorted3_of_multiset_eq {t₁ t₂ : CubeTriple3}
    (hs₁ : isSorted3 t₁) (hs₂ : isSorted3 t₂) (hm : tripleMultiset t₁ = tripleMultiset t₂) :
    t₁ = t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  rcases hs₁ with ⟨hab₁, hbc₁⟩
  rcases hs₂ with ⟨hab₂, hbc₂⟩
  have hac₁ := cubeLexLe_trans hab₁ hbc₁
  have hac₂ := cubeLexLe_trans hab₂ hbc₂
  dsimp only [tripleMultiset] at hm
  have hmem12 : ∀ x ∈ ({a₁, b₁, c₁} : Multiset _), x ∈ ({a₂, b₂, c₂} : Multiset _) := fun x hx ↦
    hm ▸ hx
  have hmem21 : ∀ x ∈ ({a₂, b₂, c₂} : Multiset _), x ∈ ({a₁, b₁, c₁} : Multiset _) := fun x hx ↦
    hm.symm ▸ hx
  have ha_eq : a₁ = a₂ := by
    have ha1 : a₁ = a₂ ∨ a₁ = b₂ ∨ a₁ = c₂ := by
      simpa using hmem12 a₁ (by simp)
    have ha2 : a₂ = a₁ ∨ a₂ = b₁ ∨ a₂ = c₁ := by
      simpa using hmem21 a₂ (by simp)
    have hle1 : cubeLexLe a₂ a₁ = true := by
      rcases ha1 with rfl | rfl | rfl
      · exact cubeLexLe_refl _
      · exact hab₂
      · exact hac₂
    have hle2 : cubeLexLe a₁ a₂ = true := by
      rcases ha2 with rfl | rfl | rfl
      · exact cubeLexLe_refl _
      · exact hab₁
      · exact hac₁
    exact cubeLexLe_antisymm hle2 hle1
  subst ha_eq
  have hc_eq : c₁ = c₂ := by
    have hc1 : c₁ = a₁ ∨ c₁ = b₂ ∨ c₁ = c₂ := by
      simpa using hmem12 c₁ (by simp)
    have hc2 : c₂ = a₁ ∨ c₂ = b₁ ∨ c₂ = c₁ := by
      simpa using hmem21 c₂ (by simp)
    have hle1 : cubeLexLe c₁ c₂ = true := by
      rcases hc1 with rfl | rfl | rfl
      · exact hac₂
      · exact hbc₂
      · exact cubeLexLe_refl _
    have hle2 : cubeLexLe c₂ c₁ = true := by
      rcases hc2 with rfl | rfl | rfl
      · exact hac₁
      · exact hbc₁
      · exact cubeLexLe_refl _
    exact cubeLexLe_antisymm hle1 hle2
  subst hc_eq
  have h1 : a₁ ::ₘ ({b₁, c₁} : Multiset _) = a₁ ::ₘ ({b₂, c₁} : Multiset _) := by
    simpa [Multiset.insert_eq_cons] using hm
  have h2 : ({b₁, c₁} : Multiset _) = {b₂, c₁} := (Multiset.cons_inj_right a₁).mp h1
  have h3 : c₁ ::ₘ ({b₁} : Multiset _) = c₁ ::ₘ ({b₂} : Multiset _) := by
    simpa [Multiset.pair_comm] using h2
  have hb_eq : b₁ = b₂ := Multiset.singleton_inj.mp ((Multiset.cons_inj_right c₁).mp h3)
  subst hb_eq
  rfl

/-- `sort3 a b c = sort3 a' b' c'` if and only if the underlying three-element multisets
coincide. -/
theorem sort3_eq_iff (a b c a' b' c' : ℤ × ℤ × ℤ) :
    sort3 a b c = sort3 a' b' c' ↔
      ({a, b, c} : Multiset (ℤ × ℤ × ℤ)) = {a', b', c'} := by
  constructor
  · intro h
    rw [← sort3_multiset a b c, ← sort3_multiset a' b' c', h]
  · intro hm
    exact eq_of_isSorted3_of_multiset_eq (sort3_isSorted3 a b c) (sort3_isSorted3 a' b' c')
      (by rw [sort3_multiset, sort3_multiset, hm])

/-- Sorted cube-coordinate triple of three staggered-row cells. -/
def cubeVertexOfCells (c₀ c₁ c₂ : ℤ × ℤ) : CubeTriple3 :=
  sort3 (staggeredToCubeTriple c₀) (staggeredToCubeTriple c₁) (staggeredToCubeTriple c₂)

theorem cubeVertexOfCells_def (c₀ c₁ c₂ : ℤ × ℤ) :
    cubeVertexOfCells c₀ c₁ c₂ =
      sort3 (staggeredToCubeTriple c₀) (staggeredToCubeTriple c₁)
        (staggeredToCubeTriple c₂) := by rfl

/-- `cubeVertexOfCells` depends only on the multiset of the three input cells. -/
theorem cubeVertexOfCells_eq_iff (c₀ c₁ c₂ d₀ d₁ d₂ : ℤ × ℤ) :
    cubeVertexOfCells c₀ c₁ c₂ = cubeVertexOfCells d₀ d₁ d₂ ↔
      ({c₀, c₁, c₂} : Multiset (ℤ × ℤ)) = {d₀, d₁, d₂} := by
  rw [cubeVertexOfCells_def, cubeVertexOfCells_def, sort3_eq_iff]
  have hmap : ({staggeredToCubeTriple c₀, staggeredToCubeTriple c₁, staggeredToCubeTriple c₂} :
      Multiset _) = Multiset.map staggeredToCubeTriple {c₀, c₁, c₂} := by
    simp [Multiset.insert_eq_cons]
  have hmap' : ({staggeredToCubeTriple d₀, staggeredToCubeTriple d₁, staggeredToCubeTriple d₂} :
      Multiset _) = Multiset.map staggeredToCubeTriple {d₀, d₁, d₂} := by
    simp [Multiset.insert_eq_cons]
  rw [hmap, hmap']
  exact ⟨fun h ↦ Multiset.map_injective staggeredToCubeTriple_injective h, congrArg _⟩

/-- Corner identifier $V_{ij}(f) = \mathrm{sort}\{Q(f), Q(N_i(f)), Q(N_j(f))\}$ for cell $f$
and adjacent sides $i, j \in \mathrm{Fin}\,6$. -/
def cubeCorner (f : ℤ × ℤ) (i j : Fin 6) : CubeTriple3 :=
  cubeVertexOfCells f (f + neighborOffset f.2 i) (f + neighborOffset f.2 j)

theorem cubeCorner_def (f : ℤ × ℤ) (i j : Fin 6) :
    cubeCorner f i j =
      cubeVertexOfCells f (f + neighborOffset f.2 i) (f + neighborOffset f.2 j) := by rfl

end SortedCubeTriples

section CubeHalfEdgesAndIsomorphism

/-- Point-corner adjacent-side index $p(i)$ from table, in 0-based `Fin 6`:
$(p(1), \dots, p(6)) = (6, 3, 2, 5, 4, 1)$. -/
def cubePointAdj (i : Fin 6) : Fin 6 :=
  match i with
  | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 0

/-- Tail-corner adjacent-side index $t(i)$ from table, in 0-based `Fin 6`:
$(t(1), \dots, t(6)) = (2, 1, 4, 3, 6, 5)$. -/
def cubeTailAdj (i : Fin 6) : Fin 6 :=
  match i with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

/-- Oriented cube-triple half-edge record $h_i(f) = (V_{i, p(i)}(f), V_{i, t(i)}(f))$. -/
@[ext]
structure CubeHalfEdge where
  /-- Point-role sorted cube-coordinate corner triple. -/
  point : CubeTriple3
  /-- Tail-role sorted cube-coordinate corner triple. -/
  tail : CubeTriple3
  deriving DecidableEq, Repr

/-- The oriented cube half-edge record $h_i(x, y)$ for cell $(x, y)$ and side
$i \in \mathrm{Fin}\,6$. -/
def cubeHalfEdge (x y : ℤ) (i : Fin 6) : CubeHalfEdge :=
  ⟨cubeCorner (x, y) i (cubePointAdj i), cubeCorner (x, y) i (cubeTailAdj i)⟩

theorem cubeHalfEdge_def (x y : ℤ) (i : Fin 6) :
    cubeHalfEdge x y i =
      ⟨cubeCorner (x, y) i (cubePointAdj i), cubeCorner (x, y) i (cubeTailAdj i)⟩ := by rfl

/-- Map from a role-qualified vertex $w$ to the sorted cube-coordinate triple of its three
incident cells. -/
def roleVertexToCubeCorner (w : RoleVertex) : CubeTriple3 :=
  cubeVertexOfCells (incidentCellSides w 0).1 (incidentCellSides w 1).1 (incidentCellSides w 2).1

theorem roleVertexToCubeCorner_def (w : RoleVertex) :
    roleVertexToCubeCorner w =
      cubeVertexOfCells (incidentCellSides w 0).1 (incidentCellSides w 1).1
        (incidentCellSides w 2).1 := by rfl

private lemma multiset_triple_eq_of_perm3 {α : Type*} (a b c : α) :
    ({a, c, b} : Multiset α) = {a, b, c} ∧
    ({b, a, c} : Multiset α) = {a, b, c} ∧
    ({b, c, a} : Multiset α) = {a, b, c} ∧
    ({c, a, b} : Multiset α) = {a, b, c} ∧
    ({c, b, a} : Multiset α) = {a, b, c} := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext x
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    ring

private lemma multiset_snd_pair_eq_of_mem_point {v₁ v₂ : ℤ}
    (hy : ({v₁, v₁ + 1, v₁ + 1} : Multiset ℤ) = {v₂, v₂ + 1, v₂ + 1}) : v₁ = v₂ := by
  have hmem1 : v₁ ∈ ({v₂, v₂ + 1, v₂ + 1} : Multiset ℤ) := by rw [← hy]; simp
  have hmem2 : v₂ ∈ ({v₁, v₁ + 1, v₁ + 1} : Multiset ℤ) := by rw [hy]; simp
  simp at hmem1 hmem2
  omega

private lemma multiset_snd_pair_eq_of_mem_tail {v₁ v₂ : ℤ}
    (hy : ({v₁, v₁ - 1, v₁ - 1} : Multiset ℤ) = {v₂, v₂ - 1, v₂ - 1}) : v₁ = v₂ := by
  have hmem1 : v₁ ∈ ({v₂, v₂ - 1, v₂ - 1} : Multiset ℤ) := by rw [← hy]; simp
  have hmem2 : v₂ ∈ ({v₁, v₁ - 1, v₁ - 1} : Multiset ℤ) := by rw [hy]; simp
  simp at hmem1 hmem2
  omega

private lemma multiset_snd_point_ne_tail {v₁ v₂ : ℤ}
    (hy : ({v₁, v₁ + 1, v₁ + 1} : Multiset ℤ) = {v₂, v₂ - 1, v₂ - 1}) : False := by
  have hsum : ({v₁, v₁ + 1, v₁ + 1} : Multiset ℤ).sum =
      ({v₂, v₂ - 1, v₂ - 1} : Multiset ℤ).sum := congrArg Multiset.sum hy
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  omega

/-- Distinct role-qualified vertices map to distinct sorted cube-coordinate triples. -/
theorem roleVertexToCubeCorner_injective : Function.Injective roleVertexToCubeCorner := by
  intro w₁ w₂ h
  rw [roleVertexToCubeCorner_def, roleVertexToCubeCorner_def, cubeVertexOfCells_eq_iff] at h
  have hy : Multiset.map Prod.snd
      ({(incidentCellSides w₁ 0).1, (incidentCellSides w₁ 1).1,
        (incidentCellSides w₁ 2).1} : Multiset (ℤ × ℤ)) =
      Multiset.map Prod.snd
      ({(incidentCellSides w₂ 0).1, (incidentCellSides w₂ 1).1,
        (incidentCellSides w₂ 2).1} : Multiset (ℤ × ℤ)) := congrArg _ h
  rcases w₁ with ⟨_ | _, ⟨u₁, v₁⟩⟩ <;> rcases w₂ with ⟨_ | _, ⟨u₂, v₂⟩⟩
  · rw [← pointVertex_def (u₁, v₁), ← pointVertex_def (u₂, v₂)] at hy h ⊢
    rcases Int.emod_two_eq_zero_or_one v₁ with hv₁ | hv₁ <;>
      rcases Int.emod_two_eq_zero_or_one v₂ with hv₂ | hv₂
    all_goals
      simp only [incidentCellSides_point_even, incidentCellSides_point_odd, hv₁, hv₂,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hy h
      have hv_eq : v₁ = v₂ := multiset_snd_pair_eq_of_mem_point hy
      subst hv_eq
      have hmem : (u₁, v₁) ∈
          ({(u₂, v₁), (u₂, v₁ + 1), (u₂ - 1, v₁ + 1)} : Multiset (ℤ × ℤ)) ∨
          (u₁, v₁) ∈
          ({(u₂, v₁), (u₂, v₁ + 1), (u₂ + 1, v₁ + 1)} : Multiset (ℤ × ℤ)) := by
        first
        | exact Or.inl (by simp only [Multiset.insert_eq_cons]; rw [← h]; simp)
        | exact Or.inr (by simp only [Multiset.insert_eq_cons]; rw [← h]; simp)
      have hu_eq : u₁ = u₂ := by
        rcases hmem with hm | hm <;>
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
            Prod.mk.injEq] at hm <;>
          omega
      subst hu_eq
      rfl
  · exfalso
    rw [← pointVertex_def (u₁, v₁), ← tailVertex_def (u₂, v₂)] at hy
    rcases Int.emod_two_eq_zero_or_one v₁ with hv₁ | hv₁ <;>
      rcases Int.emod_two_eq_zero_or_one v₂ with hv₂ | hv₂ <;>
      · simp only [incidentCellSides_point_even, incidentCellSides_point_odd,
          incidentCellSides_tail_even, incidentCellSides_tail_odd, hv₁, hv₂,
          Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hy
        exact multiset_snd_point_ne_tail hy
  · exfalso
    rw [← tailVertex_def (u₁, v₁), ← pointVertex_def (u₂, v₂)] at hy
    rcases Int.emod_two_eq_zero_or_one v₁ with hv₁ | hv₁ <;>
      rcases Int.emod_two_eq_zero_or_one v₂ with hv₂ | hv₂ <;>
      · simp only [incidentCellSides_point_even, incidentCellSides_point_odd,
          incidentCellSides_tail_even, incidentCellSides_tail_odd, hv₁, hv₂,
          Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hy
        exact multiset_snd_point_ne_tail hy.symm
  · rw [← tailVertex_def (u₁, v₁), ← tailVertex_def (u₂, v₂)] at hy h ⊢
    rcases Int.emod_two_eq_zero_or_one v₁ with hv₁ | hv₁ <;>
      rcases Int.emod_two_eq_zero_or_one v₂ with hv₂ | hv₂
    all_goals
      simp only [incidentCellSides_tail_even, incidentCellSides_tail_odd, hv₁, hv₂,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hy h
      have hv_eq : v₁ = v₂ := multiset_snd_pair_eq_of_mem_tail hy
      subst hv_eq
      have hmem : (u₁, v₁) ∈
          ({(u₂, v₁), (u₂, v₁ - 1), (u₂ - 1, v₁ - 1)} : Multiset (ℤ × ℤ)) ∨
          (u₁, v₁) ∈
          ({(u₂, v₁), (u₂, v₁ - 1), (u₂ + 1, v₁ - 1)} : Multiset (ℤ × ℤ)) := by
        first
        | exact Or.inl (by simp only [Multiset.insert_eq_cons]; rw [← h]; simp)
        | exact Or.inr (by simp only [Multiset.insert_eq_cons]; rw [← h]; simp)
      have hu_eq : u₁ = u₂ := by
        rcases hmem with hm | hm <;>
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
            Prod.mk.injEq] at hm <;>
          omega
      subst hu_eq
      rfl

@[simp] theorem roleVertexToCubeCorner_inj {w₁ w₂ : RoleVertex} :
    roleVertexToCubeCorner w₁ = roleVertexToCubeCorner w₂ ↔ w₁ = w₂ :=
  roleVertexToCubeCorner_injective.eq_iff

/-- Exact correspondence between local A--B--C records `cellRecord x y i` and oriented cube
half-edge records `cubeHalfEdge x y i`. -/
theorem cubeHalfEdge_eq_roleVertex (x y : ℤ) (i : Fin 6) :
    cubeHalfEdge x y i =
      ⟨roleVertexToCubeCorner (pointVertex (cellRecord x y i).point),
        roleVertexToCubeCorner (tailVertex (cellRecord x y i).tail)⟩ := by
  rw [cubeHalfEdge_def, CubeHalfEdge.mk.injEq]
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · have hy_p : (y + 1) % 2 = 1 := by omega
    have hy_m : (y - 1) % 2 = 1 := by omega
    rw [cellRecord_even x y hy i]
    fin_cases i <;>
      simp only [cubeCorner_def, cubePointAdj, cubeTailAdj, neighborOffset_even _ hy,
        roleVertexToCubeCorner_def, incidentCellSides_point_even _ _ hy,
        incidentCellSides_point_odd _ _ hy_m, incidentCellSides_tail_even _ _ hy,
        incidentCellSides_tail_odd _ _ hy_p, cubeVertexOfCells_eq_iff, Prod.mk_add_mk,
        Int.add_zero] <;>
      refine ⟨?_, ?_⟩ <;>
      simp only [show x + -1 = x - 1 by omega, show y + -1 = y - 1 by omega,
        show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega,
        show y + 1 - 1 = y by omega] <;>
      first
      | exact (multiset_triple_eq_of_perm3 _ _ _).1
      | exact (multiset_triple_eq_of_perm3 _ _ _).2.1
      | exact (multiset_triple_eq_of_perm3 _ _ _).2.2.1
      | exact (multiset_triple_eq_of_perm3 _ _ _).2.2.2.1
      | exact (multiset_triple_eq_of_perm3 _ _ _).2.2.2.2
  · have hy_p : (y + 1) % 2 = 0 := by omega
    have hy_m : (y - 1) % 2 = 0 := by omega
    rw [cellRecord_odd x y hy i]
    fin_cases i <;>
      simp only [cubeCorner_def, cubePointAdj, cubeTailAdj, neighborOffset_odd _ hy,
        roleVertexToCubeCorner_def, incidentCellSides_point_odd _ _ hy,
        incidentCellSides_point_even _ _ hy_m, incidentCellSides_tail_odd _ _ hy,
        incidentCellSides_tail_even _ _ hy_p, cubeVertexOfCells_eq_iff, Prod.mk_add_mk,
        Int.add_zero] <;>
      refine ⟨?_, ?_⟩ <;>
      (try simp only [show x + -1 = x - 1 by omega, show y + -1 = y - 1 by omega,
        show x + 1 - 1 = x by omega, show y - 1 + 1 = y by omega,
        show y + 1 - 1 = y by omega]) <;>
      first
      | exact (multiset_triple_eq_of_perm3 _ _ _).1
      | exact (multiset_triple_eq_of_perm3 _ _ _).2.1
      | exact (multiset_triple_eq_of_perm3 _ _ _).2.2.1
      | exact (multiset_triple_eq_of_perm3 _ _ _).2.2.2.1
      | exact (multiset_triple_eq_of_perm3 _ _ _).2.2.2.2

/-- Two cells generate the same cube half-edge record iff they generate the same A--B--C edge
record. -/
theorem cubeHalfEdge_eq_iff (x₁ y₁ : ℤ) (i₁ : Fin 6) (x₂ y₂ : ℤ) (i₂ : Fin 6) :
    cubeHalfEdge x₁ y₁ i₁ = cubeHalfEdge x₂ y₂ i₂ ↔
      cellRecord x₁ y₁ i₁ = cellRecord x₂ y₂ i₂ := by
  rw [cubeHalfEdge_eq_roleVertex, cubeHalfEdge_eq_roleVertex, CubeHalfEdge.mk.injEq,
    roleVertexToCubeCorner_inj, roleVertexToCubeCorner_inj, pointVertex_inj, tailVertex_inj,
    EdgeRecord.ext_iff]

/-- Map translating an A--B--C `EdgeRecord` to its `CubeHalfEdge`. -/
def edgeRecordToCubeHalfEdge (e : EdgeRecord) : CubeHalfEdge :=
  ⟨roleVertexToCubeCorner (pointVertex e.point), roleVertexToCubeCorner (tailVertex e.tail)⟩

theorem edgeRecordToCubeHalfEdge_injective : Function.Injective edgeRecordToCubeHalfEdge := by
  intro e₁ e₂ h
  simp only [edgeRecordToCubeHalfEdge, CubeHalfEdge.mk.injEq, roleVertexToCubeCorner_inj,
    pointVertex_inj, tailVertex_inj] at h
  exact EdgeRecord.ext h.1 h.2

@[simp] theorem edgeRecordToCubeHalfEdge_cellRecord (x y : ℤ) (i : Fin 6) :
    edgeRecordToCubeHalfEdge (cellRecord x y i) = cubeHalfEdge x y i :=
  (cubeHalfEdge_eq_roleVertex x y i).symm

theorem cubeHalfEdge_injective_side (x y : ℤ) : Function.Injective (cubeHalfEdge x y) := by
  intro i₁ i₂ h
  rw [cubeHalfEdge_eq_iff] at h
  exact cellRecord_injective_side x y h

/-- The six oriented cube half-edge records generated by cell `(x, y)`. -/
def cubeRecordsFinset (x y : ℤ) : Finset CubeHalfEdge :=
  Finset.univ.image (cubeHalfEdge x y)

theorem cubeRecordsFinset_def (x y : ℤ) :
    cubeRecordsFinset x y = Finset.univ.image (cubeHalfEdge x y) := by rfl

@[simp] theorem mem_cubeRecordsFinset_iff (x y : ℤ) (h : CubeHalfEdge) :
    h ∈ cubeRecordsFinset x y ↔ ∃ i : Fin 6, cubeHalfEdge x y i = h := by
  rcases h with ⟨pt, tl⟩
  simp [cubeRecordsFinset_def]

@[simp] theorem cubeRecordsFinset_card (x y : ℤ) : (cubeRecordsFinset x y).card = 6 := by
  rw [cubeRecordsFinset_def, Finset.card_image_of_injective _ (cubeHalfEdge_injective_side x y),
    Finset.card_fin]

theorem cubeRecordsFinset_eq_image (x y : ℤ) :
    cubeRecordsFinset x y = (cellRecordsFinset x y).image edgeRecordToCubeHalfEdge := by
  ext h
  simp [mem_cubeRecordsFinset_iff, mem_cellRecordsFinset_iff]

/-- The multiset of $6|R|$ oriented cube half-edge records generated by a finite cell set
$R \subset \mathbb{Z}^2$. -/
def cubeRecordMultiset (R : Finset (ℤ × ℤ)) : Multiset CubeHalfEdge :=
  R.val.bind fun c ↦ (cubeRecordsFinset c.1 c.2).val

theorem cubeRecordMultiset_def (R : Finset (ℤ × ℤ)) :
    cubeRecordMultiset R = R.val.bind fun c ↦ (cubeRecordsFinset c.1 c.2).val := by rfl

@[simp] theorem card_cubeRecordMultiset (R : Finset (ℤ × ℤ)) :
    (cubeRecordMultiset R).card = 6 * R.card := by
  rw [cubeRecordMultiset_def, Multiset.card_bind]
  have hmap : Multiset.map (Multiset.card ∘ fun c : ℤ × ℤ ↦ (cubeRecordsFinset c.1 c.2).val)
      R.val = Multiset.replicate R.val.card 6 := by
    rw [← Multiset.map_const]
    refine Multiset.map_congr rfl fun c _ ↦ ?_
    change (cubeRecordsFinset c.1 c.2).card = 6
    exact cubeRecordsFinset_card c.1 c.2
  rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_comm, Finset.card_def]

theorem cubeRecordMultiset_eq_map (R : Finset (ℤ × ℤ)) :
    cubeRecordMultiset R = (cellRecordMultiset R).map edgeRecordToCubeHalfEdge := by
  rw [cubeRecordMultiset_def, cellRecordMultiset_def, Multiset.map_bind]
  refine Multiset.bind_congr fun c _ ↦ ?_
  have hinj : Set.InjOn edgeRecordToCubeHalfEdge (cellRecordsFinset c.1 c.2 : Set EdgeRecord) :=
    fun _ _ _ _ h ↦ edgeRecordToCubeHalfEdge_injective h
  rw [← Finset.image_val_of_injOn hinj, ← cubeRecordsFinset_eq_image]

/-- Surviving cube half-edge records $E_{\mathrm{cube}}(R)$ obtained by independent
odd-multiplicity pair cancellation on `cubeRecordMultiset R`. -/
def cubeBoundaryRecords (R : Finset (ℤ × ℤ)) : Finset CubeHalfEdge :=
  (R.biUnion fun c ↦ cubeRecordsFinset c.1 c.2).filter fun h ↦
    Multiset.count h (cubeRecordMultiset R) % 2 = 1

theorem cubeBoundaryRecords_def (R : Finset (ℤ × ℤ)) :
    cubeBoundaryRecords R =
      (R.biUnion fun c ↦ cubeRecordsFinset c.1 c.2).filter fun h ↦
        Multiset.count h (cubeRecordMultiset R) % 2 = 1 := by rfl

theorem count_cubeRecordMultiset_eq_card (R : Finset (ℤ × ℤ)) (h : CubeHalfEdge) :
    Multiset.count h (cubeRecordMultiset R) =
      (R.filter fun c ↦ h ∈ cubeRecordsFinset c.1 c.2).card := by
  rw [cubeRecordMultiset_def, Multiset.count_bind (a := h), Finset.card_filter,
    Finset.sum_eq_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun c _ ↦ ?_)
  split_ifs with hc
  · exact Multiset.count_eq_one_of_mem (Finset.nodup _) hc
  · exact Multiset.count_eq_zero_of_notMem hc

@[simp] theorem mem_cubeBoundaryRecords_iff_count_odd (R : Finset (ℤ × ℤ)) (h : CubeHalfEdge) :
    h ∈ cubeBoundaryRecords R ↔ Multiset.count h (cubeRecordMultiset R) % 2 = 1 := by
  rw [cubeBoundaryRecords_def, Finset.mem_filter, and_iff_right_iff_imp]
  intro hodd
  have hpos : 0 < Multiset.count h (cubeRecordMultiset R) := by omega
  rw [count_cubeRecordMultiset_eq_card, Finset.card_pos] at hpos
  obtain ⟨c, hc⟩ := hpos
  rw [Finset.mem_filter] at hc
  exact Finset.mem_biUnion.mpr ⟨c, hc.1, hc.2⟩

/-- Exact equivalence between independent cube-side pair cancellation and mapping
`boundaryRecords R` via `edgeRecordToCubeHalfEdge`. -/
theorem cubeBoundaryRecords_eq_image_boundaryRecords (R : Finset (ℤ × ℤ)) :
    cubeBoundaryRecords R = (boundaryRecords R).image edgeRecordToCubeHalfEdge := by
  ext h
  rw [mem_cubeBoundaryRecords_iff_count_odd, Finset.mem_image]
  constructor
  · intro hodd
    have hpos : 0 < Multiset.count h (cubeRecordMultiset R) := by omega
    rw [count_cubeRecordMultiset_eq_card, Finset.card_pos] at hpos
    obtain ⟨c, hc⟩ := hpos
    rw [Finset.mem_filter, mem_cubeRecordsFinset_iff] at hc
    obtain ⟨i, rfl⟩ := hc.2
    refine ⟨cellRecord c.1 c.2 i, ?_, edgeRecordToCubeHalfEdge_cellRecord c.1 c.2 i⟩
    rw [mem_boundaryRecords_iff_count_odd]
    have hcnt : Multiset.count (cubeHalfEdge c.1 c.2 i) (cubeRecordMultiset R) =
        Multiset.count (cellRecord c.1 c.2 i) (cellRecordMultiset R) := by
      rw [cubeRecordMultiset_eq_map, ← edgeRecordToCubeHalfEdge_cellRecord c.1 c.2 i]
      exact Multiset.count_map_eq_count' edgeRecordToCubeHalfEdge _
        edgeRecordToCubeHalfEdge_injective _
    rw [hcnt] at hodd
    exact hodd
  · rintro ⟨e, he, rfl⟩
    rw [cubeRecordMultiset_eq_map, Multiset.count_map_eq_count' edgeRecordToCubeHalfEdge _
      edgeRecordToCubeHalfEdge_injective _]
    exact (mem_boundaryRecords_iff_count_odd R e).mp he

/-- Independent cube-side cancellation theorem: `cubeHalfEdge x y i` survives iff exactly one of
`(x, y)` and `(x, y) + neighborOffset y i` belongs to `R`. -/
theorem cubeHalfEdge_mem_cubeBoundaryRecords_iff (R : Finset (ℤ × ℤ)) (x y : ℤ) (i : Fin 6) :
    cubeHalfEdge x y i ∈ cubeBoundaryRecords R ↔
      ((x, y) ∈ R ↔ (x, y) + neighborOffset y i ∉ R) := by
  rw [cubeBoundaryRecords_eq_image_boundaryRecords, ← edgeRecordToCubeHalfEdge_cellRecord x y i,
    Finset.mem_image]
  simp only [edgeRecordToCubeHalfEdge_injective.eq_iff, exists_eq_right,
    cellRecord_mem_boundaryRecords_iff]

/-- Surviving cube-corner boundary graph on `CubeTriple3`. -/
def cubeBoundaryGraph (R : Finset (ℤ × ℤ)) : SimpleGraph CubeTriple3 :=
  SimpleGraph.fromEdgeSet
    ((cubeBoundaryRecords R : Set CubeHalfEdge).image fun h ↦ s(h.point, h.tail))

theorem cubeBoundaryGraph_def (R : Finset (ℤ × ℤ)) :
    cubeBoundaryGraph R = SimpleGraph.fromEdgeSet
      ((cubeBoundaryRecords R : Set CubeHalfEdge).image fun h ↦ s(h.point, h.tail)) := by rfl

/-- **Equivalence of exact incidence encodings**: for every finite cell
set $R \subset \mathbb{Z}^2$, `roleVertexToCubeCorner` induces a graph isomorphism between the
A--B--C boundary graph `boundaryGraph R` and the cube-triple boundary graph `cubeBoundaryGraph R`
(restricted to realized role-qualified vertices), preserving closed-cycle decompositions. -/
theorem cubeBoundaryGraph_map_iff (R : Finset (ℤ × ℤ)) (u v : RoleVertex) :
    (cubeBoundaryGraph R).Adj (roleVertexToCubeCorner u) (roleVertexToCubeCorner v) ↔
      (boundaryGraph R).Adj u v := by
  rw [cubeBoundaryGraph_def, cubeBoundaryRecords_eq_image_boundaryRecords,
    SimpleGraph.fromEdgeSet_adj, boundaryGraph_adj_iff]
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨⟨_, ⟨e, heR, rfl⟩, hse⟩, hne⟩
    refine ⟨e, heR, ?_⟩
    dsimp only [edgeRecordToCubeHalfEdge] at hse
    rw [edgeRecordSym2_def, Sym2.eq_iff]
    rw [Sym2.eq_iff] at hse
    rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨roleVertexToCubeCorner_injective h1.symm,
        roleVertexToCubeCorner_injective h2.symm⟩
    · exact Or.inr ⟨roleVertexToCubeCorner_injective h2.symm,
        roleVertexToCubeCorner_injective h1.symm⟩
  · rintro ⟨e, heR, hse⟩
    refine ⟨⟨edgeRecordToCubeHalfEdge e, ⟨e, heR, rfl⟩, ?_⟩, ?_⟩
    · rw [edgeRecordSym2_def, Sym2.eq_iff] at hse
      dsimp only [edgeRecordToCubeHalfEdge]
      rw [Sym2.eq_iff]
      rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · intro heq
      have huv := roleVertexToCubeCorner_injective heq
      subst huv
      exact not_isDiag_edgeRecordSym2 e (hse ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- For every finite cell set $R \subset \mathbb{Z}^2$, mapping each cycle in
`boundaryCycleDecomposition R` via `roleVertexToCubeCorner` produces a decomposition of
`cubeBoundaryGraph R` into pairwise vertex-disjoint simple cycles partitioning all surviving
cube boundary edges. -/
theorem exists_cube_disjoint_cycle_decomposition (R : Finset (ℤ × ℤ)) :
    ∃ Cs : List (Σ q : CubeTriple3, (cubeBoundaryGraph R).Walk q q),
      (∀ c ∈ Cs, c.2.IsCycle) ∧
      Cs.Pairwise (Function.onFun Disjoint fun c ↦ c.2.support.toFinset) ∧
      Cs.Pairwise (Function.onFun Disjoint fun c ↦ c.2.edgeSet) ∧
      ∀ s ∈ (cubeBoundaryGraph R).edgeSet, ∃! c ∈ Cs, s ∈ c.2.edgeSet := by
  let emb : boundaryGraph R ↪g cubeBoundaryGraph R :=
    { toEmbedding := ⟨roleVertexToCubeCorner, roleVertexToCubeCorner_injective⟩
      map_rel_iff' := fun {u v} ↦ cubeBoundaryGraph_map_iff R u v }
  refine ⟨(boundaryCycleDecomposition R).map
      (fun c ↦ ⟨emb c.1, c.2.map emb.toHom⟩), ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩
    exact (boundaryCycleDecomposition_isCycle R c₀ hc₀).map emb.injective
  · rw [List.pairwise_map]
    refine (boundaryCycleDecomposition_pairwise_disjoint_support R).imp fun hdisj ↦ ?_
    dsimp only [Function.onFun] at hdisj ⊢
    rw [Finset.disjoint_left] at hdisj ⊢
    intro q hq₁ hq₂
    rw [List.mem_toFinset, SimpleGraph.Walk.support_map, List.mem_map] at hq₁ hq₂
    rcases hq₁ with ⟨w₁, hw₁, rfl⟩
    rcases hq₂ with ⟨w₂, hw₂, heq⟩
    have hw12 : w₁ = w₂ := (emb.injective heq).symm
    subst hw12
    exact hdisj (List.mem_toFinset.mpr hw₁) (List.mem_toFinset.mpr hw₂)
  · rw [List.pairwise_map]
    refine (boundaryCycleDecomposition_pairwise_disjoint_edges R).imp fun hdisj ↦ ?_
    dsimp only [Function.onFun] at hdisj ⊢
    rw [Set.disjoint_left] at hdisj ⊢
    intro s hs₁ hs₂
    rw [SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_map, List.mem_map] at hs₁ hs₂
    rcases hs₁ with ⟨e₁, he₁, rfl⟩
    rcases hs₂ with ⟨e₂, he₂, heq⟩
    have he12 : e₁ = e₂ := (Sym2.map.injective emb.injective heq).symm
    subst he12
    exact hdisj (SimpleGraph.Walk.mem_edgeSet.mpr he₁) (SimpleGraph.Walk.mem_edgeSet.mpr he₂)
  · intro s hs
    rw [cubeBoundaryGraph_def, cubeBoundaryRecords_eq_image_boundaryRecords,
      SimpleGraph.edgeSet_fromEdgeSet] at hs
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_sdiff] at hs
    rcases hs.1 with ⟨h, ⟨e, heR, rfl⟩, rfl⟩
    have hs_abc : edgeRecordSym2 e ∈ (boundaryGraph R).edgeSet := by
      rw [boundaryGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨⟨e, heR, rfl⟩, not_isDiag_edgeRecordSym2 e⟩
    obtain ⟨c₀, ⟨hc₀_mem, hc₀_edge⟩, hc₀_uniq⟩ := existsUnique_cycle_mem_edgeSet R hs_abc
    have hmap_e : Sym2.map emb.toHom (edgeRecordSym2 e) =
        s((edgeRecordToCubeHalfEdge e).point, (edgeRecordToCubeHalfEdge e).tail) := rfl
    refine ⟨⟨emb c₀.1, c₀.2.map emb.toHom⟩, ⟨List.mem_map.mpr ⟨c₀, hc₀_mem, rfl⟩, ?_⟩, ?_⟩
    · rw [← hmap_e, SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_map]
      exact List.mem_map.mpr ⟨edgeRecordSym2 e, SimpleGraph.Walk.mem_edgeSet.mp hc₀_edge, rfl⟩
    · rintro c ⟨hc_mem, hs_c⟩
      rw [List.mem_map] at hc_mem
      rcases hc_mem with ⟨c₁, hc₁_mem, rfl⟩
      rw [← hmap_e, SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_map,
        List.mem_map] at hs_c
      rcases hs_c with ⟨e₁, he₁_c, heq₁⟩
      have he₁_eq : e₁ = edgeRecordSym2 e := Sym2.map.injective emb.injective (by simpa using heq₁)
      subst he₁_eq
      have hc₁_eq : c₁ = c₀ := hc₀_uniq c₁ ⟨hc₁_mem, SimpleGraph.Walk.mem_edgeSet.mpr he₁_c⟩
      subst hc₁_eq
      rfl

end CubeHalfEdgesAndIsomorphism

end Papers.arxiv_2610_25451
