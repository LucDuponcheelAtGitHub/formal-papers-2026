module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance

/-!
# Linear Networks in $\mathbb{R}^2$, Modified Laplacians, and Resistance Metric Geometry

Foundational geometric, graph-theoretic, and matrix-analytic setup for spatial random fields and
the resistance metric on finite connected linear networks in $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`):

1. Harmonic maximum/minimum principles and the triangle inequality for
   `ElectricalNetwork.ResistorNetwork.effectiveResistance`.
2. `LinearNetwork`, `LinearNetwork.carrier`, `LinearNetwork.Point`, and
   `LinearNetwork.isPathConnected_carrier`.
3. Lexicographic orientation (`LinearNetwork.edgeSrc`, `LinearNetwork.edgeTgt`,
   `LinearNetwork.edgeLen`), `LinearNetwork.edgeMap`, `LinearNetwork.segParam`,
   `LinearNetwork.segArc`, open-segment uniqueness, and `LinearNetwork.interpWeight`.
4. `LinearNetwork.conductance`, `LinearNetwork.resistorNetwork`, `LinearNetwork.modifiedLaplacian`,
   strict positive definiteness (`LinearNetwork.posDef_modifiedLaplacian`,
   `LinearNetwork.posDef_modifiedLaplacianInv`), and $v^*$-invariance
   (`LinearNetwork.dotProduct_modifiedLaplacianInv_mulVec_of_sum_eq_zero`).

## Source correspondence

Sections 1 and 2 of Alfredo Alegría,
*Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2602_15328

/-! ### 1. Harmonic Maximum Principle and Triangle Inequality on Connected Resistor Networks -/

section ResistorNetworkTriangle

open ElectricalNetwork ElectricalNetwork.ResistorNetwork

variable {V : Type*} [Fintype V]

/-- **Harmonic maximum principle.** A unit `s`-to-`t` potential on a connected finite resistor
network satisfies `φ x ≤ φ s` for all `x`. -/
theorem isUnitPotential_apply_le_left {N : ResistorNetwork V} (hconn : N.Connected)
    {s t : V} {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) (x : V) : φ x ≤ φ s := by
  by_contra hlt; push Not at hlt
  have hne : (Finset.univ : Finset V).Nonempty := ⟨s, Finset.mem_univ s⟩
  let M : ℝ := Finset.univ.sup' hne φ
  have hsM : φ s < M := lt_of_lt_of_le hlt (Finset.le_sup' φ (Finset.mem_univ x))
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' hne φ
  have hmax : ∀ y : V, φ y ≤ M := fun y ↦ Finset.le_sup' φ (Finset.mem_univ y)
  have hstep : ∀ ⦃u v : V⦄, N.supportGraph.Adj u v → φ u = M → φ v = M := fun {u v} huv huM ↦ by
    have hus : u ≠ s := fun h ↦ by subst h; linarith
    have hnet_nonpos : N.netCurrent φ u ≤ 0 := by
      rw [hφ u, unitDemand_def]; classical
      have hs0 : (@ite ℝ (u = s) (Classical.propDecidable _) 1 0) = 0 := by simp [hus]
      rw [hs0]; split_ifs <;> norm_num
    have htnn : ∀ w : V, 0 ≤ N.conductance u w * (φ u - φ w) := fun w ↦
      mul_nonneg (N.conductance_nonneg u w) (sub_nonneg.mpr (huM ▸ hmax w))
    have hsum0 : ∑ w : V, N.conductance u w * (φ u - φ w) = 0 := le_antisymm
      (by simpa [netCurrent_apply] using hnet_nonpos) (Finset.sum_nonneg fun w _ ↦ htnn w)
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ htnn w).mp hsum0 v (Finset.mem_univ v)
    linarith [(mul_eq_zero.mp hv0).resolve_left ((N.supportGraph_adj u v).mp huv).ne']
  have hwalk : ∀ {u w : V}, N.supportGraph.Walk u w → φ u = M → φ w = M := by
    intro u w p huM; induction p with
    | nil => exact huM
    | cons hadj _ ih => exact ih (hstep hadj huM)
  obtain ⟨p⟩ := hconn.preconnected x₀ s; linarith [hwalk p hx₀.symm]

/-- **Harmonic minimum principle.** A unit `s`-to-`t` potential on a connected finite resistor
network satisfies `φ t ≤ φ x` for all `x`. -/
theorem isUnitPotential_right_le_apply {N : ResistorNetwork V} (hconn : N.Connected)
    {s t : V} {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) (x : V) : φ t ≤ φ x := by
  have hneg : N.IsUnitPotential t s (fun y ↦ -φ y) := fun y ↦ by
    have hny : N.netCurrent (fun z ↦ -φ z) y = -N.netCurrent φ y := by
      simp only [netCurrent_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hny, hφ y, unitDemand_def, unitDemand_def]; ring
  linarith [isUnitPotential_apply_le_left hconn hneg x]

/-- **Triangle inequality for effective resistance** on connected finite resistor networks. -/
theorem resistorNetwork_effectiveResistance_triangle (N : ResistorNetwork V) (hconn : N.Connected)
    (a b c : V) :
    N.effectiveResistance a c ≤ N.effectiveResistance a b + N.effectiveResistance b c := by
  obtain ⟨φab, hφab⟩ := (N.exists_isUnitPotential_iff_reachable a b).mpr (hconn.preconnected a b)
  obtain ⟨φbc, hφbc⟩ := (N.exists_isUnitPotential_iff_reachable b c).mpr (hconn.preconnected b c)
  have hsum : N.IsUnitPotential a c (φab + φbc) := fun x ↦ by
    have hlin := congrFun (N.laplacianLin.map_add φab φbc) x
    simp only [laplacianLin_apply, Pi.add_apply] at hlin
    rw [hlin, hφab x, hφbc x, unitDemand_def, unitDemand_def, unitDemand_def]; ring
  rw [N.effectiveResistance_eq_of_isUnitPotential hsum,
    N.effectiveResistance_eq_of_isUnitPotential hφab,
    N.effectiveResistance_eq_of_isUnitPotential hφbc]
  have h1 := isUnitPotential_right_le_apply hconn hφab c
  have h2 := isUnitPotential_apply_le_left hconn hφbc a
  dsimp only [Pi.add_apply]; linarith

end ResistorNetworkTriangle

/-! ### 2. `LinearNetwork` Carrier, Path-Connectedness, and Lexicographic Edge Orientation -/

/-- A finite connected linear network embedded in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
structure LinearNetwork where
  /-- Finite set of vertex locations in `ℝ²`. -/
  vertices : Finset (EuclideanSpace ℝ (Fin 2))
  /-- Underlying simple graph on `vertices`. -/
  graph : SimpleGraph vertices
  /-- The linear network graph is connected. -/
  connected : graph.Connected
  /-- Closed segments of distinct edges intersect only at shared endpoints. -/
  segments_disjoint : ∀ ⦃u₁ v₁ u₂ v₂ : vertices⦄,
    graph.Adj u₁ v₁ → graph.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      segment ℝ u₁.1 v₁.1 ∩ segment ℝ u₂.1 v₂.1 ⊆
        ({u₁.1, v₁.1} ∩ {u₂.1, v₂.1} : Set (EuclideanSpace ℝ (Fin 2)))

namespace LinearNetwork

/-- Classical decidable equality on `L.vertices`. -/
noncomputable scoped instance instDecidableEqVertices (L : LinearNetwork) :
    DecidableEq L.vertices := Classical.decEq _

/-- Classical finiteness of `L.graph.edgeSet`. -/
noncomputable scoped instance instFintypeEdgeSet (L : LinearNetwork) :
    Fintype L.graph.edgeSet := by
  classical
  exact Fintype.ofFinite _

/-- Underlying point set `L.carrier ⊆ ℝ²` (union of vertices and closed edge segments). -/
noncomputable def carrier (L : LinearNetwork) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (L.vertices : Set (EuclideanSpace ℝ (Fin 2))) ∪ ⋃ e ∈ L.graph.edgeFinset,
    Sym2.lift ⟨fun u v ↦ segment ℝ u.1 v.1, fun _ _ ↦ segment_symm ℝ _ _⟩ e

/-- Definitional expansion of `LinearNetwork.carrier`. -/
theorem carrier_def (L : LinearNetwork) :
    L.carrier = (L.vertices : Set (EuclideanSpace ℝ (Fin 2))) ∪ ⋃ e ∈ L.graph.edgeFinset,
      Sym2.lift ⟨fun u v ↦ segment ℝ u.1 v.1, fun _ _ ↦ segment_symm ℝ _ _⟩ e := rfl

/-- Subtype of spatial points `s ∈ L.carrier`. -/
abbrev Point (L : LinearNetwork) : Type := ↥L.carrier

/-- The vertex set of any linear network is nonempty. -/
theorem nonempty_vertices (L : LinearNetwork) : L.vertices.Nonempty :=
  let ⟨v⟩ := L.connected.nonempty; ⟨v.1, v.2⟩

/-- Every vertex belongs to `L.carrier`. -/
theorem vertex_mem_carrier (L : LinearNetwork) (v : L.vertices) : v.1 ∈ L.carrier :=
  Set.mem_union_left _ v.2

/-- Every linear network has at least one point. -/
theorem nonempty_point (L : LinearNetwork) : Nonempty L.Point :=
  let ⟨v⟩ := L.connected.nonempty; ⟨⟨v.1, L.vertex_mem_carrier v⟩⟩

/-- Every edge segment of `L` is contained in `L.carrier`. -/
theorem segment_subset_carrier (L : LinearNetwork) {u v : L.vertices} (huv : L.graph.Adj u v) :
    segment ℝ u.1 v.1 ⊆ L.carrier := fun _ hx ↦ Set.mem_union_right _ (Set.mem_biUnion
  (x := s(u, v)) (SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet L.graph).mpr huv)) hx)

/-- `L.carrier` is path-connected in `ℝ²`. -/
theorem isPathConnected_carrier (L : LinearNetwork) : IsPathConnected L.carrier := by
  obtain ⟨v₀⟩ := L.connected.nonempty
  have hwalk : ∀ {u w : L.vertices}, L.graph.Walk u w → JoinedIn L.carrier u.1 w.1 := by
    intro u w p; induction p with
    | nil => exact JoinedIn.refl (L.vertex_mem_carrier _)
    | @cons a b _ hab _ ih =>
      exact (((convex_segment a.1 b.1).isPathConnected ⟨a.1, left_mem_segment ℝ a.1 b.1⟩).joinedIn
        a.1 (left_mem_segment ℝ a.1 b.1) b.1 (right_mem_segment ℝ a.1 b.1)
        |>.mono (L.segment_subset_carrier hab)).trans ih
  refine ⟨v₀.1, L.vertex_mem_carrier v₀, fun y hy ↦ ?_⟩
  rw [carrier_def] at hy
  rcases hy with hy | hy
  · obtain ⟨p⟩ := L.connected.preconnected v₀ ⟨y, hy⟩; exact hwalk p
  · rw [Set.mem_iUnion₂] at hy; obtain ⟨e, he, hye⟩ := hy
    induction e using Sym2.ind with | _ a b =>
      have hab : L.graph.Adj a b :=
        (SimpleGraph.mem_edgeSet L.graph).mp (SimpleGraph.mem_edgeFinset.mp he)
      obtain ⟨p⟩ := L.connected.preconnected v₀ a
      exact (hwalk p).trans (((convex_segment a.1 b.1).isPathConnected
        ⟨a.1, left_mem_segment ℝ a.1 b.1⟩).joinedIn a.1 (left_mem_segment ℝ a.1 b.1) y
        (by simpa using hye) |>.mono (L.segment_subset_carrier hab))

/-- Strict lexicographic order on `EuclideanSpace ℝ (Fin 2)` used for edge orientation. -/
def lexLT (x y : EuclideanSpace ℝ (Fin 2)) : Prop := x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 < y 1)

/-- Defining equivalence for `LinearNetwork.lexLT`. -/
theorem lexLT_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    lexLT x y ↔ x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 < y 1) := Iff.rfl

/-- Asymmetry of `LinearNetwork.lexLT`. -/
theorem lexLT_asymm {x y : EuclideanSpace ℝ (Fin 2)} (h : lexLT x y) : ¬ lexLT y x := by
  rw [lexLT_iff] at h ⊢
  rintro (h0 | ⟨h0, h1⟩) <;> rcases h with h0' | ⟨h0', h1'⟩ <;> linarith

/-- Trichotomy of `LinearNetwork.lexLT` for distinct planar points. -/
theorem lexLT_or_of_ne {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    lexLT x y ∨ lexLT y x := by
  rw [lexLT_iff, lexLT_iff]
  rcases lt_trichotomy (x 0) (y 0) with h0 | h0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases lt_trichotomy (x 1) (y 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h0, h1⟩)
    · exfalso; apply hxy; ext i; fin_cases i <;> assumption
    · exact Or.inr (Or.inr ⟨h0.symm, h1⟩)
  · exact Or.inr (Or.inl h0)

/-- Symmetry helper for `ite`-based lexicographic endpoint selection. -/
theorem lexLT_ite_symm {α : Type*} (x y : EuclideanSpace ℝ (Fin 2)) (a b : α)
    (hxy : x = y → a = b) :
    @ite α (lexLT x y) (Classical.propDecidable _) a b =
      @ite α (lexLT y x) (Classical.propDecidable _) b a := by
  classical
  by_cases h : x = y
  · subst h; rw [hxy rfl]
  · rcases lexLT_or_of_ne h with hlt | hlt <;> simp [hlt, lexLT_asymm hlt]

/-- Canonical source vertex of an edge `e : L.graph.edgeFinset` (lexicographically smaller). -/
noncomputable def edgeSrc (L : LinearNetwork) (e : L.graph.edgeFinset) : L.vertices :=
  Sym2.lift ⟨fun u v ↦ @ite L.vertices (lexLT u.1 v.1) (Classical.propDecidable _) u v,
    fun u v ↦ lexLT_ite_symm u.1 v.1 u v (fun h ↦ Subtype.ext h)⟩ e.1

/-- Definitional expansion of `LinearNetwork.edgeSrc`. -/
theorem edgeSrc_def (L : LinearNetwork) (e : L.graph.edgeFinset) : L.edgeSrc e = Sym2.lift
    ⟨fun u v ↦ @ite L.vertices (lexLT u.1 v.1) (Classical.propDecidable _) u v,
      fun u v ↦ lexLT_ite_symm u.1 v.1 u v (fun h ↦ Subtype.ext h)⟩ e.1 := rfl

/-- Canonical target vertex of an edge `e : L.graph.edgeFinset` (lexicographically larger). -/
noncomputable def edgeTgt (L : LinearNetwork) (e : L.graph.edgeFinset) : L.vertices :=
  Sym2.lift ⟨fun u v ↦ @ite L.vertices (lexLT u.1 v.1) (Classical.propDecidable _) v u,
    fun u v ↦ lexLT_ite_symm u.1 v.1 v u (fun h ↦ (Subtype.ext h).symm)⟩ e.1

/-- Definitional expansion of `LinearNetwork.edgeTgt`. -/
theorem edgeTgt_def (L : LinearNetwork) (e : L.graph.edgeFinset) : L.edgeTgt e = Sym2.lift
    ⟨fun u v ↦ @ite L.vertices (lexLT u.1 v.1) (Classical.propDecidable _) v u,
      fun u v ↦ lexLT_ite_symm u.1 v.1 v u (fun h ↦ (Subtype.ext h).symm)⟩ e.1 := rfl

@[simp, grind =] theorem sym2_edgeSrc_edgeTgt (L : LinearNetwork) (e : L.graph.edgeFinset) :
    s(L.edgeSrc e, L.edgeTgt e) = e.1 := by
  classical
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ u v => simp only [edgeSrc_def, edgeTgt_def, Sym2.lift_mk]; split_ifs <;> simp [Sym2.eq_swap]

/-- The source and target of any edge `e` are adjacent in `L.graph`. -/
theorem edge_adj (L : LinearNetwork) (e : L.graph.edgeFinset) :
    L.graph.Adj (L.edgeSrc e) (L.edgeTgt e) := (SimpleGraph.mem_edgeSet L.graph).mp
  (by rw [L.sym2_edgeSrc_edgeTgt e]; exact SimpleGraph.mem_edgeFinset.mp e.2)

/-- The source and target of any edge `e` are distinct. -/
theorem edgeSrc_ne_edgeTgt (L : LinearNetwork) (e : L.graph.edgeFinset) :
    L.edgeSrc e ≠ L.edgeTgt e := L.graph.ne_of_adj (L.edge_adj e)

/-- The canonical source vertex strictly precedes the target vertex lexicographically. -/
theorem edgeSrc_lexLT_edgeTgt (L : LinearNetwork) (e : L.graph.edgeFinset) :
    lexLT (L.edgeSrc e).1 (L.edgeTgt e).1 := by
  classical
  rcases e with ⟨e, he⟩; have hnd : ¬ e.IsDiag := L.graph.not_isDiag_of_mem_edgeFinset he
  induction e using Sym2.ind with | _ u v =>
    have hne : u.1 ≠ v.1 := fun h ↦ (by simpa using hnd : u ≠ v) (Subtype.ext h)
    simp only [edgeSrc_def, edgeTgt_def, Sym2.lift_mk]
    rcases lexLT_or_of_ne hne with h | h <;> simp [h, lexLT_asymm h]

/-- Euclidean length `|ℓ_e| = dist (L.edgeSrc e).1 (L.edgeTgt e).1` of edge `e`. -/
noncomputable def edgeLen (L : LinearNetwork) (e : L.graph.edgeFinset) : ℝ :=
  dist (L.edgeSrc e).1 (L.edgeTgt e).1

/-- Definitional expansion of `LinearNetwork.edgeLen`. -/
theorem edgeLen_def (L : LinearNetwork) (e : L.graph.edgeFinset) :
    L.edgeLen e = dist (L.edgeSrc e).1 (L.edgeTgt e).1 := rfl

/-- Every edge has strictly positive Euclidean length. -/
theorem edgeLen_pos (L : LinearNetwork) (e : L.graph.edgeFinset) : 0 < L.edgeLen e :=
  dist_pos.mpr fun h ↦ L.edgeSrc_ne_edgeTgt e (Subtype.ext h)

/-! ### 3. Point Partition and Barycentric Linear-Interpolation Weights -/

/-- Embed a vertex `v : L.vertices` as a point of `L.Point`. -/
def vertex (L : LinearNetwork) (v : L.vertices) : L.Point := ⟨v.1, L.vertex_mem_carrier v⟩

/-- Definitional expansion of `LinearNetwork.vertex`. -/
theorem vertex_def (L : LinearNetwork) (v : L.vertices) :
    L.vertex v = ⟨v.1, L.vertex_mem_carrier v⟩ := rfl

@[simp, grind =] theorem vertex_coe (L : LinearNetwork) (v : L.vertices) :
    (L.vertex v).1 = v.1 := rfl

/-- The vertex embedding `L.vertex` is injective. -/
theorem vertex_injective (L : LinearNetwork) : Function.Injective L.vertex :=
  fun _ _ huv ↦ Subtype.ext (congrArg (fun p : L.Point ↦ p.1) huv)

/-- Clamped arc-length parameterization along edge `e` onto `[0, L.edgeLen e]`. -/
noncomputable def edgeMap (L : LinearNetwork) (e : L.graph.edgeFinset) (t : ℝ) : L.Point :=
  ⟨AffineMap.lineMap (L.edgeSrc e).1 (L.edgeTgt e).1 (max 0 (min (t / L.edgeLen e) 1)),
    L.segment_subset_carrier (L.edge_adj e)
      (lineMap_mem_segment ℝ _ _ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)⟩

/-- Definitional expansion of `LinearNetwork.edgeMap`. -/
theorem edgeMap_def (L : LinearNetwork) (e : L.graph.edgeFinset) (t : ℝ) : L.edgeMap e t =
    ⟨AffineMap.lineMap (L.edgeSrc e).1 (L.edgeTgt e).1 (max 0 (min (t / L.edgeLen e) 1)),
      L.segment_subset_carrier (L.edge_adj e)
        (lineMap_mem_segment ℝ _ _ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)⟩ :=
  rfl

/-- Coordinate expression for `(L.edgeMap e t).1` when `t ∈ [0, L.edgeLen e]`. -/
theorem edgeMap_coe (L : LinearNetwork) (e : L.graph.edgeFinset) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (L.edgeLen e)) :
    (L.edgeMap e t).1 = AffineMap.lineMap (L.edgeSrc e).1 (L.edgeTgt e).1 (t / L.edgeLen e) := by
  have hpos := L.edgeLen_pos e
  simp [edgeMap_def, min_eq_left ((div_le_one hpos).mpr ht.2),
    max_eq_right (div_nonneg ht.1 hpos.le)]

@[simp, grind =] theorem edgeMap_zero (L : LinearNetwork) (e : L.graph.edgeFinset) :
    L.edgeMap e 0 = L.vertex (L.edgeSrc e) := by ext1; simp [edgeMap_def]

@[simp, grind =] theorem edgeMap_edgeLen (L : LinearNetwork) (e : L.graph.edgeFinset) :
    L.edgeMap e (L.edgeLen e) = L.vertex (L.edgeTgt e) := by
  ext1; simp [edgeMap_def, (L.edgeLen_pos e).ne']

/-- For every `t : ℝ`, `(L.edgeMap e t).1` lies in the closed segment of `e`. -/
theorem edgeMap_mem_segment (L : LinearNetwork) (e : L.graph.edgeFinset) (t : ℝ) :
    (L.edgeMap e t).1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1 :=
  lineMap_mem_segment ℝ _ _ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- For `t ∈ (0, L.edgeLen e)`, `(L.edgeMap e t).1` lies in the open segment of `e`. -/
theorem edgeMap_mem_openSegment (L : LinearNetwork) (e : L.graph.edgeFinset) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (L.edgeLen e)) :
    (L.edgeMap e t).1 ∈ openSegment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1 := by
  rw [edgeMap_coe L e (Set.Ioo_subset_Icc_self ht)]; have hpos := L.edgeLen_pos e
  exact lineMap_mem_openSegment ℝ _ _ ⟨div_pos ht.1 hpos, (div_lt_one hpos).mpr ht.2⟩

private lemma dist_left_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) {θ : ℝ} (hθ : 0 ≤ θ) : dist a (AffineMap.lineMap a b θ) = θ * dist a b := by
  rw [AffineMap.lineMap_apply_module, dist_eq_norm,
    show a - ((1 - θ) • a + θ • b) = θ • (a - b) by simp only [sub_smul, one_smul, smul_sub]; abel,
    norm_smul, Real.norm_of_nonneg hθ, ← dist_eq_norm]

/-- Distance from `L.edgeSrc e` along `L.edgeMap e t` for `t ∈ [0, L.edgeLen e]`. -/
theorem dist_edgeSrc_edgeMap (L : LinearNetwork) (e : L.graph.edgeFinset) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (L.edgeLen e)) : dist (L.edgeSrc e).1 (L.edgeMap e t).1 = t := by
  have hpos := L.edgeLen_pos e
  rw [edgeMap_coe L e ht, dist_left_lineMap _ _ (div_nonneg ht.1 hpos.le), ← edgeLen_def,
    div_mul_cancel₀ _ hpos.ne']

/-- `L.edgeMap e` is injective on `[0, L.edgeLen e]`. -/
theorem edgeMap_injOn (L : LinearNetwork) (e : L.graph.edgeFinset) :
    Set.InjOn (L.edgeMap e) (Set.Icc 0 (L.edgeLen e)) := fun _ ht₁ _ ht₂ heq ↦ by
  rw [← L.dist_edgeSrc_edgeMap e ht₁, ← L.dist_edgeSrc_edgeMap e ht₂, heq]

/-- Normalized segment parameter `θ ∈ [0, 1]` of `s : L.Point` along edge `e` (`0` off `e`). -/
noncomputable def segParam (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) : ℝ :=
  @ite ℝ (s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) (Classical.propDecidable _)
    (dist (L.edgeSrc e).1 s.1 / L.edgeLen e) 0

/-- Definitional expansion of `LinearNetwork.segParam`. -/
theorem segParam_def (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) :
    L.segParam e s = @ite ℝ (s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1)
      (Classical.propDecidable _) (dist (L.edgeSrc e).1 s.1 / L.edgeLen e) 0 := rfl

private theorem dist_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b x : E} (hx : x ∈ segment ℝ a b) : dist a x ≤ dist a b := by
  rw [segment_eq_image_lineMap] at hx; obtain ⟨θ, ⟨hθ₀, hθ₁⟩, rfl⟩ := hx
  rw [dist_left_lineMap _ _ hθ₀]; exact mul_le_of_le_one_left dist_nonneg hθ₁

private theorem lineMap_segParam_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b x : E} (hab : a ≠ b) (hx : x ∈ segment ℝ a b) :
    AffineMap.lineMap a b (dist a x / dist a b) = x := by
  rw [segment_eq_image_lineMap] at hx; obtain ⟨θ, ⟨hθ₀, _⟩, rfl⟩ := hx
  rw [dist_left_lineMap _ _ hθ₀, mul_div_cancel_right₀ _ (dist_pos.mpr hab).ne']

/-- `L.segParam e s` always lies in `[0, 1]`. -/
theorem segParam_mem_Icc (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) :
    L.segParam e s ∈ Set.Icc 0 1 := by
  rw [segParam_def]; split_ifs with hs
  · exact ⟨div_nonneg dist_nonneg (L.edgeLen_pos e).le,
      (div_le_one (L.edgeLen_pos e)).mpr (dist_le_of_mem_segment hs)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Evaluation of `L.segParam e (L.edgeMap e t)` for `t ∈ [0, L.edgeLen e]`. -/
theorem segParam_edgeMap (L : LinearNetwork) (e : L.graph.edgeFinset) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (L.edgeLen e)) : L.segParam e (L.edgeMap e t) = t / L.edgeLen e := by
  rw [segParam_def, ite_eq_left (L.edgeMap_mem_segment e t), L.dist_edgeSrc_edgeMap e ht]

@[simp, grind =] theorem segParam_vertex_src (L : LinearNetwork) (e : L.graph.edgeFinset) :
    L.segParam e (L.vertex (L.edgeSrc e)) = 0 := by
  rw [← L.edgeMap_zero e, L.segParam_edgeMap e ⟨le_rfl, (L.edgeLen_pos e).le⟩, zero_div]

@[simp, grind =] theorem segParam_vertex_tgt (L : LinearNetwork) (e : L.graph.edgeFinset) :
    L.segParam e (L.vertex (L.edgeTgt e)) = 1 := by
  rw [← L.edgeMap_edgeLen e, L.segParam_edgeMap e ⟨(L.edgeLen_pos e).le, le_rfl⟩,
    div_self (L.edgeLen_pos e).ne']

/-- When `s` lies in the open segment of `e`, `L.segParam e s ∈ (0, 1)`. -/
theorem segParam_mem_Ioo_of_mem_openSegment (L : LinearNetwork) (e : L.graph.edgeFinset)
    {s : L.Point} (hs : s.1 ∈ openSegment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) :
    L.segParam e s ∈ Set.Ioo 0 1 := by
  have hseg := openSegment_subset_segment ℝ _ _ hs
  have hne : (L.edgeSrc e).1 ≠ (L.edgeTgt e).1 := fun h ↦ L.edgeSrc_ne_edgeTgt e (Subtype.ext h)
  have hne_s : (L.edgeSrc e).1 ≠ s.1 :=
    fun h ↦ hne ((left_mem_openSegment_iff (𝕜 := ℝ)).mp (h ▸ hs))
  have hne_t : (L.edgeTgt e).1 ≠ s.1 :=
    fun h ↦ hne ((right_mem_openSegment_iff (𝕜 := ℝ)).mp (h ▸ hs))
  rw [segParam_def, ite_eq_left hseg]
  refine ⟨div_pos (dist_pos.mpr hne_s) (L.edgeLen_pos e), (div_lt_one (L.edgeLen_pos e)).mpr ?_⟩
  refine lt_of_le_of_ne (dist_le_of_mem_segment hseg) fun heq ↦ ?_
  have hline := lineMap_segParam_eq hne hseg
  rw [← edgeLen_def, heq, div_self (L.edgeLen_pos e).ne', AffineMap.lineMap_apply_module] at hline
  simp only [sub_self, zero_smul, one_smul, zero_add] at hline; exact hne_t hline

/-- Arc-length parameter `s ↦ L.segArc e s ∈ [0, L.edgeLen e]` along edge `e` (`0` off `e`). -/
noncomputable def segArc (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) : ℝ :=
  L.edgeLen e * L.segParam e s

/-- Definitional expansion of `LinearNetwork.segArc`. -/
theorem segArc_def (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) :
    L.segArc e s = L.edgeLen e * L.segParam e s := rfl

/-- `L.segArc e s` always lies in `[0, L.edgeLen e]`. -/
theorem segArc_mem_Icc (L : LinearNetwork) (e : L.graph.edgeFinset) (s : L.Point) :
    L.segArc e s ∈ Set.Icc 0 (L.edgeLen e) := by
  have h := L.segParam_mem_Icc e s; have hpos := (L.edgeLen_pos e).le
  exact ⟨mul_nonneg hpos h.1, mul_le_of_le_one_right hpos h.2⟩

/-- Evaluation of `L.segArc e (L.edgeMap e t)` for `t ∈ [0, L.edgeLen e]`. -/
theorem segArc_edgeMap (L : LinearNetwork) (e : L.graph.edgeFinset) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (L.edgeLen e)) : L.segArc e (L.edgeMap e t) = t := by
  rw [segArc_def, L.segParam_edgeMap e ht, mul_div_cancel₀ _ (L.edgeLen_pos e).ne']

/-- Reconstruction of any point `s` on edge `e` via `L.edgeMap e (L.segArc e s) = s`. -/
theorem edgeMap_segArc (L : LinearNetwork) (e : L.graph.edgeFinset) {s : L.Point}
    (hs : s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) : L.edgeMap e (L.segArc e s) = s := by
  ext1; rw [L.edgeMap_coe e (L.segArc_mem_Icc e s), segArc_def,
    mul_div_cancel_left₀ _ (L.edgeLen_pos e).ne', segParam_def, ite_eq_left hs]
  exact lineMap_segParam_eq (fun h ↦ L.edgeSrc_ne_edgeTgt e (Subtype.ext h)) hs

/-- A point lying in the open segment of two edges forces the two edges to coincide. -/
theorem edge_unique_of_mem_openSegment (L : LinearNetwork) {s : L.Point}
    {e₁ e₂ : L.graph.edgeFinset}
    (h₁ : s.1 ∈ openSegment ℝ (L.edgeSrc e₁).1 (L.edgeTgt e₁).1)
    (h₂ : s.1 ∈ openSegment ℝ (L.edgeSrc e₂).1 (L.edgeTgt e₂).1) : e₁ = e₂ := by
  by_contra hne
  have hne_sym : s(L.edgeSrc e₁, L.edgeTgt e₁) ≠ s(L.edgeSrc e₂, L.edgeTgt e₂) := by
    rw [sym2_edgeSrc_edgeTgt, sym2_edgeSrc_edgeTgt]; exact fun h ↦ hne (Subtype.ext h)
  have hinter := L.segments_disjoint (L.edge_adj e₁) (L.edge_adj e₂) hne_sym
    ⟨openSegment_subset_segment ℝ _ _ h₁, openSegment_subset_segment ℝ _ _ h₂⟩
  have hne₁ : (L.edgeSrc e₁).1 ≠ (L.edgeTgt e₁).1 :=
    fun h ↦ L.edgeSrc_ne_edgeTgt e₁ (Subtype.ext h)
  rcases hinter.1 with hsrc | htgt
  · exact hne₁ ((left_mem_openSegment_iff (𝕜 := ℝ)).mp (hsrc ▸ h₁))
  · exact hne₁ ((right_mem_openSegment_iff (𝕜 := ℝ)).mp (htgt ▸ h₁))

/-- A point in the open segment of any edge cannot be a vertex of `L`. -/
theorem notMem_vertices_of_mem_openSegment (L : LinearNetwork) {s : L.Point}
    {e : L.graph.edgeFinset} (hs : s.1 ∈ openSegment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) :
    s.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hsv; let w : L.vertices := ⟨s.1, hsv⟩
  have hne_end : (L.edgeSrc e).1 ≠ (L.edgeTgt e).1 :=
    fun h ↦ L.edgeSrc_ne_edgeTgt e (Subtype.ext h)
  have hw_src : w ≠ L.edgeSrc e := fun h ↦
    hne_end ((left_mem_openSegment_iff (𝕜 := ℝ)).mp (congrArg Subtype.val h ▸ hs))
  have hw_tgt : w ≠ L.edgeTgt e := fun h ↦
    hne_end ((right_mem_openSegment_iff (𝕜 := ℝ)).mp (congrArg Subtype.val h ▸ hs))
  obtain ⟨p⟩ := L.connected.preconnected w (L.edgeSrc e)
  obtain ⟨z, hwz, _, _⟩ := p.exists_eq_cons_of_ne hw_src
  have hne_e : s(L.edgeSrc e, L.edgeTgt e) ≠ s(w, z) := fun heq ↦ by
    have hmem : w ∈ s(L.edgeSrc e, L.edgeTgt e) := heq ▸ Sym2.mem_mk_left w z
    rcases Sym2.mem_iff.mp hmem with h | h <;> [exact hw_src h; exact hw_tgt h]
  have hinter := L.segments_disjoint (L.edge_adj e) hwz hne_e
    ⟨openSegment_subset_segment ℝ _ _ hs, left_mem_segment ℝ w.1 z.1⟩
  rcases hinter.1 with h | h <;> [exact hw_src (Subtype.ext h); exact hw_tgt (Subtype.ext h)]

/-- A vertex lies on the closed segment of edge `e` iff it is an endpoint of `e`. -/
theorem mem_segment_vertex_iff (L : LinearNetwork) (e : L.graph.edgeFinset) (v : L.vertices) :
    v.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1 ↔ v = L.edgeSrc e ∨ v = L.edgeTgt e := by
  constructor
  · intro hv
    by_cases hs : v = L.edgeSrc e; · exact Or.inl hs
    by_cases ht : v = L.edgeTgt e; · exact Or.inr ht
    exfalso
    have hopen := mem_openSegment_of_ne_left_right (fun h ↦ hs (Subtype.ext h.symm))
      (fun h ↦ ht (Subtype.ext h.symm)) hv
    exact L.notMem_vertices_of_mem_openSegment (s := L.vertex v) hopen v.2
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- Every point `s : L.Point` is either a vertex or lies in the open segment of a unique edge. -/
theorem exists_vertex_or_unique_openSegment (L : LinearNetwork) (s : L.Point) :
    (∃ v : L.vertices, s = L.vertex v) ∨
      ∃! e : L.graph.edgeFinset, s.1 ∈ openSegment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1 := by
  rcases s.2 with hs_vert | hs_edge
  · exact Or.inl ⟨⟨s.1, hs_vert⟩, Subtype.ext rfl⟩
  · by_cases hsv : s.1 ∈ L.vertices
    · exact Or.inl ⟨⟨s.1, hsv⟩, Subtype.ext rfl⟩
    · refine Or.inr ?_; rw [Set.mem_iUnion₂] at hs_edge; obtain ⟨e, he, hse⟩ := hs_edge
      let e' : L.graph.edgeFinset := ⟨e, he⟩
      have hseg : s.1 ∈ segment ℝ (L.edgeSrc e').1 (L.edgeTgt e').1 := by
        have hlift : Sym2.lift ⟨fun u v ↦ segment ℝ u.1 v.1, fun _ _ ↦ segment_symm ℝ _ _⟩ e'.1 =
            segment ℝ (L.edgeSrc e').1 (L.edgeTgt e').1 := by
          nth_rw 1 [← L.sym2_edgeSrc_edgeTgt e']; rfl
        exact hlift ▸ hse
      have hopen := mem_openSegment_of_ne_left_right
        (fun h ↦ hsv (by rw [← h]; exact (L.edgeSrc e').2))
        (fun h ↦ hsv (by rw [← h]; exact (L.edgeTgt e').2)) hseg
      exact ⟨e', hopen, fun e₂ h₂ ↦ L.edge_unique_of_mem_openSegment h₂ hopen⟩

/-- Barycentric linear-interpolation weight `L.interpWeight s : L.vertices → ℝ`. -/
noncomputable def interpWeight (L : LinearNetwork) (s : L.Point) : L.vertices → ℝ :=
  @dite (L.vertices → ℝ) (s.1 ∈ L.vertices) (Classical.propDecidable _)
    (fun hs ↦ Pi.single ⟨s.1, hs⟩ 1) (fun _ ↦ ∑ e : L.graph.edgeFinset,
      @ite (L.vertices → ℝ) (s.1 ∈ openSegment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1)
        (Classical.propDecidable _) ((1 - L.segParam e s) • Pi.single (L.edgeSrc e) 1 +
          L.segParam e s • Pi.single (L.edgeTgt e) 1) 0)

/-- Definitional expansion of `LinearNetwork.interpWeight`. -/
theorem interpWeight_def (L : LinearNetwork) (s : L.Point) : L.interpWeight s =
    @dite (L.vertices → ℝ) (s.1 ∈ L.vertices) (Classical.propDecidable _)
      (fun hs ↦ Pi.single ⟨s.1, hs⟩ 1) (fun _ ↦ ∑ e : L.graph.edgeFinset,
        @ite (L.vertices → ℝ) (s.1 ∈ openSegment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1)
          (Classical.propDecidable _) ((1 - L.segParam e s) • Pi.single (L.edgeSrc e) 1 +
            L.segParam e s • Pi.single (L.edgeTgt e) 1) 0) := rfl

private theorem pi_single_nonneg (L : LinearNetwork) (u v : L.vertices) :
    (0 : ℝ) ≤ (Pi.single u (1 : ℝ) : L.vertices → ℝ) v := by
  by_cases h : v = u
  · subst h; simp
  · simp [h]

/-- Barycentric interpolation weights are everywhere nonnegative. -/
theorem interpWeight_nonneg (L : LinearNetwork) (s : L.Point) (v : L.vertices) :
    0 ≤ L.interpWeight s v := by
  rw [interpWeight_def]; split_ifs with hs
  · exact L.pi_single_nonneg ⟨s.1, hs⟩ v
  · rw [Finset.sum_apply]; refine Finset.sum_nonneg fun e _ ↦ ?_; split_ifs
    · have hθ := L.segParam_mem_Icc e s
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (L.pi_single_nonneg _ v))
        (mul_nonneg hθ.1 (L.pi_single_nonneg _ v))
    · exact le_rfl

/-- Barycentric interpolation weights sum to `1` over all vertices. -/
@[grind =] theorem sum_interpWeight (L : LinearNetwork) (s : L.Point) :
    ∑ v : L.vertices, L.interpWeight s v = 1 := by
  rcases L.exists_vertex_or_unique_openSegment s with ⟨u, rfl⟩ | ⟨e, he, huniq⟩
  · have hmem : (L.vertex u).1 ∈ L.vertices := u.2
    rw [interpWeight_def, dite_eq_left hmem]; simp
  · have hnot : s.1 ∉ L.vertices := L.notMem_vertices_of_mem_openSegment he
    rw [interpWeight_def, dite_eq_right hnot]
    have hsum_e : (∑ e' : L.graph.edgeFinset,
        @ite (L.vertices → ℝ) (s.1 ∈ openSegment ℝ (L.edgeSrc e').1 (L.edgeTgt e').1)
          (Classical.propDecidable _) ((1 - L.segParam e' s) • Pi.single (L.edgeSrc e') 1 +
            L.segParam e' s • Pi.single (L.edgeTgt e') 1) 0) =
        (1 - L.segParam e s) • Pi.single (L.edgeSrc e) (1 : ℝ) +
          L.segParam e s • Pi.single (L.edgeTgt e) (1 : ℝ) := by
      rw [Finset.sum_eq_single e]
      · exact ite_eq_left he
      · intro e' _ hne; exact ite_eq_right fun h' ↦ hne (huniq e' h')
      · intro hne; exact absurd (Finset.mem_univ e) hne
    rw [hsum_e]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]; ring

@[simp, grind =] theorem interpWeight_vertex (L : LinearNetwork) (u : L.vertices) :
    L.interpWeight (L.vertex u) = Pi.single u 1 := by
  have hmem : (L.vertex u).1 ∈ L.vertices := u.2
  rw [interpWeight_def, dite_eq_left hmem]; ext v; simp

/-- Along edge `e` at arc-length `t ∈ [0, L.edgeLen e]`, `L.interpWeight (L.edgeMap e t)`
linearly interpolates between `Pi.single (L.edgeSrc e) 1` and `Pi.single (L.edgeTgt e) 1`. -/
theorem interpWeight_edgeMap (L : LinearNetwork) (e : L.graph.edgeFinset) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (L.edgeLen e)) : L.interpWeight (L.edgeMap e t) =
      (1 - t / L.edgeLen e) • Pi.single (L.edgeSrc e) 1 +
        (t / L.edgeLen e) • Pi.single (L.edgeTgt e) 1 := by
  have hpos := L.edgeLen_pos e
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [L.edgeMap_zero e, L.interpWeight_vertex]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [L.edgeMap_edgeLen e, L.interpWeight_vertex, div_self hpos.ne']
    · have hopen := L.edgeMap_mem_openSegment e ⟨ht0, ht1⟩
      have hnot : (L.edgeMap e t).1 ∉ L.vertices := L.notMem_vertices_of_mem_openSegment hopen
      rw [interpWeight_def, dite_eq_right hnot, Finset.sum_eq_single e]
      · rw [ite_eq_left hopen, L.segParam_edgeMap e ht]
      · intro e' _ hne; exact ite_eq_right fun h' ↦ hne (L.edge_unique_of_mem_openSegment h' hopen)
      · intro hne; exact absurd (Finset.mem_univ e) hne

/-- Interpolation weight along any point `s` on the closed segment of `e` (not necessarily
interior). -/
theorem interpWeight_of_mem_segment (L : LinearNetwork) (e : L.graph.edgeFinset) {s : L.Point}
    (hs : s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) :
    L.interpWeight s = (1 - L.segParam e s) • Pi.single (L.edgeSrc e) 1 +
      L.segParam e s • Pi.single (L.edgeTgt e) 1 := by
  nth_rw 1 [← L.edgeMap_segArc e hs]
  rw [L.interpWeight_edgeMap e (L.segArc_mem_Icc e s), segArc_def,
    mul_div_cancel_left₀ _ (L.edgeLen_pos e).ne']

/-! ### 4. Conductance, `ResistorNetwork`, Modified Laplacian $\bm{\Delta}$, and $v^*$-Invariance -/

/-- Edge conductance `con(u, v) = dist(u, v)⁻¹` when `L.graph.Adj u v`, and `0` otherwise. -/
noncomputable def conductance (L : LinearNetwork) (u v : L.vertices) : ℝ :=
  @ite ℝ (L.graph.Adj u v) (Classical.propDecidable _) (dist u.1 v.1)⁻¹ 0

/-- Definitional expansion of `LinearNetwork.conductance`. -/
theorem conductance_def (L : LinearNetwork) (u v : L.vertices) :
    L.conductance u v = @ite ℝ (L.graph.Adj u v) (Classical.propDecidable _) (dist u.1 v.1)⁻¹ 0 :=
  rfl

@[simp, grind =] theorem conductance_of_adj (L : LinearNetwork) {u v : L.vertices}
    (h : L.graph.Adj u v) : L.conductance u v = (dist u.1 v.1)⁻¹ := ite_eq_left h

@[simp, grind =] theorem conductance_of_not_adj (L : LinearNetwork) {u v : L.vertices}
    (h : ¬ L.graph.Adj u v) : L.conductance u v = 0 := ite_eq_right h

/-- Edge conductances are nonnegative. -/
theorem conductance_nonneg (L : LinearNetwork) (u v : L.vertices) : 0 ≤ L.conductance u v := by
  rw [conductance_def]; split_ifs
  · exact inv_nonneg.mpr dist_nonneg
  · exact le_rfl

/-- Edge conductances are symmetric. -/
theorem conductance_symm (L : LinearNetwork) (u v : L.vertices) :
    L.conductance u v = L.conductance v u := by
  by_cases h : L.graph.Adj u v
  · rw [L.conductance_of_adj h, L.conductance_of_adj h.symm, dist_comm]
  · rw [L.conductance_of_not_adj h, L.conductance_of_not_adj fun hadj ↦ h hadj.symm]

@[grind =] theorem conductance_self (L : LinearNetwork) (u : L.vertices) :
    L.conductance u u = 0 := L.conductance_of_not_adj (L.graph.loopless.irrefl u)

/-- Finite undirected resistor network on `L.vertices` with conductances `L.conductance`. -/
noncomputable def resistorNetwork (L : LinearNetwork) :
    ElectricalNetwork.ResistorNetwork L.vertices where
  conductance := L.conductance; conductance_nonneg := L.conductance_nonneg
  conductance_symm := L.conductance_symm; conductance_self := L.conductance_self

@[simp, grind =] theorem resistorNetwork_conductance (L : LinearNetwork) (u v : L.vertices) :
    L.resistorNetwork.conductance u v = L.conductance u v := rfl

/-- The support graph of `L.resistorNetwork` equals `L.graph`. -/
theorem resistorNetwork_supportGraph (L : LinearNetwork) :
    L.resistorNetwork.supportGraph = L.graph := by
  ext u v; rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, resistorNetwork_conductance]
  by_cases h : L.graph.Adj u v
  · have hne : u.1 ≠ v.1 := fun eq ↦ L.graph.ne_of_adj h (Subtype.ext eq)
    rw [L.conductance_of_adj h]; exact iff_of_true (inv_pos.mpr (dist_pos.mpr hne)) h
  · rw [L.conductance_of_not_adj h]; exact iff_of_false (lt_irrefl 0) h

/-- `L.resistorNetwork` is connected. -/
theorem resistorNetwork_connected (L : LinearNetwork) : L.resistorNetwork.Connected := by
  rw [ElectricalNetwork.ResistorNetwork.connected_iff, L.resistorNetwork_supportGraph]
  exact L.connected

/-- Total conductance `c(u) = ∑ v, L.conductance u v` incident to vertex `u`. -/
noncomputable def vertexConductance (L : LinearNetwork) (u : L.vertices) : ℝ :=
  ∑ v : L.vertices, L.conductance u v

/-- Definitional expansion of `LinearNetwork.vertexConductance`. -/
theorem vertexConductance_def (L : LinearNetwork) (u : L.vertices) :
    L.vertexConductance u = ∑ v : L.vertices, L.conductance u v := rfl

/-- Vertex conductances are nonnegative. -/
theorem vertexConductance_nonneg (L : LinearNetwork) (u : L.vertices) :
    0 ≤ L.vertexConductance u := Finset.sum_nonneg fun v _ ↦ L.conductance_nonneg u v

/-- Modified Laplacian `Δ(v*) = L_N + e_{v*} e_{v*}ᵀ` relative to `vStar : L.vertices`. -/
noncomputable def modifiedLaplacian (L : LinearNetwork) (vStar : L.vertices) :
    Matrix L.vertices L.vertices ℝ :=
  L.resistorNetwork.laplacianMatrix + Matrix.single vStar vStar 1

/-- Definitional expansion of `LinearNetwork.modifiedLaplacian`. -/
theorem modifiedLaplacian_def (L : LinearNetwork) (vStar : L.vertices) :
    L.modifiedLaplacian vStar =
      L.resistorNetwork.laplacianMatrix + Matrix.single vStar vStar 1 := rfl

@[simp, grind =] theorem modifiedLaplacian_apply (L : LinearNetwork) (vStar u v : L.vertices) :
    L.modifiedLaplacian vStar u v =
      L.resistorNetwork.laplacianMatrix u v + if vStar = u ∧ vStar = v then 1 else 0 := by
  rw [modifiedLaplacian_def, Matrix.add_apply, Matrix.single_apply]

/-- Diagonal entry of `L.modifiedLaplacian vStar` at `vStar`: `1 + c(v*)`. -/
theorem modifiedLaplacian_apply_self_eq (L : LinearNetwork) (vStar : L.vertices) :
    L.modifiedLaplacian vStar vStar vStar = 1 + L.vertexConductance vStar := by
  rw [modifiedLaplacian_apply, ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag,
    vertexConductance_def]; simp only [resistorNetwork_conductance, and_self, ↓reduceIte, add_comm]

/-- Diagonal entry of `L.modifiedLaplacian vStar` at `u ≠ vStar`: `c(u)`. -/
theorem modifiedLaplacian_apply_diag_ne (L : LinearNetwork) (vStar : L.vertices)
    {u : L.vertices} (hu : u ≠ vStar) : L.modifiedLaplacian vStar u u = L.vertexConductance u := by
  rw [modifiedLaplacian_apply, ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag,
    vertexConductance_def]; simp [resistorNetwork_conductance, hu.symm]

/-- Off-diagonal entry of `L.modifiedLaplacian vStar` for `u ≠ v`: `-L.conductance u v`. -/
theorem modifiedLaplacian_apply_ne (L : LinearNetwork) (vStar : L.vertices)
    {u v : L.vertices} (huv : u ≠ v) : L.modifiedLaplacian vStar u v = -L.conductance u v := by
  rw [modifiedLaplacian_apply, ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_ne _ huv,
    resistorNetwork_conductance]
  have hne : ¬ (vStar = u ∧ vStar = v) := fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans h2)
  simp [hne]

/-- `L.modifiedLaplacian vStar` is Hermitian (symmetric). -/
theorem isHermitian_modifiedLaplacian (L : LinearNetwork) (vStar : L.vertices) :
    (L.modifiedLaplacian vStar).IsHermitian := by
  rw [modifiedLaplacian_def]; refine L.resistorNetwork.isHermitian_laplacianMatrix.add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_single]

/-- Quadratic form of the modified Laplacian: `xᵀ Δ(v*) x = 𝓔_N(x) + x(v*)^2`. -/
theorem dotProduct_modifiedLaplacian_mulVec (L : LinearNetwork) (vStar : L.vertices)
    (x : L.vertices → ℝ) :
    x ⬝ᵥ (L.modifiedLaplacian vStar).mulVec x =
      L.resistorNetwork.dirichletEnergy x + (x vStar) ^ 2 := by
  rw [modifiedLaplacian_def, Matrix.add_mulVec, dotProduct_add,
    ElectricalNetwork.ResistorNetwork.dotProduct_laplacianMatrix_mulVec,
    Matrix.single_mulVec_eq, one_mul, dotProduct_smul, smul_eq_mul]
  have hsingle : x ⬝ᵥ (Pi.single vStar (1 : ℝ) : L.vertices → ℝ) = x vStar := by
    simp [dotProduct, Pi.single_apply]
  rw [hsingle, sq]

/-- `L.modifiedLaplacian vStar` is strictly positive definite for every `vStar`. -/
theorem posDef_modifiedLaplacian (L : LinearNetwork) (vStar : L.vertices) :
    (L.modifiedLaplacian vStar).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (L.isHermitian_modifiedLaplacian vStar)
    fun x hx ↦ ?_
  simp only [star_trivial, dotProduct_modifiedLaplacian_mulVec]
  have h1 := L.resistorNetwork.dirichletEnergy_nonneg x; have h2 := sq_nonneg (x vStar)
  rcases eq_or_lt_of_le (add_nonneg h1 h2) with h0 | hpos
  · exfalso; have hE0 : L.resistorNetwork.dirichletEnergy x = 0 := by linarith
    have hv0 : x vStar = 0 := sq_eq_zero_iff.mp (by linarith)
    have hconst := (L.resistorNetwork.dirichletEnergy_eq_zero_iff_forall_reachable x).mp hE0
    exact hx (funext fun u ↦
      (hconst u vStar (L.resistorNetwork_connected.preconnected u vStar)).trans hv0)
  · exact hpos

/-- Inverse of the modified Laplacian `(L.modifiedLaplacian vStar)⁻¹`. -/
noncomputable def modifiedLaplacianInv (L : LinearNetwork) (vStar : L.vertices) :
    Matrix L.vertices L.vertices ℝ := (L.modifiedLaplacian vStar)⁻¹

/-- Definitional expansion of `LinearNetwork.modifiedLaplacianInv`. -/
theorem modifiedLaplacianInv_def (L : LinearNetwork) (vStar : L.vertices) :
    L.modifiedLaplacianInv vStar = (L.modifiedLaplacian vStar)⁻¹ := rfl

/-- `L.modifiedLaplacianInv vStar` is strictly positive definite. -/
theorem posDef_modifiedLaplacianInv (L : LinearNetwork) (vStar : L.vertices) :
    (L.modifiedLaplacianInv vStar).PosDef :=
  Matrix.posDef_inv_iff.mpr (L.posDef_modifiedLaplacian vStar)

/-- `L.modifiedLaplacian vStar * L.modifiedLaplacianInv vStar = 1`. -/
theorem modifiedLaplacian_mul_modifiedLaplacianInv (L : LinearNetwork) (vStar : L.vertices) :
    L.modifiedLaplacian vStar * L.modifiedLaplacianInv vStar = 1 := by
  have hdet : IsUnit (L.modifiedLaplacian vStar).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (L.posDef_modifiedLaplacian vStar).isUnit
  rw [modifiedLaplacianInv_def, Matrix.mul_nonsing_inv _ hdet]

/-- `L.modifiedLaplacianInv vStar * L.modifiedLaplacian vStar = 1`. -/
theorem modifiedLaplacianInv_mul_modifiedLaplacian (L : LinearNetwork) (vStar : L.vertices) :
    L.modifiedLaplacianInv vStar * L.modifiedLaplacian vStar = 1 := by
  have hdet : IsUnit (L.modifiedLaplacian vStar).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (L.posDef_modifiedLaplacian vStar).isUnit
  rw [modifiedLaplacianInv_def, Matrix.nonsing_inv_mul _ hdet]

/-- `L.modifiedLaplacianInv vStar` is Hermitian (symmetric). -/
theorem isHermitian_modifiedLaplacianInv (L : LinearNetwork) (vStar : L.vertices) :
    (L.modifiedLaplacianInv vStar).IsHermitian :=
  (L.posDef_modifiedLaplacianInv vStar).isHermitian

private lemma modifiedLaplacian_mulVec_inv (L : LinearNetwork) (vStar : L.vertices)
    (d : L.vertices → ℝ) :
    (L.modifiedLaplacian vStar).mulVec ((L.modifiedLaplacianInv vStar).mulVec d) = d := by
  rw [Matrix.mulVec_mulVec, L.modifiedLaplacian_mul_modifiedLaplacianInv vStar, Matrix.one_mulVec]

/-- For any zero-sum vector `d`, `y = Δ(v*)⁻¹ d` vanishes at `vStar`. -/
theorem modifiedLaplacianInv_mulVec_vStar_eq_zero_of_sum_eq_zero (L : LinearNetwork)
    (vStar : L.vertices) {d : L.vertices → ℝ} (hd : ∑ v : L.vertices, d v = 0) :
    (L.modifiedLaplacianInv vStar).mulVec d vStar = 0 := by
  set y := (L.modifiedLaplacianInv vStar).mulVec d
  have hsum : ∑ u : L.vertices, (L.modifiedLaplacian vStar).mulVec y u = y vStar := by
    simp only [modifiedLaplacian_def, Matrix.add_mulVec, Pi.add_apply, Matrix.single_mulVec_eq,
      one_mul, Finset.sum_add_distrib,
      ElectricalNetwork.ResistorNetwork.sum_laplacianMatrix_mulVec_eq_zero, zero_add,
      Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, mul_one]
  rw [L.modifiedLaplacian_mulVec_inv vStar d, hd] at hsum; exact hsum.symm

/-- For any zero-sum vector `d`, `L_N (Δ(v*)⁻¹ d) = d`. -/
theorem laplacianMatrix_mulVec_modifiedLaplacianInv_of_sum_eq_zero (L : LinearNetwork)
    (vStar : L.vertices) {d : L.vertices → ℝ} (hd : ∑ v : L.vertices, d v = 0) :
    L.resistorNetwork.laplacianMatrix.mulVec ((L.modifiedLaplacianInv vStar).mulVec d) = d := by
  have hy_eq := L.modifiedLaplacian_mulVec_inv vStar d
  have hv := L.modifiedLaplacianInv_mulVec_vStar_eq_zero_of_sum_eq_zero vStar hd
  rw [modifiedLaplacian_def, Matrix.add_mulVec, Matrix.single_mulVec_eq, one_mul, hv, zero_smul,
    add_zero] at hy_eq
  exact hy_eq

/-- **$v^*$-invariance of `Δ(v*)⁻¹` on zero-sum vectors.** For any `vStar` and `d : L.vertices → ℝ`
with `∑ v, d v = 0`, `dᵀ Δ(v*)⁻¹ d = dᵀ L_N⁺ d`. -/
theorem dotProduct_modifiedLaplacianInv_mulVec_of_sum_eq_zero (L : LinearNetwork)
    (vStar : L.vertices) {d : L.vertices → ℝ} (hd : ∑ v : L.vertices, d v = 0) :
    d ⬝ᵥ (L.modifiedLaplacianInv vStar).mulVec d =
      d ⬝ᵥ L.resistorNetwork.laplacianMatrix.hermitianPseudoInverse.mulVec d := by
  set y := (L.modifiedLaplacianInv vStar).mulVec d; set LN := L.resistorNetwork.laplacianMatrix
  have hLy := L.laplacianMatrix_mulVec_modifiedLaplacianInv_of_sum_eq_zero vStar hd
  calc d ⬝ᵥ y = y ⬝ᵥ d := dotProduct_comm d y
    _ = y ⬝ᵥ LN.mulVec y := by rw [hLy]
    _ = y ⬝ᵥ (LN * LN.hermitianPseudoInverse * LN).mulVec y := by
        rw [Matrix.mul_hermitianPseudoInverse_mul L.resistorNetwork.isHermitian_laplacianMatrix]
    _ = y ⬝ᵥ LN.mulVec (LN.hermitianPseudoInverse.mulVec (LN.mulVec y)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = LN.mulVec y ⬝ᵥ LN.hermitianPseudoInverse.mulVec (LN.mulVec y) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          L.resistorNetwork.laplacianMatrix_transpose]
    _ = d ⬝ᵥ LN.hermitianPseudoInverse.mulVec d := by rw [hLy]

end LinearNetwork

end Papers.arxiv_2602_15328
