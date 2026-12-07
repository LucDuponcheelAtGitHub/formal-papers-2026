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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2602_15328.LinearNetwork

/-!
# One-Point Edge Subdivision of Linear Networks and Tree Preservation

Constructs the one-point edge subdivision `LinearNetwork.subdivide` at an interior edge point `p`,
proving that it preserves the underlying planar geometric carrier `carrier` and the tree property
`SimpleGraph.IsTree`.

## Main declarations

* `LinearNetwork.subdivEdge`, `LinearNetwork.subdivideGraph`, `LinearNetwork.subdivide`:
  unique open edge containing a non-vertex point `p` and subdivided `LinearNetwork`.
* `LinearNetwork.subdivide_vertices`, `LinearNetwork.subdivide_carrier`: preservation of `carrier`.
* `LinearNetwork.subdivide_isTree`: subdividing an edge of a tree produces a tree.

## Source correspondence

Section 2 (`\label{sec:preliminaries}`, line 285: edge subdivision of a linear network) of
Alfredo Alegría, *Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_15328

open scoped LinearNetwork

namespace LinearNetwork

/-! ### 1. Segment Geometry Helpers -/

/-- Injectivity of `AffineMap.lineMap a b` when `a ≠ b`. -/
theorem lineMap_inj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (hab : a ≠ b) : Function.Injective (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E) :=
  fun s t h ↦ by
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h
    have hdiff : (s - t) • (b - a) = 0 := by
      calc (s - t) • (b - a) = ((1 - s) • a + s • b) - ((1 - t) • a + t • b) := by
            simp only [sub_smul, one_smul, smul_sub]; abel
        _ = 0 := sub_eq_zero.mpr h
    rcases smul_eq_zero.mp hdiff with hst | hba
    · exact sub_eq_zero.mp hst
    · exact absurd (sub_eq_zero.mp hba).symm hab

private lemma lineMap_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (θ α : ℝ) :
    AffineMap.lineMap a (AffineMap.lineMap a b θ) α = AffineMap.lineMap a b (α * θ) := by
  calc AffineMap.lineMap a (AffineMap.lineMap a b θ) α
      = (1 - α) • a + α • ((1 - θ) • a + θ • b) := by
          simp only [AffineMap.lineMap_apply_module]
    _ = ((1 - α) + α * (1 - θ)) • a + (α * θ) • b := by
          simp only [smul_add, add_smul, smul_smul]; abel
    _ = (1 - α * θ) • a + (α * θ) • b := by
          congr 1; congr 1; ring
    _ = AffineMap.lineMap a b (α * θ) := by
          simp only [AffineMap.lineMap_apply_module]

private lemma lineMap_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (θ β : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap a b θ) b β =
      AffineMap.lineMap a b (θ + β * (1 - θ)) := by
  calc AffineMap.lineMap (AffineMap.lineMap a b θ) b β
      = (1 - β) • ((1 - θ) • a + θ • b) + β • b := by
          simp only [AffineMap.lineMap_apply_module]
    _ = ((1 - β) * (1 - θ)) • a + ((1 - β) * θ + β) • b := by
          simp only [smul_add, add_smul, smul_smul]; abel
    _ = (1 - (θ + β * (1 - θ))) • a + (θ + β * (1 - θ)) • b := by
          congr 1 <;> congr 1 <;> ring
    _ = AffineMap.lineMap a b (θ + β * (1 - θ)) := by
          simp only [AffineMap.lineMap_apply_module]

private lemma mem_segment_iff_exists_lineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b x : E} :
    x ∈ segment ℝ a b ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b t = x := by
  rw [segment_eq_image_lineMap]; rfl

/-- Left sub-segment membership characterized via `AffineMap.lineMap` on `[0, θ]`. -/
theorem segment_left_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {θ : ℝ} (hθ0 : 0 < θ) (x : E) :
    x ∈ segment ℝ a (AffineMap.lineMap a b θ) ↔
      ∃ t ∈ Set.Icc 0 θ, AffineMap.lineMap a b t = x := by
  rw [mem_segment_iff_exists_lineMap]
  constructor
  · rintro ⟨α, ⟨h0, h1⟩, rfl⟩
    exact ⟨α * θ, ⟨mul_nonneg h0 hθ0.le, mul_le_of_le_one_left hθ0.le h1⟩,
      (lineMap_sub_left a b θ α).symm⟩
  · rintro ⟨t, ⟨ht0, htθ⟩, rfl⟩
    refine ⟨t / θ, ⟨div_nonneg ht0 hθ0.le, (div_le_one hθ0).mpr htθ⟩, ?_⟩
    rw [lineMap_sub_left, div_mul_cancel₀ _ hθ0.ne']

/-- Right sub-segment membership characterized via `AffineMap.lineMap` on `[θ, 1]`. -/
theorem segment_right_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {θ : ℝ} (hθ1 : θ < 1) (x : E) :
    x ∈ segment ℝ (AffineMap.lineMap a b θ) b ↔
      ∃ t ∈ Set.Icc θ 1, AffineMap.lineMap a b t = x := by
  rw [mem_segment_iff_exists_lineMap]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  constructor
  · rintro ⟨β, ⟨h0, h1⟩, rfl⟩
    exact ⟨θ + β * (1 - θ), ⟨by linarith [mul_nonneg h0 h1θ.le], by nlinarith⟩,
      (lineMap_sub_right a b θ β).symm⟩
  · rintro ⟨t, ⟨hθt, ht1⟩, rfl⟩
    refine ⟨(t - θ) / (1 - θ), ⟨div_nonneg (sub_nonneg.mpr hθt) h1θ.le,
      (div_le_one h1θ).mpr (by linarith)⟩, ?_⟩
    rw [lineMap_sub_right, div_mul_cancel₀ _ h1θ.ne', add_sub_cancel]

/-- Union of left and right sub-segments equals the full segment. -/
theorem segment_union_of_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    segment ℝ a (AffineMap.lineMap a b θ) ∪ segment ℝ (AffineMap.lineMap a b θ) b =
      segment ℝ a b := by
  ext x
  simp only [Set.mem_union, segment_left_iff hθ0, segment_right_iff hθ1,
    mem_segment_iff_exists_lineMap]
  constructor
  · rintro (⟨t, ⟨ht0, htθ⟩, rfl⟩ | ⟨t, ⟨hθt, ht1⟩, rfl⟩)
    · exact ⟨t, ⟨ht0, htθ.trans hθ1.le⟩, rfl⟩
    · exact ⟨t, ⟨hθ0.le.trans hθt, ht1⟩, rfl⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases le_total t θ with htθ | hθt
    · exact Or.inl ⟨t, ⟨ht0, htθ⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨hθt, ht1⟩, rfl⟩

/-- Intersection of left and right sub-segments is the subdivision point alone. -/
theorem segment_inter_of_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (hab : a ≠ b) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    segment ℝ a (AffineMap.lineMap a b θ) ∩ segment ℝ (AffineMap.lineMap a b θ) b =
      {AffineMap.lineMap a b θ} := by
  ext x
  simp only [Set.mem_inter_iff, segment_left_iff hθ0, segment_right_iff hθ1,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t₁, ⟨_, h1⟩, rfl⟩, ⟨t₂, ⟨h2, _⟩, h12⟩⟩
    have ht := lineMap_inj hab h12
    have hθ : t₁ = θ := le_antisymm h1 (ht ▸ h2)
    rw [hθ]
  · rintro rfl
    exact ⟨⟨θ, ⟨hθ0.le, le_rfl⟩, rfl⟩, ⟨θ, ⟨le_rfl, hθ1.le⟩, rfl⟩⟩

/-- Line-map coordinate reconstruction from `L.segParam e s`. -/
theorem lineMap_of_segParam (L : LinearNetwork) (e : L.graph.edgeFinset) {s : L.Point}
    (hs : s.1 ∈ segment ℝ (L.edgeSrc e).1 (L.edgeTgt e).1) :
    AffineMap.lineMap (L.edgeSrc e).1 (L.edgeTgt e).1 (L.segParam e s) = s.1 := by
  have hrec := congrArg Subtype.val (L.edgeMap_segArc e hs)
  rw [L.edgeMap_coe e (L.segArc_mem_Icc e s), segArc_def,
    mul_div_cancel_left₀ _ (L.edgeLen_pos e).ne'] at hrec
  exact hrec

/-- Lexicographic order is preserved on the left sub-segment endpoint `(u, p)`. -/
theorem lexLT_lineMap_left {u v : EuclideanSpace ℝ (Fin 2)} (huv : lexLT u v)
    {θ : ℝ} (hθ0 : 0 < θ) : lexLT u (AffineMap.lineMap u v θ) := by
  rw [lexLT_iff] at huv ⊢
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases huv with h0 | ⟨h0, h1⟩
  · left; nlinarith
  · right; refine ⟨by rw [h0]; ring, by nlinarith⟩

/-- Lexicographic order is preserved on the right sub-segment endpoint `(p, v)`. -/
theorem lexLT_lineMap_right {u v : EuclideanSpace ℝ (Fin 2)} (huv : lexLT u v)
    {θ : ℝ} (hθ1 : θ < 1) : lexLT (AffineMap.lineMap u v θ) v := by
  rw [lexLT_iff] at huv ⊢
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases huv with h0 | ⟨h0, h1⟩
  · left; nlinarith
  · right; refine ⟨by rw [h0]; ring, by nlinarith⟩

/-! ### 2. One-Point Edge Subdivision Construction -/

/-- Unique open edge of `L` containing a non-vertex point `p`. -/
def subdivEdge (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) : L.graph.edgeFinset :=
  Classical.choose ((L.exists_vertex_or_unique_openSegment p).resolve_left fun ⟨v, hv⟩ ↦
    hp (hv ▸ v.2))

/-- Characterization of `subdivEdge L p hp`: `p` lies in its open segment and in no other edge's.
-/
theorem subdivEdge_spec (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    p.1 ∈ openSegment ℝ (L.edgeSrc (subdivEdge L p hp)).1
        (L.edgeTgt (subdivEdge L p hp)).1 ∧
      ∀ e' : L.graph.edgeFinset,
        p.1 ∈ openSegment ℝ (L.edgeSrc e').1 (L.edgeTgt e').1 → e' = subdivEdge L p hp :=
  Classical.choose_spec ((L.exists_vertex_or_unique_openSegment p).resolve_left fun ⟨v, hv⟩ ↦
    hp (hv ▸ v.2))

/-- The subdivision parameter `L.segParam (subdivEdge L p hp) p` lies strictly in `(0, 1)`. -/
theorem subdivEdge_param_mem_Ioo (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    L.segParam (subdivEdge L p hp) p ∈ Set.Ioo 0 1 :=
  L.segParam_mem_Ioo_of_mem_openSegment _ (subdivEdge_spec L p hp).1

/-- Subdivided simple graph on `insert p.1 L.vertices` obtained by replacing `subdivEdge L p hp`
with the two incident edges joining `p.1` to its endpoints. -/
def subdivideGraph (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    SimpleGraph (insert p.1 L.vertices : Finset (EuclideanSpace ℝ (Fin 2))) where
  Adj x y :=
    let e₀ := subdivEdge L p hp
    let u := (L.edgeSrc e₀).1
    let v := (L.edgeTgt e₀).1
    (s(x.1, y.1) = s(u, p.1) ∨ s(x.1, y.1) = s(p.1, v)) ∨
      ∃ (hx : x.1 ∈ L.vertices) (hy : y.1 ∈ L.vertices),
        L.graph.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ ∧ s(⟨x.1, hx⟩, ⟨y.1, hy⟩) ≠ e₀.1
  symm := ⟨fun x y h ↦ by
    rcases h with (h | h) | ⟨hx, hy, hadj, hne⟩
    · exact Or.inl (Or.inl (by rwa [Sym2.eq_swap]))
    · exact Or.inl (Or.inr (by rwa [Sym2.eq_swap]))
    · exact Or.inr ⟨hy, hx, hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with (h | h) | ⟨hx, _, hadj, _⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hp (h1.symm.trans h2 ▸ (L.edgeSrc (subdivEdge L p hp)).2)
      · exact hp (h2.symm.trans h1 ▸ (L.edgeSrc (subdivEdge L p hp)).2)
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hp (h2.symm.trans h1 ▸ (L.edgeTgt (subdivEdge L p hp)).2)
      · exact hp (h1.symm.trans h2 ▸ (L.edgeTgt (subdivEdge L p hp)).2)
    · exact L.graph.loopless.irrefl ⟨x.1, hx⟩ hadj⟩

/-- Definitional adjacency characterization of `subdivideGraph`. -/
theorem subdivideGraph_adj (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2))))
    (x y : (insert p.1 L.vertices : Finset (EuclideanSpace ℝ (Fin 2)))) :
    (subdivideGraph L p hp).Adj x y ↔
      let e₀ := subdivEdge L p hp
      (s(x.1, y.1) = s((L.edgeSrc e₀).1, p.1) ∨
          s(x.1, y.1) = s(p.1, (L.edgeTgt e₀).1)) ∨
        ∃ (hx : x.1 ∈ L.vertices) (hy : y.1 ∈ L.vertices),
          L.graph.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ ∧ s(⟨x.1, hx⟩, ⟨y.1, hy⟩) ≠ e₀.1 := Iff.rfl

/-- `subdivideGraph L p hp` is connected. -/
theorem subdivideGraph_connected (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    (subdivideGraph L p hp).Connected := by
  let e₀ := subdivEdge L p hp
  let u₀ := L.edgeSrc e₀
  let v₀ := L.edgeTgt e₀
  let V' : Finset (EuclideanSpace ℝ (Fin 2)) := insert p.1 L.vertices
  let lift : L.vertices → V' := fun w ↦ ⟨w.1, Finset.mem_insert_of_mem w.2⟩
  let pv : V' := ⟨p.1, Finset.mem_insert_self _ _⟩
  have hadj_up : (subdivideGraph L p hp).Adj (lift u₀) pv :=
    Or.inl (Or.inl rfl)
  have hadj_pv : (subdivideGraph L p hp).Adj pv (lift v₀) :=
    Or.inl (Or.inr rfl)
  have hadj_lift : ∀ {a b : L.vertices}, L.graph.Adj a b →
      (subdivideGraph L p hp).Reachable (lift a) (lift b) := fun {a b} hab ↦ by
    by_cases he : s(a, b) = e₀.1
    · have hpair : (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀) := by
        have he' : s(a, b) = s(u₀, v₀) := by rw [he, L.sym2_edgeSrc_edgeTgt e₀]
        exact Sym2.eq_iff.mp he'
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_up.reachable.trans hadj_pv.reachable
      · exact (hadj_up.reachable.trans hadj_pv.reachable).symm
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨a.2, b.2, hab, he⟩)
  have hreach : ∀ a b : L.vertices, (subdivideGraph L p hp).Reachable (lift a) (lift b) := by
    intro a b
    obtain ⟨w⟩ := L.connected.preconnected a b
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons hadj _ ih => exact (hadj_lift hadj).trans ih
  have : Nonempty V' := ⟨pv⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hx : ∃ a : L.vertices, (subdivideGraph L p hp).Reachable x (lift a) := by
    rcases Finset.mem_insert.mp x.2 with hx_p | hx_v
    · exact ⟨u₀, (show x = pv from Subtype.ext hx_p) ▸ hadj_up.reachable.symm⟩
    · exact ⟨⟨x.1, hx_v⟩, SimpleGraph.Reachable.rfl⟩
  have hy : ∃ b : L.vertices, (subdivideGraph L p hp).Reachable y (lift b) := by
    rcases Finset.mem_insert.mp y.2 with hy_p | hy_v
    · exact ⟨u₀, (show y = pv from Subtype.ext hy_p) ▸ hadj_up.reachable.symm⟩
    · exact ⟨⟨y.1, hy_v⟩, SimpleGraph.Reachable.rfl⟩
  obtain ⟨a, hxa⟩ := hx; obtain ⟨b, hyb⟩ := hy
  exact hxa.trans ((hreach a b).trans hyb.symm)

/-- Case split on an edge of `subdivideGraph L p hp`: left half, right half, or preserved edge. -/
theorem mem_subdivideGraph_edge_cases (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : (insert p.1 L.vertices : Finset (EuclideanSpace ℝ (Fin 2)))}
    (hab : (subdivideGraph L p hp).Adj a b) :
    (s(a.1, b.1) = s((L.edgeSrc (subdivEdge L p hp)).1, p.1) ∧
        segment ℝ a.1 b.1 = segment ℝ (L.edgeSrc (subdivEdge L p hp)).1 p.1) ∨
      (s(a.1, b.1) = s(p.1, (L.edgeTgt (subdivEdge L p hp)).1) ∧
        segment ℝ a.1 b.1 = segment ℝ p.1 (L.edgeTgt (subdivEdge L p hp)).1) ∨
      ∃ (ha : a.1 ∈ L.vertices) (hb : b.1 ∈ L.vertices),
        L.graph.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ ∧ s(⟨a.1, ha⟩, ⟨b.1, hb⟩) ≠ (subdivEdge L p hp).1 := by
  rcases hab with (h | h) | h
  · left; refine ⟨h, ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, segment_symm]
  · right; left; refine ⟨h, ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, segment_symm]
  · exact Or.inr (Or.inr h)

/-- Endpoints of `subdivEdge L p hp` do not lie in the opposite closed sub-segments at `p`. -/
theorem notMem_segment_endpoints_of_open (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    let e₀ := subdivEdge L p hp
    let u := (L.edgeSrc e₀).1
    let v := (L.edgeTgt e₀).1
    v ∉ segment ℝ u p.1 ∧ u ∉ segment ℝ p.1 v := by
  intro e₀ u v
  have hθ := subdivEdge_param_mem_Ioo L p hp
  have hline : AffineMap.lineMap u v (L.segParam e₀ p) = p.1 :=
    lineMap_of_segParam L e₀ (openSegment_subset_segment ℝ _ _ (subdivEdge_spec L p hp).1)
  have huv : u ≠ v := fun h ↦ L.edgeSrc_ne_edgeTgt e₀ (Subtype.ext h)
  constructor
  · intro hv
    rw [← hline, segment_left_iff hθ.1] at hv
    obtain ⟨t, ⟨_, htθ⟩, htv⟩ := hv
    have h1 : (AffineMap.lineMap u v : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) 1 = v :=
      AffineMap.lineMap_apply_one u v
    have := lineMap_inj huv (htv.trans h1.symm)
    linarith [hθ.2]
  · intro hu
    rw [← hline, segment_right_iff hθ.2] at hu
    obtain ⟨t, ⟨hθt, _⟩, htu⟩ := hu
    have h0 : (AffineMap.lineMap u v : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) 0 = u :=
      AffineMap.lineMap_apply_zero u v
    have := lineMap_inj huv (htu.trans h0.symm)
    linarith [hθ.1]

/-- **One-point edge subdivision** of `L : LinearNetwork` at a non-vertex point `p : L.Point`. -/
def subdivide (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) : LinearNetwork where
  vertices := insert p.1 L.vertices
  graph := subdivideGraph L p hp
  connected := subdivideGraph_connected L p hp
  segments_disjoint := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne z ⟨hz₁, hz₂⟩
    let e₀ := subdivEdge L p hp
    let u := L.edgeSrc e₀; let v := L.edgeTgt e₀
    have hθ := subdivEdge_param_mem_Ioo L p hp
    have hline : AffineMap.lineMap u.1 v.1 (L.segParam e₀ p) = p.1 :=
      lineMap_of_segParam L e₀ (openSegment_subset_segment ℝ _ _ (subdivEdge_spec L p hp).1)
    have huv : u.1 ≠ v.1 := fun h ↦ L.edgeSrc_ne_edgeTgt e₀ (Subtype.ext h)
    have hsub_l : segment ℝ u.1 p.1 ⊆ segment ℝ u.1 v.1 := fun x hx ↦ by
      rw [← hline, segment_left_iff hθ.1] at hx
      obtain ⟨t, ⟨ht0, htθ⟩, rfl⟩ := hx
      exact mem_segment_iff_exists_lineMap.mpr ⟨t, ⟨ht0, htθ.trans hθ.2.le⟩, rfl⟩
    have hsub_r : segment ℝ p.1 v.1 ⊆ segment ℝ u.1 v.1 := fun x hx ↦ by
      rw [← hline, segment_right_iff hθ.2] at hx
      obtain ⟨t, ⟨hθt, ht1⟩, rfl⟩ := hx
      exact mem_segment_iff_exists_lineMap.mpr ⟨t, ⟨hθ.1.le.trans hθt, ht1⟩, rfl⟩
    have hnotend := notMem_segment_endpoints_of_open L p hp
    have hne_val : s(u₁.1, v₁.1) ≠ s(u₂.1, v₂.1) := fun h ↦ by
      apply hne; rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · rw [Subtype.ext a, Subtype.ext b]
      · rw [Subtype.ext a, Subtype.ext b, Sym2.eq_swap]
    have hmem_pair : ∀ {a b : (insert p.1 L.vertices : Finset (EuclideanSpace ℝ (Fin 2)))}
        {c d : EuclideanSpace ℝ (Fin 2)}, s(a.1, b.1) = s(c, d) →
        c ∈ ({a.1, b.1} : Set _) ∧ d ∈ ({a.1, b.1} : Set _) := fun {a b c d} h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [or_comm]
    rcases mem_subdivideGraph_edge_cases L p hp h₁ with ⟨hs₁, hseg₁⟩ | ⟨hs₁, hseg₁⟩ |
        ⟨ha₁, hb₁, hadj₁, hne₁⟩ <;>
      rcases mem_subdivideGraph_edge_cases L p hp h₂ with ⟨hs₂, hseg₂⟩ | ⟨hs₂, hseg₂⟩ |
        ⟨ha₂, hb₂, hadj₂, hne₂⟩
    · exact absurd (hs₁.trans hs₂.symm) hne_val
    · rw [hseg₁] at hz₁; rw [hseg₂] at hz₂
      have hpz : z ∈ ({p.1} : Set _) := by
        rw [← hline, ← segment_inter_of_lineMap huv hθ.1 hθ.2, hline]
        exact ⟨hz₁, hz₂⟩
      rw [Set.mem_singleton_iff] at hpz; subst hpz
      exact ⟨(hmem_pair hs₁).2, (hmem_pair hs₂).1⟩
    · rw [hseg₁] at hz₁
      have hinter := L.segments_disjoint (L.edge_adj e₀) hadj₂
        (ne_of_eq_of_ne (L.sym2_edgeSrc_edgeTgt e₀) hne₂.symm) ⟨hsub_l hz₁, hz₂⟩
      rcases hinter.1 with hzu | hzv
      · exact ⟨hzu ▸ (hmem_pair hs₁).1, hinter.2⟩
      · exact absurd (hzv ▸ hz₁) hnotend.1
    · rw [hseg₁] at hz₁; rw [hseg₂] at hz₂
      have hpz : z ∈ ({p.1} : Set _) := by
        rw [← hline, ← segment_inter_of_lineMap huv hθ.1 hθ.2, hline]
        exact ⟨hz₂, hz₁⟩
      rw [Set.mem_singleton_iff] at hpz; subst hpz
      exact ⟨(hmem_pair hs₁).1, (hmem_pair hs₂).2⟩
    · exact absurd (hs₁.trans hs₂.symm) hne_val
    · rw [hseg₁] at hz₁
      have hinter := L.segments_disjoint (L.edge_adj e₀) hadj₂
        (ne_of_eq_of_ne (L.sym2_edgeSrc_edgeTgt e₀) hne₂.symm) ⟨hsub_r hz₁, hz₂⟩
      rcases hinter.1 with hzu | hzv
      · exact absurd (hzu ▸ hz₁) hnotend.2
      · exact ⟨hzv ▸ (hmem_pair hs₁).2, hinter.2⟩
    · rw [hseg₂] at hz₂
      have hinter := L.segments_disjoint hadj₁ (L.edge_adj e₀)
        (ne_of_ne_of_eq hne₁ (L.sym2_edgeSrc_edgeTgt e₀).symm) ⟨hz₁, hsub_l hz₂⟩
      rcases hinter.2 with hzu | hzv
      · exact ⟨hinter.1, hzu ▸ (hmem_pair hs₂).1⟩
      · exact absurd (hzv ▸ hz₂) hnotend.1
    · rw [hseg₂] at hz₂
      have hinter := L.segments_disjoint hadj₁ (L.edge_adj e₀)
        (ne_of_ne_of_eq hne₁ (L.sym2_edgeSrc_edgeTgt e₀).symm) ⟨hz₁, hsub_r hz₂⟩
      rcases hinter.2 with hzu | hzv
      · exact absurd (hzu ▸ hz₂) hnotend.2
      · exact ⟨hinter.1, hzv ▸ (hmem_pair hs₂).2⟩
    · exact L.segments_disjoint hadj₁ hadj₂ (fun h ↦ by
        apply hne; rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
        · have hu : u₁ = u₂ := Subtype.ext (congrArg (fun w : L.vertices ↦ w.1) a)
          have hv : v₁ = v₂ := Subtype.ext (congrArg (fun w : L.vertices ↦ w.1) b)
          rw [hu, hv]
        · have hu : u₁ = v₂ := Subtype.ext (congrArg (fun w : L.vertices ↦ w.1) a)
          have hv : v₁ = u₂ := Subtype.ext (congrArg (fun w : L.vertices ↦ w.1) b)
          rw [hu, hv, Sym2.eq_swap]) ⟨hz₁, hz₂⟩

/-- Vertices of `L.subdivide p hp` equal `insert p.1 L.vertices`. -/
@[simp, grind =]
theorem subdivide_vertices (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    (L.subdivide p hp).vertices = insert p.1 L.vertices := rfl

/-- Graph of `L.subdivide p hp` equals `subdivideGraph L p hp`. -/
@[simp, grind =]
theorem subdivide_graph (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    (L.subdivide p hp).graph = subdivideGraph L p hp := rfl

/-- `L.subdivide p hp` has the exact same planar carrier set in `ℝ²` as `L`. -/
theorem subdivide_carrier (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    (L.subdivide p hp).carrier = L.carrier := by
  let L' := L.subdivide p hp
  let e₀ := subdivEdge L p hp
  let u := L.edgeSrc e₀; let v := L.edgeTgt e₀
  have hθ := subdivEdge_param_mem_Ioo L p hp
  have hline : AffineMap.lineMap u.1 v.1 (L.segParam e₀ p) = p.1 :=
    lineMap_of_segParam L e₀ (openSegment_subset_segment ℝ _ _ (subdivEdge_spec L p hp).1)
  have hunion : segment ℝ u.1 p.1 ∪ segment ℝ p.1 v.1 = segment ℝ u.1 v.1 := by
    rw [← hline]; exact segment_union_of_lineMap hθ.1 hθ.2
  have hsub1 : L'.carrier ⊆ L.carrier := by
    intro z hz; rcases hz with hzv | hze
    · rcases Finset.mem_insert.mp hzv with rfl | hzv
      · exact p.2
      · exact L.vertex_mem_carrier ⟨z, hzv⟩
    · rw [Set.mem_iUnion₂] at hze; obtain ⟨e', he', hze'⟩ := hze
      induction e' using Sym2.ind with | _ a b =>
        have hadj := (SimpleGraph.mem_edgeSet L'.graph).mp (SimpleGraph.mem_edgeFinset.mp he')
        rcases mem_subdivideGraph_edge_cases L p hp hadj with ⟨_, hseg⟩ | ⟨_, hseg⟩ |
            ⟨ha, hb, hadj', _⟩
        · have hz_seg : z ∈ segment ℝ u.1 p.1 := by simpa [hseg] using hze'
          exact L.segment_subset_carrier (L.edge_adj e₀) (hunion ▸ Set.mem_union_left _ hz_seg)
        · have hz_seg : z ∈ segment ℝ p.1 v.1 := by simpa [hseg] using hze'
          exact L.segment_subset_carrier (L.edge_adj e₀) (hunion ▸ Set.mem_union_right _ hz_seg)
        · exact L.segment_subset_carrier hadj' (by simpa using hze')
  have hsub2 : L.carrier ⊆ L'.carrier := by
    intro z hz; rcases hz with hzv | hze
    · exact L'.vertex_mem_carrier ⟨z, Finset.mem_insert_of_mem hzv⟩
    · rw [Set.mem_iUnion₂] at hze; obtain ⟨e, he, hze⟩ := hze
      induction e using Sym2.ind with | _ a b =>
        have hadj := (SimpleGraph.mem_edgeSet L.graph).mp (SimpleGraph.mem_edgeFinset.mp he)
        by_cases he₀ : s(a, b) = e₀.1
        · have hzuv : z ∈ segment ℝ u.1 v.1 := by
            have hlift : Sym2.lift ⟨fun x y ↦ segment ℝ x.1 y.1, fun _ _ ↦ segment_symm ℝ _ _⟩
                s(a, b) = segment ℝ u.1 v.1 := by
              rw [he₀, ← L.sym2_edgeSrc_edgeTgt e₀]; rfl
            exact hlift ▸ hze
          rw [← hunion] at hzuv
          have hadj_up : L'.graph.Adj ⟨u.1, Finset.mem_insert_of_mem u.2⟩
              ⟨p.1, Finset.mem_insert_self _ _⟩ := Or.inl (Or.inl rfl)
          have hadj_pv : L'.graph.Adj ⟨p.1, Finset.mem_insert_self _ _⟩
              ⟨v.1, Finset.mem_insert_of_mem v.2⟩ := Or.inl (Or.inr rfl)
          rcases hzuv with hzl | hzr
          · exact L'.segment_subset_carrier hadj_up hzl
          · exact L'.segment_subset_carrier hadj_pv hzr
        · have hadj' : L'.graph.Adj ⟨a.1, Finset.mem_insert_of_mem a.2⟩
              ⟨b.1, Finset.mem_insert_of_mem b.2⟩ := Or.inr ⟨a.2, b.2, hadj, he₀⟩
          exact L'.segment_subset_carrier hadj' (by simpa using hze)
  exact Set.Subset.antisymm hsub1 hsub2

/-! ### 3. Edge Equivalence and Tree Preservation under Subdivision -/

/-- Canonical edge bijection between `({e ≠ subdivEdge} ⊕ Fin 2)` and the edges of
`L.subdivide p hp`. -/
def subdivEdgeEquiv (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    ({ e : L.graph.edgeFinset // e ≠ subdivEdge L p hp } ⊕ Fin 2) ≃
      (L.subdivide p hp).graph.edgeFinset := by
  let L' := L.subdivide p hp
  let e₀ := subdivEdge L p hp
  let u : L'.vertices := ⟨(L.edgeSrc e₀).1, Finset.mem_insert_of_mem (L.edgeSrc e₀).2⟩
  let v : L'.vertices := ⟨(L.edgeTgt e₀).1, Finset.mem_insert_of_mem (L.edgeTgt e₀).2⟩
  let pv : L'.vertices := ⟨p.1, Finset.mem_insert_self _ _⟩
  let liftE : { e : L.graph.edgeFinset // e ≠ e₀ } → L'.graph.edgeFinset := fun ⟨e, hne⟩ ↦
    ⟨s(⟨(L.edgeSrc e).1, Finset.mem_insert_of_mem (L.edgeSrc e).2⟩,
       ⟨(L.edgeTgt e).1, Finset.mem_insert_of_mem (L.edgeTgt e).2⟩),
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet L'.graph).mpr (Or.inr
        ⟨(L.edgeSrc e).2, (L.edgeTgt e).2, L.edge_adj e, by
          simpa [L.sym2_edgeSrc_edgeTgt e] using fun h ↦ hne (Subtype.ext h)⟩))⟩
  let eL : L'.graph.edgeFinset := ⟨s(u, pv), SimpleGraph.mem_edgeFinset.mpr
    ((SimpleGraph.mem_edgeSet L'.graph).mpr (Or.inl (Or.inl rfl)))⟩
  let eR : L'.graph.edgeFinset := ⟨s(pv, v), SimpleGraph.mem_edgeFinset.mpr
    ((SimpleGraph.mem_edgeSet L'.graph).mpr (Or.inl (Or.inr rfl)))⟩
  refine Equiv.ofBijective
    (Sum.elim liftE fun k ↦ if k = 0 then eL else eR) ⟨?_, ?_⟩
  · have hLR : eL ≠ eR := fun h ↦ by
      have hm := congrArg (fun x : L'.graph.edgeFinset ↦ u ∈ x.1) h
      have hu_l : u ∈ eL.1 := Sym2.mem_mk_left u pv
      rw [hm] at hu_l
      rcases Sym2.mem_iff.mp hu_l with hup | huv
      · exact hp (congrArg (fun w : L'.vertices ↦ w.1) hup ▸ (L.edgeSrc e₀).2)
      · exact L.edgeSrc_ne_edgeTgt e₀
          (Subtype.ext (congrArg (fun w : L'.vertices ↦ w.1) huv))
    have hL_not : ∀ a, liftE a ≠ eL := fun a h ↦ by
      have hm := congrArg (fun x : L'.graph.edgeFinset ↦ pv ∈ x.1) h
      have hp_r : pv ∈ eL.1 := Sym2.mem_mk_right u pv
      rw [← hm] at hp_r
      rcases Sym2.mem_iff.mp hp_r with hpu | hpv
      · exact hp (congrArg (fun w : L'.vertices ↦ w.1) hpu.symm ▸ (L.edgeSrc a.1).2)
      · exact hp (congrArg (fun w : L'.vertices ↦ w.1) hpv.symm ▸ (L.edgeTgt a.1).2)
    have hR_not : ∀ a, liftE a ≠ eR := fun a h ↦ by
      have hm := congrArg (fun x : L'.graph.edgeFinset ↦ pv ∈ x.1) h
      have hp_l : pv ∈ eR.1 := Sym2.mem_mk_left pv v
      rw [← hm] at hp_l
      rcases Sym2.mem_iff.mp hp_l with hpu | hpv
      · exact hp (congrArg (fun w : L'.vertices ↦ w.1) hpu.symm ▸ (L.edgeSrc a.1).2)
      · exact hp (congrArg (fun w : L'.vertices ↦ w.1) hpv.symm ▸ (L.edgeTgt a.1).2)
    rintro (a | k) (b | l) hab
    · congr 1; apply Subtype.ext; apply Subtype.ext
      have hm : (liftE a).1 = (liftE b).1 := congrArg Subtype.val hab
      rw [← L.sym2_edgeSrc_edgeTgt a.1, ← L.sym2_edgeSrc_edgeTgt b.1]
      rcases Sym2.eq_iff.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs : L.edgeSrc a.1 = L.edgeSrc b.1 :=
          Subtype.ext (congrArg (fun w : L'.vertices ↦ w.1) h1)
        have ht : L.edgeTgt a.1 = L.edgeTgt b.1 :=
          Subtype.ext (congrArg (fun w : L'.vertices ↦ w.1) h2)
        rw [hs, ht]
      · have hs : L.edgeSrc a.1 = L.edgeTgt b.1 :=
          Subtype.ext (congrArg (fun w : L'.vertices ↦ w.1) h1)
        have ht : L.edgeTgt a.1 = L.edgeSrc b.1 :=
          Subtype.ext (congrArg (fun w : L'.vertices ↦ w.1) h2)
        rw [hs, ht, Sym2.eq_swap]
    · fin_cases l <;> [exact absurd hab (hL_not a); exact absurd hab (hR_not a)]
    · fin_cases k <;> [exact absurd hab.symm (hL_not b); exact absurd hab.symm (hR_not b)]
    · fin_cases k <;> fin_cases l <;> first | rfl | exact absurd hab hLR | exact absurd hab.symm hLR
  · rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      have hadj := (SimpleGraph.mem_edgeSet L'.graph).mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases mem_subdivideGraph_edge_cases L p hp hadj with ⟨hs, _⟩ | ⟨hs, _⟩ |
          ⟨ha, hb, hadj', hne'⟩
      · refine ⟨Sum.inr 0, Subtype.ext ?_⟩
        change s(u, pv) = s(a, b)
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show a = u from Subtype.ext h1, show b = pv from Subtype.ext h2]
        · rw [show a = pv from Subtype.ext h1, show b = u from Subtype.ext h2, Sym2.eq_swap]
      · refine ⟨Sum.inr 1, Subtype.ext ?_⟩
        change s(pv, v) = s(a, b)
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show a = pv from Subtype.ext h1, show b = v from Subtype.ext h2]
        · rw [show a = v from Subtype.ext h1, show b = pv from Subtype.ext h2, Sym2.eq_swap]
      · let e_orig : L.graph.edgeFinset := ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩),
          SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet L.graph).mpr hadj')⟩
        have hne_o : e_orig ≠ e₀ := fun h ↦ hne' (congrArg Subtype.val h)
        refine ⟨Sum.inl ⟨e_orig, hne_o⟩, Subtype.ext ?_⟩
        change s(⟨(L.edgeSrc e_orig).1, Finset.mem_insert_of_mem (L.edgeSrc e_orig).2⟩,
            ⟨(L.edgeTgt e_orig).1, Finset.mem_insert_of_mem (L.edgeTgt e_orig).2⟩) = s(a, b)
        have hpair : s(L.edgeSrc e_orig, L.edgeTgt e_orig) = s(⟨a.1, ha⟩, ⟨b.1, hb⟩) :=
          L.sym2_edgeSrc_edgeTgt e_orig
        rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show (⟨(L.edgeSrc e_orig).1, Finset.mem_insert_of_mem (L.edgeSrc e_orig).2⟩ :
              L'.vertices) = a from Subtype.ext (congrArg (fun w : L.vertices ↦ w.1) h1),
            show (⟨(L.edgeTgt e_orig).1, Finset.mem_insert_of_mem (L.edgeTgt e_orig).2⟩ :
              L'.vertices) = b from Subtype.ext (congrArg (fun w : L.vertices ↦ w.1) h2)]
        · rw [show (⟨(L.edgeSrc e_orig).1, Finset.mem_insert_of_mem (L.edgeSrc e_orig).2⟩ :
              L'.vertices) = b from Subtype.ext (congrArg (fun w : L.vertices ↦ w.1) h1),
            show (⟨(L.edgeTgt e_orig).1, Finset.mem_insert_of_mem (L.edgeTgt e_orig).2⟩ :
              L'.vertices) = a from Subtype.ext (congrArg (fun w : L.vertices ↦ w.1) h2),
            Sym2.eq_swap]

/-- Subdividing an edge of a tree produces a tree. -/
theorem subdivide_isTree (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (ht : L.graph.IsTree) :
    (L.subdivide p hp).graph.IsTree := by
  let L' := L.subdivide p hp
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨L'.connected, ?_⟩
  have he_card : L'.graph.edgeFinset.card = L.graph.edgeFinset.card + 1 := by
    have heq := Fintype.card_congr (subdivEdgeEquiv L p hp)
    rw [Fintype.card_sum, Fintype.card_fin] at heq
    have hopt := Fintype.card_congr (Equiv.optionSubtypeNe (subdivEdge L p hp))
    rw [Fintype.card_option, Fintype.card_coe] at hopt
    rw [Fintype.card_coe] at heq
    change _ = L'.graph.edgeFinset.card at heq
    omega
  have hv_card : L'.vertices.card = L.vertices.card + 1 := by
    change (insert p.1 L.vertices).card = L.vertices.card + 1
    exact Finset.card_insert_of_notMem hp
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    Nat.card_eq_fintype_card, Fintype.card_coe]
  change L'.graph.edgeFinset.card + 1 = L'.vertices.card
  rw [hv_card, he_card]
  have h0 := ht.card_edgeFinset
  rw [Fintype.card_coe] at h0
  omega

end LinearNetwork

end Papers.arxiv_2602_15328

end
