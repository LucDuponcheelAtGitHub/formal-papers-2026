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

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import Papers.arxiv_2602_15328.NetworkSubdivision

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Metric Space Structure, Tree Geodesic Coincidence, and Isotropic Kernels

Establishes the full metric-space properties of `LinearNetwork.resistanceMetric`, defines the
intrinsic shortest-path `geodesicDist` across the continuum `L.Point` and proves its invariance
under edge subdivision, shows that `resistanceMetric` and `geodesicDist` coincide on every tree
linear network (`SimpleGraph.IsTree`), and proves conditional negative definiteness and completely
monotone isotropic positive semidefiniteness (Anderes–Møller–Rasmussen 2020, Section 2).

## Main declarations

* `LinearNetwork.resistanceMetric_pos_of_ne`, `LinearNetwork.resistanceMetric_eq_zero_iff`,
  `LinearNetwork.resistanceMetric_triangle`, `LinearNetwork.resistanceMetricSpace`:
  strict positivity, identity of indiscernibles, triangle inequality, and `MetricSpace L.Point`
  (activated on demand via `open scoped LinearNetworkResistance`).
* `LinearNetwork.walkLen`, `LinearNetwork.geodesicVertexDist`, `LinearNetwork.geodesicDist`,
  `LinearNetwork.subdivide_geodesicVertexDist`, `LinearNetwork.geodesicDist_vertex`:
  intrinsic shortest-path geodesic distance on `L.vertices` and `L.Point`.
* `LinearNetwork.effectiveResistance_eq_dist_of_isBridge`,
  `LinearNetwork.effectiveResistance_eq_walkLen_of_isTree`,
  `LinearNetwork.resistanceMetric_eq_geodesicDist_of_isTree`:
  coincidence of resistance and geodesic metrics on trees.
* `LinearNetwork.isConditionallyNegDef_resistanceMetric`,
  `LinearNetwork.posSemidef_comp_resistanceMetric`:
  conditional negative definiteness of `resistanceMetric` and positive semidefiniteness of
  completely monotone compositions `φ(d_R(s, t))`.

## Source correspondence

Section 2 (`\label{sec:preliminaries}`, lines 280–289: metric axioms, tree coincidence with
geodesic distance, and completely monotone isotropic kernels) of Alfredo Alegría,
*Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_15328

open ElectricalNetwork MeasureTheory ProbabilityTheory
open scoped Matrix LinearNetwork

namespace LinearNetwork

/-! ### 1. Metric Space Structure of `resistanceMetric` -/

/-- Strict positivity of `resistanceMetric` for distinct points `s ≠ t`. -/
theorem resistanceMetric_pos_of_ne (L : LinearNetwork) {s t : L.Point} (hst : s ≠ t) :
    0 < L.resistanceMetric s t := by
  obtain ⟨L', u, v, hu, hv, _, _, hres⟩ := L.resistanceMetric_eq_subdivision_effectiveResistance s t
  have huv : u ≠ v := fun h ↦ hst (Subtype.ext (hu.symm.trans ((congrArg Subtype.val h).trans hv)))
  rw [hres]
  exact L'.resistorNetwork.effectiveResistance_pos_of_ne_of_reachable huv
    (L'.resistorNetwork_connected.preconnected u v)

/-- `L.resistanceMetric s t = 0` if and only if `s = t`. -/
@[simp, grind =]
theorem resistanceMetric_eq_zero_iff (L : LinearNetwork) (s t : L.Point) :
    L.resistanceMetric s t = 0 ↔ s = t := by
  constructor
  · intro h0
    by_contra hne
    exact (L.resistanceMetric_pos_of_ne hne).ne' h0
  · rintro rfl; exact L.resistanceMetric_self s

/-- **Triangle inequality for `LinearNetwork.resistanceMetric`:** reduced via finite-point edge
subdivision (`exists_subdivision_finset {s, t, w}`) to the discrete harmonic-potential triangle
inequality `resistorNetwork_effectiveResistance_triangle`. -/
theorem resistanceMetric_triangle (L : LinearNetwork) (s t w : L.Point) :
    L.resistanceMetric s w ≤ L.resistanceMetric s t + L.resistanceMetric t w := by
  obtain ⟨L', hcar, _, hS, _, hres⟩ := L.exists_subdivision_finset {s, t, w}
  let vs : L'.vertices := ⟨s.1, hS s (by simp)⟩
  let vt : L'.vertices := ⟨t.1, hS t (by simp)⟩
  let vw : L'.vertices := ⟨w.1, hS w (by simp)⟩
  have hsw : L.resistanceMetric s w = L'.resistorNetwork.effectiveResistance vs vw := by
    rw [← hres s w]; exact L'.resistanceMetric_vertex vs vw
  have hst : L.resistanceMetric s t = L'.resistorNetwork.effectiveResistance vs vt := by
    rw [← hres s t]; exact L'.resistanceMetric_vertex vs vt
  have htw : L.resistanceMetric t w = L'.resistorNetwork.effectiveResistance vt vw := by
    rw [← hres t w]; exact L'.resistanceMetric_vertex vt vw
  rw [hsw, hst, htw]
  exact resistorNetwork_effectiveResistance_triangle L'.resistorNetwork
    L'.resistorNetwork_connected vs vt vw

/-- Canonical `MetricSpace` structure on `L.Point` induced by `L.resistanceMetric`.
Kept as an explicit `def` (with `scoped[LinearNetworkResistance]` opt-in instance) so subtype
Euclidean distance `dist s.1 t.1` is never shadowed inside `LinearNetwork` geometry proofs. -/
@[instance_reducible]
def resistanceMetricSpace (L : LinearNetwork) : MetricSpace L.Point where
  dist := L.resistanceMetric
  dist_self := L.resistanceMetric_self
  dist_comm := L.resistanceMetric_symm
  dist_triangle := L.resistanceMetric_triangle
  eq_of_dist_eq_zero h := (L.resistanceMetric_eq_zero_iff _ _).mp h

scoped[LinearNetworkResistance] attribute [instance]
  Papers.arxiv_2602_15328.LinearNetwork.resistanceMetricSpace

/-! ### 2. Intrinsic Geodesic Distance and Invariance under Subdivision -/

/-- Euclidean arc length of a graph walk on `L.vertices`. -/
def walkLen (L : LinearNetwork) : ∀ {u v : L.vertices}, L.graph.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ _ rest => dist a.1 b.1 + L.walkLen rest

@[simp, grind =]
theorem walkLen_nil (L : LinearNetwork) (u : L.vertices) :
    L.walkLen (SimpleGraph.Walk.nil : L.graph.Walk u u) = 0 := by rfl

@[simp, grind =]
theorem walkLen_cons (L : LinearNetwork) {a b c : L.vertices} (hab : L.graph.Adj a b)
    (rest : L.graph.Walk b c) :
    L.walkLen (SimpleGraph.Walk.cons hab rest) = dist a.1 b.1 + L.walkLen rest := by rfl

theorem walkLen_nonneg (L : LinearNetwork) {u v : L.vertices} (w : L.graph.Walk u v) :
    0 ≤ L.walkLen w := by
  induction w with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg dist_nonneg ih

theorem walkLen_append (L : LinearNetwork) {u v z : L.vertices} (w₁ : L.graph.Walk u v)
    (w₂ : L.graph.Walk v z) :
    L.walkLen (w₁.append w₂) = L.walkLen w₁ + L.walkLen w₂ := by
  induction w₁ with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

theorem walkLen_reverse (L : LinearNetwork) {u v : L.vertices} (w : L.graph.Walk u v) :
    L.walkLen w.reverse = L.walkLen w := by
  induction w with
  | nil => simp
  | @cons a b c hab rest ih =>
    rw [SimpleGraph.Walk.reverse_cons, L.walkLen_append, ih, L.walkLen_cons]
    simp [dist_comm, add_comm]

/-- Shortest-path (geodesic) distance between vertices `u, v : L.vertices`. -/
def geodesicVertexDist (L : LinearNetwork) (u v : L.vertices) : ℝ :=
  sInf (Set.range (L.walkLen (u := u) (v := v)))

/-- Definitional expansion of `LinearNetwork.geodesicVertexDist`. -/
theorem geodesicVertexDist_def (L : LinearNetwork) (u v : L.vertices) :
    L.geodesicVertexDist u v = sInf (Set.range (L.walkLen (u := u) (v := v))) := by rfl

theorem geodesicVertexDist_nonneg (L : LinearNetwork) (u v : L.vertices) :
    0 ≤ L.geodesicVertexDist u v := by
  obtain ⟨w⟩ := L.connected.preconnected u v
  exact le_csInf ⟨L.walkLen w, w, rfl⟩ (by rintro _ ⟨w', rfl⟩; exact L.walkLen_nonneg w')

theorem geodesicVertexDist_le_walkLen (L : LinearNetwork) {u v : L.vertices}
    (w : L.graph.Walk u v) :
    L.geodesicVertexDist u v ≤ L.walkLen w :=
  csInf_le ⟨0, by rintro _ ⟨w', rfl⟩; exact L.walkLen_nonneg w'⟩ ⟨w, rfl⟩

@[simp, grind =]
theorem geodesicVertexDist_self (L : LinearNetwork) (u : L.vertices) :
    L.geodesicVertexDist u u = 0 :=
  le_antisymm (by simpa using L.geodesicVertexDist_le_walkLen .nil)
    (L.geodesicVertexDist_nonneg u u)

theorem geodesicVertexDist_symm (L : LinearNetwork) (u v : L.vertices) :
    L.geodesicVertexDist u v = L.geodesicVertexDist v u := by
  have hsub : ∀ (M : LinearNetwork) (a b : M.vertices),
      M.geodesicVertexDist b a ≤ M.geodesicVertexDist a b := fun M a b ↦ by
    obtain ⟨w⟩ := M.connected.preconnected a b
    refine le_csInf ⟨M.walkLen w, w, rfl⟩ ?_
    rintro _ ⟨w', rfl⟩
    rw [← M.walkLen_reverse w']
    exact M.geodesicVertexDist_le_walkLen w'.reverse
  exact le_antisymm (hsub L v u) (hsub L u v)

/-- Subdividing an edge at `p` preserves Euclidean collinear distance `dist u p + dist p v =
dist u v`. -/
private lemma dist_add_dist_of_subdivEdge (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    dist (L.edgeSrc (subdivEdge L p hp)).1 p.1 +
      dist p.1 (L.edgeTgt (subdivEdge L p hp)).1 =
      dist (L.edgeSrc (subdivEdge L p hp)).1 (L.edgeTgt (subdivEdge L p hp)).1 := by
  set e₀ := subdivEdge L p hp
  set u := L.edgeSrc e₀
  set v := L.edgeTgt e₀
  set θ := L.segParam e₀ p
  have hθ := subdivEdge_param_mem_Ioo L p hp
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
  have hline : AffineMap.lineMap u.1 v.1 θ = p.1 :=
    lineMap_of_segParam L e₀ (openSegment_subset_segment ℝ _ _ (subdivEdge_spec L p hp).1)
  have h1 : dist u.1 p.1 = θ * dist u.1 v.1 := by
    rw [← hline, AffineMap.lineMap_apply_module, dist_eq_norm,
      show u.1 - ((1 - θ) • u.1 + θ • v.1) = θ • (u.1 - v.1) by
        simp only [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hθ.1.le, ← dist_eq_norm]
  have h2 : dist p.1 v.1 = (1 - θ) * dist u.1 v.1 := by
    rw [← hline, AffineMap.lineMap_apply_module, dist_eq_norm,
      show ((1 - θ) • u.1 + θ • v.1) - v.1 = (1 - θ) • (u.1 - v.1) by
        simp only [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg h1θ, ← dist_eq_norm]
  rw [h1, h2]; ring

/-- Lifting a walk in `L` to `L.subdivide p hp` preserves `walkLen`. -/
private lemma exists_lift_walk_eq_walkLen (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) {a b : L.vertices}
    (w : L.graph.Walk a b) :
    ∃ w' : (L.subdivide p hp).graph.Walk (subdivLiftVertex L p hp a) (subdivLiftVertex L p hp b),
      (L.subdivide p hp).walkLen w' = L.walkLen w := by
  set e₀ := subdivEdge L p hp
  set u := L.edgeSrc e₀
  set v := L.edgeTgt e₀
  have hcol : dist u.1 p.1 + dist p.1 v.1 = dist u.1 v.1 := dist_add_dist_of_subdivEdge L p hp
  have hadj_up : (L.subdivide p hp).graph.Adj (subdivLiftVertex L p hp u)
      (subdivNewVertex L p hp) := Or.inl (Or.inl rfl)
  have hadj_pv : (L.subdivide p hp).graph.Adj (subdivNewVertex L p hp)
      (subdivLiftVertex L p hp v) := Or.inl (Or.inr rfl)
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z hxy rest ih =>
    obtain ⟨w', hw'⟩ := ih
    by_cases he : s(x, y) = e₀.1
    · have he' : s(x, y) = s(u, v) := by rw [he, L.sym2_edgeSrc_edgeTgt e₀]
      rcases Sym2.eq_iff.mp he' with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · subst hx; subst hy
        refine ⟨.cons hadj_up (.cons hadj_pv w'), ?_⟩
        rw [walkLen_cons, walkLen_cons, walkLen_cons, subdivLiftVertex_coe, subdivNewVertex_coe,
          subdivLiftVertex_coe, hw', ← add_assoc, hcol]
      · subst hx; subst hy
        refine ⟨.cons hadj_pv.symm (.cons hadj_up.symm w'), ?_⟩
        rw [walkLen_cons, walkLen_cons, walkLen_cons, subdivLiftVertex_coe, subdivNewVertex_coe,
          subdivLiftVertex_coe, hw', dist_comm v.1 p.1, dist_comm p.1 u.1, ← add_assoc,
          add_comm (dist p.1 v.1), hcol, dist_comm u.1 v.1]
    · have hadj' : (L.subdivide p hp).graph.Adj (subdivLiftVertex L p hp x)
          (subdivLiftVertex L p hp y) := Or.inr ⟨x.2, y.2, hxy, he⟩
      refine ⟨.cons hadj' w', ?_⟩
      rw [walkLen_cons, walkLen_cons, subdivLiftVertex_coe, subdivLiftVertex_coe, hw']

/-- Contracting a walk in `L.subdivide p hp` between lifted vertices yields a walk in `L` of no
greater Euclidean length. -/
private lemma exists_contract_walk_le_walkLen (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ (n : ℕ) {x y : (L.subdivide p hp).vertices}
      (w' : (L.subdivide p hp).graph.Walk x y) {a b : L.vertices},
      x = subdivLiftVertex L p hp a → y = subdivLiftVertex L p hp b →
      w'.length = n → ∃ w : L.graph.Walk a b, L.walkLen w ≤ (L.subdivide p hp).walkLen w' := by
  set e₀ := subdivEdge L p hp
  set u := L.edgeSrc e₀
  set v := L.edgeTgt e₀
  have hcol : dist u.1 p.1 + dist p.1 v.1 = dist u.1 v.1 := dist_add_dist_of_subdivEdge L p hp
  have huv_adj : L.graph.Adj u v := L.edge_adj e₀
  have hstep_pv : ∀ z : (L.subdivide p hp).vertices,
      (L.subdivide p hp).graph.Adj (subdivNewVertex L p hp) z →
      z = subdivLiftVertex L p hp u ∨ z = subdivLiftVertex L p hp v := fun z hz ↦ by
    rcases (subdivideGraph_adj L p hp (subdivNewVertex L p hp) z).mp hz with (h | h) | ⟨hpv, _⟩
    · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact absurd ((subdivNewVertex_coe L p hp ▸ ha) ▸ u.2) hp
      · exact Or.inl (Subtype.ext hb)
    · rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact Or.inr (Subtype.ext hb)
      · exact absurd ((subdivNewVertex_coe L p hp ▸ ha) ▸ v.2) hp
    · exact absurd hpv hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y w' a b hx hy hlen
    cases w' with
    | nil =>
      have hab : a = b := subdivLiftVertex_injective L p hp (hx.symm.trans hy)
      subst hab; exact ⟨.nil, le_rfl⟩
    | @cons _ mid _ hxy rest =>
      rcases Finset.mem_insert.mp mid.2 with hyp | hyv
      · have hmid : mid = subdivNewVertex L p hp := Subtype.ext hyp
        subst hmid
        have ha_uv : a = u ∨ a = v := by
          rcases hstep_pv x hxy.symm with h | h <;>
            [exact Or.inl (subdivLiftVertex_injective L p hp (hx.symm.trans h));
             exact Or.inr (subdivLiftVertex_injective L p hp (hx.symm.trans h))]
        cases rest with
        | nil => exact absurd hy.symm (subdivLiftVertex_ne_subdivNewVertex L p hp b)
        | @cons _ z _ hyz rest₂ =>
          have hlt₂ : rest₂.length < n := by
            rw [← hlen, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]; omega
          have hd1 : 0 ≤ dist x.1 (subdivNewVertex L p hp).1 := dist_nonneg
          have hd2 : 0 ≤ dist (subdivNewVertex L p hp).1 z.1 := dist_nonneg
          rcases hstep_pv z hyz with hz | hz
          · obtain ⟨w₀, hw₀⟩ := ih rest₂.length hlt₂ rest₂ hz hy rfl
            have hz1 : z.1 = u.1 := by rw [hz]; exact subdivLiftVertex_coe L p hp u
            rcases ha_uv with rfl | rfl
            · refine ⟨w₀, ?_⟩
              simp only [walkLen_cons]
              linarith
            · refine ⟨.cons huv_adj.symm w₀, ?_⟩
              have hx1 : x.1 = v.1 := by rw [hx]; exact subdivLiftVertex_coe L p hp v
              simp only [walkLen_cons]
              rw [hx1, hz1, subdivNewVertex_coe, dist_comm v.1 u.1, ← hcol, dist_comm v.1 p.1,
                dist_comm p.1 u.1]
              linarith
          · obtain ⟨w₀, hw₀⟩ := ih rest₂.length hlt₂ rest₂ hz hy rfl
            have hz1 : z.1 = v.1 := by rw [hz]; exact subdivLiftVertex_coe L p hp v
            rcases ha_uv with rfl | rfl
            · refine ⟨.cons huv_adj w₀, ?_⟩
              have hx1 : x.1 = u.1 := by rw [hx]; exact subdivLiftVertex_coe L p hp u
              simp only [walkLen_cons]
              rw [hx1, hz1, subdivNewVertex_coe, ← hcol]
              linarith
            · refine ⟨w₀, ?_⟩
              simp only [walkLen_cons]
              linarith
      · let y₀ : L.vertices := ⟨mid.1, hyv⟩
        have hmid_eq : mid = subdivLiftVertex L p hp y₀ := rfl
        have hadj_ay : L.graph.Adj a y₀ := by
          rw [hx] at hxy
          rcases (subdivideGraph_adj L p hp (subdivLiftVertex L p hp a) mid).mp hxy with
            (h | h) | ⟨_, _, hadj, _⟩
          · rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
            · exact absurd (hb.symm ▸ hyv) hp
            · exact absurd (ha.symm ▸ a.2) hp
          · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
            · exact absurd (ha.symm ▸ a.2) hp
            · exact absurd (hb.symm ▸ hyv) hp
          · exact hadj
        have hlt₁ : rest.length < n := by
          rw [← hlen, SimpleGraph.Walk.length_cons]; omega
        obtain ⟨w₀, hw₀⟩ := ih rest.length hlt₁ rest hmid_eq hy rfl
        refine ⟨.cons hadj_ay w₀, ?_⟩
        have hx1 : x.1 = a.1 := by rw [hx]; exact subdivLiftVertex_coe L p hp a
        have hmid1 : mid.1 = y₀.1 := rfl
        simp only [walkLen_cons]
        rw [hx1, hmid1]
        linarith

/-- **One-point edge subdivision preserves shortest-path geodesic vertex distance.** -/
theorem subdivide_geodesicVertexDist (L : LinearNetwork) (p : L.Point)
    (hp : p.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (a b : L.vertices) :
    (L.subdivide p hp).geodesicVertexDist (subdivLiftVertex L p hp a)
        (subdivLiftVertex L p hp b) =
      L.geodesicVertexDist a b := by
  obtain ⟨w₀⟩ := L.connected.preconnected a b
  obtain ⟨w₀', _⟩ := exists_lift_walk_eq_walkLen L p hp w₀
  apply le_antisymm
  · refine le_csInf ⟨L.walkLen w₀, w₀, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', hw'⟩ := exists_lift_walk_eq_walkLen L p hp w
    rw [← hw']
    exact (L.subdivide p hp).geodesicVertexDist_le_walkLen w'
  · refine le_csInf ⟨(L.subdivide p hp).walkLen w₀', w₀', rfl⟩ ?_
    rintro _ ⟨w', rfl⟩
    obtain ⟨w, hw⟩ := exists_contract_walk_le_walkLen L p hp w'.length w' rfl rfl rfl
    exact (L.geodesicVertexDist_le_walkLen w).trans hw

/-- Intrinsic continuum shortest-path (geodesic) distance `L.geodesicDist s t` on `L.Point`. -/
def geodesicDist (L : LinearNetwork) (s t : L.Point) : ℝ := by
  classical
  exact if hs : s.1 ∈ L.vertices then
    if ht : t.1 ∈ L.vertices then
      L.geodesicVertexDist ⟨s.1, hs⟩ ⟨t.1, ht⟩
    else
      (L.subdivide t ht).geodesicVertexDist
        (subdivLiftVertex L t ht ⟨s.1, hs⟩) (subdivNewVertex L t ht)
  else
    if ht : (subdivPoint L s hs t).1 ∈ (L.subdivide s hs).vertices then
      (L.subdivide s hs).geodesicVertexDist (subdivNewVertex L s hs)
        ⟨(subdivPoint L s hs t).1, ht⟩
    else
      ((L.subdivide s hs).subdivide (subdivPoint L s hs t) ht).geodesicVertexDist
        (subdivLiftVertex (L.subdivide s hs) (subdivPoint L s hs t) ht (subdivNewVertex L s hs))
        (subdivNewVertex (L.subdivide s hs) (subdivPoint L s hs t) ht)

/-- Nonnegativity of `LinearNetwork.geodesicDist`. -/
theorem geodesicDist_nonneg (L : LinearNetwork) (s t : L.Point) :
    0 ≤ L.geodesicDist s t := by
  classical
  rw [geodesicDist]
  by_cases hs : s.1 ∈ L.vertices
  · rw [dite_eq_left hs]
    by_cases ht : t.1 ∈ L.vertices
    · rw [dite_eq_left ht]; exact geodesicVertexDist_nonneg _ _ _
    · rw [dite_eq_right ht]; exact geodesicVertexDist_nonneg _ _ _
  · rw [dite_eq_right hs]
    by_cases ht : (subdivPoint L s hs t).1 ∈ (L.subdivide s hs).vertices
    · rw [dite_eq_left ht]; exact geodesicVertexDist_nonneg _ _ _
    · rw [dite_eq_right ht]; exact geodesicVertexDist_nonneg _ _ _

/-- `geodesicDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem geodesicDist_self (L : LinearNetwork) (s : L.Point) :
    L.geodesicDist s s = 0 := by
  classical
  rw [geodesicDist]
  by_cases hs : s.1 ∈ L.vertices
  · rw [dite_eq_left hs, dite_eq_left hs, geodesicVertexDist_self]
  · rw [dite_eq_right hs]
    have ht : (subdivPoint L s hs s).1 ∈ (L.subdivide s hs).vertices :=
      Finset.mem_insert_self s.1 L.vertices
    rw [dite_eq_left ht]
    have heq : (⟨(subdivPoint L s hs s).1, ht⟩ : (L.subdivide s hs).vertices) =
        subdivNewVertex L s hs := Subtype.ext rfl
    rw [heq, geodesicVertexDist_self]

/-- On vertices `u, v : L.vertices`, `geodesicDist` coincides with `geodesicVertexDist`. -/
@[simp, grind =]
theorem geodesicDist_vertex (L : LinearNetwork) (u v : L.vertices) :
    L.geodesicDist (L.vertex u) (L.vertex v) = L.geodesicVertexDist u v := by
  classical
  have hu : (L.vertex u).1 ∈ L.vertices := u.2
  have hv : (L.vertex v).1 ∈ L.vertices := v.2
  rw [geodesicDist, dite_eq_left hu, dite_eq_left hv]
  rfl

/-- Geodesic distance from a non-vertex point `s` to a vertex `L.vertex v`. -/
theorem geodesicDist_notMem_vertex (L : LinearNetwork) (s : L.Point)
    (hs : s.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) (v : L.vertices) :
    L.geodesicDist s (L.vertex v) =
      (L.subdivide s hs).geodesicVertexDist (subdivNewVertex L s hs)
        (subdivLiftVertex L s hs v) := by
  classical
  have hs' : s.1 ∉ L.vertices := hs
  have hv' : (subdivPoint L s hs' (L.vertex v)).1 ∈ (L.subdivide s hs').vertices :=
    Finset.mem_insert_of_mem v.2
  rw [geodesicDist, dite_eq_right hs', dite_eq_left hv']
  rfl

/-- Geodesic distance from a vertex `L.vertex v` to a non-vertex point `s`. -/
theorem geodesicDist_vertex_notMem (L : LinearNetwork) (v : L.vertices) (s : L.Point)
    (hs : s.1 ∉ (L.vertices : Set (EuclideanSpace ℝ (Fin 2)))) :
    L.geodesicDist (L.vertex v) s =
      (L.subdivide s hs).geodesicVertexDist (subdivLiftVertex L s hs v)
        (subdivNewVertex L s hs) := by
  classical
  have hv' : (L.vertex v).1 ∈ L.vertices := v.2
  have hs' : s.1 ∉ L.vertices := hs
  rw [geodesicDist, dite_eq_left hv', dite_eq_right hs']
  rfl

/-! ### 3. Coincidence of Resistance and Geodesic Distances on Trees -/

/-- Across a bridge edge `s(u, v)` of `L.graph`, discrete electrical `effectiveResistance u v`
equals the Euclidean edge length `dist u.1 v.1`. -/
theorem effectiveResistance_eq_dist_of_isBridge (L : LinearNetwork) {u v : L.vertices}
    (hadj : L.graph.Adj u v) (hbr : L.graph.IsBridge s(u, v)) :
    L.resistorNetwork.effectiveResistance u v = dist u.1 v.1 := by
  classical
  have huv : u ≠ v := hadj.ne
  have hdist_pos : 0 < dist u.1 v.1 := dist_pos.mpr fun h ↦ huv (Subtype.ext h)
  let H := L.graph.deleteEdges {s(u, v)}
  have hnot_reach : ¬ H.Reachable u v := SimpleGraph.isBridge_iff.mp hbr
  let φ : L.vertices → ℝ := fun x ↦ if H.Reachable u x then dist u.1 v.1 else 0
  have hconst : ∀ {a b : L.vertices}, L.graph.Adj a b → s(a, b) ≠ s(u, v) → φ a = φ b :=
    fun {a b} hab hne ↦ by
      have habH : H.Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hab, by simpa using hne⟩
      by_cases hua : H.Reachable u a
      · simp [φ, hua, hua.trans habH.reachable]
      · have hub : ¬ H.Reachable u b := fun h ↦ hua (h.trans habH.symm.reachable)
        simp [φ, hua, hub]
  have hφu : φ u = dist u.1 v.1 := by simp [φ]
  have hφv : φ v = 0 := by simp [φ, hnot_reach]
  have hunit : L.resistorNetwork.IsUnitPotential u v φ := by
    rw [L.resistorNetwork.isUnitPotential_iff_of_ne huv]
    refine ⟨?_, ?_, fun x hxu hxv ↦ ?_⟩
    · rw [ResistorNetwork.netCurrent_apply, Finset.sum_eq_single v]
      · rw [L.resistorNetwork_conductance, L.conductance_of_adj hadj, hφu, hφv, sub_zero,
          inv_mul_cancel₀ hdist_pos.ne']
      · intro y _ hyv
        by_cases h_adj : L.graph.Adj u y
        · have hne : s(u, y) ≠ s(u, v) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact hyv rfl
            · exact huv h1
          rw [hconst h_adj hne, sub_self, mul_zero]
        · rw [L.resistorNetwork_conductance, L.conductance_of_not_adj h_adj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ v) h
    · rw [ResistorNetwork.netCurrent_apply, Finset.sum_eq_single u]
      · rw [L.resistorNetwork_conductance, L.conductance_of_adj hadj.symm, dist_comm, hφv, hφu,
          zero_sub, mul_neg, inv_mul_cancel₀ hdist_pos.ne']
      · intro y _ hyu
        by_cases h_adj : L.graph.Adj v y
        · have hne : s(v, y) ≠ s(u, v) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact huv h1.symm
            · exact hyu rfl
          rw [hconst h_adj hne, sub_self, mul_zero]
        · rw [L.resistorNetwork_conductance, L.conductance_of_not_adj h_adj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ u) h
    · rw [ResistorNetwork.netCurrent_apply]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases h_adj : L.graph.Adj x y
      · have hne : s(x, y) ≠ s(u, v) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hxu rfl
          · exact hxv rfl
        rw [hconst h_adj hne, sub_self, mul_zero]
      · rw [L.resistorNetwork_conductance, L.conductance_of_not_adj h_adj, zero_mul]
  rw [L.resistorNetwork.effectiveResistance_eq_of_isUnitPotential hunit, hφu, hφv, sub_zero]

/-- On a tree linear network, discrete electrical `effectiveResistance u v` equals the Euclidean
length `walkLen p` of the unique simple path `p` from `u` to `v`. -/
theorem effectiveResistance_eq_walkLen_of_isTree (L : LinearNetwork) (htree : L.graph.IsTree)
    {u v : L.vertices} (p : L.graph.Walk u v) (hp : p.IsPath) :
    L.resistorNetwork.effectiveResistance u v = L.walkLen p := by
  classical
  induction p with
  | nil => simp
  | @cons a b c hab rest ih =>
    have hrest_path : rest.IsPath := hp.of_cons
    have ha_not_mem : a ∉ rest.support := (SimpleGraph.Walk.cons_isPath_iff hab rest).mp hp |>.2
    have hbr : L.graph.IsBridge s(a, b) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic hab
    let H := L.graph.deleteEdges {s(a, b)}
    have hnot_reach : ¬ H.Reachable a b := SimpleGraph.isBridge_iff.mp hbr
    have hbcH : H.Reachable b c := by
      have hnot_edge : s(a, b) ∉ rest.edges := fun he ↦
        ha_not_mem (rest.fst_mem_support_of_mem_edges he)
      exact (rest.transfer H fun e he ↦ by
        dsimp only [H]
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨rest.edges_subset_edgeSet he, fun h ↦ hnot_edge ((Set.mem_singleton_iff.mp h) ▸ he)⟩
      ).reachable
    have hnot_ac : ¬ H.Reachable a c := fun hac ↦ hnot_reach (hac.trans hbcH.symm)
    obtain ⟨φbc, hφbc⟩ := (L.resistorNetwork.exists_isUnitPotential_iff_reachable b c).mpr
      (L.resistorNetwork_connected.preconnected b c)
    let φ₁ : L.vertices → ℝ := fun x ↦ if H.Reachable a x then dist a.1 b.1 else 0
    have hconst₁ : ∀ {x y : L.vertices}, L.graph.Adj x y → s(x, y) ≠ s(a, b) → φ₁ x = φ₁ y :=
      fun {x y} hxy hne ↦ by
        have hxyH : H.Adj x y := by
          rw [SimpleGraph.deleteEdges_adj]; exact ⟨hxy, by simpa using hne⟩
        by_cases hax : H.Reachable a x
        · simp [φ₁, hax, hax.trans hxyH.reachable]
        · simp [φ₁, hax, show ¬ H.Reachable a y from fun hay ↦ hax (hay.trans hxyH.symm.reachable)]
    have hφ₁_unit : L.resistorNetwork.IsUnitPotential a b φ₁ := by
      have hab_ne : a ≠ b := hab.ne
      have hd_pos : 0 < dist a.1 b.1 := dist_pos.mpr fun h ↦ hab_ne (Subtype.ext h)
      rw [L.resistorNetwork.isUnitPotential_iff_of_ne hab_ne]
      refine ⟨?_, ?_, fun x hxa hxb ↦ ?_⟩
      · rw [ResistorNetwork.netCurrent_apply, Finset.sum_eq_single b]
        · simp [φ₁, hnot_reach, L.conductance_of_adj hab, inv_mul_cancel₀ hd_pos.ne']
        · intro y _ hyb
          by_cases h_adj : L.graph.Adj a y
          · rw [hconst₁ h_adj fun h ↦ by
              rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩ <;> [exact hyb rfl; exact hab_ne h1],
              sub_self, mul_zero]
          · rw [L.resistorNetwork_conductance, L.conductance_of_not_adj h_adj, zero_mul]
        · intro h; exact absurd (Finset.mem_univ b) h
      · rw [ResistorNetwork.netCurrent_apply, Finset.sum_eq_single a]
        · simp [φ₁, hnot_reach, L.conductance_of_adj hab.symm, dist_comm,
            inv_mul_cancel₀ hd_pos.ne']
        · intro y _ hya
          by_cases h_adj : L.graph.Adj b y
          · rw [hconst₁ h_adj fun h ↦ by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, rfl⟩ <;>
                [exact hab_ne h1.symm; exact hya rfl],
              sub_self, mul_zero]
          · rw [L.resistorNetwork_conductance, L.conductance_of_not_adj h_adj, zero_mul]
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [ResistorNetwork.netCurrent_apply]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases h_adj : L.graph.Adj x y
        · rw [hconst₁ h_adj fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hxa rfl; exact hxb rfl],
            sub_self, mul_zero]
        · rw [L.resistorNetwork_conductance, L.conductance_of_not_adj h_adj, zero_mul]
    have hφbc_ab : φbc a = φbc b := by
      let ψ : L.vertices → ℝ := fun x ↦ if H.Reachable a x then 1 else 0
      have hskew := L.resistorNetwork.ohmCurrent_skew φbc
      have htellegen := sum_mul_potential_diff_eq_sum_mul_flowDivergence hskew ψ
      have hrhs :
          ∑ x : L.vertices, ψ x * flowDivergence (L.resistorNetwork.ohmCurrent φbc) x = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          change ψ x * L.resistorNetwork.netCurrent φbc x = 0
          rw [hφbc x]
          by_cases hax : H.Reachable a x
          · have hxb : x ≠ b := fun h ↦ hnot_reach (h ▸ hax)
            have hxc : x ≠ c := fun h ↦ hnot_ac (h ▸ hax)
            rw [unitDemand_apply_of_ne hxb hxc, mul_zero]
          · simp [ψ, hax]
      have hlhs : (1 / 2 : ℝ) * ∑ x : L.vertices, ∑ y : L.vertices,
          L.resistorNetwork.ohmCurrent φbc x y * (ψ x - ψ y) =
          L.resistorNetwork.conductance a b * (φbc a - φbc b) := by
        have hpair : ∀ x y : L.vertices,
            L.resistorNetwork.ohmCurrent φbc x y * (ψ x - ψ y) =
              if x = a ∧ y = b then L.resistorNetwork.conductance a b * (φbc a - φbc b)
              else if x = b ∧ y = a then L.resistorNetwork.conductance a b * (φbc a - φbc b)
              else 0 := fun x y ↦ by
          by_cases h_adj : L.graph.Adj x y
          · by_cases he : s(x, y) = s(a, b)
            · rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · rw [hx, hy]
                simp [ψ, hnot_reach, ResistorNetwork.ohmCurrent_apply]
              · rw [hx, hy]
                have hba : b ≠ a := hab.ne.symm
                rw [ResistorNetwork.ohmCurrent_apply, L.resistorNetwork.conductance_symm b a]
                simp [ψ, hnot_reach, hba]
                ring
            · have hxyH : H.Adj x y := by
                rw [SimpleGraph.deleteEdges_adj]; exact ⟨h_adj, by simpa using he⟩
              have hψeq : ψ x = ψ y := by
                by_cases hax : H.Reachable a x
                · simp [ψ, hax, hax.trans hxyH.reachable]
                · simp [ψ, hax,
                    show ¬ H.Reachable a y from fun hay ↦ hax (hay.trans hxyH.symm.reachable)]
              have h1 : ¬ (x = a ∧ y = b) := fun ⟨rfl, rfl⟩ ↦ he rfl
              have h2 : ¬ (x = b ∧ y = a) := fun ⟨rfl, rfl⟩ ↦ he Sym2.eq_swap
              simp [hψeq, h1, h2]
          · have h1 : ¬ (x = a ∧ y = b) := fun ⟨rfl, rfl⟩ ↦ h_adj hab
            have h2 : ¬ (x = b ∧ y = a) := fun ⟨rfl, rfl⟩ ↦ h_adj hab.symm
            simp [ResistorNetwork.ohmCurrent_apply, L.conductance_of_not_adj h_adj, h1, h2]
        simp_rw [hpair]
        have hinner : ∀ x : L.vertices,
            (∑ y : L.vertices,
              if x = a ∧ y = b then L.resistorNetwork.conductance a b * (φbc a - φbc b)
              else if x = b ∧ y = a then L.resistorNetwork.conductance a b * (φbc a - φbc b)
              else 0) =
            (if x = a then L.resistorNetwork.conductance a b * (φbc a - φbc b) else 0) +
            (if x = b then L.resistorNetwork.conductance a b * (φbc a - φbc b) else 0) :=
          fun x ↦ by
            by_cases hxa : x = a
            · subst hxa
              rw [ite_eq_left rfl, ite_eq_right hab.ne, add_zero, Finset.sum_eq_single b]
              · simp
              · intro y _ hyb; simp [hyb, hab.ne]
              · intro h; exact absurd (Finset.mem_univ b) h
            · by_cases hxb : x = b
              · subst hxb
                rw [ite_eq_right hxa, ite_eq_left rfl, zero_add, Finset.sum_eq_single a]
                · simp [hxa]
                · intro y _ hya; simp [hxa, hya]
                · intro h; exact absurd (Finset.mem_univ a) h
              · simp [hxa, hxb]
        simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hlhs, hrhs] at htellegen
      have hc_pos : 0 < L.resistorNetwork.conductance a b := by
        rw [L.resistorNetwork_conductance, L.conductance_of_adj hab]
        exact inv_pos.mpr (dist_pos.mpr fun h ↦ hab.ne (Subtype.ext h))
      linarith [(mul_eq_zero.mp htellegen).resolve_left hc_pos.ne']
    have hsum_unit : L.resistorNetwork.IsUnitPotential a c (φ₁ + φbc) := fun x ↦ by
      have hlin := congrFun (L.resistorNetwork.laplacianLin.map_add φ₁ φbc) x
      simp only [ResistorNetwork.laplacianLin_apply, Pi.add_apply] at hlin
      rw [hlin, hφ₁_unit x, hφbc x, unitDemand_def, unitDemand_def, unitDemand_def]; ring
    rw [L.resistorNetwork.effectiveResistance_eq_of_isUnitPotential hsum_unit,
      L.walkLen_cons, ← ih hrest_path,
      L.resistorNetwork.effectiveResistance_eq_of_isUnitPotential hφbc]
    simp only [Pi.add_apply, φ₁, SimpleGraph.Reachable.rfl, ↓reduceIte, hnot_ac, hφbc_ab]
    ring

/-- On a tree linear network, `geodesicVertexDist u v` equals `effectiveResistance u v`. -/
theorem effectiveResistance_eq_geodesicVertexDist_of_isTree (L : LinearNetwork)
    (htree : L.graph.IsTree) (u v : L.vertices) :
    L.resistorNetwork.effectiveResistance u v = L.geodesicVertexDist u v := by
  obtain ⟨p, hp, huniq⟩ := htree.existsUnique_path u v
  rw [L.effectiveResistance_eq_walkLen_of_isTree htree p hp]
  apply le_antisymm
  · refine le_csInf ⟨L.walkLen p, p, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩
    have hbp : w.bypass.IsPath := w.bypass_isPath
    have heq : w.bypass = p := huniq w.bypass hbp
    rw [← heq]
    clear huniq heq hbp hp p
    induction w with
    | nil => simp [SimpleGraph.Walk.bypass]
    | @cons x y z hxy rest ihw =>
      rw [L.walkLen_cons, SimpleGraph.Walk.bypass]
      by_cases hmem : x ∈ rest.bypass.support
      · rw [dite_eq_left hmem]
        have hdecomp := SimpleGraph.Walk.take_spec rest.bypass hmem
        have hlen_decomp := L.walkLen_append (rest.bypass.takeUntil x hmem)
          (rest.bypass.dropUntil x hmem)
        rw [hdecomp] at hlen_decomp
        have hnn := L.walkLen_nonneg (rest.bypass.takeUntil x hmem)
        linarith [(dist_nonneg : 0 ≤ dist x.1 y.1)]
      · rw [dite_eq_right hmem, L.walkLen_cons]
        linarith
  · exact L.geodesicVertexDist_le_walkLen p

/-- **Coincidence of resistance and geodesic distances on trees** (Section 2, line 285): when
`L.graph.IsTree`, `L.resistanceMetric s t = L.geodesicDist s t` for all `s, t : L.Point`. -/
theorem resistanceMetric_eq_geodesicDist_of_isTree (L : LinearNetwork) (htree : L.graph.IsTree)
    (s t : L.Point) :
    L.resistanceMetric s t = L.geodesicDist s t := by
  classical
  rw [geodesicDist]
  by_cases hs : s.1 ∈ L.vertices
  · rw [dite_eq_left hs]
    by_cases ht : t.1 ∈ L.vertices
    · rw [dite_eq_left ht]
      have hres : L.resistanceMetric s t =
          L.resistanceMetric (L.vertex ⟨s.1, hs⟩) (L.vertex ⟨t.1, ht⟩) := rfl
      rw [hres, L.resistanceMetric_vertex,
        L.effectiveResistance_eq_geodesicVertexDist_of_isTree htree]
    · rw [dite_eq_right ht]
      let L₁ := L.subdivide t ht
      have ht₁ : L₁.graph.IsTree := L.subdivide_isTree t ht htree
      rw [← L₁.effectiveResistance_eq_geodesicVertexDist_of_isTree ht₁,
        ← L₁.resistanceMetric_vertex]
      exact (L.subdivide_resistanceMetric t ht s t).symm
  · rw [dite_eq_right hs]
    let L₁ := L.subdivide s hs
    have ht₁ : L₁.graph.IsTree := L.subdivide_isTree s hs htree
    let t₁ : L₁.Point := subdivPoint L s hs t
    by_cases ht : t₁.1 ∈ L₁.vertices
    · rw [dite_eq_left ht, ← L₁.effectiveResistance_eq_geodesicVertexDist_of_isTree ht₁,
        ← L₁.resistanceMetric_vertex]
      exact (L.subdivide_resistanceMetric s hs s t).symm
    · rw [dite_eq_right ht]
      let L₂ := L₁.subdivide t₁ ht
      have ht₂ : L₂.graph.IsTree := L₁.subdivide_isTree t₁ ht ht₁
      rw [← L₂.effectiveResistance_eq_geodesicVertexDist_of_isTree ht₂,
        ← L₂.resistanceMetric_vertex]
      exact ((L₁.subdivide_resistanceMetric t₁ ht (subdivPoint L s hs s) t₁).trans
        (L.subdivide_resistanceMetric s hs s t)).symm

/-! ### 4. Conditional Negative Definiteness and Isotropic Completely Monotone Kernels -/

/-- **Conditional negative definiteness of `LinearNetwork.resistanceMetric`:** proved directly
from its variogram representation `d_R(s, t) = E[(A(s) - A(t))²]` and the pointwise squared
difference kernel `(x, y) ↦ (x - y)²`. -/
theorem isConditionallyNegDef_resistanceMetric (L : LinearNetwork) :
    TauCeti.IsConditionallyNegDef L.resistanceMetric := by
  let vStar : L.vertices := L.connected.nonempty.some
  let P := auxMeasure L vStar
  have hgp := isGaussianProcess_auxGRF L vStar
  have hvar : ∀ s t : L.Point,
      L.resistanceMetric s t = ∫ ω, (auxGRF L s ω - auxGRF L t ω) ^ 2 ∂P := fun s t ↦ by
    rw [← variance_sub_auxGRF_eq_resistanceMetric L vStar s t,
      variance_eq_integral (hgp.hasGaussianLaw_fun_sub (s := s) (t := t)).aemeasurable]
    have hmean : ∫ ω, (auxGRF L s ω - auxGRF L t ω) ∂P = 0 := by
      rw [integral_sub (hgp.hasGaussianLaw_eval s).integrable
          (hgp.hasGaussianLaw_eval t).integrable,
        integral_auxGRF, integral_auxGRF, sub_zero]
    rw [hmean]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
  rw [TauCeti.isConditionallyNegDef_iff]
  refine ⟨L.resistanceMetric_symm, fun n x c hc ↦ ?_⟩
  have hint : ∀ i j : Fin n,
      Integrable (fun ω ↦ c i * c j * (auxGRF L (x i) ω - auxGRF L (x j) ω) ^ 2) P :=
    fun i j ↦ ((hgp.hasGaussianLaw_fun_sub (s := x i) (t := x j)).memLp_two.integrable_sq).const_mul
      (c i * c j)
  have hterm : ∀ i j : Fin n, c i * c j * L.resistanceMetric (x i) (x j) =
      ∫ ω, c i * c j * (auxGRF L (x i) ω - auxGRF L (x j) ω) ^ 2 ∂P := fun i j ↦ by
    rw [hvar, ← integral_const_mul]
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hint _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine integral_nonpos fun ω ↦ ?_
  exact (TauCeti.isConditionallyNegDef_sub_sq.comp (fun s : L.Point ↦ auxGRF L s ω)).fin_sum_nonpos
    x hc

/-- **Isotropic completely monotone covariance theorem on linear networks**
(Anderes–Møller–Rasmussen 2020; Section 2, line 288): for any function `φ : ℝ → ℝ` continuous on
`[0, ∞)` and completely monotone on `(0, ∞)` (`TauCeti.IsContinuousCompletelyMonotoneOnIoi φ`), the
kernel `(s, t) ↦ φ (L.resistanceMetric s t)` is positive semidefinite on `L.Point`. -/
theorem posSemidef_comp_resistanceMetric (L : LinearNetwork) {φ : ℝ → ℝ}
    (hφ : TauCeti.IsContinuousCompletelyMonotoneOnIoi φ) :
    Matrix.PosSemidef (fun s t : L.Point ↦ φ (L.resistanceMetric s t)) :=
  hφ.posSemidef_real_comp_isConditionallyNegDef L.isConditionallyNegDef_resistanceMetric
    L.resistanceMetric_nonneg

end LinearNetwork

end Papers.arxiv_2602_15328

end
