module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Meddaugh, Elyssa Stephens,
   "Shadowing and inverse shadowing in spaces retractable onto graphs", arXiv:2608.28845 (v2),
   https://arxiv.org/abs/2608.28845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.TopologicalGraph
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.UnitInterval

/-!
# Topological and Piecewise-Arc Helpers for Graphoid Perturbations

Helper lemmas for `arXiv:2608.28845v2` (*Shadowing and inverse shadowing in spaces retractable onto
graphs* by Jonathan Meddaugh and Elyssa Stephens), providing compact-open thickening in locally
connected metric spaces, affine interval reparametrizations, continuous arc bridging inside open
connected subsets of topological graphs, and finite disjoint closed-set piecewise gluing.

## Main declarations

- `Papers.arxiv_2608_28845.exists_open_connected_thickening`: open connected thickening of a
  compact connected subset inside an open neighborhood in a locally connected metric space.
- `Papers.arxiv_2608_28845.exists_continuous_bridge`: continuous path inside an open connected
  subset of a topological graph connecting two prescribed endpoints.
- `Papers.arxiv_2608_28845.exists_continuous_piecewise_chain`: continuous piecewise chaining of
  maps along a strictly increasing partition of `ℝ`.
- `Papers.arxiv_2608_28845.foldPiecewise_step`: continuity of finitely many disjoint closed-set
  overrides matching a base map on their frontiers.

## Source correspondence

- Compiled source: `Genericity_of_Shadowing_2-UpdatedforArxive.tex`
  (`arXiv:2608.28845v2`, Section 3, lines 210–286).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2608_28845

section CompactAndConnectedHelpers

open Set Function TopologicalSpace

/-- Positive metric separation between two nonempty disjoint compact subsets of a metric space. -/
lemma exists_pos_le_dist_of_isCompact_disjoint {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ :=
    (hA.prod hB).exists_isMinOn (hAne.prod hBne) continuous_dist.continuousOn
  exact ⟨dist a₀ b₀, dist_pos.mpr (hdisj.ne_of_mem ha₀ hb₀),
    fun a ha b hb ↦ hmin (mk_mem_prod ha hb)⟩

/-- Uniform ball neighborhood inside an open set `U` around a nonempty compact subset `K ⊆ U`. -/
lemma exists_pos_ball_subset_of_isCompact_of_isOpen {X : Type*} [MetricSpace X]
    {K U : Set X} (hK : IsCompact K) (hKne : K.Nonempty) (hUo : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, Metric.ball z δ ⊆ U := by
  classical
  have hball : ∀ z : X, ∃ r : ℝ, 0 < r ∧ (z ∈ K → Metric.ball z r ⊆ U) := fun z ↦ by
    by_cases hz : z ∈ K
    · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds (hKU hz))
      exact ⟨r, hr, fun _ ↦ hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hz⟩
  choose r hr_pos hr_sub using hball
  obtain ⟨s, hsK, hs_cov⟩ := hK.elim_nhds_subcover (fun z ↦ Metric.ball z (r z / 2))
    fun z _ ↦ Metric.ball_mem_nhds z (half_pos (hr_pos z))
  have hs_ne : s.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hKne
    obtain ⟨w, hws, _⟩ := mem_iUnion₂.mp (hs_cov hz₀)
    exact ⟨w, hws⟩
  let δ : ℝ := s.inf' hs_ne fun z ↦ r z / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun z _ ↦ half_pos (hr_pos z)
  refine ⟨δ, hδ_pos, fun z hz w hw ↦ ?_⟩
  obtain ⟨z₀, hz₀s, hz_ball⟩ := mem_iUnion₂.mp (hs_cov hz)
  have hδ_le : δ ≤ r z₀ / 2 := Finset.inf'_le (fun z ↦ r z / 2) hz₀s
  have hdist : dist w z₀ < r z₀ := by
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ < δ + r z₀ / 2 := add_lt_add hw hz_ball
      _ ≤ r z₀ / 2 + r z₀ / 2 := add_le_add hδ_le le_rfl
      _ = r z₀ := add_halves _
  exact hr_sub z₀ (hsK z₀ hz₀s) hdist

/-- Union of a connected set `M` with a finite family of connected sets `B i` meeting `M`. -/
lemma isConnected_union_biUnion {G ι : Type*} [TopologicalSpace G]
    {M : Set G} (hMc : IsConnected M) (s : Finset ι) (B : ι → Set G)
    (hBc : ∀ i ∈ s, IsConnected (B i)) (hinter : ∀ i ∈ s, (M ∩ B i).Nonempty) :
    IsConnected (M ∪ ⋃ i ∈ s, B i) := by
  obtain ⟨x₀, hx₀⟩ := hMc.nonempty
  refine ⟨⟨x₀, Or.inl hx₀⟩, ?_⟩
  let ℱ : Set (Set G) := insert M ((fun i ↦ M ∪ B i) '' ↑s)
  have hunion : M ∪ ⋃ i ∈ s, B i = ⋃₀ ℱ := by
    ext z
    simp only [ℱ, mem_union, mem_iUnion, Finset.mem_coe, exists_prop, mem_sUnion,
      mem_insert_iff, mem_image]
    refine ⟨?_, ?_⟩
    · rintro (hzM | ⟨i, his, hzi⟩)
      · exact ⟨M, Or.inl rfl, hzM⟩
      · exact ⟨M ∪ B i, Or.inr ⟨i, his, rfl⟩, Or.inr hzi⟩
    · rintro ⟨S, rfl | ⟨i, his, rfl⟩, hzS⟩
      · exact Or.inl hzS
      · exact hzS.elim Or.inl fun hzi ↦ Or.inr ⟨i, his, hzi⟩
  rw [hunion]
  refine isPreconnected_sUnion x₀ ℱ ?_ ?_
  · rintro S (rfl | ⟨i, _, rfl⟩)
    · exact hx₀
    · exact Or.inl hx₀
  · rintro S (rfl | ⟨i, his, rfl⟩)
    · exact hMc.isPreconnected
    · exact hMc.isPreconnected.union' (hinter i his) (hBc i his).isPreconnected

/-- Open connected thickening `U` of a compact connected subset `M ⊆ O` with `closure U ⊆ O`. -/
lemma exists_open_connected_thickening {G : Type*} [MetricSpace G]
    [LocallyConnectedSpace G] (M O : Set G) (hMc : IsCompact M) (hMconn : IsConnected M)
    (hOo : IsOpen O) (hMO : M ⊆ O) :
    ∃ U : Set G, IsOpen U ∧ IsConnected U ∧ M ⊆ U ∧ closure U ⊆ O := by
  classical
  have hex : ∀ y : G, ∃ B : Set G,
      IsOpen B ∧ y ∈ B ∧ IsConnected B ∧ (y ∈ M → closure B ⊆ O) := fun y ↦ by
    by_cases hyM : y ∈ M
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hOo.mem_nhds (hMO hyM))
      obtain ⟨B, hB_sub, hBo, hyB, hBconn⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance
          y (Metric.ball y (δ / 2)) (Metric.ball_mem_nhds y (half_pos hδ))
      refine ⟨B, hBo, hyB, hBconn, fun _ ↦ ?_⟩
      have hcl : closure B ⊆ Metric.closedBall y (δ / 2) :=
        (closure_mono hB_sub).trans Metric.closure_ball_subset_closedBall
      exact hcl.trans ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball)
    · obtain ⟨B, _, hBo, hyB, hBconn⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance
          y univ Filter.univ_mem
      exact ⟨B, hBo, hyB, hBconn, fun h ↦ absurd h hyM⟩
  choose B hBo hyB hBconn hBcl using hex
  obtain ⟨s, hsM, hs_cov⟩ := hMc.elim_nhds_subcover B fun y _ ↦ (hBo y).mem_nhds (hyB y)
  let U : Set G := ⋃ y ∈ s, B y
  have hMU : M ⊆ U := hs_cov
  have hU_eq : U = M ∪ ⋃ y ∈ s, B y := (union_eq_right.mpr hMU).symm
  refine ⟨U, isOpen_biUnion fun y _ ↦ hBo y, ?_, hMU, ?_⟩
  · rw [hU_eq]
    exact isConnected_union_biUnion hMconn s B (fun y _ ↦ hBconn y)
      fun y hy ↦ ⟨y, hsM y hy, hyB y⟩
  · have hcl_sub : closure U ⊆ ⋃ y ∈ s, closure (B y) :=
      closure_minimal (iUnion₂_mono fun _ _ ↦ subset_closure)
        (s.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
    exact hcl_sub.trans (iUnion₂_subset fun y hy ↦ hBcl y (hsM y hy))

/-- Compactness of a closed subinterval `[a, b]` inside `Set.Ioo (0 : ℝ) 1`. -/
lemma isCompact_Icc_Ioo {a b : Ioo (0 : ℝ) 1} : IsCompact (Icc a b) := by
  let f : Icc (a : ℝ) (b : ℝ) → Icc a b := fun x ↦
    ⟨⟨x.1, lt_of_lt_of_le a.2.1 x.2.1, lt_of_le_of_lt x.2.2 b.2.2⟩, x.2.1, x.2.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  have hf_surj : Function.Surjective f := fun y ↦ ⟨⟨y.1.1, y.2.1, y.2.2⟩, rfl⟩
  rw [isCompact_iff_compactSpace]
  exact hf_surj.compactSpace hf_cont

end CompactAndConnectedHelpers

section IntervalAndPiecewiseHelpers

open Set Function TopologicalSpace

/-- Clamping a real number to `unitInterval`. -/
noncomputable def clampUnit (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

/-- Continuity of `clampUnit`. -/
lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- `clampUnit t = 0` for `t ≤ 0`. -/
lemma clampUnit_of_nonpos {t : ℝ} (ht : t ≤ 0) : clampUnit t = 0 := by
  ext
  simp [clampUnit, min_eq_right (ht.trans zero_le_one), max_eq_left ht]

/-- `clampUnit t = 1` for `1 ≤ t`. -/
lemma clampUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) : clampUnit t = 1 := by
  ext
  simp [clampUnit, min_eq_left ht]

/-- Clamped affine map sending `[u, v]` onto `[c₂, d₂]` inside `Set.Ioo (0 : ℝ) 1`. -/
noncomputable def affineToIoo (u v : ℝ) (c₂ d₂ : Ioo (0 : ℝ) 1)
    (hc₂d₂ : (c₂ : ℝ) ≤ (d₂ : ℝ)) (t : ℝ) : Ioo (0 : ℝ) 1 :=
  ⟨(c₂ : ℝ) + (clampUnit ((t - u) / (v - u)) : ℝ) * ((d₂ : ℝ) - (c₂ : ℝ)),
    lt_of_lt_of_le c₂.2.1 (le_add_of_nonneg_right
      (mul_nonneg (unitInterval.nonneg _) (sub_nonneg.mpr hc₂d₂))),
    lt_of_le_of_lt (by
      have h1 : (clampUnit ((t - u) / (v - u)) : ℝ) * ((d₂ : ℝ) - (c₂ : ℝ)) ≤
          1 * ((d₂ : ℝ) - (c₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right (unitInterval.le_one _) (sub_nonneg.mpr hc₂d₂)
      linarith) d₂.2.2⟩

/-- Continuity of `affineToIoo`. -/
lemma continuous_affineToIoo (u v : ℝ) (c₂ d₂ : Ioo (0 : ℝ) 1)
    (hc₂d₂ : (c₂ : ℝ) ≤ (d₂ : ℝ)) : Continuous (affineToIoo u v c₂ d₂ hc₂d₂) :=
  Continuous.subtype_mk (continuous_const.add ((continuous_subtype_val.comp
    (continuous_clampUnit.comp ((continuous_id.sub continuous_const).div_const _))).mul
    continuous_const)) _

/-- Range containment `affineToIoo u v c₂ d₂ hc₂d₂ t ∈ Set.Icc c₂ d₂`. -/
lemma mem_Icc_affineToIoo (u v : ℝ) (c₂ d₂ : Ioo (0 : ℝ) 1)
    (hc₂d₂ : (c₂ : ℝ) ≤ (d₂ : ℝ)) (t : ℝ) :
    affineToIoo u v c₂ d₂ hc₂d₂ t ∈ Icc c₂ d₂ := by
  refine ⟨Subtype.coe_le_coe.mp (le_add_of_nonneg_right
    (mul_nonneg (unitInterval.nonneg _) (sub_nonneg.mpr hc₂d₂))),
    Subtype.coe_le_coe.mp ?_⟩
  have h1 : (clampUnit ((t - u) / (v - u)) : ℝ) * ((d₂ : ℝ) - (c₂ : ℝ)) ≤
      1 * ((d₂ : ℝ) - (c₂ : ℝ)) :=
    mul_le_mul_of_nonneg_right (unitInterval.le_one _) (sub_nonneg.mpr hc₂d₂)
  change (c₂ : ℝ) + (clampUnit ((t - u) / (v - u)) : ℝ) * ((d₂ : ℝ) - (c₂ : ℝ)) ≤ (d₂ : ℝ)
  linarith

/-- Left clamping `affineToIoo u v c₂ d₂ hc₂d₂ t = c₂` for `t ≤ u`. -/
lemma affineToIoo_of_le {u v : ℝ} (huv : u < v) (c₂ d₂ : Ioo (0 : ℝ) 1)
    (hc₂d₂ : (c₂ : ℝ) ≤ (d₂ : ℝ)) {t : ℝ} (ht : t ≤ u) :
    affineToIoo u v c₂ d₂ hc₂d₂ t = c₂ := by
  have hle : (t - u) / (v - u) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr huv).le
  ext
  simp [affineToIoo, clampUnit_of_nonpos hle]

/-- Right clamping `affineToIoo u v c₂ d₂ hc₂d₂ t = d₂` for `v ≤ t`. -/
lemma affineToIoo_of_ge {u v : ℝ} (huv : u < v) (c₂ d₂ : Ioo (0 : ℝ) 1)
    (hc₂d₂ : (c₂ : ℝ) ≤ (d₂ : ℝ)) {t : ℝ} (ht : v ≤ t) :
    affineToIoo u v c₂ d₂ hc₂d₂ t = d₂ := by
  have hge : 1 ≤ (t - u) / (v - u) :=
    (one_le_div (sub_pos.mpr huv)).mpr (sub_le_sub_right ht u)
  ext
  simp [affineToIoo, clampUnit_of_one_le hge]

/-- Continuous path inside an open connected subset `Ω` of a topological graph `G` taking value `x`
for `t ≤ a` and `y` for `t ≥ b`. -/
lemma exists_continuous_bridge {G : Type*} [MetricSpace G]
    (hG : TopologicalSpace.IsTopologicalGraph G) {Ω : Set G} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) {x y : G} (hx : x ∈ Ω) (hy : y ∈ Ω) {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → G, Continuous f ∧ (∀ t, f t ∈ Ω) ∧ (∀ t ≤ a, f t = x) ∧ (∀ t ≥ b, f t = y) := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun _ ↦ x, continuous_const, fun _ ↦ hx, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · obtain ⟨A, hAΩ, harc⟩ := hG.exists_isArcBetween_of_isOpen_isConnected hΩo hΩc hx hy hxy
    obtain ⟨φ, hφ, hrng, h0, h1⟩ := isArcBetween_iff.mp harc
    have hba : 0 < b - a := sub_pos.mpr hab
    let f : ℝ → G := fun t ↦ φ (clampUnit ((t - a) / (b - a)))
    refine ⟨f, hφ.continuous.comp (continuous_clampUnit.comp
      ((continuous_id.sub continuous_const).div_const _)), fun t ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩
    · exact hAΩ (hrng ▸ mem_range_self _)
    · have hle : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hba.le
      dsimp [f]
      rw [clampUnit_of_nonpos hle, h0]
    · have hge : 1 ≤ (t - a) / (b - a) := (one_le_div hba).mpr (sub_le_sub_right ht a)
      dsimp [f]
      rw [clampUnit_of_one_le hge, h1]

/-- Three-piece gluing along thresholds `x₁ ≤ x₂`. -/
noncomputable def glueThree {G : Type*} (x₁ x₂ : ℝ) (f₁ f₂ f₃ : ℝ → G) (t : ℝ) : G :=
  if t ≤ x₁ then f₁ t else if t ≤ x₂ then f₂ t else f₃ t

/-- Continuity of `glueThree` under boundary matching at `x₁` and `x₂`. -/
lemma continuous_glueThree {G : Type*} [TopologicalSpace G] {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    {f₁ f₂ f₃ : ℝ → G} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h12 : f₁ x₁ = f₂ x₁) (h23 : f₂ x₂ = f₃ x₂) :
    Continuous (glueThree x₁ x₂ f₁ f₂ f₃) := by
  let g : ℝ → G := fun t ↦ if t ≤ x₂ then f₂ t else f₃ t
  have hg_cont : Continuous g := by
    refine Continuous.if (fun t ht ↦ ?_) hf₂ hf₃
    have hIic : {z : ℝ | z ≤ x₂} = Iic x₂ := rfl
    rw [hIic, frontier_Iic, mem_singleton_iff] at ht
    rw [ht]
    exact h23
  refine Continuous.if (fun t ht ↦ ?_) hf₁ hg_cont
  have hIic : {z : ℝ | z ≤ x₁} = Iic x₁ := rfl
  rw [hIic, frontier_Iic, mem_singleton_iff] at ht
  rw [ht]
  change f₁ x₁ = if x₁ ≤ x₂ then f₂ x₁ else f₃ x₁
  rw [ite_eq_left hx]
  exact h12

/-- Left branch evaluation `glueThree x₁ x₂ f₁ f₂ f₃ t = f₁ t` for `t ≤ x₁`. -/
lemma glueThree_of_le {G : Type*} (x₁ x₂ : ℝ) (f₁ f₂ f₃ : ℝ → G) {t : ℝ} (ht : t ≤ x₁) :
    glueThree x₁ x₂ f₁ f₂ f₃ t = f₁ t := by
  dsimp [glueThree]
  rw [ite_eq_left ht]

/-- Right branch evaluation `glueThree x₁ x₂ f₁ f₂ f₃ t = f₃ t` for `x₂ ≤ t`. -/
lemma glueThree_of_ge {G : Type*} {x₁ x₂ : ℝ} (hx : x₁ < x₂) (f₁ f₂ f₃ : ℝ → G)
    (h23 : f₂ x₂ = f₃ x₂) {t : ℝ} (ht : x₂ ≤ t) :
    glueThree x₁ x₂ f₁ f₂ f₃ t = f₃ t := by
  dsimp [glueThree]
  rw [ite_eq_right (not_le_of_gt (hx.trans_le ht))]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [ite_eq_left le_rfl]
    exact h23
  · rw [ite_eq_right (not_le_of_gt hlt)]

/-- Middle branch evaluation `glueThree x₁ x₂ f₁ f₂ f₃ t = f₂ t` for `t ∈ Set.Icc x₁ x₂`. -/
lemma glueThree_of_mem_Icc {G : Type*} (x₁ x₂ : ℝ) (f₁ f₂ f₃ : ℝ → G)
    (h12 : f₁ x₁ = f₂ x₁) {t : ℝ} (ht : t ∈ Icc x₁ x₂) :
    glueThree x₁ x₂ f₁ f₂ f₃ t = f₂ t := by
  dsimp [glueThree]
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [ite_eq_left le_rfl]
    exact h12
  · rw [ite_eq_right (not_le_of_gt hlt), ite_eq_left ht.2]

/-- Set membership preservation under `glueThree`. -/
lemma glueThree_mem {G : Type*} (x₁ x₂ : ℝ) (f₁ f₂ f₃ : ℝ → G)
    (S : Set G) (h1 : ∀ t, f₁ t ∈ S) (h2 : ∀ t, f₂ t ∈ S) (h3 : ∀ t, f₃ t ∈ S) (t : ℝ) :
    glueThree x₁ x₂ f₁ f₂ f₃ t ∈ S := by
  dsimp [glueThree]
  split_ifs
  · exact h1 t
  · exact h2 t
  · exact h3 t

/-- Finite piecewise chaining of continuous segments along a strictly increasing grid `a`. -/
lemma exists_continuous_piecewise_chain {G : Type*} [TopologicalSpace G] :
    ∀ {n : ℕ} (a : Fin (n + 1) → ℝ) (_ha : StrictMono a)
      (seg : Fin n → ℝ → G) (v : Fin (n + 1) → G)
      (_hseg_cont : ∀ r : Fin n, Continuous (seg r))
      (_hseg_left : ∀ r : Fin n, ∀ t ≤ a r.castSucc, seg r t = v r.castSucc)
      (_hseg_right : ∀ r : Fin n, ∀ t ≥ a r.succ, seg r t = v r.succ),
      ∃ F : ℝ → G, Continuous F ∧
        (∀ t ≤ a 0, F t = v 0) ∧
        (∀ t ≥ a (Fin.last n), F t = v (Fin.last n)) ∧
        (∀ (r : Fin n) (t : ℝ), t ∈ Set.Icc (a r.castSucc) (a r.succ) → F t = seg r t) ∧
        (∀ t, F t = v 0 ∨ ∃ r : Fin n, ∃ s, F t = seg r s)
  | 0, a, _, seg, v, _, _, _ =>
    ⟨fun _ ↦ v 0, continuous_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun r ↦ Fin.elim0 r, fun _ ↦ Or.inl rfl⟩
  | n + 1, a, ha, seg, v, hseg_cont, hseg_left, hseg_right => by
    let a' : Fin (n + 1) → ℝ := fun i ↦ a i.castSucc
    let seg' : Fin n → ℝ → G := fun r ↦ seg r.castSucc
    let v' : Fin (n + 1) → G := fun i ↦ v i.castSucc
    have ha' : StrictMono a' := fun i j hij ↦ ha (Fin.castSucc_lt_castSucc_iff.mpr hij)
    obtain ⟨F', hF'_cont, hF'_left, hF'_right, hF'_seg, hF'_val⟩ :=
      exists_continuous_piecewise_chain a' ha' seg' v'
        (fun r ↦ hseg_cont r.castSucc) (fun r ↦ hseg_left r.castSucc)
        (fun r ↦ hseg_right r.castSucc)
    let b : ℝ := a (Fin.last n).castSucc
    let F : ℝ → G := fun t ↦ if t ≤ b then F' t else seg (Fin.last n) t
    have hFb : F' b = seg (Fin.last n) b := by
      have h1 : F' b = v (Fin.last n).castSucc := hF'_right b le_rfl
      have h2 : seg (Fin.last n) b = v (Fin.last n).castSucc := hseg_left (Fin.last n) b le_rfl
      exact h1.trans h2.symm
    have hF_cont : Continuous F := by
      refine Continuous.if (fun t ht ↦ ?_) hF'_cont (hseg_cont (Fin.last n))
      have hIic : {x : ℝ | x ≤ b} = Iic b := rfl
      rw [hIic, frontier_Iic, mem_singleton_iff] at ht
      rw [ht]
      exact hFb
    have ha0_le_b : a 0 ≤ b := ha.monotone (Fin.zero_le _)
    have hb_lt_last : b < a (Fin.last (n + 1)) :=
      ha (show (Fin.last n).castSucc < Fin.last (n + 1) from
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    refine ⟨F, hF_cont, fun t ht ↦ ?_, fun t ht ↦ ?_, fun r t ht ↦ ?_, fun t ↦ ?_⟩
    · dsimp [F]
      rw [ite_eq_left (ht.trans ha0_le_b)]
      exact hF'_left t ht
    · have hnot : ¬ (t ≤ b) := not_le_of_gt (hb_lt_last.trans_le ht)
      dsimp [F]
      rw [ite_eq_right hnot]
      exact hseg_right (Fin.last n) t ht
    · refine (Fin.lastCases (motive := fun r ↦ t ∈ Icc (a r.castSucc) (a r.succ) → F t = seg r t)
        (fun htr ↦ ?_) (fun r' htr ↦ ?_) r) ht
      · change t ∈ Icc b (a (Fin.last n).succ) at htr
        rcases eq_or_lt_of_le htr.1 with rfl | hbt
        · dsimp [F]
          rw [ite_eq_left le_rfl]
          exact hFb
        · dsimp [F]
          rw [ite_eq_right (not_le_of_gt hbt)]
      · have hle_b : a r'.succ.castSucc ≤ b := ha.monotone (Fin.castSucc_le_castSucc_iff.mpr
          (Fin.le_last r'.succ))
        dsimp [F]
        rw [ite_eq_left (htr.2.trans hle_b)]
        exact hF'_seg r' t htr
    · by_cases ht : t ≤ b
      · dsimp [F]
        rw [ite_eq_left ht]
        rcases hF'_val t with h0 | ⟨r, s, hs⟩
        · exact Or.inl h0
        · exact Or.inr ⟨r.castSucc, s, hs⟩
      · dsimp [F]
        rw [ite_eq_right ht]
        exact Or.inr ⟨Fin.last n, t, rfl⟩

/-- Iterative piecewise override of `base` on the first `n` sets of a family `K`. -/
noncomputable def foldPiecewise {G : Type*} (K : ℕ → Set G) (h : ℕ → G → G)
    (base : G → G) : ℕ → G → G
  | 0, y => base y
  | n + 1, y => by
      classical
      exact if y ∈ K n then h n y else foldPiecewise K h base n y

/-- Continuity and preservation on later sets for `foldPiecewise`. -/
lemma foldPiecewise_step {G : Type*} [TopologicalSpace G]
    (K : ℕ → Set G) (h : ℕ → G → G) (base : G → G) (hbase : Continuous base)
    (hh : ∀ n, Continuous (h n)) (hKc : ∀ n, IsClosed (K n))
    (hdisj : Pairwise (Disjoint on K)) (hfr : ∀ n, ∀ y ∈ frontier (K n), h n y = base y) :
    ∀ n : ℕ, Continuous (foldPiecewise K h base n) ∧
      ∀ m : ℕ, n ≤ m → ∀ y ∈ K m, foldPiecewise K h base n y = base y
  | 0 => ⟨hbase, fun _ _ _ _ ↦ rfl⟩
  | n + 1 => by
      classical
      obtain ⟨hn_cont, hn_eq⟩ := foldPiecewise_step K h base hbase hh hKc hdisj hfr n
      have hcont : Continuous (foldPiecewise K h base (n + 1)) := by
        refine Continuous.if (fun y hy ↦ ?_) (hh n) hn_cont
        have hyK : y ∈ K n := (hKc n).frontier_subset hy
        exact (hfr n y hy).trans (hn_eq n le_rfl y hyK).symm
      refine ⟨hcont, fun m hm y hyK ↦ ?_⟩
      have hnm : n ≠ m := by omega
      have hnot : y ∉ K n := (hdisj hnm).notMem_of_mem_right hyK
      dsimp [foldPiecewise]
      rw [ite_eq_right hnot]
      exact hn_eq m (by omega) y hyK

/-- Evaluation of `foldPiecewise K h base n` on `K m` for `m < n`. -/
lemma foldPiecewise_eq_of_mem {G : Type*} (K : ℕ → Set G) (h : ℕ → G → G)
    (base : G → G) (hdisj : Pairwise (Disjoint on K)) :
    ∀ {n m : ℕ}, m < n → ∀ y ∈ K m, foldPiecewise K h base n y = h m y
  | 0, _, hm, _, _ => by omega
  | n + 1, m, hm, y, hyK => by
      classical
      dsimp [foldPiecewise]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · have hnm : n ≠ m := by omega
        rw [ite_eq_right ((hdisj hnm).notMem_of_mem_right hyK)]
        exact foldPiecewise_eq_of_mem K h base hdisj hlt y hyK
      · rw [ite_eq_left hyK]

/-- Evaluation of `foldPiecewise K h base n` outside `⋃ m < n, K m`. -/
lemma foldPiecewise_eq_of_notMem {G : Type*} (K : ℕ → Set G) (h : ℕ → G → G)
    (base : G → G) :
    ∀ {n : ℕ} {y : G}, (∀ m < n, y ∉ K m) → foldPiecewise K h base n y = base y
  | 0, _, _ => rfl
  | n + 1, y, hy => by
      classical
      dsimp [foldPiecewise]
      rw [ite_eq_right (hy n (Nat.lt_succ_self n))]
      exact foldPiecewise_eq_of_notMem K h base fun m hm ↦ hy m (hm.trans (Nat.lt_succ_self n))

end IntervalAndPiecewiseHelpers

end Papers.arxiv_2608_28845

end
