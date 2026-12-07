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

public import Papers.arxiv_2608_28845.Defs

import Papers.arxiv_2608_28845.GraphArcPaths
import Papers.arxiv_2608_28845.PerturbationHelpers
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Piecewise
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bi-Shadowing Perturbations on Connected Graphoids

This module formalizes the perturbation construction and stability claim in the proof of
Theorem 3.1 (`arXiv:2608.28845v2`, Section 3, lines 188–317): given any continuous self-map
$f : X \to X$ on a connected graphoid $X$ and any $\varepsilon > 0$, there exist a finite open
cover $\mathcal{U} = (U_i)_{i \in \mathrm{Fin}\,k}$ of mesh $< \varepsilon$, an $\varepsilon$-close
continuous perturbation $g : X \to X$ factoring through a small-mesh retraction onto a topological
graph $G \subseteq X$, free open arc neighborhoods $W_{i,m} \subseteq U_i$ with Tietze-extended
real coordinates, and a stability radius $\beta > 0$ such that every $\beta$-perturbation $h$
preserves the cover pattern $\phi_{\mathcal{U}, h} = \phi_{\mathcal{U}, g}$ and every
$\beta$-pseudo-orbit of $g$ crosses the corresponding free-arc subintervals cleanly.

## Main declarations

- `Papers.arxiv_2608_28845.exists_biShadowing_perturbation_cover`

## Source correspondence

- Compiled source: `Genericity_of_Shadowing_2-UpdatedforArxive.tex`
  (`arXiv:2608.28845v2`, Section 3, proof of Theorem 3.1, lines 188–317):
  `Papers.arxiv_2608_28845.exists_biShadowing_perturbation_cover`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2608_28845/Errata.lean` for the
Section 3 (line 295) closure-separation repair incorporated in this module.
-/

public section

namespace Papers.arxiv_2608_28845

section MainTheorem

open Set Function TopologicalSpace

/-- For any continuous self-map `f : C(X, X)` on a metric connected graphoid `X` and any `ε > 0`,
there exist a finite open cover `U : Fin k → Set X` of mesh `< ε`, an `ε`-close continuous
perturbation `g : C(X, X)`, free open arc neighborhoods `W (i, m) ⊆ U i` with continuous real
coordinates `coord (i, m)` and parameter intervals `(c (i, m), d (i, m))`, initial arcs `ι₀ i`
spanning `[c (i, 0), d (i, 0)]` inside `W (i, 0)`, and a stability radius `β > 0` such that
`β`-perturbations preserve `coverPattern U g`, non-adjacent images remain separated, and every
`β`-pseudo-orbit of `g` across a designated subinterval `[u, v]` of `W (i, m)` lands inside
`W (j, i.succ)` covering `[c (j, i.succ), d (j, i.succ)]`. -/
theorem exists_biShadowing_perturbation_cover {X : Type*} [MetricSpace X]
    (hX : Metric.IsConnectedGraphoid X) (f : C(X, X)) {ε : ℝ} (hε : 0 < ε) :
    let _ : CompactSpace X := hX.compactSpace
    ∃ (k : ℕ) (_ : 0 < k) (U : Fin k → Set X) (g : C(X, X)) (β : ℝ)
      (W : Fin k × Fin (k + 1) → Set X) (coord : Fin k × Fin (k + 1) → X → ℝ)
      (c d : Fin k × Fin (k + 1) → ℝ) (ι₀ : Fin k → ℝ → X),
      0 < β ∧
      (∀ α, c α < d α) ∧
      dist g f < ε ∧
      (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = Set.univ ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧
      (∀ i m, W (i, m) ⊆ U i) ∧
      (∀ i m, Continuous (coord (i, m))) ∧
      (∀ i, ContinuousOn (ι₀ i) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ i, coord (i, 0) (ι₀ i 0) = c (i, 0)) ∧
      (∀ i, coord (i, 0) (ι₀ i 1) = d (i, 0)) ∧
      (∀ i, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ι₀ i τ ∈ W (i, 0) ∧ coord (i, 0) (ι₀ i τ) ∈ Set.Icc (c (i, 0)) (d (i, 0))) ∧
      (∀ h : C(X, X), dist h g < β → coverPattern U h = coverPattern U g) ∧
      (∀ i, ∀ j ∉ coverPattern U g i,
        Disjoint (closure (g '' U i)) (closure (U j))) ∧
      (∀ (i : Fin k) (m : Fin (k + 1)) (j : Fin k), j ∈ coverPattern U g i →
        ∃ u v : ℝ, c (i, m) < u ∧ u < v ∧ v < d (i, m) ∧
          ∀ (p q : ℝ) (_ : p ≤ q) (ψ ψ' : ℝ → X),
            ContinuousOn ψ (Set.Icc p q) →
            ContinuousOn ψ' (Set.Icc p q) →
            ψ p ∈ W (i, m) → coord (i, m) (ψ p) = u →
            ψ q ∈ W (i, m) → coord (i, m) (ψ q) = v →
            (∀ τ ∈ Set.Icc p q,
              ψ τ ∈ W (i, m) ∧ coord (i, m) (ψ τ) ∈ Set.Icc u v) →
            (∀ τ ∈ Set.Icc p q, dist (ψ' τ) (g (ψ τ)) < β) →
            (∀ τ ∈ Set.Icc p q, ψ' τ ∈ W (j, i.succ)) ∧
            coord (j, i.succ) (ψ' p) ≤ c (j, i.succ) ∧
            d (j, i.succ) ≤ coord (j, i.succ) (ψ' q)) := by
  classical
  let _ : CompactSpace X := hX.compactSpace
  have hX_conn : ConnectedSpace X := hX.connectedSpace
  have hX_nt : Nontrivial X := hX.nontrivial
  have hX_ne : Nonempty X := inferInstance
  -- Step 1: Uniform continuity scales
  obtain ⟨α₀, hα₀, huc_α⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 5) (by positivity)
  let α : ℝ := min α₀ (ε / 6)
  have hα_pos : 0 < α := lt_min hα₀ (by positivity)
  have hα_lt : α < ε / 5 := (min_le_right α₀ (ε / 6)).trans_lt (by linarith)
  have huc_α' : ∀ x y : X, dist x y < α → dist (f x) (f y) < ε / 5 := fun x y hxy ↦
    huc_α (hxy.trans_le (min_le_left α₀ (ε / 6)))
  obtain ⟨lam₁, hlam₁, hgraph_approx⟩ := graphoidApproximationLemma hX f (by positivity : 0 < α / 3)
  let lam : ℝ := min (α / 4) lam₁
  have hlam_pos : 0 < lam := lt_min (by positivity) hlam₁
  have hlam_le_α4 : lam ≤ α / 4 := min_le_left _ _
  have hlam_le_lam₁ : lam ≤ lam₁ := min_le_right _ _
  let γ : ℝ := lam / 7
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt_lam6 : γ < lam / 6 := by dsimp [γ]; linarith
  have hγ_le_lam₁ : γ ≤ lam₁ := (by dsimp [γ]; linarith : γ ≤ lam).trans hlam_le_lam₁
  -- Step 2: Retraction onto a topological graph G and taut open cover V
  obtain ⟨G, r, hG, hr⟩ := hX.isGraphoid γ hγ_pos
  have hG_comp : CompactSpace G := hG.compactSpace
  have hG_t2 : T2Space G := hG.t2Space
  have hG_conn : ConnectedSpace G := hG.connectedSpace
  have hr_lam₁ : Metric.IsEpsilonRetraction G r lam₁ :=
    ⟨⟨hlam₁, hr.continuous, hr.surjective, fun y ↦
      ⟨(hr.isEpsilonMap.2.2.2 y).1, (hr.isEpsilonMap.2.2.2 y).2.trans_le hγ_le_lam₁⟩⟩,
      hr.retraction⟩
  let F_G : C(G, G) :=
    ⟨fun y ↦ r (f y), hr.continuous.comp (f.continuous.comp continuous_subtype_val)⟩
  let F_toX : C(G, X) := ⟨fun y ↦ (F_G y : X), continuous_subtype_val.comp F_G.continuous⟩
  let F : C(X, X) := F_toX.comp ⟨r, hr.continuous⟩
  have hF_dist : dist F f < α / 3 := by
    refine hgraph_approx G hG r hr_lam₁ F_toX ?_
    rw [ContinuousMap.dist_lt_iff hlam₁]
    intro y
    change dist ((r (f y) : G) : X) (f y) < lam₁
    rw [dist_comm]
    exact (hr.dist_lt (f y)).trans_le hγ_le_lam₁
  obtain ⟨k, hk, V, hV_open, hV_univ, hV_conn, hV_diam, hV_core, hV_taut, _, hV_bridge⟩ :=
    hG.exists_taut_open_cover hγ_pos
  -- Step 3: Pullback open cover U on X and pattern φ
  let U : Fin k → Set X := fun i ↦ r ⁻¹' V i
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (hV_open i).preimage hr.continuous
  have hU_univ : (⋃ i, U i) = Set.univ := by
    rw [← preimage_iUnion, hV_univ, preimage_univ]
  have hU_ne : ∀ i, (U i).Nonempty := fun i ↦ by
    obtain ⟨y, hy⟩ := (hV_conn i).nonempty
    exact ⟨(y : X), by simp [U, hr.retraction y, hy]⟩
  have hU_diam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < 3 * γ := fun i x hx y hy ↦ by
    have hrx : dist x (r x : X) < γ := hr.dist_lt x
    have hry : dist (r y : X) y < γ := dist_comm y (r y : X) ▸ hr.dist_lt y
    have hrxy : dist (r x : X) (r y : X) < γ :=
      (Metric.dist_le_diam_of_mem (hV_diam i).1 hx hy).trans_lt (hV_diam i).2
    calc dist x y ≤ dist x (r x : X) + dist (r x : X) (r y : X) + dist (r y : X) y :=
          dist_triangle4 _ _ _ _
      _ < γ + γ + γ := add_lt_add (add_lt_add hrx hrxy) hry
      _ = 3 * γ := by ring
  let φF : Fin k → Set (Fin k) := fun i ↦ {m : Fin k | (F_G '' V i ∩ V m).Nonempty}
  let φ : Fin k → Set (Fin k) := fun i ↦ {j : Fin k | ∃ m ∈ φF i, (V j ∩ V m).Nonempty}
  have hφF_sub : ∀ i, φF i ⊆ φ i := fun i m hm ↦ ⟨m, hm, by simpa using (hV_conn m).nonempty⟩
  -- Step 4: Graph pieces G_set i ⊆ G
  have hex_G : ∀ i : Fin k, ∃ G_i : Set G,
      IsOpen G_i ∧
      IsConnected G_i ∧
      F_G '' V i ⊆ G_i ∧
      G_i ⊆ ⋃ u ∈ φ i, V u ∧
      (∀ l ∉ φ i, Disjoint (closure G_i) (closure (V l))) ∧
      (∀ j ∈ φ i, (G_i ∩ coverCore V j).Nonempty) := fun i ↦
    exists_graph_piece_open_connected hG V hV_open hV_univ hV_conn hV_core hV_taut hV_bridge F_G i
  choose G_set hG_open hG_conn hG_FG hG_sub hG_disj hG_core using hex_G
  -- Step 5: Free arcs on G indexed by Fin k × Fin (k + 1)
  let Idx := Fin k × Fin (k + 1)
  let Ω : Idx → Set G := fun α_idx ↦
    Fin.cases (coverCore V α_idx.1)
      (fun j ↦ if α_idx.1 ∈ φ j then G_set j ∩ coverCore V α_idx.1 else coverCore V α_idx.1)
      α_idx.2
  have hΩ_sub : ∀ α_idx : Idx, Ω α_idx ⊆ coverCore V α_idx.1 := by
    rintro ⟨i, m⟩
    refine Fin.cases (fun _ h ↦ h) (fun j _ h ↦ ?_) m
    dsimp [Ω] at h
    split_ifs at h
    · exact h.2
    · exact h
  have hΩ_spec : ∀ α_idx : Idx, IsOpen (Ω α_idx) ∧ (Ω α_idx).Nonempty := by
    rintro ⟨i, m⟩
    refine Fin.cases ⟨isOpen_coverCore hV_open i, hV_core i⟩ (fun j ↦ ?_) m
    dsimp [Ω]
    split_ifs with hij
    · exact ⟨(hG_open j).inter (isOpen_coverCore hV_open i), hG_core j i hij⟩
    · exact ⟨isOpen_coverCore hV_open i, hV_core i⟩
  obtain ⟨γ_arc, c', c_ioo, d_ioo, d', _, W_G, _, harc_spec, hW_G_disj⟩ :=
    hG.exists_pairwiseDisjoint_freeArcs Ω hΩ_spec
  have hγ_emb : ∀ a, Topology.IsEmbedding (γ_arc a) := fun a ↦ (harc_spec a).1
  have hγ_open : ∀ a, IsOpen (range (γ_arc a)) := fun a ↦ (harc_spec a).2.1
  have hc'_lt_c : ∀ a, c' a < c_ioo a := fun a ↦ (harc_spec a).2.2.1
  have hc_lt_d : ∀ a, c_ioo a < d_ioo a := fun a ↦ (harc_spec a).2.2.2.1
  have hd_lt_d' : ∀ a, d_ioo a < d' a := fun a ↦ (harc_spec a).2.2.2.2.1
  have hW_G_eq : ∀ a, W_G a = γ_arc a '' Ioo (c' a) (d' a) := fun a ↦
    (harc_spec a).2.2.2.2.2.1
  have hW_G_open : ∀ a, IsOpen (W_G a) := fun a ↦ (harc_spec a).2.2.2.2.2.2.2.1
  have hW_G_sub : ∀ a, W_G a ⊆ Ω a := fun a ↦ (harc_spec a).2.2.2.2.2.2.2.2.2.1
  let c'' : Idx → Ioo (0 : ℝ) 1 := fun α_idx ↦
    ⟨((c' α_idx : ℝ) + (c_ioo α_idx : ℝ)) / 2,
      by linarith [(c' α_idx).2.1, Subtype.coe_lt_coe.mpr (hc'_lt_c α_idx)],
      by linarith [Subtype.coe_lt_coe.mpr (hc'_lt_c α_idx), (c_ioo α_idx).2.2]⟩
  let d'' : Idx → Ioo (0 : ℝ) 1 := fun α_idx ↦
    ⟨((d_ioo α_idx : ℝ) + (d' α_idx : ℝ)) / 2,
      by linarith [(d_ioo α_idx).2.1, Subtype.coe_lt_coe.mpr (hd_lt_d' α_idx)],
      by linarith [Subtype.coe_lt_coe.mpr (hd_lt_d' α_idx), (d' α_idx).2.2]⟩
  have h_ord : ∀ α_idx : Idx,
      (c'' α_idx : ℝ) < (c_ioo α_idx : ℝ) ∧
      (c_ioo α_idx : ℝ) < (d_ioo α_idx : ℝ) ∧
      (d_ioo α_idx : ℝ) < (d'' α_idx : ℝ) := fun α_idx ↦
    ⟨by dsimp [c'']; linarith [Subtype.coe_lt_coe.mpr (hc'_lt_c α_idx)],
      Subtype.coe_lt_coe.mpr (hc_lt_d α_idx),
      by dsimp [d'']; linarith [Subtype.coe_lt_coe.mpr (hd_lt_d' α_idx)]⟩
  have hc'_lt_c'' : ∀ α_idx : Idx, (c' α_idx : ℝ) < (c'' α_idx : ℝ) := fun α_idx ↦ by
    dsimp [c'']; linarith [Subtype.coe_lt_coe.mpr (hc'_lt_c α_idx)]
  have hd''_lt_d' : ∀ α_idx : Idx, (d'' α_idx : ℝ) < (d' α_idx : ℝ) := fun α_idx ↦ by
    dsimp [d'']; linarith [Subtype.coe_lt_coe.mpr (hd_lt_d' α_idx)]
  let K_G : Idx → Set G := fun α_idx ↦ γ_arc α_idx '' Icc (c'' α_idx) (d'' α_idx)
  have hK_G_sub_W : ∀ α_idx : Idx, K_G α_idx ⊆ W_G α_idx := by
    rintro α_idx _ ⟨t, ht, rfl⟩
    rw [hW_G_eq α_idx]
    exact ⟨t, ⟨(hc'_lt_c'' α_idx).trans_le ht.1, ht.2.trans_lt (hd''_lt_d' α_idx)⟩, rfl⟩
  have hK_G_comp : ∀ α_idx : Idx, IsCompact (K_G α_idx) := fun α_idx ↦
    isCompact_Icc_Ioo.image (hγ_emb α_idx).continuous
  have hK_G_closed : ∀ α_idx : Idx, IsClosed (K_G α_idx) := fun α_idx ↦
    (hK_G_comp α_idx).isClosed
  have hK_G_fr : ∀ α_idx : Idx, frontier (K_G α_idx) ⊆
      {γ_arc α_idx (c'' α_idx), γ_arc α_idx (d'' α_idx)} := by
    intro α_idx
    obtain ⟨U_op, hU_op, hU_pre⟩ :=
      (hγ_emb α_idx).isInducing.isOpen_iff.mp (isOpen_Ioo : IsOpen (Ioo (c'' α_idx) (d'' α_idx)))
    have hint_eq : γ_arc α_idx '' Ioo (c'' α_idx) (d'' α_idx) = U_op ∩ range (γ_arc α_idx) := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(Set.ext_iff.mp hU_pre t).mpr ht, t, rfl⟩
      · rintro ⟨hyU, t, rfl⟩
        exact ⟨t, (Set.ext_iff.mp hU_pre t).mp hyU, rfl⟩
    have hint_open : IsOpen (γ_arc α_idx '' Ioo (c'' α_idx) (d'' α_idx)) :=
      hint_eq ▸ hU_op.inter (hγ_open α_idx)
    have hint_sub : γ_arc α_idx '' Ioo (c'' α_idx) (d'' α_idx) ⊆ interior (K_G α_idx) :=
      interior_maximal (image_mono Ioo_subset_Icc_self) hint_open
    intro y hy
    have hyK : y ∈ K_G α_idx := (hK_G_closed α_idx).frontier_subset hy
    obtain ⟨t, ht_Icc, rfl⟩ := hyK
    rcases eq_or_lt_of_le ht_Icc.1 with rfl | hct
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le ht_Icc.2 with rfl | htd
      · exact Or.inr rfl
      · exact absurd (hint_sub ⟨t, ⟨hct, htd⟩, rfl⟩) hy.2
  have h_succ_mem : ∀ (i j : Fin k), j ∈ φ i → ∀ t : Ioo (0 : ℝ) 1,
      t ∈ Icc (c'' (j, i.succ)) (d'' (j, i.succ)) → γ_arc (j, i.succ) t ∈ G_set i := by
    intro i j hj t ht
    have hw : γ_arc (j, i.succ) t ∈ W_G (j, i.succ) := hK_G_sub_W (j, i.succ) ⟨t, ht, rfl⟩
    have hω : γ_arc (j, i.succ) t ∈ Ω (j, i.succ) := hW_G_sub (j, i.succ) hw
    dsimp [Ω] at hω
    rw [ite_eq_left hj] at hω
    exact hω.1
  -- Build paths and Tietze extensions for each α_idx : Idx
  have hex_path : ∀ α_idx : Idx, ∃ path : ℝ → G,
      Continuous path ∧
      (∀ t, path t ∈ G_set α_idx.1) ∧
      (∀ t ≤ (c'' α_idx : ℝ), path t = F_G (γ_arc α_idx (c'' α_idx))) ∧
      (∀ t ≥ (d'' α_idx : ℝ), path t = F_G (γ_arc α_idx (d'' α_idx))) ∧
      (∀ (j : Fin k) (_hj : j ∈ φ α_idx.1) (t : ℝ),
        t ∈ Icc (subintervalU (c_ioo α_idx : ℝ) (d_ioo α_idx : ℝ) k j)
          (subintervalV (c_ioo α_idx : ℝ) (d_ioo α_idx : ℝ) k j) →
        path t = γ_arc (j, α_idx.1.succ) (affineToIoo
          (subintervalU (c_ioo α_idx : ℝ) (d_ioo α_idx : ℝ) k j)
          (subintervalV (c_ioo α_idx : ℝ) (d_ioo α_idx : ℝ) k j)
          (c'' (j, α_idx.1.succ)) (d'' (j, α_idx.1.succ))
          ((h_ord (j, α_idx.1.succ)).1.trans ((h_ord (j, α_idx.1.succ)).2.1.trans
            (h_ord (j, α_idx.1.succ)).2.2)).le t)) := fun α_idx ↦ by
    have hmem_V : ∀ s : Ioo (0 : ℝ) 1, s ∈ Icc (c'' α_idx) (d'' α_idx) →
        γ_arc α_idx s ∈ V α_idx.1 := fun s hs ↦
      coverCore_subset V α_idx.1 (hΩ_sub α_idx (hW_G_sub α_idx (hK_G_sub_W α_idx ⟨s, hs, rfl⟩)))
    have hcd'' : (c'' α_idx : ℝ) ≤ (d'' α_idx : ℝ) :=
      ((h_ord α_idx).1.trans ((h_ord α_idx).2.1.trans (h_ord α_idx).2.2)).le
    have hpL : F_G (γ_arc α_idx (c'' α_idx)) ∈ G_set α_idx.1 :=
      hG_FG α_idx.1 (mem_image_of_mem F_G (hmem_V (c'' α_idx) (left_mem_Icc.mpr hcd'')))
    have hpR : F_G (γ_arc α_idx (d'' α_idx)) ∈ G_set α_idx.1 :=
      hG_FG α_idx.1 (mem_image_of_mem F_G (hmem_V (d'' α_idx) (right_mem_Icc.mpr hcd'')))
    exact exists_arc_path_for_index hG hk G_set hG_open hG_conn φ γ_arc
      (fun a ↦ (hγ_emb a).continuous) c'' c_ioo d_ioo d'' h_ord h_succ_mem α_idx
      (F_G (γ_arc α_idx (c'' α_idx))) (F_G (γ_arc α_idx (d'' α_idx))) hpL hpR
  choose path hpath_cont hpath_mem hpath_left hpath_right hpath_mid using hex_path
  have hex_tietze : ∀ α_idx : Idx, ∃ τ_ext : C(X, ℝ),
      ∀ t : Ioo (0 : ℝ) 1, t ∈ Icc (c' α_idx) (d' α_idx) →
        τ_ext (γ_arc α_idx t : X) = (t : ℝ) := fun α_idx ↦ by
    have : CompactSpace (Icc (c' α_idx) (d' α_idx)) :=
      isCompact_iff_compactSpace.mp isCompact_Icc_Ioo
    let emb : Icc (c' α_idx) (d' α_idx) → X := fun t ↦ (γ_arc α_idx t.1 : X)
    have hemb_cont : Continuous emb :=
      continuous_subtype_val.comp ((hγ_emb α_idx).continuous.comp continuous_subtype_val)
    have hemb_inj : Function.Injective emb :=
      Subtype.val_injective.comp ((hγ_emb α_idx).injective.comp Subtype.val_injective)
    have hemb_cl : Topology.IsClosedEmbedding emb := hemb_cont.isClosedEmbedding hemb_inj
    let f_sub : C(Icc (c' α_idx) (d' α_idx), ℝ) :=
      ⟨fun t ↦ (t.1 : ℝ), continuous_subtype_val.comp continuous_subtype_val⟩
    obtain ⟨τ_ext, hτ⟩ := f_sub.exists_extension hemb_cl
    refine ⟨τ_ext, fun t ht ↦ ?_⟩
    have := ContinuousMap.congr_fun hτ ⟨t, ht⟩
    simpa [emb, f_sub] using this
  choose τ_ext hτ_ext using hex_tietze
  -- Assemble continuous g_G : G → G via foldPiecewise
  let h_arc : Idx → G → G := fun α_idx y ↦ path α_idx (τ_ext α_idx (y : X))
  have hh_arc_cont : ∀ α_idx : Idx, Continuous (h_arc α_idx) := fun α_idx ↦
    (hpath_cont α_idx).comp ((τ_ext α_idx).continuous.comp continuous_subtype_val)
  have hh_arc_fr : ∀ α_idx : Idx, ∀ y ∈ frontier (K_G α_idx), h_arc α_idx y = F_G y := by
    intro α_idx y hy
    rcases hK_G_fr α_idx hy with rfl | rfl
    · have hc''_mem : c'' α_idx ∈ Icc (c' α_idx) (d' α_idx) :=
        ⟨(hc'_lt_c'' α_idx).le, ((h_ord α_idx).1.trans
          ((h_ord α_idx).2.1.trans ((h_ord α_idx).2.2.trans (hd''_lt_d' α_idx)))).le⟩
      dsimp [h_arc]
      rw [hτ_ext α_idx (c'' α_idx) hc''_mem, hpath_left α_idx _ le_rfl]
    · have hd''_mem : d'' α_idx ∈ Icc (c' α_idx) (d' α_idx) :=
        ⟨((hc'_lt_c'' α_idx).trans ((h_ord α_idx).1.trans
          ((h_ord α_idx).2.1.trans (h_ord α_idx).2.2))).le, (hd''_lt_d' α_idx).le⟩
      dsimp [h_arc]
      rw [hτ_ext α_idx (d'' α_idx) hd''_mem, hpath_right α_idx _ le_rfl]
  let N_idx : ℕ := Fintype.card Idx
  let e_idx : Fin N_idx ≃ Idx := (Fintype.equivFin Idx).symm
  let K_nat : ℕ → Set G := fun n ↦ if hn : n < N_idx then K_G (e_idx ⟨n, hn⟩) else ∅
  let h_nat : ℕ → G → G := fun n ↦ if hn : n < N_idx then h_arc (e_idx ⟨n, hn⟩) else F_G
  have hK_nat_closed : ∀ n, IsClosed (K_nat n) := fun n ↦ by
    dsimp [K_nat]
    split_ifs
    · exact hK_G_closed _
    · exact isClosed_empty
  have hK_nat_disj : Pairwise (Disjoint on K_nat) := fun n₁ n₂ hne ↦ by
    dsimp [Function.onFun, K_nat]
    split_ifs with hn₁ hn₂
    · have hne_idx : e_idx ⟨n₁, hn₁⟩ ≠ e_idx ⟨n₂, hn₂⟩ :=
        e_idx.injective.ne (Fin.ne_of_val_ne hne)
      exact disjoint_of_subset (hK_G_sub_W _) (hK_G_sub_W _) (hW_G_disj hne_idx)
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact disjoint_empty _
  have hh_nat_cont : ∀ n, Continuous (h_nat n) := fun n ↦ by
    dsimp [h_nat]
    split_ifs
    · exact hh_arc_cont _
    · exact F_G.continuous
  have hh_nat_fr : ∀ n, ∀ y ∈ frontier (K_nat n), h_nat n y = F_G y := fun n y hy ↦ by
    dsimp [K_nat, h_nat] at hy ⊢
    split_ifs at hy ⊢
    · exact hh_arc_fr _ y hy
    · rw [frontier_empty] at hy
  let g_G : G → G := foldPiecewise K_nat h_nat F_G N_idx
  have hg_G_cont : Continuous g_G :=
    (foldPiecewise_step K_nat h_nat F_G F_G.continuous hh_nat_cont hK_nat_closed
      hK_nat_disj hh_nat_fr N_idx).1
  have hg_G_mem_K : ∀ α_idx : Idx, ∀ y ∈ K_G α_idx, g_G y = h_arc α_idx y := by
    intro α_idx y hy
    let m : Fin N_idx := e_idx.symm α_idx
    have hm_eq : e_idx ⟨m.1, m.2⟩ = α_idx := by simp [m]
    have hy_nat : y ∈ K_nat m.1 := by simpa [K_nat, m.2, hm_eq] using hy
    have hres := foldPiecewise_eq_of_mem K_nat h_nat F_G hK_nat_disj m.2 y hy_nat
    simpa [g_G, h_nat, m.2, hm_eq] using hres
  have hg_G_notMem_K : ∀ y : G, (∀ α_idx : Idx, y ∉ K_G α_idx) → g_G y = F_G y := by
    intro y hy
    refine foldPiecewise_eq_of_notMem K_nat h_nat F_G fun m hm ↦ ?_
    simpa [K_nat, hm] using hy (e_idx ⟨m, hm⟩)
  let g : C(X, X) :=
    ⟨fun x ↦ (g_G (r x) : X), continuous_subtype_val.comp (hg_G_cont.comp hr.continuous)⟩
  -- Check g '' U i ⊆ Subtype.val '' G_set i and coverPattern U g = φ
  have hg_mem_G_set : ∀ i : Fin k, ∀ x ∈ U i, g_G (r x) ∈ G_set i := by
    intro i x hx
    by_cases hexK : ∃ α_idx : Idx, r x ∈ K_G α_idx
    · obtain ⟨α_idx, hyK⟩ := hexK
      have hy_core : r x ∈ coverCore V α_idx.1 :=
        hΩ_sub α_idx (hW_G_sub α_idx (hK_G_sub_W α_idx hyK))
      have hi_eq : i = α_idx.1 := eq_of_mem_coverCore_of_mem hy_core hx
      rw [hg_G_mem_K α_idx (r x) hyK, hi_eq]
      exact hpath_mem α_idx _
    · push Not at hexK
      rw [hg_G_notMem_K (r x) hexK]
      exact hG_FG i (mem_image_of_mem F_G hx)
  -- Midpoint witnesses x_{i, j} ∈ U i for j ∈ φ i
  have hex_mid_witness : ∀ i j : Fin k, j ∈ φ i →
      ∃ x : X, x ∈ U i ∧ g x ∈ Subtype.val '' W_G (j, i.succ) := by
    intro i j hj
    let α₀ : Idx := (i, 0)
    let u₀ : ℝ := subintervalU (c_ioo α₀ : ℝ) (d_ioo α₀ : ℝ) k j
    let v₀ : ℝ := subintervalV (c_ioo α₀ : ℝ) (d_ioo α₀ : ℝ) k j
    have hso₀ := subinterval_order (h_ord α₀).1 (h_ord α₀).2.1 (h_ord α₀).2.2 j
    let t_mid : ℝ := (u₀ + v₀) / 2
    have ht_mid_uv : t_mid ∈ Icc u₀ v₀ :=
      ⟨by dsimp [t_mid]; linarith [hso₀.2.2.2.1], by dsimp [t_mid]; linarith [hso₀.2.2.2.1]⟩
    have ht_mid_c''d'' : t_mid ∈ Icc (c'' α₀ : ℝ) (d'' α₀ : ℝ) :=
      ⟨(h_ord α₀).1.le.trans (hso₀.2.2.2.2.2.2.2.1.le.trans ht_mid_uv.1),
        ht_mid_uv.2.trans (hso₀.2.2.2.2.2.2.2.2.le.trans (h_ord α₀).2.2.le)⟩
    let s_mid : Ioo (0 : ℝ) 1 := ⟨t_mid,
      lt_of_lt_of_le (c'' α₀).2.1 ht_mid_c''d''.1,
      lt_of_le_of_lt ht_mid_c''d''.2 (d'' α₀).2.2⟩
    have hs_mid_Icc : s_mid ∈ Icc (c'' α₀) (d'' α₀) := ht_mid_c''d''
    have hs_mid_Icc' : s_mid ∈ Icc (c' α₀) (d' α₀) :=
      ⟨(hc'_lt_c'' α₀).le.trans hs_mid_Icc.1, hs_mid_Icc.2.trans (hd''_lt_d' α₀).le⟩
    let y_mid : G := γ_arc α₀ s_mid
    have hy_mid_K : y_mid ∈ K_G α₀ := ⟨s_mid, hs_mid_Icc, rfl⟩
    have hy_mid_U : (y_mid : X) ∈ U i := by
      have hy_V : y_mid ∈ V i := coverCore_subset V i
        (hΩ_sub α₀ (hW_G_sub α₀ (hK_G_sub_W α₀ hy_mid_K)))
      simpa [U, hr.retraction y_mid] using hy_V
    refine ⟨(y_mid : X), hy_mid_U, ?_⟩
    have hg_eq : g_G (r (y_mid : X)) = path α₀ t_mid := by
      rw [hr.retraction y_mid, hg_G_mem_K α₀ y_mid hy_mid_K]
      dsimp [h_arc, y_mid]
      rw [hτ_ext α₀ s_mid hs_mid_Icc']
    have hpath_eq : path α₀ t_mid = γ_arc (j, i.succ) (affineToIoo u₀ v₀
        (c'' (j, i.succ)) (d'' (j, i.succ)) ((h_ord (j, i.succ)).1.trans
        ((h_ord (j, i.succ)).2.1.trans (h_ord (j, i.succ)).2.2)).le t_mid) :=
      hpath_mid α₀ j hj t_mid ht_mid_uv
    have hmem_K' : g_G (r (y_mid : X)) ∈ K_G (j, i.succ) := by
      rw [hg_eq, hpath_eq]
      exact ⟨_, mem_Icc_affineToIoo u₀ v₀ (c'' (j, i.succ)) (d'' (j, i.succ)) _ t_mid, rfl⟩
    exact ⟨g_G (r (y_mid : X)), hK_G_sub_W (j, i.succ) hmem_K', rfl⟩
  have hW_sub_U : ∀ i m, (r ⁻¹' W_G (i, m)) ⊆ U i := fun i m x hx ↦
    coverCore_subset V i (hΩ_sub (i, m) (hW_G_sub (i, m) hx))
  have hpat_eq : ∀ i, coverPattern U g i = φ i := by
    intro i
    ext j
    rw [mem_coverPattern_iff]
    refine ⟨fun ⟨z, ⟨x, hxU, hxz⟩, hgxU⟩ ↦ ?_, fun hj ↦ ?_⟩
    · subst hxz
      have hgG : g_G (r x) ∈ G_set i := hg_mem_G_set i x hxU
      have hgjV : g_G (r x) ∈ V j := by simpa [U, g, hr.retraction] using hgxU
      by_contra hjφ
      exact (hG_disj i j hjφ).le_bot ⟨subset_closure hgG, subset_closure hgjV⟩
    · obtain ⟨x, hxU, y, hyW, hgy⟩ := hex_mid_witness i j hj
      have hgxU : g x ∈ U j := hW_sub_U j i.succ (by
        change r (g x) ∈ W_G (j, i.succ)
        rw [← hgy, hr.retraction y]
        exact hyW)
      exact ⟨g x, ⟨x, hxU, rfl⟩, hgxU⟩
  have hdisj_cl : ∀ i, ∀ j ∉ coverPattern U g i,
      Disjoint (closure (g '' U i)) (closure (U j)) := by
    intro i j hj_not
    rw [hpat_eq i] at hj_not
    have hsub_cl : closure (g '' U i) ⊆ Subtype.val '' closure (G_set i) := by
      have himg_sub : g '' U i ⊆ Subtype.val '' closure (G_set i) := by
        rintro _ ⟨x, hxU, rfl⟩
        exact ⟨g_G (r x), subset_closure (hg_mem_G_set i x hxU), rfl⟩
      have hcomp_cl : IsClosed (Subtype.val '' closure (G_set i)) :=
        ((isClosed_closure : IsClosed (closure (G_set i))).isCompact.image
          continuous_subtype_val).isClosed
      exact closure_minimal himg_sub hcomp_cl
    rw [disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨y, hyG, rfl⟩ := hsub_cl hz₁
    have hyV : y ∈ closure (V j) := by
      have h1 : (y : X) ∈ r ⁻¹' closure (V j) := hr.continuous.closure_preimage_subset (V j) hz₂
      change r (y : X) ∈ closure (V j) at h1
      rwa [hr.retraction y] at h1
    exact (hG_disj i j hj_not).le_bot ⟨hyG, hyV⟩
  -- Step 6: Define W, coord, c, d, ι₀ and choose β > 0
  let W : Idx → Set X := fun α_idx ↦ r ⁻¹' W_G α_idx
  let coord : Idx → X → ℝ := fun α_idx x ↦ τ_ext α_idx (r x : X)
  let c : Idx → ℝ := fun α_idx ↦ (c_ioo α_idx : ℝ)
  let d : Idx → ℝ := fun α_idx ↦ (d_ioo α_idx : ℝ)
  have hcoord_cont : ∀ α_idx : Idx, Continuous (coord α_idx) := fun α_idx ↦
    (τ_ext α_idx).continuous.comp (continuous_subtype_val.comp hr.continuous)
  have hcoord_arc : ∀ (α_idx : Idx) (t : Ioo (0 : ℝ) 1),
      t ∈ Icc (c' α_idx) (d' α_idx) → coord α_idx (γ_arc α_idx t : X) = (t : ℝ) := by
    intro α_idx t ht
    dsimp [coord]
    rw [hr.retraction (γ_arc α_idx t)]
    exact hτ_ext α_idx t ht
  -- Positive radius families for β
  have hex_β₁ : ∀ p : Fin k × Fin k, ∃ δ : ℝ, 0 < δ ∧
      (p.2 ∉ φ p.1 → ∀ a ∈ closure (g '' U p.1), ∀ b ∈ closure (U p.2), δ ≤ dist a b) := by
    rintro ⟨i, j⟩
    by_cases hij : j ∈ φ i
    · exact ⟨1, zero_lt_one, fun h ↦ absurd hij h⟩
    · have hij' : j ∉ coverPattern U g i := (hpat_eq i) ▸ hij
      obtain ⟨xᵢ, hxᵢ⟩ := hU_ne i
      obtain ⟨xⱼ, hxⱼ⟩ := hU_ne j
      have hA_comp : IsCompact (closure (g '' U i)) :=
        (isClosed_closure : IsClosed (closure (g '' U i))).isCompact
      have hB_comp : IsCompact (closure (U j)) :=
        (isClosed_closure : IsClosed (closure (U j))).isCompact
      obtain ⟨δ, hδ, hdist⟩ := exists_pos_le_dist_of_isCompact_disjoint
        hA_comp ⟨g xᵢ, subset_closure ⟨xᵢ, hxᵢ, rfl⟩⟩
        hB_comp ⟨xⱼ, subset_closure hxⱼ⟩ (hdisj_cl i j hij')
      exact ⟨δ, hδ, fun _ ↦ hdist⟩
  choose β₁_fn hβ₁_pos hβ₁_spec using hex_β₁
  have hex_β₂ : ∀ p : Fin k × Fin k, ∃ δ : ℝ, 0 < δ ∧
      (p.2 ∈ φ p.1 → ∃ x ∈ U p.1, Metric.ball (g x) δ ⊆ U p.2) := by
    rintro ⟨i, j⟩
    by_cases hij : j ∈ φ i
    · obtain ⟨x, hxU, y, hyW, hgy⟩ := hex_mid_witness i j hij
      have hgxU : g x ∈ U j := hW_sub_U j i.succ (by
        change r (g x) ∈ W_G (j, i.succ)
        rw [← hgy, hr.retraction y]
        exact hyW)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hU_open j).mem_nhds hgxU)
      exact ⟨δ, hδ, fun _ ↦ ⟨x, hxU, hball⟩⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hij⟩
  choose β₂_fn hβ₂_pos hβ₂_spec using hex_β₂
  have hex_β₃ : ∀ α_idx : Idx, ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ (Subtype.val '' K_G α_idx), Metric.ball z δ ⊆ W α_idx := by
    intro α_idx
    have hK_sub_X : Subtype.val '' K_G α_idx ⊆ W α_idx := by
      rintro _ ⟨y, hyK, rfl⟩
      simpa [W, hr.retraction y] using hK_G_sub_W α_idx hyK
    have hcd'' : (c'' α_idx : ℝ) ≤ (d'' α_idx : ℝ) :=
      ((h_ord α_idx).1.trans ((h_ord α_idx).2.1.trans (h_ord α_idx).2.2)).le
    have hKne : (Subtype.val '' K_G α_idx).Nonempty :=
      ⟨_, ⟨γ_arc α_idx (c'' α_idx), ⟨c'' α_idx, left_mem_Icc.mpr hcd'', rfl⟩, rfl⟩⟩
    exact exists_pos_ball_subset_of_isCompact_of_isOpen
      ((hK_G_comp α_idx).image continuous_subtype_val) hKne
      ((hW_G_open α_idx).preimage hr.continuous) hK_sub_X
  choose β₃_fn hβ₃_pos hβ₃_spec using hex_β₃
  have hex_β₄ : ∀ α_idx : Idx, ∃ δ : ℝ, 0 < δ ∧
      ∀ w : X, dist w (γ_arc α_idx (c'' α_idx) : X) < δ → coord α_idx w ≤ c α_idx := by
    intro α_idx
    have hgap : 0 < c α_idx - (c'' α_idx : ℝ) := sub_pos.mpr (h_ord α_idx).1
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (hcoord_cont α_idx).continuousAt (c α_idx - (c'' α_idx : ℝ)) hgap
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    have hc''_mem : c'' α_idx ∈ Icc (c' α_idx) (d' α_idx) :=
      ⟨(hc'_lt_c'' α_idx).le, ((h_ord α_idx).1.trans
        ((h_ord α_idx).2.1.trans ((h_ord α_idx).2.2.trans (hd''_lt_d' α_idx)))).le⟩
    have hdist_r : dist (coord α_idx w) (c'' α_idx : ℝ) < c α_idx - (c'' α_idx : ℝ) := by
      simpa [hcoord_arc α_idx (c'' α_idx) hc''_mem] using hball hw
    rw [Real.dist_eq, abs_lt] at hdist_r
    linarith
  choose β₄_fn hβ₄_pos hβ₄_spec using hex_β₄
  have hex_β₅ : ∀ α_idx : Idx, ∃ δ : ℝ, 0 < δ ∧
      ∀ w : X, dist w (γ_arc α_idx (d'' α_idx) : X) < δ → d α_idx ≤ coord α_idx w := by
    intro α_idx
    have hgap : 0 < (d'' α_idx : ℝ) - d α_idx := sub_pos.mpr (h_ord α_idx).2.2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (hcoord_cont α_idx).continuousAt ((d'' α_idx : ℝ) - d α_idx) hgap
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    have hd''_mem : d'' α_idx ∈ Icc (c' α_idx) (d' α_idx) :=
      ⟨((hc'_lt_c'' α_idx).trans ((h_ord α_idx).1.trans
        ((h_ord α_idx).2.1.trans (h_ord α_idx).2.2))).le, (hd''_lt_d' α_idx).le⟩
    have hdist_r : dist (coord α_idx w) (d'' α_idx : ℝ) < (d'' α_idx : ℝ) - d α_idx := by
      simpa [hcoord_arc α_idx (d'' α_idx) hd''_mem] using hball hw
    rw [Real.dist_eq, abs_lt] at hdist_r
    linarith
  choose β₅_fn hβ₅_pos hβ₅_spec using hex_β₅
  let p₀ : Fin k × Fin k := (⟨0, hk⟩, ⟨0, hk⟩)
  let α₀ : Idx := (⟨0, hk⟩, 0)
  let b₁ : ℝ := Finset.univ.inf' ⟨p₀, Finset.mem_univ p₀⟩ β₁_fn
  let b₂ : ℝ := Finset.univ.inf' ⟨p₀, Finset.mem_univ p₀⟩ β₂_fn
  let b₃ : ℝ := Finset.univ.inf' ⟨α₀, Finset.mem_univ α₀⟩ β₃_fn
  let b₄ : ℝ := Finset.univ.inf' ⟨α₀, Finset.mem_univ α₀⟩ β₄_fn
  let b₅ : ℝ := Finset.univ.inf' ⟨α₀, Finset.mem_univ α₀⟩ β₅_fn
  have hb₁_pos : 0 < b₁ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hβ₁_pos p
  have hb₂_pos : 0 < b₂ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hβ₂_pos p
  have hb₃_pos : 0 < b₃ := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hβ₃_pos a
  have hb₄_pos : 0 < b₄ := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hβ₄_pos a
  have hb₅_pos : 0 < b₅ := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hβ₅_pos a
  let β : ℝ := min b₁ (min b₂ (min b₃ (min b₄ b₅)))
  have hβ_pos : 0 < β := lt_min hb₁_pos (lt_min hb₂_pos (lt_min hb₃_pos (lt_min hb₄_pos hb₅_pos)))
  have hβ_le₁ : ∀ p, β ≤ β₁_fn p := fun p ↦
    (min_le_left _ _).trans (Finset.inf'_le β₁_fn (Finset.mem_univ p))
  have hβ_le₂ : ∀ p, β ≤ β₂_fn p := fun p ↦
    ((min_le_right _ _).trans (min_le_left _ _)).trans
      (Finset.inf'_le β₂_fn (Finset.mem_univ p))
  have hβ_le₃ : ∀ a, β ≤ β₃_fn a := fun a ↦
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (Finset.inf'_le β₃_fn (Finset.mem_univ a))
  have hβ_le₄ : ∀ a, β ≤ β₄_fn a := fun a ↦
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))).trans
      (Finset.inf'_le β₄_fn (Finset.mem_univ a))
  have hβ_le₅ : ∀ a, β ≤ β₅_fn a := fun a ↦
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))).trans
      (Finset.inf'_le β₅_fn (Finset.mem_univ a))
  -- Define ι₀
  let ι₀ : Fin k → ℝ → X := fun i τ ↦
    (γ_arc (i, 0) (affineToIoo 0 1 (c_ioo (i, 0)) (d_ioo (i, 0))
      (h_ord (i, 0)).2.1.le τ) : X)
  refine ⟨k, hk, U, g, β, W, coord, c, d, ι₀, hβ_pos, fun a ↦ (h_ord a).2.1, ?_, hU_open,
    hU_univ, ?_, hW_sub_U, fun i m ↦ hcoord_cont (i, m), ?_, ?_, ?_, ?_, ?_, hdisj_cl, ?_⟩
  · -- dist g f < ε
    rw [ContinuousMap.dist_lt_iff hε]
    intro x
    by_cases hexK : ∃ α_idx : Idx, r x ∈ K_G α_idx
    · obtain ⟨α_idx, hyK⟩ := hexK
      let i : Fin k := α_idx.1
      have hxU : x ∈ U i := coverCore_subset V i
        (hΩ_sub α_idx (hW_G_sub α_idx (hK_G_sub_W α_idx hyK)))
      have hgG : g_G (r x) ∈ G_set i := hg_mem_G_set i x hxU
      obtain ⟨l, hlφ, hglV⟩ := mem_iUnion₂.mp (hG_sub i hgG)
      have hgxU : g x ∈ U l := by simpa [U, g, hr.retraction] using hglV
      obtain ⟨m', hm'F, y_lm, hy_l, hy_m'⟩ := hlφ
      have hU_lm : (U l ∩ U m').Nonempty :=
        ⟨(y_lm : X), by simp [U, hr.retraction, hy_l], by simp [U, hr.retraction, hy_m']⟩
      obtain ⟨z, hzl, hzm'⟩ := hU_lm
      obtain ⟨y_F, ⟨y_i, hy_iV, hy_FV⟩, hy_Fm'⟩ := hm'F
      let x₀ : X := (y_i : X)
      have hx₀U : x₀ ∈ U i := by simpa [U, x₀, hr.retraction] using hy_iV
      have hFx₀U : F x₀ ∈ U m' := by
        simpa [U, F, F_toX, x₀, hr.retraction, hy_FV] using hy_Fm'
      have hd1 : dist (g x) z < 3 * γ := hU_diam l (g x) hgxU z hzl
      have hd2 : dist z (F x₀) < 3 * γ := hU_diam m' z hzm' (F x₀) hFx₀U
      have hd3 : dist (F x₀) (f x₀) < α / 3 :=
        (ContinuousMap.dist_apply_le_dist x₀).trans_lt hF_dist
      have hd4 : dist (f x₀) (f x) < ε / 5 :=
        huc_α' x₀ x ((hU_diam i x₀ hx₀U x hxU).trans_le (by linarith))
      calc dist (g x) (f x)
          ≤ dist (g x) (f x₀) + dist (f x₀) (f x) := dist_triangle _ _ _
        _ ≤ (dist (g x) z + dist z (F x₀) + dist (F x₀) (f x₀)) + dist (f x₀) (f x) :=
            add_le_add (dist_triangle4 (g x) z (F x₀) (f x₀)) le_rfl
        _ < (3 * γ + 3 * γ + α / 3) + ε / 5 :=
            add_lt_add (add_lt_add (add_lt_add hd1 hd2) hd3) hd4
        _ < ε := by linarith
    · push Not at hexK
      have hgx_eq : g x = F x := by
        dsimp [g, F, F_toX]
        rw [hg_G_notMem_K (r x) hexK]
      rw [hgx_eq]
      exact (ContinuousMap.dist_apply_le_dist x).trans_lt ((hF_dist).trans (by linarith))
  · -- diam U i < ε
    intro i x hx y hy
    exact (hU_diam i x hx y hy).trans (by linarith)
  · -- ContinuousOn (ι₀ i) (Icc 0 1)
    intro i
    exact (continuous_subtype_val.comp ((hγ_emb (i, 0)).continuous.comp
      (continuous_affineToIoo 0 1 (c_ioo (i, 0)) (d_ioo (i, 0))
        (h_ord (i, 0)).2.1.le))).continuousOn
  · -- coord (i, 0) (ι₀ i 0) = c (i, 0)
    intro i
    have haff0 : affineToIoo 0 1 (c_ioo (i, 0)) (d_ioo (i, 0)) (h_ord (i, 0)).2.1.le 0 =
        c_ioo (i, 0) :=
      affineToIoo_of_le zero_lt_one (c_ioo (i, 0)) (d_ioo (i, 0)) (h_ord (i, 0)).2.1.le le_rfl
    have hc_mem : c_ioo (i, 0) ∈ Icc (c' (i, 0)) (d' (i, 0)) :=
      ⟨(hc'_lt_c (i, 0)).le, ((hc_lt_d (i, 0)).trans (hd_lt_d' (i, 0))).le⟩
    dsimp [ι₀]
    rw [haff0, hcoord_arc (i, 0) (c_ioo (i, 0)) hc_mem]
  · -- coord (i, 0) (ι₀ i 1) = d (i, 0)
    intro i
    have haff1 : affineToIoo 0 1 (c_ioo (i, 0)) (d_ioo (i, 0)) (h_ord (i, 0)).2.1.le 1 =
        d_ioo (i, 0) :=
      affineToIoo_of_ge zero_lt_one (c_ioo (i, 0)) (d_ioo (i, 0)) (h_ord (i, 0)).2.1.le le_rfl
    have hd_mem : d_ioo (i, 0) ∈ Icc (c' (i, 0)) (d' (i, 0)) :=
      ⟨((hc'_lt_c (i, 0)).trans (hc_lt_d (i, 0))).le, (hd_lt_d' (i, 0)).le⟩
    dsimp [ι₀]
    rw [haff1, hcoord_arc (i, 0) (d_ioo (i, 0)) hd_mem]
  · -- ι₀ i τ ∈ W (i, 0) ∧ coord (i, 0) (ι₀ i τ) ∈ Icc (c (i, 0)) (d (i, 0))
    intro i τ _
    let s := affineToIoo 0 1 (c_ioo (i, 0)) (d_ioo (i, 0)) (h_ord (i, 0)).2.1.le τ
    have hs_Icc : s ∈ Icc (c_ioo (i, 0)) (d_ioo (i, 0)) :=
      mem_Icc_affineToIoo 0 1 (c_ioo (i, 0)) (d_ioo (i, 0)) (h_ord (i, 0)).2.1.le τ
    have hs_Ioo : s ∈ Ioo (c' (i, 0)) (d' (i, 0)) :=
      ⟨(hc'_lt_c (i, 0)).trans_le hs_Icc.1, hs_Icc.2.trans_lt (hd_lt_d' (i, 0))⟩
    have hs_Icc' : s ∈ Icc (c' (i, 0)) (d' (i, 0)) := Ioo_subset_Icc_self hs_Ioo
    refine ⟨?_, ?_⟩
    · have hyW : γ_arc (i, 0) s ∈ W_G (i, 0) := hW_G_eq (i, 0) ▸ ⟨s, hs_Ioo, rfl⟩
      simpa [W, ι₀, s, hr.retraction] using hyW
    · change coord (i, 0) (γ_arc (i, 0) s : X) ∈ Icc (c_ioo (i, 0) : ℝ) (d_ioo (i, 0) : ℝ)
      rw [hcoord_arc (i, 0) s hs_Icc']
      exact hs_Icc
  · -- Pattern stability for dist h g < β
    intro h hdist_hg
    ext i j
    rw [hpat_eq i, mem_coverPattern_iff]
    refine ⟨fun ⟨z, ⟨x, hxU, hxz⟩, hhxU⟩ ↦ ?_, fun hij ↦ ?_⟩
    · subst hxz
      by_contra hij_not
      have hle : β₁_fn (i, j) ≤ dist (g x) (h x) :=
        hβ₁_spec (i, j) (show (i, j).2 ∉ φ (i, j).1 from hij_not)
          (g x) (subset_closure ⟨x, hxU, rfl⟩) (h x) (subset_closure hhxU)
      have hlt : dist (g x) (h x) < β :=
        dist_comm (h x) (g x) ▸ (ContinuousMap.dist_apply_le_dist x).trans_lt hdist_hg
      linarith [hβ_le₁ (i, j)]
    · obtain ⟨x, hxU, hball⟩ := hβ₂_spec (i, j) hij
      have hlt : dist (h x) (g x) < β₂_fn (i, j) :=
        ((ContinuousMap.dist_apply_le_dist x).trans_lt hdist_hg).trans_le (hβ_le₂ (i, j))
      exact ⟨h x, ⟨x, hxU, rfl⟩, hball hlt⟩
  · -- Shadowing / Markov transition across subintervals
    intro i m j hj_pat
    have hj : j ∈ φ i := (hpat_eq i) ▸ hj_pat
    let α_idx : Idx := (i, m)
    let α'_idx : Idx := (j, i.succ)
    let u : ℝ := subintervalU (c α_idx) (d α_idx) k j
    let v : ℝ := subintervalV (c α_idx) (d α_idx) k j
    have hso := subinterval_order (h_ord α_idx).1 (h_ord α_idx).2.1 (h_ord α_idx).2.2 j
    refine ⟨u, v, hso.2.2.2.2.2.2.2.1, hso.2.2.2.1, hso.2.2.2.2.2.2.2.2, ?_⟩
    intro p q hpq ψ ψ' _ _ hψp_W hψp_c hψq_W hψq_c hψ_Icc hψ'_dist
    have hc''d''_α' : (c'' α'_idx : ℝ) ≤ (d'' α'_idx : ℝ) :=
      ((h_ord α'_idx).1.trans ((h_ord α'_idx).2.1.trans (h_ord α'_idx).2.2)).le
    have hg_img : ∀ τ ∈ Icc p q,
        g (ψ τ) = (γ_arc α'_idx (affineToIoo u v (c'' α'_idx) (d'' α'_idx)
          hc''d''_α' (coord α_idx (ψ τ))) : X) := by
      intro τ hτ
      obtain ⟨hψτ_W, hψτ_uv⟩ := hψ_Icc τ hτ
      have hrW : r (ψ τ) ∈ W_G α_idx := hψτ_W
      rw [hW_G_eq α_idx] at hrW
      obtain ⟨t_τ, ht_Ioo, hrt⟩ := hrW
      have ht_Icc' : t_τ ∈ Icc (c' α_idx) (d' α_idx) := Ioo_subset_Icc_self ht_Ioo
      have hcoord_eq : coord α_idx (ψ τ) = (t_τ : ℝ) := by
        dsimp [coord]
        rw [← hrt]
        exact hτ_ext α_idx t_τ ht_Icc'
      have ht_c''d'' : t_τ ∈ Icc (c'' α_idx) (d'' α_idx) := by
        have h1 : (c'' α_idx : ℝ) ≤ (t_τ : ℝ) :=
          (h_ord α_idx).1.le.trans (hso.2.2.2.2.2.2.2.1.le.trans (hcoord_eq ▸ hψτ_uv.1))
        have h2 : (t_τ : ℝ) ≤ (d'' α_idx : ℝ) :=
          (hcoord_eq ▸ hψτ_uv.2).trans (hso.2.2.2.2.2.2.2.2.le.trans (h_ord α_idx).2.2.le)
        exact ⟨h1, h2⟩
      have hrK : r (ψ τ) ∈ K_G α_idx := ⟨t_τ, ht_c''d'', hrt⟩
      have hgG_eq : g_G (r (ψ τ)) = path α_idx (coord α_idx (ψ τ)) :=
        hg_G_mem_K α_idx (r (ψ τ)) hrK
      dsimp [g]
      rw [hgG_eq, hpath_mid α_idx j hj (coord α_idx (ψ τ)) hψτ_uv]
    refine ⟨fun τ hτ ↦ ?_, ?_, ?_⟩
    · have hg_mem_K' : g (ψ τ) ∈ Subtype.val '' K_G α'_idx := by
        rw [hg_img τ hτ]
        exact ⟨_, ⟨_, mem_Icc_affineToIoo u v (c'' α'_idx) (d'' α'_idx)
          hc''d''_α' (coord α_idx (ψ τ)), rfl⟩, rfl⟩
      have hlt : dist (ψ' τ) (g (ψ τ)) < β₃_fn α'_idx :=
        (hψ'_dist τ hτ).trans_le (hβ_le₃ α'_idx)
      exact hβ₃_spec α'_idx (g (ψ τ)) hg_mem_K' hlt
    · have hp_mem : p ∈ Icc p q := left_mem_Icc.mpr hpq
      have hgp_eq : g (ψ p) = (γ_arc α'_idx (c'' α'_idx) : X) := by
        rw [hg_img p hp_mem, hψp_c,
          affineToIoo_of_le hso.2.2.2.1 (c'' α'_idx) (d'' α'_idx) hc''d''_α' le_rfl]
      have hlt : dist (ψ' p) (γ_arc α'_idx (c'' α'_idx) : X) < β₄_fn α'_idx := by
        rw [← hgp_eq]
        exact (hψ'_dist p hp_mem).trans_le (hβ_le₄ α'_idx)
      exact hβ₄_spec α'_idx (ψ' p) hlt
    · have hq_mem : q ∈ Icc p q := right_mem_Icc.mpr hpq
      have hgq_eq : g (ψ q) = (γ_arc α'_idx (d'' α'_idx) : X) := by
        rw [hg_img q hq_mem, hψq_c,
          affineToIoo_of_ge hso.2.2.2.1 (c'' α'_idx) (d'' α'_idx) hc''d''_α' le_rfl]
      have hlt : dist (ψ' q) (γ_arc α'_idx (d'' α'_idx) : X) < β₅_fn α'_idx := by
        rw [← hgq_eq]
        exact (hψ'_dist q hq_mem).trans_le (hβ_le₅ α'_idx)
      exact hβ₅_spec α'_idx (ψ' q) hlt

end MainTheorem

end Papers.arxiv_2608_28845

end
