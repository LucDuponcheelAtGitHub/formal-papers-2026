module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.LocalCI
public import Papers.arxiv_2610_25391.MessageEstimation
public import Papers.arxiv_2610_25391.HighDegOccupancy
public import Papers.arxiv_2610_25391.DegeneracyRecoloring
public import Papers.arxiv_2610_25391.DecoratedPathMoment
public import Papers.arxiv_2610_25391.RandomGraphLocality
public import Papers.arxiv_2610_25391.CouplingSpectral

/-!
# Coupling and Spectral Independence for Sparse Random Graph Colorings

This module proves Lemma `lem:many-good-nodes-to-boundary`, Theorem `thm:coupling-independence`,
and Corollary `cor:spectral-independence` from Section 4 of `arXiv:2610.25391v2`.

## Main Results

* `many_good_nodes_to_boundary`: On locally tree-or-unicyclic neighborhoods with sparse high-degree
  paths, every non-zero boundary cost vertex on the contracted tree has at least `L / 8` good
  nodes strictly preceding it along the path from the root.
* `coupling_independence`: For every `η ∈ (0, 1)`, sufficiently large `d > 1`, and `q ≥ (1 + η) d`,
  the uniform `q`-coloring distribution (and every feasible list-coloring instance) on `G(n, d/n)`
  is `O_{η,d}(log n)`-coupling independent with probability tending to `1`.
* `spectral_independence`: As a consequence, `μ_{G,q}` is `O_{η,d}(log n)`-spectrally independent
  with probability tending to `1`.
-/

namespace Papers.arxiv_2610_25391

open Filter Topology MeasureTheory ProbabilityTheory

public section

attribute [local instance] fintypeContractedNode decidableEqContractedNode

private lemma dist_triangle_reachable {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hvw.exists_walk_length_eq_dist
  calc
    G.dist u w ≤ (p.append q).length := SimpleGraph.dist_le (p.append q)
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = G.dist u v + G.dist v w := by rw [hp, hq]

private lemma cycleVerts_subset_closedBall_two {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n} {L : ℕ} (hloc : G ∈ EventLocalTreeOrUnicyclic n (5 * L)) :
    ∀ x ∈ cycleVerts G (localJ G v L), (x : Fin n) ∈ closedBall G v (2 * L) := by
  classical
  intro x hx
  by_cases hT2 : (SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree
  · have hJeq : localJ G v L = closedBall G v (2 * L) :=
      localJ_eq_closedBall_two_of_isTree G v L hT2
    have hTJ : (SimpleGraph.induce (localJ G v L : Set (Fin n)) G).IsTree := by
      rw [hJeq]
      exact hT2
    rw [cycleVerts_eq_empty_of_isTree G (localJ G v L) hTJ] at hx
    exact (Finset.notMem_empty x hx).elim
  · have hJeq : localJ G v L = closedBall G v (4 * L) :=
      localJ_eq_closedBall_four_of_not_isTree G v L hT2
    have hconn2 : (SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).Connected :=
      connected_induce_closedBall G v (2 * L)
    have hnotAcyc2 :
        ¬(SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsAcyclic := by
      intro ha
      exact hT2 ⟨hconn2, ha⟩
    have hexCyc :
        ∃ (a : ↥(closedBall G v (2 * L) : Set (Fin n)))
          (c : (SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).Walk a a),
          c.IsCycle := by
      by_contra hnone
      push Not at hnone
      exact hnotAcyc2 (fun u c hc ↦ hnone u c hc)
    obtain ⟨a, c, hc⟩ := hexCyc
    have hsub : (closedBall G v (2 * L) : Set (Fin n)) ⊆ (localJ G v L : Set (Fin n)) := by
      intro w hw
      change w ∈ closedBall G v (2 * L) at hw
      change w ∈ localJ G v L
      rw [hJeq]
      exact closedBall_mono G (v := v) (by omega : 2 * L ≤ 4 * L) hw
    let f :
        SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G →g
          SimpleGraph.induce (localJ G v L : Set (Fin n)) G :=
      { toFun := fun u ↦ ⟨u.1, hsub u.2⟩
        map_rel' := fun h ↦ h }
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ hu
      exact Subtype.ext (congrArg (fun z : ↥(localJ G v L : Set (Fin n)) ↦ z.1) hu)
    let c' := c.map f
    have hc' : c'.IsCycle := hc.map hf_inj
    have hnotAcycJ : ¬(SimpleGraph.induce (localJ G v L : Set (Fin n)) G).IsAcyclic := by
      intro ha
      exact ha c' hc'
    have hnotTJ : ¬(SimpleGraph.induce (localJ G v L : Set (Fin n)) G).IsTree := by
      intro ht
      exact hnotAcycJ ht.isAcyclic
    have hTU : IsTreeOrUnicyclic (SimpleGraph.induce (localJ G v L : Set (Fin n)) G) :=
      isTreeOrUnicyclic_localJ_of_mem_eventLocalTreeOrUnicyclic hloc (by omega) v
    rw [isTreeOrUnicyclic_iff_isTree_or_isUnicyclic] at hTU
    have hU : (SimpleGraph.induce (localJ G v L : Set (Fin n)) G).IsUnicyclic :=
      hTU.resolve_left hnotTJ
    let γ := SimpleGraph.SimpleCycle.ofWalk c' hc'
    rw [mem_cycleVerts_iff_of_isUnicyclic G (localJ G v L) hU γ x] at hx
    obtain ⟨e, he_mem, hxe⟩ := hx
    rw [SimpleGraph.SimpleCycle.edges_ofWalk] at he_mem
    have he_walk : e ∈ c'.edges := by
      simpa using he_mem
    have hx_supp : x ∈ c'.support := SimpleGraph.Walk.mem_support_of_mem_edges he_walk hxe
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx_supp
    obtain ⟨y, _, hy_eq⟩ := hx_supp
    have hy2 : (y : Fin n) ∈ closedBall G v (2 * L) := y.2
    have hxy : (x : Fin n) = y.1 :=
      (congrArg (fun z : ↥(localJ G v L : Set (Fin n)) ↦ z.1) hy_eq).symm
    rw [hxy]
    exact hy2

private lemma contractCostZ_pos_info {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n} {L r R : ℕ} (hloc : G ∈ EventLocalTreeOrUnicyclic n (5 * L))
    (hRad : r + R + 3 ≤ 2 * L) {u : ContractedNode G (localJ G v L)}
    (huZ : 0 < contractCostZ G (localJ G v L) r R u) :
    let J := localJ G v L
    isCycleNode G J u = false ∧
      ∃ z : ↥J,
        contractNode G J z = u ∧
          z ∈ contractBoundary G J r R ∧
          2 * L + 1 ≤ G.dist v z.1 + (r + R + 3) ∧
          (¬(SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree →
            4 * L + 1 ≤ G.dist v z.1 + (r + R + 3)) := by
  classical
  intro J
  have hnotCyc : isCycleNode G J u = false := by
    by_contra hcyc
    have hcycT : isCycleNode G J u = true := by
      cases h : isCycleNode G J u <;> simp_all
    rw [contractCostZ_of_isCycleNode hcycT] at huZ
    have hpos_card : 0 < {x ∈ cycleVerts G J | x ∈ contractBoundary G J r R}.card := by
      exact_mod_cast huZ
    obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hpos_card
    simp only [Finset.mem_filter] at hc_mem
    obtain ⟨hc_cyc, hc_bnd⟩ := hc_mem
    have hc_ball : (c : Fin n) ∈ closedBall G v (2 * L) :=
      cycleVerts_subset_closedBall_two hloc c hc_cyc
    rw [mem_closedBall] at hc_ball
    rw [mem_contractBoundary] at hc_bnd
    obtain ⟨x, hxJ, hreach_cx, hdist_cx⟩ := hc_bnd
    have hreach_vx : G.Reachable v x := hc_ball.1.trans hreach_cx
    have hdist_vx : G.dist v x ≤ 4 * L := by
      calc
        G.dist v x ≤ G.dist v c.1 + G.dist c.1 x := dist_triangle_reachable hc_ball.1 hreach_cx
        _ ≤ 2 * L + (r + R + 3) := Nat.add_le_add hc_ball.2 hdist_cx
        _ ≤ 4 * L := by omega
    have hT2 : ¬(SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree := by
      intro hT2
      have hJeq : J = closedBall G v (2 * L) := localJ_eq_closedBall_two_of_isTree G v L hT2
      have hTJ : (SimpleGraph.induce (J : Set (Fin n)) G).IsTree := by
        rw [show J = closedBall G v (2 * L) from hJeq]
        exact hT2
      rw [cycleVerts_eq_empty_of_isTree G J hTJ] at hc_cyc
      exact Finset.notMem_empty c hc_cyc
    have hx_ball4 : x ∈ closedBall G v (4 * L) := by
      rw [mem_closedBall]
      exact ⟨hreach_vx, hdist_vx⟩
    have hx_inJ : x ∈ J := by
      change x ∈ localJ G v L
      rw [localJ_eq_closedBall_four_of_not_isTree G v L hT2]
      exact hx_ball4
    exact hxJ hx_inJ
  refine ⟨hnotCyc, ?_⟩
  obtain ⟨z, hz_eq, _⟩ := existsUnique_contractNode_of_isCycleNode_false hnotCyc
  have hz_bnd : z ∈ contractBoundary G J r R := by
    by_contra hnb
    have hz_cyc : isCycleNode G J (contractNode G J z) = false := by
      rw [hz_eq]
      exact hnotCyc
    have h0 := contractCostZ_of_not_isCycleNode_notMem_boundary (r := r) (R := R) hz_cyc hnb
    rw [hz_eq] at h0
    linarith
  rw [mem_contractBoundary] at hz_bnd
  obtain ⟨x, hxJ, hreach_zx, hdist_zx⟩ := hz_bnd
  have hz_ball4 : (z : Fin n) ∈ closedBall G v (4 * L) := localJ_subset_closedBall G v L z.2
  rw [mem_closedBall] at hz_ball4
  have hreach_vx : G.Reachable v x := hz_ball4.1.trans hreach_zx
  have htri : G.dist v x ≤ G.dist v z.1 + (r + R + 3) :=
    (dist_triangle_reachable hz_ball4.1 hreach_zx).trans (Nat.add_le_add_left hdist_zx _)
  have h2 : 2 * L + 1 ≤ G.dist v x := by
    by_contra hle
    have hle' : G.dist v x ≤ 2 * L := by omega
    have hx2 : x ∈ closedBall G v (2 * L) := (mem_closedBall).2 ⟨hreach_vx, hle'⟩
    exact hxJ (by
      by_cases hT2 : (SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree
      · rw [show J = closedBall G v (2 * L) from localJ_eq_closedBall_two_of_isTree G v L hT2]
        exact hx2
      · rw [show J = closedBall G v (4 * L) from localJ_eq_closedBall_four_of_not_isTree G v L hT2]
        exact closedBall_mono G (v := v) (by omega : 2 * L ≤ 4 * L) hx2)
  refine ⟨z, hz_eq, (mem_contractBoundary).2 ⟨x, hxJ, hreach_zx, hdist_zx⟩, h2.trans htri, ?_⟩
  intro hnotT2
  have h4 : 4 * L + 1 ≤ G.dist v x := by
    by_contra hle
    have hle' : G.dist v x ≤ 4 * L := by omega
    have hx4 : x ∈ closedBall G v (4 * L) := (mem_closedBall).2 ⟨hreach_vx, hle'⟩
    exact hxJ (by
      rw [show J = closedBall G v (4 * L) from localJ_eq_closedBall_four_of_not_isTree G v L hnotT2]
      exact hx4)
  exact h4.trans htri

private lemma contractedTree_walk_lift {V : Type*} {G : SimpleGraph V} {J : Finset V}
    {ω₁ ω₂ : ContractedNode G J} (w : (contractedTree G J).Walk ω₁ ω₂)
    (hnc : ∀ ω ∈ w.support, isCycleNode G J ω = false)
    {x₁ x₂ : ↥J} (hx₁ : contractNode G J x₁ = ω₁) (hx₂ : contractNode G J x₂ = ω₂) :
    ∃ gw : G.Walk x₁.1 x₂.1, gw.length = w.length := by
  induction w generalizing x₁ with
  | @nil u =>
      obtain ⟨z, _, hz_uniq⟩ :=
        existsUnique_contractNode_of_isCycleNode_false (hnc u (by simp))
      have heq : x₁ = x₂ := (hz_uniq x₁ hx₁).trans (hz_uniq x₂ hx₂).symm
      rw [heq]
      exact ⟨.nil, rfl⟩
  | @cons ωa ωb ωc hadj w' ih =>
      have hnc_a : isCycleNode G J ωa = false := hnc ωa (by simp)
      have hnc_b : isCycleNode G J ωb = false := hnc ωb (by simp)
      obtain ⟨xb, hxb, _⟩ := existsUnique_contractNode_of_isCycleNode_false hnc_b
      have hadjJ : (SimpleGraph.induce (J : Set V) G).Adj x₁ xb := by
        rw [← contractedTree_adj_of_not_isCycleNode (hx₁.symm ▸ hnc_a) (hxb.symm ▸ hnc_b)]
        simpa [hx₁, hxb] using hadj
      have hadjG : G.Adj x₁.1 xb.1 := hadjJ
      obtain ⟨gw', hlen'⟩ :=
        ih (fun ω hω ↦ hnc ω (SimpleGraph.Walk.support_subset_support_cons _ _ hω)) hxb hx₂
      exact ⟨SimpleGraph.Walk.cons hadjG gw',
        by simpa [SimpleGraph.Walk.length_cons] using hlen'⟩

private lemma contractedTree_walk_hit_cycle_or_lift {V : Type*} {G : SimpleGraph V} {J : Finset V}
    {ω₁ ω₂ : ContractedNode G J} (w : (contractedTree G J).Walk ω₁ ω₂)
    (hnc₁ : isCycleNode G J ω₁ = false) {x₁ : ↥J} (hx₁ : contractNode G J x₁ = ω₁) :
    (∀ ω ∈ w.support, isCycleNode G J ω = false) ∨
      ∃ c ∈ cycleVerts G J, G.Reachable x₁.1 c.1 ∧ G.dist x₁.1 c.1 ≤ w.length := by
  induction w generalizing x₁ with
  | nil =>
      left
      intro ω hω
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hω
      rwa [hω]
  | @cons ωa ωb ωc hadj w' ih =>
      by_cases hnc_b : isCycleNode G J ωb = false
      · obtain ⟨xb, hxb, _⟩ := existsUnique_contractNode_of_isCycleNode_false hnc_b
        have hadjJ : (SimpleGraph.induce (J : Set V) G).Adj x₁ xb := by
          rw [← contractedTree_adj_of_not_isCycleNode (hx₁.symm ▸ hnc₁) (hxb.symm ▸ hnc_b)]
          simpa [hx₁, hxb] using hadj
        have hadjG : G.Adj x₁.1 xb.1 := hadjJ
        rcases ih hnc_b hxb with hclean | ⟨c, hc_cyc, hreach, hdist⟩
        · left
          intro ω hω
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hω
          rcases hω with rfl | hω'
          · exact hnc₁
          · exact hclean ω hω'
        · right
          refine ⟨c, hc_cyc, (SimpleGraph.Adj.reachable hadjG).trans hreach, ?_⟩
          have htri := dist_triangle_reachable (SimpleGraph.Adj.reachable hadjG) hreach
          have h1 : G.dist x₁.1 xb.1 ≤ 1 := SimpleGraph.dist_le (.cons hadjG .nil)
          simp only [SimpleGraph.Walk.length_cons]
          omega
      · have hcyc_b : isCycleNode G J ωb = true := by
          cases h : isCycleNode G J ωb <;> simp_all
        rw [contractedTree_adj_iff] at hadj
        obtain ⟨_, u, v, hu, hv, hadjJ⟩ := hadj
        obtain ⟨z, _, hz_uniq⟩ := existsUnique_contractNode_of_isCycleNode_false hnc₁
        have hxu : x₁ = u := (hz_uniq x₁ hx₁).trans (hz_uniq u hu).symm
        rw [isCycleNode_eq_true_iff] at hcyc_b
        obtain ⟨c₀, hc₀_cyc, hc₀_eq⟩ := hcyc_b
        have hv_cyc : v ∈ cycleVerts G J := by
          have heq : contractNode G J v = contractNode G J c₀ := hv.trans hc₀_eq.symm
          rw [contractNode_eq_iff] at heq
          rcases heq with rfl | ⟨hv_c, _⟩
          · exact hc₀_cyc
          · exact hv_c
        have hadjG : G.Adj x₁.1 v.1 := hxu ▸ (hadjJ : G.Adj u.1 v.1)
        right
        refine ⟨v, hv_cyc, SimpleGraph.Adj.reachable hadjG, ?_⟩
        have h1 : G.dist x₁.1 v.1 ≤ 1 := SimpleGraph.dist_le (.cons hadjG .nil)
        simp only [SimpleGraph.Walk.length_cons]
        omega

/-- Lemma `lem:many-good-nodes-to-boundary` (`section/coupling-independence.tex`):
if `G ∈ EventLocalTreeOrUnicyclic n (5 * L)` and `G ∈ EventMajorGood n D (L / 4) r`, and `L` is
large enough relative to `r, R`, then any node `u` in `contractedTree G (localJ G v L)` with
positive boundary cost `contractCostZ G J r R u > 0` has at least `L / 8` good nodes strictly
preceding it along the path from the root `ρ = contractNode G J v`. -/
theorem many_good_nodes_to_boundary {n L D R r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hL8 : 8 ≤ L) (hRad : 2 * r + R + 4 ≤ L)
    (hloc : G ∈ EventLocalTreeOrUnicyclic n (5 * L))
    (hmaj : G ∈ EventMajorGood n D (L / 4) r) (v : Fin n) :
    let J := localJ G v L
    let hJ := isTreeOrUnicyclic_localJ_of_mem_eventLocalTreeOrUnicyclic hloc (by omega) v
    let hT := isTree_contractedTree G J hJ
    let ρ := contractNode G J ⟨v, mem_localJ_self G v L⟩
    ∀ u : ContractedNode G J,
      0 < contractCostZ G J r R u →
        L / 8 ≤
          {x ∈ (treePathVertices hT ρ u).erase u |
            contractIsGood G J (highDegVerts G D) r x = true}.card := by
  intro J hJ hT ρ u huZ
  have hRad' : r + R + 3 ≤ 2 * L := by omega
  obtain ⟨hnotCyc_u, z, hz_eq, _, hz_dist2, hz_dist4⟩ :=
    contractCostZ_pos_info (v := v) (L := L) (r := r) (R := R) hloc hRad' huZ
  let p := treePath hT ρ u
  let m := (contractedTree G J).dist ρ u
  have hplen : p.length = m := length_treePath hT ρ u
  have hz_ball4 : (z : Fin n) ∈ closedBall G v (4 * L) := localJ_subset_closedBall G v L z.2
  have hreach_vz : G.Reachable v z.1 := (mem_closedBall.mp hz_ball4).1
  have hsuffix_nc_and_node :
      ∀ k : ℕ, k ≤ m → m - k ≤ L / 4 →
        ∃ xk : ↥J,
          isCycleNode G J (p.getVert k) = false ∧
          contractNode G J xk = p.getVert k ∧
          G.Reachable xk.1 z.1 ∧
          G.dist xk.1 z.1 ≤ m - k ∧
          (¬(SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree →
            2 * L + r + 2 ≤ G.dist v xk.1) := by
    intro k hk hdiff
    suffices hdesc :
        ∀ t : ℕ, t ≤ L / 4 → t ≤ m →
          ∃ xt : ↥J,
            isCycleNode G J (p.getVert (m - t)) = false ∧
            contractNode G J xt = p.getVert (m - t) ∧
            G.Reachable xt.1 z.1 ∧
            G.dist xt.1 z.1 ≤ t ∧
            (¬(SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree →
              2 * L + r + 2 ≤ G.dist v xt.1) by
      have hmt := hdesc (m - k) hdiff (Nat.sub_le m k)
      have hm_sub : m - (m - k) = k := Nat.sub_sub_self hk
      simpa [hm_sub] using hmt
    intro t ht_le ht_m
    induction t with
    | zero =>
        have hpm : p.getVert (m - 0) = u := by
          rw [Nat.sub_zero, ← hplen]
          exact SimpleGraph.Walk.getVert_length p
        refine ⟨z, ?_, ?_, SimpleGraph.Reachable.refl z.1, by simp, ?_⟩
        · rw [hpm]
          exact hnotCyc_u
        · exact hz_eq.trans hpm.symm
        · intro hnotT2
          have h4 := hz_dist4 hnotT2
          omega
    | @succ s ih =>
        obtain ⟨xs, hnc_s, hxs_eq, hreach_sz, hdist_sz, hfar_s⟩ :=
          ih (Nat.le_of_succ_le ht_le) (Nat.le_of_succ_le ht_m)
        have hm_sub_lt : m - (s + 1) < p.length := by
          rw [hplen]
          omega
        have hadj_step :
            (contractedTree G J).Adj (p.getVert (m - (s + 1))) (p.getVert (m - s)) := by
          have hs_eq : m - (s + 1) + 1 = m - s := by omega
          simpa [hs_eq] using SimpleGraph.Walk.adj_getVert_succ p hm_sub_lt
        have hnc_step : isCycleNode G J (p.getVert (m - (s + 1))) = false := by
          by_contra hcyc
          have hcycT : isCycleNode G J (p.getVert (m - (s + 1))) = true := by
            cases h : isCycleNode G J (p.getVert (m - (s + 1))) <;> simp_all
          have hnotT2 : ¬(SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree := by
            intro hT2
            have hJeq : J = closedBall G v (2 * L) := localJ_eq_closedBall_two_of_isTree G v L hT2
            have hTJ : (SimpleGraph.induce (J : Set (Fin n)) G).IsTree := by
              rw [show J = closedBall G v (2 * L) from hJeq]
              exact hT2
            rw [isCycleNode_eq_true_iff] at hcycT
            obtain ⟨c₀, hc₀, _⟩ := hcycT
            rw [cycleVerts_eq_empty_of_isTree G J hTJ] at hc₀
            exact Finset.notMem_empty c₀ hc₀
          have hfar := hfar_s hnotT2
          rw [contractedTree_adj_iff] at hadj_step
          obtain ⟨_, u₀, v₀, hu₀, hv₀, hadjJ⟩ := hadj_step
          rw [isCycleNode_eq_true_iff] at hcycT
          obtain ⟨c₀, hc₀_cyc, hc₀_eq⟩ := hcycT
          have hu₀_cyc : u₀ ∈ cycleVerts G J := by
            have heq : contractNode G J u₀ = contractNode G J c₀ := hu₀.trans hc₀_eq.symm
            rw [contractNode_eq_iff] at heq
            rcases heq with rfl | ⟨hu_c, _⟩
            · exact hc₀_cyc
            · exact hu_c
          obtain ⟨zs, _, hzs_uniq⟩ := existsUnique_contractNode_of_isCycleNode_false hnc_s
          have hxs_v₀ : xs = v₀ := (hzs_uniq xs hxs_eq).trans (hzs_uniq v₀ hv₀).symm
          have hc_ball : (u₀ : Fin n) ∈ closedBall G v (2 * L) :=
            cycleVerts_subset_closedBall_two hloc u₀ hu₀_cyc
          rw [mem_closedBall] at hc_ball
          have hadj_u_xs : G.Adj u₀.1 xs.1 := hxs_v₀ ▸ (hadjJ : G.Adj u₀.1 v₀.1)
          have h1 : G.dist u₀.1 xs.1 ≤ 1 := SimpleGraph.dist_le (.cons hadj_u_xs .nil)
          have hle : G.dist v xs.1 ≤ 2 * L + 1 := by
            calc
              G.dist v xs.1 ≤ G.dist v u₀.1 + G.dist u₀.1 xs.1 :=
                dist_triangle_reachable hc_ball.1 (SimpleGraph.Adj.reachable hadj_u_xs)
              _ ≤ 2 * L + 1 := Nat.add_le_add hc_ball.2 h1
          omega
        obtain ⟨xt, hxt_eq, _⟩ := existsUnique_contractNode_of_isCycleNode_false hnc_step
        have hadjJ : (SimpleGraph.induce (J : Set (Fin n)) G).Adj xt xs := by
          rw [← contractedTree_adj_of_not_isCycleNode (hxt_eq.symm ▸ hnc_step)
            (hxs_eq.symm ▸ hnc_s)]
          simpa [hxt_eq, hxs_eq] using hadj_step
        have hadjG : G.Adj xt.1 xs.1 := hadjJ
        have hreach_tz : G.Reachable xt.1 z.1 :=
          (SimpleGraph.Adj.reachable hadjG).trans hreach_sz
        have h1 : G.dist xt.1 xs.1 ≤ 1 := SimpleGraph.dist_le (.cons hadjG .nil)
        have hdist_tz : G.dist xt.1 z.1 ≤ s + 1 := by
          calc
            G.dist xt.1 z.1 ≤ G.dist xt.1 xs.1 + G.dist xs.1 z.1 :=
              dist_triangle_reachable (SimpleGraph.Adj.reachable hadjG) hreach_sz
            _ ≤ 1 + s := Nat.add_le_add h1 hdist_sz
            _ = s + 1 := Nat.add_comm 1 s
        refine ⟨xt, hnc_step, hxt_eq, hreach_tz, hdist_tz, ?_⟩
        intro hnotT2
        have h4 := hz_dist4 hnotT2
        have hxt_ball : (xt : Fin n) ∈ closedBall G v (4 * L) :=
          localJ_subset_closedBall G v L xt.2
        have hreach_vxt := (mem_closedBall.mp hxt_ball).1
        have htri := dist_triangle_reachable hreach_vxt hreach_tz
        omega
  have hm_ge : L / 4 ≤ m := by
    by_contra hm_lt
    have hm_le : m ≤ L / 4 := by omega
    obtain ⟨x0, hnc0, hx0_eq, _, hx0_dist, _⟩ := hsuffix_nc_and_node 0 (Nat.zero_le m) hm_le
    have hp0 : p.getVert 0 = ρ := SimpleGraph.Walk.getVert_zero p
    have hv_ball : v ∈ J := mem_localJ_self G v L
    have hx0_v : x0 = ⟨v, hv_ball⟩ := by
      obtain ⟨z0, _, hz0_uniq⟩ := existsUnique_contractNode_of_isCycleNode_false hnc0
      exact (hz0_uniq x0 hx0_eq).trans (hz0_uniq ⟨v, hv_ball⟩ hp0.symm).symm
    have hvz : G.dist v z.1 ≤ m := by
      simpa [hx0_v] using hx0_dist
    omega
  let ℓ := L / 4
  have hx_fn :
      ∀ t : Fin ℓ,
        ∃ xt : ↥J,
          isCycleNode G J (p.getVert (m - ℓ + t.1)) = false ∧
          contractNode G J xt = p.getVert (m - ℓ + t.1) ∧
          G.Reachable xt.1 z.1 ∧
          G.dist xt.1 z.1 ≤ m - (m - ℓ + t.1) ∧
          (¬(SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree →
            2 * L + r + 2 ≤ G.dist v xt.1) := by
    intro t
    exact hsuffix_nc_and_node (m - ℓ + t.1) (by omega) (by omega)
  let xvert : Fin ℓ → ↥J := fun t ↦ (hx_fn t).choose
  have hxvert_spec :
      ∀ t : Fin ℓ,
        isCycleNode G J (p.getVert (m - ℓ + t.1)) = false ∧
        contractNode G J (xvert t) = p.getVert (m - ℓ + t.1) ∧
        G.Reachable (xvert t).1 z.1 ∧
        G.dist (xvert t).1 z.1 ≤ m - (m - ℓ + t.1) ∧
        (¬(SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree →
          2 * L + r + 2 ≤ G.dist v (xvert t).1) :=
    fun t ↦ (hx_fn t).choose_spec
  let qList : List (Fin n) := List.ofFn (fun t : Fin ℓ ↦ (xvert t).1)
  have hq_len : qList.length = ℓ := by simp [qList]
  have hq_nodup : qList.Nodup := by
    rw [List.nodup_ofFn]
    intro t₁ t₂ hval
    have hx_eq : xvert t₁ = xvert t₂ := Subtype.ext hval
    have hnode : p.getVert (m - ℓ + t₁.1) = p.getVert (m - ℓ + t₂.1) := by
      rw [← (hxvert_spec t₁).2.1, hx_eq, (hxvert_spec t₂).2.1]
    have hd₁ : (contractedTree G J).dist ρ (p.getVert (m - ℓ + t₁.1)) = m - ℓ + t₁.1 :=
      dist_treePath_getVert hT ρ u (by omega)
    have hd₂ : (contractedTree G J).dist ρ (p.getVert (m - ℓ + t₂.1)) = m - ℓ + t₂.1 :=
      dist_treePath_getVert hT ρ u (by omega)
    have hidx : m - ℓ + t₁.1 = m - ℓ + t₂.1 := by rw [← hd₁, hnode, hd₂]
    exact Fin.ext (by omega)
  have hq_chain : qList.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < ℓ := by
      simpa [qList] using hi
    let t₁ : Fin ℓ := ⟨i, by omega⟩
    let t₂ : Fin ℓ := ⟨i + 1, hi'⟩
    have hget1 : qList[i] = (xvert t₁).1 := by simp [qList, t₁]
    have hget2 : qList[i + 1] = (xvert t₂).1 := by simp [qList, t₂]
    rw [hget1, hget2]
    have hadj_T :
        (contractedTree G J).Adj (p.getVert (m - ℓ + i)) (p.getVert (m - ℓ + (i + 1))) := by
      have hsucc : m - ℓ + (i + 1) = m - ℓ + i + 1 := by omega
      rw [hsucc]
      exact SimpleGraph.Walk.adj_getVert_succ p (by rw [hplen]; omega)
    rw [← (hxvert_spec t₁).2.1, ← (hxvert_spec t₂).2.1] at hadj_T
    exact (contractedTree_adj_of_not_isCycleNode
      (((hxvert_spec t₁).2.1).symm ▸ (hxvert_spec t₁).1)
      (((hxvert_spec t₂).2.1).symm ▸ (hxvert_spec t₂).1)).mp hadj_T
  rw [mem_eventMajorGood] at hmaj
  have hmaj_q := hmaj qList hq_nodup hq_chain hq_len
  let isSafe : Fin n → Bool := fun w ↦
    @decide (∀ b ∈ highDegVerts G D, ¬(G.Reachable w b ∧ G.dist w b ≤ r))
      (Classical.propDecidable _)
  have hsafe_good :
      ∀ t : Fin ℓ, isSafe (xvert t).1 = true →
        contractIsGood G J (highDegVerts G D) r (p.getVert (m - ℓ + t.1)) = true := by
    intro t hsafe
    simp only [isSafe, decide_eq_true_eq] at hsafe
    rw [contractIsGood_eq_true_iff]
    intro ω' hbad
    rw [contractIsBadInit_eq_true_iff] at hbad
    by_contra hle
    have hle' : (contractedTree G J).dist (p.getVert (m - ℓ + t.1)) ω' ≤ r := Nat.le_of_not_lt hle
    have hreach_T : (contractedTree G J).Reachable (p.getVert (m - ℓ + t.1)) ω' :=
      hT.connected (p.getVert (m - ℓ + t.1)) ω'
    obtain ⟨wT, hwT_len⟩ := hreach_T.exists_walk_length_eq_dist
    have hwT_le : wT.length ≤ r := hwT_len ▸ hle'
    have hnoCyc_wT : ∀ ω ∈ wT.support, isCycleNode G J ω = false := by
      rcases contractedTree_walk_hit_cycle_or_lift wT (hxvert_spec t).1 (hxvert_spec t).2.1 with
        hclean | ⟨c, hc_cyc, hreach_xc, hdist_xc⟩
      · exact hclean
      · exfalso
        have hnotT2 : ¬(SimpleGraph.induce (closedBall G v (2 * L) : Set (Fin n)) G).IsTree := by
          intro hT2
          have hJeq : J = closedBall G v (2 * L) := localJ_eq_closedBall_two_of_isTree G v L hT2
          have hTJ : (SimpleGraph.induce (J : Set (Fin n)) G).IsTree := by
            rw [show J = closedBall G v (2 * L) from hJeq]
            exact hT2
          rw [cycleVerts_eq_empty_of_isTree G J hTJ] at hc_cyc
          exact Finset.notMem_empty c hc_cyc
        have hfar := (hxvert_spec t).2.2.2.2 hnotT2
        have hc_ball : (c : Fin n) ∈ closedBall G v (2 * L) :=
          cycleVerts_subset_closedBall_two hloc c hc_cyc
        rw [mem_closedBall] at hc_ball
        have hreach_vc : G.Reachable v c.1 := hc_ball.1
        have hdist_cx : G.dist c.1 (xvert t).1 ≤ r := by
          rw [SimpleGraph.dist_comm]
          exact hdist_xc.trans hwT_le
        have htri : G.dist v (xvert t).1 ≤ G.dist v c.1 + G.dist c.1 (xvert t).1 :=
          dist_triangle_reachable hreach_vc hreach_xc.symm
        omega
    rcases hbad with hcyc' | ⟨y, hy_eq, hy_bad⟩
    · exact absurd (hnoCyc_wT ω' (SimpleGraph.Walk.end_mem_support wT)) (by simp [hcyc'])
    · obtain ⟨gw, hgw_len⟩ :=
        contractedTree_walk_lift wT hnoCyc_wT (hxvert_spec t).2.1 hy_eq
      exact hsafe y.1 hy_bad ⟨⟨gw⟩, (SimpleGraph.dist_le gw).trans (hgw_len ▸ hwT_le)⟩
  let goodIdx : Finset (Fin ℓ) := Finset.univ.filter fun t ↦ isSafe (xvert t).1 = true
  have hfilter_eq : (qList.filter isSafe).length = goodIdx.card := by
    have hmap : qList.filter isSafe = (List.finRange ℓ |>.filter fun t ↦ isSafe (xvert t).1).map
        (fun t ↦ (xvert t).1) := by
      simp [qList, List.ofFn_eq_map, List.filter_map, Function.comp_def]
    rw [hmap, List.length_map]
    have hnodup_fin : (List.finRange ℓ).Nodup := List.nodup_finRange ℓ
    rw [← List.toFinset_card_of_nodup (hnodup_fin.filter _)]
    congr 1
    ext t
    simp [goodIdx]
  let φ : Fin ℓ → ContractedNode G J := fun t ↦ p.getVert (m - ℓ + t.1)
  have hφ_inj : Set.InjOn φ goodIdx := by
    intro t₁ _ t₂ _ hEq
    have hd₁ : (contractedTree G J).dist ρ (φ t₁) = m - ℓ + t₁.1 :=
      dist_treePath_getVert hT ρ u (by omega)
    have hd₂ : (contractedTree G J).dist ρ (φ t₂) = m - ℓ + t₂.1 :=
      dist_treePath_getVert hT ρ u (by omega)
    have hidx : m - ℓ + t₁.1 = m - ℓ + t₂.1 := by rw [← hd₁, hEq, hd₂]
    exact Fin.ext (by omega)
  let targetFinset : Finset (ContractedNode G J) :=
    {x ∈ (treePathVertices hT ρ u).erase u |
      contractIsGood G J (highDegVerts G D) r x = true}
  have hφ_maps : Set.MapsTo φ goodIdx targetFinset := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase]
    refine ⟨⟨?_, ?_⟩, hsafe_good t ht.2⟩
    · intro hEq
      have hd₁ : (contractedTree G J).dist ρ (φ t) = m - ℓ + t.1 :=
        dist_treePath_getVert hT ρ u (by omega)
      have hdu : (contractedTree G J).dist ρ u = m := rfl
      rw [hEq, hdu] at hd₁
      omega
    · rw [mem_treePathVertices]
      exact SimpleGraph.Walk.getVert_mem_support p _
  have hcard_le : goodIdx.card ≤ targetFinset.card :=
    Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  have hcard_ell : L / 8 ≤ goodIdx.card := by
    rw [← hfilter_eq]
    have : ℓ ≤ 2 * (qList.filter isSafe).length := by
      simpa [isSafe] using hmaj_q
    omega
  exact hcard_ell.trans hcard_le

private lemma tendsto_probReal_inter_one {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, DiscreteMeasurableSpace (α n)] {μ : ∀ n, Measure (α n)}
    [∀ n, IsProbabilityMeasure (μ n)] {A B : ∀ n, Set (α n)}
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) atTop (𝓝 1) := by
  have hle : ∀ n, (μ n).real (A n) + (μ n).real (B n) - 1 ≤ (μ n).real (A n ∩ B n) := by
    intro n
    have hAB_compl : (A n ∩ B n)ᶜ = (A n)ᶜ ∪ (B n)ᶜ := by ext x; simp
    have hm_AB :=
      measureReal_compl (μ := μ n) (MeasurableSet.of_discrete : MeasurableSet (A n ∩ B n))
    have hm_A := measureReal_compl (μ := μ n) (MeasurableSet.of_discrete : MeasurableSet (A n))
    have hm_B := measureReal_compl (μ := μ n) (MeasurableSet.of_discrete : MeasurableSet (B n))
    have hunion := measureReal_union_le (μ := μ n) (A n)ᶜ (B n)ᶜ
    have huniv : (μ n).real Set.univ = 1 := by simp [measureReal_def]
    rw [hAB_compl] at hm_AB
    linarith
  have hge : ∀ n, (μ n).real (A n ∩ B n) ≤ 1 := by
    intro n
    have h1 := measureReal_mono (Set.subset_univ (A n ∩ B n)) (measure_ne_top (μ n) Set.univ)
    have huniv : (μ n).real Set.univ = 1 := by simp [measureReal_def]
    linarith
  have hsub : Tendsto (fun n ↦ (μ n).real (A n) + (μ n).real (B n) - 1) atTop (𝓝 (1 + 1 - 1)) :=
    (hA.add hB).sub_const 1
  rw [show (1 + 1 - 1 : ℝ) = 1 by ring] at hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds hle hge

private lemma tendsto_probReal_inter_of_cond {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, DiscreteMeasurableSpace (α n)] {μ : ∀ n, Measure (α n)} {A B : ∀ n, Set (α n)}
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (ProbabilityTheory.cond (μ n) (A n)).real (B n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) atTop (𝓝 1) := by
  have hApos : ∀ᶠ n in atTop, 0 < (μ n).real (A n) := by
    have : ∀ᶠ n in atTop, (1 / 2 : ℝ) < (μ n).real (A n) :=
      hA.eventually (Ioi_mem_nhds (by norm_num))
    exact this.mono fun n hn ↦ lt_trans (by norm_num) hn
  have hmul :
      Tendsto (fun n ↦ (μ n).real (A n) * (ProbabilityTheory.cond (μ n) (A n)).real (B n))
        atTop (𝓝 1) := by
    simpa using hA.mul hB
  refine hmul.congr' (hApos.mono fun n hn ↦ ?_)
  rw [measureReal_def, measureReal_def,
    ProbabilityTheory.cond_apply (MeasurableSet.of_discrete : MeasurableSet (A n)) (μ n) (B n)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  field_simp [hn.ne']

private lemma properListColorings_nonempty_of_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hcol : G.Colorable q) :
    (properListColorings G fun _ ↦ (Finset.univ : Finset (Fin q))).Nonempty := by
  obtain ⟨c⟩ := hcol
  refine ⟨fun v ↦ c v, ?_⟩
  rw [mem_properListColorings, isProperListColoring_iff]
  exact ⟨fun v ↦ Finset.mem_univ _, fun u v huv ↦ c.valid huv⟩

private lemma isProbDist_uniformListColoringDist_of_colorable {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hcol : G.Colorable q) :
    IsProbDist (uniformListColoringDist G fun _ ↦ (Finset.univ : Finset (Fin q))) :=
  ⟨uniformListColoringDist_nonneg G _,
    sum_uniformListColoringDist (properListColorings_nonempty_of_colorable hcol)⟩

private lemma isFeasiblePinning_pinSubInstance_of_insert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (Φ : FeasibleListInstance G q)
    (Λ : Finset ↥Φ.verts) (τ : ↥Λ → Fin q)
    (hτ : IsFeasiblePinning (SimpleGraph.induce (Φ.verts : Set V) G) Φ.lists Λ τ)
    {u : ↥Φ.verts} (huΛ : u ∉ Λ) (c : Fin q)
    (hc : IsFeasiblePinning (SimpleGraph.induce (Φ.verts : Set V) G) Φ.lists
      (insert u Λ) (insertPin Λ τ u c)) :
    let Φ' := pinSubInstance Φ Λ τ hτ
    let GΦ' := SimpleGraph.induce (Φ'.verts : Set V) G
    let u' : ↥Φ'.verts := ⟨u.1, (mem_pinSubInstance_verts_iff Φ Λ τ hτ).2 huΛ⟩
    IsFeasiblePinning GΦ' Φ'.lists {u'} (fun _ ↦ c) := by
  intro Φ' GΦ' u'
  rw [isFeasiblePinning_iff_nonempty_pinExtensions] at hc ⊢
  obtain ⟨σ, hσ⟩ := hc
  rw [pinExtensions_eq_filter, Finset.mem_filter, mem_properListColorings,
    isProperListColoring_iff] at hσ
  obtain ⟨⟨hσ_list, hσ_adj⟩, hσ_pin⟩ := hσ
  have hsub : ∀ y' : ↥Φ'.verts, y'.1 ∈ Φ.verts := by
    intro y'
    let yv : V := y'.1
    have hy' : yv ∈ (pinSubInstance Φ Λ τ hτ).verts := y'.2
    rw [pinSubInstance_verts] at hy'
    exact (Finset.mem_sdiff.mp hy').1
  let σ' : ↥Φ'.verts → Fin q := fun y' ↦ σ ⟨y'.1, hsub y'⟩
  refine ⟨σ', ?_⟩
  rw [pinExtensions_eq_filter, Finset.mem_filter, mem_properListColorings,
    isProperListColoring_iff]
  refine ⟨⟨fun y' ↦ ?_, fun y₁' y₂' hadj ↦ ?_⟩, fun y' ↦ ?_⟩
  · rw [mem_pinSubInstance_lists_iff]
    refine ⟨hσ_list ⟨y'.1, hsub y'⟩, fun z hadj_yz ↦ ?_⟩
    have hσz : σ z.1 = τ z := by
      have hz_ins : z.1 ∈ insert u Λ := Finset.mem_insert_of_mem z.2
      rw [hσ_pin ⟨z.1, hz_ins⟩]
      exact insertPin_apply_ne Λ τ u c hz_ins (fun hEq ↦ huΛ (hEq ▸ z.2))
    rw [← hσz]
    exact (hσ_adj ⟨y'.1, hsub y'⟩ z.1 hadj_yz).symm
  · exact hσ_adj ⟨y₁'.1, hsub y₁'⟩ ⟨y₂'.1, hsub y₂'⟩ hadj
  · have hy'_eq : y'.1 = u' := Finset.mem_singleton.mp y'.2
    have hu_eq : (⟨u'.1, hsub u'⟩ : ↥Φ.verts) = u := Subtype.ext rfl
    change σ' y'.1 = c
    rw [hy'_eq]
    change σ ⟨u'.1, hsub u'⟩ = c
    rw [hu_eq]
    have hu_ins : u ∈ insert u Λ := Finset.mem_insert_self u Λ
    simpa [insertPin_apply_self Λ τ u c hu_ins] using hσ_pin ⟨u, hu_ins⟩

private lemma isCouplingIndependent_feasible_of_graphWDist_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {M : ℝ}
    (hM : graphWDist G q ≤ M) (Φ : FeasibleListInstance G q) :
    IsCouplingIndependent
      (uniformListColoringDist (SimpleGraph.induce (Φ.verts : Set V) G) Φ.lists) M := by
  let GΦ := SimpleGraph.induce (Φ.verts : Set V) G
  let μ := uniformListColoringDist GΦ Φ.lists
  rw [isCouplingIndependent_def]
  intro Λ σ τ hσ hτ hcard
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
  have hagree : ∀ v : ↥Λ, v ≠ v₀ → σ v = τ v := by
    intro v hne
    by_contra hne_val
    have hv_mem : v ∈ Finset.univ.filter (fun v ↦ σ v ≠ τ v) :=
      Finset.mem_filter.mpr ⟨by simp, hne_val⟩
    rw [hv₀, Finset.mem_singleton] at hv_mem
    exact hne hv_mem
  let Λ₀ : Finset ↥Φ.verts := Λ.erase v₀.1
  have hv₀_not : v₀.1 ∉ Λ₀ := Finset.notMem_erase v₀.1 Λ
  have hins : insert v₀.1 Λ₀ = Λ := Finset.insert_erase v₀.2
  let τ₀ : ↥Λ₀ → Fin q := fun u ↦ σ ⟨u.1, Finset.mem_of_mem_erase u.2⟩
  rw [pinMass_uniformListColoringDist_pos_iff GΦ Φ.lists Φ.nonempty] at hσ hτ
  have hτ₀ : IsFeasiblePinning GΦ Φ.lists Λ₀ τ₀ := by
    rw [isFeasiblePinning_iff_nonempty_pinExtensions] at hσ ⊢
    obtain ⟨φ, hφ⟩ := hσ
    rw [pinExtensions_eq_filter, Finset.mem_filter] at hφ
    exact ⟨φ, by
      rw [pinExtensions_eq_filter, Finset.mem_filter]
      exact ⟨hφ.1, fun u ↦ hφ.2 ⟨u.1, Finset.mem_of_mem_erase u.2⟩⟩⟩
  let a := σ v₀
  let b := τ v₀
  have ha_feas : IsFeasiblePinning GΦ Φ.lists (insert v₀.1 Λ₀) (insertPin Λ₀ τ₀ v₀.1 a) := by
    rw [isFeasiblePinning_iff_nonempty_pinExtensions] at hσ ⊢
    obtain ⟨φ, hφ⟩ := hσ
    rw [pinExtensions_eq_filter, Finset.mem_filter] at hφ
    refine ⟨φ, ?_⟩
    rw [pinExtensions_eq_filter, Finset.mem_filter]
    refine ⟨hφ.1, ?_⟩
    rintro ⟨u, hu'⟩
    have huΛ : u ∈ Λ := by rw [← hins]; exact hu'
    rw [hφ.2 ⟨u, huΛ⟩]
    by_cases hu : u = v₀.1
    · have hu_sub : (⟨u, huΛ⟩ : ↥Λ) = v₀ := Subtype.ext hu
      have hu_self :
          (⟨u, hu'⟩ : ↥(insert v₀.1 Λ₀)) = ⟨v₀.1, Finset.mem_insert_self v₀.1 Λ₀⟩ :=
        Subtype.ext hu
      rw [hu_sub, hu_self, insertPin_apply_self]
    · rw [insertPin_apply_ne Λ₀ τ₀ v₀.1 a hu' hu]
  have hb_feas : IsFeasiblePinning GΦ Φ.lists (insert v₀.1 Λ₀) (insertPin Λ₀ τ₀ v₀.1 b) := by
    rw [isFeasiblePinning_iff_nonempty_pinExtensions] at hτ ⊢
    obtain ⟨φ, hφ⟩ := hτ
    rw [pinExtensions_eq_filter, Finset.mem_filter] at hφ
    refine ⟨φ, ?_⟩
    rw [pinExtensions_eq_filter, Finset.mem_filter]
    refine ⟨hφ.1, ?_⟩
    rintro ⟨u, hu'⟩
    have huΛ : u ∈ Λ := by rw [← hins]; exact hu'
    rw [hφ.2 ⟨u, huΛ⟩]
    by_cases hu : u = v₀.1
    · have hu_sub : (⟨u, huΛ⟩ : ↥Λ) = v₀ := Subtype.ext hu
      have hu_self :
          (⟨u, hu'⟩ : ↥(insert v₀.1 Λ₀)) = ⟨v₀.1, Finset.mem_insert_self v₀.1 Λ₀⟩ :=
        Subtype.ext hu
      rw [hu_sub, hu_self, insertPin_apply_self]
    · rw [insertPin_apply_ne Λ₀ τ₀ v₀.1 b hu' hu]
      have hne : (⟨u, huΛ⟩ : ↥Λ) ≠ v₀ := fun hEq ↦ hu (congrArg Subtype.val hEq)
      exact (hagree ⟨u, huΛ⟩ hne).symm
  have hcond_a : condSpinDist μ Λ σ =
      condSpinDist μ (insert v₀.1 Λ₀) (insertPin Λ₀ τ₀ v₀.1 a) := by
    ext x
    rw [condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty hσ,
      condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty ha_feas]
    have hpin_eq : pinExtensions GΦ Φ.lists Λ σ =
        pinExtensions GΦ Φ.lists (insert v₀.1 Λ₀) (insertPin Λ₀ τ₀ v₀.1 a) := by
      ext y
      simp only [pinExtensions_eq_filter, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · rintro ⟨u, hu'⟩
        have huΛ : u ∈ Λ := by rw [← hins]; exact hu'
        by_cases hu : u = v₀.1
        · have hu_self :
              (⟨u, hu'⟩ : ↥(insert v₀.1 Λ₀)) = ⟨v₀.1, Finset.mem_insert_self v₀.1 Λ₀⟩ :=
            Subtype.ext hu
          rw [hu_self, insertPin_apply_self]
          exact hy v₀
        · rw [insertPin_apply_ne Λ₀ τ₀ v₀.1 a hu' hu]
          exact hy ⟨u, huΛ⟩
      · rintro ⟨u, huΛ⟩
        have hu' : u ∈ insert v₀.1 Λ₀ := by rw [hins]; exact huΛ
        have hyu := hy ⟨u, hu'⟩
        by_cases hu : u = v₀.1
        · have hu_sub : (⟨u, huΛ⟩ : ↥Λ) = v₀ := Subtype.ext hu
          have hu_self :
              (⟨u, hu'⟩ : ↥(insert v₀.1 Λ₀)) = ⟨v₀.1, Finset.mem_insert_self v₀.1 Λ₀⟩ :=
            Subtype.ext hu
          rw [hu_self, insertPin_apply_self] at hyu
          rw [hu_sub]
          exact hyu
        · rw [insertPin_apply_ne Λ₀ τ₀ v₀.1 a hu' hu] at hyu
          exact hyu
    rw [hpin_eq]
  have hcond_b : condSpinDist μ Λ τ =
      condSpinDist μ (insert v₀.1 Λ₀) (insertPin Λ₀ τ₀ v₀.1 b) := by
    ext x
    rw [condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty hτ,
      condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty hb_feas]
    have hpin_eq : pinExtensions GΦ Φ.lists Λ τ =
        pinExtensions GΦ Φ.lists (insert v₀.1 Λ₀) (insertPin Λ₀ τ₀ v₀.1 b) := by
      ext y
      simp only [pinExtensions_eq_filter, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · rintro ⟨u, hu'⟩
        have huΛ : u ∈ Λ := by rw [← hins]; exact hu'
        by_cases hu : u = v₀.1
        · have hu_self :
              (⟨u, hu'⟩ : ↥(insert v₀.1 Λ₀)) = ⟨v₀.1, Finset.mem_insert_self v₀.1 Λ₀⟩ :=
            Subtype.ext hu
          rw [hu_self, insertPin_apply_self]
          exact hy v₀
        · rw [insertPin_apply_ne Λ₀ τ₀ v₀.1 b hu' hu]
          have hne : (⟨u, huΛ⟩ : ↥Λ) ≠ v₀ := fun hEq ↦ hu (congrArg Subtype.val hEq)
          exact (hy ⟨u, huΛ⟩).trans (hagree ⟨u, huΛ⟩ hne).symm
      · rintro ⟨u, huΛ⟩
        have hu' : u ∈ insert v₀.1 Λ₀ := by rw [hins]; exact huΛ
        have hyu := hy ⟨u, hu'⟩
        by_cases hu : u = v₀.1
        · have hu_sub : (⟨u, huΛ⟩ : ↥Λ) = v₀ := Subtype.ext hu
          have hu_self :
              (⟨u, hu'⟩ : ↥(insert v₀.1 Λ₀)) = ⟨v₀.1, Finset.mem_insert_self v₀.1 Λ₀⟩ :=
            Subtype.ext hu
          rw [hu_self, insertPin_apply_self] at hyu
          rw [hu_sub]
          exact hyu
        · have hne : (⟨u, huΛ⟩ : ↥Λ) ≠ v₀ := fun hEq ↦ hu (congrArg Subtype.val hEq)
          rw [insertPin_apply_ne Λ₀ τ₀ v₀.1 b hu' hu] at hyu
          exact hyu.trans (hagree ⟨u, huΛ⟩ hne)
    rw [hpin_eq]
  rw [hcond_a, hcond_b]
  rw [wassersteinOne_condSpinDist_insertPin_eq_pinSubInstance
    Φ Λ₀ τ₀ hτ₀ hv₀_not ha_feas hb_feas]
  let Φ' := pinSubInstance Φ Λ₀ τ₀ hτ₀
  let u' : ↥Φ'.verts := ⟨v₀.1.1, (mem_pinSubInstance_verts_iff Φ Λ₀ τ₀ hτ₀).2 hv₀_not⟩
  have ha' := isFeasiblePinning_pinSubInstance_of_insert Φ Λ₀ τ₀ hτ₀ hv₀_not a ha_feas
  have hb' := isFeasiblePinning_pinSubInstance_of_insert Φ Λ₀ τ₀ hτ₀ hv₀_not b hb_feas
  exact (wassersteinOne_cond_singleton_le_colorWDist G Φ' u' ha' hb').trans
    ((colorWDist_le_graphWDist G Φ' u').trans hM)

private lemma isCouplingIndependent_of_graphWDist_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hcol : G.Colorable q) {M : ℝ}
    (hM : graphWDist G q ≤ M) :
    IsCouplingIndependent
      (uniformListColoringDist G fun _ ↦ (Finset.univ : Finset (Fin q))) M := by
  let Φ₀ := FeasibleListInstance.ofColorable hcol
  have hci₀ := isCouplingIndependent_feasible_of_graphWDist_le hM Φ₀
  let G₀ := SimpleGraph.induce (Φ₀.verts : Set V) G
  let μ₀ := uniformListColoringDist G₀ Φ₀.lists
  let μ := uniformListColoringDist G fun _ ↦ (Finset.univ : Finset (Fin q))
  have hverts : ∀ v : V, v ∈ Φ₀.verts := by
    intro v
    rw [FeasibleListInstance.ofColorable_verts]
    exact Finset.mem_univ v
  let e : ↥Φ₀.verts ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, hverts v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ι : (↥Φ₀.verts → Fin q) → V → Fin q := fun x v ↦ x (e.symm v)
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    funext v
    simpa [ι, e] using congrFun hxy v.1
  have hι_range : ∀ y, y ∈ Set.range ι := by
    intro y
    exact ⟨fun v ↦ y v.1, by funext v; simp [ι, e]⟩
  have hι_dist : ∀ x y, hammingDist (ι x) (ι y) = hammingDist x y := by
    intro x y
    simp only [hammingDist_def]
    exact Finset.card_bij (fun v _ ↦ e.symm v)
      (fun v hv ↦ by simpa [ι] using hv)
      (fun v₁ _ v₂ _ h ↦ e.symm.injective h)
      (fun v hv ↦ ⟨v.1, by simpa [ι, e] using hv, Subtype.ext rfl⟩)
  rw [isCouplingIndependent_def] at hci₀ ⊢
  intro Λ σ τ hσ hτ hcard
  let Λ₀ : Finset ↥Φ₀.verts := Λ.map e.symm.toEmbedding
  have hmem_of_mem : ∀ {w : ↥Φ₀.verts}, w ∈ Λ₀ → w.1 ∈ Λ := by
    intro w hw
    simp only [Λ₀, Finset.mem_map, Equiv.coe_toEmbedding] at hw
    obtain ⟨y, hy, hy_eq⟩ := hw
    simpa [← hy_eq, e] using hy
  let σ₀ : ↥Λ₀ → Fin q := fun u ↦ σ ⟨u.1.1, hmem_of_mem u.2⟩
  let τ₀ : ↥Λ₀ → Fin q := fun u ↦ τ ⟨u.1.1, hmem_of_mem u.2⟩
  have hprop_iff :
      ∀ x' : ↥Φ₀.verts → Fin q,
        x' ∈ properListColorings G₀ Φ₀.lists ↔
          ι x' ∈ properListColorings G fun _ ↦ Finset.univ := by
    intro x'
    simp only [mem_properListColorings, isProperListColoring_iff]
    refine ⟨fun ⟨_, hadj⟩ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun u v huv ↦ ?_⟩,
      fun ⟨_, hadj⟩ ↦ ⟨fun v ↦ by
        rw [FeasibleListInstance.ofColorable_lists]
        exact Finset.mem_univ _,
      fun u v huv ↦ ?_⟩⟩
    · exact hadj (e.symm u) (e.symm v) huv
    · simpa [ι, e] using hadj u.1 v.1 huv
  have hσ_feas : IsFeasiblePinning G (fun _ ↦ Finset.univ) Λ σ :=
    (pinMass_uniformListColoringDist_pos_iff G _
      (properListColorings_nonempty_of_colorable hcol) Λ σ).mp hσ
  have hτ_feas : IsFeasiblePinning G (fun _ ↦ Finset.univ) Λ τ :=
    (pinMass_uniformListColoringDist_pos_iff G _
      (properListColorings_nonempty_of_colorable hcol) Λ τ).mp hτ
  have hσ₀_feas : IsFeasiblePinning G₀ Φ₀.lists Λ₀ σ₀ := by
    rw [isFeasiblePinning_iff_nonempty_pinExtensions] at hσ_feas ⊢
    obtain ⟨φ, hφ⟩ := hσ_feas
    rw [pinExtensions_eq_filter, Finset.mem_filter] at hφ
    refine ⟨fun v ↦ φ v.1, by
      rw [pinExtensions_eq_filter, Finset.mem_filter]
      exact ⟨(hprop_iff _).mpr hφ.1, fun u ↦ hφ.2 ⟨u.1.1, hmem_of_mem u.2⟩⟩⟩
  have hτ₀_feas : IsFeasiblePinning G₀ Φ₀.lists Λ₀ τ₀ := by
    rw [isFeasiblePinning_iff_nonempty_pinExtensions] at hτ_feas ⊢
    obtain ⟨φ, hφ⟩ := hτ_feas
    rw [pinExtensions_eq_filter, Finset.mem_filter] at hφ
    refine ⟨fun v ↦ φ v.1, by
      rw [pinExtensions_eq_filter, Finset.mem_filter]
      exact ⟨(hprop_iff _).mpr hφ.1, fun u ↦ hφ.2 ⟨u.1.1, hmem_of_mem u.2⟩⟩⟩
  have hprob₀ : IsProbDist μ₀ :=
    ⟨uniformListColoringDist_nonneg G₀ Φ₀.lists, sum_uniformListColoringDist Φ₀.nonempty⟩
  have hσ₀ : 0 < pinMass μ₀ Λ₀ σ₀ :=
    (pinMass_uniformListColoringDist_pos_iff G₀ Φ₀.lists Φ₀.nonempty Λ₀ σ₀).mpr hσ₀_feas
  have hτ₀ : 0 < pinMass μ₀ Λ₀ τ₀ :=
    (pinMass_uniformListColoringDist_pos_iff G₀ Φ₀.lists Φ₀.nonempty Λ₀ τ₀).mpr hτ₀_feas
  have hcard₀ : (Finset.univ.filter (fun v : ↥Λ₀ ↦ σ₀ v ≠ τ₀ v)).card = 1 := by
    have hcard_eq :
        (Finset.univ.filter (fun v : ↥Λ₀ ↦ σ₀ v ≠ τ₀ v)).card =
          (Finset.univ.filter (fun v : ↥Λ ↦ σ v ≠ τ v)).card := by
      refine Finset.card_bij (fun u _ ↦ ⟨u.1.1, hmem_of_mem u.2⟩)
        (fun u hu ↦ by simpa [σ₀, τ₀] using hu)
        (fun u₁ _ u₂ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥Λ ↦ z.1) h)))
        (fun v hv ↦ ⟨⟨e.symm v.1, by simp [Λ₀, v.2]⟩, by simpa [σ₀, τ₀, e] using hv,
          Subtype.ext rfl⟩)
    exact hcard_eq.trans hcard
  have hW_eq :
      wassersteinOne (condSpinDist μ Λ σ) (condSpinDist μ Λ τ) =
        wassersteinOne (condSpinDist μ₀ Λ₀ σ₀) (condSpinDist μ₀ Λ₀ τ₀) := by
    have hprobσ₀ : IsProbDist (condSpinDist μ₀ Λ₀ σ₀) := isProbDist_condSpinDist hprob₀ hσ₀
    have hprobτ₀ : IsProbDist (condSpinDist μ₀ Λ₀ τ₀) := isProbDist_condSpinDist hprob₀ hτ₀
    have hcard_ext_σ :
        (pinExtensions G (fun _ ↦ Finset.univ) Λ σ).card =
          (pinExtensions G₀ Φ₀.lists Λ₀ σ₀).card := by
      refine Finset.card_bij (fun φ _ ↦ fun v ↦ φ v.1) ?_ ?_ ?_
      · intro φ hφ
        rw [pinExtensions_eq_filter, Finset.mem_filter] at hφ ⊢
        exact ⟨(hprop_iff _).mpr hφ.1, fun u ↦ hφ.2 ⟨u.1.1, hmem_of_mem u.2⟩⟩
      · intro φ₁ _ φ₂ _ h
        funext v
        simpa [e] using congrFun h (e.symm v)
      · intro φ₀ hφ₀
        rw [pinExtensions_eq_filter, Finset.mem_filter] at hφ₀
        refine ⟨ι φ₀, ?_, by funext v; simp [ι, e]⟩
        rw [pinExtensions_eq_filter, Finset.mem_filter]
        refine ⟨(hprop_iff φ₀).mp hφ₀.1, fun v ↦ ?_⟩
        simpa [ι, e, σ₀] using hφ₀.2 ⟨e.symm v.1, by simp [Λ₀, v.2]⟩
    have hcard_ext_τ :
        (pinExtensions G (fun _ ↦ Finset.univ) Λ τ).card =
          (pinExtensions G₀ Φ₀.lists Λ₀ τ₀).card := by
      refine Finset.card_bij (fun φ _ ↦ fun v ↦ φ v.1) ?_ ?_ ?_
      · intro φ hφ
        rw [pinExtensions_eq_filter, Finset.mem_filter] at hφ ⊢
        exact ⟨(hprop_iff _).mpr hφ.1, fun u ↦ hφ.2 ⟨u.1.1, hmem_of_mem u.2⟩⟩
      · intro φ₁ _ φ₂ _ h
        funext v
        simpa [e] using congrFun h (e.symm v)
      · intro φ₀ hφ₀
        rw [pinExtensions_eq_filter, Finset.mem_filter] at hφ₀
        refine ⟨ι φ₀, ?_, by funext v; simp [ι, e]⟩
        rw [pinExtensions_eq_filter, Finset.mem_filter]
        refine ⟨(hprop_iff φ₀).mp hφ₀.1, fun v ↦ ?_⟩
        simpa [ι, e, τ₀] using hφ₀.2 ⟨e.symm v.1, by simp [Λ₀, v.2]⟩
    apply wassersteinOne_eq_of_isometric_embed ι hι_inj hι_dist hprobσ₀ hprobτ₀
    · intro x'
      rw [condSpinDist_uniformListColoringDist_eq G _
          (properListColorings_nonempty_of_colorable hcol) hσ_feas,
        condSpinDist_uniformListColoringDist_eq G₀ Φ₀.lists Φ₀.nonempty hσ₀_feas]
      have hx_iff : ι x' ∈ pinExtensions G (fun _ ↦ Finset.univ) Λ σ ↔
          x' ∈ pinExtensions G₀ Φ₀.lists Λ₀ σ₀ := by
        simp only [pinExtensions_eq_filter, Finset.mem_filter]
        refine and_congr (hprop_iff x').symm ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
        · simpa [ι, e, σ₀] using h ⟨u.1.1, hmem_of_mem u.2⟩
        · simpa [ι, e, σ₀] using h ⟨e.symm u.1, by simp [Λ₀, u.2]⟩
      by_cases hx : x' ∈ pinExtensions G₀ Φ₀.lists Λ₀ σ₀
      · simp [hx_iff.mpr hx, hx, hcard_ext_σ]
      · simp [mt hx_iff.mp hx, hx]
    · intro y hy
      exact absurd (hι_range y) hy
    · intro x'
      rw [condSpinDist_uniformListColoringDist_eq G _
          (properListColorings_nonempty_of_colorable hcol) hτ_feas,
        condSpinDist_uniformListColoringDist_eq G₀ Φ₀.lists Φ₀.nonempty hτ₀_feas]
      have hx_iff : ι x' ∈ pinExtensions G (fun _ ↦ Finset.univ) Λ τ ↔
          x' ∈ pinExtensions G₀ Φ₀.lists Λ₀ τ₀ := by
        simp only [pinExtensions_eq_filter, Finset.mem_filter]
        refine and_congr (hprop_iff x').symm ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
        · simpa [ι, e, τ₀] using h ⟨u.1.1, hmem_of_mem u.2⟩
        · simpa [ι, e, τ₀] using h ⟨e.symm u.1, by simp [Λ₀, u.2]⟩
      by_cases hx : x' ∈ pinExtensions G₀ Φ₀.lists Λ₀ τ₀
      · simp [hx_iff.mpr hx, hx, hcard_ext_τ]
      · simp [mt hx_iff.mp hx, hx]
    · intro y hy
      exact absurd (hι_range y) hy
  rw [hW_eq]
  exact hci₀ Λ₀ σ₀ τ₀ hσ₀ hτ₀ hcard₀

private lemma coupling_independence_of_good {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {η d α₁ C₀ C₁ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hd : localThresholdD η ≤ d)
    (hα_lt : localRho η < α₁) (hq : (1 + η) * d ≤ q) (hDq : erCutoffD η d < q)
    (hq3 : 3 ≤ q) (hloc : G ∈ EventLocalTreeOrUnicyclic n (5 * erL d n))
    (hmaj : G ∈ EventMajorGood n (erCutoffD η d) (erL d n / 4) (localScaler η d))
    (hL8 : 8 ≤ erL d n) (hRad : 2 * localScaler η d + localScaleR η d + 4 ≤ erL d n)
    (hmsg0 : ∀ v : Fin n,
      localTreeMsgY G v (erL d n) (erCutoffD η d) (localScaleR η d) (localScaler η d)
        (localRho η) ≤ C₀ * Real.log n)
    (hmsg1 : ∀ v : Fin n,
      localTreeMsgY G v (erL d n) (erCutoffD η d) (localScaleR η d) (localScaler η d) α₁ ≤
        C₁ * Real.log n)
    (htail :
      (localRho η / α₁) ^ (erL d n / 8) *
        (C₁ * Real.log n / (2 * ((erCutoffD η d : ℝ) ^ localScaleR η d + 1))) ≤ 1 / 2) :
    G.Colorable q ∧ graphWDist G q ≤ 2 * C₀ * Real.log n := by
  have hcol : G.Colorable q :=
    colorable_of_localTreeOrUnicyclic_inter_majorGood (by omega : 4 ≤ erL d n) hDq hq3 hloc hmaj
  refine ⟨hcol, ?_⟩
  let L := erL d n
  let D := erCutoffD η d
  let R := localScaleR η d
  let r := localScaler η d
  let α₀ := localRho η
  let A : ℝ := 2 * ((D : ℝ) ^ R + 1)
  have hA : 0 < A := by positivity
  let W : ℝ := graphWDist G q
  have hW : 0 ≤ W := graphWDist_nonneg G q
  have hα₀_pos : 0 < α₀ := localRho_pos η
  have hα₁_pos : 0 < α₁ := lt_trans hα₀_pos hα_lt
  have hbound_color : ∀ (Φ : FeasibleListInstance G q) (v : ↥Φ.verts),
      colorWDist G Φ v ≤ C₀ * Real.log n + (1 / 2 : ℝ) * W := by
    intro Φ v
    let J := localJ G v.1 L
    have hJ : IsTreeOrUnicyclic (SimpleGraph.induce (J : Set (Fin n)) G) :=
      isTreeOrUnicyclic_localJ_of_mem_eventLocalTreeOrUnicyclic hloc (by omega) v.1
    have hT := isTree_contractedTree G J hJ
    let ρ := contractNode G J ⟨v.1, mem_localJ_self G v.1 L⟩
    have hci := local_ci_by_local_message hη₀ hη₁ hd hq (le_refl α₀) hJ Φ v
      (mem_localJ_self G v.1 L)
    have hgood := many_good_nodes_to_boundary (D := D) (R := R) (r := r) hL8 hRad hloc hmaj v.1
    have hdec0 := prop_decomposed_message_property G J hJ (highDegVerts G D) r R hA hW
      hα₀_pos (le_of_lt hα_lt) ρ hgood
    have hdec1 := prop_decomposed_message_property G J hJ (highDegVerts G D) r R hA hW
      hα₁_pos (le_refl α₁) ρ (fun u hu ↦ by simpa [Nat.le_refl] using hgood u hu)
    have hy0_eq :
        treeMessage hT (contractIsGood G J (highDegVerts G D) r) (contractCostY G J A) α₀ ρ =
          localTreeMsgY G v.1 L D R r α₀ :=
      (localTreeMsgY_eq_of_isTreeOrUnicyclic G v.1 L D R r α₀ hJ).symm
    have hy1_eq :
        treeMessage hT (contractIsGood G J (highDegVerts G D) r) (contractCostY G J A) α₁ ρ =
          localTreeMsgY G v.1 L D R r α₁ :=
      (localTreeMsgY_eq_of_isTreeOrUnicyclic G v.1 L D R r α₁ hJ).symm
    have hy0_le :
        treeMessage hT (contractIsGood G J (highDegVerts G D) r) (contractCostY G J A) α₀ ρ ≤
          C₀ * Real.log n := by
      rw [hy0_eq]
      exact hmsg0 v.1
    have hy1_le :
        treeMessage hT (contractIsGood G J (highDegVerts G D) r) (contractCostY G J A) α₁ ρ ≤
          C₁ * Real.log n := by
      rw [hy1_eq]
      exact hmsg1 v.1
    have hz1_le :
        treeMessage hT (contractIsGood G J (highDegVerts G D) r) (contractCostZ G J r R) α₁ ρ ≤
          C₁ * Real.log n / A :=
      hdec1.2.1.trans (div_le_div_of_nonneg_right hy1_le (le_of_lt hA))
    have hpow_nonneg : 0 ≤ (α₀ / α₁) ^ (L / 8) := by positivity
    have hz0_le :
        treeMessage hT (contractIsGood G J (highDegVerts G D) r) (contractCostZ G J r R) α₀ ρ ≤
          (α₀ / α₁) ^ (L / 8) * (C₁ * Real.log n / A) :=
      hdec0.2.2.trans (mul_le_mul_of_nonneg_left hz1_le hpow_nonneg)
    have hterm_le : W * treeMessage hT (contractIsGood G J (highDegVerts G D) r)
        (contractCostZ G J r R) α₀ ρ ≤ (1 / 2 : ℝ) * W := by
      calc
        W * treeMessage hT (contractIsGood G J (highDegVerts G D) r) (contractCostZ G J r R) α₀ ρ
            ≤ W * ((α₀ / α₁) ^ (L / 8) * (C₁ * Real.log n / A)) :=
          mul_le_mul_of_nonneg_left hz0_le hW
        _ ≤ W * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left htail hW
        _ = (1 / 2 : ℝ) * W := mul_comm W (1 / 2)
    calc
      colorWDist G Φ v
          ≤ treeMessage hT (contractIsGood G J (highDegVerts G D) r)
              (contractCost G J r R A W) α₀ ρ := hci
      _ ≤ treeMessage hT (contractIsGood G J (highDegVerts G D) r) (contractCostY G J A) α₀ ρ +
            W * treeMessage hT (contractIsGood G J (highDegVerts G D) r)
              (contractCostZ G J r R) α₀ ρ := hdec0.1
      _ ≤ C₀ * Real.log n + (1 / 2 : ℝ) * W := add_le_add hy0_le hterm_le
  have hW_le : W ≤ C₀ * Real.log n + (1 / 2 : ℝ) * W := by
    rw [show W = graphWDist G q from rfl, graphWDist_def]
    apply csSup_le
    · by_cases hn : Nonempty (Fin n)
      · obtain ⟨v⟩ := hn
        let Φ₀ := FeasibleListInstance.ofColorable hcol
        have hv₀ : v ∈ Φ₀.verts := by
          rw [FeasibleListInstance.ofColorable_verts]
          exact Finset.mem_univ v
        exact ⟨colorWDist G Φ₀ ⟨v, hv₀⟩, ⟨Φ₀, ⟨v, hv₀⟩, rfl⟩⟩
      · have hn0 : n = 0 := by
          by_contra hne
          exact hn ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
        subst hn0
        exfalso
        have : 8 ≤ erL d 0 := hL8
        rw [erL_def] at this
        simp at this
    · rintro y ⟨Φ, v, rfl⟩
      exact hbound_color Φ v
  linarith

private lemma eventually_tail_le_half {d p M : ℝ} (hd : 1 < d) (hp0 : 0 < p) (hp1 : p < 1)
    (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, p ^ (erL d n / 8) * (M * Real.log n) ≤ 1 / 2 := by
  let K : ℝ := 1000 * Real.log (2 * Real.exp 1 * d)
  have hlogd : 0 < Real.log (2 * Real.exp 1 * d) := by
    apply Real.log_pos
    have hexp : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    nlinarith
  have hK : 0 < K := by positivity
  let δ : ℝ := -Real.log p / (8 * K)
  have hlogp : Real.log p < 0 := Real.log_neg hp0 hp1
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (neg_pos.mpr hlogp) (by positivity)
  have hlog_littleO : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x ↦ x ^ δ :=
    isLittleO_log_rpow_atTop hδ
  have htend_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ δ) atTop (𝓝 0) :=
    hlog_littleO.tendsto_div_nhds_zero
  have htend_nat : Tendsto (fun n : ℕ ↦ (M * p ^ (-2 : ℝ)) * (Real.log n / (n : ℝ) ^ δ))
      atTop (𝓝 0) := by
    have := (htend_div.comp tendsto_natCast_atTop_atTop).const_mul (M * p ^ (-2 : ℝ))
    simpa [mul_zero] using this
  have hev_small :
      ∀ᶠ n : ℕ in atTop, (M * p ^ (-2 : ℝ)) * (Real.log n / (n : ℝ) ^ δ) ≤ 1 / 2 :=
    htend_nat.eventually (Iic_mem_nhds (by norm_num))
  have hev_n2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  filter_upwards [hev_small, hev_n2] with n hsmall hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have herL_ge : Real.log n / K - 1 < (erL d n : ℝ) := by
    rw [erL_def]
    exact Nat.sub_one_lt_floor (Real.log n / K)
  have hdiv8_ge : Real.log n / (8 * K) - 2 ≤ ((erL d n / 8 : ℕ) : ℝ) := by
    have hq : (erL d n : ℝ) < 8 * ((erL d n / 8 : ℕ) : ℝ) + 8 := by
      have hnat : erL d n < 8 * (erL d n / 8) + 8 := by omega
      exact_mod_cast hnat
    have hmul : Real.log n / K = 8 * (Real.log n / (8 * K)) := by ring
    linarith
  have hpow_le : p ^ (erL d n / 8) ≤ p ^ (-2 : ℝ) * (n : ℝ) ^ (-δ) := by
    have h1 : p ^ ((erL d n / 8 : ℕ) : ℝ) ≤ p ^ (Real.log n / (8 * K) - 2) :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hdiv8_ge
    have h2 : p ^ (Real.log n / (8 * K) - 2) = p ^ (-2 : ℝ) * p ^ (Real.log n / (8 * K)) := by
      rw [sub_eq_add_neg, Real.rpow_add hp0, mul_comm]
    have h3 : p ^ (Real.log n / (8 * K)) = (n : ℝ) ^ (-δ) := by
      rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hn_pos]
      congr 1
      dsimp [δ]
      ring
    calc
      p ^ (erL d n / 8) = p ^ ((erL d n / 8 : ℕ) : ℝ) := (Real.rpow_natCast p (erL d n / 8)).symm
      _ ≤ p ^ (Real.log n / (8 * K) - 2) := h1
      _ = p ^ (-2 : ℝ) * p ^ (Real.log n / (8 * K)) := h2
      _ = p ^ (-2 : ℝ) * (n : ℝ) ^ (-δ) := by rw [h3]
  have hmul_nonneg : 0 ≤ M * Real.log n := mul_nonneg hM hlogn_nonneg
  calc
    p ^ (erL d n / 8) * (M * Real.log n)
        ≤ (p ^ (-2 : ℝ) * (n : ℝ) ^ (-δ)) * (M * Real.log n) :=
      mul_le_mul_of_nonneg_right hpow_le hmul_nonneg
    _ = (M * p ^ (-2 : ℝ)) * (Real.log n / (n : ℝ) ^ δ) := by
      rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      ring
    _ ≤ 1 / 2 := hsmall

private lemma binomialRandom_real_le_one (n : ℕ) (d : ℝ) (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real A ≤ 1 := by
  have h1 := measureReal_mono (Set.subset_univ A)
    (measure_ne_top (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)) Set.univ)
  have huniv : (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real Set.univ = 1 := by
    simp [measureReal_def]
  linarith

private lemma coupling_independence_good_event_tendsto {η d α₀ α₁ C₀ C₁ C_r : ℝ}
    (hd_gt : 1 < d)
    (hocc : ∀ r : ℕ, (r : ℝ) ≤ C_r * Real.log d ^ 2 →
      Tendsto (fun n ↦ (ProbabilityTheory.cond
        (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n))
        (EventLocalTreeOrUnicyclic n (5 * erL d n))).real
        (EventMajorGood n (erCutoffD η d) (erL d n / 4) r)) atTop (𝓝 1))
    (hr_le : (localScaler η d : ℝ) ≤ C_r * Real.log d ^ 2)
    (hmsg0_tend : Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
      (EventLocalTreeOrUnicyclic n (5 * erL d n) ∩
        {G | ∀ v : Fin n, localTreeMsgY G v (erL d n) (erCutoffD η d) (localScaleR η d)
          (localScaler η d) α₀ ≤ C₀ * Real.log n})) atTop (𝓝 1))
    (hmsg1_tend : Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
      (EventLocalTreeOrUnicyclic n (5 * erL d n) ∩
        {G | ∀ v : Fin n, localTreeMsgY G v (erL d n) (erCutoffD η d) (localScaleR η d)
          (localScaler η d) α₁ ≤ C₁ * Real.log n})) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
      ((EventLocalTreeOrUnicyclic n (5 * erL d n) ∩
          EventMajorGood n (erCutoffD η d) (erL d n / 4) (localScaler η d) ∩
          {G | ∀ v : Fin n, localTreeMsgY G v (erL d n) (erCutoffD η d) (localScaleR η d)
            (localScaler η d) α₀ ≤ C₀ * Real.log n}) ∩
        {G | ∀ v : Fin n, localTreeMsgY G v (erL d n) (erCutoffD η d) (localScaleR η d)
          (localScaler η d) α₁ ≤ C₁ * Real.log n}))
      atTop (𝓝 1) := by
  have hloc_tend : Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
      (EventLocalTreeOrUnicyclic n (5 * erL d n))) atTop (𝓝 1) :=
    locally_tree_or_unicyclic_tendsto hd_gt
  have hmaj_cond := hocc (localScaler η d) hr_le
  have hloc_maj_tend := tendsto_probReal_inter_of_cond hloc_tend hmaj_cond
  have hmsg0_tend' : Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
      {G | ∀ v : Fin n, localTreeMsgY G v (erL d n) (erCutoffD η d) (localScaleR η d)
        (localScaler η d) α₀ ≤ C₀ * Real.log n})
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmsg0_tend tendsto_const_nhds
      (fun n ↦ measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _))
      (fun n ↦ binomialRandom_real_le_one n d _)
  have hmsg1_tend' : Tendsto (fun n ↦ (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
      {G | ∀ v : Fin n, localTreeMsgY G v (erL d n) (erCutoffD η d) (localScaleR η d)
        (localScaler η d) α₁ ≤ C₁ * Real.log n})
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmsg1_tend tendsto_const_nhds
      (fun n ↦ measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _))
      (fun n ↦ binomialRandom_real_le_one n d _)
  exact tendsto_probReal_inter_one
    (tendsto_probReal_inter_one hloc_maj_tend hmsg0_tend') hmsg1_tend'

private lemma eventually_erL_ge {d : ℝ} (hd_gt : 1 < d) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ erL d n := by
  have hlogd : 0 < Real.log (2 * Real.exp 1 * d) := by
    apply Real.log_pos
    have hexp : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    nlinarith
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log n / (1000 * Real.log (2 * Real.exp 1 * d)))
      atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
  refine (htend_log.eventually_ge_atTop (m : ℝ)).mono fun n hn ↦ ?_
  rw [erL_def]
  exact Nat.le_floor hn

/-- Theorem `thm:coupling-independence` (`section/coupling-independence.tex`):
for any `η ∈ (0, 1)`, any sufficiently large real `d > 1`, and every integer `q ≥ (1 + η) d`,
with probability `1 - o_n(1)` over `G ~ G(n, d / n)`, the graph `G` is `q`-colorable, every
feasible list-coloring instance `Φ ∈ L(G, q)` has `O_{η,d}(log n)` coupling independence,
and the uniform `q`-coloring distribution `μ_{G, q}` is `O_{η,d}(log n)`-coupling independent. -/
theorem coupling_independence {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ d₀, 1 < d₀ ∧
      ∀ d ≥ d₀, ∃ C, 0 < C ∧
        ∀ q : ℕ, (1 + η) * d ≤ q →
          Filter.Tendsto
            (fun n ↦
              (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
                {G | G.Colorable q ∧
                  ∀ [DecidableRel G.Adj],
                    let μ : (Fin n → Fin q) → ℝ :=
                      uniformListColoringDist G fun _ ↦ (Finset.univ : Finset (Fin q))
                    graphWDist G q ≤ C * Real.log n ∧
                      IsCouplingIndependent μ (C * Real.log n) ∧
                        ∀ Φ : FeasibleListInstance G q,
                          IsCouplingIndependent
                            (uniformListColoringDist (SimpleGraph.induce (Φ.verts : Set (Fin n)) G)
                              Φ.lists)
                            (C * Real.log n)})
            Filter.atTop (nhds 1) := by
  let α₀ : ℝ := localRho η
  let α₁ : ℝ := (α₀ + 1) / 2
  have hα₀_pos : 0 < α₀ := localRho_pos η
  have hα₀_lt : α₀ < 1 := localRho_lt_one hη₀
  have hα_lt : α₀ < α₁ := by dsimp [α₁]; linarith
  have hα₁_pos : 0 < α₁ := lt_trans hα₀_pos hα_lt
  have hα₁_lt : α₁ < 1 := by dsimp [α₁]; linarith
  obtain ⟨C_R, C_r, hCR, hCr, hscales⟩ := localScales_log_bounds hη₀ hη₁
  obtain ⟨d₁, hd₁_gt, hocc⟩ := high_degree_small_occupancy_tendsto_of_le hη₀ (le_of_lt hCr)
  obtain ⟨d₂, hd₂_gt, hmest0⟩ := message_estimation hη₀ hη₁ hα₀_pos hα₀_lt
  obtain ⟨d₃, hd₃_gt, hmest1⟩ := message_estimation hη₀ hη₁ hα₁_pos hα₁_lt
  let d₀ := max (max (max d₁ d₂) d₃) (max (localThresholdD η) (3 / η))
  have hd₀_gt : 1 < d₀ :=
    lt_of_lt_of_le hd₁_gt ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨d₀, hd₀_gt, fun d hd ↦ ?_⟩
  have hd₁ : d₁ ≤ d :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hd))
  have hd₂ : d₂ ≤ d :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hd))
  have hd₃ : d₃ ≤ d :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hd_thr : localThresholdD η ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd_eta : 3 / η ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hd_gt : 1 < d := lt_of_lt_of_le hd₀_gt hd
  obtain ⟨C₀, hC₀, hmsg0_tend⟩ := hmest0 d hd₂
  obtain ⟨C₁, hC₁, hmsg1_tend⟩ := hmest1 d hd₃
  refine ⟨2 * C₀, by positivity, fun q hq ↦ ?_⟩
  let D := erCutoffD η d
  let R := localScaleR η d
  let r := localScaler η d
  have hD_bounds := erCutoffD_bounds_of_threshold hη₀ hη₁ hd_thr
  have hD_le : (D : ℝ) ≤ (1 + η / 3) * d := hD_bounds.2.1
  have hD_ge2 : 2 ≤ D := hD_bounds.2.2.1
  have hDq : D < q := by
    have hη_mul : 3 ≤ η * d := mul_comm d η ▸ (div_le_iff₀ hη₀).mp hd_eta
    have hDq_real : (D : ℝ) + 2 ≤ (q : ℝ) := by
      have hstep : (1 + η / 3) * d + 2 ≤ (1 + η) * d := by linarith
      linarith
    exact_mod_cast (by linarith : (D : ℝ) < (q : ℝ))
  have hq3 : 3 ≤ q := by omega
  have hr_le : (r : ℝ) ≤ C_r * Real.log d ^ 2 := (hscales d hd_thr).2
  have hgood_all := coupling_independence_good_event_tendsto hd_gt
    (hocc d hd₁) hr_le hmsg0_tend hmsg1_tend
  let M : ℝ := C₁ / (2 * ((D : ℝ) ^ R + 1))
  have hM : 0 ≤ M := by positivity
  have htail_ev := eventually_tail_le_half hd_gt (div_pos hα₀_pos hα₁_pos)
    ((div_lt_one hα₁_pos).mpr hα_lt) hM
  have hev_L := eventually_erL_ge hd_gt (max 8 (2 * r + R + 4))
  have hev_all : ∀ᶠ n : ℕ in atTop,
      ((SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
        ((EventLocalTreeOrUnicyclic n (5 * erL d n) ∩ EventMajorGood n D (erL d n / 4) r ∩
            {G | ∀ v : Fin n, localTreeMsgY G v (erL d n) D R r α₀ ≤ C₀ * Real.log n}) ∩
          {G | ∀ v : Fin n, localTreeMsgY G v (erL d n) D R r α₁ ≤ C₁ * Real.log n})) ≤
        (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
          {G | G.Colorable q ∧
            ∀ [DecidableRel G.Adj],
              let μ : (Fin n → Fin q) → ℝ :=
                uniformListColoringDist G fun _ ↦ (Finset.univ : Finset (Fin q))
              graphWDist G q ≤ (2 * C₀) * Real.log n ∧
                IsCouplingIndependent μ ((2 * C₀) * Real.log n) ∧
                  ∀ Φ : FeasibleListInstance G q,
                    IsCouplingIndependent
                      (uniformListColoringDist (SimpleGraph.induce (Φ.verts : Set (Fin n)) G)
                        Φ.lists)
                      ((2 * C₀) * Real.log n)} := by
    filter_upwards [htail_ev, hev_L] with n htail hL_ge
    refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
    rcases hG with ⟨⟨⟨hloc, hmaj⟩, hmsg0⟩, hmsg1⟩
    have hL8 : 8 ≤ erL d n := (le_max_left _ _).trans hL_ge
    have hRad : 2 * r + R + 4 ≤ erL d n := (le_max_right _ _).trans hL_ge
    have htail' :
        (localRho η / α₁) ^ (erL d n / 8) *
          (C₁ * Real.log n / (2 * ((erCutoffD η d : ℝ) ^ localScaleR η d + 1))) ≤ 1 / 2 := by
      have heq : C₁ * Real.log n / (2 * ((erCutoffD η d : ℝ) ^ localScaleR η d + 1)) =
          M * Real.log n := by
        dsimp [M, D, R]
        ring
      simpa [α₀, heq] using htail
    have hcol : G.Colorable q :=
      colorable_of_localTreeOrUnicyclic_inter_majorGood (by omega : 4 ≤ erL d n) hDq hq3 hloc hmaj
    refine ⟨hcol, fun [inst : DecidableRel G.Adj] ↦ ?_⟩
    obtain ⟨_, hW_le⟩ :=
      coupling_independence_of_good hη₀ hη₁ hd_thr hα_lt hq hDq hq3 hloc hmaj hL8 hRad
        hmsg0 hmsg1 htail'
    exact ⟨by simpa [mul_assoc] using hW_le,
      isCouplingIndependent_of_graphWDist_le hcol (by simpa [mul_assoc] using hW_le),
      fun Φ ↦
        isCouplingIndependent_feasible_of_graphWDist_le (by simpa [mul_assoc] using hW_le) Φ⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood_all tendsto_const_nhds hev_all
    (Eventually.of_forall fun n ↦ binomialRandom_real_le_one n d _)

/-- Corollary `cor:spectral-independence` (`section/coupling-independence.tex`):
for any `η ∈ (0, 1)`, any sufficiently large real `d > 1`, and every integer `q ≥ (1 + η) d`,
with probability `1 - o_n(1)` over `G ~ G(n, d / n)`, the graph `G` is `q`-colorable and the
uniform `q`-coloring distribution `μ_{G, q}` is `O_{η,d}(log n)`-spectrally independent. -/
theorem spectral_independence {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ d₀, 1 < d₀ ∧
      ∀ d ≥ d₀, ∃ C, 0 < C ∧
        ∀ q : ℕ, (1 + η) * d ≤ q →
          Filter.Tendsto
            (fun n ↦
              (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
                {G | G.Colorable q ∧
                  ∀ [DecidableRel G.Adj],
                    IsSpectrallyIndependent
                      (uniformListColoringDist G fun _ ↦ (Finset.univ : Finset (Fin q)))
                      (C * Real.log n)})
            Filter.atTop (nhds 1) := by
  obtain ⟨d₀, hd₀, hci⟩ := coupling_independence hη₀ hη₁
  refine ⟨d₀, hd₀, fun d hd ↦ ?_⟩
  obtain ⟨C, hC, hci_d⟩ := hci d hd
  refine ⟨2 * C, by positivity, fun q hq ↦ ?_⟩
  have hci_q := hci_d q hq
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
        {G | G.Colorable q ∧
          ∀ [DecidableRel G.Adj],
            let μ : (Fin n → Fin q) → ℝ :=
              uniformListColoringDist G fun _ ↦ (Finset.univ : Finset (Fin q))
            graphWDist G q ≤ C * Real.log n ∧
              IsCouplingIndependent μ (C * Real.log n) ∧
                ∀ Φ : FeasibleListInstance G q,
                  IsCouplingIndependent
                    (uniformListColoringDist (SimpleGraph.induce (Φ.verts : Set (Fin n)) G)
                      Φ.lists)
                    (C * Real.log n)} ≤
        (SimpleGraph.binomialRandom (Fin n) (erEdgeProb d n)).real
          {G | G.Colorable q ∧
            ∀ [DecidableRel G.Adj],
              IsSpectrallyIndependent
                (uniformListColoringDist G fun _ ↦ (Finset.univ : Finset (Fin q)))
                ((2 * C) * Real.log n)} := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
    dsimp only [Set.mem_ofPred_eq] at hG ⊢
    obtain ⟨hcol, hG⟩ := hG
    refine ⟨hcol, fun [inst : DecidableRel G.Adj] ↦ ?_⟩
    obtain ⟨_, hci_μ, _⟩ := @hG inst
    have hprob := isProbDist_uniformListColoringDist_of_colorable hcol
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hC_nonneg : 0 ≤ C * Real.log n := mul_nonneg (le_of_lt hC) hlog_nonneg
    simpa [mul_assoc] using isSpectrallyIndependent_of_isCouplingIndependent hprob hC_nonneg hci_μ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hci_q tendsto_const_nhds hev_le
    (Eventually.of_forall fun n ↦ binomialRandom_real_le_one n d _)

end

end Papers.arxiv_2610_25391
