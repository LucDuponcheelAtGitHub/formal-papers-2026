module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Sawyer Jack Robertson, "Optimal
   Transport on Graphs and Stochastically Evolving Trees", arXiv:2608.14839,
   https://arxiv.org/abs/2608.14839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.OllivierRicci
public import Papers.arxiv_2608_14839.SteepestDescent

/-!
# Computing Ollivier–Ricci Curvature via Tree Steepest Descent

This module formalizes Section 6 of Chung and Robertson
(`arXiv:2608.14839v1`):

1. **Random-walk neighbor distributions and Ollivier–Ricci curvature**:
   `neighborWeight` defines the one-step uniform neighbor distribution $m_x$ on $V$, and
   `graphTransportDist_neighborWeight_eq_wassersteinEDist_toReal` and
   `ollivierRicci_eq_one_sub_graphTransportDist_neighborWeight` identify
   $\mathcal{W}_G(m_x, m_y)$ and $\kappa(x, y) = 1 - \mathcal{W}_G(m_x, m_y)$ across any edge
   $\{x, y\} \in E$ with canonical `SimpleGraph.ollivierRicci`.
2. **Local BFS spanning tree initialization $T_{xy}$**:
   `localEdgeStarEdges` constructs the local forest $H_{xy}$ on $\{x\} \cup N(x) \cup N(y)$ with
   edges $\{\{x, u\} : u \in N(x)\} \cup \{\{y, v\} : v \in N(y) \setminus (\{x\} \cup N(x))\}$,
   and `exists_local_spanningTree_treeTransportDist_le_three` extends $H_{xy}$ to a spanning tree
   $T_{xy} \in \mathcal{T}(G)$ satisfying $\mathcal{W}_{T_{xy}}(m_x, m_y) \le 3$.
3. **LCM step-count bounds**:
   `le_minImprovementGap_neighborWeight`, `exists_ollivierRicci_descent_walk_bound`,
   `sum_lcm_degree_le_card_edgeFinset_mul_maxDegree_sq`, and
   `sum_lcm_degree_eq_of_isRegularOfDegree` prove the single-edge bound
   $m_{xy} \le 3 \mathrm{lcm}(\deg x, \deg y) \le 3\Delta^2$, the all-edge bound
   $3\sum_{\{x,y\} \in E} \mathrm{lcm}(\deg x, \deg y) \le 3|E|\Delta^2$, and the
   $d$-regular bound $3|E|d$.
4. **Fundamental-cycle exchange cost identity and median optimality**:
   `orientedCutMass`, `treeTransportDist_sdiff_insert_eq_cycle_exchange`, and
   `median_minimizes_sum_abs_sub` prove the fundamental-cycle update identity
   $\mathcal{W}_{T_i}(\mu, \nu) = \mathcal{W}_T(\mu, \nu) - \sum_{j=1}^k |s_j| +
   \sum_{j=0}^k |s_j - s_i|$ and its minimization at a median of $0, s_1, \dots, s_k$.

## Main declarations

- `Papers.arxiv_2608_14839.neighborWeight`
- `Papers.arxiv_2608_14839.isWeightVec_neighborWeight`
- `Papers.arxiv_2608_14839.graphTransportDist_neighborWeight_eq_wassersteinEDist_toReal`
- `Papers.arxiv_2608_14839.ollivierRicci_eq_one_sub_graphTransportDist_neighborWeight`
- `Papers.arxiv_2608_14839.localEdgeStarEdges`
- `Papers.arxiv_2608_14839.exists_local_spanningTree_treeTransportDist_le_three`
- `Papers.arxiv_2608_14839.le_minImprovementGap_neighborWeight`
- `Papers.arxiv_2608_14839.exists_ollivierRicci_descent_walk_bound`
- `Papers.arxiv_2608_14839.sum_lcm_degree_le_card_edgeFinset_mul_maxDegree_sq`
- `Papers.arxiv_2608_14839.sum_lcm_degree_eq_of_isRegularOfDegree`
- `Papers.arxiv_2608_14839.orientedCutMass`
- `Papers.arxiv_2608_14839.treeTransportDist_sdiff_insert_eq_cycle_exchange`
- `Papers.arxiv_2608_14839.median_minimizes_sum_abs_sub`

## Source correspondence

- `version_05.tex` (`arXiv:2608.14839v1`, Section 6):
  - Neighbor distributions and Ollivier–Ricci curvature: `neighborWeight`,
    `graphTransportDist_neighborWeight_eq_wassersteinEDist_toReal`,
    `ollivierRicci_eq_one_sub_graphTransportDist_neighborWeight`.
  - Local tree $H_{xy} \subseteq T_{xy}$ and $\mathcal{W}_{T_{xy}}(m_x, m_y) \le 3$:
    `localEdgeStarEdges`, `exists_local_spanningTree_treeTransportDist_le_three`.
  - Step bounds $3\mathrm{lcm}(\deg x, \deg y) \le 3\Delta^2$, $3|E|\Delta^2$, $3|E|d$:
    `le_minImprovementGap_neighborWeight`, `exists_ollivierRicci_descent_walk_bound`,
    `sum_lcm_degree_le_card_edgeFinset_mul_maxDegree_sq`,
    `sum_lcm_degree_eq_of_isRegularOfDegree`.
  - Fundamental-cycle exchange identity and median optimality:
    `orientedCutMass`, `treeTransportDist_sdiff_insert_eq_cycle_exchange`,
    `median_minimizes_sum_abs_sub`.

## Formalization Notes

- Section 6 (`version_05.tex`, lines 949–1000) applies Section 5's
  steepest-descent procedure from $T_{xy}$; `exists_ollivierRicci_descent_walk_bound` establishes
  the bound unconditionally using monotone plateau-plus-descent walks with $k \le
  3\mathrm{lcm}(\deg x, \deg y) \le 3\Delta^2$ strict drops and total walk length
  $p.\mathrm{length} \le |V| \cdot k$. See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2608_14839

/-! ### 1. Neighbor Distributions and Ollivier–Ricci Curvature Bridge -/

section NeighborDistributionBridge

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- One-step simple random walk distribution `m_x : V → ℝ` assigning `(G.degree x : ℝ)⁻¹` to
neighbors of `x` and `0` elsewhere. -/
noncomputable def neighborWeight (x z : V) : ℝ := by
  classical
  exact if G.Adj x z then (G.degree x : ℝ)⁻¹ else 0

/-- Evaluation of `neighborWeight G x z`. -/
theorem neighborWeight_apply [DecidableRel G.Adj] (x z : V) :
    neighborWeight G x z = if G.Adj x z then (G.degree x : ℝ)⁻¹ else 0 := by
  dsimp [neighborWeight]
  convert rfl

/-- `neighborWeight G x` is nonnegative everywhere. -/
theorem neighborWeight_nonneg (x z : V) : 0 ≤ neighborWeight G x z := by
  classical
  dsimp [neighborWeight]
  split_ifs <;> positivity

/-- If `G.Adj x y`, then `neighborWeight G x` is a probability weight vector on `V`. -/
theorem isWeightVec_neighborWeight {x y : V} (hxy : G.Adj x y) :
    IsWeightVec (neighborWeight G x) := by
  classical
  refine ⟨neighborWeight_nonneg G x, ?_⟩
  have hdeg_pos : 0 < G.degree x := G.degree_pos_of_adj hxy
  have hsum : ∑ z : V, neighborWeight G x z =
      ∑ _z ∈ G.neighborFinset x, (G.degree x : ℝ)⁻¹ := by
    dsimp [neighborWeight]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z : V ↦ G.Adj x z) = G.neighborFinset x := by
      ext z; simp
    rw [hfilt]
  rw [hsum, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hdeg_pos.ne')

/-- Pairing `f : V → ℝ` against `neighborWeight G x` equals the uniform neighbor average. -/
theorem sum_mul_neighborWeight_eq [DecidableRel G.Adj] (x : V) (f : V → ℝ) :
    ∑ z : V, f z * neighborWeight G x z =
      (G.degree x : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset x, f w := by
  classical
  have hpull : ∀ z : V, f z * neighborWeight G x z =
      if z ∈ G.neighborFinset x then f z * (G.degree x : ℝ)⁻¹ else 0 := by
    intro z
    rw [neighborWeight_apply]
    by_cases hxz : G.Adj x z <;> simp [hxz]
  simp_rw [hpull]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun z : V ↦ z ∈ G.neighborFinset x) = G.neighborFinset x := by
    ext z; simp
  rw [hfilt, ← Finset.sum_mul, mul_comm]

/-- For a connected finite graph `G` and any edge `G.Adj x y`, the finite graph transport distance
`G.graphTransportDist (neighborWeight G x) (neighborWeight G y)` equals the `1`-Wasserstein
distance
`(TauCeti.wassersteinEDist 1 (G.neighborUniformMeasure x) (G.neighborUniformMeasure y)).toReal`.
-/
theorem graphTransportDist_neighborWeight_eq_wassersteinEDist_toReal [DecidableRel G.Adj]
    (hconn : G.Connected) {x y : V} (hxy : G.Adj x y) :
    G.graphTransportDist (neighborWeight G x) (neighborWeight G y) =
      (TauCeti.wassersteinEDist 1
        (G.neighborUniformMeasure x) (G.neighborUniformMeasure y)).toReal := by
  have hx := isWeightVec_neighborWeight G hxy
  have hy := isWeightVec_neighborWeight G hxy.symm
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hlip, hf_eq⟩ := G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hconn hx hy
    rw [← hf_eq]
    have hdiff : ∑ z : V, f z * (neighborWeight G x z - neighborWeight G y z) =
        (G.degree x : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset x, f u -
          (G.degree y : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset y, f v := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_neighborWeight_eq]
    rw [hdiff]
    exact G.avg_sub_avg_le_wassersteinEDist_toReal hxy hlip
  · obtain ⟨f, hlip, hf_eq⟩ := G.exists_lipschitz_avg_sub_avg_eq_wassersteinEDist_toReal hxy
    rw [← hf_eq]
    have hdiff : (G.degree x : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset x, f u -
        (G.degree y : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset y, f v =
        ∑ z : V, f z * (neighborWeight G x z - neighborWeight G y z) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_neighborWeight_eq]
    rw [hdiff]
    exact G.sum_mul_sub_le_graphTransportDist hconn hx hy hlip

/-- Across any edge `G.Adj x y` in a connected finite graph `G`, Ollivier–Ricci curvature satisfies
`G.ollivierRicci x y = 1 - G.graphTransportDist (neighborWeight G x) (neighborWeight G y)`. -/
theorem ollivierRicci_eq_one_sub_graphTransportDist_neighborWeight [DecidableRel G.Adj]
    (hconn : G.Connected) {x y : V} (hxy : G.Adj x y) :
    G.ollivierRicci x y =
      1 - G.graphTransportDist (neighborWeight G x) (neighborWeight G y) := by
  rw [G.ollivierRicci_of_adj hxy,
    graphTransportDist_neighborWeight_eq_wassersteinEDist_toReal G hconn hxy]

end NeighborDistributionBridge

/-! ### 2. Local Tree Initialization $T_{xy}$ and LCM Step Bounds -/

section PendantAcyclicity

variable {V : Type*}

/-- Adding a pendant edge `s(y, v)` (`y ≠ v`) to an acyclic edge set `E₀` where `v` is isolated
preserves acyclicity. -/
private theorem isAcyclic_fromEdgeSet_insert_pendant {E₀ : Set (Sym2 V)}
    (hacyc : (fromEdgeSet E₀).IsAcyclic) {y v : V} (hyv : y ≠ v)
    (hiso : ∀ z : V, ¬ (fromEdgeSet E₀).Adj z v) :
    (fromEdgeSet (insert s(y, v) E₀)).IsAcyclic := by
  rw [isAcyclic_iff_forall_isBridge]
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hadj : (fromEdgeSet (insert s(y, v) E₀)).Adj a b := he
    have hab_mem := (fromEdgeSet_adj ..).mp hadj
    rw [isBridge_iff_forall_walk_mem_edges]
    intro w
    by_contra hno
    rcases Set.mem_insert_iff.mp hab_mem.1 with heq_yv | hab_E₀
    · have h_avoid : ∀ {p q : V} (r : (fromEdgeSet (insert s(y, v) E₀)).Walk p q),
          s(y, v) ∉ r.edges → p ≠ v → q ≠ v := by
        intro p q r
        induction r with
        | nil => intro _ hpv hqv; exact hpv hqv
        | @cons p' q' r' hpq' r_tail ih =>
          intro hno_r hp'v hr'v
          have hpq'_mem := (fromEdgeSet_adj ..).mp hpq'
          have hne_yv : s(p', q') ≠ s(y, v) := by
            intro h
            apply hno_r
            simp only [Walk.edges_cons, List.mem_cons, h, true_or]
          have hadj_E₀ : (fromEdgeSet E₀).Adj p' q' :=
            (fromEdgeSet_adj ..).mpr
              ⟨(Set.mem_insert_iff.mp hpq'_mem.1).resolve_left hne_yv, hpq'_mem.2⟩
          have hq'v : q' ≠ v := fun h ↦ hiso p' (h ▸ hadj_E₀)
          exact ih (fun hm ↦ hno_r (List.mem_cons_of_mem _ hm)) hq'v hr'v
      have hno_yv : s(y, v) ∉ w.edges := by simpa [heq_yv] using hno
      rcases Sym2.eq_iff.mp heq_yv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h_avoid w hno_yv hyv rfl
      · exact h_avoid w.reverse (by simpa using hno_yv) hyv rfl
    · have hadj_E₀ : (fromEdgeSet E₀).Adj a b := (fromEdgeSet_adj ..).mpr ⟨hab_E₀, hab_mem.2⟩
      have hbr_E₀ : (fromEdgeSet E₀).IsBridge s(a, b) :=
        isAcyclic_iff_forall_adj_isBridge.mp hacyc hadj_E₀
      have hav : a ≠ v := fun h ↦ hiso b (h ▸ hadj_E₀.symm)
      have hbv : b ≠ v := fun h ↦ hiso a (h ▸ hadj_E₀)
      have lift_walk : ∀ (n : ℕ) {p q : V} (r : (fromEdgeSet (insert s(y, v) E₀)).Walk p q),
          r.length ≤ n → p ≠ v → q ≠ v →
          ∃ r₀ : (fromEdgeSet E₀).Walk p q, ∀ g ∈ r₀.edges, g ∈ r.edges := by
        intro n
        induction n with
        | zero =>
          intro p q r hlen hpv hqv
          cases r with
          | nil => exact ⟨Walk.nil, fun _ h ↦ absurd h (List.not_mem_nil)⟩
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro p q r hlen hpv hqv
          cases r with
          | nil => exact ⟨Walk.nil, fun _ h ↦ absurd h (List.not_mem_nil)⟩
          | @cons _ q' _ hpq' r_tail =>
            have hpq'_mem := (fromEdgeSet_adj ..).mp hpq'
            by_cases heq_yv : s(p, q') = s(y, v)
            · rcases Sym2.eq_iff.mp heq_yv with ⟨hp_y, hq'_v⟩ | ⟨hp_v, _⟩
              · cases r_tail with
                | nil => exact absurd hq'_v hqv
                | @cons _ z _ hvz r_tail2 =>
                  have hvz_mem := (fromEdgeSet_adj ..).mp hvz
                  have hvz_yv : s(v, z) = s(y, v) := by
                    rcases Set.mem_insert_iff.mp hvz_mem.1 with h1 | h2
                    · rwa [hq'_v] at h1
                    · exact absurd (hq'_v ▸ (fromEdgeSet_adj ..).mpr ⟨h2, hvz_mem.2⟩).symm (hiso z)
                  have hzy : z = y := by
                    rcases Sym2.eq_iff.mp hvz_yv with ⟨hvy', _⟩ | ⟨_, hzy'⟩
                    · exact absurd hvy'.symm hyv
                    · exact hzy'
                  let r2 : (fromEdgeSet (insert s(y, v) E₀)).Walk y q := hzy.symm ▸ r_tail2
                  have hlen2 : r2.length ≤ n := by
                    have hlen_eq : r2.length = r_tail2.length := by
                      dsimp [r2]; subst hzy; rfl
                    rw [hlen_eq]
                    simp only [Walk.length_cons] at hlen
                    omega
                  obtain ⟨r₀, hr₀_sub⟩ := ih r2 hlen2 hyv hqv
                  refine ⟨hp_y ▸ r₀, fun g hg ↦ ?_⟩
                  have hg' : g ∈ r₀.edges := by
                    subst hp_y
                    exact hg
                  have hg2 : g ∈ r_tail2.edges := by
                    have h1 := hr₀_sub g hg'
                    subst hzy
                    exact h1
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg2)
              · exact absurd hp_v hpv
            · have hpq'_E₀ : (fromEdgeSet E₀).Adj p q' :=
                (fromEdgeSet_adj ..).mpr
                  ⟨(Set.mem_insert_iff.mp hpq'_mem.1).resolve_left heq_yv, hpq'_mem.2⟩
              have hq'v : q' ≠ v := fun h ↦ hiso p (h ▸ hpq'_E₀)
              have hlen' : r_tail.length ≤ n := by
                simp only [Walk.length_cons] at hlen
                omega
              obtain ⟨r₀_tail, hr₀_sub⟩ := ih r_tail hlen' hq'v hqv
              refine ⟨Walk.cons hpq'_E₀ r₀_tail, fun g hg ↦ ?_⟩
              simp only [Walk.edges_cons, List.mem_cons] at hg ⊢
              rcases hg with rfl | hg'
              · exact Or.inl rfl
              · exact Or.inr (hr₀_sub g hg')
      obtain ⟨w₀, hw₀_sub⟩ := lift_walk w.length w le_rfl hav hbv
      have hmem_w₀ : s(a, b) ∈ w₀.edges :=
        (isBridge_iff_forall_walk_mem_edges.mp hbr_E₀) w₀
      exact hno (hw₀_sub s(a, b) hmem_w₀)

end PendantAcyclicity

section LocalTreeAndStepBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edge set `E(H_{xy})` of the local two-level BFS tree centered at `x` for an edge `{x, y}`:
all star edges `{x, u}` for `u ∈ N(x)` together with `{y, v}` for
`v ∈ N(y) \ ({x} ∪ N(x))`. -/
noncomputable def localEdgeStarEdges [DecidableEq V] (x y : V) : Finset (Sym2 V) :=
  (G.neighborFinset x).image (fun u ↦ s(x, u)) ∪
    ((G.neighborFinset y) \ insert x (G.neighborFinset x)).image (fun v ↦ s(y, v))

/-- Every edge in `localEdgeStarEdges G x y` is an edge of `G`. -/
theorem localEdgeStarEdges_subset_edgeFinset [DecidableEq V] (x y : V) :
    localEdgeStarEdges G x y ⊆ G.edgeFinset := by
  intro e he
  unfold localEdgeStarEdges at he
  rcases Finset.mem_union.mp he with h1 | h2
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
    exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr ((G.mem_neighborFinset x u).mp hu))
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
    exact G.mem_edgeFinset.mpr
      (G.mem_edgeSet.mpr ((G.mem_neighborFinset y v).mp (Finset.mem_sdiff.mp hv).1))

/-- For any vertices `x, y : V`, the local graph `fromEdgeSet (localEdgeStarEdges G x y)` is
acyclic. -/
theorem isAcyclic_fromEdgeSet_localEdgeStarEdges [DecidableEq V] (x y : V) :
    (fromEdgeSet (localEdgeStarEdges G x y : Set (Sym2 V))).IsAcyclic := by
  classical
  let E₁ : Finset (Sym2 V) := (G.neighborFinset x).image (fun u ↦ s(x, u))
  have hE₁_acyc : (fromEdgeSet (E₁ : Set (Sym2 V))).IsAcyclic := by
    rw [isAcyclic_iff_forall_isBridge]
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hadj : (fromEdgeSet (E₁ : Set (Sym2 V))).Adj a b := he
      have hab_mem := (fromEdgeSet_adj ..).mp hadj
      obtain ⟨u, hu, heq_u⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hab_mem.1)
      have hstar_walk : ∀ {p q : V} (r : (fromEdgeSet (E₁ : Set (Sym2 V))).Walk p q),
          p ≠ x → s(x, p) ∈ r.edges ∨ p = q := by
        intro p q r hp_ne
        cases r with
        | nil => exact Or.inr rfl
        | @cons p' q' r' hpq' _ =>
          have hpq'_mem := (fromEdgeSet_adj ..).mp hpq'
          obtain ⟨w₀, _, heq_w⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hpq'_mem.1)
          rcases Sym2.eq_iff.mp heq_w with ⟨hx_p', _⟩ | ⟨hx_q', _⟩
          · exact False.elim (hp_ne hx_p'.symm)
          · left
            rw [Walk.edges_cons, List.mem_cons]
            left
            rw [← hx_q', Sym2.eq_swap]
      rw [isBridge_iff_forall_walk_mem_edges]
      intro w
      rcases Sym2.eq_iff.mp heq_u with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hux : u ≠ x := G.ne_of_adj ((G.mem_neighborFinset x u).mp hu).symm
        rcases hstar_walk w.reverse hux with hmem | heq
        · simpa using hmem
        · exact False.elim (hux heq)
      · have hux : u ≠ x := G.ne_of_adj ((G.mem_neighborFinset x u).mp hu).symm
        rcases hstar_walk w hux with hmem | heq
        · exact Sym2.eq_swap ▸ hmem
        · exact False.elim (hux heq)
  let S_ext : Finset V := (G.neighborFinset y) \ insert x (G.neighborFinset x)
  suffices hrec : ∀ (S : Finset V), S ⊆ S_ext →
      (fromEdgeSet ((E₁ ∪ S.image (fun v ↦ s(y, v)) : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic by
    simpa [localEdgeStarEdges, E₁, S_ext] using hrec S_ext Finset.Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simpa using hE₁_acyc
  | @insert v S' hvS' ih =>
    intro hsub
    have hS'_sub : S' ⊆ S_ext := (Finset.subset_insert _ _).trans hsub
    have hv_ext : v ∈ S_ext := hsub (Finset.mem_insert_self _ _)
    have hv_ny : G.Adj y v := (G.mem_neighborFinset y v).mp (Finset.mem_sdiff.mp hv_ext).1
    have hv_not_xN : v ∉ insert x (G.neighborFinset x) := (Finset.mem_sdiff.mp hv_ext).2
    have hvy_ne : y ≠ v := G.ne_of_adj hv_ny
    have hacyc' := ih hS'_sub
    have hset_eq : ((E₁ ∪ (insert v S').image (fun u ↦ s(y, u)) : Finset (Sym2 V)) : Set (Sym2 V)) =
        insert s(y, v) ((E₁ ∪ S'.image (fun u ↦ s(y, u)) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Set.mem_union,
        Set.mem_image, Set.mem_insert_iff]
      constructor
      · rintro (h | ⟨u, rfl | hu, rfl⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
      · rintro (rfl | h | ⟨u, hu, rfl⟩)
        · exact Or.inr ⟨v, Or.inl rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨u, Or.inr hu, rfl⟩
    rw [hset_eq]
    refine isAcyclic_fromEdgeSet_insert_pendant hacyc' hvy_ne fun z hzv ↦ ?_
    have hzv_mem := (fromEdgeSet_adj ..).mp hzv
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hzv_mem.1) with h1 | h2
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h1
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hv_not_xN (Finset.mem_insert_of_mem hu)
      · exact hv_not_xN (Finset.mem_insert_self _ _)
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hvS' hu
      · exact hvy_ne rfl

/-- **Local spanning tree initialization**: for any edge
`G.Adj x y` in a connected finite graph `G`, there exists a spanning tree `T_{xy}` extending
`H_{xy}` such that `treeTransportDist G (neighborWeight G x) (neighborWeight G y) T_{xy} ≤ 3`. -/
theorem exists_local_spanningTree_treeTransportDist_le_three [DecidableEq V] (hconn : G.Connected)
    {x y : V} (hxy : G.Adj x y) :
    ∃ T : SpanningTree G,
      localEdgeStarEdges G x y ⊆ T.1 ∧
      treeTransportDist G (neighborWeight G x) (neighborWeight G y) T ≤ 3 := by
  classical
  have hsub_edgeSet : (localEdgeStarEdges G x y : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    G.mem_edgeFinset.mp (localEdgeStarEdges_subset_edgeFinset G x y (Finset.mem_coe.mp he))
  obtain ⟨T, hT_sub⟩ := exists_spanningTree_superset_of_isAcyclic G hconn
    hsub_edgeSet (isAcyclic_fromEdgeSet_localEdgeStarEdges G x y)
  refine ⟨T, hT_sub, ?_⟩
  have hx := isWeightVec_neighborWeight G hxy
  have hy := isWeightVec_neighborWeight G hxy.symm
  let P : V → V → ℝ := fun u v ↦ neighborWeight G x u * neighborWeight G y v
  have hP : IsDiscreteCoupling (neighborWeight G x) (neighborWeight G y) P := by
    refine ⟨fun u v ↦ mul_nonneg (neighborWeight_nonneg G x u) (neighborWeight_nonneg G y v),
      fun u ↦ ?_, fun v ↦ ?_⟩
    · simp only [P, ← Finset.mul_sum, hy.sum_eq_one, mul_one]
    · simp only [P, ← Finset.sum_mul, hx.sum_eq_one, one_mul]
  refine ((treeGraph G T).graphTransportDist_le_of_isDiscreteCoupling hP).trans ?_
  have hdist_le : ∀ u v : V, G.Adj x u → G.Adj y v → (treeGraph G T).dist u v ≤ 3 := by
    intro u v hxu hyv
    have hxu_T : (treeGraph G T).Adj x u := (treeGraph_adj_iff G).mpr <| hT_sub <|
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((G.mem_neighborFinset x u).mpr hxu))
    by_cases hv_xN : v ∈ insert x (G.neighborFinset x)
    · rcases Finset.mem_insert.mp hv_xN with rfl | hv_nx
      · exact ((treeGraph G T).dist_le (Walk.cons hxu_T.symm Walk.nil)).trans
          (by simp only [Walk.length_cons, Walk.length_nil]; norm_num)
      · have hxv_T : (treeGraph G T).Adj x v := (treeGraph_adj_iff G).mpr <| hT_sub <|
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv_nx)
        exact ((treeGraph G T).dist_le
          (Walk.cons hxu_T.symm (Walk.cons hxv_T Walk.nil))).trans
          (by simp only [Walk.length_cons, Walk.length_nil]; norm_num)
    · have hxy_T : (treeGraph G T).Adj x y := (treeGraph_adj_iff G).mpr <| hT_sub <|
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((G.mem_neighborFinset x y).mpr hxy))
      have hyv_T : (treeGraph G T).Adj y v := (treeGraph_adj_iff G).mpr <| hT_sub <|
        Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y v).mpr hyv, hv_xN⟩))
      exact ((treeGraph G T).dist_le
        (Walk.cons hxu_T.symm (Walk.cons hxy_T (Walk.cons hyv_T Walk.nil)))).trans
        (by simp only [Walk.length_cons, Walk.length_nil]; norm_num)
  calc ∑ u : V, ∑ v : V, ((treeGraph G T).dist u v : ℝ) * P u v
      ≤ ∑ u : V, ∑ v : V, (3 : ℝ) * P u v := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        by_cases hxu : G.Adj x u
        · by_cases hyv : G.Adj y v
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdist_le u v hxu hyv)
              (hP.nonneg u v)
          · simp [P, neighborWeight_apply, hyv]
        · simp [P, neighborWeight_apply, hxu]
    _ = (3 : ℝ) * ∑ u : V, neighborWeight G x u * ∑ v : V, neighborWeight G y v := by
        simp only [P, ← Finset.mul_sum]
    _ = 3 := by simp [hy.sum_eq_one, hx.sum_eq_one]

/-- Across any edge `G.Adj x y`, `neighborWeight G x - neighborWeight G y` takes values in
`(Nat.lcm (G.degree x) (G.degree y) : ℝ)⁻¹ • ℤ`, so `minImprovementGap` is at least
`(Nat.lcm (G.degree x) (G.degree y) : ℝ)⁻¹`. -/
theorem le_minImprovementGap_neighborWeight {x y : V} (hxy : G.Adj x y) :
    (Nat.lcm (G.degree x) (G.degree y) : ℝ)⁻¹ ≤
      minImprovementGap G (neighborWeight G x) (neighborWeight G y) := by
  classical
  have hx := isWeightVec_neighborWeight G hxy
  have hy := isWeightVec_neighborWeight G hxy.symm
  have hdx_pos : 0 < G.degree x := G.degree_pos_of_adj hxy
  have hdy_pos : 0 < G.degree y := G.degree_pos_of_adj hxy.symm
  let L : ℕ := Nat.lcm (G.degree x) (G.degree y)
  have hL_pos : 0 < L := Nat.lcm_pos hdx_pos hdy_pos
  have hα_pos : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hL_pos)
  have hα_le_one : (L : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Nat.cast_pos.mpr hL_pos)]
    exact_mod_cast Nat.succ_le_of_lt hL_pos
  obtain ⟨qx, hqx⟩ := Nat.dvd_lcm_left (G.degree x) (G.degree y)
  obtain ⟨qy, hqy⟩ := Nat.dvd_lcm_right (G.degree x) (G.degree y)
  have hinv_x : (G.degree x : ℝ)⁻¹ = (qx : ℝ) * (L : ℝ)⁻¹ := by
    have hL_eq : (L : ℝ) = (G.degree x : ℝ) * (qx : ℝ) := by exact_mod_cast hqx
    have hqx_ne : (qx : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hL_eq
      exact (Nat.cast_ne_zero.mpr hL_pos.ne') hL_eq
    rw [hL_eq, mul_inv, mul_comm ((G.degree x : ℝ)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hqx_ne, one_mul]
  have hinv_y : (G.degree y : ℝ)⁻¹ = (qy : ℝ) * (L : ℝ)⁻¹ := by
    have hL_eq : (L : ℝ) = (G.degree y : ℝ) * (qy : ℝ) := by exact_mod_cast hqy
    have hqy_ne : (qy : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hL_eq
      exact (Nat.cast_ne_zero.mpr hL_pos.ne') hL_eq
    rw [hL_eq, mul_inv, mul_comm ((G.degree y : ℝ)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hqy_ne, one_mul]
  have hne_xy : neighborWeight G x ≠ neighborWeight G y := by
    intro heq
    have hy_val : neighborWeight G x y = neighborWeight G y y := congrFun heq y
    rw [neighborWeight_apply, neighborWeight_apply] at hy_val
    have hny : ¬ G.Adj y y := G.loopless.irrefl y
    simp only [hxy, hny, ↓reduceIte, inv_eq_zero, Nat.cast_eq_zero] at hy_val
    exact hdx_pos.ne' hy_val
  refine le_minImprovementGap_of_int_sub G hx hy hne_xy hα_pos fun z ↦ ?_
  dsimp only [neighborWeight]
  by_cases hxz : G.Adj x z <;> by_cases hyz : G.Adj y z
  · refine ⟨(qx : ℤ) - (qy : ℤ), ?_⟩
    simp only [hxz, hyz, ↓reduceIte, Int.cast_sub, Int.cast_natCast, sub_mul]
    convert congrArg₂ (· - ·) hinv_x hinv_y
  · refine ⟨(qx : ℤ), ?_⟩
    simp only [hxz, hyz, ↓reduceIte, sub_zero, Int.cast_natCast]
    convert hinv_x
  · refine ⟨-(qy : ℤ), ?_⟩
    simp only [hxz, hyz, ↓reduceIte, zero_sub, Int.cast_neg, Int.cast_natCast, neg_mul]
    convert congrArg Neg.neg hinv_y
  · refine ⟨0, ?_⟩
    simp [hxz, hyz]

/-- **Single-edge Ollivier–Ricci steepest-descent complexity bound**: starting from the local
spanning tree `T_{xy}`, monotone steepest descent computes `G.ollivierRicci x y` in `k` strict
descent moves and total walk length `p.length ≤ Fintype.card V * k`, with
`(k : ℝ) ≤ 3 * (Nat.lcm (G.degree x) (G.degree y) : ℝ)` and
`(k : ℝ) ≤ 3 * (G.maxDegree : ℝ) ^ 2`. -/
theorem exists_ollivierRicci_descent_walk_bound [DecidableEq V] (hconn : G.Connected)
    {x y : V} (hxy : G.Adj x y) :
    ∃ (T₀ Tₘ : SpanningTree G) (p : (stateGraph G).Walk T₀ Tₘ) (k : ℕ),
      localEdgeStarEdges G x y ⊆ T₀.1 ∧
      IsMonotoneDescentWalk G (treeTransportDist G (neighborWeight G x) (neighborWeight G y)) p k ∧
      p.length ≤ Fintype.card V * k ∧
      G.ollivierRicci x y =
        1 - treeTransportDist G (neighborWeight G x) (neighborWeight G y) Tₘ ∧
      (k : ℝ) ≤ 3 * (Nat.lcm (G.degree x) (G.degree y) : ℝ) ∧
      (k : ℝ) ≤ 3 * (G.maxDegree : ℝ) ^ 2 := by
  have hx := isWeightVec_neighborWeight G hxy
  have hy := isWeightVec_neighborWeight G hxy.symm
  obtain ⟨T₀, hT₀_sub, hT₀_le⟩ := exists_local_spanningTree_treeTransportDist_le_three G hconn hxy
  obtain ⟨Tₘ, p, k, hp, hlen, -, hTₘ_opt⟩ :=
    exists_monotone_descent_walk_convergence G hconn hx hy T₀
  have hmul := hp.mul_minImprovementGap_le G
  have hTₘ_nn : 0 ≤ treeTransportDist G (neighborWeight G x) (neighborWeight G y) Tₘ :=
    treeTransportDist_nonneg G hx hy Tₘ
  have hgap := le_minImprovementGap_neighborWeight G hxy
  have hL_pos : (0 : ℝ) < (Nat.lcm (G.degree x) (G.degree y) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lcm_pos (G.degree_pos_of_adj hxy) (G.degree_pos_of_adj hxy.symm))
  have hstep : (k : ℝ) * (Nat.lcm (G.degree x) (G.degree y) : ℝ)⁻¹ ≤ 3 := by
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hk_le_3L : (k : ℝ) ≤ 3 * (Nat.lcm (G.degree x) (G.degree y) : ℝ) := by
    calc (k : ℝ) = ((k : ℝ) * (Nat.lcm (G.degree x) (G.degree y) : ℝ)⁻¹) *
          (Nat.lcm (G.degree x) (G.degree y) : ℝ) := by
          rw [mul_assoc, inv_mul_cancel₀ hL_pos.ne', mul_one]
      _ ≤ 3 * (Nat.lcm (G.degree x) (G.degree y) : ℝ) :=
          mul_le_mul_of_nonneg_right hstep hL_pos.le
  refine ⟨T₀, Tₘ, p, k, hT₀_sub, hp, hlen, ?_, hk_le_3L, ?_⟩
  · rw [ollivierRicci_eq_one_sub_graphTransportDist_neighborWeight G hconn hxy, hTₘ_opt]
  · have hlcm_le : Nat.lcm (G.degree x) (G.degree y) ≤ G.degree x * G.degree y :=
      Nat.lcm_le_mul (G.degree_pos_of_adj hxy) (G.degree_pos_of_adj hxy.symm)
    have hdx_le : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
    have hdy_le : G.degree y ≤ G.maxDegree := G.degree_le_maxDegree y
    have hmul_le : (Nat.lcm (G.degree x) (G.degree y) : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 := by
      have h1 : (Nat.lcm (G.degree x) (G.degree y) : ℝ) ≤ (G.degree x : ℝ) * (G.degree y : ℝ) := by
        exact_mod_cast hlcm_le
      have h2 : (G.degree x : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hdx_le
      have h3 : (G.degree y : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hdy_le
      nlinarith [show (0 : ℝ) ≤ G.degree x from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ G.degree y from Nat.cast_nonneg _]
    nlinarith

/-- Symmetric edge LCM degree function `Sym2 V → ℝ`. -/
noncomputable def edgeLcmDegree (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y ↦ (Nat.lcm (G.degree x) (G.degree y) : ℝ),
    fun _ _ ↦ by dsimp only; rw [Nat.lcm_comm]⟩ e

/-- **All-edge descent-step bound**: summing `3 * lcm(deg x, deg y)` over all edges of `G` is
at most `3 * |E| * Δ^2`. -/
theorem sum_lcm_degree_le_card_edgeFinset_mul_maxDegree_sq :
    3 * ∑ e ∈ G.edgeFinset, edgeLcmDegree G e ≤
      3 * (G.edgeFinset.card : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  have hterm : ∀ e ∈ G.edgeFinset, edgeLcmDegree G e ≤ (G.maxDegree : ℝ) ^ 2 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      dsimp [edgeLcmDegree]
      have h1 : (Nat.lcm (G.degree x) (G.degree y) : ℝ) ≤
          (G.degree x : ℝ) * (G.degree y : ℝ) := by
        exact_mod_cast Nat.lcm_le_mul (G.degree_pos_of_adj hxy) (G.degree_pos_of_adj hxy.symm)
      have h2 : (G.degree x : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree x
      have h3 : (G.degree y : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree y
      nlinarith [show (0 : ℝ) ≤ G.degree x from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ G.degree y from Nat.cast_nonneg _]
  calc 3 * ∑ e ∈ G.edgeFinset, edgeLcmDegree G e
      ≤ 3 * ∑ _e ∈ G.edgeFinset, (G.maxDegree : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = 3 * (G.edgeFinset.card : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- **`d`-regular refinement**: if `G` is `d`-regular, then
`3 * ∑_{e ∈ E} lcm(deg x, deg y) = 3 * |E| * d`. -/
theorem sum_lcm_degree_eq_of_isRegularOfDegree
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    3 * ∑ e ∈ G.edgeFinset, edgeLcmDegree G e = 3 * (G.edgeFinset.card : ℝ) * (d : ℝ) := by
  have hterm : ∀ e ∈ G.edgeFinset, edgeLcmDegree G e = (d : ℝ) := by
    intro e _
    induction e using Sym2.inductionOn with
    | _ x y =>
      dsimp [edgeLcmDegree]
      rw [hreg x, hreg y, Nat.lcm_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

end LocalTreeAndStepBounds

/-! ### 3. Fundamental-Cycle Exchange Cost Identity and Median Optimality -/

section CycleExchangeAndMedian

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Oriented cut imbalance `s_T(a, b) = ∑_{z ∈ S_a} (μ z - ν z)` across edge `s(a, b)` of `T`. -/
noncomputable def orientedCutMass (μ ν : V → ℝ) (T : SpanningTree G) (a b : V) : ℝ := by
  classical
  exact ∑ z ∈ (treeGraph G T).edgeSide a b, (μ z - ν z)

private theorem treeTransportDist_eq_sum_abs_orientedCutMass
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T : SpanningTree G) :
    treeTransportDist G μ ν T = ∑ g ∈ T.1, |orientedCutMass G μ ν T g.out.1 g.out.2| := by
  classical
  let _ : Fintype G.Dart := finDart G
  let _ : Fintype (treeGraph G T).Dart := finDart (treeGraph G T)
  rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T]
  let inc : (treeGraph G T).Dart → G.Dart := fun d ↦ ⟨d.toProd, treeGraph_le G T d.adj⟩
  have hinc_inj : Function.Injective inc := fun d₁ d₂ h ↦
    Dart.ext d₁ d₂ (congrArg (fun d : G.Dart ↦ d.toProd) h)
  have hsum_img : ∑ e : G.Dart, canonicalTreeFlow G μ ν T e =
      ∑ d : (treeGraph G T).Dart, canonicalTreeFlow G μ ν T (inc d) := by
    have himg : ∑ e ∈ Finset.univ.image inc, canonicalTreeFlow G μ ν T e =
        ∑ d : (treeGraph G T).Dart, canonicalTreeFlow G μ ν T (inc d) :=
      Finset.sum_image fun _ _ _ _ h ↦ hinc_inj h
    rw [← himg]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    have hn : s(e.fst, e.snd) ∉ T.1 := fun hmem ↦ he <|
      Finset.mem_image.mpr ⟨⟨e.toProd, (treeGraph_adj_iff G).mpr hmem⟩,
        Finset.mem_univ _, by cases e; rfl⟩
    exact canonicalTreeFlow_apply_of_notMem G hn
  rw [hsum_img]
  let rep : T.1 → (treeGraph G T).Dart := fun e ↦
    ⟨e.1.out, by
      rw [treeGraph_adj_iff G]
      have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
      rw [hout]
      exact e.2⟩
  let pairFin : T.1 → Finset (treeGraph G T).Dart := fun e ↦ {rep e, (rep e).symm}
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset T.1) pairFin := by
    intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    have heq₁ : s(d.fst, d.snd) = e₁.1 := by
      simp only [pairFin, Finset.mem_insert, Finset.mem_singleton] at hd₁
      rcases hd₁ with rfl | rfl
      · exact Quot.out_eq e₁.1
      · rw [Sym2.eq_swap]; exact Quot.out_eq e₁.1
    have heq₂ : s(d.fst, d.snd) = e₂.1 := by
      simp only [pairFin, Finset.mem_insert, Finset.mem_singleton] at hd₂
      rcases hd₂ with rfl | rfl
      · exact Quot.out_eq e₂.1
      · rw [Sym2.eq_swap]; exact Quot.out_eq e₂.1
    exact hne (Subtype.ext (heq₁.symm.trans heq₂))
  have huniv : Finset.biUnion Finset.univ pairFin = Finset.univ := by
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, pairFin,
      Finset.mem_insert, Finset.mem_singleton]
    have hdT : s(d.fst, d.snd) ∈ T.1 := (treeGraph_adj_iff G).mp d.adj
    refine ⟨⟨s(d.fst, d.snd), hdT⟩, ?_⟩
    have hout : s((rep ⟨s(d.fst, d.snd), hdT⟩).fst, (rep ⟨s(d.fst, d.snd), hdT⟩).snd) =
        s(d.fst, d.snd) := Quot.out_eq _
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Dart.ext d _ (Prod.ext h1.symm h2.symm)
    · right; exact Dart.ext d _ (Prod.ext h2.symm h1.symm)
  rw [← huniv, Finset.sum_biUnion hdisj, ← Finset.sum_coe_sort T.1]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne_d : rep e ≠ (rep e).symm := fun h ↦
    (treeGraph G T).ne_of_adj (rep e).adj
      (congrArg (fun d : (treeGraph G T).Dart ↦ d.fst) h)
  rw [Finset.sum_pair hne_d]
  have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
  have heT : s((inc (rep e)).fst, (inc (rep e)).snd) ∈ T.1 := by
    change s(e.1.out.1, e.1.out.2) ∈ T.1
    rw [hout]
    exact e.2
  have heTs : s((inc (rep e)).symm.fst, (inc (rep e)).symm.snd) ∈ T.1 := by
    change s(e.1.out.2, e.1.out.1) ∈ T.1
    rw [Sym2.eq_swap]
    exact heT
  have hdiff := canonicalTreeFlow_sub_symm G hμ hν T (inc (rep e)) heT
  have h1 := canonicalTreeFlow_nonneg G μ ν T (inc (rep e))
  have h2 := canonicalTreeFlow_nonneg G μ ν T (inc (rep e)).symm
  have habs_add : canonicalTreeFlow G μ ν T (inc (rep e)) +
      canonicalTreeFlow G μ ν T (inc (rep e)).symm =
      |canonicalTreeFlow G μ ν T (inc (rep e)) -
        canonicalTreeFlow G μ ν T (inc (rep e)).symm| := by
    have hzero_or : canonicalTreeFlow G μ ν T (inc (rep e)) = 0 ∨
        canonicalTreeFlow G μ ν T (inc (rep e)).symm = 0 := by
      rw [canonicalTreeFlow_apply_of_mem G heT, canonicalTreeFlow_apply_of_mem G heTs]
      have hneg := sum_edgeSide_sub_neg G hμ hν T heT
      change max (∑ z ∈ (treeGraph G T).edgeSide e.1.out.1 e.1.out.2, (μ z - ν z)) 0 = 0 ∨
        max (∑ z ∈ (treeGraph G T).edgeSide e.1.out.2 e.1.out.1, (μ z - ν z)) 0 = 0
      rcases le_total 0 (∑ z ∈ (treeGraph G T).edgeSide e.1.out.1 e.1.out.2, (μ z - ν z)) with
        hp | hn
      · right; rw [max_eq_right]; dsimp [inc, rep] at hneg; linarith
      · left; exact max_eq_right hn
    rcases hzero_or with hz | hz
    · rw [hz, zero_add, zero_sub, abs_neg, abs_of_nonneg h2]
    · rw [hz, add_zero, sub_zero, abs_of_nonneg h1]
  change canonicalTreeFlow G μ ν T (inc (rep e)) +
      canonicalTreeFlow G μ ν T (inc (rep e)).symm =
      |orientedCutMass G μ ν T e.1.out.1 e.1.out.2|
  rw [habs_add, hdiff]
  rfl

private theorem isTree_edgeSide_eq_of_forall_adj
    {H : SimpleGraph V} (hH : H.IsTree) {a b : V} (hab : H.Adj a b)
    (S : Finset V) (ha : a ∈ S) (hb : b ∉ S)
    (hstep : ∀ x y : V, H.Adj x y → s(x, y) ≠ s(a, b) → (x ∈ S ↔ y ∈ S)) :
    H.edgeSide a b = S := by
  classical
  have hbr : H.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hab
  have hcompl : (H.edgeSide a b)ᶜ = (H.edgeSide b a) := hbr.compl_edgeSide hH.connected.preconnected
  have hwalk_pres : ∀ {P : V → Prop},
      (∀ x y : V, H.Adj x y → s(x, y) ≠ s(a, b) → (P x ↔ P y)) →
      ∀ {u w : V}, (H.deleteEdges {s(a, b)}).Reachable u w → P u → P w := by
    intro P hP u w hr hu
    obtain ⟨q⟩ := hr
    induction q with
    | nil => exact hu
    | @cons x y z hxy _ ih =>
      have hxy' : H.Adj x y ∧ s(x, y) ≠ s(a, b) := by
        simpa [deleteEdges_adj] using hxy
      exact ih ((hP x y hxy'.1 hxy'.2).mp hu)
  ext z
  constructor
  · intro hz
    exact hwalk_pres hstep (SimpleGraph.mem_edgeSide.mp hz) ha
  · intro hzS
    by_contra hz_not
    have hz_ba : z ∈ H.edgeSide b a := hcompl ▸ Finset.mem_compl.mpr hz_not
    have hr_ba : (H.deleteEdges {s(a, b)}).Reachable b z := by
      have hr' := SimpleGraph.mem_edgeSide.mp hz_ba
      rwa [Sym2.eq_swap] at hr'
    exact hb (hwalk_pres hstep hr_ba.symm hzS)

omit [Fintype V] in
private theorem reachable_deleteEdges_singleton_of_notMem_edges {H : SimpleGraph V}
    {a b : V} (q : H.Walk a b) {g : Sym2 V} (hg : g ∉ q.edges) :
    (H.deleteEdges {g}).Reachable a b := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons x y z hxy q' ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hg
    have hxy' : (H.deleteEdges {g}).Adj x y := by
      simp only [deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hxy, Ne.symm hg.1⟩
    exact (Adj.reachable hxy').trans (ih hg.2)

omit [Fintype V] in
private theorem walk_split_at_dart {H : SimpleGraph V} {u v : V} (p : H.Walk u v)
    (i : Fin p.length) :
    ∃ (x y : V) (p₁ : H.Walk u x) (hadj : H.Adj x y) (p₂ : H.Walk y v),
      p = p₁.append (Walk.cons hadj p₂) ∧
      p₁.length = i.1 ∧
      p.darts[i.1]'(by rw [Walk.length_darts]; exact i.2) = ⟨(x, y), hadj⟩ := by
  induction p with
  | nil => exact Fin.elim0 i
  | @cons u' w' v' huw' q ih =>
    rcases i with ⟨_ | k, hk⟩
    · exact ⟨u', w', Walk.nil, huw', q, rfl, rfl, rfl⟩
    · simp only [Walk.length_cons, Nat.succ_lt_succ_iff] at hk
      obtain ⟨x, y, q₁, hadj, q₂, hq, hlen, hdart⟩ := ih ⟨k, hk⟩
      refine ⟨x, y, Walk.cons huw' q₁, hadj, q₂, ?_, by simp [hlen], hdart⟩
      rw [hq]
      rfl

private theorem orientedCutMass_swap
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    (T : SpanningTree G) {a b : V} (hab : s(a, b) ∈ T.1) :
    orientedCutMass G μ ν T b a = - orientedCutMass G μ ν T a b := by
  classical
  have hT_tree : (treeGraph G T).IsTree := T.2.2
  have hbr : (treeGraph G T).IsBridge s(a, b) :=
    isAcyclic_iff_forall_adj_isBridge.mp hT_tree.isAcyclic ((treeGraph_adj_iff G).mpr hab)
  have hcompl : ((treeGraph G T).edgeSide a b)ᶜ = (treeGraph G T).edgeSide b a :=
    hbr.compl_edgeSide hT_tree.connected.preconnected
  have htot : ∑ z : V, (μ z - ν z) = 0 := by
    rw [Finset.sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one, sub_self]
  have hsplit := Finset.sum_add_sum_compl ((treeGraph G T).edgeSide a b) (fun z ↦ μ z - ν z)
  rw [hcompl, htot] at hsplit
  dsimp only [orientedCutMass]
  convert eq_neg_of_add_eq_zero_right hsplit using 1

private theorem abs_orientedCutMass_out_eq
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    (T : SpanningTree G) {a b : V} (hab : s(a, b) ∈ T.1) :
    |orientedCutMass G μ ν T (s(a, b)).out.1 (s(a, b)).out.2| =
      |orientedCutMass G μ ν T a b| := by
  have hout : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq s(a, b)
  rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, orientedCutMass_swap G hμ hν T hab, abs_neg]

private theorem isTree_edgeSide_subset_of_mem_compl
    {H : SimpleGraph V} (hH : H.IsTree) {a b c d : V}
    (hcd : H.Adj c d)
    (hc : c ∈ H.edgeSide a b) (ha_dc : a ∈ H.edgeSide d c) :
    H.edgeSide c d ⊆ H.edgeSide a b := by
  classical
  have hbr_cd : H.IsBridge s(c, d) := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hcd
  have ha_not_cd : a ∉ H.edgeSide c d :=
    Finset.disjoint_right.mp hbr_cd.disjoint_edgeSide ha_dc
  have hwalk : ∀ {u w : V}, (H.deleteEdges {s(c, d)}).Reachable u w →
      (u ∈ H.edgeSide c d ∧ u ∈ H.edgeSide a b) →
      (w ∈ H.edgeSide c d ∧ w ∈ H.edgeSide a b) := by
    intro u w hr hu
    obtain ⟨q⟩ := hr
    induction q with
    | nil => exact hu
    | @cons x y z hxy _ ih =>
      have hxy' : H.Adj x y ∧ s(x, y) ≠ s(c, d) := by
        simpa [deleteEdges_adj] using hxy
      have hy_cd : y ∈ H.edgeSide c d := by
        have hx_cd : (H.deleteEdges {s(c, d)}).Reachable c x := SimpleGraph.mem_edgeSide.mp hu.1
        exact SimpleGraph.mem_edgeSide.mpr (hx_cd.trans (Adj.reachable hxy))
      have hx_ne_a : x ≠ a := fun hxa ↦ ha_not_cd (hxa ▸ hu.1)
      have hy_ne_a : y ≠ a := fun hya ↦ ha_not_cd (hya ▸ hy_cd)
      have hne_ab : s(x, y) ≠ s(a, b) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hx_ne_a h1
        · exact hy_ne_a h2
      have hy_ab : y ∈ H.edgeSide a b := by
        have hx_ab : (H.deleteEdges {s(a, b)}).Reachable a x := SimpleGraph.mem_edgeSide.mp hu.2
        have hstep : (H.deleteEdges {s(a, b)}).Adj x y := by
          simp only [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hxy'.1, hne_ab⟩
        exact SimpleGraph.mem_edgeSide.mpr (hx_ab.trans (Adj.reachable hstep))
      exact ih ⟨hy_cd, hy_ab⟩
  intro z hz
  exact (hwalk (SimpleGraph.mem_edgeSide.mp hz) ⟨H.self_mem_edgeSide c d, hc⟩).2

omit [Fintype V] in
/-- Replacing any path edge `s((p.darts[i]).fst, (p.darts[i]).snd)` on the fundamental `T`-path
`p : (treeGraph G T).Walk u v` (`hp : p.IsPath`) of a non-tree edge `s(u, v) ∈ G.edgeSet \ T.1`
produces a spanning tree `T' : SpanningTree G` with
`T'.1 = insert s(u, v) (T.1 \ {s((p.darts[i]).fst, (p.darts[i]).snd)})`. -/
theorem exists_spanningTree_sdiff_insert_of_mem_path [Finite V] [DecidableEq V]
    (T : SpanningTree G) {u v : V} (hf : G.Adj u v) (hfT : s(u, v) ∉ T.1)
    (p : (treeGraph G T).Walk u v) (hp : p.IsPath) (i : Fin p.length) :
    ∃ T' : SpanningTree G,
      T'.1 = insert s(u, v) (T.1 \ {s((p.darts[i]).fst, (p.darts[i]).snd)}) := by
  let f : Sym2 V := s((p.darts[i]).fst, (p.darts[i]).snd)
  have hmem_edges : f ∈ p.edges := by
    change (p.darts[i]).edge ∈ p.darts.map Dart.edge
    exact List.mem_map_of_mem (List.getElem_mem _)
  have hsp : G.IsSpanningTree (((T.1 \ {f}) ∪ {s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) :=
    T.2.sdiff_singleton_union_singleton_of_mem_edges hf hfT
      (p := (p : (fromEdgeSet (T.1 : Set (Sym2 V))).Walk u v)) hp hmem_edges
  refine ⟨⟨(T.1 \ {f}) ∪ {s(u, v)}, hsp⟩, ?_⟩
  ext g
  dsimp only [f]
  simp

/-- **Fundamental-cycle exchange cost formula**:
let `T` be a spanning tree, let `f = s(u, v) ∈ G.edgeSet \ T.1` (`hf : G.Adj u v`,
`hfT : s(u, v) ∉ T.1`) be a non-tree edge, and let `p : (treeGraph G T).Walk u v` (`hp : p.IsPath`)
be the unique path in `T` joining `u` and `v`, with darts `d j := p.darts[j]` (`j : Fin p.length`),
cut masses `s 0 = 0` and `s j.succ = orientedCutMass G μ ν T (d j).fst (d j).snd`. For any
`i : Fin p.length`, replacing `s((d i).fst, (d i).snd)` by `s(u, v)` yields a spanning tree `T'`
with `T'.1 = insert s(u, v) (T.1 \ {s((d i).fst, (d i).snd)})` and transport cost
`W_{T'}(μ, ν) = W_T(μ, ν) - ∑_{j : Fin p.length} |s j.succ| +
∑_{j : Fin (p.length + 1)} |s j - s i.succ|`. -/
theorem treeTransportDist_sdiff_insert_eq_cycle_exchange [DecidableEq V]
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    (T : SpanningTree G) {u v : V} (hf : G.Adj u v) (hfT : s(u, v) ∉ T.1)
    (p : (treeGraph G T).Walk u v) (hp : p.IsPath)
    (i : Fin p.length)
    (T' : SpanningTree G)
    (hT'_eq : T'.1 =
      insert s(u, v) (T.1 \ {s((p.darts[i]).fst, (p.darts[i]).snd)})) :
    let s : Fin (p.length + 1) → ℝ :=
      Fin.cases 0 fun j : Fin p.length ↦
        orientedCutMass G μ ν T (p.darts[j]).fst (p.darts[j]).snd
    treeTransportDist G μ ν T' =
      treeTransportDist G μ ν T -
        (∑ j : Fin p.length, |s j.succ|) +
        (∑ j : Fin (p.length + 1), |s j - s i.succ|) := by
  classical
  have _ := hf
  intro s
  let H := treeGraph G T
  let H' := treeGraph G T'
  have hH_tree : H.IsTree := T.2.2
  have hH'_tree : H'.IsTree := T'.2.2
  let k : ℕ := p.length
  let d : Fin k → H.Dart := fun j ↦ p.darts[j]'(by rw [Walk.length_darts]; exact j.2)
  let e : Fin k → Sym2 V := fun j ↦ s((d j).fst, (d j).snd)
  have he_mem : ∀ j : Fin k, e j ∈ T.1 := fun j ↦ (treeGraph_adj_iff G).mp (d j).adj
  have he_inj : Function.Injective e := by
    intro a b hab
    have hnodup : (p.darts.map Dart.edge).Nodup := hp.edges_nodup
    have hlen : (p.darts.map Dart.edge).length = k := by simp [k]
    let ia : Fin (p.darts.map Dart.edge).length := ⟨a.1, hlen.symm ▸ a.2⟩
    let ib : Fin (p.darts.map Dart.edge).length := ⟨b.1, hlen.symm ▸ b.2⟩
    have hget_eq : (p.darts.map Dart.edge)[ia.1]'ia.2 = (p.darts.map Dart.edge)[ib.1]'ib.2 := by
      simp only [List.getElem_map]
      exact hab
    have hidx : ia = ib := (List.nodup_iff_injective_getElem.mp hnodup) hget_eq
    exact Fin.ext (congrArg (Fin.val : Fin (p.darts.map Dart.edge).length → ℕ) hidx)
  have hf_mem_T' : s(u, v) ∈ T'.1 := by rw [hT'_eq]; exact Finset.mem_insert_self _ _
  have hf_adj_H' : H'.Adj u v := (treeGraph_adj_iff G).mpr hf_mem_T'
  have he_mem_T'_of_ne : ∀ j : Fin k, j ≠ i → e j ∈ T'.1 := fun j hji ↦ by
    rw [hT'_eq]
    exact Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨he_mem j, fun h ↦ hji (he_inj (Finset.mem_singleton.mp h))⟩)
  have hH'_adj_iff : ∀ x y : V, H'.Adj x y ↔
      s(x, y) = s(u, v) ∨ (H.Adj x y ∧ s(x, y) ≠ e i) := by
    intro x y
    rw [treeGraph_adj_iff G, treeGraph_adj_iff G, hT'_eq, Finset.mem_insert,
      Finset.mem_sdiff, Finset.mem_singleton]
  have hp_nodup : p.edges.Nodup := hp.edges_nodup
  -- Split `p` at index `i`: `p = p₁.append (Walk.cons hadjᵢ p₂)`.
  obtain ⟨xi, yi, p₁, hadjᵢ, p₂, hp_splitᵢ, hp₁_lenᵢ, hdartᵢ⟩ := walk_split_at_dart p i
  have hxi_eq : (d i).fst = xi := congrArg (fun x : H.Dart ↦ x.fst) hdartᵢ
  have hyi_eq : (d i).snd = yi := congrArg (fun x : H.Dart ↦ x.snd) hdartᵢ
  have hei_eq : e i = s(xi, yi) := congrArg Dart.edge hdartᵢ
  have hp_edgesᵢ : p.edges = p₁.edges ++ s(xi, yi) :: p₂.edges := by
    rw [hp_splitᵢ, Walk.edges_append, Walk.edges_cons]
  have hp_nd : (p₁.edges ++ s(xi, yi) :: p₂.edges).Nodup := by rwa [← hp_edgesᵢ]
  have hei_not_p₁ : e i ∉ p₁.edges := by
    rw [hei_eq]
    exact fun hm ↦ (List.nodup_append.mp hp_nd).2.2 _ hm _ (List.mem_cons_self ..) rfl
  have hei_not_p₂ : e i ∉ p₂.edges := by
    rw [hei_eq]
    exact (List.nodup_cons.mp (List.nodup_append.mp hp_nd).2.1).1
  have hu_sideᵢ : u ∈ H.edgeSide (d i).fst (d i).snd := by
    rw [SimpleGraph.mem_edgeSide, hxi_eq, hyi_eq]
    have hnot : s(xi, yi) ∉ p₁.edges := by rwa [← hei_eq]
    exact (reachable_deleteEdges_singleton_of_notMem_edges p₁ hnot).symm
  have hv_sideᵢ : v ∈ H.edgeSide (d i).snd (d i).fst := by
    rw [SimpleGraph.mem_edgeSide, hxi_eq, hyi_eq]
    have hnot : s(yi, xi) ∉ p₂.edges := by rw [Sym2.eq_swap, ← hei_eq]; exact hei_not_p₂
    exact reachable_deleteEdges_singleton_of_notMem_edges p₂ hnot
  -- 1. Cut mass across the inserted edge `s(u, v)` in `T'`.
  have hcut_f : |orientedCutMass G μ ν T' (s(u, v)).out.1 (s(u, v)).out.2| = |s 0 - s i.succ| := by
    rw [abs_orientedCutMass_out_eq G hμ hν T' hf_mem_T']
    have hside_f : H'.edgeSide u v = H.edgeSide (d i).fst (d i).snd := by
      have hbrᵢ : H.IsBridge (e i) :=
        isAcyclic_iff_forall_adj_isBridge.mp hH_tree.isAcyclic (d i).adj
      have hv_not : v ∉ H.edgeSide (d i).fst (d i).snd :=
        Finset.disjoint_right.mp hbrᵢ.disjoint_edgeSide hv_sideᵢ
      refine isTree_edgeSide_eq_of_forall_adj hH'_tree hf_adj_H'
        (H.edgeSide (d i).fst (d i).snd) hu_sideᵢ hv_not fun x y hxy hne ↦ ?_
      rcases (hH'_adj_iff x y).mp hxy with heq_uv | ⟨hxy_H, hne_ei⟩
      · exact False.elim (hne heq_uv)
      · simp only [SimpleGraph.mem_edgeSide]
        have hstep_del : (H.deleteEdges {e i}).Adj x y := by
          simp only [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hxy_H, hne_ei⟩
        exact ⟨fun hr ↦ hr.trans (Adj.reachable hstep_del),
          fun hr ↦ hr.trans (Adj.reachable hstep_del).symm⟩
    have hmass_f : orientedCutMass G μ ν T' u v = s i.succ := by
      dsimp only [orientedCutMass, s, Fin.cases_succ, d]
      rw [hside_f]
    rw [hmass_f]
    simp [s]
  -- 2. Cut mass across edges `g ∈ T.1 \ p.edges` not on the fundamental path.
  have hcut_off : ∀ g ∈ T.1, (∀ j : Fin k, g ≠ e j) →
      |orientedCutMass G μ ν T' g.out.1 g.out.2| = |orientedCutMass G μ ν T g.out.1 g.out.2| := by
    intro g hgT hnot_e
    have hg_not_p : g ∉ p.edges := by
      intro hgp
      change g ∈ p.darts.map Dart.edge at hgp
      obtain ⟨dart, hdart_mem, rfl⟩ := List.mem_map.mp hgp
      obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hdart_mem
      have hidx_k : idx < k := by simpa [k] using hidx_lt
      exact hnot_e ⟨idx, hidx_k⟩ rfl
    have hg_ne_ei : g ≠ e i := hnot_e i
    have hgT' : g ∈ T'.1 := by
      rw [hT'_eq]
      exact Finset.mem_insert_of_mem
        (Finset.mem_sdiff.mpr ⟨hgT, Finset.notMem_singleton.mpr hg_ne_ei⟩)
    let a := g.out.1
    let b := g.out.2
    have hg_ab : s(a, b) = g := Quot.out_eq g
    have hab_T : s(a, b) ∈ T.1 := hg_ab.symm ▸ hgT
    have hab_T' : s(a, b) ∈ T'.1 := hg_ab.symm ▸ hgT'
    rw [← hg_ab, abs_orientedCutMass_out_eq G hμ hν T' hab_T',
      abs_orientedCutMass_out_eq G hμ hν T hab_T]
    have hab_H : H.Adj a b := (treeGraph_adj_iff G).mpr hab_T
    have hab_H' : H'.Adj a b := (treeGraph_adj_iff G).mpr hab_T'
    have hnot_cross : ¬ s(u, v).Crosses (H.edgeSide a b) := by
      rw [← hH_tree.mem_edges_iff_crosses_edgeSide hab_H hp, hg_ab]
      exact hg_not_p
    have huv_same : u ∈ H.edgeSide a b ↔ v ∈ H.edgeSide a b := by
      rw [Sym2.crosses_mk_iff] at hnot_cross
      by_cases hu : u ∈ H.edgeSide a b <;> by_cases hv : v ∈ H.edgeSide a b <;> simp_all
    have hbr_ab : H.IsBridge s(a, b) :=
      isAcyclic_iff_forall_adj_isBridge.mp hH_tree.isAcyclic hab_H
    have hside_eq : H'.edgeSide a b = H.edgeSide a b := by
      refine isTree_edgeSide_eq_of_forall_adj hH'_tree hab_H'
        (H.edgeSide a b) (H.self_mem_edgeSide a b) hbr_ab.notMem_edgeSide fun x y hxy hne ↦ ?_
      rcases (hH'_adj_iff x y).mp hxy with heq_uv | ⟨hxy_H, _⟩
      · rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_same
        · exact huv_same.symm
      · simp only [SimpleGraph.mem_edgeSide]
        have hstep_del : (H.deleteEdges {s(a, b)}).Adj x y := by
          simp only [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hxy_H, hne⟩
        exact ⟨fun hr ↦ hr.trans (Adj.reachable hstep_del),
          fun hr ↦ hr.trans (Adj.reachable hstep_del).symm⟩
    have hmass_eq : orientedCutMass G μ ν T' a b = orientedCutMass G μ ν T a b := by
      dsimp only [orientedCutMass]
      rw [hside_eq]
    rw [hmass_eq]
  -- 3. Cut mass across fundamental-path edges `e j` for `j ≠ i`.
  have hcut_cycle : ∀ j : Fin k, j ≠ i →
      |orientedCutMass G μ ν T' (e j).out.1 (e j).out.2| = |s j.succ - s i.succ| := by
    intro j hji
    have hej_T' : e j ∈ T'.1 := he_mem_T'_of_ne j hji
    rw [abs_orientedCutMass_out_eq G hμ hν T' hej_T']
    let aj := (d j).fst
    let bj := (d j).snd
    have haj_bj_H : H.Adj aj bj := (d j).adj
    have haj_bj_H' : H'.Adj aj bj := (treeGraph_adj_iff G).mpr hej_T'
    have hne_ji : e j ≠ e i := fun heq ↦ hji (he_inj heq)
    have hbr_j : H.IsBridge (e j) :=
      isAcyclic_iff_forall_adj_isBridge.mp hH_tree.isAcyclic haj_bj_H
    have hbr_i : H.IsBridge (e i) :=
      isAcyclic_iff_forall_adj_isBridge.mp hH_tree.isAcyclic (d i).adj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
    · -- Subcase `j < i`: split `p₁` at `j`.
      obtain ⟨xj, yj, q₁, hadjⱼ, q₂, hp₁_split, _, hdartⱼ⟩ :=
        walk_split_at_dart p₁ ⟨j.1, by omega⟩
      have hdartⱼ_p : p.darts[j.1]'(by rw [Walk.length_darts]; exact j.2) = ⟨(xj, yj), hadjⱼ⟩ := by
        have hlen_lt : j.1 < p₁.darts.length := by rw [Walk.length_darts]; omega
        have hget :
            p.darts[j.1]'(by rw [Walk.length_darts]; exact j.2) = p₁.darts[j.1]'hlen_lt := by
          simp only [hp_splitᵢ, Walk.darts_append, List.getElem_append_left hlen_lt]
        exact hget.trans hdartⱼ
      have haj_eq : aj = xj := congrArg (fun x : H.Dart ↦ x.fst) hdartⱼ_p
      have hbj_eq : bj = yj := congrArg (fun x : H.Dart ↦ x.snd) hdartⱼ_p
      have hej_eq : e j = s(xj, yj) := congrArg Dart.edge hdartⱼ_p
      have hp₁_edges : p₁.edges = q₁.edges ++ s(xj, yj) :: q₂.edges := by
        rw [hp₁_split, Walk.edges_append, Walk.edges_cons]
      have hp₁_nd : (q₁.edges ++ s(xj, yj) :: q₂.edges).Nodup := by
        rw [← hp₁_edges]
        exact (List.nodup_append.mp hp_nd).1
      have hej_not_q₁ : e j ∉ q₁.edges := by
        rw [hej_eq]
        exact fun hm ↦ (List.nodup_append.mp hp₁_nd).2.2 _ hm _ (List.mem_cons_self ..) rfl
      have hej_not_q₂ : e j ∉ q₂.edges := by
        rw [hej_eq]
        exact (List.nodup_cons.mp (List.nodup_append.mp hp₁_nd).2.1).1
      have hej_not_p₂ : e j ∉ p₂.edges := by
        have hmem_p₁ : e j ∈ p₁.edges := by rw [hp₁_edges, hej_eq]; simp
        exact fun hm ↦ (List.nodup_append.mp hp_nd).2.2 _ hmem_p₁ _
          (List.mem_cons_of_mem _ hm) rfl
      have hei_not_q₂ : e i ∉ q₂.edges := fun hm ↦
        hei_not_p₁ (by rw [hp₁_edges]; simp [hm])
      have hu_side_j : u ∈ H.edgeSide aj bj := by
        rw [SimpleGraph.mem_edgeSide, haj_eq, hbj_eq]
        have hnot : s(xj, yj) ∉ q₁.edges := by rwa [← hej_eq]
        exact (reachable_deleteEdges_singleton_of_notMem_edges q₁ hnot).symm
      have hxi_side_bj : (d i).fst ∈ H.edgeSide bj aj := by
        rw [SimpleGraph.mem_edgeSide, hxi_eq, haj_eq, hbj_eq]
        have hnot : s(yj, xj) ∉ q₂.edges := by rw [Sym2.eq_swap, ← hej_eq]; exact hej_not_q₂
        exact reachable_deleteEdges_singleton_of_notMem_edges q₂ hnot
      have hyi_side_bj : (d i).snd ∈ H.edgeSide bj aj := by
        have hstep : (H.deleteEdges {s(bj, aj)}).Adj (d i).fst (d i).snd := by
          simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_swap]
          exact ⟨(d i).adj, hne_ji.symm⟩
        exact SimpleGraph.mem_edgeSide.mpr
          ((SimpleGraph.mem_edgeSide.mp hxi_side_bj).trans (Adj.reachable hstep))
      have hv_side_bj : v ∈ H.edgeSide bj aj := by
        have hyi_v : (H.deleteEdges {s(bj, aj)}).Reachable (d i).snd v := by
          rw [hyi_eq]
          have hnot : s(bj, aj) ∉ p₂.edges := by
            rw [Sym2.eq_swap]; exact hej_not_p₂
          exact reachable_deleteEdges_singleton_of_notMem_edges p₂ hnot
        exact SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp hyi_side_bj).trans hyi_v)
      have hbj_side_xi : bj ∈ H.edgeSide (d i).fst (d i).snd := by
        rw [SimpleGraph.mem_edgeSide, hbj_eq, hxi_eq, hyi_eq]
        have hnot : s(xi, yi) ∉ q₂.edges := by rwa [← hei_eq]
        exact (reachable_deleteEdges_singleton_of_notMem_edges q₂ hnot).symm
      let S := H.edgeSide aj bj ∪ H.edgeSide (d i).snd (d i).fst
      have hbj_not_S : bj ∉ S := by
        simp only [S, Finset.mem_union, not_or]
        exact ⟨hbr_j.notMem_edgeSide, Finset.disjoint_left.mp hbr_i.disjoint_edgeSide hbj_side_xi⟩
      have hv_in_S : v ∈ S := Finset.mem_union_right _ hv_sideᵢ
      have hside_eq : H'.edgeSide aj bj = S := by
        refine isTree_edgeSide_eq_of_forall_adj hH'_tree haj_bj_H' S
          (Finset.mem_union_left _ (H.self_mem_edgeSide aj bj)) hbj_not_S fun x y hxy hne ↦ ?_
        rcases (hH'_adj_iff x y).mp hxy with heq_uv | ⟨hxy_H, hne_ei⟩
        · have huS : u ∈ S := Finset.mem_union_left _ hu_side_j
          rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact iff_of_true huS hv_in_S
          · exact iff_of_true hv_in_S huS
        · have h1 : x ∈ H.edgeSide aj bj ↔ y ∈ H.edgeSide aj bj := by
            simp only [SimpleGraph.mem_edgeSide]
            have hstep : (H.deleteEdges {s(aj, bj)}).Adj x y := by
              simp only [deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨hxy_H, hne⟩
            exact ⟨fun hr ↦ hr.trans (Adj.reachable hstep),
              fun hr ↦ hr.trans (Adj.reachable hstep).symm⟩
          have h2 : x ∈ H.edgeSide (d i).snd (d i).fst ↔ y ∈ H.edgeSide (d i).snd (d i).fst := by
            simp only [SimpleGraph.mem_edgeSide]
            have hstep : (H.deleteEdges {s((d i).snd, (d i).fst)}).Adj x y := by
              simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_swap]
              exact ⟨hxy_H, hne_ei⟩
            exact ⟨fun hr ↦ hr.trans (Adj.reachable hstep),
              fun hr ↦ hr.trans (Adj.reachable hstep).symm⟩
          simp only [S, Finset.mem_union, h1, h2]
      have hsub_bj : H.edgeSide (d i).snd (d i).fst ⊆ H.edgeSide bj aj :=
        isTree_edgeSide_subset_of_mem_compl hH_tree (d i).adj.symm
          hyi_side_bj hbj_side_xi
      have hdisj : Disjoint (H.edgeSide aj bj) (H.edgeSide (d i).snd (d i).fst) :=
        hbr_j.disjoint_edgeSide.mono_right hsub_bj
      have hmass_eq : orientedCutMass G μ ν T' aj bj = s j.succ - s i.succ := by
        dsimp only [orientedCutMass, s, Fin.cases_succ, d]
        rw [hside_eq, Finset.sum_union hdisj]
        have hsw := orientedCutMass_swap G hμ hν T (he_mem i)
        dsimp only [orientedCutMass] at hsw
        linarith
      rw [hmass_eq]
    · -- Subcase `i < j`: split `p₂` at `j - (i + 1)`.
      have hp₂_len : p₂.length = k - (i.1 + 1) := by
        have hlen_p : p.length = p₁.length + (p₂.length + 1) := by
          simp [hp_splitᵢ, Walk.length_append, Walk.length_cons]
        dsimp [k]
        omega
      have hp₁_dart_len : p₁.darts.length = i.1 := by rw [Walk.length_darts]; exact hp₁_lenᵢ
      have hp₂_dart_len : p₂.darts.length = k - (i.1 + 1) := by
        rw [Walk.length_darts]; exact hp₂_len
      obtain ⟨xj, yj, r₁, hadjⱼ, r₂, hp₂_split, _, hdartⱼ⟩ :=
        walk_split_at_dart p₂ ⟨j.1 - (i.1 + 1), by omega⟩
      have hdartⱼ_p : p.darts[j.1]'(by rw [Walk.length_darts]; exact j.2) = ⟨(xj, yj), hadjⱼ⟩ := by
        have hidx_ge : p₁.darts.length + 1 ≤ j.1 := by omega
        have hidx_r : j.1 - (p₁.darts.length + 1) < p₂.darts.length := by omega
        have hget : p.darts[j.1]'(by rw [Walk.length_darts]; exact j.2) =
            p₂.darts[j.1 - (p₁.darts.length + 1)]'hidx_r := by
          simp only [hp_splitᵢ, Walk.darts_append, Walk.darts_cons]
          rw [List.getElem_append_right (by omega)]
          have hsub_pos : j.1 - p₁.darts.length = (j.1 - (p₁.darts.length + 1)) + 1 := by omega
          simp only [hsub_pos, List.getElem_cons_succ]
        have hidx_eq : j.1 - (p₁.darts.length + 1) = j.1 - (i.1 + 1) := by omega
        calc p.darts[j.1]'(by rw [Walk.length_darts]; exact j.2)
            = p₂.darts[j.1 - (p₁.darts.length + 1)]'hidx_r := hget
          _ = p₂.darts[j.1 - (i.1 + 1)]'(by omega) := by congr 1
          _ = ⟨(xj, yj), hadjⱼ⟩ := hdartⱼ
      have haj_eq : aj = xj := congrArg (fun x : H.Dart ↦ x.fst) hdartⱼ_p
      have hbj_eq : bj = yj := congrArg (fun x : H.Dart ↦ x.snd) hdartⱼ_p
      have hej_eq : e j = s(xj, yj) := congrArg Dart.edge hdartⱼ_p
      have hp₂_edges : p₂.edges = r₁.edges ++ s(xj, yj) :: r₂.edges := by
        rw [hp₂_split, Walk.edges_append, Walk.edges_cons]
      have hp₂_nd : (r₁.edges ++ s(xj, yj) :: r₂.edges).Nodup := by
        rw [← hp₂_edges]
        exact (List.nodup_cons.mp (List.nodup_append.mp hp_nd).2.1).2
      have hej_not_r₁ : e j ∉ r₁.edges := by
        rw [hej_eq]
        exact fun hm ↦ (List.nodup_append.mp hp₂_nd).2.2 _ hm _ (List.mem_cons_self ..) rfl
      have hej_not_r₂ : e j ∉ r₂.edges := by
        rw [hej_eq]
        exact (List.nodup_cons.mp (List.nodup_append.mp hp₂_nd).2.1).1
      have hei_not_r₁ : e i ∉ r₁.edges := fun hm ↦
        hei_not_p₂ (by rw [hp₂_edges]; simp [hm])
      have hyi_side_aj : (d i).snd ∈ H.edgeSide aj bj := by
        rw [SimpleGraph.mem_edgeSide, hyi_eq, haj_eq, hbj_eq]
        have hnot : s(xj, yj) ∉ r₁.edges := by rwa [← hej_eq]
        exact (reachable_deleteEdges_singleton_of_notMem_edges r₁ hnot).symm
      have hxi_side_aj : (d i).fst ∈ H.edgeSide aj bj := by
        have hstep : (H.deleteEdges {s(aj, bj)}).Adj (d i).fst (d i).snd := by
          simp only [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨(d i).adj, hne_ji.symm⟩
        exact SimpleGraph.mem_edgeSide.mpr
          ((SimpleGraph.mem_edgeSide.mp hyi_side_aj).trans (Adj.reachable hstep).symm)
      have hv_side_bj : v ∈ H.edgeSide bj aj := by
        rw [SimpleGraph.mem_edgeSide, haj_eq, hbj_eq]
        have hnot : s(yj, xj) ∉ r₂.edges := by rw [Sym2.eq_swap, ← hej_eq]; exact hej_not_r₂
        exact reachable_deleteEdges_singleton_of_notMem_edges r₂ hnot
      have haj_side_yi : aj ∈ H.edgeSide (d i).snd (d i).fst := by
        rw [SimpleGraph.mem_edgeSide, haj_eq, hxi_eq, hyi_eq]
        have hnot : s(yi, xi) ∉ r₁.edges := by rw [Sym2.eq_swap, ← hei_eq]; exact hei_not_r₁
        exact reachable_deleteEdges_singleton_of_notMem_edges r₁ hnot
      have haj_not_xi : aj ∉ H.edgeSide (d i).fst (d i).snd :=
        Finset.disjoint_right.mp hbr_i.disjoint_edgeSide haj_side_yi
      let S := H.edgeSide aj bj \ H.edgeSide (d i).fst (d i).snd
      have hu_not_S : u ∉ S := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hu_sideᵢ
      have hv_not_S : v ∉ S := by
        intro hm
        have hv_aj : v ∈ H.edgeSide aj bj := (Finset.mem_sdiff.mp hm).1
        exact Finset.disjoint_left.mp hbr_j.disjoint_edgeSide hv_aj hv_side_bj
      have hside_eq : H'.edgeSide aj bj = S := by
        refine isTree_edgeSide_eq_of_forall_adj hH'_tree haj_bj_H' S
          (Finset.mem_sdiff.mpr ⟨H.self_mem_edgeSide aj bj, haj_not_xi⟩)
          (fun hm ↦ hbr_j.notMem_edgeSide (Finset.mem_sdiff.mp hm).1) fun x y hxy hne ↦ ?_
        rcases (hH'_adj_iff x y).mp hxy with heq_uv | ⟨hxy_H, hne_ei⟩
        · rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact iff_of_false hu_not_S hv_not_S
          · exact iff_of_false hv_not_S hu_not_S
        · have h1 : x ∈ H.edgeSide aj bj ↔ y ∈ H.edgeSide aj bj := by
            simp only [SimpleGraph.mem_edgeSide]
            have hstep : (H.deleteEdges {s(aj, bj)}).Adj x y := by
              simp only [deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨hxy_H, hne⟩
            exact ⟨fun hr ↦ hr.trans (Adj.reachable hstep),
              fun hr ↦ hr.trans (Adj.reachable hstep).symm⟩
          have h2 : x ∈ H.edgeSide (d i).fst (d i).snd ↔ y ∈ H.edgeSide (d i).fst (d i).snd := by
            simp only [SimpleGraph.mem_edgeSide]
            have hstep : (H.deleteEdges {s((d i).fst, (d i).snd)}).Adj x y := by
              simp only [deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨hxy_H, hne_ei⟩
            exact ⟨fun hr ↦ hr.trans (Adj.reachable hstep),
              fun hr ↦ hr.trans (Adj.reachable hstep).symm⟩
          simp only [S, Finset.mem_sdiff, h1, h2]
      have hsub_aj : H.edgeSide (d i).fst (d i).snd ⊆ H.edgeSide aj bj :=
        isTree_edgeSide_subset_of_mem_compl hH_tree (d i).adj
          hxi_side_aj haj_side_yi
      have hmass_eq : orientedCutMass G μ ν T' aj bj = s j.succ - s i.succ := by
        dsimp only [orientedCutMass, s, Fin.cases_succ, d]
        rw [hside_eq, Finset.sum_sdiff_eq_sub hsub_aj]
      rw [hmass_eq]
  -- Combine all three cut-mass transformations into the cycle-exchange identity.
  have hW_T : treeTransportDist G μ ν T =
      ∑ g ∈ T.1, |orientedCutMass G μ ν T g.out.1 g.out.2| :=
    treeTransportDist_eq_sum_abs_orientedCutMass G hμ hν T
  have hW_T' : treeTransportDist G μ ν T' =
      ∑ g ∈ T'.1, |orientedCutMass G μ ν T' g.out.1 g.out.2| :=
    treeTransportDist_eq_sum_abs_orientedCutMass G hμ hν T'
  have hf_not_sdiff : s(u, v) ∉ T.1 \ {e i} := fun hm ↦ hfT (Finset.mem_sdiff.mp hm).1
  let C : Finset (Sym2 V) := Finset.univ.image e
  have hC_sub : C ⊆ T.1 := fun g hg ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    exact he_mem j
  have hT_split : ∑ g ∈ T.1, |orientedCutMass G μ ν T g.out.1 g.out.2| =
      (∑ g ∈ C, |orientedCutMass G μ ν T g.out.1 g.out.2|) +
        (∑ g ∈ T.1 \ C, |orientedCutMass G μ ν T g.out.1 g.out.2|) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hC_sub]
  have hC_sum_T : ∑ g ∈ C, |orientedCutMass G μ ν T g.out.1 g.out.2| = ∑ j : Fin k, |s j.succ| := by
    rw [Finset.sum_image (fun a _ b _ h ↦ he_inj h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact abs_orientedCutMass_out_eq G hμ hν T (he_mem j)
  have hC_sdiff_sub : C \ {e i} ⊆ T.1 \ {e i} := Finset.sdiff_subset_sdiff hC_sub Finset.Subset.rfl
  have hT'_split : ∑ g ∈ T'.1, |orientedCutMass G μ ν T' g.out.1 g.out.2| =
      |orientedCutMass G μ ν T' (s(u, v)).out.1 (s(u, v)).out.2| +
        (∑ g ∈ C \ {e i}, |orientedCutMass G μ ν T' g.out.1 g.out.2|) +
        (∑ g ∈ T.1 \ C, |orientedCutMass G μ ν T' g.out.1 g.out.2|) := by
    rw [hT'_eq, Finset.sum_insert hf_not_sdiff, add_assoc]
    congr 1
    have hsdiff_eq : (T.1 \ {e i}) \ (C \ {e i}) = T.1 \ C := by
      ext g
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hgT, hg_ne⟩, hnot⟩
        exact ⟨hgT, fun hgC ↦ hnot ⟨hgC, hg_ne⟩⟩
      · rintro ⟨hgT, hgC⟩
        refine ⟨⟨hgT, fun hge ↦ hgC (hge ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
          fun h ↦ hgC h.1⟩
    rw [← hsdiff_eq, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hC_sdiff_sub]
  have hC_sum_T' : ∑ g ∈ C \ {e i}, |orientedCutMass G μ ν T' g.out.1 g.out.2| =
      ∑ j : Fin k, |s j.succ - s i.succ| := by
    have himg : C \ {e i} = (Finset.univ.erase i).image e := by
      ext g
      simp only [C, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ⟨⟨j, rfl⟩, hne⟩
        exact ⟨j, ⟨fun hji ↦ hne (congrArg e hji), trivial⟩, rfl⟩
      · rintro ⟨j, ⟨hji, _⟩, rfl⟩
        exact ⟨⟨j, rfl⟩, fun heq ↦ hji (he_inj heq)⟩
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ he_inj h),
      ← Finset.add_sum_erase Finset.univ
        (fun j : Fin k ↦ |s j.succ - s i.succ|) (Finset.mem_univ i),
      sub_self, abs_zero, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ hcut_cycle j (Finset.mem_erase.mp hj).1
  have hoff_sum : ∑ g ∈ T.1 \ C, |orientedCutMass G μ ν T' g.out.1 g.out.2| =
      ∑ g ∈ T.1 \ C, |orientedCutMass G μ ν T g.out.1 g.out.2| := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    obtain ⟨hgT, hgC⟩ := Finset.mem_sdiff.mp hg
    exact hcut_off g hgT fun j hge ↦ hgC (hge ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [hW_T', hT'_split, hcut_f, hC_sum_T', hoff_sum, hW_T, hT_split, hC_sum_T,
    Fin.sum_univ_succ]
  linarith

/-- **Median optimality for the cycle-exchange objective**: if `m` is a median of a finite
family `s : Fin N → ℝ` (`2 * (Finset.univ.filter (fun j ↦ s j ≤ m)).card ≥ N` and
`2 * (Finset.univ.filter (fun j ↦ m ≤ s j)).card ≥ N`), then `m` minimizes `∑ j : Fin N, |s j - x|`
over all `x : ℝ`. -/
theorem median_minimizes_sum_abs_sub {N : ℕ} (s : Fin N → ℝ) {m : ℝ}
    (hle_half : N ≤ 2 * (Finset.univ.filter fun j : Fin N ↦ s j ≤ m).card)
    (hge_half : N ≤ 2 * (Finset.univ.filter fun j : Fin N ↦ m ≤ s j).card)
    (x : ℝ) :
    ∑ j : Fin N, |s j - m| ≤ ∑ j : Fin N, |s j - x| := by
  classical
  rcases le_total m x with hmx | hxm
  · have hpoint : ∀ j : Fin N,
        |s j - m| - |s j - x| ≤
          (if s j ≤ m then (1 : ℝ) else -1) * (m - x) := by
      intro j
      by_cases hjm : s j ≤ m
      · simp only [hjm, ↓reduceIte, one_mul, abs_of_nonpos (sub_nonpos.mpr hjm), neg_sub]
        have h1 := neg_le_abs (s j - x)
        linarith
      · have hm_lt : m < s j := lt_of_not_ge hjm
        simp only [hjm, ↓reduceIte, neg_one_mul, abs_of_pos (sub_pos.mpr hm_lt)]
        have h1 := le_abs_self (s j - x)
        linarith
    have hsum_le : ∑ j : Fin N, (|s j - m| - |s j - x|) ≤
        (∑ j : Fin N, (if s j ≤ m then (1 : ℝ) else -1)) * (m - x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ hpoint j
    let L : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ s j ≤ m
    let R : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ ¬ s j ≤ m
    have hcoeff : ∑ j : Fin N, (if s j ≤ m then (1 : ℝ) else -1) =
        (L.card : ℝ) - (R.card : ℝ) := by
      have hsplit : ∀ j : Fin N,
          (if s j ≤ m then (1 : ℝ) else -1) =
            (if s j ≤ m then (1 : ℝ) else 0) - (if ¬ s j ≤ m then (1 : ℝ) else 0) := by
        intro j; by_cases h : s j ≤ m <;> simp [h]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
      rfl
    have hLR : L.card + R.card = N := by
      have hdisj : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : L ∪ R = Finset.univ := by
        ext j
        simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Classical.em (s j ≤ m)
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hdiff_nonneg : 0 ≤ (L.card : ℝ) - (R.card : ℝ) := by
      have hL2 : (N : ℝ) ≤ 2 * (L.card : ℝ) := by exact_mod_cast hle_half
      have hLR_R : (L.card : ℝ) + (R.card : ℝ) = (N : ℝ) := by exact_mod_cast hLR
      linarith
    have hprod_nonpos : ((L.card : ℝ) - (R.card : ℝ)) * (m - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdiff_nonneg (sub_nonpos.mpr hmx)
    rw [Finset.sum_sub_distrib] at hsum_le
    linarith [hcoeff ▸ hsum_le]
  · have hpoint : ∀ j : Fin N,
        |s j - m| - |s j - x| ≤
          (if s j < m then (1 : ℝ) else -1) * (m - x) := by
      intro j
      by_cases hjm : s j < m
      · simp only [hjm, ↓reduceIte, one_mul, abs_of_neg (sub_neg.mpr hjm), neg_sub]
        have h1 := neg_le_abs (s j - x)
        linarith
      · have hm_le : m ≤ s j := le_of_not_gt hjm
        simp only [hjm, ↓reduceIte, neg_one_mul, abs_of_nonneg (sub_nonneg.mpr hm_le)]
        have h1 := le_abs_self (s j - x)
        linarith
    have hsum_le : ∑ j : Fin N, (|s j - m| - |s j - x|) ≤
        (∑ j : Fin N, (if s j < m then (1 : ℝ) else -1)) * (m - x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ hpoint j
    let L' : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ s j < m
    let R' : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ ¬ s j < m
    have hcoeff : ∑ j : Fin N, (if s j < m then (1 : ℝ) else -1) =
        (L'.card : ℝ) - (R'.card : ℝ) := by
      have hsplit : ∀ j : Fin N,
          (if s j < m then (1 : ℝ) else -1) =
            (if s j < m then (1 : ℝ) else 0) - (if ¬ s j < m then (1 : ℝ) else 0) := by
        intro j; by_cases h : s j < m <;> simp [h]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
      rfl
    have hLR' : L'.card + R'.card = N := by
      have hdisj : Disjoint L' R' := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : L' ∪ R' = Finset.univ := by
        ext j
        simp only [L', R', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Classical.em (s j < m)
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hR'_eq : R' = Finset.univ.filter fun j : Fin N ↦ m ≤ s j := by
      ext j; simp [R']
    have hdiff_nonpos : (L'.card : ℝ) - (R'.card : ℝ) ≤ 0 := by
      have hR2 : (N : ℝ) ≤ 2 * (R'.card : ℝ) := by
        rw [hR'_eq]; exact_mod_cast hge_half
      have hLR_R : (L'.card : ℝ) + (R'.card : ℝ) = (N : ℝ) := by exact_mod_cast hLR'
      linarith
    have hprod_nonpos : ((L'.card : ℝ) - (R'.card : ℝ)) * (m - x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdiff_nonpos (sub_nonneg.mpr hxm)
    rw [Finset.sum_sub_distrib] at hsum_le
    linarith [hcoeff ▸ hsum_le]

end CycleExchangeAndMedian

end Papers.arxiv_2608_14839
