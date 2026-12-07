# Formalization of *The phylogenetic rank of a graph* (`arXiv:2609.19372v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *The phylogenetic rank of a graph*
(`arXiv:2609.19372v1`) by Franklin Ashworth, Oliver Clarke, Jeffrey Giansiracusa, Jackson Jones,
Julio Quijas-Aceves, and Yue Ren, proved entirely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero extra axioms.

## Scope

- **Formalized**: Every mathematical definition, lemma, proposition, theorem, corollary, algorithm
  specification, structural example, counterexample, and conjecture statement in Sections 2–7 of
  `arXiv:2609.19372v1`, including:
  - phylogenetic rank of finite connected graphs and finite pseudometric spaces, path maps, and
    the $n - 1$ upper bound (Section 2);
  - isometric subgraphs, cut-vertex / wedge-sum behavior (including the counterexample to the
    unconditional equality in Proposition 2.11 and amended bounds), graph substitution, and path
    joining (Section 2);
  - four-point condition / Buneman trees, cycles $C_n$, infinite families of rank $\lceil n/2
    \rceil$ ($\overline{C_n}$, $K_n \setminus M$, hypercubes $Q_k$, complements of disjoint unions
    of even cycles, Johnson graphs $J(2k, k)$), complete bipartite graphs $K_{n,m}$, and the full
    TFAE classification of phylogenetic rank $1$ graphs (Section 3);
  - the Type 1–4 linear-programming extension steps, Example 4.3, Algorithm 4.7 (`greedyAlgorithm`),
    and exactness for ranks $1$ and $2$ (Theorem 4.9, Section 4);
  - graph geodesics, locally antipodal pairs (laps), compatible sets of laps (claps), minimal clap
    covers and exact rank computation (Lemma 5.9, Algorithm 5.11), the tropical Grassmannian
    $\mathrm{TGr}(2, n)$ criterion (Proposition 5.13), and the pairwise lap compatibility
    classification via the relaxed 4-point condition and T-/V-shapes (Lemma 5.14, Theorem 5.15,
    Corollary 5.17, Section 5);
  - the two 8-vertex graphs of rank $5$ exceeding $\lceil n/2 \rceil$ (Example 6.1), the 7-vertex
    non-hereditary rank-2 example (Example 6.2), and the 7-vertex disproof of the
    Pachter–Sturmfels generalized 4-point conjecture (Conjecture 6.3, Example 6.4, Section 6);
  - the phylogenetic density $\rho_{\mathrm{tree}}(G)$ and the formal statement of the phylogenetic
    density conjecture (Conjecture 7.1, Section 7).
- **Not formalized**: The paper's large-scale empirical enumeration tables (Tables 1 and 2,
  counting phylogenetic ranks across all graphs on $n \le 7$ vertices) and software runtime
  benchmarks (Timings remarks) are computational survey data rather than mathematical theorems and
  are not re-enumerated in Lean.
- **Source discrepancies**: Five verified discrepancies in the compiled `arXiv:2609.19372v1` TeX
  source (each with a compiling Lean 4 counterexample) are documented in
  [Formalization Notes](#formalization-notes).

## Shared Library Modules (`PaperLib/`)

Two reusable, paper-independent library modules were added under `PaperLib/`:

- [`PaperLib/Analysis/MetricGraph/BunemanTree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/MetricGraph/BunemanTree.lean):
  Buneman's 4-point theorem (`MetricGraph.exists_isMetricTree_vertex_isometry`), constructing a
  finite metric tree realizing any finite metric space satisfying `Metric.SatisfiesFourPointCondition`
  (and finite pseudometric realization via quotienting).
- [`PaperLib/Algebra/Tropical/GrassmannianTwo.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Tropical/GrassmannianTwo.lean):
  the tropical Grassmannian $\mathrm{TGr}(2, n)$ (`MvPolynomial.tropicalGrassmannianTwo`) defined
  as the tropicalization of the Plücker ideal of $\mathrm{Gr}(2, n)$, together with its equivalence
  to the cone of tree metrics (`MvPolynomial.mem_tropicalGrassmannianTwo_iff_fourPoint`,
  `MvPolynomial.mem_tropicalGrassmannianTwo_iff_forall_pairwise_ne`, and
  `MvPolynomial.sym2OffDiagRestrict_mem_tropicalGrassmannianTwo_iff`).

## Module Guide (`Papers/arxiv_2609_19372/`)

All paper declarations live inside `namespace Papers.arxiv_2609_19372` and are re-exported by
[`Papers/arxiv_2609_19372.lean`](Papers/arxiv_2609_19372/).

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2609_19372/Defs.lean) | `FinMetricTree`, `MetricTreeEmbedding`, `TreeEmbedding`, `phylogeneticRank`, path maps, $n - 1$ bound, trees, $K_n$, prism graph, `IsIsometricMap`, isometric subgraph monotonicity |
| [`Monotonicity.lean`](Papers/arxiv_2609_19372/Monotonicity.lean) | Cut-vertex wedge-sum bounds, $W_4 \vee_0 W_4$ counterexample to Prop. 2.11, `graphSubst` (Prop. 2.13), `joinPathGraph` (Prop. 2.14) |
| [`CycleAndBipartite.lean`](Papers/arxiv_2609_19372/CycleAndBipartite.lean) | Buneman / 4-point corollary (Prop. 3.1), $r_{\mathrm{tree}}(C_n) = \lceil n/2 \rceil$ (Prop. 3.2), $r_{\mathrm{tree}}(K_{n,m}) = 2$ (Prop. 3.5) |
| [`HalfRankFamilies.lean`](Papers/arxiv_2609_19372/HalfRankFamilies.lean) | Theorem 3.3 ($\overline{C_n}$, $K_n \setminus M$, $Q_k$, $\overline{C_{k_1} \sqcup C_{k_2}}$, $J(2k, k)$) and Example 3.4 ($K_8 \setminus 2C_4$) |
| [`RankOne.lean`](Papers/arxiv_2609_19372/RankOne.lean) | Diamond graph $K_4 \setminus e$ (Ex. 3.6), isometric cycle extraction (Lem. 3.8), rank-1 TFAE classification (Thm. 3.7) |
| [`HeuristicTreeGeometry.lean`](Papers/arxiv_2609_19372/HeuristicTreeGeometry.lean) | Finite metric tree edge geometry, span gates, point attachment, and weighted path trees supporting Section 4 |
| [`HeuristicExtensions.lean`](Papers/arxiv_2609_19372/HeuristicExtensions.lean) | Partial $1$-Lipschitz tree maps (Def. 4.1), Type 1–4 extension LP systems & constructions (Algs. 4.2, 4.4–4.6), $P_4$ typo counterexample, Example 4.3 |
| [`HeuristicAlgorithm.lean`](Papers/arxiv_2609_19372/HeuristicAlgorithm.lean) | `greedyAlgorithm` (Alg. 4.7), Remark 4.8 (`pickUnrealizedDist`, `initializeNewCoordinate`, `extensionFinal`), rank-1/2 exactness (Thm. 4.9) |
| [`LapsAndClaps.lean`](Papers/arxiv_2609_19372/LapsAndClaps.lean) | Geodesics (Def. 5.1, Lems. 5.2–5.3), laps (Def. 5.4, Lem. 5.5, Cor. 5.6, Ex. 5.7), claps and minimal clap covers (Def. 5.8, Lem. 5.9, Ex. 5.10, Alg. 5.11) |
| [`LapCompatibility.lean`](Papers/arxiv_2609_19372/LapCompatibility.lean) | $\mathrm{TGr}(2, n)$ compatibility polytope (Prop. 5.13 + ambiguity counterexample), 4-point contraction (Lem. 5.14), pairwise lap compatibility (Thm. 5.15), T-/V-shapes (Def. 5.16, Cor. 5.17, Ex. 5.18) |
| [`Computations.lean`](Papers/arxiv_2609_19372/Computations.lean) | High-rank 8-vertex graphs $G_1, G_2$ (Ex. 6.1), non-hereditary 7-vertex graph (Ex. 6.2), Pachter–Sturmfels 4-point disproof (Ex. 6.4), phylogenetic density & Conjecture 7.1 (Sec. 7) |

## Statement Correspondence Table

| Source label (`file:line`) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity notes | Status |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Conv. 2.1, Def. 2.2 (`background.tex:7–34`) | `FinMetricTree`, `MetricTreeEmbedding`, `TreeEmbedding`, `phylogeneticRank`, `IsMinimal` | Finite connected graph $G$; Lean `[Finite V] (G : SimpleGraph V) (hG : G.Connected)` | Minimal $k$ for isometric embedding into $\prod_{i=1}^k \Gamma_i$ with $\ell_\infty$ metric | `MetricGraph`, `MetricGraph.IsMetricTree`, `Pi.instMetricSpace` | Exact $\ell_\infty$ product of finite metric trees (`Defs.lean`) | `FAITHFUL` |
| Ex. 2.3–2.4 (`background.tex:42–49`) | `phylogeneticRank_eq_one_of_isTree`, `phylogeneticRank_top_eq_one`, `isTree_bot_unit` | Source omits $\lvert V \rvert \ge 2$; Lean proves `≤ 1` unconditionally and `= 1` under `[Nontrivial V]` | $r_{\mathrm{tree}}(T) = 1$, $r_{\mathrm{tree}}(K_n) = 1$ for $n \ge 2$; $r_{\mathrm{tree}}(K_1) = 0$ | `SimpleGraph.IsTree`, `⊤`, `unitMetricGraph`, `starHalfTree` | See [Formalization Notes](#formalization-notes) §1 (`Defs.lean`) | `SOURCE_ERRATA_REPAIRED` (with counterexample in Formalization Notes) |
| Ex. 2.5 (`background.tex:97`) | `prismGraph`, `prismTreeEmbedding`, `prismTreeEmbedding_isMinimal`, `phylogeneticRank_prismGraph_eq_three` | Triangular prism graph on $6$ vertices | Minimal rank-$3$ embedding; $r_{\mathrm{tree}} = 3$ | `prismGraph`, `prismGraphIsoComplCycleSix` | Exact 3-coordinate embedding (`Defs.lean`, `HalfRankFamilies.lean`) | `FAITHFUL` |
| Def. 2.6, Prop. 2.7 (`background.tex:173–205`) | `pathMap`, `TreeEmbedding.ofPathMaps`, `phylogeneticRank_le_card_sub_one`, `phylogeneticRank_le_natCard_sub_one` | Finite connected graph $G$ on $n$ vertices | $r_{\mathrm{tree}}(G) \le n - 1$ | `pathMapTree`, `maxDistFrom`, `TreeEmbedding` | Exact path-map construction (`Defs.lean`) | `FAITHFUL` |
| Def. 2.9, Prop. 2.10 (`background.tex:242–255`) | `IsIsometricMap`, `IsIsometricSubgraphSet`, `phylogeneticRank_le_of_isIsometricMap`, `phylogeneticRank_induce_le_of_isIsometricSubgraphSet` | Isometric subgraph $H \subseteq G$ | $r_{\mathrm{tree}}(H) \le r_{\mathrm{tree}}(G)$ | `SimpleGraph.dist`, `TreeEmbedding.compIsometricMap` | Generalizes to isometric maps (`Defs.lean`) | `GENERALIZES` |
| Prop. 2.11 (`background.tex:259–291`) | `sup_phylogeneticRank_cutPieceGraph_le`, `phylogeneticRank_le_sup_cutPieceGraph_add_one`, `phylogeneticRank_eq_sup_cutPieceGraph_of_dist_base`, `phylogeneticRank_twoWheelWedgeGraph`, `sup_phylogeneticRank_cutPieceGraph_twoWheelWedgeGraph` | Cut vertex $v$ with pieces $D_c$; equality fails at rank $\ge 2$ ($W_4 \vee_0 W_4$) | $\max_c r_{\mathrm{tree}}(D_c) \le r_{\mathrm{tree}}(G) \le \max_c r_{\mathrm{tree}}(D_c) + 1$, equality under distance-base or rank $\le 1$; counterexample $r_{\mathrm{tree}}(W_4 \vee_0 W_4) = 3 > 2$ | `cutPieceGraph`, `twoWheelWedgeGraph` | See [Formalization Notes](#formalization-notes) §2 (`Monotonicity.lean`) | `SOURCE_ERRATA_REPAIRED` (with counterexample in Formalization Notes) |
| Def. 2.12, Prop. 2.13 (`background.tex:295–350`) | `graphSubst`, `phylogeneticRank_le_graphSubst`, `phylogeneticRank_graphSubst_le_add` | Connected $G, H$, vertex $v \in V(G)$, and $\mathrm{diam}(H) \le 2$ for the upper bound | $r_{\mathrm{tree}}(G) \le r_{\mathrm{tree}}(G \circ_v H)$ and (when $\mathrm{diam}(H) \le 2$) $r_{\mathrm{tree}}(G \circ_v H) \le r_{\mathrm{tree}}(G) + r_{\mathrm{tree}}(H)$ | `graphSubst`, `graphSubstEmbed` | Exact bounds (`Monotonicity.lean`) | `FAITHFUL` |
| Prop. 2.14 (`background.tex:408–468`) | `joinPathGraph`, `max_phylogeneticRank_le_joinPathGraph`, `phylogeneticRank_joinPathGraph_le_add` | Connected $G$, $v \sim w$ in $G$, $n \ge 3$ | $\max(r_{\mathrm{tree}}(G), r_{\mathrm{tree}}(C_n)) \le r_{\mathrm{tree}}(G +_{v,w} P_n) \le r_{\mathrm{tree}}(G) + r_{\mathrm{tree}}(C_n)$ | `joinPathGraph`, `cycleGraph` | Exact lower and upper bounds (`Monotonicity.lean`) | `FAITHFUL` |
| Prop. 3.1 (`examples.tex:10–22`) | `MetricGraph.exists_isMetricTree_vertex_isometry`, `phylogeneticRank_le_one_iff_satisfiesFourPointCondition` | Finite connected graph / metric space | $r_{\mathrm{tree}}(G) \le 1 \iff G$ satisfies 4-point condition | `Metric.SatisfiesFourPointCondition`, `MetricGraph.IsMetricTree` | Proved via Buneman tree construction (`BunemanTree.lean`, `CycleAndBipartite.lean`) | `FAITHFUL` |
| Prop. 3.2 (`examples.tex:24–75`) | `cycleConsecutiveTreeEmbedding`, `phylogeneticRank_cycleGraph`, `phylogeneticRank_cycleGraph_three` | Cycle $C_n$ ($n \ge 4$; $C_3$ has rank $1$) | $r_{\mathrm{tree}}(C_n) = \lceil n/2 \rceil$ for $n \ge 4$ | `cycleGraph`, `cycleConsecutiveTreeEmbedding` | Exact consecutive-vertex embedding and lower bound (`CycleAndBipartite.lean`) | `FAITHFUL` |
| Thm. 3.3 (`examples.tex:77–215`) | `phylogeneticRank_compl_cycleGraph`, `phylogeneticRank_completeMinusMatching`, `phylogeneticRank_hypercubeGraph`, `phylogeneticRank_compl_cycleGraph_sum`, `phylogeneticRank_johnsonGraph_two_mul` | Five infinite families ($\overline{C_n}$, $K_n \setminus M$, $Q_k$, $\overline{C_{k_1} \sqcup C_{k_2}}$, $J(2k, k)$) | $r_{\mathrm{tree}}(G) = \lvert V(G) \rvert / 2$ for each family | `cycleGraph`, `completeMinusMatching`, `hypercubeGraph`, `johnsonGraph` | All 5 families proved with exact antipodal bounds (`HalfRankFamilies.lean`) | `FAITHFUL` |
| Ex. 3.4 (`examples.tex:217–276`) | `doubleCherryTree`, `complCycleFourSumTreeEmbedding`, `phylogeneticRank_compl_cycleFour_sum` | $G = K_8 \setminus 2C_4 = \overline{C_4 \sqcup C_4}$ | $r_{\mathrm{tree}}(G) = 2$ via explicit 2-tree embedding | `doubleCherryTree`, `complCycleFourSumTreeEmbedding` | Matches Fig. 3 embedding (`HalfRankFamilies.lean`) | `FAITHFUL` |
| Prop. 3.5 (`examples.tex:278–299`) | `completeBipartiteTreeEmbedding`, `phylogeneticRank_completeBipartiteGraph_of_two_le_card`, `phylogeneticRank_completeBipartiteGraph_fin` | Complete bipartite $K_{n,m}$ with $n, m \ge 2$ | $r_{\mathrm{tree}}(K_{n,m}) = 2$ | `SimpleGraph.completeBipartiteGraph` | Exact 2-tree embedding and $C_4$ lower bound (`CycleAndBipartite.lean`) | `FAITHFUL` |
| Ex. 3.6 (`examples.tex:301–311`) | `diamondGraph`, `diamondTreeEmbedding`, `phylogeneticRank_diamondGraph` | $K_4 \setminus e$ | $r_{\mathrm{tree}}(K_4 \setminus e) = 2$ | `diamondGraph`, `not_satisfiesFourPointCondition_diamondGraph` | Exact rank-2 verification (`RankOne.lean`) | `FAITHFUL` |
| Thm. 3.7, Lem. 3.8 (`examples.tex:313–395`) | `exists_isometric_cycle_of_induced_cycle`, `phylogeneticRank_le_one_tfae`, `phylogeneticRank_eq_one_tfae` | Connected finite graph $G$ (with `[Nontrivial V]` for $= 1$) | TFAE: $r_{\mathrm{tree}}(G) \le 1$, chordal and diamond-free, $1$-sum of cliques | `IsOneSumOfCliques`, `diamondGraphEmbedding` | See [Formalization Notes](#formalization-notes) §1 (`RankOne.lean`) | `SOURCE_ERRATA_REPAIRED` (with counterexample in Formalization Notes) |
| Def. 4.1, Algs. 4.2, 4.4–4.6, Ex. 4.3 (`heuristicAlgorithm.tex:8–465`) | `PartialTreeMap`, `VertexPartialTreeMap`, `Type1Feasible`–`Type4Feasible`, `extendType1`–`extendType4`, `not_type1PrintedLiteral_path4`, `houseGarden_type1Feasible_iff`, `houseGarden_half_realizes_extra` | Partial $1$-Lipschitz map $\iota : G \dashrightarrow \Gamma$ and unrealized pair $\{v_i, v_j\}$ | Corrected Type 1–4 LP extensions realize $d_G(v_i, v_j)$ and remain $1$-Lipschitz; Ex. 4.3 parameterized solution family | `VertexPartialTreeMap`, `ExtOneRes`, `ExtTwoRes`, `houseGardenGraph` | See [Formalization Notes](#formalization-notes) §3 (`HeuristicExtensions.lean`) | `SOURCE_ERRATA_REPAIRED` (with counterexample in Formalization Notes) |
| Alg. 4.7, Rem. 4.8, Thm. 4.9 (`heuristicAlgorithm.tex:466–513`) | `greedyAlgorithm`, `pickUnrealizedDist`, `initializeNewCoordinate`, `extensionFinal`, `greedyAlgorithm_rank_eq_one_iff`, `phylogeneticRank_eq_two_of_greedyAlgorithm_rank_eq_two` | Finite connected graph $G$ | `greedyAlgorithm` outputs rank $1 \iff r_{\mathrm{tree}}(G) = 1$; if output is $2$ then $r_{\mathrm{tree}}(G) = 2$ | `GreedyResult`, `CandidateExt`, `Metric.IsRealTree.exists_lipschitzWith_one_extension` | Full greedy loop termination & rank-1/2 exactness (`HeuristicAlgorithm.lean`) | `FAITHFUL` |
| Defs. 5.1, 5.4, Lems. 5.2–5.3, 5.5, Cor. 5.6, Ex. 5.7 (`exactAlgorithm.tex:9–416`) | `IsGraphGeodesic`, `geodesic_isometry_iff_dist_endpoints_eq`, `IsLap`, `isLap_mk_iff_exists_isMaximalGraphGeodesic`, `exists_isLap_liesOnPair`, `lapFinset_prismGraph_eq`, `lapFinset_houseWithGardenGraph_eq` | Finite connected graph $G$ (`[Nontrivial V]` for Lem. 5.3 / Cor. 5.6) | Geodesic/lap equivalences and explicit lap sets for prism and house-with-garden | `IsGraphGeodesic`, `IsLap`, `lapFinset`, `houseWithGardenGraph` | See [Formalization Notes](#formalization-notes) §1 (`LapsAndClaps.lean`) | `SOURCE_ERRATA_REPAIRED` (with counterexample in Formalization Notes) |
| Def. 5.8, Lem. 5.9, Ex. 5.10, Alg. 5.11 (`exactAlgorithm.tex:418–519`) | `IsClap`, `IsMaximalClap`, `minimalMaximalClapCovers`, `phylogeneticRank_eq_sInf_minimalMaximalClapCovers`, `prismClapCover_isClap_and_covers`, `phylogeneticRank_houseWithGardenGraph` | Finite connected graph $G$ | Minimal maximal clap covers correspond to minimal tree embeddings; $r_{\mathrm{tree}}(G)$ equals minimum clap cover size | `RealizesLapSet`, `IsClap`, `minimalMaximalClapCovers` | Exact characterization (`LapsAndClaps.lean`) | `FAITHFUL` |
| Prop. 5.13 (`exactAlgorithm.tex:524–542`) | `lapPolytope`, `isClap_iff_lapPolytope_inter_tropicalGrassmannianTwo_nonempty`, `prismGraph_lapPolytopeSeparateLiesOnPair_inter_empty` | Lap subset $C \subseteq \mathcal{A}(G)$ | $C$ is a clap $\iff P_C \cap \mathrm{TGr}(2, n) \neq \emptyset$ | `MvPolynomial.tropicalGrassmannianTwo`, `LieOnPairGeodesic`, `lapPolytope` | See [Formalization Notes](#formalization-notes) §4 (`LapCompatibility.lean`, `GrassmannianTwo.lean`) | `SOURCE_ERRATA_REPAIRED` (with counterexample in Formalization Notes) |
| Lem. 5.14, Thm. 5.15, Def. 5.16, Cor. 5.17, Ex. 5.18 (`exactAlgorithm.tex:546–655`) | `exists_metricSpace_fourPointContract`, `isClap_pair_iff`, `IsTShaped`, `IsVShaped`, `not_isClap_of_isTShaped`, `isClap_of_isVShaped`, `prismGraph_vShaped_and_isClap`, `houseWithGardenGraph_isTShaped_03_25` | Finite connected graph $G$; two laps $p, q$ | Pairwise compatibility iff relaxed 4-point condition; V-shaped pairs compatible, T-shaped pairs incompatible | `fourPointContractDist`, `IsTShaped`, `IsVShaped` | Exact metric contraction and T-/V-shape examples (`LapCompatibility.lean`) | `FAITHFUL` |
| Ex. 6.1 (`computations.tex:87–94`) | `rankFiveGraphOneFig`, `rankFiveGraphTwo`, `rankFiveGraphOneText`, `phylogeneticRank_rankFiveGraphOneFig`, `phylogeneticRank_rankFiveGraphTwo`, `phylogeneticRank_rankFiveGraphOneText`, `exists_eight_vertex_graph_rank_gt_ceil_half` | Two 8-vertex graphs $G_1$ (Fig. 7 vs text display) and $G_2$ | $r_{\mathrm{tree}}(G_1^{\text{fig}}) = r_{\mathrm{tree}}(G_2) = 5 > \lceil 8/2 \rceil = 4$; $r_{\mathrm{tree}}(G_1^{\text{text}}) = 4$ | `rankFiveGraphOneFig`, `rankFiveGraphTwo`, `rankFiveGraphOneText` | See [Formalization Notes](#formalization-notes) §5 (`Computations.lean`) | `SOURCE_ERRATA_REPAIRED` (with counterexample in Formalization Notes) |
| Ex. 6.2 (`computations.tex:144–150`) | `spokedSixCycleGraph`, `phylogeneticRank_spokedSixCycleGraph`, `phylogeneticRank_spokedSixCycleGraph_induce_ne_six`, `not_cHereditary_phylogeneticRank_le_two` | 7-vertex graph ($C_6$ with hub of degree $4$) | $r_{\mathrm{tree}}(G) = 2$ while induced $C_6$ has $r_{\mathrm{tree}}(C_6) = 3$, disproving heredity | `spokedSixCycleGraph`, `spokedSixCycleTreeEmbedding` | Exact disproof of heredity (`Computations.lean`) | `FAITHFUL` |
| Conj. 6.3, Ex. 6.4 (`computations.tex:153–452`) | `PachterSturmfelsProperty`, `pachterSturmfelsProperty_one`, `psCounterexampleGraph`, `phylogeneticRank_psCounterexampleGraph`, `metricPhylogeneticRank_psCounterexample_subset_six`, `not_forall_pachterSturmfelsProperty_two` | Finite metric spaces and 7-vertex counterexample graph | Rank $3$ on all 7 vertices while every 6-point subset has metric phylogenetic rank $\le 2$, disproving Pachter–Sturmfels conjecture at $k = 2$ | `PachterSturmfelsProperty`, `psCounterexampleGraph`, `metricPhylogeneticRank` | Exact disproof using symmetry `psCounterexampleSymm` (`Computations.lean`) | `FAITHFUL` |
| Sec. 7, Conj. 7.1 (`computations.tex:453–473`) | `phylogeneticDensity`, `phylogeneticDensity_nonneg`, `phylogeneticDensity_lt_one`, `PhylogeneticDensityConjecture` | Connected finite graphs $G$ on $n$ vertices | Definition of $\rho_{\mathrm{tree}}(G) = r_{\mathrm{tree}}(G) / n$, bounds $0 \le \rho_{\mathrm{tree}}(G) < 1$, and conjecture $\lim_{n\to\infty} \max \rho_{\mathrm{tree}}(G) = 1$ | `phylogeneticDensity`, `PhylogeneticDensityConjecture` | Open conjecture formalized strictly as `Prop` (`Computations.lean`) | `FAITHFUL` |

## Formalization Notes

### Source Notes and Errata for `arXiv:2609.19372v1`

This section records verified discrepancies between the compiled LaTeX source of
`arXiv:2609.19372v1` (*The phylogenetic rank of a graph* by Franklin Ashworth, Oliver Clarke,
Jeffrey Giansiracusa, Jackson Jones, Julio Quijas-Aceves, and Yue Ren) and the formalized Lean 4
statements in `Papers/arxiv_2609_19372/`. Every item below refers strictly to compiled source text
(excluding commented-out drafts) and is accompanied by a compiling Lean 4 counterexample on the
canonical `SimpleGraph` and `FinMetricTree` carriers.

---

### 1. Single-Vertex Graph $K_1$ Boundary Case

- **Compiled source (`arXiv:2609.19372v1`)**:
  - `background.tex:42–45` (Example 2.3): states that every tree has phylogenetic rank $1$.
  - `background.tex:46–49` (Example 2.4): states that every complete graph $K_n$ has phylogenetic
    rank $1$.
  - `examples.tex:313–323` (Theorem 3.7): characterizes connected graphs of phylogenetic rank $1$ as
    chordal diamond-free graphs / $1$-sums of cliques without explicitly assuming $|V| \ge 2$.
  - `exactAlgorithm.tex:25–32` (Lemma 5.3) and `exactAlgorithm.tex:76–79` (Corollary 5.6): assert
    existence of a coordinate realizing any geodesic and existence of a locally antipodal pair
    containing any pair of vertices $\{u, v\}$, without excluding $|V| = 1$.
- **Note**: For the connected single-vertex graph $G = K_1$ on `Unit`, every pair of
  vertices has distance $0$, so the empty product of $0$ metric trees already yields an isometric
  embedding (`phylogeneticRank = 0`), while `lapSet K_1 = ∅` because a locally antipodal pair must
  be an unordered pair of distinct vertices.
- **Formalization & Counterexamples**:
  - `Defs.lean`: `isTree_bot_unit`, `phylogeneticRank_eq_zero_iff`, `one_le_phylogeneticRank_iff`,
    `phylogeneticRank_le_one_of_isTree`, `phylogeneticRank_eq_one_of_isTree` (with `[Nontrivial V]`),
    `phylogeneticRank_top_le_one`, and `phylogeneticRank_top_eq_one` (with `[Nontrivial V]`).
  - `RankOne.lean`: `bot_unit_chordal_diamondFree_oneSum_and_rank_zero`,
    `phylogeneticRank_le_one_tfae` (unrestricted `V`), and `phylogeneticRank_eq_one_tfae`
    (with `[Nontrivial V]`).
  - `LapsAndClaps.lean`: `not_exists_coord_geodesic_isometry_bot_unit`,
    `not_exists_isLap_liesOnPair_bot_unit`, and the `[Nontrivial V]` versions
    `TreeEmbedding.exists_coord_geodesic_isometry_of_nontrivial` and `exists_isLap_liesOnPair`.

---

### 2. Cut-Vertex / Wedge-Sum Formula (Proposition 2.11)

- **Compiled source (`arXiv:2609.19372v1`)**: `background.tex:259–291` (Proposition 2.11): claims
  that if $v$ is a cut vertex of $G$ with components $C_1, \dots, C_k$ of $G \setminus \{v\}$ and
  $D_i = G[V(C_i) \cup \{v\}]$, then $r_{\mathrm{tree}}(G) = \max_{i} r_{\mathrm{tree}}(D_i)$.
- **Note**: In the proof (`background.tex:285–290`), forming the wedge sum of the $j$-th
  coordinate trees $\Gamma_j^i$ at $(\iota_i(v))_j$ only realizes $d_G(x, y) = d_{D_i}(x, v) +
  d_{D_\ell}(v, y)$ if some single coordinate index $j$ simultaneously realizes both $d_{D_i}(x, v)$
  and $d_{D_\ell}(v, y)$. When $r_{\mathrm{tree}}(D_i) \ge 2$, the coordinate realizing
  $d_{D_i}(x, v)$ can vary with $x \in D_i$ while the coordinate realizing $d_{D_\ell}(v, y)$
  varies with $y \in D_\ell$, so no permutation of coordinate indices aligns all pairs $(x, y)$
  simultaneously.
- **Counterexample**: Let $G = W_4 \vee_0 W_4$ be the wedge sum of two $4$-wheels glued at their
  hub (center) vertex `0` (`twoWheelWedgeGraph` on `Fin 9` in `Monotonicity.lean`, where `0` is
  adjacent to all rim vertices `1..8`). Each block $D_i \cong W_4$ has
  $r_{\mathrm{tree}}(D_i) = 2$ (`sup_phylogeneticRank_cutPieceGraph_twoWheelWedgeGraph`), yet
  $r_{\mathrm{tree}}(W_4 \vee_0 W_4) = 3$ (`phylogeneticRank_twoWheelWedgeGraph`).
- **Amended Formalization (`Monotonicity.lean`)**:
  - Lower bound: `sup_phylogeneticRank_cutPieceGraph_le`
    ($\max_c r_{\mathrm{tree}}(D_c) \le r_{\mathrm{tree}}(G)$).
  - General upper bound: `phylogeneticRank_le_sup_cutPieceGraph_add_one`
    ($r_{\mathrm{tree}}(G) \le \max_c r_{\mathrm{tree}}(D_c) + 1$, obtained by adding the single
    distance-from-$v$ path coordinate).
  - Exact equality under valid hypotheses: `phylogeneticRank_eq_sup_cutPieceGraph_of_dist_base`
    (when each piece admits an optimal embedding with a single coordinate realizing all distances to
    $v$) and `phylogeneticRank_eq_sup_cutPieceGraph_of_le_one` (when
    $\max_c r_{\mathrm{tree}}(D_c) \le 1$).

---

### 3. Linear System Typos in Heuristic Extension Algorithms (Section 4)

- **Compiled source (`arXiv:2609.19372v1`)**:
  - `heuristicAlgorithm.tex:41` (Algorithm 4.2, Type 1 linear system): prints the edge-subdivision
    constraint as $x_a + x_c = d_\Gamma(a, b)$ instead of $x_a + x_b = d_\Gamma(a, b)$.
  - `heuristicAlgorithm.tex:201–205` (Example 4.3): displays the correct subdivision equation
    $x_a + x_b = 1$ on line 200, but prints $1 + x_a + x_c \le 1$ (with prose "distance between
    $1$ and $2$") instead of $1 + x_a + x_c \le 2$ (distance between $4$ and $2$) on line 203, and
    swaps $x_a$ and $x_b$ relative to `a = ι(5)` vs `b = ι(3) = ι(6)` on lines 201–205.
  - `heuristicAlgorithm.tex:330–332` (Algorithm 4.4, Type 2 linear system): prints
    $x_{a,k} + x_{c,k} = d_\Gamma(a_k, b_k)$ instead of $x_{a,k} + x_{b,k} = d_\Gamma(a_k, b_k)$,
    and writes the side condition $d = d_\Gamma(a_2, b_1) \neq 0$ (which would drop the constraint
    when the two distinct edges share a common endpoint, i.e., $d = 0$).
  - `heuristicAlgorithm.tex:410–442` (Algorithm 4.6): tests only one orientation of the two
    attachment points $o_1, o_2$ along an edge $\{a, b\}$ without swapping $(a, b)$ (needed for
    Theorem 4.9 when $o_2$ lies closer to $a$ than $o_1$).
- **Discrepancy & Counterexample (`HeuristicExtensions.lean`)**:
  - Under the literal printed equation $x_a + x_c = d_\Gamma(a, b)$ (`Type1PrintedLiteral`),
    extending the $2$-vertex partial map `path4PartialMap` (`dom = {0, 2}` mapped to the endpoints
    of a length-$2$ segment on the $4$-path $P_4$) to realize $(v_i, v_j) = (3, 0)$ (so
    $d_G(3, 0) = 3$, $d_G(3, 2) = 1$, $d_\Gamma(a, b) = 2$) forces $x_a + x_c = 2$ alongside
    $x_a + x_c = 3$ (when `rev = false`) or $x_a + x_c \le 1$ (when `rev = true`), making the
    literal system infeasible (`not_type1PrintedLiteral_path4`). By contrast, the corrected
    equation $x_a + x_b = d_\Gamma(a, b)$ (`Type1Feasible`) admits the exact solution
    $(x_a, x_b, x_c) = (2, 0, 1)$ (`exists_type1Feasible_path4`).
  - `HeuristicExtensions.lean` formalizes the corrected systems `Type1Feasible`–`Type4Feasible`
    (with both edge orientations `rev : Bool` and the $d = 0$ case included in `Type2Feasible`),
    verifies Example 4.3 (`houseGarden_type1Feasible_iff`, `houseGarden_half_realizes_extra`), and
    `HeuristicAlgorithm.lean` proves Theorem 4.9 (`greedyAlgorithm_rank_eq_one_iff`,
    `phylogeneticRank_eq_two_of_greedyAlgorithm_rank_eq_two`) on these corrected extension routines.

---

### 4. Pairwise Geodesic Constraint in Proposition 5.13

- **Compiled source (`arXiv:2609.19372v1`)**: `exactAlgorithm.tex:524–542` (Proposition 5.13):
  line 532 states the `$C$-consistent` constraint as "$d_{ij} = d_G(i, j)$ for all $i, j$ on some
  lap $\{a, b\} \in C$", while the proof on line 541 interprets this as coinciding with $d_G$ on
  geodesics that give rise to laps in $C$.
- **Note**: In a general graph, two vertices $i$ and $j$ can each lie on *some* geodesic
  between $a$ and $b$ (`LiesOnPair G s(a, b) i ∧ LiesOnPair G s(a, b) j`) without lying on a
  *common* geodesic between $a$ and $b$ (`LieOnPairGeodesic G s(a, b) i j`). Enforcing $d_{ij} =
  d_G(i, j)$ for all pairs satisfying the separate single-vertex condition
  (`lapPolytopeSeparateLiesOnPair`) yields an empty intersection with $\mathrm{TGr}(2, n)$ even for
  a single valid lap.
- **Counterexample & Formalization (`LapCompatibility.lean`)**:
  - For the triangular prism graph `prismGraph` and the single lap $C = \{\{0, 4\}\}$ (which is
    trivially compatible), the vertices lying on geodesics between $0$ and $4$ are `{0, 1, 3, 4}`
    (forming an induced $4$-cycle), so enforcing $d_{ij} = d_G(i, j)$ on all pairs from
    `{0, 1, 3, 4}` violates the $4$-point condition (`d(0,4) + d(1,3) = 4 > 2 = d(0,1) + d(3,4) =
    d(0,3) + d(1,4)`), making `lapPolytopeSeparateLiesOnPair prismGraph {s(0, 4)}` disjoint from
    $\mathrm{TGr}(2, 6)$ (`prismGraph_lapPolytopeSeparateLiesOnPair_inter_empty`).
  - Using the intended common-geodesic condition `LieOnPairGeodesic` (`lapPolytope`), Proposition
    5.13 holds verbatim (`isClap_iff_lapPolytope_inter_tropicalGrassmannianTwo_nonempty` and
    `isClap_iff_lapPolytope_inter_tropicalGrassmannianTwo_nonempty_of_field`).

---

### 5. Edge List Display of $G_1$ in Example 6.1

- **Compiled source (`arXiv:2609.19372v1`)**: `computations.tex:87–94` (Example 6.1) vs. Figure 7
  (`computations.tex:48–85`).
- **Note**: The TikZ drawing of $G_1$ in Figure 7 has $17$ edges (the outer $8$-cycle plus
  the chords `13, 35, 57, 17, 28, 46` and the three long diagonals `15, 26, 48`), whereas the inline
  display on line 91 lists only $14$ edges, omitting `{1, 5}`, `{2, 6}`, and `{4, 8}`.
- **Verification (`Computations.lean`)**:
  - The $17$-edge graph from Figure 7 (`rankFiveGraphOneFig`) has phylogenetic rank $5$
    (`phylogeneticRank_rankFiveGraphOneFig`), as does $G_2$ (`rankFiveGraphTwo`,
    `phylogeneticRank_rankFiveGraphTwo`), confirming that
    $r_{\mathrm{tree}} = 5 > \lceil 8/2 \rceil = 4$
    (`exists_eight_vertex_graph_rank_gt_ceil_half`).
  - The $14$-edge graph from the text display (`rankFiveGraphOneText`) has phylogenetic rank $4$
    (`phylogeneticRank_rankFiveGraphOneText`).

## Source & Attribution

- **Title**: *The phylogenetic rank of a graph*
- **Authors**: Franklin Ashworth, Oliver Clarke, Jeffrey Giansiracusa, Jackson Jones, Julio
  Quijas-Aceves, Yue Ren
- **Identifier**: `arXiv:2609.19372v1` (<https://arxiv.org/abs/2609.19372>)
- **Copyright**: Original paper copyright © 2026 the author(s).
- **License**: Distributed under the Creative Commons Attribution 4.0 International License
  (CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>). The original work is provided without
  warranties as specified in the CC BY 4.0 legal code.
- **Modifications & Non-Endorsement**: This repository contains an AI-generated Lean 4
  formalization adapting the mathematical statements and proofs of `arXiv:2609.19372v1` (including
  the verified errata repairs documented in [Formalization Notes](#formalization-notes)); no endorsement by the
  original authors is implied.
