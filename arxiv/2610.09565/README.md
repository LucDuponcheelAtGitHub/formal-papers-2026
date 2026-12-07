# Lean 4 Formalization of *Dynamic Coloring and Graph Squares of Regular Graphs* (`arXiv:2610.09565`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition,
observation, lemma, proposition, theorem, corollary, and concluding bound in:

> Juan Gutierrez and Grover Ugarte, *"Dynamic Coloring and Graph Squares of Regular Graphs"*,
> `arXiv:2610.09565`.

## Scope

- **Axioms**: Every declaration in `Papers.arxiv_2610_09565` is proved strictly under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero
  `megatheorem` dependencies, and zero unproven conjecture hypotheses. In particular, the cited
  multigraph incidence `6`-choosability theorem of Kang and Park (2019) (Theorem 4) and the extended claw-free cubic structure decomposition after Oum
  (2011) (Proposition 3) are proved constructively from first
  principles under standard Lean axioms.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2610_09565` and are
  exported via `Papers/arxiv_2610_09565.lean`.
- **Canonical carriers**: Statements are formulated directly on upstream `Mathlib`, `TauCeti`, and
  `PaperLib` graph carriers (`SimpleGraph`, `SimpleGraph.IsRegularOfDegree`,
  `SimpleGraph.IsClawFree`, `SimpleGraph.IsHamiltonian`, `SimpleGraph.IsBridge`,
  `SimpleGraph.square`, `SimpleGraph.boxProd`, `SimpleGraph.circulantGraph`,
  `SimpleGraph.diamondGraph`, `SimpleGraph.completeGraph`, `SimpleGraph.cycleGraph`,
  `TauCeti.PerfectMatching`, and multigraphs `Graph α β` with `Graph.Loopless`, `Graph.Connected`,
  `Graph.IsBridge`, `Graph.degree`).

## Formalization Notes

The notes below record one minor notational discrepancy encountered while formalizing
Juan Gutierrez and Grover Ugarte, *"Dynamic Coloring and Graph Squares of Regular Graphs"*,
`arXiv:2610.09565` (submitted 2026-10-09; CC BY 4.0).

### 1. Equation `(2)` (`\label{eq:regular-square}`, `sections/intro.tex`, lines 32--35): $d$-regular vs. $r$-regular

- **Source text (`arXiv:2610.09565`, `sections/intro.tex`, lines 32--35)**:
  > In particular, if $G$ is $d$-regular, then
  > $$\chi_r^d(G) = \chi(G^2).$$

- **Context and intended statement**:
  In `sections/intro.tex` (lines 8--15), the superscript $d$ in $\chi_r^d(G)$ stands for
  "dynamic", while the subscript $r$ is the dynamic neighborhood-diversity parameter. Immediately
  before Equation `(2)`, Equation `(1)` states
  $\chi(G) = \chi_1^d(G) \le \chi_2^d(G) \le \dots \le \chi_{\Delta(G)}^d(G) = \chi(G^2)$, and line
  36 explains: *"Thus, on regular graphs, the last member of the dynamic-coloring hierarchy is
  precisely the classical square-coloring problem."* Consistently with this, both
  `sections/abstract.tex` (line 7) and `sections/remarks.tex` (lines 9--11) state the identity for
  $r$-regular graphs (`\chi_r^d(G) = \chi(G^2)`), i.e., when the regularity degree equals the
  dynamic parameter (`r = d`, equivalently $\chi_d^d(G) = \chi(G^2)$ for a $d$-regular graph).

- **Counterexample to the literal $r \ne d$ reading**:
  Take $G = C_{12}(1, 3)$ (`circulantOneThree 12`), $d = 4$, and $r = 3$. By
  `isRegularOfDegree_four_circulantOneThree` (`Papers/arxiv_2610_09565/CirculantDynamic.lean`),
  $C_{12}(1, 3)$ is finite, simple, undirected, and $4$-regular. By Theorem 10
  (`dynamicChromaticNumber_circulantOneThree_three`), $\chi_3^d(C_{12}(1, 3)) = 4$, whereas by
  Theorem 11 (`chromaticNumber_square_circulantOneThree`), $\chi((C_{12}(1, 3))^2) = 6 \ne 4$; this
  separation is verified in Lean as `errata_regular_square_counterexample` in
  `Papers/arxiv_2610_09565/HamiltonianCubic.lean`.

- **Formalization**:
  In `Papers/arxiv_2610_09565/DynamicColoring.lean`,
  `IsRegularOfDegree.dynamicChromaticNumberENat_eq_square_chromaticNumber` and
  `IsRegularOfDegree.dynamicChromaticNumber_eq_square_chromaticNumber` formalize the intended
  $r$-regular identity `G.IsRegularOfDegree r → dynamicChromaticNumber G r = G.square.chromaticNumber.toNat`
  (as well as the bounded-degree generalization `∀ v, G.degree v ≤ r`), while
  `dynamicChromaticNumber_le_square_chromaticNumber` proves the general inequality
  $\chi_r^d(G) \le \chi(G^2)$ for arbitrary $r$ and $d$.

## Source & Attribution

- **Title**: *Dynamic Coloring and Graph Squares of Regular Graphs*
- **Author(s)**: Juan Gutierrez, Grover Ugarte
- **Copyright**: Copyright © 2026 Juan Gutierrez, Grover Ugarte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.09565 (`arXiv:2610.09565v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_09565.lean` | Public root module re-exporting all formalization modules |
| `DynamicColoring.lean` | `IsDynamicColoring`, `DynamicColorable`, `dynamicChromaticNumber`, hierarchy (`eq:absolute-bounds`), regular square equivalence (`eq:regular-square`), claw-free cubic $r = 2$, and $r$-regular bounds $r + 1 \le \chi_r^d(G) = \chi(G^2) \le r^2 + 1$ |
| `IncidenceChoosability/{Basic,Reductions}.lean`, `IncidenceChoosability.lean` | Multigraph incidences (`Incidence`, `IncidenceAdj`, `IsIncidenceChoosable`, `incidenceChoiceNumber`) and full proof of Theorem 4 (`thm:kang-park`, Kang & Park 2019) |
| `DiamondStructure.lean` | Rings and strings of diamonds, Observation 1 (`obs:ringX3leq5`), Proposition 2 (`prop:chi3Gleqchi3F`), and `triangleDiamondGraph` / `IsTriangleDiamondExpansion` |
| `DiamondStructure/{Local,Ring,PortContraction,BoundaryWalk,Expansion,Oum}.lean` | Proposition 3 (`prop:oum-extended`, extended Oum decomposition) and Corollary 6 (`cor:oum-bridgeless`) |
| `DiamondStructure/{Lifting,ClawFreeBound}.lean` | Diamond lifting from `0`-diamond multigraph expansions and Theorem 5 (`thm:clawfreeleq6`: $\chi_3^d(G) \le 6$ for claw-free cubic graphs, plus tightness) |
| `ExceptionalGraphs.lean` | Single-diamond insertion `insertDiamond`, the four exceptional graphs $C_3 \square K_2$, $X_{12}$, $X_{16}^1$, $X_{16}^2$ (pairwise non-isomorphic, $\chi_3^d = 6$), and Lemma 7 (`lem:small-diamond-insertions`) |
| `HamiltonianCubic/{BaseColorings,CycleProjection,SingleDiamondStep}.lean`, `HamiltonianCubic.lean` | Cycle projection onto `hamBaseGraph`, standard/consecutive/non-consecutive base $5$-colorings, iterated diamond splicing, and Theorem 8 (`thm:ham-clawfree`) |
| `CirculantDynamic.lean` | Circulant graphs $C_p(1, 3)$ (`circulantOneThree`), $(C_p(1, 3))^2 = C_p(1, 2, 3, 4, 6)$, and Theorems 9, 10, 11 (`thm:circulant-r2`, `thm:circulant-r3`, `thm:circulant-r4`) |

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition of $r$-dynamic coloring & $\chi_r^d(G)$ (`sections/intro.tex:8-15`) | `IsDynamicColoring`, `DynamicColorable`, `dynamicChromaticNumberENat`, `dynamicChromaticNumber` | Source assumes finite simple undirected $G$ and $r \ge 1$; Lean defines `IsDynamicColoring` universe-polymorphically on arbitrary `SimpleGraph V` and `r : ℕ` via `Set.encard` | Proper coloring $c$ with $\lvert c(N_G(v)) \rvert \ge \min\{r, d_G(v)\}$ for all $v$, and minimum number of colors $\chi_r^d(G)$ | `SimpleGraph`, `SimpleGraph.neighborSet`, `Set.encard`, `ENat.toNat` | Verified equivalence with `Finset.card` / `G.degree` via `isDynamicColoring_iff_finset`; inhabited on `completeGraph (Fin 4)` and `pathGraph 3` | `GENERALIZES` |
| Equation `(1)` `\label{eq:absolute-bounds}` (`sections/intro.tex:25-31`) | `dynamicChromaticNumberENat_hierarchy`, `dynamicChromaticNumber_hierarchy`, `dynamicChromaticNumber_one`, `dynamicChromaticNumber_mono`, `dynamicChromaticNumber_maxDegree_eq_square_chromaticNumber` | Source assumes finite simple graph $G$ (and $1 \le r \le \Delta(G)$ for intermediate steps); Lean requires `[Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]` and `1 ≤ r`, `r ≤ G.maxDegree` | $\chi(G) = \chi_1^d(G) \le \chi_r^d(G) \le \chi_{\Delta(G)}^d(G) = \chi(G^2)$ in both `ℕ∞` and `ℕ` | `SimpleGraph.chromaticNumber`, `SimpleGraph.maxDegree`, `SimpleGraph.square`, `dynamicChromaticNumber` | Checked including $\Delta(G) = 0$ and empty/edgeless graphs; separated on `pathGraph 3` (`dynamicChromaticNumber_pathGraph_three_separation`) | `FAITHFUL` |
| Equation `(2)` `\label{eq:regular-square}` (`sections/intro.tex:32-35`, `sections/remarks.tex:9-11`) | `IsRegularOfDegree.dynamicChromaticNumberENat_eq_square_chromaticNumber`, `IsRegularOfDegree.dynamicChromaticNumber_eq_square_chromaticNumber` | Source `intro.tex:32` writes "$d$-regular" for $\chi_r^d(G) = \chi(G^2)$ while `abstract.tex:7` and `remarks.tex:9-11` write "$r$-regular"; Lean requires `[G.LocallyFinite] (hreg : G.IsRegularOfDegree r)` | $\chi_r^d(G) = \chi(G^2)$ in both `ℕ∞` and `ℕ` | `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.square`, `SimpleGraph.chromaticNumber`, `dynamicChromaticNumber` | Documented in `## Formalization Notes` Item 1 with compiling counterexample `errata_regular_square_counterexample` on $C_{12}(1,3)$ ($d=4, r=3$) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Claw-free cubic $r = 2$ remark (`sections/intro.tex:125-129`) | `isDynamicColoring_two_iff_of_isClawFree_of_isRegularOfDegree_three`, `dynamicChromaticNumberENat_two_of_isClawFree_of_isRegularOfDegree_three`, `dynamicChromaticNumber_two_of_isClawFree_of_isRegularOfDegree_three` | Source assumes finite claw-free cubic graph $G$; Lean requires `[G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)` (no `Finite V` needed) | Every proper coloring is $2$-dynamic and $\chi_2^d(G) = \chi(G)$ | `SimpleGraph.IsClawFree`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.chromaticNumber`, `dynamicChromaticNumber` | Jointly inhabited on `completeGraph (Fin 4)` (`completeGraph_fin_four_witness`) | `GENERALIZES` |
| Observation 1 `\label{obs:ringX3leq5}` (`sections/cubic.tex:4-63`) | `diamondRingGraph`, `IsRingOfDiamonds`, `dynamicChromaticNumber_eq_four_of_isRingOfDiamonds`, `dynamicChromaticNumber_le_five_of_isRingOfDiamonds` | Source assumes $G$ is a ring of $m \ge 2$ diamonds; Lean requires `IsRingOfDiamonds G` ($\exists m \ge 2, G \simeq_g \text{diamondRingGraph } m$) | $\chi_3^d(G) = 4 \le 5$ | `SimpleGraph.diamondGraph`, `diamondRingGraph`, `IsRingOfDiamonds`, `dynamicChromaticNumber` | Exact value $\chi_3^d = 4$ proved for all $m \ge 2$ (`m % 3` cases); inhabited on `diamondRingGraph 3` | `FAITHFUL` |
| Proposition 2 `\label{prop:chi3Gleqchi3F}` (`sections/cubic.tex:64-126`) | `dynamicChromaticNumber_le_of_isObtainedByReplacingEdgeWithDiamonds`, `dynamicChromaticNumber_le_max_six_of_isObtainedByAddingDiamondString` | Source assumes $\Delta(F) = 3$ and either (1) $G$ replaces an edge $uv$ of $F$ with a string of diamonds or (2) $u, v$ are adjacent degree-$2$ vertices in $F$ with common neighbor $w$ joined by a nonempty diamond string; Lean matches part (1) via `F.maxDegree = 3` and `IsObtainedByReplacingEdgeWithDiamonds F G`, while part (2) (`dynamicChromaticNumber_le_max_six_of_isObtainedByAddingDiamondString`) drops `F.maxDegree = 3` and `F.degree u = F.degree v = 2` (taking `Finite V`, `F.Adj u v`, `F.Adj u w`, `F.Adj v w`, and `IsObtainedByAddingDiamondString F u v G`) | $\chi_3^d(G) \le \chi_3^d(F)$ for (1) edge replacement, and $\chi_3^d(G) \le \max\{\chi_3^d(F), 6\}$ for (2) joining $u$ and $v$ with a nonempty diamond string | `replaceEdgeWithDiamonds`, `addDiamondString`, `SimpleGraph.diamondGraph`, `SimpleGraph.maxDegree`, `dynamicChromaticNumber` | Part (1) allows $k \ge 0$ (`replaceEdgeWithDiamondsZeroIso`); part (2) enforces $1 \le k$ via `IsObtainedByAddingDiamondString` and `dynamicChromaticNumber_addDiamondString_le_max_six` without needing $\Delta(F) = 3$ or $d_F(u) = d_F(v) = 2$ | `GENERALIZES` (part (1) `FAITHFUL`, part (2) `GENERALIZES`) |
| Proposition 3 `\label{prop:oum-extended}` (`sections/cubic.tex:131-183`) | `connected_clawFree_cubic_structure` | Source assumes connected claw-free cubic graph $G$; Lean requires `[Finite V] {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)` | $G \simeq_g K_4$, or $G$ is a ring of diamonds, or $G$ is a `triangleDiamondGraph` expansion of a finite connected $3$-regular multigraph $H$ with `1 ≤ diamondCount e` on every loop | `SimpleGraph.Connected`, `SimpleGraph.IsClawFree`, `SimpleGraph.IsRegularOfDegree`, `Graph`, `Graph.Connected`, `Graph.degree`, `IsTriangleDiamondExpansion` | Proved from scratch via triangle-equivalence components and port contraction without external axioms | `FAITHFUL` |
| Theorem 4 `\label{thm:kang-park}` (`sections/cubic.tex:212-218`, citing Kang & Park 2019) | `isIncidenceChoosable_six_of_loopless_subcubic`, `incidenceChoiceNumber_le_six_of_loopless_subcubic`, `exists_incidenceColoring_fin_six` | Source assumes loopless subcubic multigraph $H$ (`\Delta(H) \le 3`); Lean requires `(H : Graph α β) [H.Loopless] [Finite E(H)] (hsub : ∀ v ∈ V(H), H.degree v ≤ 3)` | $\mathrm{ch}_i(H) \le 6$ (`IsIncidenceChoosable H 6` for arbitrary list assignments of size $\ge 6$) | `Graph`, `Graph.Loopless`, `Graph.degree`, `Incidence`, `IncidenceAdj`, `IsIncidenceChoosable`, `incidenceChoiceNumber` | Proved constructively under standard Lean axioms; tightness $\mathrm{ch}_i(\Theta_3) = 6$ verified on `banana` (`incidenceChoiceNumber_banana_fin_three`) | `FAITHFUL` |
| Theorem 5 `\label{thm:clawfreeleq6}` (`sections/cubic.tex:222-274`) | `dynamicChromaticNumber_le_six_of_isClawFree_of_isRegularOfDegree_three`, `chromaticNumber_square_le_six_of_isClawFree_of_isRegularOfDegree_three`, `exists_clawFree_cubic_dynamicChromaticNumber_eq_six` | Source assumes finite claw-free cubic graph $G$ (not necessarily connected); Lean requires `[Finite V] {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)` | $\chi_3^d(G) \le 6$ (and $\chi(G^2) \le 6$), and tightness witnessed by $C_3 \square K_2$ with $\chi_3^d = 6$ | `SimpleGraph.IsClawFree`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.square`, `triangularPrism`, `dynamicChromaticNumber` | Decomposes into connected components and applies Proposition 3, Theorem 4, and Proposition 2 loop/edge lifting | `FAITHFUL` |
| Corollary 6 `\label{cor:oum-bridgeless}` (`sections/cubic.tex:276-286`) | `connected_bridgeless_clawFree_cubic_structure` | Source assumes connected bridgeless claw-free cubic $G$ not $K_4$ and not a ring of diamonds; Lean requires `[Finite V] [G.LocallyFinite] G.Connected`, `∀ e, ¬ G.IsBridge e`, `G.IsClawFree`, `G.IsRegularOfDegree 3`, `¬ Nonempty (G ≃g ⊤)`, `¬ IsRingOfDiamonds G` | $G$ is a `triangleDiamondGraph` expansion of a finite connected loopless bridgeless $3$-regular multigraph $H$ | `SimpleGraph.IsBridge`, `Graph.Loopless`, `Graph.IsBridge`, `IsTriangleDiamondExpansion` | Proves both bridgelessness and looplessness of $H$ via walk projections and `degree = nonloopIncidenceCount + 2 * loopSet.ncard` | `FAITHFUL` |
| Exceptional graphs $C_3 \square K_2, X_{12}, X_{16}^1, X_{16}^2$ (`sections/cubic.tex:266-294, 461-463`) | `triangularPrism`, `graphX12`, `graphX16One`, `graphX16Two`, `dynamicChromaticNumber_triangularPrism`, `dynamicChromaticNumber_graphX12`, `dynamicChromaticNumber_graphX16One`, `dynamicChromaticNumber_graphX16Two`, `isEmpty_iso_exceptionalGraphs` | Explicit finite graphs defined in the paper | Each is Hamiltonian, claw-free, $3$-regular, has $\chi_3^d = 6$, and all four are pairwise non-isomorphic | `SimpleGraph.cycleGraph`, `SimpleGraph.boxProd`, `insertDiamond`, `SimpleGraph.IsHamiltonian` | All properties and pairwise non-isomorphism verified in Lean (`isEmpty_iso_graphX16One_graphX16Two` via common-neighbor pair invariant) | `FAITHFUL` |
| Lemma 7 `\label{lem:small-diamond-insertions}` (`sections/cubic.tex:296-303`, `sections/appendix.tex:9-50`) | `dynamicChromaticNumber_insertDiamond_triangularPrism_rung_le_five`, `dynamicChromaticNumber_insertTwoDiamonds_graphX12_series_le_five`, `dynamicChromaticNumber_insertTwoDiamonds_graphX12_distinct_le_five` | One diamond inserted into an inter-triangle edge of $C_3 \square K_2$, or two diamonds inserted (in series or on distinct edges) into inter-triangle edges of $X_{12}$ | $\chi_3^d(G) \le 5$ | `insertDiamond`, `triangularPrism`, `graphX12`, `graphX12InterEdges`, `dynamicChromaticNumber` | Covers all `3` rungs of $C_3 \square K_2$, all `6` series insertions on $X_{12}$, and all `30` ordered distinct pairs on $X_{12}$ | `FAITHFUL` |
| Theorem 8 `\label{thm:ham-clawfree}` (`sections/cubic.tex:307-620`) | `dynamicChromaticNumber_le_five_iff_of_isHamiltonian_of_isClawFree_of_isRegularOfDegree_three`, `chromaticNumber_square_le_five_iff_of_isHamiltonian_of_isClawFree_of_isRegularOfDegree_three` | Source assumes finite Hamiltonian claw-free cubic graph $G$; Lean requires `[Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] (hHam : G.IsHamiltonian) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)` | $\chi_3^d(G) \le 5$ (and $\chi(G^2) \le 5$) $\iff \neg \text{IsExceptionalHamClawFreeCubic } G$ ($G \not\simeq C_3 \square K_2, X_{12}, X_{16}^1, X_{16}^2$) | `SimpleGraph.IsHamiltonian`, `SimpleGraph.IsClawFree`, `SimpleGraph.IsRegularOfDegree`, `IsExceptionalHamClawFreeCubic`, `dynamicChromaticNumber` | Both directions proved in full; jointly inhabited on `diamondRingGraph 3` (`diamondRingGraph_three_witness`) and all four exceptional graphs | `FAITHFUL` |
| Circulant $4$-regularity & square identity (`sections/intro.tex:172-176`, `sections/4-dynamic-short.tex:17-24`) | `circulantOneThree`, `circulantSquare`, `isRegularOfDegree_four_circulantOneThree`, `square_circulantOneThree` | Source states $C_p(1,3)$ is $4$-regular for $p \ge 12$ and $C_p^2(1,3) = C_p(1,2,3,4,6)$; Lean proves $4$-regularity for $p \ge 7$ and $C_p^2(1,3) = C_p(1,2,3,4,6)$ for $p \ge 4$ | `circulantOneThree p` is `4`-regular and `(circulantOneThree p).square = circulantSquare p` | `SimpleGraph.circulantGraph`, `ZMod`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.square` | Built directly on `SimpleGraph.circulantGraph ({1, 3} : Set (ZMod p))` | `GENERALIZES` |
| Theorem 9 `\label{thm:circulant-r2}` (`sections/2-dynamic-short.tex:7-84`) | `dynamicChromaticNumber_circulantOneThree_two` | $p \ge 6$ (`{p : ℕ} (hp : 6 ≤ p)`) | $\chi_2^d(C_p(1, 3)) = 3$ if $9 \mid p$, else $4$ | `circulantOneThree`, `dynamicChromaticNumber` | Both periodic $3$-coloring for $9 \mid p$, $4$-colorings for $p \bmod 4$, and $9 \mid p$ necessity proved | `FAITHFUL` |
| Theorem 10 `\label{thm:circulant-r3}` (`sections/3-dynamic-short.tex:3-94`) | `dynamicChromaticNumber_circulantOneThree_three` | $p \ge 12$ (`{p : ℕ} (hp : 12 ≤ p)`) | $\chi_3^d(C_p(1, 3)) = 4$ if $12 \mid p$, else $5$ | `circulantOneThree`, `dynamicChromaticNumber` | Both periodic $4$-coloring for $12 \mid p$, $5$-colorings for $p \bmod 5$, and $12 \mid p$ necessity proved | `FAITHFUL` |
| Theorem 11 `\label{thm:circulant-r4}` (`sections/4-dynamic-short.tex:3-113`, `sections/intro.tex:160-176`) | `dynamicChromaticNumber_circulantOneThree_four`, `chromaticNumber_circulantSquare`, `chromaticNumber_square_circulantOneThree` | $p \ge 12$ (`{p : ℕ} (hp : 12 ≤ p)`) | $\chi_4^d(C_p(1, 3)) = \chi(C_p^2(1, 3)) = 5$ if $5 \mid p$, $8$ if $p = 16$, $7$ if $p \in \{13,14,19,21,26,31\}$, else $6$ | `circulantOneThree`, `circulantSquare`, `SimpleGraph.square`, `SimpleGraph.chromaticNumber`, `dynamicChromaticNumber` | Proves gap/independence lower bounds ($\alpha \le \lfloor p/5 \rfloor$, $\alpha \le q-1$ for $p = 5q+1$) and all periodic/exceptional colorings | `FAITHFUL` |
| Concluding $r$-regular and cubic bounds (`sections/remarks.tex:9-19`) | `IsRegularOfDegree.dynamicChromaticNumber_bounds`, `IsRegularOfDegree.dynamicChromaticNumber_three_bounds`, `degree_square_le_of_forall_degree_le` | Finite nonempty $r$-regular graph $G$ (`[Finite V] [Nonempty V] [G.LocallyFinite] (hreg : G.IsRegularOfDegree r)`) | $r + 1 \le \chi_r^d(G) = \chi(G^2) \le r^2 + 1$, and $4 \le \chi_3^d(G) \le 10$ for $r = 3$ | `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.square`, `dynamicChromaticNumber` | Verified on `completeGraph (Fin 4)` ($\chi_3^d = 4$) and `triangularPrism` ($\chi_3^d = 6$) | `FAITHFUL` |
