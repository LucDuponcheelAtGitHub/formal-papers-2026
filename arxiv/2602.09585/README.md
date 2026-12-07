# Lean 4 Formalization of `arXiv:2602.09585v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record eight mathematical statements or definitions in the compiled source of
`arXiv:2602.09585v1` (*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line
Graphs"* by Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay) where the literal text omits a side
condition or reverses an inequality/relation. For each item below, both a verified Lean 4
counterexample to the literal formulation and the amended theorem are proved under standard Lean
axioms inside `namespace Papers.arxiv_2602_09585`.

1. **Prisner's Eulerian monotonicity omits the non-path hypothesis** (`Source_Files/Introduction.tex:19-23`).
   - *Literal claim*: If some iterated line graph `L^t(G)` of a connected graph `G` is Eulerian,
     then `L^r(G)` is Eulerian for all `r ≥ t`.
   - *Counterexample*: For `G = P_2` (`SimpleGraph.pathGraph 2`), `L^1(P_2) ≃ P_1` has an Eulerian
     circuit, whereas `L^2(P_2)` has an empty vertex set and is not connected (`counterexample_prisner_mono_path`
     in `Preliminaries.lean`).
   - *Repair*: Requiring `¬ IsPathGraph G` restores monotonicity for all `r ≥ t`
     (`prisner_eulerian_mono` in `Preliminaries.lean`).

2. **Trailing-path characterization omits the non-path hypothesis** (`Source_Files/Euler_trail.tex:244-251`).
   - *Literal claim*: Whenever `G` has an Euler path, `L(G)` has an Euler path if and only if
     either `G` has two trailing paths or its two odd-degree vertices are adjacent of degrees `1`
     and `3` (note line 257 of the proof explicitly invokes non-isomorphism to a path).
   - *Counterexample*: For `G = P_3` (`SimpleGraph.pathGraph 3`), both `P_3` and `L(P_3) ≃ P_2`
     have Euler paths, yet `P_3` has zero trailing paths and maximum degree `2`
     (`counterexample_trail_path_pathGraph_three` in `TrailingPath.lean`).
   - *Repair*: Requiring `¬ IsPathGraph G` makes both directions exact (`theorem_trail_path` in
     `TrailingPath.lean`).

3. **Algorithm `LGEPI` omits the path-graph branch** (`Source_Files/Euler_trail.tex:330-358`).
   - *Literal algorithm*: When `G ≠ EG_0`, Algorithm 1 returns at most subsets of `{0, 1, 2, 3}`
     unless `L^2(G)` has two trailing paths of length `≥ 1`.
   - *Counterexample*: For `G = P_6` (`SimpleGraph.pathGraph 6`), `L^4(P_6) ≃ P_2` has an Euler
     path, yet `L^2(P_6) ≃ P_4` has maximum degree `2` and zero trailing paths, so the literal
     algorithm output omits `4` (`counterexample_alg_lgepi_pathGraph_six` in `LgepiAlgorithm.lean`).
   - *Repair*: Adding the initial path check returning `{0, ..., |V(G)| - 2}` when `isPathBool G`
     yields exactness for all finite connected graphs (`lgepiAlgRun`, `lgepiAlg`, and
     `theorem_alg_lgepi_correct` in `LgepiAlgorithm.lean`).

4. **Degree growth constant proposition omits the non-path hypothesis** (`Source_Files/Maximum_degree.tex:64-66`).
   - *Literal claim*: For every connected graph `G`, there exists a unique rational `c'` such that
     `Δ(L^k(G)) = c' · 2^{k-4} + 2` for all `k ≥ MDGPI(G) + 1`.
   - *Counterexample*: `P_3` (`SimpleGraph.pathGraph 3`) is connected, yet `Δ(L^k(P_3)) = 0` for
     all `k ≥ 2`, so no rational `c'` satisfies `Δ(L^k(P_3)) = c' · 2^{k-4} + 2` for all
     sufficiently large `k` (`counterexample_dgc_pathGraph_three` in `MaxDegreeBounds.lean`).
   - *Repair*: Adding `¬ IsPathGraph G` gives the unique existence theorem (`proposition_dgc` in
     `MaxDegreeBounds.lean`).

5. **Order inequality reversed in `G₁ ≤_{a,b} G₂` and `Comp1` proof** (`Source_Files/Maximum_degree.tex:81-95`; repeated at `Source_Files/Maximum_degree.tex:100`).
   - *Literal definition*: Line 82 defines `G_1 ≤_{a,b} G_2` with `a ≤ b` and `L^a(G_1) ⊆ L^b(G_2)`
     (and line 100 repeats `a ≤ b`), whereas the proof at line 92 uses `x ≥ y` (`b ≤ a`).
   - *Counterexample*: Under the literal `x ≤ y` condition (`IterContainedLe`), `CP_4 ≤_{0,1} G_1`
     holds (`CP_4 ≃ L(G_1)` and `0 ≤ 1`), yet `¬ MaxDegLeFrom (cpGraph 4) g1Graph 0` and
     `dgc(G_1) = 3 < 6 = dgc(CP_4)` (`counterexample_comp1_literal` in `MaxDegreeLocalBounds.lean`).
   - *Repair*: Using `y ≤ x` (`IterContainedGe`) yields `MaxDegLeFrom G₁ G₂ x` and
     `dgc G₁ ≤ dgc G₂` (`lemma_comp1` and `observation_r2_to_dgc` in `MaxDegreeBounds.lean`).

6. **Equality instead of inequality in `Deg3to3deg2`** (`Source_Files/Maximum_degree.tex:160-162`).
   - *Literal claim*: Under `d_G(v) ≥ 3` and `d_G(v_1), d_G(v_2), d_G(v_3) ≥ 2` with
     `vv_1, vv_2, vv_3 ∈ E(G)`, the statement writes `Δ(L^k(G)) = 8 · 2^{k-4} + 2` for all `k ≥ 1`,
     whereas the proof at line 165 derives `≥`.
   - *Counterexample*: `K_4` (`⊤ : SimpleGraph (Fin 4)`) is prolific and satisfies the hypotheses,
     yet `Δ(L^1(K_4)) = 4 ≠ 3 = 8 · 2^{1-4} + 2` (`counterexample_deg3_to_3deg2_literal` in
     `MaxDegreeLocalBounds.lean`).
   - *Repair*: Replacing `=` with `≥` holds for all `k ≥ 1` (`lemma_deg3_to_3deg2` in
     `MaxDegreeLocalBounds.lean`).

7. **Missing adjacency hypothesis in `Deg3toDeg3`** (`Source_Files/Maximum_degree.tex:168-170`).
   - *Literal claim*: For `G ∈ 𝒢` with vertices `v_1, v_2` satisfying `d_G(v_1), d_G(v_2) ≥ 3`,
     the statement omits `v_1 v_2 ∈ E(G)` (which is used in line 174 of the proof).
   - *Counterexample*: `g4Graph` is prolific and has two distinct non-adjacent vertices `1, 2` of
     degree `3`, yet `Δ(L^3(G_4)) = 5 < 6` and `dgc(G_4) = 6 < 8`
     (`counterexample_deg3_to_deg3_literal` in `MaxDegreeLocalBounds.lean`).
   - *Repair*: Adding `G.Adj v₁ v₂` yields `8 · 2^{k-4} + 2 ≤ Δ(L^k(G))` for all `k ≥ 2` and
     `8 ≤ dgc G` (`lemma_deg3_to_deg3` in `MaxDegreeLocalBounds.lean`).

8. **Omitted `G ∈ 𝒢` and `Δ(G) ≤ 3` conditions in `def:H_4`** (`Source_Files/Maximum_degree.tex:327-329`).
   - *Literal definition*: `ℋ_4'` requires a path/cycle core `H̃`, pendant neighbors in `H̃`, and
     pairwise distance `≥ 3` between degree-`3` vertices, omitting membership in `𝒢` (`IsProlific G`)
     and `Δ(G) ≤ 3`.
   - *Counterexamples*: Under the literal predicate `IsInH4PrimeLiteral`, the path `P_4` satisfies
     `IsInH4PrimeLiteral` outside `𝒢₁ ∪ 𝒢₂ ∪ {G₃}` yet is not prolific and has
     `Δ(L^3(P_4)) = 0 ≠ 5`, while the prolific star `K_{1,4}` satisfies `IsInH4PrimeLiteral`
     (taking `H̃` to be the center vertex) yet `8 ≤ dgc(K_{1,4}) ≠ 6` (`counterexample_h4_literal`
     in `MaxDegreeClassification.lean`).
   - *Repair*: Requiring `IsProlific G` and `G.maxDegree ≤ 3` in `IsInH4Prime` makes every
     `H ∈ ℋ₄` satisfy `Δ(L^3(H)) = 5` and `dgc(H) = 6` (`claim_h4_delta_triangle3` in
     `MaxDegreeFamilies.lean` and `theorem_g4_min` in `MaxDegreeClassification.lean`).

## Source & Attribution

- **Title**: *On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs*
- **Author(s)**: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay
- **Copyright**: Copyright © 2026 Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09585 (`arXiv:2602.09585v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: 100% of compiled definitions, constructions, lemmas, propositions, observations, claims, theorems, corollaries, and the computable `O(n^2 m)` `LGEPI` algorithm/complexity bounds in the source archive (`abstract.tex`, `Introduction.tex`, `Euler_trail.tex`, and `Maximum_degree.tex`; `conclusion.tex` contains open questions only, and `\appendix` is commented out in the compiled TeX).
- **Namespace**: Every declaration in `Papers/arxiv_2602_09585/` resides strictly inside `namespace Papers.arxiv_2602_09585`.
- **Canonical upstream carriers**: Built directly over `Mathlib.Combinatorics.SimpleGraph.*` (`CycleGraph`, `Hamiltonian`, `LineGraph`, `Metric`, `Star`, `Trails`, `DegreeSum`), `TauCeti.Combinatorics.SimpleGraph.PathGraph`, and shared `PaperLib` modules (`QuasiLine`, `TreeGluing`, `Eulerian`, `Chordal.LineGraphTree`).
- **Formalization notes**: Eight compiled statements/definitions in `arXiv:2602.09585v1` require mild hypotheses or minor corrections to hold as stated; all eight literal formulations have verified counterexamples and amended statements documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers.arxiv_2602_09585`](Papers/arxiv_2602_09585/) | Root export importing all 15 modules |
| [`Defs`](Papers/arxiv_2602_09585/Defs.lean) | `iterVerts`, `iterLineGraph`, path/cycle/claw/star families, `IsEulerianCircuitGraph`, `HasEulerPath`, `oddVertices`, `evenVertices`, `IsCriticalEdge`, `IsTrailingPath`, `IsProlific`, `SatisfiesMDGP`, `mdgpi`, `HasDeltaCycle`, `HasDeltaTriangle`, `dgc`, `MaxDegLeFrom`, `IterContainedGe`, `IterContainedLe` |
| [`ConcreteGraphs`](Papers/arxiv_2602_09585/ConcreteGraphs.lean) | Concrete finite graphs and families: `eg0Graph`, `cpGraph`, `g1Graph`, `g21Graph`, `g22Graph`, `g3Graph`, `g4Graph`, `IsInG1`, `IsInG2`, `IsInG3`, `IsInH4Prime`, `IsInH4`, `IsInG4`, `hsGraph`, `g4PrimeGraph`, `g4DoublePrimeGraph`, `lnGraph` |
| [`Preliminaries`](Papers/arxiv_2602_09585/Preliminaries.lean) | `Deguv` (`proposition_degree_lineGraph_edge`), `subindsub` (`proposition_subgraph_lineGraph_indContained`), Prisner's Eulerian characterization (`proposition_prisner`, `prisner_eulerian_mono`, `counterexample_prisner_mono_path`), Whitney's isomorphism theorem (`proposition_whitney_lineGraph_iso`) |
| [`EventuallyHamiltonianTools`](Papers/arxiv_2602_09585/EventuallyHamiltonianTools.lean) | Dominating closed trails, Harary–Nash-Williams reduction, branch-set/tree reductions for iterated line graphs |
| [`EventuallyHamiltonianCliqueCycle`](Papers/arxiv_2602_09585/EventuallyHamiltonianCliqueCycle.lean) | Loop-bridge pair construction and two-step Hamiltonicity for clique-cycle structures |
| [`EventuallyHamiltonian`](Papers/arxiv_2602_09585/EventuallyHamiltonian.lean) | Chartrand–Wall eventual Hamiltonicity (`proposition_eventually_hamiltonian`: `L^k(G)` Hamiltonian for all `k ≥ n - 3` when `G` is connected and not a path) |
| [`EulerPath`](Papers/arxiv_2602_09585/EulerPath.lean) | `prop:two-odd`, `obs:odd-critical`, `obs:critical-and-non-critical`, `lemma:always-critical`, `lem:claw-critical`, `obs:4-ov`, `lem:share-odd`, `lem:share-even`, `lem:matching-edges`, and `thm:euler-EG1` (`theorem_euler_eg0`) |
| [`TrailingPath`](Papers/arxiv_2602_09585/TrailingPath.lean) | `def:trailing-path`, `thm:trail-path` (`theorem_trail_path`, `claim_trailing_paths_0_to_l_sub_1`, `claim_trailing_paths_l_and_beyond`), `obs:eg0` (`observation_eg0_eulerPath_iff`), `isPathGraph_of_isPathGraph_lineGraph`, plus `P_3` counterexample |
| [`LgepiAlgorithm`](Papers/arxiv_2602_09585/LgepiAlgorithm.lean) | Computable `LGEPI` procedure `lgepiAlgRun`, exactness and `O(n^2 m)` step bound (`theorem_alg_lgepi_correct`, `theorem_alg_lgepi_steps`, `theorem_alg_lgepi`), `P_6` counterexample (`counterexample_alg_lgepi_pathGraph_six`), and `corollary_eulerPath_eventually_false` |
| [`MaxDegreeTools`](Papers/arxiv_2602_09585/MaxDegreeTools.lean) | MDGP degree formulas (`observation_mdgp_formula`, `theorem_mdgpi_le_of_hasDeltaCycle`, `observation_direct_formula`), `lemma_delta_or_more_triangle`, and Hartke–Higgins finiteness of `MDGPI` (`exists_hasDeltaCycle_of_isProlific`, `exists_isMDGPIndexBound_of_not_isPathGraph`) |
| [`MaxDegreeBounds`](Papers/arxiv_2602_09585/MaxDegreeBounds.lean) | `prop:dgc` (`proposition_dgc`), monotonicity (`observation_r1_to_dgc`, `lemma_comp1`, `observation_r2_to_dgc`), and `LongDeltaPath` (`lemma_long_delta_path`) |
| [`MaxDegreeLocalBounds`](Papers/arxiv_2602_09585/MaxDegreeLocalBounds.lean) | `dgc_cpGraph`, `lemma_cyc_pen`, `lemma_deg4_above`, `lemma_deg3_to_3deg2`, `lemma_deg3_to_deg3`, `g4Graph_dgc`, and literal counterexamples |
| [`MaxDegreeMinima`](Papers/arxiv_2602_09585/MaxDegreeMinima.lean) | First three minima `c₁ = 3` (`lemma_g1_min`, `min_dgc_eq_three`), `c₂ = 4` (`lemma_g2_min`, `min_dgc_diff_g1_eq_four`), `c₃ = 11/2` (`lemma_g3_min`, `min_dgc_diff_g1_g2_eq`), and `theorem_g1_char`, `theorem_g2_char` |
| [`MaxDegreeFamilies`](Papers/arxiv_2602_09585/MaxDegreeFamilies.lean) | `hsGraph_dgc`, `g4PrimeGraph_dgc`, `g4DoublePrimeGraph_dgc`, uniform `dgc(H) = 6` on `ℋ₄` (`claim_h4_delta_triangle3`), and the infinite family `L_n` with `7 < dgc(L_n) < 8` (`theorem_infcases`) |
| [`MaxDegreeClassification`](Papers/arxiv_2602_09585/MaxDegreeClassification.lean) | `claim_ge7` (`clm:ge7`), `theorem_g4_min` (`G4M`, `c₄ = 6`), `theorem_g3_char`, `theorem_g4_char`, `theorem_g3_g4_char` (`thm:G3`), `no_dgc_strictly_between_six_and_seven`, `theorem_c5_min` (`c₅ = 7`), and `counterexample_h4_literal` |

## Theorem Correspondence Index

| Compiled TeX Item | Formalized Lean Declaration | Module |
| --- | --- | --- |
| `Introduction.tex:19-21` (Prisner) | `proposition_prisner`, `prisner_eulerian_mono` | `Preliminaries.lean` |
| `prop:eventually-hamiltonian` | `proposition_eventually_hamiltonian` | `EventuallyHamiltonian.lean` |
| `Deguv` | `proposition_degree_lineGraph_edge` | `Preliminaries.lean` |
| `subindsub` | `proposition_subgraph_lineGraph_indContained` | `Preliminaries.lean` |
| `Introduction.tex:79-81` (Whitney) | `proposition_whitney_lineGraph_iso` | `Preliminaries.lean` |
| `prop:two-odd` | `proposition_hasEulerPath_iff_two_odd` | `EulerPath.lean` |
| `obs:odd-critical` | `observation_odd_degree_lineGraph_iff_critical` | `EulerPath.lean` |
| `obs:critical-and-non-critical` | `observation_critical_and_nonCritical_adj` | `EulerPath.lean` |
| `lemma:always-critical` | `lemma_always_critical` | `EulerPath.lean` |
| `lem:claw-critical` | `lemma_claw_critical` | `EulerPath.lean` |
| `obs:4-ov` | `observation_four_oddVertices_of_not_hasEulerPath_lineGraph` | `EulerPath.lean` |
| `lem:share-odd`, `lem:share-even`, `lem:matching-edges` | `lemma_share_odd`, `lemma_share_even`, `lemma_matching_edges` | `EulerPath.lean` |
| `thm:euler-EG1` | `theorem_euler_eg0` | `EulerPath.lean` |
| `def:trailing-path` | `IsTrailingPath`, `TrailingPath` | `Defs.lean` |
| `thm:trail-path`, `clm:0-to-l-1` | `theorem_trail_path`, `claim_trailing_paths_0_to_l_sub_1`, `claim_trailing_paths_l_and_beyond` | `TrailingPath.lean` |
| `obs:eg0` | `observation_eg0_eulerPath_iff` | `TrailingPath.lean` |
| `thm:alg-LGEPD`, `alg:LGEPI`, cutoff | `lgepiAlgRun`, `theorem_alg_lgepi`, `corollary_eulerPath_eventually_false` | `LgepiAlgorithm.lean` |
| `def:MDGPI`, `Formula` | `mdgpi`, `observation_mdgp_formula` | `Defs.lean`, `MaxDegreeTools.lean` |
| `MDGPIDeltaCycle`, `DirectFormula`, `lem:DeltaOrMoreTriangle` | `theorem_mdgpi_le_of_hasDeltaCycle`, `observation_direct_formula`, `lemma_delta_or_more_triangle` | `MaxDegreeTools.lean` |
| Hartke–Higgins finiteness of `MDGPI` | `exists_isMDGPIndexBound_of_not_isPathGraph` | `MaxDegreeTools.lean` |
| `prop:dgc` | `proposition_dgc` | `MaxDegreeBounds.lean` |
| `obs:r1todgc`, `Comp1`, `obs:r2todgc` | `observation_r1_to_dgc`, `lemma_comp1`, `observation_r2_to_dgc` | `MaxDegreeBounds.lean` |
| `LongDeltaPath` | `lemma_long_delta_path` | `MaxDegreeBounds.lean` |
| `CycPen`, `Deg4Above`, `Deg3to3deg2`, `Deg3toDeg3` | `lemma_cyc_pen`, `lemma_deg4_above`, `lemma_deg3_to_3deg2`, `lemma_deg3_to_deg3` | `MaxDegreeLocalBounds.lean` |
| `G1M`, `G2M`, `𝒢₁` char, `G3M`, `G2G` | `lemma_g1_min`, `min_dgc_eq_three`, `lemma_g2_min`, `min_dgc_diff_g1_eq_four`, `theorem_g1_char`, `lemma_g3_min`, `min_dgc_diff_g1_g2_eq`, `theorem_g2_char` | `MaxDegreeMinima.lean` |
| `def:H_4`, `ℋ₄` claim (`Δ(L³(G)) = 5`) | `IsInH4Prime`, `IsInH4`, `claim_h4_delta_triangle3` | `ConcreteGraphs.lean`, `MaxDegreeFamilies.lean` |
| `clm:ge7`, `G4M`, `thm:G3`, `c₅ = 7` | `claim_ge7`, `theorem_g4_min`, `theorem_g3_g4_char`, `no_dgc_strictly_between_six_and_seven`, `theorem_c5_min` | `MaxDegreeClassification.lean` |
| `infcases` | `theorem_infcases` | `MaxDegreeFamilies.lean` |

## Verification

Build the full paper export and verify zero custom axioms with:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2602_09585'
```
