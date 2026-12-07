# Time-Resolved Edge Flux on the SU(3) Triangle (`arXiv:2608.22664v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source**: `TREF_SU3_Ariunbold_Vaidy_Arxiv.tex` (`arXiv:2608.22664v1`)

### Note

None. Every mathematical definition, proposition, lemma, theorem, corollary, structural
fingerprint in Table 1, and interior reflection tie in `arXiv:2608.22664v1` formalized faithfully
with no statement discrepancies requiring repair.

### Formalization Notes (Standing Paper Conventions Made Explicit)

For completeness, the following standing domain conventions implicit in the source prose are made
explicit in the Lean signatures:

1. **Nonempty ensemble ($N \ge 1$) for linear-depth weight necessity (`sec:leveling`)**:
   At $N = 0$, the decay graph has only the single state $\lvert 0,0,0\rangle$ and zero directed
   edges, so any weight vector $c$ vacuously uniformly levels the graph. Consequently,
   `isUniformlyLeveled_linearDepth_iff` records the explicit hypothesis `N ≥ 1` for the necessity
   direction `c m = c n + 1`.
2. **Positive single-atom decay rates (`sec:states`, `sec:fingerprints`)**:
   Stationary kernel dimensions (`1` for Ladder and Vee, `N + 1` for $\Lambda$) require strictly
   positive single-atom channel rates $0 < \Gamma_{nm}$ on open channels (matching the paper's
   standing definition of $E$ as edges with positive rate).
3. **Initial populations outside the physical source (`thm:batemanDAG`)**:
   The initial condition $P_s(0) = 1$ at the source state carries the standing probability
   normalization $P_u(0) = 0$ for all $u \neq s$, made explicit in `dag_bateman_solution` and
   `su3_masterEq_eq_bateman`.
4. **Boundary palindrome pairing domain (`lem:palindrome`, `cor:degeneracy`)**:
   Along a single-channel boundary edge $L_{ab}$ with $q_a + q_b = N$, the absorbing endpoint
   $q_a = 0$ has $r(0) = 0$ and maps outside $\{0, \dots, N\}$ under $q_a \mapsto N + 1 - q_a$.
   The reflection symmetry `totalExitRate_boundary_palindrome` operates on $1 \le q_a \le N$,
   producing $\lfloor N/2 \rfloor$ distinct equal-rate pairs for $N \ge 2$.

## Source & Attribution

- **Title**: *Time-Resolved Edge Flux on the SU(3) Triangle: A Cooperative-Decay Graph Framework with Exact Bateman Solutions*
- **Author(s)**: Gombojav O Ariunbold, Vaidyanathan Sivaraman
- **Copyright**: Copyright © 2026 Gombojav O Ariunbold, Vaidyanathan Sivaraman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22664 (`arXiv:2608.22664v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and
Table 1 structural fingerprints in `TREF_SU3_Ariunbold_Vaidy_Arxiv.tex`
(`arXiv:2608.22664v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms and zero `sorry`s.

Purely numerical extended-precision ODE integration comparisons reported in Section 4 and the Data
availability section (e.g., 120-digit propagation vs. closed form up to $N = 50$) are outside
the symbolic scope of deductive formalization, while exact symbolic verification of the closed-form
Bateman ODE solution is proved universally for all $N$, all rate parameters $\Gamma$, and all
initial conditions, together with an explicit single-atom ($N = 1$) analytical cross-check and
general secular-degeneracy witnesses.

General directed-graph foundations developed alongside this formalization are placed in the
reusable library modules `PaperLib.Combinatorics.Digraph.DepthLeveled` (depth functions,
uniform leveling, lower-triangular rate generators, spectra, stationary kernel dimensions, and
master-equation flux conservation) and `PaperLib.Combinatorics.Digraph.BatemanSolver`
(polynomial-exponential integrals and the generalized degeneracy-free Bateman solver on finite DAGs).

## Module Overview

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2608_22664.Lattice` | Sections 2.1, 2.2, 2.6, 2.7, Table 1 | `LatticeState`, `card_latticeState`, `Topology`, `channelRate`, `stepState`, `predState`, `topologicalDecayDigraph`, `decayDigraph`, `card_channelEdges`, `linearDepth`, `isUniformlyLeveled_linearDepth_iff`, `topologyDepth`, `isUniformlyLeveled_topologicalDecayDigraph`, `totalExitRate`, `card_absorbing_*`, `finrank_ker_generatorMatrix_*` |
| `Papers.arxiv_2608_22664.FluxDynamics` | Sections 2.1–2.5 | `edgeFlux`, `inEdgeFlux`, `masterEqRhs`, `IsMasterEquationSol`, `exact_flux_conservation`, `prob_conservation`, `channelIntegratedFlux`, `totalCooperativeRate`, `radiatedIntensity`, `depth_descent_identity_of_isUniformlyLeveled`, `depth_descent_identity`, `energy_weighted_descent_identity`, `radiatedIntensity_eq_agarwal_sum`, `singleAtomLadderTrajectory_isMasterEquationSol` |
| `Papers.arxiv_2608_22664.PathwayEncoding` | Section 3.4 | `CompletePath`, `completePathEquiv`, `instFintypeCompletePath`, `chanOfBool`, `stepBool`, `walkToBools`, `boolsToWalk`, `castBoolsToWalk`, `finsetPathEquiv` |
| `Papers.arxiv_2608_22664.DecayPathways` | Section 3.4, Table 1 | `ladderCompletePathEquivDyckWord`, `card_completePaths_ladder`, `card_completePaths_ladder_centralBinom`, `card_completePaths_lambda_darkState`, `card_completePaths_lambda`, `card_completePaths_vee` |
| `Papers.arxiv_2608_22664.SpectralStructure` | Sections 3.1, 3.5, Table 1 | `su3Generator`, `su3Generator_isLowerTriangular`, `su3Generator_charpoly`, `su3Generator_spectrum`, `su3Generator_hasEigenvalue_iff`, `boundaryState`, `outChannels`, `IsPalindromePair`, `totalExitRate_boundary_eq`, `totalExitRate_boundary_palindrome`, `palindromePairs_*`, `ladderPalindromePair_dvd_charpoly`, `veePalindromePair_dvd_charpoly`, `lambda_source_interior_tie`, `lambda_interRow_reflection_tie`, `vee_dickeShell_reflection_tie` |
| `Papers.arxiv_2608_22664.BatemanRecursion` | Sections 3.2, 3.3, 4 | `dag_bateman_solution`, `polyExpIntegral_closedForm`, `batemanGen_closedForm`, `su3BatemanPoly`, `su3BatemanSol`, `su3_masterEq_eq_bateman`, `su3_masterEq_eq_bateman_{ladder,lambda,vee}`, `su3BatemanSol_isMasterEquationSol`, `ladder_parents_filter`, `lambda_parents_filter`, `vee_parents_filter`, `ladder_boundary_palindrome_ancestorRateMult_ge_two`, `lambda_source_partner_ancestorRateMult_ge_two`, `singleAtomLadderTrajectory_eq_su3BatemanSol` |
