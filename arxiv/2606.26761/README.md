# Maximum Forest Number of General Bipartite Graphs: Structural and Complexity Results

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.26761v1`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Maximum Forest Number of General Bipartite Graphs: Structural and Complexity Results*
- **Author**: Daniel Iľkovič
- **Copyright**: Copyright © 2026 Daniel Iľkovič (retained under the Creative Commons Attribution
  4.0 International license)
- **Source**: https://arxiv.org/abs/2606.26761 (`arXiv:2606.26761v1`, 2026-06-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available"
  basis without warranties of any kind, as set forth in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: All Lean 4 modules (`Papers/arxiv_2606_26761.lean` and
  `Papers/arxiv_2606_26761/*.lean`), together with `README.md`, constitute an
  AI-generated formalization adapted from the source preprint `arXiv:2606.26761v1` by translating
  the paper's mathematical definitions, statements, reductions, and proofs into Lean 4. No
  endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

Every mathematical definition, theorem, reduction, and corollary in the compiled LaTeX source
`main2.tex` (`arXiv:2606.26761v1`) is formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with the forbidden-induced-subgraph
non-existence corollary in Section 5 explicitly conditional on the open complexity conjecture
`¬ Computability.PEqNP` ($\mathrm{P} \ne \mathrm{NP}$):

1. **Exact closed-form maximum forest number under Ore-type conditions (Section 3, first theorem)**:
   For $2 \le m \le n$ and $2 \le d \le 2m$, let $\mathcal{B}_{m,n,d}$
   (`Papers.arxiv_2606_26761.bipartiteOreFamily m n d`) denote the family of simple bipartite
   graphs $B = (X, Y)$ on $\mathrm{Fin}\,m \oplus \mathrm{Fin}\,n$ satisfying the same-side Ore
   degree-sum bound $\sigma_2(B) \ge d$ (`Papers.arxiv_2606_26761.bipartiteOreSigma2`). We prove
   under standard Lean axioms that $\max_{B \in \mathcal{B}_{m,n,d}} f(B)$ equals the closed-form
   discrete hyperbolic expression `Papers.arxiv_2606_26761.maxForestNumOre m n d`
   (`Papers.arxiv_2606_26761.isGreatest_forestNum_bipartiteOreFamily`,
   `Papers.arxiv_2606_26761.sSup_forestNum_bipartiteOreFamily`, and the type-polymorphic version
   `Papers.arxiv_2606_26761.isGreatest_forestNum_isBipartiteWith_bipartiteOreSigma2`), maximizing
   $l + \min(n, r_1(l), r_2(l))$ against $n + 1$ over the at-most-six-element candidate set
   $\mathcal{L} = \{2, m, \alpha + 2, l_n, \lfloor l_0 \rfloor, \lceil l_0 \rceil\} \cap [2, m]$.
2. **$\mathrm{NP}$-completeness on balanced bipartite graphs (Section 3, second theorem)**:
   Over `SimpleGraph.FinGraph` with row-major adjacency-matrix encoding
   `SimpleGraph.encodeFinGraph` (as well as on the balanced-bipartite subtype
   `Papers.arxiv_2606_26761.BalancedBipartiteFinGraph` under
   `Papers.arxiv_2606_26761.encodeBalancedBipartiteFinGraph`), deciding whether a balanced
   bipartite graph $B$ on $2n$ vertices (`Papers.arxiv_2606_26761.IsBalancedBipartiteFinGraph`)
   satisfies $f(B) \ge n + 2$ (`Papers.arxiv_2606_26761.balancedBipartiteForestLanguage` and
   `Papers.arxiv_2606_26761.balancedBipartiteSubtypeForestLanguage`) is $\mathrm{NP}$-complete
   (`Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteForestLanguage` and
   `Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteSubtypeForestLanguage`), proved under
   standard Lean axioms on top of Mathlib's multi-stack Turing machine model (`Turing.FinTM2`) via
   polynomial-time preprocessing (`Papers.arxiv_2606_26761.normalizeIndependentSet`),
   deterministic leaf-peeling induced-forest verification
   (`Papers.arxiv_2606_26761.decideInducedAcyclicBool`), and the edge-copy multiplier reduction
   `Papers.arxiv_2606_26761.misToBalancedBipartite` ($M = v^2$, $n = M e + K - 1$) from Maximum
   Independent Set.
3. **Impossibility of finite forbidden-induced-subgraph characterizations (Section 5,
   Conclusions)**:
   Every graph property defined by avoiding a finite list `ℋ : List SimpleGraph.FinGraph` of
   induced subgraphs is decidable in deterministic polynomial time
   (`Papers.arxiv_2606_26761.inP_forbiddenInducedSubgraphs`). Consequently, any finite forbidden
   induced subgraph characterization of $f(B) = n + 1$ on nonempty balanced bipartite graphs
   implies `Computability.PEqNP`
   (`Papers.arxiv_2606_26761.pEqNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one`), and under
   the explicit open-conjecture hypothesis `hPNeNP : ¬ Computability.PEqNP` no such finite list
   exists (`Papers.arxiv_2606_26761.not_exists_forbiddenInducedSubgraphs_forestNum_eq_add_one`).

## Section-to-Module Mapping

| Paper section (`main2.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| §1 Introduction & §2 Preliminaries (lines 36–72) | `Papers/arxiv_2606_26761/Defs.lean`, `Papers/arxiv_2606_26761/BalancedBipartiteReduction.lean` | `Papers.arxiv_2606_26761.IsInducedForest`, `Papers.arxiv_2606_26761.forestNum`, `Papers.arxiv_2606_26761.forestNum_add_feedbackVertexNum`, `Papers.arxiv_2606_26761.IsBipartiteWith.ncard_left_le_forestNum`, `Papers.arxiv_2606_26761.bipartiteOreSigma2`, `Papers.arxiv_2606_26761.IsBalancedBipartiteFinGraph`, `Papers.arxiv_2606_26761.BalancedBipartiteFinGraph` |
| §3 Main results — `\label{thm:main}`, definitions & baseline $K_{m,n}$ (lines 78–106) | `Papers/arxiv_2606_26761/Defs.lean` | `Papers.arxiv_2606_26761.bipartiteOreFamily`, `Papers.arxiv_2606_26761.forestNum_completeBipartiteGraph_of_le`, `Papers.arxiv_2606_26761.oreCritConst`, `Papers.arxiv_2606_26761.oreCritPoint`, `Papers.arxiv_2606_26761.oreTopIntersect`, `Papers.arxiv_2606_26761.oreCandidateSet`, `Papers.arxiv_2606_26761.oreBoundR1`, `Papers.arxiv_2606_26761.oreBoundR2`, `Papers.arxiv_2606_26761.oreRightBound`, `Papers.arxiv_2606_26761.maxForestNumOre` |
| §3 Main results — `\label{thm:main}`, upper bound & secant-convex discrete optimization (lines 107–157) | `Papers/arxiv_2606_26761/OreUpperBound.lean` | `Papers.arxiv_2606_26761.degree_sum_left_ge_of_bipartiteOreSigma2`, `Papers.arxiv_2606_26761.IsBipartiteWith.card_right_le_oreRightBound`, `Papers.arxiv_2606_26761.forestNum_le_of_beta_eq_zero`, `Papers.arxiv_2606_26761.add_oreRightBound_le_sup_oreCandidateSet`, `Papers.arxiv_2606_26761.forestNum_le_maxForestNumOre`, `Papers.arxiv_2606_26761.IsBipartiteWith.forestNum_le_maxForestNumOre` |
| §3 Main results — `\label{thm:main}`, extremal constructions & sharpness (lines 100–103, 158–182) | `Papers/arxiv_2606_26761/OreSharpness.lean`, `Papers/arxiv_2606_26761/MainTheorem.lean` | `Papers.arxiv_2606_26761.oreStarMatchingGraph`, `Papers.arxiv_2606_26761.oreAlternatingPathGraph`, `Papers.arxiv_2606_26761.oreExtremalGraph`, `Papers.arxiv_2606_26761.exists_mem_bipartiteOreFamily_maxForestNumOre_le`, `Papers.arxiv_2606_26761.isGreatest_forestNum_bipartiteOreFamily`, `Papers.arxiv_2606_26761.sSup_forestNum_bipartiteOreFamily`, `Papers.arxiv_2606_26761.isGreatest_forestNum_isBipartiteWith_bipartiteOreSigma2` |
| §3 Main results — $\mathrm{NP}$-completeness of $f(B) \ge n + 2$ on balanced bipartite graphs (lines 186–227) | `Papers/arxiv_2606_26761/MisPreprocessing.lean`, `Papers/arxiv_2606_26761/PolyTimeAcyclic.lean`, `Papers/arxiv_2606_26761/BalancedBipartiteReduction.lean`, `Papers/arxiv_2606_26761/NPCompleteness.lean` | `Papers.arxiv_2606_26761.normalizeIndependentSet`, `Papers.arxiv_2606_26761.decideInducedAcyclicBool`, `Papers.arxiv_2606_26761.balancedBipartiteForestLanguage`, `Papers.arxiv_2606_26761.balancedBipartiteSubtypeForestLanguage`, `Papers.arxiv_2606_26761.inNP_balancedBipartiteForestLanguage`, `Papers.arxiv_2606_26761.inNP_balancedBipartiteSubtypeForestLanguage`, `Papers.arxiv_2606_26761.misToBalancedBipartite`, `Papers.arxiv_2606_26761.polyTimeManyOneReducible_independentSet_balancedBipartiteForest`, `Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteForestLanguage`, `Papers.arxiv_2606_26761.isNPComplete_balancedBipartiteSubtypeForestLanguage` |
| §5 Conclusions — forbidden induced subgraphs & $\mathrm{P} \ne \mathrm{NP}$ (lines 235–242) | `Papers/arxiv_2606_26761/PolyTimeAcyclic.lean`, `Papers/arxiv_2606_26761/NPCompleteness.lean` | `Papers.arxiv_2606_26761.inP_forbiddenInducedSubgraphs`, `Papers.arxiv_2606_26761.pEqNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one`, `Papers.arxiv_2606_26761.eq_inP_inNP_of_forbiddenInducedSubgraphs_forestNum_eq_add_one`, `Papers.arxiv_2606_26761.not_exists_forbiddenInducedSubgraphs_forestNum_eq_add_one` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_26761'
lake exe axioms --module 'Papers.arxiv_2606_26761'
```
