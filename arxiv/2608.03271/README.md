# Proving a Conjecture Concerning Chromatic Number, Size and Least Eigenvalue (`arXiv:2608.03271`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Leyou Xu and Bo Zhou, *Proving a conjecture concerning chromatic number, size and least
eigenvalue* (`arXiv:2608.03271`, `proofte.tex`).

## Formalization Notes

Source: Leyou Xu and Bo Zhou, *Proving a conjecture concerning chromatic number, size and least
eigenvalue* (`arXiv:2608.03271`, `proofte.tex`).

None.

## Source & Attribution

- **Title**: *Proving a conjecture concerning chromatic number, size and least eigenvalue*
- **Author(s)**: Leyou Xu, Bo Zhou
- **Copyright**: Copyright © 2026 Leyou Xu, Bo Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03271 (`arXiv:2608.03271v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every definition, lemma, claim, theorem, and proof in the compiled
  source (`proofte.tex`), including Conjecture 1
  (`Papers.arxiv_2608_03271.conjecture_one`), Theorem 1 (`Papers.arxiv_2608_03271.theorem_one`),
  all Section 2 preliminary lemmas (including the critical-clique coloring lemma and Dirac's 1957
  edge-density theorem for non-complete `r`-vertex-critical graphs with `r ≥ 4`), the Section 3
  quadratic reduction, Case 1 (`ω = χ`), Case 2.1 (`ω < χ = 3`), and Case 2.2 (`ω < χ`, `χ ≥ 4`),
  together with concrete equality and strict-inequality witnesses.
- **Formalization notes**: See `## Formalization Notes` (`None.`).

## Module Map

### `Papers/arxiv_2608_03271/`

- `Papers/arxiv_2608_03271.lean` — Root module re-exporting all formalization leaves.
- `Papers/arxiv_2608_03271/Defs.lean` — `tangElphickBound`, `tangElphickEq`, `isExtremalGraph`,
  and the Section 3 threshold functions (`upperEigenSqBound`, `cliqueTau`, `cliqueThreshA`,
  `cutDeficiencyB`, `cliqueThreshR`, `nonCliqueGapD`, `nonCliqueThreshL`, `quadraticP`).
- `Papers/arxiv_2608_03271/Preliminaries.lean` — Section 2 chromatic, clique, vertex-critical,
  spectral radius, least-eigenvalue cut bounds, `K_k ⊔ tK₁` and `K_{a,b} ⊔ tK₁` equality
  computations, and the `C₅ ⊔ tK₁` least eigenvalue calculation `-(1 + √5)/2`.
- `Papers/arxiv_2608_03271/AlgebraicReduction.lean` — Graph isomorphism invariance, spectral-size
  enclosure, the `χ = 2` case, and the `χ ≥ 3` quadratic equivalence (`λ(G)^2 ≤ U_χ(s)`).
- `Papers/arxiv_2608_03271/CliqueCase.lean` — Case 1 (`ω(G) = χ`, `χ ≥ 3`): `s = 0` extremal
  isomorphism, Claim 1 (`-λ < τ` via PSD decomposition), and the `1 ≤ s ≤ A_χ` and `s > A_χ ≥ R_χ`
  regimes.
- `Papers/arxiv_2608_03271/NonCliqueThree.lean` — Second spectral moment inequality
  `λ₁(G)^2 + λₙ(G)^2 ≤ 2|E(G)|` and Case 2.1 (`χ = 3`, `ω(G) < 3`).
- `Papers/arxiv_2608_03271/NonCliqueCut.lean` — Claims 2 (`β ≥ B_χ`) and 3 (vertex-critical size
  and spectral-radius lower bounds) for `χ ≥ 4`, `ω(G) < χ`.
- `Papers/arxiv_2608_03271/NonCliqueLarge.lean` — Case 2.2.1 (`s ≥ L_χ` with divisibility
  exclusion of equality) and Case 2.2.2 (`s < L_χ` for `χ ∈ {4,5,6}`, `χ = 7`, and `χ ≥ 8`).
- `Papers/arxiv_2608_03271/MainTheorem.lean` — Assembly of `conjecture_one` and `theorem_one` plus
  concrete equality and strict-inequality witnesses (`K₃ ⊔ K₁`, `K_{2,3} ⊔ K₁`, `C₅ ⊔ K₁`, and
  the Moser spindle).

### Supporting `PaperLib` Modules

- `PaperLib.Combinatorics.SpectralGraph.LeastEigenvalue` — Least real adjacency eigenvalue
  `SimpleGraph.leastAdjEigenvalue`, Rayleigh variational API, `λₙ(G)^2 ≤ |E(G)|`, complete
  bipartite equality characterization, and eigenvector cut bounds.
- `PaperLib.Combinatorics.SimpleGraph.DiracCritical.{LeafBlock,MergeDelete,LeafClique,SizeBound}`
  — Vertex-critical subgraph extraction, order bound `|V| ≥ r + 2`, merge-and-delete graph
  contractions, leaf-clique reduction extraction, and Dirac's 1957 theorem
  `(r - 1)|V| + (r - 3) ≤ 2|E(G)|` for non-complete `r`-vertex-critical graphs (`r ≥ 4`).
