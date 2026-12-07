# Some Stability Results on Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Angshuman R. Goswami and Mahmood K. Shihab,
*Some Stability Results on Graphs* (`arXiv:2602.03880v1`).

## Source & Attribution

- **Title**: *Some Stability Results on Graphs*
- **Author(s)**: Angshuman R. Goswami, Mahmood K. Shihab
- **Copyright**: Copyright © 2026 Angshuman R. Goswami, Mahmood K. Shihab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03880 (`arXiv:2602.03880v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate step, inline structural claim, proposition, and theorem in the
compiled source (`Ulam_Graph__1_.tex` in `arXiv:2602.03880v1`) is formalized unconditionally
for arbitrary (possibly infinite) simple graphs `G : SimpleGraph V` on any non-empty vertex
universe `V : Type*`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2602_03880.lean`: root umbrella importing all paper modules.
- `Papers/arxiv_2602_03880/Defs.lean`: non-empty subgraphs `NonemptySubgraph G`, binary and finite
  indexed subgraph unions, non-negative/positive weight predicates, the uniform supremum norm
  `weightSupNorm`, and approximate/exact monotonicity, subadditivity, and convexity predicates.
- `Papers/arxiv_2602_03880/MonotoneSubadditive.lean`:
  - **Proposition 1.1** (`exists_monotone_close_iff_isApproxMonotone`): equivalence between
    `ε`-approximate monotonicity and uniform approximation within `ε / 2` by a positive monotone
    weight `monotoneApproxWeight`.
  - **Subadditivity of decreasing graphs** (`isSubadditiveWeight_of_antitone`): proof that every
    non-negative antitone weighted graph is subadditive.
  - **Theorem 1.2** (`subadditiveMinorant_isSubadditive`, `subadditive_sandwich`,
    `exists_subadditive_minorant_close`, `exists_subadditive_strict_close`): the three-step
    proof constructing the subadditive minorant `subadditiveMinorant` within `≤ ε` and its
    shifted strictly positive subadditive approximant within `< ε` (`≤ ε / 2`).
- `Papers/arxiv_2602_03880/ConvexStability.lean`:
  - **Chain monotonicity and global minima** (`convex_chain_differences_monotone`,
    `isConvexWeight_const_of_nonempty`, `convex_chain_exists_min`): monotonicity of successive
    differences and existence of a global minimum along any non-empty subset (in particular, any
    non-empty chain) in a convex weighted graph.
  - **Iterative convex minorant** (`convexMinorant_isConvex`): convergence of the iterated
    midpoint-infimum sequence `convexIter` to a convex minorant `convexMinorant`.
  - **Theorem 1.3** (`exists_convex_close_of_isApproxConvex`): existence of a non-negative convex
    weight `wHat` satisfying `inf_{K ∈ ℋ} w(K) - ε / 2 ≤ wHat(H) ≤ w(H) + ε / 2` for all `H ∈ ℋ`.
- `Papers/arxiv_2602_03880/Main.lean`: headline theorem wrappers (`proposition_1_1`,
  `theorem_1_2`, `theorem_1_3`) and concrete non-vacuity checks on the three-vertex path graph
  `pathThreeGraph`.
