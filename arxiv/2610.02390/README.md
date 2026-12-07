# Note on Near-Spanning Balanced Antidirected Trees Missing from Regular Tournaments (`arXiv:2610.02390`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical preprint *"Note on
near-spanning balanced antidirected trees missing from regular tournaments"* (`arXiv:2610.02390`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
additional axioms or unproved hypotheses.

## Formalization Notes

Source: Gregory Gutin and Yiming Hao, *"Note on near-spanning balanced antidirected trees missing
from regular tournaments"* (`arXiv:2610.02390`,
`balanced_antidirected_REV3a.tex`).

None.

## Source & Attribution

- **Title**: *Note on near-spanning balanced antidirected trees missing from regular tournaments*
- **Author(s)**: Gregory Gutin, Yiming Hao
- **Copyright**: Copyright © 2026 Gregory Gutin, Yiming Hao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02390 (`arXiv:2610.02390v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, numbered equations, and quantitative remarks in Sections 1–3 of
`arXiv:2610.02390` (`balanced_antidirected_REV3a.tex`) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Degree invariants, antidirected trees, and optimality bounds (Section 1)**:
   - Maximum underlying degree $\Delta(D)$ (`maxUnderlyingDegree`), minimum semidegree
     $\delta^0(D)$ (`Digraph.minSemidegree`), minimum pseudo-semidegree $\bar\delta^0(D)$
     (`minPseudoSemidegree`, defaulting to $0$ on arcless digraphs), antidirected trees
     (`IsAntidirectedTree`), balanced antidirected trees (`IsBalancedAntidirectedTree`), and
     balanced antidirected caterpillars (`IsBalancedAntidirectedCaterpillar`).
   - Optimality of target order $n - 1$ in $n$-vertex tournaments under the strict threshold
     $\delta^0(D) > |E(T)| / 2$ (`target_order_le_pred_of_lt_minSemidegree`), and failure of the
     Stein–Trujillo-Negrete arc-density hypothesis $|E(D)| > (k - 1) n$ at $k = n - 2$ for $n > 5$
     (`tournament_arcCount_lt_steinTrujillo_bound`).
   - Formalization of the uniform sublinear-degree semidegree and pseudo-semidegree assertions
     (`UniformSemidegreeAssertion`, `UniformPseudoSemidegreeAssertion`) and their equivalence with
     universe-polymorphic `Fintype` formulations.

2. **Seven-vertex Paley obstruction, host-order minimality, and disjoint unions (Section 2)**:
   - Construction of the seven-vertex Paley tournament $\mathrm{Pal}_7$ on `ZMod 7` (`paley7`), its
     $3$-regularity, affine automorphisms (`paley7AffineIso`), vertex-transitivity, punctured
     neighborhoods $N^+(0) \setminus \{1\} = \{2, 4\}$ and $N^-(1) \setminus \{0\} = \{4, 6\}$, and
     comparison with Grünbaum's unbalanced seven-vertex antidirected paths.
   - Construction of the six-vertex balanced antidirected double-star $S$ (`doubleStarS`) with
     $|E(S)| = 5$ and $\Delta(S) = 3$, non-containment $S \not\subseteq \mathrm{Pal}_7$ despite
     $\delta^0(\mathrm{Pal}_7) = \bar\delta^0(\mathrm{Pal}_7) = 3 > 5 / 2$
     (`not_containsCopy_doubleStarS_paley7`), minimality of host order seven among oriented graphs
     with $\bar\delta^0(D) > 5 / 2$ omitting $S$ (`containsCopy_doubleStarS_of_card_le_six`,
     `seven_le_card_of_not_containsCopy_doubleStarS`), and the disjoint-union host family $H_t$
     (`paley7Union`) with $\Delta(S) / |V(H_t)| = 3 / (7t) \to 0$.

3. **Existentially closed circulant tournaments and the two-sided leaf obstruction (Sections 1 & 3)**:
   - Theory of $s$-existentially closed tournaments (`IsExistentiallyClosed`), reduction from
     exact-size prescriptions (`isExistentiallyClosed_of_exact_card`), and $M$-regular
     vertex-transitive circulant tournaments on `ZMod (2 * M + 1)` (`circulantTournament`).
   - Unconditional proof under standard Lean axioms of the Bonato–Gordinowicz–Prałat existence
     theorem (Theorem 2, `\label{thm:ec}`: `exists_regular_vertexTransitive_ec_tournament` and
     `exists_regular_vertexTransitive_ec_tournament_of_ge`) via explicit finite counting over sign
     patterns `Fin M → Bool`, establishing $s_n$-existentially closed regular vertex-transitive
     tournaments on `Fin n` for all sufficiently large odd $n$ with
     $s_n = \lfloor \log_2 M - 4 \log_2 \log M - C \rfloor = \log_2 n - O(\log \log n)$.
   - Proof of the two-sided leaf obstruction (Lemma 3, `\label{lem:leaf}`:
     `not_containsCopy_of_twoSided_leaf_obstruction`).

4. **Near-spanning caterpillar construction and conjecture refutations (Sections 1 & 3)**:
   - Parameterized balanced antidirected caterpillars (`antidirectedCaterpillar`) with spine
     half-length $r_n = \lfloor (s_n - 1) / 2 \rfloor = \frac{1}{2} \log_2 n - O(\log \log n)$ and
     ceiling degree bound $\Delta(T_n) \le 2 + \lceil (m - r) / r \rceil = 1 + \lceil m / r \rceil$,
     transported to `targetCaterpillar : (n : ℕ) → Digraph (Fin (n - 1))`.
   - Proof of the main theorem (Theorem 1, `\label{thm:main}`: `targetCaterpillar_main_theorem` and
     `exists_nearSpanning_caterpillar_missing_from_regular_tournament`), together with refutations
     of `UniformSemidegreeAssertion`, `UniformPseudoSemidegreeAssertion`, their linear-arc-density
     strengthenings ($|E(T)| \ge \eta n$ for $\eta \in (0, 1)$), and their target-arc-sublinear
     strengthenings ($\Delta(T) = o(|E(T)|)$).
   - For the concluding contextual discussion in Section 3 (lines 383–405) citing Araújo, Santos,
     and Stein (`arXiv:2603.10951v2`) on fixed-degree spanning trees, the paper's near-spanning
     reduction steps—single-leaf tree extension preserving $\Delta(T^+) \le \max\{d, 2\}$
     (`exists_leaf_extension_of_isOrientedTree`) and the regular-tournament semidegree bound
     $\delta^0(D) = (n - 1) / 2 \ge (3 / 8 + 1 / 16) n$ for $n \ge 9$
     (`regular_tournament_semidegree_ge_seven_sixteenths`)—are proved directly without axiomatizing
     the external preprint cited only for qualitative comparison.

## Module Mapping

| Source section (`arXiv:2610.02390`) | Lean module | Key formalized declarations |
|:--- |:--- |:--- |
| Section 1 (definitions, optimality & density bounds, uniform assertions); Section 3 (lines 394–401) | `Defs.lean` | `maxUnderlyingDegree`, `minPseudoSemidegree`, `IsAntidirectedTree`, `IsBalancedAntidirectedTree`, `IsBalancedAntidirectedCaterpillar`, `target_order_le_pred_of_lt_minSemidegree`, `tournament_arcCount_lt_steinTrujillo_bound`, `UniformSemidegreeAssertion`, `UniformPseudoSemidegreeAssertion`, `exists_leaf_extension_of_isOrientedTree`, `regular_tournament_semidegree_ge_seven_sixteenths` |
| Section 2 | `SevenVertexObstruction.lean` | `paley7`, `paley7AffineIso`, `isTournament_paley7`, `isRegularOfDegree_paley7`, `isVertexTransitive_paley7`, `doubleStarS`, `isBalancedAntidirectedCaterpillar_doubleStarS`, `not_containsCopy_doubleStarS_paley7`, `containsCopy_doubleStarS_of_card_le_six`, `seven_le_card_of_not_containsCopy_doubleStarS`, `paley7Union`, `not_containsCopy_doubleStarS_paley7Union` |
| Section 1 (Theorem 2); Section 3 (Lemma 3) | `ExistentialClosure.lean` | `IsExistentiallyClosed`, `isExistentiallyClosed_of_exact_card`, `circulantConnSet`, `circulantTournament`, `ecSeq`, `ecNatSeq`, `ecSeq_sub_logb_isBigO`, `exists_regular_vertexTransitive_ec_tournament`, `exists_regular_vertexTransitive_ec_tournament_of_ge`, `not_containsCopy_of_twoSided_leaf_obstruction` |
| Section 1 (Theorem 1); Section 3 (`\label{sec:proof}`, Eqs. (4)–(9), conjecture refutations) | `MainTheorem.lean` | `spineHalfLen`, `spineHalfLen_sub_half_logb_isBigO`, `antidirectedCaterpillar`, `real_maxUnderlyingDegree_antidirectedCaterpillar_le`, `targetCaterpillar`, `targetCaterpillar_main_theorem`, `exists_nearSpanning_caterpillar_missing_from_regular_tournament`, `not_uniformSemidegreeAssertion`, `not_uniformPseudoSemidegreeAssertion`, `not_uniformSemidegreeAssertion_linear_arcs`, `not_uniformSemidegreeAssertion_arc_sublinear` |
