# On the Achromatic Index of Johnson Graphs $J(n, 2)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title:** On the achromatic index of Johnson graphs $J(n,2)$
- **Authors:** Gabriela Araujo-Pardo, Cristina Dalfó, and Mónica A. Reyes
- **Source:** `arXiv:2608.05056v1` (`FINALOnlyJhonsonGraphs_250726_.tex`, submitted `2026-08-05`)

## Mathematical Scope

This formalization covers all compiled definitions, propositions, theorems, corollaries, observations, and table evaluations of the paper in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, with all paper declarations in `namespace Papers.arxiv_2608_05056`:

- **Token graphs and Johnson graphs:** Canonical simple-graph models `SimpleGraph.johnsonGraph`, `SimpleGraph.tokenGraph`, `SimpleGraph.IsCompleteEdgeColoring`, and `SimpleGraph.achromaticIndex` from `Mathlib` and `PaperLib` (reusing `PaperLib.Combinatorics.SimpleGraph.TokenGraph`, `PaperLib.Combinatorics.SimpleGraph.AchromaticIndex`, and `PaperLib.Combinatorics.EdgeColoring.Factorization`).
- **Elementary token-graph lower bound (Section 1.1):** Complete proper $|E(G)|$-edge-coloring of $F_k(G)$ for $2 \le k \le |V(G)| - 2$, yielding $\alpha_2(F_k(G)) \ge |E(G)|$ and $\alpha_2(J(n, k)) \ge \binom{n}{2}$.
- **Lower-bound constructions (Section 2 & Subsection 2.1):**
  - Odd $n \ge 3$: decomposition into $n$ complete boxes $K_{n-1}$ colored by disjoint $1$-factorizations, attaining $\alpha_2(J(n, 2)) \ge n(n - 2)$.
  - $n = 4$: explicit $7$-edge-coloring of $J(4, 2)$ matching the seven color classes $\mathcal{C}_1, \dots, \mathcal{C}_7$.
  - Even $n \ge 6$: double-box construction on $\mathbb{Z}_n$ attaining $\alpha_2(J(n, 2)) \ge n(n - 3) + 2$, and the $6$-block modification when $6 \mid n$ attaining $\alpha_2(J(n, 2)) \ge n(n - 3) + 3$.
- **Upper-bound analysis and table values (Subsection 2.2):** Continuous intersection point $x_0(n)$ solving $F(x) = g(x)$, Lemma optimizing $\min\{f(x), g(x)\}$ at $\lfloor x_0 \rfloor$ or $\lceil x_0 \rceil$, main upper bound $\alpha_2(J(n, 2)) \le U(n)$, and exact evaluations of $U(n)$ for $n = 3$ and $4 \le n \le 12$.
- **Main corollary and exact values (Section 2 & Subsection 2.3):** Exact values $\alpha_2(J(3, 2)) = 3$, $\alpha_2(J(4, 2)) = 7$, $\alpha_2(J(5, 2)) = 15$, general lower/upper bounds for $n \ge 6$, algebraic observations on $f((n-1)/2)$ and $f(n/2)$, and the concrete conclusion bound $35 \le \alpha_2(J(7, 2)) \le 37$. (The authors' concluding open problem $\alpha_2(J(7, 2)) \le 36$ is not assumed or claimed as a theorem.)

## Module Structure

- `Papers/arxiv_2608_05056.lean` — Top-level umbrella exporting all formalization modules for the paper.
- `Papers/arxiv_2608_05056/TokenGraphBounds.lean` — Line-graph identity $\alpha_2(J(n, 2)) = \alpha(L^2(K_n))$, Section 1.1 complete edge-coloring of $F_k(G)$ and $J(n, k)$ lower bound, and canonical edge decomposition `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv` of $J(V, 2)$.
- `Papers/arxiv_2608_05056/LowerBoundOdd.lean` — Odd-$n$ box $1$-factorization coloring (`n * (n - 2)`) and explicit $7$-edge-coloring of $J(4, 2)$.
- `Papers/arxiv_2608_05056/EvenBoxes.lean` — Pairing involution `p`, parity-$0$ representative set `I`, boxes `B_r` with $1$-factorizations on `ZMod n`, and double-box central edges for even $n \ge 6$.
- `Papers/arxiv_2608_05056/DoubleBoxColoring.lean` — Parameterized double-box complete proper edge-coloring engine on `johnsonGraph (ZMod n) 2` and transfer to `johnsonGraph (Fin n) 2`.
- `Papers/arxiv_2608_05056/LowerBoundEven.lean` — Even-$n \ge 6$ double-box construction (`n * (n - 3) + 2`) and $6 \mid n$ three-special-color refinement (`n * (n - 3) + 3`).
- `Papers/arxiv_2608_05056/UpperBound.lean` — Functions $f, g, F, x_0, U$, general upper bound, optimization lemma, main upper bound $\alpha_2(J(n, 2)) \le U(n)$, and exact evaluations of $U(n)$ for $3 \le n \le 12$.
- `Papers/arxiv_2608_05056/MainTheorems.lean` — Combined lower-bound theorem, exact small cases, main bounds corollary, algebraic observations, and concrete evaluations for $J(6, 2)$, $J(7, 2)$, $J(8, 2)$, and $J(12, 2)$.

## Formalization Notes

None. All compiled mathematical statements in `FINALOnlyJhonsonGraphs_250726_.tex` (`arXiv:2608.05056v1`, submitted `2026-08-05`) are formalized without modification.

## Source & Attribution

- **Title**: *On the achromatic index of Johnson graphs $J(n,2)$*
- **Author(s)**: Gabriela Araujo-Pardo, Cristina Dalfó, Mónica Reyes
- **Copyright**: Copyright © 2026 Gabriela Araujo-Pardo, Cristina Dalfó, Mónica Reyes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05056 (`arXiv:2608.05056v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
