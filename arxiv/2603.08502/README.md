# Pseudo-Gorenstein$^{*}$ Graphs (`arXiv:2603.08502v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Takayuki Hibi, Selvi Kara, and Dalena Vien**, *"Pseudo-Gorenstein$^{*}$ Graphs"* (`arXiv:2603.08502v1`, March 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

Let $G = (V(G), E(G))$ be a finite simple graph and let $K$ be a field. Writing $S/I(G)$ for the $\mathbb{N}$-graded edge ring of $G$ and
$$H_{S/I(G)}(t) = \frac{h_G(t)}{(1 - t)^{\alpha(G)}}$$
for its Hilbert series—where $\alpha(G)$ is the independence number of $G$, $h_G(t) \in \mathbb{Z}[t]$ is its $h$-polynomial, and $\mathfrak{a}(G) = \deg h_G(t) - \alpha(G)$ is its $\mathfrak{a}$-invariant—the graph $G$ is **pseudo-Gorenstein** if the leading coefficient of $h_G(t)$ equals $1$, and **pseudo-Gorenstein$^{*}$** if in addition $\mathfrak{a}(G) = 0$.

Every definition, proposition, lemma, theorem, corollary, remark, and concrete witness across all sections of `arXiv:2603.08502v1` is formalized unconditionally under standard Lean axioms, including direct proofs of the $\mathfrak{a}$-invariant identities invoked in the paper from cited external works.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
| :--- | :--- | :--- |
| Core Definitions | `Papers.arxiv_2603_08502.Defs` | Graded edge ring `edgeRingGrade`, Hilbert series `edgeRingHilbertSeries`, $h$-polynomial `graphHPoly`, degree `hPolyDegree`, coefficients `hCoeff`, $\mathfrak{a}$-invariant `aInvariant`, `rootMultiplicityNegOne`, `IsPseudoGorenstein`, `IsPseudoGorensteinStar`, and suspension graphs `vertexSuspension`, `fullSuspension` |
| Introduction & Section 1 (*Preliminaries*) | `Papers.arxiv_2603_08502.Preliminaries` | Equivalence with `PreAbstractSimplicialComplex.hPolynomial` (`graphHPoly_eq_indepComplex_hPolynomial`); Hilbert series identity $H_{S/I(G)}(t)(1 - t)^{\alpha(G)} = h_G(t)$; $h_{\alpha(G)}(G) = (-1)^{\alpha(G)} P_G(-1)$ (`hCoeff_indepNum_eq`); degree formula $\deg h_G(t) = \alpha(G) - \mathrm{ord}_{x=-1} P_G(x)$ (`hPolyDegree_eq`); $\mathfrak{a}(G) = 0 \iff P_G(-1) \neq 0$ (`aInvariant_eq_zero_iff`); pseudo-Gorenstein$^{*}$ criterion $P_G(-1) = (-1)^{\alpha(G)}$ (`isPseudoGorensteinStar_iff`); vertex-deletion and closed-neighborhood deletion recursions (`independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighbor`, `eval_neg_one_independencePolynomial_eq_sub`, `indepNum_eq_max_deleteVertex_succ_deleteClosedNeighbor`); isomorphism invariance; small-graph witnesses |
| Section 2 (*Pseudo-Gorenstein$^{*}$ Cycles and Paths*) | `Papers.arxiv_2603_08502.CyclesAndPaths` | Deletion isomorphisms and independence numbers for $P_n$ and $C_n$; $6$-periodic evaluations $P_{P_n}(-1)$ and $P_{C_n}(-1)$; classifications $C_n$ ($n \ge 3$) pseudo-Gorenstein$^{*}$ $\iff n \equiv 1, 2, 5, 10 \pmod{12}$ (`isPseudoGorensteinStar_cycleGraph_iff`) and $P_n$ ($n \ge 0$) pseudo-Gorenstein$^{*}$ $\iff n \equiv 0, 2, 9, 11 \pmod{12}$ (`isPseudoGorensteinStar_pathGraph_iff`); $12$-periodic signed values $a_n, b_n$ |
| Section 3 (*Pseudo-Gorenstein$^{*}$ Multipartite Graphs*) | `Papers.arxiv_2603_08502.Multipartite` | Independence number and binomial / closed-form independence polynomial of $K_{m_1, \dots, m_k}$ (`independencePolynomial_completeMultipartiteGraph`); $\mathfrak{a}$-invariant evaluation (`aInvariant_completeMultipartiteGraph`); classification $K_{m_1, \dots, m_k}$ pseudo-Gorenstein$^{*}$ $\iff k = 2$ and $\alpha(G)$ is odd (`isPseudoGorensteinStar_completeMultipartiteGraph_iff`) |
| Section 4 (*Pseudo-Gorenstein$^{*}$ Cameron--Walker Graphs*) | `Papers.arxiv_2603_08502.CameronWalker` | Construction `cameronWalkerGraph` from a connected bipartite core $X \sqcup Y$ ($X \neq \emptyset$) with $f(x) \ge 1$ leaves at $x \in X$ and $t(y) \ge 0$ pendant triangles at $y \in Y$, and connectedness (`cameronWalkerGraph_connected`); $\alpha(G) = F + T + m_0$ (`cameronWalkerGraph_indepNum`); $P_G(-1) = (-1)^{|X| + T}$ and $\mathfrak{a}(G) = 0$ (`cameronWalkerGraph_eval_neg_one`, `cameronWalkerGraph_aInvariant`); parity criterion $\mathrm{IsPseudoGorensteinStar}(G) \iff |X| + F + m_0$ even (`cameronWalkerGraph_isPseudoGorensteinStar_iff`) |
| Section 5 (*Suspension over vertex covers*) | `Papers.arxiv_2603_08502.VertexCoverSuspension` | $C$-suspension `vertexSuspension` and full suspension `fullSuspension`; preservation of pseudo-Gorenstein$^{*}$ when $C$ is a vertex cover with $\alpha(G) \ge 2$ and $1 \le |V(G) \setminus C| \le \alpha(G) - 1$ (`isPseudoGorensteinStar_vertexSuspension_iff`); failure at extremes $|V(G) \setminus C| = 0$ and $|V(G) \setminus C| = \alpha(G)$ (`hCoeff_vertexSuspension_of_card_compl_eq`, `leadingCoeff_graphHPoly_vertexSuspension_of_card_compl_eq`); full-suspension classifications $\widehat{C_n}$ ($n \ge 3$) $\iff n \equiv 0 \pmod{12}$ and $\widehat{P_n}$ ($n \ge 1$) $\iff n \equiv 1, 10 \pmod{12}$ |
| Section 6 (*Suspensions over maximal independent sets: cycles*) | `Papers.arxiv_2603_08502.CycleMaxIndepSuspension` | Complement isomorphism $C_n \setminus \mathcal{C} \simeq (n - 2c)K_2 \sqcup (3c - n)K_1$ for $n \ge 4$; exceptional $n = 3$ formulas ($P_G(x) = 1 + 4x + 2x^2$, $h_G(t) = 1 + 2t - t^2$); unconditional proof that $\mathfrak{a}(C_n(\mathcal{C})) = 0$ (`aInvariant_vertexSuspension_cycleGraph_eq_zero`); top $h$-coefficient formula (`hCoeff_vertexSuspension_cycleGraph`); modulo-$12$ classification (`isPseudoGorensteinStar_vertexSuspension_cycleGraph_iff`) |
| Section 7 (*Suspensions over maximal independent sets: paths*) | `Papers.arxiv_2603_08502.PathMaxIndepSuspension` | Endpoint parameters $\delta_0, \delta_t, \delta$ and complement decomposition $P_n \setminus \mathcal{C} \simeq \ell K_2 \sqcup e K_1$; characterization $e = 0 \iff n \equiv 1 \pmod{3}$ and $\mathcal{C} = \{x_1, x_4, \dots, x_n\}$; $\mathfrak{a}$-invariant and $h$-coefficient trichotomy (`aInvariant_and_hCoeff_vertexSuspension_pathGraph_of_mod_three_ne_one`, `aInvariant_and_hCoeff_vertexSuspension_pathGraph_stepThree`, `aInvariant_vertexSuspension_pathGraph_lt_zero`); complete modulo-$12$ classification (`isPseudoGorensteinStar_vertexSuspension_pathGraph_iff`) |
| Top-level Umbrella | `Papers.arxiv_2603_08502` | Re-exports all eight modules |

## Formalization Notes

None.

## Building & Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2603_08502'
```

## Source & Attribution

- **Title**: *Pseudo-Gorenstein$^{*}$ Graphs*
- **Author(s)**: Takayuki Hibi, Selvi Kara, Dalena Vien
- **Copyright**: Copyright © 2026 Takayuki Hibi, Selvi Kara, Dalena Vien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08502 (`arXiv:2603.08502v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
