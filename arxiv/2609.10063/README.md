# Asymptotic Bounds for Irredundant Covers of Square Grids by `2 × 2` Cards

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.10063v2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or conditional hypotheses.

## Formalization Notes

**Paper**: Aksel Eruysal, S. Kaan Gürbüzer, *"Asymptotic Bounds for Irredundant Covers of Square Grids by `2 × 2` Cards"*, `arXiv:2609.10063v2`.

None.

## Source & Attribution

- **Title**: *Asymptotic Bounds for Irredundant Covers of Square Grids by 2 x 2 Cards*
- **Author(s)**: Aksel Eruysal, S. Kaan Gürbüzer
- **Copyright**: Copyright © 2026 Aksel Eruysal, S. Kaan Gürbüzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10063 (`arXiv:2609.10063v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For $m \ge 2$, let $G_m = \{1, \dots, m\}^2$ be the $m \times m$ square grid and let $\mathcal{C}_m$ be the family of $(m - 1)^2$ axis-aligned $2 \times 2$ cards lying inside $G_m$. A nonempty subfamily $U \subseteq \mathcal{C}_m$ is an *irredundant cover* of $G_m$ if every square of $G_m$ belongs to at least one card in $U$ and every card $C \in U$ contains at least one *private square* covered by $C$ and by no other card of $U$. Let $F(m)$ denote the maximum cardinality of an irredundant cover of $G_m$.

This formalization establishes all definitions, constructions, intermediate lemmas, theorems, corollaries, and asymptotic bounds of `arXiv:2609.10063v2` inside `namespace Papers.arxiv_2609_10063`:

1. **Preliminaries and Dual Board Hypergraph** (`Defs.lean`, `DualHypergraph.lean`):
   - Grid squares, $2 \times 2$ cards, boundary/interior partitions, covering multiplicities, private squares, irredundant covers, $F(m)$, surpluses, defect $D_U$, and $3 \times 3$ footprints.
   - Equivalence between irredundant covers of $G_m$ and minimal transversals (`Hypergraph.IsMinimalVertexCover`) of the dual board hypergraph $\mathcal{H}_m$, identifying $F(m)$ with the upper transversal number $\Upsilon(\mathcal{H}_m)$.
2. **Defect Identity and Boundary Cancellation** (`DefectBoundary.lean`):
   - Global defect identity $5|U| = 2m^2 - D_U$ with $D_U = (s_1 - |U|) - (s_3 + 2s_4)$ for $m \ge 2$, together with its $10 \times 10$ specialization and positivity criterion ($D_U > 0 \implies |U| \le 39$).
   - Forced corner cards for $m \ge 3$, the line-of-three lemma along each grid side, the non-corner boundary card bound $N_e \le 4\lfloor 2m/3 \rfloor - 8$, and the boundary-cancellation identity
     $$6|U| = 3m^2 - 12m + 32 + 4N_e - 2E - s_{2,\mathrm{int}} + s_4.$$
3. **$S_4$-Footprint Coupling, Uniform Upper Bound, and Main Asymptotics** (`FootprintUpperBounds.lean`):
   - Footprint corner intersection, $S_4$-footprint isolation, pairwise disjointness of $S_4$-footprints, and the $S_4$ packing bound $s_4 \le \lceil (m - 2)/3 \rceil^2$.
   - Boundary-cancellation packing bound $F(m) \le \lfloor (3m^2 - 12m + 16\lfloor 2m/3 \rfloor + \lceil (m-2)/3 \rceil^2)/6 \rfloor \le \frac{14}{27}m^2 - \frac{2}{9}m$ for $m \ge 3$.
   - Interior $S_2$ forcing $s_{2,\mathrm{int}} \ge 2s_4$ and uniform general upper bound $F(m) \le \lfloor (3m^2 - 12m + 16\lfloor 2m/3 \rfloor)/6 \rfloor \le \frac{1}{2}m^2 - \frac{2}{9}m$ for $m \ge 4$.
   - Combined linear deficit bounds $\frac{2}{9}m \le \frac{1}{2}m^2 - F(m) \le 2m - 3$ for $m \ge 6$, linear order $\frac{1}{2}m^2 - F(m) = \Theta(m)$, and asymptotic density $\lim_{m \to \infty} F(m)/m^2 = \frac{1}{2}$.
4. **Parity and Protected Period-Four Lower Bounds** (`LowerBounds.lean`):
   - Product parity cover establishing $F(m) \ge \lceil m/2 \rceil^2 \ge \frac{1}{4}m^2$ for $m \ge 2$.
   - Infinite period-four staircase pattern ($b - a \equiv 0, 3 \pmod{4}$) with multiplicities in $\{1, 3\}$ and explicit private squares.
   - Protected period-four staircase plus four-rectangle boundary repair construction establishing $F(m) \ge \frac{1}{2}m^2 - 2m + 3$ for $m \ge 6$, $F(m) \ge \frac{1}{2}m^2 - 2m$ for $m \ge 2$, and $\liminf_{m \to \infty} F(m)/m^2 \ge \frac{1}{2}$.
5. **Auxiliary Mex-Level Bound** (`MexBound.lean`):
   - Positive minimum excludant $\mathrm{mex}_+$, ordering-dependent card level decomposition, local overlap neighborhood bound $|\mathcal{N}(C)| \le 4$, height bound $h \le 5$, and layer-counting bound $F(m) \le \lfloor 5m^2/8 \rfloor$ ($F(10) \le 62$).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_10063.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2609_10063/Defs.lean` | Grid, card, boundary/interior, irredundant cover, defect, and footprint definitions |
| `Papers/arxiv_2609_10063/DualHypergraph.lean` | Dual board hypergraph $\mathcal{H}_m$ and minimal-transversal equivalence |
| `Papers/arxiv_2609_10063/DefectBoundary.lean` | Defect identity, line-of-three lemma, boundary count, and boundary cancellation |
| `Papers/arxiv_2609_10063/LowerBounds.lean` | Product parity cover, infinite staircase, and protected period-four lower bound |
| `Papers/arxiv_2609_10063/FootprintUpperBounds.lean` | $S_4$-footprint isolation/coupling, packing & uniform upper bounds, and main asymptotics |
| `Papers/arxiv_2609_10063/MexBound.lean` | $\mathrm{mex}_+$ level decomposition, neighborhood/height bounds, and $\lfloor 5m^2/8 \rfloor$ bound |
| `## Formalization Notes` | Formalization notes and formalization notes (`None.`) |
