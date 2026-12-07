# Fractional Revival in Complementary Prisms of Graphs (`arXiv:2609.12725v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sarojini Mohapatra and Hiranmoy Pal, *Fractional revival in
complementary prisms of graphs* (`arXiv:2609.12725v1`, source `ComplementaryPrism2026.tex`).

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and figure-based
constructions in the compiled paper are formalized in `Papers/arxiv_2609_12725/` (together with
general complementary-prism spectral theory in
`PaperLib/Combinatorics/SpectralGraph/ComplementaryPrism.lean`). Every theorem is proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and no
additional axioms. See `## Formalization Notes` (no false compiled claims found).

## Module Map

| Module | Paper Section | Main Formalized Results |
|---|---|---|
| `PaperLib.Combinatorics.SpectralGraph.ComplementaryPrism` | §2.1–2.2 | Block formulas and full adjacency, Laplacian, and signless Laplacian spectra, eigenvectors, and main eigenvalues of $G\overline{G}$ |
| `Papers.arxiv_2609_12725.QuantumWalk` | §1–2 | Real pure states, vertex/pair/plus states, continuous-time quantum walk $U_M(t) = \exp(itM)$, eigenprojections, eigenvalue support, fixed/periodic states, PST, fractional revival, strong cospectrality, and graph matrices $A, L, Q$ |
| `Papers.arxiv_2609_12725.StrongCospectrality` | §2 (Prop.) | Fixed-state characterization (`isFixedRealState_iff_eigenvector`, `isFixedRealState_iff_activeEigenvalues_singleton`), strong cospectrality of pair/plus states (`areStronglyCospectralReal_pairState_iff`, `areStronglyCospectralReal_plusState_iff`), PST necessity, and isomorphism transport |
| `Papers.arxiv_2609_12725.Periodicity` | §2 | Periodicity iff ratio condition (`isPeriodicReal_iff_ratio_condition`) and integer/quadratic characterization under conjugate closure (`isPeriodicReal_iff_int_or_quadratic_of_isIntegral`, `graphMatrix_isPeriodicReal_iff_int_or_quadratic`) |
| `Papers.arxiv_2609_12725.BlockRevival` | §3 | Block-matrix invariant subspace and intertwining `M Q = Q H`, fractional revival equivalence, block extension, and induced-subgraph preservation |
| `Papers.arxiv_2609_12725.BlockRevivalExamples` | §3 (`\label{6ex1}`, Fig. `\label{6fig1}`, Cor. L478) | Adjacency PST on $P_{11}$, $P_{11}$ with chord, Figure `\label{6fig1}` graphs, $C_n$ ($n \ge 5$) with attached $P_3$ copies, and infinite families of trees, unicyclic graphs, and connected graphs of max degree $k \ge 3$ with $(3, (1/\sqrt{3}, -1/\sqrt{3}, 1/\sqrt{3}))$-PST |
| `Papers.arxiv_2609_12725.PrismRevival` | §4 (`\label{6t5}`, Fig. `\label{5fig1}`) | Fractional revival and PST in $G\overline{G}$ for fixed states orthogonal to $\mathbf{1}$, universal Laplacian PST of $\frac{1}{\sqrt{n}}[\mathbf{1},\mathbf{0}]^T$, $P_4$, $C_4\overline{C_4}$ and its two-vertex extension, twin vertices, $K_n\overline{K_n}$, and $K_{m,n}\overline{K_{m,n}}$ |
| `Papers.arxiv_2609_12725.CompletePrismPST` | §4.1 (`\label{6t9}`, Thm. L660) | Non-existence of adjacency pair PST in $K_n\overline{K_n}$ ($n \ge 2$) and full `iff n = 2` characterizations for Laplacian and signless Laplacian pair PST |
| `Papers.arxiv_2609_12725.CompleteBipartitePrismPST` | §4.2 (`\label{6t10}`, Thm. L700) | Same-part pair PST in $K_{m,n}\overline{K_{m,n}}$ ($L$: $m=n$, $Q$: $m-n=2$, $A$: none) and full `iff m = n` characterization of Laplacian pair PST in $K_{m,n}\overline{K_{m,n}}$ ($m, n \ge 1$) |
| `Papers.arxiv_2609_12725.CompleteBipartitePrismPlusPST` | §4.2 (Thm. L733, Rem. L753, Thm. L755) | Laplacian plus PST in $K_{n,n}\overline{K_{n,n}}$ ($n > 2$ iff $4 \mid n$, and $n = 2$), non-existence of adjacency plus PST for all $n$, signless Laplacian plus PST for $n = 1$ ($P_4$), and non-existence of signless Laplacian plus PST for $n \ge 2$ |

## Source & Attribution

- **Title**: *Fractional revival in complementary prisms of graphs*
- **Author(s)**: Sarojini Mohapatra, Hiranmoy Pal
- **Copyright**: Copyright © 2026 Sarojini Mohapatra, Hiranmoy Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12725 (`arXiv:2609.12725v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
