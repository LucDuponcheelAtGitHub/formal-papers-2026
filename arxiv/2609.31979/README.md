# A component-wise inequality for permutation matches

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Felipe Gonçalves, *A component-wise inequality for permutation matches* (`arXiv:2609.31979v1`), proved in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A component-wise inequality for permutation matches*
- **Author(s)**: Felipe Gonçalves
- **Copyright**: Copyright © 2026 Felipe Gonçalves (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.31979 (`arXiv:2609.31979v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, corollaries, and proofs of the compiled paper (`arXiv:2609.31979v1`), including:

- Canonical words `t(n)`, permutation match counts `D_n(\pi)`, and match-count vectors `\mathscr{D}_n`;
- The main component-wise majorization inequality (`\mathscr{D}_n^\downarrow \leq \mathscr{D}_m^\downarrow` whenever `n \prec_{\mathrm{maj}} m`), proved in full via the one-letter extension identity and Bangachev's balancing theorem for color-derangements (`PaperLib.Combinatorics.Derangements.AnagramMajorization` and `PaperLib.Combinatorics.Derangements.AnagramBalancing`);
- The two-point symmetrization extremal inequality for `\mathbb{E}_\theta[g(A_\varphi(n(T)))]` and its strict equality characterization `θ = θ_0`;
- Recovery of the Biswas–Carneiro–Flock–Madrid–Oliveira e Silva–Stovall–Tautges rearrangement inequality `\mathbb{E}_\theta[M(T)] \leq \mathbb{E}_{\theta_0}[M(T)]` with equality iff `θ = θ_0`, formalized over both the canonical product law `Measure.pi` and general i.i.d. random samples via `HasLaw`.

All theorems are proved unconditionally in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, custom axioms, or external megatheorems.

## Module Structure

| Module | Content | Source Mapping |
|:--- |:--- |:--- |
| `Papers/arxiv-2609.31979.lean` | Public umbrella re-export | Paper overview |
| `Papers/arxiv-2609.31979/Defs.lean` | Multiplicity vectors `\mathscr{N}_{d,q}`, canonical words `t(n)`, match counts `D_n(\pi)`, match vectors `\mathscr{D}_n`, averages `A_\varphi(n)`, uniform simplex `\theta_0`, rearrangement counts `M(T)` | Section 1 (`eq:matches`), Section 2 (`eq:Aphi`), `\cite{BCF}` setup |
| `Papers/arxiv-2609.31979/MainTheorem.lean` | Tail-count inequality, component-wise majorization `\mathscr{D}_n^\downarrow \leq \mathscr{D}_m^\downarrow`, average match monotonicity `A_\varphi(m) \leq A_\varphi(n)`, and two-point separation | Theorem `thm:main`, Section 3 |
| `Papers/arxiv-2609.31979/Applications.lean` | Two-point symmetrization, multinomial/product/i.i.d. forms of `cor:family`, recovery of `cor:BCF`, and concrete witness on `d = 3, q = 2` | Section 2 (`cor:family`, `cor:BCF`) |
| `## Formalization Notes` | Formalization notes and formalization notes (`None.`) | — |
