# Formalization of *Some new results on well-filteredness of $T_0$-spaces* (`arXiv:2606.18796v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some new results on well-filteredness of $T_0$-spaces*
- **Author(s)**: Xiaoquan Xu
- **Copyright**: Copyright © 2026 Xiaoquan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18796 (`arXiv:2606.18796v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, examples, lemmas, propositions, theorems, corollaries, and open problem formulations in Xiaoquan Xu, *Some new results on well-filteredness of $T_0$-spaces*, `arXiv:2606.18796v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Order-compatible topologies & Smyth power spaces (Section 1)**: Characterization of order-compatible topologies ($\upsilon(P) \subseteq \tau \subseteq \alpha(P)$) and order-compatible $d$-topologies ($\text{dcpo}$ with $\upsilon(P) \subseteq \tau \subseteq \sigma(P)$), characterizations of $d$-spaces and sober spaces via closures of directed sets and irreducible closed sets (Propositions 1.1–1.2), sobriety of the upper topology on complete lattices (Proposition 1.3), and the basic properties and Heckmann–Keimel–Schalk characterization of the Smyth power space $P_S(X)$ (Lemmas 1.4–1.6, Theorem 1.7).
- **Topological Rudin lemma & well-filtered spaces (Section 2)**: Well-filtered spaces (Definition 2.1), equivalence of well-filteredness of $X$ with $P_S(X)$ being a $d$-space and closure of $\mathcal{Q}^*(X)$ under filtered intersections (Proposition 2.2, Corollary 2.3), well-filteredness of the Scott topology on complete lattices (Proposition 2.4), the topological Rudin lemma (Lemma 2.5), Rudin sets and well-filtered determined ($\mathsf{WD}$) sets (Definition 2.6, Lemma 2.7, Proposition 2.8, Corollary 2.9), and Noetherian posets via $\sigma(P) = \alpha(P)$ (Proposition 2.10).
- **Property Q & Heckmann's problem (Section 3)**: $Q$-semilattices (Definition 3.1, Remark 3.2), property Q (Definition 3.3), the main theorem that every $T_0$ $d$-space with property Q is well-filtered (Theorem 3.4), verification that $P_S(X)$ has property Q for every $T_0$-space $X$ (Proposition 3.5), and the affirmative answer to Heckmann's problem: $X$ is well-filtered if and only if $P_S(X)$ is well-filtered (Theorem 3.6).
- **Distributivity applications & open problem (Section 4)**: Directed-arbitrary and directed-compact distributivity (Definition 4.1), the separating example $L = \mathbb{N}^+ \cup \{\top, \bot\}$ (Example 4.2), well-filteredness criteria for complete lattices and $T_0$ $d$-spaces under directed-compact and directed-arbitrary distributivity (Theorems 4.3 and 4.5, Corollaries 4.4 and 4.6), and the formal statement and equivalent reformulation of the open problem on order-compatible $d$-topologies on complete lattices (Question 4.7).

## Module Map

- [`Papers/arxiv_2606_18796.lean`](Papers/arxiv_2606_18796/): Root umbrella importing all three formalization modules.
- [`Papers/arxiv_2606_18796/WellFilteredPrelim.lean`](Papers/arxiv_2606_18796/WellFilteredPrelim.lean): Sections 1 and 2 — order-compatible topologies (`IsOrderCompatibleTopology`), $d$-space and sobriety equivalences (`isDSpace_tfae`, `quasiSober_tfae`), topological Rudin lemma (`exists_isRudinSet_and_isIrreducible_subset`), Rudin and $\mathsf{WD}$ set characterizations (`isWellFilteredSpace_rudin_wd_tfae`), and separation witnesses.
- [`Papers/arxiv_2606_18796/PropertyQ.lean`](Papers/arxiv_2606_18796/PropertyQ.lean): Section 3 — $Q$-semilattices (`IsQSemilattice`), property Q (`HasPropertyQ`), Theorem 3.4 (`IsDSpace.isWellFilteredSpace_of_hasPropertyQ`), Proposition 3.5 (`hasPropertyQ_smythPower`), and Theorem 3.6 (`isWellFilteredSpace_iff_smythPower`).
- [`Papers/arxiv_2606_18796/Application.lean`](Papers/arxiv_2606_18796/Application.lean): Section 4 — directed-arbitrary and directed-compact distributivity (`IsDirectedArbitraryDistributive`, `IsDirectedCompactDistributive`), Example 4.2 (`DiamondNat`), Theorems 4.3 and 4.5, Corollaries 4.4 and 4.6, and Question 4.7 (`EveryOrderCompatibleDSpaceOnCompleteLatticeIsWellFiltered`).
- [`PaperLib/Topology/DomainTopology/SmythPower.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/DomainTopology/SmythPower.lean): Reusable domain-topology infrastructure for Smyth power spaces $P_S(X)$, upper topology sobriety on complete lattices, Scott topology well-filteredness on complete lattices, and Noetherian poset characterizations.
- `## Formalization Notes`: Record of formalization notes (`None.`).
