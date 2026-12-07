# A Counterexample to an Eternal Domination Conjecture (`arXiv:2609.11500v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tom Adamczewski and William F. Klostermeyer, *"A Counterexample to an
Eternal Domination Conjecture"* (`arXiv:2609.11500v1`, submitted 2026-09-10, updated 2026-09-11),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four localized statement discrepancies in Section 3 of Tom Adamczewski and
William F. Klostermeyer, *"A Counterexample to an Eternal Domination Conjecture"*,
`arXiv:2609.11500v1` (submitted 2026-09-10, updated 2026-09-11,
https://arxiv.org/abs/2609.11500v1; compiled source
`counterexample.tex`). None of these discrepancies affect the
validity of the paper's main result: the complement $G = \overline{H}$ of the $243$-vertex
Berlekamp–van Lint–Seidel graph satisfies $\gamma(G) = \gamma^\infty(G) = 3 < 6 \le \theta(G)$,
refuting the $\gamma$–$\theta$ Conjecture.

All counterexamples and amended statements below are proved under standard Lean axioms in
`Papers/arxiv_2609_11500/Errata.lean` (and `Papers/arxiv_2609_11500/SpectrumAndClique.lean`).

---

### 1. Domination Number Written for $H$ Instead of $G = \overline{H}$

- **Source location**: `arXiv:2609.11500v1`, Section 3, `counterexample.tex`, line 170:
  > *"Let $H$ be the Berlekamp-van Lint-Seidel graph: a strongly regular graph with 243 vertices
  > with each vertex having degree 22. ... Let $G=(V, E)$ be the complement of this graph. It is
  > easy to write a short computer program to verify that $\gamma(H) = 3$."*
- **Explanation**: Because $H$ is $22$-regular on $243$ vertices, every closed neighborhood $N_H[v]$
  contains $23$ vertices, so any dominating set $D$ of $H$ satisfies $23\,|D| \ge 243$ and hence
  $\gamma(H) \ge \lceil 243 / 23 \rceil = 11 \ne 3$. As the immediately following sentences confirm
  (*"Therefore, no two vertices of $G$ can possibly dominate all 243 vertices"*), $\gamma(H) = 3$ is
  a typographical slip for $\gamma(G) = 3$ on the complement graph $G = \overline{H}$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2609_11500.errata_bvsGraph_dominationNumber_bounds` and
    `Papers.arxiv_2609_11500.errata_bvsGraph_dominationNumber_ne_three` (`Papers/arxiv_2609_11500/Errata.lean`)
    prove $11 \le \gamma(\mathrm{bvsGraph}\ i)$ and $\gamma(\mathrm{bvsGraph}\ i) \ne 3$ for every
    coordinate puncture $i : \mathrm{Fin}\ 12$ of the extended ternary Golay code.
- **Sharp amended statement**:
  - `Papers.arxiv_2609_11500.dominationNumber_bvsComplGraph` (`Papers/arxiv_2609_11500/SpectrumAndClique.lean`)
    and `Papers.arxiv_2609_11500.errata_bvsComplGraph_dominationNumber_repaired`
    (`Papers/arxiv_2609_11500/Errata.lean`) prove $\gamma(\mathrm{bvsComplGraph}\ i) = 3$.

---

### 2. Complement Strongly Regular Valency Written as $198$ Instead of $220$

- **Source location**: `arXiv:2609.11500v1`, Section 3, `counterexample.tex`, lines
  170–171:
  > *"In fact, since $H$ is strongly regular with parameters $(243, 22, 1, 2)$, $G$ is strongly
  > regular with parameters $(243, 198, 199, 200)$."*
- **Explanation**: The complement of a strongly regular graph $\mathrm{SRG}(n, k, \ell, \mu)$ has
  valency $k' = n - k - 1$ (and common-neighbor counts $\ell' = n - 2k + \mu - 2$,
  $\mu' = n - 2k + \ell$). For $(n, k, \ell, \mu) = (243, 22, 1, 2)$, $\ell' = 243 - 44 + 2 - 2 =
  199$ and $\mu' = 243 - 44 + 1 = 200$, while the valency is $k' = 243 - 22 - 1 = 220$ (subtracting
  $2k = 44$ instead of $k = 22$ gives $198$; note also line 181, which states the intended degree
  *"$G$ is $220$-regular"*). Moreover, no finite simple graph can satisfy
  $\mathrm{SRG}(243, 198, 199, 200)$, since $k = 198 < 199 = \ell$ violates the double-counting
  identity $k(k - \ell - 1) = (n - k - 1)\mu$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2609_11500.errata_not_isSRGWith_243_198_199_200` (`Papers/arxiv_2609_11500/Errata.lean`)
    proves `¬ G.IsSRGWith 243 198 199 200` for every finite simple graph $G$, and
    `Papers.arxiv_2609_11500.errata_bvsComplGraph_not_srg_198` specializes this to $G = \mathrm{bvsComplGraph}\ i$.
- **Sharp amended statement**:
  - `Papers.arxiv_2609_11500.bvsComplGraph_isSRGWith` (`Papers/arxiv_2609_11500/SpectrumAndClique.lean`) and
    `Papers.arxiv_2609_11500.errata_bvsComplGraph_srg_repaired` (`Papers/arxiv_2609_11500/Errata.lean`) prove
    that $\mathrm{bvsComplGraph}\ i$ is strongly regular with parameters $(243, 220, 199, 200)$.

---

### 3. Delsarte–Hoffman Clique Inequality Stated for Arbitrary Regular Graphs

- **Source location**: `arXiv:2609.11500v1`, Section 3, `counterexample.tex`, lines
  181–185:
  > *"$G$ is $220$-regular and its smallest eigenvalue is $s=-5$. Applying the Delsarte-Hoffman's
  > bound [2] for the clique number of a regular graph: $\omega(G) \le 1 - \frac{k}{s}$, where $k$
  > is the degree and $s$ is the smallest eigenvalue."*
- **Explanation**: For a general nonempty finite $k$-regular graph ($k \ge 1$) with smallest
  adjacency eigenvalue $s < 0$, Hoffman's ratio bound gives the independence bound
  $\alpha(G) \le \frac{-n s}{k - s}$, which implies the *chromatic* lower bound
  $1 - \frac{k}{s} \le \frac{n}{\alpha(G)} \le \chi(G)$, rather than the *clique* upper bound
  $\omega(G) \le 1 - \frac{k}{s}$. On general connected $k$-regular graphs $\omega(G)$ can strictly
  exceed $1 - \frac{k}{s}$: for example, the triangular prism $\overline{C_6}$ is connected and
  $3$-regular on $6$ vertices with spectrum $\{3^{(1)}, 1^{(1)}, 0^{(2)}, (-2)^{(2)}\}$ (so
  $s = -2$) and contains two disjoint triangles ($\omega(\overline{C_6}) = 3$), whereas
  $1 - \frac{3}{-2} = \frac{5}{2} < 3$. However, when $G$ is *strongly regular*
  ($\mathrm{SRG}(n, k, \ell, \mu)$ with $\mu > 0$ and $k + 1 < n$, as holds for the paper's graph
  $G = \overline{H}$), applying Hoffman's independence bound to the complement $\overline{G}$ and
  relating the eigenvalues of $G$ and $\overline{G}$ via Euler's quadratic identity yields
  Delsarte's clique bound $\omega(G) = \alpha(\overline{G}) \le 1 - \frac{k}{s}$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2609_11500.errata_regular_delsarte_clique_disproof` and
    `Papers.arxiv_2609_11500.errata_not_forall_regular_cliqueNum_le_delsarte`
    (`Papers/arxiv_2609_11500/Errata.lean`, building on
    `SimpleGraph.delsarte_bound_fails_compl_cycleGraph_six` in
    `PaperLib/Combinatorics/SpectralGraph/SrgCliqueBound.lean`) prove that `(cycleGraph 6)ᶜ` is
    connected and $3$-regular on `Fin 6` with least adjacency eigenvalue $-2$ and clique number $3$,
    satisfying $1 - 3 / (-2) = 5 / 2 < 3 = \omega((cycleGraph\ 6)^c)$.
- **Sharp amended statements**:
  - **Strongly regular clique bound**: `Papers.arxiv_2609_11500.errata_srg_delsarte_clique_repaired` and
    `Papers.arxiv_2609_11500.errata_srg_least_eigenvalue_clique_repaired`
    (`Papers/arxiv_2609_11500/Errata.lean`) prove that for every strongly regular graph
    `G.IsSRGWith n k ℓ μ` with `0 < μ` and `k + 1 < n`, its least adjacency eigenvalue $s$ satisfies
    $s < 0$ and $\omega(G) \le 1 - k / s$ (giving $\omega(\mathrm{bvsComplGraph}\ i) \le 45$ in
    `Papers.arxiv_2609_11500.cliqueNum_bvsComplGraph_le`).
  - **General regular chromatic bound**: `Papers.arxiv_2609_11500.errata_regular_hoffman_chromatic_repaired`
    (`Papers/arxiv_2609_11500/Errata.lean`) proves that for every nonempty finite $k$-regular simple
    graph $G$ with $1 \le k$ and least adjacency eigenvalue $\mu$, $1 - k / \mu \le \chi(G)$.

---

### 4. Clique Bound Written as $\omega(H) \le 45$ in the Deduction of $\theta(G) \ge 5$

- **Source location**: `arXiv:2609.11500v1`, Section 3, `counterexample.tex`, lines
  194–199:
  > *"Substituting gives $\omega(G) \le 1 - \frac{220}{-5} = 1 + 44 = 45$. Therefore
  > $\omega(H) \le 45$, which implies $\theta(G) \ge 5$."*
- **Explanation**: Although $\omega(H) \le 45$ happens to hold on the Berlekamp–van Lint–Seidel
  graph $H$ (since $\ell(H) = 1$ gives $\omega(H) = 3$), the implication
  $\omega(H) \le 45 \implies \theta(\overline{H}) \ge 5$ is not valid on $243$-vertex graphs:
  $\theta(\overline{H}) = \chi(H)$ can be small even when $\omega(H)$ is small. For instance, the
  $243$-cycle $H_0 = C_{243}$ is connected and $2$-regular on $243$ vertices with connected
  $240$-regular complement $\overline{C_{243}}$ and $\omega(C_{243}) = 2 \le 45$, yet
  $\theta(\overline{C_{243}}) = \chi(C_{243}) = 3 < 5$. Replacing the typographical $\omega(H) \le
  45$ by the just-proved inequality $\omega(G) \le 45$ on the $243$-vertex graph $G = \overline{H}$
  immediately gives $243 \le \omega(G)\,\theta(G) \le 45\,\theta(G)$, hence the sharper bound
  $\theta(G) \ge \lceil 243 / 45 \rceil = 6 \ge 5$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2609_11500.errata_clique_compl_theta_disproof` and
    `Papers.arxiv_2609_11500.errata_exists_graph_243_clique_le_45_compl_theta_lt_five`
    (`Papers/arxiv_2609_11500/Errata.lean`) prove on `cycleGraph 243 : SimpleGraph (Fin 243)` that
    both `cycleGraph 243` and `(cycleGraph 243)ᶜ` are connected and regular,
    `(cycleGraph 243).cliqueNum = 2 ≤ 45`, and `PaperLib.SimpleGraph.cliqueCoverNumber (cycleGraph 243)ᶜ = 3` (`< 5`).
- **Sharp amended statements**:
  - `Papers.arxiv_2609_11500.errata_card_243_clique_implies_theta_repaired`,
    `Papers.arxiv_2609_11500.errata_bvsComplGraph_clique_implies_theta_repaired`,
    `Papers.arxiv_2609_11500.errata_bvsComplGraph_clique_implies_five_le_theta_repaired`, and
    `Papers.arxiv_2609_11500.errata_bvsComplGraph_theta_repaired` (`Papers/arxiv_2609_11500/Errata.lean`) prove
    that $\omega(G) \le 45$ on any $243$-vertex simple graph $G$ forces $6 \le \theta(G)$ and hence
    $5 \le \theta(G)$, and establish both bounds unconditionally for $G = \mathrm{bvsComplGraph}\ i$.

## Source & Attribution

- **Title**: *A Counterexample to an Eternal Domination Conjecture*
- **Author(s)**: Tom Adamczewski, William F. Klostermeyer
- **Copyright**: Copyright © 2026 Tom Adamczewski, William F. Klostermeyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11500v1 (`arXiv:2609.11500v1`, submitted 2026-09-10, updated 2026-09-11); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2609_11500/` and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (including conceptual algebraic proofs replacing the preprint's external Python computer search and formal repairs of minor Section 3 statement discrepancies documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, general bound, concrete small-graph example, spectral calculation, clique-covering
estimate, dominating-triple enumeration, eternal domination argument, and main theorem proved in
`arXiv:2609.11500v1` is formalized on canonical `SimpleGraph` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound` — zero custom axioms and zero unproved
conjecture assumptions on the main theorems):

- **Algebraic proof in place of computer search**: Where Section 3 and the Appendix of
  `arXiv:2609.11500v1` invoke an external Python script to enumerate the $1{,}987{,}821$ dominating
  triples of $G = \overline{H}$ and check that every unoccupied vertex attack can be defended,
  `Papers/arxiv_2609_11500/EternalCounterexample.lean` proves both claims conceptually for all
  twelve coordinate punctures $i \in \mathrm{Fin}\ 12$ of the extended ternary Golay code using the
  strongly regular parameters $\mathrm{SRG}(243, 22, 1, 2)$ and minimum-distance coset cancellation
  ($d_{\min} = 5$) in the $[11, 6, 5]_3$ punctured ternary Golay code.
- **Background survey remarks**: Passing literature citations mentioned without proof in Sections
  2–3 (the extremal $n \le 10$ order bound for $4$-chromatic triangle-free graphs, Virgile's catalog
  of $10$- and $11$-vertex graphs with $\gamma^\infty < \theta$, and the special cases of the
  $\gamma$–$\theta$ Conjecture for triangle-free graphs, graphs of maximum degree at most $3$, and
  planar graphs established in cited papers) are external background survey remarks rather than
  proved results of `arXiv:2609.11500v1`.
- **Statement discrepancies**: Four localized typographical/statement discrepancies in Section 3 of
  `arXiv:2609.11500v1` are documented with compiling counterexamples and sharp amended theorems in
  `## Formalization Notes` and `Papers/arxiv_2609_11500/Errata.lean`. None affect the paper's main disproof of
  the $\gamma$–$\theta$ Conjecture.

## Reusable Mathematical Infrastructure (`PaperLib/`)

General graph-theoretic and coding-theoretic prerequisites developed for this formalization reside
in reusable `PaperLib` modules:

- `PaperLib/Combinatorics/Domination/EternalDomination.lean` (`PaperLib.Combinatorics.Domination.EternalDomination`):
  two-player eternal domination (`SimpleGraph.IsEternalDomMove`,
  `SimpleGraph.IsEternalDominatingFamily`, `SimpleGraph.IsWinningEternalDomStrategy`,
  `SimpleGraph.IsInfiniteWinningEternalDomStrategy`, `SimpleGraph.IsEternalDominatingSet`,
  `SimpleGraph.eternalDominationNumber`), equivalence of finite-horizon strategies, infinite
  strategies, and invariant dominating families, the sandwich inequalities
  $\gamma(G) \le \alpha(G) \le \gamma^\infty(G) \le \theta(G)$, and exact evaluations on $K_n$,
  $\overline{K_n}$, $C_4$, and $C_5$.
- `PaperLib/Combinatorics/StructuralDecomposition/WeakPerfect.lean`: Lovász's Weak Perfect Graph
  Theorem (`PaperLib.SimpleGraph.weakPerfectGraphTheorem`,
  `PaperLib.SimpleGraph.isPerfect_compl_iff_weak`) proved via
  vertex replication under standard Lean axioms, together with $\alpha(G) = \theta(G)$ for finite
  Berge-perfect graphs (`PaperLib.SimpleGraph.IsPerfect.indepNum_eq_cliqueCoverNumber`).
- `PaperLib/Combinatorics/SpectralGraph/SrgCliqueBound.lean`: complement adjacency spectrum of
  regular and strongly regular graphs, Delsarte's clique bound
  $\omega(G) \le 1 - k / s$ for strongly regular graphs
  (`SimpleGraph.IsSRGWith.cliqueNum_le_one_sub_div`), the clique-covering inequality
  $|V| \le \omega(G)\,\theta(G)$, and the triangular-prism sharpness witness `(cycleGraph 6)ᶜ`.
- `PaperLib/InformationTheory/Coding/CosetGraphSRG.lean` (building on
  `PaperLib/InformationTheory/Coding/TernaryGolay.lean`): strongly regular coset graphs of
  linear codes with covering radius $2$ and minimum distance $\ge 5$, the $[11, 6, 5]_3$ punctured
  ternary Golay code (`TauCeti.punctureAt TauCeti.TernaryGolay.code i`), and the Berlekamp–van
  Lint–Seidel graph `SimpleGraph.berlekampVanLintSeidelGraph i` (`SRG(243, 22, 1, 2)` and
  complement `SRG(243, 220, 199, 200)`).

## Paper Section-to-Module Mapping

| Paper Section (`counterexample.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`Definitions`, lines 80–94) | `Papers/arxiv_2609_11500/Preliminaries.lean` | `Papers.arxiv_2609_11500.cliqueCoverNumber_eq_chromaticNumber_compl`, `Papers.arxiv_2609_11500.perfect_indepNum_eq_cliqueCoverNumber`, `Papers.arxiv_2609_11500.perfect_indepNum_eq_toNat_cliqueCoverNumber` |
| Section 2 (`Eternal Domination`, Fact 2.1, lines 95–154) | `Papers/arxiv_2609_11500/Preliminaries.lean` | `Papers.arxiv_2609_11500.factED_bound`, `Papers.arxiv_2609_11500.cycleGraph_five_eternalDomination`, `Papers.arxiv_2609_11500.grotzschGraph_triangleFree`, `Papers.arxiv_2609_11500.grotzschGraph_chromaticNumber`, `Papers.arxiv_2609_11500.grotzschCompl_eternalDominationNumber`, `Papers.arxiv_2609_11500.grotzschCompl_separation` |
| Section 3 (`The Gamma-Theta Conjecture`, Conjecture 3.1, lines 156–167) | `Papers/arxiv_2609_11500/Preliminaries.lean` | `Papers.arxiv_2609_11500.GammaThetaConjecture`, `Papers.arxiv_2609_11500.not_gammaThetaConjecture_of_counterexample`, `Papers.arxiv_2609_11500.gammaThetaConjecture_of_isPerfect` |
| Section 3 (Berlekamp–van Lint–Seidel complement, domination number, spectrum, clique & $\theta$ bounds, lines 169–199) & Appendix | `Papers/arxiv_2609_11500/SpectrumAndClique.lean` | `Papers.arxiv_2609_11500.bvsGraph`, `Papers.arxiv_2609_11500.bvsComplGraph`, `Papers.arxiv_2609_11500.bvsGraph_isSRGWith`, `Papers.arxiv_2609_11500.bvsComplGraph_isSRGWith`, `Papers.arxiv_2609_11500.dominationNumber_bvsComplGraph`, `Papers.arxiv_2609_11500.spectrumMultiset_bvsComplGraph`, `Papers.arxiv_2609_11500.eigenvalues₀_last_bvsComplGraph`, `Papers.arxiv_2609_11500.cliqueNum_bvsComplGraph_le`, `Papers.arxiv_2609_11500.six_le_cliqueCoverNumber_bvsComplGraph`, `Papers.arxiv_2609_11500.five_le_cliqueCoverNumber_bvsComplGraph` |
| Abstract & Section 3 ($1{,}987{,}821$ dominating triples, $\gamma^\infty(G) = 3$, disproof of Conjecture 3.1, lines 63–65, 209–217) | `Papers/arxiv_2609_11500/EternalCounterexample.lean` | `Papers.arxiv_2609_11500.dominationCount_three_bvsComplGraph`, `Papers.arxiv_2609_11500.bvsGraph_eq_add_sub_add_sub_of_adj`, `Papers.arxiv_2609_11500.bvsComplGraph_all_dom3_defend`, `Papers.arxiv_2609_11500.isEternalDominatingFamily_dom3_bvsComplGraph`, `Papers.arxiv_2609_11500.eternalDominationNumber_bvsComplGraph`, `Papers.arxiv_2609_11500.bvsComplGraph_counterexample_invariants`, `Papers.arxiv_2609_11500.exists_graph_card_243_counterexample`, `Papers.arxiv_2609_11500.not_gammaThetaConjecture` |
| Section 3 statement discrepancies & adjusted formulations (lines 170–199) | `Papers/arxiv_2609_11500/Errata.lean` | `Papers.arxiv_2609_11500.errata_bvsGraph_dominationNumber_bounds`, `Papers.arxiv_2609_11500.errata_not_isSRGWith_243_198_199_200`, `Papers.arxiv_2609_11500.errata_regular_delsarte_clique_disproof`, `Papers.arxiv_2609_11500.errata_srg_least_eigenvalue_clique_repaired`, `Papers.arxiv_2609_11500.errata_regular_hoffman_chromatic_repaired`, `Papers.arxiv_2609_11500.errata_clique_compl_theta_disproof`, `Papers.arxiv_2609_11500.errata_card_243_clique_implies_theta_repaired` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
lake exe module-system Papers
```
