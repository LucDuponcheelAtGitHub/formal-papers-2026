# Spectral Extremal Graphs without a $K_k$-Factor

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Spectral Extremal Graphs without a $K_k$-Factor* by Cunxiang Duan,
Tingting Han, and Lin-Peng Zhang (`arXiv:2609.21529`).

## Source & Attribution

- **Title**: *Spectral Extremal Graphs without a $K_k$-Factor*
- **Author(s)**: Cunxiang Duan, Tingting Han, Lin-Peng Zhang
- **Copyright**: Copyright © 2026 Cunxiang Duan, Tingting Han, Lin-Peng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21529 (`arXiv:2609.21529v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate claims, lemmas, the main extremal theorem, and the open
small-order problem statement in `main-15.tex` (`arXiv:2609.21529`)
are formalized faithfully inside `namespace Papers.arxiv_2609_21529`:

- **Main theorem (`Theorem \ref{thm:main}`)**: For integers $k \ge 3$ and $m \ge 2k - 1$, every
  simple graph $G$ of order $n = km$ containing no $K_k$-factor satisfies
  $\rho(G) \le \rho(H_{n,k})$, where $H_{n,k} = K_{k-2} \vee (K_{n-k+1} \cup K_1)$, with equality
  if and only if $G \cong H_{n,k}$.
- **Open small-order problem (`Problem 1.2`)**: Formulated as the predicate
  `SmallOrderExtremalProblem.{u}` for the range $k \le m \le 2k - 2$.

## Module Map

| Module | Contents | Source Location |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2609_21529/Defs.lean) | `HasCliqueFactor`, equitable-coloring bridge, $H_{n,k}$ (`extremalGraph`), $K_a \vee \overline{K_b}$ (`completeSplitGraph`), non-vacuity witness | `main-15.tex:37-48, 60-64, 129-138, 616-620` |
| [StructuralDichotomy.lean](Papers/arxiv_2609_21529/StructuralDichotomy.lean) | Turán complement gap, sparse-complement decomposition (`Claim \ref{Claim1}`), `Lemma \ref{cor:structural-dichotomy}` | `main-15.tex:199-314` |
| [EquitablePartition.lean](Papers/arxiv_2609_21529/EquitablePartition.lean) | Graph equitable partitions (`Definition \ref{def:cve}`), quotient characteristic polynomial divisibility and spectral-radius equality (`Lemma \ref{lem:cve}`) | `main-15.tex:320-326` |
| [LocalSpectral.lean](Papers/arxiv_2609_21529/LocalSpectral.lean) | Local spectral exclusion via Motzkin–Straus and Collatz–Wielandt estimates (`Lemma \ref{lem:local-spectral-exclusion}`) | `main-15.tex:328-539` |
| [SpectralClaims.lean](Papers/arxiv_2609_21529/SpectralClaims.lean) | Lower spectral bound on $H_{n,k}$ (`Claim \ref{lem:lower-spectral}`), connectedness of spectral-maximal graphs (`Claim \ref{connectness}`), complete split spectral bound (`J_{m,k}`) | `main-15.tex:546-591, 616-640` |
| [MainTheorem.lean](Papers/arxiv_2609_21529/MainTheorem.lean) | Minimum-degree bound (`Claim \ref{lem:core-spectral}`), uniqueness and `Theorem \ref{thm:main}`, `SmallOrderExtremalProblem` | `main-15.tex:142-152, 182-184, 593-671` |
| [../arxiv-2609.21529.lean](Papers/arxiv_2609_21529/) | Root umbrella importing all submodules | — |
