# Long Lattice Paths with No Three Collinear Vertices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Korsky's *Long Lattice Paths with No Three Collinear Vertices*
(`arXiv:2608.07906`, source file `Lattice.tex`).

## Source & Attribution

- **Title**: *Long Lattice Paths with No Three Collinear Vertices*
- **Author(s)**: Samuel Korsky
- **Copyright**: Copyright © 2026 Samuel Korsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07906 (`arXiv:2608.07906v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems from Sections 1–6 of `Lattice.tex` are
formalized completely with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). In particular, both the local Gaussian bound (including Fourier
inversion, unimodality/log-concavity of discrete uniform convolutions, and Hoeffding tail bounds)
and the weighted point-mass bound for differences of independent discrete uniform sums are proved
directly on Mathlib's `MeasureTheory` and `ProbabilityTheory` infrastructure.

## Main Results

- **Main Theorem (`main_lower_bound`)**: There exist constants $C_0 > 0$ and $D_0 \in \mathbb{N}$
  such that for all $d \ge D_0$,
  $$\log_2 \log_2 L(d) \ge \frac{2}{5} d - C_0,$$
  where $L(d) \in \mathbb{N} \cup \{\infty\}$ (`maxThreeFreePathLength d`) is the supremum of the
  lengths of standard-basis paths in $\mathbb{Z}^d$ whose vertex sets contain no three collinear
  points.
- **General Amplification Rate (`generalRate_lower_bound`, `rate_four_eq`, `rate_lt_two_fifths`)**:
  For every integer $p \ge 3$, $\log_2 \log_2 L(d) \ge \frac{\log_2 p}{p + 1} d - O_p(1)$ for all
  sufficiently large $d$, and $p = 4$ uniquely maximizes $\frac{\log_2 p}{p + 1}$ among integers
  $p \ge 3$.
- **Finite Planar Walks (`swalk_projection`)**: There exist $C > 0$ and $N_0 \in \mathbb{N}$ such
  that for every $n \ge N_0$, there is a finite step set
  $S \subseteq \{1\} \times \{1, \ldots, (n + 1)^3\} \subseteq \mathbb{Z}^2$ with
  $|S| \le \frac{5}{2} \log_2 \log_2 n + C$ and an $S$-walk of $n$ steps having distinct vertices
  and no three collinear points.

## Section-to-Module Mapping

| Source section | Source labels (`Lattice.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | `thm:main`, `eq:main-loglog` | `Words.lean`, `Iteration.lean` | `StandardBasisPath`, `HasNoCollinearTriple`, `maxThreeFreePathLength`, `log2Log2ENat`, `main_lower_bound` |
| Section 2 (Words and a Periodic Reduction) | `eq:path-from-steps`, `eq:average-increment`, `eq:bad-pair`, `def:marked-word`, `prop:seed`, `lem:periodic-reduction` | `Words.lean` | `prefixCount`, `intervalCount`, `intervalAvg`, `IsBadPair`, `IsThreeFree`, `pathOfWord`, `wordOfPath`, `standardBasisPathEquiv`, `hasNoCollinearTriple_pathOfWord_iff`, `periodicWord`, `isInfBadPair_periodicWord_iff`, `IsMarkedThreeFree`, `exists_markedThreeFree_half` |
| Section 3 (Point-Probability Bounds) | `lem:local-gaussian`, `lem:weighted-uniform-sums` | `ProbabilityBounds.lean` | `uniformSymmFinset`, `uniformSymmMeasure`, `localGaussian_bound_pi`, `localGaussian_bound`, `weightedUniformSums_bound` |
| Section 4 (Amplification) | `prop:amplification` | `AmplificationAux.lean`, `Amplification.lean` | `weightedUniformSums_finset_bound`, `doubleSum_AB_bound`, `blockCounts`, `blockLetter`, `sigmaRank`, `splitLetter`, `amplification` |
| Section 5 (Iteration) | `prop:general-rate`, `thm:main` | `Iteration.lean` | `generalRate_lower_bound`, `rate_four_eq`, `rate_lt_two_fifths`, `main_lower_bound` |
| Section 6 (Finite Planar Walks) | `thm:swalk-projection`, `eq:step-set-box`, `eq:step-set-size` | `Planar.lean` | `IsSWalk`, `swalkBox`, `exists_swalk_of_threeFree`, `swalk_projection` |

## Verification

Build and check the umbrella target from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_07906'
lake exe axioms --module 'Papers.arxiv_2608_07906'
```
