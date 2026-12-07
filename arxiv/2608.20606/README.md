# Ptolemaic Negative Type and the Values $q(6)$ and $q(7)$ (`arXiv:2608.20606`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eren Ercan, *"Ptolemaic negative type and the values $q(6)$ and $q(7)$"* (`arXiv:2608.20606`), proving every numbered definition, lemma, proposition, theorem, corollary, and proof argument of the paper—including the exact Bernstein cube certificate, the four-point partial-correlation bounds, the one- and two-anchor inequalities, covariant coefficient transport under metric inversion, the five- and six-point universal Ptolemaic negative-type exponents $P(5) = \log_2(9/4)$ and $P(6) = 1$, and the Baker–Huh–Kummer–Lorscheid triangular-hyperfield thresholds $q(6) = \log_2(9/4)$ and $q(7) = 1$—strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Ptolemaic negative type and the values q(6) and q(7)*
- **Author(s)**: Eren Ercan
- **Copyright**: Copyright © 2026 Eren Ercan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20606 (`arXiv:2608.20606v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional results formalized**:
  - Universal Ptolemaic negative-type exponents $P(5) = \log_2(9/4)$ and $P(6) = 1$, together with sharp witnesses $\operatorname{CS}(2, 3)$ and $\operatorname{CS}(3, 3)$, strictness on $[1, q_*)$, and the $q_*$-equality system.
  - Baker–Huh–Kummer–Lorscheid (BHKL) triangular-hyperfield inclusion correspondence $q(n) = P(n - 1)$ (`n ≥ 4`), the exact values $q(6) = \log_2(9/4)$ and $q(7) = 1$, and verification of the BHKL uniform rank-2 threshold conjecture at $n = 6$ and $n = 7$.
- **Conditional / open remarks formalized**:
  - The general BHKL uniform threshold formula for all $n \ge 4$ remains open (`Matroid.BHKLUniformThresholdConjecture` in `PaperLib.Combinatorics.MatroidHodge.TriangularThreshold`).
  - Section 10 remarks reducing $P(7) = 2\log_2(4/3)$ to the $3+4$ sign pattern and $P(8) = \log_2(5/3)$ to the $3+5$ sign pattern are formalized as explicit conditional theorems in `Papers.arxiv_2608_20606.MainTheorem`.

## Module Structure

### Shared Foundation Modules (`PaperLib/`)

- `PaperLib.Geometry.Metric.PtolemaicSpace`: Ptolemaic metric spaces (`Metric.IsPtolemaic`), metric inversion (`Metric.PtolemyInversion`), complete split graph metrics (`Metric.CompleteSplit`), and inner-product Ptolemaic spaces.
- `PaperLib.Algebra.Hyperstructure.TriangularHyperfield`: Viro's triangular hyperfields $\mathbb{T}_q$ (`TriangularHyperfield`) over `KrasnerHyperfield`.
- `PaperLib.Geometry.Metric.PtolemaicNegativeType`: Schoenberg $q$-negative type (`Metric.HasNegType`, `Metric.HasStrictNegType`), Bernstein monotonicity (`Metric.HasNegType.mono`), generalized roundness, copositive Schur closure, and universal Ptolemaic exponents $P(m)$ (`Metric.universalPtolemaicNegTypeExp`).
- `PaperLib.Combinatorics.MatroidHodge.TriangularThreshold`: weak Grassmannians over Krasner hyperfields, projective Lorentzian space, the equivalence $q(n) = P(n - 1)$ (`Matroid.unifTwoThreshold_eq_universalPtolemaicNegTypeExp`), and `Matroid.BHKLUniformThresholdConjecture`.

### Paper Modules (`Papers/arxiv_2608_20606/`)

| Module | Main Contents | Source Labels |
|:--- |:--- |:--- |
| `TwoSummandAndCube.lean` | Sharp two-summand inequality, Schoenberg/Schur/partial correlation definitions, Bernstein cube inequalities and equality faces | `lem:two-summand`, `def:section-correlation`, `thm:cube`, `cor:cube-equality` |
| `StarAndDoubleGeodesic.lean` | Crossing Ptolemy face, projective star formula, cube specialization, double-geodesic correlation bounds | `prop:mismatch`, `thm:star-formula`, `lem:specialization`, `thm:double-geodesic`, `cor:qstar-boundary` |
| `CouplingChamber.lean` | Bernoulli-coupling parametrization and simplex chamber | `thm:coupling-chart`, `\eqref{eq:simplex-chamber}` |
| `EndpointPrinciple.lean` | Schur-complement pencil strict local maximum principle | `thm:endpoint-principle` |
| `StarAndLineEstimates.lean` | Three-leaf star and four-point line partial-correlation bounds | `prop:star-elementary`, `prop:line-bound`, `\eqref{eq:endpoint-constant-comparison}` |
| `GeodesicReduction.lean` | Shared geodesic segment, positive correlations reduce to a line, inversion covariance, complete double-geodesic face | `lem:shared-segment`, `lem:positive-to-line`, `lem:inversion`, `thm:full-double-geodesic`, `rem:pseudometric-boundary` |
| `OneAnchor.lean` | One-anchor negative-type inequality, stability, subunit regime, ordered copositive Schur closure | `thm:one-anchor`, `prop:one-anchor-subunit`, `lem:copositive-closure`, `\eqref{eq:three-variable-copositive}` |
| `CoefficientTransport.lean` | Ptolemaic inversion, local potential, covariant coefficient transport, adjacent/balanced/parity support reductions | `lem:ptolemy-inversion`, `thm:transport`, `thm:neighbor-reduction`, `thm:balanced-reduction`, `cor:balanced-redundant`, `cor:parity-support` |
| `GeodesicInsertion.lean` | Sharp geodesic-insertion correlation theorem and `q_*` uniqueness | `thm:geodesic-section`, `thm:geodesic-insertion`, `\eqref{eq:qstar-main}` |
| `TransverseSchur.lean` | Four-point Schur-complement lower bound and sharpness | `prop:transverse`, `\eqref{eq:transverse}`, `\eqref{eq:pair-lower}` |
| `TwoAnchor.lean` | Two-anchor negative-type inequality and complete-split constants (`r = 2, 3, 4`) | `thm:two-anchor`, `\eqref{eq:gap-decomposition}`, `\eqref{eq:two-anchor-stability}`, `cor:split-two` |
| `FivePoint.lean` | `P(5) = log_2(9/4)`, strictness below `q_*`, equality system, `q(6) = log_2(9/4)` | `thm:five-point`, `thm:five-point-stability`, `\eqref{eq:equality-system}`, `cor:q6` |
| `SixPoint.lean` | `P(6) = 1`, `CS(3, 3)` sharpness, `q(7) = 1`, BHKL check at `n = 7` | `thm:P6`, `cor:q7` |
| `MainTheorem.lean` | Main theorem summary (`P(5), P(6), q(6), q(7)`, BHKL at `n = 6, 7`) and 7/8-point sign-pattern reductions | `thm:main`, Section 10 |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_20606'
```
