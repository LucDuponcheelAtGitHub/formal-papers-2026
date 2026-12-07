# Distortion of the Triangular Ratio Metric under Moebius Transformations

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Nasyrov, *Distortion of the triangular ratio metric under Moebius
transformations* (`arXiv:2605.25779`, `s-metric_under_moebius_transform_arx1.tex`).

## Scope

Every compiled theorem and corollary of the paper—Theorems `\ref{th1}`, `\ref{princ}`,
`\ref{supp}`, and `\ref{supp1}` together with Corollaries `\ref{cor1}`, `\ref{cor2}`, and
`\ref{cor3}`—is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no external axioms. All paper-specific declarations live inside
`namespace Papers.arxiv_2605_25779` and are built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`Metric.ball`, `Metric.triangularRatio`, `Complex.domainHyperbolicDist`,
`TauCeti.IsBallMoebius`, `EuclideanSpace`).

One proof-level discrepancy in the source proof of Corollary 2 (an intermediate claim that a sphere
reflection orthogonal to $\partial\mathbb{B}^n$ preserves the two-dimensional plane spanned by
$u, v, 0$ when $n \ge 3$) is documented with a formal counterexample in
`## Formalization Notes`; Corollary 2 itself holds unconditionally and is proved directly via
Beardon decomposition and higher-dimensional half-space inversion identities.

## Module Map

### Paper Modules (`Papers/arxiv_2605_25779/`)

- [`Papers/arxiv_2605_25779.lean`](Papers/arxiv_2605_25779/): top-level module exporting the full
  formalization.
- [`Defs.lean`](Papers/arxiv_2605_25779/Defs.lean): unit-disk Möbius automorphisms $f(z) = (z + a)/(1 + z a)$, rotated
  supporting half-planes $\mathbb{H}_\vartheta$, general supporting half-planes of planar domains,
  maximal inscribed focal ellipses, focal radii, contact points, and inward normals.
- [`HyperbolicSupport.lean`](Papers/arxiv_2605_25779/HyperbolicSupport.lean): weak and strict Hyperbolic Metric Principle
  (`theorem_princ`), convex-domain supporting half-plane representation, uniqueness of the
  supporting half-plane at contact points, angle-bisector reflection law (`theorem_supp`), and the
  unit-disk representation (`theorem_supp1`).
- [`MainTheorem.lean`](Papers/arxiv_2605_25779/MainTheorem.lean): supporting half-plane inequality on the ellipse image
  $x \mapsto 2 - \bar{x} z_1 - x \bar{z}_2$, core algebraic bound (`main_algebraic_bound`),
  preimage case analysis (Cases `(a)` and `(b)`), and Theorem 1 (`theorem_th1`) with sharpness of
  $1 + a$.
- [`BallMoebius.lean`](Papers/arxiv_2605_25779/BallMoebius.lean): canonical sphere reflections $\sigma_a$ orthogonal to
  $\partial B(0, 1)$ in any real inner product space, Beardon decomposition
  $F = \sigma_a \circ U$ for `TauCeti.IsBallMoebius`, and exact half-space inversion identities.
- [`Corollaries.lean`](Papers/arxiv_2605_25779/Corollaries.lean): two-sided unit-disk distortion bounds with sharpness of
  both constants (`corollary_cor1`), higher-dimensional unit-ball distortion bounds
  (`corollary_cor2`), contact-angle refinement (`corollary_cor3`), concrete non-degenerate
  witnesses (`witness_th1_cor1_cor3`, `witness_cor2_three_dim`), and the 3D counterexample to the
  intermediate plane-invariance claim in the proof of Corollary 2
  (`cor2_proof_plane_not_invariant_counterexample`).

### General Library Modules (`PaperLib/`)

- `PaperLib/Geometry/Metric/TriangularRatio.lean`: general theory of the triangular ratio metric
  `Metric.triangularRatio` on subsets of pseudometric spaces, domain monotonicity, isometry
  invariance, boundary infimum attainment, half-space reflection formulas, and unit-ball supremum
  representation in real inner product spaces.
- `PaperLib/Analysis/Complex/HyperbolicDomain/Principle.lean`: hyperbolicity of simply
  connected and convex proper planar domains, conformal invariance of
  `Complex.domainHyperbolicDist`, closed-form hyperbolic tangent formulas on disks and half-planes,
  and the strict Hyperbolic Metric Principle (`Complex.domainHyperbolicDist_lt_of_ssubset`).

## Result Correspondence

| Source item (`s-metric_under_moebius_transform_arx1.tex`) | Lean declaration |
|:--- |:--- |
| Theorem 1 (`\label{th1}`, lines 84–90) | `Papers.arxiv_2605_25779.theorem_th1` (`theorem_th1_upper`, `theorem_th1_sharp`) |
| Theorem 2 (`\label{princ}`, lines 119–121) | `Papers.arxiv_2605_25779.theorem_princ`, `theorem_princ_simplyConnected` |
| Theorem 3 (`\label{supp}`, lines 126–141) | `Papers.arxiv_2605_25779.theorem_supp` |
| Theorem 4 (`\label{supp1}`, lines 153–159) | `Papers.arxiv_2605_25779.theorem_supp1` |
| Corollary 1 (`\label{cor1}`, lines 276–282) | `Papers.arxiv_2605_25779.corollary_cor1` |
| Corollary 2 (`\label{cor2}`, lines 285–289) | `Papers.arxiv_2605_25779.corollary_cor2` (`ballMoebius_triangularRatio_bounds`) |
| Corollary 3 (`\label{cor3}`, lines 297–306) | `Papers.arxiv_2605_25779.corollary_cor3` (`contact_angle_distortion_bound`) |

## Formalization Notes

Paper: S. Nasyrov, *Distortion of the triangular ratio metric under Moebius transformations*
(`arXiv:2605.25779`, `s-metric_under_moebius_transform_arx1.tex`).

### 1. Plane-invariance step in the proof of Corollary 2

- **Location**: Proof of Corollary 2, `s-metric_under_moebius_transform_arx1.tex`,
  line 291 (`arXiv:2605.25779`).
- **Source claim**: In reducing the $n$-dimensional unit-ball distortion bound to the planar case,
  the proof states that *"for every $u$, $v \in \mathbb{B}^n$ any reflection keeps the
  two-dimensional plane $L$ containing $u$, $v$ and $0$"*, referring to the reflection $\sigma_a$
  with respect to the sphere orthogonal to $\partial\mathbb{B}^n$ mapping $0$ to $a = F(0)$.
- **Note**: For $n \ge 3$, the reflection $\sigma_a$ maps $0 \in L$ to $\sigma_a(0) = a$.
  Whenever $u, v \in \mathbb{B}^n$ span a two-dimensional plane $L$ that does not contain $a$, the
  image $\sigma_a(0) = a$ lies outside $L$, so $\sigma_a$ does not preserve $L$.
- **Formal counterexample**: Proved under standard Lean axioms in
  `Papers.arxiv_2605_25779.cor2_proof_plane_not_invariant_counterexample`
  (`Papers/arxiv_2605_25779/Corollaries.lean`), with $n = 3$,
  $a = (0, 0, \tfrac{1}{2}) \in \mathbb{B}^3$, $u = (\tfrac{1}{2}, 0, 0) \in \mathbb{B}^3$,
  $v = (0, \tfrac{1}{2}, 0) \in \mathbb{B}^3$, and $L = \mathrm{span}_{\mathbb{R}}\{u, v\}$,
  showing $0, u, v \in L$ while $\sigma_a(0) = a \notin L$. Joint satisfiability of all hypotheses
  of Corollary 2 on the same three-dimensional configuration is verified in
  `Papers.arxiv_2605_25779.witness_cor2_three_dim`.
- **Resolution**: The statement of Corollary 2 itself holds in every dimension $n$ (and indeed in
  any real inner product space). In `Papers/arxiv_2605_25779/BallMoebius.lean` and
  `Papers/arxiv_2605_25779/Corollaries.lean`, we prove `Papers.arxiv_2605_25779.corollary_cor2`
  directly via the Beardon decomposition $F = \sigma_a \circ U$
  (`Papers.arxiv_2605_25779.exists_linearIsometryEquiv_comp_ballReflection`), exact
  higher-dimensional half-space inversion formulas under $\sigma_a$, and an orthogonal-projection
  reduction onto the planar algebraic bound (`Papers.arxiv_2605_25779.main_algebraic_bound`).

## Source & Attribution

- **Title**: *Distortion of the triangular ratio metric under Moebius transformations*
- **Author(s)**: S. Nasyrov
- **Copyright**: Copyright © 2026 S. Nasyrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25779 (`arXiv:2605.25779v3`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
