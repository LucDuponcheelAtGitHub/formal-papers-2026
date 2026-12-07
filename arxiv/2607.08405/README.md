# A Capacitary Approach to Lyapunov-Type Inequalities for Elliptic Problems on Weighted Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.08405` in `namespace Papers.arxiv_2607_08405`.

## Formalization Notes

- **Paper**: Mohamed Jleli and Bessem Samet, *"A capacitary approach to Lyapunov-type inequalities for elliptic problems on weighted graphs"*, `arXiv:2607.08405` (2026), https://arxiv.org/abs/2607.08405.

None.

## Source & Attribution

- **Title**: *A capacitary approach to Lyapunov-type inequalities for elliptic problems on weighted graphs*
- **Author(s)**: Mohamed Jleli, Bessem Samet
- **Copyright**: Copyright © 2026 Mohamed Jleli, Bessem Samet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08405 (`arXiv:2607.08405v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, example, and quantitative remark in
`paper.tex` (`arXiv:2607.08405`) is formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized
theorems and no unproved conjecture hypotheses.

Underlying graph-theoretic and analytic carriers reuse shared definitions from `Mathlib` and
`PaperLib`, including `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.LocallyFinite`,
`SimpleGraph.IsTree`, `SimpleGraph.IsRegularOfDegree`, `Real.conjExponent`,
`SimpleGraph.metricBall`, `SimpleGraph.pLaplacian`, `WeightedGraph.signedPow`,
`SimpleGraph.natRayGraph`, `SimpleGraph.intLatticeGraph`, `Combinatorics.Grid.intL1Ball`, and
`SimpleGraph.sphericallySymmetricTree`.

## Module Map

All modules reside in `Papers/arxiv_2607_08405/` and are exported by `Papers/arxiv_2607_08405.lean`:

| Module | Contents & Source Sections |
|:--- |:--- |
| `Framework.lean` | Weighted graph setting, metric balls, inner radius $r_\Omega$, weighted $\ell^q$ and $\ell^\infty$ norms, finite-dimensional Dirichlet space $X_V(\Omega)$, and geometric conditions `(G1)`–`(G3)` with volume-growth exponent uniqueness (Sections 2.1, 2.2, 3.2). |
| `EnergyOperators.lean` | Discrete $p$-energy $E_p(u)$, Minkowski inequality, continuity and $\ell^\infty$ embedding on $X_V(\Omega)$, and discrete $p$-Laplacian integration-by-parts identities (Sections 2.2, 2.3). |
| `LatticeGeometry.lean` | Two-sided $\ell_1$-ball cardinality bounds, relative edge-isoperimetric inequality in balls via axis-shell coordinate paths, and complement distance on $\mathbb{Z}^D$ (Section 3.2). |
| `VariationalEigenvalues.lean` | Compactness of the normalized energy sphere, attainment, and Euler–Lagrange equations for the weighted Dirichlet eigenvalue $\lambda_{1,p}(\Omega, w)$ and localized eigenvalue $\lambda_A$ (Sections 2.4, 4). |
| `CapacitaryLyapunov.lean` | Point $p$-capacity $\mathrm{Cap}_p(x, \Omega)$, capacitary radii $\mathcal{R}_p(\Omega)$ and $\mathcal{R}_{p,s}(\Omega)$, Dirichlet solutions, and intrinsic capacitary Lyapunov-type inequalities (Sections 2.5, 3.1, 5.1). |
| `LocalPoincare.lean` | Local weighted $\ell^p$-Poincaré inequality on closed graph balls under `(G1)` and `(G3)` via weighted medians and discrete layer-cake coarea estimates (Section 5.2). |
| `LocalMorrey.lean` | Local Morrey-type oscillation inequality on closed graph balls under `(G1)`–`(G3)` for $p > D$ via dyadic ball chaining (Section 5.2). |
| `InnerRadius.lean` | Verification of `(G1)`–`(G3)` on $\mathbb{Z}^D$ ($D \ge 2$), inner-radius capacitary bound $\mathcal{R}_p(\Omega) \le C r_\Omega^{p-D}$, inner-radius Lyapunov inequality, and sharpness of the exponent $p - D$ on $\mathbb{Z}^D$ (Sections 3.2, 5.2). |
| `RadialPathCapacity.lean` | Weighted radial path graph on $\mathbb{N}$ of effective dimension $D > 1$, outer radius $\tau_\Omega$, capacitary scales across supercritical ($p > D$), critical ($p = D$), and subcritical ($1 < p < D$, $s > D/p$) regimes, and radial Lyapunov inequalities (Sections 3.3, 5.3). |
| `RadialPathSharpness.lean` | Sharpness of the supercritical, critical, and subcritical radial Lyapunov scales along metric balls $B(0, R)$ (Sections 3.3, 5.3). |
| `RegularTreeStructure.lean` | Canonical $q$-regular tree $\mathbb{T}_q$ ($q \ge 3$), spherical layer and edge-layer cardinalities, and path-edge multiplicity identities (Sections 3.4, 5.4). |
| `RegularTreeCapacity.lean` | Uniform capacitary bound $\mathcal{R}_p(\Omega) \le c_{p,q}^{-1}$, uniform Lyapunov inequality $\|w_+\|_{\ell^1(\Omega, \mu)} \ge c_{p,q}$, exact ball capacity formula, and optimality of $c_{p,q}$ on $q$-regular trees (Sections 3.4, 5.4). |
| `WeightedEigenvalue.lean` | Intrinsic capacitary, inner-radius, radial-path, and regular-tree lower bounds for $\lambda_{1,p}(\Omega, w)$, domain-dependent sharpness transfer, and concrete intended-domain joint non-vacuity checks (Section 4). |
