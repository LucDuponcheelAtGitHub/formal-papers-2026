# Trefftz methods with evanescent plane waves (`arXiv:2604.18175v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Trefftz methods with evanescent plane waves* by Andrea Moiola, Nicola
Galante, and Emile Parolin (`arXiv:2604.18175v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled LaTeX source of
Andrea Moiola, Nicola Galante, and Emile Parolin, *Trefftz methods with evanescent plane waves*
(`arXiv:2604.18175v1`, `TrefftzWithEPW_arxiv.tex`), together with
formal counterexamples and adjusted formulations proved under standard Lean axioms.

### 1. Theorem 1 (, `TrefftzWithEPW_arxiv.tex:86-102`): Missing $\sqrt{P}$ Scaling or Prior Bound on $P$

### Source statement (`TrefftzWithEPW_arxiv.tex:86-102`, `arXiv:2604.18175v1`)

Theorem 1 states that for $n \in \{2, 3\}$, $\kappa > 0$, $0 < \delta < 1$, and $M > 1$, there
exists a smooth global Helmholtz solution $u \in C^\infty(\mathbb{R}^n)$ normalized by
$\|u\|_{H^1(B)} = 1$ such that if
$$
\left\| u - \sum_{p=1}^{P} \mu_p e^{i\kappa \mathbf{d}_p \cdot \mathbf{x}} \right\|_{H^1(B)}
\le \delta
\quad \text{for some } P \in \mathbb{N},\; \boldsymbol{\mu} \in \mathbb{C}^P,\;
\{\mathbf{d}_p\}_{p=1}^P \subset \mathbb{S}^{n-1},
$$
then the unscaled Euclidean norm satisfies $\|\boldsymbol{\mu}\|_{\mathbb{C}^P} \ge M$.

### Discrepancy and formal counterexamples

As written, the number of plane waves $P \in \mathbb{N}$ is allowed to be chosen arbitrarily large
*after* $u$ is fixed, while the lower bound is placed on the unscaled Euclidean norm
$\|\boldsymbol{\mu}\|_{\mathbb{C}^P}$. However, for any target $u$ admitting a finite PPW
approximation $\sum_{p=1}^{P_0} \mu_p^0 e^{i\kappa \mathbf{d}_p^0 \cdot \mathbf{x}}$ of accuracy
$\le \delta$, splitting each plane wave into $K$ copies with coefficients $\mu_p^0 / K$ leaves the
approximating function unchanged while dividing the Euclidean norm by $\sqrt{K}$:
$$
\|\boldsymbol{\mu}\|_{\mathbb{C}^{P_0 K}} = K^{-1/2} \|\boldsymbol{\mu}^0\|_{\mathbb{C}^{P_0}}
< M
$$
for $K > \|\boldsymbol{\mu}^0\|_{\mathbb{C}^{P_0}}^2 / M^2$. Moreover, when the initial
approximation has strict error $< \delta$, perturbing the duplicated directions slightly along
orthogonal great circles on $\mathbb{S}^{n-1}$ yields pairwise distinct directions on
$\mathbb{S}^{n-1}$ while keeping the $H^1(B)$ error $\le \delta$ and
$\|\boldsymbol{\mu}\|_{\mathbb{C}^P} < M$.

These counterexamples and a non-vacuity witness are proved under standard Lean axioms in
`Papers/arxiv_2604_18175/NegativePPWCounterexample.lean`:

- `Papers.arxiv_2604_18175.thm_PPW_unscaled_arbitrary_P_counterexample`
- `Papers.arxiv_2604_18175.thm_PPW_unscaled_arbitrary_P_counterexample_injective`
- `Papers.arxiv_2604_18175.thm_PPW_hypotheses_nonvacuous`

### Adjusted formulations proved

In the cited references (Parolin--Huybrechs--Moiola 2023, Lemma 4.2, and Galante--Moiola--Parolin
2025, Lemma 4.4), the instability bound holds either (A) for arbitrary $P \in \mathbb{N}$ in the
$\ell^1$ norm $\|\boldsymbol{\mu}\|_{\ell^1}$ or $\sqrt{P}$-scaled Euclidean norm
$\sqrt{P}\|\boldsymbol{\mu}\|_{\mathbb{C}^P}$, or (B) in the unscaled Euclidean norm
$\|\boldsymbol{\mu}\|_{\mathbb{C}^P}$ when $P \le P_{\max}$ is bounded before choosing $u$. Both
sharp amended forms are proved under standard Lean axioms in
`Papers/arxiv_2604_18175/NegativePPW.lean`:

- `Papers.arxiv_2604_18175.thm_PPW_l1_and_scaled_l2`
- `Papers.arxiv_2604_18175.thm_PPW_fixed_P`

## Source & Attribution

- **Title**: *Trefftz methods with evanescent plane waves*
- **Author(s)**: Andrea Moiola, Nicola Galante, Emile Parolin
- **Copyright**: Copyright © 2026 Andrea Moiola, Nicola Galante, Emile Parolin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18175 (`arXiv:2604.18175v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled mathematical definition, proposition, algebraic identity, and theorem in Sections
1--5 of `TrefftzWithEPW_arxiv.tex` is formalized in Lean 4 inside
`namespace Papers.arxiv_2604_18175` under standard Lean axioms (zero `sorry`s, zero external
axioms):

- **Section 1 (Trefftz methods and plane waves)**: Homogeneous Helmholtz operator
  $\Delta u + \kappa^2 u = 0$ (`\eqref{eq:Helmholtz}`), non-existence of nonzero multivariate and
  univariate polynomial Helmholtz solutions for $\kappa \ne 0$, and propagative plane waves
  $e^{i\kappa \mathbf{d} \cdot \mathbf{x}}$ (`\eqref{eq:PPW}`).
- **Section 2 (Negative PPW approximation result, Theorem 1 )**: Counterexamples
  and adjusted formulations for Theorem 1 (see `## Formalization Notes`). Using lifted high-order circular Herglotz
  waves and rotational Bessel decay, we prove both the arbitrary-$P$ lower bounds
  $\|\boldsymbol{\mu}\|_{\ell^1} \ge M$ and $\sqrt{P}\|\boldsymbol{\mu}\|_{\mathbb{C}^P} \ge M$
  (`thm_PPW_l1_and_scaled_l2`) and the bounded-$P$ unscaled Euclidean bound
  $\|\boldsymbol{\mu}\|_{\mathbb{C}^P} \ge M$ (`thm_PPW_fixed_P`), together with counterexamples
  to the unscaled arbitrary-$P$ quantifier order for any target $u$ admitting a finite PPW
  approximation (`thm_PPW_unscaled_arbitrary_P_counterexample`,
  `thm_PPW_unscaled_arbitrary_P_counterexample_injective`) and a concrete non-vacuity witness
  (`thm_PPW_hypotheses_nonvacuous`).
- **Section 3 (Evanescent plane waves)**: Complex dispersion condition
  $\mathbf{d} \cdot \mathbf{d} = 1 \iff |\Re(\mathbf{d})|^2 - |\Im(\mathbf{d})|^2 = 1 \land
  \Re(\mathbf{d}) \cdot \Im(\mathbf{d}) = 0$ (`\eqref{eq:EPW}`--`\eqref{eq:EPWcondition}`),
  parameter reconstruction $(\mathbf{p}, \mathbf{e}, \eta, \zeta)$, factored wave identity
  $\mathrm{EW}_{[\mathbf{p}, \mathbf{e}, \eta]}(\mathbf{x}) =
  e^{i\kappa\zeta \mathbf{p} \cdot \mathbf{x}} e^{-\kappa\eta \mathbf{e} \cdot \mathbf{x}}$
  (`\eqref{eq:EWy}`), PPW embedding at $\eta = 0$, and global Helmholtz property.
- **Section 4 (EPW selection and 2D/3D sampling recipe)**: 2D polar parametrization, Fourier
  truncation levels $L = P / 4$ (2D) and $L = \sqrt{P / 8}$ (3D), sampled parameters
  $(\zeta_p, \eta_p)$, Trefftz property of the normalized discrete space $\mathbb{T}_P(K)$
  (`\eqref{eq:EPWspace}`), low-budget PPW collapse ($2L \le \kappa\,\mathrm{diam}(K)$ and
  $L = 0$), high-budget EPW threshold ($\kappa\,\mathrm{diam}(K) < 2L$), and exact vertex
  attainment of $\|w\|_{L^\infty(K)}$ on convex polytopes.
- **Section 5 (Ultraweak variational formulation and oversampled truncated SVD regularization)**:
  Robin traces $\gamma_\pm^K$, local Robin energy and bilinear isometries, consistency and
  skeleton-norm coercivity of the UWVF sesquilinear form (`\eqref{eq:UWVF}`; well-posedness and
  quasi-optimality are cited external results in the source prose), Hermitian
  positive-definiteness and elementwise invertibility of block-diagonal $\mathbf{D}$, equivalence
  of $(\mathbf{D} - \mathbf{C})\mathbf{u} = \mathbf{b}$ and
  $(\mathbf{I} - \mathbf{D}^{-1}\mathbf{C})\mathbf{u} = \mathbf{D}^{-1}\mathbf{b}$, and
  Moore--Penrose / projection / exact-recovery properties of the truncated SVD pseudo-inverse
  $\mathbf{D}_\epsilon^\dagger$ and regularized linear system (`\eqref{eq:LSEreg}`).
- **Section 6 (Numerical experiments)**: Illustrative numerical convergence plots (point source,
  wavenumber scaling, and scattering benchmarks); contains no additional mathematical theorem
  statements beyond the $L = 0$ PPW specialization already proved in `EvanescentPlaneWaves.lean`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2604_18175.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2604_18175/Defs.lean` | Core definitions for §§1--5 |
| `Papers/arxiv_2604_18175/EvanescentPlaneWaves.lean` | Helmholtz linearity, polynomial non-existence, EPW/PPW calculus, 2D/3D sampling, vertex $L^\infty$ norm |
| `Papers/arxiv_2604_18175/CircularWaves.lean` | $H^1(B)$ Sobolev calculus and lifted planar circular Herglotz wave modes |
| `Papers/arxiv_2604_18175/NegativePPW.lean` | Rotational Bessel decay and amended Theorem 1 (`thm_PPW_l1_and_scaled_l2`, `thm_PPW_fixed_P`) |
| `Papers/arxiv_2604_18175/NegativePPWCounterexample.lean` | Counterexamples to the unscaled arbitrary-$P$ quantifier order in Theorem 1 and non-vacuity witness |
| `Papers/arxiv_2604_18175/UWVF.lean` | UWVF Robin traces, consistency, coercivity, block-diagonal equivalence, and truncated SVD regularization |
| `## Formalization Notes` | Detailed formalization note note for Theorem 1 |
