# On a Measure-Theoretic Reading of $\beta$-Grüss-Type Inequalities (`arXiv:2607.06439v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all definitions, lemmas, propositions, theorems, corollaries, and
counterexamples in K. Castillo and Â. Macedo, *On a Measure-Theoretic Reading of
$\beta$-Grüss-Type Inequalities* (`arXiv:2607.06439v3`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On a Measure-Theoretic Reading of $\beta$-Grüss-Type Inequalities*
- **Author(s)**: K. Castillo, Â. Macedo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.06439 (`arXiv:2607.06439v3`); DOI: https://doi.org/10.1007/s40324-026-00441-y
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of Sections 2 through 6 of `beta_revised.tex`, including the measure-theoretic preliminaries, the purely atomic $\beta$-measure $\mu_\beta$ and normalized probability measure $P_\beta$, the canonical weighted sequence-space $L^p$ isometric isomorphism ($1 \le p \le \infty$), the measure-sensitive $\beta$-Grüss and pre-Grüss inequalities with sharp fixed-grid constant $\kappa_\beta$, the signed Riemann--Stieltjes $\beta$-measure $\nu_u$ and $\beta$-Lipschitz total-variation characterization with sharp fixed-grid constant $2\kappa_\beta$, the truncated and fixed-point corrected quadrature rules $Q_N(f)$ and $Q_N^{\mathrm{fp}}(f)$, and all concrete separation witnesses and counterexamples.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2607.06439/Defs.lean` | §3 (`L633–735`, `L866–885`) | `BetaGrid` structure, orbit nodes/weights, monotone convergence to $s_0$, telescoping weight sums, affine Hahn and Jackson grids |
| `Papers/arxiv-2607.06439/AtomicMeasure.lean` | §3 (`L677–740`, `L930–971`) | Purely atomic measure $\mu_\beta$, probability measure $P_\beta$, automatic measurability on $[a,b]_\beta$, $T_\beta(f,g) = \mathrm{Cov}_{P_\beta}(f,g)$ |
| `Papers/arxiv-2607.06439/SequenceModel.lean` | §3 (`L747–885`) | Isometric isomorphism $L^p(\mu_\beta) \simeqₗᵢ[\mathbb{R}] \ell^p(I_b, w_b) \oplus_p \ell^p(I_a, w_a)$ ($1 \le p \le \infty$) and stationary-endpoint counterexample |
| `Papers/arxiv-2607.06439/BetaGruss.lean` | §2 (`L208–631`), §3 (`L887–928`), §4 (`L973–1443`) | Covariance, Korkine, product Hölder, Bhatia--Davis--Popoviciu, measure-sensitive Grüss ($\kappa_\beta = 12/49 < 1/4$ on $[-1/6, 1]$), pre-Grüss, $L^1 \setminus L^2$ witness, sharp $1/4$ non-negative factor bound, non-monotonicity and convex-product counterexamples |
| `Papers/arxiv-2607.06439/RiemannStieltjes.lean` | §5 (`L1445–1799`) | Signed Riemann--Stieltjes $\beta$-measure $\nu_u$, telescoping mass, positive-integrator Grüss bounds, total-variation domination, $\beta$-$L$-Lipschitz $\iff |\nu_u| \le L\mu_\beta$, centred Grüss bound with optimal fixed-grid coefficient $2\kappa_\beta$ |
| `Papers/arxiv-2607.06439/RiemannStieltjesRemarks.lean` | §5 (`L1801–2020`) | $24/49 < 1/2$ fixed-grid factor, $\beta$-derivative $D_\beta f$ telescoping identity, two-orbit jump counterexample, coupled covariance bound, universal $1/2$ sharpness witness |
| `Papers/arxiv-2607.06439/Quadrature.lean` | §6 (`L2023–2299`) | Truncated rule $Q_N(f)$ and fixed-point corrected rule $Q_N^{\mathrm{fp}}(f)$, modulus and $\alpha$-Hölder error estimates, exact $f(x) = 1 + |x|$ corner attainment, integrable singularity error bound |
| `Papers/arxiv-2607.06439.lean` | All | Public umbrella module re-exporting the formalization |
