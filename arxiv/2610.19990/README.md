# Formalization of *An elementary proof of Brémont's theorem on the convergence of equilibrium measures at temperature zero*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An elementary proof of Brémont's theorem on the convergence of equilibrium measures at temperature zero*
- **Authors**: Oliver Jenkinson and Mark Pollicott
- **Copyright**: Copyright © 2026 Oliver Jenkinson and Mark Pollicott (retained under the Creative Commons license; no separate copyright line appears in `cold12.tex`).
- **Source**: [https://arxiv.org/abs/2610.19990v1](https://arxiv.org/abs/2610.19990v1) (`arXiv:2610.19990v1`, submitted `2026-10-14`, updated `2026-10-15`; source file `cold12.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Under Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the licensed source material is offered as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2610_19990.lean`, `Papers/arxiv_2610_19990/*.lean`) and this documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, lemmas, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization is complete and unconditional under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved external pillars. It covers every mathematical statement in the compiled body of `cold12.tex`:

1. **Preliminaries & Zero-Temperature Accumulation (`sec:prelim`, `lem:extremal`)**:
   One-sided subshifts of finite type (`Dynamics.OneSidedMarkovSpace`), shift-invariant probability measures, weak-$*$ upper semicontinuity of Kolmogorov–Sinai entropy, unique equilibrium measures $m_{tf}$ for locally constant potentials on topologically mixing shifts, $f$-maximizing and $f$-extremal measures, monotonicity and convergence of $P(tf) - t\beta(f) \to h_{\max}(f)$, and extremality of all weak-$*$ cluster points of $m_{tf}$ as $t \to \infty$.
2. **Higher-Block Reduction & Zeta Determinant Formula (`sec:formula`, `lem:formula`, `eq:formula`, `eq:coeffs`, `eq:coeffsQ`)**:
   Higher-block presentation by admissible words of length $r - 1$ reducing level-$r$ locally constant potentials to two-coordinate potentials on a primitive transition matrix $B$, the twisted transfer matrix $B_{t,u}$ and dynamical zeta determinant $\Delta(z,t,u) = \det(I - z B_{t,u})$, spectral-radius and simple-zero identifications via Perron–Frobenius theory, real-analytic regularity of $z(t,u) = e^{-P(tf+ug)}$ via the $C^\omega$ implicit function theorem, the variational equilibrium derivative identity $\partial_u P(tf + ug)|_{u=0} = m_{tf}(g)$, the formula $m_{tf}(g) z(t) \partial_z \Delta(z(t), t, 0) = \partial_u \Delta(z(t), t, 0)$, and membership of the coefficients $c_n(\cdot, 0)$ and $\partial_u c_n(\cdot, 0)$ in $\mathcal{E}$ (and $\mathcal{E}_{\mathbb{Q}}$ when $g$ is $\mathbb{Q}$-valued).
3. **Bounded Algebraic Limits, Main Theorem & Main Corollary (`sec:proof`, `lem:bounded`, `mainthm`, `maincor`)**:
   Convergence and minimal-polynomial degree bounds for bounded continuous functions satisfying nontrivial polynomial relations over $\mathcal{E}$ and $\mathcal{E}_{\mathbb{Q}}$, field-theoretic elimination inside $\mathrm{Frac}(\mathcal{A})$ over $\mathrm{Frac}(\mathcal{E})$ and $\mathrm{Frac}(\mathcal{E}_{\mathbb{Q}})$, density extension from locally constant observables to $C(X)$ establishing weak-$*$ convergence of $m_{tf}$ as $t \to \infty$ (Brémont's theorem), algebraicity over $\mathbb{Q}$ and degree bound $\le N$ (the number of cylinders of length $r - 1$) for $\lim_{t \to \infty} m_{tf}(C)$ on cylinders $C$ of length $\le r$, and a concrete non-degenerate verification on the golden-mean subshift.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2610_19990`.

| Source section | Lean module | Key declarations (in `Papers.arxiv_2610_19990`) |
|:--- |:--- |:--- |
| Section 3 (`lem:bounded`, elimination in $\mathrm{Frac}(\mathcal{A})$) | `Papers/arxiv_2610_19990/BoundedAlgebraicLimit.lean` | `analyticFunSubalgebra`, `expSumReal`, `expSumRat`, `tendsto_of_bdd_expSum_relation`, `isAlgebraic_of_bdd_expRat_relation`, `exists_relation_of_poly_eval_zero` |
| Sections 1–2 (cylinders, density, mixing $\leftrightarrow$ primitive, higher-block conjugacy) | `Papers/arxiv_2610_19990/HigherBlockSFT.lean` | `IsCylinderOfLength`, `AdmissibleWord`, `card_admissibleWord_eq_ncard_cylinders`, `exists_isLocallyConstantPotential_dist_lt`, `higherBlockRel`, `higherBlockEquiv`, `isPrimitive_higherBlockRel_of_isTopologicallyMixing`, `existsUnique_equilibriumMeasure_of_isTopologicallyMixing` |
| Section 1 (`lem:extremal`, maximizing & extremal measures) | `Papers/arxiv_2610_19990/ExtremalMeasures.lean` | `ergodicMaxAverage`, `maximizingShiftMeasures`, `maxMaximizingEntropy`, `IsExtremalMeasure`, `upperSemicontinuousOn_ksEntropy_oneSidedMarkovShift`, `antitone_pressure_sub_mul_ergodicMaxAverage`, `tendsto_pressure_sub_mul_ergodicMaxAverage`, `isExtremalMeasure_of_mapClusterPt` |
| Sections 2–3 (`lem:formula`, `eq:formula`, `eq:coeffs`, `eq:coeffsQ`, `eq:zy`) | `Papers/arxiv_2610_19990/ZetaFormula.lean` | `twoCoordPotential`, `sftTopologicalPressure_twoCoordPotential_eq`, `twistedTransferMatrix`, `zetaDet`, `zetaRoot`, `rootMultiplicity_charpolyRev_zetaRoot_eq_one`, `contDiffAt_zetaRoot_prod`, `equilibriumIntegral_mul_zetaRoot_mul_zetaDetDerivZ`, `equilibriumIntegralAnalytic`, `zetaPhiPoly`, `zetaPsiOnePoly`, `zetaPsiTwoPoly`, `zetaPhiPolyRat`, `zetaPsiOnePolyRat`, `zetaPsiTwoPolyRat` |
| Sections 1 & 3 (`mainthm`, `maincor`, golden-mean witness) | `Papers/arxiv_2610_19990/BremontConvergence.lean` | `mixingEquilibriumMeasure`, `tendsto_equilibriumMeasure_atTop`, `tendsto_mixingEquilibriumMeasure_atTop`, `isExtremalMeasure_limit_equilibriumMeasure`, `isAlgebraic_limit_cylinder`, `isAlgebraic_and_natDegree_minpoly_le_of_cylinder`, `goldenMeanRel_bremont_witness` |
| Umbrella export | `Papers/arxiv_2610_19990.lean` | Public re-export of all five formalization modules |
