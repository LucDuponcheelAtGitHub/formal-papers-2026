# Second-Level Concavity of the Riemann $\Xi$ Kernel (`arXiv:2608.19160`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Source**: Michel Planat and Patrick Solé, *Second-Level Concavity of the Riemann $\Xi$ Kernel*, `arXiv:2608.19160v1` (`csordas_dimitrov_arxiv.tex`).

None. All compiled definitions, algebraic identities, lemmas, propositions, theorems, and certified bounds in `arXiv:2608.19160` verified cleanly without mathematical discrepancies.

## Source & Attribution

- **Title**: *Second-Level Concavity of the Riemann $\Xi$ Kernel*
- **Author(s)**: Michel Planat, Patrick Solé
- **Copyright**: Copyright © 2026 Michel Planat, Patrick Solé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19160 (`arXiv:2608.19160`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This folder formalizes Michel Planat and Patrick Solé, *Second-Level Concavity of the Riemann $\Xi$ Kernel* (`arXiv:2608.19160`), proving the Csordas--Dimitrov conjecture: for Csordas' Riemann theta kernel
$$\Phi(r) = \sum_{m=1}^{\infty} \pi m^2 \bigl(2\pi m^2 e^{4r} - 3\bigr) \exp\bigl(5r - \pi m^2 e^{4r}\bigr),$$
$s(t) = \Phi(\sqrt{t})$, and the first Laguerre expression $f(t) = s'(t)^2 - s(t) s''(t)$, we have $f(t) > 0$ for all $t \ge 0$ and $(\log f)''(t) < 0$ for every $t > 0$.

Every definition, lemma, proposition, theorem, and finite interval/polynomial certificate from both Proof I (direct theta-series continuation) and Proof II (Jacobi third-order differential equation, elliptic monotonicity, quadratic cone barrier, and post-barrier monotonicity) is formally proved in Lean 4 **entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or external oracle assumptions.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_19160`, re-exported via `Papers/arxiv-2608.19160.lean`:

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 1–2, Eq. (5.3) | `riemannThetaKernel` (linked to `riemannXiKernel` and `Real.jacobiTheta₃`), `sFun`, `laguerreF`, `curvatureC`, `logNegDerivA0`, `firstLevelB0`, `proofIG`, `deriv_deriv_log_laguerreF_eq`, `deriv_deriv_log_laguerreF_eq_proofIG` |
| `IntervalCert.lean` | Section 8 | Certified scaled-interval enclosures for $\pi$, $\exp$, Horner evaluation, monotone functions, and 1D/2D adaptive bisection (`bisect1D_sound`, `bisect2D_sound`) |
| `LocalCertificateCoeffs.lean`, `LocalCertificate.lean` | Section 3 (Prop. 3.1) | `taylorPolyP`, `sFun_taylor_coeff`, `cauchy_taylor_tail_bound`, `local_certificate_laguerreF_pos`, `local_certificate_curvature` ($\mathcal{C}(t) < -3613$), `local_certificate_main` |
| `DirectFirstTerm.lean` | Section 4.1 | `phi1`, `firstLevelB1`, `proofIG1`, `firstLevelB1_formula`, `first_term_bounds_low`, `first_term_bounds_mid`, `first_term_bounds_large`, `proofIG1_gt_one_of_ge_one` |
| `DirectTailPoly.lean`, `DirectTailBounds.lean`, `DirectTail.lean` | Section 4.2–4.3 | `tailRatioL`, `tailEpsL`, `tailLogL`, shifted-polynomial positivity `tailNumPoly_pos`, alternating sign and monotonicity, shared $L$-derivative envelopes (`tailLogL_deriv_bounds_568`, `tailLogL_deriv_bounds_20`), perturbation propagation, `proofIG_pos_of_ge_handoff` |
| `ProofOne.lean` | Section 4.3, Thm. 1.1 | `laguerreF_pos`, `firstLevelB0_pos`, `csordas_dimitrov_proofI` |
| `ThetaElliptic.lean`, `JacobiOrbit.lean` | Section 5.1 (Lem. 5.1, Def. 5.2, Prop. 5.3) | `jacobiTheta2`, `jacobiTheta3_pow_four_eq`, theta–elliptic parametrization (`jacobiTheta3_sq_eq_ellipticK`, `exp_eq_ellipticK_ratio`), `orbitU_eq_theta_prod`, `orbitU_pos`, `jacobiOrbit`, autonomous system (`deriv_orbitA`, `deriv_orbitU`, `deriv_orbitChi`, initial values at $L=0$), `jacobi_third_order_ode` |
| `EllipticConcavity.lean`, `EllipticRatio.lean` | Section 5.2 (Thm. 5.4) | `ellipticRho_eq_hypergeometric`, elementary Riccati proof of `strictConcaveOn_log_ellipticRho`, `ellipticRatioR_ge_rStar`, `ellipticRatioR_eq_rStar_iff`, `deriv_ellipticRatioR_pos`, `strictConvexOn_log_ellipticSigma`, `invariant_wedge` |
| `ConeAlgebra.lean` | Sections 5.3–5.5, 5.7, Appendix A (Lem. 5.5) | `phaseP_eq_aRk`, closed $(a, R, \kappa)$ system, `phaseP_neg`, `phaseP1_neg`, `clockDefectDelta`, `quarticF`, `deriv_deriv_log_laguerreF_neg_iff_quarticF_neg`, `clock_free_hierarchy`, `cone_shear_identity`, normalized hierarchy, `cone_contact_normal_deriv`, `partialL_quarticF_eq`, `partialL_quarticF_neg_of_disc_pos` |
| `ConeBarrier.lean` | Section 5.6 | `cone_contact_margin_cert` ($\Gamma_C - \gamma > 0.18957$ on $[5.68, 7.00] \times [0, 1]$), `quarticF_neg_on_compact_interval` |
| `PostBarrier.lean` | Section 5.7 (Lem. 5.6, Lem. 5.7) | `finite_post_barrier_interval` ($27 \mathsf{A}\mathsf{D}^2 - 4\mathsf{B}^3 > 28.39$ on $6.99 \le y \le 20$), `analytic_large_y_bounds`, `analytic_large_y_monotonicity`, `quarticF_anchor_080` ($\mathcal{F}(\delta; 0.80) < -0.04482$), `quarticF_neg_post_barrier` |
| `ProofTwo.lean` | Section 5.7, Thm. 1.1 | `quarticF_neg_of_ge_handoff`, `csordas_dimitrov_proofII` |
| `Papers/arxiv-2608.19160.lean` | Theorem 1.1 | Public umbrella and `csordas_dimitrov_conjecture` |

## Notes on Proof Details

- **First-level log-concavity**: Rather than importing Csordas (2015) Theorem 4.2(b) as an assumption, positivity `laguerreF t > 0` for all $t \ge 0$ (`laguerreF_pos`) is proved unconditionally from the local Taylor certificate on $[0, 0.022]$ and the direct theta lower bound on $[0.02199289, \infty)$.
- **Elliptic ratio log-concavity**: Strict log-concavity of $\rho(m) = X(m) / (m K(m))$ on $(0, 1)$ (used in Theorem 5.4) is proved directly under standard Lean axioms via its hypergeometric series bound $\rho(m) < \frac{1}{2} - \frac{m}{16}$ and its first-order Riccati differential equation, avoiding any external Markov-function citation.
- **Certified finite checks**: All computer-assisted checks from Section 8 (the local Taylor sign check, the direct first-term bounds, the 2D all-contact cone barrier, the anchor at $L = 0.80$, and the finite post-barrier monotonicity interval) are discharged inside Lean's kernel via `decide +kernel` over certified `ScaledInterval` enclosures.
