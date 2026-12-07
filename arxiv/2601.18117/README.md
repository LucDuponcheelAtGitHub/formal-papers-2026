# Formalization of *Decentralized Multi-product Pricing: Diagonal Dominance, Nash Equilibrium, and Price of Anarchy* (`arXiv:2601.18117v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Decentralized Multi-product Pricing: Diagonal Dominance, Nash Equilibrium, and Price of Anarchy*
- **Author(s)**: Boxiao Chen, Jiashuo Jiang, Stefanus Jasin
- **Copyright**: Copyright © 2026 Boxiao Chen, Jiashuo Jiang, Stefanus Jasin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18117 (`arXiv:2601.18117v2`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

This directory formalizes Sections 2–6 and Appendices A–E of `arXiv:2601.18117v2` inside
`namespace Papers.arxiv_2601_18117`. Every definition, lemma, proposition, theorem, claim, and
worked mathematical example in the source paper is formalized and proved faithfully under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The illustration figure `f_mu_plot.png`
plotting $f(\mu) = 4(1 - \mu)/(2 - \mu)^2$ for Remark 3 (Section 4.3) corresponds directly to the
analytic properties of `poaBoundFun` proved in `WorstCaseBound.lean`.

## Module Structure

- `Papers/arxiv_2601_18117.lean` — Top-level umbrella module exporting all thirteen formalization submodules.
- `Papers/arxiv_2601_18117/Defs.lean` — Linear demand system (`expectedDemand`, `revenue`),
  decentralized pricing game payoffs (`pricingPayoff`) and Nash equilibrium
  (`IsPricingNashEquilibrium` via `GameTheory.IsNashEquilibrium`), equilibrium matrices and
  closed-form prices (`nashMatrix`, `centralOptimalPrice`, `nashEquilibriumPrice`,
  `nashRevenueMatrix`), Price of Anarchy (`priceOfAnarchy`, `minPriceOfAnarchy`,
  `maxPriceOfAnarchy`), symmetric part `symmPart`, positive-definite demand and revenue matrices
  (`demandPosH`, `demandPosG`, `ownPriceDiag`, `posDefRevL`, `posDefRevK`, `poaMatrix`,
  `auxMatrixY` using `CFC.sqrt`), normalized interaction matrix `normInteractionMatrix`, symmetric
  part `normInteractionSymm`, externality matrix `externalityMatrix`, spectral interaction
  parameter `spectralInteractionParam`, two-sided local dominance `localDiagDomTwoSided`, and
  `poaBoundFun`.
- `Papers/arxiv_2601_18117/CentralizedAndNash.lean` — Sections 2–3 and Appendices A & B:
  complex Gershgorin localization (`claim_eigenvalue_gershgorin_complex`), invertibility of $B$ and
  $A^{\mathrm{NE}}$ (`demandMatrix_isUnit`, `nashMatrix_isUnit`), strict negative definiteness of
  the symmetric parts $-B_s$ and $-A^{\mathrm{NE}}_s$ (`neg_symmPart_posDef`,
  `neg_symmPart_nashMatrix_posDef`), strict concavity and unique centralized optimal prices and
  revenue (`existsUnique_max_revenue`, `revenue_centralOptimalPrice`), strong monotonicity of
  marginal revenue (`neg_marginalRevenue_stronglyMonotone`), existence and uniqueness of the
  pure-strategy Nash equilibrium without symmetry (`existsUnique_isPricingNashEquilibrium`), and an
  asymmetric $2 \times 2$ witness (`asymmetric_diagDom_pricing_witness`).
- `Papers/arxiv_2601_18117/SpectralPoA.lean` — Sections 4.1–4.2 and Appendix B:
  quadratic-form ratio representation of the Price of Anarchy (`priceOfAnarchy_eq_ratio`,
  `priceOfAnarchy_eq_tilde_ratio`), positive definiteness of $H = -B_s$ and $\tilde{L} = H^{-1}$,
  invertibility of $G = -A^{\mathrm{NE}}$, positivity and $(0, 1]$ spectrum of
  $M = I - (I - 2Y)^\top (I - 2Y)$ (`poaMatrix_eq_one_sub_sq`, `poaMatrix_eigenvalues_mem_Ioc`),
  and Rayleigh-quotient and extremal-eigenvalue characterizations of the Price of Anarchy
  (`priceOfAnarchy_eq_rayleighQuotient`, `minPriceOfAnarchy_eq_minEigenvalue`,
  `maxPriceOfAnarchy_eq_maxEigenvalue`).
- `Papers/arxiv_2601_18117/Tightness.lean` — Section 4.4 and Appendix C: fully symmetric
  exchangeable model (`symmExchangeableMatrix`), two-sided diagonal-dominance equivalence,
  spectrum and explicit Sherman–Morrison inverse (`symmExchangeableMatrix_inv`), closed-form
  centralized and Nash equilibrium prices and revenues (`symmExchangeable_centralOptimalRevenue`,
  `symmExchangeable_nashEquilibriumRevenue`), and tightness upper bound
  (`symmExchangeable_priceOfAnarchy`, `minPriceOfAnarchy_symmExchangeable_le`).
- `Papers/arxiv_2601_18117/WorstCaseBound.lean` — Section 4.3 and Appendix B: diagonal
  square-root factorizations, spectral norm bounds on the normalized interaction matrix and its
  symmetric part (Lemma 4.2, `interaction_norm_bounds`: $\|S\|_2 \le \|M_{\mathrm{norm}}\|_2 \le \mu$
  and $C H^{-1} C^\top \preceq \frac{\mu^2}{1-\mu} D$), direct Nash revenue-gap proof of
  $4(1 - \mu)/(2 - \mu)^2 \le \mathrm{PoA}_{\min}(B)$ without symmetry assumptions
  (`poaBoundFun_le_priceOfAnarchy`, `poaBoundFun_le_minPriceOfAnarchy`), exact symmetric
  exchangeable equality (`minPriceOfAnarchy_symmExchangeable_eq`), and analytic properties of
  $f(\mu) = 4(1-\mu)/(2-\mu)^2$ (`strictAntiOn_poaBoundFun`, `strictConcaveOn_poaBoundFun`,
  `tendsto_poaBoundFun_one_left`).
- `Papers/arxiv_2601_18117/ExactSpectralAndExamples.lean` — Sections 5.1–5.2 and Appendix D:
  two-sided local dominance bound $\mu_{\mathrm{spectral}} \le \max_i \mu_i \le \mu < 1$
  (Lemma 5.1, `spectralInteractionParam_nonneg_and_lt_one`), positive semidefiniteness
  and quadratic bound for $Q = M_{\mathrm{norm}}(I - S)^{-1} M_{\mathrm{norm}}^\top$
  (`externalityMatrix_posSemidef`, `revenue_gap_eq_externality`), exact spectral formula
  $\mathrm{PoA}_{\min}(B) = 4 / (4 + \|M_{\mathrm{norm}}(I - S)^{-1/2}\|_2^2)$ with attaining
  demand intercept (`minPriceOfAnarchy_eq_externality_maxEigenvalue`,
  `minPriceOfAnarchy_attained_at_externality_eigenvector`), and symmetric specialization
  (`minPriceOfAnarchy_eq_min_poaBoundFun_extrema_of_isSymm`,
  `minPriceOfAnarchy_eq_poaBoundFun_spectral_of_isSymm_nonneg`).
- `Papers/arxiv_2601_18117/SpectralExamples.lean` — Section 5.3: uniform local connectivity
  (`ex_uniform_spectralInteractionParam`, without symmetry), star-network spectral analysis
  (`starDemandMatrix`, `charpoly_normInteractionMatrix_star`,
  `spectralInteractionParam_starDemandMatrix`, `minPriceOfAnarchy_starDemandMatrix_gt_rowSum`,
  `ex_star_five_numerical`), and symmetric $3 \times 3$ complement witness (`complementExample3`,
  `complementExample3_witness`) illustrating $\lambda_{\max}(M_{\mathrm{norm}}) < \mu_{\mathrm{spectral}}$.
- `Papers/arxiv_2601_18117/NonlinearDefs.lean` — Section 6 definitions: price box (`priceBox`),
  nonlinear demand payoffs (`nlPricingPayoff`), Jacobian (`nlJacobian`), diagonal (`nlOwnPriceDiag`),
  `nlPosH`, `nlOffDiag`, marginal revenue (`nlMarginalRevenue`), Nash equilibrium
  (`IsNLPricingNashEquilibrium`), centralized optimal revenue (`nlCentralOptimalRevenue`),
  nonlinear Price of Anarchy (`nlPriceOfAnarchy`), `nlExternalityMatrix`, tangent remainder
  (`nlTangentRemainder`), and `nlOwnPriceMinDiag`.
- `Papers/arxiv_2601_18117/NonlinearEquilibrium.lean` — Section 6.1 and Appendix E.1: strict
  concavity and unique centralized maximizer (`nlRevenue_strictConcaveOn`,
  `nlRevenue_existsUnique_maxOn`), positivity of centralized optimal revenue
  (`nlCentralOptimalRevenue_pos`), best-response continuity and Brouwer fixed-point existence of
  Nash equilibria (`continuousOn_nlBestResponse`, `exists_isNLPricingNashEquilibrium`,
  `exists_isNLPricingNashEquilibrium_of_ownRevConcavity`), variational inequality characterization
  (`isNLPricingNashEquilibrium_iff_vi`), and lower bound $R(x) \ge x^\top D(x) x$
  (`nlRevenue_ge_ownPriceDiag_of_eq`).
- `Papers/arxiv_2601_18117/NonlinearPoA.lean` — Sections 6.2–6.3 and Appendices E.2–E.3: tangent
  demand concavity inequality (`lem_nl_tangent`, `nlTangentRemainder_nonpos`) and nonlinear Price
  of Anarchy bound (`thm_nl_poa`, `nl_poa_ge_poaBoundFun`).
- `Papers/arxiv_2601_18117/NonlinearUniqueness.lean` — Section 6.3 and Appendix E.4:
  best-response $\ell_\infty$ contraction, uniqueness, and geometric convergence under marginal
  revenue dominance (`nlBestResponse_lipschitz`,
  `existsUnique_isNLPricingNashEquilibrium_of_marginalDom`, `prop_nl_uniqueness`).
- `Papers/arxiv_2601_18117/NonlinearExamples.lean` — Section 6.3 and Appendix E.5: nonlinear
  own-price quadratic demand (`nlOwnQuadDemand`, `ex_nl_own_uniqueness_and_poa`,
  `ex_nl_own_witness`), nonlinear cross-price quadratic demand (`nlCrossQuadDemand`,
  `ex_nl_cross_poa_of_assump`, `ex_nl_cross_poa`, `ex_nl_cross_witness`).
- `Papers/arxiv_2601_18117/NonlinearCurvature.lean` — Section 6.4 and Appendix E.6:
  curvature-adjusted Price of Anarchy bound under own-revenue concavity (`prop_nl_curvature_at`,
  `prop_nl_curvature`), and sufficient Hessian condition via `nlOwnPriceMinDiag` and Taylor's
  integral remainder (`taylor_integral_remainder_line`, `nlTangentRemainder_le_of_hessian_bound`,
  `prop_nl_curvature_of_hessian_bound`).
