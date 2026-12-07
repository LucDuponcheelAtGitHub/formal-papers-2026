# Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with Rational Jumps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with Rational Jumps* by Osvaldo Angtuncio Hernández and Oscar Peralta (`arXiv:2604.08889v1`, 2026).

All theorems in this formalization are proved under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with Rational Jumps*
- **Author(s)**: Osvaldo Angtuncio Hernández, Oscar Peralta
- **Copyright**: Copyright © 2026 Osvaldo Angtuncio Hernández, Oscar Peralta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.08889 (`arXiv:2604.08889v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper establishes explicit matrix-exponential representations for the $q$-scale functions $W^{(q)}$ ($q \ge 0$) of spectrally negative Lévy processes of the form
$$X_t = d t + \sigma B_t - \sum_{i=1}^{N_t} Y_i,$$
where $N$ is a Poisson process of rate $\lambda > 0$ and the downward jump sizes $Y_i$ have a rational Laplace–Stieltjes transform (equivalently, a matrix-exponential distribution $\mathrm{ME}(\boldsymbol{\alpha}, T)$ with standardized representation $t = -T\mathbf{1}$). The formalization covers:

1. **Matrix-exponential distributions & rational jump distributions** (Sections 2.1 and 3): standardized ME representations, the Laplace exponent $\psi(\theta)$, its derivative, convexity, right inverse $\Phi_q$, and the companion-matrix similarity construction converting any rational LST distribution into a standardized ME representation.
2. **Main Theorems 2.2 and 2.3** (Section 2.2): closed-form matrix-exponential formulas for $W^{(q)}(x)$ in both the bounded-variation ($\sigma = 0, d > 0$) and unbounded-variation ($\sigma > 0$) regimes, together with the convergent iterative schemes for the Riccati vector $\boldsymbol{\psi}$ and the Ivanovs parameters $(a, \boldsymbol{b})$ and uniqueness of scale functions via Lerch's Laplace-transform theorem.
3. **Rational arrival processes (RAPs) and Sylvester/Riccati fluid systems** (Section 4): orbit hyperplane dynamics, residual survival functions, multi-step RAP joint densities, two-space terminating RAPs, Example 4.2 (ME-renewal embedding), and the exact equivalence between the BV/UV iterative schemes and the Sylvester/Riccati downward-record equations.
4. **Path-decomposition, Ivanovs' identity, and Brownian Wiener–Hopf factorization** (Section 5): the BV/UV path decompositions at first downcrossing (`firstHittingTime_eq_twoStage_ae`), Ivanovs' identity (`ivanovs_identity`, `ivanovs_identity_expNeg`) and the BV/UV hitting-probability formulas (`bv_hitting_prob_eq`, `uv_hitting_prob_eq`) for all $q \ge 0$ with $\psi'(\Phi_q) > 0$ directly in terms of $\mathbb{P}(\tau_{\{-x\}} < e_q)$ (together with $q > 0$ resolvent-density equivalents), Theorem 5.3 (Wiener–Hopf factorization of Brownian motion with drift at an independent exponential horizon), and concrete PRM/Wiener constructions of both BV and UV matrix-exponential Lévy processes for all $q \ge 0$.
5. **Non-vacuity witnesses**: explicit instantiations of Theorems 2.2 and 2.3 on both phase-type (exponential) and genuinely non-phase-type (order-3 $\cos^2$ matrix-exponential) jump distributions, plus Section 3 rational-to-ME witnesses.

## Module Map

### Paper Modules (`Papers/arxiv_2604_08889/`)

All paper declarations live inside `namespace Papers.arxiv_2604_08889`:

- `Defs.lean`: Section 2.1 — rational LST predicates (`IsRationalLST`), compound-Poisson and ME Laplace exponents (`compoundPoissonPsi`, `meLaplaceExponent`), derivative formulas, convexity (`IsMatrixExponentialRep.convexOn_meLaplaceExponent`), growth at infinity, and right inverse `Φ_q` (`meLaplaceRightInverse_*`).
- `RationalToME.lean`: Section 3 — companion matrix (`companionMatrix`), Hurwitz stability and nonnegativity derived from `IsRationalLST`, similarity standardization (`standardizeMatrix`, `standardizedAlpha`, `standardizedMatrix`), and conversion of any rational LST jump distribution to a standardized ME representation (`isStandardizedMatrixExponentialRep_of_isRationalLST`, `compoundPoissonPsi_eq_meLaplaceExponent_standardized`).
- `OrbitRAP.lean`: Section 4 — orbit affine hyperplane (`orbitAffineHyperplane`), orbit flow ODE (`hasDerivAt_orbitFlow`), RAP joint densities (`rapJointDensity`, `integral_rapJointDensity_eq`), terminating two-space RAPs (`IsTerminatingTwoSpaceRAP`), Example 4.2 (`isTerminatingTwoSpaceRAP_meRenewal`), downward-record generators (`downwardRecordGenerator`), and BV/UV Sylvester/Riccati equivalences (`isSylvesterSeq_bv_iff`, `isRiccatiSolution_bv_iff`, `isSylvesterSeq_uv_iff`, `isRiccatiSolution_uv_iff`).
- `BoundedVariationIter.lean`: Section 2.2 (BV iteration) — BV Riccati limit `bvPsiLim`, Riccati equation `(2.11)` (`bvPsiLim_riccati`), and convergence of the BV fixed-point iteration `(2.12)` (`tendsto_bvPsiIter`).
- `BoundedVariation.lean`: Section 2.2 (BV main theorem) — BV scale function `bvScaleFunction`, Wiener–Hopf factorization (`bvPsiLim_wienerHopf_factorization`), Hurwitz stability of `G - Φ_q I` (`isHurwitzStable_bvGenerator_sub_phi`), Laplace transform (`integral_exp_neg_mul_bvScaleFunction`), uniqueness (`eq_bvScaleFunction_of_isScaleFunction`), and **Theorem 2.2** (`theorem_scaleFnBV`).
- `UnboundedVariationIter.lean`: Section 2.2 (UV iteration) — UV Ivanovs limit `(uvALim, uvBLim)`, UV scale function `uvScaleFunction`, Ivanovs system `(2.15)`–`(2.16)` (`uvLim_ivanovs_scalar`, `uvLim_ivanovs_vector`), Schur factorization (`uvLim_schur_factorization`), and convergence of the UV iteration `(2.17)`–`(2.18)` (`tendsto_uvABIter_fst`, `tendsto_uvABIter_snd`).
- `UnboundedVariation.lean`: Section 2.2 (UV main theorem) — Hurwitz stability of `G - Φ_q I` (`isHurwitzStable_uvGenerator_sub_phi`), Laplace transform (`integral_exp_neg_mul_uvScaleFunction`), uniqueness (`eq_uvScaleFunction_of_isScaleFunction`), and **Theorem 2.3** (`theorem_scaleFnUV`).
- `PathHitting.lean`: Section 5 (overshoot factorization & measurability) — strong-Markov overshoot factorization (`hitting_factor_overshoot`), two-sided exit overshoot identity (`ivanovs_identity_overshoot_of_pos`), measurability of the two-stage hitting time (`measurable_twoStage_firstHitting`), and instantaneous return from zero overshoot (`ae_firstUpCrossing_overshoot_zero_eq_zero`).
- `FirstHitting.lean`: Section 5 (path decomposition) — no-atom distribution of running infima/suprema and almost sure path-decomposition identity equating `firstHittingTime L {-x}` with `τ^-_{-x} + τ^+_Z` (`firstHittingTime_eq_twoStage_ae`) for all $x \ge 0$.
- `PathResolvent.lean`: Section 5 ($q > 0$ resolvent-density equivalents) — left-continuous $q$-potential density (`leftResolventDensity`), $q > 0$ resolvent-density formulations of Ivanovs' identity (`ivanovs_identity_leftResolvent`, `ivanovs_identity_resolvent`), and BV/UV resolvent-density hitting-probability identities (`bv_hitting_prob_eq_leftResolvent`, `bv_hitting_prob_eq_resolvent`, `uv_hitting_prob_eq_resolvent`).
- `PathDecomposition.lean`: Section 5 — no-exact-hit-on-jump lemma (`prob_exists_jump_hit_eq_zero`, `prob_exists_meJump_hit_eq_zero`), independent exponential-clock bridge (`prob_prod_lt_expClock_eq`, `hasLaw_ofReal_expMeasure`), **Ivanovs' identity** `(2.9)` (`ivanovs_identity`, `ivanovs_identity_expNeg`) and the BV/UV hitting-probability formulas `(5.5)` and `(5.10)` (`bv_hitting_prob_eq`, `uv_hitting_prob_eq`) directly for $\mathbb{P}(\tau_{\{-x\}} < e_q)$ across all $q \ge 0$ with $\psi'(\Phi_q) > 0$ and all $x \ge 0$, and **Theorem 5.3** (`theorem_wienerHopf_brownianMotion`, `theorem_wienerHopf_brownianMotion_natural`).
- `ProcessConstruction.lean`: Section 5 process realization — unconditional existence of $0$-scale functions (`exists_isScaleFunction_zero`), explicit PRM-subordinator and glued-Wiener constructions of BV and UV spectrally negative Lévy processes with ME jumps (`exists_meLevyProcess_bv`, `exists_meLevyProcess_uv`) admitting a `q`-scale function for every $q \ge 0$ (coinciding with `canonicalScaleFunction` for all $q > 0$).
- `Witnesses.lean`: Concrete witnesses for phase-type (`expRep_bv_zero_witness`, `expRep_bv_pos_witness`, `expRep_uv_zero_witness`, `expRep_uv_pos_witness`), strictly non-phase-type order-3 ME (`nonPhaseType_me_bv_uv_hypotheses_witness`, `cosineSq_scaleFunction_bv_uv_witness`), and Section 3 rational-to-ME conversion (`rationalToME_expMeasure_witness`, `rationalToME_expMeasure_one_witness`).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib.Probability.Distributions.MatrixExponentialExt`: universe-polymorphic matrix-exponential distributions, standardized ME and phase-type representations, Laplace–Stieltjes transforms, survival functions, and the order-3 $\cos^2$ non-phase-type ME distribution.
- `PaperLib.Probability.BrownianMotion.WienerHopfExt`: Brownian motion with drift, Wiener–Hopf parameters $(\omega_\lambda, \eta_\lambda)$, and Wiener–Hopf factorization at an independent exponential horizon on canonical Wiener space.

## Paper-to-Lean Correspondence

| Paper Reference (`paperScaleFunctionsME.tex`) | Lean Declaration (`Papers.arxiv_2604_08889`) |
|---|---|
| Section 2.1, Eq. (2.1)–(2.6) | `compoundPoissonPsi`, `IsRationalLST`, `meLaplaceExponent`, `deriv_meLaplaceExponent`, `meLaplaceRightInverse_pos_iff` |
| Section 2.2, Eq. (2.9) (Ivanovs' Identity, $q \ge 0$) | `ivanovs_identity`, `ivanovs_identity_expNeg`, `prob_prod_lt_expClock_eq` |
| Section 2.2, Theorem 2.2 (Eq. (2.10)–(2.12)) | `theorem_scaleFnBV`, `bvScaleFunction`, `bvPsiLim_riccati`, `tendsto_bvPsiIter` |
| Section 2.2, Theorem 2.3 (Eq. (2.13)–(2.18)) | `theorem_scaleFnUV`, `uvScaleFunction`, `uvLim_ivanovs_scalar`, `uvLim_ivanovs_vector`, `tendsto_uvABIter_fst`, `tendsto_uvABIter_snd` |
| Section 3, Eq. (3.1)–(3.11) (Rational LST to Standardized ME) | `companionMatrix`, `standardizeMatrix`, `isStandardizedMatrixExponentialRep_of_isRationalLST`, `compoundPoissonPsi_eq_meLaplaceExponent_standardized` |
| Section 4, Eq. (4.1)–(4.15) (Orbit-Space RAPs) | `orbitAffineHyperplane`, `hasDerivAt_orbitFlow`, `rapJointDensity`, `integral_rapJointDensity_eq`, `IsTerminatingTwoSpaceRAP` |
| Section 4, Example 4.2 (Eq. (4.25), ME-Renewal Embedding) | `meRenewalCBlocks`, `meRenewalDBlocks`, `isTerminatingTwoSpaceRAP_meRenewal` |
| Section 4, Eq. (4.16)–(4.24) (Sylvester/Riccati Downward Record) | `IsRiccatiSolution`, `IsSylvesterSeq`, `downwardRecordGenerator`, `isSylvesterSeq_bv_iff`, `isRiccatiSolution_bv_iff`, `isSylvesterSeq_uv_iff`, `isRiccatiSolution_uv_iff` |
| Section 5, Eq. (5.1)–(5.6), (5.10) (Path Decomposition & Hitting Probabilities) | `firstHittingTime_eq_twoStage_ae`, `ivanovs_identity`, `bv_hitting_prob_eq`, `uv_hitting_prob_eq`, `ivanovs_identity_resolvent`, `bv_hitting_prob_eq_resolvent`, `uv_hitting_prob_eq_resolvent` |
| Section 5, Theorem 5.3 (Eq. (5.7), Brownian Wiener–Hopf) | `theorem_wienerHopf_brownianMotion`, `theorem_wienerHopf_brownianMotion_natural` |
| Section 5, ME Lévy Process Realizations ($q \ge 0$) | `exists_isScaleFunction_zero`, `exists_meLevyProcess_bv`, `exists_meLevyProcess_uv` |
