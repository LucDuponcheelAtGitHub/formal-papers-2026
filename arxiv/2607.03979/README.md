# What $R_0$ Deletes: Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number (`arXiv:2607.03979v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical theory in Fabio Sanchez, *"What $R_0$ Deletes: Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number"* (`arXiv:2607.03979v1`), covering all operator definitions, Proposition 4.1's Kantorovich source–burden misalignment bound and sharpness theory, transient reactivity and Frobenius departure from normality, first-order logarithmic $R_0$ intervention elasticity, compositional per-infection lethality shifts, and explicit matrix witnesses without custom axioms or open-conjecture hypotheses.

## Formalization Notes

The notes below record two minor prose statement discrepancies identified while formalizing Fabio Sanchez, *"What $R_0$ Deletes: Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number"*, `arXiv:2607.03979v1` (`main.tex`). Proposition 4.1, Remark 4.1, and all numbered formulas in Sections 1, 3, 4, 6, 7, and 8 hold as stated.

### 1. Section 2 (lines 84–87): Proportionality vs. Scalar Multiples in $K = Q C D$

#### Source statement (`arXiv:2607.03979v1`)

In Section 2 (`main.tex`, lines 84–87), for $K = Q C D$ with $C$ symmetric and $Q, D$ diagonal:

> With $C$ symmetric,
> $$K K^\top = Q C D^2 C Q, \qquad K^\top K = D C Q^2 C D,$$
> and these agree only when $Q$ and $D$ are scalar multiples of the identity; that is, only when every group has identical transmissibility and identical infectious duration.

#### Mathematical discussion

When $Q$ and $D$ share a common non-constant positive profile ($Q = c D$ with $c > 0$), $K = c D C D$ is symmetric, so $K K^\top = K^\top K$ holds even when neither $Q$ nor $D$ is a scalar multiple of the identity. Notably, the author explicitly observes this cancellation later in Remark 4.1 (`main.tex`, line 153: *"If instead susceptibility and infectiousness share a common profile ($D \propto Q$ in $K = QCD$), then $K \propto QCQ$ is symmetric and $\theta = 0$"*). For example, on two groups with symmetric, strictly positive, irreducible contact matrix $C = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ and $Q = D = \mathrm{diag}(1, 2)$, $K = Q C D = \begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix}$ is symmetric and normal while $Q$ and $D$ are non-scalar. Under uniform infectious duration ($D = c_D I$, in particular the canonical $K = Q C$ model of Sections 4 and 6), normality is indeed equivalent to $Q$ being a scalar multiple of the identity.

#### Verified counterexample and sharp characterizations in Lean

In [`Defs.lean`](Papers/arxiv_2607_03979/Defs.lean) (`namespace Papers.arxiv_2607_03979.EpidemicEigenstructure`):
- **Counterexample**: `proportionalProfileContact`, `proportionalProfileVec`, `isSymm_proportionalProfileContact`, `isIrreducible_proportionalProfileContact`, `proportionalProfileVec_pos`, `isStarNormal_nextGenMatrix_proportionalProfile`, and `not_exists_diagonal_proportionalProfileVec_eq_smul_one`.
- **Sharp repaired equivalences**:
  - `isStarNormal_nextGenMatrix_iff_exists_pos_smul`: for symmetric, entrywise nonnegative, irreducible $C$ and strictly positive $q, d$ on a nonempty finite group set, $K = \mathrm{diag}(q)\, C\, \mathrm{diag}(d)$ is normal if and only if $\exists c > 0,\; q = c \cdot d$ (equivalently $K$ is symmetric, `isStarNormal_nextGenMatrix_iff_isSymm`).
  - `isStarNormal_susceptibilityNextGen_iff_scalar` / `isStarNormal_susceptibilityNextGen_iff_forall_eq`: for $K = \mathrm{diag}(q)\, C$ ($D = I$) with symmetric irreducible $C$ and $q > 0$, $K$ is normal if and only if $\mathrm{diag}(q)$ is a scalar multiple of the identity.

### 2. Section 5 (lines 159–161): Radiality $\|K\|_2 = \rho(K)$ vs. Normality for $n \ge 3$

#### Source statement (`arXiv:2607.03979v1`)

In Section 5 (`main.tex`, lines 158–161):

> The threshold $\rho(K)$ governs the asymptotic fate of an introduction, but the worst-case amplification over a *single* generation is the largest singular value,
> $$\sigma_{\max}(K) = \lVert K \rVert_2 \ge \rho(K),$$
> with equality if and only if $K$ is normal.

#### Mathematical discussion

The inequality $\sigma_{\max}(K) = \lVert K \rVert_2 \ge \rho(K)$ and the implication ($K$ normal $\implies \lVert K \rVert_2 = \rho(K)$) hold in every dimension $n$, and the converse ($\lVert K \rVert_2 = \rho(K) \implies K$ normal) holds when $n \le 2$ as well as in arbitrary dimension $n$ for symmetric-contact next-generation operators $K = Q C$. In dimension $n \ge 3$ with asymmetric contacts, however, $\lVert K \rVert_2 = \rho(K)$ defines *radial* matrices (Goldberg and Zwas, 1974), a strictly broader class than normal matrices: non-normality on the orthogonal complement of the dominant Perron mode leaves $\lVert K \rVert_2 = \rho(K)$ unchanged whenever the subordinate singular values do not exceed $\rho(K)$.

Concretely, with the rational orthogonal matrix
$$U = \frac{1}{3}\begin{pmatrix} 2 & 2 & 1 \\ 2 & -1 & -2 \\ 1 & -2 & 2 \end{pmatrix},$$
the strictly positive, irreducible $3 \times 3$ matrix
$$K = U \begin{pmatrix} 45 & 0 & 0 \\ 0 & 0 & 9 \\ 0 & 0 & 0 \end{pmatrix} U^\top = \begin{pmatrix} 22 & 16 & 14 \\ 19 & 22 & 8 \\ 8 & 14 & 1 \end{pmatrix}$$
(and its subcritical rescaling $\frac{1}{90} K$, which has $\rho(\frac{1}{90} K) = \frac{1}{2} < 1$) satisfies $\sigma_{\max}(K) = \lVert K \rVert_2 = \rho(K) = 45$, yet $(K K^\top)_{11} = 936 \ne 909 = (K^\top K)_{11}$, so $K$ is not normal.

#### Verified counterexamples and sharp characterizations in Lean

In [`TransientRisk.lean`](Papers/arxiv_2607_03979/TransientRisk.lean) (`namespace Papers.arxiv_2607_03979.EpidemicEigenstructure`):
- **Universal inequality and normal implication**: `basicReproductionNumber_le_maxSingularValue` and `maxSingularValue_eq_basicReproductionNumber_of_isStarNormal`.
- **Strictly positive irreducible $3 \times 3$ counterexamples**: `radialNonNormalMatrix` (and subcritical `subcriticalRadialNonNormalMatrix`), `radialNonNormalMatrix_pos`, `isIrreducible_radialNonNormalMatrix`, `maxSingularValue_eq_basicReproductionNumber_radialNonNormalMatrix`, and `not_isStarNormal_radialNonNormalMatrix`.
- **Sharp repaired equivalences**:
  - `maxSingularValue_eq_basicReproductionNumber_iff_isStarNormal_of_card_le_two`: for $\lvert n \rvert \le 2$, $\sigma_{\max}(K) = \rho(K) \iff K$ is normal.
  - `maxSingularValue_susceptibilityNextGen_eq_iff_isStarNormal`: in arbitrary dimension $n$, for symmetric irreducible $C$ and positive diagonal $Q$, $\sigma_{\max}(Q C) = \rho(Q C) \iff Q C$ is normal.
  - `maxSingularValue_eq_basicReproductionNumber_iff_of_isIrreducible`: for an arbitrary irreducible nonnegative matrix $K$ on a nonempty finite set with unit positive right Perron vector $v$, $\sigma_{\max}(K) = \rho(K)$ holds if and only if $K^\top v = \rho(K) v$ (so $v$ and the left Perron vector $w$ are aligned, $\kappa = 1$) and $\lVert K y \rVert_2 \le \rho(K) \lVert y \rVert_2$ for all $y \perp v$.

## Source & Attribution

- **Title**: *What $R_0$ Deletes: Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number*
- **Author**: Fabio Sanchez (Escuela de Matemática-CIMPA, Universidad de Costa Rica)
- **Copyright**: Copyright © 2026 Fabio Sanchez (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2607.03979](https://arxiv.org/abs/2607.03979) (formalized version: `arXiv:2607.03979v1`, submitted 2026-07-04, updated 2026-07-07, `math.DS`, `q-bio.PE`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties or conditions of any kind (see Section 5 of `CC BY 4.0` at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2607_03979.lean`, `Papers/arxiv_2607_03979/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and mechanically verifying its mathematical definitions, theorem statements, and proofs in Lean 4 (together with the statement notes documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope & Verification Status

- **Verification**: `0` errors, `0` warnings, `0` `sorry`s; every declaration depends only on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms and zero open-conjecture assumptions.
- **Scope boundary on external empirical datasets**: Every mathematical definition, numbered identity, proposition (`Proposition 4.1`), remark, perturbation derivative, compositional-lethality theorem, and explicit matrix witness across Sections 1–8 of the compiled preprint is formalized and proved under standard Lean axioms. Empirical summary medians and correlations computed over the external Prem et al. (2021) 177-country synthetic contact matrices and WPP2019 population tables (external datasets not bundled in the source archive) are out of scope as empirical data processing; all mathematical quantities and universal bounds governing Section 6—including Henrici's Frobenius-normalized departure from normality, the reciprocity-symmetrization decomposition, and the strict Kantorovich angle bound for the 16-band Davies et al. (2020) COVID-19 susceptibility profile on arbitrary 16-band irreducible contact matrices—are proved in full.
- **Reused general foundations**: Built on `Mathlib` (`Matrix`, `Matrix.IsIrreducible`, `Matrix.IsSymm`, `Matrix.IsHermitian`, `EuclideanSpace`, `HasDerivAt`), `TauCeti` (`TauCeti.LinearAlgebra.Matrix.PerronFrobenius`, `TauCeti.Analysis.Matrix.Normal`, `TauCeti.Analysis.Matrix.Frobenius`, `TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm`, `TauCeti.Analysis.Matrix.SingularValues`), and `PaperLib` (`PaperLib.LinearAlgebra.Matrix.SymmetricPerron`, `PaperLib.Analysis.Matrix.SchurTriangular`).

## Section-to-Module Mapping

| Compiled Source (`main.tex`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2607_03979.EpidemicEigenstructure`) |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1) ($R_0 = \rho(K)$, lines 49–55) | [`Defs.lean`](Papers/arxiv_2607_03979/Defs.lean) | `basicReproductionNumber`, `basicReproductionNumber_pos_of_isIrreducible`, `spectralRadius_eq_ofReal_basicReproductionNumber` |
| Sec. 2, Eqs. (2)–(3) ($K = Q C D$ & normality, lines 74–88) | [`Defs.lean`](Papers/arxiv_2607_03979/Defs.lean) | `nextGenMatrix`, `susceptibilityNextGen`, `nextGenMatrix_mul_transpose`, `transpose_mul_nextGenMatrix`, `isStarNormal_nextGenMatrix_iff_exists_pos_smul`, `isStarNormal_susceptibilityNextGen_iff_scalar` |
| Sec. 3, Eq. (4) & Table 1 ($\kappa$, $\theta$, burden $v$ & source $w$, lines 89–117) | [`Defs.lean`](Papers/arxiv_2607_03979/Defs.lean) | `burdenVec`, `sourceVec`, `eigConditionNumber`, `sourceBurdenAngle`, `operatorConditionNumber`, `operatorAngle`, `one_le_eigConditionNumber`, `cos_sourceBurdenAngle`, `exists_equal_basicReproductionNumber_lt_conditionNumber` |
| Sec. 4, Prop. 4.1 & Rem. 4.1 (lines 119–155) | [`KantorovichBound.lean`](Papers/arxiv_2607_03979/KantorovichBound.lean) | `symmetrizedNextGen`, `susceptibilityNextGen_eq_sqrt_conj`, `perronSymmVec`, `perronMass`, `eigConditionNumber_susceptibilityNextGen_eq`, `eigConditionNumber_susceptibilityNextGen_bounds`, `sourceBurdenAngle_susceptibilityNextGen_le_kantorovichAngleCap`, `eigConditionNumber_susceptibilityNextGen_eq_one_iff_scalar`, `exists_contact_operatorConditionNumber_eq_kantorovichCap`, `operatorConditionNumber_susceptibilityNextGen_lt_of_exists_between`, `isLUB_operatorConditionNumber_susceptibilityNextGen`, `operatorAngle_nextGenMatrix_smul_eq_zero` |
| Sec. 5, Eq. (7), reactivity bound & $2 \times 2$ caricature (lines 156–173) | [`TransientRisk.lean`](Papers/arxiv_2607_03979/TransientRisk.lean) | `maxSingularValue`, `maxSingularValue_eq_singularValues_zero`, `reactivityGap`, `reactivityRatio`, `basicReproductionNumber_le_maxSingularValue`, `maxSingularValue_eq_basicReproductionNumber_of_isStarNormal`, `radialNonNormalMatrix`, `maxSingularValue_eq_basicReproductionNumber_iff_of_isIrreducible`, `transientCaricature`, `tendsto_pow_transientCaricature`, `lt_reactivityRatio_transientCaricature`, `sum_transientCaricature_gen_one` |
| Sec. 6, Frobenius departure $\nu$, reciprocity split & Davies contrast (lines 174–205) | [`TransientRisk.lean`](Papers/arxiv_2607_03979/TransientRisk.lean), [`KantorovichBound.lean`](Papers/arxiv_2607_03979/KantorovichBound.lean) | `normalizedNormalityDeparture`, `normalizedNormalityDeparture_eq_zero_iff_isStarNormal`, `symmetrizeContact`, `susceptibilityAngleComponent`, `contactAsymmetryRemainder`, `daviesSusceptibility`, `susceptibilityContrast_daviesSusceptibility`, `susceptibilityAngleComponent_daviesSusceptibility_lt` |
| Sec. 7, Eq. (9), non-multiplicativity $\rho(QCD) \ne \rho(Q)\rho(C)\rho(D)$ (lines 206–218) | [`Defs.lean`](Papers/arxiv_2607_03979/Defs.lean) | `basicReproductionNumber_nextGenMatrix_bounds`, `basicReproductionNumber_nonMult_nextGen_ne_mul`, `basicReproductionNumber_nonMult_susceptibility_ne_mul` |
| Sec. 8, Eq. (11) & Table 2 ($-d\log\rho/d\epsilon = w_g v_g / (w^\top v)$ & lethality divergence, lines 219–247) | [`InterventionSensitivity.lean`](Papers/arxiv_2607_03979/InterventionSensitivity.lean) | `protectGroupSusceptibility`, `protectGroupMatrix`, `hasDerivAt_neg_log_basicReproductionNumber_protectGroupMatrix`, `deriv_neg_log_basicReproductionNumber_protectGroupSusceptibility`, `r0Sensitivity`, `mortalitySensitivity`, `r0Sensitivity_proportional_mortalitySensitivity_iff`, `infectionLethality`, `infectionLethality_protectGroupMatrix_fin_two`, `planner_r0_and_lethality_divergence` |

## Statement Notes

Two minor prose statement discrepancies in Section 2 (lines 84–87, proportional $Q \propto D$ profiles) and Section 5 (lines 159–161, radiality $\|K\|_2 = \rho(K)$ vs. normality for $n \ge 3$) are documented with compiling counterexamples on strictly positive irreducible matrices and sharp repaired characterizations in `## Formalization Notes`.
