# An explicit non-elementary matrix over a bivariate Laurent polynomial ring

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasiliy Ionin and Artem Semidetnov, *An explicit non-elementary matrix over a bivariate Laurent polynomial ring* (`arXiv:2609.04275`, `SL2vsE2.tex`).

## Source & Attribution

- **Title**: *An explicit non-elementary matrix over a bivariate Laurent polynomial ring*
- **Author(s)**: Vasiliy Ionin, Artem Semidetnov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.04275 (`arXiv:2609.04275v1`); arXiv math.GR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations and proofs in this formalization are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Formalized results**: Every mathematical definition, construction, lemma, proposition, theorem, and example proved in `arXiv:2609.04275` (`thm:main`, `subsec:novelty`, `eq:factorization`, `prop:elementary-bound`, `lem:intersections`, `lem:group-intersections`, `lem:amalgam`, `prop:amalgam-criterion`, `lem:coset`, the equivalent formulation for fields admitting a nontrivial rank-one discrete valuation, the concrete rational series `A = ℤ_{(p)}` giving $M_p \in \mathrm{SL}_2(\mathbb{Q}[X^{\pm 1}, Y^{\pm 1}]) \setminus \mathrm{E}_2(\mathbb{Q}[X^{\pm 1}, Y^{\pm 1}])$, the `ℚ_p`, `k(t)`, and `k((t))` specializations, and joint hypothesis non-vacuity) is proved in `namespace Papers.arxiv_2609_04275`.
- **Historical context boundary**: Section 2 (`sec:historical-overview`) and the classical cells of Figure 1 (`fig:landscape`) quote prior external literature theorems (Cohn 1966, Suslin 1977, Wright 1978, Bachmuth–Mochizuki 1982, Chu 1984) as historical motivation; the formalization verifies the positive `(0, 0)`, `(1, 0)`, `(0, 1)` `GE_2` cases (`Ring.isGE2Ring_of_field`, `Ring.isGE2Ring_laurentPolynomial`, `Ring.isGE2Ring_polynomial`, `isGE2Ring_laurentPolynomial_rat_contrast`) alongside the paper's `(2, 0)` theorem, without re-proving the cited external historical theorems of Section 2.

## Formalization Notes

None.

## Module Map

- [Papers/arxiv_2609_04275.lean](Papers/arxiv_2609_04275/): root export module re-exporting all paper modules.
- [Papers/arxiv_2609_04275/Defs.lean](Papers/arxiv_2609_04275/Defs.lean): the explicit matrix $M_\pi$ (`bivariateNonElemMatrix`), uniformizer unit (`bivariateUniformizerUnit`), fraction-field factorization $M_\pi = a b a^{-1}$ (`bivariateQElement`, `bivariateFactorA`, `bivariateFactorB`, `bivariateNonElemMatrix_eq_conj`), Gauss valuation calculations, Abramenko's elementary bound (`elementary_bivariateLaurent_le_sup`, `map_elementary_bivariateLaurent_le_sup`), and the Abramenko non-Bézout conditions (`bivariateLaurent_abramenko_conditions`).
- [Papers/arxiv_2609_04275/Intersections.lean](Papers/arxiv_2609_04275/Intersections.lean): discrete valuation ring structure of $\mathcal{O} \subset F(X, Y)$ (`bivariateValuationSubring_isDiscreteValuationRing`, `irreducible_bivariateValUniformizer`), ring and matrix-group intersections (`bivariateValuation_inter_range`, `pi_mul_bivariateValuation_inter_range`, `sl2_range_inf_dvrIntegralSubgroup`, `sl2_range_inf_dvrConjSubgroup`), the amalgam exclusion criterion (`amalgam_conj_notMem_sup_inf`, `bivariate_amalgam_criterion`), and factor memberships.
- [Papers/arxiv_2609_04275/Coset.lean](Papers/arxiv_2609_04275/Coset.lean): the coset exclusion lemma (`exists_matrix_congruences_of_bivariateFactorA_mem_mul`, `no_matrix_det_bivariateC_congruences`, `bivariateFactorA_notMem_range_mul_dvrConjSubgroup`).
- [Papers/arxiv_2609_04275/Main.lean](Papers/arxiv_2609_04275/Main.lean): Theorem A (`bivariateNonElemMatrix_notMem_elementaryGroup`, `elementaryGroup_bivariateLaurent_ne_top_of_dvr`, `not_isGE2Ring_bivariateLaurent_of_dvr`), the rank-one discrete valuation reformulation, the `A = ℤ_{(p)}` rational examples (`bivariateNonElemMatrix_prime_rat_notMem_elementaryGroup`, `bivariateNonElemMatrix_two_rat_notMem_elementaryGroup`, `not_isGE2Ring_bivariateLaurent_rat`, `isGE2Ring_laurentPolynomial_rat_contrast`), `k((t))`, `k(t)`, and `ℚ_p` examples, and `standingHypotheses_nonvacuous`.

Reusable mathematical carriers and textbook prerequisites are imported from shared library modules:
- `PaperLib.RingTheory.UnimodularRow.KrullStableRank`: canonical `Ring.IsGE2Ring` class and its `TauCeti.generalElementarySubgroup` characterization.
- `PaperLib.LinearAlgebra.GeneralLinearGroup.SpecialLinearElementary`: `elementaryGroup`, `Ring.isGE2Ring_iff_elementaryGroup_eq_top`, `conjGL`, and field/Euclidean/univariate-Laurent `GE_2` results.
- `PaperLib.GroupTheory.Pushout.AmalgamExclusion`: group-amalgam normal-form exclusion (`Group.IsPushoutSquare.subgroup_conj_notMem_sup_inf_of_notMem_mul`).
- `PaperLib.GroupTheory.ArithmeticLattice.SerreAmalgam`: Serre's amalgamated product decomposition $\mathrm{SL}_2(K) = \mathrm{SL}_2(\mathcal{O}) *_{\mathrm{SL}_2(\mathcal{O}) \cap \mathrm{SL}_2(\mathcal{O})^d} \mathrm{SL}_2(\mathcal{O})^d$ and Abramenko's even-power elementary subgroup bound.
- `PaperLib.Algebra.Polynomial.BivariateLaurent`: bivariate Laurent coordinate units `varX`, `varY`, coordinate swap, specializations, and unique factorization.
- `PaperLib.RingTheory.Valuation.{LaurentGauss,BivariateLaurentGauss}`: univariate and bivariate Gauss valuations on Laurent rings and their fraction fields, DVR intersections, primality of $X - 1$ and $Y - 1$, non-Bézout structure, and the maximal-ideal determinant obstruction modulo $\pi$.

## Paper Result Correspondence

All paper-specific Lean declarations below live in `namespace Papers.arxiv_2609_04275`.

| Paper Reference (`SL2vsE2.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 1 (`GE_2`-ring characterization) | `Ring.IsGE2Ring`, `Ring.isGE2Ring_iff_elementaryGroup_eq_top` | $\mathrm{GE}_2(R) = \mathrm{GL}_2(R) \iff \mathrm{E}_2(R) = \mathrm{SL}_2(R)$ |
| Figure 1 (`fig:landscape`, $(1, 0)$ contrast) | `isGE2Ring_laurentPolynomial_rat_contrast`, `not_isGE2Ring_bivariateLaurent_rat` | $\mathbb{Q}[X^{\pm 1}]$ is $\mathrm{GE}_2$, whereas $\mathbb{Q}[X^{\pm 1}, Y^{\pm 1}]$ is not |
| Theorem A (`thm:main`) | `bivariateNonElemMatrix`, `bivariateNonElemMatrix_notMem_elementaryGroup`, `elementaryGroup_bivariateLaurent_ne_top_of_dvr`, `not_isGE2Ring_bivariateLaurent_of_dvr` | $M_\pi \in \mathrm{SL}_2(F[X^{\pm 1}, Y^{\pm 1}]) \setminus \mathrm{E}_2(F[X^{\pm 1}, Y^{\pm 1}])$ |
| Section 1 (discrete valuation reformulation) | `bivariateNonElemMatrix_notMem_elementaryGroup_of_isUniformizer`, `not_isGE2Ring_bivariateLaurent_of_isRankOneDiscrete` | Any field with a nontrivial rank-one discrete valuation fails $\mathrm{GE}_2$ |
| Section 1 ($A = \mathbb{Z}_{(p)}$ example) | `bivariateNonElemMatrix_prime_rat_notMem_elementaryGroup`, `bivariateNonElemMatrix_two_rat_notMem_elementaryGroup` | $M_p \in \mathrm{SL}_2(\mathbb{Q}[X^{\pm 1}, Y^{\pm 1}]) \setminus \mathrm{E}_2(\mathbb{Q}[X^{\pm 1}, Y^{\pm 1}])$ for every prime $p$ |
| Section 1 ($\mathbb{Q}_p$, $\mathbb{F}_p(t)$, $\mathbb{F}_p((t))$ examples) | `not_isGE2Ring_bivariateLaurent_padic`, `not_isGE2Ring_bivariateLaurent_ratFunc`, `not_isGE2Ring_bivariateLaurent_laurentSeries` | Non-$\mathrm{GE}_2$ for bivariate Laurent rings over $\mathbb{Q}_p$, $k(t)$, and $k((t))$ |
| Subsection `subsec:novelty` | `bivariateQuotientModPi_isDomain`, `bivariateQuotientModPi_not_isBezout`, `bivariateQuotientModPi_not_isPrincipal_span_sub_one`, `quotientSpanBivariateC_not_isBezout`, `bivariateLaurent_abramenko_conditions` | $\pi$ prime, $\bigcap_n \pi^n A[X^{\pm 1}, Y^{\pm 1}] = 0$, and non-Bézout quotient mod $\pi$ |
| Section `sec:proof` (`eq:factorization`) | `bivariateQElement`, `bivariateFactorA`, `bivariateFactorB`, `bivariateNonElemMatrix_eq_conj` | $M_\pi = e_{21}(q)\, e_{12}(\pi^{-1}(Y-1)^2)\, e_{21}(q)^{-1}$ in $\mathrm{SL}_2(F(X, Y))$ |
| Proposition `prop:elementary-bound` (`subsec:elementary-bound-proof`) | `diag2nUnit_inv_bivariateC_eq_transvection_word`, `elementary_bivariateLaurent_le_sup`, `map_elementary_bivariateLaurent_le_sup` | $\mathrm{E}_2(R) \subseteq \langle \mathrm{SL}_2(A[X^{\pm 1}, Y^{\pm 1}]), \mathrm{SL}_2(A[X^{\pm 1}, Y^{\pm 1}])^d \rangle$ |
| Section `sec:proof` ($\mathcal{O}$ is a DVR) | `bivariateValuationSubring_isDiscreteValuationRing`, `bivariateValUniformizer`, `irreducible_bivariateValUniformizer` | Gauss valuation ring $\mathcal{O} \subset F(X, Y)$ is a DVR with uniformizer $\pi$ |
| Lemma `lem:intersections` | `bivariateValuation_inter_range`, `pi_mul_bivariateValuation_inter_range` | $\mathcal{O} \cap R = A[X^{\pm 1}, Y^{\pm 1}]$ and $\pi \mathcal{O} \cap A[X^{\pm 1}, Y^{\pm 1}] = \pi A[X^{\pm 1}, Y^{\pm 1}]$ |
| Lemma `lem:group-intersections` | `sl2_range_inf_dvrIntegralSubgroup`, `sl2_range_inf_dvrConjSubgroup` | Intersections of $\mathrm{SL}_2(R)$ with $\mathrm{SL}_2(\mathcal{O})$ and $\mathrm{SL}_2(\mathcal{O})^d$ |
| Lemma `lem:amalgam` | `amalgam_conj_notMem_sup_inf` | General amalgam exclusion for $aba^{-1} \notin \langle H \cap G_0, H \cap G_1 \rangle$ |
| Proposition `prop:amalgam-criterion` | `bivariate_amalgam_criterion` | Amalgam non-membership criterion in $\mathrm{SL}_2(F(X, Y))$ |
| Lemma `lem:coset` | `exists_matrix_congruences_of_bivariateFactorA_mem_mul`, `no_matrix_det_bivariateC_congruences`, `bivariateFactorA_notMem_range_mul_dvrConjSubgroup` | $e_{21}(q) \notin \mathrm{SL}_2(R) \cdot \mathrm{SL}_2(\mathcal{O})^d$ |
| Theorem `thm:main` (factor valuations) | `bivariateFactorA_mem_dvrIntegralSubgroup`, `bivariateFactorB_mem_dvrConjSubgroup`, `bivariateFactorB_notMem_dvrIntegralSubgroup`, `bivariateNonElemMatrix_notMem_sup_amalgam` | $a \in \mathrm{SL}_2(\mathcal{O})$, $b \in \mathrm{SL}_2(\mathcal{O})^d \setminus \mathrm{SL}_2(\mathcal{O})$, $M_\pi \notin \langle \mathrm{SL}_2(A[X^{\pm 1}, Y^{\pm 1}]), \dots \rangle$ |
| Joint hypothesis check | `standingHypotheses_nonvacuous` | Simultaneous witness on $A = \mathbb{Z}_{(2)}$, $F = \mathbb{Q}$, $\pi = 2$ |
