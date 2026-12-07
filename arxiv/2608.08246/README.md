# Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2608_08246`) of Daniel M. Pellegrino and Anselmo Raposo, *"Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps"* (`arXiv:2608.08246`).

## Source & Attribution

- **Title**: *Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps*
- **Author(s)**: Daniel M. Pellegrino, Anselmo Raposo
- **Copyright**: Copyright © 2026 Daniel M. Pellegrino, Anselmo Raposo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08246 (`arXiv:2608.08246v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero custom axioms, and zero external axiomatic assumptions. In particular, every cited classical ingredient used in the paper's proofs is formalized from first principles inside the repository:

- Geramita--Pullman integral Hurwitz--Radon family construction (`HurwitzRadon.lean`);
- Classical real Hurwitz--Radon cardinality upper bound $s \le \rho(n) - 1$ (`HurwitzRadon.lean`);
- Explicit Hadamard constructions including Paley order-12 (`HurwitzRadon.lean`);
- Finite Clifford $2$-group $H_q$ normal-form group structure and spinor-sector irrep dimension $2^{\lfloor q/2 \rfloor}$ (`CliffordGroup.lean`);
- Finite-group unitary dual, Schur orthogonality, matrix-valued Plancherel identity, and Fourier block operator-norm bound (`CliffordFourier.lean`);
- Theorem 3.5 of Li--Nakatsukasa--Soma--Uschmajew on best rank-one Frobenius approximation ratios and orthogonal-tensor rigidity (`RankOneApproximation.lean`).

Every compiled definition, lemma, proposition, theorem, corollary, and proof in the source manuscript (Sections 1--7 and Appendix A) is formalized on canonical `Mathlib` and `TauCeti` carriers (`ContinuousMultilinearMap`, `Matrix.Norms.L2Operator`, `Matrix.Norms.Frobenius`, `Matrix.IsHadamard`, `Matrix.orthogonalGroup`, `Matrix.unitaryGroup`, `MeasureTheory.Measure.toSphere`, `padicValNat`, `TauCeti.radonHurwitz`, `TauCeti.IsHurwitzRadonFamily`, and `TauCeti.RepresentationTheory.CharacterTable`). See `## Formalization Notes` for source formalization notes (`None.`).

## Module Map

| Module | Source Coverage & Key Results |
|:--- |:--- |
| [`../arxiv-2608.08246.lean`](Papers/arxiv_2608_08246/) | Top-level umbrella importing and re-exporting all 12 submodules |
| [`Defs.lean`](Papers/arxiv_2608_08246/Defs.lean) | Matrix norms (`matrixOpNorm`, `matrixHSNorm`, `matrixNorm2`), sign tensors and unimodular forms (`IsSignTensor`, `IsUnimodularForm`), slice pencils, KSZ constants (`kszLambdaMulti`, `kszLambda`, `kszK`, `kszKDiag`), defect functionals, Hadamard orders, canonical `TauCeti.radonHurwitz` evaluation (`radonHurwitz_eq_of_two_pow_mul_odd`), spherical measures, $\Phi_A$, $\delta_k(A)$, $\mathrm{App}_k$, and $\mathrm{App}_k^\pm$ |
| [`FourthMoment.lean`](Papers/arxiv_2608_08246/FourthMoment.lean) | Pencil norm representation, universal lower bound $\Lambda(r,m,n) \ge \sqrt{n}$, spherical monomial moments, fourth-moment Gram defect inequality (`fourth_moment_defect_le`), equality characterization, integral defect gap, and orthogonal-multiplication equivalence |
| [`HurwitzRadon.lean`](Papers/arxiv_2608_08246/HurwitzRadon.lean) | Hadamard order closure and Paley order-12 construction (`isHadamardOrder_twelve`), Geramita--Pullman integral theorem (`exists_isIntegralHurwitzRadonFamily`), real Hurwitz--Radon upper bound (`card_le_hurwitzRadon_sub_one_of_isHurwitzRadonFamily`), and `TauCeti.IsHurwitzRadonFamily` bridge (`isHurwitzRadonFamily_iff_tauCeti`) |
| [`ExactAndSubcritical.lean`](Papers/arxiv_2608_08246/ExactAndSubcritical.lean) | Main Theorem A(i) (`exact_square_extremizers`, `discrete_spectral_gap`, `main_theorem_A_i`), $\Lambda(n,n,n)=\sqrt{n} \iff n \in \{1,2,4,8\}$, exact rectangular and Hadamard-row constructions, irrational semigroup approximation (`tendsto_sInf_semigroup_gaps`), and Main Theorem A(ii) (`subcritical_asymptotic_construction`, `main_theorem_A_ii`) |
| [`SliceSelection.lean`](Papers/arxiv_2608_08246/SliceSelection.lean) | Analytic Hilbert--Schmidt defect bounds, square-slice spectral estimate (`spectral_slice_bound`), uniform $q$-subset averaging (`exists_slice_subset_average_pairDefect_le`), singular-value polar approximation (`exists_orthogonal_matrixHSNorm_sub_le`), and average orthogonal anticommutator bound |
| [`CliffordGroup.lean`](Papers/arxiv_2608_08246/CliffordGroup.lean) | Hermitian dilation $\mathcal{X}(Q) \in O(2n)$, Clifford $2$-group $H_q$ (`CliffordTwoGroup`), Pauli/chirality matrix models, and spinor-sector irreducible dimension $2^{\lfloor q/2 \rfloor}$ (`finrank_eq_two_pow_div_two_of_isIrreducible_cliffordTwoGroup`) |
| [`CliffordFourier.lean`](Papers/arxiv_2608_08246/CliffordFourier.lean) | Finite-group unitary dual (`UnitaryDual`), Schur orthogonality, regular-character completeness, matrix Plancherel (`matrix_plancherel`), cubic Fourier identity, Fourier block operator norm bound (`fourierBlock_opNorm_le`), and central-character obstruction (`central_character_obstruction`) |
| [`CliffordWordBounds.lean`](Papers/arxiv_2608_08246/CliffordWordBounds.lean) | Normal-form word products on $H_q$, pointwise and averaged word-reordering error (`normal_word_error_le`), and dimension lower bounds for almost anticommuting unitary involutions and orthogonal dilations (`average_orthogonal_dilation_obstruction`) |
| [`HigherOrderDefect.lean`](Papers/arxiv_2608_08246/HigherOrderDefect.lean) | Higher-order slice representation, product-sphere fourth-moment defect inequality (`higher_fourth_moment_defect_le`), explicit $2 \times 2 \times 4 \times 4$ quadrilinear extremizer (`quadrilinearExtremizer`), $L^2$ defect bound, scaled multilinear orthogonal multiplication, and Main Theorem B (`main_theorem_B`) |
| [`HigherConstructions.lean`](Papers/arxiv_2608_08246/HigherConstructions.lean) | Exact Kronecker tensor-product extremizer (`kszLambdaMulti_higherDims_eq_sqrt_prod`), higher-order subcritical construction under $\limsup (\sum_\nu r_{\nu,n})/\log_2 n < 2$ (`higher_order_asymptotic_construction`), and logarithmic floor corollary |
| [`Supercritical.lean`](Papers/arxiv_2608_08246/Supercritical.lean) | Supercritical lower bound $K_{r,n} - 1 \ge c / (1 + \log_2 n)^4$ for $r \ge 2\lceil\log_2(8n)\rceil$ (`supercritical_gap`), full Main Theorem A assembly (`main_theorem_A`), coordinate-fixing monotonicity, and higher-order supercritical lower bound (`higher_order_supercritical_lower_bound`) |
| [`RankOneApproximation.lean`](Papers/arxiv_2608_08246/RankOneApproximation.lean) | Rank-one Frobenius distance identity (`best_rank_one_distance_sq_eq`), $\mathrm{App}_k^\pm = \Lambda_k / \sqrt{\prod d_j}$, Li--Nakatsukasa--Soma--Uschmajew Theorem 3.5 (`bestRankOneAppRatio_ge_inv_sqrt_minComplProd`, `ratio_eq_inv_sqrt_minComplProd_iff_smul_isOrthogonalTensor`), square trilinear sign-ratio gap, and subcritical asymptotics for $\mathrm{App}_3$ and $\mathrm{App}_k$ |
