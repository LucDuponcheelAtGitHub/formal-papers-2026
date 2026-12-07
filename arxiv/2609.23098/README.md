# A short operator proof of Hoeffding inequalities for Markov chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oleksii Kachaiev, *"A short operator proof of Hoeffding inequalities for
Markov chains"* (`arXiv:2609.23098v1`).

## Source & Attribution

- **Title**: *A short operator proof of Hoeffding inequalities for Markov chains*
- **Author(s)**: Oleksii Kachaiev
- **Copyright**: Copyright © 2026 Oleksii Kachaiev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23098 (`arXiv:2609.23098v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, theorems, lemmas, propositions, corollaries, and remarks
in `main.tex` (`arXiv:2609.23098v1`), in `namespace
Papers.arxiv_2609_23098`:

1. **Scalar Markov Hoeffding inequality (Section 2)**:
   - General-state-space $L^2(\pi)$ Markov operator $P$, constant projection $\Pi$, absolute
     spectral gap $1 - \lambda$, León–Perron operator $Q_\lambda = \Pi + \lambda(I - \Pi)$ and its
     square root $Q_\lambda^{1/2}$, and contraction factorization $P = Q_\lambda^{1/2} K Q_\lambda^{1/2}$
     with $\|K\| = 1$.
   - Discrete-time Feynman–Kac representation and León–Perron operator domination
     (Lemma 2), rank-one resolvent criterion and convexity reduction to the classical
     Bernoulli Hoeffding lemma (Lemma 3, Proposition 4, Remark 4), and the full scalar Markov
     Hoeffding inequality (Theorem 1) together with lower-tail, two-sided, monotone-in-$\lambda$
     (Remark 1), nonstationary $L^2$/$L^\infty$ initial-law (Remark 2), and i.i.d. ($\lambda = 0$,
     Remark 3) specializations.
   - Exact one-dimensional secular characterization of the one-step operator norm
     (Proposition 5), including the unique-root vs. $\kappa$ dichotomy.
2. **Matrix Markov Hoeffding inequality (Section 3)**:
   - Self-contained proof of the bounded multi-matrix Golden–Thompson inequality via complex-strip
     interpolation (`GoldenThompsonStrip.lean`, `GoldenThompsonInterp.lean`, `GoldenThompson.lean`).
   - Hilbert–Schmidt space $S_2^d = \mathbb{C}^{d \times d}$ (`HilbertSchmidtMatrices.lean`) and
     lifted Hilbert space $\mathcal{H}_d = L^2(\pi; S_2^d)$ (`LiftedMarkovOperators.lean`,
     `LiftedMulOperators.lean`) with lifted León–Perron factorization $\widetilde{P} =
     Q_\lambda^{1/2} K Q_\lambda^{1/2}$.
   - Noncommutative MGF operator-product reduction (Lemma 7), finite-rank
     Schur-complement resolvent criterion and functional-calculus lift (Lemma 8),
     and the matrix Markov Hoeffding inequality (Theorem 6), together with the
     centering remark (Remark 5), lower-tail and operator-norm bounds, real symmetric
     specialization, and direct complex Hermitian corollary (Corollary 9).
3. **Concrete instantiations (`Examples.lean`)**:
   - Explicit two-state lazy reversible Markov chain `twoStateKernel` with verified spectral gap
     $\|P - \Pi\| = \lambda$ and joint non-degenerate instantiations of the scalar Hoeffding
     bound, secular equation, and matrix operator-product/Hoeffding bounds with non-commuting
     complex Hermitian Pauli observables.

## Paper-to-Lean Index

All declarations below reside in `namespace Papers.arxiv_2609_23098`.

| Paper item (`main.tex`) | Lean declaration | Module |
| --- | --- | --- |
| Theorem 1 (Scalar Markov Hoeffding) | `scalar_markov_hoeffding_upper`, `scalar_markov_hoeffding_upper_two_mul`, `scalar_markov_hoeffding_lower`, `scalar_markov_hoeffding_two_sided` | `ScalarHoeffding.lean` |
| Remark 1 (Monotonicity in $\lambda$) | `scalar_markov_hoeffding_upper_of_le` | `ScalarHoeffding.lean` |
| Remark 2 (Nonstationary initial laws) | `nonstationary_markov_hoeffding_L2`, `nonstationary_markov_hoeffding_Linfty` | `ScalarHoeffding.lean` |
| Remark 3 (i.i.d. specialization) | `iid_kernel_norm_sub_constProj_eq_zero`, `iid_markov_hoeffding_upper` | `ScalarHoeffding.lean` |
| Lemma 2 (León–Perron operator domination) | `feynmanKac_eq`, `leon_perron_op_domination`, `leon_perron_op_domination_shift` | `ScalarFeynmanKac.lean` |
| Lemma 3 (Rank-one resolvent bound) | `resolvent_criterion`, `rankOne_resolvent_bound` | `ScalarResolvent.lean` |
| Remark 4 (Effective Bernoulli parameter) | `effectiveBernoulliParam`, `effectiveBernoulliParam_mem_Icc`, `effectiveBernoulliParam_sub_half` | `ScalarResolvent.lean` |
| Proposition 4 (Positivity of resolvent weights) | `scalar_resolvent_denominator_pos` | `ScalarResolvent.lean` |
| Proposition 5 (Secular characterization of the one-step bound) | `secularFunc`, `secularFunc_continuousOn`, `secularFunc_strictAntiOn`, `secularFunc_tendsto_zero`, `one_step_norm_eq_sInf_secular`, `one_step_norm_eq_root_of_exists_gt_one`, `one_step_norm_eq_kappa_of_le_one` | `ScalarSecular.lean` |
| Theorem 6 (Matrix Markov Hoeffding) | `matrix_markov_hoeffding`, `matrix_markov_hoeffding_pi_sq`, `matrix_markov_hoeffding_lower`, `matrix_markov_hoeffding_opNorm` | `MatrixHoeffding.lean` |
| Remark 5 (Centering) | `matrix_markov_hoeffding_noncentered` | `MatrixHoeffding.lean` |
| Multi-matrix Golden–Thompson inequality (Section 3) | `bounded_multi_matrix_golden_thompson`, `bounded_multi_matrix_golden_thompson_scaled`, `matrix_markov_gt_tail_bound` | `GoldenThompson.lean`, `MatrixHoeffding.lean` |
| Lemma 7 (Matrix operator-product bound) | `noncommMGF`, `matrix_operator_product_bound` | `MatrixFeynmanKac.lean` |
| Lemma 8 (Matrix one-step operator bound) | `matrix_resolvent_criterion`, `matrix_one_step_bound`, `matrix_one_step_bound_seq` | `MatrixResolvent.lean` |
| Corollary 9 (Complex Hermitian observables) | `matrix_markov_hoeffding_real_symmetric`, `matrix_markov_hoeffding_complex_hermitian` | `MatrixHoeffding.lean` |

## Module Structure

- `Papers/arxiv-2609.23098.lean` — root export module importing all 16 submodules.
- `Papers/arxiv-2609.23098/MarkovOperators.lean` — complex $L^2(\pi)$ Markov operator, constant projection, León–Perron operator $Q_\lambda$, square root $Q_\lambda^{1/2}$, and contraction factorization.
- `Papers/arxiv-2609.23098/ScalarMulOperators.lean` — real/complex $L^2(\pi)$ norm equality for $P - \Pi$ and bounded multiplication operators $M_f$.
- `Papers/arxiv-2609.23098/ScalarFeynmanKac.lean` — scalar discrete-time Feynman–Kac formula and León–Perron operator domination (Lemma 2).
- `Papers/arxiv-2609.23098/ScalarResolvent.lean` — effective Bernoulli parameter (Remark 4), denominator positivity (Proposition 4), resolvent criterion, and rank-one resolvent bound (Lemma 3).
- `Papers/arxiv-2609.23098/ScalarHoeffding.lean` — scalar Markov Hoeffding inequalities (Theorem 1), monotonicity in $\lambda$ (Remark 1), nonstationary initial-law bounds (Remark 2), and i.i.d. specialization.
- `Papers/arxiv-2609.23098/ScalarSecular.lean` — secular equation and exact one-step operator norm characterization (Proposition 5).
- `Papers/arxiv-2609.23098/GoldenThompsonStrip.lean` — Frobenius inner product, phase measure $\xi_n$, and strip matrix product setup.
- `Papers/arxiv-2609.23098/GoldenThompsonInterp.lean` — complex-strip three-lines / subharmonic interpolation estimate for matrix products.
- `Papers/arxiv-2609.23098/GoldenThompson.lean` — bounded multi-matrix Golden–Thompson inequality.
- `Papers/arxiv-2609.23098/HilbertSchmidtMatrices.lean` — Hilbert–Schmidt matrix space $S_2^d$, two-sided multiplication, and symmetrized anticommutator $T_{t,\phi}(x)$.
- `Papers/arxiv-2609.23098/LiftedMarkovOperators.lean` — lifted Hilbert space $\mathcal{H}_d = L^2(\pi; S_2^d)$, embedding $J$, projection $\Pi = J J^*$, lifted Markov operator $\widetilde{P}$, and lifted León–Perron factorization.
- `Papers/arxiv-2609.23098/LiftedMulOperators.lean` — operator-valued multiplication operators, half-step operators $E_t$, and positive one-step operators $M_{t,\phi}(\theta)$.
- `Papers/arxiv-2609.23098/MatrixFeynmanKac.lean` — noncommutative MGF and operator-product bound (Lemma 7).
- `Papers/arxiv-2609.23098/MatrixResolvent.lean` — spectral functional calculus for $T_{t,\phi}$, finite-rank Schur-complement resolvent criterion, and matrix one-step bound (Lemma 8).
- `Papers/arxiv-2609.23098/MatrixHoeffding.lean` — matrix Markov Hoeffding inequality (Theorem 6), noncentered remark (Remark 5), real symmetric comparison, and complex Hermitian corollary (Corollary 9).
- `Papers/arxiv-2609.23098/Examples.lean` — concrete two-state Markov chain and non-commuting Pauli matrix joint-hypothesis instantiations.

## Formalization Notes

None.
