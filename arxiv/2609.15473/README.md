# The Lower Envelope of Ultraspherical Polynomials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All definitions, algebraic identities, polynomial bounds, spectral estimates, integral moment majorants, and theorems in K. Castillo and S. Sadigova, *"The lower envelope of ultraspherical polynomials"* (`arXiv:2609.15473`, `OliveiraQuestion2.tex`), were verified and formalized directly as stated without statement discrepancies.

## Source & Attribution

- **Title**: *The lower envelope of ultraspherical polynomials*
- **Author(s)**: K. Castillo, S. Sadigova
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.15473 (`arXiv:2609.15473v2`); arXiv math.CA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all sections, theorems, propositions, lemmas, corollaries, endpoint identities, and counterexamples in `OliveiraQuestion2.tex` (`arXiv:2609.15473`).

## Mathematical Summary

For parameters $a, b > -1$, let $R_n^{(a,b)}(x) = P_n^{(a,b)}(x) / P_n^{(a,b)}(1)$ denote the endpoint-normalized Jacobi polynomial of degree $n$. Fix $\alpha \ge 0$, write $U_n(x) = R_n^{(\alpha,\alpha)}(x)$ and $Q_n(x) = R_n^{(\alpha+1,\alpha)}(x)$, set $\xi_0 = -1$, and let $\xi_n$ be the largest zero of $Q_n$ for $n \ge 1$. Interlacing and asymptotic density give the partition
$$-1 = \xi_0 < \xi_1 < \xi_2 < \cdots < 1, \qquad \lim_{n \to \infty} \xi_n = 1.$$

1. **Pointwise Lower Envelope (Theorem 1.1)**: For every $\alpha \ge 0$, $k \ge 1$, and $x \in [\xi_{k-1}, \xi_k]$,
   $$U_k(x) = \min_{n \ge 0} U_n(x),$$
   answering Question 2 posed by F. M. de Oliveira Filho (2009). At the breakpoints $\xi_k$, adjacent degrees agree ($U_k(\xi_k) = U_{k+1}(\xi_k)$), and at the interval endpoints $U_n(-1) = (-1)^n$ and $U_n(1) = 1$.
2. **Auxiliary Recurrence & Positive Connection (Section 2)**: Contiguous relations express $U_m(x) - U_k(x)$ for $m \ge k \ge 1$ in terms of $Q_k(x) \le 0$, $Q_{k-1}(x) \ge 0$, and auxiliary recurrence solutions $W_r^{(c,\lambda)}(x)$ ($\lambda = \alpha + 1/2$), reducing $U_m(x) \ge U_k(x)$ to $W_r^{(c,\lambda)}(x) \le 1$. A monic connection recurrence shows that for $\lambda \ge 1/2$, $W_N^{(c,\lambda)}(x)$ is a convex combination of Legendre-parameter solutions $W_j^{(K,1/2)}(x)$ with $K = c/(2\lambda)$ (and strictly positive weight on $j = 1$ when $\lambda > 1/2$ and $N \ge 3$).
3. **Auxiliary Plateau Bounds (Section 3 & Appendix A)**: Combining a rotation convex-combination representation for initial degrees with a two-step quadratic energy dissipation bound for later degrees—and explicit polynomial positivity estimates for degrees $4$ and $5$ when $K \le 6$—gives $W_N^{(K,1/2)}(\cos \theta) \le 1$ for $0 \le \theta \le \min\{\pi/2, 2\pi/K\}$, which transfers via the positive connection formula to $W_N^{(c,\lambda)}(\cos \theta) \le 1$ for $0 \le \theta \le \min\{\pi/2, 4\pi\lambda/c\}$ (strictly $< 1$ when $\lambda > 1/2$, $\theta > 0$, and $N \ge 1$).
4. **Spectral Largest-Zero Bound (Section 4)**: Realizing $1$ and the zeros of $Q_{k-1}$ as eigenvalues of a weighted symmetric tridiagonal matrix and applying a Rayleigh quotient with linear test vector yields $\arccos \xi_{k-1} \le 4\pi\lambda/(k+1)$ for all $k \ge 3$, establishing the main envelope on $[\xi_{k-1}, \xi_k]$ for $k \ge 3$.
5. **Initial Two Intervals (Section 5 & Appendix B)**: Using the normalized Laplace integral representation and symmetric Beta even moments to majorize $U_n(x)$ for $n \ge 7$ alongside explicit algebraic factorizations for $0 \le n \le 6$ establishes the envelope on $[-1, \xi_1]$ and $[\xi_1, \xi_2]$.
6. **Minimising Degrees & Question 1 (Section 6)**: For every $\alpha \ge 0$ and $-1 < x < 1$, the least minimising index $k$ exists uniquely and satisfies $U_0(x) \ge U_1(x) \ge \cdots \ge U_k(x)$. For an arbitrary minimising degree, the Legendre case $(\alpha, x) = (0, -1/3)$ attains its global minimum $-1/3$ at degrees $1$, $2$, and $5$, so $k = 5$ is a minimiser with $P_2(-1/3) = -1/3 < 11/27 = P_3(-1/3)$ and $-1/3 \notin [\xi_4, \xi_5]$ (since $\xi_4 > 1/2$), giving a negative answer to Question 1 at $\alpha = 0$. Conversely, for $\alpha > 0$, degree $k \ge 1$ minimizes iff $x \in [\xi_{k-1}, \xi_k]$, with uniqueness on $(\xi_{k-1}, \xi_k)$, a two-degree tie $\{k, k+1\}$ at $x = \xi_k$, and initial descent $U_0(x) \ge \cdots \ge U_k(x)$ up to every minimising degree.

## Module Index

Top-level umbrella module: `Papers/arxiv_2609_15473.lean` (exports all submodules below under namespace `Papers.arxiv_2609_15473`).

| Source Section (`OliveiraQuestion2.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Auxiliary solutions & positive connection | `Papers/arxiv_2609_15473/AuxiliaryConnection.lean` | `U`, `Q`, `xi`, `strictMono_xi`, `tendsto_xi_one`, `exists_cell_of_mem_Ico`, `contiguous_difference`, `contiguous_representation`, `ultraspherical_recurrence`, `auxW`, `representation_lemma`, `U_antitone_on_cell`, `U_strictAnti_on_cell`, `U_ge_of_auxW_le_one`, `U_lt_of_auxW_lt_one`, `positive_connection`, `benchmark_auxiliary_connection` |
| Section 3 & Appendix A: Auxiliary upper bounds | `Papers/arxiv_2609_15473/AuxiliaryPlateau.lean` | `exceptional_auxiliary_degree_four`, `exceptional_auxiliary_degree_four_lt`, `exceptional_auxiliary_degree_five`, `exceptional_auxiliary_degree_five_lt`, `auxW_half_one_lt`, `legendre_plateau`, `auxiliary_upper_bound`, `auxiliary_strict_upper_bound` |
| Section 4: Largest-zero spectral angle bound | `Papers/arxiv_2609_15473/SpectralAngleBound.lean` | `largest_zero_pos`, `largest_zero_angle_mem_Ioo`, `one_sub_largest_zero_le`, `largest_zero_angle_le` |
| Section 5, Appendix B, & Section 6 counterexample | `Papers/arxiv_2609_15473/InitialCellsAndMoments.lean` | `betaNormConst`, `U_eq_laplace_expectation`, `beta_even_moment`, `U_two`–`U_six`, `xi_one_eq`, `xi_two_eq`, `majorantM`, `large_initial_degrees_first`, `large_initial_degrees_first_strict`, `large_initial_degrees_second`, `large_initial_degrees_second_strict`, `first_cell`, `first_cell_strict_of_pos`, `second_cell`, `second_cell_strict_of_pos`, `legendre_counterexample_values`, `legendre_counterexample_tail`, `legendre_counterexample_min_iff`, `legendre_counterexample_question_one`, `legendre_counterexample_not_mem_cell`, `legendre_counterexample_Q_signs` |
| Sections 1, 4.1, 5, & 6 | `Papers/arxiv_2609_15473/MainEnvelope.lean` | `main_envelope_ge_three`, `main_envelope_ge_three_strict`, `main_envelope_le`, `main_envelope`, `main_envelope_eq_sInf`, `U_eq_succ_at_xi`, `U_pred_eq_at_xi`, `main_envelope_endpoints`, `least_minimiser_antitone`, `existsUnique_least_minimiser`, `minimiser_Q_signs`, `positive_minimisers_strict_interior`, `positive_minimisers_breakpoint`, `positive_minimisers_iff`, `positive_minimisers_antitone`, `positive_minimisers`, `benchmark_main_envelope` |
