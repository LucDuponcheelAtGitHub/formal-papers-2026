# Pathwise Random Hamiltonian Simulation (`arXiv:2608.29756`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Davide Cugini, *Pathwise Random Hamiltonian Simulation*
(`arXiv:2608.29756`), proving the existence, uniqueness, closed form, universal $\ell_1$-norm
bound, error analysis, continuous resource optimization, and high-accuracy / long-time asymptotics
of the Pathwise Random Hamiltonian Simulation (PRHS) protocol unconditionally under standard Lean
axioms.

## Source & Attribution

- **Title**: *Pathwise Random Hamiltonian Simulation*
- **Author(s)**: Davide Cugini
- **Copyright**: Copyright © 2026 Davide Cugini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29756 (`arXiv:2608.29756v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_29756` and are exported via the root module
`Papers/arxiv_2608_29756.lean`:

| Module | Contents |
| --- | --- |
| `StirlingRuns.lean` | Signed Stirling numbers of the first kind, run decomposition of words, run polynomials, falling-factorial pairing, and closed-form quasi-probability `qDist`. |
| `NoncommAlgebra.lean` | Formal noncommutative power series, word exponentials `wordExp`, truncation modulo degree $M+1$, and `IsOrderMScheme`. |
| `Existence.lean` | Theorem 1 (`thm:closed_form`): order-$M$ cancellation and normalization $\sum_\alpha q_M(\alpha) = 1$. |
| `Uniqueness.lean` | Theorem 2 (`prop:uniqueness`): uniqueness of the order-$M$ quasi-probability distribution on arbitrary finite generator alphabets. |
| `L1Bound.lean` | Theorem 3 (`thm:l1bound`, $\|q_M\|_1 \le \binom{2M-1}{M}$) and Corollary 3.1 (`cor:ceiling`, $\eta \in [1, 16]$). |
| `ChannelError.lean` | Banach-algebra and quantum matrix PRHS channels, repaired single-step and $N$-step error bounds, exact $M = 1$ qDrift recovery, and explicit 1-qubit Pauli counterexample to unqualified `eq:accuracy` for $M \ge 3$. |
| `LambertW.lean` | Principal Lambert $W_0$ branch on $[0, \infty)$ and real-axis Stirling and second-order digamma asymptotics specialized from `TauCeti`. |
| `Optimization.lean` | Resource cost `totalCost`, Lambert-$W$ segment curve `segmentsN`, counterexamples to unqualified Lemma 1, repaired Lemma 1 (`lem:monotone`), and Proposition 1 (`prop:exact`). |
| `AsymptoticsEps.lean` | High-accuracy $\epsilon \to 0^+$ asymptotics (`eq:Mmaxasym`, `eq:eps0result`, `eq:eps0scaling`, sub-polynomial and super-polylogarithmic growth). |
| `AsymptoticsTime.lean` | Long-time $\Lambda T \to \infty$ asymptotics (`eq:N1asym`, `eq:Tinfresult` for $\eta > 1$, and interior $(\Lambda T)^{2/3}$ / $(\Lambda T)^{1/3}$ / linear scaling at $\eta = 1$). |
| `Witnesses.lean` | Concrete non-degenerate joint-hypothesis witnesses for all headline theorems. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2608_29756.*`) |
| --- | --- |
| Closed form $q_M(\alpha)$ (`eq:explicit`, `main.tex:158-162`) | `qDist`, `qDist_eq_pairing`, `qDist_one`, `qDist_const`, `qDist_no_repeat` |
| Order-$M$ condition (`eq:kth_order_constraint`, `main.tex:405`) | `FormalNoncommSeries.IsOrderMScheme`, `FormalNoncommSeries.isOrderMScheme_iff` |
| Theorem 1 — Closed form (`thm:closed_form`, `main.tex:412-431`) | `qDist_isOrderMScheme`, `sum_qDist_eq_one` |
| Theorem 2 — Uniqueness (`prop:uniqueness`, `main.tex:549-552`) | `isOrderMScheme_unique`, `isOrderMScheme_eq_qDist` |
| Trivial floor $\|q_M\|_1 \ge 1$ (`eq:trivial_floor`, `main.tex:608`) | `one_le_qL1Norm`, `qL1Norm_eq_one_iff` |
| Theorem 3 — Universal bound (`thm:l1bound`, `main.tex:616-623`) | `sum_qDistAbs_eq_choose`, `qL1Norm_le_choose` |
| Corollary 3.1 — Ceiling $\eta \in [1, 16]$ (`cor:ceiling`, `main.tex:643-646`) | `choose_two_mul_sub_one_isEquivalent`, `tendsto_choose_two_mul_sub_one_rpow`, `eta_mem_Icc_of_tendsto_root`, `eta_mem_Icc_of_isEquivalent` |
| Single-step & $N$-step channel error (`eq:accuracy`, `main.tex:165-171`) | `prhsChannel_sub_exactChannel_norm_le`, `prhsChannel_sub_exactChannel_norm_le_choose`, `prhsChannel_one_sub_exactChannel_norm_le`, `pow_sub_pow_norm_le_of_contraction`, `pow_sub_pow_norm_le` (see Formalization Notes) |
| Accuracy constraint & Lambert-$W$ solution (`eq:NofM`, `main.tex:692-710`) | `accRHS`, `omegaParam`, `segmentsN`, `accRHS_eq_iff_eq_segmentsN`, `runCost_segmentsN` |
| Lemma 1 — Monotonicity & range of $M$ (`lem:monotone`, `eq:Mmaxeq`, `main.tex:714-726`) | `existsUnique_Mmax`, `segmentsN_eq_one_iff_Mmaxeq`, `feasibleM_eq_Icc_and_strictAntiOn` (see Formalization Notes) |
| Stationarity equation & Proposition 1 (`eq:eqA`, `prop:exact`, `main.tex:735-756`) | `stationarityEq`, `deriv_log_totalCost_eq_zero_iff_stationarityEq`, `exact_optimum_exists_and_characterization` |
| High-accuracy limit $\epsilon \to 0^+$ (`eq:eps0result`, `eq:Mmaxasym`, `eq:eps0scaling`, `main.tex:765-792`) | `mMax_add_one_isEquivalent_atZero`, `eps_to_zero_unique_minimizer`, `log_totalCost_opt_isEquivalent_atZero`, `totalCost_opt_subpolynomial_atZero`, `totalCost_opt_superpolylog_atZero` |
| Long-time limit $\Lambda T \to \infty$, $\eta > 1$ (`eq:N1asym`, `eq:Tinfresult`, `main.tex:793-833`) | `segmentsN_one_isEquivalent_atTop`, `LT_to_infty_unique_minimizer_of_one_lt_eta` |
| Long-time limit $\Lambda T \to \infty$, $\eta = 1$ (`main.tex:834-844`) | `eta_one_interior_optimum_scaling`, `exists_eta_one_minimizer_scaling` |

## Upstream Reuse

The formalization directly reuses upstream declarations from `Mathlib`, `TauCeti`, `Cslib`, and
`CslibFrontier`:

- **`Mathlib`**: `Nat.stirlingFirst`, `Stirling.stirlingSeq`, `Stirling.tendsto_stirlingSeq_sqrt_pi`,
  `PowerSeries.exp`, `NormedSpace.exp`, `Matrix.exp_diagonal`, `Matrix.Norms.Operator`,
  `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`, `isLittleO_log_rpow_atTop`.
- **`TauCeti`**: `Real.digamma`, `Real.hasDerivAt_log_Gamma`, `Real.digamma_le_log_le`,
  `Complex.digamma_ofReal`, `TauCeti.abs_log_norm_Gamma_sub_stirling_le`,
  `Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le`.
- **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`,
  `Cslib.Quantum.isDensityMatrix_pureState`, `Matrix.traceNorm`,
  `Matrix.re_trace_conjTranspose_mul_le_traceNorm`, `Matrix.traceNorm_isometry_conj`,
  `Matrix.traceNorm_eq_max_re_trace`.

## Formalization Notes

During formalization of `arXiv:2608.29756`, two boundary hypotheses in the source manuscript were
found to be needed for strict validity of the stated inequalities; in both cases we commit explicit
counterexamples to the unqualified statement alongside the sharp repaired statements and all
downstream theorems.

1. **Channel error bound (`eq:accuracy`, `main.tex:165-171`, `arXiv:2608.29756`)**: Because $q_M$
   carries negative weights for $M \ge 3$, the single-step PRHS linear map $\mathcal{C}_M(t)$ is
   an affine (not convex) combination of unitary channels and need not be a trace-norm contraction,
   and the tail estimate scales with $(1 + \|q_M\|_1)/2$ rather than $1$. For a 1-qubit Pauli
   Hamiltonian $H_0 = Z$, $H_1 = -Z$ with $\mu = (1/4, 3/4)$, $\Lambda = 1$, $M = 3$,
   $t = 3\pi/4$, $N = 100$, $T = 75\pi$, and $\rho = |+\rangle\langle+|$ (certified as a valid
   density matrix by `isDensityMatrix_plusState`), the theorems
   `counterexample_not_traceNorm_contractive` and `counterexample_eq_accuracy` prove that
   $\|\mathcal{C}_3(t)(\rho)\|_1 > 1$ and that the literal $N$-step error
   $\frac{1}{2}\|\mathcal{C}_3(t)^N(\rho) - e^{T\mathcal{L}}(\rho)\|_1$ strictly exceeds the
   right-hand side of `eq:accuracy`. We prove the sharp single-step bound with prefactor
   $(1 + \|q_M\|_1)/2$ (`prhsChannel_sub_exactChannel_norm_le`), its universal specialization via
   Theorem 3 (`prhsChannel_sub_exactChannel_norm_le_choose`), exact recovery of Campbell's qDrift
   bound at $M = 1$ where $\|q_1\|_1 = 1$ (`prhsChannel_one_sub_exactChannel_norm_le`), and both
   the contractive ($N\delta$) and general ($(1+\delta)^N - 1$) $N$-step bounds
   (`pow_sub_pow_norm_le_of_contraction`, `pow_sub_pow_norm_le`). All Appendix C optimization and
   asymptotic theorems operate on the explicit accuracy-constraint function `accRHS` from
   `eq:accEq` (`main.tex:685`) and are proved in full.

2. **Monotonicity and range of $M$ (`lem:monotone`, `main.tex:714-726`, `arXiv:2608.29756`)**: The
   unqualified statement that $N(M)$ is strictly decreasing for all $M > 0$ and all $\epsilon,
   \Lambda T > 0$ fails outside the physical regime: `counterexample_lem_monotone_small_N` exhibits
   $\Lambda T = 10^{-3}$, $\epsilon = 1/4$ (where $N(1) < 1$ and $N(1) < N(2)$), and
   `counterexample_lem_monotone_large_eps` exhibits $\Lambda T = 11/2$, $\epsilon = 2 \times 10^6$
   (where $N(1) > 1$ yet $N(1) < N(2)$). Adding the sharp conditions $0 < \epsilon < 2 e^2$
   (which strictly contains the physical diamond-distance range $\epsilon \in (0, 2]$) and
   $N(1) \ge 1$ restores Lemma 1 in full: `existsUnique_Mmax` establishes the unique solution
   $M_{\max} \ge 1$ of `eq:Mmaxeq` (`segmentsN_eq_one_iff_Mmaxeq`), and
   `feasibleM_eq_Icc_and_strictAntiOn` proves both $\{M \ge 1 \mid N(M) \ge 1\} = [1, M_{\max}]$
   and strict antitonicity of $N$ on $[1, M_{\max}]$, feeding directly into Proposition 1 and all
   Appendix C.4 and C.5 asymptotic limits.
