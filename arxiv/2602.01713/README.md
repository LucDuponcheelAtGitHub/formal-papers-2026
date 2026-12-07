# Dual Channel Multi-Product Formulas (`arXiv:2602.01713`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Dual channel multi-product formulas* by Seung Park, Sangjin Lee, and Kyunghyun Baek (`arXiv:2602.01713`), verified unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dual channel multi-product formulas*
- **Author(s)**: Seung Park, Sangjin Lee, Kyunghyun Baek
- **Copyright**: Copyright © 2026 Seung Park, Sangjin Lee, Kyunghyun Baek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01713v1 (`arXiv:2602.01713v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The source paper introduces the **dual channel multi-product formula (DCMPF)** protocol for Hamiltonian simulation and quantum expectation-value estimation. Given an $\alpha$-th order unitary product formula $T(t) = U(t) + O(t^{\alpha+1})$ (such as the first-order Lie–Trotter formula $T_1$), its dual channel is $\bar{T}(t) = T(-t)^\dagger$. Averaging the $n$-folded channels $\frac{1}{2}(T^n(t/n) + \bar{T}^n(t/n))$ cancels every odd power of $1/n$ in the Trotter error expansion. Consequently, for any odd order $\alpha$, a $K$-term DCMPF attains $O(t^{\alpha + 2K})$ accuracy—matching a $K$-term conventional multi-product formula (MPF) built from a symmetric $(\alpha + 1)$-th order product formula—with the exact same generalized Vandermonde matrix and $\ell_1$ condition number $\|c\|_1$, while roughly halving quantum circuit depth and preserving estimator variance under an equal total shot budget.

The formalization works over an arbitrary unital $C^*$-algebra `A` (`[CStarAlgebra A]`) for operator-level and Heisenberg-picture results, specializes to bounded linear operators `E →L[ℂ] E` on an arbitrary complex Hilbert space `E` for expectation-value bounds, and uses `Mathlib`'s probability-theoretic variance/covariance API for the shot-cost analysis. Upstream libraries reused include `Mathlib` (`CStarAlgebra`, `NormedSpace.exp`, `NormedSpace.log`, `Matrix.toEuclideanCLM`, `ProbabilityTheory.variance`), `TauCeti` (`TauCeti.taylorSeries`, `NormedSpace.eventually_exp_log`, `NormedSpace.eventually_log_exp`), and `CslibFrontier` (`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`).

## Module Map & Main Results

All declarations live in `namespace Papers.arxiv_2602_01713` and are exported through `Papers/arxiv_2602_01713.lean`.

| Paper section / equation | Lean module | Main declarations |
|---|---|---|
| Sec. 2 (`eq:trot_1st`, $T_2$, $T_{2k}$, $T^n(t/n)$, `eq:mpf_basic`, `eq:mpf_extra`) | `Defs.lean` | `timeEvolution`, `dualChannel`, `IsSymmetricPF`, `foldedPF`, `IsProductFormula`, `firstOrderPF`, `secondOrderPF`, `suzukiCoeff`, `suzukiStep`, `suzukiPF`, `mpfOperator`, `dcmpfOperator`, `conditionNumber`, `expectationVal`, `mpfExpectation`, `dcmpfExpectation` |
| Sec. 2 (Trotter & Suzuki order theorems, folding error) | `ProductFormulas.lean` | `isProductFormula_succ_of_isSymmetric`, `firstOrderPF_isProductFormula`, `secondOrderPF_isProductFormula`, `suzukiStep_isProductFormula`, `suzukiPF_isProductFormula`, `foldedPF_error_bound`, `foldedPF_isProductFormula` |
| Sec. 3 & App. A.1 (`eq:vander`, `eq:evenvander`, `eq:vander_dual`, condition number) | `Vandermonde.lean` | `genVandermonde`, `regularExps`, `symmetricExps`, `dualExps`, `SatisfiesRegularVandermonde`, `SatisfiesSymmetricVandermonde`, `SatisfiesDualVandermonde`, `dualExps_eq_symmetricExps_succ`, `det_genVandermonde_{regular,symmetric,dual}_ne_zero`, `existsUnique_{regular,symmetric,dual}Vandermonde`, `conditionNumber_dual_eq_symmetric` |
| App. A.1 & App. B.1 (generator log, $E_q^{(0)}$, `eq:c_func`, `eq:e_q_to_e_nq`, dual folding) | `LogExpansion.lean` | `pfCoeff`, `isBigO_pow_iff_pfCoeff_eq_zero`, `generatorLog`, `logCoeff`, `errorOp0`, `eventually_exp_generatorLog`, `errorOp0_isSelfAdjoint`, `logCoeff_even_eq_zero_of_isSymmetric`, `errorCoeffD`, `cFunc`, `errorCoeffD_eq_sum_cFunc`, `cFunc_zero_one`, `cFunc_one_one`, `cFunc_one_one_commutator`, `cFunc_zero_two`, `foldedPF_pfCoeff_eq`, `foldedPF_dualChannel_pfCoeff_eq`, `avg_foldedPF_pfCoeff_eq` |
| Sec. 2–3 & App. A.2, B.2 (`eq:mpf_basic`, `eq:mitigation-power`, `eq:mpf_extra`, `eq:mpf_dual_basic`, `eq:mpf_dual_extra`, variance & shot-cost ratio) | `MPF.lean` | `conventional_mpf_{regular,symmetric}`, `dcmpf_operator_{odd,even}`, `conventional_mpf_heisenberg_{regular,symmetric}`, `dcmpf_heisenberg_{odd,even}`, `conventional_mpf_expectation_{regular,symmetric}`, `dcmpf_expectation_{odd,even}`, `dcmpf_variance_eq`, `dcmpf_variance_eq_mpf_of_equal_shots`, `dcmpf_shot_cost_ratio` |
| Sec. 4.1–4.2 (1D TFIM, XXZ chain, magnetization observables, Néel state, concrete witnesses) | `SpinModels.lean` | `pauliXOp`, `pauliYOp`, `pauliZOp`, `sitePauli{X,Y,Z}`, `tfimHamiltonian`, `tfimMagnetization`, `centeredFoldings`, `tfim_dcmpf_expectation_order`, `xxzHamiltonian`, `xxzEvenMagnetization`, `neelState`, `norm_neelState`, `witness_dcmpf_firstOrder_K2`, `witness_conventional_mpf_{regular,symmetric}_K2` |
| Formalization notes (compiling counterexamples) | `FormalizationNotes.lean` | `asymSecondOrderPF`, `asymSecondOrderPF_isProductFormula`, `counterexample_dcmpf_even_order_not_alpha_plus_2K`, `counterexample_literal_vander_dual_singular`, `counterexample_literal_vander_dual_fails_order`, `counterexample_literal_vander_regular_singular`, `counterexample_eq_temp_extra_factor` |

### Scope of Section 4 (Numerical Demonstrations)

Section 4 of `arXiv:2602.01713` (`main.tex` lines 163–210) consists of two numerical experiments—curve-fitted scaling exponents on an $N = 8$ transverse-field Ising chain (`fitting.pdf`) and depolarizing-noise CNOT simulations on an $N = 8$ XXZ spin chain (`plt_01_merge.png`)—whose figure files are not included in the staged source tarball. The formalization defines the exact $N$-qubit TFIM and XXZ Hamiltonians, observables, Néel initial state, and centered odd-$K$ folding schedules in `SpinModels.lean`, and proves the theoretical $O(t^{1+2K})$ expectation-value scaling for the TFIM in `tfim_dcmpf_expectation_order`. The empirical regression exponents and noisy gate-simulation plots themselves are experimental demonstrations rather than mathematical theorems and are not formalized.

## Formalization Notes

During formalization of `arXiv:2602.01713` (`main.tex`), four typographical or hypothesis-scope points in the source manuscript were clarified and verified with explicit counterexamples in `FormalizationNotes.lean`:

1. **Odd-order hypothesis $\alpha \in \mathbb{Z}_{\text{odd}}$ in Section 3 (`main.tex`, lines 121–140 vs. Appendix B, lines 343 and 355)**:
   Appendix B explicitly restricts the DCMPF error bound $O(t^{\alpha + 2K})$ to odd orders $\alpha \in \mathbb{Z}_{\text{odd}}$, whereas Section 3 states Eqs. `eq:mpf_dual_basic` and `eq:mpf_dual_extra` without writing the parity condition. When $\alpha$ is even, averaging $T^n(t/n)$ and $\bar{T}^n(t/n)$ eliminates odd powers $n^{-(2m+1)}$, leaving the leading even power $n^{-\alpha}$ (so the $K = 1$ combination only achieves $O(t^{\alpha + 1}) = O(t^{\alpha + 2K - 1})$, not $O(t^{\alpha + 2K})$).
   - *Counterexample*: `Papers.arxiv_2602_01713.counterexample_dcmpf_even_order_not_alpha_plus_2K` constructs the explicit 4-exponential non-symmetric 2nd-order product formula `asymSecondOrderPF` for $H = \sigma_x + \sigma_z$ (`IsProductFormula (pauliXOp + pauliZOp) 2 asymSecondOrderPF`) and proves that for $K = 1, c = (1), n = (1)$ its DCMPF error has nonzero $t^3$ Taylor coefficient $(i/12)\sigma_z$, so it is not $O(t^4)$.
   - *Formalized theorems*: `dcmpf_operator_odd`, `dcmpf_heisenberg_odd`, and `dcmpf_expectation_odd` establish $O(t^{\alpha + 2K})$ for all odd $\alpha$; the companion theorems `dcmpf_operator_even`, `dcmpf_heisenberg_even`, and `dcmpf_expectation_even` establish the sharp $O(t^{\alpha + 2K - 1})$ bound for even $\alpha \ge 2$ under `SatisfiesSymmetricVandermonde α c n`.

2. **Final-row exponent in the DCMPF Vandermonde matrix (`eq:vander_dual`, `main.tex` line 134)**:
   The displayed last row of `eq:vander_dual` writes exponent $-2K + \alpha - 1$ instead of $-(\alpha + 2K - 3) = -2K - \alpha + 3$ (the $(K-1)$-th term of the arithmetic progression $\alpha + 1, \alpha + 3, \dots, \alpha + 2K - 3$ derived in Appendix B.1, line 346).
   - *Counterexamples*: `Papers.arxiv_2602_01713.counterexample_literal_vander_dual_singular` shows that at $\alpha = 3, K = 3$ the literal exponent vector is $(0, 4, 4)$, making the matrix singular ($\det = 0$) for every choice of folding numbers $n$. `Papers.arxiv_2602_01713.counterexample_literal_vander_dual_fails_order` shows that at $\alpha = 1, K = 3, n = (1, 2, 3)$ the literal exponents $(0, 2, 6)$ yield the solution $c = (13/1176, -128/147, 729/392)$ for which the first-order Pauli DCMPF has a nonzero $t^5$ error and fails to be $O(t^7)$.
   - *Formalized system*: `dualExps` and `SatisfiesDualVandermonde` use the corrected exponents $0, \alpha + 1, \alpha + 3, \dots, \alpha + 2K - 3$, matching the text's statement (lines 136 and 148) that the DCMPF Vandermonde matrix for order $\alpha$ equals the symmetric-MPF Vandermonde matrix for order $\alpha + 1$ (`genVandermonde_dual_eq_symmetric_succ`).

3. **Final-row exponent in the regular MPF Vandermonde matrix (`eq:vander`, `main.tex` line 287)**:
   The displayed last row of `eq:vander` writes exponent $-(K - 1)$ instead of $-(\alpha + K - 2)$ (the two agree only when $\alpha = 1$).
   - *Counterexample*: `Papers.arxiv_2602_01713.counterexample_literal_vander_regular_singular` shows that at $\alpha = 2, K = 3$ the literal exponent vector is $(0, 2, 2)$, giving determinant $0$ for every $n$.
   - *Formalized system*: `regularExps` and `SatisfiesRegularVandermonde` use the corrected exponents $0, \alpha, \alpha + 1, \dots, \alpha + K - 2$, yielding `det_genVandermonde_regular_ne_zero` and `conventional_mpf_regular`.

4. **Extra $\exp[itH]$ factor in Appendix A.1 (`eq:temp`, `main.tex` line 257)**:
   Equation `eq:temp` writes $\sum_{q=\alpha+1}^{\infty} t^q E_q = \exp[itH]\exp[-itH + i\sum_{q=\alpha+1}^\infty t^q E_q^{(0)}] - 1$ rather than $T(t) - U(t) = \exp[-itH + i\sum_{q=\alpha+1}^\infty t^q E_q^{(0)}] - \exp[-itH]$. The subsequent operator formulas on line 265 (such as $C^{(q)}_{1,1} = -\frac{1}{2}[H, E_{q-1}^{(0)}] + H E_{q-1}^{(0)}$) correspond to the difference without the extra left $\exp[itH]$ factor.
   - *Counterexample*: `Papers.arxiv_2602_01713.counterexample_eq_temp_extra_factor` verifies for $H = 1, E_2^{(0)} = 1 \in \mathbb{C}$ that $\exp(it)\exp(-it + it^2) - 1$ has $t^3$ Taylor coefficient $0$, whereas $\exp(-it + it^2) - \exp(-it)$ has $t^3$ Taylor coefficient $1 = C^{(3)}_{1,1}$.
   - *Note on minor display typo*: Appendix B.1 (`main.tex` line 341) also omits the factor $\frac{1}{2}$ on the left-hand side of $T^{n_i}(t/n_i) + \bar{T}^{n_i}(t/n_i) = U(t) + \dots$; Eq. `eq:mpf_dual_basic` (line 128) includes the factor $\frac{1}{2}$, which is used throughout `dcmpfOperator` and `avg_foldedPF_pfCoeff_eq`.
