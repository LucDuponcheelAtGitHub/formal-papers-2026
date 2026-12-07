# Low Lying Zeros of Dedekind Zeta Functions (`arXiv:2610.16010v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Timothy S. Trudgian** and **Sebastian Zuniga-Alterman**, *"Low Lying Zeros of Dedekind Zeta Functions"*, `arXiv:2610.16010v2`.

## Formalization Notes

**Paper**: Timothy S. Trudgian, Sebastian Zuniga-Alterman, *"Low Lying Zeros of Dedekind Zeta Functions"*, `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v5.tex`).

## Source & Attribution

- **Title**: *Low Lying Zeros of Dedekind Zeta Functions*
- **Author(s)**: Timothy S. Trudgian, Sebastian Zuniga-Alterman
- **Copyright**: Copyright © 2026 Timothy S. Trudgian, Sebastian Zuniga-Alterman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16010 (`arXiv:2610.16010v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

- **Explicit GRH hypothesis on Section 1 remark only**: No conjectures are assumed in the paper's unconditional results; the Dedekind zeta generalized Riemann hypothesis predicate `NumberField.RiemannHypothesis` (from `PaperLib.NumberTheory.RiemannHypothesis.Dedekind`) appears solely as an explicit hypothesis in `Papers.arxiv_2610_16010.isLeast_firstCriticalLineZeroHeight_of_GRH`, corresponding to the Section 1 remark defining $\tau(K)$.
- **Numerical verifications**: Section 6 (Outputs) and Section 7 (Concluding remarks) originally carry out interval-arithmetic verifications in SageMath 10.9. Here, every required numerical inequality (for $W_\theta$, $v$, $\Delta_{\mathbb{R}}$, $\Delta_{\mathbb{C}}$, $S_{16}$, $S_{20}$, and 2D $\Omega_{\boldsymbol{\sigma}}$ on $[1/2, 1] \times [T, T_0]$) is proved inside Lean's kernel via self-contained fixed-point `ScaledInterval` evaluators (`decide +kernel`) paired with real-analysis soundness proofs.
- **Concluding remarks**: Section 7 contains commentary on the SageMath implementation and suggestions for future research rather than formal theorems.

## Module Map

All 17 modules under `Papers/arxiv_2610_16010/` are built by Lake (`globs = ["Papers.arxiv_2610_16010.+"]`), and all declarations reside in `namespace Papers.arxiv_2610_16010`.

| Module | Paper sections | Summary |
|---|---|---|
| `Papers/arxiv_2610_16010/WeightExpansions.lean` | §1.1, §3.4, §4, §5.1 | $O^*$-notation, comparison & symmetrised weights $\Phi_{\boldsymbol{\sigma}}, \Omega_{\boldsymbol{\sigma}}$, Lemmas 3.4–3.6, coefficients $J_4, J_6, J_8, J_6^*, J_8^*$, and tail negativity above $T_0$. |
| `Papers/arxiv_2610_16010/PrimeKernelCalculus.lean` | §5, §5.2 | Archimedean/pole terms $\Delta_{\mathbb{R}}, \Delta_{\mathbb{C}}, \Delta_O$, prime kernel $\Xi$, Stechkin expansion in $W_\theta$, Lemma 5.1 sign analysis of $W_\theta$ and $x_\theta$, truncation $S_{Kv}$, and Hurwitz-type series + tail lower bound for $\Delta_{\mathbb{C}}$. |
| `Papers/arxiv_2610_16010/DedekindZetaZeros.lean` | §1, §2, §2.1 | Nontrivial zeros and multiplicities of $\zeta_K$, $h(K)$, $\tau(K)$, $N_K(T) = O(T(\log T + 2))$, Euler product, and Lemma 2.1. |
| `Papers/arxiv_2610_16010/DedekindZetaIdentities.lean` | §2.1, §2.2 | Completed $\Lambda_K(s)$ and entire $\xi_K(s)$, functional equation, Lemma 2.2 (conjugate-grouped Hadamard product), Theorem 2.3 (Landau–Stark identity), and Theorem 2.4 (Landau–Stark–Stechkin identity and derivative). |
| `Papers/arxiv_2610_16010/ComparisonWeight.lean` | §3.1–§3.4, §4 | Discriminant scale $\delta_K$, Lemmas 3.1–3.3 (first, second, and third shifted identities), §3.4 elimination identities, and §4 combined comparison-weight identity. |
| `Papers/arxiv_2610_16010/OptimisationProblems.lean` | §1, §5 | Optimisation Problems A, B, C, and D, and the Section 1 implication diagram (`ProblemC → ProblemB → ProblemA`, `ProblemD → ProblemB → ProblemA`). |
| `Papers/arxiv_2610_16010/LowZeroArgument.lean` | §4, §4.1–§4.2, §5 | Symmetrised identity, low-zero and quantitative positive-proportion arguments, archimedean/prime decomposition, and `ProblemA` bridges to degree and zero-count bounds. |
| `Papers/arxiv_2610_16010/IntervalCertificates.lean` | §6, §7 | Computable `ScaledInterval` fixed-point evaluators and adaptive checkers for $\exp(-x)$, $\log(1+u)$, $\Delta_{\mathbb{C}}$, $\Delta_{\mathbb{R}}$, $W_\theta$, $S_N$ (including Taylor-based $S_N''$ enclosures), and 2D $\Omega_{\boldsymbol{\sigma}}$. |
| `Papers/arxiv_2610_16010/IntervalSoundnessBasic.lean` | §6, §7 | Real-analysis soundness proofs for primitive `ScaledInterval`, Horner polynomial, exponential, and logarithmic enclosures. |
| `Papers/arxiv_2610_16010/IntervalSoundnessDeltaPrime.lean` | §6, §7 | Soundness proofs for $\Delta_{\mathbb{C}}$, $\Delta_{\mathbb{R}}$, $W_\theta$, and adaptive second-order secant $S_N$ checkers. |
| `Papers/arxiv_2610_16010/IntervalSoundnessOmega.lean` | §6, §7 | Soundness proofs for the 2D adaptive $\Omega_{\boldsymbol{\sigma}}$ checker in $(\beta, \gamma^2)$. |
| `Papers/arxiv_2610_16010/HoffsteinOutputs.lean` | §6.1, §6.2 | Certified Problem D/A solutions and uniform zero-height / positive-proportion bounds for $T = 0.87$ and $T = 0.825$. |
| `Papers/arxiv_2610_16010/StechkinPrimeLow.lean` | §6.3 | Certified non-negativity of $S_{20}(t)$ on $[0.693, 1.8]$ for Stechkin's `v5` parameters. |
| `Papers/arxiv_2610_16010/StechkinPrimeHigh.lean` | §6.3 | Certified non-negativity of $S_{20}(t)$ on $[1.8, 3.198]$ for Stechkin's `v5` parameters. |
| `Papers/arxiv_2610_16010/StechkinOmegaLow.lean` | §6.3 | Certified 2D non-positivity of $\Omega_{\mathrm{sq}}(\beta, y)$ on $[1/2, 1] \times [0.3364, 0.65]$ for Stechkin's `v5` parameters. |
| `Papers/arxiv_2610_16010/StechkinOmegaHigh.lean` | §6.3 | Certified 2D non-positivity of $\Omega_{\mathrm{sq}}(\beta, y)$ on $[1/2, 1] \times [0.65, 225000000]$ for Stechkin's `v5` parameters. |
| `Papers/arxiv_2610_16010/StechkinOutputs.lean` | §1, §6.3, §6.4 | Certified Stechkin Problem D/A solution at $T = 0.58$, Theorem 1.1, Theorem 1.2, and cyclotomic non-vacuity witness. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2610_16010` (source: `Trudgian_Zuniga-Alterman_v5.tex`, `arXiv:2610.16010v2`):

- **§1 — Introduction, Definitions, Theorem 1.1 & Theorem 1.2**:
  - $h(K)$, $\tau(K)$: `firstZeroHeight`, `firstCriticalLineZeroHeight`, `isLeast_firstZeroHeight`, `isLeast_firstCriticalLineZeroHeight_of_GRH` (`DedekindZetaZeros.lean`).
  - Zero-counting function $N_K(T)$: `nonnegZeroCount` (`DedekindZetaZeros.lean`).
  - **Theorem 1.1** ($h(K) < 0.58$ for sufficiently large $n_K$): `theorem_main`, `theorem_main_strict`, and non-vacuity witness `exists_numberField_firstZeroHeight_lt` (`StechkinOutputs.lean`).
  - **Theorem 1.2** ($N_K(0.58) \ge c n_K$ for sufficiently large $n_K$): `theorem_main_quantitative`, `stechkin_bound` (`StechkinOutputs.lean`).
  - §1 implication diagram: `ProblemB.toProblemA`, `ProblemC.toProblemB`, `ProblemD.toProblemB`, `ProblemC.toProblemA`, `ProblemD.toProblemA` (`OptimisationProblems.lean`).
  - §1.1 $O^*$-notation: `IsOStar`, `IsOStarOn` (`WeightExpansions.lean`).
- **§2 — The Dedekind zeta function**:
  - Euler product: `dedekindZeta_eq_tprod_euler` (`DedekindZetaZeros.lean`).
  - **Lemma 2.1** (logarithmic derivative ratio and positivity): `neg_logDeriv_dedekindZeta_real_pos`, `deriv_logDeriv_dedekindZeta_real_pos` (`DedekindZetaZeros.lean`).
  - Zero counting bound $N_K(T) \ll T(\log T + 2)$: `zeroCount`, `nonnegZeroCount`, `zeroCount_isBigO` (`DedekindZetaZeros.lean`).
  - Completed zeta $\Lambda_K(s)$, functional equation, and Hadamard product $\xi_K(s)$: `paperLambda`, `paperLambda_eq_of_one_lt_re`, `paperLambda_one_sub`, `paperXi` (`DedekindZetaIdentities.lean`).
  - **Lemma 2.2** (conjugate-grouped Hadamard product and logarithmic derivatives): `paperXi_eq_grouped_tprod`, `logDeriv_paperXi_eq_grouped_tsum`, `deriv_logDeriv_paperXi_eq_grouped_tsum` (`DedekindZetaIdentities.lean`).
  - **Theorem 2.3** (Landau–Stark identity and its derivative): `landau_stark`, `landau_stark_deriv`, `landau_stark_real`, `landau_stark_deriv_real` (`DedekindZetaIdentities.lean`).
  - **Theorem 2.4** (Landau–Stark–Stechkin identity and its derivative): `landau_stark_stechkin`, `landau_stark_stechkin_deriv`, `landau_stark_stechkin_real`, `landau_stark_stechkin_deriv_real` (`DedekindZetaIdentities.lean`).
- **§3 — Low-lying zeros of $\zeta_K$: Hoffstein's argument via Stechkin's trick**:
  - **Lemma 3.1** (First identity): `deltaK`, `tildeF1`, `calF1`, `identity_one` (`ComparisonWeight.lean`).
  - **Lemma 3.2** (Second identity): `tildeF2`, `calF2`, `identity_two_unshifted`, `identity_two` (`ComparisonWeight.lean`).
  - **Lemma 3.3** (Third identity): `tildeF3`, `calF3`, `identity_three` (`ComparisonWeight.lean`).
  - §3.4 comparison weight and elimination identities: `phiWeight` (`WeightExpansions.lean`), `identity_idd_one`, `identity_idd_two` (`ComparisonWeight.lean`).
  - **Lemma 3.4** (Taylor estimates): `taylor_log_one_add`, `taylor_inv_one_add`, `taylor_inv_sq_one_add`, `taylor_inv_cube_one_add`, `taylor_one_sub_div_sq_one_add` (`WeightExpansions.lean`).
  - **Lemma 3.5** (First weight expansion): `expand_log_sub_linear` (`WeightExpansions.lean`).
  - **Lemma 3.6** (Second weight expansion): `expand_deriv_term` (`WeightExpansions.lean`).
- **§4 — A symmetrised weight**:
  - Symmetrised weight $\Omega_{\boldsymbol{\sigma}}$ and asymptotic expansion: `omegaWeight`, `phiWeight_expansion`, `phiWeight_O_inv_gamma_pow_four`, `omegaWeight_O_inv_gamma_pow_four` (`WeightExpansions.lean`).
  - Combined and symmetrised identities: `combinedF`, `identity_five` (`ComparisonWeight.lean`); `identity_phi_sym` (`LowZeroArgument.lean`).
  - §4.1–§4.2 low-zero and quantitative arguments: `high_zero_contrib_nonpos`, `firstZeroHeight_lt_of_low_zero_argument`, `nonnegZeroCount_ge_of_combinedF_ge`, `exists_pos_proportion_nonnegZeroCount` (`LowZeroArgument.lean`).
- **§5 — Optimisation problems**:
  - Archimedean, pole, and prime terms: `deltaR`, `deltaC`, `deltaO`, `primeTermXi`, `primeTermXiStar`, `thetaParam`, `wTheta` (`PrimeKernelCalculus.lean`); `primeContribP`, `combinedF_eq_arch_plus_prime`, `primeContribP_eq_tsum_primeTermXi` (`LowZeroArgument.lean`).
  - **Problems A–D** and reductions: `ProblemA`, `ProblemB`, `ProblemC`, `ProblemD` (`OptimisationProblems.lean`), plus `firstZeroHeight_lt_of_problemA`, `exists_degree_bound_of_problemA`, `exists_pos_proportion_of_problemA` (`LowZeroArgument.lean`).
  - §5.1 tail negativity of $\Omega_{\boldsymbol{\sigma}}$: `coeffJ4`, `coeffJ6`, `coeffJ8`, `coeffJ4Closed`, `coeffJ6Star`, `coeffJ8Star`, `convex_quad_le_max`, `omegaWeight_nonpos_of_tail` (`WeightExpansions.lean`).
  - §5.2 **Lemma 5.1** and prime truncation $S_{Kv}$: `primeTermXiStar_hasSum`, `wTheta_pos_of_one_third_le`, `existsUnique_pos_wTheta_eq_zero`, `xTheta`, `wTheta_neg_of_lt_xTheta`, `wTheta_pos_of_xTheta_lt`, `primeTruncIdx`, `partialPrimeSum`, `partialPrimeSum_le_primeTermXiStar`, `deltaC_hasSum`, `deltaC_tail_lower_bound` (`PrimeKernelCalculus.lean`).
- **§6 — Outputs**:
  - §6.1 Hoffstein's result ($T = 0.87$): `hoffsteinSigma`, `hoffstein_problemD`, `hoffstein_problemA`, `hoffstein_bound` (`HoffsteinOutputs.lean`).
  - §6.2 Direct improvement ($T = 0.825$): `hoffstein_problemD_improved`, `hoffstein_problemA_improved`, `hoffstein_improved_bound` (`HoffsteinOutputs.lean`).
  - §6.3 Stechkin's trick & Proof of Theorem 1.1 ($T = 0.58$, parameters $((1.00001, 1.00614, 1.00205), 0.00070, 0.99769, 0.58, 40000, 4)$): `stechkinSigma`, `stechkinH`, `stechkinEta`, `stechkin_problemD`, `stechkin_problemA`, `theorem_main`, `theorem_main_strict` (`StechkinOutputs.lean`).
  - §6.4 Proof of Theorem 1.2 ($N_K(0.58) \ge c n_K$ for sufficiently large $n_K$): `stechkin_bound`, `theorem_main_quantitative` (`StechkinOutputs.lean`).
