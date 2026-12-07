# Fast Evaluation of Truncated Neumann Series by Low-Product Radix Kernels (`arXiv:2602.11843v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Piyush Sao, *Fast Evaluation of Truncated Neumann Series by Low-Product Radix Kernels* (`arXiv:2602.11843v1`, submitted 2026-02-12).

All definitions, theorems, lemmas, corollaries, remarks, and numerical certificate checks are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2602_11843`, built on Mathlib's polynomial (`Polynomial`), matrix (`Matrix`), normed-ring, and real-logarithm libraries.

## Formalization Notes

Source: Piyush Sao, *Fast Evaluation of Truncated Neumann Series by Low-Product Radix Kernels*, `arXiv:2602.11843v1` (submitted 2026-02-12).

### 1. Display-Rounding Discrepancy in the Appendix B Radix-15 Circuit (`src/appendixradix15.tex:8-24`)

- **Compiled claim**: Appendix B (`src/appendixradix15.tex:8-24`) prints 28 rational coefficients rounded to 3 decimal places for the 4-product radix-15 circuit $(P_2, P_3, P_4, \widetilde{T}_{15})$ and states (lines 22–24) that these coefficients achieve $\max_{0 \le j \le 14} \lvert [\widetilde{T}_{15}]_j - 1 \rvert < 9 \times 10^{-7}$ with spillover $0.19 B^{15} + 0.46 B^{16} + O(B^{17})$ and leading error-map coefficient $c = 1 - [\widetilde{T}_{15}]_{15} \approx 0.81$.
- **Note**: When evaluated literally as exact 3-decimal rationals, the printed coefficients incur a degree-13 prefix error of $\lvert [\widetilde{T}_{15}]_{13} - 1 \rvert \approx 2.833 \times 10^{-3}$, exceeding the stated bound $9 \times 10^{-7}$ by more than three orders of magnitude. This arises from rounding the underlying higher-precision L-BFGS-B numerical solution to 3 decimal places for display.
- **Formal disproof** (proved under standard Lean axioms in `Papers/arxiv_2602_11843/Radix15Appendix.lean`):
  - `Papers.arxiv_2602_11843.radix15Printed_prefix_err_gt` proves
    $2.83 \times 10^{-3} < \lvert [\widetilde{T}_{15}^{\text{printed}}]_{13} - 1 \rvert$ and in particular
    $9 \times 10^{-7} < \lvert [\widetilde{T}_{15}^{\text{printed}}]_{13} - 1 \rvert$.
- **Formalization**: Refining the 28 parameters to 7 decimal places (`Papers.arxiv_2602_11843.radix15RefinedParams`) inside the $\pm 5 \times 10^{-4}$ rounding neighborhood of Appendix B preserves the exact 3-decimal display while restoring every numerical property reported in Section 4.2 and Appendix B:
  - `Papers.arxiv_2602_11843.radix15Refined_rounds_to_printed`: every one of the 28 refined parameters differs from its printed Appendix B value by strictly less than $5 \times 10^{-4}$.
  - `Papers.arxiv_2602_11843.radix15Refined_prefix_err_lt`: $\lvert [\widetilde{T}_{15}]_j - 1 \rvert < 9 \times 10^{-7}$ for all $0 \le j \le 14$.
  - `Papers.arxiv_2602_11843.radix15Refined_sum_sq_lt`: $\sum_{j=0}^{14} ([\widetilde{T}_{15}]_j - 1)^2 < 3 \times 10^{-12}$.
  - `Papers.arxiv_2602_11843.radix15Refined_spillover` and `Papers.arxiv_2602_11843.radix15Refined_error_lead`: $[\widetilde{T}_{15}]_{15} \in (0.185, 0.186)$, $[\widetilde{T}_{15}]_{16} \in (0.458, 0.459)$, $[\widetilde{T}_{15}]_j = 0$ for $j \ge 17$, and $c = 1 - [\widetilde{T}_{15}]_{15} \in (0.814, 0.815)$ with $\lvert c \rvert < 1$.

## Source & Attribution

- **Title**: *Fast Evaluation of Truncated Neumann Series by Low-Product Radix Kernels*
- **Author(s)**: Piyush Sao
- **Copyright**: Copyright © 2026 Piyush Sao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11843v1 (`arXiv:2602.11843v1`, submitted 2026-02-12); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Formalized results**: Every mathematical definition, theorem, lemma, corollary, remark, algebraic circuit construction, complexity lower bound, asymptotic rate comparison, and special-case reduction in Sections 2–5 and Appendices A.1–A.2 and B is formalized and verified under standard Lean axioms.
- **Appendix B display-rounding formalization note**: Appendix B (`src/appendixradix15.tex:8-24`) prints 3-decimal rounded parameters whose literal rational evaluation exceeds the claimed prefix error bound $9 \times 10^{-7}$ at degree 13. Both the disproof for the literal 3-decimal display and a 7-decimal rational refinement rounding to the exact same 3-decimal values and satisfying all stated bounds are formalized in `Papers/arxiv_2602_11843/Radix15Appendix.lean` and documented in `## Formalization Notes`.
- **Empirical benchmark sections**: Section 6 (`src/numerics.tex`) and Appendices A.3–A.4 (`src/appendixcoeffs.tex:32-143`) report Python/NumPy/OpenBLAS floating-point timing and residual experiments (Figures 1–2 and Tables 3–6), which are empirical benchmarks rather than mathematical theorems; the exact pure-power matrix-product counts in Table 2 (`src/numerics.tex:30-46`) are verified formally in `CostAndSpecialCases.lean`.

## Module Map

| File | Paper section(s) | Main contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2602_11843.lean` | Umbrella | Exports all submodules below. |
| `Papers/arxiv_2602_11843/Defs.lean` | Sec. 2, Sec. 5.1–5.3 | `neumannSeries` ($S_k, T_m$), `IsApproxRadixKernel` (Def. 5.1), `IsExactRadixKernel`, `errorMap` (Def. 5.2), `radixSumLift` (Def. 5.4), `polyIterComp`, `iterErrorMap`, `iterPoly`, `generalRadixIter`, `MulChain`, `PolyEvalCircuit`, `HasMulCost`, `minMulCost` ($\mu_m$), `asympCoeff`. |
| `Papers/arxiv_2602_11843/Background.lean` | Sec. 2, App. A.1 | Block concatenation ($S_{mn}(A) = S_n(A) T_m(A^n)$), binary/ternary splitting, telescoping ($T_m(B)(I - B) = I - B^m$), convergence of $S_k(a)$ for $\lVert a \rVert < 1$, continuous ($e$) and integer ($3$) optimality of naive splitting, degree-doubling lower bound $\mu_m \ge \lceil \log_2(m - 1) \rceil$, Gustafsson et al.'s quinary kernel ($\mu_5 = 2$, $4/\log_2 5 \in (1.72, 1.73)$). |
| `Papers/arxiv_2602_11843/Radix9.lean` | Sec. 3, App. A.2 | Theorem 3.1 (`radix9_kernel_eq`, `radix9_kernel_matrix_eq`), intermediate factor/convolution identities, explicit 3-product circuit (`radix9Circuit`) and exact optimality $\mu_9 = 3$ (`minMulCost_radix9`), Remark 3.2 (`radix9_denominators_dvd_800`, `radix9_decimal_identities`), asymptotic rate $5/\log_2 9 \in (1.577, 1.578)$ and 21% / 8% savings over binary and quinary splitting. |
| `Papers/arxiv_2602_11843/GeneralFramework.lean` | Sec. 5.1–5.3 | Lemma 5.3 (`errorMap_coeff_eq`, `errorMap_order`, `errorMap_of_isExactRadixKernel`), Lemma 5.5 (`errorMap_comp_errorMap`, `errorMap_radixSumLift`), Lemma 5.6 (`radixSumLift_isApproxRadixKernel`, `radixSumLift_coeff_eq_one`), Lemma 5.7 (`polyIterComp_order`, `polyIterComp_order_div`, `iterErrorMap_order`), Remark 5.8 (`leading_coeff_antitone`, `leading_coeff_tendsto_zero`), Lemma 5.9 (`generalRadixIter_spec`, `generalRadixIter_matrix_spec`). |
| `Papers/arxiv_2602_11843/Radix15.lean` | Sec. 4.1, Rem. 4.1 | 28-parameter, 4-product radix-15 ansatz (`Radix15Params`, Eqs. (3)–(4)), degree bound $\le 16$, exact coefficient extraction (`Radix15Params.evalPoly_coeff`), and Remark 4.1 non-uniqueness (`radix15Params_scale_evalPoly`, `exists_distinct_approxRadixKernel_with_lead`). |
| `Papers/arxiv_2602_11843/Radix15Appendix.lean` | Sec. 4.2, App. B | Literal 3-decimal Appendix B circuit (`radix15PrintedParams`), formal disproof of the $< 9 \times 10^{-7}$ claim for the rounded display (`radix15Printed_prefix_err_gt`), and 7-decimal rational refinement (`radix15RefinedParams`) verifying 3-decimal agreement, prefix error $< 9 \times 10^{-7}$, squared residual $< 3 \times 10^{-12}$, spillover $0.1852 B^{15} + 0.4584 B^{16}$, and $c \in (0.814, 0.815) < 1$. |
| `Papers/arxiv_2602_11843/CostAndSpecialCases.lean` | Sec. 5.4–5.5, Tables 1–2 | Eq. (7) (`generalCost_eq`, `generalCost_pow`), Corollary 5.10 (`cor_radix15_coeff`, $6/\log_2 15 \in (1.535, 1.536)$), Table 1 strict ranking (`asympCoeff_strict_chain`), $k = 9^{10}$ GEMM savings (`radix9_vs_binary_pow10`), Table 2 pure-power counts (`table2_pure_power_counts`), Section 5.5 special cases (Hensel lifting $m = 2$ and exact radix-$m$ telescoping), and joint non-vacuity witnesses on non-diagonal $2 \times 2$ real matrices. |
