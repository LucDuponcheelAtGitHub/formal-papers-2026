# Approximating Matrix Functions by Block Krylov Methods with Randomized Vectors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and theorems in Josh Kane, Lucas Onisk, Lothar Reichel, and Giuseppe Rodriguez, *Approximating matrix functions by block Krylov methods with randomized vectors* (`arXiv:2608.13714`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records two minor discrepancies identified in the compiled LaTeX source (`paper_main.tex`, `arXiv:2608.13714`) together with formal counterexamples and adjusted formulations proved under standard Lean axioms in `Papers/arxiv_2608_13714/ErrataAndWitnesses.lean` and `Papers/arxiv_2608_13714/MatrixFunctionApprox.lean`.

### 1. Global Method Scaling Factor $\xi$ (Section 3, `paper_main.tex:648`)

- **Compiled statement**: Immediately after the proof of Theorem 1, `paper_main.tex:646–648` states:
  > "For the classical and loop-interchange methods, we let $\xi = \|\mathbf{b}\|_2$ and for the global methods we use $\xi = \|V_1\|_F$."
- **Note**: In Algorithms 3 and 4 (`paper_main.tex:427, 556`), the first block vector is normalized as $V_1 = \Omega_\ell / \|\Omega_\ell\|_F$ where $\Omega_\ell = [\mathbf{b}, \Omega_{\ell-1}]$. Consequently $\|V_1\|_F = 1$ identically whenever $\Omega_\ell \neq 0$ (`Papers.arxiv_2608_13714.frobNorm_globalFramework_normalize`). Setting $\xi = \|V_1\|_F = 1$ yields $\mathcal{V}_q p_0(\mathcal{H}_{q,q})\mathbf{e}_1 \xi = \mathbf{b} / \|\Omega_\ell\|_F$, which disagrees with $p_0(A)\mathbf{b} = \mathbf{b}$ in eq. `\eqref{proj_fab}` whenever $\mathbf{b} \neq 0$ and $\|\Omega_\ell\|_F \neq 1$.
- **Formal counterexamples**:
  - `Papers.arxiv_2608_13714.erratum_global_xi_fails_rba` and `Papers.arxiv_2608_13714.erratum_global_xi_fails_rbl` prove the failure of eq. `\eqref{proj_fab}` at $j = 0$ for arbitrary $n, \ell \ge 1, q \ge 1, A$, $\mathbf{b} \neq 0$, and $\|\Omega_\ell\|_F \neq 1$.
  - `Papers.arxiv_2608_13714.erratum_global_xi_counterexample` exhibits a concrete $6 \times 6$ symmetric non-breakdown instance (`n = 6`, `ℓ = 2`, `q = 2`, $\|\mathbf{b}\|_2 = 2$, $\|\Omega_2\|_F = \sqrt{5}$) satisfying all standing hypotheses of `RGBA` and `RGBL` where $\xi = \|V_1\|_F$ fails at $j = 0$.
- **Formalization**: Replace $\xi = \|V_1\|_F$ with $\xi = \|\Omega_\ell\|_F = \|[\mathbf{b}, \Omega_{\ell-1}]\|_F$ (the Frobenius norm of the unnormalized initial block). With this repair, the first column of $V_1 \xi$ equals $\mathbf{b}$ (`Papers.arxiv_2608_13714.globalFramework_prependVec_first_col`), and Theorem 1 holds for all polynomials of degree $< q$ in both `RGBA` and `RGBL` (`Papers.arxiv_2608_13714.rgba_poly_exact`, `Papers.arxiv_2608_13714.rgbl_poly_exact`).

### 2. Unnormalized First Column in Eq. `\eqref{startBlock}` (Section 2.1, `paper_main.tex:272`)

- **Compiled statement**: In Section 2.1, eq. `\eqref{startBlock}` (`paper_main.tex:271–273`) writes the alternative orthonormal initial block vector for `RCBA` as
  $$V_1 = [\mathbf{b},\,\, \widehat{Q}_{\ell-1}],$$
  where the columns of $\widehat{Q}_{\ell-1}$ are orthonormalized with respect to $\mathbf{b}/\|\mathbf{b}\|_2$, and subsequently relies on $V_1^T V_1 = I_\ell$ (unnumbered block-orthonormality display at `paper_main.tex:221–225`; see also `paper_main.tex:201, 284–286`).
- **Note**: Whenever $\|\mathbf{b}\|_2 \neq 1$, the first diagonal entry of $V_1^T V_1$ is $\|\mathbf{b}\|_2^2 \neq 1$, so $V_1$ does not have orthonormal columns (in contrast to Algorithm 1 at `paper_main.tex:256`, which computes $[V_1, \sim] = \mathrm{qr}(\Omega_\ell, \text{`econ'})$ and automatically normalizes the first column to $\mathbf{b}/\|\mathbf{b}\|_2$).
- **Formal counterexamples**:
  - `Papers.arxiv_2608_13714.erratum_startBlock_fails` proves $\neg([\mathbf{b}, \widehat{Q}_{\ell-1}]).\mathrm{IsUnitaryCols}$ for every $\mathbf{b}$ with $\|\mathbf{b}\|_2 \neq 1$.
  - `Papers.arxiv_2608_13714.erratum_startBlock_counterexample` instantiates this on $\mathbf{b} = (2,0,0,0,0,0)^T$ and $\widehat{Q}_1 = (0,1,0,0,0,0)^T$, verifying that $\widehat{Q}_1$ has orthonormal columns orthogonal to $\mathbf{b}/\|\mathbf{b}\|_2$ while $[\mathbf{b}, \widehat{Q}_1]$ is not column-orthonormal.
- **Formalization**: Normalize the first column to $V_1 = [\mathbf{b}/\|\mathbf{b}\|_2,\, \widehat{Q}_{\ell-1}]$ (`Papers.arxiv_2608_13714.erratum_startBlock_repair`), which satisfies both $V_1^T V_1 = I_\ell$ and $\|\mathbf{b}\|_2 (V_1)_{:,1} = \mathbf{b}$, matching the thin QR initialization of Algorithm 1 (`Papers.arxiv_2608_13714.classicalFramework_prependVec_first_col`).

## Source & Attribution

- **Title**: *Approximating matrix functions by block Krylov methods with randomized vectors*
- **Author(s)**: Josh Kane, Lucas Onisk, Lothar Reichel, Giuseppe Rodriguez
- **Copyright**: Copyright © 2026 Josh Kane, Lucas Onisk, Lothar Reichel, Giuseppe Rodriguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13714 (`arXiv:2608.13714v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2608_13714` and are re-exported by `Papers/arxiv_2608_13714.lean`.

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2608_13714/BlockProduct.lean` | Section 2.1–2.3, Table 1 | `vecNorm`, `colNorm`, `frobInner`, `frobNorm`, `prependVec`, `BlockFramework`, `classicalFramework`, `globalFramework`, `loopInterchangeFramework`, `classicalFramework_prependVec_first_col`, `globalFramework_prependVec_first_col`, `loopInterchangeFramework_prependVec_first_col` |
| `Papers/arxiv_2608_13714/BlockArnoldi.lean` | Sections 2.1–2.3, Algorithms 1, 3, 4 (Arnoldi branch) | `rbaMgsRes`, `rbaMgsCoeff`, `rbaV`, `rbaVMat`, `rbaHMat`, `rbaHRect`, `rbaV_orthonormal`, `rba_relation`, `rba_relation_append`, `rba_relation_rect`, `span_col_rbaVMat_eq_blockKrylovSubspace`, `rcba_isBlockArnoldiDecomp`, `rgba_fOrthonormal`, `rlba_colOrthonormal` |
| `Papers/arxiv_2608_13714/BlockLanczos.lean` | Sections 2.1–2.3, Algorithms 2, 4 (Lanczos branch) | `IsBlockTridiagonal`, `rblV`, `rblDiag`, `rblSubdiag`, `rblSuperdiag`, `rblVMat`, `rblTMat`, `rbl_step_eq`, `rbl_relation`, `rbl_relation_append`, `rblV_orthonormal`, `isSymm_rblTMat`, `rcbl_isBlockArnoldiDecomp`, `rgbl_fOrthonormal`, `rlbl_colOrthonormal` |
| `Papers/arxiv_2608_13714/MatrixFunctionApprox.lean` | Sections 2.3, 3 (Theorem 1), 4 (RDBI) | `rbl_eq_rba_V`, `rbl_eq_rba_vMat`, `rbl_eq_rba_tMat`, `isSymm_rbaHMat_of_isSymm`, `rbkVMat`, `rbkHMat`, `rbk_relation`, `theorem_1_monomial`, `theorem_1_poly`, `rba_poly_exact`, `rbl_poly_exact`, `rbk_poly_exact`, `rcba_poly_exact`, `rcbl_poly_exact`, `rgba_poly_exact`, `rgbl_poly_exact`, `rlba_poly_exact`, `rlbl_poly_exact`, `rdbi`, `rdbi_scale_invariant`, `rdbi_rbk_poly_eq_zero` |
| `Papers/arxiv_2608_13714/ErrataAndWitnesses.lean` | Source discrepancies & non-vacuity | `erratum_global_xi_fails_rba`, `erratum_global_xi_fails_rbl`, `erratum_global_xi_counterexample`, `erratum_startBlock_fails`, `erratum_startBlock_counterexample`, `erratum_startBlock_repair`, `nonvacuity_symmetric_all_methods`, `nonvacuity_nonsymmetric_all_methods` |

## Scope & Notes

- **Axioms**: Every theorem in this formalization depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source discrepancies**: Two minor discrepancies in `paper_main.tex` (the global scaling factor $\xi = \|V_1\|_F$ vs. $\xi = \|\Omega_\ell\|_F$ at `paper_main.tex:648`, and the unnormalized first column of $V_1 = [\mathbf{b}, \widehat{Q}_{\ell-1}]$ in eq. `\eqref{startBlock}` at `paper_main.tex:272`) are formalized with concrete counterexamples and adjusted formulations; see `## Formalization Notes`.
- **Non-theorem prose and numerical experiments**: Section 2.1 (`paper_main.tex:309–334`) cites randomized range-finder bounds of Halko–Martinsson–Tropp and Tropp–Webber strictly as heuristic guidance for selecting the block size $\ell$; these heuristic remarks are not used in the proofs of Sections 2–3. Section 4 (`paper_main.tex:654–970`, Figures 1–6 and Tables 2–3) reports empirical MATLAB 2025a experiments (timings, RDBI curves, and five-number summaries on regularization, square-root, inverse, and network benchmarks); the stopping criterion RDBI (`paper_main.tex:673–674`) and its mathematical properties (nonnegativity, scale invariance, and exact vanishing on polynomials of degree $< q$) are formalized in `MatrixFunctionApprox.lean`, while the empirical MATLAB plots and runtime tables are outside the scope of deductive proof.
