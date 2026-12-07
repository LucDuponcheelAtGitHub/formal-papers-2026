# FINOM: Fast Sinkhorn on Non-uniform Meshes (`arXiv:2605.26659`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Qihao Cheng, Qichen Liao, Hao Wu, and Shuai Yang, *FINOM: Fast Sinkhorn on Non-uniform Meshes*.

## Formalization Notes

Formalized source: `FINOM.tex` (`arXiv:2605.26659v1`).

### 1. Addition Operation Count at Endpoint Dividing Indices

- **Source location**: `FINOM.tex`, Section 2.3 (*Fast matrix-vector multiplication*), lines 423–437, Equation (2.14) (`eq:number of additions`), `arXiv:2605.26659`.
- **Note**: Under the step-by-step recurrence cost model stated at lines 417–419 of `FINOM.tex`, step $i+1$ of the forward recurrence (2.11) (`eq:p by dynamic programming`) performs $\zeta(i+1) - \zeta(i)$ additions for every $i = 1, \dots, N - 1$. Lines 423–427 then express the initial dot-product addition counts as $\zeta(1) - 1$ for $p_1 = \boldsymbol{\eta}_1 \cdot \boldsymbol{\psi}_1$ and $N - \zeta(N) - 1$ for $q_N = \boldsymbol{\eta}'_N \cdot \boldsymbol{\psi}'_N$, yielding
  $$\zeta(N) - 1 \text{ additions for } \boldsymbol{p}, \qquad N - \zeta(1) - 1 \text{ additions for } \boldsymbol{q},$$
  and consequently the strict total bound in Equation (2.14):
  $$(\zeta(N) - 1) + (N - \zeta(1) - 1) + N = 2N + \zeta(N) - \zeta(1) - 2 < 3N.$$
  However, under the paper's standing assumptions ($x_1 < \dots < x_N$ and $y_1 < \dots < y_N$ with $N \ge 1$), the endpoint values $\zeta(1) = 0$ (occurring whenever $x_1 < y_1$) and $\zeta(N) = N$ (occurring whenever $x_N \ge y_N$) are permitted—and in fact occur in Example 2.1 of the paper itself. When $\zeta(1) = 0$ (respectively $\zeta(N) = N$), the block-edge vector $\boldsymbol{\eta}_1$ (respectively $\boldsymbol{\eta}'_N$) has length $0$, so computing the empty dot product costs $0$ additions rather than $-1$. Thus the exact addition counts under the stated recurrence model are
  $$\mathrm{adds}(\boldsymbol{p}) = \zeta(N) - \mathbf{1}_{\zeta(1) > 0}, \qquad \mathrm{adds}(\boldsymbol{q}) = (N - \zeta(1)) - \mathbf{1}_{\zeta(N) < N},$$
  giving total additions $2N + \zeta(N) - \zeta(1) - \mathbf{1}_{\zeta(1) > 0} - \mathbf{1}_{\zeta(N) < N} \le 3N$. When $\zeta(1) = 0$ and $\zeta(N) = N$, the exact count is $3N$, which exceeds $2N + \zeta(N) - \zeta(1) - 2$ by $2$ and attains equality with $3N$ rather than strict inequality. (By contrast, the multiplication count $3N + \zeta(N) - \zeta(1) - 2 < 4N$ in Equation (2.13) holds universally for $N \ge 1$ because an empty base dot product uses $0$ multiplications, matching $\zeta(1) = 0$ and $N - \zeta(N) = 0$.)
- **Formal counterexample**: [`ex_addCount_boundary`](Papers/arxiv_2605_26659/FastMatVec1D.lean) instantiates the ascending meshes `exX = (1, 3, 7, 9, 12)` and `exY = (2, 5, 6, 9, 10)` from Example 2.1 of `FINOM.tex` ($N = 5$, $\zeta(1) = 0$, $\zeta(5) = 5$) and proves
  - `lowerAddCount exX exY = 5`,
  - `upperAddCount exX exY = 5`,
  - `totalAddCount1D exX exY = 15 = 3 * 5`, and
  - `¬ totalAddCount1D exX exY < 3 * 5`.
- **Repaired formal statements** (in [FastMatVec1D.lean](Papers/arxiv_2605_26659/FastMatVec1D.lean)):
  - [`lowerAddCount_eq`](Papers/arxiv_2605_26659/FastMatVec1D.lean) and [`upperAddCount_eq`](Papers/arxiv_2605_26659/FastMatVec1D.lean): exact closed-form formulas across both interior and endpoint regimes.
  - [`totalAddCount1D_eq_of_interior`](Papers/arxiv_2605_26659/FastMatVec1D.lean) and [`totalAddCount1D_sq_lt_of_interior`](Papers/arxiv_2605_26659/FastMatVec1D.lean): prove the exact paper formula $2N + \zeta(N) - \zeta(1) - 2$ and strict bound `< 3 * N` under the interior hypotheses `0 < dividingIndex x y 0` and `dividingIndex x y ⟨N - 1, _⟩ < N`.
  - [`totalAddCount1D_le`](Papers/arxiv_2605_26659/FastMatVec1D.lean) and [`totalAddCount1D_sq_le`](Papers/arxiv_2605_26659/FastMatVec1D.lean): prove the sharp unconditional bounds `≤ N + 2 * M` (rectangular) and `≤ 3 * N` (square) for all ascending meshes.

## Source & Attribution

- **Title**: *FINOM: Fast Sinkhorn on Non-uniform Meshes*
- **Author(s)**: Qihao Cheng, Qichen Liao, Hao Wu, Shuai Yang
- **Copyright**: Copyright © 2026 Qihao Cheng, Qichen Liao, Hao Wu, Shuai Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26659v1 (`arXiv:2605.26659v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal theorems and definitions are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Covered sections**: Sections 1, 2 (2.1–2.3 and Remark 2.1), 3 (3.1–3.2, Remarks 3.1–3.2), and Appendix A of `FINOM.tex`, generalized to rectangular meshes (`Fin N` and `Fin M` in 1D; `Fin M₁ × Fin N₁` and `Fin M₂ × Fin N₂` in 2D; dependent finite coordinate dimensions `Fin (n₁ α)` and `Fin (n₂ α)` for arbitrary `d : ℕ`).
- **Empirical section**: Section 4 (*Numerical Experiments*) reports C++ timing measurements and Frobenius-norm differences on Chebyshev and random meshes rather than mathematical theorems; in place of C++ timings, the Lean modules include verified non-uniform mesh benchmarks in 1D (`5 × 5`), 2D (`5 × 5`), and 3D (`2 × 3 × 5`).
- **Source discrepancies**: One endpoint boundary slip in Section 2.3 (Equation (2.14)) is documented in `## Formalization Notes`, together with a formal counterexample and sharp amended bounds.

## Source-to-Module Mapping

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2.1–2.2 (`kernel1D`, Def. 2.1, Eqs. (2.3)–(2.9), Thms. 2.1–2.2, Ex. 2.1) | [DividingIndex.lean](Papers/arxiv_2605_26659/DividingIndex.lean) | `dividingIndex`, `dividingIndex_between_spec`, `kernel1D_eq_lowerKernel_add_upperKernel`, `lowerKernel_div_eq`, `upperKernel_div_eq`, `lowerKernel_eq_prod_lowerRatio_mul_lowerBlockEdge`, `upperKernel_eq_prod_upperRatio_mul_upperBlockEdge`, `sum_lowerHi_sub_lowerLo`, `sum_upperHi_sub_upperLo`, `ex_dividingIndex`, `ex_lowerRatio`, `ex_upperRatio`, `ex_lowerBlockEdge_list`, `ex_upperBlockEdge_list` |
| Section 2.3 & Remark 2.1 (Eqs. (2.10)–(2.14)) | [FastMatVec1D.lean](Papers/arxiv_2605_26659/FastMatVec1D.lean) | `fastLowerMulVec_eq_mulVec`, `fastUpperMulVec_eq_mulVec`, `fastMulVec1D_eq_mulVec`, `fastMulVec1D_transpose_eq_mulVec`, `totalMulCount1D_eq`, `totalMulCount1D_sq_lt`, `lowerAddCount_eq`, `upperAddCount_eq`, `totalAddCount1D_sq_lt_of_interior`, `totalAddCount1D_sq_le`, `ex_addCount_boundary`, `stabFastMulVec1D_eq_mulVec`, `logAbsorb_invariant` |
| Section 1, 2.1, Algorithm 1 & Remark 2.1 (Eqs. (1.1), (2.1)–(2.2)) | [Algorithm1D.lean](Papers/arxiv_2605_26659/Algorithm1D.lean) | `exists_isMinOn_primalW1Obj1D`, `existsUnique_entropicObj1D_min`, `finomStep1D_eq_sinkhornStep`, `finomLoop1D_eq_sinkhornLoop`, `finomAlg1D_eq_sinkhornAlg1D`, `finomPlan1D_tendsto`, `finomMarginalErr1D_le`, `finomLoop1D_terminates_within_tol`, `exp_logSinkhornStep_eq_finomStep1D`, `ex_finom_witness` |
| Section 3, Remarks 3.1–3.2 & Appendix A (Eqs. (3.1)–(3.5), Alg. 2) | [HighDim.lean](Papers/arxiv_2605_26659/HighDim.lean) | `kernel2D_block_entry`, `kernel2DBlock_eq_smul`, `kernel2D_eq_kronecker`, `fastMulVec2D_eq_mulVec`, `fastMulVec2DTranspose_eq_mulVec`, `mulCount2D_sq_lt`, `addCount2D_sq_le`, `iterMulDivCount2D_sq_lt`, `finom2D_eq_sinkhorn2D`, `finom2D_marginal_postcondition`, `finomStep2D_iterate_plan_tendsto`, `exists_stabilizedKernel2D_not_kronecker`, `stabFastMulVec2D_eq_mulVec`, `logAbsorb2D_invariant`, `kernelND_apply_eq_prod`, `fastMulVecND_eq_mulVec`, `mulCountND_sq_lt`, `addCountND_sq_le`, `ex2D_matvec_and_counts`, `ex2D_finom_converges`, `ex3D_tensor_witness` |
| Paper umbrella export | [../arxiv-2605.26659.lean](Papers/arxiv_2605_26659/) | Public re-export of all four modules |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2605_26659'
lake exe module-system 'Papers.arxiv_2605_26659'
```
