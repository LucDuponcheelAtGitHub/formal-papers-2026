# Sparse Copositive Polynomial Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Suhan Zhong, Jinling Zhou, Jiawang Nie, and Xindong Tang, *Sparse Copositive Polynomial Optimization* (`arXiv:2604.00180v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

- **Support set in Eq. (3.9) (`SpaCop_arXiv_1st.tex`, line 749)**: Following the flat-truncation condition (3.8), the display writes $u^{(i,j)} \in K$ for the clique support atoms of $y_{\Delta_i}^*|_{2t}$, whereas the preceding sentence (line 742) states that $y_{\Delta_i}^*|_{2t}$ admits a finitely atomic measure supported in $\mathbb{R}_+^{\Delta_i}$ and the proof of Theorem 3.4 uses only nonnegativity $u^{(i,j)} \in \mathbb{R}_+^{\Delta_i}$. In `Papers/arxiv_2604_00180/MultiPointExtraction.lean`, `IsAtomicSupportedOnNonnegOrthant` formalizes the sharp support condition on $\mathbb{R}_+^{\Delta_i}$, and `eq39_not_supported_in_K_witness` (from `remark35_counterexample`) formally certifies that Remark 3.5's order-2 flat moment sequence has atom $1 \in \mathbb{R}_+^{\Delta_0}$ outside $K = [0, 1/2]$.
- **Clique summand degree bound in Theorem 3.1(i), (iii) (`SpaCop_arXiv_1st.tex`, lines 550–589)**: Theorem 3.1(i) and (iii) quantify over $p_i \in \mathbb{R}[x_{\Delta_i}]_{2k}$ ($\deg(p_i) \le 2k$), taking $p_i = q_i - f_i$ in the proof. When clique summands cancel higher-degree terms so that $\deg(f_i) > 2k$ while $\deg(f) \le 2k_0 \le 2k$, no $p_i$ with $\deg(p_i) \le 2k$ can satisfy $f_i + p_i \in \mathrm{Qmod}_{\Delta_i}[x_{\Delta_i}]_{2k}$ (`thm31_boundedDegree_counterexample` in `Papers/arxiv_2604_00180/TightnessChar.lean`). Accordingly, `sos_tight_attained_iff_exists_decomp` and `isSOSTight_iff_forall_eps` state the sharp unconditional equivalence over $p_i \in \mathbb{R}[x_{\Delta_i}]$, while `sos_tight_attained_iff_exists_decomp_boundedDegree` and `isSOSTight_iff_forall_eps_boundedDegree` prove the exact bounded-degree equivalence $\deg(p_i) \le 2k$ under the non-cancellation condition $\forall i,\, \deg(f_i) \le 2k$.

## Source & Attribution

- **Title**: *Sparse Copositive Polynomial Optimization*
- **Author(s)**: Suhan Zhong, Jinling Zhou, Jiawang Nie, Xindong Tang
- **Copyright**: Copyright © 2026 Suhan Zhong, Jinling Zhou, Jiawang Nie, Xindong Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00180 (`arXiv:2604.00180v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and algebraic/counterexample witnesses in Sections 1–5 of `arXiv:2604.00180v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2604_00180`. Floating-point SDP solver runtimes and numerical approximations reported in MATLAB (`Yalmip`/`Mosek`/`fmincon`) tables in Section 5 (Examples 5.1, 5.3, 5.4, 5.5, 5.6, and 5.7) are empirical benchmarks rather than formal theorems, while the algebraic cop-SOS-convexity verification in Example 5.2 and the copositive tensor simplex reformulation in Section 5 are formally proved.

## Module Map

- [`Papers/arxiv_2604_00180/Problem.lean`](Papers/arxiv_2604_00180/Problem.lean):
  - Section 1 (Eqs. (1.1)–(1.4)): `IsCliqueCover`, `SparseCopositiveProblem`, `objective`, `IsFeasible`, `feasibleSet`, `IsStrictlyFeasible`, `optVal`, `optRealVal`, `IsMinimizer`, `conicPolySet`, `conic_reformulation`.
  - Section 2.2 ($\mathrm{Qmod}[x]_{spa, 2k}$, Eqs. (2.3)–(2.5)): `IsSparseQMod`, `isSparseQMod_of_totalDegree_le`, `SparseTms`, `subTms`, `subRiesz`, `truncTms`, `projVec`, `momentMat`, `localizingCoordMat`, `globalRiesz_nonneg_of_isSparseQMod`.
  - Section 3 (Eqs. (3.1)–(3.5)): `IsMomentFeasible`, `momentOptVal`, `IsMomentMinimizer`, `lagrangePoly`, `IsSOSFeasible`, `sosOptVal`, `IsSOSMaximizer`, `IsSOSTight`, `IsMomentTight`, `IsHierarchyTight`, `sosFeasible_le_evalTms`, `sosOptVal_le_momentOptVal`, `pointEvalSparseTms_isMomentFeasible`, `momentOptVal_le_optVal`.
- [`Papers/arxiv_2604_00180/TightnessChar.lean`](Papers/arxiv_2604_00180/TightnessChar.lean):
  - Section 3, Theorem 3.1 (Eqs. (3.6)–(3.7)): `sosOptVal_le_optVal`, `sos_tight_attained_iff_exists_decomp`, `sos_tight_attained_iff_exists_decomp_boundedDegree`, `optVal_attained_iff_exists_common_zero`, `isSOSTight_iff_forall_eps`, `isSOSTight_iff_forall_eps_boundedDegree`, `thm31_boundedDegree_counterexample`.
  - Section 3, Theorem 3.2: `isMomentTight_and_isMinimizer_of_rank_eq_one`, `isMomentTight_and_isMinimizer_of_rank_le_one`.
  - Section 3, Example 3.3: `example33Problem`, `example33_sos_feasible`, `example33_isMinimizer_and_tight`.
- [`Papers/arxiv_2604_00180/MultiPointExtraction.lean`](Papers/arxiv_2604_00180/MultiPointExtraction.lean):
  - Section 3 (Eqs. (3.8)–(3.9)): `IsAtomicSupportedOnNonnegOrthant`, `isAtomicSupportedOnNonnegOrthant_of_isFlatMomentMatrix`.
  - Section 3, Theorem 3.4: `isMomentTight_and_isMinimizer_of_atomicDecomp`.
  - Section 3, Remark 3.5 counterexample: `remark35Problem`, `remark35_counterexample`, `eq39_not_supported_in_K_witness`.
  - Section 3, Example 3.6: `example36Problem`, `example36_minimizers_and_tight`.
- [`Papers/arxiv_2604_00180/CopSOSConvexTightness.lean`](Papers/arxiv_2604_00180/CopSOSConvexTightness.lean):
  - Section 4, Theorem 4.1 (Eqs. (4.1)–(4.2)): `IsKKTPoint`, `exists_kkt_of_isMinimizer`, `exists_kkt_and_poly_decomp_of_convexOn_of_isMinimizer`.
  - Section 4, Definition 4.2 & Lemma 4.3 (Eqs. (4.3)–(4.6)): `IsCopSOSConcave`, `isCopSOSConvex_eval_projVec_le_subRiesz` (building on `Optimization.SumOfSquares.IsCopSOSConvex` in `PaperLib/Optimization/SumOfSquares/CopSOSConvex.lean`).
  - Section 4, Theorem 4.4: `isMomentTight_and_isMinimizer_of_copSOSConvex`, `sosOptVal_eq_momentOptVal_of_isStrictlyFeasible`, `isSOSTight_and_mem_sparseQMod_initOrder_of_copSOSConvex`.
  - Section 5, Example 5.2 & copositive tensors (Eqs. (5.2)–(5.4)): `example52Problem`, `example52_isCopSOSConvex`, `IsCopositiveForm`, `tensorPoly`, `IsCopositiveTensor`, `simplexProblem`, `isCopositiveForm_iff_simplexProblem_optVal_nonneg`.
