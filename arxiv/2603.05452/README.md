# Local strategies are pretty good at computing Boolean properties of quantum sequences (`arXiv:2603.05452`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Local strategies are pretty good at computing Boolean properties of quantum sequences* (`arXiv:2603.05452`). Every compiled definition, lemma, theorem, and Appendix C analytical formula and asymptotic limit in `main.tex` is formalized in `namespace Papers.arxiv_2603_05452` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Local strategies are pretty good at computing Boolean properties of quantum sequences*
- **Author(s)**: Tathagata Gupta, Ankith Mohan, Shayeef Murshid, Vincent Russo, Jamie Sikora, Alice Zheng
- **Copyright**: Copyright © 2026 Tathagata Gupta, Ankith Mohan, Shayeef Murshid, Vincent Russo, Jamie Sikora, Alice Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05452 (`arXiv:2603.05452v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2603_05452.lean`: top-level umbrella exporting all submodules.
- `Papers/arxiv_2603_05452/QuantumEnsemble.lean`: finite quantum state ensembles, POVM success probabilities, pretty good measurements (PGMs), Helstrom's two-state bound, and the Barnum–Knill inequality.
- `Papers/arxiv_2603_05452/HYKL.lean`: the Holevo–Yuen–Kennedy–Lax optimality characterization for POVMs.
- `Papers/arxiv_2603_05452/PGMOptimality.lean`: the Iten–Renes–Sutter generalized Gram matrix commutation characterization for PGM optimality.
- `Papers/arxiv_2603_05452/Hypercube.lean`: hypercube graph Cartesian product decomposition, minimum cross-distance lemma, repaired hypercube flip characterization, and the uniqueness counterexample on `Q₂`.
- `Papers/arxiv_2603_05452/BooleanEnsemble.lean`: qubit encodings, product quantum sequences, the Boolean ensemble, greedy local POVM, PGM-equals-greedy theorem, Barnum–Knill greedy lower bound, and sufficiency of affine Boolean functions.
- `Papers/arxiv_2603_05452/Necessity.lean`: block Gram matrix decomposition, commutation relation `Γ₀ Γ' = Γ' Γ₁`, constant/balanced dichotomy, distance-pair counting equality, recursive XOR decomposition, Gram descent, and necessity of affine structure.
- `Papers/arxiv_2603_05452/Examples.lean`: Appendix C exact formulas for `AND` and `MAJ`, asymptotic behavior of `AND`, and intended-domain non-vacuity witnesses.
- `Papers/arxiv_2603_05452/MajAsymptotic.lean`: Appendix C.2 asymptotic limit for the greedy majority strategy via random-walk decomposition, Chebyshev binomial concentration, Lindeberg's CLT, Polya uniform convergence, and Sheppard's Gaussian angle law.

## Results Inventory

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2603_05452` | Notes |
| :--- | :--- | :--- |
| Definition (`main.tex:259-261`) | `IsQubitEncoding`, `booleanEnsemble`, `globalSuccessProb`, `greedySuccessProb` | Canonical `Cslib.BooleanFunction`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.POVM` |
| Theorem `thm:PGM` (`main.tex:267-272`) | `globalSuccessProb_sq_le_greedySuccessProb`, `greedySuccessProb_le_globalSuccessProb` | `P_global² ≤ P_greedy ≤ P_global` for all `f`, `n`, `s ∈ (0, 1)` |
| Theorem `thm:sufficient` (`main.tex:281-292`) | `evalAffine`, `IsAffine`, `affine_successProb_eq`, `greedySuccessProb_eq_globalSuccessProb_of_isAffine` | Exact value `1/2 + (1 - s²)^{w/2} / 2` and greedy optimality for affine `f` |
| Theorem `thm:necessary` (`main.tex:301-308`) | `greedySuccessProb_lt_globalSuccessProb_of_not_isAffine`, `finite_not_greedy_lt_global_of_not_isAffine`, `isAffine_iff_forall_greedy_eq_global`, `isAffine_iff_infinite_greedy_eq_global` | Strict greedy suboptimality away from finitely many `s ∈ (0, 1)` for non-affine `f` |
| Theorem `thm:barnum-knill` (`main.tex:335-341`) | `barnum_knill_inequality` | Unconditional proof of `P_opt² ≤ P_PGM` |
| Theorem `thm:pgm-local` (`main.tex:393-395`) | `pgmPOVM_eq_greedyPOVM`, `pgm_eq_greedy` | PGM equals the greedy local strategy for all `f`, `s ∈ (0, 1)` |
| Lemma `lem:pgmopt` (`main.tex:535-550`) | `pgm_optimal_iff_comm_genGram`, `pgm_optimal_iff_comm_genGramSigma`, `pgm_optimal_iff_comm_genGramSum` | Unconditional proof via `isOptimalPOVM_iff_hykl` |
| Lemma `lem:gram-structure` (`main.tex:555-569`) | `booleanPurification`, `booleanEnsemble_genGramSum_eq_fromBlocks` | Block Gram form of the Boolean ensemble (`eq:G-block`, Appendix A) |
| Theorem `thm:gamma-comm` (`main.tex:575-580`) | `GramRelation`, `gramRelation_of_pgm_optimal`, `gramRelation_of_greedy_optimal` | PGM/greedy optimality implies `Γ₀ Γ' = Γ' Γ₁` |
| Theorem `thm:balanced` (`main.tex:665-667`) | `IsConstant`, `IsBalanced`, `constant_or_balanced_of_gramRelation`, `finite_gramRelation_of_not_constant_or_balanced` | `Γ₀ Γ' = Γ' Γ₁` forces `f` constant or balanced outside a finite set of `s` |
| Theorem `thm:counting` (`main.tex:690-698`) | `counting_eq_of_gramRelation` | Distance-pair counting equality for balanced `f` outside a finite set of `s` |
| Lemma `lem:hypercube-flip` (`main.tex:726-743`) | `IsHypercubeFlipPartition`, `exists_flipBit_iff_mem`, `hypercube_flip_not_unique_counterexample` | Repaired to existence; uniqueness refuted on `Q₂` XOR (see Formalization Notes) |
| Theorem `thm:function-form` (`main.tex:745-754`) | `exists_xor_form_of_gramRelation` | Constant or `f(x) = g(x_{-i}) ⊕ x_i` outside a finite set of `s` |
| Lemma `lem:reduced-optimality` (`main.tex:833-836`) | `gramRelation_reduced_of_xor_form` | `Γ₀ Γ' = Γ' Γ₁` descends from `f` to `g` |
| Lemma `lem:min-dist` (`main.tex:1091-1097`) | `hypercubeGraph_succ_iso_boxProd_top`, `exists_adjacent_of_isHypercubeFlipPartition`, `min_hammingDist_eq_one` | Minimum cross-distance equals `1` (`eq:cart-prod`, Appendix B) |
| Appendix C.1 `AND` (`main.tex:1183-1230`) | `andBool`, `not_isAffine_andBool`, `greedySuccessProb_andBool`, `tendsto_greedySuccessProb_andBool`, `tendsto_globalSuccessProb_andBool` | Exact formula `1 - (1 - p^n) / 2^{n-1}` and limit `1` for greedy and global strategies |
| Appendix C.2 `MAJ` (`main.tex:1232-1337`) | `majBool`, `isBalanced_majBool`, `not_isAffine_majBool`, `majCondSuccessProb`, `majCondSuccessProb_symm`, `greedySuccessProb_majBool`, `majLimit_eq_one_sub_arcsin`, `majLimit_lt_one`, `tendsto_greedySuccessProb_majBool` | Exact binomial formula, symmetry `γ_j = γ_{2k+1-j}`, and asymptotic limit `1/2 + arcsin(√(1 - s²)) / π < 1` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Foundations.Data.BitString` (`BitString`, `BooleanFunction`, `weight`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.Data.BitString.Threshold` (`Cslib.threshold`, `Cslib.majority`), `CslibFrontier.Foundations.Quantum.{DensityMatrix,POVM}` (`IsDensityMatrix`, `pureState`, `traceNorm`, `partialTraceRight`, `POVM`, `densityProb`), `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`, and `CslibFrontier.Foundations.Probability.Gaussian.Sheppard` (`gaussianReal_prod_setOf_abs_le_mul_abs`).
- **`PaperLib`**: `PaperLib.Combinatorics.SimpleGraph.HammingGraph` (`SimpleGraph.hypercubeGraph`, `hypercubeGraphAddIsoBoxProd`, `hammingGraphUniqueIsoTop`, `dist_hypercubeGraph`).
- **`TauCeti`**: `TauCeti.Probability.CentralLimitTheorem.Lindeberg` (`tendstoInDistribution_sum_sub_div_sqrt_of_abs_sub_le`).
- **`Mathlib`**: continuous functional calculus (`CFC.sqrt`, `Matrix.PosSemidef`, `Matrix.PosDef`), `EuclideanSpace`, `SimpleGraph.boxProd`, `Polynomial.roots`, `hammingDist`, and measure/probability theory.

## Formalization Notes

1. **Uniqueness clause in Lemma `lem:hypercube-flip` (`main.tex:738`, `arXiv:2603.05452`)**:
   Lemma `lem:hypercube-flip` states that under hypotheses `(i)`–`(iii)`, there exists a *unique* coordinate $i \in [n]$ such that $x \in A \iff x^{(i)} \in B$ for all $x \in \{0,1\}^n$. The existence conclusion holds for all $n \ge 1$, but the index $i$ need not be unique: on the 2-dimensional hypercube $Q_2$ with the parity partition $A = \{00, 11\}$ and $B = \{01, 10\}$, hypotheses `(i)`–`(iii)` all hold, yet both coordinates $i = 0$ and $i = 1$ satisfy $x \in A \iff x^{(i)} \in B$ for every $x \in \{0,1\}^2$.
   - Counterexample proved under standard Lean axioms: `Papers.arxiv_2603_05452.hypercube_flip_not_unique_counterexample` (`Hypercube.lean`), showing that `A = {00, 11}` and `B = {01, 10}` satisfy `IsHypercubeFlipPartition A B` with two distinct valid flip coordinates `0 ≠ 1`.
   - Repaired statement proved under standard Lean axioms: `Papers.arxiv_2603_05452.exists_flipBit_iff_mem` (`Hypercube.lean`), proving existence of such a coordinate `i : Fin n` for all `n ≥ 1`.
   - Downstream impact: none. Both `thm:function-form` (`exists_xor_form_of_gramRelation`) and `thm:necessary` (`greedySuccessProb_lt_globalSuccessProb_of_not_isAffine`) only require existence of a flip coordinate `i`, so all downstream theorems hold verbatim.

2. **Empirical plots in Appendix C**:
   Figures `fig:and-comparison` (`main.tex:1213-1220`) and `fig:maj-comparison` (`main.tex:1294-1301`) present numerical comparisons of greedy and global success probabilities (their PDF files are not included in the source bundle). All analytical expressions and asymptotic limits in Appendix C (`AND` and `MAJ`) are proved unconditionally in `Examples.lean` and `MajAsymptotic.lean`.
