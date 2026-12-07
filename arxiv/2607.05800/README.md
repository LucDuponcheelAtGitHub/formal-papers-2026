# Computing Smith Forms Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Giesbrecht, *"Computing Smith Forms Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication"* (`arXiv:2607.05800`).

All 14 numbered lemmas, theorems, and corollaries of the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero megatheorem dependencies.

## Source & Attribution

- **Title**: *Computing Smith Forms Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication*
- **Author(s)**: Mark Giesbrecht
- **Copyright**: Copyright © 2026 Mark Giesbrecht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05800 (`arXiv:2607.05800v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Theorem Map

Every compiled claim in `main.tex` is formalized in `namespace Papers.arxiv_2607_05800`:

| Paper Item | LaTeX Label (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Lemma 2.1 | `lem:extend` (`main.tex:361-369`) | `Papers.arxiv_2607_05800.snf_extend_scalars` | `GaloisRingSNF.lean` |
| Lemma 3.1 | `lem:schur` (`main.tex:429-441`) | `Papers.arxiv_2607_05800.schur_complement_reduction` | `LocalAlgebra.lean` |
| Lemma 3.2 | `lem:divided-schur-rank` (`main.tex:486-492`) | `Papers.arxiv_2607_05800.divided_schur_rank` | `LocalAlgebra.lean` |
| Theorem 4.1 | `thm:eggsv-projections` (`main.tex:562-573`) | `Papers.arxiv_2607_05800.eggsv_block_projections`, `eggsv_block_projections_failProb_le`, `eggsv_factorization_of_good` | `KrylovProjections.lean` |
| Theorem 4.2 | `thm:param-solve` (`main.tex:622-631`) | `Papers.arxiv_2607_05800.param_sparse_block_solve`, `param_sparse_block_solve_ext` | `ParamSolve.lean` |
| Lemma 4.3 | `lem:nonsingularity-test` (`main.tex:673-694`) | `Papers.arxiv_2607_05800.verified_nonsingularity_test` | `FiniteFieldEngine.lean` |
| Theorem 4.4 | `thm:rank-binary-search` (`main.tex:722-737`) | `Papers.arxiv_2607_05800.rank_by_binary_search`, `rank_by_binary_search_field`, `rank_by_binary_search_bb` | `FiniteFieldEngine.lean` |
| Corollary 4.5 | `cor:field-engine` (`main.tex:767-787`) | `Papers.arxiv_2607_05800.finite_field_engine` | `FiniteFieldEngine.lean` |
| Lemma 5.1 | `lem:global-preconditioner` (`main.tex:846-855`) | `Papers.arxiv_2607_05800.global_rank_profile_preconditioner`, `generic_rank_profile_benes_failProb_le` | `Preconditioner.lean` |
| Lemma 6.1 | `lem:hensel` (`main.tex:987-990`) | `Papers.arxiv_2607_05800.hensel_solve_correct`, `carry_trap_counterexample` | `HenselOracle.lean` |
| Lemma 6.2 | `lem:Toracle` (`main.tex:1078-1080`) | `Papers.arxiv_2607_05800.tOracle_correct`, `tOracle_lift_independent` | `HenselOracle.lean` |
| Theorem 7.1 | `thm:correctness` (`main.tex:1181-1186`) | `Papers.arxiv_2607_05800.main_algorithm_correctness` | `HenselOracle.lean` |
| Lemma 7.2 | `lem:uniform-bound` (`main.tex:1296-1303`) | `Papers.arxiv_2607_05800.uniform_complexity_bound`, `uniform_schurRankCost_bound`, `snfExponent_gt_two`, `snfExponent_lt_omega`, `snfExponent_three`, `snfExponent_fast_mm` | `UniformBound.lean` |
| Theorem 7.3 | `thm:main-complexity` (`main.tex:1350-1373`) | `Papers.arxiv_2607_05800.main_snf_complexity`, `main_snf_complexity_cubic`, `nondegenerate_witness_snf_3x3` | `MainAlgorithm.lean` |

## Architecture & Module Overview

- **Local Ring & SNF Algebra**
  - `GaloisRingSNF.lean`: Galois ring `GR(p^2, d)` arithmetic, canonical lift `liftRing`, exact division `divP`, Smith diagonal `snfDiag`, `HasSNFMultiplicities`, and **Lemma 2.1**.
  - `LocalAlgebra.lean`: Block reindexing, Schur complement reduction (**Lemma 3.1**), divided Schur rank (**Lemma 3.2**), and unconditional SNF existence over `GR(p^2, d)` and `ℤ/p^2ℤ`.
  - `HenselOracle.lean`: Carry-safe two-step Hensel solver (**Lemma 6.1**), concrete carry-trap counterexample over `ℤ/9ℤ`, lift-independent `T`-oracle (**Lemma 6.2**), and algorithmic correctness (**Theorem 7.1**).
  - `UniformBound.lean`: Block-size balance `t = min(a, k, ⌈n^{1/(ω-1)}⌉)`, exponent `τ(ω) = 3 - 1/(ω-1)`, and **Lemma 7.2**.
- **Query Monads, Complexity & Galois-Ring Simulation**
  - `ArithModel.lean`: Explicit arithmetic and black-box query monads (`FieldOp`, `FieldBBQuery`, `BaseRingBBQuery`, `GaloisRingBBQuery`) built on `Cslib.FreeM`, plus `HasMatMulBound` / `HasUniformMatMulBound` anchored on `CslibFrontier` matrix-multiplication circuits.
  - `ProbBounds.lean`: Exact finite-sample failure probability `failProb`, expected query cost `expectedCost`, capped resampling, and binary-search monotonicity/probability bounds.
  - `GaloisRingSim.lean`: Exact structural simulation of `GR(p^2, d)` arithmetic over `ℤ/p^2ℤ` (`compileGaloisRingToBase`) with `O(d^3 log p)` overhead.
- **Beneš Preconditioning & Block Krylov / Structured Linear Algebra**
  - `BenesNetwork.lean`: Constructive `O(n log n)` butterfly/Beneš networks, unimodularity, and exact monadic application over both fields and Galois rings.
  - `Preconditioner.lean`: Signed-permutation realization by Beneš networks and Schwartz–Zippel generic rank-profile preconditioning (**Lemma 5.1**).
  - `KrylovProjections.lean`: Block Krylov matrices, block Hankel/Toeplitz inverse factorization, and EGGSV projection probability bounds (**Theorem 4.1**).
  - `StrassenInv.lean`, `PolyMatMulOdd.lean`, `PolyMatMulEven.lean`, `FastPolyMatMul.lean`: Fast `O(M(s) d log d)` polynomial matrix multiplication (over both odd and characteristic-2 fields) and Strassen block inversion.
  - `DisplacementAlg.lean`, `MbaHelpers.lean`, `BlockHankelSolve.lean`: Displacement-rank Morf–Bitmead–Anderson (MBA) superfast block-Toeplitz/block-Hankel solver with simultaneous-RHS failure probability bounds.
- **Sparse Finite-Field Engine & Full Algorithm A1–A9**
  - `ParamSolve.lean`: Parameterized sparse block linear system solver (**Theorem 4.2**) with simultaneous-RHS soundness and nonlinear-oracle worst-case cost bounds.
  - `FiniteFieldEngine.lean`: Verified nonsingularity test (**Lemma 4.3**), rank via binary search (**Theorem 4.4**), and finite-field engine (**Corollary 4.5**).
  - `MainOracles.lean`: Monadic Galois-ring compilers, `applyA0BlockM`, `applyA1BlockM`, `applyPrecondGRBlockM`, `solveB0M`, `henselSolveM`, `tOracleM`, and worst-case cost envelopes.
  - `MainAlgorithm.lean`: Full Monte Carlo Algorithm A1–A9 (`snfModP2M`), failure probability bound (`snfModP2M_failProb_le`), worst-case/expected working-ring and base-ring complexity (**Theorem 7.3**), unconditional `ω = 3` (`softO(n^{5/2})`) corollary, and non-degenerate `3 × 3` witness over `ℤ/9ℤ`.

## Upstream Libraries Reused

- `Cslib.Algorithms.Lean.Query.FreeM` (`Cslib.FreeM`) for exact query/cost-monad semantics.
- `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent` and `CslibFrontier.Computability.Circuit.Arithmetic.Synthesis` for the matrix-multiplication exponent `ω` and algebraic arithmetic circuit bounds.
- `CslibFrontier.Foundations.RingTheory.GaloisRing` for `GaloisRing`, `GaloisRing.residue`, `GaloisRing.ker_residue`, `GaloisRing.isUnit_iff`, and `GaloisRing.natCard_adjoinRoot`.
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank` for finite-field matrix rank properties.
- `CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel` and `CslibFrontier.Foundations.Data.MvPolynomial.Determinant` for multivariate polynomial identity testing and determinant polynomials.
- `Mathlib` for rings, finite fields, polynomials, matrices, Schur complements, and real analysis.

## Formalization Notes

- All 14 numbered lemmas, theorems, and corollaries of `arXiv:2607.05800` are formalized in `namespace Papers.arxiv_2607_05800` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
