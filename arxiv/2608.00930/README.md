# Parallel Repetition in the Two-Player Quantum Cloning Game (`arXiv:2608.00930`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Eli Coe Naig and Stephen A. Fenner, *Parallel Repetition in the Two-Player Quantum Cloning Game* (`arXiv:2608.00930`). All definitions, lemmas, propositions, theorems, corollaries, remarks, and calculations in the paper are formally proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Parallel Repetition in the Two-Player Quantum Cloning Game*
- **Author(s)**: Eli Coe Naig, Stephen A. Fenner
- **Copyright**: Copyright © 2026 Eli Coe Naig, Stephen A. Fenner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00930 (`arXiv:2608.00930v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2608_00930` | Umbrella module re-exporting all submodules below. |
| `Papers.arxiv_2608_00930.Defs` | Register spaces, Bell-pair projectors and contractions (`Π_x`, `C_x`), response unitaries, strategies, block Gram matrix (`M`), game values (`ω^*`, challenge-independent value), and directional cap matrices (`N_n`, `\widehat{N}_n`). |
| `Papers.arxiv_2608_00930.MatrixNorm` | Matrix `ℓ^2` operator-norm identities, tensor-product norm multiplicativity, block-matrix operator-norm bound (Lemma `lem:norm-matrix`), variational characterization of `‖H‖` over density matrices, and the two-projections identity `‖P + Q‖ = 1 + ‖P Q‖`. |
| `Papers.arxiv_2608_00930.BlockGram` | Coisometry/projector properties, block Gram reduction `ω^*(QCG_2^{× n}) = 2^{-n} sup ‖M‖` (Eq. `eq:gram`), register transport, and universality over arbitrary finite nonempty private registers. |
| `Papers.arxiv_2608_00930.ChallengeBounds` | Single-coordinate Bell-pair isometries `J^A, J^B` and projectors `Γ^A, Γ^B`, directional overlap bounds (Lemma `lem:chain`), loop tightness via two-qubit swap unitaries (Proposition `prop:loop`), cap-matrix upper bound `ω^*(QCG_2^{× n}) ≤ 2^{-n} ‖N_n‖` (Eq. `eq:cap-bound`), and the one-copy bound `ω^*(QCG_2) ≤ 3/4`. |
| `Papers.arxiv_2608_00930.Counterexample` | Two-copy challenge-dependent counterexample achieving `(5 + √17)/16 > 9/16` (Theorem `thm:counterexample`), unitary equivalence across the anti-diagonal gate family `W_{α,β}` (Remark `rem:gate-family`), exact challenge-independent value `(3/4)^n` (Proposition `prop:challenge-independent`), exact one-copy value `ω^*(QCG_2) = 3/4`, and failure of strong parallel repetition. |
| `Papers.arxiv_2608_00930.UpperBounds` | Exact spectrum `{1/2, 3/4, (11 - √65)/8, (11 + √65)/8}` of `N_2`, two-copy upper bound `ω^*(QCG_2^{× 2}) ≤ (11 + √65)/32 < 5/8` (Corollary `cor:two-copy`), Walsh–Hadamard diagonalization of `\widehat{N}_n`, strict Perron–Frobenius upper bound `ω^*(QCG_2^{× n}) ≤ 2^{-n} ‖N_n‖ < (1/2 + 1/(2√2))^n` for all `n ≥ 1` (Proposition `prop:general`), headline interval theorems (Eqs. `eq:previous` and `eq:main-interval`), and non-degenerate witnesses. |

## Correspondence with Source

All declarations live in `namespace Papers.arxiv_2608_00930`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1, Eq. `eq:previous` (known bounds `(3/4)^n ≤ ω^* ≤ (1/2 + 1/(2√2))^n = cos(π/8)^{2n}`) | `previous_bounds`, `cos_pi_div_eight_sq` |
| Section 1, Eq. `eq:main-interval` (strict two-copy interval) | `main_interval`, `strong_parallel_repetition_fails` |
| Section 2, `QCG_2^{× n}`, `Π_x`, `S_x`, `p_win`, `ω^*(QCG_2^{× n})` (Eq. `eq:value`) | `acceptProj`, `ResponseUnitaries`, `Strategy`, `responseOp`, `winProb`, `gameValue` |
| Section 2, `C_x`, `A_x`, `P_x`, `M_{x,y}`, `W^{xy}` (Eq. `eq:Wxy`), block Gram reduction (Eq. `eq:gram`) | `bellContract`, `successMap`, `conjugatedProj`, `relResponseOp`, `blockGramEntry`, `blockGramMatrix`, `l2_opNorm_blockGramEntry_eq`, `l2_opNorm_sumConjugatedProj_eq_blockGram`, `gameValue_eq_blockGram_sup` |
| Section 2, Lemma `lem:norm-matrix` (block-matrix norm bound) | `l2_opNorm_block_le` |
| Section 3, single-coordinate `Γ^A, Γ^B, J^A, J^B` (Eqs. `eq:GammaAB`, `eq:JAB`, `eq:Lambda`, `eq:GammaAB-norm`) | `gammaA`, `gammaB`, `isoA`, `isoB`, `isoA_conjTranspose_mul_isoB`, `l2_opNorm_gammaA_mul_gammaB`, `l2_opNorm_gammaA_add_gammaB` |
| Section 3, Lemma `lem:chain` (directional overlap bounds `‖M_{x,y}‖ ≤ 2^{-t_A}, 2^{-t_B}, 2^{-\max(t_A, t_B)}`) | `directional_overlap_bound_A`, `directional_overlap_bound_B`, `directional_overlap_bound`, `chain_overlap_bound` |
| Section 3, two-copy `(00, 01)` chain example (`‖M_{00,01}‖ ≤ 1/2`) | `example_00_01_bound` |
| Section 3, Proposition `prop:loop` (tightness of loop bound via `SW_A ⊗ SW_B`) | `swapUnit`, `loopResponses`, `loop_bound_tight` |
| Section 3, Definition `def:cap` and Eq. `eq:cap-bound` (`N_n`, `ω^* ≤ 2^{-n} ‖N_n‖`) | `capMatrix`, `l2_opNorm_blockGramMatrix_le_capMatrix`, `gameValue_le_capMatrix_norm` |
| Section 3, `N_1`, `N_2` (Eq. `eq:N2-cap-matrix`), exact `‖M_{11,00}‖ = 1/4` (Eq. `eq:M1100`), `ω^*(QCG_2) = 3/4` | `capMatrix_one_l2_opNorm`, `gameValue_one_le`, `gameValue_one`, `capMatrix_two_entries`, `twoCopy_chain_norm_eq_quarter` |
| Section 4, Theorem `thm:counterexample` (`ω^*(QCG_2^{× 2}) ≥ (5 + √17)/16 > 9/16`) | `gateGUnit`, `gateSWGUnit`, `counterexampleResponses`, `counterexampleVec`, `norm_sq_counterexampleVec`, `counterexampleVec_eigenvector`, `counterexampleStrategy`, `counterexampleStrategy_winProb`, `twoCopy_counterexample_lower_bound`, `strong_parallel_repetition_fails` |
| Section 4, Remark `rem:gate-family` (invariance across `W_{α,β}`) | `gateWUnit`, `gateSWWUnit`, `gateFamilyResponses`, `phaseDiagUnit`, `gateFamily_unitary_equiv`, `gateFamily_opNorm_eq` |
| Section 4, Proposition `prop:challenge-independent` (challenge-independent value `(3/4)^n`) | `IsChallengeIndependent`, `challengeIndependentValue`, `avgAcceptProj_eq_reindex_tensorPi`, `l2_opNorm_avgAcceptProj`, `challengeIndependentValue_eq`, `not_challengeIndependent_of_gt_pow` |
| Section 5, Corollary `cor:two-copy` (`spec(N_2)`, `ω^*(QCG_2^{× 2}) ≤ (11 + √65)/32 < 5/8`) | `capMatrix_two_spectrum`, `l2_opNorm_capMatrix_two`, `twoCopy_upper_bound`, `twoCopy_upper_bound_lt_five_eighths`, `twoCopy_upper_bound_lt_previous` |
| Section 5, Proposition `prop:general` (Walsh–Hadamard `\widehat{N}_n` and Perron–Frobenius bound) | `hammingCapMatrix`, `walshChar`, `hammingCapMatrix_mulVec_walshChar`, `l2_opNorm_hammingCapMatrix`, `l2_opNorm_hammingCapMatrix_eq_two_pow`, `l2_opNorm_capMatrix_lt_hammingCapMatrix`, `general_upper_bound` |

## Upstream Libraries Reused

This formalization builds directly on canonical upstream definitions and theorems:

- **`CslibFrontier`**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.bell` (`CslibFrontier.Foundations.Quantum.{DensityMatrix,Bell}`), Kronecker product identities (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker`), and positive semidefinite trace inequalities (`CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`).
- **`TauCeti`**: `ℓ^2` matrix operator norm and Hermitian eigenvalue characterizations (`TauCeti.Analysis.Matrix.{L2OpNorm,Eigenvalues.OperatorNorm}`), matrix spectrum equivalence (`TauCeti.LinearAlgebra.Eigenspace.Matrix`), and the Perron–Frobenius theorem for positive matrices (`TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive`).
- **`Mathlib`**: `C*`-algebra `L2Operator` norm on matrices (`Mathlib.Analysis.CStarAlgebra.Matrix`), matrix unitary groups, Kronecker products, spectral decomposition (`Mathlib.Analysis.Matrix.Spectrum`), and `Real.cos_pi_div_eight`.
