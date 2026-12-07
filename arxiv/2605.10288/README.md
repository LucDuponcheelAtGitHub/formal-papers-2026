# BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization (`arXiv:2605.10288v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization* (`arXiv:2605.10288v2`). All declarations live in `namespace Papers.arxiv_2605_10288` and compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

## Source & Attribution

- **Title**: *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization*
- **Author(s)**: Hengrui Zhang, Boao Kong, Engao Zhang, Kun Yuan
- **Copyright**: Copyright © 2026 Hengrui Zhang, Boao Kong, Engao Zhang, Kun Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10288 (`arXiv:2605.10288v2`); arXiv cs.LG / math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical results in the source preprint—Assumptions 1–3 and 4–6, Algorithm 1 (and momentum/AdamW optimizer compatibility in Appendix B.2), Lemmas 1–10, Remark 1, Theorems 1 and 2, Corollary 1, the quadratic nonstationarity counterexample (Example 1), and the non-GQA Transformer decoder-block peak-memory proxy accounting in Section 4 and Appendix D—are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical training experiments on MNIST, data-mixture learning, hyper-representation learning, and CIFAR-100 ViT sample reweighting (Section 5 and Appendix E) are computational benchmarks rather than mathematical theorems and are excluded from the theorem inventory. Consistent with Assumption 3, positivity and rank conditions ($2 \le r_\ell \le m_\ell$) are carried explicitly wherever ratios $m_\ell / r_\ell$ or divisors $r_\ell - 1$, $m_\ell - 1$ appear.

## Module Map

| Module | Mathematical Content & Source Correspondence |
| :--- | :--- |
| [`Papers.arxiv_2605_10288.BilevelModel`](Papers/arxiv_2605_10288/BilevelModel.lean) | Section 2.1, Assumptions 1 and 4: three-level bilevel model `BilevelSmoothModel`, condition numbers `LMax`/`kappa`, unique minimizers `YStar`/`ZStar`, inverse Hessian bounds, and `quadraticCoupledBilevelModel` |
| [`Papers.arxiv_2605_10288.BilevelSmoothness`](Papers/arxiv_2605_10288/BilevelSmoothness.lean) | Lemmas 2, 7, and 10: implicit differentiation of $Y^*, Z^*, \Phi$, co-coercive contractions, hypergradient bias, and deterministic primal progress |
| [`Papers.arxiv_2605_10288.SubspaceOperators`](Papers/arxiv_2605_10288/SubspaceOperators.lean) | Assumption 3, Lemma 3(i),(iii),(iv): `UpperSpace`, `MatrixBlockSpace`, scaled Haar orthogonal measures, lifting/compression operators, first/second/cross-layer Haar moments, and projected derivative pullbacks |
| [`Papers.arxiv_2605_10288.WeingartenMoments`](Papers/arxiv_2605_10288/WeingartenMoments.lean) | Lemma 3(ii), Eq. (9): fourth-moment Weingarten identity on $O(m)$, exact linear inversion, and rank-independent coefficient bounds $c_A \le 3$, $c_B \le 1$, $c_C \le 1/2$ |
| [`Papers.arxiv_2605_10288.ProbeCorrection`](Papers/arxiv_2605_10288/ProbeCorrection.lean) | Eq. (8), Lemma 4: Rademacher bi-probe measures, single- and multilayer corrected HVP estimators (`corrHVP`, `multilayerCorrHVP`), lifted directions, and cross-layer probe cancellation |
| [`Papers.arxiv_2605_10288.HessianUnbiasedness`](Papers/arxiv_2605_10288/HessianUnbiasedness.lean) | Lemma 5 (Steps 1–3): blockwise Hessian representations (`detProjHess`, `hessSelfSharp`, `hessTraceMatrix`) and exact unbiasedness of `multilayerCorrHVP` |
| [`Papers.arxiv_2605_10288.Counterexample`](Papers/arxiv_2605_10288/Counterexample.lean) | Example 1: deterministic quadratic counterexample showing uncorrected projected HVP bias gives a nonstationary limit $(-\frac{20}{39} e_1)$ while `multilayerCorrHVP` converges to the exact stationary point $(-e_1)$ |
| [`Papers.arxiv_2605_10288.MemoryAnalysis`](Papers/arxiv_2605_10288/MemoryAnalysis.lean) | Section 4, Appendix B.2, Appendix D: non-GQA Transformer peak-memory proxy accounting (`brosPeakMemory`, `maSobaPeakMemory`, `fdeHboPeakMemory`, `penaltyPeakMemory`) and momentum/AdamW compatibility |
| [`Papers.arxiv_2605_10288.BrosRecursion`](Papers/arxiv_2605_10288/BrosRecursion.lean) | Algorithm 1: sample-path recursion `IsBrosRecursion`, tracking constants, and filtered process `BrosFilteredProcess` |
| [`Papers.arxiv_2605_10288.TrackingBounds`](Papers/arxiv_2605_10288/TrackingBounds.lean) | Lemmas 6, 8, 9, and 10: stochastic $Y^k/Z^k/h^k$ tracking inequalities and primal progress on `BrosFilteredProcess` |
| [`Papers.arxiv_2605_10288.OracleMoments`](Papers/arxiv_2605_10288/OracleMoments.lean) | Assumption 1, Lemma 5: `ofSmoothStronglyConvex` constructor, projection-ratio constants `maxProjRatio`, `LambdaS`, `sigmaS0`, `sigmaS2`, rank-independent base bounds (`LambdaSBase`, `sigmaS0SqBase`, `sigmaS2SqBase`), and conditional-expectation tools |
| [`Papers.arxiv_2605_10288.CondIndepHelpers`](Papers/arxiv_2605_10288/CondIndepHelpers.lean) | Lemma 3(iv): mixed-Jacobian projected pullback `jacXY_projectedObj_g_zero`, conditional independence closures (`SubsigmaCondIndep`), and evaluation $\sigma$-algebra CLM moment extensions |
| [`Papers.arxiv_2605_10288.BrosExecution`](Papers/arxiv_2605_10288/BrosExecution.lean) | Assumptions 2, 3, 5, and 6, Algorithm 1: filtered execution structure `BrosExecution`, enlarged $\sigma$-algebras ($\mathcal F_k^+, \mathcal F_k^{++}$), operator-noise conditional bounds, and inductive $L^2(P)$ regularity |
| [`Papers.arxiv_2605_10288.OracleUnbiasedness`](Papers/arxiv_2605_10288/OracleUnbiasedness.lean) | Lemma 5(i): conditional unbiasedness of $\widehat{\boldsymbol V}^{k+1}$, $\widehat W^{k+1}$, $\widehat{\mathcal H[\boldsymbol Z]}^{k+1}$, and $\widehat{\boldsymbol S}^{k+1}$ given $\mathcal F_k$ |
| [`Papers.arxiv_2605_10288.HessianProbeMoments`](Papers/arxiv_2605_10288/HessianProbeMoments.lean) | Lemma 5(ii): probe, `maskedLiftedHVP`, `corrTermBSharp`, and `corrTermC` conditional second-moment bounds |
| [`Papers.arxiv_2605_10288.HessianSecondMoments`](Papers/arxiv_2605_10288/HessianSecondMoments.lean) | Lemma 5(ii): multilayer bias-corrected HVP conditional second-moment bound `condVar_HCorrHat_given_F` |
| [`Papers.arxiv_2605_10288.OracleSecondMoments`](Papers/arxiv_2605_10288/OracleSecondMoments.lean) | Lemma 5(ii): conditional second-moment bounds `condVar_VHat_given_F` and `condVar_WHat_given_F` |
| [`Papers.arxiv_2605_10288.MomentPreservation`](Papers/arxiv_2605_10288/MomentPreservation.lean) | Lemma 5(ii) (Eq. (33c)) and Lemma 1: auxiliary-direction conditional second-moment bound `condVar_SHat_given_F` (Lemma 5(ii), Eq. (33c)), canonical embedding `BrosExecution.toBrosFilteredProcess`, and Lemma 1 moment preservation (`condExp_moment_preservation`, `exists_Cm_moment_preservation`) |
| [`Papers.arxiv_2605_10288.Convergence`](Papers/arxiv_2605_10288/Convergence.lean) | Remark 1, Theorem 2, Corollary 1, Theorem 1: convergence rate, explicit $\omega_P$ scaling (`brosBaseBarAlpha`, `brosBaseC0`, `brosBaseC1`), and randomized stopping on `BrosFilteredProcess` |
| [`Papers.arxiv_2605_10288.StochasticWitness`](Papers/arxiv_2605_10288/StochasticWitness.lean) | Concrete non-degenerate multilayer (`L = 2`, $\omega_P = 2$) coupled quadratic `witnessModel`, infinite product space `witnessMeasure`, pre-projector filtration `witnessFiltration`, and pathwise bounded state recursion |
| [`Papers.arxiv_2605_10288.WitnessExecution`](Papers/arxiv_2605_10288/WitnessExecution.lean) | Full `BrosExecution` instance `witnessExecution`, exact initial stationarity/tracking values (`expGradSq 0 = 4`), and independent uniform stopping time `witnessStoppingTime` |
| [`Papers.arxiv_2605_10288.BrosUniformScaling`](Papers/arxiv_2605_10288/BrosUniformScaling.lean) | Rank-uniform projection-ratio monotonicity, upper-ratio stepsize-ceiling bounds (`brosBaseBarAlpha_div_upper_le_barAlpha`), and uniform rate-constant bounds (`rateC0_le_brosBaseC0_upper`, `rateC1_le_brosBaseC1_upper`) |
| [`Papers.arxiv_2605_10288.BrosConvergence`](Papers/arxiv_2605_10288/BrosConvergence.lean) | End-to-end lifting of Remark 1, Theorem 2, Corollary 1, and Theorem 1 onto `BrosExecution`, rank-uniform (`exists_rankUniform_constants_bros_main`) and fixed-coupling (`exists_fixedCoupling_constants_bros_main`) formulations, and joint non-vacuity verification `witness_joint_bros_main` |

## Formalization Notes

- **Numbering conventions**: Theorem, lemma, assumption, remark, and example numbers in this README follow the compiled numbering of `arXiv:2605.10288v2` (Lemma 1 in Section 3.2; Lemmas 2–10 in Appendix C; Assumptions 1–3 in Section 3.1 and their filtration-level counterparts Assumptions 4–6 in Appendix C).
- **Explicit rank and regularity hypotheses**: Following Assumption 3, the rank conditions $2 \le r_\ell \le m_\ell$ are carried explicitly in declarations involving ratios $m_\ell / r_\ell$ or divisors $r_\ell - 1$ and $m_\ell - 1$. All 13 theorem-level results (Lemmas 1–10, Theorems 1–2, Corollary 1) compile faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and are jointly instantiated on the non-degenerate multilayer stochastic witness `witnessExecution` (`witness_joint_bros_main`).
