# Convergence and Stability Analysis of a Generalized Proximal Point Algorithm and Its Inexact Version (`arXiv:2608.01584v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.01584v2` on canonical `Mathlib` and `PaperLib` carriers, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Convergence and Stability Analysis of a Generalized Proximal Point Algorithm and Its Inexact Version*
- **Author(s)**: Ba Khiet Le, Boris S. Mordukhovich, Michel A. Thera
- **Copyright**: Copyright © 2026 Ba Khiet Le, Boris S. Mordukhovich, Michel A. Thera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01584 (`arXiv:2608.01584v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, examples, remarks, lemmas, and theorems in `Inexact_GPPA.tex` (`arXiv:2608.01584v2`) are formalized in `namespace Papers.arxiv_2608_01584` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building directly on canonical `PaperLib` carriers without duplicating upstream predicates:

1. **Section 2 — Preliminaries, Pair Monotonicity, $R$-Continuity & Adaptive Strong Monotonicity** (`Papers/arxiv_2608_01584/{RContinuity,PairMonotone,AdaptiveMonotonicity}.lean`):
   - Builds on `PaperLib.Optimization.MonotoneOperator.ResolventCalculus` (`opAdd`, `opInv`, `opSmul`, `ofFun`, `zeroSet`, `operatorRange`, `IsSetMonotone`, `IsMaximalMonotone`), `PaperLib.Optimization.PairMonotonicity.{Basic,Resolvent,RContinuity,CompactRContinuity}` (`IsSetPairMonotone`, `IsSetPairStronglyMonotone`, `setWarpedResolvent`, `IsSeqWeakToStrongClosed`, `IsRContinuousAt`, `IsGloballyRContinuousAt`, `IsRContinuousAtWith`, `IsGloballyRContinuousAtWith`, `IsRLipschitzAt`, `IsRHolderAt`, `IsCompactlyRContinuousAt`, `IsCompactlyRLipschitzAt`, `IsCompactlyRHolderAt`), and `PaperLib.Analysis.ODE.FilippovSignum` (`setValuedSgn`, `scalarSgn`).
   - Provides continuity-modulus calculus (`IsContinuityModulus`) and Minkowskian closed-ball characterizations (`mem_add_smul_closedBall_iff`, `isRContinuousAtWith_iff_add_smul_closedBall`, `isCompactlyRLipschitzAt_iff_add_smul_closedBall`) in `RContinuity.lean`, and supplemental pair-monotonicity, warped-resolvent, and pair-monotone **(GPPA)** convergence lemmas in `PairMonotone.lean`.
   - Defines $\alpha$-adaptive strong monotonicity (`IsAdaptivelyStronglyMonotoneWith`, `IsAdaptivelyStronglyMonotone`), proves injectivity of $v$ under pair $\alpha$-strong monotonicity when $\mathrm{dom}(F) = H$ (`injective_of_isSetPairStronglyMonotone`), proves transfer from pair $\alpha$-strong monotonicity to adaptive strong monotonicity for Lipschitz $v$ (`isAdaptivelyStronglyMonotone_of_isSetPairStronglyMonotone`), and constructs a non-bijective planar witness separating the two notions (`exists_isAdaptivelyStronglyMonotone_not_isSetPairStronglyMonotone`).
   - Formalizes Example 1 (`example1SignOp`, `example1Matrix`, `example1Op`, `example1KernelMatrix`, `example1Kernel`, `nonempty_example1Op`, `isSetPairMonotone_example1Op`, `not_isSetMonotone_example1Op`), showing that $(F, v)$ is pair monotone on $\mathbb{R}^3$ while $F$ is not monotone, and Example 2 (`isSetPairMonotone_of_norm_sub_le`, `isSetPairMonotone_iff_norm_sub_le`) for $(f + g, f - g)$.

2. **Section 3 — Linear Convergence of (GPPA)** (`Papers/arxiv_2608_01584/LinearConvergence.lean`):
   - Proves pair-monotone **(GPPA)** convergence (Theorem 1): $\|v(x_{k+1}) - v(x_k)\| \to 0$ (`tendsto_norm_v_sub_of_isGPPASeq`), weak sequential cluster-point optimality under a strongly-weakly closed graph (`mem_zeroSet_of_weakSeqClusterPt_of_isGPPASeq`), and $d(x_k, \mathrm{zer}(F)) \to 0$ under $R$-continuity of $F^{-1}$ at $0$ (`tendsto_infDist_zeroSet_of_isRContinuousAt_of_isGPPASeq`), together with iterate existence from any $x_0$ when $\mathrm{ran}(v) \subseteq \mathrm{ran}(\gamma F + v)$ (`exists_isGPPASeq_and_convergence`).
   - Proves linear convergence of **(GPPA)** under $\varepsilon$-adaptive strong monotonicity (Theorem 2): one-step squared contraction and step-difference bounds (`norm_v_sub_zeroSet_sq_le_of_isGPPASeq`, `norm_v_step_sq_le_of_isGPPASeq`), geometric decay with rate $(1 + 2\gamma\varepsilon)^{-1/2}$ (`norm_v_sub_zeroSet_le_geom_of_isGPPASeq`, `norm_v_step_le_geom_of_isGPPASeq`), and $R$-linear convergence of $d(x_k, \mathrm{zer}(F))$ under $R$-Lipschitz continuity of $F^{-1}$ at $0$ (`linear_convergence_of_isRLipschitzAt_of_isGPPASeq`, `exists_isGPPASeq_and_linear_convergence`), plus the compact $R$-Lipschitz variant on proper spaces and $\mathbb{R}^n$ (`linear_convergence_of_isCompactlyRLipschitzAt_of_isGPPASeq`, `linear_convergence_euclideanSpace_of_isCompactlyRLipschitzAt`) and an oscillating non-convergent trajectory witness (`planarOscillatingGPPASeq_witness`).

3. **Section 4 — Stability and Convergence Analysis of (IGPPA)** (`Papers/arxiv_2608_01584/InexactStability.lean`):
   - Formalizes the regularized operator $\widetilde{F} = F + \varepsilon v$ (`regularizedOp`) and its $\varepsilon$-adaptive strong monotonicity (`isAdaptivelyStronglyMonotoneWith_regularizedOp`), the warped-norm domination lemma $\|v(x_2)\| \le \|v(x_1)\|$ (Lemma 3, `norm_v_le_of_mem_zeroSet_regularizedOp`), and $a = \inf_{\tilde{x} \in \mathrm{zer}(F)} \|v(\tilde{x})\|$ (`minZeroNorm`).
   - Proves quantitative stability and asymptotic convergence of **(IGPPA)** under nondiminishing errors $\|y_{k+1}\| \le \varepsilon^2$ (Theorem 4): `limsup_infDist_zeroSet_le_of_isIGPPASeq`, `eventually_nhdsGT_limsup_infDist_zeroSet_le_of_isIGPPASeq`, and $\lim_{\varepsilon \to 0^+} \limsup_{k \to \infty} d(x_\varepsilon(k), \mathrm{zer}(F)) = 0$ (`tendsto_limsup_infDist_zeroSet_of_igppa`), along with nonexpansive rescaling $\widetilde{v} = L^{-1} v$ (`lipschitzWith_one_and_isSetPairMonotone_inv_smul`) and a non-monotone constant-error planar witness (`exists_nonmonotone_nonsummable_igppa_witness`).

## Formalization Notes

None.

## Module Map

- `Papers/arxiv_2608_01584.lean` — top-level umbrella module
- `Papers/arxiv_2608_01584/RContinuity.lean` — Section 2 continuity-modulus calculus and Minkowskian closed-ball characterizations of canonical $R$-continuity
- `Papers/arxiv_2608_01584/PairMonotone.lean` — Sections 2–3 supplemental pair-monotonicity, warped-resolvent, and pair-monotone **(GPPA)** convergence API
- `Papers/arxiv_2608_01584/AdaptiveMonotonicity.lean` — Section 2 adaptive strong monotonicity, examples, remarks, and **(GPPA)** iteration
- `Papers/arxiv_2608_01584/LinearConvergence.lean` — Section 3 pair-monotone and linear **(GPPA)** convergence theorems
- `Papers/arxiv_2608_01584/InexactStability.lean` — Section 4 regularized **(IGPPA)** stability and convergence theorems
