# Clash of MINLP Relaxations: Piecewise Linear vs. Global Parabolic (`arXiv:2603.16505v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, algorithms, lemmas, and theorems from Adrian Göß,
*Clash of MINLP Relaxations: Piecewise Linear vs. Global Parabolic* (`arXiv:2603.16505v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Clash of MINLP Relaxations: Piecewise Linear vs. Global Parabolic*
- **Author(s)**: Adrian Göß
- **Copyright**: Copyright © 2026 Adrian Göß (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16505 (`arXiv:2603.16505v1`); arXiv `math.OC` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, optimization problem formulations, intermediate lemmas, algorithmic
subroutines, and proofs in Sections 2, 3.1, and Appendix A of `arXiv:2603.16505v1` are formalized
inside `namespace Papers.arxiv_2603_16505` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or conditional hypotheses.

Empirical solver benchmarks, runtime comparisons, piece-count tables, and performance profiles in
Sections 3.2, 4, and Appendix B (`SCIP 10.0` / `GAMS` experiments on MINLPLib instances) are
computational evaluations rather than mathematical theorems; the analytical properties of the
benchmark nonlinearity `Real.sin` on `[0, π]` (with tolerance `ε = 1 / 10` and convex-combination
shift `λ = 1 / 10`) are instantiated in Lean to witness non-vacuity of the main results.

## Module Structure

- `Papers/arxiv_2603_16505.lean`: Top-level umbrella module re-exporting all formalization leaves.
- `Papers/arxiv_2603_16505/Relaxations.lean` (Section 2.1–2.3):
  - Interval-length conventions (`intervalLen`, `nonempty_Ioo_iff_intervalLen_pos_of_le`).
  - General MINLP formulation (`MixedIntNLP`, `IsFeasible`, `IsOptimal`) over `mixedIntPoints`,
    equality-constraint remodeling (`MixedIntNLP.withEqCon`, `MixedIntNLP.feasibleSet_withEqCon`),
    factorable expression trees (`FactorableExpr`, `IsFactorable`), and the worked example
    $\sin(x'_0 x'_1)^2$ (`isFactorable_sin_mul_sq`, `sin_mul_sq_le_zero_iff`,
    `sin_mul_bounds_of_mem_Icc`).
  - Univariate-separated MINLPs (`UnivariateMINLP`), $\varepsilon$-relaxations and
    $\varepsilon$-underestimators (`IsEpsRelaxationOn`, `IsEpsUnderestimatorOn`), feasible-set
    inclusions, and dual lower-bound / approximate-feasibility guarantees
    (`sInf_approx_le_sInf_relax`, `sInf_relax_le_sInf_exact`,
    `relax_minimizer_approx_and_lower_bound`).
  - Piecewise linear interpolation via `IntervalSubdivision.piecewiseLinear`, the Markowitz–Manne
    incremental ($\delta$-) MIP model (`IsPwlIncremental`, `exists_isPwlIncremental_iff`), and
    the $\varepsilon/2$-shifted PWL relaxation (`pwlRelaxation`,
    `isEpsUnderestimatorOn_pwlRelaxation`, `witness_piecewiseLinear_sq_not_underestimator`).
- `Papers/arxiv_2603_16505/ParabolaBounds.lean` (Section 2.4 & Section 3.1.1):
  - Univariate parabolas (`Parabola`), concave/strictly concave criteria, and global one-sided
    parabolic envelopes (`paraEnvelope`, `paraEnvelope_le_iff`, `paraEnvelope_bounds_of_cover`).
  - Local semi-infinite subproblem (`IsLocalParaSolution`, `isLocalParaSolution_iff_sSup`),
    endpoint-pinning linear system (`EndpointPinned`, `endpointMatrix`, `endpointPinned_iff_mulVec`,
    `existsUnique_endpointPinned`), root-factored weight (`pinFactor`), and `a`-parameterized
    parabola (`pinnedParabola`).
  - Pointwise equivalences bounding the quadratic coefficient (`quadBoundA`, `quadBoundB`,
    `bounds_on_a` — Lemma 1), derivative-based endpoint limits for $\bar{a}_0$
    (`initialQuadUpper`, `tendsto_quadBoundB_nhdsWithin_Ioo_left`,
    `tendsto_quadBoundB_nhdsWithin_Ioo_right`, `a_le_initialQuadUpper` — Remark 2), and the
    extended-real saddle criterion (`lowerQuadBoundEReal`, `upperQuadBoundEReal`,
    `exists_localParaSolution_endpointPinned_iff`).
- `Papers/arxiv_2603_16505/InnerLoop.lean` (Section 3.1.1 & Appendix A.1):
  - Subproblem violation suprema (`violOutsideEReal`, `violInsideUnderEReal`,
    `violInsideEpsEReal`, `maxViolationEReal`, `maxViolationEReal_le_zero_iff`) and compact
    maximizer attainment on positive violations.
  - Relational and canonical inner-loop execution (`InnerLoopState`, `IsInnerLoopStep`,
    `IsInnerLoopTrace`, `innerLoopStep`, `innerLoopIter`, `InnerLoopOutcome`, `innerLoopRun` —
    Method 1).
  - Parametric monotonicity, strict descent per violated step, and full correctness of Method 1
    (`IsInnerLoopTrace.feasible_correctness`, `IsInnerLoopTrace.infeasible_terminates`,
    `correctness_inner_loop` — Theorem 3), together with feasible and infeasible witnesses on
    `Real.sin`.
- `Papers/arxiv_2603_16505/OuterLoop.lean` (Section 3.1.2 & Appendix A.2):
  - Bounded-derivative to Lipschitz bridge (`lipschitzOnWith_Icc_of_hasDerivWithinAt_le`) and
    the three-case subinterval existence proof with $a_k = -4L / \Delta$
    (`sub_eps_le_pinnedParabola_neg_four_mul_div`, `pinnedParabola_neg_four_mul_div_le_on_local`,
    `pinnedParabola_neg_four_mul_div_lt_outside`,
    `isLocalParaSolution_pinnedParabola_neg_four_mul_div`).
  - Uniform-partition correctness (`correctness_outer_loop` — Theorem 4) and unconditional
    envelope existence (`exists_uniform_paraEnvelope_of_lipschitzOnWith`).
  - Iterative outer-loop boundary shifting (`convexShift`, `outerNextRight`,
    `outerLoopSubdivision`, `outerLoopParabolas` — Method 2), uniform step-progress lower bound,
    finite termination (`correctness_method_outerLoop`), and end-to-end composition with
    `innerLoopRun` (`outerLoop_innerLoopRun_correctness`).
  - Binary-free quadratic epigraph relaxation for `UnivariateMINLP`
    (`UnivariateMINLP.isRelaxFeasible_paraEnvelope_iff`,
    `UnivariateMINLP.subdivision_para_minimizer_approx_and_lower_bound`) and concrete
    instantiation on `Real.sin` over `[0, π]` (`sin_uniform_paraEnvelope_on_zero_pi`,
    `sin_outerLoop_on_zero_pi`, `sin_minlp_para_relaxation_nonvacuous`).
