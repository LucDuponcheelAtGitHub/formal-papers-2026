# Understanding the Curse of Unrolling (`arXiv:2602.19733v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Understanding the Curse of Unrolling*
- **Author(s)**: Sheheryar Mehmood, Florian Knoll, Peter Ochs
- **Copyright**: Copyright © 2026 Sheheryar Mehmood, Florian Knoll, Peter Ochs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19733 (`arXiv:2602.19733v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three minor notational and boundary-term details in the compiled source of Sheheryar Mehmood,
Florian Knoll, and Peter Ochs, *Understanding the Curse of Unrolling* (`arXiv:2602.19733v1`,
`main.tex`), are recorded together with their Lean 4
counterexamples and repaired formulations under standard Lean axioms:

1. **Initial-iterate sensitivity term in forward/reverse AD equivalence (`main.tex:208`,
   `main.tex:234`, Remark 3)**:
   - *Source statement*: Given a smooth initialization $x^{(0)} : \mathcal{U} \to \mathcal{X}$
     (`main.tex:162, 189`) with $\dot X^{(0)}(u) := D x^{(0)}(u)$, `main.tex:208` and Remark 3
     (`main.tex:234`) write $D x^{(K)}(u) = \dot X^{(K)}(u) = \bar U_K^{(0)}(u)$, where
     $(\bar X_K^{(k)}, \bar U_K^{(k)})$ is generated backward from $(\bar X_K^{(K)}, \bar U_K^{(K)}) = (I, 0)$ via eq. (12).
   - *Mathematical note & counterexample*: Because eq. (12) accumulates only the
     explicit partial derivatives $C_k(u)$ for $0 \le k \le K - 1$ without multiplying
     $\bar X_K^{(0)}(u)$ by $D x^{(0)}(u)$, the identity $\dot X^{(K)}(u) = \bar U_K^{(0)}(u)$
     holds when $D x^{(0)}(u) = 0$ (such as a parameter-free cold start $x^{(0)}(u) = c$),
     whereas for general smooth initializations it omits the term $\bar X_K^{(0)}(u) D x^{(0)}(u)$.
     In `Papers.arxiv_2602_19733.errata_revJacPrm_zero_ne_fderiv_fpiIter`, on
     $\mathcal{X} = \mathcal{U} = \mathbb{R}$, $A(x, u) = \frac{1}{2} x$ and $x^{(0)}(u) = u$
     satisfy Assumptions 2.1 and 2.2 with $C^1$ initialization, yet at $K = 1, u = 0$,
     $D x^{(1)}(0) = \dot X^{(1)}(0) = \frac{1}{2} \ne 0 = \bar U_1^{(0)}(0)$.
   - *Repaired formulation*: `Papers.arxiv_2602_19733.fwdJac_eq_revJacPrm_add_comp` proves
     $\dot X^{(K)}(u) = \bar U_K^{(0)}(u) + \bar X_K^{(0)}(u) \dot X^{(0)}(u)$, specializing to
     `Papers.arxiv_2602_19733.fwdJac_eq_revJacPrm_of_zero` and
     `Papers.arxiv_2602_19733.fderiv_fpiIter_eq_revJacPrm_of_const` when $\dot X^{(0)}(u) = 0$.

2. **Late-start iteration count in truncated AD equivalence (`main.tex:347`, Section 4.1)**:
   - *Source statement*: For truncation after $T'$ idle iterations out of $K'$ total primal
     iterations (`main.tex:343` notes that late-started forward mode outputs $\dot X_{T'}^{(K' - T')}$),
     `main.tex:347` writes $\dot X_{T'}^{(K')} = \bar U_{K'}^{(T')}$ with superscript $K'$ instead
     of $K' - T'$.
   - *Mathematical note & counterexample*: For $0 \le T' \le K'$, $\bar U_{K'}^{(T')}(u)$
     differentiates the $K' - T'$ steps $T', \dots, K' - 1$, matching $\dot X_{T'}^{(K' - T')}(u)$
     (up to $\bar X_{K'}^{(T')}(u) \dot X^{(0)}(u)$) rather than $\dot X_{T'}^{(K')}(u)$ when
     $T' > 0$. In `Papers.arxiv_2602_19733.errata_fwdJacLate_K_ne_revJacPrm`, on
     $\mathcal{X} = \mathcal{U} = \mathbb{R}$ with $A(x, u) = \frac{1}{2} x + u$ and
     $x^{(0)}(u) = 0$, at $K' = 2, T' = 1, u = 0$ we obtain
     $\dot X_1^{(2 - 1)}(0) = \bar U_2^{(1)}(0) = 1 \ne \frac{3}{2} = \dot X_1^{(2)}(0)$.
   - *Repaired formulation*: `Papers.arxiv_2602_19733.fwdJacLate_eq_revJacPrm_add_comp` and
     `Papers.arxiv_2602_19733.fwdJacLate_eq_revJacPrm_of_zero` establish
     $\dot X_{T'}^{(K' - T')}(u) = \bar U_{K'}^{(T')}(u) + \bar X_{K'}^{(T')}(u) \dot X^{(0)}(u)$
     for all $T' \le K'$.

3. **State-adjoint superscript in Algorithm 1 reverse-mode loop (`main.tex:540-543`, Appendix B)**:
   - *Source statement*: In the backward loop `for k = K_r - 1 downto 0`, lines 541–542 read
     $\bar x_K^{(k)} \leftarrow \bar x_K^{(k)} B_k(u^{(r)})$ followed by
     $\bar u_K^{(k)} \leftarrow \bar u_K^{(k+1)} + \bar x_K^{(k)} C_k(u^{(r)})$.
   - *Mathematical note & counterexample*: Comparing with eq. (12) (`main.tex:204-205`),
     both right-hand sides reference the previous backward iterate $\bar x_K^{(k+1)}$ rather than
     $\bar x_K^{(k)}$. Evaluating $\bar u_K^{(k)}$ with the already-updated state adjoint
     $\bar x_K^{(k)} = \bar x_K^{(k+1)} B_k(u^{(r)})$ introduces an extra factor of
     $B_k(u^{(r)})$ in front of $C_k(u^{(r)})$. In
     `Papers.arxiv_2602_19733.errata_alg1_literal_sweep_ne_gradient`, on
     $\mathcal{X} = \mathcal{U} = \mathbb{R}$ with $A(x, u) = \frac{1}{2} x + u$, $\ell(x) = x$,
     $x_{\mathrm{init}} = 0$, and $K_r = 1$, the unrolled objective $\ell(x^{(1)}(u)) = u$ has
     gradient $1$ at $u = 0$, whereas the post-update sweep
     `Papers.arxiv_2602_19733.bilevelRevSweepLiteral` outputs $\frac{1}{2} \ne 1$.
   - *Repaired formulation*: `Papers.arxiv_2602_19733.bilevelRevSweep` uses the pre-update state
     adjoint $\bar x_K^{(k+1)}$ on both lines and satisfies
     `Papers.arxiv_2602_19733.bilevelRevSweep_eq_gradient_unrolled`, computing the exact gradient
     $\nabla_u (\ell \circ x^{(K_r)})(u)$ for every $K_r \in \mathbb{N}$.

## Mathematical Scope & Verification

All formalized definitions, lemmas, theorems, algorithms, and analytical examples in
`Papers/arxiv_2602_19733/` are proved in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external axiom assumptions or open-conjecture
hypotheses. The parametric fixed-point, implicit differentiation, and unrolling convergence results
generalize the Euclidean spaces of `arXiv:2602.19733v1` to arbitrary complete real normed spaces
(and real Hilbert spaces for gradient-based methods and bilevel adjoints).

Empirical benchmark plots and Monte Carlo median curves in Section 6 and Figures 3–14 of Appendix C
are numerical experiments rather than mathematical theorems; the underlying quadratic least-squares
problem, exact normal-equation solution, optimal vs. conservative step-size contraction rates in
Appendix C, ridge-regularized least-squares formulation from Figures 1–2, and explicit
two-dimensional Euclidean witnesses exhibiting both the forward-mode and reverse-mode curses of
unrolling, interior transient peaks, strict truncation gains, and warm-started bilevel sweeps are
formalized analytically in `LeastSquaresUnrolling.lean` and `CurseWitnesses.lean`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2602_19733` and are re-exported by
`Papers/arxiv_2602_19733.lean`:

- `Papers/arxiv_2602_19733/FixedPointIFT.lean`:
  - Assumption 2.1 (`IsC1Contraction`, `IsC1ContractionMap`), Remark 1(i)
    (`norm_partialFDerivX_le_of_isC1Contraction`), Neumann-series operator-norm bound
    (`norm_inverse_id_sub_le`), and Theorem 2 (`fixedPointMap`, `fixedPointMap_eq`,
    `eq_fixedPointMap_of_eq`, `contDiff_fixedPointMap`, `fderiv_fixedPointMap`, `fpiIter`,
    `itrErr_le`, `tendsto_fpiIter_fixedPointMap`).
  - Assumption 2.2 (`IsLipschitzDeriv`, `gammaBound`) and forward-mode, late-started forward-mode,
    and reverse-mode AD recursions and errors (`fwdJac`, `fwdJacLate`, `revJacVar`, `revJacPrm`,
    `fwdErr`, `fwdErrLate`, `revErr`).
- `Papers/arxiv_2602_19733/ConvergenceBounds.lean`:
  - Existential Theorem 2 (`exists_fixedPointMap_of_isC1ContractionMap`,
    `exists_fixedPointMap_with_rate_of_isC1ContractionMap`), forward-mode AD exactness
    (`contDiff_fpiIter`, `hasFDerivAt_fpiIter`, `fderiv_fpiIter_eq_fwdJac`), and Remark 3
    forward/reverse AD chain-rule duality (`fwdJacLate_eq_revJacPrm_add_comp`,
    `fwdJac_eq_revJacPrm_add_comp`, `fwdJacLate_eq_revJacPrm_of_zero`,
    `fderiv_fpiIter_eq_revJacPrm_of_const`).
  - Lemma 4 (`ad_err_bound_sum`, `ad_err_bound_linear`), Lemma 6 (`norm_fderiv_fixedPointMap_le`,
    `fderiv_fixedPointMap_fixed_eq`, `norm_iterJacobian_mismatch_le`), Theorem 7 (`fwdErr_le`,
    `tendsto_fwdJac_fderiv_fixedPointMap`), and Theorem 8 (`fwdErrLate_le`,
    `tendsto_fwdJacLate_fderiv_fixedPointMap`, `revErr_le`, `revErr_zero_le`).
- `Papers/arxiv_2602_19733/LocalConvergence.lean`:
  - Remark 1(i), Remark 5(i), and Remark 9(iii) local asymptotic convergence in a contraction
    basin (`tendsto_fpiIter_of_local`, `tendsto_fwdJacLate_of_local`, `tendsto_fwdJac_of_local`,
    `tendsto_revJacPrm_zero_of_local`) and under Gelfand spectral radius `< 1`
    (`tendsto_fpiIter_and_fwdJacLate_of_gelfandRadius_lt_one`).
- `Papers/arxiv_2602_19733/OptimalTruncation.lean`:
  - Extremal finite-horizon AD error indices and Remark 9 (`exists_max_fwdErr_index`,
    `exists_min_revErr_index`, `exists_revErr_le_fullSweep`), growth/decay and peak
    characterization of `curseFactor` (`curseFactor_mono_rho`, `curseFactor_le_peak`,
    `curseFactor_peak_mono`), and late-start attenuation and monotonicity of `adUpperBound`.
  - Computational budget reallocation and Example 10 (`unrollingCost_realloc_eq`,
    `reallocIdleIters_eq_sub`, `example_budget_reallocation`) and Lemma 11 & Remark 12
    (`truncationObj_eq_exp`, `hasDerivAt_truncationObj`, `hasDerivAt_deriv_truncationObj`,
    `convexOn_truncationObj`, `strictConvexOn_truncationObj`, `convexOn_optimalTruncation`,
    `strictConvexOn_optimalTruncation`, `existsUnique_min_optimalTruncation`,
    `truncationObj_min_le_floor`, `truncationObj_discrete_rounding_feasible`).
- `Papers/arxiv_2602_19733/GradientAndBilevel.lean`:
  - Remark 1(ii) (`gdUpdateMap`, `hbUpdateMap`, `hbUpdateMapL2`, `isC1Contraction_gdUpdateMap`,
    `isC1Contraction_gdUpdateMap_lt_two_div`, `not_isC1ContractionMap_hbUpdateMap`,
    `not_isC1ContractionMap_hbUpdateMapL2`) and Remark 5(ii) (`isLipschitzDeriv_gdUpdateMap`,
    `isLipschitzDeriv_hbUpdateMap`, `isLipschitzDeriv_hbUpdateMapL2`,
    `lipschitz_fderiv_gdUpdateMap`, `lipschitz_fderiv_hbUpdateMap`).
- `Papers/arxiv_2602_19733/HeavyBallSpectral.lean`:
  - Remark 1(ii) Heavy-ball state-Jacobian Gelfand spectral-radius and spectrum bounds `< 1`
    (`gelfandRadius_partialFDerivX_hbUpdateMapL2_eq`,
    `gelfandRadius_partialFDerivX_hbUpdateMap_le`, `heavyBall_spectralBound_lt_one`,
    `abs_lt_one_of_mem_spectrum_partialFDerivX_hbUpdateMap`,
    `heavyBall_optimal_spectralBound_lt_one`).
- `Papers/arxiv_2602_19733/BilevelWarmStart.lean`:
  - Bilevel objectives and hypergradients (`bilevelOuterObj`, `bilevelReducedObj`,
    `gradient_bilevelReducedObj`) and Algorithm 1 with inner residual stopping tolerance and
    warm-starting (`bilevelStopIter`, `itrErr_bilevelStopIter_le`,
    `bilevelStopIter_le_of_pow_le`, `bilevelStopIter_le_of_init_err`,
    `bilevelRevSweep_eq_gradient_unrolled`, `bilevelWarmStartRun`,
    `norm_bilevelWarmStartRun_snd_sub_fixedPointMap_le`,
    `bilevelWarmStartRun_next_init_err_le_step`).
- `Papers/arxiv_2602_19733/LeastSquaresUnrolling.lean`:
  - Fixed-budget truncation bridges (`fwdErrLate_realloc_le_truncationObj`,
    `revErr_realloc_le_truncationObj`), general two-argument bilevel chain rule
    (`fderiv_bilevelOuterObj`, `gradient_bilevelOuterObj`), and warm-starting as implicit truncation
    (`lipschitz_fixedPointMap`, `warmStart_init_err_le`, `warmStart_implicit_truncation_bound`,
    `fwdErr_warmStart_le_adUpperBound`, `norm_bilevelRevSweep_sub_hypergradient_le`).
  - Appendix C quadratic least-squares analysis (`leastSquaresObj`, `gradient_leastSquaresObj`,
    `isMinOn_leastSquaresObj_iff`, `fderiv_leastSquaresSol_b`, `pow_ceil_log_div_log_le`,
    `leastSquares_optimal_and_suboptimal_step`, `leastSquares_eigenvalues_step`) and Figures 1–2
    ridge-regularized least squares (`ridgeLeastSquaresObj`, `strongConvexOn_ridgeLeastSquaresObj`,
    `hasLipschitzGrad_ridgeLeastSquaresObj`).
- `Papers/arxiv_2602_19733/CurseWitnesses.lean`:
  - Concrete strongly convex witnesses on `EuclideanSpace ℝ (Fin 2)` verifying Heavy-ball spectral
    bounds (`heavyBall_spectralBound_curseWitnessObj`), forward/reverse curses of unrolling
    (`curse_of_unrolling_fin2_witness`), finite-horizon interior transient peaks and strict
    truncation gains (`curse_fin2_extremal_and_truncation_witness`), and warm-started bilevel
    unrolling (`bilevel_warmStart_fin2_witness`).
