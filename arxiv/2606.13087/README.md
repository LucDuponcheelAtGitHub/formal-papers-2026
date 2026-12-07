# Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted N-Player Linear Quadratic Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chiara Cavalagli, Alberto Bemporad, and Mario Zanon, *Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted N-Player Linear Quadratic Games* (`arXiv:2606.13087v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source `LQ_N_player.tex` (`arXiv:2606.13087v1`, *Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted N-Player Linear Quadratic Games*, by Chiara Cavalagli, Alberto Bemporad, and Mario Zanon) during formalization, together with machine-checked counterexamples and amended formulations in `Papers/arxiv_2606_13087/`.

### 1. Inline Quadratic Typo Preceding Eq. (13)

- **Compiled location**: Section 3 (*The General Setting*), `LQ_N_player.tex` line 189 (prose immediately preceding Eq. (13)).
- **Note**: When squaring $h_i^-(k_i) + k_i = S^\star$, the prose writes
  $$\gamma k_i^2 (S^\star + a) + k_i \bigl(1 - (S^\star + a)^2\bigr) + \gamma \sigma_i (S^\star + a) = 0,$$
  omitting the discount factor $\gamma$ in front of $(S^\star + a)^2$ in the linear coefficient. The root formula in Eq. (13) uses the intended coefficient $\gamma(S^\star + a)^2 - 1$.
- **Lean counterexample**: `Papers.arxiv_2606_13087.line189PrintedQuadratic_ne_zero_witness` in [`Papers/arxiv_2606_13087/GeneralSetting.lean`](Papers/arxiv_2606_13087/GeneralSetting.lean) exhibits a two-player symmetric game with $(a, \gamma, \sigma) = (5/2, 4/5, 1)$ and a stable feedback Nash equilibrium $k^\star = (-1, -1)$ ($S^\star = -2$) at which the printed quadratic evaluates to $1/20 \neq 0$.
- **Formalized statement**: `Papers.arxiv_2606_13087.DiscountedLQGame.branchHMinus_add_eq_iff_hyperbolicRoot` in [`Papers/arxiv_2606_13087/GeneralSetting.lean`](Papers/arxiv_2606_13087/GeneralSetting.lean) uses the corrected quadratic $\gamma k_i^2 (S^\star + a) + k_i \bigl(1 - \gamma(S^\star + a)^2\bigr) + \gamma \sigma_i (S^\star + a) = 0$.

### 2. Printed Closed-Form Symmetric FNE in Theorem 4.1, Eq. (16)

- **Compiled location**: Section 4 (*The Symmetric Setting*), Theorem 4.1, Eq. (16) (`LQ_N_player.tex` lines 231–244).
- **Note**: For $N \ge 2$, the symmetric equilibrium cubic derived in Appendix A (`LQ_N_player.tex` lines 386–387) is
  $$N(N - 1)\gamma k^3 + (2N - 1)\gamma a k^2 + \bigl(a^2 \gamma - N \gamma \sigma - 1\bigr) k - a \gamma \sigma = 0.$$
  In Eq. (16), the printed depressed-cubic coefficients $p_N$, $q_N$, shift $U_N$, and radical $\Delta_N$ contain four algebraic errors:
  1. Denominators use $N^2 + N = N(N + 1)$ instead of $N(N - 1)$.
  2. The linear-in-$a$ numerator uses $2Na + a = (2N + 1)a$ instead of $(2N - 1)a$.
  3. The first term of $p_N$ has a negated sign and a $+N\gamma\sigma$ instead of $-N\gamma\sigma$ in the numerator.
  4. $\Delta_N$ is printed as $\sqrt{4p_N^3 + q_N^2}$ instead of $\sqrt{q_N^2 - 4p_N^3}$; in the three-real-root regime ($4p_N^3 - q_N^2 > 0$, $p_N > 0$), $4p_N^3 + q_N^2 > 0$ fails to select the complex conjugate cube roots needed for Cardano's formula.
- **Lean counterexample**: `Papers.arxiv_2606_13087.paperPrintedSymmGain_counterexample` in [`Papers/arxiv_2606_13087/SymmetricExistence.lean`](Papers/arxiv_2606_13087/SymmetricExistence.lean) proves that at the valid symmetric game $(N, a, \gamma, \sigma) = (3, 2, 1, 1)$, the printed formula `paperPrintedSymmGain` has nonzero imaginary part (and thus is not a real feedback gain).
- **Formalized statement**: `Papers.arxiv_2606_13087.symmCubicU`, `symmCubicP`, `symmCubicQ`, `symmCardanoGain`, `symmTrigGain`, `symmCardanoGain_eq_ofReal_symmTrigGain`, and `DiscountedLQGame.isStableFNE_const_symmTrigGain` in [`Papers/arxiv_2606_13087/SymmetricExistence.lean`](Papers/arxiv_2606_13087/SymmetricExistence.lean) formalize both the corrected complex Cardano expression and the equivalent real trigonometric Vieta formula, proving that it yields the unique symmetric stable FNE for every $N \ge 2$.

### 3. Unconditional Statement of Assumption 4.2

- **Compiled location**: Section 4 (*The Symmetric Setting*), Assumption 4.2 (`LQ_N_player.tex` lines 281–283).
- **Note**: Assumption 4.2 states unconditionally that for every $p \in [N - 1]$, the scalar equation $\Phi_p(k) = 0$ admits two admissible roots. In fact, $\Phi_p(k) = 0$ admits real roots if and only if the sign-adjusted critical value satisfies $\Phi_p(\bar{k}_p)\,\mathrm{sign}(-a) \ge 0$, with two distinct roots if and only if $\Phi_p(\bar{k}_p)\,\mathrm{sign}(-a) > 0$.
- **Lean counterexample**: `Papers.arxiv_2606_13087.assumption_phi_roots_not_universal` in [`Papers/arxiv_2606_13087/SymmetricRootTrichotomy.lean`](Papers/arxiv_2606_13087/SymmetricRootTrichotomy.lean) proves that for the symmetric game $(N, p, a, \gamma, \sigma) = (4, 2, 1, 1, 1)$, $\Phi_2(k) = 0$ has no nonzero real roots.
- **Formalized statement**: `Papers.arxiv_2606_13087.symmPhi_two_roots_of_crit_pos`, `symmPhi_one_root_of_crit_eq_zero`, and `symmPhi_no_roots_of_crit_neg` establish the exact root-count trichotomy, and `assumption_phi_roots_of_strict_bound` proves analytically that Assumption 4.2 holds whenever $|a| > \sqrt{\sigma}(N - 1) + \sqrt{\sigma + 1/\gamma}$ (`Papers/arxiv_2606_13087/SymmetricRootTrichotomy.lean`).

### 4. Non-Strict Inequality in Theorem 4.3, Eq. (22)

- **Compiled location**: Section 4 (*The Symmetric Setting*), Theorem 4.3 (`LQ_N_player.tex` lines 285–303), Eq. (22) (`LQ_N_player.tex` lines 298–302).
- **Note**: Eq. (22) states that the symmetric game admits the maximal number $2^N - 2$ of hyperbolic (non-symmetric) FNE if
  $$|a| \ge \sqrt{\sigma}(N - 1) + \sqrt{\sigma + \frac{1}{\gamma}},$$
  and claims this condition is also necessary when $N$ is even. At boundary equality $|a| = \sqrt{\sigma}(N - 1) + \sqrt{\sigma + 1/\gamma}$, the outer root at $k = -\mathrm{sign}(a)\sqrt{\sigma}$ satisfies $k^2 = \sigma$, so $k = \sigma / k$ and the resulting two-value assignment collapses to the constant symmetric FNE rather than a non-symmetric FNE. Consequently, at boundary equality every $N \ge 2$ admits strictly fewer than $2^N - 2$ non-symmetric FNE: specifically $0$ instead of $2$ when $N = 2$, and $2^{N-1} - 1$ instead of $2^N - 2$ when $N \ge 3$ is odd.
- **Lean counterexamples**:
  - `Papers.arxiv_2606_13087.eq_N_even_boundary_counterexample`, `nonSymm_isFNE_card_lt_max_at_boundary`, and `odd_N_boundary_half_multiplicity` in [`Papers/arxiv_2606_13087/SymmetricMultiplicity.lean`](Papers/arxiv_2606_13087/SymmetricMultiplicity.lean).
  - Rational counterexamples `eq23RationalTwoPlayerCounterexample` at $(N, a, \gamma, \sigma) = (2, 29/11, 121/203, 1)$ ($0$ non-symmetric FNE) and `eq23RationalThreePlayerCounterexample` at $(N, a, \gamma, \sigma) = (3, 40/11, 121/203, 1)$ ($3$ non-symmetric FNE instead of $6$) in [`Papers/arxiv_2606_13087/Benchmarks.lean`](Papers/arxiv_2606_13087/Benchmarks.lean).
- **Formalized statement**: Replacing $\ge$ with strict $>$ gives the exact sufficient condition for all $N \ge 2$ (`nonSymm_isFNE_card_eq_max_of_strict`, `nonSymm_isStableFNE_card_eq_max_of_strict`, `isStableFNE_card_eq_max_of_strict`) and the exact necessary and sufficient condition when $N$ is even (`nonSymm_isFNE_card_eq_max_iff_of_even`, `nonSymm_isStableFNE_card_eq_max_iff_of_even`) in [`Papers/arxiv_2606_13087/SymmetricMultiplicity.lean`](Papers/arxiv_2606_13087/SymmetricMultiplicity.lean).

### 5. Tangent and Boundary Multiplicity Cases in Theorem 4.3, Eqs. (20)–(21)

- **Compiled location**: Section 4 (*The Symmetric Setting*), Theorem 4.3 (`LQ_N_player.tex` lines 285–303), Eqs. (20)–(21) (`LQ_N_player.tex` lines 287–296).
- **Note**: Defining $\hat{p}$ via the non-strict condition $\Phi_{\hat{p}}(\bar{k}_{\hat{p}})\,\mathrm{sign}(-a) \ge 0$ in Eq. (21) attributes two roots to $p = \hat{p}$ in Eq. (20) even when $\Phi_{\hat{p}}(\bar{k}_{\hat{p}}) = 0$ (where $\Phi_{\hat{p}}(k) = 0$ has a single double root, contributing $\binom{N}{\hat{p}}$ rather than $2\binom{N}{\hat{p}}$ non-symmetric FNE) or when $|a| = \sqrt{\sigma}(N - 1) + \sqrt{\sigma + 1/\gamma}$ (where the root $-\mathrm{sign}(a)\sqrt{\sigma}$ collapses to the symmetric FNE).
- **Formalized statement**: `Papers.arxiv_2606_13087.nonSymm_isFNE_card_le` and `nonSymm_isStableFNE_card_le` prove that Eq. (20) is an exact upper bound for all parameters, while `nonSymm_isFNE_card_eq` and `nonSymm_isStableFNE_card_eq` prove exact equality away from tangent critical values and the symmetric collapse boundary (`Papers/arxiv_2606_13087/SymmetricMultiplicity.lean`).

## Source & Attribution

- **Title**: *Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted N-Player Linear Quadratic Games*
- **Author(s)**: Chiara Cavalagli, Alberto Bemporad, Mario Zanon
- **Copyright**: Copyright © 2026 Chiara Cavalagli, Alberto Bemporad, Mario Zanon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13087 (`arXiv:2606.13087v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2606_13087.lean`](Papers/arxiv_2606_13087/): Root module re-exporting the full formalization.
- [`Papers/arxiv_2606_13087/ProblemStatement.lean`](Papers/arxiv_2606_13087/ProblemStatement.lean) (Section 2): Discrete-time scalar discounted $N$-player LQ dynamics and quadratic stage costs (`DiscountedLQGame`, `openLoopTrajectory`, `feedbackRollout`), extended-real value functions (`valueFun`) with geometric-series convergence/divergence thresholds, feedback Nash equilibria (`IsFNE`), stable FNE (`IsStableFNE`), and first-order best-response polynomial characterization (`bestResponseFOC`, Proposition 2.2).
- [`Papers/arxiv_2606_13087/GeneralSetting.lean`](Papers/arxiv_2606_13087/GeneralSetting.lean) (Section 3): Best-response root factorization (`branchHMinus`, `branchHPlus`, Lemma 3.1), branch stability bounds and selection (`HasStabilizingWeights`, Proposition 3.2), optimal aggregate system (Proposition 3.3), hyperbolic root parameterization (`hyperbolicDiscr`, `hyperbolicRoot`, `canonAggregateMap`) underlying Algorithm 1, and a counterexample to the inline quadratic typo on line 189.
- [`Papers/arxiv_2606_13087/SymmetricExistence.lean`](Papers/arxiv_2606_13087/SymmetricExistence.lean) (Section 4 & Appendix A): Permutation invariance of symmetric games (`DiscountedLQGame.IsSymmetric`), cubic polynomial reduction (`symmCubic`), existence and uniqueness of the symmetric FNE for all $N \ge 1$ (`existsUnique_symm_isFNE`, `existsUnique_symm_isStableFNE`), repaired Cardano and trigonometric Vieta closed-form formulas for $N \ge 2$ (`symmCardanoGain`, `symmTrigGain`, Theorem 4.1), and a counterexample to the printed formula in Eq. (16).
- [`Papers/arxiv_2606_13087/SymmetricPhiAnalysis.lean`](Papers/arxiv_2606_13087/SymmetricPhiAnalysis.lean) (Section 4): Non-symmetric hyperbolic bipartition profiles (`IsNonSymmProfile`, `symmBranchProfile`), characteristic function $\Phi_p$ (`symmPhi`), shift and inversion symmetries, and the exact bijection between non-symmetric (stable) FNE and outer roots $\sqrt{\sigma_0} < |k|$ (`nonSymmFNEEquivOuterTriple`, `nonSymmStableFNEEquivOuterTriple`).
- [`Papers/arxiv_2606_13087/SymmetricRootTrichotomy.lean`](Papers/arxiv_2606_13087/SymmetricRootTrichotomy.lean) (Section 4): Positive-domain reduction (`symmPhiReduced`), strict convexity and unique active critical point (`symmPhiCritPt`), exact root-count trichotomy for $\Phi_p(k) = 0$, analytical proof of Assumption 4.2 under the strict active-pair bound (`assumption_phi_roots_of_strict_bound`), and a counterexample showing Assumption 4.2 fails unconditionally (`assumption_phi_roots_not_universal`).
- [`Papers/arxiv_2606_13087/SymmetricMultiplicity.lean`](Papers/arxiv_2606_13087/SymmetricMultiplicity.lean) (Section 4): Explicit `Fintype` cardinality formulas for non-symmetric and total (stable) FNE, upper bound $M$ (`paperMultiplicityFormula`) and exact equality away from tangent critical values and the symmetric collapse boundary, parity dichotomy for maximal multiplicity $2^N - 2$ (Theorem 4.3), and boundary equality counterexamples.
- [`Papers/arxiv_2606_13087/Benchmarks.lean`](Papers/arxiv_2606_13087/Benchmarks.lean) (Sections 3–5): Exact formalizations of the 7-player symmetric multiplicity tiers ($1, 15, 57, 127$), the 7-player multi-branch curve family (Figure 1), heterogeneous 7-player games (Figure 2), discount-factor stability sweeps and finite-cost non-stabilizing equilibria (Figure 3), rational boundary counterexamples to Eq. (22), and a multi-root branch witness for Algorithm 1.

## Scope

Every definition, theorem, and counterexample in this formalization is proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All mathematical definitions, propositions, theorems, and algorithmic characterizations in Sections 2–4 and Appendix A are formalized; the numerical parameter sweeps and plots of Section 5 (Figures 1–3) are represented by exact symbolic and rational benchmark theorems establishing the analytical phenomena illustrated in those figures.
