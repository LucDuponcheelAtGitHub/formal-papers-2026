# Moment Generating Functions in Combinatorial Optimization: Bipartite Matching

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Johan Wästlund's paper *Moment generating functions in
combinatorial optimization: Bipartite matching* (`arXiv:2602.07563v1`). Every theorem, proposition,
lemma, worked example, and asymptotic limit in the paper is proved from standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms, and the three open
conjectures of Section 4.2 together with the proved implications among them are formalized on
canonical Mathlib probability and complex-analysis types.

## Formalization Notes

Two minor localized adjustments in intermediate steps were encountered while formalizing Johan
Wästlund's *Moment generating functions in combinatorial optimization: Bipartite matching*
(`arXiv:2602.07563v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Neither affects any main theorem or proposition of the paper.

### 1. Lemma 4 (Ghost Matching Locality, `Moments1.tex:5915`)

- **Source location**: Section 3.2, `Moments1.tex:5915`–`5917` (applied at `Moments1.tex:5955`).
- **Source wording**: Suppose that on vertex sets $A + g$ and $B$ with nonnegative edge costs, $M$
  is a ghost $k$-matching that is not of minimum cost. Lemma 4 asserts the existence of a strictly
  cheaper ghost $k$-matching $M'$ such that either (i) there is *exactly one* vertex in $A$ matched
  in $M'$ but not in $M$ and the ghost edges of $M'$ and $M$ coincide, or (ii) there is *exactly
  one* ghost edge in $M'$ not in $M$ and $M'$ and $M$ match the same vertices of $A$.
- **Note**: Cloning the ghost vertex $g$ into $n$ vertices $g_1, \dots, g_n$ (`Moments1.tex:5912`–`5913`)
  and applying ordinary locality (Lemma 2) produces a cheaper ghost $k$-matching $M'$ with at most
  one newly matched cloned vertex in $\{a_1, \dots, a_m, g_1, \dots, g_n\}$, meaning
  $$|(\mathrm{matchedOrdinary}(M') \setminus \mathrm{matchedOrdinary}(M))|
    + |(\mathrm{ghostEdgeSet}(M') \setminus \mathrm{ghostEdgeSet}(M))| \le 1$$
  rather than $= 1$. Equality $= 0$ occurs whenever $M$ matches the optimal subset of ordinary
  vertices in $A$ and the optimal set of ghost edges, yet pairs those already-matched ordinary
  vertices suboptimally among the remaining columns of $B$ (switching along an even alternating
  cycle on $A \cup B$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2602_07563.not_ghostLocality_literal_counterexample` (`GhostCombinatorics.lean`)
    constructs strictly positive edge costs on $A = B = \mathrm{Fin}\,2$ with unique minimum-cost
    ghost matchings of every cardinality $0 \le r \le 2$ for which a non-minimum ghost $2$-matching
    $M$ admits no cheaper ghost $2$-matching satisfying the literal $= 1$ disjunction.
  - `Papers.arxiv_2602_07563.exists_cheaper_isGhostKMatching_local` (`GhostCombinatorics.lean`)
    establishes the sharp $\le 1$ inequality for all nonnegative edge costs.
  - `Papers.arxiv_2602_07563.isMinGhostKMatching_iff_outsideMin` (`GhostCombinatorics.lean`)
    proves that the downstream optimality test in the proof of Lemma 6 (`Moments1.tex:5955`) holds
    unchanged, because any $= 0$ improvement uses only edges incident to already-matched vertices of
    $A$ and ghost edges of $M$, whose costs are conditioned on in steps 1 and 2 of Lemma 6.

### 2. Intermediate Polynomial Signs in the Proof of Proposition 15 (`Moments1.tex:6249`)

- **Source location**: Section 4.3, `Moments1.tex:6249`–`6263`.
- **Source wording**: The proof writes $F_{3,m,n}(t) = P(t) / Q(t)$ with cleared linear-factor
  denominator $Q(t) = (mn - 3t)((m - 1)n - 2t)(m(n - 1) - 2t)((m - 2)n - t)((m - 1)(n - 1) - t)(m(n - 2) - t)$
  (`Moments1.tex:6251`–`6252`) and expands the cubic terms of $P(t)$ (`Moments1.tex:6257`) and
  $P_J(t) = (mn - 2t)((m - 1)n - t)(m(n - 1) - t)$ (`Moments1.tex:6261`–`6262`) with $+ 2 t^3$.
- **Note**:
  1. Expanding the three negated-$t$ factors $(mn - 2t)((m - 1)n - t)(m(n - 1) - t)$ yields cubic
     term $(-2t)(-t)(-t) = -2 t^3$ (not $+ 2 t^3$), and the same $-2 t^3$ cubic term appears in
     $P(t)$, so the difference $P(t) - P_J(t) = -t^2$ (`|P(t) - P_J(t)| = |t|^2`, `Moments1.tex:6265`)
     is unaffected.
  2. At $t = 0$, the displayed six-factor product equals $m^3 n^3 (m - 1)^2 (n - 1)^2 (m - 2)(n - 2)$,
     whereas $P(0) = P_J(0) = m^2 n^2 (m - 1)(n - 1)$ and $F_{3,m,n}(0) = 1$, so clearing
     `defaultDenPoly 3 m n` to match $P(0)$ divides that product by $mn(m - 1)(n - 1)(m - 2)(n - 2)$.
- **Formalization**:
  - `Papers.arxiv_2602_07563.jansonNumPoly3_expanded`,
    `Papers.arxiv_2602_07563.numPoly3_sub_jansonNumPoly3`, and
    `Papers.arxiv_2602_07563.mgfRat_three_eq_div` (`ZeroFreeAsymptotics.lean`) record the exact
    polynomials `numPoly3`, `jansonNumPoly3`, and `denPoly3`.
  - Proposition 15 itself holds verbatim and unconditionally in
    `Papers.arxiv_2602_07563.mgfRat_three_zeroFree` and
    `Papers.arxiv_2602_07563.evalRatFunc_mgfRat_three_ne_zero` (`ZeroFreeAsymptotics.lean`).

## Source & Attribution

- **Title**: *Moment generating functions in combinatorial optimization: Bipartite matching*
- **Author(s)**: Johan Wästlund
- **Copyright**: Copyright © 2026 Johan Wästlund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07563 (`arXiv:2602.07563`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given an $m \times n$ complete bipartite graph $K_{m,n}$ with independent $\mathrm{Exp}(1)$ edge
costs and $k \le \min(m, n)$, let $C_{k,m,n}$ denote the minimum total cost of a $k$-edge matching
and $F_{k,m,n}(z) = \mathbb{E}[\exp(z C_{k,m,n})]$ its moment generating function. By adjoining a
ghost vertex $g$ incident to $B$ via independent $\mathrm{Exp}(h)$ edges (whose vertices in $B$ have
degree at most $1$ while $g$ may have arbitrary degree) and sending $h \to 0^+$, Wästlund derives a
closed system of algebraic recursions for the ghost generating functions $F_{k,m,n}^{(d)}(z)$.

This formalization establishes:

1. **Deterministic & Ghost-Extended Matching Combinatorics**: alternating-component switching,
   ordinary locality (Lemma 2), and ordinary nesting (Lemma 3);
   ghost-cloning locality (`≤ 1`, Lemma 4) with outside-column optimality characterization;
   ghost nesting (Lemma 5) and piecewise-linear dependence on the last ghost edge cost.
2. **Probabilistic Ghost Recursion (Lemma 1, Lemma 6, Lemma 7, and Theorem 8)**: product
   exponential measures, almost sure uniqueness of minimum-cost matchings, exponential
   minimum-competition identities, $1$-dimensional integration over $(g, b_n)$ (Lemma 1),
   conditional forward independence given matched vertices, ghost edges, and outside column minima
   (Lemma 6),
   finite-$h$ and $h \to 0^+$ independence recursions (Lemma 7),
   and convergence as $h \to 0^+$ to the rational recursion of Theorem 8, plus transpose symmetry
   $F_{k,m,n} = F_{k,n,m}$.
3. **Holomorphic Continuation, Exact Domain & Polynomial Degrees (Proposition 9)**: equality of
   `complexMGF k m n z` and `evalRatFunc (mgfRat k m n) z` on the open half-plane
   $\mathrm{Re}(z) < mn / k$, exact exponential-integrability domain
   $\mathcal{D}_{C_{k,m,n}} = (-\infty, mn / k)$, and exact polynomial degrees
   $\deg P = \binom{k}{2}$ and $\deg Q = \binom{k+1}{2}$ via order-statistic MGF bounds as
   $t \to -\infty$.
4. **Worked Examples, Cumulants & Large-$n$ Variance Limit**: closed-form Coppersmith–Sorkin and
   Parisi expectation formulas (Equation (3)), finite-$n$ second cumulant formula, complete
   $3 \times 3$ generating functions, probability density `density333`, pushforward measure
   identification `map_matchingCostRV_three_eq_withDensity`, cumulants $49/36$, $73/144$,
   $8185/23328$, the non-integer cancellation $F_{3,3,10/3}^{(0)}$, and the large-$n$ limits
   $\mathbb{E}[C_n] \to \pi^2/6$, $n\,\mathrm{Var}(C_n) \to 4\zeta(2) - 4\zeta(3)$ (Equation (2)),
   and $C_n \xrightarrow{\mathbb{P}} \pi^2/6$ (Equation (1)).
5. **Marcinkiewicz's Theorem, Janson's Higher-Cumulant CLT & Zero-Free Disks (Conjectures 10–12,
   Propositions 13–16)**: full proof from scratch of Marcinkiewicz's polynomial-CGF theorem and
   Janson's (1988) higher-cumulant central limit theorem, Dirichlet-approximation proof of
   Proposition 13 ($\text{Conjecture 10} \Rightarrow \text{Conjecture 11}$), proof of Proposition 14
   ($\text{Conjecture 11} \Rightarrow \text{Conjecture 12}$), unconditional Rouché proof of
   Proposition 15 ($k \le 3$ zero-free disk), unconditional proof of Proposition 16 (finitely many
   counterexamples $(m, n)$ for every fixed $k$), and unconditional positivity of all cumulants for
   $k \in \{1, 2\}$.

## Module Structure

- `Papers/arxiv_2602_07563.lean`: top-level re-export module for `Papers.arxiv_2602_07563`.
- `Papers/arxiv_2602_07563/Combinatorics.lean`: ordinary and ghost $k$-matchings, `SimpleGraph`
  bridge, $n!$ perfect matchings, Lemma 2 (ordinary matching locality), and Lemma 3 (ordinary
  matching nesting).
- `Papers/arxiv_2602_07563/GhostCombinatorics.lean`: ghost-cloning reduction, sharp Lemma 4
  (ghost locality with counterexample to literal `= 1`), outside-column optimality,
  Lemma 5 (ghost nesting), and piecewise-linear cost in the last ghost edge.
- `Papers/arxiv_2602_07563/ExponentialModel.lean`: `edgeCostMeasure`, `ghostCostMeasure`, bridges to
  `PaperLib.Probability.RandomAssignment.Basic`, `matchingCostRV`, `complexMGF`, a.s. uniqueness,
  and column-permutation symmetry.
- `Papers/arxiv_2602_07563/ExponentialBounds.lean`: conditioning on the winning index and minimum
  value of independent exponentials, diagonal lower MGF bound, $k$-th order statistic upper MGF
  bound, and blow-up at the main pole $t = mn / k$.
- `Papers/arxiv_2602_07563/RationalRecursion.lean`: algebraic rational ghost functions `ghostRat`
  and `mgfRat` over $\mathbb{C}(X)$, triangular clearing polynomials `unreducedNumPoly` and
  `defaultDenPoly`, and pole location $\ge mn / k$.
- `Papers/arxiv_2602_07563/RationalCumulants.lean`: Taylor-coefficient recursions at $t = 0$ and
  exact finite-$n$ closed forms for `ratFirstCumulant` and `ratSecondCumulant`.
- `Papers/arxiv_2602_07563/ExampleThree.lean`: all eight $3 \times 3$ ghost generating functions,
  `mgfRat_three_three_three`, `density333` nonnegativity and Laplace transform, cumulants $49/36$,
  $73/144$, $8185/23328$, and $F_{3,3,10/3}^{(0)}$ denominator cancellation.
- `Papers/arxiv_2602_07563/VarianceLimit.lean`: Riemann zeta evaluations, Euler–Maclaurin harmonic
  estimates, dilogarithm / trilogarithm improper integrals, and
  $n\,\kappa_2(C_n) \to 4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3) > 0$.
- `Papers/arxiv_2602_07563/Marcinkiewicz.lean`: rational-MGF cumulant formula in terms of zeros and
  poles, simultaneous-Dirichlet proof of `prop_nonneg_cumulants_zeroFree`, quantitative zero-free
  cumulant bounds, and Marcinkiewicz's polynomial-CGF theorem.
- `Papers/arxiv_2602_07563/JansonCLT.lean`: Janson's (1988) higher-cumulant central limit theorem
  and the exponential comparison sum `expSumRV`.
- `Papers/arxiv_2602_07563/ZeroFreeAsymptotics.lean`: Janson's rational function `jansonRat`,
  $k = 1, 2$ identities, Rouché proof of Proposition 15 (`mgfRat_three_zeroFree`), rescaled
  triangular polynomial limits, root clustering, and fixed-$k$ finiteness core.
- `Papers/arxiv_2602_07563/ProbabilisticProof.lean`: Section 3.1 integration by parts over $(g, b_n)$,
  Lemma 1 (integration over the last ghost edge), and the $d = 0$ recursion.
- `Papers/arxiv_2602_07563/ForwardIndependence.lean`: Section 3.3 cell conditioning,
  Lemma 6 (forward ghost probabilities and conditional independence),
  and Lemma 7 (finite-$h$ and $h \to 0^+$ independence recursion).
- `Papers/arxiv_2602_07563/IndependenceRecursion.lean`: Section 3.4 $2 \times 2$ adjacent-$d$ linear
  system as $h \to 0^+$, Theorem 8 (main ghost generating function recursion), identification of
  `complexMGF` with `mgfRat` on $\mathrm{Re}(z) \le 0$, and transpose symmetry `mgfRat_swap`.
- `Papers/arxiv_2602_07563/PolynomialDegrees.lean`: holomorphic continuation of `complexMGF` and
  exact domain `integrableExpSet = (-∞, mn / k)`, Proposition 9 (polynomial degrees),
  probabilistic Coppersmith–Sorkin / Parisi / variance / third-cumulant identities, and $C_{3,3,3}$
  probability density law `map_matchingCostRV_three_eq_withDensity`.
- `Papers/arxiv_2602_07563/ConjecturesAndScaling.lean`: probabilistic $\zeta(2)$ and variance
  limits, convergence in probability $C_n \xrightarrow{\mathbb{P}} \pi^2/6$, rescaled matching cost
  `rescaledMatchingCostRV`, unconditional cumulant positivity for $k \in \{1, 2\}$, Open
  Conjectures 10–12, Propositions 13–16, and `concrete_three_by_three_joint_witness`.

## Source-to-Lean Correspondence

| Paper Reference | Mathematical Content | Lean Declarations |
|:--- |:--- |:--- |
| §1.1–1.2 Equations (1) and (3) | $\mathbb{E}[C_n] = \sum_{i=1}^n i^{-2} \to \pi^2/6$ & $C_n \xrightarrow{\mathbb{P}} \pi^2/6$ | `Papers.arxiv_2602_07563.integral_matchingCostRV_diag_eq_parisi`, `Papers.arxiv_2602_07563.tendsto_integral_matchingCostRV_diag_atTop`, `Papers.arxiv_2602_07563.tendsto_measure_abs_matchingCostRV_sub_pi_sq_div_six` |
| §1.1 Equation (2) | $n\,\mathrm{Var}(C_n) \to 4\zeta(2) - 4\zeta(3) > 0$ | `Papers.arxiv_2602_07563.tendsto_mul_variance_matchingCostRV_diag_atTop_zeta`, `Papers.arxiv_2602_07563.asymptoticMatchingVariance_pos` |
| §1.3–1.4 Rescaled cost | Rescaled $\tilde{C}_n$, MGF, cumulants, $S_n$ comparison | `Papers.arxiv_2602_07563.rescaledMatchingCostRV`, `Papers.arxiv_2602_07563.mgf_rescaledMatchingCostRV`, `Papers.arxiv_2602_07563.tendsto_cumulant_one_rescaledMatchingCostRV`, `Papers.arxiv_2602_07563.tendsto_cumulant_two_rescaledMatchingCostRV`, `Papers.arxiv_2602_07563.mgf_expSumRV`, `Papers.arxiv_2602_07563.cumulant_expSumRV` |
| §2.1 $3 \times 3$ MGF and density | $F_{3,3,3}(t)$, density $f_{3,3,3}^{(0)}(x)$, law, cumulants | `Papers.arxiv_2602_07563.mgfRat_three_three_three`, `Papers.arxiv_2602_07563.density333_nonneg`, `Papers.arxiv_2602_07563.map_matchingCostRV_three_eq_withDensity`, `Papers.arxiv_2602_07563.integral_matchingCostRV_three_three_three`, `Papers.arxiv_2602_07563.variance_matchingCostRV_three_three_three`, `Papers.arxiv_2602_07563.cumulant_three_matchingCostRV_three_three_three`, `Papers.arxiv_2602_07563.cumulant_matchingCostRV_three_eq`, `Papers.arxiv_2602_07563.tendsto_scaled_cumulant_matchingCostRV_three` |
| §2.2 Coppersmith–Sorkin formula | $\mathbb{E}[C_{k,m,n}]$ & finite-$n$ variance formula | `Papers.arxiv_2602_07563.integral_matchingCostRV_eq_coppersmithSorkin`, `Papers.arxiv_2602_07563.variance_matchingCostRV_eq_ratSecondCumulant`, `Papers.arxiv_2602_07563.ratSecondCumulant_eq` |
| §3.1 Lemma 1 | Integration over $(g, b_n)$ & $d = 0$ recursion | `Papers.arxiv_2602_07563.mixedGhostExpectation_eq_finite_h`, `Papers.arxiv_2602_07563.tendsto_mixedGhostExpectation_div_pow`, `Papers.arxiv_2602_07563.complexMGF_eq_recursion_zero` |
| §3.2 Lemma 2 | Ordinary matching locality | `Papers.arxiv_2602_07563.exists_cheaper_isBipartiteKMatching_local` |
| §3.2 Lemma 3 | Ordinary matching nesting | `Papers.arxiv_2602_07563.exists_minCost_isBipartiteKMatching_nesting` |
| §3.2 Lemma 4 | Ghost locality (`≤ 1` + literal counterexample + outside-min test) | `Papers.arxiv_2602_07563.exists_cheaper_isGhostKMatching_local`, `Papers.arxiv_2602_07563.not_ghostLocality_literal_counterexample`, `Papers.arxiv_2602_07563.isMinGhostKMatching_iff_outsideMin` |
| §3.2 Lemma 5 | Ghost matching nesting | `Papers.arxiv_2602_07563.exists_minCost_isGhostKMatching_nesting`, `Papers.arxiv_2602_07563.ghostNesting_of_unique_min` |
| §3.3 Lemma 6 | Forward ghost probabilities & conditional independence | `Papers.arxiv_2602_07563.forward_cond_prob_ghost_succ`, `Papers.arxiv_2602_07563.forward_cond_prob_unmatched_matched`, `Papers.arxiv_2602_07563.forward_cond_indepFun_cost_newGhost` |
| §3.3 Lemma 7 | Finite-$h$ & $h \to 0^+$ independence recursion | `Papers.arxiv_2602_07563.ghostExpectation_eq_finite_h`, `Papers.arxiv_2602_07563.tendsto_ghostExpectation_div_pow_of_mixed` |
| §3.4 Theorem 8 | Main ghost generating function recursion & MGF rationality | `Papers.arxiv_2602_07563.probGhostGF_recursion_zero`, `Papers.arxiv_2602_07563.probGhostGF_recursion_pos`, `Papers.arxiv_2602_07563.ghostRat_zero_right`, `Papers.arxiv_2602_07563.ghostRat_pos_right`, `Papers.arxiv_2602_07563.complexMGF_eq_evalRatFunc_mgfRat`, `Papers.arxiv_2602_07563.integrableExpSet_matchingCostRV_eq_Iio` |
| §4.1 Proposition 9 | $\deg P = \binom{k}{2}$, $\deg Q = \binom{k+1}{2}$, & $F_{3,3,10/3}^{(0)}$ cancellation | `Papers.arxiv_2602_07563.prop_polynomialDegrees`, `Papers.arxiv_2602_07563.natDegree_unreducedNumPoly`, `Papers.arxiv_2602_07563.natDegree_defaultDenPoly`, `Papers.arxiv_2602_07563.ghostRat_three_three_ten_thirds_zero`, `Papers.arxiv_2602_07563.natDegree_denom_ghostRat_three_three_ten_thirds` |
| §4.2 Conjectures 10, 11, 12 | Open conjectures (positive cumulants, zero-free disk, Gaussian CLT) & $k \in \{1, 2\}$ cumulant positivity | `Papers.arxiv_2602_07563.PositiveCumulantsConjecture`, `Papers.arxiv_2602_07563.ZeroFreeDiskConjecture`, `Papers.arxiv_2602_07563.RescaledMatchingCLTConjecture`, `Papers.arxiv_2602_07563.rescaledMatchingCLTConjecture_iff_meanCentered`, `Papers.arxiv_2602_07563.cumulant_matchingCostRV_one_pos`, `Papers.arxiv_2602_07563.cumulant_matchingCostRV_two_pos` |
| §4.2 Proposition 13 | Nonnegative cumulants imply zero-free disk ($\text{Conj.\ 10} \Rightarrow \text{Conj.\ 11}$) | `Papers.arxiv_2602_07563.prop_nonneg_cumulants_zeroFree`, `Papers.arxiv_2602_07563.isZeroFreeOnMainDisk_of_nonneg_cumulants`, `Papers.arxiv_2602_07563.positiveCumulantsConjecture_imp_zeroFreeDiskConjecture` |
| §4.2 Proposition 14 | Zero-free disk implies Gaussian CLT ($\text{Conj.\ 11} \Rightarrow \text{Conj.\ 12}$) via Janson & Marcinkiewicz | `Papers.arxiv_2602_07563.marcinkiewicz_poly_cgf`, `Papers.arxiv_2602_07563.janson_higher_cumulant_clt`, `Papers.arxiv_2602_07563.clt_of_isZeroFreeOnMainDisk_diag`, `Papers.arxiv_2602_07563.zeroFreeDiskConjecture_imp_rescaledMatchingCLTConjecture` |
| §4.3 Proposition 15 | Zero-free closed disk $|z| \le mn / 3$ for $k = 3$ (and all $k \le 3$) | `Papers.arxiv_2602_07563.mgfRat_three_zeroFree`, `Papers.arxiv_2602_07563.evalRatFunc_mgfRat_three_ne_zero`, `Papers.arxiv_2602_07563.isZeroFreeOnMainDisk_of_le_three` |
| §4.4 Proposition 16 | Rescaled polynomial limits, root clustering, & finiteness of counterexamples for fixed $k$ | `Papers.arxiv_2602_07563.tendsto_rescaledDenPoly_coeff`, `Papers.arxiv_2602_07563.tendsto_normalizedRescaledNumPoly_coeff`, `Papers.arxiv_2602_07563.rootMultiplicity_jointLimitNumPoly`, `Papers.arxiv_2602_07563.root_clustering_joint`, `Papers.arxiv_2602_07563.finite_pairs_with_zero_in_closedDisk`, `Papers.arxiv_2602_07563.finite_counterexamples_isZeroFreeOnMainDisk` |
