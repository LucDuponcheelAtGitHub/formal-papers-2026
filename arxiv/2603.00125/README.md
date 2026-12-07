# KKT Conditions for Optimization with Generalized Invex Fuzzy Functions (`arXiv:2603.00125v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2603.00125v1` (*KKT conditions for optimization with generalized
invex fuzzy functions*, Ville Rinne, Yury Nikulin, Marko M. Mäkelä), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom or external axioms.

## Formalization Notes

The following statement discrepancies and typographical notes in `arXiv:2603.00125v1`
(`paper1__1___1_.tex`) were identified during formalization in
Lean 4. Each discrepancy is accompanied by a machine-checked witness on the canonical Euclidean,
Clarke-subdifferential, and fuzzy-interval carriers in
`Papers/arxiv_2603_00125/ErrataCounterexamples.lean` and
`Papers/arxiv_2603_00125/GeneralizedVectorInvexExamples.lean`.

### 1. Subgradient Quantifier in Nonsmooth Pseudoinvexity

- **Source location**: `arXiv:2603.00125v1`, Section 3, Definition `\label{def:PInvex}`
  (`paper1__1___1_.tex`, lines 325–333), and Section 4.4, Definition `\label{q}`
  (`paper1__1___1_.tex`, lines 587–591).
- **Note**: Definition `\label{def:PInvex}` writes *"there exists $\xi \in \partial_C f(u)$
  with the implication $\xi^T \eta(x; u) \ge 0 \implies f(x) \ge f(u)$ (equivalently:
  $f^\circ(u; \eta(x; u)) \ge 0$)"*, and Definition `\label{q}` similarly writes *"there exists
  $\xi_i \in \partial_C f_i(u)$ such that the implication $\sum_{i=1}^p \xi_i^T \eta(x; u) \ge 0
  \implies \sum_{i=1}^p \beta_i(x; u)[f_i(x) - f_i(u)] \ge 0$ holds"*. Since
  $f^\circ(u; d) = \max_{\xi \in \partial_C f(u)} \xi^T d$, the Clarke directional-derivative
  formulation $f^\circ(u; \eta(x; u)) \ge 0 \implies f(x) \ge f(u)$ (Reiland 1990, p. 438;
  Mishra and Giorgi 2008) is equivalent to $(\exists \xi \in \partial_C f(u),\;
  \xi^T \eta(x; u) \ge 0) \implies f(x) \ge f(u)$, that is, **for every**
  $\xi \in \partial_C f(u)$, $\xi^T \eta(x; u) \ge 0 \implies f(x) \ge f(u)$. Moreover, the proofs
  of Theorems `\label{4.3.1}`, and `\label{pseudoquasi}` apply the implication to
  arbitrary KKT subgradients $\xi_L \in \partial_C f^L(u, \alpha)$ and
  $\xi_R \in \partial_C f^R(u, \alpha)$.
- **Counterexample to the literal existential reading**: On $X_0 = \mathbb{R}$, the globally
  Lipschitz function $f(x) = -|x|$ satisfies $\partial_C f(0) = [-1, 1] \ni 0$, and with
  $\eta(x; u) = -1$ for $u < 0$ and $+1$ for $u \ge 0$, every pair $(x, u)$ admits some
  $\xi \in \partial_C f(u)$ with $\xi \eta(x; u) = -1 < 0$ (making the existential implication
  vacuously true), yet $u = 0$ is the strict global maximizer of $f$ rather than a minimizer or
  weakly $\tilde f$-nondominated solution (`negAbs1D_erratum_counterexample`).
- **Formalization**: `IsPseudoinvexAtWRT` and `IsVPseudoinvexAtWRT` adopt the universal quantifier
  $\forall \xi \in \partial_C f(u)$, proved equivalent to the Clarke directional-derivative
  condition in `isPseudoinvexAtWRT_iff_clarkeDirDeriv`.

### 2. Nonzero Weight Vector in Nonnegative Scalarization

- **Source location**: `arXiv:2603.00125v1`, Section 4.1, Theorem `\label{sufnecpar_convex}`
  (`paper1__1___1_.tex`, lines 384–403), and Section 5.2, Proposition
  `\label{prop:scalarToParetoFixed}`(1) (`paper1__1___1_.tex`, lines 989–991).
- **Note**: The statement of Theorem `\label{sufnecpar_convex}` writes
  $\lambda \in \mathbb{R}^p_{\ge 0}$ (without excluding $\lambda = 0$ or $p = 0$), although its
  proof explicitly specifies $\lambda \in \mathbb{R}^p_{\ge 0} \setminus \{0\}$ on lines 421 and
  431. Likewise, Proposition `\label{prop:scalarToParetoFixed}`(1) writes
  $\lambda(\alpha) \in [0, 1]^2$ without excluding $\lambda(\alpha) = (0, 0)$.
- **Counterexample at $\lambda = 0$**: On $X = \mathbb{R}$ with convex objective
  $F(x) = (x, x)$ (and crisp fuzzy objective $\widetilde f(x) = (x, x, x)$) and $\lambda = (0, 0)$,
  $u = 1$ minimizes $\sum_i \lambda_i f_i \equiv 0$ on $X$, whereas $x = 0 \in X$ satisfies
  $0 < 1$ in every component (`zero_weight_scalarization_counterexample`).
- **Formalization**: `isWeaklyEfficient_iff_exists_nonneg_ne_zero_isMinOn_weightedObj` and
  `isWeaklyEfficient_vmpAlpha_of_isMinOn_scalarized` include `lam ≠ 0` (and `[NeZero p]`).

### 3. Componentwise Pseudoinvexity vs. $V$-Invexity in the Nonsmooth Setting

- **Source location**: `arXiv:2603.00125v1`, Section 4.4, Corollary `\label{pseudoisV}`
  (`paper1__1___1_.tex`, lines 602–608).
- **Note**: Corollary `\label{pseudoisV}` states that if each LLC component
  $f_i : X_0 \to \mathbb{R}$ ($i = 1, \dots, p$) is pseudoinvex with respect to the same kernel
  $\eta$, then $F = (f_1, \dots, f_p)^T$ is $V$-invex; line 607 assumes each $f_i$ is invex with
  respect to a positive scalar multiple $\beta_i(x; u) \eta(x; u)$ of that same $\eta$. In the
  nonsmooth LLC setting, a flat global-minimum region can coexist with a nonsmooth Clarke
  subdifferential interval at the boundary, preventing any common direction $\tilde\eta(x; u)$ from
  simultaneously strictly decreasing one component and staying nonpositive against all Clarke
  subgradients of an equal-value component.
- **Counterexample**: On the open set $X_0 = \mathbb{R}^2$, the locally Lipschitz pair
  $f_1(x_1, x_2) = -x_1$ and $f_2(x_1, x_2) = \max(0, x_1(1 - x_2))$ is componentwise pseudoinvex
  on $\mathbb{R}^2$ with respect to a common kernel $\eta$, yet $F = (f_1, f_2)$ is not $V$-invex
  on $\mathbb{R}^2$: at $u = (0, 0)$ and $x = (1, 2)$, $(-1, 0) \in \partial_C f_1(0, 0)$ with
  $f_1(x) - f_1(u) = -1 < 0$ requires $\tilde\eta_1(x; 0) > 0$, while
  $(1, 0) \in \partial_C f_2(0, 0)$ with $f_2(x) - f_2(u) = 0$ requires $\tilde\eta_1(x; 0) \le 0$
  (`vectorPseudoinvex_not_vInvex_counterexample`).
- **Formalization**: `GeneralizedVectorInvex.lean` proves $V$-invexity both under the scaled-invex
  condition used on line 607 and under strict componentwise pseudoinvexity
  (`IsStrictlyPseudoinvexOnWRT`), while `IsPseudoinvexOn.isInvexOn` in `ScalarInvexExamples.lean`
  proves the scalar ($p = 1$) implication noted on line 346.

### 4. Quantifier Order Between $\tilde f$-Nondominance and Levelwise Pareto Optimality

- **Source location**: `arXiv:2603.00125v1`, Section 5.2, Proposition `\label{prop:weakFtoWeakPareto}`
  (`paper1__1___1_.tex`, lines 960–963).
- **Note**: Proposition `\label{prop:weakFtoWeakPareto}` claims that if $u \in X$ is a
  (weakly) $\tilde f$-nondominated solution of the FOP, then $u$ is (weakly) Pareto optimal for
  $\mathrm{VMP}_\alpha$ for *any* $\alpha \in [0, 1]$. By definition (`paper1__1___1_.tex`,
  lines 888–915), $\tilde f$-nondominance rules out a single $x \in X$ that dominates $u$ across
  *all* $\alpha \in [0, 1]$ ($\forall x \in X, \exists \alpha \in [0, 1], \dots$), which does not
  imply $\forall \alpha \in [0, 1], \forall x \in X, \dots$ when endpoint orderings vary across
  $\alpha$.
- **Counterexample**: On $X = [0, 1] \subseteq \mathbb{R}$ with the triangular fuzzy objective
  $\widetilde f(x) = (-x, x, 2 - x)$, whose $\alpha$-cut endpoints are
  $f^L(x, \alpha) = (2\alpha - 1)x$ and $f^R(x, \alpha) = 2(1 - \alpha) + (2\alpha - 1)x$, the
  feasible point $u = 1/2$ is both $\tilde f$-nondominated and weakly $\tilde f$-nondominated, yet
  at $\alpha = 0$ the point $x = 1 \in X$ satisfies $f^L(1, 0) = -1 < -1/2 = f^L(1/2, 0)$ and
  $f^R(1, 0) = 1 < 3/2 = f^R(1/2, 0)$, so $u = 1/2$ is neither Pareto optimal nor weakly Pareto
  optimal for $\mathrm{VMP}_0$ (`fNondominated_not_forall_alpha_efficient_counterexample`).
- **Formalization**: `FuzzyOptimization.lean` proves both the valid pointwise-in-$x$ level
  non-dominance characterizations (`FuzzyOptProblem.IsFNondominated.exists_alpha_not_dominates` and
  `FuzzyOptProblem.IsWeaklyFNondominated.exists_alpha_not_stronglyDominates`) and uniform
  levelwise efficiency under $\alpha$-comonotone endpoints
  (`FuzzyOptProblem.IsFNondominated.isEfficient_vmpAlpha_of_comonotone`).

### 5. Equality-Constraint Multiplier Signs in Section 6 KKT Theorems

- **Source location**: `arXiv:2603.00125v1`, Section 6, Theorems `\label{thm:Ant37}`
  (`paper1__1___1_.tex`, lines 1035–1058), `\label{thm:Ant38}` (lines 1059–1083),
  `\label{pseudoquasi}` (lines 1238–1243), and `\label{Vinvquas}` (lines 1266–1273).
- **Note**: Whereas Theorems `\label{4.3.1}` and `\label{4.3.3}` impose $V$-quasiinvexity on
  the multiplier-weighted equality tuple $(\vartheta_1(\alpha) h_1, \dots,
  \vartheta_r(\alpha) h_r)$, Theorems `\label{thm:Ant37}`, and `\label{Vinvquas}` allow arbitrary-sign multipliers
  $\vartheta(\alpha) \in \mathbb{R}^r$ while stating invexity or quasiinvexity on the unweighted
  functions $h_k$ (and line 1272 prints $g_j(u)$ for $g_j(x)$). As reflected on proof lines 1254
  and 1284 (which invoke $\vartheta_k(\alpha) h_k(x) = \vartheta_k(\alpha) h_k(u) = 0$) and in
  Antczak (2023, Theorems 37–38), negative multipliers $\vartheta_k(\alpha) < 0$ require
  invexity/quasiinvexity of $\vartheta_k(\alpha) h_k$ (equivalently $-h_k$ when
  $\vartheta_k(\alpha) < 0$).
- **Counterexample**: On $\mathbb{R}$ with $m = 0, r = 1$, crisp linear objective
  $\widetilde f(x) = (x, x, x)$, and convex Lipschitz equality constraint
  $h_1(x) = \max(0, x) + \max(0, -x - 1)$ ($X = [-1, 0]$), all of $f^L, f^R,$ and $h_1$ are convex
  (hence invex, pseudoinvex, and quasiinvex with respect to $\eta(x; u) = x - u$), and at $u = 0$
  with $\lambda_1 = \lambda_2 = 1/2$ and $\vartheta_1 = -1$ the Clarke KKT inclusion
  $0 \in \{1\} + (-1)[0, 1] = [0, 1]$ holds for every $\alpha \in [0, 1]$, yet $x = -1 \in X$
  strictly dominates $u = 0$ at every $\alpha \in [0, 1]$ (`eqSign_kkt_counterexample`).
- **Formalization**: `KKTConditions.lean` states the equality-constraint hypothesis on
  $\vartheta_k(\alpha) h_k$ (matching Theorems `\label{4.3.1}`–`\label{4.3.3}` and Antczak 2023)
  and provides inequality-constrained ($r = 0$) specializations.

### 6. Minor Notes in Prose and Worked Examples (`arXiv:2603.00125v1`)

- **`arXiv:2603.00125v1`, Section 3, line 168**: Convexity corresponds to $\eta(x; u) = x - u$
  (`isInvexOn_of_convexOn_univ`, consistent with Section 4 examples on lines 631, 637, and 641)
  rather than $u - x$ (`not_isInvexAtWRT_sq_revSub`).
- **`arXiv:2603.00125v1`, Section 4.4, lines 645 and 663–679**: In the first Bhatia–Garg example
  (line 645), the piecewise formulas on lines 646–652 and the evaluation at $x = -\sqrt{1/3}$ on
  line 655 use the interval $[-1, 1]$ rather than $[0, 1]$. In the companion example
  (lines 663–679), lines 675–678 verify that the fixed choice $\beta_1(x, u) = x^2 + 1,
  \beta_2(x, u) = u^2 + 1$ violates the $V$-pseudoinvex inequality at $u = 0, x = -1$
  (`ex414Obj_not_vpseudoinvex_for_ex413Beta`), whereas existential $V$-pseudoinvexity at $u = 0$
  with respect to $\eta(x, u) = x^2 - 1 + u$ still holds by choosing $\beta = (4, 1)$
  (`isVPseudoinvexAtWRT_ex414Obj_zero`, since $4x^2 - 3x^2 = x^2 \ge 0$ on $[-1, 0]$ and
  $4x + x = 5x \ge 0$ on $[0, 1]$).
- **`arXiv:2603.00125v1`, Section 6.1, Example `\label{ex:FOP1}` (line 1160)**: Invexity of
  $g(x) = x^2 - 5x$ with respect to $\eta(x; u) = \ln(x^2 + |x| + 1) - \ln(u^2 + |u| + 1)$ holds at
  the feasible KKT candidate $u = 0$ on $X = [0, 5]$ (which is the exact hypothesis required by
  Theorem `\label{thm:Ant38}`), whereas at $u = 4 \in [0, 5]$ it fails at $x = 3 \in [0, 5]$
  (`not_isInvexAtWRT_fop1Constraint_four`).
- **`arXiv:2603.00125v1`, Section 6.4, lines 1299–1305**: In the final worked example, the first
  two branches $x - 1$ ($x \le -1$) and $0$ ($-1 \le x \le 0$) overlap with values $-2$ and $0$ at
  $x = -1$ (resolved by $x < -1$ on the first branch, preserving $X = (-\infty, 2]$ and the germ
  near $u = 0$), and line 1305 uses the positive invex kernel
  $\eta(x; u) = \ln(x^2 + |x| + 1) - \ln(u^2 + |u| + 1)$ from Example `\label{ex:FOP1}` rather than
  the negative kernel $\eta(x; u) = -x^2 - 1 + u$ from Example `\label{5.2.6}`
  (`not_isQuasiinvexAtWRT_fop3Constraint_zero_fop2Eta`).

## Source & Attribution

- **Title**: *KKT conditions for optimization with generalized invex fuzzy functions*
- **Author(s)**: Ville Rinne, Yury Nikulin, Marko M. Mäkelä (Marko M. Mäkelä)
- **Copyright**: Copyright © 2026 Ville Rinne, Yury Nikulin, Marko M. Mäkelä (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00125v1 (`arXiv:2603.00125v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, proposition, theorem, corollary, and worked example across Sections 2–6
of `arXiv:2603.00125v1` (`paper1__1___1_.tex`) is formalized under
standard Lean axioms on canonical Euclidean, Clarke-variational, multiobjective, and
fuzzy-interval carriers (`EuclideanSpace ℝ (Fin n)`,
`VariationalAnalysis.IsLocallyLipschitzAt`, `VariationalAnalysis.clarkeDirDeriv`,
`VariationalAnalysis.clarkeGradSubdiff`, `Multiobjective.IsEfficient`,
`Multiobjective.IsWeaklyEfficient`, `Multiobjective.IsGeoffrionProperlyEfficient`, and
`Multiobjective.weightedObj`):

- **`Defs.lean` & `FuzzyDefs.lean`**: Core definitions for local and global Lipschitz continuity,
  Reiland's epigraphical cone, scalar nonsmooth invexity, pseudoinvexity, and quasiinvexity, vector
  $V$-invexity, $V$-pseudoinvexity, and $V$-quasiinvexity, fuzzy subsets, $\alpha$-level sets,
  fuzzy intervals $\mathcal{F}(\mathbb{R})$, fuzzy invexity, fuzzy optimization problems (FOP),
  (weak) $\tilde f$-nondominance, and nonsmooth Clarke KKT conditions.
- **`ScalarInvex.lean` & `ScalarInvexExamples.lean`** (Sections 2–3): Ball and `LipschitzWith`
  bridges, Rademacher almost-everywhere differentiability, `inf`–`sup`, inner-product, and
  gradient convex-hull characterizations of Clarke directional
  derivatives and subdifferentials, convex-implies-LLC, convex subdifferential agreement and Fermat
  optimality, Reiland's closed-cone characterization, Craven–Glover
  smooth reduction, the cubic-plus-linear invexity example $f(x) = x^3 + x$ and
  general nonvanishing-gradient construction, and the nonsmooth invex/pseudoinvex/quasiinvex
  hierarchy (including `IsPseudoinvexOn.isInvexOn` and
  `exists_isPseudoinvexOnWRT_not_forall_isInvexAtWRT`).
- **`VectorOptimality.lean`** (Sections 4.1–4.3): Convex weak-Pareto scalarization, existence of Pareto optimal solutions on compact feasible sets,
  Geoffrion proper efficiency with explicit scalarization trade-off constant
  $M = (p - 1)\max_{i, j}(\lambda_j / \lambda_i)$, and the nonsmooth
  Jeyakumar–Mond characterization of weak Pareto optimality under $V$-invexity.
- **`GeneralizedVectorInvex.lean` & `GeneralizedVectorInvexExamples.lean`** (Section 4.4):
  $V$-invexity implies $V$-pseudoinvexity and $V$-quasiinvexity, scaled-invex and strict-pseudoinvex
  sufficient conditions for $V$-invexity, $V$-invexity implies componentwise
  pseudoinvexity and quasiinvexity, closure of invexity
  under addition, and all five separating examples (including the Bhatia–Garg nonsmooth examples).
- **`FuzzyOptimization.lean`** (Section 5): Closed-interval representation
  $[\widetilde u]^\alpha = [\widetilde u^L(\alpha), \widetilde u^R(\alpha)]$ of fuzzy intervals,
  triangular fuzzy numbers and Figure 1, linear fuzzy-valued
  functions, fuzzy invexity bridges, and
  reductions between $\tilde f$-nondominance, biobjective problems $\mathrm{VMP}_\alpha$, and
  scalarized problems $P_\alpha(\lambda(\alpha))$.
- **`KKTConditions.lean` & `KKTExamples.lean`** (Section 6): Nonsmooth Clarke KKT sufficiency
  theorems under invexity, $V$-pseudoinvexity and
  $V$-quasiinvexity, componentwise pseudoinvexity and
  quasiinvexity, and $V$-invexity with quasiinvexity,
  together with the trapezoidal-logarithmic worked examples (`\label{ex:FOP1}`,
  and Section 6.4).
- **`ErrataCounterexamples.lean` & `## Formalization Notes`**: Formalization notes and machine-checked
  counterexamples for statement discrepancies in the source preprint.
