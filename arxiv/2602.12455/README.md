# Existence Results and KKT Optimality Conditions for Generalized Quasiconvex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. H. Alizadeh and F. Lara, *"Existence Results and KKT Optimality Conditions for Generalized Quasiconvex Functions"* (`arXiv:2602.12455v1`, 2026-02-12).

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source `AL-2026.tex` (`arXiv:2602.12455v1`, 2026-02-12) during formalization, together with compiling counterexamples and the amended statements formalized in Lean 4.

### 1. Converse Direction of Theorem 5 (`AL-2026.tex`, lines 350–357)

- **Compiled statement (Theorem 5)**: Assuming $\mathrm{int}(\mathrm{dom}\,f) \neq \emptyset$ and Fréchet differentiability of $f$ on a nonempty open set $\Omega \subset \mathrm{dom}\,f$, the paper states that if
  $$f(y) \leq f(x) \implies \langle \nabla f(x), y - x \rangle \leq e(x, y) \quad \forall x, y \in \Omega,$$
  then $f$ is $2e$-quasiconvex (on $\mathbb{R}^n$).
- **Issue**: Without assuming that $\Omega$ is convex (for the restricted statement on $\Omega$) or that $\Omega = \mathrm{dom}\,f$ (for the global extended-real statement on $\mathbb{R}^n$), the implication on $\Omega$ cannot control the behavior of $f$ outside $\Omega$ or across nonconvex gaps in $\Omega$:
  1. When $\Omega \subsetneq \mathrm{dom}\,f$ (for instance, $\Omega = (0, 1) \subset \mathbb{R} = \mathrm{dom}\,f$ and $f(x) = -x^2$), $f$ is strictly decreasing on $\Omega$, so $f(y) \leq f(x) \implies y \geq x \implies \langle \nabla f(x), y - x \rangle = -2x(y - x) \leq 0$ holds on $\Omega$ with $e = 0$, yet $f$ fails $2e$-quasiconvexity globally on $\mathbb{R}$ because $f(0) = 0 > \max\{f(-1), f(1)\} = -1$.
  2. Even on $\Omega$ itself (or $\mathrm{co}(\Omega)$), when $\Omega$ is open and disconnected or nonconvex (for instance, $\Omega = (-2, -1) \cup (1, 2)$ with the globally differentiable bump $f(x) = (1 - x^2)^2$ for $|x| < 1$ and $0$ otherwise), $\nabla f(x) = 0$ on $\Omega$, so the hypothesis holds trivially on $\Omega$ with $e = 0$, yet $f$ fails $2e$-quasiconvexity on $\mathrm{co}(\Omega) \subseteq \mathbb{R}$ because $f(0) = 1 > \max\{f(-3/2), f(3/2)\} = 0$.
- **Formalization & Counterexamples**:
  - Repaired converse on convex open sets $\Omega$: `Papers.arxiv_2602_12455.isRealEQuasiconvexOn_two_mul_of_inner_gradient_sub_le` in [`Properties.lean`](Papers/arxiv_2602_12455/Properties.lean).
  - Counterexamples for $\Omega \subsetneq \mathrm{dom}\,f$ and nonconvex $\Omega$: `thm5_converse_counterexample_proper_subset` and `thm5_converse_counterexample_nonconvex_omega` in [`Examples.lean`](Papers/arxiv_2602_12455/Examples.lean).

### 2. Minimizer Set in Example 11 (`AL-2026.tex`, lines 483–497)

- **Compiled statement**: For $f : \mathbb{R} \to \mathbb{R}$ defined by
  $$f(x) = 2\bigl|\lvert x - 1 \rvert - 1\bigr| - \lvert x \rvert = \begin{cases} x - 4 & \text{if } x > 2, \\ -3x + 4 & \text{if } 1 \leq x \leq 2, \\ \lvert x \rvert & \text{if } x < 1, \end{cases}$$
  line 496 states that $\mathrm{argmin}_{\mathbb{R}}\,f = \{0, 2\}$, where $0$ is a strict local minimizer but not a global minimizer.
- **Issue**: Evaluating at $x = 0$ and $x = 2$ gives $f(0) = 0$ and $f(2) = -2 < 0$. Hence $0$ is not a global minimizer, and the global minimizer set is the singleton $\mathrm{argmin}_{\mathbb{R}}\,f = \{2\}$.
- **Formalization**: Both `realArgminOn_example11Fun_eq` ($\mathrm{argmin}_{\mathbb{R}}\,f = \{2\}$) and `isStrictLocalMinOn_example11Fun_zero` ($0$ is a strict local minimizer) are proved in [`Examples.lean`](Papers/arxiv_2602_12455/Examples.lean).

### 3. Claim of $e$-Convexity in Example 13 (`AL-2026.tex`, lines 588–614)

- **Compiled statement**: For $f(x) = \min\{g(x), 6\}$ with $g(x) = \max\{\lvert\lvert x \rvert - 1\rvert, x^2 - 3\}$ and $e(x, y) = 2\lvert x - y \rvert$, line 602 asserts that *"we show that $f$ is $e$-convex with $e(x, y) = 2\lvert x - y \rvert$"*, while lines 605 and 614 prove the $e$-quasiconvexity inequality $f(tx + (1 - t)y) \leq \max\{f(x), f(y)\} + 2\lvert x - y \rvert$.
- **Issue**: While $f$ is indeed $e$-quasiconvex with $e(x, y) = 2\lvert x - y \rvert$, it is **not** $e$-convex with $e(x, y) = 2\lvert x - y \rvert$. Evaluating at $x = 2.9$, $y = 3.1$, and $t = 1/2$ gives $f(2.9) = 5.41$, $f(3.1) = 6$, and $f(3) = 6$, whereas
  $$\tfrac{1}{2}f(2.9) + \tfrac{1}{2}f(3.1) + \tfrac{1}{2}\cdot\tfrac{1}{2}\bigl(2\lvert 2.9 - 3.1 \rvert\bigr) = 5.705 + 0.1 = 5.805 < 6 = f(3),$$
  violating the $e$-convexity inequality $f(tx + (1 - t)y) \leq t f(x) + (1 - t) f(y) + t(1 - t) e(x, y)$.
- **Formalization**: `isRealEQuasiconvexOn_example13Fun` ($f$ is $2\lvert x - y \rvert$-quasiconvex) and `not_isRealEConvexOn_example13Fun` ($f$ is not $2\lvert x - y \rvert$-convex) are proved in [`Examples.lean`](Papers/arxiv_2602_12455/Examples.lean).

### 4. Domain Hypothesis and Indicator Formula in Proposition 15 (`AL-2026.tex`, lines 652–678)

- **Compiled statement (Proposition 15)**: Assuming $\Omega \subseteq \mathbb{R}^n$ is closed and convex, $f$ is lsc and $e$-quasiconvex with $\Omega \subseteq \mathrm{dom}\,f$, and $\Omega^\infty \cap K_q(f, e) = \{0\}$, Proposition 15 concludes that $\mathrm{argmin}_\Omega\,f$ is nonempty and compact. In the proof (line 671), the piecewise case condition for $(f + \iota_\Omega)^\infty_q(d)$ is written as $d \in \Omega$ rather than $d \in \Omega^\infty$.
- **Issue**:
  1. In line 671, the finite branch condition is $d \in \Omega^\infty$ (as used immediately afterward on line 675: $f^\infty_q(d) + \iota_{\Omega^\infty}(d)$), not $d \in \Omega$ (for a cone $\Omega$ not containing $0$, $\Omega^\infty$ need not be a subset of $\Omega$, and conversely $0 \in \Omega^\infty$ even when $0 \notin \Omega$).
  2. When $\Omega \subsetneq \mathrm{dom}\,f$, the definition $f^\infty_q(u) = \sup_{x \in \mathrm{dom}\,f}\sup_{t > 0} t^{-1}(f(x + tu) - f(x))$ takes the supremum over all $x \in \mathrm{dom}\,f$, whereas $(f + \iota_\Omega)^\infty_q(u)$ restricts $x$ to $\mathrm{dom}(f + \iota_\Omega) = \Omega$. Consequently, $(f + \iota_\Omega)^\infty_q(u)$ can be strictly smaller than $f^\infty_q(u)$ on $\Omega^\infty$, allowing $\Omega^\infty \cap K_q(f, e) = \{0\}$ to hold while $\mathrm{argmin}_\Omega\,f$ fails to be nonempty and compact. For example, on $\mathbb{R}$ with $\Omega = [0, \infty)$, $f(x) = \min\{x, 0\}$, and $e \equiv 0$, $f$ is continuous and quasiconvex on $\mathrm{dom}\,f = \mathbb{R}$ with $f^\infty_q(u) = u > 0$ for all $u > 0$ (achieved at $x = -1$ and $t = 1/u$, where $(f(x + tu) - f(x))/t = (0 - (-1))/(1/u) = u$), so $\Omega^\infty \cap K_q(f, 0) = [0, \infty) \cap (-\infty, 0] = \{0\}$, yet $f(x) = 0$ identically on $\Omega = [0, \infty)$, so $\mathrm{argmin}_\Omega\,f = [0, \infty)$ is unbounded (hence not compact). When $\mathrm{dom}\,f \subseteq \Omega$ (so $\mathrm{dom}(f + \iota_\Omega) = \Omega$), $(f + \iota_\Omega)^\infty_q(d) = f^\infty_q(d) + \iota_{\Omega^\infty}(d)$ holds and the conclusion follows.
- **Formalization & Counterexample**:
  - Repaired indicator $q$-asymptotic identity and constrained existence theorem: `qAsymptoticFun_add_erealIndicator` and `exists_and_isCompact_argminOn` in [`Existence.lean`](Papers/arxiv_2602_12455/Existence.lean).
  - Counterexample when $\Omega \subsetneq \mathrm{dom}\,f$: `prop14_counterexample_domain_subset` in [`Examples.lean`](Papers/arxiv_2602_12455/Examples.lean).

## Source & Attribution

- **Title**: *Existence Results and KKT Optimality Conditions for Generalized Quasiconvex Functions*
- **Author(s)**: M. H. Alizadeh, F. Lara
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2602.12455 (`arXiv:2602.12455v1`); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers/arxiv_2602_12455.lean` and `Papers/arxiv_2602_12455/*.lean` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All compiled definitions, lemmas, propositions, theorems, corollaries, and illustrative examples from Sections 2–5 of `AL-2026.tex` are formalized inside `namespace Papers.arxiv_2602_12455`.

## Module Map

- [`Papers/arxiv_2602_12455.lean`](Papers/arxiv_2602_12455/): Root module re-exporting all six formalization leaves.
- [`Papers/arxiv_2602_12455/Defs.lean`](Papers/arxiv_2602_12455/Defs.lean): Sublevel sets, global minimizer sets (`argminOn`, `argmin`, `realArgminOn`), error bifunctions (`IsErrorBifunction`, `IsRealErrorBifunction`), $e$-convexity (`IsEConvex`, `IsRealEConvexOn`, Definition 1), $e$-quasiconvexity (`IsEQuasiconvex`, `IsRealEQuasiconvexOn`, Definition 2), indicator bridges, minimal error bifunctions (`minimalConvexError`, `minimalQuasiconvexError`), pseudoconvexity (`IsPseudoconvexOn`), and basic hierarchy implications (Sections 2–3).
- [`Papers/arxiv_2602_12455/MinimalError.lean`](Papers/arxiv_2602_12455/MinimalError.lean): Minimal error bifunction characterization theorems for $e$-convexity and $e$-quasiconvexity (Section 2 prose on $e_f$, and Section 3, Proposition 7).
- [`Papers/arxiv_2602_12455/Properties.lean`](Papers/arxiv_2602_12455/Properties.lean): First-order gradient characterizations of $e$-quasiconvexity and quasiconvexity (Section 3, Theorem 5, with the repaired converse on convex open sets), structural closure properties under error domination, suprema, comonotone and quasiconvex addition (Proposition 6), asymptotic $\limsup$ obstruction to $e$-quasiconvexity (Proposition 8), and dual linear-perturbation characterization of $e$-convexity (Proposition 10).
- [`Papers/arxiv_2602_12455/Existence.lean`](Papers/arxiv_2602_12455/Existence.lean): Coercivity (`IsCoercive`), the $q$-asymptotic function `qAsymptoticFun` ($f^\infty_q$), unconstrained nonemptiness and compactness of `argmin` under $f^\infty_q(u) - e(u, 0) > 0$ for all $u \neq 0$ (Section 4, Theorem 12), and constrained existence and compactness of `argminOn` via the sublevel cone $K_q(f, e)$ and asymptotic cone $\Omega^\infty$ (Section 4, Proposition 15).
- [`Papers/arxiv_2602_12455/KKT.lean`](Papers/arxiv_2602_12455/KKT.lean): Directional derivatives (`HasDirDerivAt`), cone $e$-quasiconvexity at a point (`IsConeEQuasiconvexAt`, Section 5, Definition 16), relaxed feasible set and joint descent cone theorem (Theorem 17 and Corollary 18), sufficient generalized KKT optimality conditions for inequality and equality constraints (Theorem 19 and Corollary 20), and full verification of the non-quasiconvex sine optimization problem (Example 21).
- [`Papers/arxiv_2602_12455/Examples.lean`](Papers/arxiv_2602_12455/Examples.lean): Formalizations and explicit counterexamples for all Section 2–4 illustrative examples and remarks: Examples 3, 9, 11, and 13, Remark 4, and counterexamples documenting the exact hypotheses needed in Theorem 5 and Proposition 15 (see `## Formalization Notes`).
- `## Formalization Notes`: Formalization notes identified in `arXiv:2602.12455v1` together with compiling counterexamples and amended statements.
