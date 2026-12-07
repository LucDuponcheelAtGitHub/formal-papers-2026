# The Exponent Set: A Third Natural Extension of the Mandelbrot--Julia Framework (`arXiv:2608.07560`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yuchen Brian Shen, *The Exponent Set: A Third Natural Extension of the Mandelbrot--Julia Framework* (`arXiv:2608.07560`, 2026), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Exponent Set: A Third Natural Extension of the Mandelbrot--Julia Framework*
- **Author(s)**: Yuchen Brian Shen
- **Copyright**: Copyright © 2026 Yuchen Brian Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07560 (`arXiv:2608.07560v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, corollaries, and structural remarks in `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Framework & Coordinate Fibers (Sections 1, 2, 6.1, 6.3)**: Principal-value complex powers `cpowOption` ($0^x = 0$ for $\mathrm{Re}(x) > 0$, undefined for $\mathrm{Re}(x) \le 0$), slit-plane logarithm and power branches (`cutDomain`, `cutArg`, `cutLog`, `cutCpow`), maximal recursive orbits `orbitOption`, all-time well-definedness `IsAllTimeDefined`, full boundedness locus $\mathcal{B} \subset \mathbb{C}^3$, coordinate fibers $M(z_0, x)$, $J(c, x)$, and $E(z_0, c)$, quadratic $x = 2$ identifications with the Mandelbrot set, filled Julia sets, and Julia sets, degenerate pure-power slices $E(1, 0) = \mathbb{C}$ and $E(0, 0) = \{x \in \mathbb{C} : \mathrm{Re}(x) > 0\}$, real coordinate slices $S_\Phi$, and parameter spaces $\mathcal{W}_{z_0}$ and $\mathcal{P}_{z_0}$.
- **Failure of Universal Escape Radii & Excursion Invariant (Section 3.1 & Section 6.2)**: Absence of a finite universal escape radius for $E(z_0, 0)$ on the unit circle $\lVert z_0 \rVert = 1, z_0 \ne 1$ (Theorem 3.1), on the positive real axis $z_0 > 0, z_0 \ne 1$ (Theorem 3.2), on the negative real axis $z_0 < 0, z_0 \ne -1$ (Theorem 3.3), and on the punctured real axis $z_0 \in \mathbb{R} \setminus \{0, 1\}$ (Corollary 3.4), together with the additive diagonal example $z_0 = c = (1 + i)/10$ with nonzero real and imaginary parts (Theorem 3.5) and the bounded-excursion invariant $A(z_0, c) \in [0, \infty]$ ($A(z_0, c) < \infty$ iff a finite universal escape radius exists, $A(0, 0) = 0$, $A(1, 0) = 1$).
- **Escape-Time Discontinuity & Principal-Argument Vertical Asymmetry (Section 3.2)**: Extended-valued escape-time function $T_r : \mathbb{C} \to \mathbb{N}^\infty$, strict-threshold discontinuity at $x_0 = 1 \in \partial E(e, 0)$ for $(z_0, c, r) = (e, 0, e)$ (Theorem 3.6) alongside continuity at $x_0 = 1$ for every positive $r \ne e$ (Remark 3.5), and principal-argument vertical boundedness asymmetry at $x_0 = 2 \in \partial E(i, 0)$ where $2 + i\varepsilon \in E(i, 0)$ with $\lVert z_n^+ \rVert \to 0$ and $2 - i\varepsilon \notin E(i, 0)$ with $\lVert z_n^- \rVert \to +\infty$ for all $\varepsilon > 0$ (Theorem 3.7).
- **Finite-Time Classifications & Open Conjectures (Sections 4 & 5)**: Formal finite-time classification $\mathcal{S}_{r, N_{\max}}$ (`FiniteTimeOutcome`), square viewports $Q(x_c, L)$, the branch-sensitive logarithmic modulus identity (Observation 4), and canonical `Prop` formulations of Conjectures 5.1–5.4. The numerical renderings in Section 4 are empirical visualizations rather than mathematical theorems, and Conjectures 5.1–5.4 are stated strictly as `Prop` predicates rather than axioms.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2608_07560`](Papers/arxiv_2608_07560/) | Top-level umbrella re-exporting all modules for `arXiv:2608.07560` |
| [`Framework.lean`](Papers/arxiv_2608_07560/Framework.lean) | Principal-value complex powers, cut branches, orbits, coordinate fibers, $x = 2$ quadratic bridges, and parameter spaces |
| [`UniversalEscape.lean`](Papers/arxiv_2608_07560/UniversalEscape.lean) | Universal escape radius definition, Theorems 3.1–3.2 (unit circle and positive real axis), and bounded-excursion invariant $A(z_0, c)$ |
| [`UniversalEscapeRealAndAdditive.lean`](Papers/arxiv_2608_07560/UniversalEscapeRealAndAdditive.lean) | Theorem 3.3 (negative real axis), Corollary 3.4 (real axis), and Theorem 3.5 (additive example $z_0 = c = (1 + i)/10$) |
| [`EscapeTimeAndAsymmetry.lean`](Papers/arxiv_2608_07560/EscapeTimeAndAsymmetry.lean) | Escape-time function $T_r$, Theorem 3.6 and Remark 3.5 at $(e, 0, 1)$, and Theorem 3.7 vertical asymmetry at $(i, 0, 2)$ |
| [`FiniteTimeAndConjectures.lean`](Papers/arxiv_2608_07560/FiniteTimeAndConjectures.lean) | Section 4 finite-time classifications, Observation 4 modulus identity, and Section 5 open conjectures as `Prop` predicates |
