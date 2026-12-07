# The Ptolemy–Alhazen Problem with Source at Infinity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Ptolemy-Alhazen problem with source at infinity* (`arXiv:2603.25160`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

One typographical sign discrepancy occurs in an intermediate equation of Section 3 of `paInfty20260326.tex` (`arXiv:2603.25160`). It does not affect the main theorem of Section 3 (`\ref{claim2}`), which holds unconditionally as stated.

### 1. Linear Coefficient in the Cayley-Transformed Real Quartic (`\eqref{eq:R3}`, line 504)

- **Source location**: Section 3, equation `(3.9)` (`\eqref{eq:R3}`, `paInfty20260326.tex:503–504`).
- **Note**: Substituting Vieta's relations `\eqref{eq:s}` into `\eqref{eq:R2}` gives
  $$(e^{2i\theta}-1)rz^4 + 4i\big((e^{2i\theta}+1)r - e^{i\theta}\big)z^3 - 6(e^{2i\theta}-1)rz^2 - 4i\big((e^{2i\theta}+1)r + e^{i\theta}\big)z + (e^{2i\theta}-1)r = 0.$$
  Dividing by $2i e^{i\theta}$ yields the linear $z$-coefficient
  $$-\frac{4i\big((e^{2i\theta}+1)r + e^{i\theta}\big)}{2i e^{i\theta}} = -2(2r\cos\theta + 1),$$
  whereas line 504 prints $-2(2r\cos\theta - 1)$.
- **Counterexample and formalization**: In `Papers/arxiv_2603_25160/Errata.lean`, `cayleyQuartic_sub_printedCayleyQuartic` shows that the corrected polynomial `cayleyQuartic r θ` and the printed polynomial `printedCayleyQuartic r θ` differ by $-4z$, and `printedCayleyQuartic_false_at_root` exhibits a unit-circle root $w \ne 1$ of `infSourceQuartic 2 (π / 3)` whose real Cayley transform $z = i(1 + w)/(1 - w)$ satisfies `(cayleyQuartic 2 (π / 3)).eval z = 0` while `(printedCayleyQuartic 2 (π / 3)).eval z ≠ 0`. In `Papers/arxiv_2603_25160/QuarticRoots.lean`, `cayleyQuartic` uses the corrected linear coefficient $-2(2r\cos\theta + 1)$.

## Source & Attribution

- **Title**: *The Ptolemy-Alhazen problem with source at infinity*
- **Author(s)**: Masayo Fujimura, Matti Vuorinen
- **Copyright**: Copyright © 2026 Masayo Fujimura, Matti Vuorinen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25160 (`arXiv:2603.25160v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 2, 3, and 4 of `paInfty20260326.tex` unconditionally under standard Lean axioms:

1. **Section 2 — Preliminaries (`Papers/arxiv_2603_25160/TriangularRatio.lean`)**:
   - Definition of the triangular ratio metric $s_G(z_1, z_2)$ on planar domains $G \subset \mathbb{C}$, basic metric properties, and compactness attainment of the extremal point $w \in \partial\mathbb{B}^2$ on the open unit disk.
   - Focal sum, major and minor semiaxes, and eccentricity of the maximal inscribed ellipse with foci $z_1, z_2 \in \mathbb{B}^2$, proving equality with $s_{\mathbb{B}^2}(z_1, z_2)$.
   - Fujimura's fourth-degree polynomial $\overline{z_1}\overline{z_2}w^4 - (\overline{z_1}+\overline{z_2})w^3 + (z_1+z_2)w - z_1z_2$, variational proof that every extremal boundary point is a root, and the minimizing-root formula for $s_{\mathbb{B}^2}(z_1, z_2)$.

2. **Section 3 — Quartic Equation (`Papers/arxiv_2603_25160/QuarticRoots.lean`)**:
   - Derivation of the reflection quartic $r e^{-i\theta} w^4 - w^3 + w - r e^{i\theta} = 0$ for horizontal rays reflecting off the unit circle to $f = r e^{i\theta}$, and tangency of the unit circle at $w$ with the parabola having focus $f$ and vertical directrix.
   - Cayley transform $z = i(1 + w)/(1 - w)$, Vieta identities for the four roots, reduction to the real quartic equation in $z$, positivity of the quartic discriminant $\Delta > 0$, negativity of the invariants $P < 0$ and $D < 0$ for all $r > 1$, Rees's criterion guaranteeing four real roots, localization of all four roots of the reflection quartic on the unit circle, and existence of a first-quadrant root $e^{i\varphi}$ ($\varphi \in [0, \pi/2]$) when $\theta \in [0, \pi/2]$.

3. **Section 4 — Envelope of Parabola Directrices: Tear Drop Curve (`Papers/arxiv_2603_25160/DirectrixEnvelope.lean`)**:
   - Tangent line $l_w$ to the unit circle at $w$, reflection $a^* = w(2 - aw)$ of $a > 1$ across $l_w$, perpendicular-bisector characterization, equation of the directrix of the reflected parabola, and strict tangency of the parabola to $l_w$ at $w$.
   - Eliminant factorization $e_1 \cdot e_2 = 0$, proof that $e_1(z) = 0$ has no unit-circle envelope points (vanishing only at the isolated real point $z = 9a/(8a^2 + 1)$), characterization of the directrix envelope by $e_2(z) = 0$ with tangency point $z = 2w - a w^2$, Cartesian limaçon of Pascal equation, trigonometric parametrization $z = 2e^{i\theta} - a e^{2i\theta}$, characterization of the inner teardrop loop by the exterior visibility bound $|\theta| \le \arcsin(\sqrt{a^2 - 1}/a)$, and homothety $z - a = 2(p_w - a)$ relating the envelope to the pedal curve of the unit circle with respect to $a$.

4. **Formalization notes & Concrete Witnesses (`Papers/arxiv_2603_25160/Errata.lean`)**:
   - Formal counterexample for the typographical sign discrepancy in Section 3 (documented in `## Formalization Notes`) and concrete non-degenerate witnesses verifying joint satisfiability of the main theorems in Sections 2, 3, and 4.
