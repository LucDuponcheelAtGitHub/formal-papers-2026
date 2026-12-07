# One-Parameter Family of Elliptic Sine-Gordon Equations (`arXiv:2604.01663v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, derivations, and analytical results in Avinash Khare and Avadh Saxena, *One-Parameter Family of Elliptic Sine-Gordon Equations* (`arXiv:2604.01663v1`, `sghg4.tex`).

## Formalization Notes

The notes below record discrepancies between printed formulas in `sghg4.tex` (`arXiv:2604.01663v1`) and the exact mathematical identities verified in Lean 4. Items 1 and 3–5 have explicit compiling counterexamples on genuine mathematical carriers in [Errata.lean](Papers/arxiv_2604_01663/Errata.lean), while Item 2 (the quadrature constant in Eq. (23)) is verified directly via `hasDerivAt_quadratureSubHalf` in [KinkSubHalf.lean](Papers/arxiv_2604_01663/KinkSubHalf.lean) rather than a dedicated counterexample in `Errata.lean`.

1. **First derivative $V'(\phi)$ in Eq. (14), `sghg4.tex:161`**
   - **Printed statement**:
     $$V'(\phi) = \frac{\mathrm{sn}(\beta \phi, m)}{\mathrm{dn}^4(\phi, m)}[\mathrm{dn}^2(\phi, m) - 2(1 - m)].$$
   - **Discrepancy & counterexample**: The argument contains an undefined factor $\beta$ and the denominator has $\mathrm{dn}^4(\phi, m)$ instead of $\mathrm{dn}^3(\phi, m)$. Differentiating $V(\phi) = \mathrm{cn}(\phi, m)/\mathrm{dn}^2(\phi, m)$ gives
     $$V'(\phi) = \frac{\mathrm{sn}(\phi, m)}{\mathrm{dn}^3(\phi, m)}[\mathrm{dn}^2(\phi, m) - 2(1 - m)],$$
     which also matches the paper's own formula for $V''(\phi)$ on lines 163–164. At $m = 1/4$ and $\phi = K(1/2)$ (with $\beta = 1$), $\mathrm{dn}(\phi, 1/4) = \sqrt{3}/2 \neq 1$, so the two formulas disagree (`erratum_eq_1_7_counterexample` in [Errata.lean](Papers/arxiv_2604_01663/Errata.lean)).

2. **Quadrature constant in Eq. (23), `sghg4.tex:255`**
   - **Printed statement**:
     $$\frac{1}{2\sqrt{1 - 2m}} \cosh^{-1}\!\left[\frac{4(1 - 2m) + (4m - 1)u}{u}\right] = \sqrt{2}\, x.$$
   - **Note**: Differentiating the left-hand side with respect to $u$ yields $-\frac{1}{\sqrt{2}\, u \sqrt{a + b u + c u^2}}$, which cancels the $\sqrt{2}$ factor in Eq. (21); thus the right-hand side is $x$ rather than $\sqrt{2}\, x$. Subsequent Eqs. (24), $t = 2\sqrt{1 - 2m}\, x$, and (25) already use the corrected expression without $\sqrt{2}$. This identity is verified directly via `hasDerivAt_quadratureSubHalf` in [KinkSubHalf.lean](Papers/arxiv_2604_01663/KinkSubHalf.lean) (rather than a dedicated counterexample in `Errata.lean`).

3. **Stability potential $V(x)$ and zero mode $\eta_0(x)$ for $0 < m < 1/2$ in Eqs. (28) and (29), `sghg4.tex:292-299`**
   - **Printed statements**: With $t = 2\sqrt{1 - 2m}\, x$,
     $$V(x) = \frac{(1 - 2m)[1 - (3 - 4m)\mathrm{sech}(t)][1 + (1 - 4m)\mathrm{sech}(t)][1 + 8(5 - 4m)m^2\mathrm{sech}(t)(1 - \mathrm{sech}(t))]}{1 - 2(1 - 8m + 8m^2)\mathrm{sech}(t) + \mathrm{sech}^2(t)},$$
     $$\eta_0(x) \propto \frac{\sqrt{\mathrm{sech}(t)[1 + \mathrm{sech}(t)]}}{1 - 2(1 - 8m + 8m^2)\mathrm{sech}(t) + \mathrm{sech}^2(t)}.$$
   - **Discrepancy & counterexample**: Setting $s = \mathrm{sech}(t)$, $\mathrm{dn}^2(\phi_K(x), m) = P(s) / (1 + (1 - 4m)s)^2$ where $P(s) = 1 + 2(1 - 8m + 8m^2)s + s^2$ (with a $+$ sign on the linear term). Consequently:
     - $V''(\phi_K(x), m)$ has denominator $P(s)^2$ (from $\mathrm{dn}^4$) and numerator $((3 - 4m)s - 1)(1 + (1 - 4m)s)[(5 - 4m)P(s) - 6(1 - m)(1 + (1 - 4m)s)^2]$. At $m = 1/4, x = 0$, $V''(0, 1/4) = -1/2$, whereas the printed Eq. (28) evaluates to $-1/6$ (`erratum_eq_1_18c_counterexample` in [Errata.lean](Papers/arxiv_2604_01663/Errata.lean)).
     - $\phi_K'(x) = \frac{4(1 - 2m)\sqrt{s(1 + s)}}{\sqrt{P(s)}}$ has $\sqrt{P(s)}$ rather than $P(s)$ in the denominator (`kinkSubHalfDeriv_eq_sech` in [KinkSubHalf.lean](Papers/arxiv_2604_01663/KinkSubHalf.lean)).

4. **Stability potential $V(x)$ at $m = 1/2$ in Eq. (33), `sghg4.tex:344`**
   - **Printed statement**:
     $$V(x) = \frac{6 x^2 (1 - x^2)}{(1 + x^4)^2}.$$
   - **Discrepancy & counterexample**: Evaluating $V''(\phi_K(x), 1/2) = \eta_0''(x)/\eta_0(x)$ for $\mathrm{cn}(\phi_K(x), 1/2) = (1 - x^2)/(1 + x^2)$ and $\eta_0(x) = (1 + x^4)^{-1/2}$ gives
     $$V(x) = -\frac{6 x^2 (1 - x^4)}{(1 + x^4)^2},$$
     with the opposite overall sign and factor $1 - x^4$ instead of $1 - x^2$. At $x = 1/2$, the true stability potential is $-360 / 289$, whereas the printed formula evaluates to $+288 / 289$ (`erratum_eq_1_21c_counterexample` in [Errata.lean](Papers/arxiv_2604_01663/Errata.lean)).

5. **Scale factor $t$ and stability potential numerator $N(x)$ for $1/2 < m < 1$ in Eqs. (41) and (44), `sghg4.tex:398, 426`**
   - **Printed statements**:
     $$t = \left[\frac{2m - 1}{m(1 - m)}\right]^{1/4} x,$$
     $$N(x) = (2m - 1)[\sqrt{m(1 - m)}(1 + \mathrm{sech}^2(t)) - \mathrm{sech}(t)][4m(1 - m) + 2\sqrt{m(1 - m)}\,\mathrm{sech}(t) + (4m(1 - m) - 1)\mathrm{sech}^2(t)].$$
   - **Discrepancies & counterexamples**:
     - Multiplying $\sqrt{a} = \sqrt{(2m - 1)/m}$ (Eq. (40)) by $[m / (1 - m)]^{1/4}$ (Eq. (37)) gives $t = \left[\frac{(2m - 1)^2}{m(1 - m)}\right]^{1/4} x$, which also matches the asymptotic decay rate $\sqrt{V''(\phi_c, m)}$ (`erratum_eq_1_28_counterexample` in [Errata.lean](Papers/arxiv_2604_01663/Errata.lean)).
     - Expanding $(5 - 4m)\mathrm{dn}^2 - 6(1 - m)(\sqrt{m} - \sqrt{1 - m}\,\mathrm{sech}(t))^2$ yields $-(2m - 1)[4m(1 - m) + 2\sqrt{m(1 - m)}\,\mathrm{sech}(t) - (4m(1 - m) + 1)\mathrm{sech}^2(t)]$, with $-(4m(1 - m) + 1)\mathrm{sech}^2(t)$ rather than $+(4m(1 - m) - 1)\mathrm{sech}^2(t)$. At $m = 3/4, x = 0$, $V''(0, 3/4) = 1/2 > 0$, whereas the printed formula evaluates to $-1 / (14 - 8\sqrt{3}) < 0$ (`erratum_eq_1_29b_counterexample` in [Errata.lean](Papers/arxiv_2604_01663/Errata.lean)).

## Source & Attribution

- **Title**: *One-Parameter Family of Elliptic Sine-Gordon Equations*
- **Author(s)**: Avinash Khare, Avadh Saxena
- **Copyright**: Copyright © 2026 Avinash Khare, Avadh Saxena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01663 (`arXiv:2604.01663v1`); arXiv nlin.PS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `TauCeti` Jacobi elliptic functions (`TauCeti.Analysis.SpecialFunctions.JacobiElliptic`), translating the preprint's elliptic parameter $m \in [0, 1]$ to the Jacobi modulus $k = \sqrt{m}$ ($k^2 = m$).
- Every mathematical claim in Sections II and III of `arXiv:2604.01663v1` is formalized and proved, including amended versions of five printed formula discrepancies documented in `## Formalization Notes` (with explicit counterexamples in [Errata.lean](Papers/arxiv_2604_01663/Errata.lean) for Items 1 and 3–5, and direct derivative verification in [KinkSubHalf.lean](Papers/arxiv_2604_01663/KinkSubHalf.lean) for Item 2).
- Section IV of the preprint lists five open research questions for future work rather than theorems, and Figures 1–7 are numerical plots of the explicit functions formalized in Sections III.A–III.C.

## Module Structure

- [StaticConnection.lean](Papers/arxiv_2604_01663/StaticConnection.lean) — Section II (Eqs. (2)–(6)): forward and converse transformations mapping the static sine-Gordon equation $\phi'' = \sin\phi$ ($u = \cos(\phi/2)$) and static sinh-Gordon equation $\phi'' = \sinh\phi$ ($u = \cosh(\phi/2)$) to $(1 - u^2) u'' + u (u')^2 = -u (1 - u^2)^2$, plus the complex Wick-rotation identity $\sin(i z) = i \sinh z$.
- [Potential.lean](Papers/arxiv_2604_01663/Potential.lean) — Section III (Eq. (1) and Eqs. (7)–(15)): the elliptic potential $V(\phi, m) = \mathrm{cn}(\phi, m)/\mathrm{dn}^2(\phi, m)$ for $0 \le m < 1$ extended continuously to $V(\phi, 1) = \cosh\phi$, reductions to sine-Gordon at $m = 0$ (up to $\phi = \theta + \pi$) and sinh-Gordon as $m \to 1^-$ and at $m = 1$, exact first and second derivatives $V'(\phi, m)$ and $V''(\phi, m)$, and complete extrema classifications and global bounds in Case I ($0 < m \le 1/2$) and Case II ($1/2 < m < 1$).
- [KinkSubHalf.lean](Papers/arxiv_2604_01663/KinkSubHalf.lean) — Section III.A (Eqs. (16)–(29)): quadrature primitive, smooth kink and antikink profiles interpolating between $\mp 2 K(\sqrt{m})$ for $0 < m < 1/2$, exponential tail decay rate $\sqrt{1 - 2m}$, self-dual Bogomolny equation, static field equation, linear stability potential $V''(\phi_K(x), m)$, and nodeless zero mode $\eta_0 = \phi_K'$.
- [KinkHalf.lean](Papers/arxiv_2604_01663/KinkHalf.lean) — Section III.B (Eqs. (30)–(34)): quadrature primitive and inversion $u = 2 / (1 + x^2)$ at $m = 1/2$, smooth kink and antikink profiles with algebraic power-law tail $2 K(1/\sqrt{2}) - \phi_K(x) \sim 2 / x$, self-dual and static field equations, stability potential $V(x) = -6 x^2 (1 - x^4) / (1 + x^4)^2$, and nodeless zero mode $\eta_0(x) = (1 + x^4)^{-1/2}$.
- [KinkSuperHalf.lean](Papers/arxiv_2604_01663/KinkSuperHalf.lean) — Section III.C (Eqs. (35)–(46)): quadrature primitive, smooth kink and antikink profiles interpolating between the symmetric vacua $\mp \phi_c(m)$ ($\mathrm{cn}(\pm\phi_c, m) = -\sqrt{(1 - m)/m}$) for $1/2 < m < 1$, exponential tail decay rate $[(2m - 1)^2 / (m(1 - m))]^{1/4}$, self-dual Bogomolny equation, static field equation, linear stability potential, and nodeless zero mode.
- [Errata.lean](Papers/arxiv_2604_01663/Errata.lean) — Unified `IsStaticEllipticSineGordon` theorems across all three parameter regimes and compiling counterexamples for the printed formula discrepancies in `arXiv:2604.01663v1`.
