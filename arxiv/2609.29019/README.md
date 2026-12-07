# Hyperbolic, Trigonometric and Periodic Solutions of Local and Nonlocal Fokas-Lennels Equations (`arXiv:2609.29019v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `esfle2.tex` (`arXiv:2609.29019v1`). Unless noted otherwise, each discrepancy is accompanied by a compiling counterexample in [`Papers/arxiv_2609_29019/Errata.lean`](Papers/arxiv_2609_29019/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired in the corresponding solution theorem.

### 1. Imaginary-Part ODE and Generalized FLE Sign / Integrating Factor

1. **Imaginary-part ODE (`esfle2.tex`, Eqs. (5), (5.3), (6.4))**:
   - **Printed**: The final term is printed as $[\Omega + kv + 2v\theta'(y)]\phi(y)$.
   - **Exact relation**: Separating the imaginary part of $u_{xt} = u - i\sigma |u|^{2n} u_x$ for $u(x, t) = \phi(y) e^{i(kx - \omega t + \theta(y))}$ ($y = x - vt$) yields $[\Omega + kv + 2v\theta'(y)]\phi'(y)$ (with $\phi'(y)$ rather than $\phi(y)$), which makes $\theta'(y)$ in Eq. (6) an exact integrating factor (`localFLE_phase_integrating_factor`).
2. **Generalized FLE sign (`esfle2.tex`, Eq. (6.1))**:
   - **Printed**: $u_{xt}(x,t) + u(x,t) - i\sigma |u|^{2n} u_x(x,t) = 0$.
   - **Exact relation**: Both Eq. (1b) and the reduced ODE coefficients in Eq. (6.7) correspond to $u_{xt}(x,t) = u(x,t) - i\sigma |u|^{2n} u_x(x,t)$ (`IsGenFLESolution`).
3. **Generalized phase integrating factor (`esfle2.tex`, Eq. (6.5))**:
   - **Printed**: $\theta'(y) = \frac{\sigma \phi^{2n}(y)}{4v} - \frac{\Omega + kv}{2v} + \frac{A}{v \phi^2(y)}$.
   - **Exact relation**: For general $n > 0$, the leading coefficient is $\frac{\sigma \phi^{2n}(y)}{2(n + 1)v}$, which produces the exact $(n + 1)^2$ denominator in $c_1$ in Eq. (6.7) (`genFLE_travelingWave_reduction`).

### 2. Section 2.1 (`A ≠ 0`) Coefficient Discrepancies

4. **Section 2.1, Solution III (`esfle2.tex`, Eq. (1.8))**:
   - **Printed**: $c_4 = \frac{27 c_2^4}{4096 |c_1|^3} - \frac{9 b^2 \beta^2}{256 |c_1|^2}$ (`b^2` misprinted for `c_2^2`).
   - **Exact relation**: Taking the $m \to 1$ limit of Eq. (1.4) gives $c_4 = \frac{27 c_2^4}{4096 |c_1|^3} - \frac{9 c_2^2 \beta^2}{256 |c_1|^2}$ (`localFLE_nonzeroA_sol3`, `localFLE_nonzeroA_sol3_pos_bound`).
5. **Section 2.1, Solution IV (`esfle2.tex`, Eq. (1.11))**:
   - **Printed**: $c_3 = [(2m - 1) - 6 B^2]\frac{\beta^2}{4}$.
   - **Exact relation**: Differentiating $\phi(y) = (\mathrm{cn}(\beta y, m) + B)^{-1/2}$ gives $c_3 = [(2m - 1) - 6 m B^2]\frac{\beta^2}{4}$. Counterexample at $m = 1/2, \beta = 1, B = 2, y = 0$: `erratum_sec2_sol4_c3_coeff`. Amended in `localFLE_nonzeroA_sol4`.

### 3. Section 3 (`A = 0`) Structural & Coefficient Discrepancies

6. **Section 3.1, Solution III (`esfle2.tex`, Eq. (2.7))**:
   - **Printed**: $c_3 A^4 = -\frac{3\beta^2}{4}$ alongside $c_3 = -\frac{5\beta^2}{4}$.
   - **Exact relation**: The $\phi^5$ coefficient is $c_1 A^4 = -\frac{3\beta^2}{4}$ (`fle_zeroA_sol3`).
7. **Section 3.1, Solutions VI and VII (`esfle2.tex`, Eqs. (2.13) and (2.15))**:
   - **Printed**: Eq. (2.13) prints $(1 - |B|) c_2 A^2 = (2|B| + 1)\beta^2$ and $c_1 A^4 = -3|B|\beta^2$; Eq. (2.15) prints $|B| c A^4 = -3(1 - |B|)\beta^2$ (missing the subscript on $c_1$).
   - **Exact relation**: Differentiating $\phi(y) = A\sinh(\beta y)/\sqrt{B + \cosh^2(\beta y)}$ ($-1 < B < 0$) yields $(1 - |B|) c_2 A^2 = 2(2|B| + 1)\beta^2$ and $(1 - |B|) c_1 A^4 = -3|B|\beta^2$ (counterexample at $B = -1/2, \beta = 1, A = 1, y = 0$: `erratum_sec3_sol6_coeffs`; amended in `fle_zeroA_sol6`). In Eq. (2.15), the $\phi^5$ coefficient is $|B| c_1 A^4 = -3(1 - |B|)\beta^2$ (`fle_zeroA_sol7`).
8. **Section 3.2, Solution VIII (`esfle2.tex`, Eqs. (3.1)–(3.2))**:
   - **Printed**: $\phi(y) = \frac{A}{1 + B\cos^2(\beta y)}$ ($B > 0$) is stated as a solution of the quintic ODE (2.1) with $B c_3 = -\beta^2$, $B c_2 A^2 = 2(B + 2)\beta^2$, $B c_1 A^4 = -3(B + 1)\beta^2$.
   - **Exact relation**: Because $\phi$ has a simple pole in $1 + B\cos^2(\beta y)$, $\phi''$ has denominator $(1 + B\cos^2(\beta y))^3$, so $\phi$ solves the asymmetric cubic ODE $\phi'' = c_1 \phi^3 + c_2 \phi^2 + c_3 \phi$ with $B c_3 = -4\beta^2$, $B c_2 A = 6(B + 2)\beta^2$, $B c_1 A^2 = -8(B + 1)\beta^2$ (`fle_zeroA_sol8`), and does not solve the quintic ODE (2.1). Counterexample at $B = 1, \beta = 1, A = 1, y = 0$: `erratum_sec3_sol8_non_quintic`.
9. **Section 3.2, Solutions IX and X (`esfle2.tex`, Eqs. (3.4) and (3.6))**:
   - **Printed**: Eqs. (3.4) and (3.6) print $(B - 1) c A^4$ and $(B + 1) c A^4$ (missing the subscript on $c_1$), and Eq. (3.6) prints $(B + 1) c_3 = -\frac{(5 - B)\beta^2}{4}$.
   - **Exact relation**: Both $\phi^5$ relations carry $c_1 A^4$ (`fle_zeroA_sol9`, `fle_zeroA_sol10`), and differentiating $\phi(y) = A\sqrt{(1 - \cos(\beta y))/(B + \cos(\beta y))}$ yields $(B + 1) c_3 = +\frac{(5 - B)\beta^2}{4}$. Counterexample at $B = 2, \beta = 1, A = 1$: `erratum_sec3_sol10_c3`. Amended in `fle_zeroA_sol10`.
10. **Section 3.2, Solution XII (`esfle2.tex`, Eq. (3.10))**:
    - **Printed**: $(B + 1) c_1 A^4 = -3 B (B - 1)\beta^2$.
    - **Exact relation**: Differentiating $\phi(y) = A\sin(\beta y)/\sqrt{1 + B\cos^2(\beta y)}$ yields $(B + 1) c_1 A^4 = -3 B^2 \beta^2$. Counterexample at $B = 2, \beta = 1, A = 1$: `erratum_sec3_sol12_c1`. Amended in `fle_zeroA_sol12`.
11. **Section 3.3, Solutions XV and XVI (`esfle2.tex`, Eqs. (3.15)–(3.18))**:
    - **Printed**: $\phi(y) = \frac{A}{B + y^2}$ and $\phi(y) = \frac{A y}{B + y^2}$ ($B > 0$) are stated as solutions of the quintic ODE (2.1).
    - **Exact relation**: $\phi(y) = \frac{A}{B + y^2}$ solves the asymmetric cubic ODE $\phi'' = c_1 \phi^3 + c_2 \phi^2 + c_3 \phi$ with $c_3 = 0, c_2 A = 6, c_1 A^2 = -8 B$ (`fle_zeroA_sol15`), and $\phi(y) = \frac{A y}{B + y^2}$ satisfies $\phi''(y) = \frac{2 A y (y^2 - 3 B)}{(B + y^2)^3}$ (`fle_zeroA_sol16_deriv2`), solving neither the quintic ODE (2.1) nor the cubic ODE for any $A \ne 0, B > 0$ (`fle_zeroA_sol16_not_phi6ZeroA`, `nonlocalFLE_odd_sol3_not_phi6ZeroA`). Counterexamples: `erratum_sec3_sol15_non_quintic` (at $B = 1, A = 1, y = 2$) and `erratum_sec3_sol16_non_quintic` (at $B = 1, A = 1, y = 1$).
12. **Section 3.4, Solutions XVII and XVIII (`esfle2.tex`, Eqs. (4.1)–(4.4))**:
    - **Printed**: Eq. (4.2) prints $c_2 A^2 = -2 m \beta^2$ for $\phi(y) = A\sqrt{1 + \mathrm{cn}(\beta y, m)}$ (along with a doubled equals sign in $c_1 A^4 = -\frac{3 m \beta^2}{4}$), and Eq. (4.4) prints $c_2 A^2 = -2\beta^2$ for $\phi(y) = A\sqrt{1 + \mathrm{dn}(\beta y, m)}$.
    - **Exact relation**: Both ansätze solve Eq. (2.1) for general modulus $m \ge 0$ after repairing the sign of $c_2 A^2$ to $+2 m \beta^2$ (`fle_zeroA_sol17`) and $+2\beta^2$ (`fle_zeroA_sol18`), with the hyperbolic limit $m = 1$ recovering Solution III (`fle_zeroA_sol17_at_one` and `fle_zeroA_sol18_at_one`). With the printed negative signs on $c_2 A^2$, both fail Eq. (2.1) at $m = 1/2, \beta = 1, A = 1, y = 0$: `erratum_sec3_sol17_non_solution` and `erratum_sec3_sol18_non_solution`.
13. **Section 3.4, Solutions XIX and XX (`esfle2.tex`, Eqs. (4.6), (4.8))**:
    - **Printed**: Eq. (4.6) prints $c_2 A^2 = -2\sqrt{1 - m}\beta^2$ for $\phi = A\sqrt{\mathrm{dn}(\beta y, m) + \sqrt{1 - m}}$, and Eq. (4.8) prints $c_2 A^2 = +2\sqrt{1 - m}\beta^2$ for $\phi = A\sqrt{\mathrm{dn}(\beta y, m) - \sqrt{1 - m}}$.
    - **Exact relation**: The signs on $c_2 A^2$ are reversed: $+2\sqrt{1 - m}\beta^2$ for $\mathrm{dn} + \sqrt{1 - m}$ (`fle_zeroA_sol19`) and $-2\sqrt{1 - m}\beta^2$ for $\mathrm{dn} - \sqrt{1 - m}$ (`fle_zeroA_sol20`). Counterexample at $m = 3/4, \beta = 1, A = 1, y = 0$: `erratum_sec3_sol19_c2`.
14. **Section 3.4, Solutions XXIII, XXIX, XXXI, XXXIII, XXXIV (`esfle2.tex`, Eqs. (4.14), (4.26), (4.30), (4.34), (4.36))**:
    - **Printed & exact relations**:
      - Eq. (4.14) (Solution XXIII): $(1 + B) c_1 A^4 = -\frac{3}{4}(B - 1)[B^2 - (1 - m)]\beta^2$ (printed $+ (1 - m)$ instead of $- (1 - m)$; repaired in `fle_zeroA_sol23`).
      - Eq. (4.26) (Solution XXIX): $(1 - \sqrt{m} B) c_1 A^4$ (printed $c_3 A^4$ for $c_1 A^4$; repaired in `fle_zeroA_sol29`).
      - Eq. (4.30) (Solution XXXI): $(B + 1) c_1 A^4 = -3 B [(1 - m) B - m]\beta^2$ (printed without $(B + 1)$ and with $1$ for $m$). Counterexample: `erratum_sec3_sol31_c1`. Amended in `fle_zeroA_sol31`.
      - Eq. (4.34) (Solution XXXIII): $[(1 - m) B - m] c_1 A^4 = -3 B (B + 1)\beta^2$ (printed with extraneous $m^2$ and $-B[3m^2 + (2 + 4m - 3m^2)B]\beta^2$). Counterexample: `erratum_sec3_sol33_c1`. Amended in `fle_zeroA_sol33`.
      - Eq. (4.36) (Solution XXXIV): $|B| c_2 A^2 = 2[3m - 2(2m - 1)|B| - (1 - m)|B|^2]\beta^2$ and $|B| c_1 A^4 = -3(1 - |B|)(m + (1 - m)|B|)\beta^2$. Counterexample: `erratum_sec3_sol34_coeffs`. Amended in `fle_zeroA_sol34`.

### 4. Sections 4–5 and Appendices A & AI Discrepancies

15. **Section 4 parity enumeration (`esfle2.tex`, lines 914 and 968) and Section 4.2 coefficients (Eqs. (5.13), (5.16)–(5.17), (5.19), (5.21))**:
    - **Printed**: Line 914 lists Solution VI as odd (`V` is even and `VI` is odd), and line 968 lists Solutions V, IX, XI, XVI, XXXI as the five odd solutions (`IX` and `XI` are even, whereas `VI`, `XII`, `XIV`, `XVI`, `XXXI` are the five odd solutions, verified in `HyperbolicTrigPower.lean` and `JacobiSolutions.lean`). Equations (5.13), (5.16)–(5.17), (5.19), (5.21) inherit the corresponding Section 3 coefficient expressions (`nonlocalFLE_odd_sol1`–`nonlocalFLE_odd_sol5`).
16. **Section 5.1, Solution IV (`esfle2.tex`, Eq. (6.17))**:
    - **Printed**: $c_1 A^{4n} = -\frac{B n + n + 1}{n^2}$.
    - **Exact relation**: Differentiating $\phi(y) = A (B + y^2)^{-1/(2n)}$ yields $c_1 A^{4n} = -\frac{(2n + 1) B}{n^2}$. Counterexample at $n = 1, A = 1, B = 2, y = 0$: `erratum_sec5_sol4_coeffs`. Amended in `genFLE_zeroA_sol4`.
17. **Appendix A, Solution I (`esfle2.tex`, Eq. (A4))**:
    - **Printed**: $B^2 = A^2$ and $c_2 = 3 c_1 A$ for $\phi(y) = A + B\sech(\beta y)$.
    - **Exact relation**: Differentiating $\phi(y) = A + B\sech(\beta y)$ yields $B^2 = 2 A^2$ and $c_2 = -3 c_1 A$. Counterexample at $A = 1, B = 1, \beta = 1, y = 0$: `erratum_appA_sol1_B`. Amended in `halfGen_sol1`.
18. **Appendix A, Solutions II–VII and IX–XXIV (`esfle2.tex`, Eqs. (A5)–(A77))**:
    - **Printed & exact relations**:
      - **Solution II (Eqs. (A6)–(A8), (A12)–(A13))**: The sign on $c_2$ is reversed in Eqs. (A6)–(A8) (printing $-c_2 B$, $-2 c_2 B$, and $-c_2$ in place of $+c_2 B$, $+2 c_2 B$, and $+c_2$) and correspondingly in Eqs. (A12)–(A13) ($c_2 A = +3 D \beta^2$ in Case I, and $c_2 A = -3 c_1 A^2 y_{\pm} + 3 D (2 D^2 - 1)\beta^2$ in Case II); repaired in `halfGen_sol2`, `halfGen_sol2_case1`, and `halfGen_sol2_case2`.
      - **Solution III (Eq. (A15))**: Prints $c_2 A = 6(1 - 2|B|)\beta^2$ for the exact relation $c_2 A = -6(1 - 2|B|)\beta^2$ (`halfGen_sol3`).
      - **Solution IV (Eqs. (A17), (A20))**: Prints $c_2 D = c_3 + c_1 D^2$ and $(3 c_1 D + c_2) A = -6(1 - 2|B|)\beta^2$ for the exact relations $c_2 D = -(c_3 + c_1 D^2)$ and $(3 c_1 D + c_2) A = 6(1 - 2|B|)\beta^2$ (`halfGen_sol4`, `halfGen_sol4_quadratic_reduction`).
      - **Solution V (Eq. (A24))**: Prints $c_2 = 3 c_1 B$ for $c_2 = -3 c_1 B$ (`halfGen_sol5`).
      - **Solution VI (Eq. (A25))**: Prints $B > 1$ for $D > 1$ (`halfGen_sol6`).
      - **Solution VII (Eq. (A28))**: Matching the $(D + \cos(\beta y))^{-3}$ term requires the additional compatibility condition $2 B^2 - A B D - A^2 = 0$ (equivalently $(A + 2 B D)(B D - A) = 2 B^2 (D^2 - 1)$), which is omitted from Eq. (A28) and included in `halfGen_sol7`.
      - **Solution IX (Eqs. (A31)–(A32))**: Eq. (A32) prints $|c_1| A^2 = -9 / D$ and omits the relation between $B$ and $D$; the exact relations proved in `halfGen_sol9` are $3 B = -D$ and $2 D c_1 A^2 = -9$ (alongside $c_3 = c_1 A^2$ and $c_2 = -2 c_1 A$).
      - **Solutions X–XV and XVII–XXI (Eqs. (A34), (A36), (A38), (A40), (A44), (A47), (A49), (A51), (A53), (A55))**: Constant-shift solutions of Eq. (A1) require a negative sign on $c_2$ ($c_2 = -3 c_1 A$ in Eqs. (A34), (A36), (A38), (A40), (A44); $c_2 = -3 c_1 B$ in Eq. (A47); $c_2 = -3 c_1 F$ in Eq. (A49); $c_2 = -3 c_1 D$ in Eqs. (A51), (A53), (A55)), whereas the printed equations carry $+3 c_1 \cdot$ (with Eq. (A53) printing $c_3 = 3 c_1 D$ and Eq. (A49) printing $B$ for $F$ in both $c_2$ and $c_3$). In addition: Eqs. (A34), (A36), (A40), (A44) print $c_3 = 2 c_2 A^2$ for $c_3 = 2 c_1 A^2$; Eq. (A36) prints $|c_1| B^2 = 2\beta^2$ for $2 m \beta^2$; Eq. (A38) prints $|c_1| A^2 = \beta^2$ for $(1 + m)\beta^2 / 2$; Eq. (A49) prints $|c_1| F^2 = -(1 + m)\beta^2 / 2$ for $+(1 + m)\beta^2 / 2$; Eq. (A51) prints $|c_1| A^2 = 8 m \beta^2$ whereas `halfGen_sol19` proves $c_1 A^2 = -8\beta^2 / \sqrt{m}$; and Eq. (A53) prints $6\sqrt{m}$ for $6\sqrt{1 - m}$ (`halfGen_sol10`–`halfGen_sol15`, `halfGen_sol17`–`halfGen_sol21`).
      - **Solution XVI (Eq. (A45))**: Prints $A\mathrm{dn}(\beta y, m)$ as the second term in place of $\frac{A\sqrt{1 - m}}{\mathrm{dn}(\beta y, m)}$ as stated in the preceding prose (`halfGen_sol16`).
      - **Solutions XXII–XXIV (Eqs. (A61), (A68), (A72)–(A73), (A75)–(A76))**: Eqs. (A61) and (A68) omit the linear factor $y$ on $3 D [\dots] y$. In Solution XXIV, Eq. (A72) has an extraneous factor of $B$ on the left-hand side (exact: $c_3 + 2 c_2 B + 3 c_1 B^2 = [6 m D^2 - (1 + m)]\beta^2$), Eq. (A73) omits the factor $B$ in $(3 c_1 B + c_2) A$, and substituting $y = z - D$ into Eq. (A75) (which has $+2(D^2 - 1)(m D^2 - 1)$) yields $+2$ rather than $-2$ in Eq. (A76): $2 m D z^3 - (1 + m) z^2 - (1 + m) D z + 2 = 0$ (`halfGen_sol22`–`halfGen_sol24`, `halfGen_sol22_cubic_reduction`–`halfGen_sol24_cubic_reduction`).
19. **Appendix AI, Solutions XXV, XXVIII, XXIX, XXXIII, XXXV, XXXVI (`esfle2.tex`, Eqs. (A81), (A87), (A89), (A96)–(A97), (A101), (A103))**:
    - **Printed & exact relations**:
      - Eq. (A81) (Solution XXV): $c_1 A^2 = -2\beta^2$ (printed $-\beta^2$; counterexample `erratum_appAI_sol25_c1`).
      - Eq. (A87) (Solution XXVIII): $c_1 A^2 = -2 m \beta^2$ (printed $-2\beta^2$; counterexample `erratum_appAI_sol28_c1`).
      - Eqs. (A89) and (A97) (Solutions XXIX and XXXIII): $c_3 = +\frac{(1 + m)\beta^2}{2}$ (printed $-\frac{(1 + m)\beta^2}{2}$; counterexample `erratum_appAI_sol29_c3`), and Eq. (A96) uses $\sqrt{1 - m}/\mathrm{dn}(\beta y, m)$ as the first summand as stated in the preceding prose.
      - Eq. (A101) (Solution XXXV): prints $2 b$ for $2 c_1$.
      - Eq. (A103) (Solution XXXVI): $c_1 A^2 = -\frac{8\beta^2}{\sqrt{m}}$ (printed $-8\sqrt{m}\beta^2$; counterexample `erratum_appAI_sol36_c1`).

## Source & Attribution

- **Title**: *Hyperbolic, Trigonometric and Periodic Solutions of Local and Nonlocal Fokas-Lennels Equations*
- **Author(s)**: Avinash Khare, Avadh Saxena
- **Copyright**: Copyright © 2026 Avinash Khare, Avadh Saxena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29019 (`arXiv:2609.29019v1`); arXiv nlin.PS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all analytical definitions, traveling-wave PDE-to-ODE reductions, exact hyperbolic, trigonometric, power-law, and Jacobi elliptic solution families, nonlocal parity lifts, one-parameter generalized Fokas–Lennels reductions, and $n = 1/2$ cubic reductions in `esfle2.tex` (`arXiv:2609.29019v1`).

- All declarations reside inside `namespace Papers.arxiv_2609_29019` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Parameter-form Jacobi elliptic functions $\mathrm{sn}(u, m)$, $\mathrm{cn}(u, m)$, and $\mathrm{dn}(u, m)$ (`m = k^2`) are built directly on `TauCeti.Real.jacobiSnExt`, `TauCeti.Real.jacobiCnExt`, and `TauCeti.Real.jacobiDnExt` (`PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal`), and hyperbolic identities reuse `TauCeti.Analysis.SpecialFunctions.Hyperbolic` alongside `Mathlib` real and complex calculus.
- Where printed equations in `esfle2.tex` contain sign, factor, or degree discrepancies, the main solution theorems formalize the mathematically exact parameter relations while `Papers/arxiv_2609_29019/Errata.lean` and `## Formalization Notes` document each discrepancy with a compiling counterexample.

## Module Map

- [`Papers/arxiv_2609_29019.lean`](Papers/arxiv_2609_29019/) — Top-level entry point re-exporting all submodules.
- [`Papers/arxiv_2609_29019/Defs.lean`](Papers/arxiv_2609_29019/Defs.lean) — Classical PDE solution predicates (`IsLocalFLESolution`, `IsNonlocalFLESolution`, `IsGenFLESolution`), `travelingWaveAnsatz`, reduced ODE predicates, explicit coefficient formulas, parameter-form Jacobi elliptic and hyperbolic secant API (`jSn`, `jCn`, `jDn`, `sech`), and master second-derivative verification bridges.
- [`Papers/arxiv_2609_29019/LocalFLE.lean`](Papers/arxiv_2609_29019/LocalFLE.lean) — Section 2 traveling-wave ODE reduction, phase integrating factor (Eq. (6)), and Section 2.1 `A ≠ 0` Solutions I–VII (Eqs. (1.3)–(1.17)), positivity bound (Eq. (1.9)), and full PDE lifts.
- [`Papers/arxiv_2609_29019/HyperbolicTrigPower.lean`](Papers/arxiv_2609_29019/HyperbolicTrigPower.lean) — Section 3 (`A = 0`) localized quintic ODE bridges off nodal zeros, Section 3.1 hyperbolic Solutions I–VII (Eqs. (2.2)–(2.15)), Section 3.2 trigonometric Solutions VIII–XII (Eqs. (3.1)–(3.10)), Section 3.3 power-law Solutions XIII–XVI (Eqs. (3.11)–(3.18)), and parity identities.
- [`Papers/arxiv_2609_29019/JacobiSolutions.lean`](Papers/arxiv_2609_29019/JacobiSolutions.lean) — Section 3.4 (`A = 0`) periodic Jacobi elliptic Solutions XVII–XXXIV (Eqs. (4.1)–(4.36)), hyperbolic $m = 1$ limits, and parity identities.
- [`Papers/arxiv_2609_29019/NonlocalAndGeneralized.lean`](Papers/arxiv_2609_29019/NonlocalAndGeneralized.lean) — Section 4 even-amplitude and odd-amplitude nonlocal Fokas–Lennels reductions, odd-amplitude Solutions I–V (Eqs. (5.12)–(5.21)), non-definite parity exclusions for Solutions XXV, XXVI, XXIX, and XXX, and Section 5 generalized Fokas–Lennels reduction and `A = 0` Solutions I–IV (Eqs. (6.10)–(6.17)).
- [`Papers/arxiv_2609_29019/HalfPowerSolutions.lean`](Papers/arxiv_2609_29019/HalfPowerSolutions.lean) — Constant-shift cubic ODE reduction, Appendix AI (`n = 1/2, c₂ = 0, A = 0`) symmetric cubic Solutions XXV–XXXIX (Eqs. (A78)–(A109)), and Appendix A (`n = 1/2, A = 0`) asymmetric cubic Solutions I–XXIV (Eqs. (A1)–(A77)), including cubic and quadratic parameter-ratio reductions.
- [`Papers/arxiv_2609_29019/Errata.lean`](Papers/arxiv_2609_29019/Errata.lean) — Compiling counterexamples for source statement discrepancies and joint intended-domain witnesses for `IsLocalFLESolution` and `IsNonlocalFLESolution`.
- `## Formalization Notes` — Detailed mathematical notes on source discrepancies in `arXiv:2609.29019v1`.
