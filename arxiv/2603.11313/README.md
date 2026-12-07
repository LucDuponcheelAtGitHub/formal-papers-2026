# Explicit Discrete Solution for Some Optimization Problems and Estimations with Respect to the Exact Solution (`arXiv:2603.11313v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled source `Bollati-Olguin-Tarzia-Arxiv.tex` of `arXiv:2603.11313v1`. For each discrepancy affecting a stated lemma or remark, the formalization retains the literal expression from `arXiv:2603.11313v1`, proves a compiling counterexample on genuine carriers satisfying the paper's standing assumptions, and proves the amended statement under standard Lean axioms.

1. **Section 3.1, Lemma 3 (lines 632–638): unguarded sign of $g q$ in $C_2$.**
   - *Source statement*: For any $g \in \mathbb{R}$, $|J_1(g) - J_1^h(g)| \approx C_2 h$ with $C_2 = \frac{1}{2} x_0^3 y_0 g q \left| -\frac{5}{24}\frac{g x_0}{q} + \frac{1}{3} - \frac{1}{2}\frac{b - z_d}{q x_0} \right|$.
   - *Note*: Because $g \in \mathbb{R}$ is unconstrained in $(P_1)$, when $g q < 0$ the prefactor $g q$ makes $C_2 < 0$, whereas $|J_1(g) - J_1^h(g)| / h \ge 0$ converges to $|C_2|$.
   - *Counterexample & repair*: `counterexample_c2Stated` (`DistributedControl.lean`, at $x_0 = y_0 = M_1 = b = z_d = q = 1$, $g = -1$); repaired limit proved in `tendsto_costJ1_sub_discreteCostJ1_div_meshStep` with `c2Corr`.

2. **Section 3.2, Lemma 6 & Remark 2 (lines 827–848): omitted $|q|$ factor in $C_{2\alpha}$.**
   - *Source statement*: $|J_{1\alpha}^h(g) - J_{1\alpha}(g)| \approx C_{2\alpha} h$ where line 830 writes $C_{2\alpha} = \frac{1}{2} x_0^3 y_0 |g| \left| \frac{g x_0}{q}\left(-\frac{5}{24} - \frac{7}{6\alpha x_0} - \frac{2}{\alpha^2 x_0^2}\right) + \frac{1}{3} + \frac{3}{2\alpha x_0} + \frac{2}{\alpha^2 x_0^2} + \frac{b - z_d}{q x_0}\left(-\frac{1}{2} - \frac{2}{\alpha x_0}\right) \right|$, and Remark 2 states $C_{2\alpha} \to C_2$ as $\alpha \to \infty$.
   - *Note*: Comparing with Eq. (43) (line 818), which carries the prefactor $\frac{1}{2} x_0^3 y_0 g q h$, the factor $|q|$ was omitted when passing from line 818 to line 830. Consequently, for $|q| \ne 1$, the stated $C_{2\alpha}$ differs from $\lim_{h \to 0^+} |J_{1\alpha}^h(g) - J_{1\alpha}(g)| / h$ by a factor of $|q|$ and does not converge to $C_2$ as $\alpha \to \infty$.
   - *Counterexample & repair*: `counterexample_c2RobinStated` (`DistributedControlRobin.lean`, at $x_0 = y_0 = \alpha = M_1 = b = z_d = g = 1$, $q = 2$); amended statements proved in `tendsto_costJ1Robin_sub_discrete_div_meshStep` and `tendsto_c2RobinCorr_atTop` with `c2RobinCorr`.

3. **Section 3.2, Lemma 7(b) (Eqs. (44)–(48), lines 855–911) and Lemma 8 (lines 920–939): omitted $\frac{2}{\alpha^2 x_0^2}$ term from $-x_0 A_{5\alpha}'(0)$ in $C_{3\alpha}^*$ and $C_{4\alpha}$, and exponent/subscript typos in $C_{5\alpha}, C_{6\alpha}$.**
   - *Source statement*: Eq. (48) (line 903) defines $C_{3\alpha}^* = \frac{q}{3 x_0^2} \frac{A_{2\alpha} A_{4\alpha} + \left(\frac{5}{24} + \frac{7}{6\alpha x_0}\right) A_{1\alpha}}{A_{4\alpha}^2}$, lines 907–909 define $C_{4\alpha}$ using the same linear coefficient $\frac{5}{24} + \frac{7}{6\alpha x_0}$, and lines 933–938 define $C_{5\alpha}$ and $C_{6\alpha}$ using $C_{3\alpha}^*$ (with two occurrences of $g_{\mathrm{op}}$ in place of $g_{\alpha_{\mathrm{op}}}$ on line 933 and missing squares on $C_{3\alpha}^*$ in the coefficients $120$ and $80$ on line 934).
   - *Note*: From Eq. (45) (lines 866–867), $\lim_{h \to 0^+} A_{5\alpha}(h) / h = -\frac{1}{x_0}\left(\frac{5}{24} + \frac{7}{6\alpha x_0} + \frac{2}{\alpha^2 x_0^2}\right)$, so the $\frac{2}{\alpha^2 x_0^2}$ term also enters $C_{3\alpha}^*$ and $C_{4\alpha}$, and propagates into $C_{5\alpha}$ and $C_{6\alpha}$.
   - *Counterexamples & repair*: `counterexample_c3RobinStated`, `counterexample_c4RobinStated`, `counterexample_c5RobinStated`, and `counterexample_c6RobinStated` (`DistributedControlRobin.lean`, on strictly positive parameters $x_0 = y_0 = \alpha = M_1 = q = b = z_d = 1$); repaired limits proved in `tendsto_gRobinOp_sub_gRobinHop_abs_div_meshStep`, `tendsto_costJ1Robin_opt_sub_discrete_div_meshStep`, `tendsto_hNorm_robinState_opt_div_meshStep`, and `tendsto_hNorm_partialX_robinState_opt_div_meshStep` with `c3RobinCorr`, `c4RobinCorr`, `c5RobinCorr`, and `c6RobinCorr`.

4. **Section 4.2, Lemma 13(a) (Eqs. (66)–(67), lines 1234–1247): sign in $B_{2\alpha}$.**
   - *Source statement*: $q_{\alpha_{\mathrm{op}}}^h = q_{\alpha_{\mathrm{op}}} - B_{1\alpha}\frac{g h}{6} - B_{2\alpha}\frac{g h^2}{24 x_0}$ with $B_{2\alpha} = \left(1 - \frac{2}{\alpha x_0}\right)\left(D_{1\alpha} + \frac{M_2}{x_0^3}\right)^{-1}$.
   - *Note*: Solving $\frac{d}{dq} J_{2\alpha}^h(q) = 0$ in the proof (line 1277) gives the $h^2$ numerator $-g h^2\left(\frac{x_0}{12} + \frac{1}{6\alpha}\right)$, which factors as $-\frac{g h^2}{24 x_0}\left(1 + \frac{2}{\alpha x_0}\right)\left(D_{1\alpha} + \frac{M_2}{x_0^3}\right)^{-1}$, i.e. $1 + \frac{2}{\alpha x_0}$ rather than $1 - \frac{2}{\alpha x_0}$.
   - *Counterexample & repair*: `discreteCostJ2Robin_qRobinHopCorr_lt_stated` (`FluxControlRobin.lean`, at $x_0 = y_0 = \alpha = M_2 = g = b = z_d = 1$, $n = 1$) shows that `qRobinHopCorr` achieves strictly smaller discrete cost than `qRobinHopStated`; global optimality of `qRobinHopCorr` is proved in `discreteCostJ2Robin_unique_minimizer`.

5. **Section 5.1, Lemma 16(b) (Eq. (78), line 1526): un-absoluted $g$ in $C_{14}$.**
   - *Source statement*: $|J_3^h(b_{\mathrm{op}}^h) - J_3(b_{\mathrm{op}})| \approx C_{14} h$ with $C_{14} = \frac{x_0^2 y_0 g}{2} |\cdots|$ in line 1526.
   - *Note*: For $g < 0$, the prefactor $g$ makes $C_{14} < 0$, whereas the absolute error ratio is non-negative and converges to $|C_{14}|$ (matching $|g|$ in $C_{12}$ on line 1470).
   - *Counterexample & repair*: `not_tendsto_abs_discreteCostJ3_bhop_sub_costJ3_bop_div_meshStep_c14Stated` (`TemperatureControl.lean`, at $x_0 = y_0 = M_3 = q = z_d = 1$, $g = -1$); repaired limit proved in `tendsto_abs_discreteCostJ3_bhop_sub_costJ3_bop_div_meshStep` with `c14Corr`.

6. **Section 5.1, Lemma 17(b) (Eq. (80), lines 1532–1551) and Section 5.2, Lemma 20(b) (lines 1664–1681): factor $\sqrt{1/2}$ vs. $\sqrt{1/3}$ in $C_{16} = C_{16\alpha}$.**
   - *Source statement*: $\left\|\partial_x u^h_{b_{\mathrm{op}}^h} - \partial_x u_{b_{\mathrm{op}}}\right\|_H \approx C_{16} h$ and $\left\|\partial_x u^h_{\alpha b_{\alpha_{\mathrm{op}}}^h} - \partial_x u_{\alpha b_{\alpha_{\mathrm{op}}}}\right\|_H \approx C_{16\alpha} h$ with $C_{16\alpha} = C_{16} = |g|\sqrt{\frac{x_0 y_0}{2}}$ (lines 1550, 1679).
   - *Note*: Both continuous and discrete temperature profiles depend on $b$ solely through an additive constant $+b$, so their $x$-derivatives are independent of $b$. By Section 2, Lemma 1 (line 464), the exact $L^2(\Omega)$ derivative error for every $h = x_0 / n$ is $\widetilde{C}_1 h = |g|\sqrt{\frac{x_0 y_0}{3}}\,h$.
   - *Counterexamples & repair*: `not_tendsto_hNorm_partialX_discreteState_bhop_sub_div_meshStep_c16Stated` (`TemperatureControl.lean`) and `counterexample_c16RobinStated` (`TemperatureControlRobin.lean`, at $x_0 = y_0 = \alpha = M_3 = g = q = z_d = 1$); exact identities and limits proved with `c16Corr = c16RobinCorr = |g| * Real.sqrt (x₀ * y₀ / 3)`.

7. **Section 5.2, Lemma 18 (Eq. (86), lines 1598–1605) & Remark 9 (lines 1683–1685): mesh-dependent term $+\frac{h}{6}$ retained in $C_{12\alpha}$.**
   - *Source statement*: $|J_{3\alpha}^h(b) - J_{3\alpha}(b)| \approx C_{12\alpha} h$ where line 1602 includes $-b\left(\frac{x_0}{2} + \frac{2}{\alpha} + \frac{h}{6}\right)$ inside $C_{12\alpha}$, and Remark 9 states $C_{12\alpha} \to C_{12}$ as $\alpha \to \infty$.
   - *Note*: The $+\frac{h}{6}$ term originates from the $O(h^2)$ contribution in Eq. (85) (line 1587). Retaining $+\frac{h}{6}$ makes $C_{12\alpha}$ depend on $h$ when $b \ne 0$ and prevents $\lim_{\alpha \to \infty} C_{12\alpha} = C_{12}$ for fixed $h > 0$.
   - *Counterexamples & repair*: `c12RobinStated_ne_of_meshStep` and `not_tendsto_c12RobinStated_atTop_c12` (`TemperatureControlRobin.lean`, at $x_0 = y_0 = \alpha = g = q = z_d = 1$, $b = 6$); amended statements proved in `tendsto_abs_discreteCostJ3Robin_sub_costJ3Robin_div_meshStep` and `tendsto_c12RobinCorr_atTop` with $h$-independent `c12RobinCorr`.

8. **Section 7, Lemma 21 (lines 2035–2040) and Lemma 22 (lines 2218–2224): un-absoluted $g$ in $D_1, \widetilde{D}_1, D_2, \widetilde{D}_2$.**
   - *Source statement*: $\|u - \widetilde{u}^h\|_H \le D_1 h^2$ and $\|\partial_x u - \partial_x \widetilde{u}^h\|_H \le \widetilde{D}_1 h$ (and analogously for $u_\alpha - \widetilde{u}_\alpha^h$ with $D_2, \widetilde{D}_2$), where $D_1 = D_2 = \sqrt{\frac{x_0 y_0}{120}}\,g$ and $\widetilde{D}_1 = \widetilde{D}_2 = \sqrt{\frac{x_0 y_0}{12}}\,g$.
   - *Note*: Taking $\sqrt{g^2} = |g|$ rather than $g$ (cf. $C_1, \widetilde{C}_1$ in Section 2, where $g < 0$ is explicitly treated in Lemma 1(a)(ii)) is required when $g < 0$, since for $g < 0$ the right-hand sides $D_1 h^2$ and $\widetilde{D}_1 h$ are strictly negative while the $L^2(\Omega)$ norms are strictly positive.
   - *Counterexample & repair*: `not_hNorm_improved_le_stated_of_neg_g` (`ImprovedSchemes.lean`, at $x_0 = y_0 = \alpha = q = b = 1$, $n = 2$, $g = -1$); repaired exact equalities and bounds proved in `hNorm_exactState_sub_improvedState_eq` and `hNorm_exactRobinState_sub_improvedRobinState_eq` with `d1Corr`, `d1TildeCorr`, `d2Corr`, and `d2TildeCorr`.

9. **Section 2, inline display for $A_\alpha^{-1}$ (line 528): sign typo in row 3, last column.**
   - *Source statement*: The $(n+1) \times (n+1)$ inverse matrix $A_\alpha^{-1}$ prints $-(1 + 2\alpha h)$ in row 3, column $n + 1$, whereas every other entry in column $n + 1$ has positive sign $+(1 + (r - 1)\alpha h)$ (for 1-based row $r$).
   - *Note*: With $-(1 + 2\alpha h)$ in row 3, last column, $A_\alpha A_\alpha^{-1} \ne I$ whenever $n \ge 3$ (e.g., at $n = 3, \alpha = 1, h = 1$, entry $(2, 3)$ of $A_\alpha A_\alpha^{-1,\mathrm{stated}}$ equals $12 \ne 0$).
   - *Counterexample & repair*: `robinMatrixInvStated` and `not_robinMatrix_mul_robinMatrixInvStated` (`StateSystems.lean`); the true inverse `robinMatrixInv` (`Defs.lean`) satisfies $A_\alpha A_\alpha^{-1} = I$ and $A_\alpha^{-1} A_\alpha = I$ (`robinMatrix_mul_inv`, `robinMatrixInv_mul` in `StateSystems.lean`).

10. **Section 5.1, Eqs. (73) and (79) (lines 1438, 1509): subscript and factor typos in $b_{\mathrm{op}}$ and $\frac{d}{db} J_3^h(b)$.**
    - *Source statement*: Line 1438 prints $1 + M / x_0$ in the denominator of $b_{\mathrm{op}}$ (instead of $1 + M_3 / x_0$), and line 1509 prints an extraneous factor $b$ in the linear perturbation term $-\frac{x_0 y_0}{2} g b h \left(\frac{x_0}{2} + \frac{h}{6}\right)$ of $\frac{d}{db} J_3^h(b)$.
    - *Note*: The formalization uses $M_3$ (`bop` in `TemperatureControl.lean`) and the exact derivative of $J_3^h(b)$, matching the paper's own minimizer formulas in Eq. (76) (`bhop`) and `discreteCostJ3_unique_minimizer`.

11. **Section 2 & Section 7, Eqs. (20)–(21) and (95)–(96) (lines 406–419, 2000–2005): explicit $n \ge 2$ scope for the Dirichlet tridiagonal systems.**
    - *Source statement*: The classical and improved $n \times n$ Dirichlet systems $A v^h = T^h$ and $A w^h = \widetilde{T}^h$ are displayed with first row $(-2, 1, 0, \dots)$ / $-g h^2 - b$ and last row $(0, \dots, -1, 1)$ / $-q h$ (resp. $-q h + g h^2 / 2$).
    - *Note*: For these first and last rows to be distinct (and for the three-point backward Neumann stencil to reference $x_{n-1}$), $n \ge 2$ is implicitly required. Accordingly, `dirichletMatrix_mulVec_eq_iff` (`StateSystems.lean`) and `dirichletMatrix_mulVec_improved_iff` (`ImprovedSchemes.lean`) carry the explicit hypothesis `2 ≤ n`.

## Source & Attribution

- **Title**: *Explicit Discrete Solution for Some Optimization Problems and Estimations with Respect to the Exact Solution*
- **Author(s)**: Julieta Bollati, Mariela C. Olguín, Domingo A. Tarzia
- **Copyright**: Copyright © 2026 Julieta Bollati, Mariela C. Olguín, Domingo A. Tarzia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.11313 (`arXiv:2603.11313v1`); DOI: https://doi.org/10.3390/axioms15030190; *Axioms* 15 (2026), 190
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, finite-difference schemes, explicit continuous and discrete optimal controls, finite-step and asymptotic convergence bounds, convective-to-Dirichlet $\alpha \to \infty$ limits, double-convergence diagrams, and second-order three-point boundary discretizations of `arXiv:2603.11313v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional hypotheses.

All analytical Sections 1–5 and 7 of `arXiv:2603.11313v1` are formalized (Section 6 contains numerical plots and error tables illustrating the theoretical bounds of Sections 2–5; its concrete benchmark parameter set is instantiated in `section6_benchmark_instantiation`). Several constant and sign discrepancies in intermediate asymptotic formulas of `arXiv:2603.11313v1` are documented in `## Formalization Notes` alongside compiling counterexamples and sharp amended theorems.

## Mathematical Carriers

All declarations live in `namespace Papers.arxiv_2603_11313` and are stated on shared `Mathlib` and `PaperLib` carriers:

- **Domain and differential operators**: $\Omega = (0, x_0) \times (0, y_0) \subset \mathbb{R}^2$ (`rectDomain`), mixed boundary portions $\Gamma_1, \Gamma_2, \Gamma_3$, and partial derivatives / planar Laplacian built from `deriv`.
- **Function-space norms**: $H = L^2(\Omega)$ via `MeasureTheory.lpNorm · 2 (volume.restrict (rectDomain x₀ y₀))`, $Q = L^2(\Gamma_2)$ via `MeasureTheory.lpNorm · 2 (volume.restrict (Ioo 0 y₀))`, and $B = H^{1/2}(\Gamma_1)$ combining $L^2(0, y_0)$ with `MeasureTheory.slobodeckijHalfSeminormSq` from `PaperLib.Analysis.Sobolev.FractionalInterval.Basic`.
- **Finite-difference systems & optimization**: tridiagonal matrices `Matrix (Fin n) (Fin n) ℝ` and `Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` (`Matrix.mulVec`), global optimality via `IsLeast`, and single/double asymptotic limits via `Filter.Tendsto` on `Filter.atTop` and `Filter.atTop ×ˢ Filter.atTop`.

## Section-to-Module Mapping

| Paper Section | Lean Module(s) | Summary |
|:--- |:--- |:--- |
| Sections 1, 2, 7 (definitions) | `Papers/arxiv_2603_11313/Defs.lean`, `Papers/arxiv_2603_11313/MeshIntegrals.lean` | Domain $\Omega$, boundary portions $\Gamma_1, \Gamma_2, \Gamma_3$, $L^2(\Omega)$ / $L^2(\Gamma_2)$ / $H^{1/2}(\Gamma_1)$ norms, mesh integral reductions, exact and piecewise-linear states, finite-difference matrices, and cost functionals $J_i, J_{i\alpha}, J_i^h, J_{i\alpha}^h$ ($i = 1, 2, 3$). |
| Sections 1 & 2 | `Papers/arxiv_2603_11313/StateSystems.lean` | Verification of continuous mixed boundary value problems $(S)$ and $(S_\alpha)$, matrix inverses $A^{-1}$ and $A_\alpha^{-1}$, unique nodal solutions of $(S^h)$ and $(S_\alpha^h)$, nodal monotonicity, first-order $O(h)$ $L^2(\Omega)$ state and $\partial_x$ error estimates, and $\alpha \to \infty$ convergence. |
| Section 3 (3.1 & 3.2) | `Papers/arxiv_2603_11313/DistributedControl.lean`, `Papers/arxiv_2603_11313/DistributedControlRobin.lean` | Distributed internal-energy optimal control problems $(P_1)$, $(P_1^h)$, $(P_{1\alpha})$, and $(P_{1\alpha}^h)$, explicit optimal controls $g_{\mathrm{op}}, g_{\mathrm{op}}^h, g_{\alpha_{\mathrm{op}}}, g_{\alpha_{\mathrm{op}}}^h$, $O(h)$ convergence constants $C_2$–$C_6$ and $C_{2\alpha}$–$C_{6\alpha}$, $\alpha \to \infty$ limits, and joint $(h, \alpha) \to (0, +\infty)$ double convergence. |
| Section 4 (4.1 & 4.2) | `Papers/arxiv_2603_11313/FluxControl.lean`, `Papers/arxiv_2603_11313/FluxControlRobin.lean` | Boundary heat-flux optimal control problems $(P_2)$, $(P_2^h)$, $(P_{2\alpha})$, and $(P_{2\alpha}^h)$, explicit optimal controls $q_{\mathrm{op}}, q_{\mathrm{op}}^h, q_{\alpha_{\mathrm{op}}}, q_{\alpha_{\mathrm{op}}}^h$, finite-$h$ norm identities, $O(h)$ constants $C_7$–$C_{11}$ and $C_{7\alpha}$–$C_{11\alpha}$, $\alpha \to \infty$ limits, and joint double convergence. |
| Section 5 (5.1 & 5.2) | `Papers/arxiv_2603_11313/TemperatureControl.lean`, `Papers/arxiv_2603_11313/TemperatureControlRobin.lean` | Boundary temperature optimal control problems $(P_3)$, $(P_3^h)$, $(P_{3\alpha})$, and $(P_{3\alpha}^h)$ on $H^{1/2}(\Gamma_1)$, explicit optimal controls $b_{\mathrm{op}}, b_{\mathrm{op}}^h, b_{\alpha_{\mathrm{op}}}, b_{\alpha_{\mathrm{op}}}^h$, $O(h)$ constants $C_{12}$–$C_{16}$ and $C_{12\alpha}$–$C_{16\alpha}$, $\alpha \to \infty$ limits, and joint double convergence. |
| Section 7 | `Papers/arxiv_2603_11313/ImprovedSchemes.lean` | Three-point backward Neumann and forward Robin discretizations $(\widetilde{S}^h)$ and $(\widetilde{S}_\alpha^h)$, ghost-point elimination equivalence, and second-order $O(h^2)$ $L^2(\Omega)$ state and $O(h)$ $\partial_x$ error identities and bounds. |
| Umbrella & Benchmark | `Papers/arxiv_2603_11313/Umbrella.lean` | Public re-export of all modules and joint instantiation on the Section 6 benchmark parameters. |
