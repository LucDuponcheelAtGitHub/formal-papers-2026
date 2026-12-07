# The logistic-normal integral and the moments of the logistic-normal distribution

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dan Pirjol, *"The logistic-normal integral and the moments of the logistic-normal distribution"* (`arXiv:2607.07889v2`).

## Source & Attribution

- **Title**: *The logistic-normal integral and the moments of the logistic-normal distribution*
- **Author(s)**: Dan Pirjol
- **Copyright**: Copyright © 2026 Dan Pirjol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07889 (`arXiv:2607.07889v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All results are formally verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms or unproved hypotheses. All definitions, propositions, recursions, series expansions, moment formulas, uniqueness results, quadrature and linear interpolation error bounds, and Algorithm 1 guarantees in Sections 1–6 and Appendices A–C of `paperR1.tex` (`arXiv:2607.07889v2`) are formalized using Mathlib, TauCeti, and PaperLib definitions (`ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.gaussianReal`, `Real.sigmoid`, `TauCeti.Probability.logitNormalMeasure`, `jacobiTheta₂`, `ModularForm.mordellIntegral`, and `ModularForm.jacobiTheta{01,10,11}`).

Eight mathematical formula discrepancies (plus three minor notation notes) in `paperR1.tex` are documented under `## Formalization Notes` below, together with formally verified counterexamples under standard Lean axioms and repaired theorem statements in [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean) and the domain modules. Empirical numerical plots (Figures 1–3) and the external R repository link in Appendix C are outside formal theorem scope.

## Formalization Notes

All references below are to `paperR1.tex` (`arXiv:2607.07889v2`, Dan Pirjol, *The logistic-normal integral and the moments of the logistic-normal distribution*). Each item records a discrepancy between the printed expression in `paperR1.tex` and the exact mathematical identity, together with a verified counterexample and the repaired theorem.

### Mathematical Formula Discrepancies

1. **Section 2, Proposition 2.1 (Eq. (7), `paperR1.tex`, lines 202–207) — exponent in second term of $\varphi(kt, t)$**
   - **Printed expression**:
     $$\varphi(kt, t) = e^{-\frac{1}{2}k^2 t}\sum_{j=0}^{k-2} (-1)^j e^{\frac{1}{2}(j - k + 1)^2 t} + \frac{1}{2}(-1)^{k-1} e^{-(k - 1)^2 t}, \qquad k \ge 2.$$
   - **Discrepancy**: As follows from the Appendix B proof (`paperR1.tex`, lines 1122–1133) via the alternating Gaussian sum formula for $g((n + \frac{1}{2})t, t)$ and Eq. (3), the second term carries the Gaussian exponent $-\frac{1}{2}k^2 t$ rather than $-(k - 1)^2 t$. At $(k, t) = (2, 1)$, the true second term is $-\frac{1}{2}e^{-2}$, whereas the printed formula gives $-\frac{1}{2}e^{-1}$.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2607_07889.erratum_prop2_counterexample` in [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean).
     - Repaired theorems: `Papers.arxiv_2607_07889.logisticNormalIntegral_grid` and `Papers.arxiv_2607_07889.logisticNormalIntegralReal_grid` in [`Basic.lean`](Papers/arxiv_2607_07889/Basic.lean).

2. **Section 3, Eq. (13) (proof of Proposition 3.2, `paperR1.tex`, lines 356–360) — overall sign of $\vartheta_1(v\pi; \tau) h(u - v; \tau)$**
   - **Printed expression**:
     $$A_1(u, v; \tau) - \frac{1}{\tau} e^{\frac{\pi i}{\tau}(u^2 - 2 u v)} A_1\left(\frac{u}{\tau}, \frac{v}{\tau}; -\frac{1}{\tau}\right) = -\frac{i}{2}\vartheta_1(v\pi; \tau) h(u - v; \tau).$$
   - **Discrepancy**: Under the paper's Whittaker–Watson theta convention used in Proposition 3.2 (Eq. (12), line 343) and Eq. (19) (line 440), where $\vartheta_1(v\pi; \tau) = -\vartheta(v; \tau)$ relative to Zwegers's $\vartheta$, the right-hand side carries $+\frac{i}{2}\vartheta_1(v\pi; \tau) h(u - v; \tau)$ rather than $-\frac{i}{2}$. At $(u, v, \tau) = (\frac{1}{2}, \frac{1}{2}, i)$, the true right-hand side evaluates to $+\frac{i}{2}\vartheta_2(0; i) g(0, 2\pi) \ne 0$, which strictly disagrees with $-\frac{i}{2}\vartheta_2(0; i) g(0, 2\pi)$.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2607_07889.erratum_A1mod_counterexample` in [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean).
     - Repaired theorem (unconditional for all $\mathrm{Im}(\tau) > 0$): `Papers.arxiv_2607_07889.appellLerch_mordell_identity` in [`AppellLerchZwegers.lean`](Papers/arxiv_2607_07889/AppellLerchZwegers.lean).

3. **Section 3, Eq. (17) (specialization following Remark 3.1, `paperR1.tex`, lines 399–406, choice (ii) of Eq. (16) at $C = i\pi$, $v = 1/2$)**
   - **Printed expression**:
     $$\vartheta_2(0, q) g(z, t) = 2 e^{-\frac{1}{2}z}\sum_{k=-\infty}^\infty \frac{q^{k^2 + k}}{1 + q^{2k} e^{-z}} + \frac{4\pi}{t} e^{\frac{\pi i z}{t} - \frac{z^2}{2t}} \sum_{k=-\infty}^\infty \frac{q_1^{k^2 - \frac{1}{4}}}{1 + q_1^{2k - 1} e^{\frac{2\pi i}{t}z}}.$$
   - **Discrepancy**: Substituting $v = 1/2$ into Proposition 3.2 (Eq. (12), line 343) produces $(-1)^k$ in the numerator and $1 - q_1^{2k - 1} e^{\frac{2\pi i}{t}z}$ in the denominator of the second bilateral sum. At $(z, t) = (0, 2\pi)$ (where $q = q_1 = e^{-\pi}$), the true second sum evaluates to a strictly negative real value, whereas the printed second sum omits $(-1)^k$ and uses $+$ in the denominator so every term is strictly positive and strictly exceeds the left-hand side.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2607_07889.erratum_choice2_pi_counterexample` in [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean).
     - Repaired theorem: `Papers.arxiv_2607_07889.appellLerch_choice2_pi` in [`AppellLerchSeries.lean`](Papers/arxiv_2607_07889/AppellLerchSeries.lean).

4. **Section 4, Proposition 4.2 (series for $g_1(z, t)$ and definition of $R_2(z, t)$, `paperR1.tex`, lines 584–598)**
   - **Printed expression**:
     $$R_2(z, t) := \frac{i}{2}\frac{\vartheta'_2(\frac{i}{2}z, q)}{\vartheta_2(\frac{i}{2}z, q)} = \frac{1}{2}\tanh z + \sinh z \sum_{k=1}^\infty \frac{1}{\cosh(k t) + \cosh z}.$$
   - **Discrepancy**: From the Jacobi infinite product for $\vartheta_2(w, q)$ (Whittaker & Watson, 1927, p. 489, Problem 15), evaluating $\frac{d}{dz}\log\vartheta_2(\frac{i}{2}z, q)$ differentiates $\log\cos(\frac{i}{2}z) = \log\cosh(z/2)$ to $\frac{1}{2}\tanh(z/2)$ rather than $\frac{1}{2}\tanh z$. At $(z, t) = (1, 1)$, the printed right-hand side exceeds the true logarithmic derivative by $\frac{1}{2}(\tanh 1 - \tanh(1/2)) > 0$, which also shifts the right-hand side of the series expansion for $g_1(z, t)$ (lines 587–590) in Proposition 4.2.
   - **Formalization**:
     - Counterexamples: `Papers.arxiv_2607_07889.erratum_R2def_counterexample` and `Papers.arxiv_2607_07889.erratum_g1Poisson_counterexample` in [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean).
     - Repaired theorems: `Papers.arxiv_2607_07889.theta2LogDerivR2_eq_div` and `Papers.arxiv_2607_07889.genCoshGaussianIntegral_one_theta2_series` in [`LogDerivativePoisson.lean`](Papers/arxiv_2607_07889/LogDerivativePoisson.lean).

5. **Section 4, Proposition 4.3 (`paperR1.tex`, lines 626–643) — spurious $\frac{1}{2}$ factor and negative-$k$ sign in $\varphi_2$**
   - **Printed expressions**:
     $$\varphi_2(kt, t) = (-1)^k e^{-\frac{1}{2}k^2 t}\left(\frac{1}{2}t - \frac{1}{2}\sum_{j=0}^{k-1} (-1)^j t(1 + j^2 t) e^{\frac{1}{2}j^2 t}\right) \quad (k \ge 1, \text{ line 630}),$$
     $$\varphi_2(-kt, t) = -e^{(k + \frac{1}{2})t}\varphi_2((k + 1)t, t) \quad (\text{line 638}).$$
   - **Discrepancy**: By the shift recursion Eq. (25) (`paperR1.tex`, line 489) starting from $\varphi_2(0, t) = \frac{1}{2}t$, there is no $\frac{1}{2}$ factor before $\sum_{j=0}^{k-1}$ in line 630 (matching lines 642–643; at $k = 1$, the printed formula evaluates to $0$ instead of $\frac{1}{2}t e^{-\frac{1}{2}t}$). Moreover, by the even-parity relation Eq. (26) (line 500) for $j = 2$, $\varphi_2(-kt, t) = +e^{(k + \frac{1}{2})t}\varphi_2((k + 1)t, t)$ carries a plus sign rather than a minus sign (at $(k, t) = (1, 1)$, $\varphi_2(-1, 1) = e^{3/2}\varphi_2(2, 1) > 0$ whereas the printed expression is strictly negative).
   - **Formalization**:
     - Counterexamples: `Papers.arxiv_2607_07889.erratum_prop_phi2_sum_counterexample` and `Papers.arxiv_2607_07889.erratum_prop_phi2_neg_counterexample` in [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean).
     - Repaired theorems: `Papers.arxiv_2607_07889.genLogisticNormalIntegral_two_grid` and `Papers.arxiv_2607_07889.genLogisticNormalIntegral_two_neg_grid` in [`GridEvaluations.lean`](Papers/arxiv_2607_07889/GridEvaluations.lean).

6. **Section 4, inline evaluation following Proposition 4.4 (`paperR1.tex`, line 661) — $\varphi_3(\frac{5}{2}t, t)$**
   - **Printed expression**:
     $$\varphi_3\left(\frac{5}{2}t, t\right) = -\frac{1}{8}t^2(12 + t)e^{-3t} + 3 t^2(12 + 9t)e^{-t}.$$
   - **Discrepancy**: Substituting $k = 2$ into Proposition 4.4 (`paperR1.tex`, lines 649–651) yields $-\frac{1}{8}t^2(12 + t)e^{-3t} + \frac{3}{8}t^2(12 + 9t)e^{-2t}$; line 661 omits the factor $\frac{1}{8}$ and prints $e^{-t}$ instead of $e^{-2t}$ in the second term. At $t = 1$, the printed second term exceeds the true term strictly.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2607_07889.erratum_phi3_example_counterexample` in [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean).
     - Repaired theorem: `Papers.arxiv_2607_07889.genLogisticNormalIntegral_three_five_halves` in [`GridEvaluations.lean`](Papers/arxiv_2607_07889/GridEvaluations.lean).

7. **Section 6, Definition 6.1(i) (`paperR1.tex`, lines 783–787) — nome in numerator of $S_2(z, q_1; N)$**
   - **Printed expression**:
     $$S_2(z, q; N) := \sum_{n=-N}^N \exp\left(\frac{2\pi i n z}{t}\right) \frac{q^{n^2 + n}}{1 + q_1^{2n}} = \sum_{n=-N}^N \cos\left(\frac{2\pi n z}{t}\right) \frac{q^{n^2 + n}}{1 + q_1^{2n}}.$$
   - **Discrepancy**: Consistent with Proposition 3.1(i) (Eq. (9), line 253) and the declaration $S_2(z, q_1; N)$ on line 777, the numerator must use $q_1^{n^2 + n}$ ($q_1 = e^{-2\pi^2/t}$) rather than $q^{n^2 + n}$ ($q = e^{-\frac{1}{2}t}$). Using $q^{n^2 + n}$ diverges as $N \to \infty$ whenever $t < 2\pi$ and disagrees with the true partial sum already at $(z, t, N) = (0, 1, 1)$.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2607_07889.erratum_trunc_S2_counterexample` in [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean).
     - Repaired definition: `Papers.arxiv_2607_07889.truncatedTheta4Sum2` in [`NumericalAlgorithm.lean`](Papers/arxiv_2607_07889/NumericalAlgorithm.lean).

8. **Section 6, trapezoidal quadrature formula (`paperR1.tex`, lines 849–855) — denominator and finite-$N_q$ domain**
   - **Printed expression**:
     $$g(z, t) = h \sum_{k=-N_q}^{N_q} \frac{1}{\sqrt{2\pi t}} e^{-\frac{1}{2t}(z - h k)^2} \frac{1}{\cosh(h k z / 2)} + E(h), \qquad |E(h)| \le 10^{-42}\text{ for all } t > 1\text{ at } h = 0.1.$$
   - **Discrepancy**:
     1. The denominator prints $\cosh(h k z / 2)$ (which degenerates to $1$ at $z = 0$ and fails to match the defining integral Eq. (2)) rather than $\cosh(h k / 2)$. At $(z, t, h, N_q) = (0, 2, 1/10, 100)$, the printed sum differs from $g(0, 2)$ by strictly more than $10^{-42}$ (exceeding $10^{-3}$).
     2. Even after correcting the denominator to $\cosh(h k / 2)$, the universal $h$-only bound $|E(h)| \le 10^{-42}$ for all $t > 1$ holds for the **infinite** trapezoidal sum $\sum_{k=-\infty}^\infty$ (proven unconditionally via Poisson summation in `coshGaussianIntegralReal_trapezoidalInf_error_bound_tenth`), whereas for any fixed finite truncation $N_q$ (such as $N_q = 100$ at $h = 1/10$), the omitted tail $|k| > N_q$ violates $|E(h)| \le 10^{-42}$ at sufficiently large $t$ or $|z|$ (e.g. $z = 0, t = 100$, where the omitted $k = 101$ term alone exceeds $10^{-8}$).
   - **Formalization**:
     - Counterexamples: `Papers.arxiv_2607_07889.erratum_Trapez_denom_counterexample` and `Papers.arxiv_2607_07889.erratum_Trapez_finite_counterexample` in [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean).
     - Repaired theorems: `Papers.arxiv_2607_07889.coshGaussianIntegralReal_trapezoidalInf_error_le`, `Papers.arxiv_2607_07889.coshGaussianIntegralReal_trapezoidalInf_error_bound_tenth`, and `Papers.arxiv_2607_07889.coshGaussianIntegralReal_trapezoidal_error_bound` in [`NumericalAlgorithm.lean`](Papers/arxiv_2607_07889/NumericalAlgorithm.lean).

### Notation & Typographical Notes

- **Section 3, line 333 ($\vartheta_1$ scaling in Zwegers's $\mu$-relation)**: Prints $A_1(u, v; \tau) = \mu(u, v; \tau)\vartheta_1(v; \tau)$, omitting the factor $\pi$ in the first argument of Whittaker–Watson's $\vartheta_1(v\pi; \tau)$ (as used in Proposition 3.2, Eq. (12), line 343, and Eq. (13), line 359). Formalized consistently as `appellLerchA1 u v τ = zwegersMu u v τ * jacobiTheta1 (v * Real.pi) τ` in [`AppellLerch.lean`](Papers/arxiv_2607_07889/AppellLerch.lean).
- **Section 4, line 568 ($S_1$ series definition)**: Prints dummy index $k$ in $e^{-\frac{2\pi i}{t}(k - \frac{1}{2})z}$ inside the sum over $n$; formalized consistently with $n$ in `theta2SeriesS1` in [`LogDerivativeSeries.lean`](Papers/arxiv_2607_07889/LogDerivativeSeries.lean).
- **Section 6, Proposition 6.1 error bound (`paperR1.tex`, line 885)**: Prints $\sup_{-\frac{1}{2}t \le q \le \frac{1}{2}t} |\Delta g(z, t)|$ with $q$ under the supremum and $z$ inside; formalized over the primitive cell variable $q \in [-t/2, t/2]$ in `primitiveCellExtension_error_bound_sSup` in [`NumericalAlgorithm.lean`](Papers/arxiv_2607_07889/NumericalAlgorithm.lean).

## Module Map

- [`Papers/arxiv_2607_07889.lean`](Papers/arxiv_2607_07889/): Top-level umbrella re-exporting all formalization modules.
- [`Basic.lean`](Papers/arxiv_2607_07889/Basic.lean): Definitions of $\varphi(z, t)$ and $g(z, t)$ (Eqs. (1)–(2)), bridges to `ProbabilityTheory.gaussianPDFReal` and `Real.sigmoid`, shift and quasi-periodicity recursions (Eqs. (3)–(5)), $g(\pm t/2, t) = e^{-t/8}$ (Eq. (6)), reflection symmetry, and repaired Proposition 2.1 exact alternating Gaussian sum evaluations on integer and half-integer grids.
- [`ModularTransform.lean`](Papers/arxiv_2607_07889/ModularTransform.lean): Fourier transform of $\cosh(\pi\omega)^{-1}$, modular transformation law for $g(z, t)$ (Proposition 2.2, Eq. (8)), and bridges to the canonical Mordell integral `ModularForm.mordellIntegral` (`PaperLib.NumberTheory.ModularForms.MordellIntegral`, Appendix A, Proposition A.1(1),(2),(4),(5)).
- [`JacobiTheta.lean`](Papers/arxiv_2607_07889/JacobiTheta.lean): Whittaker–Watson Jacobi theta functions $\vartheta_1, \vartheta_2, \vartheta_4$, bridges to `ModularForm.jacobiTheta{01,10,11}`, half-period shifts, Jacobi imaginary transformation, full iff zero loci, and real-axis nonvanishing of $\vartheta_2(\frac{i}{2}x; \frac{it}{2\pi})$.
- [`ThetaSeries.lean`](Papers/arxiv_2607_07889/ThetaSeries.lean): Poisson-resummed bilateral Jacobi theta series expansions for $g(z, t)$ (Proposition 3.1(i)–(ii), Eqs. (9)–(10)).
- [`MordellUniqueness.lean`](Papers/arxiv_2607_07889/MordellUniqueness.lean): Holomorphic uniqueness of `ModularForm.mordellIntegral` $z \mapsto h(z; \tau)$ (Appendix A, Proposition A.1(3)), recalled from `ModularForm.mordellIntegral_unique`.
- [`NumericalAlgorithm.lean`](Papers/arxiv_2607_07889/NumericalAlgorithm.lean): Symmetric finite series truncations and evenness preservation (Section 6, Definition 6.1), Section 6 trapezoidal quadrature rule with Poisson-summation and finite-truncation error bounds, bidirectional primitive-cell extension and error bounds (Proposition 6.1), and Appendix C Algorithm 1 exactness and tail error guarantees.
- [`AppellLerch.lean`](Papers/arxiv_2607_07889/AppellLerch.lean): Level-one Appell–Lerch sum $A_1(u, v; \tau)$ (Eq. (11)), Zwegers's $\mu$-function, absolute summability, quasi-periodicity, and bridge to `ModularForm.mordellIntegral` (Section 3, Eq. (14)).
- [`AppellLerchModular.lean`](Papers/arxiv_2607_07889/AppellLerchModular.lean): Pole lattice characterization, removable singularity cancellation at $v = -w$, and anchor-conditional modular transformation identity for $A_1(v + w, v; \tau)$.
- [`AppellLerchSeries.lean`](Papers/arxiv_2607_07889/AppellLerchSeries.lean): Continuum Appell–Lerch series representation for $g(z, t)$ (Proposition 3.2, Eq. (12)) and the four specializations of Remark 3.1 (choices (i) and (ii), Eqs. (15)–(18), derived from Proposition 3.2).
- [`AppellLerchZwegers.lean`](Papers/arxiv_2607_07889/AppellLerchZwegers.lean): Unconditional general-$\tau$ modular transformation identity for $A_1(u, v; \tau)$ (repaired Section 3, Eq. (13); Zwegers Proposition 1.5) via $\tau$-analytic continuation on the upper half-plane.
- [`Derivatives.lean`](Papers/arxiv_2607_07889/Derivatives.lean): Generalized integrals $\varphi_j(z, t)$ and $g_j(z, t)$ (Eqs. (20), (23)–(24)), all-$j$ $z$-derivatives and 1D heat equation (Eqs. (21)–(22)), parity (Eq. (26)), shift recursion (Eq. (25)), Table 1 anchors ($j = 0, 1, 2, 3$), and integration by parts for $\varphi_{2,0}(z, t)$.
- [`GridEvaluations.lean`](Papers/arxiv_2607_07889/GridEvaluations.lean): Exact grid evaluations and negative-$k$ reflection formulas for $\varphi_1$ (Proposition 4.1), repaired $\varphi_2$ (Proposition 4.3), and $\varphi_3$ (Proposition 4.4), together with the linear interpolation error bound (Section 6 footnote).
- [`LogDerivativeSeries.lean`](Papers/arxiv_2607_07889/LogDerivativeSeries.lean): Termwise $z$-derivatives of the bilateral series $S_1, S_2$ and $\vartheta_2(w; \tau)$, definition of $R_2(z, t)$, and unique simple zero of $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$ on the fundamental period rectangle.
- [`LogDerivativePoisson.lean`](Papers/arxiv_2607_07889/LogDerivativePoisson.lean): Whittaker–Watson logarithmic derivative series identity for $R_2(z, t)$ and Poisson-resummed series expansion for $g_1(z, t)$ (Section 4, Proposition 4.2).
- [`LogitNormalMoments.lean`](Papers/arxiv_2607_07889/LogitNormalMoments.lean): Moments $\mathbb{E}[X]$ through $\mathbb{E}[X^4]$ (Section 5, Proposition 5.1), differential moment recursion (Section 5), and general positive-integer polynomial expressibility in $\varphi_j(-\mu, \sigma^2)$ ($0 \le j < p$).
- [`Errata.lean`](Papers/arxiv_2607_07889/Errata.lean): Compiling counterexamples and repaired references for the mathematical discrepancies in `arXiv:2607.07889v2` documented under `## Formalization Notes`.
