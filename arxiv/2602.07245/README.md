# Computing with Continued Logarithms (`arXiv:2602.07245`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor typographical slips in the compiled source text (`arXiv:2602.07245`, `clogs.tex`) are documented with formal counterexamples and amended statements in `## Formalization Notes`:

1. **Section 1.2 (line 144)**: Extra `0` printed in the natural compact continued logarithm of $1/19$ (`[-5, 0, 0, 1, 3, 1]` instead of `[-5, 0, 1, 3, 1]`).
2. **Section 3.4 (line 404)**: Sign reversal in the denominator of $\frac{1}{1 - g_n(w)} \ge \frac{8(2n+1)}{2n-1}$ (intended: $\frac{1}{g_n(w) - 1} \ge \frac{8(2n+1)}{2n-1}$).

The following two discrepancies were identified between the compiled LaTeX source (`clogs.tex`, `arXiv:2602.07245`) and the exact mathematical identities during formalization.

### 1. Extra `0` in the Natural Compact Continued Logarithm of $1/19$ (Section 1.2, line 144)

- **Source location**: `clogs.tex` (`arXiv:2602.07245`), Section 1.2, line 144:
  > "...for instance $\phi^{-1}$ becomes $[-1,2,4,4,4,4,\cdots]$, and $1/19$ is $[-5,0,0,1,3,1]$."
- **Note**: Under the natural continued logarithm recurrence $\hat{g}(x) = (2^{-a_0} x - 1)^{-1}$ for $x > 0$ with $a_0 = \lfloor \log_2 x \rfloor$:
  - $x_0 = 1/19 \in [2^{-5}, 2^{-4})$ gives $a_0 = -5$ and $x_1 = (32/19 - 1)^{-1} = 19/13 \in [2^0, 2^1)$,
  - $x_1 = 19/13$ gives $a_1 = 0$ and $x_2 = (19/13 - 1)^{-1} = 13/6 \in [2^1, 2^2)$,
  - $x_2 = 13/6$ gives $a_2 = 1$ and $x_3 = (13/12 - 1)^{-1} = 12 \in [2^3, 2^4)$,
  - $x_3 = 12$ gives $a_3 = 3$ and $x_4 = (12/8 - 1)^{-1} = 2 \in [2^1, 2^2)$,
  - $x_4 = 2$ gives $a_4 = 1$ and $2^{-1} \cdot 2 - 1 = 0$ (termination).
  Thus the natural compact continued logarithm of $1/19$ has a single $0$ after $-5$, namely $[-5, 0, 1, 3, 1] = 2^{-5}(1 + 13/19) = 1/19$. Including a second $0$ evaluates to
  $$[-5, 0, 0, 1, 3, 1] = 2^{-5}\!\left(1 + \frac{1}{1 + \frac{13}{19}}\right) = 2^{-5}\!\left(1 + \frac{19}{32}\right) = \frac{51}{1024} \ne \frac{1}{19}.$$
- **Formalized counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2602_07245.evalNaturalCompactCL_inv_nineteen_erratum` in `Papers/arxiv_2602_07245/Basic.lean` proves `evalNaturalCompactCL [-5, 0, 0, 1, 3, 1] = 51 / 1024` and `evalNaturalCompactCL [-5, 0, 0, 1, 3, 1] ≠ 1 / 19`.
  - Amended statement: `Papers.arxiv_2602_07245.evalNaturalCompactCL_inv_nineteen` in `Papers/arxiv_2602_07245/Basic.lean` proves `evalNaturalCompactCL [-5, 0, 1, 3, 1] = 1 / 19`.

### 2. Sign Reversal in the Reciprocal Bound for $g_n(w)$ (Section 3.4, line 404)

- **Source location**: `clogs.tex` (`arXiv:2602.07245`), Section 3.4, lines 402–406:
  > "If $1 \leq x \leq 2$, then $\frac{w}{1-w} \leq \frac{1}{8}$, so $g_n(w) \leq 2$ and the first term of its CL is zero. Then
  > $$\frac{1}{1-g_n(w)} \geq \frac{8(2n+1)}{2n-1}$$
  > and the CL continues with $\lfloor \log_2(\frac{8(2n+1)}{2n-1}) \rfloor$ ones et cetera."
- **Note**: For $1 < x \leq 2$ and $n \geq 1$, $w = \bigl(\frac{x-1}{x+1}\bigr)^2 \in (0, 1/9]$ and $g_n(w) = 1 + \sum_{k=1}^\infty \frac{2n-1}{2n+2k-1} w^k > 1$. Consequently $1 - g_n(w) < 0$, so $(1 - g_n(w))^{-1} < 0 < \frac{8(2n+1)}{2n-1}$. The upper bound $g_n(w) - 1 \leq \frac{2n-1}{8(2n+1)}$ instead yields the positive reciprocal bound $(g_n(w) - 1)^{-1} \geq \frac{8(2n+1)}{2n-1}$, which matches the continued logarithm step $\mathrm{prod}_0(M_n)(w, g_{n+1}(w)) = (g_n(w) - 1)^{-1}$ used immediately afterward on line 406.
- **Formalized counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2602_07245.logTail_erratum_counterexample` in `Papers/arxiv_2602_07245/TrigLog.lean` proves at $x = 2$ ($w = 1/9$) and $n = 1$ that `(1 - logTail 1 w)⁻¹ < 0` and `¬ ((8 * (2 * 1 + 1)) / (2 * 1 - 1) ≤ (1 - logTail 1 w)⁻¹)`.
  - Amended statement: `Papers.arxiv_2602_07245.logTail_initial_prefix` in `Papers/arxiv_2602_07245/TrigLog.lean` proves `(8 * (2 * n + 1)) / (2 * n - 1) ≤ (logTail n w - 1)⁻¹` and the resulting continued logarithm prefix $0$ followed by $\lfloor \log_2 \frac{8(2n+1)}{2n-1} \rfloor$ ones for all $n \geq 1$ and $1 < x \leq 2$.

## Source & Attribution

- **Title**: *Computing with Continued Logarithms*
- **Author(s)**: Michael J. Collins
- **Copyright**: Copyright © 2026 Michael J. Collins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07245 (`arXiv:2602.07245v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Michael J. Collins's paper *Computing with Continued Logarithms* (`arXiv:2602.07245`, `clogs.tex`). Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all declarations live inside `namespace Papers.arxiv_2602_07245`.

The formalization covers all mathematical definitions, algebraic recurrences, analytic series identities, interval bounds, common-prefix transfers, termination proofs, and worked numerical examples across Sections 1–3 of the paper:

- **Section 1 (`Basic.lean`)**: Compact integer continued logarithms $k = \lfloor \log_2 x \rfloor$ and remainders $y = (2^{-k} x - 1)^{-1}$ for $x > 1$; dynamical system representations $g$ on $[1, \infty)$, the impatient system $g'$ on $(0, \infty)$, and the natural system $\hat{g}$ on $(0, \infty)$; run-length equivalence between compact continued logarithms and binary streams over $\{0, 1\}$; interval enclosure and common-prefix transfer; finite continued logarithm termination for rational numbers $p/q \ge 1$; and exact prefix/orbit/stream verifications for $19$, $\pi$, $e$, the golden ratio $\varphi$, the full periodic expansion $[-1, 2, 4, 4, 4, \dots]$ of $\varphi^{-1}$, and $1/19$.
- **Section 2 (`Bihomographic.lean`)**: $2 \times 4$ integer bihomographic matrices $M(x, y) = \frac{a_{00} x y + a_{01} x + a_{02} y + a_{03}}{a_{10} x y + a_{11} x + a_{12} y + a_{13}}$; production matrices $\mathrm{prod}_0$, $\mathrm{prod}_1$, $\mathrm{prod}_{-1}$; consumption matrices $\mathrm{con}_{X,0}$, $\mathrm{con}_{X,1}$, $\mathrm{con}_{Y,0}$, $\mathrm{con}_{Y,1}$; terminal $2 \times 2$ substitutions; arithmetic matrices for $+$, $\times$, $-$, and $/$, together with the first quotient step for $\pi / e$; corner extrema bounds; and boundary stalling along the invariant diagonal $x = y$.
- **Section 3.1 (`Exponential.lean`)**: Bihomographic recurrence $M_n = \begin{pmatrix} 1 & 0 & 0 & n \\ 0 & 0 & 0 & n \end{pmatrix}$ for $y_n(x) = 1 + x/n + x^2/(n(n+1)) + \cdots$ with $y_1(x) = e^x$, analytic bounds $1 \le y_n(x) \le 1 + (e^x - 1)/n < 1 + 2/n$ for $0 \le x \le 1$, initial continued logarithm prefix $0$ followed by $\lfloor \log_2 n - 1 \rfloor$ ones and transition matrix $\widehat{M}_n$, range reduction $e^x = (e^{x/2})^2$, and Section 3.1.1 termination of finite-precision evaluation.
- **Section 3.2 (`Arcsin.lean`)**: Power series expansion $\arcsin x = \sum_{n=0}^{\infty} t_n x^{2n+1}$ on $[-1, 1]$ via the $(1 - t^2)^{-1/2}$ binomial series, bihomographic recurrence $M_n$ for $a_n(w)$ with $\arcsin x = x \, a_1(x^2)$, one-term and multi-term geometric sandwich bounds, common-prefix transfer via $\widehat{M}_n$, and termination of finite-precision evaluation.
- **Sections 3.3–3.4 (`TrigLog.lean`)**: Alternating bihomographic recurrence $M_n$ for $c_n(w)$ with $c_1(x^2) = \cos x$, alternating bounds $1 - \frac{5}{4n(2n-1)} < c_n(w) \le 1$ on $|x| \le \pi/2$ ($w = x^2 < 5/2$), initial continued logarithm prefix $-1, 0$ followed by $\lfloor \log_2((8n^2 - 4n - 5)/5) \rfloor$ ones, range reductions for $\cos$, $\sin$, $\tan$, and $\pi = 6 \arcsin(1/2)$, termination of finite-precision cosine evaluation, and Cayley-transformed bihomographic recurrence for $g_n(w)$ with $\log x = 2 z \, g_1(z^2)$ ($z = \frac{x - 1}{x + 1}$), sandwich bounds, initial prefix $0$ followed by $\lfloor \log_2(8(2n+1)/(2n-1)) \rfloor$ ones, range reductions, and termination of finite-precision logarithm evaluation.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`eq:CLdefinition`, `eq:CLpi`, `eq:CLe`) | `Papers/arxiv_2602_07245/Basic.lean` | `clTerm`, `clNext`, `compactCLOrbit`, `compactCLTerm`, `compactCLPrefix`, `evalCompactCL`, `evalCompactCL_nineteen`, `compactCLPrefix_nineteen`, `rat_compactCL_terminates`, `pi_compactCLPrefix`, `exp_one_compactCLPrefix` |
| Section 1.1 (`eq:dynSys`) | `Papers/arxiv_2602_07245/Basic.lean` | `dynStep`, `dynBit`, `dynOrbit`, `dynCLStream`, `evalDynCL`, `evalDynCLWith`, `compactToDynBits`, `evalDynCL_compactToDynBits`, `dynCLStream_eq_of_mem_Icc`, `rat_dynOrbit_terminates`, `goldenRatio_dynCLStream` |
| Section 1.2 (Impatient & Natural CLs) | `Papers/arxiv_2602_07245/Basic.lean` | `impatientStep`, `impatientStep_of_pos_lt_one`, `naturalStep`, `naturalStep_of_pos_lt_one`, `evalNaturalCompactCL`, `evalSignedCL`, `evalSignedCL_zero_impatient`, `inv_goldenRatio_naturalPrefix`, `inv_goldenRatio_naturalCLTerm`, `evalNaturalCompactCL_inv_nineteen`, `evalNaturalCompactCL_inv_nineteen_erratum` |
| Section 2 (`eq:bihom`, `eq:matx`, `eq:prod01`, `eq:prodNeg1`, `eq:conX`, `eq:conY`, `eq:term`) | `Papers/arxiv_2602_07245/Bihomographic.lean` | `bihomEval`, `bihomEvalZ`, `homogEval`, `prod₀`, `prod₁`, `prodNeg₁`, `conX₀`, `conX₁`, `conY₀`, `conY₁`, `termX₁`, `termX₂`, `termY₁`, `termY₂`, `addMatrix`, `mulMatrix`, `subMatrix`, `divMatrix`, `pi_div_e_first_step`, `bihomEval_mem_corners`, `bihomEval_boundary_stall` |
| Section 3.1 (`eq:yn`) & 3.1.1 | `Papers/arxiv_2602_07245/Exponential.lean` | `expStepMatrix`, `expStep`, `expHorner`, `expTail`, `expTail_succ`, `expTail_one`, `exp_range_reduction`, `expTail_bounds`, `expHatMatrix`, `expTail_initial_prefix`, `expStep_interval_step`, `expTail_interval_propagation`, `expTail_termination` |
| Section 3.2 (`eq:asinSeries`, `eq:asinBound`) | `Papers/arxiv_2602_07245/Arcsin.lean` | `arcsinCoeff`, `hasSum_arcsin`, `arcsinStepMatrix`, `arcsinStep`, `arcsinTail`, `arcsinTail_succ`, `arcsin_eq_mul_arcsinTail`, `arcsinTail_bounds`, `arcsinTail_multiTerm_bounds`, `arcsinHatMatrix`, `arcsinTail_common_prefix_step`, `arcsinStep_interval_step`, `arcsinTail_termination` |
| Section 3.3 (`eq:cosIter`) | `Papers/arxiv_2602_07245/TrigLog.lean` | `cosStepMatrix`, `cosStep`, `cosTail`, `cosTail_succ`, `cosTail_one`, `sq_lt_five_halves_of_abs_le_pi_div_two`, `cosTail_bounds`, `cosHatMatrix`, `cosTail_initial_prefix`, `pi_eq_six_arcsin_half`, `cosStep_interval_step`, `cosTail_termination` |
| Section 3.4 (`eq:logbound`) | `Papers/arxiv_2602_07245/TrigLog.lean` | `logStepMatrix`, `logStep`, `logTail`, `logTail_succ`, `logTail_one`, `log_eq_two_mul_cayley_mul_logTail`, `logTail_bounds`, `cayley_div_one_sub_le_one_eighth`, `logHatMatrix`, `logTail_initial_prefix`, `logTail_erratum_counterexample`, `logStep_interval_step`, `logTail_termination` |
