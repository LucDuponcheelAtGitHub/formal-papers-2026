# $F$-Contraction with an Auxiliary Function and Its Application to Terrain-Following Airplane Navigation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled source `sn-article.tex` (`arXiv:2603.10556v1`).

### 1. Super-Metric Triangle Axiom Quantifier & Example 1 Domain (`sn-article.tex:311–342`)

- **Source location**: Definition 6 (`sn-article.tex:311–329`) and Example 1 (`sn-article.tex:331–342`).
- **Note**:
  1. Axiom 3 of Definition 6 reads *"there exist two distinct sequences $(\xi_n)$ and $(\zeta_n)$ in $W$ satisfying $\eth(\xi_n, \zeta_n) \to 0$"* rather than universally quantifying over all sequences $(\xi_n), (\zeta_n)$ with $\eth(\xi_n, \zeta_n) \to 0$.
  2. Example 1 states $W = [0, \infty)$ instead of $W = [0, 1]$ (the domain in Karapınar–Khojasteh, 2022). On $[0, \infty)$, for any $s \in \mathbb{R}$, taking $\zeta = 2s + 4$ (when $s \ge 1$), $\xi_n = 1/(n+1)$, and $\zeta_n = 0$ gives $\eth(\xi_n, \zeta_n) \to 0$, $\limsup_{n\to\infty} \eth(\xi_n, \zeta) \le 1$, and $\limsup_{n\to\infty} \eth(\zeta_n, \zeta) = s + 2 > s$.
- **Lean witness & repair**:
  - `IsSuperMetric` (`PaperLib/Topology/MetricSpace/SuperMetric.lean`) uses the intended universal quantification over sequences.
  - `Papers.arxiv_2603_10556.not_isSuperMetric_ex1Dist` (`Papers/arxiv_2603_10556/Examples.lean`) proves that `ex1Dist` is not a super-metric on $[0, \infty)$ for any $s \in \mathbb{R}$.
  - `Papers.arxiv_2603_10556.isSuperMetric_ex1Dist_Icc` proves that the restriction to $[0, 1]$ (`karapinarKhojastehDist`) is a super-metric with $s = 4$.

### 2. Moving-Endpoint Triangle Step in Lemmas 7, 8, 13, Theorems 9, 14, and Corollaries 11, 17 (`sn-article.tex:506–635`, `820–829`, `1158–1274`, `1405–1414`)

- **Source location**: Lemma 7 (`sn-article.tex:506–546`), Lemma 8 (`sn-article.tex:547–595`), Theorem 9 (`sn-article.tex:597–635`), Corollary 11 (`sn-article.tex:820–829`), Lemma 13 (`sn-article.tex:1158–1187`), Theorem 14 (`sn-article.tex:1236–1274`), and Corollary 17 (`sn-article.tex:1405–1414`).
- **Note**:
  1. Definition 6 bounds $\limsup_{n\to\infty} \eth(\zeta_n, \zeta) \le s \limsup_{n\to\infty} \eth(\xi_n, \zeta)$ only for a **fixed** point $\zeta \in W$. In `sn-article.tex:540`, `578–591`, and `1186`, the super-metric inequality is applied with a moving third sequence ($\xi_{n+1}$ or $\xi_{n+\kappa}$ in place of fixed $\zeta$).
  2. In Lemma 8 (`sn-article.tex:547–595`), asymptotic regularity $\lim_{n\to\infty} \eth(\xi_n, \xi_{n+1}) = 0$ in a complete super-metric space (even a complete metric space) does not imply convergence of Picard iterates without summability of step lengths or a Cauchy condition on the orbit (for example, $T(n) = n + 1$ on $\mathbb{N}$ endowed with $d(m, n) = |\sqrt{m} - \sqrt{n}|$).
  3. Corollaries 11 and 17 are stated for arbitrary complete super-metric spaces as direct consequences of Theorems 9 and 14 for continuous contractions, and therefore inherit the same need for explicit Picard orbit convergence or a triangle-type bound.
- **Lean witness & repair**:
  - `Papers.arxiv_2603_10556.exists_isSFContraction_not_isAsymptoticallyRegular` (`Papers/arxiv_2603_10556/Examples.lean`) constructs a non-uniform super-metric space $(\mathbb{N}, d, 1)$ and an $S^F$-contraction $T : \mathbb{N} \to \mathbb{N}$ that is not asymptotically regular.
  - `Papers.arxiv_2603_10556.exists_isAsymptoticallyRegular_not_convergent` (`Papers/arxiv_2603_10556/Examples.lean`) constructs a complete metric (hence complete super-metric) space $(\mathbb{N}, d, 1)$ and an asymptotically regular map whose Picard orbit diverges.
  - `Papers.arxiv_2603_10556.isAsymptoticallyRegular_of_isSFContraction` (`SFContraction.lean`) and `isAsymptoticallyRegular_of_isBianchiniSFContraction` (`BianchiniSFContraction.lean`) establish asymptotic regularity (Lemmas 7 and 13) under `IsUniformSuperMetric`.
  - `Papers.arxiv_2603_10556.isPicardOperator_of_isSFContraction_of_converges`, `isPicardOperator_of_isSFContraction_of_triangle` (`SFContraction.lean`, Theorem 9), `isPicardOperator_of_isBianchiniSFContraction_of_converges`, and `isPicardOperator_of_isBianchiniSFContraction_of_triangle` (`BianchiniSFContraction.lean`, Theorem 14) establish the Picard-operator conclusions under explicit orbit convergence or a triangle-type bound `d a b ≤ d a c + d c b` (where `_of_triangle` covers metric spaces with $p = 1$, while $p > 1$ $d_p$ spaces are covered via `_of_converges` and `Application.lean`).
  - For Corollary 11, `Papers.arxiv_2603_10556.isPicardOperator_of_continuous_isSFContraction_of_converges` and `isPicardOperator_of_continuous_isSFContraction_of_triangle` (`SFContraction.lean`) give the super-metric formulations under $d$-sequential continuity together with orbit convergence or a triangle bound, alongside the metric-space version `isPicardOperator_of_continuous_isSFContraction`.
  - For Corollary 17, `Papers.arxiv_2603_10556.isPicardOperator_of_continuous_isBianchiniSFContraction_of_converges` and `isPicardOperator_of_continuous_isBianchiniSFContraction_of_triangle` (`BianchiniSFContraction.lean`) give the super-metric formulations under $d$-sequential continuity together with orbit convergence or a triangle bound, alongside the metric-space version `isPicardOperator_of_continuous_isBianchiniSFContraction`.

### 3. Example 3 Super-Metric Claim (`sn-article.tex:638–649`)

- **Source location**: Example 3 (`sn-article.tex:638–649`).
- **Note**: The piecewise function $\eth$ on $W = [0, 1]$ defined by $\eth(\xi, \zeta) = \xi\zeta$ for $\xi \ne \zeta \in (0, 1)$, $\eth(\xi, \xi) = 0$, $\eth(0, \zeta) = \zeta$ for $\zeta \in (0, 1)$, and $\eth(1, \zeta) = 1 - \zeta/2$ for $\zeta \in [0, 1)$ does not satisfy Axiom 3 of Definition 6 for any $s \ge 1$: taking $\zeta = 0$, $\xi_n = 1/(n+2)^2$, and $\zeta_n = 1/2$ yields $\eth(\xi_n, \zeta_n) = \frac{1}{2(n+2)^2} \to 0$ and $\eth(\xi_n, 0) = \frac{1}{(n+2)^2} \to 0$, whereas $\eth(\zeta_n, 0) = 1/2 \not\to 0$.
- **Lean witness & repair**:
  - `Papers.arxiv_2603_10556.not_isSuperMetric_ex3Dist` (`Papers/arxiv_2603_10556/Examples.lean`) proves that `ex3Dist` is not a super-metric for any $s \in \mathbb{R}$.
  - `Papers.arxiv_2603_10556.ex3_contraction_ineq` and `ex3_iterate_tendsto_zero` (`Examples.lean`) verify that the contractive inequality and Picard orbit convergence $\Upsilon^n u \to 0$ still hold directly for `ex3Dist`.

### 4. Example 6 Pair $(\xi, \zeta) = (1, 3)$ (`sn-article.tex:1289–1371`)

- **Source location**: Example 6 (`sn-article.tex:1289–1371`).
- **Note**: With $W = \{1, 2, 3, 4\}$, $\Upsilon(1) = \Upsilon(4) = 2$, $\Upsilon(2) = \Upsilon(3) = 3$, and $S(\xi, \zeta) = 1$ for $\xi \ne \zeta$, at $(\xi, \zeta) = (1, 3)$ one has $L(1, 3) = \eth(2, 1) + \eth(3, 1) = 49 + 676 = 725$, whereas $C(1, 3) = \eth(1, 1) + \eth(2, 1) = 49$ and $D(1, 3) = \eth(3, 3) + \eth(3, 3) = 0$, so $\max\{C(1, 3), D(1, 3)\} = 49 < 725 = L(1, 3)$. Since every $F \in \mathcal{F}$ is strictly increasing, $\omega + F(725) \le F(49)$ cannot hold for any $\omega > 0$.
- **Lean witness & repair**:
  - `Papers.arxiv_2603_10556.not_isBianchiniSFContraction_ex6T` (`Papers/arxiv_2603_10556/BianchiniExamples.lean`) proves that `ex6T` is not a Bianchini $S^F$-contraction for any $F$.
  - `Papers.arxiv_2603_10556.isBianchiniSFContractionWith_ex6T_repaired` proves that setting $\Upsilon(1) = 3$ (leaving $\Upsilon(2) = \Upsilon(3) = 3$ and $\Upsilon(4) = 2$) makes the map a Bianchini $(S^F, F(4018) - F(725))$-contraction for every $F \in \mathcal{F}$, while `isPicardOperator_ex6T` verifies that the original map `ex6T` is still a Picard operator with fixed point $3$.

### 5. Theorem 20 One-Sided Gain Bound & Positive Shift $a > 0$ (`sn-article.tex:1590–1710`)

- **Source location**: Theorem 20 (`sn-article.tex:1590–1710`).
- **Note**:
  1. Condition `(F₂)` (`sn-article.tex:1595`) bounds the quotient $(\mathcal{G}K\varkappa_n(\xi) - \mathcal{G}K\varkappa_{n-1}(\xi)) / (\varkappa_n - \varkappa_{n-1} - a) < -1 + e^{(\Delta_n - \Delta_{n+1} - \omega)/p}$ only from above without controlling the sign of the denominator $\varkappa_n - \varkappa_{n-1} - a$ when multiplying Eq. (33) (`sn-article.tex:1660`). On $C([0, 0], \mathbb{R})$ with $\gamma = 0$, $\mathcal{G}K = -3I$, $\varkappa_0 \equiv 1$, and $a = p = \omega = \delta = S = 1$, the iterates are $\varkappa_n \equiv (-2)^n$, satisfying both `(F₁)` and `(F₂)` while $\|\varkappa_n\| = 2^n \to \infty$.
  2. Taking $S(\xi, \zeta) = \zeta + a$ with $a > 0$ (`sn-article.tex:1609`) gives $u_n = \mathrm{auxSum}(d_p, S, \varkappa_{n+1}, \varkappa_n) = \Delta_{n+1} + a^p \ge a^p > 0$ (`sn-article.tex:1613`), which cannot tend to $0$ as $n \to \infty$, contradicting $\omega + F(u_{n+1}) \le F(u_n)$ (`sn-article.tex:1704–1706`) by axiom `(W2)` of $F \in \mathcal{F}$.
- **Lean witness & repair**:
  - `Papers.arxiv_2603_10556.not_tendsto_of_appth_F1_F2` (`Papers/arxiv_2603_10556/Application.lean`) constructs the diverging trajectory sequence $\varkappa_n \equiv (-2)^n$ satisfying `(F₁)` and `(F₂)`.
  - `Papers.arxiv_2603_10556.not_wardowski_step_of_pos_shift` and `not_isSFContraction_const_add_rpowDist` (`Application.lean`) prove that $a > 0$ prevents the Wardowski contraction inequality on `TrajectorySpace ξ₀ ξ₁` for every $F \in \mathcal{F}$.
  - `Papers.arxiv_2603_10556.flightFeedbackOp_isPicardOperator_of_isSFContraction_of_cauchy`, `flightFeedbackOp_isPicardOperator_of_isSFContraction`, and `flightFeedbackOp_converges_of_twoSided_gain_bound` (`Application.lean`) prove uniform convergence of Eq. (28) to a control $\varkappa^*$ satisfying $\mathcal{G}K\varkappa^* = \gamma$ when $a = 0$ and the two-sided gain bound holds.

### 6. Innermost Integral Upper Limit in the Section 4 ODE Formula (`sn-article.tex:1529`) & Remark 1(2) Denominator Guard (`sn-article.tex:388–392`)

- **Source location**: Section 4 ODE solution formula (`sn-article.tex:1522–1531`) and Remark 1(2) (`sn-article.tex:388–392`).
- **Note**:
  1. In `sn-article.tex:1529`, the innermost integral in the iterated formula for $\sigma[\xi(t)]$ prints the upper limit as $t_3$ (the variable of integration) rather than $t_2$. Using the intended upper limit $t_2$ in `iteratedAircraftAngle` (`Papers/arxiv_2603_10556/Application.lean`) yields the exact solution to the third-order pitch-plane ODE Eq. (30) (`iteratedAircraftAngle_ode`).
  2. In Remark 1(2), the exponential ratio bound divides by `auxSum d S x y`; `isSFContractionWith_log_add_iff` (`Papers/arxiv_2603_10556/SFContraction.lean`) includes the explicit nonzero-denominator guard `auxSum d S x y ≠ 0` matching Definition 9 (`IsSFContractionWith`) without requiring an extra idempotence assumption on $S$.

## Source & Attribution

- **Title**: *$F$-Contraction with an Auxiliary Function and Its Application to Terrain-Following Airplane Navigation*
- **Author(s)**: Irom Shashikanta Singh, Yumnam Mahendra Singh
- **Copyright**: Copyright © 2026 Irom Shashikanta Singh, Yumnam Mahendra Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10556v1 (`arXiv:2603.10556v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, examples, and the terrain-following flight control application from Sections 1–4 of Irom Shashikanta Singh and Yumnam Mahendra Singh, *$F$-Contraction with an Auxiliary Function and Its Application to Terrain-Following Airplane Navigation* (`arXiv:2603.10556v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Where individual statements in the preprint omit necessary hypotheses or contain computational slips (documented in `## Formalization Notes`), the formalization includes both compiling counterexamples for the literal statements and sharp amended theorems under the exact additional conditions needed for the proofs to hold.

## Module Structure

- [`Papers/arxiv_2603_10556/Defs.lean`](Papers/arxiv_2603_10556/Defs.lean): Definitions of asymptotic regularity, orbital sequential continuity, classical contractions (Reich, Bianchini, Kannan $F$), and auxiliary-function contractions ($S^B$, $S^K$, $S^F$, Kannan $S^F$, and Bianchini $S^F$) over super-metric spaces (`PaperLib.Topology.MetricSpace.SuperMetric`).
- [`Papers/arxiv_2603_10556/SFContraction.lean`](Papers/arxiv_2603_10556/SFContraction.lean): Section 1 fixed-point theorems (Theorems 1–4: Reich, Bianchini, Batra–Gupta–Sahni, Bessem Samet), Proposition 6 (via `PaperLib`), and Section 2 results (Remark 1, Lemmas 7–8, Theorem 9, and Corollaries 10–12).
- [`Papers/arxiv_2603_10556/BianchiniSFContraction.lean`](Papers/arxiv_2603_10556/BianchiniSFContraction.lean): Section 3 contraction hierarchy (Figure 1), asymptotic regularity (Lemma 13), Picard-operator theorem (Theorem 14), and corollaries (Corollaries 15–19, including Theorem 5 via Corollary 16).
- [`Papers/arxiv_2603_10556/Examples.lean`](Papers/arxiv_2603_10556/Examples.lean): Examples 1–3 (`sn-article.tex:331–342`, `402–484`, `638–804`) and counterexamples to Lemmas 7 and 8.
- [`Papers/arxiv_2603_10556/BianchiniExamples.lean`](Papers/arxiv_2603_10556/BianchiniExamples.lean): Examples 4–6 (`sn-article.tex:917–1078`, `1082–1153`, `1276–1376`) separating $S^K$-, Kannan $S^F$-, and Bianchini $S^F$-contractions, together with a counterexample and repair for Example 6.
- [`Papers/arxiv_2603_10556/Application.lean`](Papers/arxiv_2603_10556/Application.lean): Section 4 terrain-following feedback operator Eq. (28) on $C([\xi_0, \xi_1], \mathbb{R})$ with $d_p(f, g) = \|f - g\|_\infty^p$, the nested exponential integral solving the third-order pitch-plane ODE Eq. (30), counterexamples to Theorem 20, and sharp repaired convergence theorems.
