# `arxiv-2609.11158` — On the Log-Concavity of the Composite Bessel Function $x^\alpha J_\nu(\beta x^\gamma)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, standard Lean axioms) formalization of:

> O. Kounchev and H. Render, *On the log-concavity of the composite Bessel function $x^\alpha J_\nu(\beta x^\gamma)$*, `arXiv:2609.11158v1` (2026).

## Formalization Notes

The four items below record minor statement discrepancies identified in the compiled LaTeX source `ArticleKounchevRender2026Version___6__ARXIV.tex` (`arXiv:2609.11158v1`), each supported by a compiling Lean counterexample on genuine objects satisfying all standing assumptions of the paper together with the corresponding sharp theorem.

### 1. Strict positivity of $v(x^\alpha)$ at $\alpha = 0$ (Section 2, line 336)

- **Source location**: `arXiv:2609.11158v1`, `ArticleKounchevRender2026Version___6__ARXIV.tex`, Section 2, line 336 (immediately following `\label{eqnupower}`).
- **Note**: After establishing $v(x^\alpha) = \alpha x^{2\alpha - 2}$, the text states that $v(x^\alpha) > 0$ for all $\alpha \ge 0$ and $x > 0$. At $\alpha = 0$, $x^0 = 1$ is constant, so $v(x^0)(x) = 0$.
- **Counterexample**: `CompositeBessel.laguerreDet_rpow_zero` (`Papers/arxiv_2609_11158/LaguerreDeterminant.lean`) proves `laguerreDet (fun t : ℝ ↦ t ^ (0 : ℝ)) x = 0` for all $x \in \mathbb{R}$.
- **Amended statements**: `CompositeBessel.laguerreDet_rpow_pos` proves $0 < v(t^\alpha)(x)$ under $\alpha > 0$ and $x > 0$, while `CompositeBessel.laguerreDet_rpow_nonneg` proves $0 \le v(t^\alpha)(x)$ under $\alpha \ge 0$ and $x > 0$.

### 2. Nontriviality hypothesis in the converse of Theorem `Thm1qVersion` (Section 3, lines 406–424)

- **Source location**: `arXiv:2609.11158v1`, `ArticleKounchevRender2026Version___6__ARXIV.tex`, Section 3, Theorem `Thm1qVersion` (lines 406–412).
- **Note**: `Thm1qVersion` omits the nontriviality hypothesis $f \ne 0$ (stated explicitly in the preceding Proposition `Thmpositive2`). In the proof (`v'(f) = q' f^2`), the implication from monotonicity of $v(f)$ to monotonicity of $q$ requires $f$ not to vanish identically on $(a, b)$; for the zero solution $f \equiv 0$, $v(f) \equiv 0$ is both increasing and decreasing regardless of whether $q$ is monotone.
- **Counterexample**: `CompositeBessel.not_monotoneOn_neg_of_laguerreDet_zero_sol` (`Papers/arxiv_2609_11158/OdeMonotonicity.lean`) constructs $q(x) = -x \in C^1(0, 1)$ and the solution $f \equiv 0$ of $f'' + q f = 0$ on $(0, 1)$, proving that `laguerreDet 0` is monotone increasing on $(0, 1)$ while $q$ is not monotone increasing on $(0, 1)$.
- **Amended statements**: `CompositeBessel.monotoneOn_laguerreDet_of_monotoneOn` and `CompositeBessel.antitoneOn_laguerreDet_of_antitoneOn` establish the forward directions unconditionally for all solutions, while `CompositeBessel.monotoneOn_laguerreDet_iff_monotoneOn_Ioo` and `CompositeBessel.antitoneOn_laguerreDet_iff_antitoneOn_Ioo` establish the equivalences under the explicit nontriviality hypothesis `∃ x ∈ Ioo a b, f x ≠ 0`.

### 3. Parameter subscript in the Section 4 boundary-limit corollary (Corollary 15, Section 4, lines 774–797)

- **Source location**: `arXiv:2609.11158v1`, `ArticleKounchevRender2026Version___6__ARXIV.tex`, Section 4, Corollary 15 (lines 774–779) and proof (lines 795–796).
- **Note**: Corollary 15 states that if $\nu^2 > \frac{1}{4\gamma^2}$ and $\alpha \ge \frac{1}{2}$, then $v(F_{\alpha,\beta,\gamma,\nu}) > 0$ on $(0, \infty)$ provided $\lim_{x \to 0} v(F_{1,\beta,\gamma,\nu})(x) = 0$ (and line 795 prints $\lim_{x \to 0} F_{1,\beta,\gamma,\nu}(x) = 0$). As shown by the proof's appeal to `ThmMain12` and by the subsequent proof of `ThmMainIB` (lines 809–813), the intended boundary condition is $\lim_{x \to 0^+} v(F_{1/2,\beta,\gamma,\nu})(x) = 0$. Under the printed condition at parameter $1$, the conclusion can fail when $\nu < 0$.
- **Counterexample**: `CompositeBessel.counterexample_corollary_compositeCylinder_one` (`Papers/arxiv_2609_11158/CylinderFunctions.lean`) takes the genuine cylinder function $C = J_{-1/2}$ with $\alpha = \frac{1}{2}$, $\beta = 1$, $\gamma = 2$, and $\nu = -\frac{1}{2}$ (which satisfies $\nu \notin \{-1, -2, \dots\}$, $\nu^2 = \frac{1}{4} > \frac{1}{16} = \frac{1}{4\gamma^2}$, $\alpha \ge \frac{1}{2}$, and $\lim_{x \to 0^+} v(F_{1, 1, 2, -1/2})(x) = \lim_{x \to 0^+} \frac{2}{\pi}(4 x^2 + \sin(2 x^2)) = 0$) and proves that $v(F_{1/2, 1, 2, -1/2})(x) < 0$ for some $x > 0$.
- **Formalized statement**: `CompositeBessel.laguerreDet_compositeCylinder_pos_of_tendsto_half` proves that $v(F_{\alpha,\beta,\gamma,\nu}) > 0$ on $(0, \infty)$ for every nontrivial cylinder function $C_\nu$ satisfying $\nu^2 > \frac{1}{4\gamma^2}$, $\alpha \ge \frac{1}{2}$, and $\lim_{x \to 0^+} v(F_{1/2,\beta,\gamma,\nu})(x) = 0$.

### 4. Missing lower bound $\nu > -1$ in Corollary 18 (Section 5, lines 1023–1027)

- **Source location**: `arXiv:2609.11158v1`, `ArticleKounchevRender2026Version___6__ARXIV.tex`, Section 5, Corollary 18 (lines 1023–1027).
- **Note**: Corollary 18 asserts that $v(\mathcal{J}_\nu(\beta x^\gamma))$ takes negative values near $0$ when $\gamma \in (0, \frac{1}{2})$, without stating $\nu > -1$ beyond the paper's standing assumption $\nu \notin \{-1, -2, \dots\}$ (Section 1, line 142). By Proposition 17(2) (`PropAsym0`, `asym2`), near $x = 0^+$ one has
  $$v(\mathcal{J}_\nu(\beta x^\gamma))(x) \sim x^{2\gamma - 2} \frac{2\gamma - 1}{\nu + 1} \frac{\gamma \beta^2}{2},$$
  whose leading coefficient is negative for $\gamma \in (0, \frac{1}{2})$ when $\nu > -1$, but strictly positive when $\nu < -1$.
- **Counterexample**: `CompositeBessel.counterexample_corollary_weightedBesselJ_neg_three_halves` (`Papers/arxiv_2609_11158/WeightedBessel.lean`) sets $\nu = -\frac{3}{2}$ (satisfying $\nu \notin \{-1, -2, \dots\}$), $\beta = 1 > 0$, and $\gamma = \frac{1}{4} \in (0, \frac{1}{2})$, and proves that $0 < v(\mathcal{J}_{-3/2}(x^{1/4}))(x)$ eventually as $x \to 0^+$.
- **Amended statements**: `CompositeBessel.eventually_laguerreDet_weightedBesselJ_neg_nhdsGT_zero` and `CompositeBessel.exists_pos_laguerreDet_weightedBesselJ_neg` establish negativity near $0^+$ for $\gamma \in (0, \frac{1}{2})$ under $\nu > -1$, while `CompositeBessel.eventually_laguerreDet_weightedBesselJ_pos_nhdsGT_zero_of_lt_neg_one` proves positivity near $0^+$ under $\nu < -1$ with $\nu \notin \{-1, -2, \dots\}$.

## Source & Attribution

- **Title**: *On the log-concavity of the composite Bessel function $x^αJ_{ν}\left( βx^γ\right) $*
- **Author(s)**: O. Kounchev, H. Render
- **Copyright**: Copyright © 2026 O. Kounchev, H. Render (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11158 (`arXiv:2609.11158v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic and differential identities, small-argument asymptotic expansions, global positivity criteria, monotonicity classifications, and strict log-concavity corollaries in Sections 1--5 of `arXiv:2609.11158v1`. Every declaration builds unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Generalizations beyond the printed statements**: In Section 5, `eqFalpha`, `ThmIncrease`, the partial converse for monotonicity on $(0, \infty)$, `ThmMainIC`, and `ThmMainID` are proved for all $\alpha \in \mathbb{R}$ without requiring $\alpha \ne \frac{1}{2}$, because the formal proofs differentiate $x^{2 - 2\alpha} v(F_{\alpha, \beta, \gamma, \nu})(x)$ directly via the first-order differential identity for $v(F_{\alpha, \beta, \gamma, \nu})$ rather than dividing by $1 - 2\alpha$. Similarly, the `Ioo`-to-`IsOpen` generalizations of Section 3 (`Prop1`, `Thm1qVersion`, `ThmPderivative`, `Thm2Monotdiffeq`) apply to arbitrary open convex domains including $(0, \infty)$.
- **Source discrepancies**: Four minor statement discrepancies in `arXiv:2609.11158v1` are documented in `## Formalization Notes` with compiling counterexamples and sharp amended theorems.

All declarations reside in `namespace CompositeBessel`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_11158.lean` | Re-export umbrella importing all five leaf modules. |
| `LaguerreDeterminant.lean` | Laguerre determinant functional `laguerreDet`, $2 \times 2$ determinant identity, log-concavity/convexity equivalences on $(a, b)$ and strict log-concavity of $\lvert f \rvert$ on zero-free intervals, product rule (`Prop0`), chain rule (`eqcomposition`), Cauchy uniqueness for $f'' + p f' + q f = 0$, and quadratic positivity (`Thmpositive2`). |
| `OdeMonotonicity.lean` | $C^1$ regularity and first-order ODE for $v(f)$ (`Prop1`, `eqvde`), zero-drift derivative and monotonicity equivalence (`Thm1qVersion`), integrating-factor derivative identity (`ThmPderivative`, `eqPderivative`), monotonicity criteria for $\frac{e^P}{p} v(f)$ (`Thm2Monotdiffeq`), and Riccati/spherical Bessel benchmarks. |
| `WeightedBessel.lean` | Composite Bessel function `compositeBesselJ` and weighted Bessel function `weightedBesselJ` ($\mathcal{J}_\nu$), parity, analyticity, power series, factorization `eqJid`, small-argument asymptotics across all three parameter regimes (`PropAsym0`), and amended Corollary 18 with `-3/2` sign-reversal counterexample. |
| `CylinderFunctions.lean` | Cylinder-function predicate `IsCylinderFunction` instantiated on `Real.besselJ ν` for all $\nu \in \mathbb{R}$, unbounded simple zeros via Sturm--Picone comparison, composite cylinder ODE (`eqGdiff`), positivity criteria (`ThmPositiveF`, `ThmMainIA`/`ThmMainA`), monotonicity classification of $v(F_{1/2,\beta,\gamma,\nu})$ (`ThmMain12`), and repaired Section 4 Corollary 15 with counterexample. |
| `CompositePositivity.lean` | `ThmMainIB`, weighted derivative identity (`eqFalpha`), weighted monotonicity (`ThmIncrease`) and its partial converse, `ThmMainIC`, positivity of $v(\mathcal{J}_\nu(\beta x^\gamma))$ for $\gamma \ge 1/2$ and `eqvJnu`, `ThmMainID` ($0 < \gamma < 1/2$), strict log-concavity of $\lvert J_{\alpha,\beta,\gamma,\nu}\rvert$, and concrete Figure 1--3 and non-vacuity benchmarks. |

## Source Correspondence Table

| Source item (`ArticleKounchevRender2026Version___6__ARXIV.tex`) | Lean declaration(s) (`CompositeBessel.*`) | Notes |
|:--- |:--- |:--- |
| Abstract & Section 1, `\label{eqdefv}` (`lines 60–69, 96–125`) | `laguerreDet`, `laguerreDet_eq_det`, `deriv_deriv_log_eq_neg_laguerreDet_div_sq`, `concaveOn_log_iff_laguerreDet_nonneg`, `convexOn_log_iff_laguerreDet_nonpos`, `strictConcaveOn_log_abs_of_laguerreDet_pos`, `concaveOn_log_abs_of_laguerreDet_pos` | Positivity/nonvanishing hypotheses made explicit for $\log$ and $\log \lvert f \rvert$. |
| Section 1, `\label{eqvJnu}` (`lines 143–149`) | `laguerreDet_besselJ_pos` | Proved via `ThmMainIC` at $\alpha = 0, \beta = 1, \gamma = 1$. |
| Section 1 & Section 4, `\label{ThmMainIA}` / `\label{ThmMainA}` (`lines 198–202, 595–616`) | `laguerreDet_compositeCylinder_pos_of_sq_le`, `laguerreDet_compositeCylinder_eq_of_half` (`eqFABCD`) | Proved for every nontrivial cylinder function $C_\nu$ of order $\nu$. |
| Section 1 & Section 4, `\label{ThmMainIB}` (`lines 206–211, 801–815`) | `compositeCylinder_besselJ`, `laguerreDet_compositeBesselJ_pos_of_half_le` | Unconditional on $\nu \ge -\frac{1}{2\gamma}$. |
| Section 1 & Section 5, `\label{ThmMainIC}` (`lines 289–296, 1139–1189`) | `laguerreDet_compositeBesselJ_pos_and_monotoneOn`, `laguerreDet_compositeBesselJ_pos_of_abs_le`, `monotoneOn_rpow_mul_laguerreDet_compositeBesselJ` | Generalized to all $\alpha \in \mathbb{R}$ (including $\alpha = 1/2$). |
| Section 1 & Section 5, `\label{ThmMainID}` (`lines 300–310, 1209–1261`) | `laguerreDet_compositeBesselJ_pos_of_lt_half`, `laguerreDet_compositeBesselJ_quarter_two_pos` | Generalized to all $\alpha \in \mathbb{R}$; joint hypothesis witness at $(\frac{1}{4}, 1, \frac{1}{4}, 2)$. |
| Section 1 & Section 4, Figures 1--3 (`lines 222–284, 664–699`) | `laguerreDet_compositeBesselJ_zero_sqrt_pos`, `exists_laguerreDet_compositeBesselJ_zero_cbrt_neg_and_pos`, `laguerreDet_compositeBesselJ_half_sqrt_pos_and_antitoneOn` | Formal proofs of positivity of $J_0(\sqrt{x})$, sign change of $J_0(x^{1/3})$, and decrease of $x^{1/2} J_0(\sqrt{x})$. |
| Section 2, `exp`, `\label{eqnupower}` (`lines 330–337`) | `laguerreDet_exp`, `laguerreDet_rpow`, `laguerreDet_rpow_pos`, `laguerreDet_rpow_nonneg`, `laguerreDet_rpow_zero` | `alpha = 0` gives $v(1) = 0$; see Note 1 in `## Formalization Notes`. |
| Section 2, `\label{Prop0}` & exponential corollary (`lines 339–354`) | `laguerreDet_mul_of_contDiffAt`, `laguerreDet_mul_on`, `laguerreDet_mul_Ioo`, `laguerreDet_mul_nonneg_Ioo`, `laguerreDet_exp_mul` | Product identity and nonnegativity preservation. |
| Section 2, Proposition (`\label{eq1}`, `lines 358–371`) | `IsLinearSecondOrderSolOn`, `eq_zero_on_of_isLinearSecondOrderSolOn`, `laguerreDet_eq_of_isLinearSecondOrderSolOn`, `laguerreDet_eq_sq_add_of_isLinearSecondOrderSolOn` | Includes Cauchy uniqueness for $f'' + p f' + q f = 0$ on open convex domains. |
| Section 2, `\label{Thmpositive2}` (`lines 373–393`) | `laguerreDet_pos_of_isLinearSecondOrderSolOn`, `laguerreDet_pos_on_Ioo_of_sub_quarter_sq_pos` | Explicit nontriviality assumption $\exists y \in (a, b),\, f(y) \ne 0$. |
| Section 3, `\label{Thm1qVersion}` (`lines 406–424`) | `hasDerivAt_laguerreDet_of_zero_drift`, `deriv_laguerreDet_of_zero_drift_Ioo`, `monotoneOn_laguerreDet_of_monotoneOn`, `antitoneOn_laguerreDet_of_antitoneOn`, `monotoneOn_laguerreDet_iff_monotoneOn_Ioo`, `antitoneOn_laguerreDet_iff_antitoneOn_Ioo`, `not_monotoneOn_neg_of_laguerreDet_zero_sol` | Converse requires nontriviality $f \ne 0$; see Note 2 in `## Formalization Notes`. |
| Section 3, `\label{Prop1}` (`\label{eqvde}`, `lines 426–452`) | `contDiffOn_laguerreDet_of_isLinearSecondOrderSolOn`, `hasDerivAt_laguerreDet_of_isLinearSecondOrderSolOn`, `deriv_laguerreDet_add_mul_of_isLinearSecondOrderSolOn`, `deriv_laguerreDet_add_mul_Ioo` | Proved with $f \in C^2$, $p, q \in C^1$. |
| Section 3, `\label{ThmPderivative}` (`\label{eqPderivative}`, `lines 454–505`) | `hasDerivAt_exp_div_mul_laguerreDet`, `sq_mul_exp_neg_mul_deriv_exp_div_mul_laguerreDet`, `sq_mul_exp_neg_mul_deriv_exp_div_mul_laguerreDet_Ioo` | Any antiderivative $P$ with $P' = p$ on the domain. |
| Section 3, `\label{Thm2Monotdiffeq}` (`lines 507–537`) | `monotoneOn_exp_div_mul_laguerreDet`, `monotoneOn_exp_div_mul_laguerreDet_Ioo`, `antitoneOn_exp_div_mul_laguerreDet`, `antitoneOn_exp_div_mul_laguerreDet_Ioo` | Applied to $j_1(x)$ on $(0, \infty)$ in `monotoneOn_exp_div_mul_laguerreDet_sphericalBesselOne`. |
| Section 4, setup & `\label{eqGdiff}` (`lines 541–553, 571–578`) | `IsCylinderFunction`, `isCylinderFunction_besselJ`, `exists_pos_besselJ_ne_zero`, `exists_gt_cylinder_eq_zero`, `compositeCylinder`, `compositeCylinderP`, `compositeCylinderQ`, `isLinearSecondOrderSolOn_compositeCylinder` | Instantiated on `Real.besselJ ν` for all $\nu \in \mathbb{R}$. |
| Section 4, `\label{ThmPositiveF}` (`lines 557–590`) | `laguerreDet_compositeCylinder_pos_of_le`, `laguerreDet_compositeCylinder_pos_of_gt`, `laguerreDet_compositeCylinder_pos_of_lt_sub_quarter` | Covers both $\alpha < \gamma^2 \nu^2 - \frac{1}{4}$ and the sharp threshold $\alpha < \gamma^2 \nu^2 + \frac{1}{4}$ from the proof. |
| Section 4, `\label{ThmMain12}` (`\label{eqdefx1}`, `lines 618–662`) | `cylinderTurningPoint`, `monotoneOn_laguerreDet_compositeCylinder_half`, `antitoneOn_laguerreDet_compositeCylinder_half`, `antitoneOn_and_monotoneOn_laguerreDet_compositeCylinder_half`, `monotoneOn_and_antitoneOn_laguerreDet_compositeCylinder_half` | All four monotonicity regimes (i)--(iv). |
| Section 4, Corollary 15 (`lines 774–797`) | `laguerreDet_compositeCylinder_pos_of_tendsto_half`, `counterexample_corollary_compositeCylinder_one` | Subscript typo $F_1$ vs $F_{1/2}$ repaired with counterexample; see Note 3 in `## Formalization Notes`. |
| Section 5, `\label{eqJid}` & `\label{eqcomposition}` (`lines 819–848, 890–898`) | `weightedBesselJ`, `weightedBesselJ_eq_mul_besselJ`, `hasSum_weightedBesselJ`, `compositeBesselJ_eq_mul_weightedBesselJ`, `laguerreDet_comp_of_contDiffAt` | Entire even function $\mathcal{J}_\nu$ and positive-ray factorization. |
| Section 5, `\label{PropAsym0}` (`\label{asym1}`, `lines 850–1019`) | `tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ`, `isEquivalent_laguerreDet_compositeBesselJ_of_add_ne_zero`, `tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ_of_add_eq_zero`, `isEquivalent_laguerreDet_compositeBesselJ_of_add_eq_zero`, `tendsto_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half`, `isEquivalent_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half` | Both scaled `Tendsto` limits and `IsEquivalent` asymptotic statements for all three cases. |
| Section 5, Corollary 18 (`lines 1023–1027`) | `eventually_laguerreDet_weightedBesselJ_neg_nhdsGT_zero`, `exists_pos_laguerreDet_weightedBesselJ_neg`, `eventually_laguerreDet_weightedBesselJ_pos_nhdsGT_zero_of_lt_neg_one`, `counterexample_corollary_weightedBesselJ_neg_three_halves` | Sign reversal when $\nu < -1$; see Note 4 in `## Formalization Notes`. |
| Section 5, & partial converse (`lines 1035–1134`) | `rpow_mul_deriv_rpow_mul_laguerreDet_compositeCylinder`, `compositeIncreaseBound`, `monotoneOn_rpow_mul_laguerreDet_compositeCylinder_of_half_le`, `monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioc`, `monotoneOn_rpow_mul_laguerreDet_compositeCylinder_Ioo`, `half_le_of_monotoneOn_rpow_mul_laguerreDet_compositeCylinder` | Proved for all $\alpha \in \mathbb{R}$. |
| Section 5, Theorem for $\mathcal{J}_\nu(\beta x^\gamma)$ (`lines 1191–1205`) | `laguerreDet_weightedBesselJ_comp_pos` | Global positivity for $\beta > 0$, $\gamma \ge \frac{1}{2}$, $\nu \ge 0$. |
| Abstract, log-concavity conclusion (`lines 62–64, 121–125`) | `strictConcaveOn_log_abs_compositeBesselJ` | Strict log-concavity of $\lvert J_{\alpha,\beta,\gamma,\nu}\rvert$ on zero-free intervals. |
