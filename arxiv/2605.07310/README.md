# Lifespan Estimate for One Dimensional Wave Equation with Semilinear Terms of Spatial Derivative

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All main results of `arXiv:2605.07310v2` (Theorems 2.1, 2.2, and 2.3, Remarks 2.1, 2.2, and 2.3, and Propositions 5.1 and 5.2) hold as stated in `Revisedsemilinearwavemodel0902.tex`. During formalization, two standalone auxiliary integral-inequality lemmas in Sections 3 and 4 required explicit side conditions that are satisfied at every parameter choice used in the wave-equation proofs, but without which the standalone lemma statements admit counterexamples.

### 1. Lemma 3.2 (Section 3.1, Eqs. (3.37)–(3.39), `arXiv:2605.07310v2`)

- **Source statement**: For $H \in C([R, T])$ ($T > R > 1$, $A, B > 0$) satisfying
  $$H(t) \ge A t^a (\log t)^{-b} (\log(t/R))^c, \qquad H(t) \ge B (\log t)^x \int_R^t ds \int_R^s r^y (\log(r/R))^z |H(r)|^p\,dr,$$
  under $p > 1$, $a \le 1$, $b \ge \max\{0, x/(p-1)\}$, $y + pa = -1$, $z + cp > -1$, and $z + cp \ge c - 1$, Eq. (3.39) states
  $$T \le \exp\left(\max\left\{2 \log R_\infty,\; (A^{-1} D)^{\frac{p-1}{x + z + 1 + (c - b)(p - 1)}}\right\}\right).$$
- **Omitted standalone side conditions**:
  1. The positivity condition $x + z + 1 + (c - b)(p - 1) > 0$ (governing superlinear growth of the log-exponent recurrence and positivity of the exponent denominator in Eq. (3.39)) is omitted.
  2. The condition $z \ge 0$ is omitted. In the dyadic slicing step on $r \in [R_n, s]$ with $R_n \ge R$, replacing $(\log(r/R))^z$ from below by $(\log(r/R_n))^z$ requires $z \ge 0$ because $0 < \log(r/R_n) \le \log(r/R)$. Once $z \ge 0$ holds, any choice with $-1 < z + cp < 0$ forces $c < 0$, which contradicts boundedness of continuous $H$ near $R^+$ unless $T \le R$; hence the exact constant $D$ holds for all $-1 < z + cp$.
- **Counterexamples** (`Papers/arxiv_2605_07310/Errata.lean`):
  - `errata_lem3_counterexample_nonpos_denom`: For $a = 1, b = 0, c = 0, x = -2, y = -3, z = 0, p = 2, R = e, A = 1, B = 1$, all stated inequalities hold (with $z = 0 \ge 0$), $x + z + 1 + (c - b)(p - 1) = -1 < 0$, and $H(t) = t \in C([e, T])$ satisfies both integral inequalities (with integrable integrands) for $T$ strictly exceeding the stated bound.
  - `errata_lem3_counterexample_neg_z`: For $a = 1, b = 0, c = 1000, x = 0, y = -3, z = -1000, p = 2, A = 1, B = 400, R = e, T = e^{50}$, all stated inequalities hold together with $x + z + 1 + (c - b)(p - 1) = 1 > 0$ and $z + cp = 1000 \ge 0$, yet $H(t) = t (\log(t/e))^{1000} \in C([e, e^{50}])$ satisfies both integral inequalities (with continuous, integrable inner and outer integrands on $[e, e^{50}]$) while the stated upper bound is $\exp(40.04) < e^{50}$.
- **Amended statement** (`Papers/arxiv_2605_07310/CriticalSlicingLemma.lean`): `lem3_critical_blowup` assumes $z \ge 0$, $z + cp > -1$, and $x + z + 1 + (c - b)(p - 1) > 0$, recovering the exact constant `lem3Const`. In Section 3.1, Lemma 3.2 is applied with $a = 1, b = 0, c = 1, x = -(p-1), y = -(p+1), z = 0$, where $z = 0 \ge 0$, $z + cp = p > -1$, and $x + z + 1 + (c - b)(p - 1) = 1 > 0$ all hold.

### 2. Lemma 4.1 (Section 4, Eqs. (4.1)–(4.2), `arXiv:2605.07310v2`)

- **Source statement**: For $G \in C([E, T))$ ($E, M_1, M_2 > 0$, $p > 1$, $a \le 1$) satisfying $G(t) \ge M_1$ and $G(t) \ge M_2 \int_E^t e^{-2s}\,ds \int_E^s e^{2r} |G(r)|^p (1 + r)^{-a}\,dr$, Lemma 4.1 states $T \le (M M_1^{-1})^{(p-1)/(1-a)}$ ($a < 1$) and $T \le \exp((M_1^{-1} M)^{p-1})$ ($a = 1$), where the subcritical formula for $M$ displays an unquantified index $n_0$, and no domain-shift lower threshold on $T$ is included in the stated inequalities.
- **Note**: When $M_1$ is large relative to $E$, $(M M_1^{-1})^{(p-1)/(1-a)}$ (for $a < 1$) or $\exp((M_1^{-1} M)^{p-1})$ (for $a = 1$) can be smaller than $E$ (or only slightly above $E$), whereas a continuous function $G$ always satisfies the integral inequality on a sufficiently short interval $[E, E + \delta)$. Moreover, the proof's exponential slicing bounds (Section 4, Eqs. (4.7) and (4.25)) use $E \ge 1$ (resolved by shifting the lower limit to $E' = \max(E, 1)$), and $(l_n / l_{n+1})^{p^n} = (1 + (2p)^{-(n+1)})^{-p^n} \ge \exp(-p^n / (2p)^{n+1}) \ge \exp(-1/2) > 1/2$ holds for every $n \ge 0$, so $n_0 = 0$ works uniformly.
- **Counterexamples** (`Papers/arxiv_2605_07310/Errata.lean`):
  - `errata_liZhou_counterexample_small_threshold` (subcritical $a = 0$): for $p = 2, E = 1, M_2 = 1$, and any $n_0 \in \mathbb{N}$, choosing $M_1 = \max(2 M, 1)$ gives a constant function $G(t) \equiv M_1$ satisfying all hypotheses of Lemma 4.1 on $[1, 1 + \delta)$ while $(M M_1^{-1})^{(p-1)/(1-a)} \le 1/2 < 1 + \delta$.
  - `errata_liZhou_counterexample_small_threshold_critical` (critical $a = 1$): for $p = 2, E = 2, M_2 = 1$, choosing $M_1 = \max(2 M, 1)$ gives a constant function $G(t) \equiv M_1$ satisfying all hypotheses of Lemma 4.1 on $[2, 2 + \delta)$ while $\exp((M_1^{-1} M)^{p-1}) \le e^{1/2} \le 2 < 2 + \delta$.
- **Amended statements** (`Papers/arxiv_2605_07310/LiZhouLemma.lean`): `liZhou_subcritical_blowup_zero`, `liZhou_subcritical_blowup` ($T \le \max(2 l_\infty \max(E, 1),\; (M M_1^{-1})^{(p-1)/(1-a)})$), and `liZhou_critical_blowup` ($T \le \max((2 \max(E, 1))^2,\; \exp((M_1^{-1} M)^{p-1}))$). In the proof of Theorem 2.2 (Section 4, Eq. (4.36)), $\varepsilon_1 > 0$ is explicitly chosen small enough that the $\varepsilon$-dependent term dominates these lower thresholds, so Theorem 2.2 holds exactly as stated.

### 3. Minor Notational Clarification (No Statement Repair Needed)

- In Theorem 2.2 (Section 2, Eq. (2.6)), the condition $\int_{\mathbb{R}} (-e^x + e^{-x})\{g'(x) - f'(x)\}\,dx \ge 0\ (\not\equiv 0)$ is written for a scalar integral; as used in Section 4 (in the definition of $M_7$ and Eq. (4.35)), this means the integral is strictly positive (`0 < ∫ x, testPsi x * (deriv g x - deriv f x)`).

## Source & Attribution

- **Title**: *Lifespan estimate for one dimensional wave equation with semilinear terms of spatial derivative*
- **Author(s)**: Ning-An Lai, Cui Ren, Takiko Sasaki, Hiroyuki Takamura
- **Copyright**: Copyright © 2026 Ning-An Lai, Cui Ren, Takiko Sasaki, Hiroyuki Takamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07310v2 (`arXiv:2605.07310v2`); journal reference: *Advances in Nonlinear Analysis*, `10.1515/anona-2025-0200`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2605.07310v2` in Lean 4 inside `namespace Papers.arxiv_2605_07310` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

The paper investigates classical $C^2$ solutions to the one-dimensional semilinear wave Cauchy problem
$$u_{tt} - u_{xx} = \frac{|u_x|^p}{\langle x \rangle^a} \quad \text{in } \mathbb{R} \times (0, T), \qquad u(x, 0) = \varepsilon f(x), \quad u_t(x, 0) = \varepsilon g(x),$$
where $p > 1$, $a \in \mathbb{R}$, $\varepsilon > 0$, $\langle x \rangle = (1 + x^2)^{1/2}$, and $(f, g) \in C_0^2(\mathbb{R}) \times C_0^1(\mathbb{R})$ have compact support in $[-R, R]$ ($R \ge 1$). It establishes sharp upper and lower bounds for the maximal existence time (lifespan) $T(\varepsilon) \in [0, \infty]$:
- $T(\varepsilon) \sim C \varepsilon^{-(p-1)/(1-a)}$ in the subcritical regime $a < 1$,
- $T(\varepsilon) \sim \exp(C \varepsilon^{-(p-1)})$ in the critical regime $a = 1$, and
- $T(\varepsilon) = \infty$ (global classical existence for small data) in the supercritical regime $a > 1$.

All definitions, propositions, lemmas, theorems, and remarks of the packaged manuscript (`Revisedsemilinearwavemodel0902.tex`), including the routine $C^1$ Picard contraction and $(p-1)$-Hölder nonlinearity estimates cited in Section 5 for general $p > 1$, are proved from scratch on canonical `Mathlib` and `TauCeti` (`TauCeti.PDE.dAlembert`) carriers. Minor omitted hypotheses in the standalone statements of Lemmas 3.2 and 4.1 (which are automatically satisfied at the parameters instantiated in Sections 3 and 4) are documented with compiling counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2605_07310/Errata.lean).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1–§2 Setup, classical solutions (Eq. (1.1)), free wave (Eq. (2.8)), Duhamel operators (Eq. (2.9)), lifespan | [`Defs.lean`](Papers/arxiv_2605_07310/Defs.lean) | `japaneseWeight`, `freeWave1D`, `duhamelWave1D`, `duhamelWave1DDeriv`, `duhamelWave1DConjDeriv`, `aprioriFactor`, `testPhi`, `testPsi`, `HasCompactInitialData`, `IsClassicalSolution`, `lifespan` |
| §2 Theorem 2.1 & Remark 2.1, §3 Forward-strip functional method (§3.1, §3.2) | [`BlowUpFunctional.lean`](Papers/arxiv_2605_07310/BlowUpFunctional.lean) | `stripFunctional`, `thm1_blowup_subcritical`, `thm1_blowup_critical`, `thm1_blowup`, `thm1_lifespan_subcritical`, `thm1_lifespan_critical`, `thm1_lifespan` |
| §2 Theorem 2.2 & Remark 2.2 (Eq. (2.6)), §4 Exponential test-function & damped ODI reduction (Eqs. (4.29)–(4.35)) | [`BlowUpTestFunction.lean`](Papers/arxiv_2605_07310/BlowUpTestFunction.lean) | `integral_testPsi_deriv_eq_integral_testPhi`, `initial_sign_iff_testPhi`, `testFunctional`, `testFunctional_odi_identity`, `integral_testPhi_japaneseWeight_le`, `dampedTestFunctional`, `dampedTestFunctional_odi`, `thm2_blowup_subcritical`, `thm2_blowup_critical`, `thm2_blowup`, `thm2_lifespan_subcritical`, `thm2_lifespan_critical` |
| §2 Theorem 2.3 & Remark 2.3 | [`LocalExistence.lean`](Papers/arxiv_2605_07310/LocalExistence.lean) | `thm3_local_existence_subcritical`, `thm3_local_existence_critical`, `thm3_global_existence_supercritical`, `thm3_local_existence`, `thm3_lifespan_subcritical`, `thm3_lifespan_critical`, `thm3_lifespan_supercritical` |
| §3 Lemma 3.1 (subcritical iteration blow-up) | [`SubcriticalBlowUpLemma.lean`](Papers/arxiv_2605_07310/SubcriticalBlowUpLemma.lean) | `lem1Const`, `lem1_subcritical_blowup`, `lem1_subcritical_blowup_of_gt` |
| §3 Lemma 3.2 (critical slicing blow-up) | [`CriticalSlicingLemma.lean`](Papers/arxiv_2605_07310/CriticalSlicingLemma.lean) | `slicingLimitConst`, `lem3Const`, `lem3_critical_blowup` |
| §4 Lemma 4.1 (extended Li–Zhou lemma) & Remark 4.1 | [`LiZhouLemma.lean`](Papers/arxiv_2605_07310/LiZhouLemma.lean) | `liZhouSubLimit`, `liZhouConst`, `liZhou_subcritical_blowup_zero`, `liZhou_subcritical_blowup`, `liZhou_critical_blowup`, `liZhou_integral_of_odi` |
| §2 Finite propagation (Eq. (2.2)), d'Alembert representation (Eq. (2.7)) | [`Representation.lean`](Papers/arxiv_2605_07310/Representation.lean) | `isClassicalSolution_eq_dAlembert`, `isClassicalSolution_deriv_x_eq`, `isClassicalSolution_deriv_t_eq`, `isClassicalSolution_eq_zero_of_abs_gt`, `isClassicalSolution_eq_zero_of_abs_ge` |
| §5 Proposition 5.1 (characteristic integral reduction) | [`Representation.lean`](Papers/arxiv_2605_07310/Representation.lean) | `prop_system` |
| §5 Proposition 5.2 & $C^1$ Picard iteration (Eqs. (5.6)–(5.7)) | [`PicardExistence.lean`](Papers/arxiv_2605_07310/PicardExistence.lean) | `aprioriConst`, `prop_apriori`, `signedPowDeriv`, `picardIter`, `exists_c1_char_solution` |
| Auxiliary lemma counterexamples & intended-domain non-vacuity | [`Errata.lean`](Papers/arxiv_2605_07310/Errata.lean) | `errata_lem3_counterexample_nonpos_denom`, `errata_lem3_counterexample_neg_z`, `errata_liZhou_counterexample_small_threshold`, `errata_liZhou_counterexample_small_threshold_critical`, `sampleBump`, `nonvacuity_initial_data` |
