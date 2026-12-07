# Quantitative Longest-Run Laws for Partial Quotients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ying Wai Lee**, *"Quantitative longest-run laws for partial quotients"* (`arXiv:2602.11462v1`).

## Formalization Notes

This section records two formalization notes encountered while formalizing **Ying Wai Lee**, *"Quantitative longest-run laws for partial quotients"* (`arXiv:2602.11462v1`, `main_0108.tex`).

### 1. Theorem 2 (Eq. (8)): Implicit Digit Quantifier and Digit-Dependent Threshold

- **Source location**: `main_0108.tex` (`arXiv:2602.11462v1`), Section 3, Theorem 2 (Eq. (8)), with proof in Section 5.
- **Statement in `arXiv:2602.11462v1`**: Theorem 2 states that for any $c > 1/2$ and almost every $x \in [0, 1) \setminus \mathbb{Q}$, there exists $n_{c,x} \in \mathbb{N}$ such that for all $n \ge n_{c,x}$, both
  $$\left\lvert L_n(x, \lambda) - \frac{\log n}{2 \log \tau(\lambda)} \right\rvert \le \frac{c \log \log n}{\log \tau(\lambda)} \qquad \text{and} \qquad \left\lvert R_n(x) - \frac{\log n}{2 \log \varphi} \right\rvert \le \frac{c \log \log n}{\log \varphi}$$
  hold, leaving the positive integer $\lambda$ unquantified in the preamble and writing a single threshold $n_{c,x}$ ahead of both inequalities.
- **Mathematical analysis**: In Section 5, the fixed-digit inequality Eq. (8) is obtained by applying Theorem 1(1) to a prescribed digit $m_* = \lambda \ge 1$ via Lemma 2, whose constant-word cylinder bounds $c_-(\lambda), c_+(\lambda)$ depend on $\lambda$. Consequently, the eventual horizon threshold for Eq. (8) depends on $\lambda$ as well as $(c, x)$: for each $\lambda \ge 1$, there exists $n_{c,\lambda,x} \in \mathbb{N}$. A $\lambda$-independent threshold $n_{c,x}$ cannot hold at any irrational point $x \in [0, 1) \setminus \mathbb{Q}$: at any horizon $n \ge \max(n_{c,x}, 3)$ large enough that $c \log \log n < \frac{1}{2} \log n$, choosing $\lambda = 1 + \max_{1 \le i \le n} a_i(x)$ yields $L_n(x, \lambda) = 0$, whereas multiplying Eq. (8) by $\log \tau(\lambda) > 0$ would imply $\frac{1}{2} \log n \le c \log \log n$.
- **Lean counterexample on the genuine carrier `Papers.arxiv_2602_11462.UnitIrrational`** (`Papers/arxiv_2602_11462/GaussMixingBridge.lean`):
  - `Papers.arxiv_2602_11462.not_exists_uniform_digit_threshold_cfLongestRun`: proves that for every $c \in \mathbb{R}$ and every $x \in [0, 1) \setminus \mathbb{Q}$, no digit-independent threshold $n_0 \ge 1$ satisfies Eq. (8) simultaneously for all $m \ge 1$.
  - `Papers.arxiv_2602_11462.not_ae_unitGaussMeasure_uniform_digit_threshold_cfLongestRun` and `Papers.arxiv_2602_11462.not_ae_unitLebesgueMeasure_uniform_digit_threshold_cfLongestRun`: deduce that a digit-uniform threshold fails almost everywhere under both `unitGaussMeasure` and `unitLebesgueMeasure`.
- **Amended statements proved in Lean** (`Papers/arxiv_2602_11462/ContinuedFractionRuns.lean`):
  - Fixed-digit quantitative laws `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le` and `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfLongestRun_sub_le` (for every $m \ge 1$ and $c > 1/2$, almost every $x \in [0, 1) \setminus \mathbb{Q}$ admits a threshold $n_0 \ge 1$, together with `_of_ge_three` variants ensuring $\log \log n > 0$).
  - Simultaneous quantitative laws `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_cfLongestRun_and_cfMaxLongestRun` and `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_cfLongestRun_and_cfMaxLongestRun` (by countable intersection over $m \ge 1$, for every $c > 1/2$ there is a single full-measure set of $x \in [0, 1) \setminus \mathbb{Q}$ on which every $m \ge 1$ admits its own threshold $n_0 \ge 1$ for Eq. (8) alongside a threshold $n_0 \ge 1$ for Eq. (9)).

### 2. Domain-Guarded Horizon Thresholds (`n₀ ≥ 3` vs. `n₀ ≥ 1`)

- Because $\log \log n > 0$ on integers requires $n \ge 3$, each quantitative concentration theorem in Theorem 1 (`Papers/arxiv_2602_11462/LongestRunLaw.lean`) and Theorem 2 (`Papers/arxiv_2602_11462/ContinuedFractionRuns.lean`) is provided both in a domain-guarded `∃ n₀ ≥ 3` form (`_of_ge_three`, avoiding totalized values of `Real.log` at $n = 1, 2$) and in the paper's `∃ n₀ ≥ 1` form (deduced directly from the `n₀ ≥ 3` form).

## Source & Attribution

- **Title**: Quantitative longest-run laws for partial quotients
- **Author**: Ying Wai Lee
- **Copyright**: Copyright © 2026 Ying Wai Lee (retained under the source license)
- **Source**: https://arxiv.org/abs/2602.11462 (`arXiv:2602.11462v1`, 2026-02-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2602_11462/` together with `Papers/arxiv_2602_11462.lean`, and `README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:2602.11462v1` by translating and formalizing its mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope & Verification

All five sections of `arXiv:2602.11462v1` (`main_0108.tex`) are formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero external `megatheorem` pillars, and zero open-conjecture assumptions:

1. **General symbolic longest-run concentration (Sections 3–4, Theorem 1)**: For any probability measure-preserving dynamical system $(\Omega, \mathcal{F}, \mu, T)$ and measurable observable $X : \Omega \to \mathcal{A}$ generating $X_k = X \circ T^{k-1}$ under quantitative exponential $\psi$-mixing with a gap (Assumption 1) and two-sided exponential constant-word cylinder scaling $\mu(\Delta_k(m_*)) \asymp \rho^{-2k}$ with $\rho > 1$ (Assumption 2), for every $c > 1/2$ and $\mu$-almost every $\omega \in \Omega$ there exists $n_{c,\omega} \in \mathbb{N}$ such that for all $n \ge n_{c,\omega}$,
   $$\left\lvert L_n(\omega, m_*) - \frac{\log n}{2 \log \rho} \right\rvert \le \frac{c \log \log n}{\log \rho}.$$
   Under an additional uniform summed cylinder bound $\sum_{m \in \mathcal{A}} \mu(\Delta_k(m)) \le C_1 \rho^{-2k}$ over a countable alphabet $\mathcal{A}$ (Assumption 3), the maximised longest-run statistic $R_n(\omega) = \sup_{m \in \mathcal{A}} L_n(\omega, m)$ satisfies the analogous eventual two-sided bound around $\frac{\log n}{2 \log \rho}$.
2. **Continued-fraction cylinders and exponential $\psi$-mixing (Sections 2 & 5, Lemmas 1–3)**: On the irrational unit interval `Papers.arxiv_2602_11462.UnitIrrational` ($[0, 1) \setminus \mathbb{Q}$), we establish existence and uniqueness of positive continued-fraction expansions, mutual absolute continuity of the Gauss and Lebesgue probability measures, the convergent formula $\mathrm{diam}\,\Delta(d_1, \dots, d_k) = \frac{1}{q_k(q_k + q_{k-1})}$, exponential $\psi$-mixing of partial quotients under the Gauss measure (via Kuzmin–Lévy transfer-operator decay from `PaperLib.Algebra.GeneralisedGaussKuzmin.TailMixing`), explicit two-sided metallic-ratio bounds for $\mu(\Delta_k(\lambda))$ with $\tau(\lambda) = \frac{\lambda + \sqrt{\lambda^2 + 4}}{2}$, and the golden-ratio summed bound $\sum_{\lambda=1}^\infty \mu(\Delta_k(\lambda)) \le \varphi^{-2(k-1)}$.
3. **Quantitative and first-order partial-quotient run laws (Sections 2, 3, & 5, Theorem 2 & Corollaries)**: Combining Theorem 1 with Lemmas 1–3 yields eventual two-sided double-logarithmic bounds for both $L_n(x, \lambda)$ ($\lambda \ge 1$, base $\tau(\lambda)$) and $R_n(x)$ (base $\varphi = \frac{1 + \sqrt{5}}{2}$), valid almost everywhere with respect to both the Gauss measure and Lebesgue measure on $[0, 1) \setminus \mathbb{Q}$, from which the first-order logarithmic ratio laws of Song–Zhou and Wang–Wu follow directly.

## Section-to-Module Mapping

| Paper Section (`main_0108.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(2)) & Section 3 (Assumptions 1–3) | `Papers/arxiv_2602_11462/LongestRunProcess.lean` | Symbolic process `dynProcess`, statistics `longestRun` and `maxLongestRun`, constant-word cylinders `constCylinder`, head/tail $\sigma$-algebras, and predicates `IsExpPsiMixing`, `HasConstCylinderScale`, `HasSummedConstCylinderBound`. |
| Section 3 (Theorem 1) & Section 4 (Proof of Theorem 1) | `Papers/arxiv_2602_11462/LongestRunLaw.lean` | Centering scale `longestRunCenter`, dyadic Borel–Cantelli upper bounds, separated-block $\psi$-mixing lower bounds, `ae_eventually_abs_longestRun_sub_le`, `ae_eventually_abs_maxLongestRun_sub_le`, and abstract ratio laws. |
| Section 2 (CF expansion) & Section 5 (Gauss system, Eqs. (16) and (19), Lemmas 1–3) | `Papers/arxiv_2602_11462/GaussCylinders.lean` | Carrier `UnitIrrational`, `unitGaussMap`, `unitGaussMeasure`, `unitLebesgueMeasure`, `cfPartQuot`, `existsUnique_pos_cfExpansion`, `diam_cfWordCylinder`, `cfMetallicRatio`, and Lemmas 1–3. |
| Sections 2, 3, & 5 (Gauss specialization, non-vacuity witness & quantifier scope check) | `Papers/arxiv_2602_11462/GaussMixingBridge.lean` | Concrete statistics `cfLongestRun` and `cfMaxLongestRun`, golden-ratio fixed-point benchmarks (`φ - 1 = [1, 1, 1, …]`), verification of Assumptions 1–3 on `unitGaussMeasure`, `exists_nondegenerate_longestRunSystem`, and `not_exists_uniform_digit_threshold_cfLongestRun`. |
| Section 2 (Eqs. (3)–(4)) & Section 3 (Theorem 2) | `Papers/arxiv_2602_11462/ContinuedFractionRuns.lean` | Quantitative partial-quotient longest-run laws (Theorem 2, fixed-digit and simultaneous forms) and Song–Zhou / Wang–Wu first-order ratio laws under both `unitGaussMeasure` and `unitLebesgueMeasure`. |
| Umbrella export | `Papers/arxiv_2602_11462.lean` | Re-exports all five modules above. |

## Main Formalized Declarations

- **Theorem 1(1) & (2)** (`LongestRunLaw.lean`):
  - `Papers.arxiv_2602_11462.ae_eventually_abs_longestRun_sub_le` (`_of_ge_three` domain-guarded variant)
  - `Papers.arxiv_2602_11462.ae_eventually_abs_maxLongestRun_sub_le` (`_of_ge_three` domain-guarded variant)
- **Lemmas 1–3 & Joint Non-Vacuity Witness** (`GaussCylinders.lean` & `GaussMixingBridge.lean`):
  - `Papers.arxiv_2602_11462.exists_unitGaussMeasure_psiMixing` / `Papers.arxiv_2602_11462.isExpPsiMixing_unitGaussMeasure`
  - `Papers.arxiv_2602_11462.unitGaussMeasure_real_cfConstCylinder_explicit_bounds` / `Papers.arxiv_2602_11462.hasConstCylinderScale_unitGaussMeasure`
  - `Papers.arxiv_2602_11462.tsum_unitGaussMeasure_real_cfConstCylinder_le` / `Papers.arxiv_2602_11462.hasSummedConstCylinderBound_unitGaussMeasure`
  - `Papers.arxiv_2602_11462.exists_nondegenerate_longestRunSystem`
- **Theorem 2 & First-Order Ratio Laws** (`ContinuedFractionRuns.lean`):
  - `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfLongestRun_sub_le` and `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfLongestRun_sub_le`
  - `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_abs_cfMaxLongestRun_sub_le` and `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_abs_cfMaxLongestRun_sub_le`
  - `Papers.arxiv_2602_11462.ae_unitGaussMeasure_eventually_cfLongestRun_and_cfMaxLongestRun` and `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_eventually_cfLongestRun_and_cfMaxLongestRun`
  - `Papers.arxiv_2602_11462.ae_unitGaussMeasure_tendsto_cfLongestRun_div_log`, `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_tendsto_cfLongestRun_div_log`, `Papers.arxiv_2602_11462.ae_unitGaussMeasure_tendsto_cfMaxLongestRun_div_log`, `Papers.arxiv_2602_11462.ae_unitLebesgueMeasure_tendsto_cfMaxLongestRun_div_log`

See `## Formalization Notes` for notes regarding the implicit quantifier scope of $\lambda$ and the $\lambda$-dependence of the eventual threshold in Theorem 2 (Eq. (8)), as well as the `_of_ge_three` domain-guarded horizon variants.
