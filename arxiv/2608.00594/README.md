# An Information Theoretic Treatment of Yager's Probability Distribution Negation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Roberto Bruno and Ugo Vaccaro, *"An Information Theoretic Treatment of Yager's Probability Distribution Negation"* (`arXiv:2608.00594v1`, compiled source `arXiv.tex`).

### 1. Section 2, Proposition 3 (`arXiv:2608.00594v1`, lines 404–414)

- **Compiled source statement**: For any two probability distributions $\mathbf{p}, \mathbf{q} \in \mathcal{P}_n$, if $\mathbf{q} \preceq \mathbf{p}$, then
  $$H(\mathbf{q}) - H(\mathbf{p}) \ge D(\mathbf{p} \Vert \mathbf{q}),$$
  where $H(\cdot)$ is the base-$2$ Shannon entropy and $D(\mathbf{p} \Vert \mathbf{q}) = \sum_{i=1}^n p_i \log_2(p_i / q_i)$ is the Kullback–Leibler divergence (Eqs. (13)–(14)).
- **Note**: As stated, Proposition 3 omits the hypothesis from Ho and Verdú (2010, Theorem 3) that $\mathbf{p}$ and $\mathbf{q}$ are *similarly ordered*, i.e., $(p_i - p_j)(q_i - q_j) \ge 0$ for all $i, j \in \{1, \dots, n\}$. Both majorization $\mathbf{q} \preceq \mathbf{p}$ and Shannon entropy $H(\cdot)$ are invariant under independent coordinate permutations of $\mathbf{p}$ and $\mathbf{q}$, whereas $D(\mathbf{p} \Vert \mathbf{q})$ depends on coordinate alignment (and is not even finite when $\mathrm{supp}(\mathbf{p}) \not\subseteq \mathrm{supp}(\mathbf{q})$, e.g., $\mathbf{p} = (1, 0)$ and $\mathbf{q} = (0, 1)$).
- **Lean counterexamples on genuine carriers (`prop3_counterexample_fin2` and `prop3_counterexample_fin3` in `Papers/arxiv_2608_00594/MajorizationDivergence.lean`)**:
  On `Fin 2`, take the strictly positive distributions $\mathbf{p} = (2/3, 1/3) \in \mathcal{P}_2$ and $\mathbf{q} = (1/3, 2/3) \in \mathcal{P}_2$. Since $\mathbf{q}$ is a coordinate permutation of $\mathbf{p}$, $\mathbf{q} \preceq \mathbf{p}$ holds (`TauCeti.MajorizedBy bq bp`) and $H(\mathbf{q}) - H(\mathbf{p}) = 0$, whereas
  $$D(\mathbf{p} \Vert \mathbf{q}) = \frac{2}{3}\log_2\!\left(\frac{2/3}{1/3}\right) + \frac{1}{3}\log_2\!\left(\frac{1/3}{2/3}\right) = \frac{2}{3} - \frac{1}{3} = \frac{1}{3} > 0 = H(\mathbf{q}) - H(\mathbf{p}).$$
  Likewise, in dimension $n = 3$ (matching the standing $n \ge 3$ regime of Klein's structural theorem), $\mathbf{p} = (1/2, 1/4, 1/4) \in \mathcal{P}_3$ and $\mathbf{q} = (1/4, 1/2, 1/4) \in \mathcal{P}_3$ satisfy $\mathbf{q} \preceq \mathbf{p}$ and $H(\mathbf{q}) - H(\mathbf{p}) = 0 < 1/4 = D(\mathbf{p} \Vert \mathbf{q})$.
- **Amended statement (`shannonEntropyBase2_sub_ge_klDivBase2_of_similarlyOrdered` in `Papers/arxiv_2608_00594/MajorizationDivergence.lean`)**:
  Assuming $\mathbf{p}, \mathbf{q} \in \mathcal{P}_n$, $\mathbf{q} \preceq \mathbf{p}$, and `SimilarlyOrdered bp bq` ($\forall i, j,\ (p_i - p_j)(q_i - q_j) \ge 0$, equivalently `Monovary bp bq` via `similarlyOrdered_iff_monovary`), both support inclusion ($\forall i,\ q_i = 0 \implies p_i = 0$) and $D(\mathbf{p} \Vert \mathbf{q}) \le H(\mathbf{q}) - H(\mathbf{p})$ hold.
- **Impact on the remainder of the paper**: None. In Section 4 (`arXiv:2608.00594v1`, lines 593–598), Proposition 3 is applied solely to $\mathbf{p}_{\mathrm{new}} = \mathcal{N}_{\alpha'}(\mathbf{p})$ and $\mathbf{q}_{\mathrm{new}} = \mathcal{N}_\alpha(\mathbf{p})$ for $0 \le \alpha' < \alpha \le 1$, which are both antitone affine transformations of $\mathbf{p}$ and therefore automatically satisfy `SimilarlyOrdered` (`similarlyOrdered_indepNegation` in `Papers/arxiv_2608_00594/SchurConcave.lean`).

### 2. Section 2, Example 1, Item 4 (`arXiv:2608.00594v1`, line 367)

- **Compiled source statement**: For Rényi entropy $H_\alpha(\mathbf{p}) = \frac{1}{1 - \alpha}\log_2 \sum_{i=1}^n p_i^\alpha$ of order $\alpha \in (0, \infty) \setminus \{1\}$ on $\mathcal{P}_n$, *"This is **not** a $\phi$-entropy because the outer logarithm prevents it from being expressed in the form $\sum_{i=1}^n \phi(p_i)$ for some appropriate function $\phi$"* (where Definition 3 defines a $\phi$-entropy via a strictly concave generator $\phi : [0, 1] \to \mathbb{R}$).
- **Note**: Throughout the paper, $\mathcal{P}_n$ is considered for $n \ge 2$ (with $n > 2$ stated explicitly in Section 6, line 817 when required), and no $n \ge 3$ restriction is stated in Example 1. On the binary simplex $\mathcal{P}_2$, $p_1 + p_2 = 1$ allows $p_1^2 + p_2^2$ to be rewritten symmetrically at each coordinate, making collision entropy ($\alpha = 2$) a genuine strictly concave $\phi$-entropy.
- **Lean counterexample on genuine carriers (`exists_strictConcave_phiEntropy_eq_renyiEntropyPaper_fin_two` in `Papers/arxiv_2608_00594/Entropies.lean`)**:
  At $n = 2$ and $\alpha = 2$, define $\phi(x) = -\frac{1}{2}\log_2\bigl(x^2 + (1 - x)^2\bigr)$ on $[0, 1]$. Because $x^2 + (1 - x)^2 = 2(x - 1/2)^2 + 1/2 > 0$ on $\mathbb{R}$ and
  $$\phi''(x) = -\frac{4x(1 - x)}{(\ln 2)(2x^2 - 2x + 1)^2} < 0 \quad \text{for all } x \in (0, 1),$$
  $\phi$ satisfies `StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ`, and for every $\mathbf{p} = (p_0, p_1) \in \mathcal{P}_2$ (`p_1 = 1 - p_0`),
  $$\phi(p_0) + \phi(p_1) = -\log_2(p_0^2 + p_1^2) = H_2(\mathbf{p}).$$
- **Amended statement (`not_exists_concave_phiEntropy_eq_renyiEntropyPaper` in `Papers/arxiv_2608_00594/Entropies.lean`)**:
  For all $n \ge 3$ and every $\alpha \in (0, \infty) \setminus \{1\}$, there does not exist any concave function $\phi : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ satisfying $H_\alpha(\mathbf{p}) = \sum_{i=1}^n \phi(p_i)$ for all $\mathbf{p} \in \mathcal{P}_n$.
- **Impact on the remainder of the paper**: None. Rényi entropy is Schur-concave for all $n$ (`isSchurConcaveOn_renyiEntropyPaper`), and the strict containment between Schur-concave functions and $\phi$-entropies holds for every $n \ge 3$ (and on $\mathcal{P}_2$ for orders $\alpha > 2$).

### 3. Section 2, Independent-Negator Recall (Eq. (8), `arXiv:2608.00594v1`, lines 326–331)

- **Compiled source statement**: Recalling Klein (2022), the text states without a dimension guard on $n$ that *any* independent $n$-ary negator $N : [0, 1] \to [0, 1]$ can be written as $N(p_i) = \alpha \frac{1}{n} + (1 - \alpha)\frac{1 - p_i}{n - 1}$ for some $\alpha \in [0, 1]$ (Eq. (8)).
- **Discrepancy & Lean counterexample (`exists_isNegator_fin_two_not_indepNegator` in `Papers/arxiv_2608_00594/Preliminaries.lean`)**:
  In Klein (2022), Cauchy's functional equation forces affinity only for $n \ge 3$. At $n = 2$, any antitone map $N : [0, 1] \to [0, 1]$ satisfying $N(x) + N(1 - x) = 1$ — for instance $N(x) = \frac{1}{2} + \frac{(1 - 2x)^3}{2}$ — satisfies `IsNegator 2 N` while differing on $[0, 1]$ from `indepNegator 2 α` for every $\alpha \in \mathbb{R}$.
- **Amended statement & impact (`isNegator_iff_exists_indepNegator` in `Papers/arxiv_2608_00594/Preliminaries.lean`)**:
  Assuming $n \ge 3$, `IsNegator n N` holds if and only if $N$ agrees on $[0, 1]$ with `indepNegator n α` for some $\alpha \in [0, 1]$. Because `arXiv:2608.00594v1` (line 333) explicitly defines $N_\alpha$ via Eq. (8) for the rest of the paper, all results in Sections 3–6 hold as stated for all $n \ge 2$ (and extend to arbitrary `IsNegator n N` for $n \ge 3$).

## Source & Attribution

- **Title**: *An Information Theoretic Treatment of Yager's Probability Distribution Negation*
- **Author(s)**: Roberto Bruno, Ugo Vaccaro
- **Copyright**: Copyright © 2026 Roberto Bruno, Ugo Vaccaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00594 (`arXiv:2608.00594v1`); DOI: https://doi.org/10.1007/s00500-026-11413-9; Soft Computing, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s and zero additional axioms) of Roberto Bruno and Ugo Vaccaro, *"An Information Theoretic Treatment of Yager's Probability Distribution Negation"* (`arXiv:2608.00594v1`). All paper-specific definitions, lemmas, theorems, and local instances are placed inside `namespace Papers.arxiv_2608_00594` and re-exported through [`Papers/arxiv_2608_00594.lean`](Papers/arxiv_2608_00594/).

Every definition, theorem, proposition, corollary, example, and numerical trajectory in Sections 2–6 of `arXiv:2608.00594v1` is formalized on canonical Mathlib and library types (`ProbabilityTheory.IsProbDist`, `PMF`, `MeasureTheory.Measure`, `InformationTheory.klDiv`, `InformationTheory.chiSqDiv`, `InformationTheory.DiscreteChannel`, `InformationTheory.channelMutualInfo`, `InformationTheory.mutualInfoRV`, `TauCeti.MajorizedBy`, `TauCeti.IsSchurConcaveOn`, `doublyStochastic ℝ (Fin n)`, `Matrix.ergodicityCoeff`, and `Monovary`). In Section 2, one cited proposition (Proposition 3) omits Ho and Verdú's similar-ordering hypothesis and two recalled background remarks (Eq. (8) and Example 1, item 4) omit the dimension guard $n \ge 3$; concrete counterexamples and the sharp amended statements are formalized and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2608.00594v1`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 2 (lines 281–360, Eqs. (1)–(9), Definitions 1–3) | [`Preliminaries.lean`](Papers/arxiv_2608_00594/Preliminaries.lean) | Probability simplex $\mathcal{P}_n$, uniform distribution $\mathbf{u}_n$, general probability negations and negators, Yager's negator $N_Y$, uniform negator $N_U$, independent/linear negators $N_\alpha$, Klein's structural theorem ($n \ge 3$) and $n = 2$ sharpness, majorization, Schur-convex/concave functions, and $\phi$-entropies. |
| Section 2 (lines 360–369, Example 1) | [`Entropies.lean`](Papers/arxiv_2608_00594/Entropies.lean) | Gini, base-$2$ Shannon, Tsallis, and base-$2$ Rényi entropies, bridges to canonical library definitions, Schur-concavity, non-representability of Rényi entropy as a concave $\phi$-entropy ($n \ge 3$), and $n = 2, \alpha = 2$ sharpness. |
| Section 2 (lines 371–415, Eqs. (10)–(14), Definition 4, Propositions 1–3) | [`MajorizationDivergence.lean`](Papers/arxiv_2608_00594/MajorizationDivergence.lean) | Doubly stochastic matrices, Birkhoff–Hardy–Littlewood–Pólya majorization equivalence, Dobrushin's ergodicity coefficient (`Matrix.ergodicityCoeff`) and convex-sum bound, Kullback–Leibler divergence, `Fin 2` and `Fin 3` counterexamples to the unguarded Ho–Verdú statement, and its adjusted formulation under `SimilarlyOrdered`. |
| Section 3 (lines 417–498, Eqs. (15)–(21), Theorem 4) | [`KLDivergence.lean`](Papers/arxiv_2608_00594/KLDivergence.lean) | Convexity and antitonicity of $\alpha \mapsto D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$ on $[0, 1]$, derivative formula and boundary evaluation at $\alpha = 1$ via Pearson $\chi^2$-divergence $\chi^2(\mathbf{p} \Vert \mathbf{u}_n)$, and global maximality of Yager's negation in both `[0, ∞]` measure form (across all of $\mathcal{P}_n$) and real base-$2$ form. |
| Section 4 (lines 499–602, Eqs. (22)–(27), Theorem 5, Corollaries 1–2) | [`SchurConcave.lean`](Papers/arxiv_2608_00594/SchurConcave.lean) | Majorization order $\mathcal{N}_\alpha(\mathbf{p}) \preceq \mathcal{N}_{\alpha'}(\mathbf{p})$ for $0 \le \alpha' \le \alpha \le 1$, Yager majorization $\mathcal{N}_\alpha(\mathbf{p}) \preceq \mathcal{N}_Y(\mathbf{p})$, minimization of all Schur-concave functions and $\phi$-entropies at $\mathcal{N}_Y(\mathbf{p})$, and strict Shannon entropy monotonicity via Kullback–Leibler divergence. |
| Section 5 (lines 604–691, Eqs. (28)–(33), Theorem 6) | [`MutualInformation.lean`](Papers/arxiv_2608_00594/MutualInformation.lean) | Discrete memoryless channel $W_\alpha$ associated with $N_\alpha$, output law $\mathcal{N}_\alpha(\mathbf{p})$, convex channel mixture $W_\alpha = \alpha W_1 + (1 - \alpha) W_0$, vanishing mutual information $I(X; Y_1) = 0$ for the uniform channel, and maximality of mutual information at Yager's channel $W_0$. |
| Section 6 (lines 692–839, Eqs. (34)–(42), Theorems 7–8, Corollary 3, Figs. 1–2) | [`IteratedUncertainty.lean`](Papers/arxiv_2608_00594/IteratedUncertainty.lean) | Majorization $\mathcal{N}_\alpha(\mathbf{p}) \preceq \mathbf{p}$, monotonicity of Schur-concave functions under negation, transition matrix $A_\alpha$ and Dobrushin coefficient $\lambda(A_\alpha) = 1 - (1 - \alpha)/(n - 1)$, $i$-step quantitative $\phi$-entropy lower bounds, exponential convergence to $\mathbf{u}_n$ and $\log_2 n$ for $n \ge 3$, and exact rational/analytic verifications of Figures 1 and 2. |
| Umbrella export | [`../arxiv_2608_00594.lean`](Papers/arxiv_2608_00594/) | Re-exports all seven modules under `Papers.arxiv_2608_00594`. |

## Key Formalized Results

1. **Structural Characterization of Independent Negators and Classical Entropies (Section 2)**:
   - `isNegator_iff_exists_indepNegator`: For $n \ge 3$, a function $N : \mathbb{R} \to \mathbb{R}$ is an $n$-ary negator if and only if on $[0, 1]$ it equals $N_\alpha(x) = \alpha \frac{1}{n} + (1 - \alpha) \frac{1 - x}{n - 1}$ for some $\alpha \in [0, 1]$.
   - `exists_isNegator_fin_two_not_indepNegator`: Sharpness at $n = 2$ via $N(x) = \frac{1}{2} + \frac{(1 - 2x)^3}{2}$.
   - `not_exists_concave_phiEntropy_eq_renyiEntropyPaper` & `exists_strictConcave_phiEntropy_eq_renyiEntropyPaper_fin_two`: For $n \ge 3$ and $\alpha \in (0, \infty) \setminus \{1\}$, base-$2$ Rényi entropy $H_\alpha^R$ cannot be written as a concave $\phi$-entropy $\sum_{i=1}^n \phi(p_i)$ on $\mathcal{P}_n$, whereas at $n = 2, \alpha = 2$ it coincides with the strictly concave $\phi$-entropy generated by $\phi(x) = -\frac{1}{2}\log_2(x^2 + (1 - x)^2)$.
   - `sum_convexOn_vecMul_le_ergodicityCoeff` & `shannonEntropyBase2_sub_ge_klDivBase2_of_similarlyOrdered`: Dobrushin ergodicity-coefficient convex bound (Proposition 2) and repaired Ho–Verdú divergence bound (Proposition 3).

2. **Kullback–Leibler Divergence Maximality (Section 3, Theorem 4)**:
   - `klDiv_indepNegation_le_yagerNegation` & `klDiv_isNegator_le_yagerNegation`: Unconditional `[0, ∞]` inequality $D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p})) \le D(\mathbf{p} \Vert \mathcal{N}_Y(\mathbf{p}))$ for all $n \ge 2$, $\mathbf{p} \in \mathcal{P}_n$ (including Dirac vertices), and $\alpha \in [0, 1]$ (and across all `IsNegator n N` for $n \ge 3$).
   - `deriv_klDivBase2_indepNegation_one`, `klDivBase2_isNegator_le_yagerNegation`, & `isGreatest_klDivBase2_indepNegation`: On the simplex interior ($p_i < 1$), $f(\alpha) = D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$ is convex and antitone on $[0, 1]$ with $f'(1) = -\frac{1}{(n - 1)\ln 2}\chi^2(\mathbf{p} \Vert \mathbf{u}_n) \le 0$, attaining its global maximum at $\alpha = 0$ ($\mathcal{N}_Y(\mathbf{p})$).

3. **Majorization and Schur-Concave Minimization (Section 4, Theorem 5, Corollaries 1–2)**:
   - `majorizedBy_indepNegation_of_le` & `majorizedBy_indepNegation_yagerNegation`: $\mathcal{N}_\alpha(\mathbf{p}) \preceq \mathcal{N}_{\alpha'}(\mathbf{p}) \preceq \mathcal{N}_Y(\mathbf{p})$ whenever $0 \le \alpha' \le \alpha \le 1$.
   - `schurConcave_yagerNegation_le_indepNegation` & `schurConcave_yagerNegation_le_of_isNegator`: $\psi(\mathcal{N}_Y(\mathbf{p})) \le \psi(\mathcal{N}_\alpha(\mathbf{p}))$ for every Schur-concave function $\psi$ on $\mathcal{P}_n$.
   - `shannonEntropyBase2_indepNegation_ge_add_klDivBase2` & `shannonEntropyBase2_indepNegation_lt`: For $0 \le \alpha' < \alpha \le 1$ and $\mathbf{p} \ne \mathbf{u}_n$, $H(\mathcal{N}_\alpha(\mathbf{p})) \ge H(\mathcal{N}_{\alpha'}(\mathbf{p})) + D(\mathcal{N}_{\alpha'}(\mathbf{p}) \Vert \mathcal{N}_\alpha(\mathbf{p})) > H(\mathcal{N}_{\alpha'}(\mathbf{p}))$.

4. **Channel Mutual Information Maximality (Section 5, Theorem 6)**:
   - `channelOutputPMF_negationChannel`: Passing input $\mathbf{p}$ through $W_\alpha$ yields output law $\mathcal{N}_\alpha(\mathbf{p})$.
   - `channelMutualInfo_negationChannel_le_yagerChannel` & `mutualInfoRV_negationChannel_le_yagerChannel`: $I(X; Y_\alpha) \le I(X; Y_0)$ for all $\alpha \in [0, 1]$, with equality at Yager's channel $W_0$ (`isGreatest_channelMutualInfo_negationChannel`).

5. **Iterated Uncertainty Bounds and Convergence Rate (Section 6, Theorems 7–8, Corollary 3)**:
   - `majorizedBy_indepNegation_self`, `schurConcave_le_indepNegation`, & `schurConcave_le_of_isNegator`: $\mathcal{N}_\alpha(\mathbf{p}) \preceq \mathbf{p}$ and $\psi(\mathbf{p}) \le \psi(\mathcal{N}_\alpha(\mathbf{p}))$ for every Schur-concave $\psi$.
   - `ergodicityCoeff_indepNegMatrix` & `phiEntropy_iterate_indepNegation_ge`: $\lambda(A_\alpha) = 1 - \frac{1 - \alpha}{n - 1}$ and $H_\phi(\mathcal{N}_\alpha^{(i)}(\mathbf{p})) \ge \left(1 - \left(\frac{1 - \alpha}{n - 1}\right)^i\right) H_\phi(\mathbf{u}_n) + \left(\frac{1 - \alpha}{n - 1}\right)^i H_\phi(\mathbf{p})$ for all concave $\phi$ on $[0, 1]$ and $i \in \mathbb{N}$.
   - `tendsto_iterate_indepNegation` & `tendsto_shannonEntropyBase2_iterate_indepNegation`: For $n \ge 3$, $\mathcal{N}_\alpha^{(i)}(\mathbf{p}) \to \mathbf{u}_n$ and $H(\mathcal{N}_\alpha^{(i)}(\mathbf{p})) \to \log_2 n$ as $i \to \infty$, accompanied by exact trajectory checks for Figures 1 and 2 (`fig1_iterate_values`, `fig1_l1_contraction`, `fig2_thm8_comparison`).
