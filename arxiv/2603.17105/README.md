# Quantitative Asymptotic Regularity and $T$-Asymptotic Regularity for the Inexact Generalized Halpern Iteration (`arXiv:2603.17105v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the definitions, quantitative bounds,
main asymptotic and $T$-asymptotic regularity theorems, iteration specializations, and concrete
rate schedules from `arXiv:2603.17105v2` (submitted `2026-07-14`, updated `2026-07-15`). Every
theorem is proved in Lean using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry`s, no extra axioms, and full coverage of all formalizable statements in Sections 1–5
of the source TeX manuscript (`Dumitru+Leustean-main.tex`).

## Formalization Notes

All mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 1–5 of
`Dumitru+Leustean-main.tex` (`arXiv:2603.17105v2`, updated `2026-07-15`) are formalized faithfully
with no statement discrepancies. The following implementation notes record minor Lean-specific
conventions and supplementary results included alongside the manuscript statements:

- **Natural-number formulation of Lemma 3.4(i)**: For parameter sequences $(\delta_n) \subseteq [0, 1]$
  and any divergence rate $\sigma_1$ of $\sum_{n=0}^{\infty} \delta_n$, Lemma 3.4(i) states
  $\sigma_1(n) \ge n - 1$ for all $n \in \mathbb{N}$ (citing Firmino and Leuștean,
  `arXiv:2512.09968`, Lemma 2.3(i)). In Lean 4 this is stated equivalently over `ℕ` as
  `n ≤ σ₁ n + 1` (`Papers.arxiv_2603_17105.le_divergenceRate_add_one`). In addition,
  [`Papers/arxiv_2603_17105/NormBounds.lean`](Papers/arxiv_2603_17105/NormBounds.lean) provides the supplementary strict
  bound `le_divergenceRate_of_lt_one` (`n ≤ σ₁ n` under the stronger assumption $\delta_i < 1$) and
  the sharpness witness `exists_halpern_divergenceRate_counterexample`, showing that
  $\sigma_1(1) = 0 < 1$ can occur when $\delta_0 = 1$ (confirming that the $n - 1$ lower bound in
  Lemma 3.4(i) is sharp).
- **Explicit residual series upper bound `M_r`**: Following Subsection 3.2,
  `Papers.arxiv_2603_17105.halpernErrBound` defines $M_r = 0$ when $r_n = 0$ for all $n \in \mathbb{N}$
  and $\lceil \sum_{i=0}^{\lambda_2(0)} \|r_i\| + 1 \rceil$ otherwise. In
  [`Papers/arxiv_2603_17105/MainTheorems.lean`](Papers/arxiv_2603_17105/MainTheorems.lean), the `*_of_bound` variants of
  Theorems 4.1 and 4.2 additionally accept any explicit upper bound $M_r$ on
  $\sum_{n=0}^{\infty} \|r_n\|$ (such as $M_r = 2 \lceil \|r^*\| \rceil$ in Examples 1 and 2).

## Source & Attribution

- **Title**: Quantitative asymptotic regularity and $T$-asymptotic regularity for the inexact
  generalized Halpern iteration
- **Authors**: Nicoleta Dumitru and Laurențiu Leuștean
- **Copyright**: Copyright © 2026 Nicoleta Dumitru and Laurențiu Leuștean (retained by the authors
  under the source license; the preprint does not print a separate copyright line in its TeX
  preamble).
- **Source**: [arXiv:2603.17105v2](https://arxiv.org/abs/2603.17105v2) (submitted `2026-07-14`,
  updated `2026-07-15`).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The underlying source work and this adapted formalization are
  provided as-is, without warranties of any kind (see Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2603_17105.lean` and
  `Papers/arxiv_2603_17105/**/*.lean`), supporting general-purpose rate modules
  (`PaperLib.Analysis.QuantitativeRates.{ProductDecay,SeriesModuli}`), and documentation
  (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint,
  translating its mathematical definitions, quantitative hypotheses, theorems, and proofs into
  machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

- Formalizes all mathematical definitions, lemmas, propositions, theorems, and corollaries across
  Sections 1–5 of `Dumitru+Leustean-main.tex` (`arXiv:2603.17105v2`).
- Axioms used: strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero
  custom axioms and zero `sorry`s.
- Includes a concrete non-degenerate intended-domain witness in `EuclideanSpace ℝ (Fin 2)` with
  non-identity coordinate reflection $T$, non-constant contraction $f$, nonzero fixed point
  $p = (1, 1)$, $x_0 = (2, 0) \neq p$, and $r^* = (1, 0) \neq 0$ jointly inhabiting Examples 1, 2,
  and 3 (`Papers.arxiv_2603_17105.intended_domain_nonvacuity_witness`).

## Section-to-Module Mapping

| Source location (`Dumitru+Leustean-main.tex`, `arXiv:2603.17105v2`) | Mathematical content | Lean module / declarations |
|:--- |:--- |:--- |
| Section 2 (Lemmas 2.1–2.3, Proposition 2.4, Equation (3)) | Convergence rates, Cauchy moduli, series upper bounds, divergence rates, linear combinations, rational $O(1/n)$ and $O(1/n^2)$ moduli, quantitative Xu theorem | `PaperLib.Analysis.QuantitativeRates.{ProductDecay,SeriesModuli,Basic,XuLemma}` |
| Section 1 (Equations (1)–(2)), Section 3 (Equations (5), (8)) | Iteration definitions (`inexactGenHalpern`, `kanzowShehuIter`, `genHalpernIter`, `samIter`), regularity predicates, `IsHalpernParam`, `halpernBoundZero`, `halpernBoundSeq`, `halpernConst` | [`Papers/arxiv_2603_17105/Defs.lean`](Papers/arxiv_2603_17105/Defs.lean) |
| Section 3 (Lemmas 3.1–3.6, Equations (4), (6)–(7), (9)–(10)) | Inductive and consecutive-step norm inequalities, uniform step bounds, and divergence-rate bounds + sharpness witness | [`Papers/arxiv_2603_17105/NormBounds.lean`](Papers/arxiv_2603_17105/NormBounds.lean) |
| Section 4 (Theorems 4.1–4.3, Equations (11)–(15)) | Quantitative rates $\Phi, \Psi, \Phi^*, \Psi^*$ and qualitative ($T$-)asymptotic regularity theorem for `inexactGenHalpern` | [`Papers/arxiv_2603_17105/MainTheorems.lean`](Papers/arxiv_2603_17105/MainTheorems.lean) |
| Subsections 4.1–4.3 (Propositions 4.4–4.5) | Kanzow--Shehu, exact generalized Halpern, SAM ($\Phi_0, \Psi_0$), and classical Halpern (`MonotoneOperator.halpernIter`) specializations | [`Papers/arxiv_2603_17105/Specializations.lean`](Papers/arxiv_2603_17105/Specializations.lean) |
| Subsection 5.1 (Example 1, Lemmas 5.1–5.2) | Exact partition schedule $\alpha_n = \lambda/(n+J)$, $\delta_n = 1/(n+J)$ and verifications of `(Q0)`--`(Q2 r_n)`, `(Q1 δ_n)`, `(Q1^* δ_n)` | [`Papers/arxiv_2603_17105/Example1.lean`](Papers/arxiv_2603_17105/Example1.lean) |
| Subsection 5.1 (Equations (16)–(17), Propositions 5.3–5.4, Corollary 5.5) | Exponential rates `ex1Phi`/`ex1Psi`, polynomial rates `ex1PhiStar`/`ex1PsiStar`, and quadratic Kanzow--Shehu rates `ex1TildePhi`/`ex1TildePsi` | [`Papers/arxiv_2603_17105/Example1Rates.lean`](Papers/arxiv_2603_17105/Example1Rates.lean) |
| Subsection 5.2 (Example 2, Equation (18), Propositions 5.6–5.7, Corollary 5.8) | Strict defect schedule $1 - (\alpha_n + \beta_n + \delta_n) = 1/(n+J)^2$ with $M_{\alpha,\beta,\delta} = 2$, exponential/polynomial/quadratic rates | [`Papers/arxiv_2603_17105/Example2.lean`](Papers/arxiv_2603_17105/Example2.lean) |
| Subsection 5.3 (Example 3, Lemma 5.9, Equation (19), Proposition 5.10, Equations (20)–(21)) | Sabach--Shtern recurrence lemma (`sabachShtern_le`), linear $O(1/n)$ rates for inexact generalized Halpern and Kanzow--Shehu iterations, and $\mathbb{R}^2$ Euclidean witness | `PaperLib.Analysis.QuantitativeRates.SabachShtern`, [`Papers/arxiv_2603_17105/Example3.lean`](Papers/arxiv_2603_17105/Example3.lean) |
