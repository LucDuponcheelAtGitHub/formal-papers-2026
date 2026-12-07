# Formalization of `arXiv:2602.07122v1`: *Revisiting an infinitely nested radical*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records minor display and domain notes encountered while formalizing `arXiv:2602.07122v1` (`main.tex`, February 2026) over $\mathbb{R}$, together with the corresponding Lean 4 counterexamples in `Papers/arxiv_2602_07122/Counterexamples.lean` and amended statements in `Papers/arxiv_2602_07122/Identities.lean`. All concrete numerical evaluations in the paper — Equation (1.1) and Equations (1.3)–(1.6) / Corollaries 4–7 — hold unconditionally as written.

1. **Cumulative shift in the two-step display before Proposition 1 (`main.tex`, line 86)**:
   - *Source text*: The second line of the unnumbered display preceding Proposition 1 writes
     $\sqrt{n_1^2 + a_1 n_1 + a_1 x + (x - n_1 - a_1)\sqrt{n_2^2 + a_2 n_2 + a_2(x + n_1) + (x + n_1 - n_2 - a_2) F(x + n_2)}}$.
   - *Formalization note*: Applying $F(y) = \sqrt{n_2^2 + a_2 n_2 + a_2 y + (y - n_2 - a_2) F(y + n_2)}$ to $y = x + n_1$ produces the cumulative shift $F(x + n_1 + n_2)$ rather than $F(x + n_2)$ (compare lines 112 and 132, as well as the partial-sum derivations on lines 144 and 149, which all use the cumulative sum $x + \sum_{i=1}^{k} n_i$). For the parameters $x = 3$, $a_i = 0$, $n_1 = 1$, $n_2 = 3$ of Corollary 4, `counterexample_line86_typo` verifies $\sqrt{1 + 2\sqrt{15}} \neq 3$, while `proposition_one_step_two` proves the cumulative two-step identity with $x + n_1 + n_2$.

2. **Principal-root sign and domain hypotheses in Equation (2.5) and Propositions 1–3 (`main.tex`, lines 93–99, 115–121, 126, 137–142)**:
   - *Source text*: Equation (2.5) writes $x^2 = a\sqrt{x^2 + n} - n + (\sqrt{x^2 + n} - a)\sqrt{x^2 + n}$ without restricting $x^2 + n \ge 0$, and Propositions 1 and 3 state formal identities $x = \sqrt{\cdots}$ "for all $x$".
   - *Formalization note*: Over $\mathbb{R}$, $(\sqrt{u})^2 = u$ requires $u \ge 0$, and the principal square root $\sqrt{\cdots}$ is always nonnegative, so $x = \sqrt{\cdots}$ requires $x \ge 0$ (and nonnegativity of each intermediate shifted trajectory term $x + \sum_{i < k} n_i$ in Propositions 1–2 and $x^2 + \sum_{i \le k} n_i$ in Proposition 3). `counterexample_prop1_negative_x` and `counterexample_prop3_negative_x` exhibit explicit negative values ($x = -1$) where every positive-depth square-root iterate is nonnegative and hence distinct from $x$, while `nested_sqrt_relation`, `proposition_one_exact`, `proposition_two_exact`, and `proposition_three_exact` include the sharp nonnegativity conditions.

3. **Analytic convergence vs. formal substitution in Propositions 1–3 (`main.tex`, lines 93–99, 115–121, 137–142)**:
   - *Source text*: Propositions 1, 2, and 3 explicitly qualify their general identities with the adverb "formally" ("Let ... be sequences, formally, we have ... for all $x$") before specializing to concrete sequences in Corollaries 4–7.
   - *Formalization note*: As exact finite-depth functional substitutions (retaining the terminal terms $F(x + \sum_{i < N} n_i)$, $G(x + \sum_{i < N} n_i)$, and $H(\sqrt{x^2 + \sum_{i < N} n_i})$), Propositions 1–3 hold for all nonnegative trajectories (`proposition_one_exact`, `proposition_two_exact`, `proposition_three_exact`). When interpreted analytically as limits of zero-terminated finite nested radicals as $N \to \infty$, rapid decay of the additive terms relative to the trajectory (Vijayaraghavan's phenomenon) can cause the truncated approximants to converge to a finite limit strictly smaller than $x$ (or $x^2$), even when $x > 0$, $n_k > 0$, and every layer constant and multiplier is strictly positive. `counterexample_prop1_superexp_zero_tail`, `counterexample_prop2_superexp_zero_tail`, and `counterexample_prop3_superexp_zero_tail` verify this on concrete positive superexponential sequences, and `proposition_one_tendsto_zero`, `proposition_two_tendsto_zero`, and `proposition_three_tendsto_zero` supply the exact asymptotic condition under which the analytic limit equals $x$ (or $x^2$) and prove Corollaries 4–7 unconditionally.

## Source & Attribution

- **Title**: *Revisiting an infinitely nested radical*
- **Author(s)**: Aung Phone Maw
- **Copyright**: Copyright © 2026 Aung Phone Maw (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07122 (`arXiv:2602.07122v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes every algebraic identity, formal nested-radical iteration, proposition, and corollary in `arXiv:2602.07122v1` (*Revisiting an infinitely nested radical* by Aung Phone Maw, February 2026) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

In Section 2 of the preprint, Propositions 1–3 are phrased as formal infinite functional iterations ("formally, we have ..."). We formalize each of Propositions 1–3 at two complementary levels on the shared nested-radical carriers `Real.nestedSqrt` and `Real.nestedRadical` from `PaperLib.Analysis.SpecificLimits.NestedRadical`:

1. **Exact finite-depth formal iterations** (`proposition_one_exact`, `proposition_two_exact`, `proposition_three_exact`): substituting the exact trajectory values $F(x + \sum_{i < N} n_i)$, $G(x + \sum_{i < N} n_i)$, and $H(\sqrt{x^2 + \sum_{i < N} n_i})$ at any finite depth $N \in \mathbb{N}$ recovers $x$, $x^2$, and $x$ identically whenever the intermediate principal roots are evaluated on nonnegative real arguments.
2. **Rigorous infinite-radical convergence theorems** (`proposition_one_tendsto`, `proposition_one_tendsto_zero`, `proposition_two_tendsto`, `proposition_two_tendsto_zero`, `proposition_three_tendsto`, `proposition_three_tendsto_zero`): under nonnegativity of the layer coefficients, positivity of the shifted trajectory, and asymptotic tail insensitivity, the truncated nested radicals (terminated at $0$ or at any nonnegative tail bounded by the trajectory) converge to $x$, $x^2$, and $x$ as $N \to \infty$.

Using these convergence theorems, all five concrete nested radicals in Section 1 and Section 2 — Ramanujan's classical nested radical in Equation (1.1) and the four nested radicals in Equations (1.3)–(1.6) / Corollaries 4–7 — are proved unconditionally as limits of their zero-terminated finite truncations (`tendsto_ramanujan1911Seq`, `tendsto_oddQuadraticSeq`, `tendsto_evenQuadraticSeq`, `tendsto_evenQuadraticIntroSeq`, `tendsto_degreeThreeSeq`, and `tendsto_irrationalShiftSeq`).

## Module Map

- `Papers/arxiv_2602_07122.lean`: top-level umbrella re-exporting all modules of the paper.
- `Papers/arxiv_2602_07122/Defs.lean`: cumulative partial-sum trajectories, layer constants and multipliers for Identities 1–3, finite nested-radical iterates, and zero-terminated approximant sequences for Equations (1.1), (1.3)–(1.6), and Corollaries 4–7.
- `Papers/arxiv_2602_07122/Identities.lean`: Equations (1.2), (2.1), (2.3), and (2.5), functional recurrences for $F(x) = x$, $G(x) = x^2$, and $H(x) = x$, and Propositions 1–3 (`\label{identity1}`–`\label{identity3}`) in both exact finite-depth and infinite-limit forms.
- `Papers/arxiv_2602_07122/Corollaries.lean`: partial-sum coefficient simplifications (`sum_odd_coeff_eq`, `sum_even_coeff_eq`), equivalence of Equation (1.4) and Corollary 5, exact finite-depth evaluations, and unconditional limit proofs for Equation (1.1) and Corollaries 4–7.
- `Papers/arxiv_2602_07122/Counterexamples.lean`: formal boundary counterexamples accompanying `## Formalization Notes` on principal-root sign conditions, the cumulative shift at display line 86, and Vijayaraghavan-type superexponential tail sensitivity.
- `PaperLib/Analysis/SpecificLimits/NestedRadical.lean`: paper-independent theory of affine nested power and square-root radicals on $\mathbb{R}$, proving monotonicity, fixed-point upper and normalized ratio lower bounds, fixed-point convergence criteria, and superexponential sharpness.
