# Formalization of *Unity of Jones polynomials in the unit circle and the plane*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Michał Jabłonowski, *Unity of Jones polynomials in the unit circle and the plane* (`arXiv:2603.14585`, staged source `jones_v2.tex`).

## Overview & Verification Scope

Every compiled mathematical statement in `jones_v2.tex` — Theorem 2.1, Proposition 3.1, and Lemma 3.2 (Beraha–Kahane–Weiss) — is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `TauCeti.MarkovBraid` link carriers and `Mathlib` complex analysis carriers (`Circle`, `AnalyticOnNhd`, `Dense`), with zero `sorry`s and zero external axioms.

- **Section 2 (Unit circle density)**: The double-twist knots $K_n = C(2n, 3)$ ($n \ge 1$) are realized as 3-strand closed braids $\langle 2, \sigma_0^{-(2n+1)} \sigma_1^{-1} \sigma_0 \sigma_1^{-1} \rangle$ in `TauCeti.MarkovBraid`. Their Jones polynomials in the classical variable $t = T^2$ (via `TauCeti.halfExponentCompress`) are derived directly from the braid skein relation, yielding the exact closed form $J_n(t) = t^{-3n-3}\frac{t^{2n}(1+t^2+t^4)+t^3-t^2-1}{1+t}$, explicit checks for $K_1 = 5_2$, $K_2 = 7_3$, $K_3 = 9_3$, nontriviality $K_n \not\sim U$, the removable-singularity evaluation $J_n(-1) = (-1)^n(6n+1) \ne 1$, the inclusion $\mu_\infty \setminus \{-1\} \subseteq \{t \in S^1 : \exists n \ge 1,\ J_n(t) = 1\}$, and density in `Circle`.
- **Section 3 (Complex plane density)**: The Beraha–Kahane–Weiss (1978) limit-of-zeros theorem is proved from first principles using Rouché's theorem (`TauCeti.rouche_add_exists_eq_zero_iff`) and the analytic inverse function theorem in `PaperLib.Analysis.Complex.BerahaKahaneWeiss`. Proposition 3.1 is then proved directly via Beraha–Kahane–Weiss on an explicit countable family of nontrivial knots (`planeDensityFamily`, each with $J_{L_m} \not\equiv 1$ and $L_m \not\sim U$ for $m \ge 1$ via $|J_{L_m}(-1)| > 1$) formed by iterated connected sums of $(2, \pm(2r+1))$-torus knots in `TauCeti.MarkovBraid`, showing that the solutions to $J_{L_n}(t) = 1$ are dense in $\mathbb{C}$.

The introductory SageMath visualization (Figure 1, prime knots up to 16 crossings) is an illustrative numerical plot and carries no formal theorem statement.

## Module Map

- [`Papers/arxiv_2603_14585.lean`](Papers/arxiv_2603_14585/): Umbrella module exporting both sections.
- [`Papers/arxiv_2603_14585/DoubleTwist.lean`](Papers/arxiv_2603_14585/DoubleTwist.lean): Complex evaluation of integer Laurent polynomials (`evalLaurent`), compressed knot Jones polynomial (`jonesPoly`, `evalJones`), the double-twist family $K_n = C(2n, 3)$, skein derivation of the closed form, cubic factorization, evaluation at $t = -1$, and Theorem 2.1.
- [`Papers/arxiv_2603_14585/PlaneDensity.lean`](Papers/arxiv_2603_14585/PlaneDensity.lean): Paper-namespace interfaces to the Beraha–Kahane–Weiss lemma (general and three-term forms), iterated connected sums of $(2, \pm(2r+1))$-torus knots, nontriviality (`jonesPoly_planeDensityFamily_ne_one`, `not_markovEquiv_planeDensityFamily_unknot`), and Proposition 3.1.
- [`PaperLib/Analysis/Complex/BerahaKahaneWeiss.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Polynomial/BerahaKahaneWeiss.lean): Reusable proof of the Beraha–Kahane–Weiss (1978) theorem on limit points of zeros of analytic exponential sums.

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration |
| :--- | :--- | :--- |
| Double-twist knot $K_n = C(2n, 3)$ | `jones_v2.tex:121` | `Papers.arxiv_2603_14585.doubleTwistKnot` |
| Closed-form $J_n(t)$ & Rolfsen $5_2, 7_3, 9_3$ | `jones_v2.tex:121,144-150` | `Papers.arxiv_2603_14585.mul_jonesPoly_doubleTwistKnot`, `evalJones_doubleTwistKnot_closedForm`, `jonesPoly_doubleTwistKnot_{one,two,three}` |
| Cubic factorization & $J_N(\zeta) = 1$ | `jones_v2.tex:172-204` | `Papers.arxiv_2603_14585.doubleTwist_cubic_factorization`, `evalJones_doubleTwistKnot_eq_one_of_pow_eq_one` |
| Removable singularity $J_n(-1) = (-1)^n(6n+1) \neq 1$ | `jones_v2.tex:206-229` | `Papers.arxiv_2603_14585.evalJones_doubleTwistKnot_neg_one`, `evalJones_doubleTwistKnot_neg_one_ne_one` |
| Theorem 2.1 (inclusion & density in $S^1$) | `jones_v2.tex:125-139` | `Papers.arxiv_2603_14585.rootsOfUnity_sdiff_neg_one_subset_doubleTwistUnity`, `dense_doubleTwistUnity_circle` |
| Lemma 3.2 (Beraha–Kahane–Weiss) | `jones_v2.tex:260-274` | `Complex.exists_zero_near_of_berahaKahaneWeiss`, `Papers.arxiv_2603_14585.berahaKahaneWeiss_lemma`, `berahaKahaneWeiss_three_term` |
| Proposition 3.1 (density in $\mathbb{C}$ & nontriviality) | `jones_v2.tex:249-255` | `Papers.arxiv_2603_14585.dense_planeDensityFamily_unity`, `jonesPoly_planeDensityFamily_ne_one`, `not_markovEquiv_planeDensityFamily_unknot`, `exists_family_knots_dense_jones_unity`, `exists_family_links_dense_jones_unity` |

## Source & Attribution

- **Title**: *Unity of Jones polynomials in the unit circle and the plane*
- **Author(s)**: Michal Jablonowski
- **Copyright**: Copyright © 2026 Michal Jablonowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14585 (`arXiv:2603.14585v1`); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
