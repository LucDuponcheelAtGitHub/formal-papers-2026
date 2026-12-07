# Formalization of `arXiv:2606.13112v1` — *Invariance of the Initial Coefficient Differences of Ma-Minda Convex Functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Umar Raza, Mohsan Raza, and Rashid Ali
- **Title**: *Invariance of the Initial Coefficient Differences of Ma-Minda Convex Functions*
- **Source**: `arXiv:2606.13112v1` (`Convex.tex`)
- **Umbrella Module**: `Papers.arxiv_2606_13112` (`Papers/arxiv-2606.13112.lean`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`, zero external megatheorems, and zero unproven conjecture hypotheses.

## Formalization Notes

- **Local vs. global Koebe $1/4$-disk inverse**: Inverse Maclaurin coefficients $A_n$ (`Papers.arxiv_2606_13112.invMaclaurinCoeff`) are defined via the canonical local holomorphic inverse `Complex.localInvZero f` (valid whenever $f'(0) = 1$), and are proved in `Papers.arxiv_2606_13112.IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn` to agree with the global Koebe $1/4$-disk inverse `Function.invFunOn f (Metric.ball 0 1)` whenever $f \in \mathcal{S}$. The global inverse versions of Theorem 2.3 (`maclaurinCoeff_invFunOn_three_sub_two_le`, `le_maclaurinCoeff_invFunOn_three_sub_two`, and their attainment theorems) assume `Complex.IsNormalizedCaratheodory Φ` to guarantee univalence.
- **Booth lemniscate parameter range**: For the Booth lemniscate subordinator $\Phi_{\mathcal{BS}}(\alpha, z) = 1 + z / (1 - \alpha z^2)$, univalence on $\mathbb{D}$ (and hence `Papers.arxiv_2606_13112.IsMaMindaSubordinator` admissibility) is proved equivalent to $|\alpha| \le 1$ via `Papers.arxiv_2606_13112.isMaMindaSubordinator_maMindaPhiBooth_iff`.

## Source & Attribution

- **Title**: *Invariance of the Initial Coefficient Differences of Ma-Minda Convex Functions*
- **Author(s)**: Umar Raza, Mohsan Raza, Rashid Ali
- **Copyright**: Copyright © 2026 Umar Raza, Mohsan Raza, Rashid Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13112 (`arXiv:2606.13112`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes every definition, lemma, theorem, sharpness construction, invariance
criterion, and concrete subclass example in `arXiv:2606.13112v1` for holomorphic functions on the
open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ (`Metric.ball (0 : ℂ) 1`):

1. **Normalized analytic functions, Koebe $1/4$-disk inverses, and Ma–Minda subordinators**:
   For $f \in \mathcal{A}$ (`Complex.IsNormalizedAnalytic`), Maclaurin coefficients
   $a_n = f^{(n)}(0) / n!$ (`Papers.arxiv_2606_13112.maclaurinCoeff`) converge to
   $f(z) = z + \sum_{n=2}^\infty a_n z^n$ on $\mathbb{D}$, while inverse Maclaurin coefficients
   $A_n$ (`Papers.arxiv_2606_13112.invMaclaurinCoeff`) are defined via the canonical local
   holomorphic inverse `Complex.localInvZero f`, agree with the global inverse
   `Function.invFunOn f (Metric.ball 0 1)` on the Koebe disk $B(0, 1/4)$ whenever
   $f \in \mathcal{S}$ (`Complex.IsSchlicht`), and satisfy the proved identities $A_2 = -a_2$ and
   $A_3 = 2a_2^2 - a_3$. Every geometric Ma–Minda subordinator
   (`Papers.arxiv_2606_13112.IsMaMindaSubordinator`) is proved to satisfy Schwarz reflection
   symmetry $\Phi(\overline{z}) = \overline{\Phi(z)}$ on $\mathbb{D}$ and therefore has real second
   Taylor coefficient $B_2 \in \mathbb{R}$.
2. **Sharp bounds on $|a_3| - |a_2|$ and $|A_3| - |A_2|$ across $\mathcal{C}(\Phi)$**:
   Using the second-order Carathéodory coefficient parameterization (Lemma 2.1 in
   `PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff`) and Ma–Minda ODE realization
   (`PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff`), Theorem 2.2 and Theorem 2.3 establish
   the sharp piecewise upper and lower bounds (as well as sharp two-sided bounds on
   $\bigl||a_3| - |a_2|\bigr|$ and $\bigl||A_3| - |A_2|\bigr|$) for both general holomorphic
   subordinators with $B_1 = \Phi'(0) > 0$, $B_2 = \Phi''(0) / 2 \in \mathbb{C}$ and geometric
   Ma–Minda subordinators (`Papers.arxiv_2606_13112.IsMaMindaSubordinator`), with explicit
   attainment witnesses in $\mathcal{C}(\Phi)$ in every regime.
3. **Invariance and non-invariance of upper and lower bounds**:
   Remark 2.4 (`4 B_1 > \max\{|B_1^2 + B_2|, |2 B_1^2 - B_2|\}`) and Remark 2.6 ($B_2 = B_1^2 / 2$)
   are proved together with exact `iff` characterizations of functional `sSup` and `sInf`
   invariance (via strict monotonicity of the lower bound in the auxiliary modulus $\|W\|$).
   Example 2.5 and Example 2.7 are formalized across all seven classical subordinating functions
   $\Phi_e, \Phi_{\sin}, \Phi_L, \Phi_l, \Phi_{RL}, \Phi_C$, and $\Phi_{\mathcal{BS}}(\alpha)$
   with full `Papers.arxiv_2606_13112.IsMaMindaSubordinator` instantiations (making explicit the
   sharp parameter bound $|\alpha| \le 1$, proved equivalent to Ma–Minda subordinator admissibility
   via `Papers.arxiv_2606_13112.isMaMindaSubordinator_maMindaPhiBooth_iff`), alongside the classical
   convex kernel $(1 + z)/(1 - z)$ and explicit lower-bound and upper-bound non-invariance
   witnesses.

## Section-to-Module Mapping

| Source Location (`Convex.tex`) | Content | Lean Module(s) |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1), (1.2), Eq. (1.3), Eq. (1.4) | Normalized class $\mathcal{A}$, Ma–Minda class $\mathcal{C}(\Phi)$, Koebe $1/4$-disk inverse series, $A_2 = -a_2$, $A_3 = 2a_2^2 - a_3$, `Papers.arxiv_2606_13112.IsMaMindaSubordinator` | `Papers/arxiv-2606.13112/Defs.lean`, `PaperLib/Analysis/UnivalentFunctions/{Subordination,LogarithmicCoeff}.lean` |
| Section 2, Lemma 2.1 | Second-order Carathéodory coefficient parameterization and boundary extremal uniqueness | `PaperLib/Analysis/UnivalentFunctions/CaratheodoryCoeff.lean` |
| Section 2, Theorem 2.2 & Theorem 2.3 | Sharp piecewise upper, lower, and two-sided bounds on $\lvert a_3\rvert - \lvert a_2\rvert$ and $\lvert A_3\rvert - \lvert A_2\rvert$ with attainment in $\mathcal{C}(\Phi)$ | `Papers/arxiv-2606.13112/BidiscBounds.lean`, `Papers/arxiv-2606.13112/MainTheorems.lean` |
| Section 2, Remark 2.4 & Remark 2.6 | Upper- and lower-bound invariance criteria and exact `sSup` / `sInf` `iff` characterizations | `Papers/arxiv-2606.13112/BidiscBounds.lean`, `Papers/arxiv-2606.13112/MainTheorems.lean` |
| Section 2, Example 2.5 & Example 2.7 | Subordinators $\Phi_e, \Phi_{\sin}, \Phi_L, \Phi_l, \Phi_{RL}, \Phi_C, \Phi_{\mathcal{BS}}(\alpha)$, `Papers.arxiv_2606_13112.IsMaMindaSubordinator` instantiations, closed-form sharp bounds, invariance, and non-invariance | `Papers/arxiv-2606.13112/Subordinators.lean`, `Papers/arxiv-2606.13112/SubordinatorGeometry.lean`, `Papers/arxiv-2606.13112/Examples.lean` |
