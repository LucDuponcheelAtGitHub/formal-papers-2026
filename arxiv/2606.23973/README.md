# A Regularised Wallis Hierarchy (`arXiv:2606.23973`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All compiled definitions, intermediate identities, closed-form evaluations, Kurokawa multiple sine relations, and Section 6 explicit examples in `regularised_wallis_hierarchy.tex` (`arXiv:2606.23973`) hold as stated under their standing assumptions and are formalized in `Papers/arxiv_2606_23973/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Regularised Wallis Hierarchy*
- **Author(s)**: S. R. Holcombe
- **Copyright**: Copyright © 2026 S. R. Holcombe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23973 (`arXiv:2606.23973v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Verification Scope

This directory provides a formalization in Lean 4 of S. R. Holcombe, *A Regularised Wallis Hierarchy* (`arXiv:2606.23973`, compiled source `regularised_wallis_hierarchy.tex`). All definitions, intermediate analytic identities, infinite products, closed-form evaluations, Kurokawa multiple sine connections, and Section 6 explicit examples in the compiled paper are formalized inside `namespace Papers.arxiv_2606_23973` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized pillars, and zero open-conjecture hypotheses.

Whenever possible, definitions and proofs build on canonical shared objects from `Mathlib`, `TauCeti`, and `PaperLib`, including:
- `riemannZeta` (`Mathlib.NumberTheory.LSeries.RiemannZeta`),
- `Real.Gamma` (`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`) and `Real.digamma` (`TauCeti.Analysis.SpecialFunctions.Gamma.Real`),
- `Real.eulerMascheroniConstant` (`Mathlib.NumberTheory.Harmonic.EulerMascheroni`) and `harmonic` (`Mathlib.NumberTheory.Harmonic.Defs`),
- `Real.glaisherKinkelinConstant` (`PaperLib.Analysis.SpecialFunctions.LogGammaFourier`) and Raabe/half-interval log-Gamma integrals (`PaperLib.Analysis.SpecialFunctions.BarnesG`),
- `MultipleZeta.polylog` (`PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko`).

## Module Map

- [Papers/arxiv_2606_23973.lean](Papers/arxiv_2606_23973/): Top-level module re-exporting all submodules below.
- [ZetaTails.lean](Papers/arxiv_2606_23973/ZetaTails.lean): Sections 1–2 — classical Wallis product, telescoping reciprocal product, minimal-subtraction cutoff $J_m = \lfloor (m + 1) / 2 \rfloor$, regularised Wallis hierarchy $P_m$, convergence, $\log P_m = -T_m$, and even/odd zeta tails.
- [LogGammaMoments.lean](Papers/arxiv_2606_23973/LogGammaMoments.lean): Section 3 analytic foundations — polynomial-trigonometric moments, Taylor series of $\log\Gamma(1 + x)$, odd-zeta digamma generating functions, digamma moments $M_k$, and Kummer–Parseval closed forms for log-Gamma moments $L_p$.
- [EvenBranch.lean](Papers/arxiv_2606_23973/EvenBranch.lean): Section 3 even branch — cotangent generating series, integration by parts, log-sine moments $I_a$, elementary moments $K_a$, and closed formulas for $\log P_{2a}$ and $P_{2a}$ ($a \ge 1$).
- [OddBranch.lean](Papers/arxiv_2606_23973/OddBranch.lean): Section 3 odd branch — endpoint pole cancellation at $x = 1$ and finite binomial evaluation of $\log P_{2a+1}$ and $P_{2a+1}$ ($a \ge 0$) via $M_k$.
- [HyperbolicCompanion.lean](Papers/arxiv_2606_23973/HyperbolicCompanion.lean): Section 4 — two-parameter hierarchy $P_m(A, B)$, hyperbolic companion $P_m^+ = P_m(0, 1)$, logarithmic linearity $\log P_m(A, B) = A \log P_m + B \log P_m^+$, and polylogarithm closed forms for $\log P_{2a}^+$ and $P_{2a}(A, B)$ ($a \ge 1$).
- [OneSidedFactors.lean](Papers/arxiv_2606_23973/OneSidedFactors.lean): Section 5 (Part 1) — entire parameterized products $F_m(z)$ and $G_m(z)$, recovery of $P_m$ from $F_m'(1)$, imaginary evaluation $F_m(i)$, one-sided canonical products $\Phi_m(z)$, and symmetric factorization $\Phi_m(z)\Phi_m(-z) = F_m(z)$.
- [KurokawaSine.lean](Papers/arxiv_2606_23973/KurokawaSine.lean): Section 5 (Part 2) — hyperbolic companion via $F_m(i)$, Kurokawa canonical factors $\mathcal{P}_r(u)$ and multiple sine functions $S_r(z)$, $S_{2a+1}'(1)$, Allouche's evaluation $S_3'(1) = -2\pi$ and $P_2 = \pi / e^{3/2}$, imaginary evaluation $S_{2a+1}(i)$, and the odd-branch quotient formula for $S_{2a+2}(z)$ away from its poles $z = -n$ ($n \ge 1$).
- [Examples.lean](Papers/arxiv_2606_23973/Examples.lean): Section 6 — explicit evaluations of $P_0, P_1, P_2, P_3, P_4$, the half-value $F_1(1/2) = 2^{1/12} A^{-3} \exp((\gamma + 2)/4)$, and hyperbolic/two-parameter specialisations $P_0(0,1)$, $P_0(1,1)$, $P_2(0,1)$, $P_2(1,1)$, $P_2(1,-1)$, $P_4(0,1)$, and $P_4(1,1)$.

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_23973'
lake exe axioms --module 'Papers.arxiv_2606_23973'
```
