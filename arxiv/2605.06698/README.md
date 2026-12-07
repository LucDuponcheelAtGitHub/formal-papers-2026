# A fixed point iteration method for the arctangent with any odd order of convergence based on sine and cosine

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alois Schiessl, *"A fixed point iteration method for the arctangent with any odd order of convergence based on sine and cosine"* (`arXiv:2605.06698v2`; bilingual English pp. 1–16 and German pp. 17–32, mapping theorem labels 1:1 across both versions).

## Formalization Notes

1. **Lower index bound in Theorem (b) (`fixedpoint_arctan.tex`, lines 102 and 995)**
   - **Source statement**: In Section 1, Theorem (b) (and its German translation in Section 1, Theorem (b)), the derivatives of $T$ at the fixed point $\arctan(t)$ for $t \in \mathbb{R}^+$ and $P \in \mathbb{N}$ are displayed as
     $$T^{(k)}(\arctan(t)) = 0 \quad \text{for } 0 \le k \le 2P, \qquad T^{(2P+1)}(\arctan(t)) = (-1)^P (2P)!.$$
   - **Note**: Under the standard convention $g^{(0)} = g$ used in the paper (`fixedpoint_arctan.tex`, line 341), the $k = 0$ value is $T^{(0)}(\arctan(t)) = T(\arctan(t)) = \arctan(t)$ by Theorem (a). Because $t \in \mathbb{R}^+$ ($t > 0$), $\arctan(t) > 0$, so $T^{(0)}(\arctan(t)) \ne 0$. In Section 2.2.2 (`fixedpoint_arctan.tex`, lines 292 and 1177), the paper states the intended index range $1 \le k \le 2P$.
   - **Formalization**:
     - Counterexample for $k = 0$ and all $t > 0$: `Papers.arxiv_2605_06698.iteratedDeriv_zero_fixedPointMap_arctan_ne_zero` in `Papers/arxiv_2605_06698/HigherDerivatives.lean`, with concrete evaluation $T_{1,1}^{(0)}(\arctan 1) = \pi/4 \ne 0$ in `Papers.arxiv_2605_06698.iteratedDeriv_zero_fixedPointMap_one_arctan`.
     - Sharp amended statement for $1 \le k \le 2P$: `Papers.arxiv_2605_06698.iteratedDeriv_fixedPointMap_arctan_zero` in `Papers/arxiv_2605_06698/HigherDerivatives.lean`.

## Source & Attribution

- **Title**: *A fixed point iteration method for the arctangent with any odd order of convergence based on sine and cosine*
- **Author(s)**: Alois Schiessl
- **Copyright**: Copyright © 2026 Alois Schiessl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06698 (`arXiv:2605.06698v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

For $t > 0$ and truncation parameter $P \ge 1$ (following the paper's 1-indexed convention $P \in \mathbb{N} = \{1, 2, \dots\}$, and similarly $q \in \mathbb{N} = \{1, 2, \dots\}$ for $t = 1/q$), the paper defines the auxiliary quotient
$$f_t(x) = \frac{\sin(x) - t\cos(x)}{\cos(x) + t\sin(x)}$$
and the fixed-point iteration map
$$T_{t,P}(x) = x - \sum_{k=1}^{P} \frac{(-1)^{k-1}}{2k-1}\, f_t(x)^{2k-1}.$$

All mathematical theorems, propositions, definitions, and applications in the paper are formalized inside `namespace Papers.arxiv_2605_06698` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fixed point & first derivative** (`FixedPointMap.lean`): proves $f_t(x) = \tan(x - \arctan t)$, $\arctan(f_t(x)) = x - \arctan t$ on $(\arctan t - \pi/2, \arctan t + \pi/2)$, odd symmetry $T_{-t,P}(-x) = -T_{t,P}(x)$, positivity of $\cos x + t\sin x$ on $[0, \pi/2]$ for $t > 0$, the fixed-point identity $T_{t,P}(\arctan t) = \arctan t$ (Theorem (a)), $f_t'(x) = 1 + f_t(x)^2$, and the telescoping sum identity $T_{t,P}'(x) = (-1)^P f_t(x)^{2P}$ with $T_{t,P}'(\arctan t) = 0$.
2. **Higher derivatives at $\arctan(t)$** (`HigherDerivatives.lean`): proves $T_{t,P}^{(k)}(\arctan t) = 0$ for $1 \le k \le 2P$ and $T_{t,P}^{(2P+1)}(\arctan t) = (-1)^P (2P)!$ (Theorem (b)) using the divided-difference factorization $f_t(x) = (x - \arctan t)\,\mathrm{dslope}(f_t, \arctan t)(x)$ and Leibniz's rule. Also documents the $k = 0$ index bound discrepancy in Theorem (b) (see `## Formalization Notes`).
3. **Local contraction & exact convergence order $2P + 1$** (`ConvergenceOrder.lean`): formalizes Banach's fixed point theorem for $C^1$ self-maps on closed intervals, constructs a contraction neighborhood $U_\delta = [\arctan t - \delta, \arctan t + \delta] \subset (0, \pi/2)$ whose iterates stay in $[0, \pi/2]$, and proves local convergence $x_n \to \arctan(t)$ together with exact convergence order $2P + 1$: vanishing error ratio for $q < 2P + 1$, nonzero limit
   $$\lim_{n \to \infty} \frac{x_{n+1} - \arctan(t)}{(x_n - \arctan(t))^{2P+1}} = \frac{(-1)^P}{2P+1} \ne 0,$$
   and divergent absolute ratio for $q > 2P + 1$ (Theorem (c)).
4. **Machin-like formulas & quintic $\pi/4$ computation** (`MachinApplications.lean`): proves eventual satisfaction of the stopping criterion $|x_{n+1} - x_n| < \varepsilon$, specializes $T_{t,P}$ to rational arguments $t = 1/q$, bridges iteration convergence with `Real.IsMachinRelation` from `PaperLib.Analysis.SpecialFunctions.MachinFormula`, proves the 1-term identity $\pi/4 = \arctan(1)$ together with its uniqueness (`isMachinRelation_one_term_unique`), proves all four Störmer 2-term Machin-like identities (Euler, Hermann, Hutton, Machin) and their explicit operators ($q \in \{2, 3, 7, 5, 239\}$), and proves analytically that 8 iterations of the $q = 1, P = 2$ quintic operator starting at $x_0 = 0.7853981633975$ yield both $|x_8 - \pi/4| < 10^{-1000000}$ and the stopping test $|x_8 - x_7| < 10^{-1000000}$. The Maple 2025.2 CAS printout and PC hardware remarks at the end of Section 3.2 are empirical execution logs rather than formal mathematical claims.

## Module Map

| File | Module | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_06698.lean` | `Papers.arxiv_2605_06698` | Root umbrella importing all four modules |
| `Papers/arxiv_2605_06698/FixedPointMap.lean` | `Papers.arxiv_2605_06698.FixedPointMap` | Definitions of $f_t$, $T_{t,P}$, $x_n$; odd symmetry; Theorem (a); first derivative $T_{t,P}'(x)$ |
| `Papers/arxiv_2605_06698/HigherDerivatives.lean` | `Papers.arxiv_2605_06698.HigherDerivatives` | Smoothness, Leibniz-rule evaluation of $T_{t,P}^{(k)}(\arctan t)$ (Theorem (b)), $k=0$ counterexamples |
| `Papers/arxiv_2605_06698/ConvergenceOrder.lean` | `Papers.arxiv_2605_06698.ConvergenceOrder` | $C^1$ Banach fixed point theorem on intervals, local contraction, exact order $2P+1$ (Theorem (c)) |
| `Papers/arxiv_2605_06698/MachinApplications.lean` | `Papers.arxiv_2605_06698.MachinApplications` | Stopping criterion, $t = 1/q$ formulas, 1-term uniqueness, Störmer 2-term identities, 8-step quintic $\pi/4$ certification |
| `## Formalization Notes` | — | Statement discrepancy note and compiling counterexamples |
