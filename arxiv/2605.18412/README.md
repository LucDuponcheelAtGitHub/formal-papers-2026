# Hadamard Product of Convex Functions and Jackson Operator (`arXiv:2605.18412`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krzysztof Piejko, Janusz Sokół, and Katarzyna Trąbka-Więcław,
*Hadamard product of convex functions and Jackson operator* (`arXiv:2605.18412`).

## Formalization Notes

### 1. Lower Bound for $h(z) = z/(1 - z)$ in $\mathcal{R}(\zeta, (1 + |\zeta|)/2)$

- **Source location**: `KTW1325.tex`, Section 2, Remark 2 (lines 247–254, referencing Eq. (2.7) on lines 236–242).
- **Note**: Remark 2 states that for $h(z) = z / (1 - z) \in \mathcal{K}$ and any $\zeta \in \mathbb{C}$ with $|\zeta| \le 1$,
  $$\mathfrak{Re}\left\{\frac{h'(z)}{\mathrm{d}_\zeta h(z)}\right\} = \mathfrak{Re}\left\{\frac{1 - \zeta z}{1 - z}\right\} > \frac{1 + |\zeta|}{2}, \quad z \in \mathbb{D},$$
  and concludes that $h \in \mathcal{R}(\zeta, (1 + |\zeta|)/2)$ for every $|\zeta| \le 1$. While the identity $h'(z) / \mathrm{d}_\zeta h(z) = (1 - \zeta z)/(1 - z)$ holds for all $z \in \mathbb{D}$ and $|\zeta| \le 1$, the lower bound $(1 + |\zeta|)/2$ fails whenever $\zeta \notin [0, 1)$:
  1. Writing $u = (1 - z)^{-1}$ (which maps $\mathbb{D}$ bijectively onto $\{\operatorname{Re} u > 1/2\}$), one has
     $$\operatorname{Re}\left\{\frac{1 - \zeta z}{1 - z}\right\} = \frac{1 + \operatorname{Re}\zeta}{2} + (1 - \operatorname{Re}\zeta)\left(\operatorname{Re} u - \frac{1}{2}\right) + (\operatorname{Im}\zeta)(\operatorname{Im} u).$$
  2. When $\operatorname{Im}\zeta \ne 0$, varying $\operatorname{Im} u \in \mathbb{R}$ makes $\operatorname{Re}\{(1 - \zeta z)/(1 - z)\}$ unbounded below on $\mathbb{D}$ (for example, at $\zeta = i/2$ and $z = (9 - 3i)/10 \in \mathbb{D}$, $(1 - \zeta z)/(1 - z) = -1/2 - 3i$, whose real part is $-1/2 < 0 \le \alpha$).
  3. When $\zeta = q \in [-1, 0)$, the infimum on $\mathbb{D}$ is $(1 + q)/2 < (1 - q)/2 = (1 + |\zeta|)/2$ (for example, at $\zeta = -1/2$ and $z = -4/5 \in \mathbb{D}$, $\operatorname{Re}\{(1 - \zeta z)/(1 - z)\} = 1/3 < 3/4 = (1 + |-1/2|)/2$).
  4. When $\zeta = 1$, $(1 - z)/(1 - z) = 1$, so $\operatorname{Re}\{1\} = 1 \ngtr 1 = (1 + |1|)/2$.
- **Lean counterexamples and repaired characterization** (in [`ZetaDerivative.lean`](Papers/arxiv_2605_18412/ZetaDerivative.lean)):
  - `Papers.arxiv_2605_18412.re_deriv_div_zetaDeriv_koebeConvex_neg_half_lt` and `Papers.arxiv_2605_18412.not_isZetaDerivRatioClass_koebeConvex_neg_half` refute the bound at $\zeta = -1/2$, $z = -4/5$.
  - `Papers.arxiv_2605_18412.not_isZetaDerivRatioClass_koebeConvex_half_I` refutes $h \in \mathcal{R}(i/2, \alpha)$ for every $\alpha \ge 0$.
  - `Papers.arxiv_2605_18412.isZetaDerivRatioClass_koebeConvex_abs_iff` proves the exact equivalence for $|\zeta| \le 1$:
    $$h \in \mathcal{R}\left(\zeta, \frac{1 + |\zeta|}{2}\right) \iff \operatorname{Im}\zeta = 0 \;\wedge\; 0 \le \operatorname{Re}\zeta < 1.$$

### 2. Negative Resolution of the Open Problem (Section 3, Eq. (3.15))

- **Source location**: `KTW1325.tex`, Section 3, Open Problem (lines 499–504, Eq. (3.15)).
- **Note**: The open question asking whether $\operatorname{Re}\{f'(z) / \mathrm{d}_\zeta f(z)\} > (1 + |\zeta|)/2$ holds for all $f \in \mathcal{K}$, $z \in \mathbb{D}$, and $|\zeta| \le 1$ (`OpenProblemConjecture`) is answered negatively (`not_openProblemConjecture` in [`MainResults.lean`](Papers/arxiv_2605_18412/MainResults.lean)) using $h(z) = z / (1 - z) \in \mathcal{K}$ at $\zeta = -1/2$, $z = -4/5$, whereas the inequality holds for all real $\zeta = q \in [0, 1)$ (Corollary 3.4, `re_deriv_div_qDeriv_gt`).

### 3. Implicit Domain Clarifications in Corollaries 3.2–3.3 and Theorem 3.7

- **Corollaries 3.2–3.3 (Eqs. (3.10)–(3.13))**: The factor $(1 - \zeta)$ in the denominator has a pole at $\zeta = 1$, so the formalization makes the implicit condition $\zeta \ne 1$ explicit in `re_deriv_div_one_sub_mul_zetaDeriv_gt`, `re_inv_one_sub_mul_deriv_div_zetaDeriv_sub_one_gt_neg_half`, `re_inv_one_sub_mul_re_eq_one_sub_norm_sq_div`, and `re_deriv_div_one_sub_mul_zetaDeriv_gt_norm_sq`. Moreover, when $|\zeta| = 1$ with $\zeta \ne 1$, one has $\operatorname{Re}\{(1 + \zeta)/(2(1 - \zeta))\} = 0$, so the strict positivity inequality $0 < \operatorname{Re}\{f'(z)/((1 - \zeta)\mathrm{d}_\zeta f(z))\}$ in Eq. (3.10) / Eq. (3.12) (`re_deriv_div_one_sub_mul_zetaDeriv_pos`) is formalized on the open unit disc $\zeta \in \text{ball } 0\; 1$. Sharpness of Corollaries 3.2–3.3 is not separately wrapped as standalone lemmas, as it follows algebraically from `not_forall_re_zeta_div_one_sub_gt_of_gt_half`.
- **Theorem 3.7 (Eq. (3.20))**: The quotient $f(z) / ([\log\frac{1}{1-z}] * z\mathrm{d}_q f(z))$ has a removable $0/0$ singularity at $z = 0$. We formalize both the literal quotient inequality for nonzero $z \in \text{ball } 0\; 1$ (`re_div_hadamardProd_log_mul_qDeriv_gt`) and its `dslope` continuation across all $z \in \text{ball } 0\; 1$ including $z = 0$ (`re_dslope_div_hadamardProd_log_mul_qDeriv_gt`).

## Source & Attribution

- **Title**: *Hadamard product of convex functions and Jackson operator*
- **Author(s)**: Krzysztof Piejko, Janusz Sokół, Katarzyna Trąbka-Więcław
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.18412 (`arXiv:2605.18412v1`); arXiv math.CV (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Verification status**: Every definition, intermediate lemma, theorem, corollary, sharpness witness, and counterexample in Sections 1–3 of `KTW1325.tex` (up to `\end{document}`) is formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2605_18412` and stated directly on canonical carriers (`Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.IsStarlikeOfOrder`, `Complex.IsConvexAnalytic`, `Complex.hadamardProd`, `Complex.taylorCoeffZero`, `Complex.IsSubordinate`, `Complex.IsNormalizedCaratheodory`, `QAnalogue.qInt`, and `QCalculus.qDeriv`).
- **Notable formalization details**:
  - In Theorem 3.1, the expression $\frac{\zeta}{1 - \zeta}\left(\frac{f'(z)}{\zeta \mathrm{d}_\zeta f(z)} - 1\right)$ has removable singularities at $\zeta = 0$ and $\zeta = 1$; we formalize both the literal formula for $\zeta \notin \{0, 1\}$ (`re_zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_gt_half`) and its analytic extension `zetaRatioShift` across the entire closed disc $|\zeta| \le 1$ (`re_zetaRatioShift_pos`), recovering the Marx–Strohhäcker bound $\operatorname{Re}\{z f'(z)/f(z)\} > 1/2$ at $\zeta = 0$ and $\operatorname{Re}\{1 + z f''(z)/(2 f'(z))\} > 1/2$ at $\zeta = 1$.
  - Section 2, Remark 2 (`lines 247–254`) overstates the lower bound for $h(z) = z/(1 - z)$ when $\zeta$ is non-real or negative; see `## Formalization Notes` for the explicit counterexamples and exact characterization $\zeta \in [0, 1)$.
  - The Open Problem (Section 3, Eq. (3.15), lines 499–504) asking whether $\operatorname{Re}\{f'(z)/\mathrm{d}_\zeta f(z)\} > (1 + |\zeta|)/2$ holds for all $f \in \mathcal{K}$, $z \in \mathbb{D}$, and $|\zeta| \le 1$ is answered negatively in `not_openProblemConjecture` via $h(z) = z/(1 - z)$ at $\zeta = -1/2$, $z = -4/5$.

## Module Structure

| Module | Source correspondence | Main results |
|:--- |:--- |:--- |
| [`Papers/arxiv-2605.18412.lean`](Papers/arxiv_2605_18412/) | Umbrella re-export | Re-exports all modules in `Papers.arxiv_2605_18412` |
| [`HadamardKernel.lean`](Papers/arxiv_2605_18412/HadamardKernel.lean) | Section 1 (Eq. (1.2)), Section 2 (Eq. (2.1)) | Star-convexity of starlike images, Ruscheweyh–Sheil-Small closure, `koebeConvex`, and $\zeta$-Koebe kernel `zetaKoebeKernel` |
| [`ZetaDerivative.lean`](Papers/arxiv_2605_18412/ZetaDerivative.lean) | Section 2 (Eqs. (2.2)–(2.8), Remarks 1–3) | $\zeta$-derivative `zetaDeriv`, Jackson $q$-derivative bridge, Noshiro–Warschawski failure, ratio class `IsZetaDerivRatioClass`, and Remark 2 counterexamples |
| [`ConvexChord.lean`](Papers/arxiv_2605_18412/ConvexChord.lean) | Section 3 (Eqs. (3.3)–(3.7)) | Half-angle cotangent identities, strict sub-disc boundary convexity, circle chord orientation, and circle difference-quotient positivity |
| [`SubordinationLog.lean`](Papers/arxiv_2605_18412/SubordinationLog.lean) | Section 3 (Eqs. (3.19), (3.21)) | Möbius subordination and distortion for $(1 - q z)/(1 - z)$, Sakaguchi–Libera derivative-ratio lemma, and logarithmic Hadamard derivative |
| [`MainResults.lean`](Papers/arxiv_2605_18412/MainResults.lean) | Section 3 (Theorems 3.1, 3.6, 3.7; Corollaries 3.2–3.5; Eq. (3.15)) | Theorems 3.1, 3.6, and 3.7, Corollaries 3.2–3.5, sharpness witnesses, starlike counterexample, and negative answer to the Open Problem |
