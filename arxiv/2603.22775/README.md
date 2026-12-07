# Formalization of `arXiv:2603.22775v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Artur Kawalec, *On the series expansion of k-free Dirichlet series and its
analytical continuation* (`arXiv:2603.22775v1`, submitted 2026-03-24).

## Overview and Verification Scope

Every theorem, definition, and proof is verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

## Conditional Hypotheses & Scope

- **Unconditional results**: Theorem 1 (Eq. (5), in real, complex, and integer-limit forms), the
  Laurent series expansion around $s = 1$ on $|s - 1| < 1 - 1/k$ (Eq. (4)), the closed form for
  $\gamma_0^{M,k}$ and $\zeta'(k)$ (Eqs. (16)–(20)), the iterated-derivative formula (Eq. (21)),
  the limits as $k \to \infty$ (Eqs. (14)–(15)), the counting asymptotics $Q_k(x) \sim x/\zeta(k)$
  and $f_k(x) = O(x^{1/k})$ (Eqs. (22)–(27)), the Stieltjes integral continuation (Eq. (37)) and
  partial-sum analytic continuation (Eq. (49)) on $\Re(s) > 1/k$, the Euler–Maclaurin limit for
  $\zeta(s)$ on $\Re(s) > 0$ (Eq. (50)), the first-zero asymptotic (Eq. (52)), the repaired
  reciprocal-zeta limit (Eq. (53)), and the Taylor expansion at $s = 1/k$ (Eq. (54)) are all
  proved unconditionally for every integer $k \ge 2$.
- **Conditional results (`Nat.PowerFreeErrorConjecture`)**: In Sections 2–4 (Eq. (28), lines 377–381;
  Eq. (49), line 530; Eqs. (55)–(60), lines 574–601), the paper invokes the counting error bound
  $f_k(x) = O(x^{1/(2k)})$ attributed to the Riemann Hypothesis in reference [3]
  (Mossinghoff–Oliveira e Silva–Trudgian, `arXiv:1912.04972`). That bound (and even the weaker
  conjecture $f_k(x) = O_\varepsilon(x^{1/(2k) + \varepsilon})$ for all $\varepsilon > 0$) is an
  open conjecture strictly stronger than what is currently known from the Riemann Hypothesis alone.
  Accordingly, we formalize the sharp open hypothesis
  `Nat.PowerFreeErrorConjecture k` ($f_k(x) = O_\varepsilon(x^{1/(2k) + \varepsilon})$) in
  `PaperLib.NumberTheory.ArithmeticFunction.PowerFreeDirichlet`, prove unconditionally that
  `Nat.PowerFreeErrorConjecture k` implies `RiemannHypothesis`
  (`powerFreeErrorConjecture_imp_riemannHypothesis`), prove that it is *logically equivalent* to
  the validity of Eq. (49) on $\Re(s) > 1/(2k)$
  (`powerFreeErrorConjecture_iff_tendsto_kFreePartialDirichlet`), and prove the Section 3–4
  continuation and $\zeta(1/k)$ limit formulas (Eqs. (48)–(49), (51), (55)–(60)) both under any
  abstract error exponent $f_k(t) = O(t^\theta)$ ($\theta < 1/k$) and as corollaries of
  `Nat.PowerFreeErrorConjecture k` (in `Papers.arxiv_2603_22775.DirichletLimits` and
  `Papers.arxiv_2603_22775.FirstZero`).
- **Source discrepancies and minor typographical notes**: Three mathematically false claims in the
  compiled TeX (the $R = 1 + 2/k$ analyticity disk on line 66, the $O(1/x)$ error terms in
  Eqs. (10) and (12), and the missing minus sign in the exponent $x^{1 - 1/k}$ of Eq. (53)) are
  refuted unconditionally in `Papers.arxiv_2603_22775.Errata` and repaired in
  `StieltjesExpansion` and `FirstZero`; see [Formalization Notes](#formalization-notes). In
  Section 4, Eq. (59) (line 596), the specialization to $k = 4$ prints $n^{1/k}$ in the
  denominator; it is formalized with $n^{1/4}$ in `eq59_zeta_one_fourth`.
- **Numerical tables and figures**: Tables 1–5 (30-digit numerical evaluations via Mathematica /
  PARI/GP) and Figures 1–4 (oscillation plots of Eqs. (57)–(60)) are computational illustrations
  rather than mathematical theorems and are not formalized as numeric-approximation assertions.

## Module Structure

| Module | Contents | Paper Correspondence |
| :--- | :--- | :--- |
| `PaperLib.NumberTheory.ArithmeticFunction.PowerFreeDirichlet` | $k$-free indicator $\mu^{(k)}$ on canonical `Nat.IsKFree`/`Nat.kFreeCount` (`PowerFree`), Möbius identity, multiplicativity, Dirichlet series $\zeta(s)/\zeta(ks)$ & derivatives, averaged count $Q_k^{\mathrm{avg}}$, remainder $f_k(x) = O(x^{1/k})$, `Nat.PowerFreeErrorConjecture` | Eqs. (1)–(3), (22)–(29) |
| `Papers.arxiv_2603_22775.Defs` | `kFreeZetaRatio`, `kFreeRegularPart`, `gammaMK`, `gammaMKReal`, Laurent expansion at $s = 1$, harmonic bounds, closed form for $\gamma_0^{M,k}$ and $\zeta'(k)$, limits as $k \to \infty$ | Section 1, Eqs. (4), (6)–(9), (14)–(20) |
| `Papers.arxiv_2603_22775.AnalyticContinuation` | Meromorphic extension `kFreeZetaRatioExt`, derivative $k\,\zeta(1/k)$ at $s = 1/k$, Stieltjes integral identity for $\zeta(s)/\zeta(ks)$ | Section 2, Eq. (37) |
| `Papers.arxiv_2603_22775.StieltjesExpansion` | Stieltjes integration, exp-log power series on $\|s - 1\| < 1 - 1/k$, **Theorem 1** (`theorem1_gammaMKReal`, `theorem1_gammaMK`, `theorem1_gammaMKReal_nat`), Eq. (21), Eqs. (11), (13), repaired Eqs. (10), (12) | Sections 1–2, Theorem 1 (Eq. (5)), Eqs. (10)–(13), (21), (30)–(46) |
| `Papers.arxiv_2603_22775.DirichletLimits` | `Nat.PowerFreeErrorConjecture k → RiemannHypothesis`, remainder identities (Eq. (48)), partial-sum continuation (Eq. (49)), exact conjecture equivalence, Euler–Maclaurin limit (Eq. (50)) | Section 3, Eqs. (47)–(50) |
| `Papers.arxiv_2603_22775.FirstZero` | Zeros remark, first-zero asymptotic (Eq. (52)), repaired Eq. (53), Taylor expansion at $s = 1/k$ (Eq. (54)), $\zeta(1/k)$ limit formulas and $k = 2, 3, 4, 5$ instances | Section 4, Eqs. (51)–(60) |
| `Papers.arxiv_2603_22775.Errata` | Unconditional counterexamples under standard Lean axioms for the three source discrepancies | Section 1 (line 66, Eqs. (10), (12)), Section 4 (Eq. (53)) |
| `Papers.arxiv_2603_22775` | Root export module re-exporting all six paper modules | Full paper |

## Source & Attribution

- **Title**: *On the series expansion of k-free Dirichlet series and its analytical continuation*
- **Author(s)**: Artur Kawalec
- **Copyright**: Copyright © 2026 Artur Kawalec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.22775 (`arXiv:2603.22775v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source file: `k_free_mu_v1_22mar26_final2.tex` (`arXiv:2603.22775v1`,
Artur Kawalec, *On the series expansion of k-free Dirichlet series and its analytical
continuation*, submitted 2026-03-24).

All counterexamples and repaired statements below are formalized under standard Lean axioms in
`Papers.arxiv_2603_22775.Errata`, `Papers.arxiv_2603_22775.StieltjesExpansion`, and
`Papers.arxiv_2603_22775.FirstZero`.

---

### 1. Radius of convergence of the Laurent expansion around $s = 1$ (Section 1, line 66)

- **Compiled claim**: In Section 1 (line 66, immediately following Eq. (4)), the paper states that
  the regular part of $\zeta(s)/\zeta(ks)$ about $s = 1$ is analytic on the open disk
  $|s - 1| < 1 + 2/k$, claiming that the closest singularity to $s = 1$ is the first trivial zero
  at $ks = -2$ (i.e., $s = -2/k$).
- **Discrepancy**: For every $k \ge 2$, the nontrivial zeros of $\zeta$ generate poles of
  $\zeta(s)/\zeta(ks)$ in the open right half-plane $\Re(s) > 0$. Specifically, starting from the
  lowest critical-line zero $\rho_0$ of $\zeta$ and taking the smallest $m \ge 1$ with
  $\zeta(\rho_0 / k^m) \ne 0$, the point $s_0 = \rho_0 / k^m$ satisfies $\Re(s_0) > 0$,
  $\zeta(k s_0) = 0$, and $\zeta(s_0) \ne 0$
  (`Papers.arxiv_2603_22775.exists_pole_kFreeZetaRatio_pos_re`). As $k \to \infty$,
  $|s_0 - 1|^2 \le 1 - 2\Re(s_0) + \|\rho_0\|^2 / k^2 < (1 + 2/k)^2$ whenever
  $k > \|\rho_0\|^2 / 4$ (in particular for all $k \ge 51$, since $|\rho_0| \approx 14.14$ and
  $|\rho_0|^2 / 4 \approx 50.01$; when $m = 1$, where $2\Re(s_0) = 1/k$, the inclusion already
  holds for all $k \ge 40$), so $s_0$ lies strictly inside the open disk $|s - 1| < 1 + 2/k$.
- **Formal counterexamples**:
  - `Papers.arxiv_2603_22775.exists_not_continuousOn_kFreeRegularPart_ball`
  - `Papers.arxiv_2603_22775.exists_not_analyticOnNhd_kFreeRegularPart_ball`
- **Repair**: The regular part `kFreeRegularPart k` is analytic at $s = 1$
  (`Papers.arxiv_2603_22775.analyticAt_kFreeRegularPart`) and its Taylor series about $s = 1$
  converges unconditionally on the open disk $|s - 1| < 1 - 1/k$ for every $k \ge 2$
  (`Papers.arxiv_2603_22775.hasSum_kFreeRegularPart_at_one`), which suffices for the entire
  proof of Theorem 1.

---

### 2. $O(1/x)$ error term in the $k$-free harmonic sum (Section 1, Eqs. (10) and (12), lines 107 and 119)

- **Compiled claim**: In Section 1, Eq. (10) (line 107, for $k = 2$) and Eq. (12) (line 119, for
  general $k \ge 2$) assert
  $$\sum_{n \le x} \frac{\mu^{(k)}(n)}{n} = \gamma^{M,k} + \frac{1}{\zeta(k)} \log x + O\!\left(\frac{1}{x}\right).$$
- **Discrepancy**: For every $k \ge 2$ and every constant $c \in \mathbb{R}$, an error bound of
  $O(1/x)$ is impossible. By Abel summation, if
  $\sum_{n \le x} \mu^{(k)}(n)/n - c - \zeta(k)^{-1}\log x = O(1/x)$, then the $k$-free counting
  remainder would satisfy $f_k(x) = Q_k(x) - x/\zeta(k) = O(\log x)$, which by the Stieltjes
  integral representation would force $\zeta(s)/\zeta(ks)$ to be holomorphic across the entire
  right half-plane $\Re(s) > 0$ (aside from $s = 1$), contradicting the pole $s_0$ in $\Re(s) > 0$
  from `exists_pole_kFreeZetaRatio_pos_re`.
- **Formal counterexamples**:
  - `Papers.arxiv_2603_22775.not_kFreePartialLogSum_zero_sub_isBigO_inv` (every $k \ge 2$ and
    every $c \in \mathbb{R}$)
  - `Papers.arxiv_2603_22775.not_eq12_isBigO_inv` (Eq. (12) for every $k \ge 2$)
  - `Papers.arxiv_2603_22775.not_eq10_isBigO_inv` (Eq. (10) for $k = 2$)
- **Repair**: Unconditionally for every $k \ge 2$, the remainder is $O(x^{1/k - 1})$ (in
  particular $O(x^{-1/2})$ for $k = 2$), formalized in
  `Papers.arxiv_2603_22775.eq12_repaired_isBigO` and
  `Papers.arxiv_2603_22775.eq10_repaired_isBigO`; more generally, whenever $f_k(t) = O(t^\theta)$
  with $\theta < 1$, the remainder in the $m$-th log-power sum is $O(x^{\theta - 1} (\log x)^m)$
  (`Papers.arxiv_2603_22775.isBigO_kFreePartialLogSum_sub_of_isBigO`).

---

### 3. Sign of the exponent in the reciprocal zeta limit (Section 4, Eq. (53), line 563)

- **Compiled claim**: In Section 4, Eq. (53) (line 563) writes
  $$\frac{1}{\zeta(k)} = \lim_{x \to \infty} \left(1 - \frac{1}{k}\right) x^{1 - 1/k} \sum_{n \le x} \frac{\mu^{(k)}(n)}{n^{1/k}}.$$
- **Discrepancy**: Comparing with the preceding asymptotic Eq. (52) (line 558),
  $\sum_{n \le x} \mu^{(k)}(n)/n^{1/k} \sim \frac{k}{(k-1)\zeta(k)} x^{1 - 1/k}$, the normalizing
  factor requires the negative exponent $x^{-(1 - 1/k)}$ rather than $x^{1 - 1/k}$. With the
  literal positive exponent $x^{1 - 1/k}$, the expression diverges to $+\infty$ as $x \to \infty$
  for every $k \ge 2$.
- **Formal counterexamples**:
  - `Papers.arxiv_2603_22775.tendsto_eq53_literal_atTop`
  - `Papers.arxiv_2603_22775.not_tendsto_eq53_literal`
- **Repair**: Replacing $x^{1 - 1/k}$ by $x^{-(1 - 1/k)}$ yields the unconditional limit
  $$\lim_{x \to \infty} \left(1 - \frac{1}{k}\right) x^{-(1 - 1/k)} \sum_{n \le x} \frac{\mu^{(k)}(n)}{n^{1/k}} = \frac{1}{\zeta(k)}$$
  for every $k \ge 2$, formalized in `Papers.arxiv_2603_22775.tendsto_eq53_repaired`.
