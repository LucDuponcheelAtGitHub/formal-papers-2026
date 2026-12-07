# Weighted Hardy Inequality in $l_2$ (`arXiv:2606.09057`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Gadjev's preprint *Weighted Hardy Inequality in $l_2$*
(`arXiv:2606.09057`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Weighted Hardy Inequality in $l_2$*
- **Author(s)**: Ivan Gadjev
- **Copyright**: Copyright © 2026 Ivan Gadjev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09057 (`arXiv:2606.09057v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For every integer $n \ge 1$ and weight parameter $0 \le \epsilon < 1$, let $d(n, \epsilon)$ denote
the smallest constant $C \in \mathbb{R}$ such that
$$
\sum_{k=1}^n \left(\frac{1}{k}\sum_{j=1}^k a_j\right)^2 k^\epsilon
\le C \sum_{k=1}^n a_k^2 k^\epsilon
$$
for every sequence $(a_1, \dots, a_n) \in \mathbb{R}^n$, and let $d_n = d(n, 0)$.

This formalization covers all definitions, intermediate estimates, theorems, remarks, and
corollaries proved in `Weighted-Hardy-l2-01.11.24.tex` (`arXiv:2606.09057`), unconditionally under
standard Lean axioms:

1. **Existence and uniqueness of the extremal frequency**: For all $n \ge 1$ and $0 \le \epsilon < 1$,
   the equation $\tan(\alpha \ln(n + 1)) + \frac{2\alpha}{1 - \epsilon} = 0$ admits a unique
   solution $\alpha \in \left(\frac{\pi}{2\ln(n+1)}, \frac{\pi}{\ln(n+1)}\right)$.
2. **Main theorem (sharp two-sided estimates and almost-extremal sequence)**: For all $n \ge 1$ and
   $0 \le \epsilon < 1$,
   $$
   \frac{4}{(1 - \epsilon)^2 + 4\alpha^2}
   \le d(n, \epsilon)
   \le \frac{4}{(1 - \epsilon)^2} -
       \frac{4\sqrt{2}}{(1 - \epsilon)^2(8 + (1 - \epsilon)^2)} \frac{1}{\ln^2(n + 1)},
   $$
   and the sequence $a_k = \int_k^{k+1} h_\epsilon(x)\,dx$ with
   $h_\epsilon(x) = x^{-(1+\epsilon)/2}\left(\frac{2\alpha}{1-\epsilon}\cos(\alpha \ln x) +
   \sin(\alpha \ln x)\right)$ satisfies the matching lower bound
   $\sum_{k=1}^n (\frac{1}{k}\sum_{j=1}^k a_j)^2 k^\epsilon \ge
   \frac{4}{(1-\epsilon)^2 + 4\alpha^2} \sum_{k=1}^n a_k^2 k^\epsilon$.
3. **Unweighted specialization and Remark 2**: The $\epsilon = 0$ specialization yielding
   $d_n > 4 - \frac{16\pi^2}{\ln^2(n+1)}$, and the baseline Cauchy–Schwarz multiplier bound
   $d(n, \epsilon) \le \left(\frac{2}{1 - \epsilon}\right)^2$. (Historical background results
   quoted in Section 1 from prior works—specifically continuous dual Hahn polynomial bounds and
   asymptotic series in terms of Euler's constant $\gamma$ and Chebyshev polynomials $U_{k-2}$—are
   not invoked in the proofs of the paper's results.)
4. **Asymptotic rate and sequence decay**: Existence of $c_1, c_2 > 0$ depending only on $\epsilon$
   such that $\frac{4}{(1-\epsilon)^2} - \frac{c_1}{\ln^2 n} \le d(n, \epsilon) \le
   \frac{4}{(1-\epsilon)^2} - \frac{c_2}{\ln^2 n}$ for all $n \ge 2$, convergence
   $d(n, \epsilon) \to \frac{4}{(1-\epsilon)^2}$ as $n \to \infty$, and pointwise decay
   $a_k(n, \epsilon) \to 0$ as $n \to \infty$ for each fixed $k \ge 1$.

## Module Map

- `Papers/arxiv_2606_09057.lean`: top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2606_09057/Defs.lean`: weighted Hardy quadratic forms, `weightedHardyConst`
  $d(n, \epsilon)$, `finiteHardyConst` $d_n$, `extremalFreq` $\alpha(n, \epsilon)$,
  `extremalKernel` $h_\epsilon(x)$, `extremalSeq` $a_k$, and well-definedness of the infimum.
- `Papers/arxiv_2606_09057/ExtremalFreq.lean`: existence, uniqueness, positivity, and pointwise
  upper bounds for $\alpha(n, \epsilon)$ and $h_\epsilon(x)$.
- `Papers/arxiv_2606_09057/LowerBound.lean`: partial-sum evaluation, summation-by-parts lower
  bound via $a_k$, and decay $a_k(n, \epsilon) \to 0$ as $n \to \infty$.
- `Papers/arxiv_2606_09057/UpperBoundIntegrals.lean`: Cauchy–Schwarz multiplier reduction,
  Remark 2 bound, and sum-integral estimates.
- `Papers/arxiv_2606_09057/UpperBound.lean`: explicit multiplier construction and sharp upper bound
  on $d(n, \epsilon)$ for all $n \ge 1$.
- `Papers/arxiv_2606_09057/MainResults.lean`: unified main theorems and asymptotic corollaries.
- `## Formalization Notes`: statement scope and intentional omissions from Section 1.

## Formalization Notes

All results proved in the paper (Theorem 1.1, Theorem 1.4, Remark 1, Remark 2, and Corollary 1.5)
are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two Section 1 background literature results quoted from prior works without proof in the paper are
intentionally omitted from the Lean formalization:

- **Theorem 1.2**: Combines the paper's lower bound $d_n \ge 4 - \frac{16\pi^2}{\ln^2(n+1)}$
  (inequality (1.7)) with the external upper bound $d_n \le 4 - \frac{32}{(\ln n + 4)^2}$ for
  $n \ge 3$ quoted from `[DIGR, Theorem 1.1]` (established via continuous dual Hahn polynomials and
  not proved in this paper). The lower bound (1.7) itself is formalized in Lean via
  `Papers.arxiv_2606_09057.unweighted_almost_extremal_and_lower_bound`.
- **Theorem 1.3**: Quoted from `[DGM]`, stating the sharp asymptotic
  $d_n \sim 4 - \frac{16\pi^2}{4\pi^2 + (\gamma + 6\log 2 + \log n)^2}$ in terms of Euler's
  constant $\gamma$ and the full asymptotic expansion in negative powers of $\log n$ with
  Chebyshev polynomials of the second kind $U_{k-2}$. It is neither proved in this paper nor used
  in Section 2.
