# Extreme Values of Derivatives of Dirichlet $L$-Functions (`arXiv:2607.04084`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Xinghua Cui, Zhifeng Peng, Yutong Song, and Shengbo Zhao, *Extreme values of derivatives of Dirichlet $L$-functions*, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Formalization Notes

The notes below record statements in `main.tex` (`arXiv:2607.04084v1`, 2026-07-07) where a formula as printed requires a sign or range correction, together with the compiling Lean 4 counterexamples (on genuine mathematical carriers satisfying all standing and local assumptions) and amended theorems in `Papers/arxiv_2607_04084/ExtremeValues.lean`.

### 1. Sign of the Tail Integral in Partial Summation (`main.tex`, line 257, Eq. (2.3))

- **Source statement**: In the proof of Lemma 2.1 (`main.tex`, lines 245–258), for $A_\chi(t) = \sum_{n \le t} \chi(n)$ and $f(t) = (\log t)^\ell t^{-\sigma}$, Eq. (2.3) writes:
  $$
  \sum_{n > q} \frac{(\log n)^\ell \chi(n)}{n^\sigma} = -A_\chi(q) f(q) + \int_q^\infty A_\chi(t) f'(t)\,\mathrm{d}t.
  $$
- **Note**: Integrating by parts on $(q, N]$ gives
  $$
  \sum_{q < n \le N} \chi(n) f(n) = A_\chi(N) f(N) - A_\chi(q) f(q) - \int_q^N A_\chi(t) f'(t)\,\mathrm{d}t,
  $$
  so passing to $N \to \infty$ produces $-\int_q^\infty A_\chi(t) f'(t)\,\mathrm{d}t$ rather than $+\int_q^\infty A_\chi(t) f'(t)\,\mathrm{d}t$. Since $A_\chi(q) = \sum_{n=1}^q \chi(n) = 0$ for every non-principal character $\chi \pmod q$, the two signs disagree whenever the tail integral $\int_q^\infty A_\chi(t) f'(t)\,\mathrm{d}t$ is nonzero. (The subsequent magnitude bound in Lemma 2.1 is unaffected because the paper immediately bounds $\lvert \int_q^\infty A_\chi(t) f'(t)\,\mathrm{d}t \rvert$ in absolute value.)
- **Compiling Lean counterexample**: `Papers.arxiv_2607_04084.exists_lem1_tail_sign_counterexample` (`Papers/arxiv_2607_04084/ExtremeValues.lean`) shows that for every threshold $Q \in \mathbb{N}$, taking $q = 3^{\max(2, Q)} \ge Q$ and lifting a non-principal character modulo $3$ yields $\ell = 1$ and $\sigma = 3/4$ satisfying every hypothesis of Lemma 2.1, while
  $$
  (-1)^1 L'(3/4, \chi) - P_1(\chi) \ne -A_\chi(q) f(q) + \int_q^\infty A_\chi(t) f'(t)\,\mathrm{d}t
  $$
  because the integral over $(q, \infty)$ is strictly negative whereas the left-hand tail sum has strictly positive real part.
- **Sharp amended statement**:
  - Finite identity: `Papers.arxiv_2607_04084.sum_Icc_logPow_mul_div_cpow_eq_sub_integral` (`ExtremeValues.lean`).
  - Integrability & limit identity: `Papers.arxiv_2607_04084.integrableOn_partialSumChar_mul_deriv_derivWeight` and `Papers.arxiv_2607_04084.tail_LFunction_eq_neg_sub_integral_Ioi` (`ExtremeValues.lean`), establishing
    $$
    (-1)^\ell L^{(\ell)}(\sigma, \chi) - P_\ell(\chi) = -A_\chi(q) f(q) - \int_q^\infty A_\chi(t) f'(t)\,\mathrm{d}t.
    $$

### 2. Range of $k$ in Congruence Cancellation (`main.tex`, lines 359–364)

- **Source statement**: After retaining $k \mid n$ in Eq. (3.4) (summing over $1 \le k \le q$), line 363 asserts for prime $q$:
  $$
  \varphi(q) \sum_{\substack{m, n \ge 1 \\ mk \equiv nk \pmod q}} r(m) r(n)
  = \varphi(q) \sum_{\substack{m, n \ge 1 \\ m \equiv n \pmod q}} r(m) r(n).
  $$
- **Note**: Invertibility of $k \pmod q$ holds for $1 \le k < q$, not at $k = q$. When $k = q$, the congruence $mq \equiv nq \pmod q$ holds unconditionally for all $m, n \ge 1$, whereas $m \equiv n \pmod q$ excludes non-congruent pairs such as $(m, n) = (1, 2)$, which contribute $r(1) r(2) = 1/2 > 0$ once $Y \ge 2$ (as holds for all sufficiently large $q$). Thus the unmultiplied equality fails at $k = q$ for every sufficiently large prime $q$. (Eq. (3.5) itself remains valid because $q > Y$ is prime, so $r(q) = 0$ annihilates the $k = q$ term in both Eq. (3.4) and $Q_\ell(q)$.)
- **Compiling Lean counterexample**: `Papers.arxiv_2607_04084.exists_congruence_cancellation_counterexample_at_modulus` and `Papers.arxiv_2607_04084.exists_congruence_cancellation_counterexample_admissible` (`Papers/arxiv_2607_04084/ExtremeValues.lean`) produce admissible parameters $\sigma \in (1/2, 1)$, $0 < \eta < (2\log 4)^{-1}\sigma$, and cofinally many primes $q$ with $2 \le Y < q$ ($Y = \eta \log q \log\log q$) at which the unmultiplied equality fails at $k = q$.
- **Sharp amended statement**:
  - Restricted range $1 \le k < q$: `Papers.arxiv_2607_04084.totient_mul_tsum_congr_mul_eq` (`ExtremeValues.lean`).
  - Weighted form for all $1 \le k \le q$ when $q > Y$ is prime: `Papers.arxiv_2607_04084.totient_mul_resonatorCoeff_mul_tsum_congr_mul_eq` (`ExtremeValues.lean`).

## Source & Attribution

- **Title**: *Extreme values of derivatives of Dirichlet $L$-functions*
- **Authors**: Xinghua Cui, Zhifeng Peng, Yutong Song, and Shengbo Zhao
- **Copyright**: Copyright © 2026 the authors (Xinghua Cui, Zhifeng Peng, Yutong Song, and Shengbo Zhao), retained under the Creative Commons Attribution 4.0 International license.
- **Source**: [arXiv:2607.04084](https://arxiv.org/abs/2607.04084) (`arXiv:2607.04084v1`, 2026-07-07; staged source in `main.tex`, `arXiv math.NT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The source preprint and adapted formalization are provided as-is without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications & Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_04084.lean`, `Papers/arxiv_2607_04084/*.lean`, together with the reusable non-principal Pólya–Vinogradov and ordered Dirichlet-series infrastructure in `PaperLib/NumberTheory/LSeries/DirichletOrdered.lean`) and documentation (`Papers/arxiv_2607_04084/README.md`) are an AI-generated formalization adapted and translated from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

For every integer $\ell \ge 0$ and real $\sigma \in (1/2, 1)$, the main theorem proves that there exists a constant $c_{\sigma,\ell} > 0$ such that for every sufficiently large prime $q$, some non-principal Dirichlet character $\chi \ne 1 \pmod q$ satisfies
$$
\bigl\lvert L^{(\ell)}(\sigma, \chi) \bigr\rvert \ge \exp\!\left(c_{\sigma,\ell}\,\frac{(\log q)^{1-\sigma}}{(\log\log q)^{\sigma}}\right).
$$
In the $\ell = 0$ case, this directly yields the Aistleitner–Mahatab–Munsch–Peyrot lower bound for $\lvert L(\sigma, \chi) \rvert$ on $1/2 < \sigma < 1$.

The formalization develops every analytical and arithmetic step unconditionally:

1. **Non-principal Pólya–Vinogradov inequality & ordered Dirichlet series** (`PaperLib/NumberTheory/LSeries/DirichletOrdered.lean`): removes the primitivity requirement from the character sum inequality via Möbius inclusion–exclusion over primes dividing $q$ and not dividing $\mathrm{cond}(\chi)$, proves $\sigma_c(\chi) \le 0$ for $\chi \ne 1$, and identifies $L^{(\ell)}(s, \chi)$ on $\mathrm{Re}(s) > 0$ with the ordered limit of $(-1)^\ell \sum_{n=1}^N (\log n)^\ell \chi(n)\,n^{-s}$.
2. **Truncated polynomials & long resonator** (`Preliminaries.lean`): proves Lemma 2.1 (`norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le`, generalized uniformly to all $\ell \in \mathbb{N}$), the principal polynomial estimate (`norm_truncDerivPoly_one_le`), the cutoff $Y = \eta \log q \log\log q$, completely multiplicative weights $r(n)$, Euler products for $R(\chi)$ and $F(\tau)$, and $|R(\chi_0)|^2 = 4^{\pi(Y)}$.
3. **Moment method & character orthogonality** (`ResonatorMoments.lean`): defines $S_1$, $S_2$, $S_1^*$, $S_2^*$, and $Q_\ell(q)$, proves the orthogonality identities for $S_1$ and $S_2$, derives the exact bound $S_1 \ge \varphi(q) = q - 1 > 0$, bounds the principal-character contribution via the rational Prime Number Theorem, proves $\mathrm{Re}(S_2) / S_1 \ge Q_\ell(q)$, and deduces a non-principal character $\chi \ne 1 \pmod q$ with $\|P_\ell(\chi)\| \ge \mathrm{Re}(S_2) / S_1 - 1$.
4. **Tail bounds & exponential lower bound for $F(\sigma)$** (`ResonatorAsymptotics.lean`): bounds the $k > q$ tail of $\sum_{k \ge 1} (\log k)^\ell r(k) k^{-\sigma}$ via $q^{-\sigma/2} F(\sigma/4) \to 0$, retains even indices $k = 2m$ to lower-bound the full sum by $F(\sigma)$, and proves $F(\sigma) \ge \exp(c_1 (\log q)^{1-\sigma}/(\log\log q)^\sigma)$ for an explicit positive constant $c_1 > 0$ using the pointwise prime bound $p^{-\sigma} \ge Y^{-\sigma}$ and the rational Prime Number Theorem.
5. **Theorem 1.1 & formalization notes analysis** (`ExtremeValues.lean`): combines all estimates with $\eta = \sigma / (4 \log 4)$ to prove Theorem 1.1 (`exists_nonprincipal_norm_iteratedDeriv_LFunction_ge`), its explicit-threshold and $\ell = 0$ forms, a concrete prime-$q$ witness at $\ell = 1, \sigma = 3/4$, and compiling counterexamples together with sharp amended identities for two proof-step discrepancies documented in `## Formalization Notes`.

## Module Layout

| File | Role | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib/NumberTheory/LSeries/DirichletOrdered.lean` | Reusable non-principal Pólya–Vinogradov & ordered $L^{(\ell)}(s,\chi)$ series | `norm_sum_Ioc_le_polyaVinogradov`, `iteratedDeriv_LFunction_eq_orderedSum` |
| `Papers/arxiv_2607_04084/Preliminaries.lean` | Truncation Lemma 2.1, cutoff $Y$, weights $r(n)$, Euler products for $R(\chi)$ & $F(\tau)$ | `truncDerivPoly`, `norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le`, `resonator`, `resonatorZeta` |
| `Papers/arxiv_2607_04084/ResonatorMoments.lean` | Orthogonality for $S_1, S_2$, principal negligibility, maximum non-principal bound, $S_2/S_1 \ge Q_\ell(q)$ | `resonatorS1_eq`, `resonatorS2_eq`, `exists_nonprincipal_norm_truncDerivPoly_ge`, `resonatorQ_le_resonatorS2_re_div_resonatorS1` |
| `Papers/arxiv_2607_04084/ResonatorAsymptotics.lean` | Tail bound for $Q_\ell(q)$, even-index reduction, exponential bound on $F(\sigma)$ | `tendsto_resonatorFullSum_sub_trunc_zero`, `mul_resonatorZeta_le_resonatorFullSum`, `eventually_resonatorZeta_ge_exp` |
| `Papers/arxiv_2607_04084/ExtremeValues.lean` | Theorem 1.1, $\ell=0$ specialization, concrete witness, formalization notes disproofs & repairs | `exists_nonprincipal_norm_iteratedDeriv_LFunction_ge`, `exists_nonprincipal_norm_LFunction_ge`, `tail_LFunction_eq_neg_sub_integral_Ioi`, `exists_lem1_tail_sign_counterexample` |
| `Papers/arxiv_2607_04084.lean` | Umbrella export module | Re-exports all four paper modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2607_04084'
```
