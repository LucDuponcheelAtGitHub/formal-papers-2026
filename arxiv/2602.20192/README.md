# Asymptotic Zero Distribution of the Polynomials $\widetilde{\Xi}_n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luc Ramsès Talla Waffo, *Asymptotic zero distribution of the polynomials $\widetilde{\Xi}_n$* (`arXiv:2602.20192v1`).

## Formalization Notes

During the Lean 4 formalization of Luc Ramsès Talla Waffo, *Asymptotic zero distribution of the polynomials $\widetilde{\Xi}_n$* (`arXiv:2602.20192v1`, `article3.tex`), two local complex-analytic slips were identified and repaired. Both are accompanied by compiling counterexamples in `Papers/arxiv-2602.20192/Errata.lean`.

### 1. Square-root branch and Möbius bound on $\mathbb{C} \setminus [0, 1]$ (Lemma 2.1, `article3.tex:410-414`)

- **Compiled source statement (Lemma 2.1, `arXiv:2602.20192v1`)**:
  > Fix an analytic branch of $\sqrt{z}$ on $\mathbb{C} \setminus [0, 1]$ and set $u(z) := \frac{\sqrt{z}-1}{\sqrt{z}+1}$. Then $|u(z)| < 1$ for $z \in \mathbb{C} \setminus [0, 1]$.

- **Note**:
  1. No single-valued continuous (hence analytic) branch of $\sqrt{z}$ exists on the annular domain $\mathbb{C} \setminus [0, 1]$, because encircling the segment $[0, 1]$ (for instance along the circle $|z| = 2$) negates $\sqrt{z}$.
  2. For any local or slit-plane branch of $\sqrt{z}$, the inequality $|u(z)| < 1$ holds if and only if $\operatorname{Re}(\sqrt{z}) > 0$. On the negative real ray $(-\infty, 0) \subset \mathbb{C} \setminus [0, 1]$, every square root $w$ of $z = -t$ ($t > 0$) is purely imaginary ($\operatorname{Re} w = 0$), which gives $|u(z)| = \left|\frac{w - 1}{w + 1}\right| = 1$ rather than $|u(z)| < 1$; consequently, the series ratio asymptotic on the open unit disk cannot be evaluated directly at $u(z)$ for $z < 0$.

- **Lean counterexamples (`Papers/arxiv-2602.20192/Errata.lean`)**:
  - `Papers.arxiv_2602_20192.forall_neg_real_norm_mobius_eq_one` and `Papers.arxiv_2602_20192.forall_sq_eq_neg_one_norm_mobius_eq_one`: at $z = -1 \in \mathbb{C} \setminus [0, 1]$ (and for every $z = -t$ with $t > 0$), any $w \in \mathbb{C}$ satisfying $w^2 = z$ has $\|(w - 1)/(w + 1)\| = 1$.
  - `Papers.arxiv_2602_20192.not_exists_continuous_sqrt_on_slitDomain`: proves via monodromy along $\gamma(t) = 2 e^{2\pi i t}$ ($t \in [0, 1]$) that no continuous function $f : \mathbb{C} \setminus [0, 1] \to \mathbb{C}$ satisfies $f(z)^2 = z$ everywhere on $\mathbb{C} \setminus [0, 1]$.

- **Amended formalization (`Papers/arxiv-2602.20192/MainTheorems.lean`)**:
  - On the cut plane $\mathbb{C} \setminus (-\infty, 1]$, the principal square root `Complex.sqrt z` is analytic with $\operatorname{Re}(\sqrt{z}) > 0$, so `norm_mobiusSqrt_lt_one` establishes $\|( \sqrt{z} - 1 ) / ( \sqrt{z} + 1 )\| < 1$.
  - In particular, on $(1, \infty)$ we have $u(x) \in (0, 1)$ and $s_n(x) \to s(x)$ directly (`tendsto_stieltjesEmpirical_on_Ioi_one`). Since $(s_n)_{n \ge 2}$ is a locally uniformly bounded sequence of holomorphic functions on the connected open domain $\mathbb{C} \setminus [0, 1]$, Vitali's convergence theorem (`tendstoLocallyUniformlyOn_stieltjesEmpirical`) yields a holomorphic limit `limitStieltjes` on all of $\mathbb{C} \setminus [0, 1]$ to which $s_n$ converges locally uniformly, agreeing with the explicit formula `limitStieltjesExplicit` throughout $\mathbb{C} \setminus (-\infty, 1]$ (`eqOn_limitStieltjes_limitStieltjesExplicit`).

### 2. Leading coefficient typo in the restated Stieltjes limit (Proof of Theorem 2.2, Eq. (8), `article3.tex:547-556`)

- **Compiled source statement (Eq. (8) in the proof of Theorem 2.2, `arXiv:2602.20192v1`)**:
  Inside the proof of Theorem 2.2, the limit $s(z)$ from Lemma 2.1 (`article3.tex:421-427`) is restated in Eq. (8) with an extraneous factor of $1/2$ in the first term:
  $$s(z) = \frac{1}{2\sqrt{z}(1+\sqrt{z})} + \frac{1}{\sqrt{z}(1-\sqrt{z})}\left(u(z) + \frac{1 - u(z)}{\log u(z)}\right).$$

- **Note**:
  In Lemma 2.1 (`article3.tex:423, 494`), the first term is $\frac{1}{\sqrt{z}(1 + \sqrt{z})}$ (resulting from $\lim_{n \to \infty} \frac{2n - 1}{n - 1} \cdot \frac{1}{2\sqrt{z}(1 + \sqrt{z})} = \frac{1}{\sqrt{z}(1 + \sqrt{z})}$). Because $\frac{1}{2\sqrt{x}(1 + \sqrt{x})}$ is real for $x \in (0, 1)$, the boundary imaginary part $-\frac{1}{\pi} \lim_{\varepsilon \to 0^+} \operatorname{Im} s(x + i\varepsilon)$ is unaffected, so the limiting density $\rho(x)$ in Theorem 2.2 remains valid; however, the restated formula in Eq. (8) does not match $s(z)$ and fails the large-$z$ asymptotic $s(z) = z^{-1} + O(z^{-2})$ (having $z s(z) \to 1/2$ instead of $1$).

- **Lean counterexample (`Papers/arxiv-2602.20192/Errata.lean`)**:
  - `Papers.arxiv_2602_20192.limitStieltjesTypo_ne_limitStieltjesExplicit_at_four` (and `limitStieltjesExplicit_sub_limitStieltjesTypo_at_four`): proves that at $z = 4 \in \mathbb{C} \setminus [0, 1]$, the true limit `limitStieltjesExplicit 4` and the restated expression `limitStieltjesTypo 4` differ by $\frac{1}{12} \ne 0$.

## Source & Attribution

- **Title**: *Asymptotic zero distribution of the polynomials $\widetilde{\Xi}_n$*
- **Author(s)**: Luc Ramsès Talla Waffo
- **Copyright**: Copyright © 2026 Luc Ramsès Talla Waffo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.20192 (`arXiv:2602.20192v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results are proved completely and unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

In particular, the formalization establishes from first principles:
1. **Type B Eulerian polynomials & real-rootedness**: recursive construction of Type B Eulerian numbers $\langle {m \atop k} \rangle^B$ and polynomials $B_m(X)$, their differential recurrence, formal generating series $(1 - X)^{m+1} \sum_{k \ge 0} (2k + 1)^m X^k = B_m(X)$, palindromic symmetry, and the existence of $m$ simple strictly negative real roots via Rolle's theorem (`PaperLib.Combinatorics.SignedPermutation.EulerianPolynomial`).
2. **Polynomial structure and zeros of $\widetilde{\Xi}_n$**: explicit polynomial realization of $\Xi_n(x)$ and $\widetilde{\Xi}_n(x) = \Xi_n(\sqrt{x})$, proof that $\deg \widetilde{\Xi}_n = n - 1$ with leading coefficient $(-1)^{n+1}/2^{2n}$, existence of $n - 1$ simple ordered zeros $0 < x_{n,1} < \cdots < x_{n,n-1} < 1$, and identification of the normalized logarithmic derivative $s_n(z)$ with the Stieltjes transform of the empirical zero measure $\mu_n$.
3. **Preliminaries (Section 1)**: Cauchy contour-integral representation and residue extraction at $z_0 = -\frac{1}{2}\log x$ for $S_m(x) = \sum_{k \ge 0} (2k + 1)^m x^k$ (Lemma 1.1), the Type B Eulerian ratio asymptotic $\lim_{m \to \infty} \frac{1}{m}\frac{B_{m+1}(x)}{B_m(x)} = \frac{2(1 - x)}{-\log x}$ (Lemma 1.2), and the logarithmic derivative identity for $\widetilde{\Xi}_n$ (Lemma 1.3).
4. **Limiting Stieltjes transform, density, and distribution (Section 2)**: locally uniform convergence $s_n(z) \to s(z)$ on $\mathbb{C} \setminus [0, 1]$ via Vitali's convergence theorem (Lemma 2.1), weak convergence $\mu_n \to \mu$ in `ProbabilityMeasure ℝ` to the absolutely continuous law with log-Cauchy density $\rho(x)$ on $(0, 1)$ via Prokhorov compactness and Stieltjes inversion (Theorem 2.2), and pointwise convergence of the empirical cumulative distribution functions $F_n(x) \to F(x)$ everywhere on $\mathbb{R}$ (Theorem 2.3).
5. **Endpoint asymptotics and smallest-zero convergence (Section 3)**: asymptotic scaling $\rho(x) \sim \frac{2}{\pi^2 \sqrt{x}}$ and $F(x) \sim \frac{4}{\pi^2}\sqrt{x}$ as $x \to 0^+$, logarithmic tail decay $(1 - F(x)) \log\frac{1 + \sqrt{x}}{1 - \sqrt{x}} \to 2$ as $x \to 1^-$, and convergence of the smallest zero $x_{n,1} \to 0$ as $n \to \infty$.

Section 4 (*Numerical experiments*, `Figure_1.png`) is a purely illustrative plot of $F_n$ against $F$ for $n \in \{5, 10, 15, 50\}$ and contains no formal theorems.

## Module Overview

| Module | Paper Section | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv-2602.20192.OddPowerSeries` | Section 1 (Lemma 1.1) | `oddPowerSeries`, `oddPowerSeries_eq_circleIntegral`, `oddPowerSeries_asymptotic_remainder`, `tendsto_oddPowerSeries_ratio` |
| `Papers.arxiv-2602.20192.LimitLaw` | Sections 2–3 | `limitDensity`, `limitCdf`, `hasDerivAt_limitCdf`, `limitMeasure`, `limitProbabilityMeasure`, `tendsto_boundary_im_limitStieltjesExplicit`, `tendsto_limitDensity_mul_sqrt_nhdsGT_zero`, `tendsto_limitCdf_div_sqrt_nhdsGT_zero`, `tendsto_one_sub_limitCdf_mul_log_nhdsLT_one` |
| `Papers.arxiv-2602.20192.XiPolynomials` | Introduction & Section 1 (Lemmas 1.2–1.3) | `xiPoly`, `xiTildePoly`, `natDegree_xiTildePoly`, `zeroXiTilde`, `xiTildePoly_eq_prod`, `empiricalZeroMeasure`, `empiricalCdf`, `stieltjesEmpirical`, `stieltjesEmpirical_eq_integral`, `tendsto_eulerianPolyB_ratio`, `logDeriv_xiTilde`, `logDeriv_xiTilde_complex` |
| `Papers.arxiv-2602.20192.MainTheorems` | Sections 2–3 (Lemma 2.1, Theorems 2.2–2.3) | `norm_mobiusSqrt_lt_one`, `limitStieltjes`, `tendstoLocallyUniformlyOn_stieltjesEmpirical`, `eqOn_limitStieltjes_limitStieltjesExplicit`, `tendsto_empiricalZeroMeasure`, `tendsto_empiricalCdf`, `tendsto_smallest_zero` |
| `Papers.arxiv-2602.20192.Errata` | Section 2 notes | `forall_sq_eq_neg_one_norm_mobius_eq_one`, `not_exists_continuous_sqrt_on_slitDomain`, `limitStieltjesTypo_ne_limitStieltjesExplicit_at_four` |
