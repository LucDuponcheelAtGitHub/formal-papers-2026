# Symmetric products of Laguerre zeros (`arXiv:2609.08480`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Castillo, *Symmetric products of Laguerre zeros* (`arXiv:2609.08480v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Symmetric products of Laguerre zeros*
- **Author(s)**: K. Castillo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.08480 (`arXiv:2609.08480v1`); arXiv math.CA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For $\alpha > -1$ and $m \ge 1$, let $0 < x_{1,m}^{(\alpha)} < \cdots < x_{m,m}^{(\alpha)}$ denote the positive zeros of the generalized Laguerre polynomial $L_m^{(\alpha)}$ (with monic normalization $p_m(x) = (-1)^m m!\, L_m^{(\alpha)}(x)$). For $N \ge 2$, let $0 < \lambda_{1,N} < \cdots < \lambda_{\lfloor N/2 \rfloor, N}$ denote the positive zeros of the physicists' Hermite polynomial $H_N$, and put $\varpi_N = \lambda_{1,N} \lambda_{\lfloor N/2 \rfloor, N}$.

This formalization establishes all main results of the paper:

1. **Theorem 1.1 (Equation (3))**: For every $\alpha > -1$, every integer $m \ge 2$, and every $1 \le j \le \lfloor m/2 \rfloor$,
   $$x_{j,m-1}^{(\alpha)} x_{m-j,m-1}^{(\alpha)} < x_{j,m}^{(\alpha)} x_{m+1-j,m}^{(\alpha)},$$
   and hence for each fixed $j \ge 1$, the sequence $m \mapsto x_{j,m}^{(\alpha)} x_{m+1-j,m}^{(\alpha)}$ is strictly increasing for $m \ge 2j - 1$.
2. **Gazeau–Josse-Michaux–Monceau Conjecture (Equation (1))**: Taking $j = 1$ yields strict increase of $y_m(\alpha) = x_{1,m}^{(\alpha)} x_{m,m}^{(\alpha)}$ for $m \ge 2$. Combined with the Hermite–Laguerre identities (Equation (2)), $\varpi_{2m}^2 = y_m(-1/2)$ and $\varpi_{2m+1}^2 = y_m(1/2)$, this proves $\varpi_N < \varpi_{N+2}$ for every integer $N \ge 4$ in both parities.
3. **Theorem 1.2 (Equation (4))**: For $\alpha > -1$, $n \ge 5$, and $0 \le t \le 1$, let $g_{n,\alpha}(t)$ be the product of the smallest and largest zeros of the deformed Laguerre polynomial
   $$\widehat L_{n+1}^{(\alpha)}(x,t) = \bigl(x - (2n + \alpha + 1)\bigr) p_n(x) - n(n + \alpha) t^2 p_{n-1}(x),$$
   which is the characteristic polynomial of the deformed Jacobi matrix $\mathcal J_{n+1}(t)$. There exists a unique turning point $t_* \in (0, 1)$ such that $g_{n,\alpha}$ is strictly increasing on $[0, t_*]$ and strictly decreasing on $[t_*, 1]$, and $g_{n,\alpha}(t) > g_{n,\alpha}(0)$ for every $0 < t \le 1$.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2609_08480.lean`](Papers/arxiv_2609_08480/) | Umbrella | Publicly re-exports all formalization modules |
| [`PolynomialSetup.lean`](Papers/arxiv_2609_08480/PolynomialSetup.lean) | Sections 1–2 | Monic Laguerre polynomials, recurrences, differential equation, strict zero interlacing (Equation (8)), and Hermite–Laguerre bridge (Equation (2)) |
| [`TridiagonalSpectrum.lean`](Papers/arxiv_2609_08480/TridiagonalSpectrum.lean) | Section 2 | Characteristic polynomial recurrence for real symmetric tridiagonal matrices, checkerboard conjugation, Loewner eigenvalue monotonicity (Equation (6)), irreducibility, primitivity, and root simplicity |
| [`LaguerreJacobi.lean`](Papers/arxiv_2609_08480/LaguerreJacobi.lean) | Section 2 | Laguerre Jacobi matrix $\mathcal J_k$ (Equation (5)), explicit Cholesky positive definiteness, eigenvalue identification, and symmetric Laguerre zero pair-sum bound (Equation (7)) |
| [`SymmetricProducts.lean`](Papers/arxiv_2609_08480/SymmetricProducts.lean) | Sections 1–2 | Shifted logarithmic derivative $g(x)$, Riccati ODE (Equation (10)), angular phase boundary values and ODEs (Equations (11)–(12)), integrating-factor contradiction proving Theorem 1.1 (Equation (3)), and the Gazeau–Josse-Michaux–Monceau conjecture (Equation (1)) |
| [`DeformedJacobi.lean`](Papers/arxiv_2609_08480/DeformedJacobi.lean) | Sections 1–2 | Deformed Laguerre polynomials (Equation (13)), deformed Jacobi matrix $\mathcal J_{n+1}(t)$ (Equation (14)), positive definiteness, extreme-zero branches $u(s), v(s)$, localization $u(s) < 2n + \alpha + 1 < v(s)$, and continuity on $[0, 1]$ |
| [`DeformationUnimodality.lean`](Papers/arxiv_2609_08480/DeformationUnimodality.lean) | Sections 1–2 | Zero-velocity ODEs (Equation (15)), product-velocity identity (Equation (16)), Perron–Frobenius asymmetry $V(s) < U(s)$, unique downcrossing of $\Phi$ (Equation (17)), unimodality of $g_{n,\alpha}$, and Theorem 1.2 (Equation (4)) |

## Main Declarations

All declarations live in `namespace Papers.arxiv_2609_08480`:

- `genLaguerreZero_symmetric_product_lt`: Theorem 1.1 (Equation (3)).
- `strictMonoOn_genLaguerreZero_symmetric_product`: strict monotonicity of $m \mapsto x_{j,m}^{(\alpha)} x_{m+1-j,m}^{(\alpha)}$ for $m \ge 2j - 1$ (Theorem 1.1).
- `laguerreExtremeZeroProduct_lt_succ`: strict increase $y_{m-1}(\alpha) < y_m(\alpha)$ for $m \ge 2$.
- `hermiteExtremeZeroProduct_lt_add_two`: Gazeau–Josse-Michaux–Monceau conjecture $\varpi_N < \varpi_{N+2}$ for $N \ge 4$ (Equation (1)).
- `existsUnique_deformedLaguerreExtremeProd_turning_point`: Theorem 1.2 unimodality of $g_{n,\alpha}$ on $[0, t_*]$ and $[t_*, 1]$.
- `deformedLaguerreExtremeProd_zero_lt`: Theorem 1.2 endpoint inequality $g_{n,\alpha}(0) < g_{n,\alpha}(t)$ for $0 < t \le 1$ (Equation (4)).
