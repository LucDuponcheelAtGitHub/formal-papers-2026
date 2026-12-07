# An Example of an Automatic Sequence with Non-Regular Abelian Complexity (`arXiv:2610.03837v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`, `module` system) formalization of the paper:

> **Jean-Paul Allouche, Narad Rampersad, Michel Rigo, Jeffrey Shallit, and Manon Stipulanti**,
> *An example of an automatic sequence with non-regular abelian complexity*,
> `arXiv:2610.03837v1` (`https://arxiv.org/abs/2610.03837`, submitted 2 October 2026, updated 6 October 2026).

---

## Source & Attribution

- **Title**: *An example of an automatic sequence with non-regular abelian complexity*
- **Authors**: Jean-Paul Allouche, Narad Rampersad, Michel Rigo, Jeffrey Shallit, Manon Stipulanti
- **Source**: `https://arxiv.org/abs/2610.03837` (formalized version: `arXiv:2610.03837v1`; source files in `main.tex` and `abeliancos3ntheta.pdf`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under **CC0 1.0 Universal** (no copyright notice is claimed in the source LaTeX preprint).
- **Source Paper License**: **CC0 1.0 Universal (CC0 1.0) Public Domain Dedication**
  - Summary deed: `https://creativecommons.org/publicdomain/zero/1.0/`
  - Full legal code: `https://creativecommons.org/publicdomain/zero/1.0/legalcode`
- **Disclaimer of Warranties**: The source work and this formalization are provided *as-is*, without warranties of any kind, express or implied (see Section 4(b) of the CC0 1.0 legal code at `https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2610_03837.lean`, `Papers/arxiv_2610_03837/*.lean`, and the accompanying reusable libraries on abelian complexity and $k$-regular sequences) together with `README.md` are an AI-generated formalization adapted from `arXiv:2610.03837v1`, translating and formally proving the mathematical definitions, lemmas, propositions, and main theorem in Lean 4.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors is implied.

---

## Scope & Mathematical Overview

- **Scope**: Complete formalization of all definitions, lemmas, propositions, and the main theorem in `main.tex` (`arXiv:2610.03837v1`), Sections 1–4 (`lem:computing-abcompl`, `lem:s-fixed-pt`, `eq:matrix-sigma`, `lem:pair-of-letters`, `lem:b-2auto`, `thm:main`, `eqn:def-g`, `eq:counts`, `pro:formula-for-complexity`, `lem:extrema`, `lem:sum-and-weightedsum`, `lem:cosines`, `lem:not-a-rational`, `lem:inequality-cosines`, and `pro:eventually-periodic`), together with the initial values from Table 1 (`tab:first-values-of-sequences`, including the first divergence between $d_3(n)$ and $s(n)$ at $n = 63$) and the accompanying plot `abeliancos3ntheta.pdf` (`fig:cos3nt`, verifying $|\cos(3n\theta)| > 1/2$ at $n = 1$ and $|\cos(3n\theta)| < 1/2$ at $n = 2$).

---

## Mathematical Summary & Section-to-Module Mapping

The paper constructs a binary sequence $\mathbf{b} = (b(n))_{n \ge 0}$ that is $2$-automatic yet whose abelian complexity function $n \mapsto \rho_{\mathbf{b}}^{\mathrm{ab}}(n)$ is not $2$-regular:

1. **Sequence Construction & $2$-Automaticity (`Papers/arxiv_2610_03837/Basic.lean`)**:
   - Let $d_3(n)$ count occurrences of the digit $3$ in the base-$4$ expansion of $n$, set $s(n) = d_3(n) \bmod 3 \in \mathbb{Z}/3\mathbb{Z}$ (which agrees with $d_3(n)$ for $n < 63$ and first differs at $n = 63 = 4^3 - 1$ where $d_3(63) = 3$ and $s(63) = 0$), and define the binary sequence $b(n) = 1$ if $s(n) = 0$ and $b(n) = 0$ otherwise.
   - $\mathbf{s}$ is the unique fixed point starting with $0$ of the $4$-uniform morphism $\sigma : a \mapsto aaa(a+1)$ over $\mathbb{Z}/3\mathbb{Z}$, whose incidence matrix is $\mathcal{M}_\sigma = \begin{pmatrix} 3 & 0 & 1 \\ 1 & 3 & 0 \\ 0 & 1 & 3 \end{pmatrix}$.
   - Every length-$2$ word over $\mathbb{Z}/3\mathbb{Z}$ appears as a factor of $\mathbf{s}$.
   - Since $\mathbf{s}$ is $4$-automatic and $\mathbf{b}$ is a letter-to-letter coding of $\mathbf{s}$, $\mathbf{b}$ is $4$-automatic and hence $2$-automatic ($4 = 2^2$).
   - The Parikh count vectors $N_m(a) = |\sigma^m(0)|_a$ satisfy $N_0 = (1, 0, 0)$, $N_{m+1}(a) = 3N_m(a) + N_m(a-1)$, $\sum_a N_m(a) = 4^m$, and range $g(m) = \max_a N_m(a) - \min_a N_m(a)$ (with initial values $1, 3, 8, 19, 55, 149$).

2. **Exact Complexity Formula Along Powers of $4$ (`Papers/arxiv_2610_03837/ComplexityFormula.lean`)**:
   - For any real letter weights $\mathrm{wt} : \mathbb{Z}/3\mathbb{Z} \to \mathbb{R}$, the maximum weight $H_m$ among length-$4^m$ factors of $\mathbf{s}$ satisfies $H_{m+1} = H_m + 3\max_a \mathrm{wt}(\sigma^m(a))$.
   - Applying this identity to the indicator weights $\pm \mathbf{1}_{a=0}$ together with the binary abelian complexity formula $\rho_{\mathbf{b}}^{\mathrm{ab}}(n) = M_n - L_n + 1$ yields $a(m+1) - a(m) = 3g(m)$, $a(m) = 2 + 3\sum_{j=0}^{m-1} g(j)$, and $a(m) \equiv 2 \pmod 3$ for $a(m) := \rho_{\mathbf{b}}^{\mathrm{ab}}(4^m)$.

3. **Spectral Formula, Irrationality, Equidistribution & Non-Regularity (`Papers/arxiv_2610_03837/NonRegularity.lean`)**:
   - With $\omega = e^{2\pi i/3}$ and $\lambda = 3 + \omega = \sqrt{7}e^{i\theta}$ where $\theta = \arctan(\sqrt{3}/5)$, $\sum_{a=0}^2 \omega^a N_m(a) = \lambda^m$ yields
     $$N_m(a) = \frac{4^m + 2 \cdot 7^{m/2} \cos\left(m\theta - \frac{2\pi}{3}a\right)}{3}.$$
   - Setting $m = 2, a = 0$ gives $\cos(2\theta) = 11/14 \in \mathbb{Q}$, so $\theta / \pi \notin \mathbb{Q}$ by Niven's theorem.
   - Modulo $2$, $(N_m)_{m \ge 1}$ cycles through $(1,1,0), (1,0,1), (0,1,1)$; for $n \ge 1$, $N_{3n}(0)$ is even while $N_{3n}(1), N_{3n}(2)$ are odd, so $g(3n)$ is even if and only if $N_{3n}(0)$ lies strictly between $N_{3n}(1)$ and $N_{3n}(2)$, which simplifies to $|\cos(3n\theta)| < 1/2$.
   - By Kronecker–Weyl equidistribution modulo $1$ for irrational multiples of $\theta / \pi$, $|\cos(3pn\theta)|$ enters both $(1/2, 1]$ and $[0, 1/2)$ infinitely often for every $p \ge 1$, so $(a(m) \bmod 2)_{m \ge 0}$ is not eventually periodic. By Allouche–Shallit's theorem that modular reductions of $2$-regular sequences are $2$-automatic (and hence eventually periodic along $4^m$), $\rho_{\mathbf{b}}^{\mathrm{ab}}$ is neither $(\mathbb{Q}, 2)$-regular nor $(\mathbb{Z}, 2)$-regular.

| Source label (`main.tex`) | Mathematical statement | Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
|  | Binary abelian complexity $\rho_{\mathbf{x}}^{\mathrm{ab}}(n) = M_n - L_n + 1$ | `InfiniteWord.oneSidedAbelianComplexity_finTwo_eq` | `PaperLib.Combinatorics.Words.AbelianComplexity` |
| Section 2 (`d_3`, `\mathbf{s}`, `\mathbf{b}`, `tab:first-values-of-sequences`) | Digit-$3$ count, ternary word $\mathbf{s}$, binary coding $\mathbf{b}$, first divergence at $63$ | `Papers.arxiv_2610_03837.digitThreeCount`, `seqS`, `seqB`, `val_seqS_eq_digitThreeCount_of_lt_63`, `seqS_63` | `Papers.arxiv_2610_03837.Basic` |
|  | $\mathbf{s}$ is the fixed point of $\sigma : a \mapsto aaa(a+1)$ starting at $0$ | `Papers.arxiv_2610_03837.seqS_eq_fixedPoint` | `Papers.arxiv_2610_03837.Basic` |
|  | Incidence matrix $\mathcal{M}_\sigma$ of $\sigma$ | `Papers.arxiv_2610_03837.sigmaMatrix`, `sigmaMatrix_eq_matrix` | `Papers.arxiv_2610_03837.Basic` |
|  | Every pair of letters in $\{0,1,2\}$ occurs in $\mathbf{s}$ | `Papers.arxiv_2610_03837.mem_oneSidedLanguageOfLength_seqS_two` | `Papers.arxiv_2610_03837.Basic` |
|  | The binary sequence $\mathbf{b}$ is $2$-automatic | `Papers.arxiv_2610_03837.isAutomatic_two_seqB` | `Papers.arxiv_2610_03837.Basic` |
| ,  | Parikh counts $N_m(a)$, recurrence, and range $g(m)$ | `Papers.arxiv_2610_03837.countN`, `countN_succ`, `countRange`, `countRange_small` | `Papers.arxiv_2610_03837.Basic` |
|  | Extremal factor weight $H_{m+1} = H_m + 3\max_a \mathrm{wt}_m(a)$ | `Papers.arxiv_2610_03837.maxFactorWeight_succ` | `Papers.arxiv_2610_03837.ComplexityFormula` |
|  | Exact formula and $a(m) \equiv 2 \pmod 3$ for $a(m) = \rho_{\mathbf{b}}^{\mathrm{ab}}(4^m)$ | `Papers.arxiv_2610_03837.abelianComplexityPowFour_sub`, `_sub_int`, `_eq`, `_modEq` | `Papers.arxiv_2610_03837.ComplexityFormula` |
|  | Unweighted and $\omega$-weighted letter-count identities | `Papers.arxiv_2610_03837.sum_countN_eq_pow_four`, `sum_omega_pow_mul_countN_eq_lambda_pow` | `Papers.arxiv_2610_03837.NonRegularity` |
|  | Trigonometric formula $N_m(a) = (4^m + 2\cdot 7^{m/2}\cos(m\theta - \frac{2\pi}{3}a))/3$ | `Papers.arxiv_2610_03837.countN_eq_cos` | `Papers.arxiv_2610_03837.NonRegularity` |
|  | Irrationality of $\theta / \pi$ via $\cos(2\theta) = 11/14$ | `Papers.arxiv_2610_03837.irrational_thetaAngle_div_pi` | `Papers.arxiv_2610_03837.NonRegularity` |
| ,  | Parity equivalence $g(3n) \equiv 0 \pmod 2 \iff |\cos(3n\theta)| < 1/2$ and Figure 1 values | `Papers.arxiv_2610_03837.even_countRange_three_mul_iff_abs_cos_lt_half`, `half_lt_abs_cos_three_mul_thetaAngle`, `abs_cos_six_mul_thetaAngle_lt_half` | `Papers.arxiv_2610_03837.NonRegularity` |
|  | $(\rho_{\mathbf{b}}^{\mathrm{ab}}(4^m) \bmod 2)_{m \ge 0}$ is not eventually periodic | `Papers.arxiv_2610_03837.not_isEventuallyPeriodicSeq_abelianComplexityPowFour_mod_two` | `Papers.arxiv_2610_03837.NonRegularity` |
|  | $\mathbf{b}$ is $2$-automatic while $\rho_{\mathbf{b}}^{\mathrm{ab}}$ is not $2$-regular | `Papers.arxiv_2610_03837.seqB_isAutomatic_and_abelianComplexity_not_isRegular`, `seqB_isAutomatic_and_abelianComplexity_not_isKRegular_int` | `Papers.arxiv_2610_03837.NonRegularity` |
