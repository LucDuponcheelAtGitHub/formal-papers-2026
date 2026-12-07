# A Note on "The Asymptotic Uniform Distribution of Subset Sums"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yilong Hu**, *A note on ‘‘The asymptotic uniform distribution of subset sums’’* (`arXiv:2604.23787`).

## Source & Attribution

- **Title**: *A note on ‘‘The asymptotic uniform distribution of subset sums’’*
- **Author(s)**: Yilong Hu (Shanghai Jiao Tong University)
- **Copyright**: Copyright © 2026 Yilong Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23787 (`arXiv:2604.23787v1`, submitted 2026-04-26, updated 2026-04-28); arXiv math.CO, math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate estimates, cited results (including the Li–Wan explicit subset-sum formula), and main theorems in `arXiv:2604.23787` are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions. All paper-specific declarations live inside `namespace Papers.arxiv_2604_23787`.

- **Li–Wan explicit subset-sum formula (`ExplicitFormula.lean`)**:
  - Defines the $k$-element subset-sum count `subsetSumCount G k b` ($N(k, b)$) on any finite abelian group $G$, the intrinsic Möbius–cotorsion character sum `subsetSumPhi G r b` ($\Phi(r, b)$), and the coordinate Möbius–gcd sum `coordSubsetSumPhi m r` on cyclic decompositions $G \simeq_+ \prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$ (`exists_addEquiv_pi_zmod`, `subsetSumPhi_eq_coordSubsetSumPhi`).
  - Proves Theorem 2 (`card_mul_subsetSumCount_eq_sum_divisors`, `subsetSumCount_eq_explicit_formula`, `subsetSumCount_eq_coord_explicit_formula`) from first principles via Fourier inversion on `AddChar G ℂ`, cyclotomic factorization over character cosets, and Möbius inversion over character orders (`subsetSumPhi_eq_sum_addChar_of_orderOf`), isolates the $r = 1$ main term $\binom{|G|}{k} / |G|$ (`subsetSumCount_sub_main_term`), and establishes $|\Phi(r, b)| \le |G|$ and $\sum_{r \mid \gcd(|G|, k),\, r \ge 2} |\Phi(r, b)| \le |G| - 1$.
- **Binomial ratio and convex log-error bounds (`BinomialBounds.lean`)**:
  - Proves the divisor-quotient monotonicity $\binom{n/r}{k/r} \le \binom{\lfloor n/2 \rfloor}{\lfloor k/2 \rfloor}$ (`choose_div_le_choose_half`) and the binomial ratio bound $\binom{\lfloor n/2 \rfloor}{\lfloor k/2 \rfloor} / \binom{n}{k} \le (k / n)^{k / 2}$ (`choose_half_div_choose_le_rpow`) for all integers $1 \le k \le n$ without parity assumptions.
  - Defines $L_n(x) = \log\!\bigl(n x^2 (x / n)^{x / 2}\bigr)$ (`logErrorBound`) and $E_n(x) = n x^2 (x / n)^{x / 2}$ (`errorBoundTerm`), computes $\frac{\mathrm{d}^2 L_n}{\mathrm{d}x^2} = \frac{1}{2x} - \frac{2}{x^2}$ (`deriv_deriv_logErrorBound`), proves strict convexity on $[4, \infty)$ (`strictConvexOn_logErrorBound`) and endpoint maximization on $[4, b]$, evaluates $L_n(4) = \log(256 / n)$ and $L_n(n / 2 + 1)$ with their $-\infty$ limits as $n \to \infty$, and proves $\lim_{n \to \infty} n k(n)^2 \binom{\lfloor n/2 \rfloor}{\lfloor k(n)/2 \rfloor} / \binom{n}{k(n)} = 0$ (`tendsto_mul_sq_choose_half_div_choose_zero`).
- **Asymptotic uniform distribution (`AsymptoticUniformity.lean`)**:
  - Defines `minSubsetSumCount G k` and `maxSubsetSumCount G k`, establishes uniform relative error bounds around $\binom{|G|}{k} / |G|$, and proves strict positivity $N(k, b) > 0$ for every finite abelian group of order $|G| \ge 257$ and all $4 \le k \le \lfloor |G| / 2 \rfloor + 1$ (`subsetSumCount_pos_of_card_ge`), ensuring all denominators are strictly positive.
  - Proves Theorem 1 (`uniform_sup_limit_min_div_max_subsetSumCount`, `uniform_limit_min_div_max_subsetSumCount`, `tendsto_min_div_max_subsetSumCount_one_of_tendsto_card`, `tendsto_min_div_max_subsetSumCount_one`) uniformly over all finite abelian groups $G$ of order $n \to \infty$ and all $4 \le k \le \lfloor n / 2 \rfloor + 1$, extends the result by complementation to $4 \le k \le n - 4$, instantiates cyclic and non-cyclic group-family benchmarks, and proves that asymptotic uniform distribution fails at $k = 2$ along elementary $2$-groups $(\mathbb{Z}/2\mathbb{Z})^m$ (`not_tendsto_elementary_two_group_two`).

## Formalization Notes

All statements in `arXiv:2604.23787` (Theorems 1 and 2) are formalized faithfully without strengthening hypotheses or weakening conclusions. A few minor mathematical and notational details are made explicit in the Lean development:

- **Arbitrary-parity binomial ratio bound**: When bounding the $r \ge 2$ terms in Theorem 2 and establishing $\binom{n/2}{k/2} / \binom{n}{k} \le (k/n)^{k/2}$, the source preprint notes that one may assume both $n$ and $k$ are even. In `Papers/arxiv_2604_23787/BinomialBounds.lean`, both the divisor-quotient monotonicity $\binom{n/r}{k/r} \le \binom{\lfloor n/2 \rfloor}{\lfloor k/2 \rfloor}$ (`choose_div_le_choose_half`, for $r \ge 2$ with $r \mid n$ and $r \mid k$) and the ratio bound $\binom{\lfloor n/2 \rfloor}{\lfloor k/2 \rfloor} / \binom{n}{k} \le (k/n)^{k/2}$ (`choose_half_div_choose_le_rpow`) are proved directly for all integers $1 \le k \le n$ of arbitrary parity via induction and Bernoulli's inequality.
- **Strict convexity of $L_n(x)$ at the left endpoint $x = 4$**: The source preprint states that $\frac{\mathrm{d}^2 L_n}{\mathrm{d}k^2} = \frac{1}{2k} - \frac{2}{k^2}$ is positive for $k \ge 4$. At the boundary point $x = 4$, one has $L_n''(4) = \frac{1}{8} - \frac{2}{16} = 0$, while $L_n''(x) > 0$ on the open ray $(4, \infty)$. Because $L_n$ is continuous on $[4, \infty)$ and has strictly positive second derivative on $(4, \infty)$, `strictConvexOn_logErrorBound` proves strict convexity on the closed interval $[4, \infty)$, preserving the paper's conclusion that the maximum on $[4, b]$ is attained only at the endpoints $x = 4$ or $x = b$.
- **Minor notation clarifications**:
  - In the paragraph preceding Theorem 1, the `.tex` source writes "$k$-subsets of $A$" where $A$ denotes the ambient finite abelian group $G$; the formalization uses `G` throughout.
  - In Theorem 1, the `.tex` source writes $|N(k, b)|$ for the nonnegative integer count $N(k, b)$, which coincides with $N(k, b)$.
  - In `Papers/arxiv_2604_23787/ExplicitFormula.lean`, Theorem 2 is proved from first principles both in an intrinsic group-invariant form (`subsetSumCount_eq_explicit_formula`) and in the coordinate product form over $G \simeq_+ \prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$ (`subsetSumCount_eq_coord_explicit_formula`).
  - In `Papers/arxiv_2604_23787/AsymptoticUniformity.lean`, strict positivity $N(k, b) > 0$ (ensuring non-vanishing denominators in $\min_{b \in G} N(k, b) / \max_{b \in G} N(k, b)$) is established quantitatively for all $|G| \ge 257$ and $4 \le k \le \lfloor |G|/2 \rfloor + 1$ (`minSubsetSumCount_pos_of_card_ge`, `subsetSumCount_pos_of_card_ge`).

## Section-to-Module Mapping

| Source Location (`arXiv:2604.23787`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2604_23787`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2604_23787.lean` | Re-exports all three modules below |
| Cyclic decomposition, $N(k, b)$, $\Phi(r, b)$, Theorem 2, and $r = 1$ vs. $r \ge 2$ split (`elsarticle-template-num.tex`, lines 140, 148–153) | `Papers/arxiv_2604_23787/ExplicitFormula.lean` | `subsetSumCount`, `subsetSumPhi`, `coordSubsetSumPhi`, `exists_addEquiv_pi_zmod`, `subsetSumPhi_eq_coordSubsetSumPhi`, `subsetSumCount_eq_explicit_formula`, `subsetSumCount_eq_coord_explicit_formula`, `subsetSumCount_sub_main_term`, `sum_erase_one_abs_subsetSumPhi_le` |
| Binomial ratio bound, $L_n(k)$ convexity, endpoint formulas, and asymptotic ratio limit (`elsarticle-template-num.tex`, lines 153–162) | `Papers/arxiv_2604_23787/BinomialBounds.lean` | `choose_div_le_choose_half`, `choose_half_div_choose_le_rpow`, `logErrorBound`, `deriv_deriv_logErrorBound`, `strictConvexOn_logErrorBound`, `logErrorBound_four`, `logErrorBound_half_add_one`, `tendsto_mul_sq_choose_half_div_choose_zero` |
| Theorem 1, quantitative surjectivity, symmetric $4 \le k \le n - 4$ range, and cyclic/non-cyclic/$k = 2$ benchmarks (`elsarticle-template-num.tex`, lines 141–145, 153–162) | `Papers/arxiv_2604_23787/AsymptoticUniformity.lean` | `minSubsetSumCount`, `maxSubsetSumCount`, `subsetSumCount_pos_of_card_ge`, `uniform_sup_limit_min_div_max_subsetSumCount`, `uniform_limit_min_div_max_subsetSumCount`, `tendsto_min_div_max_subsetSumCount_one_of_tendsto_card`, `tendsto_min_div_max_subsetSumCount_one`, `not_tendsto_elementary_two_group_two` |
