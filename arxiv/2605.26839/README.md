# Lower Bounds for the Hausdorff Dimension of Expressible Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, theorems,
proofs, and corollaries of `arXiv:2605.26839v2`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero external axiomatic assumptions. All declarations live
inside `namespace Papers.arxiv_2605_26839.ExpressibleSet`.

## Formalization Notes

The notes below record one statement discrepancy in a cited background lemma in `arXiv:2605.26839v2`
(*"Lower bounds for the Hausdorff dimension of expressible sets"*, Maiken Gravgaard, Jaroslav
Hančl, and Simon Kristensen), together with minor typographical notes encountered during
formalization. None of these items affect the validity of the paper's main results (Theorems 2, 3,
and 4, and Corollary 5).

### 1. Statement Discrepancy: $\limsup$ vs. $\liminf$ in Theorem 1 (label `BF`)

- **Source location**: `arXiv:2605.26839v2`, Section 2, Theorem 1 (label `BF`), citing K. Falconer,
  *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed., Wiley, 2003, Example 4.6.
- **Note**: Theorem 1 states that for a generalized Cantor set $\mathcal{C}$ in which, for
  every $n \ge n_0$, each level-$(n - 1)$ interval splits into $m_n$ subintervals separated by gaps
  of length at least $\varepsilon_n$,
  $$
    \dim_{\mathcal{H}}(\mathcal{C}) \ge
      \limsup_{n \to \infty} \frac{\log(m_1 \cdots m_n)}{-\log(m_{n + 1} \varepsilon_{n + 1})}.
  $$
  In Falconer's Example 4.6 (pp. 63–64 of the 2nd edition), the general Mass Distribution Principle
  estimate has $\liminf_{n \to \infty}$ rather than $\limsup_{n \to \infty}$. When the interval
  lengths shrink super-exponentially along a sparse subsequence of levels while shrinking at a
  moderate geometric rate on long stretches in between, the Hausdorff dimension of $\mathcal{C}$ is
  governed by the sparse thin covers (forcing $\dim_{\mathcal{H}}(\mathcal{C}) = 0$), whereas the
  ratio $\frac{\log(m_1 \cdots m_n)}{-\log(m_{n + 1} \varepsilon_{n + 1})}$ at the end of each
  moderate stretch remains bounded away from zero.
- **Counterexample in Lean**:
  `Papers.arxiv_2605_26839.ExpressibleSet.exists_isGeneralizedCantorSet_dimH_zero_lt_limsup`
  ([`CantorSet.lean`](Papers/arxiv_2605_26839/CantorSet.lean)) constructs an explicit binary generalized Cantor set
  $\mathcal{C} \subseteq [0, 1]$ satisfying every standing assumption of Section 2 and Theorem 1:
  - root interval $[0, 1]$ at level $0$ and constant branching $m_n = 2$ at every level $n \ge 1$;
  - ordered disjoint sibling subintervals at every level $n \ge 1$ separated by exact positive gaps
    $a_{\mathrm{End}}(k + 1, \omega') - b_{\mathrm{End}}(k + 1, \omega) = \varepsilon_{k + 1} > 0$;
  - strictly decreasing gap sequence $\varepsilon_1 > \varepsilon_2 > \varepsilon_3 > \cdots > 0$ on
    $\mathbb{N}_{\ge 1}$;
  - $\dim_{\mathrm{H}}(\mathcal{C}) = 0$, while the sequence
    $n \mapsto \frac{\log(2^n)}{-\log(2 \varepsilon_{n + 1})}$ is bounded above and satisfies
    $\limsup_{n \to \infty} \frac{\log(2^n)}{-\log(2 \varepsilon_{n + 1})} \ge \frac{1}{5} > 0$.
- **Amended statement and downstream impact**:
  `Papers.arxiv_2605_26839.ExpressibleSet.liminf_le_dimH_of_isGeneralizedCantorSet`
  ([`CantorSet.lean`](Papers/arxiv_2605_26839/CantorSet.lean)) proves the sharp general bound with $\liminf_{n \to \infty}$
  for arbitrary (not necessarily monotone) positive gap lower bounds $\varepsilon_n > 0$
  ($n \ge n_0$). Whenever the gap ratio converges to a limit $L \in \mathbb{R}$,
  $\liminf_{n \to \infty}$ and $\limsup_{n \to \infty}$ coincide
  (`Papers.arxiv_2605_26839.ExpressibleSet.le_dimH_of_isGeneralizedCantorSet_of_tendsto`,
  `Papers.arxiv_2605_26839.ExpressibleSet.le_dimH_expressibleSet_of_tendsto`). In all applications
  in Section 3 (Theorems 2, 3, and 4), the lower-bound sequence converges, so all main theorems and
  Corollary 5 hold without change.

### 2. Minor Proof and Typographical Notes (Non-Formalization notes)

- **Intermediate denominator factor in the proof of Theorem 4 (label `thm:double-expN2n`)**: The
  proof writes the level-$n$ gap lower bound as $\frac{\varepsilon}{N^{2^{n + 1}}}$ instead of
  $\frac{\varepsilon}{N^{2^{n + 1}} f(n + 1)}$ (compare Theorem 3). Retaining the factor
  $f(n + 1) \le N^{(2 - \eta)^{n + 1}}$ adds $(2 - \eta)^{n + 1} \log N = o(2^n)$ to
  $-\log(\varepsilon_n m_n)$ for $0 < \eta < 1$, leaving the limit $\frac{s}{2 - s}$ in Theorem 4
  unchanged (`Papers.arxiv_2605_26839.ExpressibleSet.dimH_expressibleSet_pow_two_pow_ge` in
  [`GrowthBounds.lean`](Papers/arxiv_2605_26839/GrowthBounds.lean)).
- **Slowly growing integer sequences in the proof of Corollary 5 (label `cor:classification`)**:
  When $1 \le a_n \le 2^{(N - 1)^n}$, $a_n$ need not be a multiple of $2^{N^n}$; setting
  $a'_n = 2^{N^n} a_n$ (`f(n) = a_n`) applies Theorem 3 directly to $a'_n$ and uses the
  integer-multiple inclusion $\mathcal{K}(A', (\mathbb{D}_n)) \subseteq \mathcal{K}(A)$
  (`Papers.arxiv_2605_26839.ExpressibleSet.expressibleSet_mul_subset_fullExpressibleSet` in
  [`Defs.lean`](Papers/arxiv_2605_26839/Defs.lean)) to conclude $\dim_{\mathrm{H}}(\mathcal{K}(A)) > 0$
  (`Papers.arxiv_2605_26839.ExpressibleSet.pos_dimH_fullExpressibleSet_of_limsup_lt_top` in
  [`Classification.lean`](Papers/arxiv_2605_26839/Classification.lean)).
- **Auxiliary strengthening for Corollary 5**: While `arXiv:2605.26839v2` states Corollary 5 for
  non-Liouville numbers (using $\dim_{\mathcal{H}}(\text{Liouville}) = 0$), the formalization
  proves the auxiliary strengthening in [`KoksmaDimension.lean`](Papers/arxiv_2605_26839/KoksmaDimension.lean) that the set
  of Koksma $U^*$-numbers has Hausdorff dimension $0$, yielding non-$U^*$-numbers (and hence
  non-Liouville numbers) in $\mathcal{K}(A)$.
- **Minor notation slips in prose/diagrams**: Equation (1) (label `eq:expressible`) writes
  $d_n \in C_n$ for $d_n \in \mathbb{D}_n$; Section 2 writes "at most $\varepsilon_1$" in prose
  where Figure 1 (label `fig: dim`) and Theorem 1 specify gaps $\ge \varepsilon_n$; and Figure 2
  (label `fig: cantor`) writes $a_{j, m}$ and $a_{n, m_n - 1}$ for $a_j d_{j, m_j}$ and
  $a_n d_{n, m_n - 1}$.

## Source & Attribution

- **Title**: Lower bounds for the Hausdorff dimension of expressible sets
- **Authors**: Maiken Gravgaard, Jaroslav Hančl, and Simon Kristensen
- **Source**: [https://arxiv.org/abs/2605.26839](https://arxiv.org/abs/2605.26839)
  (`arXiv:2605.26839v2`, November 20, 2026)
- **Copyright**: Copyright © 2026 Maiken Gravgaard, Jaroslav Hančl, and Simon Kristensen (retained
  under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available"
  basis without representations or warranties of any kind, as set forth in Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2605_26839.lean` and
  `Papers/arxiv_2605_26839/`, together with `README.md`, constitute an AI-generated
  formalization adapted from the preprint `arXiv:2605.26839v2` by translating its mathematical
  definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement by, or
  affiliation with, the original authors or copyright holders is implied.

## Scope

All mathematical sections (Sections 1–3) of `arXiv:2605.26839v2` are formalized unconditionally in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 consists solely
of informal concluding remarks and open problems and makes no formal mathematical claims.

For a real sequence $A = (a_n)_{n = 1}^\infty$ and positive-integer digit sets
$(\mathbb{D}_n)_{n = 1}^\infty$, the expressible set
$$
  \mathcal{K}(A, (\mathbb{D}_n)_{n = 1}^\infty)
    = \left\{ \sum_{n = 1}^\infty \frac{1}{d_n a_n} : d_n \in \mathbb{D}_n \cap \mathbb{N}_{\ge 1}
      \right\} \subseteq \mathbb{R}
$$
and the unrestricted expressible set $\mathcal{K}(A) = \mathcal{K}(A, (\mathbb{N}_{\ge 1})_{n=1}^\infty)$
are modeled directly as subsets of $\mathbb{R}$ via convergent `HasSum` series, with Hausdorff
dimension `dimH` and (as an auxiliary strengthening for Corollary 5) Koksma's transcendental
classification `TauCeti.IsKoksmaUNumber`.

One statement discrepancy in the background Cantor-set dimension lemma (Theorem 1, label `BF`) is
documented in `## Formalization Notes`: the display writes $\limsup_{n \to \infty}$ in place of
Falconer's $\liminf_{n \to \infty}$ (Falconer, *Fractal Geometry*, 2nd ed., 2003, Example 4.6). The
formalization proves the general $\liminf_{n \to \infty}$ lower bound without requiring gap
monotonicity (`Papers.arxiv_2605_26839.ExpressibleSet.liminf_le_dimH_of_isGeneralizedCantorSet`),
provides a concrete standing-assumption-compliant counterexample on $[0, 1]$ refuting the
$\limsup_{n \to \infty}$ display
(`Papers.arxiv_2605_26839.ExpressibleSet.exists_isGeneralizedCantorSet_dimH_zero_lt_limsup`), and
proves the convergent-ratio corollary
(`Papers.arxiv_2605_26839.ExpressibleSet.le_dimH_expressibleSet_of_tendsto`) under which all
downstream results in Section 3 (Theorems 2, 3, and 4, and Corollary 5) hold as stated.

## Module Structure & Source Mapping

| Module | Paper Section(s) (`arXiv:2605.26839v2`) | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_26839/Defs.lean) | Section 1 (Equation (1), `eq:expressible`), Section 2 (Figure 1, `fig: dim`), Section 3 (Figure 2, `fig: cantor`) | `Papers.arxiv_2605_26839.ExpressibleSet.expressibleSet`, `Papers.arxiv_2605_26839.ExpressibleSet.fullExpressibleSet`, `Papers.arxiv_2605_26839.ExpressibleSet.expressibleSet_mul_subset_fullExpressibleSet`, `Papers.arxiv_2605_26839.ExpressibleSet.IsGeneralizedCantorSet`, `Papers.arxiv_2605_26839.ExpressibleSet.isGeneralizedCantorSet_expressibleSet`, `Papers.arxiv_2605_26839.ExpressibleSet.le_abs_sub_of_mem_expressibleCantor_Icc` |
| [`CantorSet.lean`](Papers/arxiv_2605_26839/CantorSet.lean) | Section 2 (Theorem 1, `BF`), Section 3 (Figure 2, `fig: cantor`) | `Papers.arxiv_2605_26839.ExpressibleSet.liminf_le_dimH_of_isGeneralizedCantorSet`, `Papers.arxiv_2605_26839.ExpressibleSet.le_dimH_of_isGeneralizedCantorSet_of_tendsto`, `Papers.arxiv_2605_26839.ExpressibleSet.liminf_le_dimH_expressibleSet`, `Papers.arxiv_2605_26839.ExpressibleSet.le_dimH_expressibleSet_of_tendsto`, `Papers.arxiv_2605_26839.ExpressibleSet.exists_isGeneralizedCantorSet_dimH_zero_lt_limsup` |
| [`KoksmaDimension.lean`](Papers/arxiv_2605_26839/KoksmaDimension.lean) | Auxiliary strengthening for Section 3 (Corollary 5, `cor:classification`) | `Papers.arxiv_2605_26839.ExpressibleSet.dimH_setOf_algebraicApproximationExponent_eq_top`, `Papers.arxiv_2605_26839.ExpressibleSet.dimH_setOf_isKoksmaUNumber` |
| [`GrowthBounds.lean`](Papers/arxiv_2605_26839/GrowthBounds.lean) | Section 3 (Theorem 2 `thm:exp`, Theorem 3 `thm:double-exp2Nn`, Theorem 4 `thm:double-expN2n`, and remarks) | `Papers.arxiv_2605_26839.ExpressibleSet.dimH_expressibleSet_pow_ge`, `Papers.arxiv_2605_26839.ExpressibleSet.eq_one_and_log_div_eq_zero_of_sq_lt_of_le_four`, `Papers.arxiv_2605_26839.ExpressibleSet.dimH_expressibleSet_two_pow_pow_ge`, `Papers.arxiv_2605_26839.ExpressibleSet.dimH_expressibleSet_Icc_two_pow_pow_ge`, `Papers.arxiv_2605_26839.ExpressibleSet.dimH_expressibleSet_pow_two_pow_ge`, `Papers.arxiv_2605_26839.ExpressibleSet.dimH_expressibleSet_Icc_pow_two_pow_ge`, `Papers.arxiv_2605_26839.ExpressibleSet.two_pow_pow_bound_at_two`, `Papers.arxiv_2605_26839.ExpressibleSet.tendsto_two_pow_pow_bound_atTop` |
| [`Classification.lean`](Papers/arxiv_2605_26839/Classification.lean) | Section 1 (sharpness of Erdős's Liouville criterion), Section 3 (Corollary 5, `cor:classification`) | `Papers.arxiv_2605_26839.ExpressibleSet.pos_dimH_fullExpressibleSet_of_limsup_lt_top`, `Papers.arxiv_2605_26839.ExpressibleSet.exists_mem_fullExpressibleSet_not_isKoksmaUNumber`, `Papers.arxiv_2605_26839.ExpressibleSet.exists_mem_fullExpressibleSet_not_liouville` |
