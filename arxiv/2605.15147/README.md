# Improved Ramsey Bounds for Generalized Schur Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rafael Miyazaki, Eion Mulrenin, Cosmin Pohoata, and Michael Zheng**, *Improved Ramsey bounds for generalized Schur equations* (`arXiv:2605.15147v1`, 2026).

## Formalization Notes

1. **Section 5, Quantitative large-interval bound (`IMPROVED_RAMSEY_BOUNDS_FOR_GENERALIZED_SCHUR_EQUATIONS.tex`, lines 641–651, `arXiv:2605.15147v1`)**:
   - **Compiled statement**: For $r \ge 3$ and $b \ge 2 e \ln r$, the source defines
     $$m_0 \coloneqq \frac{\ln r}{\ln \frac{b}{2 \ln r} + \ln \ln \frac{b}{2 \ln r}}$$
     and concludes that every $r$-coloring of $[b^r]$ contains a monochromatic solution to
     $x_1 + \dots + x_{m+1} = y_1 + \dots + y_m$ for some $m \le m_0$, substituting the real number
     $m_0$ directly into $(2 m_0)^r r^{r / m_0}$ in the display inequality on lines 647–649.
   - **Note**: As $b$ grows past the root of $x \ln x = r$ (where $x = \frac{b}{2 \ln r}$), the
     real quantity $m_0$ becomes strictly smaller than $1$, so there is no positive integer $m \ge 1$
     satisfying $m \le m_0$ (and even for $m = 0$, the equation $x_1 = 0$ has no solution in
     $[b^r] = \{1, \dots, b^r\}$). Concretely, at $r = 3 \ge 3$ and $b = 7 \ge 2 e \ln 3 \approx 5.973$,
     one has $m_0 \approx 0.841 < 1$, so no $3$-coloring of $[7^3] = [343]$ admits a monochromatic
     solution for any $m \in \mathbb{N}$ with $m \le m_0$. Moreover, even when $m_0 > 1$ is
     non-integral, applying Theorem 1.1 requires rounding $m_0$ up to $\lceil m_0 \rceil$ and
     accounting for the $+1$ in $(2m + 1)^r (r!)^{1/m}$: for example, at $r = 20$ and
     $b = 22 \ge 2 e \ln 20$, one has $1 < m_0 < 2$, yet for every positive integer
     $1 \le m \le m_0$ (namely $m = 1$), $(2m + 1)^r (r!)^{1/m} = 3^{20} \cdot 20! > 22^{20} = b^r$.
   - **Compiling counterexamples**: `Papers.arxiv_2605_15147.largeInterval_unrounded_counterexample`
     in `Papers/arxiv_2605_15147/LambertZeroSum.lean` verifies $3 \le 3$,
     $2 e \ln 3 \le 7$, $m_0(3, 7) < 1$, and exhibits a $3$-coloring of $[7^3]$ with no monochromatic
     solution for any $m \in \mathbb{N}$ satisfying $(m : \mathbb{R}) \le m_0(3, 7)$. In addition,
     `Papers.arxiv_2605_15147.largeInterval_unrounded_bound_counterexample` verifies $3 \le 20$,
     $2 e \ln 20 \le 22$, $1 < m_0(20, 22) < 2$, and $22^{20} < (2m + 1)^{20} (20!)^{1/m}$ for
     every integer $1 \le m \le m_0(20, 22)$.
   - **Formalized statement**: Rounding $m_0$ up to $\lceil m_0 \rceil$ (so $1 \le m \le \lceil m_0 \rceil$,
     and hence $m < m_0 + 1$) restores the bound across the entire stated range $r \ge 3$ and
     $b \ge 2 e \ln r$. Specifically, `Papers.arxiv_2605_15147.exists_lt_pow_of_largeInterval`
     (`Papers/arxiv_2605_15147/LambertZeroSum.lean`) proves that for every $r \ge 3$ and
     $b \ge 2 e \ln r$, there exists $m \in \mathbb{N}$ with $1 \le m \le \lceil m_0 \rceil$ such that
     $(2m + 1)^r (r!)^{1/m} < b^r$, and
     `Papers.arxiv_2605_15147.lt_pow_of_forall_not_hasMonoBalancedSchur_le_ceil`,
     `Papers.arxiv_2605_15147.exists_monoBalancedSchur_le_ceil_of_pow_le`, and
     `Papers.arxiv_2605_15147.exists_monoBalancedSchur_pow_le_ceil`
     (`Papers/arxiv_2605_15147/Quantitative.lean`) deduce the corresponding interval Ramsey bounds for
     all $N \ge b^r$ (and $[b^r]$ for integer $b$).

## Source & Attribution

- **Title**: *Improved Ramsey bounds for generalized Schur equations*
- **Author(s)**: Rafael Miyazaki, Eion Mulrenin, Cosmin Pohoata, Michael Zheng
- **Copyright**: Copyright © 2026 Rafael Miyazaki, Eion Mulrenin, Cosmin Pohoata, Michael Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15147 (`arXiv:2605.15147v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All numbered theorems, corollaries, lemmas, claims, and Section 5 quantitative bounds of `arXiv:2605.15147v1` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems:

1. **Balanced & general Schur-type Ramsey bounds (Theorem 1.1 & Corollary 1.2)**:
   - For $m \ge 1$ and any $r$-coloring of $[N]$ avoiding monochromatic solutions to $x_1 + \dots + x_{m+1} = y_1 + \dots + y_m$, we have $N \le (2m + 1)^r (r!)^{1/m}$, equivalently $S_m(r) \le (2m + 1)^r (r!)^{1/m} + 1$.
   - For $1 \le b < a \le 2b$ with $d = a - b$ and $b = d m + w$ ($0 \le w < d$, $m \ge 1$), $S_{a,b}(r) \le (2m + 1)^r (r!)^{1/m} + 1$ (yielding $S_{12,9}(r) \le 7^r (r!)^{1/3} + 1$).
2. **Sharpened local edge-coloring lemma & multicolor odd-cycle Ramsey bound (Lemma 2.1 & Remark 2.2)**:
   - Any $q$-local edge-coloring of $K_n$ in which every monochromatic closed $\ell$-ball ($\ell \ge 1$) induces a subgraph of chromatic number at most $\chi \ge 2$ satisfies $n \le \chi^q (q!)^{1/\ell}$, strictly improving the $q^{q/\ell}$ factor for $q \ge 2$.
   - Combining Lemma 2.1 with the Erdős–Faudree–Rousseau–Schelp odd-cycle ball-colorability bound yields $r(C_{2\ell+1}; q) \le (4\ell - 2)^q (q!)^{1/\ell} + 1$ for all $\ell \ge 1$ and $q \ge 0$.
3. **Exact arbitrary-$m$ Ramsey threshold $2^r$ (Theorem 1.3 & Theorem 4.1)**:
   - Every $r$-coloring of $[2^r]$ admits a monochromatic solution to $x_1 + \dots + x_{m+1} = y_1 + \dots + y_m$ for some $m \ge 1$, whereas the $2$-adic valuation coloring on $[2^r - 1]$ avoids all $m \ge 1$. Hence $N = 2^r$ is the exact minimum threshold and $S_m(r) \ge 2^r$ for every $m \ge 1$.
   - The Crittenden–Vanden Eynden theorem (Theorem 4.1: any $k$ arithmetic progressions covering $\{1, \dots, 2^k\}$ cover $\mathbb{Z}$) is proved from scratch under standard Lean axioms in `PaperLib/Data/Int/ArithmeticProgressionCover.lean`.
4. **Quantitative bounds on $m$ (Section 5)**:
   - Via Lambert's greedy partial-sum bound on minimal zero-sum sequences over $\mathbb{Z}$ (`IsMinimalZeroSumSeq`), any subset $A \subseteq [M]$ not contained in a nonzero residue class modulo any $d \ge 2$ contains a solution with $1 \le m \le M - 1$ (sharp at $A = \{M - 1, M\}$ for $M \ge 2$), so every $r$-coloring of $[2^r]$ admits a monochromatic solution with $1 \le m \le 2^r - 1$ (and $S_{2^r - 1}(r) = 2^r$ for $r \ge 1$).
   - In the large-interval regime $r \ge 3$, $b \ge 2 e \ln r$, every $r$-coloring of $[N]$ with $N \ge b^r$ admits a monochromatic solution for some $1 \le m \le \lceil m_0 \rceil$ (see `## Formalization Notes` regarding the ceiling rounding when $m_0$ is non-integral or $m_0 < 1$).

## Module Overview (`namespace Papers.arxiv_2605_15147`)

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| §1 Introduction & Lemma 3.1 | `Papers/arxiv_2605_15147/Defs.lean` | Equations (1)–(2), `generalSchurNumber` $S_{a,b}(r)$, `balancedSchurNumber` $S_m(r)$, Rado finiteness, bridge to `Nat.schurNumber`, Lemma 3.1 (`HasSchurEqSolution.pad`), monotonicity $S_i(r) \le S_j(r)$ |
| §2 Local coloring lemma & Remark 2.2 | `Papers/arxiv_2605_15147/LocalColoringLemma.lean` | `factorialLocalWeight`, `sum_factorialLocalWeight_le_one`, Lemma 2.1 (`card_le_of_isLocalEdgeColoring_factorial`), Remark 2.2 (`card_le_of_cycleGraph_free_edgeLabeling`, `edgeRamseyNumber_oddCycle_le`, `edgeRamseyNumber_oddCycle_lt_pow_bound`), `factorial_rpow_lt_pow_div`, sharpness witnesses |
| §3 Proofs of Thm. 1.1 & Cor. 1.2 | `Papers/arxiv_2605_15147/BalancedBounds.lean` | `diffEdgeLabeling`, signed `chargeSet` $B_t(a)$, covering & independence claims, Theorem 1.1 (`balancedSchurNumber_le`), Corollary 1.2 (`generalSchurNumber_le`), $S_{12,9}(r)$ specialization |
| §4 Crittenden–Vanden Eynden | `PaperLib/Data/Int/ArithmeticProgressionCover.lean` | Reusable `Int.IsArithProg`, `Int.crittenden_vanden_eynden`, `Int.crittenden_vanden_eynden_finset`, `Int.CongruenceClass.coversAllInt_of_covers_Icc_one`, dyadic $2^k - 1$ sharpness |
| §4 Proof of Thm. 1.3 | `Papers/arxiv_2605_15147/ArbitraryMThreshold.lean` | `dyadicValColoring` on $[2^r - 1]$, `InNonzeroResidueClass`, Bézout/GCD claim (`inNonzeroResidueClass_of_forall_not_hasBalancedSchurSolution`), Theorem 1.3 (`isLeast_arbitraryMThreshold`, `two_pow_le_balancedSchurNumber`) |
| §5 Quantitative foundations | `Papers/arxiv_2605_15147/LambertZeroSum.lean` | Lambert's bound (`lambert_card_pos_neg_le` on `IsMinimalZeroSumSeq`), $\{M - 1, M\}$ sharpness lemmas, `largeIntervalThresholdM0`, `largeInterval_unrounded_counterexample`, `largeInterval_unrounded_bound_counterexample`, `exists_lt_pow_of_largeInterval` |
| §5 Quantitative theorems | `Papers/arxiv_2605_15147/Quantitative.lean` | `exists_balancedSchurSolution_le_sub_one`, `sharpness_pair_sub_one`, `exists_monoBalancedSchur_le_two_pow_sub_one`, `balancedSchurNumber_two_pow_sub_one`, `exists_monoBalancedSchur_le_ceil_of_pow_le`, `exists_monoBalancedSchur_pow_le_ceil` |
