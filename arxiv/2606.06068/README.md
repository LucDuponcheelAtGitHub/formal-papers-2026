# An Elementary Analysis of the Prime Partition Function (`arXiv:2606.06068v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Asaf Cohen Antonir and Asaf Shapira, *An Elementary Analysis of the Prime
Partition Function* (`arXiv:2606.06068v1`, 2026-06-04).

All definitions, intermediate lemmas, recursion identities, upper and lower inductive bounds, and
asymptotic theorems in `PrimePartitionsFinal.tex` are formalized in
`namespace Papers.arxiv_2606_06068` and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or external `megatheorem` dependencies.

## Formalization Notes

Source: Asaf Cohen Antonir and Asaf Shapira, *An Elementary Analysis of the Prime Partition
Function*, `arXiv:2606.06068v1` (`PrimePartitionsFinal.tex`).

All headline asymptotic theorems in `arXiv:2606.06068v1` hold as stated. Below we record three
local intermediate statements in Sections 4 and 6 whose literal bounds require minor adjustments,
each verified by a compiling counterexample in `namespace Papers.arxiv_2606_06068`.

1. **Outer summation limit in the real-power recursion (`PrimePartitionsFinal.tex`, Section 4, line 361)**
   - **Source statement**: For real $d > 0$ and positive integer $n$, the first equality in the
     displayed recursion writes the outer upper summation limit as $(n + 1)^{1/d} - 1$:
     $$n \cdot p_d(n) = \sum_{m=1}^{(n+1)^{1/d}-1} \lfloor m^d \rfloor \sum_{k=1}^{n / \lfloor m^d \rfloor} p_d(n - \lfloor m^d \rfloor k).$$
   - **Observation**: Because $\sigma(m) = \lfloor m^d \rfloor \le n$ holds if and only if
     $m^d < n + 1$, the active range of positive integers $m$ is $1 \le m \le \lfloor (n + 1)^{1/d} \rfloor$
     (minus $1$ only when $(n + 1)^{1/d}$ is an exact integer). Whenever $(n + 1)^{1/d}$ is not an
     integer, truncating at $\lfloor (n + 1)^{1/d} - 1 \rfloor$ omits $m = \lfloor (n + 1)^{1/d} \rfloor$;
     for instance, at $(d, n) = (2, 4)$, $\lfloor \sqrt{5} - 1 \rfloor = 1$ omits $m = 2$
     ($\lfloor 2^2 \rfloor = 4$), missing $4 \cdot p_2(0) = 4$.
   - **Counterexample and formalization**: Verified in
     `Papers.arxiv_2606_06068.not_powerPartitionCount_recursion_sub_one` (`PowerUpper.lean`), and
     repaired using upper limit $\lfloor (n + 1)^{1/d} \rfloor$ in
     `Papers.arxiv_2606_06068.powerPartitionCount_recursion` (`Recursion.lean`).

2. **Parameter selection for $\gamma > 0$ when $\varepsilon$ is large (`PrimePartitionsFinal.tex`, Section 4, line 376)**
   - **Source statement**: For arbitrary $\varepsilon > 0$ (Section 4, line 358), line 376 selects
     $\gamma > 0$ such that
     $$\left(\frac{1 + \gamma \varepsilon}{1 + \varepsilon}\right)^{1 + 1/d} \le 1 - \varepsilon.$$
   - **Observation**: For $\varepsilon \ge 1$ the right-hand side $1 - \varepsilon$ is nonpositive
     while the left-hand side is strictly positive, and even for $\varepsilon \in (0, 1)$ the
     inequality requires $(1 + \varepsilon)^{-(1 + 1/d)} < 1 - \varepsilon$; at
     $(d, \varepsilon) = (2, 1/2)$, $(2/3)^{3/2} = \sqrt{8/27} > 1/2$, so no $\gamma > 0$ exists.
   - **Counterexample and formalization**: Verified in
     `Papers.arxiv_2606_06068.not_exists_section4_gamma_at_two_half` (`PowerUpper.lean`). In
     `Papers.arxiv_2606_06068.exists_powerPartitionCount_le_exp`, replacing the $A$/$B$ split
     threshold with $\varepsilon_{\mathrm{s}} = \min\bigl(\varepsilon/2, (1 - (1 + \varepsilon)^{-(1 + 1/d)})/2\bigr) > 0$
     preserves the exact bound $A + B \le (1 - \varepsilon_{\mathrm{s}}) n + \varepsilon_{\mathrm{s}} n = n$
     for every $\varepsilon > 0$.

3. **Base case $n = 1$ in the prime-partition inductive lower bound (`PrimePartitionsFinal.tex`, Section 6, lines 605–607)**
   - **Source statement**: Section 6 states the inductive lower bound
     $pp(n) \ge \frac{1}{K} e^{(1 - \varepsilon) c \sqrt{n / \log(10n)}}$ for all $n$ (including all
     $n \le n_0(\varepsilon)$) and applies the induction hypothesis to $pp(n - pk)$ across the full
     sum $p \in \mathcal{P} \cap [n]$, $1 \le k \le n / p$ before restricting $k$ and $p$.
   - **Observation**: Because $1$ has no partition into prime parts, $pp(1) = 0$
     (`Papers.arxiv_2606_06068.primePartitionCount_one`), whereas
     $\frac{1}{K} e^{(1 - \varepsilon) c f(1)} > 0$ for every $K > 0$; similarly, in the full sum on
     line 607, summands with $n - pk = 1$ vanish.
   - **Counterexample and formalization**: Verified in
     `Papers.arxiv_2606_06068.not_exists_primePartitionCount_lower_at_one`
     (`PrimePartitions.lean`). Restricting
     `Papers.arxiv_2606_06068.exists_le_primePartitionCount_exp` to $n \neq 1$ (since
     $pp(n) \ge 1$ for every $n \neq 1$ by `one_le_primePartitionCount_of_ne_one`) and restricting
     to $1 \le k \le \lfloor \log n \rfloor$ and $p \le \lfloor n^{3/4} \rfloor$ before applying the
     induction hypothesis (so $n - pk \ge 2 \neq 1$ for $n \ge n_0(\varepsilon)$) repairs the
     induction and yields Theorem `\label{thm:primes}` (`log_primePartitionCount_isEquivalent`).

## Source & Attribution

- **Title**: *An Elementary Analysis of the Prime Partition Function*
- **Author(s)**: Asaf Cohen Antonir, Asaf Shapira
- **Copyright**: Copyright © 2026 Asaf Cohen Antonir, Asaf Shapira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06068 (`arXiv:2606.06068v1`, `arXiv:2606.06068v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Formalized Results

All public declarations are exported by `Papers/arxiv_2606_06068.lean` inside
`namespace Papers.arxiv_2606_06068` on canonical carriers (`Nat.Partition`,
`Nat.Partition.restricted`, `Nat.Partition.restrictedCount`, `Nat.Primes`, `PlanePartition`,
`riemannZeta`, `Real.Gamma`):

| Source item | Lean declaration(s) | Statement summary |
|:--- |:--- |:--- |
| Display `\label{eqErdos}` (Sec. 1) | `log_partitionCount_isEquivalent` | $\log p(n) \sim \pi \sqrt{2n / 3}$ as $n \to \infty$ |
| Theorem `\label{thm:powers}` (Sec. 1, 3, 4) | `log_powerPartitionCount_isEquivalent`, `exists_powerPartitionCount_nat_le_exp`, `exists_powerPartitionCount_le_exp`, `exists_le_powerPartitionCount` | $\log p_d(n) \sim c_d \, n^{1/(d+1)}$ for all real $d > 0$ |
| Theorem `\label{thm:primes}` (Sec. 1, 5, 6) | `log_primePartitionCount_isEquivalent`, `log_primePartitionCount_isEquivalent_auxF`, `exists_primePartitionCount_le_exp`, `exists_le_primePartitionCount_exp` | $\log pp(n) \sim 2\pi \sqrt{n / (3 \log n)}$ as $n \to \infty$ |
| Theorem `\label{thm:plane_partitions}` (Sec. 1, 2) | `log_planePartitionCount_isEquivalent`, `planePartitionCount_le_exp`, `exists_le_planePartitionCount` | $\log \mathrm{PL}(n) \sim (27\zeta(3)/4)^{1/3} n^{2/3}$ as $n \to \infty$ |
| Lemma `\label{lem:recursion_plane_partitions}` (Sec. 2) | `planePartitionCount_recursion` | MacMahon's plane partition recursion $n \cdot \mathrm{PL}(n) = \sum_{t=1}^n \sum_{k=1}^{\lfloor n/t \rfloor} t^2 \, \mathrm{PL}(n - tk)$ |
| Lemma `\label{lem:recursion}` (Sec. 3) | `sigmaPartitionCard_recursion`, `sigmaPartitionCount_tsum_recursion`, `sigmaPartitionCount_recursion`, `powerPartitionCount_recursion`, `primePartitionCount_recursion` | Double-counting recursion for $\sigma$-restricted partitions |
| Lemma `\label{lem:prime_sum}` (Sec. 5) | `primeExpWeightSum_isEquivalent`, `exists_primeExpWeightSum_le`, `exists_le_primeExpWeightSum` | $\sum_{p \in \mathcal{P}} p e^{-\delta p} \sim \delta^{-2} / \log(1/\delta)$ as $\delta \to 0^+$ |
| Lemma `\label{lem:Taylor_series}` (Sec. 5) | `primeAuxF_sub_le`, `primeAuxF_sub_ge`, `hasDerivAt_primeAuxF`, `hasDerivAt_primeAuxFDeriv`, `deriv_primeAuxF`, `deriv_deriv_primeAuxF` | First- and second-order Taylor bounds for $f(x) = \sqrt{x / \log(10x)}$ |
| Lemma `\label{lem:estimations}` (Appendix) | `exp_div_exp_sub_one_sq_le`, `exp_neg_div_one_sub_exp_neg_sq_le`, `exp_neg_mul_add_one_div_cubed_le`, `exp_neg_div_one_sub_exp_neg_pow_four_le`, `one_sub_exp_neg_gt_sub_sq` | Elementary exponential inequalities |

## Module Structure

- `Papers/arxiv_2606_06068/Defs.lean`: Partition counting functions ($p(n)$, $pp(n)$ via
  `Nat.Partition.restrictedCount`, $p_\sigma(n)$, $p_d(n)$, $\mathrm{PL}(n)$) and asymptotic constants
  ($c_d$, $\mathrm{planePartitionConst}$).
- `Papers/arxiv_2606_06068/Recursion.lean`: MacMahon's plane partition recursion (proved from
  `PlanePartition.generatingSeries_eq_macMahonSeries` and `PowerSeries.coeff_logOf_macMahonSeries`)
  and the general $\sigma$-restricted partition recursion in $\mathbb{N}_\infty$ and $\mathbb{N}$.
- `Papers/arxiv_2606_06068/Estimations.lean`: Appendix elementary inequalities, weighted geometric
  series evaluations, fractional concavity/Taylor bounds, and integral comparisons.
- `Papers/arxiv_2606_06068/PlanePartitions.lean`: Quadratic exponential series identity/bound and upper/lower bounds and asymptotic equivalence for
  $\mathrm{PL}(n)$.
- `Papers/arxiv_2606_06068/PowerExpSum.lean`: Unimodal integral comparison and Gamma evaluation for
  $\sum_{m=1}^\infty m^d e^{-\delta m^d}$.
- `Papers/arxiv_2606_06068/PowerUpper.lean`: Inductive upper bounds for $p_d(n)$ for integer
  $d \ge 1$ (Section 3) and general real $d > 0$ (Section 4), together with Section 4
  counterexamples.
- `Papers/arxiv_2606_06068/PowerPartitions.lean`: Inductive lower bound for $p_d(n)$ ($d > 0$),
  Theorem `\label{thm:powers}`, and Erdős's asymptotic `\label{eqErdos}` ($d = 1$).
- `Papers/arxiv_2606_06068/PrimeIntegral.lean`: Asymptotic $p_m \sim m \log m$ (deduced from
  `Nat.tendsto_primeCounting_floor_div_div_log` and `Nat.primeCounting_nth_prime`) and improper
  integral bounds.
- `Papers/arxiv_2606_06068/PrimeLogSum.lean`: Unimodality and sum-to-integral comparisons for $\sum_{m=0}^\infty m \log m \, e^{-\eta m \log m}$.
- `Papers/arxiv_2606_06068/PrimeExpSum.lean`: Prime exponential sum asymptotic and derivative/Taylor estimates for $f(x) = \sqrt{x / \log(10x)}$.
- `Papers/arxiv_2606_06068/PrimeUpper.lean`: Prime partition constant $c = 2\pi / \sqrt{3}$ and
  Section 5 inductive upper bound for $pp(n)$.
- `Papers/arxiv_2606_06068/PrimePartitions.lean`: Section 6 base-case counterexample at $n = 1$,
  inductive lower bound for $n \neq 1$, and prime partition asymptotic.

Minor proof-level adjustments documented with compiling counterexamples are recorded in
`## Formalization Notes`.
