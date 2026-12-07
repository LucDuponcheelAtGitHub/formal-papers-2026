# Three-Color van der Waerden Numbers Grow Super-Exponentially (`arXiv:2606.02541`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacob Fox and Zach Hunter, *Three-color van der Waerden numbers grow super-exponentially* (`arXiv:2606.02541`).

## Formalization Notes

Source: Jacob Fox and Zach Hunter, *Three-color van der Waerden numbers grow super-exponentially*, `arXiv:2606.02541` (`main_5_.tex`).

### 1. Section 3, Corollary 3.4 and Specialization (`main_5_.tex`, L483–490)

#### Source statements

In `main_5_.tex` (`arXiv:2606.02541`), immediately following Corollary 3.3 (`\label{lllcor}`, L477–481), lines 483–490 read:

> We have the following corollary in the case $r=2$ and $s=1$. In this case, we get such a coloring as long as $N \leq 2^{(1-\delta-o(1))k}$.
>
> **Corollary 3.4.** *Let $G$ be an abelian group of order $N \leq 2^{(1-\delta-o(1))k}$ such that $N$ has no prime factor less than $k$. Here $o(1) \rightarrow 0$ for $\delta>0$ fixed and $k \to \infty$. Then there is a two-coloring of $G$ such that any $k$-AP has at most $(1-\delta)k$ elements of the same color.*
>
> In particular, as long as $N \leq 2^{0.9k+1}$ has no prime factors less than $k$ and $k$ is sufficiently large, then there is a two-coloring of any abelian group $G$ of order $N$ such that any $k$-AP has at most $0.95k$ elements of the same color.

#### Mathematical analysis

Substituting $r = 2$ and $s = 1$ into Corollary 3.3 requires $0 < \delta < 1/2$ and gives the group-order threshold
$$
N \le \frac{1}{2 e k^2} \left( (\delta / e)^\delta \cdot 2^{1 - \delta} \right)^k
  = 2^{\left( 1 - \delta - \delta \log_2(e / \delta) - \frac{\log_2(2 e k^2)}{k} \right) k}.
$$
Two discrepancies arise in the stated base-$2$ simplification:

1. **Range of $\delta$ (`\label{lllcor2}`, L485–487)**: When $\delta \in (1/2, 1)$ is fixed, $1 - \delta > 0$, so for large $k$ Bertrand's postulate produces a prime $p \in (k, 2k]$ satisfying $p \le 2^{(1 - \delta - f(k)) k}$ for any $f(k) \to 0$. In $G = \mathbb{Z}_p$ (whose sole prime factor $p > k$ satisfies the prime-factor hypothesis), the $k$-term arithmetic progression $0, 1, \dots, k - 1$ is partitioned into two color classes summing to $k$, so by the pigeonhole principle at least one color class has size $\ge k / 2 > (1 - \delta) k$.
2. **Additional $-\delta \log_2(e / \delta)$ exponent term (`\label{lllcor2}` and L489)**: For fixed $\delta \in (0, 1/2)$, the term $\delta \log_2(e / \delta)$ is a positive constant independent of $k$ rather than $o_k(1)$ as $k \to \infty$ (it is $o_\delta(1)$ as $\delta \to 0^+$). In particular, at $\delta = 0.05$ (corresponding to $0.95 k$ in L489), the base-$2$ exponent from Corollary 3.3 is $1 - 0.05 - 0.05 \log_2(20 e) \approx 0.6615 < 0.9$; conversely, for the dyadic range $N \le 2^{0.9 k + 1}$, taking $\delta = 0.01$ yields $1 - 0.01 - 0.01 \log_2(100 e) \approx 0.9091 > 0.9$ and bounds each color class by $0.99 k$.

Neither Corollary 3.4 nor the L489 specialization is used in any subsequent proof in `arXiv:2606.02541`: Theorem 4 (`\label{firstkey}`, L571 and L582) invokes Corollary 3.3 directly with $\delta_j \le 2^{-1600 / \varepsilon}$, where $\delta_j \log_2(e / \delta_j)$ is exponentially small.

#### Formalized counterexamples and amended statements

All declarations below are in `Papers/arxiv_2606_02541/LocalLemma.lean` (`namespace Papers.arxiv_2606_02541`) and proved under standard Lean axioms:

- **Counterexamples on `ZMod p` for $\delta \in (1/2, 1)$**:
  - `exists_zmod_prime_counterexample_lllcor2`: for every $\delta \in (1/2, 1)$, every $f : \mathbb{N} \to \mathbb{R}$ with $f(k) \to 0$, and every $k_0$, there exist $k \ge k_0$ and a prime $p > k$ with $p \le 2^{(1 - \delta - f(k)) k}$ such that no $2$-coloring of `ZMod p` has at most $(1 - \delta) k$ elements of each color on every $k$-AP.
  - `not_lllcor2_of_gt_half`: direct negation of the literal fixed-$\delta$ threshold statement for $\delta \in (1/2, 1)$.
- **Amended base-$2$ and dyadic statements**:
  - `abelianGroup_lll_twoColor_baseTwo`: for every fixed $\delta \in (0, 1/2)$, the exact base-$2$ threshold $N \le 2^{(1 - \delta - \delta \log_2(e / \delta) - f(k)) k}$ with $f(k) \to 0$.
  - `abelianGroup_lll_twoColor_small_delta`: joint small-$\delta$ form showing that for every $\eta > 0$, for sufficiently small $\delta > 0$ and large $k$, $N \le 2^{(1 - \delta - \eta) k}$ suffices.
  - `abelianGroup_lll_twoColor_dyadic`: for $N \le 2^{0.9 k + 1}$ with no prime factor $< k$ and large $k$, every $k$-AP has at most $0.99 k$ elements of the same color ($\delta = 0.01$).
  - `abelianGroup_lll_twoColor_ninetyFive`: for $N \le 2^{0.66 k + 1}$ with no prime factor $< k$ and large $k$, every $k$-AP has at most $0.95 k$ elements of the same color ($\delta = 0.05$).

## Source & Attribution

- **Title**: *Three-color van der Waerden numbers grow super-exponentially*
- **Author(s)**: Jacob Fox, Zach Hunter
- **Copyright**: Copyright © 2026 Jacob Fox, Zach Hunter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02541 (`arXiv:2606.02541v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, corollary, and construction in `main_5_.tex` is formalized in `namespace Papers.arxiv_2606_02541` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproved conjecture hypotheses. Van der Waerden numbers and canonical Gallai/rainbow progressions are stated directly on the shared `Nat.vanDerWaerden`, `Nat.HasMonoArithProg`, `Nat.HasGallaiArithProg`, and `TauCeti.UniformHypergraph` carriers.

One standalone base-$2$ corollary in Section 3 (`\label{lllcor2}` and the immediately following dyadic specialization at L485–490, neither of which is used in subsequent proofs) omits $\delta < 1/2$ and the $-\delta \log_2(e / \delta)$ entropy term when rewriting Corollary `\ref{lllcor}`; both the `ZMod p` counterexample for $\delta \in (1/2, 1)$ and the repaired base-$2$, small-$\delta$, and dyadic bounds are proved in `LocalLemma.lean` and documented in `## Formalization Notes`.

## Module Map

| Module | Contents & Main Declarations |
|:--- |:--- |
| `Papers/arxiv_2606_02541.lean` | Root umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2606_02541/Basic.lean` | Tower and iterated logarithm (`tower`, `logStarReal`, `logStar` via `Real.iteratedLog`), abelian-group $k$-AP-free sets and colorings (`IsKAPFree`, `IsKAPFreeColoring`), and canonical van der Waerden numbers (`IsCanonicalAPRamsey`, `canonicalVanDerWaerden`, `vanDerWaerden_sub_one_le_canonicalVanDerWaerden`). |
| `Papers/arxiv_2606_02541/DenseAPFree.lean` | Section 2.0: Erdős–Turán base-$p$ sets (`erTurSet`), progression-free thresholds and monotone densities (`maxAPFreeCard`, `apFreeDensity`, `le_maxAPFreeCard_of_prime_pow`, `exists_zmod_kapFree_prime_prod`, `le_apFreeDensity_of_le_div_two_pow`), disjoint cyclic progression-free pairs (`exists_disjoint_kapFree_union_dense`), random-translate coverings (`exists_union_kapFree_dense`), and color-adding extension (`exists_coloring_add_colors`). |
| `Papers/arxiv_2606_02541/AnalyticPrimes.lean` | Explicit prime-number-theorem and Chebyshev bounds: `eventually_lcmUpto_ceil_inv_lt`, `eventually_denseIntervalPrimes_bounds`, `exists_primes_in_dyadic_two_pow`, `exists_k0_primes_for_masterpower`, `exists_prime_in_short_top_interval`, and `exists_two_primes_in_Icc_sub_two`. |
| `Papers/arxiv_2606_02541/IntervalDense.lean` | Sections 2.1–2.2: cyclic distance (`zmodDist`), non-wrapping and wrapping progressions (`IsNonWrappingAP`, `WrapsAroundAP`), balanced intervals and rotation density/intersection bounds (`balancedInterval`, `balancedInterval_ap_density_of_large_span`, `balancedInterval_ap_inter_card_of_large_span`, `balancedInterval_ap_density_of_wrapping`, `balancedInterval_ap_inter_card_of_wrapping`), and sparse interval hitting sets (`exists_interval_dense_hittingSet`). |
| `Papers/arxiv_2606_02541/CyclicDense.lean` | Section 2.2: wrapping-progression hitting sets (`exists_wrapping_ap_hittingSet`), product-group bootstrapping (`exists_product_dense_hittingSet`, `exists_product_dense_hittingSet_distinct`), and sparse cyclic hitting sets (`exists_cyclic_dense_hittingSet`, `exists_prime_cyclic_dense_hittingSet`). |
| `Papers/arxiv_2606_02541/LocalLemma.lean` | Section 3: hypergraph dependency-degree bound on `Hypergraph.maxDegree` (`card_outNeighborFinsetIn_edges_le`), symmetric Lovász Local Lemma $s$-subset discrepancy coloring (`hypergraph_lll_coloring`), finite abelian group $k$-AP hypergraphs and discrepancy colorings (`apHypergraph`, `abelianGroup_lll_coloring`, `abelianGroup_lll_twoColor`), plus repaired base-$2$/dyadic forms and `ZMod p` counterexamples (`abelianGroup_lll_twoColor_baseTwo`, `abelianGroup_lll_twoColor_small_delta`, `abelianGroup_lll_twoColor_dyadic`, `exists_zmod_prime_counterexample_lllcor2`). |
| `Papers/arxiv_2606_02541/ShiftedProduct.lean` | Section 4: simple product colorings (`simpleProductColoring`, `simpleProductColoring_no_mono_ap`) and random shifted product constructions (`shiftedProduct_discrepancy_coloring`, `shiftedProduct_setColoring_no_mono_ap`). |
| `Papers/arxiv_2606_02541/SuperExpBounds.lean` | Sections 1 & 5.1: parameter recurrences (`firstKeyEps`, `firstKeyDelta`), inductive three-coloring construction (`firstKey_threeColoring`), super-exponential three-color bound $w(k; 3) > 2^{k (\log^* k)/4}$ (`vanDerWaerden_three_gt_superexp`), and $\lim_{k \to \infty} w(k; r)^{1/k} = \infty$ for $r \ge 3$ (`tendsto_vanDerWaerden_rpow_inv_atTop`). |
| `Papers/arxiv_2606_02541/MasterPower.lean` | Section 5.2: master inductive shifted-product lower bound (`exists_zmod_kapFreeColoring_masterpower`, `lt_vanDerWaerden_of_masterpower`). |
| `Papers/arxiv_2606_02541/PowerBounds.lean` | Sections 1, 1.1 & 5.2: polylogarithmic-color lower bounds (`vanDerWaerden_ge_of_log_pow`, `vanDerWaerden_ge_rpow_of_log_rpow`), canonical van der Waerden lower bounds (`canonicalVanDerWaerden_ge_rpow_eventually`, `canonicalVanDerWaerden_ge_rpow_o_one`), and the Erdős–Graham limit $H(k)^{1/k}/k \to \infty$ (`tendsto_canonicalVanDerWaerden_rpow_inv_div_atTop`). |
| `Papers/arxiv_2606_02541/ProductBounds.lean` | Section 6: cyclic colorings from interval colorings (`exists_zmod_kapFreeColoring_of_le_two_mul_vdw`), multiplicative bound $w(k; 4 r_1 r_2) \ge w(k; r_1) w(k; r_2)$ (`vanDerWaerden_product_ge`), iterated-logarithm bounds (`vanDerWaerden_ge_rpow_logStar`, `canonicalVanDerWaerden_ge_rpow_logStar`), and concrete non-constant cyclic witnesses. |
