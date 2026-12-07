# The Area Asymptotics of $(sn,n)$-Dyck Paths (`arXiv:2610.07671v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Evan Conway and James Harbour, *The Area Asymptotics of $(sn,n)$-Dyck Paths* (`arXiv:2610.07671v1`).

## Source & Attribution

- **Title**: *The Area Asymptotics of $(sn,n)$-Dyck Paths*
- **Author(s)**: Evan Conway, James Harbour
- **Copyright**: Copyright © 2026 Evan Conway, James Harbour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07671 (`arXiv:2610.07671v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

All definitions, propositions, lemmas, theorems, corollaries, and small-parameter examples from Sections 1–6 of `paper.tex` (`arXiv:2610.07671v1`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

1. **$(sn,n)$-Dyck paths, 2D Lebesgue planar area, and first-touchpoint decomposition** (`Papers.arxiv_2610_07671.Defs`, `Papers.arxiv_2610_07671.Examples`):
   - `FussDyckPath s n` models lattice walks in $\mathbb{N} \times \mathbb{N}$ from $(0,0)$ to $(sn,n)$ with steps $(1,0)$ or $(0,1)$ staying weakly below $x = sy$, together with the $s = 1$ specialization `SquareDyckPath n` and the equivalence `FussDyckPath.vertXEquiv` with monotone bounded vertical-step abscissa tuples.
   - `FussDyckPath.area` defines the genuine two-dimensional Lebesgue measure (`MeasureTheory.volume`) of the planar region `FussDyckPath.areaRegion` bounded between the polygonal path trace and the diagonal $x = sy$, proved equal to $\sum_{r=0}^{n-1} (x_r - s(r + \tfrac{1}{2}))$ (`FussDyckPath.area_eq_sum_vertX`) and linked to full unit-square counts by `area_sub_half_eq_fullSquares`.
   - `firstTouchpointEquiv` and `area_eq_firstTouchpoint` formalize the $(n+1, n+1)$ first-touchpoint bijection $D_{n+1} \simeq \bigsqcup_{k=0}^{n} D_k \times D_{n-k}$ and the area identity $\mathrm{area}(P) = (k + \tfrac{1}{2}) + \mathrm{area}(P_2) + \mathrm{area}(P_4)$ (Figure 1).
   - `Examples.lean` verifies the five $(3,3)$-Dyck paths (areas $3/2, 5/2, 5/2, 7/2, 9/2$, total area $29/2$) and the three $(4,2)$-Dyck paths (areas $2, 3, 4$, total area $9$).
2. **Last-touchpoint decomposition along shifted lines and recursive area formula** (`Papers.arxiv_2610_07671.TouchpointDecomp`):
   - Defines the $s$ shifted lines $L_i = \{(x,y) : x = sy + i\}$, last-touchpoint heights $y_0 \le \dots \le y_{s-1}$, and distance vectors $(d_0, \dots, d_s)$ summing to $n$.
   - Proves the type bijection `lastTouchpointTypeEquiv` ($\{P \in D^s_{n+1} : \mathrm{dist}(P) = d\} \simeq \prod_{l=0}^{s} D^s_{d_l}$), type count `card_fussDyckPath_of_type`, total enumeration `card_fussDyckPath` ($\lvert D^s_n \rvert = F^s_n$), area decomposition `area_eq_lastTouchpoint`, weighted type sum convolution `sum_piAntidiag_prod_fussCatalan_mul`, and recursive total area formula `fussDyckTotalArea_succ`.
3. **Generating functions and exact total area formula** (`Papers.arxiv_2610_07671.ExactArea`):
   - Derives the generating-function identities $(1 - z F(z)^s) F(z) = 1$, $(1 - (s+1)z F(z)^s) F'(z) = F(z)^{s+1}$, $A(z) = \frac{1}{2} s z F'(z)(F(z) + s z F'(z)) = \frac{1}{2}(G(z) - F(z))G(z)$, and the convolution $[F(z)G(z)]_n = \binom{(s+1)n+1}{n}$ in `PowerSeries ℝ`.
   - Proves Theorem 4.1 (`fussDyckTotalArea_eq`):
     $$A^s_n = \frac{1}{2}\left(\sum_{k=0}^{n} \binom{(s+1)k}{k} \binom{(s+1)(n-k)}{n-k} - \binom{(s+1)n+1}{n}\right)$$
     for all $n \ge 0$, $s \ge 1$, and its $s = 1$ specialization $A^1_n = \frac{1}{2}(4^n - \binom{2n+1}{n})$ (`fussDyckTotalArea_one_eq`).
4. **Large-$n$ bounds and asymptotics (including Kotesovec's conjecture)** (`Papers.arxiv_2610_07671.BinomialBounds`, `Papers.arxiv_2610_07671.Asymptotics`):
   - Proves Stănică's non-asymptotic binomial bounds (`stanica_choose_bounds`), convexity of $x^{-p}(n-x)^{-q}$ on $(0,n)$, exact beta-type integrals, and Hermite–Hadamard upper and lower bounds on $\sum_{k=0}^n \binom{(s+1)k}{k}\binom{(s+1)(n-k)}{n-k}$ (`sum_choose_mul_choose_lt`, `sum_choose_mul_choose_gt`), confirming Kotesovec's asymptotic formula (`isEquivalent_sum_choose_mul_choose`, `isEquivalent_sum_choose_mul_choose_kotesovec`).
   - Proves explicit bounds and large-$n$ asymptotics for total area (`fussDyckTotalArea_bounds_n`, `isEquivalent_fussDyckTotalArea_n`) and average area (`fussDyckAvgArea_bounds_n`, `isEquivalent_fussDyckAvgArea_n`, `isEquivalent_fussDyckAvgArea_one_n`).
5. **Large-$s$ bounds, Ramanujan's $Q$-function, and fixed-$n$ asymptotics** (`Papers.arxiv_2610_07671.RamanujanQ`, `Papers.arxiv_2610_07671.Asymptotics`):
   - Proves the elementary polynomial bounds $s^n \frac{n^n}{n!} \le \binom{(s+1)n}{n} \le (s+1)^n \frac{n^n}{n!}$, Gould's Identity 1.124 (`sum_pow_mul_pow_div_factorial_mul_factorial`), large-$s$ convolution bounds (`sum_choose_mul_choose_bounds_s`), and Ramanujan's $Q$-function identity $Q(n) + 1 = \frac{n!}{n^n}\sum_{j=0}^{n}\frac{n^j}{j!}$ (`ramanujanQ_add_one`).
   - Proves large-$s$ bounds and fixed-$n$ asymptotics for total area (`fussDyckTotalArea_bounds_s`, `isEquivalent_fussDyckTotalArea_s`) and average area (`fussDyckAvgArea_bounds_s`, `isEquivalent_fussDyckAvgArea_s`).

## Module & Source Correspondence

| Source Reference (`paper.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2 (Definitions & full-square remark) | `Papers.arxiv_2610_07671.Defs` | `FussDyckPath`, `SquareDyckPath`, `FussDyckPath.area`, `area_sub_half_eq_fullSquares`, `fussDyckTotalArea`, `fussDyckAvgArea` |
| Section 2.1–2.2 (Examples for $(3,3)$ and $(4,2)$) | `Papers.arxiv_2610_07671.Examples` | `area_squareDyckPath_three_examples`, `card_squareDyckPath_three`, `fussDyckTotalArea_one_three`, `area_fussDyckPath_two_two_examples`, `card_fussDyckPath_two_two`, `fussDyckTotalArea_two_two` |
| Section 2.3 | `Papers.arxiv_2610_07671.Defs` | `FussDyckPath.IsTouchpoint`, `firstTouchpointIdx`, `firstTouchpointEquiv`, `area_eq_firstTouchpoint` |
| Section 3.1 | `Papers.arxiv_2610_07671.TouchpointDecomp` | `onShiftedLine`, `lastTouchpointY`, `pathType`, `pathDistances`, `lastTouchpointTypeEquiv`, `card_fussDyckPath_of_type`, `card_fussDyckPath` |
| Section 3.2 | `Papers.arxiv_2610_07671.TouchpointDecomp` | `area_eq_lastTouchpoint`, `sum_piAntidiag_prod_fussCatalan_mul`, `fussDyckTotalArea_succ` |
| Section 4.1–4.2 (`\label{thm:exact_area}`, $s=1$ remark) | `Papers.arxiv_2610_07671.ExactArea` | `fussDyckAreaSeries_eq_functional`, `fussDyckAreaSeries_eq_half_sub_mul`, `coeff_fussCatalanRealSeries_mul_centralFussChooseSeries`, `fussDyckTotalArea_eq`, `fussDyckTotalArea_one_eq` |
| Section 5.1–5.2 | `Papers.arxiv_2610_07671.BinomialBounds` | `stanica_choose_bounds`, `convexOn_Ioo_rpow_neg_mul_sub_rpow_neg`, `integral_inv_sqrt_mul_sub`, `integral_inv_mul_sub_mul_sqrt_mul_sub`, `sum_choose_mul_choose_lt`, `sum_choose_mul_choose_gt`, `isEquivalent_sum_choose_mul_choose`, `isEquivalent_sum_choose_mul_choose_kotesovec` |
| Section 5.3 | `Papers.arxiv_2610_07671.Asymptotics` | `fussDyckTotalArea_bounds_n`, `isEquivalent_fussDyckTotalArea_n`, `fussDyckAvgArea_bounds_n`, `isEquivalent_fussDyckAvgArea_n`, `isEquivalent_fussDyckAvgArea_one_n` |
| Section 6.1–6.2 | `Papers.arxiv_2610_07671.RamanujanQ` | `choose_succ_mul_elementary_bounds`, `isEquivalent_choose_succ_mul`, `sum_pow_mul_pow_div_factorial_mul_factorial`, `sum_choose_mul_choose_bounds_s`, `ramanujanQ`, `ramanujanQ_add_one` |
| Section 6.2–6.3 | `Papers.arxiv_2610_07671.Asymptotics` | `fussDyckTotalArea_bounds_s`, `isEquivalent_fussDyckTotalArea_s`, `fussDyckAvgArea_bounds_s`, `isEquivalent_fussDyckAvgArea_s` |
