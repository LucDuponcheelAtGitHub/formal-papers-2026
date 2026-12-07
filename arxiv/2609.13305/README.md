# Rationality and Quasipolynomiality of Restricted Rectangle Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Mubin Shaikh
- **Source**: *Rationality and Quasipolynomiality of Restricted Rectangle Partitions*, `arXiv:2609.13305v1` (`rectangle_partition_quasipolynomial.tex`)
- **Entrypoint**: `Papers/arxiv_2609_13305.lean` (`namespace Papers.arxiv_2609_13305`)

## Source & Attribution

- **Title**: *Rationality and Quasipolynomiality of Restricted Rectangle Partitions*
- **Author(s)**: Mubin Shaikh
- **Copyright**: Copyright © 2026 Mubin Shaikh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13305v1 (`arXiv:2609.13305v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory contains a complete, unconditional formalization of `arXiv:2609.13305v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or unproven conjecture hypotheses are used.

All mathematical definitions, lemmas, equations, elementary bounds, and theorems in Sections 1–4 of the paper are formalized on genuine planar lattice tilings (`Finpartition (Combinatorics.Grid.rectBoard n 2)` using `Combinatorics.Grid.RectTile`), formal power series (`PowerSeries ℤ`, `PowerSeries ℚ`, and `PowerSeries.WithPiTopology`), and polynomials (`Polynomial ℤ`, `Polynomial ℚ`). Section 5 of the paper consists solely of expository remarks regarding prior literature and an auxiliary diagnostic script that is not part of the mathematical proof.

## Mathematical Summary

For a fixed integer $k \ge 1$ and width $n \ge 0$, let $f_k(n)$ (`rectPartCount k n`) denote the number of multisets of $1 \times j$ bars ($1 \le j \le k$, allowing $90^\circ$ rotations so horizontal and vertical orientations share a single block type, and identifying distinct geometric tilings with the same multiset of bar lengths) that tile a $2 \times n$ rectangle, with $f_k(0) = 1$. Establishing Conjecture 5.10 of Gajdzica, Visser, and Zakarczemny, the formalization proves:

1. **Dickson's lemma and upper-set rational series** (`UpperSetSeries.lean`): Every subset $U \subseteq \mathbb{N}^d$ has finitely many coordinatewise minimal elements $M$, every upward-closed subset satisfies $U = \bigcup_{a \in M} (a + \mathbb{N}^d)$, and for positive integer weights $w = (w_1, \dots, w_d)$, finite inclusion–exclusion yields
   $$\left(\prod_{j=1}^d (1 - X^{w_j})\right) \sum_{u \in U} X^{w \cdot u} = \sum_{\varnothing \ne S \subseteq M} (-1)^{|S|+1} X^{w \cdot \bigvee S} \in \mathbb{Z}[X].$$
2. **Two-bar slab closure and parity slices** (`SlabTiling.lean`): Encoding bar multisets by multiplicity vectors $m \in \mathbb{N}^k$, appending two horizontal $1 \times j$ bars to a tiling of $2 \times n$ produces a tiling of $2 \times (n + j)$, so $m \in \mathcal{F}_k \implies m + 2 e_j \in \mathcal{F}_k$. Consequently each parity slice $U_\varepsilon = \{u \in \mathbb{N}^k : \varepsilon + 2u \in \mathcal{F}_k\}$ ($\varepsilon \in E_k$) is upward closed.
3. **Rational generating function, binomial formula, and exact quasipolynomiality** (`MainTheorem.lean`): Summing over the finitely many even-area parity vectors $\varepsilon \in E_k$ gives an explicit polynomial $P_k(X) \in \mathbb{Z}[X]$ such that
   $$\sum_{n \ge 0} f_k(n) X^n = \frac{P_k(X)}{\prod_{j=1}^k (1 - X^j)},$$
   whence every reduced denominator over $\mathbb{Z}[X]$ or $\mathbb{Q}[X]$ divides $\prod_{j=1}^k (1 - X^j)$. Expanding over $(1 - X^L)^k$ for $L = \mathrm{lcm}(1, \dots, k)$ yields the exact binomial formula for $n \ge D \ge \deg B_k$, and combining it with the elementary bounds $(\lfloor n / W \rfloor + 1)^{k-1} \le f_k(n) \le (2n + 1)^{k-1}$ ($W = \sum_{j=2}^k j$ for $k \ge 2$, and $f_1(n) = 1$) proves that $f_k(n)$ is eventually quasipolynomial of exact degree $k - 1$ (on every residue class) with minimal eventual quasiperiod dividing $\mathrm{lcm}(1, \dots, k)$.

## Section-to-Module Mapping

| Paper Section & Results | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| Section 1 (Theorem 1, Equation (1)) | `SlabTiling.lean`, `MainTheorem.lean` | `barTileSet`, `IsFeasibleBarMultiset`, `rectPartCount`, `rectPartGenSeries`, `rectPartDenomPoly`, `exists_int_poly_rectPartGenSeries`, `dvd_rectPartDenomPoly_of_isRelPrime`, `dvd_map_rectPartDenomPoly_of_isCoprime`, `EventuallyIsQuasiPolynomialOfPeriodAndDegree`, `rectPartCount_rational_and_eventuallyQuasiPolynomial`, `mk_sub_rectPartGenSeries_of_eq_pos`, `rational_and_eventuallyQuasiPolynomial_of_eq_pos` |
| Section 2 (Lemma 2, Lemma 3, Equation (2)) | `UpperSetSeries.lean` | `minimalVecs`, `finite_minimalVecs`, `minimalVecsFinset`, `upperCone`, `eq_biUnion_upperCone_minimalVecsFinset`, `dotWeight`, `finite_weightFiber`, `upperSetSeries`, `hasSum_X_pow_dotWeight`, `tsum_X_pow_dotWeight_eq_upperSetSeries`, `vecSup`, `iInter_upperCone_eq_upperCone_vecSup`, `weightDenomPoly`, `upperSetNumerator`, `coe_weightDenomPoly_mul_upperSetSeries`, `upperSetSeries_eq_mul_invOfUnit`, `map_rat_upperSetSeries_eq_mul_inv`, `exists_int_poly_upperSetSeries` |
| Section 3 (Equation (3)) | `SlabTiling.lean`, `MainTheorem.lean` | `barWeights`, `barArea`, `multisetOfVec`, `vecOfMultiset`, `feasibleVecs`, `feasibleVecsOfWidth`, `feasibleBarMultisetsEquivVecs`, `rectPartCount_eq_card_feasibleVecsOfWidth`, `slabAdd_mem_feasibleVecs`, `evenParityVecs`, `parityHalfArea`, `paritySlice`, `isUpperSet_paritySlice`, `rectPartGenSeries_eq_sum_evenParityVecs`, `coe_rectPartDenomPoly_mul_rectPartGenSeries` |
| Section 4 (Equation (4)) | `SlabTiling.lean`, `MainTheorem.lean` | `lcmPeriod`, `expandedNumPoly`, `rectPartDenomPoly_mul_geom_prod`, `one_sub_X_pow_lcmPeriod_mul_rectPartGenSeries`, `rectPartCount_eq_sum_mod_choose`, `rectPartCount_one`, `tailWeightSum`, `rectPartCount_lower_bound`, `rectPartCount_upper_bound`, `exists_constituents_lcmPeriod_degree_eq`, `eventuallyIsQuasiPolynomialOfPeriodAndDegree_lcmPeriod`, `minEventualQuasiPeriod_rectPartCount_dvd_lcmPeriod`, `eventuallyIsQuasiPolynomialOfPeriodAndDegree_minPeriod` |
| Section 5 | — | Expository scope and literature remarks only |
