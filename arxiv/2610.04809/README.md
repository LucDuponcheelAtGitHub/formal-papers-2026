# Formalization of Pan–Skandera–Wang (`arXiv:2610.04809v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and Bruhat-Increasing Bijections*
- **Author(s)**: Sihong Pan, Mark Skandera, Jiayuan Wang
- **Copyright**: Copyright © 2026 Sihong Pan, Mark Skandera, Jiayuan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04809 (`arXiv:2610.04809v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical content of Sihong Pan, Mark Skandera, and Jiayuan Wang, *From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and Bruhat-Increasing Bijections* (`arXiv:2610.04809v2`, `main.tex`, 2026-10-08, `math.CO`), covering Sections 2–9 and Conjecture 10.1 (`ThreeBlockModThreeConjecture`, formalized strictly as a `Prop` predicate rather than an axiom).

- **Proofs & External Theorems**: Every theorem and example is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms. The cited Drake–Gerrish–Skandera Bruhat pairing theorem (Theorem 7.1), Ehresmann–Björner–Brenti tableau criterion (Theorem 7.23), and rank-matrix criterion (Theorem 8.6) are proved unconditionally in `PaperLib.Analysis.TotalPositivity.BruhatPairing`, `PaperLib.GroupTheory.Perm.BruhatTableau`, and `Papers.arxiv_2610_04809.BalancedRank`.
- **Open Problems & Appendix**: In Section 10, Conjecture 10.1 is formalized as `Papers.arxiv_2610_04809.ThreeBlockModThreeConjecture : Prop` (open), and Problems 10.2–10.5 (`main.tex:6384-6430`) are open research questions. Section 11 (`main.tex:6436-6439`) links an external MATLAB script for testing balanced TNN examples and contains no formal mathematical claims.

## Architecture & Module Map

### Shared Library Foundations Used

- [`PaperLib.Combinatorics.Fishburn.IsoClass`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/Fishburn/IsoClass.lean): canonical `(2+2)`-free / `(3+1)`-free poset interfaces and Fishburn foundations.
- [`PaperLib.Analysis.Convex.Majorization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Convex/Majorization.lean): majorization order on real and integer vectors and discrete convexity tools.
- [`PaperLib.Combinatorics.Network.GesselViennot`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Network/GesselViennot.lean): directed planar networks and the Lindström–Gessel–Viennot determinant theorem.
- [`PaperLib.GroupTheory.Perm.Bruhat`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Perm/Bruhat.lean) & [`PaperLib.GroupTheory.Perm.BruhatTableau`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Perm/BruhatTableau.lean): Coxeter strong Bruhat order on `Equiv.Perm (Fin n)` and the tableau criterion.
- [`PaperLib.Analysis.TotalPositivity.BruhatPairing`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/TotalPositivity/BruhatPairing.lean): Drake–Gerrish–Skandera Bruhat pairing theorem (`Matrix.IsTotallyNonneg.prod_perm_le_of_bruhatLE`, `Matrix.rankStepMatrix`, `Matrix.bruhatLE_iff_forall_isTotallyNonneg_prod_le`).

### Paper Modules (`Papers/arxiv_2610_04809/`)

All declarations live strictly in `namespace Papers.arxiv_2610_04809` and are re-exported by [`Papers/arxiv_2610_04809.lean`](Papers/arxiv_2610_04809/).

| Module | Sections | Key Declarations |
| :--- | :--- | :--- |
| [`UnitIntervalOrder.lean`](Papers/arxiv_2610_04809/UnitIntervalOrder.lean) | §2 (part 1) | `IsAntiAdjUIO`, `IsAntiAdjUIO.isTotallyNonneg`, `IsUnitIntervalOrder`, `arScore`, `IsARLabeling`, `exists_arLabeling`, `isMaxAntichain_posetInterval_iff_peak` |
| [`Majorization.lean`](Papers/arxiv_2610_04809/Majorization.lean) | §3 (part 1), §6 (part 1) | `natRobinHood`, `NatMajorizedBy`, `majorizedBy_iff_forall_convexOn_sum_le`, `nearlyEqualPart_prod_factorial_le`, `factorial_halves_mul_le`, `residueInterval`, `prod_factorial_residueInterval_le` |
| [`StarNetwork.lean`](Papers/arxiv_2610_04809/StarNetwork.lean) | §2 (part 2), §3 (part 2) | `PlanarNetwork`, `PlanarNetwork.simpleStar`, `PlanarNetwork.condComp`, `PlanarNetwork.PathFamily`, LGV determinant and permanent minor identities |
| [`DescendingStar.lean`](Papers/arxiv_2610_04809/DescendingStar.lean) | §2 (part 2) | `DescendingStarNetwork`, `pathMatrix_eq_one_iff_of_le`, `alphaComp`, `psiMap`, `posetToDSN`, `dsnToPoset`, `posetToDSN_dsnToPoset` (Proposition 2.11) |
| [`StarCounting.lean`](Papers/arxiv_2610_04809/StarCounting.lean) | §3 (part 2) | `intervalCardOn`, `starSize`, `starOverlap`, `DescendingStarNetwork.permanent_submatrix_mul_prod` (master path-family counting identity) |
| [`StarCorollaries.lean`](Papers/arxiv_2610_04809/StarCorollaries.lean) | §3 (part 2) | `card_pathFamily_univ_eq_div`, `card_pathFamily_even_odd_eq_div`, `eq_counting_top_bots_counterexample`, `card_pathFamily_prefix_mul_compl_eq_div`, `card_pathFamily_even_odd_le_prefix_of_unique`, `card_pathFamily_compl_singleton_eq_div` |
| [`StarMerge.lean`](Papers/arxiv_2610_04809/StarMerge.lean) | §4 | `permanent_submatrix_mul_compl_le`, `phiMerge`, `phiMerge_unique_cut`, `pathMatrix_le_phiMerge`, `card_pathFamily_prefix_mul_compl_phiMerge`, `example_phiMerge_ten` |
| [`UnitIntervalPerm.lean`](Papers/arxiv_2610_04809/UnitIntervalPerm.lean) | §§5–6, §10 | `IsAntiAdjUIO.permanent_even_odd_le_prefix` (Theorem 5.1), `IsAntiAdjUIO.permanent_even_odd_le_compl_singleton` (Theorem 5.2), `counterexampleM`, `counterexampleM_refutes_compl_singleton`, `residueFinset`, `IsAntiAdjUIO.prod_permanent_residueFinset_anti_succ` (Theorem 6.4), Corollaries 6.5–6.6, `example_chain_nine`, `ThreeBlockModThreeConjecture` |
| [`BruhatBijection.lean`](Papers/arxiv_2610_04809/BruhatBijection.lean) | §7 | `setAn`, `setTildeAn`, `setBn`, `ins`, `inss`, `mapRU`, `fMap`, `fTildeMap`, `fEquiv`, `fTildeEquiv`, `length_lt_fMap`, `not_fMap_bruhatLE` |
| [`BalancedParam.lean`](Papers/arxiv_2610_04809/BalancedParam.lean) | §8 (part 1) | `paramA`, `paramB`, `paramBcirc`, `insMin`, `insMax`, `paramF`, coordinate recursive properties `(D_k)` and `(E_{k+1})` |
| [`BalancedRank.lean`](Papers/arxiv_2610_04809/BalancedRank.lean) | §8 (part 2) | `rankFn`, `rankMatrix`, `bruhatLE_iff_rankFn_ge` (Theorem 8.6), `rankFn_paramB`, `rankFn_insMin`, `rankFn_insMax`, `rankFn_paramF_ge` |
| [`BalancedBruhat.lean`](Papers/arxiv_2610_04809/BalancedBruhat.lean) | §8 (part 3) | `rankFn_paramB_le_paramA_nw`, `rankFn_paramB_le_paramA_mixed`, `rankFn_add_eq_mapRU`, `bruhatLE_fMap`, `bruhatLE_fTildeMap`, `permanent_even_odd_le_balanced`, `example_balanced_permanent_four` |
| [`GeneralTNN.lean`](Papers/arxiv_2610_04809/GeneralTNN.lean) | §9 | `setAnh`, `fixedPrefixPerm`, `shiftPrefixPerm` ($\iota_\ell$), `gMap` ($g_{n,h}$), `gMap_bruhatLE`, `permanent_even_odd_le_prefix` (general-$h$ TNN theorem, §9), `example_unbalanced_permanent_five_one` |

## Formalization Notes

### Overlap Denominator Adjustment in Lemma 3.19 (`main.tex:2470-2478`, `arXiv:2610.04809v2`) and Corollary 3.20 (`main.tex:2502-2507`)

For a descending star network $F = F_{[c_1, d_1]} \bullet \cdots \bullet F_{[c_r, d_r]} \in \mathcal{D}_n$ of star sizes $m_t = d_t - c_t + 1$ and overlaps $k_t = \max(0, d_{t+1} - c_t + 1)$, suppose a unique star $p \in [r]$ intersects the cut $[h, h + 1]$ ($c_p \le h < h + 1 \le d_p$). Setting $I = [1, h]$ and $\bar I = [h + 1, n]$, the printed statement of Lemma 3.19 (`main.tex:2470-2478`) writes the denominator as $\prod_{t = 1}^{p - 1} k_t! \prod_{t = p + 1}^{r - 1} k_t!$, omitting the $p$-th overlap factorial $k_p!$ when $p < r$; the proof of Corollary 3.20 (`main.tex:2502-2507`) correspondingly omits $k_p!$ when splitting $\lfloor k_t / 2 \rfloor! \lceil k_t / 2 \rceil!$.

- **Counterexample (`Papers.arxiv_2610_04809.eq_counting_top_bots_counterexample`)**: On the paper's own $n = 10$ descending star network $F = F_{[8, 10]} \bullet F_{[3, 8]} \bullet F_{[1, 5]} \in \mathcal{D}_{10}$ with $h = 6$, star $p = 2$ is the unique star intersecting $[6, 7]$, with sizes $(3, 6, 5)$ and overlaps $(k_1, k_2) = (1, 3)$. The actual product is $|\Pi_{[1, 6], [1, 6]}(F)| \cdot |\Pi_{[7, 10], [7, 10]}(F)| = 4! \cdot 2! \cdot 3! \cdot 5! / (1! \cdot 3!) = 5760$, whereas omitting $k_2! = 3!$ gives $34560 \ne 5760$.
- **Sharp Repair (`StarCorollaries.lean`)**: Restoring all $r - 1$ overlap factorials $\prod_{t = 1}^{r - 1} k_t!$ (including $k_p!$ when $p < r$) yields the exact identity `Papers.arxiv_2610_04809.card_pathFamily_prefix_mul_compl_mul_prod` and `Papers.arxiv_2610_04809.card_pathFamily_prefix_mul_compl_eq_div`:
  $$
    |\Pi_{I, I}(F)| \cdot |\Pi_{\bar I, \bar I}(F)|
    = \frac{(h - c_p + 1)!(d_p - h)! \prod_{t \ne p} m_t!}{\prod_{t = 1}^{r - 1} k_t!}.
  $$
  In Corollary 3.20 (`Papers.arxiv_2610_04809.card_pathFamily_even_odd_le_prefix_of_unique`), pairing $k_t$ with $m_t$ for $1 \le t < p$, $m_p$ with $(h - c_p + 1)!(d_p - h)!$, and $k_t$ with $m_{t+1}$ for $p \le t \le r - 1$ (including $k_p$, via $k_t \le m_{t+1}$) proves Corollary 3.20 verbatim, and all downstream results (Theorem 5.1, Theorem 6.4, and Corollaries 6.5–6.6) follow unconditionally.
