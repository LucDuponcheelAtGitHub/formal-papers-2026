# Formalization of `arXiv:2609.29878`: Disproving Conjectures on the Davenport and Narkiewicz Constants

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Disproving Conjectures on the Davenport and Narkiewicz Constants*
- **Author(s)**: Guoqing Wang
- **Copyright**: Copyright © 2026 Guoqing Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29878v5 (`arXiv:2609.29878v5`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization establishes in Lean 4, completely and unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), every mathematical definition, conjecture, problem, lemma, proposition, theorem, corollary, example, and formalizable remark in Guoqing Wang's preprint *Disproving Conjectures on the Davenport and Narkiewicz Constants* (`arXiv:2609.29878v5`, compiled November 2, 2026 TeX source `Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`, superseding `arXiv:2609.29878v2`–`v4`).

Specifically, the formalization proves:

1. **Refutation of the Gao–Geroldinger upper-bound conjecture (Conjecture 1)**: via both the explicit rank $\ge 8$ family $G_{m,r} = C_m^{r-5} \oplus C_{2m}^4 \oplus C_{6m}$ with $\delta(G_{m,r}) \ge m$ (Theorem 3.1) and the explicit rank $\ge 5$ family $F_{m,r} = C_m^{r-4} \oplus C_{3m}^3 \oplus C_{6m}$ with $\delta(F_{m,r}) \ge m$ (Theorem 3.6).
2. **General lattice-quotient lifting construction (Theorem 3.3, Corollary 3.4, Example 3.5)**: lifting any generating zero-sum-free sequence $T$ of length $L$ over $A$ to a generating zero-sum-free sequence of length $m(L + k) - k$ over $A_{m,k} = C_m^{k-r} \oplus C_{mn_1} \oplus \cdots \oplus C_{mn_r}$ with $\delta(A_{m,k}) \ge m(L - d^*(A))$, instantiated on Baayen's group $C_2^4 \oplus C_6$.
3. **Least unbounded-excess rank (Problem 3.7, Proposition 3.8) and negative resolutions of rank-bound problems (Problem 1.1, Problem 6.1, Corollary 6.2)**: existence and bounds $3 \le r_0 \le 5$, upward monotonicity of unbounded excess in rank, $\sup_G \delta(G)/r(G) = \infty$ even in rank $5$, and the linear rank–exponent lower-bound family $H_{m,r}$ achieving $\delta(H_{m,r}) \ge \frac{\lfloor r/5 \rfloor}{6}\exp(H_{m,r}) \ge \frac{1}{54}r(H_{m,r})\exp(H_{m,r})$ (Proposition 6.3).
4. **Refutation of the Narkiewicz–Śliwa conjecture (Conjecture 2, Corollary 4.1)**: the implication from the Narkiewicz–Śliwa conjecture to the Gao–Geroldinger conjecture, the quantitative lower bound $\mathsf{N}_1(F_{m,r}) - d^*(F_{m,r}) - r(F_{m,r}) \ge m - r + 1$, unboundedness and counterexamples in every fixed rank $r \ge 5$, and `¬ NarkiewiczSliwaConjecture`.
5. **Refutation of Girard's cross-number conjecture (Conjecture 4, Theorem 5.1, Remark 5.2)**: construction of zero-sum-free sequences $S$ in every fixed rank $r \ge 6$ with $|S| = d^*(G)$ and arbitrarily large cross number $\mathsf{k}(S) > M$, plus threshold-free unboundedness above $d^*(G) + L$.
6. **Unconditional uniform upper bound $D(G) \le \frac{16}{5}r(G)\exp(G)$ (Theorem 6.6)**: augmentation ideal nilpotence (Lemma 6.10), character product injection (Lemma 6.11), uniform root-of-unity probabilistic representation, Sylow–Hall splitting, explicit Chebyshev $\psi$-function bounds (Lemma 6.7, Lemma 6.9), the $3.21\,r(G)\exp(G)$ remark bound, the combined van Emde Boas–Kruyswijk minimum bound, and the unconditional bound $D(G) \le \lfloor \frac{16}{5}r(G)\exp(G) \rfloor \le \frac{16}{5}r(G)\exp(G)$ for every nontrivial finite abelian group $G$.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjectures and open problems (`GaoGeroldingerConjecture`, `NarkiewiczSliwaConjecture`, `RankBoundProblem`, `LinearRankBoundProblem`, `EmdeBoasKruyswijkConjecture`, `GirardConjecture`, `HasFiniteLiuSupremum`) are formalized as `Prop` definitions in `Papers.arxiv_2609_29878` (`Conjectures.lean`); five (`GaoGeroldingerConjecture`, `NarkiewiczSliwaConjecture`, `RankBoundProblem`, `LinearRankBoundProblem`, `GirardConjecture`) as well as `HasFiniteLiuSupremum` are unconditionally refuted (`¬ ...`) under standard Lean axioms, and `EmdeBoasKruyswijkConjecture` is stated as a standalone `Prop` definition without being assumed as a hypothesis.

## Formalization Notes

None.

## Section-to-Module Mapping

- **Root export module**: `Papers/arxiv-2609.29878.lean` (exports all eighteen paper modules under `Papers.arxiv_2609_29878`).
- **Sections 1–2 (Conjectures, open problems, and zero-sum invariants)**:
  - `Papers/arxiv-2609.29878/Conjectures.lean`: formal statements of `GaoGeroldingerConjecture` (Conjecture 1), `NarkiewiczSliwaConjecture` (Conjecture 2), `RankBoundProblem` and `LinearRankBoundProblem` (Problem 1.1), `EmdeBoasKruyswijkConjecture` (Conjecture 3), `GirardConjecture` (Conjecture 4), and `liuSupremum` / `HasFiniteLiuSupremum` (Problem 6.1), plus invariant-factor and zero-sum-free padding lemmas.
  - Shared `PaperLib` carriers used throughout: `PaperLib.GroupTheory.FiniteAbelian.{Davenport, InvariantFactors, Olson, DavenportRankTwo, ZeroSumInvariants, VanEmdeBoas}` (defining $D(G)$, $d(G)$, $D^*(G)$, $d^*(G)$, $\delta(G)$, invariant factors, minimal generator rank $r(G)$, cross numbers $\mathsf{k}(S)$ and $\mathsf{k}(G)$, labeled factorizations $\mathsf{Z}(\tau(B))$, Narkiewicz constants $\mathsf{N}_k(G)$, exactness $D(G) = D^*(G)$ for $r(G) \le 2$, and the van Emde Boas–Kruyswijk upper bound).
- **Section 3.1 (Explicit rank $\ge 8$ counterexample family)**:
  - `Papers/arxiv-2609.29878/RankEightFamily.lean`: `binaryOmega` and `card_eq_four_of_subset_binaryOmega_sum_zero` (Lemma 3.2), `WangGroupG` and `davenportExcess_wangGroupG` (Theorem 3.1), and `not_gaoGeroldingerConjecture`.
- **Section 3.2 (Lifting construction, rank $\ge 5$ family, and least unbounded rank)**:
  - `Papers/arxiv-2609.29878/LiftingConstruction.lean`: `LiftedGroup`, `exists_liftedGroup_zeroSumFree`, and `davenportExcess_liftedGroup` (Theorem 3.3), `exists_rank_eq_and_lt_davenportExcess_of_pos` (Corollary 3.4), and `davenportExcess_liftedGroup_baayen` and `invariantFactors_liftedGroup_baayen` (Example 3.5).
  - `Papers/arxiv-2609.29878/RankFiveBounds.lean`: `WangGroupF` and `davenportExcess_wangGroupF` (Theorem 3.6), `leastUnboundedExcessRank`, `three_le_leastUnboundedExcessRank`, `leastUnboundedExcessRank_le_five`, and `unbounded_davenportExcess_of_ge_leastUnboundedExcessRank` (Problem 3.7, Proposition 3.8).
- **Sections 4–5 (Disproofs of the Narkiewicz–Śliwa and Girard conjectures)**:
  - `Papers/arxiv-2609.29878/NarkiewiczAndCrossNumber.lean`: `narkiewiczSliwaConjecture_imp_gaoGeroldingerConjecture`, `narkiewiczConstant_one_wangGroupF_ge`, `unbounded_narkiewiczConstant_sub_of_rank_ge_five`, `exists_rank_eq_and_narkiewiczConstant_one_ne_sum`, and `not_narkiewiczSliwaConjecture` (Corollary 4.1); `exists_isZeroSumFreeSeq_card_eq_and_lt_crossNumber` and `not_girardConjecture` (Theorem 5.1); `exists_isZeroSumFreeSeq_excess_gt_and_lt_crossNumber` and `not_exists_crossNumber_threshold_bound` (Remark 5.2).
- **Section 6 (Lower and upper bounds in terms of rank and exponent)**:
  - `Papers/arxiv-2609.29878/RankFiveBounds.lean`: `unbounded_davenportExcess_of_rank_ge_five`, `not_rankBoundProblem`, `not_linearRankBoundProblem`, `unbounded_davenportExcess_div_rank_five`, `not_hasFiniteLiuSupremum`, `liuSupremum_eq_top`, `rankDavenportExcessSupremum_eq_top`, and `rankFiveLiuSupremum_eq_top` (Corollary 6.2, Problem 6.1); `WangGroupH`, `davenportExcess_wangGroupH`, `exists_infinite_rank_exponent_lower_bound`, and `exists_infinite_rank_exponent_div_54_lower_bound` (Proposition 6.3).
  - `Papers/arxiv-2609.29878/GroupAlgebraProb.lean`: `augmentationIdeal_pow_davenportConstant_eq_bot` (Lemma 6.10), `characterProductAlgHom_injective` (Lemma 6.11), `uniform_expectation_neg_matchCount`, `prob_matchCount_le_bound`, `exists_roots_all_matchCount_ge`, `not_isZeroSumFree_of_exists_matchCount_ge`, `exists_sylow_hall_splitting`, `davenportConstant_le_of_psi_bound`, and `davenportConstant_le_of_psi_numerical_bound`.
  - `Papers/arxiv-2609.29878/ChebyshevInterval.lean`, `Papers/arxiv-2609.29878/ChebyshevTableCore.lean`, `Papers/arxiv-2609.29878/ChebyshevTable.lean`, `Papers/arxiv-2609.29878/ChebyshevTableP2.lean`..`ChebyshevTableP8.lean`, & `Papers/arxiv-2609.29878/ChebyshevTableUpper.lean`: finite certified upper-bound tables for $\psi(x)$ on $[2, 458752)$ (`psi_lt_min_rosser_schoenfeld_of_lt_bound`).
  - `Papers/arxiv-2609.29878/RankExponentBound.lean`: `psi_nat_eq_log_lcmUpto`, `psi_lt_rosser_schoenfeld_first`, and `psi_lt_min_rosser_schoenfeld` (Lemma 6.7), `psi_lt_linear_log_bound` (Lemma 6.9), `davenportConstant_le_321_div_100_mul_rank_mul_exponent`, `davenportConstant_le_rank_mul_exponent` and `davenportConstant_le_floor_rank_mul_exponent` (Theorem 6.6), `davenportConstant_le_exponent_mul_min_log_rank`, and `davenportExcess_le_iff_davenportConstant_pi_zmod_le`.
