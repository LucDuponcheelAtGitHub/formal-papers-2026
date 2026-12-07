# Minimal Asymptotic $g$-Adic Bases from Arbitrary Partitions (`arXiv:2610.23152v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Min Tang, *Minimal asymptotic $g$-adic bases from arbitrary partitions* (`arXiv:2610.23152v1`, dated 2026-10-16).

## Source & Attribution

- **Title**: Minimal asymptotic $g$-adic bases from arbitrary partitions
- **Author**: Min Tang (School of Mathematics and Statistics, Anhui Normal University, Wuhu 241002, P. R. China)
- **Source**: `arXiv:2610.23152v1` ([https://arxiv.org/abs/2610.23152v1](https://arxiv.org/abs/2610.23152v1)), `arXiv math.NT (2026)`, publication date `2026-10-16`
- **Copyright**: Copyright © 2026 Min Tang (retained by the author under the license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_23152.lean` and `Papers/arxiv_2610_23152/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `Tang261016.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Min Tang or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every formalized declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses.
- **Formalized Results**: All definitions in Section 1, the essential-sumset characterization of minimal asymptotic bases (Eq. (1.1)), Lemmas 2.1(a)–(c) and 2.2 (Eq. (2.1)) in Section 2, Theorem 1.1 and its Section 3 proof (Eqs. (3.1)–(3.11)), the sharpness counterexample in Remark 1.2 at $g = h = 3$ (proved directly from first principles via $3(A \setminus \{3\}) = [3, \infty)$), and Corollaries 1.3, 1.4 (Eq. (1.2)), and 1.5 in Sections 1 and 4 are formalized and proved in full, alongside concrete non-periodic (`lacunaryTwoPartition`) and periodic (`{n | n % h = i}`) witnesses.
- **Historical Survey Scope Note**: In Section 1 (lines 72–136), the unproved prior-literature survey statements Theorem A (Nathanson 1988), Theorem B (Tang–Ling 2022), and Theorem C (Sun–Cheng 2022), together with open Problems 1 and 2, are cited solely as background motivation and are not used in the paper's proofs (the thinness part of Theorem A for all bases $g \ge 2$ is established in `Nat.isThinAsymptoticAddBasisOfOrder_iUnion_gadicSet_mod`, and the block-base reindexing identity $A_g(\bigcup_{m \in V} [mt, (m + 1)t)) = A_{g^t}(V)$ is proved in `Nat.gadicSet_biUnion_Ico_eq_gadicSet_pow`).

## Section-to-Module Mapping

| Source Item | `Tang261016.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire preprint | `Papers.arxiv_2610_23152` | Re-exports `PaperLib.NumberTheory.AsymptoticBasis` and `Boundary`, `Density`, `Minimality`, `Quantitative` |
| Section 1 definitions & Eq. (1.1) | Lines 42–69, 173–176 | `PaperLib.NumberTheory.AsymptoticBasis.Basic`, `Radix` | `Set.posNatCount`, `Set.posRealCount`, `Set.unorderedAddRepCount`, `Set.essentialSumset`, `Set.IsAsymptoticAddBasisOfOrder`, `Set.IsMinimalAsymptoticAddBasisOfOrder`, `Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset`, `Set.IsThinAsymptoticAddBasisOfOrder`, `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder`, `Nat.radixDigit`, `Nat.gadicSet` |
| Lemma 2.1(a)–(c) | Lines 208–224 | `PaperLib.NumberTheory.AsymptoticBasis.Radix`, `Gadic` | `Nat.disjoint_gadicSet_of_disjoint`, `Nat.exists_posRealCount_gadicSet_bounds_of_isBigO`, `Nat.nsmul_iUnion_gadicSet_eq_Ici`, `Nat.isAsymptoticAddBasisOfOrder_iUnion_gadicSet` |
| Lemma 2.2 & Eq. (2.1) | Lines 226–294 | `PaperLib.NumberTheory.AsymptoticBasis.Radix` | `Nat.multiRadixCarry`, `Nat.multiRadixCarry_le`, `Nat.sum_radixDigit_add_multiRadixCarry` |
| Theorem 1.1 & Section 3 proof (Eqs. (3.1)–(3.11)) | Lines 143–149, 298–560 | `Papers.arxiv_2610_23152.Minimality` | `Papers.arxiv_2610_23152.exists_perm_eq_of_gadic_markers`, `Papers.arxiv_2610_23152.gadicMarkerSummand`, `Papers.arxiv_2610_23152.infinite_essentialSumset_inter_unorderedAddRepCount_eq_one`, `Papers.arxiv_2610_23152.isMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet`, `Papers.arxiv_2610_23152.isMinimalAsymptoticAddBasisOfOrder_and_infinite_unique_rep`, `Papers.arxiv_2610_23152.isMinimalAsymptoticAddBasisOfOrder_lacunaryTwoPartition` |
| Remark 1.2 | Lines 151–171 | `Papers.arxiv_2610_23152.Boundary` | `Papers.arxiv_2610_23152.boundaryPart`, `Papers.arxiv_2610_23152.nsmul_three_sdiff_three_boundaryPart`, `Papers.arxiv_2610_23152.essentialSumset_three_boundaryPart`, `Papers.arxiv_2610_23152.not_isMinimalAsymptoticAddBasisOfOrder_boundaryPart`, `Papers.arxiv_2610_23152.exists_partition_eq_base_not_isMinimalAsymptoticAddBasisOfOrder` |
| Corollary 1.3 & Section 4 proof (Eqs. (4.1)–(4.2)) | Lines 178–184, 564–721 | `Papers.arxiv_2610_23152.Density` | `Papers.arxiv_2610_23152.gadicFullMaxDigitSet`, `Papers.arxiv_2610_23152.unorderedAddRepCount_eq_one_of_mem_gadicFullMaxDigitSet`, `Papers.arxiv_2610_23152.tendsto_posRealCount_gadicFullMaxDigitSet_div`, `Papers.arxiv_2610_23152.unorderedAddRepCount_eq_one_and_tendsto_gadicFullMaxDigitSet` |
| Corollaries 1.4 (Eq. (1.2)) & 1.5 & Section 4 proofs | Lines 186–202, 725–814 | `Papers.arxiv_2610_23152.Quantitative` | `Papers.arxiv_2610_23152.exists_posNatCount_essentialSumset_pow_ge`, `Papers.arxiv_2610_23152.exists_posRealCount_essentialSumset_pow_ge`, `Papers.arxiv_2610_23152.exists_posRealCount_essentialSumset_ge_of_isBigO`, `Papers.arxiv_2610_23152.isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO`, `Papers.arxiv_2610_23152.balanced_gadicSet_bounds_and_isThin_and_isStronglyMinimal`, `Papers.arxiv_2610_23152.isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_mod` |

## Formalization Notes

- **Direct proof of Remark 1.2**: In Remark 1.2, the source paper invokes the criterion of Bai and Sun (2026) to conclude that $\bigcup_{i=1}^3 A_3(W_i)$ is not a minimal asymptotic basis of order $3$. The formalization proves this directly from first principles by showing $3(A \setminus \{3\}) = [3, \infty)$ (`nsmul_three_sdiff_three_boundaryPart`), hence $E_3 = \emptyset$.
- **Positive counting function convention**: Matching Section 1 of the paper, `Set.posNatCount` and `Set.posRealCount` count positive elements ($\ge 1$) not exceeding $x$. In Corollary 1.4, this matches the paper's identity $|W_i \cap [M, m)| = W_i(m - 1) - W_i(M - 1)$ for $M \ge 1$ verbatim.
- **Balanced-partition infinitude in Corollary 1.5**: Under the hypothesis $W_i(m) = m/h + O(1)$, each part $W_i$ is automatically infinite (`infinite_of_isBigO_posNatCount_sub`), so the balanced-partition theorems derive infinitude internally without requiring it as an extra hypothesis.
