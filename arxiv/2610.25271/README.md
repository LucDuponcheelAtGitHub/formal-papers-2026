# Inverse Zero-Sum Problems of Erdős–Ginzburg–Ziv Constant: Property C and Property D Conjectures

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.25271` by Guoqing Wang and Xiangneng Zeng.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Inverse Zero-Sum Problems of Erdős--Ginzburg--Ziv constant: Property C and Property D conjectures*
- **Author(s)**: Guoqing Wang, Xiangneng Zeng
- **Copyright**: Copyright © 2026 Guoqing Wang, Xiangneng Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.25271 (`arXiv:2610.25271v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, conjecture statement, lemma, proposition, theorem, and corollary in `arXiv:2610.25271` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses. In particular, the cited positive results for powers of two—Harborth's evaluation $\mathsf{s}(C_{2^a}^r) = 2^r(2^a - 1) + 1$ (1973) and the Gao–Thangadurai inverse theorem establishing Property D for $C_{2^a}^r$ (2003)—are proved from scratch by dyadic induction on $a \ge 1$.

Sequences in the free abelian monoid $\mathcal{F}(G)$ over a finite additive abelian group $G$ are represented as `Multiset G`, the group exponent $\exp(G)$ is `AddMonoid.exponent G`, and the direct sum $C_n^r$ of $r$ cyclic groups of order $n$ is `Fin r → ZMod n`. All paper declarations reside in `namespace Papers.arxiv_2610_25271`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2610_25271`) |
|:--- |:--- |:--- |
| Section 1 & Section 2: Zero-sum sequences, $\mathsf{s}(G)$, $\eta(G)$, Conjectures A & B | `Papers/arxiv_2610_25271/Defs.lean` | `seqMult`, `seqSupport`, `seqErase`, `subseqSumSet`, `HasZeroSumSubseq`, `IsZeroSumSeq`, `IsMinimalZeroSumSeq`, `IsShortZeroSum`, `HasShortZeroSumSubseq`, `egzConstant`, `etaConstant`, `HasPropertyC`, `HasPropertyD`, `PropertyCConjecture`, `PropertyDConjecture`, `exponent_pi_zmod`, `egzConstant_zmod` |
| Section 1 (p. 3) & Section 3, Eq. (2) and Lemma 3.4: Zero-padding and translation-deletion | `Papers/arxiv_2610_25271/Defs.lean` | `hasZeroSumSubseq_exponent_add_replicate_zero_iff`, `etaConstant_le_egzConstant_sub_exponent_add_one`, `not_hasShortZeroSumSubseq_erase_zero_translate`, `int_le_etaConstant_of_seqMult_eq_exponent_sub_one`, `HasPropertyD.egzConstant_eq_etaConstant_add`, `HasPropertyD.hasPropertyC` |
| Section 1, Eq. (1) & Section 3, Lemmas 3.1–3.2 and Proposition 3.3: Cube lower bounds, parity obstructions, rank lifting, and $n = 2^a$ | `Papers/arxiv_2610_25271/PowerOfTwo.lean` | `two_pow_mul_pred_add_one_le_egzConstant`, `two_pow_pred_mul_pred_add_one_le_etaConstant`, `egzConstant_eq_of_hasPropertyD`, `etaConstant_eq_of_hasPropertyC`, `rankLiftSeq`, `exists_seq_card_two_pow_mul_of_not_hasZeroSumSubseq`, `egzConstant_and_hasPropertyD_of_eq_two_pow`, `etaConstant_and_hasPropertyC_of_eq_two_pow` |
| Section 3, Table 1 & Proposition 3.5: Eighteen-point CRT construction in $C_n^4$ | `Papers/arxiv_2610_25271/Construction.lean` | `highMultPairs`, `lowMultPairs`, `bVal`, `qCoord`, `tablePoint`, `constructionSeq`, `injOn_tablePoint`, `card_constructionSeq`, `exists_mem_seqMult_constructionSeq_eq_pred`, `not_hasZeroSumSubseq_constructionSeq` |
| Section 1, Theorem 1.1 & Section 3, Corollary 3.6: Even-exponent classifications, improved lower bounds, and disproof of Conjectures A & B | `Papers/arxiv_2610_25271/Main.lean` | `rankLiftedConstructionSeq`, `egzConstant_ge_of_eq_two_pow_mul_odd`, `hasPropertyD_iff_exists_eq_two_pow`, `etaConstant_ge_of_eq_two_pow_mul_odd`, `hasPropertyC_iff_exists_eq_two_pow`, `not_propertyDConjecture`, `not_propertyCConjecture`, `not_hasPropertyD_fin_four_zmod_six`, `not_hasPropertyC_fin_four_zmod_six`, `hasPropertyD_fin_four_zmod_four`, `hasPropertyC_fin_four_zmod_four` |
| Top-level re-export umbrella | `Papers/arxiv_2610_25271.lean` | Re-exports `Defs`, `PowerOfTwo`, `Construction`, and `Main` |
