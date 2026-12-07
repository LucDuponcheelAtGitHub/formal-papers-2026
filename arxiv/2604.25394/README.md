# Congruences via Partitions with Exactly Two Part Sizes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *Congruences via Partitions with Exactly Two Part Sizes* (`arXiv:2604.25394`, `partsat_2.tex`).

## Source & Attribution

- **Title**: *Congruences via Partitions with Exactly Two Part Sizes*
- **Author(s)**: Sittinon Jirattikansakul, Teeradej Kittipassorn, Kraiwich Kongsiri, Nitipon Moonwichit, Kirati Sriamorn
- **Copyright**: Copyright © 2026 Sittinon Jirattikansakul, Teeradej Kittipassorn, Kraiwich Kongsiri, Nitipon Moonwichit, Kirati Sriamorn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25394 (`arXiv:2604.25394v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, corollary, and concrete example in `partsat_2.tex` (Sections 1–4 and the $16n + 6$ / $8n + 6$ congruences of Section 5) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external assumptions.

In particular:
- **Keith (2017) & Theorem 1**: Both Keith's congruence $\nu_2(An + B) \equiv 0 \pmod 4$ (`keith_nu_two_mod_four`) and the main divisor-sum congruence $\sum_{1 \le k < \sqrt{An + B}} \sigma_0(An + B - k^2) \equiv 0 \pmod 4$ (`thm_sat`) for $(A, B) \in \{(16, 14), (36, 30), (72, 42), (196, 70), (252, 114)\}$ are proved unconditionally. Specifically, `Nat.four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two` (`PaperLib.NumberTheory.Zsqrtd.TwoSquareCounting`) establishes $4 \mid \sum_{1 \le k < \sqrt{N}} \sigma_0(N - k^2)$ for every $N \equiv 2 \pmod 4$ that is not a sum of two squares via Jacobi's two-square representation formula on Gaussian integers, and combining this with Theorem 4 (`doublecount`) and $8 \mid \sigma_1(An + B)$ yields Keith's congruence unconditionally as well.
- **Section 5 Conjectures**: The $16n + 6$ conjecture (Conjecture 7 in the paper's shared counter, together with $8n + 6$) is proved unconditionally as `sum_sigma_zero_sub_sq_sixteen_mul_add_six` and `sum_sigma_zero_sub_sq_eight_mul_add_six`. The necessity conjecture (Conjecture 8) is formalized as the open proposition `ConjectureTwo : Prop`.

## Module Structure & Source Correspondence

All paper-specific declarations are namespaced inside `Papers.arxiv_2604_25394`.

| Module | Paper sections | Key declarations |
|:--- |:--- |:--- |
| `PaperLib.NumberTheory.Zsqrtd.TwoSquareCounting` | Supporting theory | `GaussianInt.card_normShellFinset_eq_four_mul`, `Nat.odd_sigma_zero_iff`, `Nat.half_sigma_zero_modEq_two_of_mod_four_eq_one`, `Nat.four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two` |
| `Papers.arxiv_2604_25394.Partitions` | Sections 1–2 | `nu`, `nu_four_two`, `nu_four_three`, `onePartSize_iff`, `twoPartSizes_iff`, `two_mul_nu_two_add_sigma_one`, `two_mul_nu_two_eq_int`, `Rectangle`, `Rectangle.glueYoungDiagram`, `young12`, `young19`, `twoPartPartitions_equiv_distinctCols_sym2` |
| `Papers.arxiv_2604_25394.MultisetCounting` | Sections 1, 3 | `IsSumTwoSquares`, `canonicalPairs`, `multisetA`, `setB`, `setC`, `setD`, `setE`, `count_multisetA_of_not_isSumTwoSquares`, `card_multisetA_six`, `card_multisetA_eq_add_sets` (Lemma 5), `sizeBCDE` (Lemma 6), `doublecount` (Theorem 4), `doublecount_macMahon`, `hooley_sum_eq` |
| `Papers.arxiv_2604_25394.Congruences` | Sections 1, 3–5 | `keithPairs`, `not_isSumTwoSquares_of_mem_keithPairs`, `eight_dvd_sigma_one_of_mem_keithPairs`, `thm_sat` (Theorem 1), `keith_nu_two_mod_four`, `corolldiv2` (Corollary 2), `corolldiv3` (Corollary 3), `sum_sigma_zero_sub_sq_eight_mul_add_six`, `sum_sigma_zero_sub_sq_sixteen_mul_add_six` (Conjecture 7), `ConjectureTwo` (Conjecture 8) |
| `Papers.arxiv_2604_25394` | Umbrella | Re-exports `Partitions`, `MultisetCounting`, and `Congruences` |
