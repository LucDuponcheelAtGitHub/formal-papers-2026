# On Minimal Collections of Sequences for Testing Continuity (`arXiv:2605.11397`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gyuhyun Lim, *"On minimal collections of sequences for testing continuity"*, `arXiv:2605.11397` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All 21 theorem-like statements (together with all definitions, remarks, and examples) in Sections 1–4 of Gyuhyun Lim's `arXiv:2605.11397v1` are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no substantive mathematical divergences or source discrepancies. Minor standard Lean conventions are used where appropriate: sequences are 0-indexed (`ℕ → X`, so prefix agreement in Definition 3.2 is `∀ k < n, T k = a k`), and standing hypotheses from Section 1 (such as `FrechetUrysohnAt X p` in Proposition 3.5) are stated explicitly on the corresponding theorems, alongside strictly more general versions (`puncturedPrefixSeqSet_mem_testSets_of_nonempty_witness` and `nonempty_rangeSeqFamily_of_nhdsKernel_eq`).

## Source & Attribution

- **Title**: *On minimal collections of sequences for testing continuity*
- **Author(s)**: Gyuhyun Lim
- **Copyright**: Copyright © 2026 Gyuhyun Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11397 (`arXiv:2605.11397v1`); arXiv math.CO, math.GN, math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 1–4 of `main.tex`, inside `namespace Papers.arxiv_2605_11397`:

- **Standing framework and sequential test sets**: Pointwise Fréchet–Urysohn (`FrechetUrysohnAt`), pointwise $T_1$ (`T1At`), non-isolated points (`NonIsolatedAt`), neighborhood kernels (`nhdsKernel`), convergent sequences `convergentSeqs`, discontinuous real-valued functions `discontinuousAtSet`, witnessing sequences `witnessSeqs`, the inclusion poset of test sets `testSets`, minimal test sets `IsMinimalTestSet`, and good/bad maximal chains (`IsGoodMaxChain`, `IsBadMaxChain`).
- **Existence of bad maximal chains**: Finite-modification invariance of convergence and discontinuity witnessing, prefix-fixed families `prefixSeqSet` and punctured prefix-fixed families `puncturedPrefixSeqSet`, and Zorn/Hausdorff maximal chain extension proving that whenever `discontinuousAtSet X p` is nonempty, there exists a bad maximal chain whose intersection fails to be a test set (`exists_isBadMaxChain`).
- **Existence of minimal test sets and good maximal chains**: Reduction to countably infinite subsets of $X \setminus \{p\}$ whose complements outside every open neighborhood of $p$ are finite (`rangeSeqFamily`), existence of maximal almost disjoint (MAD) families (`IsMADFamilyAt`) via Zorn's lemma, verification that injective enumerations of a MAD family form a minimal test set (`isMinimalTestSet_madTestSetOfEnum`, `exists_isMinimalTestSet`), extension to a good maximal chain (`exists_isGoodMaxChain`), and coexistence of bad and good maximal chains (`exists_isBadMaxChain_and_isGoodMaxChain`).
- **Cardinal efficiency on the sequential fan**: On the countable sequential fan `SeqFan` (`S_ω`), explicit characterization of `rangeSeqFamily` as countably infinite subsets covered by finitely many spokes (`mem_rangeSeqFamily_seqFan_iff`), verification that the family of spokes is MAD (`isMADFamilyAt_range_fanSpoke`), and proof that the resulting minimal test set `fanMinTestSet` has cardinality $\aleph_0$ strictly smaller than the full convergent sequence family of cardinality $2^{\aleph_0}$ (`mk_fanMinTestSet_lt_mk_convergentSeqs`).
- **Non-$T_1$ regime**: Constant-sequence kernel lemmas showing that points in `nhdsKernel X p` give convergent constant sequences detecting discontinuities whenever $f(x) \neq f(p)$, together with a concrete non-$T_1$ witness (`exists_nonT1_discontinuous_constOn_nhdsKernel`) where $\{p\} \subsetneq \mathrm{nhdsKernel}(X, p)$ and a discontinuous function is constant on `nhdsKernel X p`.

Expository motivating Questions 1.1 and 1.2 in Section 1 are answered directly by `exists_isMinimalTestSet` and `exists_isBadMaxChain_and_isGoodMaxChain`.

## Module Map

| Source Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Root re-export | `Papers/arxiv_2605_11397.lean` | Re-exports `Defs`, `BadChain`, `MinimalTestSet`, `SequentialFan` |
| Section 2 | `Papers/arxiv_2605_11397/Defs.lean` | `NonIsolatedAt`, `nhdsKernel`, `T1At`, `nhdsKernel_eq_singleton_of_t1At`, `convergentSeqs`, `discontinuousAtSet`, `witnessSeqs`, `oscillatingWitnessSeq_mem_witnessSeqs`, `continuousAt_iff_forall_mem_convergentSeqs`, `not_nonIsolatedAt_iff_discontinuousAtSet_eq_empty`, `testSets`, `IsMinimalTestSet`, `IsGoodMaxChain`, `IsBadMaxChain`, `sInter_eq_of_isMinimalTestSet_of_mem_chain`, `exists_isMaxChainInTestSets_superset` |
| Section 3 | `Papers/arxiv_2605_11397/BadChain.lean` | `mem_convergentSeqs_of_eventuallyEq`, `mem_witnessSeqs_iff_of_eventuallyEq`, `prefixSeqSet`, `puncturedPrefixSeqSet`, `puncturedPrefixSeqSet_nonempty`, `puncturedPrefixSeqSet_mem_testSets`, `iInter_puncturedPrefixSeqSet_eq_empty`, `exists_isBadMaxChain` |
| Sections 4.1–4.2, 4.4 & Theorem 1.1 | `Papers/arxiv_2605_11397/MinimalTestSet.lean` | `rangeSeqFamily`, `harmonicRecipSet_mem_rangeSeqFamily`, `nonempty_rangeSeqFamily`, `exists_injective_convergentSeq_range_eq`, `AlmostDisjointAt`, `IsMADFamilyAt`, `exists_isMADFamilyAt`, `canonicalMinTestSet`, `isMinimalTestSet_canonicalMinTestSet`, `exists_isMinimalTestSet`, `exists_isGoodMaxChain`, `exists_nonT1_discontinuous_constOn_nhdsKernel` |
| Section 4.3 & Theorem 1.2 | `Papers/arxiv_2605_11397/SequentialFan.lean` | `exists_isBadMaxChain_and_isGoodMaxChain`, `fanSpoke`, `mem_rangeSeqFamily_seqFan_iff`, `isMADFamilyAt_range_fanSpoke`, `fanRaySeq`, `fanMinTestSet`, `isMinimalTestSet_fanMinTestSet`, `mk_fanMinTestSet`, `mk_convergentSeqs_seqFan_apex`, `mk_fanMinTestSet_lt_mk_convergentSeqs` |
