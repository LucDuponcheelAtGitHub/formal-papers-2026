# Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Junjie Liao, *Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms* (`arXiv:2609.17027v1`, `2026-09-15`).

## Source & Attribution

- **Title**: *Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms*
- **Author(s)**: Junjie Liao
- **Copyright**: Copyright © 2026 Junjie Liao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17027 (`arXiv:2609.17027v1`, pinned at `arXiv:2609.17027v1`, `2026-09-15`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, examples, and proofs in `main_.tex` (`arXiv:2609.17027v1`) are formalized in `namespace Papers.arxiv_2609_17027` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s and zero megatheorems, compiled strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

See [Formalization Notes](#formalization-notes) for any source discrepancies (`None.`).

## Module Map

- [Papers/arxiv_2609_17027.lean](Papers/arxiv_2609_17027/): public re-export of all paper modules.
- [Trees.lean](Papers/arxiv_2609_17027/Trees.lean): ordered full binary trees (`BinaryTree Unit`), Catalan enumeration, literal multi-way and binary Coxeter contour trees (`MultiContour`, `coxeterContourWord`), `returnWord`, literal Catalan word templates (`catalanTemplateWord`, `IsCatalanInstance`), cherry padding (`cherryPad`), and Frid's five four-leaf forms (`IsFridFourForm`).
- [Reflections.lean](Papers/arxiv_2609_17027/Reflections.lean): reduced-word palindromes (`IsPalindrome`), `palindromicLength`, generator-inverting automorphism `palindromicAut`, universal Coxeter extension `PalindromicExtension` (`CoxeterMatrix.universal (Option X)`), mechanical encoding `coxeterEncode`, palindrome–reflection bijection (`palindromeReflectionEquiv`), and the reflection-length theorem `palindromicLength_eq_min_reflectionLength`.
- [Matchings.lean](Papers/arxiv_2609_17027/Matchings.lean): equal-label `PartialMatching` and `NoncrossingMatching` built on `TauCeti.PerfectMatching` and `Equiv.Perm.IsNoncrossingMatching`, `minUnmatched`, parity, identity-subword characterization (`wordProd_subwordAtIndices_eq_one_iff_noncrossingMatching`), recursive reflection factorization, and `minUnmatched_eq_reflectionLength`.
- [IntervalDP.lean](Papers/arxiv_2609_17027/IntervalDP.lean): half-open interval subwords `intervalWord`, prepend constructors `consUnmatched` / `consMatched`, and exact interval dynamic-programming recurrences (`minUnmatched_intervalWord_eq_foldl` and `minUnmatched_intervalWord_eq_inf`).
- [DynamicProgram.lean](Papers/arxiv_2609_17027/DynamicProgram.lean): bottom-up `(N + 1) × (N + 1)` DP solver `dpRun` with explicit step counter `dpStepCount` (`O(n^3)` time, `O(n^2)` space) and optimal matching traceback `dpOptimalMatching`.
- [Algorithm.lean](Papers/arxiv_2609_17027/Algorithm.lean): computable `palindromicLengthAlg` and `optimalPalindromicFactorization`, full correctness and explicit `O(n^3)`-time / `O(n^2)`-space complexity bounds (`algorithmic_palindromic_length`, `algorithmic_palindromic_length_isBigO`), and worked examples.
- [LaminarContour.lean](Papers/arxiv_2609_17027/LaminarContour.lean): unmatched-position embedding `unmatchedPos`, nonempty arc leaf intervals `leafInterval`, augmented laminar family `laminarFamily`, and boundary-chain structure (`boundaryChain_structure`).
- [Contours.lean](Papers/arxiv_2609_17027/Contours.lean): supports, cores, maximal-child partition (`maximalChildren_support_partition`), and literal binary Coxeter contour decomposition (`exists_coxeterContour_of_isReduced`).
- [Projection.lean](Papers/arxiv_2609_17027/Projection.lean): two-state finite transducer `coxeterProject`, reduced-word recovery, odd-palindrome leaf projection, return-parity law, and contour-to-Catalan projection (`isCatalanInstance_coxeterContourWord_of_isReduced`).
- [CatalanForms.lean](Papers/arxiv_2609_17027/CatalanForms.lean): closure lemma, Catalan template sufficiency and equivalence (`catalan_template_characterization`), normal forms for `k = 1, 2, 3`, Frid's four-palindrome classification (`palindromicLength_le_four_iff_isFridFourForm`), and the worked example `palindromicLength (a b a⁻¹ b⁻¹ a b) = 4`.

Shared paper-independent prerequisites used:
- [PaperLib/GroupTheory/Coxeter/AbsoluteOrder.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Coxeter/AbsoluteOrder.lean) (`CoxeterSystem.reflectionLength`)
- [PaperLib/GroupTheory/Coxeter/DyerDeletion.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Coxeter/DyerDeletion.lean) (Dyer's reflection deletion characterization `exists_finset_wordProd_subwordAtIndices_eq_one`)
- [PaperLib/GroupTheory/Coxeter/Universal.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Coxeter/Universal.lean) (universal Coxeter reduced words and reflection characterizations)

## Statement Correspondence (`main_.tex`, `arXiv:2609.17027v1`)

| Source item | Lean declaration(s) in `Papers.arxiv_2609_17027` |
|---|---|
| Sec. 2: Palindromes, `pl(g)`, `F ⋊ ⟨t⟩ ≅ W` | `IsPalindrome`, `palindromicLength`, `PalindromicExtension`, `coxeterEncode` (`Reflections.lean`) |
| Lemma 2.1 (`lem:pal-ref`) | `palindromeReflectionEquiv`, `isReflection_iff_exists_isPalindrome` (`Reflections.lean`) |
| Proposition 2.2 (`prop:bounded`) | `palindromicLength_le_iff_reflectionLength_le` (`Reflections.lean`) |
| Theorem 2.3 (`thm:length-formula`) | `palindromicLength_eq_min_reflectionLength` (`Reflections.lean`) |
| Lemma 3.1 (`lem:matching-parity`) | `PartialMatching.unmatchedCount_mod_two` (`Matchings.lean`) |
| Lemma 3.2 (`lem:identity-matching`) | `wordProd_subwordAtIndices_eq_one_iff_noncrossingMatching` (`Matchings.lean`) |
| Lemma 3.3 (`lem:matching-reflections`) | `matchingToReflections`, `isReflection_of_mem_matchingToReflections`, `prod_matchingToReflections` (`Matchings.lean`) |
| Proposition 3.4 (`prop:delta-reflection`) | `minUnmatched_eq_reflectionLength`, `minUnmatched_universalWord` (`Matchings.lean`) |
| Sec. 3.5 DP & Theorem 3.5 (`thm:algorithm`) | `minUnmatched_intervalWord_eq_inf`, `dpRun`, `dpOptimalMatching`, `palindromicLengthAlg`, `optimalPalindromicFactorization`, `algorithmic_palindromic_length`, `algorithmic_palindromic_length_isBigO` (`IntervalDP.lean`, `DynamicProgram.lean`, `Algorithm.lean`) |
| Lemma 4.1 (`lem:arc-leaf`) | `leafInterval_nonempty_of_isReduced`, `leafInterval_eq_Icc` (`LaminarContour.lean`) |
| Lemma 4.2 (`lem:chain`) | `boundaryArcs_nested`, `boundaryArcs_consecutive`, `boundaryChain_structure` (`LaminarContour.lean`) |
| Lemma 4.3 (`lem:support-partition`) | `supportStart_univ`, `supportEnd_univ`, `supportWord_singleton_odd_palindrome`, `maximalChildren_support_partition`, `coreWord_eq_flatten_maximalChildren` (`Contours.lean`) |
| Proposition 4.4 (`prop:contour`) & Remark 4.5 | `exists_coxeterContour_of_isReduced`, `exists_coxeterContour_of_isChain_ne` (`Contours.lean`) |
| Lemma 5.1 (`lem:projection`) | `isReduced_coxeterProject_of_isReduced`, `wordProd_eq_inl_mk_coxeterProject_mul_parityInvolution_pow` (`Projection.lean`) |
| Corollary 5.2 (`cor:recovery`) | `coxeterProject_coxeterEncode_toWord` (`Projection.lean`) |
| Lemma 5.3 (`lem:leaf-projection`) | `isPalindromeWord_coxeterProject_of_isReduced` (`Projection.lean`) |
| Lemma 5.4 (`lem:return`) | `coxeterProject_return`, `coxeterProject_return_of_even`, `coxeterProject_return_of_odd` (`Projection.lean`) |
| Lemma 5.5 (`lem:subtree-parity`) | `coxeterSubtreeWord_length_mod_two` (`Trees.lean`) |
| Proposition 5.6 (`prop:project-contour`) | `isCatalanInstance_coxeterContourWord_of_isReduced` (`Projection.lean`) |
| Lemma 6.1 (`lem:closure`) | `isPalindromeProd_mk_append_returnWord` (`CatalanForms.lean`) |
| Proposition 6.2 (`prop:template-sufficient`) | `palindromicLength_le_leafCount_of_isCatalanInstance` (`CatalanForms.lean`) |
| Theorem 6.3 (`thm:catalan`) & Remark 6.4 | `catalan_template_characterization`, `palindromicLength_le_iff_exists_mem_treesOfNumNodesEq` (`CatalanForms.lean`) |
| Corollary 7.1 (`cor:frid`) & `k = 1, 2, 3` | `palindromicLength_le_one_iff_isPalindromeWord`, `palindromicLength_le_two_iff`, `palindromicLength_le_three_iff`, `palindromicLength_le_four_iff_isFridFourForm` (`CatalanForms.lean`) |
| Sec. 8 Worked example (`aba⁻¹b⁻¹ab`) | `six_le_length_of_flatten_isPalindromeWord_exampleWord`, `palindromicLength_exampleWord_eq_four` (`CatalanForms.lean`) |

## Formalization Notes

Source: Junjie Liao, *Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms*, `arXiv:2609.17027v1` (`2026-09-15`).

## Related formalizations

- **Companion Lean 4 formalization (Junjie Liao, arXiv ancillary files)** ([https://arxiv.org/src/2609.17027v1/anc](https://arxiv.org/src/2609.17027v1/anc)) — Authors' original Lean 4 formalization bundled as arXiv ancillary files with arXiv:2609.17027v1; this Lean 4 package is an independent AI-generated formalization from the paper.
