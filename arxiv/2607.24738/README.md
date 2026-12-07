# Long antipaths in oriented graphs (`arXiv:2607.24738v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yuping Gao and Allan Lo**, *"Long antipaths in oriented graphs"*, proving Theorem 1.3 (and thereby confirming Stein's minimum pseudo-semidegree conjecture for antipaths and Stein's minimum semidegree conjecture for all anti-directed oriented paths), together with the odd/even antipath isomorphism classification, Proposition 1.4 sharpness constructions, and Section 4 bipartite counterexamples.

## Source & Attribution

- **Title**: *Long antipaths in oriented graphs*
- **Author(s)**: Yuping Gao, Allan Lo
- **Copyright**: Copyright © 2026 Yuping Gao, Allan Lo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24738 (`arXiv:2607.24738v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Conventions

- **Zero custom axioms and zero `sorry`s**: Every theorem, lemma, claim, and proposition in `Papers.arxiv_2607_24738` and `PaperLib.Combinatorics.Digraph.Antipath` is proved completely from first principles.
- **Conventions & Boundary Cases**:
  - Throughout `antipath_submitted.tex`, $\mathbb{N}$ denotes the positive integers $\mathbb{Z}_{\ge 1}$ (e.g., proofs immediately handle $k = 1$ and assume $k \ge 2$). The main pseudo-semidegree theorem `containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree` takes `(hk : 1 ≤ k)` to avoid the degenerate empty-digraph case (`pd(⊥) = 0`, where no `0`-antipath exists), while `containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree_nonempty` provides the all-`k : ℕ` statement for nonempty finite oriented digraphs.
  - Conjecture 1.1 (`Digraph.SteinOrientedPathConjecture` in `PaperLib.Combinatorics.Digraph.PathTreeConjectures`) for arbitrary oriented paths remains open in full generality; this formalization proves Conjecture 1.2 (`steinPseudoSemidegreeAntipathConjecture : Digraph.SteinPseudoSemidegreeAntipathConjecture`) and Stein's conjecture for all antipaths and anti-directed oriented paths (`steinAntipathConjecture : Digraph.SteinAntipathConjecture`, `containsCopy_orientedPath_of_isAntiDirected_of_one_le_minSemidegree`, and `containsCopy_of_isOrientedPath_isAntiDirected_of_le_minSemidegree`).

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2607_24738`, built on the paper-independent digraph infrastructure in `PaperLib.Combinatorics.Digraph.PathTreeConjectures` and `PaperLib.Combinatorics.Digraph.Antipath` (`Digraph.minPseudoSemidegree`, `Digraph.antipath`, `Digraph.ContainsAntipath`, `Digraph.anticycle`, `Digraph.ContainsAnticycle`, `Digraph.IsAlternatingList`, `Digraph.SteinOrientedPathConjecture`, `Digraph.SteinAntipathConjecture`, and `Digraph.SteinPseudoSemidegreeAntipathConjecture`):

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2607_24738.lean`](Papers/arxiv_2607_24738/) | Public umbrella re-exporting all modules of `Papers.arxiv_2607_24738`. |
| [`Defs.lean`](Papers/arxiv_2607_24738/Defs.lean) | Alternating list reversal/splicing, `IsMaxAntipathLength`, `IsAntipathBlowupFamily`, `twoEndBlowupFamily`, `IsTwoEndAntipathBlowup`, and `blowupMidFinset`. |
| [`EdgeCounting.lean`](Papers/arxiv_2607_24738/EdgeCounting.lean) | Relative neighborhoods (`outNeighborsIn`, `inNeighborsIn`), bipartite arc counts (`arcCountBetween`), oriented degree bounds, and `IsLeftSurplus` / `IsRightSurplus`. |
| [`OddAntipath.lean`](Papers/arxiv_2607_24738/OddAntipath.lean) | Lemma 2.1 (`IsMaxAntipathLength.odd_of_lt_two_mul_sub_one`): any longest antipath of length `< 2k - 1` has odd length. |
| [`EvenAnticycle.lean`](Papers/arxiv_2607_24738/EvenAnticycle.lean) | Lemma 2.2 (`containsAntipath_even_of_lt_two_mul_sub_one`, `IsMaxAntipathLength.not_containsAnticycle_two_mul_add_two`): short even anticycles yield longer antipaths. |
| [`CirculantSharpness.lean`](Papers/arxiv_2607_24738/CirculantSharpness.lean) | Regular circulant tournaments `circulantTournament t` (`ZMod (2t + 1)`) and restricted subtournaments `inducedCirculantTournament k` (`Fin k`). |
| [`FourPartSharpness.lean`](Papers/arxiv_2607_24738/FourPartSharpness.lean) | Four-part oriented digraph `fourPartDigraph k` on `FourPartVertex k` (`k ≥ 3`), with `δ⁰ = pd = k` and no `(2k)`-antipath or `(2k)`-anticycle. |
| [`Sharpness.lean`](Papers/arxiv_2607_24738/Sharpness.lean) | Proposition 1.4 (`exists_isOriented_minSemidegree_eq_pseudoSemidegree_not_containsAntipath_anticycle`) and Section 4 bipartite counterexamples (`completeBipartiteDigraph`) for non-anti-directed oriented paths. |
| [`BlowupSegments.lean`](Papers/arxiv_2607_24738/BlowupSegments.lean) | 1-indexed internal segment extractors `midSeg` / `midSegRev` and alternating list splicing builders for anticycles and two-end blow-ups. |
| [`OneFatEnd.lean`](Papers/arxiv_2607_24738/OneFatEnd.lean) | Lemma 3.1 and Claim 3.2: existence of a two-end blow-up with `2 ≤ #V₀` in `D` or `D.reverse`. |
| [`BlowupProperties.lean`](Papers/arxiv_2607_24738/BlowupProperties.lean) | Lemma 2.3 items `(a)`–`(j)` (`lem_property_a`–`lem_property_j`) and their reverse-digraph duals. |
| [`SurplusCounting.lean`](Papers/arxiv_2607_24738/SurplusCounting.lean) | Claim 2.5 (`clm_surplus_0`–`clm_surplus_3`) and interval-packing contradiction against two fat ends (`not_isMaxAntipathLength_of_two_fat_ends`). |
| [`TwoFatEndsSetup.lean`](Papers/arxiv_2607_24738/TwoFatEndsSetup.lean) | Claim 3.3 (`clm_i0`), heavy left-surplus lower bound `card_heavyLeftSurplusIndices_ge`, Claim 3.4 (`clm_peven`), and excess index structure (`excess_structure`). |
| [`TwoFatEnds.lean`](Papers/arxiv_2607_24738/TwoFatEnds.lean) | Claim 3.5 (`clm_podd`), four-case blow-up contradiction, and Lemma 2.4 (`exists_isTwoEndAntipathBlowup_two_le_both`). |
| [`MainTheorem.lean`](Papers/arxiv_2607_24738/MainTheorem.lean) | Odd/even antipath classification (line 139 remark), Theorem 1.3 (`containsAntipath_two_mul_sub_one_of_le_pseudoSemidegree`), `steinPseudoSemidegreeAntipathConjecture`, `steinAntipathConjecture`, and combined tightness check. |
