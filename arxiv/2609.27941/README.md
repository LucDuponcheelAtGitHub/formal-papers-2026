# A bandwidth refinement of the Erdős distinct subset sums bound

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Simone Costa and Stefano Della Fiore's paper
*"A bandwidth refinement of the Erdős distinct subset sums bound"* (`arXiv:2609.27941v1`).

## Formalization Notes

None.

All statements, intermediate bounds, and proofs in Sections 1–5 of the compiled preprint
`distsumsnote.tex` (`arXiv:2609.27941`) formalize faithfully under standard Lean axioms.

## Source & Attribution

- **Title**: A bandwidth refinement of the Erdős distinct subset sums bound
- **Authors**: Simone Costa and Stefano Della Fiore
- **Copyright**: Copyright © 2026 Simone Costa and Stefano Della Fiore (retained under the source
  license)
- **Source**: [https://arxiv.org/abs/2609.27941](https://arxiv.org/abs/2609.27941)
  (`arXiv:2609.27941`, compiled from `distsumsnote.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is
  without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2609_27941.lean`
  and `Papers/arxiv_2609_27941/*.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint, translating and proving the
  definitions, lemmas, propositions, theorems, and corollaries in Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, propositions, lemmas, and corollaries in
Sections 1–5 of `arXiv:2609.27941` completely and without `sorry`, verified in **Lean with
standard axioms** (`propext`, `Classical.choice`, `Quot.sound`) — including full proofs of the
external prerequisites cited by the paper:

- **Harper's vertex-isoperimetric theorem and the Wang–Wu–Dumitrescu hypercube bandwidth formula**
  (`PaperLib.Combinatorics.HypercubeBandwidth`): proved unconditionally via coordinatewise
  simplicial compression and initial-segment slice decomposition.
- **Robbins's second-order Stirling expansion** (`PaperLib.Analysis.SpecialFunctions.StirlingExpansion`):
  derived unconditionally from Robbins's double-sided Binet-kernel factorial bounds.

## Module Structure & Source Correspondence

| Module | Paper Section / Result | Key Lean Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2609_27941.Defs`](Papers/arxiv_2609_27941/Defs.lean) | §§1, 3 (`w(S)`, `f(n)`, `H_n`, `K_n`, `Γ_r`) | `DistinctSubsetSums.subsetSum`, `HasDistinctSubsetSums`, `erdosF`, `harperSum`, `centralBinomHalf`, `catalanTailSum`, `powersOfTwoFinset`, `erdosF_one`, `erdosF_two` |
| [`Papers.arxiv_2609_27941.Transfer`](Papers/arxiv_2609_27941/Transfer.lean) | §2 (`thm:Harper`, `prop:transfer`, eq. (1.3)) | `harper_bandwidth_subsetHypercubeGraph`, `subsetWeight`, `subsetWeightRank`, `subsetSumNumbering`, `subsetSumNumberingIcc`, `numberingBandwidth_subsetSumNumbering_le`, `numberingBandwidthIcc_subsetSumNumberingIcc_le`, `bandwidth_le_of_strictMono_hasDistinctSubsetSums`, `bandwidth_le_of_hasDistinctSubsetSums`, `erdosF_ge_bandwidth`, `erdosF_ge_harperSum`, `erdosF_three` |
| [`Papers.arxiv_2609_27941.Catalan`](Papers/arxiv_2609_27941/Catalan.lean) | §3 (`lem:Catalan-decomposition`, `lem:Catalan-tail`) | `harperSum_two_mul`, `harperSum_two_mul_add_one`, `catalanTailSum_div_catalan_sub_abs_le`, `catalanTailSum_div_catalan_sub_isBigO`, `catalanTailSum_sub_four_thirds_mul_catalan_isBigO` |
| [`Papers.arxiv_2609_27941.Asymptotics`](Papers/arxiv_2609_27941/Asymptotics.lean) | §4 (`prop:finite-refinement`), §1 (`thm:main`) | `harperSum_sub_centralBinomHalf_even`, `harperSum_sub_centralBinomHalf_odd`, `centralBinomHalf_lt_harperSum`, `harperSum_div_centralBinomHalf_even_isBigO`, `harperSum_div_centralBinomHalf_odd_isBigO`, `erdosF_ge_centralBinomHalf_mul_even`, `erdosF_ge_centralBinomHalf_mul_odd` |
| [`Papers.arxiv_2609_27941.Gaussian`](Papers/arxiv_2609_27941/Gaussian.lean) | §5 (`thm:Stirling`, `lem:Kn-Stirling`, `cor:Gaussian`) | `gaussianMain`, `centralBinomHalf_div_gaussianMain_even_isBigO`, `centralBinomHalf_div_gaussianMain_odd_isBigO`, `harperSum_div_gaussianMain_even_isBigO`, `harperSum_div_gaussianMain_odd_isBigO`, `erdosF_ge_gaussianMain_mul_even`, `erdosF_ge_gaussianMain_mul_odd` |
| [`Papers.arxiv_2609_27941`](Papers/arxiv_2609_27941/) | Umbrella re-export | Re-exports all five modules |

## Verification

- `lake build`
- `lake exe runLinter --no-build Papers.arxiv_2609_27941.Defs Papers.arxiv_2609_27941.Transfer Papers.arxiv_2609_27941.Catalan Papers.arxiv_2609_27941.Asymptotics Papers.arxiv_2609_27941.Gaussian Papers.arxiv_2609_27941`
- `lake exe axioms --module 'Papers.arxiv_2609_27941'`
