# Complete Formalization of *Sharp Bounds for Graph-Codes Avoiding Complete Bipartite Differences*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sharp Bounds for Graph-Codes Avoiding Complete Bipartite Differences*
- **Author(s)**: Nader H. Bshouty
- **Copyright**: Copyright © 2026 Nader H. Bshouty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35136 (`arXiv:2610.35136v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all 10 mathematical theorems, propositions, lemmas, and corollaries in `arXiv:2610.35136v1` (`paper.tex`), including the specialized Frankl–Füredi forbidden-intersection theorem (Theorem 2.2) needed for the upper bound, completely from first principles under **standard Lean axioms** with zero `sorry`s and zero external axioms.

## Module Organization

| Source Location | Description | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`paper.tex:75-175`) | Graphs on `Fin n`, `K_{A,B}`, `K_{s,t}`-codes, `d_{K_{s,t}}(n)`, `d^{lin}_{K_{s,t}}(n)`, `r_{s,t}(n)`, linear codes via `TauCeti.LinearCode (ZMod 2) (NonDiagEdge n)` | [Defs.lean](Papers/arxiv_2610_35136/Defs.lean) (`completeBipartiteFinsetGraph`, `IsCompleteBipartiteCode`, `edgeVecEquiv`, `codeGraphs`, `IsLinearGraphCode`, `graphCodeDensity`, `linearGraphCodeDensity`, `minLinearCodimension`) |
| Section 1.1 (Theorem 1.1, `paper.tex:117-146`) | Complete exact and `IsTheta` density classification for all `s, t ≥ 1` | [MainResults.lean](Papers/arxiv_2610_35136/MainResults.lean) (`completeBipartite_classification`, `graphCodeDensity_four_case_classification`) |
| Section 1.1 (Corollary 1.2, `paper.tex:159-170`) | Optimal linear codimension `r_{s,t}(n) = 1` vs `r_{s,t}(n) ≤ h ⌈log₂ n⌉` and `r_{s,t}(n) - h log₂ n = O(1)` | [MainResults.lean](Papers/arxiv_2610_35136/MainResults.lean) (`optimal_linear_codimension`, `exists_joint_intended_domain_witnesses`) |
| Section 2.1 (Lemma 2.1, `paper.tex:438-462`) | Translation invariance and translation-averaging density bound | [UpperBound.lean](Papers/arxiv_2610_35136/UpperBound.lean) (`graphCodeDensity_le_div_card_of_forall_inter`) |
| Section 2.2 (Theorem 2.2, `paper.tex:473-519`) | Specialized Frankl–Füredi forbidden-intersection theorem (`(2h-1)`-uniform sets avoiding intersection size `h-1`) | [FranklFuredi.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/FranklFuredi.lean) (`Finset.franklFurediConst`, `Finset.franklFuredi_card_le_of_sized_inter_ne`) |
| Section 2.3 (Lemma 2.3, `paper.tex:539-558`) | Edge-syndrome kernel code and codimension / density bounds | [LinearConstruction.lean](Papers/arxiv_2610_35136/LinearConstruction.lean) (`edgeSyndromeMap`, `exists_linearCode_of_edgeSyndrome_ne_zero`, `exists_linearCode_of_edgeSyndrome_ne_zero_of_finrank_le`) |
| Section 3.1 (Proposition 3.1, `paper.tex:569-611`) | Upper bound `O_{u,h}(n^{-h})` when one part is `2h` | [UpperBound.lean](Papers/arxiv_2610_35136/UpperBound.lean) (`graphCodeDensity_even_le`, `graphCodeDensity_even_isBigO`) |
| Section 3.2 (Proposition 3.2, `paper.tex:626-667`) | Exact `1/2` density and codimension `1` via even-edge parity check when `s, t` are odd | [UpperBound.lean](Papers/arxiv_2610_35136/UpperBound.lean) (`evenEdgeCode`, `graphCodeDensity_odd_odd_eq_half`, `linearGraphCodeDensity_odd_odd_eq_half`, `minLinearCodimension_odd_odd_eq_one`) |
| Section 4.1 (Lemma 4.1, `paper.tex:704-744`) | Modified BCH vertex labels in `F_2^{h ⌈log₂ n⌉}` via `GaloisField 2 m` and Vandermonde nonsingularity | [LinearConstruction.lean](Papers/arxiv_2610_35136/LinearConstruction.lean) (`exists_evenSubset_nonzero_sum_vectors`) |
| Section 4.2 (Lemma 4.2, `paper.tex:754-780`) | Multiplicative finite-field edge-labeling from vertex vectors | [LinearConstruction.lean](Papers/arxiv_2610_35136/LinearConstruction.lean) (`exists_linearCode_of_vertexVectors_ne_zero`) |
| Section 4.3 (Proposition 4.3, `paper.tex:792-823`) | Linear lower bound `d^{lin}_{K_{s,t}}(n) ≥ 2^{-h ⌈log₂ n⌉} ≥ Ω_{s,t}(n^{-h})` | [LinearConstruction.lean](Papers/arxiv_2610_35136/LinearConstruction.lean) (`minLinearCodimension_le_of_even`, `linearGraphCodeDensity_ge_of_even`, `linearGraphCodeDensity_isBigO_of_even`) |
