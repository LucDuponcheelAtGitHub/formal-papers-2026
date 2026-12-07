# Strong non-principality of positive codegree Turán density (`arXiv:2606.20494`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Strong non-principality of positive codegree Turán density*
- **Author(s)**: Levente Bodnár, Jun Gao, Oleg Pikhurko, Mingyuan Rong, Shumin Sun
- **Copyright**: Copyright © 2026 Levente Bodnár, Jun Gao, Oleg Pikhurko, Mingyuan Rong, Shumin Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20494 (`arXiv:2606.20494v1`); arXiv math.CO (2026-06-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, construction, claim, proposition, lemma, theorem, and corollary in the compiled preprint `arXiv:2606.20494` (`main.tex`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved hypotheses.

Hypergraphs are modeled on `TauCeti.UniformHypergraph`, and general reusable foundations for codimension-`1` neighborhoods, minimum codegree and minimum positive codegree, `(r - 1)`-shadow hypergraphs, finite proper colorability, codegree and positive codegree Turán numbers, hypergeometric sampling, limit existence of `γ(ℱ)` and `γ^+(ℱ)`, and the `2`-uniform Turán positive codegree density `γ^+(K_{r+1}^{(2)}) = (r - 1)/r` are developed in `PaperLib/Combinatorics/Hypergraph/CodegreeTuran.lean` and `PaperLib/Combinatorics/Hypergraph/CodegreeTuranLimit.lean`. All paper-specific constructions and proofs live inside `namespace Papers.arxiv_2606_20494`.

## Section & Theorem Mapping

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Background: `δ_{k-1}`, `δ^+_{k-1}`, `ex_{k-1}`, `ex^+_{k-1}`, `∂_{k-1}`, `r`-colorability | `PaperLib/Combinatorics/Hypergraph/CodegreeTuran.lean` | `TauCeti.UniformHypergraph.{neighborhood, minCodegree, minPosCodegree, shadowHypergraph, IsColorable, minCodegreeTuranNumber, minPosCodegreeTuranNumber}` |
| Background: existence of `γ(ℱ)` and `γ^+(ℱ)` (`lim_{n → ∞} ex^+_{k-1}(n, ℱ) / n`) and graph Turán base case | `PaperLib/Combinatorics/Hypergraph/CodegreeTuranLimit.lean` | `TauCeti.UniformHypergraph.{minCodegreeTuranDensity, minPosCodegreeTuranDensity, tendsto_minCodegreeTuranNumber_div, tendsto_minPosCodegreeTuranNumber_div, singleMinPosCodegreeTuranDensity_complete_two}` |
| Proposition `ob:KZ` (Keevash–Zhao colorability lower bound) | `Papers/arxiv_2606_20494/CoreExtension.lean` | `Papers.arxiv_2606_20494.{ob_kz, ob_kz_pos}` |
| Construction `F(R, H)` | `Papers/arxiv_2606_20494/CoreExtension.lean` | `Papers.arxiv_2606_20494.{coreExtension, mem_edges_coreExtension_iff}` |
| Claim `claim:key` | `Papers/arxiv_2606_20494/CoreExtension.lean` | `Papers.arxiv_2606_20494.claim_key` |
| Theorem `thm: F(R,H)` | `Papers/arxiv_2606_20494/CoreExtension.lean` | `Papers.arxiv_2606_20494.{coreExtension_not_isColorable, coreExtension_gammaPlus_eq}` |
| Construction `H_r^k` & Corollary `thm:H graph` | `Papers/arxiv_2606_20494/Constructions.lean` | `Papers.arxiv_2606_20494.{hGraph, hGraph_gammaPlus_and_not_isColorable}` |
| Construction `Q_2^k` & Proposition `pro:F graph` | `Papers/arxiv_2606_20494/Constructions.lean` | `Papers.arxiv_2606_20494.{q2Graph, q2GraphFin, q2Graph_embeds_h2Graph, q2Graph_isColorable_two, half_le_gammaPlus_q2Graph, q2Graph_gammaPlus_eq_half}` |
| Construction `D_r^k` & Proposition `pro:D graph` | `Papers/arxiv_2606_20494/Constructions.lean` | `Papers.arxiv_2606_20494.{rainbowPartite, dGraph, dGraphFin, le_gammaPlus_dGraph}` |
| Claim `cl:k-2degree` | `Papers/arxiv_2606_20494/NonPrincipality.lean` | `Papers.arxiv_2606_20494.{linkGraph, claim_k_sub_two_degree}` |
| Claim `cl:IndepY` | `Papers/arxiv_2606_20494/NonPrincipality.lean` | `Papers.arxiv_2606_20494.claim_indep_y` |
| Lemma `lem:main` | `Papers/arxiv_2606_20494/NonPrincipality.lean` | `Papers.arxiv_2606_20494.main_lemma` |
| Theorem `thm:non-principal` | `Papers/arxiv_2606_20494/NonPrincipality.lean` | `Papers.arxiv_2606_20494.strong_non_principal_pos_codegree` |
