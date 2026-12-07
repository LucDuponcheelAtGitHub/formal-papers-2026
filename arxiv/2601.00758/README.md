# Rational Codegree Turán Density of Hypergraphs (`arXiv:2601.00758`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rational codegree Turán density of hypergraphs* by Jun Gao, Oleg Pikhurko, Mingyuan Rong, and Shumin Sun (`arXiv:2601.00758`).

## Scope

- **Open Conjecture**: Section 1 (`main.tex:199-201`) poses the conjecture that every rational `α ∈ [0, 1)` is realized as `γ(F)` for a single `k`-uniform hypergraph `F` (`k ≥ 3`). This is recorded as the `Prop` predicate `Papers.arxiv_2601_00758.singleRationalCodegreeDensityConjecture` in `Defs.lean`; no theorem assumes it.
- **Errata**: None.

## Source & Attribution

- **Title**: *Rational codegree Turán density of hypergraphs*
- **Author(s)**: Jun Gao, Oleg Pikhurko, Mingyuan Rong, Shumin Sun
- **Copyright**: Copyright © 2026 Jun Gao, Oleg Pikhurko, Mingyuan Rong, Shumin Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00758 (`arXiv:2601.00758v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Source Correspondence

| Module | Source Item(s) | Main Declarations (`Papers.arxiv_2601_00758`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2601_00758/Defs.lean` | Section 1–4 definitions, Conjecture (`main.tex:199-201`), `(s,t)`-extension (`235-248`), `M(δ)` (`262-267`), `F_r^k` (`465-468`), `K^k(t,t)` (`565`) | `minCodegreeTuranDensity_le_of_threshold`, `eventually_embeds_of_minCodegree_ge`, `extendHypergraph`, `extensionFamily`, `familyExtension`, `subLargeCodegreeThreshold`, `iteratedColorHypergraph`, `completeSplitHypergraph`, `singleRationalCodegreeDensityConjecture` |
| `Papers/arxiv_2601_00758/ColorableSequence.lean` | `ob:KZ` (`main.tex:452-453`), `cl:gammaF2` (`492-494`), `thm:F_r` (`485-487`) | `keevashZhao_prop`, `not_isColorable_iteratedColorHypergraph`, `gamma_F2`, `iteratedColorHypergraph_spec` |
| `Papers/arxiv_2601_00758/MubayiZhaoSubsampling.lean` | `lem:sub-large-co` (`main.tex:269-273`), Boolean coloring tail | `subLargeCodegree_count`, `exists_subhypergraph_minCodegree_gt`, `card_boolFun_mismatch_lt_le` |
| `Papers/arxiv_2601_00758/MubayiZhaoSplit.lean` | `prop:MZ1` (`main.tex:567-570`), `prop:MZ2` (`572-579`) | `orderedColorHypergraph`, `not_embeds_completeSplit_orderedColorHypergraph`, `exists_orderedColorHypergraph_minCodegree_ge`, `mubayiZhao_prop1`, `mubayiZhaoRho`, `mubayiZhao_prop2` |
| `Papers/arxiv_2601_00758/RationalDensity.lean` | `G_{a,b,n}` (`main.tex:289-322`), `cl: upper` (`285-287`), `cl: lower` (`375-377`), `thm:rational` (`193-195`) | `cyclicallyOrderedExtremal`, `rationalDensityFamily`, `rational_density_upper_claim`, `rational_density_lower_claim`, `rational_codegree_density_realizable` |
| `Papers/arxiv_2601_00758/NonPrincipal.lean` | `thm:non-principal` (`main.tex:215-219`, `583-602`) | `twoColorOrderedHypergraph`, `quarter_le_minCodegreeTuranDensity_nonPrincipalPair`, `minCodegreeTuranDensity_nonPrincipalPair_lt_half`, `exists_nonPrincipal_pair` |
| `Papers/arxiv_2601_00758.lean` | Root re-export | Re-exports all six submodules above |
