# Structural Characterizations and Algebraic Realizations of a Family of Regular Integral Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tapa Manna, Supriyo Dutta, and Baby Bhattacharya, *Structural
Characterizations and Algebraic Realizations of a Family of Regular Integral Graphs*
(`arXiv:2609.25957`), built on `Mathlib`, `TauCeti`, and `PaperLib` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside
`namespace Papers.arxiv_2609_25957`.

## Source & Attribution

- **Title**: *Structural Characterizations and Algebraic Realizations of a Family of Regular Integral Graphs*
- **Author(s)**: Tapa Manna, Supriyo Dutta, Baby Bhattacharya
- **Copyright**: Copyright © 2026 Tapa Manna, Supriyo Dutta, Baby Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25957 (`arXiv:2609.25957v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification & Scope

- **Axioms**: Every theorem in `Papers/arxiv_2609_25957.lean` and its ten submodules compiles
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms
  or unproved assumptions.
- **Scope**: All definitions, propositions, lemmas, theorems, corollaries, recursive graph
  constructions, and illustrative diagrams (`recursive_example`, `order16-full`,
  `all-scalable-family`) in `Integral_graph.tex` are formalized.
  Two external SageMath computational enumerations reported in the Appendix are treated as follows:
  - In the Appendix table (line 1070), all structural invariants (`|V|`, `|E|`, `\alpha`),
    adjacency spectra (`3 ≤ n ≤ 8`), and the order-`8` uniqueness theorem `|R_{1,2}| = 1`
    (`ncard_realizationFibre_one_two`) are formally proved in Lean; the exhaustive SageMath counts
    `|R_{n-2,2}| ∈ {3, 7, 18, 41, 90}` over all isomorphism classes of groups of orders `16`
    through `256` (`n = 4..8`) are external computational enumerations not re-enumerated in Lean.
  - In the Appendix order-`8`/`16` remark (lines 1134–1138), all five groups of order `8`
    (`Q_8`, `C_4 × C_2`, `C_2^3`, `D_8`, `C_8`) and their `D*(G)` spectra, connectivity, and
    integrality properties are formally proved (`order_eight_pairwise_nonIso`,
    `order_eight_summary`); the exhaustive SageMath enumeration over all `14` groups of order `16`
    (lines 1136–1137) is an external computational observation, while the explicit order-`16`
    witness `ℤ_2^2 ⋊_θ ℤ_4` (`order16Group` and its full adjacency decomposition) is formally
    verified.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_25957/SpectralPrelims.lean` | Section 2 | Rayleigh quotient extrema, Laplacian connectedness, regular complement spectra, `IsIntegralGraph`, spectral trace identities |
| `Papers/arxiv_2609_25957/GraphOps.lean` | Sections 2 & 4 setup | Replicate sums `repSum`, perfect matchings `perfectMatchingGraph` and `1`-regular characterization, replicate joins `repJoin`, `subst` component decomposition |
| `Papers/arxiv_2609_25957/PoeGraph.lean` | Section 3 | `properPrimeOrderGraph`, `properPoeComplGraph` (`D*(G)`), `IsPoeComplRealization`, adjacency and degree formulas in finite `2`-groups, regularity/exponent criterion |
| `Papers/arxiv_2609_25957/IntegralFamily.lean` | Section 4 | `XVertex`, `XGraph` ($X_{h,r}$), regularity, connectedness, edge counts, cocktail party spectrum, exact spectrum and integrality of `XGraph h r`, `\alpha(X_{h,r}) = h - 1` |
| `Papers/arxiv_2609_25957/SpectralDetermination.lean` | Section 4 | `isDeterminedBySpectrum_XGraph` and `iso_xGraph_of_areCospectral` (unique spectral determination for all even `h ≥ 2`, `r ≥ 1`) |
| `Papers/arxiv_2609_25957/GroupRealizations.lean` | Section 5 | `involutionSubgroup`, `forward_realization`, `forward_integral`, `converse_realization`, `exact_characterization`, spectral invariant recovery, `parameter_restriction` |
| `Papers/arxiv_2609_25957/AbelianRealizations.lean` | Subsection 5.1.1 | `AbelianModel d b`, invariant-factor classification, `abelian_realization`, uniqueness up to isomorphism |
| `Papers/arxiv_2609_25957/NonAbelianRealizations.lean` | Subsections 5.1.2–5.1.3 & Figure `order16-full` | `Q8ElemModel`, `NonAbelianModel`, `non_abelian_range`, `IndexTwoSemidirect`, `order16Group` decomposition, collisions, `realization_summary`, `inverse_problem_witnesses` |
| `Papers/arxiv_2609_25957/RecursiveConstruction.lean` | Section 6 & Appendix Tables | `doubleHGraph` (`h ↦ 2h`), `succRGraph` (`r ↦ r + 1`), commuting recursions, `recursive_example_*`, `scalable_family_grid`, Appendix `r = 3` (`n = 3..8`) tables |
| `Papers/arxiv_2609_25957/RealizationFibres.lean` | Section 6 & Appendix | `elementary_extension`, `vertical_tower`, `realizationFibre`, `fibre_characterization`, `parameter_extension`, `graph_tower`, `\|R_{1,2}\| = 1`, all 5 order-`8` `D*(G)` witnesses |
| `Papers/arxiv_2609_25957.lean` | Umbrella | Publicly imports all ten submodules |
