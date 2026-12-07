# Two Generalizations of the $\mathbb{G}_0$ Dichotomy (`arXiv:2610.25587`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of B. Miller, *"Two Generalizations of the $\mathbb{G}_0$ Dichotomy"*,
`arXiv:2610.25587` (https://arxiv.org/abs/2610.25587), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

## Formalization Notes

Paper: B. Miller, *"Two Generalizations of the $\mathbb{G}_0$ Dichotomy"*, `arXiv:2610.25587`
(`https://arxiv.org/abs/2610.25587`).

None.

## Source & Attribution

- **Title**: *Two Generalizations of the G_0 Dichotomy*
- **Author(s)**: B. Miller
- **Copyright**: Copyright © 2026 B. Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.25587 (`arXiv:2610.25587v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, and proof in `uniformgzero.tex`
is formalized inside `namespace Papers.arxiv_2610_25587` under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` descriptive-set-theoretic carriers:

- **Shared `PaperLib` foundations** (proved under standard Lean axioms):
  - `PaperLib.SetTheory.Descriptive.QuasiBorel`: open-separated families
    (`Descriptive.IsOpenSeparated`), quasi-Borel sets and maps (`Descriptive.IsQuasiBorel`,
    `Descriptive.IsQuasiBorelMap`), subspace extension in pseudometrizable spaces, Baire
    measurability via Banach's category theorem, coincidence with Borel sets in second-countable
    spaces, and Baire-category localization on generalized sequence spaces $\mathbb{N} \to K$.
  - `PaperLib.SetTheory.Descriptive.KappaSouslin`: canonical discrete well-ordered cardinal
    carriers (`Cardinal.Discrete`), $\kappa$-Souslin sets (`Descriptive.IsKappaSouslin`) and their
    disjoint-open cardinality bound, $\kappa^+$-Borel sets and maps
    (`Descriptive.IsKappaPlusBorel`, `Descriptive.IsKappaPlusBorelMap`), well-founded minimal-index
    $\kappa^+$-Borel colorings, projective-to-$\aleph_2$-Borel inclusions, and $\mathrm{MA}(\aleph_1)$
    Baire measurability of $\aleph_2$-Borel sets on second-countable spaces.

- **Paper modules (`Papers/arxiv_2610_25587/`)**:
  - `UniformAnalytic.lean`: Introduction definitions (`IsDigraph`, `IsDigraphHom`, `neDigraph`,
    `IsColoring`, `gZero`, `IsParameterPreserving`, `HasUniformlyAnalyticSections`) and Section 1
    closure properties — countable unions and nonempty countable intersections, continuous parameter-preserving images and
    preimages, localized unions over word
    cylinders, quasi-Borel subsets of
    $(\mathbb{N} \to K) \times (\mathbb{N} \to \mathbb{N})$, and relatively quasi-Borel subsets.
  - `UniformSeparation.lean`: Section 2 separation of disjoint sets with uniformly analytic
    sections by a quasi-Borel set via well-founded tree recursion
    (`exists_isQuasiBorel_separates`) and quasi-Borel
    enlargement of $G$-independent sets (`exists_isQuasiBorel_superset_isSectionIndependent`).
  - `Approximations.lean`: Section 3 approximations, one-step extensions, $\sigma$-configurations,
    terminality, independence of terminal sections (`terminalSet_section_independent`), uniformly analytic sections of terminal sets
    (`terminalSet_hasUniformlyAnalyticSections`), and
    the fusion limit homomorphism construction (`exists_continuous_hom_gZero_of_fusionChain`).
  - `UniformDichotomy.lean`: Section 3 transfinite recursion up to $\kappa^+$, successor
    non-terminality propagation (`uniform_successors`),
    uniform fusion (`uniform_fusion`), the uniform
    $\mathbb{G}_0$ dichotomy (`uniform_gZero_dichotomy`), and
    intended-domain non-vacuity witnesses at $\kappa = \aleph_1$.
  - `TraceProperties.lean`: Section 4 category traces (`categoryTrace`), $\kappa^+$-Borel
    definability (`isKappaPlusBorel_categoryTrace`), stratifications and
    comeager horizontal sections (`isMeagre_compl_horizSection_of_isStratification`), independence transfer (`isIndependent_categoryTrace`), and the concluding consistency remark on failure of
    $\aleph_2$-Borel separation for continuous images of $\aleph_2$-Borel sets under
    $\mathrm{MA}(\aleph_1)$ (`exists_continuous_image_kappaPlusBorel_not_sep_of_ma`).
  - `KappaSouslinDichotomy.lean`: Kanovei's $\kappa$-Souslin $\mathbb{G}_0$ dichotomy
    (`kappaSouslin_gZero_dichotomy`) together with intended-domain
    non-vacuity witnesses at $\kappa = \aleph_1$ and a sharpness witness at $\kappa = 2^{\aleph_0}$
    realizing both branches simultaneously.
