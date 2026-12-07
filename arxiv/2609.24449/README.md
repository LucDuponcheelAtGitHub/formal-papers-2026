# arXiv:2609.24449 — Marker endomorphisms for complex Hénon maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ivan Cuezva, *Marker endomorphisms for complex Hénon maps*
([arXiv:2609.24449](https://arxiv.org/abs/2609.24449), `main.tex`).

## Formalization Notes

- General symbolic-dynamics theorems are stated over an arbitrary finite two-symbol discrete
  alphabet `A` with `Fintype.card A = 2` (specializing directly to `{A, B}` via `Bool`), while the
  concrete word examples and small-marker tables use `Bool` with `false` representing `A` and
  `true` representing `B`.
- Two routine tacit index conventions from the prose are made explicit in the formal statements:
  in Section 4's table of `30` automorphisms, `1 ≤ head.length ≤ 2` and `1 ≤ tail.length ≤ 3`
  exclude the trivial empty marker `*` (which is additionally classified in the `31`-element
  statement `mem_smallMarkers31_iff`); in Section 6's generalized one-sided rigidity remark, the
  list `ws` of one-sided markers is nonempty (`ws ≠ []`, as an empty list generates `id ≠ *`).

## Source & Attribution

- **Title**: *Marker endomorphisms for complex Hénon maps*
- **Author(s)**: Ivan Cuezva
- **Copyright**: Copyright © 2026 Ivan Cuezva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24449 (`arXiv:2609.24449v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, remarks, and examples are proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized in full**:
  - Single and compound marker endomorphisms on two-symbol bi-infinite sequences, their realization
    as centered two-sided cellular automata (continuity and shift commutation), worked Section 2
    examples, and the combinatorial generation question from Hubbard's conjecture (Section 2).
  - The saturation criterion: saturation, involutivity, and bijectivity are
    equivalent for every single marker endomorphism, via the near-star and far-from-star non-injectivity lemmas (Section 3).
  - Consequences for Hénon markers: non-bijectivity of `* ω` and `α *`,
    head and tail saturated completions (`\label{prop : complete}` and dual remark), non-bijective
    extensions, `B*BABBAA`, Arai's eight single marker automorphisms under `*`-conjugation, and the
    exhaustive classification of the `30` automorphisms with $1 \le |\alpha| \le 2$,
    $1 \le |\omega| \le 3$ (and `31` when allowing empty head and tail `*`) (Section 4).
  - Compound marker examples: Lipa's involution `[A*BAA, A*BABBA]`, Lipa's non-bijective
    extension `[A*BAA, A*BABBA, B*BBA]`, the order-`4` automorphism
    `[ABBABA*ABBAB, ABBAB*BABBAB, ABBAB*AABBAB]`, and the infinite-order automorphism
    `* ∘ AAB*BAA` (Section 5).
  - Characterization of compound marker endomorphisms as the center-permutive cellular automata
    `P_∞`, one-sided compound-marker rigidity via Hedlund's binary permutive
    rigidity theorem, shift factorization for non-center permutivity, and the combinatorial reduction
    of Hubbard's generation question to non-permutive injective cellular automata (Section 6).
  - The complex Hénon family $H_{b,c}$, its $b \neq 0$ inverse and $b = 0$ quadratic degeneration,
    the Hubbard–Oberste-Vorth trapping bound $[-\beta, \beta]^4$ on the filled Julia set
    $K(H_{b,c})$, and sound interval-arithmetic box enclosures for Arai's exclusion test
    (Section 1 and Appendix A).
- **Outside the formalization**:
  - The analytic/topological construction of the hyperbolic-locus coding and monodromy
    homomorphism $\rho : \pi_1(\mathcal{H}, (b_0, c_0)) \to \mathrm{Aut}(\Sigma_2)$ from cited
    literature (Oberste-Vorth, Ishii–Smillie, Ishii, Shub), Lipa's geometric wake/sheet
    conjecture, Hubbard's full monodromy conjecture, and the large-scale numerical
    $\varepsilon = \eta = 2^{-10}$ box subdivision search in Appendix A.

## Section-to-Module Mapping

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction) | `Papers/arxiv_2609_24449/Henon.lean` | `henonMap`, `henonInv`, `henonHomeomorph`, `henonMap_zero_iterate`, `henonHorseshoeLocus` |
| Section 2 | `Papers/arxiv_2609_24449/Marker.lean` | `twoSymbolFlip`, `MarkerPair`, `markerWordEquiv`, `singleMarkerEndo`, `compoundMarkerEndo`, `compoundMarkerEndo_eq_twoSidedCA`, `HubbardCombinatorialQuestion` |
| Section 3 | `Papers/arxiv_2609_24449/Saturated.lean` | `MarkerPair.IsSaturated`, `involutive_singleMarkerEndo_of_isSaturated`, `not_bijective_singleMarkerEndo_of_head_near`, `not_bijective_singleMarkerEndo_of_head_far`, `singleMarkerEndo_tfae`, `singleMarkerAutOfSaturated` |
| Section 4 | `Papers/arxiv_2609_24449/Consequences.lean` | `not_bijective_emptyHead_singleMarkerEndo`, `exists_head_bijective_singleMarkerEndo`, `exists_head_prefix_not_bijective_singleMarkerEndo`, `bijective_singleMarkerEndo_b_babbaa_bool`, `forall_mem_araiMarkers8_bijective`, `mem_smallMarkers30_iff`, `mem_smallMarkers31_iff` |
| Section 5 | `Papers/arxiv_2609_24449/Compound.lean` | `involutive_lipaInvolutionEndo`, `not_bijective_lipaNonBijEndo`, `orderOf_orderFourAut`, `compoundMarkerEndo_infOrderMarkers_eq_comp`, `orderOf_infOrderAut` |
| Section 6 | `Papers/arxiv_2609_24449/Permutive.lean` | `FInftySet`, `PInftySet`, `range_compoundMarkerEndo_eq_pInftySet`, `bijective_emptyHead_compoundMarkerEndo_iff`, `bijective_emptyTail_compoundMarkerEndo_iff`, `exists_compoundMarkerAut_mul_shift_zpow_of_isPermutiveAt`, `hubbardCombinatorialQuestion_iff_nonPermutive_injective` |
| Appendix A | `Papers/arxiv_2609_24449/Henon.lean` | `henonTrapRadius`, `mem_henonFilledJuliaSet_abs_coords_le_trapRadius`, `RealInterval`, `ComplexBox`, `HenonBox`, `henonBoxStep`, `notMem_henonFilledJuliaSet_of_boxDisjointTrapCube`, `sampleEscapingBox_notMem_henonFilledJuliaSet` |
