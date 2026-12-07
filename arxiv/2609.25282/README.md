# Intransitive Directed Strongly Regular Graphs with Rank 6 Weisfeiler--Leman Closure

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Štefan Gyürki, *"An infinite family of intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure"*, `arXiv:2609.25282v1` ([https://arxiv.org/abs/2609.25282](https://arxiv.org/abs/2609.25282)).

## Main Results

- **Lower bound on association scheme rank** (`Papers.arxiv_2609_25282.not_isCommAssociationScheme_of_properDSRG_merging`, `Papers.arxiv_2609_25282.six_le_card_of_properDSRG_merging`, `Papers.arxiv_2609_25282.nontrivial_merging_of_properDSRG`, Proposition `\label{ranksix}`): any association scheme admitting a proper directed strongly regular graph (DSRG) as a merging is noncommutative, has rank at least `6`, and uses a nontrivial proper nonempty subset of basis relations.
- **Doubling construction** (`Papers.arxiv_2609_25282.paperDoublingDigraph`, `Papers.arxiv_2609_25282.isProperDSRGWith_paperDoublingDigraph`, Lemma `\label{thm:doubling}`): for every doubly regular tournament `T` of order `4q + 3` (`q ≥ 0`), the doubled digraph `Γ(T)` with block adjacency matrix `[[B, Bᵀ], [B, Bᵀ]]` is a proper DSRG with parameters `(8q + 6, 4q + 2, 2q + 1, 2q, 2q + 1)`.
- **Weisfeiler--Leman closure** (`Papers.arxiv_2609_25282.isAssociationScheme_schemeMatrix`, `Papers.arxiv_2609_25282.not_isCommAssociationScheme_schemeMatrix`, `Papers.arxiv_2609_25282.coherentClosure_paperDoublingDigraph_eq`, `Papers.arxiv_2609_25282.wlRank_paperDoublingDigraph_eq_six`, Proposition `\label{prop:rank}` and Theorem `\label{thm:wl}`): the six-class partition `X(T)` forms a homogeneous noncommutative association scheme of rank `6` coinciding with `WL(Γ(T))`.
- **Automorphisms and non-Schurianness** (`Papers.arxiv_2609_25282.isVertexTransitive_of_extendedAut_transitive`, `Papers.arxiv_2609_25282.paperDoublingIsoEquivExtendedAut`, `Papers.arxiv_2609_25282.not_isVertexTransitive_paperDoublingDigraph`, `Papers.arxiv_2609_25282.not_isSchurianScheme_schemeMatrix`, Lemma `\label{ext}`, Theorem `\label{intrans}`, and Corollary `\label{nsc}`): `Aut(Γ(T)) ≃* Aut±(T)`; if `T` is intransitive, then `Γ(T)` is intransitive and `X(T)` is non-Schurian.
- **Szekeres tournaments** (`Papers.arxiv_2609_25282.isDoublyRegularTournament_szekeresTournament`, `Papers.arxiv_2609_25282.not_isVertexTransitive_szekeresTournament`, Proposition `\label{prop:Szekeres-intransitive}`): for every prime `p ≡ 5 (mod 8)` with `p ≥ 13`, the Szekeres tournament `S_p` of order `2p + 1` is doubly regular and not vertex-transitive (via Carlitz's permutation theorem over `ZMod p`).
- **Infinite family and sporadic constructions** (`Papers.arxiv_2609_25282.thm_main_infinite_family`, `Papers.arxiv_2609_25282.infinitely_many_intransitive_dsrg_wlRank_six`, `Papers.arxiv_2609_25282.thm_main`, `Papers.arxiv_2609_25282.order30_intransitive_dsrg_spec`, `Papers.arxiv_2609_25282.order46_rigid_dsrg_spec`, Theorems `\label{thm:main}`, and Section `\label{rigid}`): for every prime `p ≡ 5 (mod 8)` with `p ≥ 13`, `Γ_p = Γ(S_p)` is an intransitive proper DSRG with parameters `(4p + 2, 2p, p, p - 1, p)` and rank-`6` noncommutative non-Schurian WL-closure, yielding infinitely many such graphs via Dirichlet's theorem, together with concrete `p = 13, 29, 37` instances and the Section 3.6 order-`30` intransitive and order-`46` rigid `(46, 22, 11, 10, 11)` examples.

## Formalization Notes

None.

## Modules

- `Papers/arxiv_2609_25282.lean`: Root umbrella module importing all paper submodules.
- `Papers/arxiv_2609_25282/Defs.lean`: Core definitions (`schemeMatrix`, `paperDoublingDigraph`, `SzekeresVertex`, `szekeresInfty`, `IsFourthPower`, `szekeresCoset`, `szekeresTournament`, `gammaP`, `gammaPScheme`, `intransDRT15`, `rigidDRT23`) and `@[simp, grind =]` / `_def` API.
- `Papers/arxiv_2609_25282/DoublyRegular.lean`: Rank-six lower bound (`ranksix`), doubly regular tournament matrix characterization, and doubling construction (`thm:doubling`).
- `Papers/arxiv_2609_25282/WLClosure.lean`: Six-class association scheme `X(T)` (`prop:rank`) and Weisfeiler--Leman closure equality (`thm:wl`).
- `Papers/arxiv_2609_25282/Automorphisms.lean`: Automorphism group isomorphism `Aut(Γ(T)) ≃* Aut±(T)`, Lemma `ext`, Theorem `intrans`, Corollary `nsc`, and Section 3.6 rigidity criterion.
- `Papers/arxiv_2609_25282/Szekeres.lean`: Fourth-power cosets in `ZMod p`, translation automorphisms, and Szekeres's theorem (`S_p` is doubly regular).
- `Papers/arxiv_2609_25282/SzekeresIntransitive.lean`: Stabilizer of `∞` via Carlitz's theorem and Ito's intransitivity theorem (`prop:Szekeres-intransitive`).
- `Papers/arxiv_2609_25282/SporadicExamples.lean`: Concrete family members (`p = 13, 29, 37`), the order-`15` intransitive DRT (`q = 3`) yielding an order-`30` intransitive DSRG, and the order-`23` rigid non-self-reversed DRT (`q = 5`) yielding a rigid `(46, 22, 11, 10, 11)` DSRG.
- `Papers/arxiv_2609_25282/MainResults.lean`: Theorem `thm:main-infinite-family`, Dirichlet infinitude, Theorem `thm:main`, and `thm_main_nonvacuous_witness`.

## Reusable `PaperLib` Foundations Added

- `PaperLib.Combinatorics.Digraph.DoublyRegularTournament`: doubly regular tournament predicates, two-layer block matrices, and doubling digraph DSRG lemmas.
- `PaperLib.Combinatorics.Digraph.ExtendedAut`: extended automorphism group (automorphisms and anti-automorphisms), index-2 subgroup, and rigidity criterion.
- `PaperLib.Combinatorics.AssociationScheme.Schurian`: Schurian association scheme predicate, scheme automorphism subgroup, and non-Schurianness criterion via Weisfeiler--Leman closure.
- `PaperLib.FieldTheory.Finite.CarlitzPermutation`: Carlitz's theorem characterizing permutations of finite fields preserving `(x - y)^((q - 1) / 2)`.

## Source & Attribution

- **Title**: An infinite family of intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure
- **Author(s)**: Štefan Gyürki
- **Source**: [https://arxiv.org/abs/2609.25282](https://arxiv.org/abs/2609.25282) (`arXiv:2609.25282v1`, `MScript35.tex`)
- **Copyright & License**: Original paper copyright (c) 2026 the author(s), licensed under **CC BY 4.0** ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided as-is without warranties (Section 5).
- **Adaptation Notice**: This Lean 4 formalization is an independent AI-authored adaptation translating and verifying the mathematical definitions, lemmas, and theorems in Lean 4; no endorsement by the original author is implied.
