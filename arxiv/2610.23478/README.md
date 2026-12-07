# Formalization of `arXiv:2610.23478`: Subvariety Intervals and Limit Varieties of Zero Extensions of Mirror-Word Semirings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Subvariety intervals and limit varieties of zero extensions of mirror-word semirings*
- **Author(s)**: Ruijing Wang, Mengya Yue
- **Copyright**: Copyright © 2026 Ruijing Wang, Mengya Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.23478 (`arXiv:2610.23478v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, intermediate lemmas, propositions,
theorems, and corollaries of `arXiv:2610.23478`, targeting additively idempotent semirings
(`AddIdempSemiring` and `FirstOrder.Language.addIdempSemiring` in `PaperLib`).

All theorems in the mirror-word hierarchy — including the finite-basis dichotomy `W_n` is
finitely based iff `n = 1` (combined from the six-identity basis of `W_1` and infinite axiomatic
rank throughout `[W_2, W_∞]`), continuum cardinality and power-set embeddings of `[W_n, W_{n+1}]`,
`[V_n, W_n]` (via `CyclicSep m` in `CyclicSemirings.lean`), and `[V_n, W_∞]`, local finiteness of
`W_∞`, the unconditional proof that `Var(SR_6)` is a limit variety and the unique limit subvariety
of `W_1` (via `OddCycleEl m` in `SR6NFB.lean` and `UniqueLimitW1.lean`), non-Crossness of all `W_n`
(`n ≥ 1`), and the full proof that `U = Var(T_∞)` is a limit variety in `W_n \ V_n` (`n ≥ 2`)
distinct from `Var(SR_6)` — are unconditional under standard Lean axioms.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Comparisons against the external
  limit varieties `L_SG = Var(B_{15})`, `M`, and `V_ac` cited from the unpublished 2026 manuscript
  `ShaoGao26` (X. Shao and Z. Gao, *Finite bases and subvariety intervals of zero extensions of
  flat semirings*, manuscript (2026); `B_{15}`, `M`, and `V_ac` are not defined in
  `arXiv:2610.23478`) take the external varieties `L_SG`, `M`, `V_ac` and their structural
  properties directly as explicit parameters in `varietyU_inter_shaoGaoLSG`,
  `varietyU_incomparable_shaoGaoLSG`, `varietyU_incomparable_shaoGaoM`,
  `five_pairwise_incomparable_limit_subvarieties`, and `mirrorWord_hierarchy_overview` (paired with
  the unconditional `two_pairwise_incomparable_limit_subvarieties` and
  `mirrorWord_hierarchy_overview_unconditional`). All unconditional inclusions
  `S(abc)^0, S(ab)^0, S(a^2)^0, S(a^2, ab)^0, R_3 ∈ W_2`,
  `Var(S(a^2, ab)^0) = Var(S(a^2)^0) ∨ Var(S(ab)^0)`, `Var(S(abc)) ⊂ Var(S(abc)^0)`,
  `Var(S(abc)) ⊂ Var(R_3)`, `Var(S(abc)) ⊆ U ⊆ Mod(ρ_0)`, and `U ⊈ Var(R_3)` are proved
  unconditionally under standard Lean axioms.

## Formalization Notes

- **No source errors or refuted claims:** All 54 compiled statements of `arXiv:2610.23478` are
  formalized with `0` `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with no source mathematical errors or refuted claims.
- **External unpublished manuscript `ShaoGao26` parameterization (`LimitComparison.lean`):**
  The five comparison declarations in [LimitComparison.lean](Papers/arxiv_2610_23478/LimitComparison.lean)
  (`varietyU_inter_shaoGaoLSG` and `varietyU_incomparable_shaoGaoLSG` for
  `prop:exact-intersection`; `varietyU_incomparable_shaoGaoM` for `prop:other-limit`;
  `five_pairwise_incomparable_limit_subvarieties` for `cor:five-limits`; and
  `mirrorWord_hierarchy_overview` for `thm:overview`) compare `U` and `W_n` against three external
  limit varieties — `L_SG = Var(B_{15})`, `M`, and `V_ac` — whose definitions appear only in the
  unpublished 2026 manuscript `ShaoGao26` (X. Shao and Z. Gao, *Finite bases and subvariety
  intervals of zero extensions of flat semirings*, manuscript (2026)) and are absent from
  `arXiv:2610.23478`. As cross-referenced in `## Conditional Hypotheses` above, these declarations explicitly
  parameterize over `L_SG`, `M`, `V_ac` and their cited `ShaoGao26` properties
  (`eq:shao-comparison`, `ShaoGao26` Theorems 1.2 and 22.1, Corollary 7.12, and Proposition 25.3),
  while Shao–Gao Corollary 4.2 (`variety_zeroAdjunction_flatSquare2Linear2_eq_join`:
  `Var(S(a^2, ab)^0) = Var(S(a^2)^0) ∨ Var(S(ab)^0) ⊆ W_n`), the strict ambient inclusions
  `Var(S(abc)) ⊂ Var(S(abc)^0)` and `Var(S(abc)) ⊂ Var(R_3)`, non-vacuity of the `L_SG`
  intersection hypothesis (`varietyU_inter_shaoGaoLSG_nonvacuous`), and the unconditional core
  theorems (`two_pairwise_incomparable_limit_subvarieties`,
  `mirrorWord_hierarchy_overview_unconditional`) are proved directly under standard Lean axioms.
- **Source version metadata:** The staged source provenance records `arXiv:2610.23478` without an
  explicit `vN` version suffix; `arxiv_version` is therefore left unassigned in
  [formalization.yaml](formalization.yaml) rather than guessed.

## Module Map

- [Papers/arxiv-2610.23478.lean](Papers/arxiv_2610_23478/): Root umbrella module exporting all
  sections of the formalization.
- [ZeroExtension.lean](Papers/arxiv_2610_23478/ZeroExtension.lean): Variety predicates, finite-sum term realization, zero
  extensions `S^0`, `cor:absorption`, and `lem:restriction` (§1–§2).
- [MirrorWord.lean](Papers/arxiv_2610_23478/MirrorWord.lean): Mirror words `m_n`, semirings `A_n` and `Â_n`, varieties
  `V_n`, `W_n`, `W_∞`, embeddings, and `lem:basic` (§2).
- [MirrorWordChains.lean](Papers/arxiv_2610_23478/MirrorWordChains.lean): Strict chain inclusions `lem:chains` and local
  finiteness of `W_∞` (`prop:infinite-local`) (§4.1, §4.4).
- [PowerQuotient.lean](Papers/arxiv_2610_23478/PowerQuotient.lean): Power quotients `P_X`, `ind:lem:evaluation`, and finite
  local models `D_{k,X}` (`ind:lem:local`) (§3.1).
- [LocalQuotients.lean](Papers/arxiv_2610_23478/LocalQuotients.lean): Separating identities `δ_m`, central square rigidity
  `ind:lem:center`, `ind:lem:global`, `ind:lem:deletion`, `ind:lem:exchange`, `ind:lem:short`, and
  `ind:lem:long` (§3.2).
- [AxiomaticRank.lean](Papers/arxiv_2610_23478/AxiomaticRank.lean): Evaluation kernels `~_m`, `ind:lem:necessary`,
  `ind:thm:fiber`, and crossing extraction `ind:lem:crossing` (§3.3).
- [AxiomaticObstruction.lean](Papers/arxiv_2610_23478/AxiomaticObstruction.lean): `ind:lem:normal`, `ind:lem:contexts`,
  `ind:lem:realization`, `ind:lem:sparse`, `ind:thm:bound`, `ind:thm:finite`, `ind:thm:main`,
  `cor:individual-rank`, `cor:adjacent-all-NFB`, and `ind:cor:complexity` (§3.4–§3.5).
- [SyntacticQuotients.lean](Papers/arxiv_2610_23478/SyntacticQuotients.lean): Syntactic quotients
  `lem:syntactic-membership` and graph semirings `T_{n,G}` (`lem:adjacent-graph`) (§4.2).
- [CyclicSemirings.lean](Papers/arxiv_2610_23478/CyclicSemirings.lean): Explicit cyclic separating semirings `CyclicSep m`
  (`E_m ∈ V(R_3)`) separating `ε_p` by divisibility (`¬ m ∣ p`), proving `shaoGaoCyclic_exists`
  unconditionally (§4.3).
- [GraphIntervals.lean](Papers/arxiv_2610_23478/GraphIntervals.lean): Homomorphism separation (`lem:adjacent-graph`) and
  `thm:adjacent-cardinality` (§4.2).
- [CyclicIntervals.lean](Papers/arxiv_2610_23478/CyclicIntervals.lean): `lem:SG-cyclic-endpoints`,
  `cor:zero-extension-continuum`, `cor:large-interval-continuum`, and
  `cor:infinite-continuum` (§4.3–§4.4).
- [W1Basis.lean](Papers/arxiv_2610_23478/W1Basis.lean): Normal forms `lem:norm-four` and six-identity basis `lem:six-valid`
  for `W_1` (§5.1).
- [W1Slices.lean](Papers/arxiv_2610_23478/W1Slices.lean), [W1SigmaSlice.lean](Papers/arxiv_2610_23478/W1SigmaSlice.lean),
  [W1RhoSlice.lean](Papers/arxiv_2610_23478/W1RhoSlice.lean): WQO extraction, `SR_6`, `lem:sr6-hsp`, and
  `lem:limit-small-slices` (§5.2–§5.3).
- [W1EtaGraph.lean](Papers/arxiv_2610_23478/W1EtaGraph.lean), [W1EtaMap.lean](Papers/arxiv_2610_23478/W1EtaMap.lean),
  [W1EtaSlice.lean](Papers/arxiv_2610_23478/W1EtaSlice.lean): Bipartite/path encodings and `lem:limit-eta-HFB` (§5.3).
- [SR6NFB.lean](Papers/arxiv_2610_23478/SR6NFB.lean): Odd-cycle semirings `O_{2m+1}` and cycle identities proving
  unconditionally that `V(SR_6)` has infinite axiomatic rank and is not finitely based (§5.3).
- [UniqueLimitW1.lean](Papers/arxiv_2610_23478/UniqueLimitW1.lean): Reduction `lem:limit-fold` and unconditional proof of
  `thm:unique-limit` (`isLimitVariety_variety_sr6` and `eq_variety_sr6`) (§5.3).
- [PathSemiring.lean](Papers/arxiv_2610_23478/PathSemiring.lean): Directed-path semirings `T_k`, `T_∞`, `lem:path-flat`,
  `lem:path-embedding`, `lem:path-NFB`, and `prop:path-separation` (§6.1–§6.2).
- [PathComponents.lean](Papers/arxiv_2610_23478/PathComponents.lean): Flatness criterion, ambient varieties `F` and `D_N`,
  and component decomposition `lem:path-components` (§6.3).
- [BoundedPaths.lean](Papers/arxiv_2610_23478/BoundedPaths.lean): Critical finite semirings and finite subvariety lattice /
  hereditary finite basability of `D_N` (`lem:path-DN-finite-lattice`) (§6.3).
- [PathSubvariety.lean](Papers/arxiv_2610_23478/PathSubvariety.lean): Proper subvariety reduction into `D_k`, `thm:main`,
  `cor:path-distinct`, and unconditional `cor:non-cross` (§1, §6.3–§6.4).
- [LinearWordEmbeddings.lean](Papers/arxiv_2610_23478/LinearWordEmbeddings.lean): Unconditional embeddings `S(abc)^0`,
  `R_3`, `S(ab)^0`, `S(a^2)^0 ∈ W_2`, quotient `T_2 / I ≅ S(abc)`, `U ⊆ Mod(ρ_0)`, and
  `U ⊈ Var(R_3)` (§4.3, §6.4).
- [LimitComparison.lean](Papers/arxiv_2610_23478/LimitComparison.lean): Limit property `thm:path-limit`, unconditional
  Shao–Gao Corollary 4.2 (`FlatSquare2Linear2`) and ambient strictness, Shao–Gao comparison
  `prop:exact-intersection`, `prop:other-limit`, `cor:five-limits`, and main overview
  `thm:overview` (`mirrorWord_hierarchy_overview_unconditional` and
  `mirrorWord_hierarchy_overview`) (§1, §6.3–§6.4).
