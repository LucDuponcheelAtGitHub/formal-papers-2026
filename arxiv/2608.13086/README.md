# Axioms of Continuous Separation (`arXiv:2608.13086`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongqiang Yang and Nada Wu, *"Axioms of Continuous Separation"* (`arXiv:2608.13086`), implemented strictly inside `namespace Papers.arxiv_2608_13086` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Axioms of Continuous Separation*
- **Author(s)**: Zhongqiang Yang, Nada Wu
- **Copyright**: Copyright © 2026 Zhongqiang Yang, Nada Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13086 (`arXiv:2608.13086v2`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Scope**: Every compiled definition, construction, lemma, theorem, corollary, example, and remark proof in `Axioms-of-contiuous-separation_2.tex` (§1–§9, L136–1623) is formalized under standard Lean axioms, with no external axioms or unproven postulates. Section 9 also records six open questions (`Problem` environments at L1596–1622), which are not theorem claims.
- **Standing assumptions (§1, L142)**: The paper assumes all spaces are $T_1$ and non-empty. In Lean, `CT2Space`–`CT4Space` include `[T1Space X]` (and theorems using non-empty closed sets include `[Nonempty X]` where needed), whereas `CT1Space` omits `[T1Space X]` so `ct1Space_iff_t1Space` (`CT1Space X ↔ T1Space X`) is non-trivial.
- **Indexing convention**: The paper uses $\mathbb{N} = \{1, 2, \dots\}$ throughout (e.g. $1/m$ in Theorem `compact metric cp`, $1/n$ in Example `hedgehog`, and $\mathbb{R}^n$ for $n \in \mathbb{N}$). In zero-based Lean `ℕ`, sequence denominators use $1/(n+1)$ and non-$CT_4$ Euclidean space requires `0 < n` (`not_ct4Space_euclideanSpace`), whereas `ct4Space_sphere` holds for all $n \in \mathbb{N}$ (including $n = 0$).
- **Sorgenfrey line**: Formalized on the canonical lower-limit convention $[a, b)$ (`TopologicalSpace.SorgenfreyLine`), which is homeomorphic via negation to the paper's upper-limit convention $(a, b]$ (`sorgenfreyLine_ct2_not_ct3`).

## Formalization Notes

- **Lemma `Fodor` (`Axioms-of-contiuous-separation_2.tex:1453–1457`, `arXiv:2608.13086`)**: The source defines a regular ordinal as $\mathrm{cf}(\alpha) = \alpha$ (L1453) and states Fodor's pressing-down lemma for any regular ordinal $\alpha$, omitting the uncountability hypothesis $\alpha > \omega_0$. As stated, the lemma fails at the countable regular ordinal $\alpha = \omega_0$ (proved under standard Lean axioms in `Papers.arxiv_2608_13086.not_fodor_pressing_down_omega0`, using the regressive map $\xi \mapsto \xi - 1$ on $\omega_0 \setminus \{0\}$, whose fibers are singletons and hence non-stationary). The sharp repaired statement adding `Ordinal.omega0 < α` is proved in `Papers.arxiv_2608_13086.fodor_pressing_down`, and its application in Example `omega1` (which only uses $\alpha = \omega_1$, `fodor_pressing_down_aleph_one`) is unaffected.

## Module Overview

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2608_13086.lean` | Root umbrella re-exporting all 20 formalization modules |
| `Papers/arxiv_2608_13086/Defs.lean` | §1 definitions ($CT_1$–$CT_4$, Remark 1 identifications, homeomorphism transfer) |
| `Papers/arxiv_2608_13086/OptVietoris.lean` | Extended Vietoris hyperspace $\mathrm{Cld}^*(X) = \mathrm{Cld}(X) \oplus \{\emptyset\}$ |
| `Papers/arxiv_2608_13086/Basic.lean` | §2 hierarchy, $CT_1 \iff T_1$, `cap-cup`, and clopen permanence (`clopen-subspace`) |
| `Papers/arxiv_2608_13086/Extensions.lean` | §2 continuous extensions `extension` and `extension-4` |
| `Papers/arxiv_2608_13086/SumPermanence.lean` | §2 topological sum permanence (`sum`, $i = 1,2,3$ iff and $i = 4$ forward/summands) |
| `Papers/arxiv_2608_13086/CT4CompactCP.lean` | §3 finite $CT_4$, Closure Property (CP), `compact metric cp`, `compact convex cp` |
| `Papers/arxiv_2608_13086/CT4Spaces.lean` | §3 cubes $[0,1]^n$ and $\mathbb{I}^\infty$, spheres $\mathbb{S}^n$, Cantor space, `0-dim-CT4` |
| `Papers/arxiv_2608_13086/CT3NotCT4.lean` | §4 `non-T4`, `nocomact-no-CT_4`, `discrete-space`, `gener-T3`, $\mathbb{R}^n$, sum $i=4$ iff |
| `Papers/arxiv_2608_13086/MetricCT3Spaces.lean` | §4 `real-numbers` (all real intervals) and `metric+one-noniso-be-CT3` |
| `Papers/arxiv_2608_13086/HedgehogCT3.lean` | §4 metric hedgehog spaces `Hedgehog I` (`hedgehog`: $CT_3$ and not $CT_4$ for infinite $I$) |
| `Papers/arxiv_2608_13086/CT2NotCT3.lean` | §5 `CT3-imp-second` ($w(Y) = d(Y)$), $2^{\omega_1}$/$\mathbb{I}^m$/$2^m$, and order criterion `CT_2notCT3` |
| `Papers/arxiv_2608_13086/StoneCechHyperfan.lean` | §5 Comfort–Negrepontis (`Stone-compactification`), $\beta D$ subspaces, `SeqHyperfan` |
| `Papers/arxiv_2608_13086/FrechetAndCT1.lean` | §5 $\omega_1$ weight-density remark, strict Fréchet–Urysohn `thm-unique-non-iso-2`, and §4 Remark L826–829 |
| `Papers/arxiv_2608_13086/OrdinalFilterSpaces.lean` | §5b ordinal filter spaces $\alpha^+$ ($CT_2$, $CT_3 \iff \text{metrizable} \iff \mathrm{cf}(\alpha) \le \aleph_0$) |
| `Papers/arxiv_2608_13086/SorgenfreyAndCT1.lean` | §5b Sorgenfrey line $\mathbb{R}_l$ and §6 cofinite / one-point compactification examples |
| `Papers/arxiv_2608_13086/OrdinalVietoris.lean` | §7a Vietoris continuity lemmas on ordinals (`max-continuous`, `continuity-2`, `ordinal-T_2`, `partition`, `continuity-1`) |
| `Papers/arxiv_2608_13086/OrdinalSpaces.lean` | §7b countable ordinals ($CT_3$/$CT_4$), Fodor's lemma (with $\omega_0$ counterexample), and uncountable ordinals (`omega1`, not $CT_2$) |
| `Papers/arxiv_2608_13086/RealSubspaces.lean` | §8a CIP (`rations-general`), subfields of $\mathbb{R}$, proper subfield complements, $\mathbb{Q}$ and $\mathbb{P}$ |
| `Papers/arxiv_2608_13086/ZeroDimGapMap.lean` | §8b gap-interval decomposition of $(-1, 1) \setminus X$, Lemma `n-map`, Lemma `lem-0-dim-closed` |
| `Papers/arxiv_2608_13086/ZeroDimRealSubspaces.lean` | §8b $0$-dimensional closed subspaces of $(-1, 1)$ ($CT_3$ and $CT_4 \iff \text{compact}$) |

## Source Correspondence

- **§1 Definitions & Remark 1** (`Axioms-of-contiuous-separation_2.tex:144–202`):
  - `T4Pairs`, `T3Pairs`, `T2Pairs`, `offDiag`, `pointClosed`, `IsCT4Map`, `IsCT3Map`, `IsCT2Map`, `IsCT1Map`, `CT4Space`, `CT3Space`, `CT2Space`, `CT1Space` (`Defs.lean`).
  - `t3PairsHomeomorphPointClosed`, `t2PairsHomeomorphOffDiag`, `ct3Space_iff_pointClosed`, `ct2Space_iff_offDiag`, `ct1Space_of_homeomorph`–`ct4Space_of_homeomorph` (`Defs.lean`).
- **§2 Basic properties** (`L207–323`):
  - Hierarchy `ct4Space_to_ct3Space`–`ct2Space_to_ct1Space` and `ct1Space_to_t1Space`–`ct4Space_to_normalSpace`; Theorem `T_1-is-CT1` (`ct1Space_iff_t1Space`) (`Basic.lean`).
  - `OptVietorisCloseds` (`OptVietoris.lean`); Lemma `cap-cup` (`continuous_restrictClopen`, `continuous_vietorisUnion`); Theorem `clopen-subspace` (`ct1Space_of_isClopen`–`ct4Space_of_isClopen`) (`Basic.lean`).
  - Lemma `extension` (`continuous_extendCT3Map`) and Lemma `extension-4` (`continuous_extendCT4Map`) (`Extensions.lean`).
  - Theorem `sum`: `ct1Space_sigma_iff`, `ct2Space_sigma_iff`, `ct3Space_sigma_iff`, `ct4Space_sigma_of_finite`, `ct4Space_of_sigma` (`SumPermanence.lean`), and full $i = 4$ characterization `ct4Space_sigma_iff` (`CT3NotCT4.lean`).
- **§3 Examples of $CT_4$-spaces** (`L332–576`):
  - Finite $T_1$ spaces (`ct4Space_of_finite`), Closure Property (`HasClosureProperty`), $[0,1]$ vs. broken segment (`unitInterval_hasClosureProperty`, `triangleBrokenSegment`, `not_hasClosureProperty_triangleBrokenSegment`), Theorem `compact metric cp` (`ct4Space_of_compact_metric_hasClosureProperty`), and Theorem `compact convex cp` (`hasClosureProperty_of_compact_convex_hilbert`, `ct4Space_of_compact_convex_hilbert`) (`CT4CompactCP.lean`).
  - Example `cube` (`ct4Space_unitInterval_fin`, `ct4Space_hilbertCube`), Example `sphere` (`hasClosureProperty_sphere`, `ct4Space_sphere`), Example `Cantor-space` (`ct4Space_nat_bool`, `ct4Space_cantorSet`), and Theorem `0-dim-CT4` (`ct4Space_of_compact_zeroDimensional_metric`) (`CT4Spaces.lean`).
- **§4 Examples of $CT_3$-spaces which are not $CT_4$** (`L588–846`):
  - Theorem `non-T4` (`ct4Space_to_countablyCompactSpace`), Corollary `nocomact-no-CT_4` (`compactSpace_of_metric_ct4Space`), Example `discrete-space` (`discrete_ct3Space`, `discrete_ct4Space_iff`), Lemma `continty-map1` (`continuous_infDist_vietoris`), Lemma `continty-map2` (`continuous_closedGeBall`, `continuous_closedLeBall`), Theorem `gener-T3` (`ct3Space_of_sphericalRegularMetric`), and Example `Euclidean-space` (`ct3Space_euclideanSpace`, `not_ct4Space_euclideanSpace`) (`CT3NotCT4.lean`).
  - Example `real-numbers` (`ct3Space_nonnegReal`, `ct3Space_of_real_interval`, `ct4Space_real_interval_iff`) and Theorem `metric+one-noniso-be-CT3` (`ct3Space_of_metric_unique_nonIsolated`, `ct4Space_iff_compactSpace_of_metric_unique_nonIsolated`) (`MetricCT3Spaces.lean`).
  - Remark following `metric+one-noniso-be-CT3` (L826–829): `ct3Space_iff_metrizableSpace_of_countable_unique_nonIsolated` (`FrechetAndCT1.lean`) and `onePoint_uncountable_discrete_ct1_t2_not_ct2` (`SorgenfreyAndCT1.lean`).
  - Example `hedgehog` (`Hedgehog`, `ct3Space_hedgehog`, `not_ct4Space_hedgehog`) (`HedgehogCT3.lean`).
- **§5 Examples of $CT_2$-spaces which are not $CT_3$** (`L860–1155`):
  - Theorem `CT3-imp-second` (`topologicalWeight_eq_topologicalDensity_subspace_of_ct3`, `metrizableSpace_subspace_of_ct3_separable`), Corollary & Example (`not_ct3Space_of_isEmbedding_cantorOmega1`, `not_ct3Space_unitInterval_pow`, `not_ct3Space_bool_pow`), Theorem `CT_2notCT3` and Remark (`ct2Space_of_unique_nonIsolated_order`, `ct2Space_of_countable_unique_nonIsolated`) (`CT2NotCT3.lean`).
  - Lemma `Stone-compactification` (`topologicalDensity_lt_topologicalWeight_stoneCech_nat`, `exists_stoneCech_topologicalDensity_lt_topologicalWeight`), Example `ex-one-pt-com-uncountable-discrete` (`ct2Space_stoneCech_union_singleton`, `exists_stoneCech_not_ct3Space`, `ct2Space_seqHyperfan`, `not_ct3Space_seqHyperfan`, plus `Ultrafilter` versions) (`StoneCechHyperfan.lean`).
  - Remark after `CT3-imp-second` (`ordinal_omega1_weight_eq_density_not_ct3`) and Theorem `thm-unique-non-iso-2` (`ct3Space_to_frechetUrysohnSpace`, `ct3Space_to_strictlyFrechetUrysohnSpace`) (`FrechetAndCT1.lean`).
  - Ordinal filter spaces $\alpha^+$ (`OrdinalFilterSpace`, `ct2Space_ordinalFilterSpace`, `metrizableSpace_ordinalFilterSpace_iff`, `ct3Space_ordinalFilterSpace_iff_metrizableSpace`, `ct3Space_ordinalFilterSpace_iff`, `ordinalFilterSpace_ct2_not_ct3_of_aleph0_lt_cof`) (`OrdinalFilterSpaces.lean`).
  - Sorgenfrey line $\mathbb{R}_l$ (`sorgenfreyLine_ct2_not_ct3`) (`SorgenfreyAndCT1.lean`).
- **§6 Examples of $CT_1$-spaces which are not $CT_2$** (`L1159–1184`):
  - Example `T_1-not-T_2` (`cofinite_ct1_not_ct2`) and Example `one-point` (`onePoint_uncountable_discrete_ct1_t2_not_ct2`) (`SorgenfreyAndCT1.lean`).
- **§7 Ordinal spaces** (`L1199–1490`):
  - Lemmas `max-continuous`, `continuity-2`, `ordinal-T_2`, `partition`, `continuity-1`, and non-extension remark (`continuous_ordSup`, `continuous_ordMin`, `continuous_ordIcc`, `exists_continuous_ordT2_ct2Map`, `isClopen_ordLeft`–`isClopen_ordMid`, `continuous_ordCutLeft`, `continuous_ordCutRight`, `not_continuous_ordCutLeftExt`) (`OrdinalVietoris.lean`).
  - Examples `countable-ordinal` (`ct3Space_countable_ordinal`), `successive-ordinal-T4` (`ct4Space_countable_succ_ordinal`), Lemma `Fodor` (`not_fodor_pressing_down_omega0`, `fodor_pressing_down`, `fodor_pressing_down_aleph_one`), and Example `omega1` (`not_ct2Space_uncountable_ordinal`) (`OrdinalSpaces.lean`).
- **§8 Subspaces of real numbers** (`L1494–1576`):
  - §8a (`L1494–1545`): CIP (`ContinuousIntervalProperty`), Theorem `rations-general` (`ct2Space_of_continuousIntervalProperty`), subfields & $\mathbb{Q}$ (`ct2Space_subfield_real`, `ct2Space_rat`), proper subfield complements & irrationals (`ct2Space_compl_subfield_real`, `ct2Space_irrational`) (`RealSubspaces.lean`).
  - §8b (`L1547–1576`): Interval decomposition, Lemma `n-map`, and Lemma `lem-0-dim-closed` (`exists_gap_intervals_of_zeroDim_closed_Ioo`, `exists_gap_index_of_zeroDim_closed_Ioo`, `isLocallyConstant_gapIndex`, `exists_continuous_zeroDimClosedIoo_t2Split`, `exists_continuous_zeroDimClosedIoo_ct2Map`) (`ZeroDimGapMap.lean`); Final Example (`ct3Space_of_zeroDim_closed_Ioo`, `ct4Space_iff_compactSpace_of_zeroDim_real`, `ct3Space_and_ct4Space_iff_of_zeroDim_closed_Ioo`) (`ZeroDimRealSubspaces.lean`).
- **§9 Summary and questions** (`L1579–1594`):
  - All positive inclusions and explicit negative witnesses (`not_ct4Space_rat`, `not_ct4Space_irrational` in `RealSubspaces.lean`; `not_ct3Space_stoneCech_nat_insert`, `not_ct3Space_seqHyperfan` in `StoneCechHyperfan.lean`; `not_ct4Space_euclideanSpace` in `CT3NotCT4.lean`; `not_ct2Space_uncountable_ordinal` in `OrdinalSpaces.lean`).

## Verification

- Build: `lake build`
- Axioms: `lake exe axioms --module 'Papers.arxiv_2608_13086'`
- Linter: `lake exe runLinter --no-build`
