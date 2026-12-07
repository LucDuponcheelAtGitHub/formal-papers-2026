# Compact localization and co-sobriety of Smyth power spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei Ji and Xiaoquan Xu, *"Compact localization and co-sobriety of Smyth
power spaces"* (`arXiv:2610.14446v1`).

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and examples in
Sections 2–5 of `arXiv:2610.14446v1` are completely formalized in Lean 4 with zero `sorry`s.
Sections 1 (Introduction) and 6 (Conclusions and Declarations) are expository prose; the paper's
Remark 4.6 (`rem:first-direct`) and Example 5.6 (`ex:cocountable`) are also fully formalized.

## Module Map

### Shared Library Extension (`PaperLib`)

- `PaperLib/Topology/DomainTopology/StablyCompact.lean`: canonical `IsStablyCompactSpace`
  (compact, locally compact, coherent, sober $T_0$) and `IsK1HausdorffSpace` ($k_1$-Hausdorff)
  typeclasses, weak Hausdorffness of locally compact coherent sober spaces, co-sobriety of
  locally compact coherent $T_0$-spaces (Zhao–He–Wang, Proposition 4.7), the separation implication
  `IsK1HausdorffSpace → KCSpace` (Clontz–Williams), and separating topological examples.
  Built directly on `PaperLib.Topology.DomainTopology.{CoSober,WeaklyHausdorff,WellFilterification,OpenWellFiltered,Rudin}`,
  `PaperLib.Topology.Hyperspace.Vietoris`, and `PaperLib.Topology.Compactness.StarCompact`.

### Paper Formalization (`Papers.arxiv_2610_14446`)

- [Papers/arxiv_2610_14446.lean](Papers/arxiv_2610_14446/): umbrella module importing all four
  sections below.
- [SmythSobrietyAndSubspaces.lean](Papers/arxiv_2610_14446/SmythSobrietyAndSubspaces.lean): Section 2 preliminaries —
  `coSoberSpace_of_locallyCompact_coherent` (`lem:lc-coherent`), `smyth_specializes_iff` /
  `smyth_nhdsKer_singleton_eq` (`eq:smyth-order`), `hofmannMislove_isCompactSaturated_sInter` and
  `quasiSober_iff_quasiSober_smythPowerSpace` (`thm:sob-smyth`), `saturatedSubspaceSmythHomeomorph`
  (`lem:saturated-subspace`), `isKIrreducible_preimage_of_stableUnderGeneralization`
  (`lem:kirr-subspace`), `coSoberSpace_of_stableUnderGeneralization` (`lem:cosober-saturated`),
  `principalSmythHomeomorph` (`eq:PSK-principal`), `smythUnion` / `continuous_smythUnion`
  (`lem:union-map`), `isStablyCompactSpace_smythPowerSpace` (`lem:stable-preserved`), and
  `isK1HausdorffSpace_of_t2Space` / `kcSpace_of_isK1HausdorffSpace` / `t1Space_of_kcSpace`
  (`lem:separation`).
- [CompactLocalization.lean](Papers/arxiv_2610_14446/CompactLocalization.lean): Section 3 finite Smyth iterates
  `SmythPowerIter`, saturated subspace homeomorphisms `smythIterSubspaceHomeomorph`,
  `smythIterSet_succ_eq_nhdsKer` (`lem:iterate-principal`, `eq:iterate-principal`), continuous
  iterated carrier maps `carrierMapSucc` / `carrierMap` (`eq:carrier-map`, `eq:carrier-union`),
  `mem_smythIterSet_iff_carrierMap_subset` / `carrierMap_least_carrier` (`thm:carrier`,
  `eq:carrier-criterion`), and `coSoberSpace_smythPowerIter_iff_forall_compactSaturated`
  (`thm:localization`).
- [CompactHausdorffCarriers.lean](Papers/arxiv_2610_14446/CompactHausdorffCarriers.lean): Section 4 direct full-Vietoris
  proofs independent of stable compactness, including `smythEquivNonemptyCompacts`,
  `compactSpace_t2Space_nonemptyCompacts` (`lem:vietoris-compact`),
  `isClosed_smythEquivNonemptyCompacts_image` (`lem:family-vietoris-closed`),
  `kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_compact_t2` /
  `coSoberSpace_smythPowerSpace_of_compact_t2` (`thm:compact-Hausdorff`, `eq:union-generator`),
  `coSoberSpace_smythPowerSpace_of_forall_isCompactSaturated_t2` (`cor:first-general`),
  `coSoberSpace_smythPowerSpace_of_isK1HausdorffSpace` (`cor:first-k1`), and
  `coSoberSpace_smythPowerSpace_of_t2Space_direct` /
  `kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_t2Space_direct` /
  `coSoberSpace_smythPowerSpace_of_metrizableSpace_direct` /
  `kIrreducible_smythPowerSpace_eq_nhdsKer_union_of_metrizableSpace_direct` (`rem:first-direct`).
- [StablyCompactIterates.lean](Papers/arxiv_2610_14446/StablyCompactIterates.lean): Section 5 preservation of stable
  compactness across iterates `isStablyCompactSpace_smythPowerIter`,
  `coSoberSpace_smythPowerIter_of_forall_isStablyCompactSpace` (`thm:stable-carriers`),
  `coSoberSpace_smythPowerIter_of_forall_t2Space` (`cor:Hausdorff-carriers`),
  `coSoberSpace_smythPowerIter_of_isK1HausdorffSpace` (`cor:k1`),
  `coSoberSpace_smythPowerIter_of_t2Space` / `coSoberSpace_smythPowerSpace_of_t2Space` /
  `coSoberSpace_smythPowerIter_of_metrizableSpace` / `coSoberSpace_smythPowerSpace_of_metrizableSpace`
  (`cor:Hausdorff-metric`), `quasiSober_and_coSoberSpace_smythPowerIter_of_t2Space`
  (`cor:sober-cosober`), uncountable co-countable examples
  `coSoberSpace_and_not_quasiSober_smythPowerIter_cocountableTopology` /
  `coSoberSpace_and_not_quasiSober_smythPowerIter_cocountableSetNat` (`ex:cocountable`), and
  concrete intended-domain instantiations on `[0, 1]` and `ℝ`.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Compact localization and co-sobriety of Smyth power spaces*
- **Author(s)**: Wei Ji, Xiaoquan Xu
- **Copyright**: Copyright © 2026 Wei Ji, Xiaoquan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14446 (`arXiv:2610.14446v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
