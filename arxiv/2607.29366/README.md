# Definability from Factorised Symmetry in Ultrapowers (`arXiv:2607.29366v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mike Stannett, *"Definability from Factorised Symmetry in Ultrapowers
(Affine Geometries and Beyond)"* (`arXiv:2607.29366v1`, `2026-07-31`).

## Source & Attribution

- **Title**: *Definability from Factorised Symmetry in Ultrapowers*
- **Author(s)**: Mike Stannett
- **Copyright**: Copyright © 2026 Mike Stannett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29366 (`arXiv:2607.29366v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled formal definitions, lemmas, propositions, theorems, corollaries, and examples from
`stannett_-_factorised_symmetry_in_ultrapowers.tex` (no figures) are
formalized without `sorry` inside `namespace Papers.arxiv_2607_29366`, exported through
[Papers/arxiv_2607_29366.lean](Papers/arxiv_2607_29366/), building on reusable model-theoretic and
affine-geometric theory in `PaperLib`.

## Formalization Notes

None.

## Module Overview

| Module | Sections & Source Labels | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2607_29366/Defs.lean) | §§2.1–2.2 (`sec:2.1`, `sec:2.2`, `rem:2.3`) | `BaseKind`, `coordPack`, `coordUnpack`, `IsBaseDefinable`, `keyRel`, `keyFormula`, `keyRel_isBaseDefinable` |
| [GeomDefs.lean](Papers/arxiv_2607_29366/GeomDefs.lean) | §§2.3–2.6 (`sec:2.3`–`sec:2.6`, `rem:2.2`) | `CoordGeometry`, `ConcN`, `Conc`, `geomConcN`, `geomConc`, `AffAut`, `Preserves` |
| [UltrapowerGeom.lean](Papers/arxiv_2607_29366/UltrapowerGeom.lean) | §3.1 (`sec:3.1`, `def:3.1`) | `ultrapowerCoordEquiv`, `CoordGeometry.ultrapower`, `CoordGeometry.ultrapowerGeometryEquiv`, `r2PlaneGeometry`, `q2PlaneGeometry`, `f3PlaneGeometry` |
| [UltrapowerInvariance.lean](Papers/arxiv_2607_29366/UltrapowerInvariance.lean) | §§3.2–3.4, §4.2 (`thm:3.2`, `cor:3.4`, `lem:4.3`) | `geomRelExtension`, `simon_ultrapower_criterion`, `geomConcN_of_forall_ultrapower_geom_aut_invariant`, `affinePreservesSentence`, `affinePreserves_ultrapower` |
| [SemilinearErlangen.lean](Papers/arxiv_2607_29366/SemilinearErlangen.lean) | §§4.1–4.2, §§5–7 (`thm:mss26`, `thm:4.1`, `thm:4.2`, `prop:4.4`, `lem:4.5`, `lem:4.6`, `def:5.1`, `thm:6.1`, `rem:6.2`, `lem:7.1`, `thm:7.2`) | `CoordGeometry.IsFFD`, `CoordGeometry.aut_factorisation_of_isFFD`, `CoordGeometry.ultrapower_aut_factorisation_of_isFFD`, `IsSemilinearlyFaithful`, `semilinear_erlangen_characterisation`, `isBaseDefinable_of_mem_geomConcN`, `semilinear_dual_inclusion`, `ffd_erlangen_characterisation`, `ffd_erlangen_tfae`, `ffd_dual_inclusion` |
| [ExamplesNamedScalar.lean](Papers/arxiv_2607_29366/ExamplesNamedScalar.lean) | §8.1 (`sec:8.1`, `prop:8.1`, `rem:8.2`) | `namedScalarLang`, `namedScalarRel`, `namedScalarGeometry`, `namedScalarGeometry_semilinearlyFaithful`, `not_isBaseDefinable_namedScalarRel_of_not_definable`, `not_isFFD_namedScalarGeometry`, `exists_real_not_definable_orderedField`, `exists_real_namedScalarGeometry_faithful_and_not_isFFD` |
| [ExamplesExponential.lean](Papers/arxiv_2607_29366/ExamplesExponential.lean) | §8.2 (`sec:8.2`, `rem:8.3`, `lem:8.4`, `lem:8.5`, `prop:8.6`, `rem:8.7`) | `expFieldLang`, `originRel`, `basisRel`, `expGraphRel`, `expGeometry`, `not_isBaseDefinable_realExpGraph`, `not_isFFD_realExpGeometry`, `expGeometry_affAut_eq_bot`, `expGeometry_ultrapower_affAut_eq_bot`, `expGeometry_semilinearlyFaithful`, `expGeometry_erlangen_every_definable`, `realExpGeometry_erlangen`, `realExpGeometry_expGraph_mem_geomConcN` |
| [CodedSymmetry.lean](Papers/arxiv_2607_29366/CodedSymmetry.lean) | §9.1 (`sec:9.1`, `ass:9.1`, `lem:9.2`, `lem:9.3`, `def:9.4`, `prop:9.5`) | `PowerStructure`, `CodedSymmetrySpec`, `codedSymGroup`, `codedSymGroup_ultrapower_le_aut`, `preserves_ultrapower_of_preserves`, `IsCodedFactorisationFaithful`, `coded_erlangen_characterisation`, `boolSwap_satisfies_ass91`, `boolSwap_isCodedFactorisationFaithful`, `boolSwap_erlangen` |
