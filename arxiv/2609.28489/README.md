# Projective Blowups: A Formal and Multicentered Proof (`arXiv:2609.28489`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Arnaud Mayeux, *Projective blowups: a formal and
multicentered proof* (`arXiv:2609.28489`, submitted `2026-08-13`), carried out under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Projective blowups: a formal and multicentered proof*
- **Author(s)**: A. Mayeux (Arnaud Mayeux)
- **Copyright**: Copyright © 2026 A. Mayeux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28489 (`arXiv:2609.28489v2`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, propositions, theorems, and corollaries in `blowups.tex` (§1–§4) are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with universe-polymorphic statements (`Type u`, `Scheme.{u}`), no unnecessary `[Fintype]` or `[DecidableEq]` binders in public scheme-level APIs (`[Finite _]` is used throughout), and a non-degenerate two-center blowup witness on $\mathbb{A}^2_{\mathbb{Z}}$ along $(X_0, X_1)$ and $(X_0 + 1, X_1)$.

## Architecture and Module Map

- Top-level umbrella: [`Papers/arxiv_2609_28489.lean`](Papers/arxiv_2609_28489/) (`'Papers.arxiv_2609_28489'`, all paper declarations in `namespace Papers.arxiv_2609_28489`).
- Reusable library modules developed for multigraded Rees algebras and projective spectra:
  - [`PaperLib/RingTheory/ReesAlgebra/Multigraded.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/ReesAlgebra/Multigraded.lean): `Ideal.multiReesAlgebra`, `ℕ^{(\iota)}`- and `ℤ^{(\iota)}`-gradings, degree-zero identification, functoriality, and non-zero-divisor persistence in homogeneous localizations.
  - [`PaperLib/RingTheory/GradedAlgebra/HomogeneousSubmonoid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/GradedAlgebra/HomogeneousSubmonoid.lean): Brenner–Schröer homogeneous submonoids (`GradedRing.HomogeneousSubmonoid`), potions, homogeneous saturation, relevance, and `GradedRing.HomogeneousSubmonoid.GoodPotionIngredient`.
  - [`PaperLib/AlgebraicGeometry/ProjectiveSpectrum/MultigradedProj.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/ProjectiveSpectrum/MultigradedProj.lean): `AlgebraicGeometry.MultigradedProj` scheme gluing, chart immersions `ι`, standard affine open cover, fiber product identifications, `toSpecZero`, and `sumOpenCoverHom`.
  - Reuses `PaperLib.AlgebraicGeometry.Blowup.UniversalProperty` (`AlgebraicGeometry.IsBlowupAlong`, `I.blowup`), `TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.{Basic,Stalk}`, `TauCeti.AlgebraicGeometry.IdealSheaf.{OfIdealTop,Affine}`, and `TauCeti.AlgebraicGeometry.Morphisms.Flat.NonZeroDivisors`.

| Module | Source section (`blowups.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Dilatation.lean`](Papers/arxiv_2609_28489/Dilatation.lean) | §3.1–3.4 (`def:multicenter`, `def:dilatation`, `lem:dil-nzd`, `lem:dil-gen`, `thm:dil-univ`, `cor:dil-trivial`, `prop:dil-funct`, flat base change) | `Multicenter`, `Multicenter.largeIdeal`, `Multicenter.PreDil`, `Multicenter.r`, `Dilatation` (`A[F]`), `Multicenter.elemPow_mem_nonZeroDivisors`, `Multicenter.span_elemPow_eq_map_largeIdealPow`, `Multicenter.desc`, `Multicenter.existsUnique_algHom`, `Multicenter.trivialEquiv`, `Multicenter.ofFamilyEquiv`, `Multicenter.functoDilAlg`, `Multicenter.flatBaseChangeEquiv` |
| [`Centres.lean`](Papers/arxiv_2609_28489/Centres.lean) | §2.1–2.3 (`def:preclos`, `def:rel`, `ssec:pullback`, `def:cartier`) | `PreClos`, `RelStructure`, `rel`, `Clos`, `pullbackPreClos`, `pullbackClos`, `IsPrePri`, `IsPreCars`, `IsPri`, `Pri`, `IsCars`, `preClos_ideal_eq_of_rel`, `IsCars.pullback`, `locToPreClos`, `locToClos`, `locToClos_baseChange` |
| [`ClosedImmersion.lean`](Papers/arxiv_2609_28489/ClosedImmersion.lean) | §1.1 (`lem:closed-imm`, Tag `01QN`), §2.4 (`prop:cartier-mathlib`) | `kerSheaf`, `closedImmersion_tfae`, `toPreClos`, `toClos`, `PreClos.isClosedImmersion`, `PreClos.ker_ideal_chart`, `PreClos.mk_eq_toClos_ker`, `IsPrincipalNZDOn`, `isCars_pullback_toClos_iff` |
| [`AffineBlowup.lean`](Papers/arxiv_2609_28489/AffineBlowup.lean) | §3.5–3.6, §4.1 (`def:pres`, `prop:dil-is-potion`, `def:blm`, `prop:blm-cartier`) | `Mu`, `cloMu`, `muMorIso`, `BlMu`, `BlMu.chartRing`, `BlMu.chart`, `BlMu.affineCover`, `BlMu.powersProdChart`, `isCars_pullback_blMu` |
| [`AffineUniversal.lean`](Papers/arxiv_2609_28489/AffineUniversal.lean) | §4.2–4.5 (`prop:aff-uniq`, `prop:aff-exist`, `thm:aff-main`, `prop:bc`) | `projBlowup_unicity_affine`, `blMu_hom_ext_of_comp`, `projBlowup_existence_affine`, `projBlowup_univProp_affine`, `ConceptualBlowup`, `blMuConceptualBlowup`, `baseChangeBlMuOpenIso`, `baseChange_blMu_open`, `baseChange_blMu_open_over` |
| [`GlobalGluing.lean`](Papers/arxiv_2609_28489/GlobalGluing.lean) | §4.6–4.7 (`ssec:overlaps`, `prop:swap`, `ssec:cocycle`, `ssec:global`) | `idealLoc`, `projLoc`, `openPair`, `projLocPair`, `projLocPairSwap`, `projLocPair_swap_existsUnique`, `projLocTriple`, `projLocPairT'`, `projLocPairT'_cocycle`, `preBlGlob`, `BlGlob`, `BlGlob.range_iota_eq_preimage` |
| [`GlobalBlowup.lean`](Papers/arxiv_2609_28489/GlobalBlowup.lean) | §2.3, §4.7–4.8 (`prop:glob-cartier`, `thm:blglob-cartier`, `thm:main-pre`, `prop:rel`, `thm:main`, `cor:terminal`) | `blGlobPreClos`, `blGlob_isCars`, `preProjBlowup_univProp_cars`, `preProjBlowup_univProp`, `preProjBlowup_rel`, `GlobalBlowup`, `globalBlowup_isCars`, `globalBlowup_univProp`, `CartierOver`, `globalBlowupIsTerminal`, `globalBlowup_isTerminal` |
| [`IdealSheaf.lean`](Papers/arxiv_2609_28489/IdealSheaf.lean) | §2.3–2.4 (`cor:mathlib`, Tag `0806` Remark) | `idealSheafBlowup`, `exists_blowup_isEffectiveCartier`, `exists_blowup_isEffectiveCartier_of_isClosedImmersion`, `isBlowupAlong_idealSheafBlowup_punit`, `idealSheafBlowupPUnitIsoPaperLib`, `isBlowupAlong_blMu_punit`, `blMuPUnitIsoPaperLib`, `twoCenterIdeals`, `not_isEffectiveCartier_twoCenterIdealSheaf`, `not_isIso_idealSheafBlowup_twoCenter`, `nontrivial_idealSheafBlowup_twoCenter`, `nontrivial_blMu_twoCenterIdeals` |

## Verification

```bash
lake build \
  PaperLib.RingTheory.ReesAlgebra.Multigraded \
  PaperLib.RingTheory.GradedAlgebra.HomogeneousSubmonoid \
  PaperLib.AlgebraicGeometry.ProjectiveSpectrum.MultigradedProj
lake exe runLinter --no-build \
  PaperLib.RingTheory.ReesAlgebra.Multigraded \
  PaperLib.RingTheory.GradedAlgebra.HomogeneousSubmonoid \
  PaperLib.AlgebraicGeometry.ProjectiveSpectrum.MultigradedProj
lake exe module-system 'Papers.arxiv_2609_28489' \
  PaperLib.RingTheory.ReesAlgebra.Multigraded \
  PaperLib.RingTheory.GradedAlgebra.HomogeneousSubmonoid \
  PaperLib.AlgebraicGeometry.ProjectiveSpectrum.MultigradedProj
lake exe axioms --module 'Papers.arxiv_2609_28489'
```
