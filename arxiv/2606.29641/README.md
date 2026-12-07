# Classification of Skew Left Braces with Additive Group Isomorphic to the Infinite Dihedral Group

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Akihide Hanaki, Yuto Sakata, and Hiroki Yoshino**, *"Classification of skew left braces with additive group isomorphic to the infinite dihedral group"* (`arXiv:2606.29641`).

## Source & Attribution

- **Title**: *Classification of skew left braces with additive group isomorphic to the infinite dihedral group*
- **Author(s)**: Akihide Hanaki, Yuto Sakata, Hiroki Yoshino
- **Copyright**: Copyright © 2026 Akihide Hanaki, Yuto Sakata, Hiroki Yoshino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29641 (`arXiv:2606.29641v3`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and appendix verifications in `arXiv:2606.29641` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional hypotheses.

Every paper-specific declaration is scoped inside `namespace Papers.arxiv_2606_29641`, built over Mathlib's infinite dihedral group `DihedralGroup 0` and the holomorph, regular-subgroup, and skew-left-brace infrastructure in `PaperLib.GroupTheory.Holomorph`, `PaperLib.Algebra.SkewBrace.Holomorph`, and `PaperLib.GroupTheory.SpecificGroups.Dihedral`.

## Module Architecture & Section Mapping

| Paper Section | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Section 2 (`§2.1`–`§2.2`) | `Papers/arxiv_2606_29641/Preliminaries.lean` | $\gamma$-maps (`IsGammaMap`, `GammaMap`), $\mathrm{Aut}(G)$-conjugation action (`GammaMap.conjAct`, `GammaMapEquivClass`), associated skew left brace (`GammaMapBrace`), Proposition 2.1 bijections (`isoClassEquivRegularSubgroupConjClass'`, `regularSubgroupConjClassEquivGammaMapClass`, `isoClassEquivGammaMapClass`), and $(a, s)$ coordinates on $D_\infty = \mathtt{DihedralGroup\ 0}$ and $\mathrm{Aut}(D_\infty)$ (`dInfCoordEquiv`, `dInfAut`, `dInfAutEquiv`, Proposition 2.2) |
| Section 4 (`§4.1`–`§4.3`) & Appendices A–C | `Papers/arxiv_2606_29641/GammaMaps.lean` | Coordinate functional equations ($\star$) and ($\star\star$) (`isGammaMap_dInf_iff`, Proposition 4.1), classification for $q(1, 0) = 0$ (Lemmas 4.2–4.3, Propositions 4.4–4.5) and $q(1, 0) = 1$ (Lemmas 4.6–4.8, Proposition 4.9, Lemma 4.10, Proposition 4.11, Appendices A–C), and complete parametrization `gammaParamEquiv` of all $\gamma$-maps on $D_\infty$ by the eight families `gamma1`–`gamma8` (Theorem 4.12) |
| Section 5 | `Papers/arxiv_2606_29641/Equivalence.lean` | Characterization of $\gamma$-maps on $D_\infty$ by $(1, 0)$, $(0, 1)$, and $(2, 0)$ (Lemma 5.1 `gammaMap_dInf_ext_three_points` and classification-free proof `gammaMap_dInf_ext_three_points_direct`), complete 16-row conjugation table for $\gamma_{(i)}^{[b, t]}$, and bijection `gammaMapEquivClassEquivTag` onto the ten canonical representatives indexed by `DInfBraceTag` (Theorem 5.2) |
| Section 3 | `Papers/arxiv_2606_29641/MainResults.lean` | Explicit circle operations `dInfCircleMul` and skew left braces `DInfSkewBrace` for the ten classes `(1)`, `(2,0)`, `(2,1)`, `(3)`, `(4,0)`, `(4,1)`, `(5,0)`, `(5,1)`, `(6,0)`, `(6,1)`, Theorem 3.1 (`existsUnique_dInfSkewBrace_equiv`, `dInfSkewBraceIsoClassEquivTag`, `natCard_skewLeftBraceIsoClass_dInf`), and Corollary 3.2 explicit multiplicative group isomorphisms onto $\mathbb{Z}$, $\mathbb{Z} \times \mathbb{Z}_2$, $D_\infty$, and $D_\infty \times \mathbb{Z}_2$ |
| Umbrella | `Papers/arxiv_2606_29641.lean` | Public re-export of all four modules |
