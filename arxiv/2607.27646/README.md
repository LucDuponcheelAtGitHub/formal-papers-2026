# Metric Rigidity in Anchored Sobolev Spaces on Intervals (`arXiv:2607.27646v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Min-Ruei Lin, *Metric Rigidity in Anchored Sobolev Spaces on Intervals*
(`arXiv:2607.27646v1`, 2026), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Metric Rigidity in Anchored Sobolev Spaces on Intervals*
- **Author(s)**: Min-Ruei Lin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.27646 (`arXiv:2607.27646v1`); arXiv `math.FA` (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2607.27646/AnchoredSobolev.lean`](Papers/arxiv_2607_27646/AnchoredSobolev.lean) | Section 2 setup: Sobolev space $W^{k,p}(\Omega)$, cone order $\ge_{k,p}$, base-point derivative evaluations, Taylor polynomials, iterated interval integrals, atom-augmented measure $\mu$ | `AnchoredSobolev`, `AnchoredSobolev.derivAt`, `AnchoredSobolev.topDeriv`, `taylorPoly`, `iteratedIntegral`, `augmentedMeasure`, `AnchoredSobolev.le_iff` |
| [`Papers/arxiv-2607.27646/AtomicLp.lean`](Papers/arxiv_2607_27646/AtomicLp.lean) | Anchored norm (2.1), Proposition 2.1, Proposition 2.2, Remark 2.7 | `AnchoredSobolev.norm_eq_of_ne_top`, `AnchoredSobolev.norm_eq_top`, `anchoredSobolevToLpEquiv`, `anchoredSobolevToLpEquiv_isOrderIso`, `basePointChangeOrderIso`, `isLatticeAtom_augmentedLp_iff`, `isNormOneLatticeAtom_augmentedLp_iff` |
| [`Papers/arxiv-2607.27646/CauchyRepresentation.lean`](Papers/arxiv_2607_27646/CauchyRepresentation.lean) | Banach-space completeness, Cauchy single-integral formula (2.2), Problem 1 | `AnchoredSobolev.instCompleteSpace`, `AnchoredSobolev.value`, `cauchyIntegral`, `iteratedIntegral_eq_cauchyIntegral`, `complexCauchyIntegral`, `AnchoredSobolev.value_ae_eq_taylor_add_cauchyIntegral`, `PositiveTingleyProblem` |
| [`Papers/arxiv-2607.27646/OrderIsoStructure.lean`](Papers/arxiv_2607_27646/OrderIsoStructure.lean) | Definition 2.1, Remark 2.4, Lemma 2.5, Theorem 2.6 uniqueness & nested-integral representation | `isPhaseIsometry_anchoredSobolev_iff`, `isNormAdditiveMap_anchoredSobolev_iff`, `isComplexLinearIsometricOrderIso_anchoredSobolev_iff`, `linfty_starAlgEquiv_iff_isComplexLinearIsometricOrderIso`, `atomPermutation_of_isOrderIso`, `apply_inl_eq_of_isOrderIso`, `restrictAtomless_of_isOrderIso`, `unique_complexLinearIsometricOrderIso_of_eqOn_positiveUnitSphere`, `anchoredSobolev_isOrderIso_representation` |
| [`Papers/arxiv-2607.27646/Rigidity.lean`](Papers/arxiv_2607_27646/Rigidity.lean) | Section 3 structural implications (`(2) ⇔ (1)`, `(2) ⇒ (3), (4), (5)`, `(4) ⇒ (3), (5)`, strict convexity & bijectivity for `(5)`), Remark 3.2(2) | `eq_of_isComplexLinearIsometricOrderIso`, `affineLpOrderIso`, `exists_isComplexLinearIsometricOrderIso_of_eq`, `positiveUnitSphereIsometryEquiv_of_isOrderIso`, `exists_positiveUnitSpherePhaseIsometry_of_isOrderIso`, `exists_positiveUnitSphereNormAdditive_of_isOrderIso`, `isometry_and_isNormAdditive_of_isPhaseIsometry`, `strictConvexSpace_anchoredSobolev`, `bijective_of_surjective_isNormAdditiveMap` |
| [`Papers/arxiv-2607.27646/SphereExtension.lean`](Papers/arxiv_2607_27646/SphereExtension.lean) | Proposition 2.3, full Theorem 2.6, affirmative solution to Problem 1, full Theorem 3.1 (`(1)–(4)` for $1 \le p \le \infty$; `(1)–(5)` for $1 < p < \infty$; unique extensions), Remark 3.2(1), concrete witnesses | `existsUnique_lp_isometricOrderIso_of_positiveUnitSphere`, `existsUnique_linfty_starAlgEquiv_of_positiveUnitSphere`, `anchoredSobolev_orderIso_cauchyRepresentation`, `existsUnique_anchoredSobolev_orderIso_of_positiveUnitSphere_isometry`, `positiveTingleyProblem_anchoredSobolev`, `anchoredSobolev_rigidity_tfae`, `anchoredSobolev_rigidity_tfae_of_lt`, `existsUnique_extension_of_surjective_isometry`, `existsUnique_extension_of_surjective_phaseIsometry`, `existsUnique_extension_of_surjective_isNormAdditiveMap`, `exists_positiveUnitSphereNormAdditive_of_rigidity` |
| [`Papers/arxiv-2607.27646.lean`](Papers/arxiv_2607_27646/) | Umbrella export | Re-exports all six modules under `namespace Papers.arxiv_2607_27646` |

## Reusable `PaperLib` Foundations

Paper-independent positive-sphere Tingley and norm-additive extension results for ordered $L^p$ and continuous-function spaces live in `PaperLib/Analysis/Normed/PositiveSphere/`:

- `PaperLib.Analysis.Normed.PositiveSphere.Basic` — `positiveUnitSphere`, `IsPhaseIsometry`, `IsNormAdditiveMap`, `IsComplexLinearIsometricOrderIso`, `Order.IsLatticeAtom`, and sphere-restriction properties.
- `PaperLib.Analysis.Normed.PositiveSphere.LpComplex` — real-imaginary decomposition and complexification of isometric order isomorphisms on $L^p(\mu)$ (`1 ≤ p ≤ ∞`) and Gelfand–Banach–Stone characterization of $*$-isomorphisms on $L^\infty(\mu)$.
- `PaperLib.Analysis.Normed.PositiveSphere.LpConeExtension` — positive-cone simple-function density extension engine (`1 ≤ p < ∞`) and $L^1(\mu)$ positive-sphere Tingley extension via metric betweenness and midpoint halving.
- `PaperLib.Analysis.Normed.PositiveSphere.ContinuousMapExtension` — Urysohn–compactness positive-sphere Tingley extension on $C(K, \mathbb{R})$ and Gelfand transport to $L^\infty(\mu; \mathbb{C})$.
- `PaperLib.Analysis.Normed.PositiveSphere.LpIsometryExtension` — strict-convexity $L^p(\mu)$ positive-sphere Tingley extension for $1 < p < \infty$ and unified $1 \le p \le \infty$ theorem across arbitrary measure spaces.
- `PaperLib.Analysis.Normed.PositiveSphere.LpNormAdditive` — uniform- and strict-convexity positive-sphere norm-additive extension on $L^p(\mu)$ for $1 < p < \infty$ across arbitrary measure spaces.

## Scope

All definitions, propositions, lemmas, theorems, remarks, and external $L^p$ positive-sphere extension prerequisites cited in `arXiv:2607.27646v1` (including Leung–Ng–Wong 2021 Theorems 11(b) & 16 and Hao–Dong–Li 2022 Theorem 2.6) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero conditional assumptions.
