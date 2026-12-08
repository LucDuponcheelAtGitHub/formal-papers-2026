# Normal Spaces via Urysohn's Lemma as a Lifting Property

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Robert Maxton's preprint *Normal Spaces via Urysohn's Lemma as a Lifting Property* (`arXiv:2602.11178`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All definitions, constructions, and theorems in Sections 1–3 of Robert Maxton's preprint *Normal Spaces via Urysohn's Lemma as a Lifting Property* (`arXiv:2602.11178`, `lifting_normal.tex`) were verified and formalized faithfully without mathematical discrepancies. Minor typographical shorthand in the preprint (such as writing `\lambda'(1)=1` for `\lambda'(x)=1` in the piecewise formula for `\lambda(x)` in Section 2, and identifying `0 \in [0, 1]` with `0` in `I_0^1` without an explicit injection symbol) is resolved unambiguously by the mathematical context and formalized cleanly.

## Source & Attribution

- **Title**: *Normal Spaces via Urysohn's Lemma as a Lifting Property*
- **Author(s)**: Robert Maxton
- **Copyright**: Copyright © 2026 Robert Maxton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11178 (`arXiv:2602.11178v1`, dated 2026-01-21); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All statements from Sections 1–3 of the source preprint (`lifting_normal.tex`) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2602_11178`:

1. **Categorical lifting and finite specialization spaces** (`SpecializationSpaces.lean`):
   - Equivalence of `HasLiftingProperty (initial.to X) p` in `TopCat.{u}` with factorization of all continuous maps `X → B` through `p` (including universe-lifted finite target morphisms via `TopCat.uliftFunctor`).
   - Formalization of the introductory five-point specialization spaces `τ` (`TauVertex`) and `τ†` (`TauDualVertex`) and the continuous map `tauToTauDual : C(τ, τ†)` with empty fibers over the closed endpoints `L†` and `R†`.
   - The three-point classifying space `S₃` (`ThreePointBase`) and reversed three-point space (`ThreePointReversed`), with canonical bijections to pairs of disjoint closed (resp. open) subsets and a proof that `S₃` is not normal.

2. **Gavrilovich's doubled-endpoint interval and perfect normality** (`GavrilovichInterval.lean`):
   - Construction of `I↔` (`GavrilovichPoint`) with indistinguishable endpoint pairs `0' ↔ 0` and `1' ↔ 1`, demonstrating why sending `[0, 1]` to a central point fails continuity both into `ThreePointReversed` and into `ThreePointBase`.
   - Formalization of the forced continuous projection `gavrilovichProjection : C(GavrilovichPoint, ThreePointBase)` (sending `{0', 0}` to `0'` and `{1', 1}` to `1'`) and proof that lifting `∅ → X` against `gavrilovichProjection` characterizes `PerfectlyNormalSpace X`.
   - Separating witnesses: `[0, 1]` satisfies the lifting property, whereas the one-point compactification of uncountable discrete `ℝ` (`OnePoint DiscreteReal`) is completely normal and `T₄` yet not perfectly normal, hence fails the lifting property.

3. **Urysohn's lemma as a lifting property for normal spaces** (`UrysohnLifting.lean`):
   - Construction of Maxton's modified interval with doubled endpoints `I₀¹` (`DoubledEndpointInterval`) with asymmetric specializations `0 ⤳ 0'` and `1 ⤳ 1'`, embedding `[0, 1]` as an open subspace.
   - Verification of the strict fiber inclusions `π⁻¹({0'}) ⊂ ι⁻¹({0})` and `π⁻¹({1'}) ⊂ ι⁻¹({1})` and proof of the main equivalence: `NormalSpace X` holds if and only if `initial.to (TopCat.of X)` has the left lifting property against `doubledIntervalProjMap` (in arbitrary universe `u` via `TopCat.uliftFunctor` as well as directly in `Type 0`).

4. **Hoisted lifting property for hereditarily normal spaces** (`HereditarilyNormalLifting.lean`):
   - Construction of the hoisted six-point source space `HoistedNormalSource` and four-point target space `HoistedNormalTarget` (whose open subspace off `oc` is homeomorphic to `ThreePointBase`).
   - Canonical bijection between `C(X, HoistedNormalTarget)` and triples `(O, s, t)` with `O` open and `s, t ⊆ O` disjoint and relatively closed in `O`.
   - Proof that `CompletelyNormalSpace X` holds if and only if `initial.to (TopCat.of X)` has the left lifting property against `hoistedNormalProj`, together with sharpness witnesses showing `HoistedNormalTarget` is normal yet fails complete normality and the hoisted lifting property.

## Module Map

- `Papers/arxiv_2602_11178.lean`: Root umbrella module re-exporting the four formalization modules.
- `Papers/arxiv_2602_11178/SpecializationSpaces.lean`: Initial-object lifting equivalences in `TopCat`, five-point specialization example `τ → τ†`, and three-point spaces `ThreePointBase` and `ThreePointReversed`.
- `Papers/arxiv_2602_11178/GavrilovichInterval.lean`: Gavrilovich's doubled-endpoint space, continuity obstruction checks, characterization of `PerfectlyNormalSpace`, and `OnePoint DiscreteReal` counterexample.
- `Papers/arxiv_2602_11178/UrysohnLifting.lean`: Modified interval `I₀¹`, open embedding of `[0, 1]`, strict fiber inclusions, and lifting characterization of `NormalSpace`.
- `Papers/arxiv_2602_11178/HereditarilyNormalLifting.lean`: Hoisted finite spaces, open-subspace closed-pair classification, lifting characterization of `CompletelyNormalSpace`, and sharpness witnesses.
- `## Formalization Notes`: Formalization formalization notes.

## Related formalizations

- **robertmaxton42/mathlib4 (branch separation, Lean 4 formalization by Robert Maxton)** ([https://github.com/robertmaxton42/mathlib4/tree/separation](https://github.com/robertmaxton42/mathlib4/tree/separation)) — Author's original Lean 4/Mathlib formalization (Mathlib/Topology/Category/Lifting/Separation.lean) of lifting-property characterizations of normal (via Urysohn's lemma) and hereditarily normal spaces accompanying arXiv:2602.11178 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
