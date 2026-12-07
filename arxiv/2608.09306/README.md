# Factorization of Isomorphisms of $(H, \theta)$-Twisted Lie Algebroids

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.09306` (*Factorization of Isomorphisms of $(H,\theta)$-twisted Lie algebroids*, source `Dyn_Twister_Theta.tex`, 2026-08-21).

## Formalization Notes

Notes on two statements in `Dyn_Twister_Theta.tex` (`arXiv:2608.09306`, dated 2026-08-21) whose literal claims require additional hypotheses or refinement. All repairs and compiling counterexamples reside in `Papers.arxiv_2608_09306` under standard Lean axioms.

---

### 1. Missing Connectedness or Nonvanishing-Differential Hypothesis in `Proposition thm:main`

- **Source location**: `Dyn_Twister_Theta.tex`, Proposition `thm:main` (lines 1012–1018).
- **Note**: Proposition `thm:main` asserts that any nonconstant Casimir function `f ∈ Cas(Λ)` produces a conformal Casimir isomorphism `Ψ_f` belonging to `𝒯_mod` (i.e. satisfying `Δ(Ψ_f) = df ≠ 0`). However, as noted immediately afterwards in the remark at lines 1040–1042, if `f` is locally constant then `df = 0` and `Ψ_f ∈ 𝒯_fix`. On a disconnected manifold `M`, a smooth locally constant function taking distinct values on distinct connected components is both nonconstant and Casimir, yet `Δ(Ψ_f) = df = 0` so `Ψ_f ∈ 𝒯_fix` and `Ψ_f ∉ 𝒯_mod`.
- **Compiling counterexample**: `Papers.arxiv_2608_09306.erratum1_thm_main_counterexample` in [`WitnessesAndErrata.lean`](Papers/arxiv_2608_09306/WitnessesAndErrata.lean), built on the disconnected smooth 1-manifold `U = {x : ℝ | x ≠ 0}` equipped with `(0, 0, 0)` and the smooth locally constant function `f(x) = 1_{x > 0}` (`f` is nonconstant and Casimir, yet `¬ IsTMod (conformalCasimirIso S hf)`).
- **Amended formalizations in [`ConformalCasimir.lean`](Papers/arxiv_2608_09306/ConformalCasimir.lean)**:
  - `isTMod_conformalCasimirIso_iff`: `IsTMod (conformalCasimirIso S hf) ↔ df ≠ 0`.
  - `isTMod_conformalCasimirIso_of_mextDeriv_ne_zero`: `df ≠ 0 → IsTMod (conformalCasimirIso S hf)`.
  - `isTMod_conformalCasimirIso_of_not_const`: under `[PreconnectedSpace M]`, nonconstant `f` implies `IsTMod (conformalCasimirIso S hf)`.

---

### 2. Domain and Target-Flux Equivalence in `Theorem thm:structure-fibre (ii)`

- **Source location**: `Dyn_Twister_Theta.tex`, Theorem `thm:structure-fibre` part `(ii)` (lines 1133 and 1157–1161).
- **Note**: Part `(ii)` states that `B ↦ Θ_{f, B}` induces an injection `Ω²(M) / Ann(D) ↪ ℱ_X(df)`. There are two issues with this formulation:
  1. **Partial domain**: As the proof itself remarks at lines 1157–1158, `Θ_{f, B}` is a morphism in `𝒯(M)` only for `2`-forms `B` such that `Θ_{f, B}` is invertible (`Bijective`), and invertibility depends on the class `[B] ∈ Ω²(M) / Ann(D)` (so the map is not defined on all of `Ω²(M) / Ann(D)`).
  2. **Target-flux dependence in `ℱ_X(df)`**: An element of the shift fiber `ℱ_X(df)` (`ShiftFiber S df`) is a pair `(S', Φ)` consisting of both the morphism `Φ : Ω¹(M) ≃ Ω¹(M)` and its target structure `S' = (Λ_f^B, H_f - d_{θ_f} B, θ_f)`. By Lemma `lem:B-equiv`, `B₁ - B₂ ∈ Ann(D)` makes the cotangent maps `Θ_{f, B₁} = Θ_{f, B₂}` equal, but the target `3`-form fluxes `H_f - d_{θ_f} B₁` and `H_f - d_{θ_f} B₂` agree if and only if `d_{θ_f}(B₁ - B₂) = 0`. Thus `B ↦ Θ_{f, B}` descends to `ShiftFiber S df` modulo `Ann(D) ∩ ker(d_{θ_f})`, not modulo `Ann(D)`.
- **Compiling counterexamples in [`WitnessesAndErrata.lean`](Papers/arxiv_2608_09306/WitnessesAndErrata.lean)**:
  - `erratum2a_noninvertible_counterexample`: on `darbouxThetaATP` over `EuclideanSpace ℝ (Fin 2)` with `f = 0`, `B = dx₀ ∧ dx₁` renders `conformalGaugeMap darbouxThetaATP 0 B` non-bijective (`Θ_{0, B}(dx₀) = 0`).
  - `erratum2b_quotient_not_well_defined_on_shiftFiber`: on `S = zeroThetaATP 0` over `EuclideanSpace ℝ (Fin 3)` with `f = 0`, `B₁ = 0` and `B₂ = x₀ dx₁ ∧ dx₂` satisfy `B₁ - B₂ ∈ Ann(D)` (equal in `Ω²(ℝ³) / Ann(D)`) and both define bijective cotangent maps `Θ_{0, Bᵢ} = id`, yet their induced elements of `ShiftFiber S 0` are unequal because `d B₂ = dx₀ ∧ dx₁ ∧ dx₂ ≠ 0`.
- **Amended formalizations in [`TmodConformal.lean`](Papers/arxiv_2608_09306/TmodConformal.lean)**:
  - `conformalGaugeMap_quotient_injOn`: `B ↦ Θ_{f, B}` descends to an injective map on `{ q ∈ Ω²(M) / Ann(D) | ∃ B ∈ q, Bijective (Θ_{f, B}) }` into `End_{C^∞(M)}(Ω¹(M))`.
  - `conformalGaugeIso_shiftFiber_eq_iff`: for invertible `B₁, B₂`, the induced elements in `ShiftFiber S df` are equal if and only if `B₁ - B₂ ∈ Ann(D) ⊓ ker(d_{θ_f})`.
  - `nondegenerate_shiftFiber_equiv`: when `ker Λ♯ = ⊥`, `Ann(D) = ⊥` (`annihilatorTwoForms_eq_bot_of_ker_eq_bot`), restoring the bijection `{ B | Bijective (Θ_{f, B}) } ≃ ShiftFiber S df` (`Corollary cor:nondeg`).

## Source & Attribution

- **Title**: *Factorization of Isomorphisms of $(H,θ)$-twisted Lie algebroids*
- **Author(s)**: Nasser Saipele nansidi, Bertuel Tangue Ndawa, Luc Emery Diekouam Fotso, Emmanuel Fouotsa, Joseph Dongho
- **Copyright**: Copyright © 2026 Nasser Saipele nansidi, Bertuel Tangue Ndawa, Luc Emery Diekouam Fotso, Emmanuel Fouotsa, Joseph Dongho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09306 (`arXiv:2608.09306v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, constructions, lemmas, propositions, theorems, and corollaries in `Dyn_Twister_Theta.tex` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or assumed external hypotheses.

All paper declarations live inside `namespace Papers.arxiv_2608_09306` and are built directly on genuine smooth-manifold, differential-form, Lie-algebroid, and Courant-algebroid carriers (`TauCeti` and `PaperLib`), together with joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℝ (Fin 3)`, and `Circle`.

Two statement discrepancies in the source preprint (omitted connectedness/`df ≠ 0` in `thm:main`, and the domain/quotient formulation of `thm:structure-fibre (ii)`) are documented with explicit compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

### Paper Formalization (`Papers/arxiv_2608_09306/`)

| Module | Sections / Results | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2608_09306.lean`](Papers/arxiv_2608_09306/) | Root export module | Re-exports all modules of `Papers.arxiv_2608_09306` |
| [`ThetaCourant.lean`](Papers/arxiv_2608_09306/ThetaCourant.lean) | §2.1–2.2 (`prop:Courant-theta`, `closedH`, `dirac`, `def_theta_alP`) | `modLieDeriv`, `IsThetaCourantStructure`, `twistedThetaDorfmanBracket`, `IsThetaDiracSubbundle`, `bivectorGraph`, `ThetaATP` |
| [`TwistedCohomology.lean`](Papers/arxiv_2608_09306/TwistedCohomology.lean) | §2.3 (`eq:opcobord`, cotangent Lie algebroid, de Rham map) | `ThetaATP.twistedKoszulBracket`, `ThetaATP.cotangentLieAlgebroid`, `ThetaATP.cochainComplex`, `ThetaATP.cohomology`, `ThetaATP.sharpCohomologyMap_bijective_of_ker_eq_bot` |
| [`GroupoidDelta.lean`](Papers/arxiv_2608_09306/GroupoidDelta.lean) | §3 (`def:morphism`, `thm:groupoid`, `cor:cohom`, `def:Delta`, `prop:Delta-functeur`, `preservation_ancre`) | `ThetaATPIso`, `instGroupoidThetaATP`, `ThetaATPIso.cohomologyIso`, `deltaFunctor`, `tfixSubgroupoid`, `IsTMod`, `map_characteristicKernel` |
| [`TfixGauge.lean`](Papers/arxiv_2608_09306/TfixGauge.lean) | §4 (`prop:Bgauge`, `prop:preserve`, `prop:gauge`, `Gau(M)`, `thm:classification`, Corollary) | `twistedThetaDorfmanBracket_bFieldGauge`, `isThetaDiracSubbundle_map_bFieldGauge`, `gaugeTarget`, `gaugeIso`, `gauSubgroupoid`, `tfix_classification`, `mem_gauSubgroupoid_of_ker_eq_bot` |
| [`ConformalCasimir.lean`](Papers/arxiv_2608_09306/ConformalCasimir.lean) | §5 (`eq:conformal-deformation`, `prop:struct`, `thm:main`, `prop:reduction`, zero structures) | `IsCasimir`, `conformalDeform`, `conformalCasimirIso`, `isTMod_conformalCasimirIso_of_not_const`, `ShiftFiber`, `TfixOut`, `conformalReductionEquiv`, `zeroThetaATP`, `idZeroShiftIso` |
| [`TmodConformal.lean`](Papers/arxiv_2608_09306/TmodConformal.lean) | §5 (`prop:conformal-gauge`, `lem:B-equiv`, `thm:structure-fibre`, `cor:nondeg`, `def:Tcg`, `prop:nogo`) | `conformalGaugeMap`, `conformalGaugeIso`, `annihilatorTwoForms`, `structure_shiftFiber_exact`, `conformalGaugeMap_quotient_injOn`, `conformalGaugeIso_shiftFiber_eq_iff`, `nondegenerate_shiftFiber_equiv`, `tcgSubgroupoid`, `tcgSubgroupoid_disjoint_shiftFiber_of_cohomology_ne_zero` |
| [`WitnessesAndErrata.lean`](Papers/arxiv_2608_09306/WitnessesAndErrata.lean) | Non-vacuity witnesses and formalization notes counterexamples | `darbouxThetaATP_joint_witness`, `twistedPoissonThetaATP3_joint_witness`, `circle_nonexact_shift_witness`, `erratum1_thm_main_counterexample`, `erratum2a_noninvertible_counterexample`, `erratum2b_quotient_not_well_defined_on_shiftFiber` |

### Reusable Background Modules (`PaperLib/`)

- [`PaperLib/Geometry/Manifold/PoissonManifold/BivectorKoszul.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Manifold/PoissonManifold/BivectorKoszul.lean): one-form anchor `oneFormField`, Koszul bracket `oneFormKoszulBracket`, characteristic distribution, Schouten–Nijenhuis trivector `schoutenBivector`, Schouten–Koszul characterization `schoutenBivector_eq_sharpForm_iff`, and conformal bivector scaling `smulBiderivation`.
- [`PaperLib/Geometry/Manifold/PoissonManifold/CotangentEndomorphism.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Manifold/PoissonManifold/CotangentEndomorphism.lean): constant-rank distributions (`HasConstantRank`), equivalence between `C^∞(M)`-linear cotangent endomorphisms and smooth cotangent bundle endomorphisms (`oneFormEndoEquiv`), fiberwise inverse criterion (`oneFormEndoEquiv_bijective_iff`), and smooth partition-of-unity two-form extension (`exists_smoothTwoForm_eq_of_constantRank`).

## Verification

Verified on a single frozen commit via:

```bash
lake build \
  PaperLib.Geometry.Manifold.PoissonManifold.BivectorKoszul \
  PaperLib.Geometry.Manifold.PoissonManifold.CotangentEndomorphism
lake exe runLinter --no-build ...
lake exe axioms --module 'Papers.arxiv_2608_09306'
```
