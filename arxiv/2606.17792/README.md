# The Loss of Tension in an Infinite Membrane with Holes of Decaying Spatial Density

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Lukas Early and Stanislav Volkov, *"The Loss of Tension in an Infinite Membrane with Holes of Decaying Spatial Density"* (`arXiv:2606.17792v2`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

Source checked: `article.tex` (Lukas Early and Stanislav Volkov, *"The Loss of Tension in an Infinite Membrane with Holes of Decaying Spatial Density"*, `arXiv:2606.17792v2`).

No formalization notes were found in the compiled theorems, propositions, lemmas, or corollaries of `article.tex`. Every statement in Sections 1–3 was formalized directly as stated, with standard measurability hypotheses on the spatial intensity function `λ` and hole shape map `shape` made explicit for the underlying Poisson random measure `TauCeti.Probability.IsPoissonRandomMeasure`.

## Source & Attribution

- **Title**: *The Loss of Tension in an Infinite Membrane with Holes of Decaying Spatial Density*
- **Author(s)**: Lukas Early, Stanislav Volkov
- **Copyright**: Copyright © 2026 Lukas Early, Stanislav Volkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.17792 (`arXiv:2606.17792v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are formalized in `namespace Papers.arxiv_2606_17792` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 2)`, `TauCeti.Probability.IsPoissonRandomMeasure`, `ProbabilityTheory.germGrainSet`, `convexHull ℝ`, `connectedComponentIn`, and Lebesgue `volume`) and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Paper-to-Lean Correspondence

| Paper reference | Description | Lean declaration (`Papers.arxiv_2606_17792`) | Module |
|:--- |:--- |:--- |:--- |
| Definition 1.1 (hole) | Planar bounded closed convex hole `H` containing its centre `z` in its interior | `IsHole`, `isHole_def` | `Model.lean` |
| Definition 1.2 & Section 1 | Single-stage propagation `ϕ(A) = ⋃_{C ∈ C(A)} hull(C)`, stages `L_k`, limit `L_∞`, and Poisson germ–grain initial sets | `tensionStep`, `lossAt`, `lossLimit`, `unitDiscInitial`, `markedHoleInitial` | `Model.lean` |
| Theorem 2.1 (slow-decay destruction) | Critical threshold `g(r) = (log r)^(-(1/2 - δ))` and a.s. destruction `P(L_∞ = ℝ²) = 1` for unit discs | `destructionIntensityThreshold`, `ae_lossLimit_unitDisc_eq_univ` | `Asymptotics.lean`, `Destruction.lean` |
| Definition 2.2 | Seed discs `B_{R_n}(w_n)` with `w_n = (n log² n, 0)` and `R_n = log^{1-δ} n` | `seedCenter`, `seedRadius`, `seedOuterRadius` | `Asymptotics.lean` |
| Lemma 2.3 (seed disjointness & gap) | Disjointness of seeds for large `n` and gap growth `(ℓ_{n+1} - ℓ_n - R_n - R_{n+1}) / R_n² → ∞` | `exists_seed_disjoint_and_gap` | `Asymptotics.lean` |
| Definition 2.4 | Good seed `B_{R_n}(w_n) ⊆ L_1` regardless of exterior configuration | `IsGoodSeed`, `isGoodSeed_def` | `SeedPropagation.lean` |
| Lemma 2.5 (good seeds) | Sector covering and infinitely many good seeds a.s. | `closedBall_subset_tensionStep_of_sector_hits`, `ae_frequently_isGoodSeed` | `PlanarGeometry.lean`, `SeedPropagation.lean` |
| Definition 2.6 | Parabolic forbidden cone `F_ν(z₀) = {(x, y) : \|y - y₀\| < \|x - x₀\|^{(1-ν)/2}}` | `forbiddenCone`, `forbiddenCone_def` | `PropagationGeometry.lean` |
| Lemma 2.7 (annular propagation) | Annular-sector propagation `B_{u-1}(z₀) ⊆ L_k ⇒ B_u(z₀) ⊆ L_{k+1}` | `closedBall_subset_tensionStep_of_annular_sector_hits` | `PropagationGeometry.lean` |
| Lemma 2.8 (exterior propagation) | Annular propagation outside `F_ν(w_n)` succeeds with probability `≥ 1 - γ_n`, `γ_n → 0` | `exists_propSequence_tendsto_zero` | `SeedPropagation.lean` |
| Corollary 2.9 | Almost-sure destruction `P(L_∞ = ℝ²) = 1` for i.i.d. general convex holes | `ae_lossLimit_markedHole_eq_univ` | `Destruction.lean` |
| Proposition 3.1 (finite total intensity) | Finite total intensity `Λ(ℝ²) < ∞ ⇒ P(L_∞ = ℝ²) = 0` | `nonDestruction_of_finite_intensity`, `unitDisc_nonDestruction_of_finite_intensity` | `StripNonPropagation.lean` |
| Theorem 3.2 (integrable radial bound) | Bounded hole diameter `< D` and integrable decreasing radial upper bound `⇒ P(L_∞ = ℝ²) = 0` | `nonDestruction_of_integrable_antitone_radial_bound` | `StripNonPropagation.lean` |
| Corollary 3.3 | Under Theorem 3.2, every connected component of `L_∞` is bounded a.s. | `ae_isBounded_connectedComponentIn_lossLimit` | `StripNonPropagation.lean` |
| Theorem 3.4 (square-integrable intensity) | Bounded hole diameter `< D` and `∬_{ℝ²} λ(z)² dz < ∞ ⇒ P(L_∞ = ℝ²) = 0` | `nonDestruction_of_integrable_sq_intensity` | `NonPropagation.lean` |
| Problem 3.9 | Open problem on the existence of a sharp phase-transition threshold `γ_{cr}` | `SharpPhaseTransitionProblem` | `Destruction.lean` |

## File Layout

- `Papers/arxiv-2606.17792.lean`: top-level module importing the full formalization.
- `Papers/arxiv-2606.17792/Model.lean`: holes, propagation operators `ϕ`, `L_k`, `L_∞`, and germ–grain configurations.
- `Papers/arxiv-2606.17792/PlanarGeometry.lean`: polar coordinates, equal annular sectors, exact Lebesgue area, and seed-disc covering geometry.
- `Papers/arxiv-2606.17792/PropagationGeometry.lean`: outer-vertex segment bounds, annular propagation geometry, and parabolic forbidden-cone area estimates.
- `Papers/arxiv-2606.17792/Asymptotics.lean`: critical intensity threshold, seed asymptotics, forbidden-cone seed containment, and propagation tail series convergence.
- `Papers/arxiv-2606.17792/SeedPropagation.lean`: good-seed Borel–Cantelli recurrence and exterior annular propagation probability bounds.
- `Papers/arxiv-2606.17792/Destruction.lean`: almost-sure destruction theorems (`Theorem 2.1`, `Corollary 2.9`) and `Problem 3.9`.
- `Papers/arxiv-2606.17792/StripNonPropagation.lean`: finite-intensity non-destruction (`Proposition 3.1`), integrable radial upper-bound non-destruction (`Theorem 3.2`), and boundedness of connected components (`Corollary 3.3`).
- `Papers/arxiv-2606.17792/NonPropagation.lean`: square-integrable intensity non-destruction (`Theorem 3.4`).
