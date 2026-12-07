# Rendering Separoid Information: Rate--Distortion Reconstruction of Convex Apartness Scenes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, and information-theoretic and
convex-geometric results in *Rendering Separoid Information: Rate--Distortion Reconstruction of
Convex Apartness Scenes* (`arXiv:2606.18486v1`).

## Formalization Notes

Formalization notes for Faruk Alpay and Baris Basaran, *Rendering Separoid Information:
Rate--Distortion Reconstruction of Convex Apartness Scenes* (`arXiv:2606.18486v1`).

* **Open witnessing-cone boundary at integer `1 / γ`**: In Section 9 (`main.tex` lines 708--713),
  each separated pair's witnessing cone `{u ∈ S¹ : s_{A,B}(u) > 0}` is an open arc on `S¹` of
  angular width at most `π` (`witnessingAngles_eq_periodic_Ioo`). When `1 / γ = N ∈ ℕ` and an
  open witnessing arc has exact width `γ · 2π = 2π / N` with an endpoint on the unshifted
  equispaced grid `2πk / N` (for instance `γ = 1 / 2` and the planar two-point scene
  `V 0 0 = (0, 0)`, `V 1 0 = (0, 1)`, whose open witnessing cone is `(0, π)`), the
  `N = ⌈1 / γ⌉ = 2` unshifted equispaced directions `(1, 0)` and `(-1, 0)` miss the open arc
  (`not_equispaced_ceil_cover_polytope_boundary_witness`). Sharp variants are proved for strict
  arc width `> γ · 2π` (`equispaced_planarDirs_cover_polytope_of_lt`), for `⌊1 / γ⌋₊ + 1`
  unshifted equispaced views (`equispaced_floor_add_one_planarDirs_cover_polytope`), and for
  `⌈1 / γ⌉` equispaced views with a phase offset
  (`exists_phase_equispaced_planarDirs_cover_polytope`).
* **Totalization guard in `variational_mutualInfoRV_le`**: Since `Real.log` in Mathlib is
  totalized with `Real.log 0 = 0` and Bochner integrals of non-integrable functions default to `0`,
  for general measurable observation spaces `Y` the decoder distribution `q : Y → α → ℝ` is assumed
  positive `P`-almost everywhere on `(Y ω, Z ω)` with `P`-integrable `ω ↦ Real.log (q (Y ω) (Z ω))`
  (specializing in `variational_mutualInfoRV_le_fintype` to `q y z = 0 → P(Z = z, Y = y) = 0`).

## Source & Attribution

- **Title**: *Rendering Separoid Information: Rate--Distortion Reconstruction of Convex Apartness Scenes*
- **Author(s)**: Faruk Alpay, Baris Basaran
- **Copyright**: Copyright © 2026 Faruk Alpay, Baris Basaran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18486 (`arXiv:2606.18486v1`); arXiv cs.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2606_18486` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content (Sections 3–9)**:
  - Combinatorics of disjoint non-empty site pairs (`3 ^ n + 1 - 2 ^ (n + 1)` ordered and
    `(3 ^ n + 1 - 2 ^ (n + 1)) / 2` unordered pairs, plus Table 1 sizes for `n ∈ {5, 6, 7}`),
    finite separoids (`ApartnessTable`), convex-hull apartness realization (`sceneApartnessTable`),
    maximal separations, minimal Radon partitions, antichain properties, and **Proposition 1**
    (`prop:skeleton`: the certificate skeleton uniquely determines the full apartness table).
  - Consequence cones (`Down(A, B)`, `Up(A, B)`), exact consequence weights
    `w_M = (2^|A| - 1)(2^|B| - 1)` and `w_P = 3^(n - |A| - |B|)`, Hamming distortion `d_H`,
    certificate-aware distortion `d_sep`, identity of indiscernibles (`d_sep(Σ₁, Σ₂) = 0 ↔ Σ₁ = Σ₂`),
    and the consequence-dominance bound `d_H(Σ₁, Σ₂) ≤ d_sep(Σ₁, Σ₂)`.
  - Polytope scenes on `ConvexBody`, support functions, group support functions, signed separation
    margins `s_{A,B}(u) = -h_A(u) - h_B(-u)`, orthographic shadows, soundness (zero false
    separations), hyperplane-separation completeness, and barycentric Radon witness equivalence.
  - Log-sum-exp soft max margin `Δ_{A,B}(τ)`, sandwich inequalities and `τ → 0⁺` convergence to
    `max_ℓ s_{A,B}(u_ℓ)`, softmax direction distribution and directional entropy bounds,
    geometric rate `R(V)`, separation and certificate losses, viewpoint robustness `R_view(V)`,
    graphics regularity `G(V)`, and the combined objective `J`.
  - Variational mutual-information lower bound for general measurable observation spaces `Y`,
    normalized information score `IS ∈ [0, 1]`, pipeline data-processing inequality
    `I(Σ; Σ̂) ≤ I(Σ; Y) ≤ I(Σ; V) ≤ H(Σ)`, inverted binary Fano error floor
    `H_b⁻¹((1 - IS) H(σ)) ≤ p_e` for general measurable observations `Y`, monotonicity and
    submodularity of viewpoint coverage with the `(1 - 1/e)` greedy approximation guarantee, and
    planar polytope witnessing-cone open-arc geometry with sharp circle-arc stabbing bounds.
- **Outside formalization scope**: empirical neural-network decoder training, Adam optimization
  trajectories, and synthetic rendering experiments reported in Section 9.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_18486/Separoid.lean` | Section 3 (`sec:source`) | `disjointPairs`, `card_disjointPairs`, `unorderedDisjointPairs`, `table_one_sizes`, `ApartnessTable`, `sceneApartnessTable`, `maximalSeparations`, `minimalRadonPartitions`, `bit_eq_true_iff_exists_maximalSeparation`, `bit_eq_false_iff_exists_minimalRadon`, `eq_of_skeleton_eq`, `exists_planar_radon_scene_with_skeleton` |
| `Papers/arxiv_2606_18486/Distortion.lean` | Section 5 (`sec:distortion`) | `downSet`, `upSet`, `downWeight`, `upWeight`, `card_downSet`, `card_upSet`, `hammingDistortion`, `certificateDistortion`, `certificateDistortion_eq_zero_iff`, `hammingDistortion_le_certificateDistortion` |
| `Papers/arxiv_2606_18486/SupportChannel.lean` | Sections 4, 7, 8 | `PolytopeScene`, `siteBody`, `siteSupport`, `siteSupport_eq_sup'`, `mem_siteBody_iff_forall_inner_le`, `groupSupport`, `signedMargin`, `orthographicShadow`, `disjoint_convexHull_of_signedMargin_pos`, `exists_unit_signedMargin_pos_of_disjoint`, `not_disjoint_convexHull_iff_exists_barycentric_witness` |
| `Papers/arxiv_2606_18486/RateDistortionObjective.lean` | Sections 6 & 7 | `softMaxMargin`, `finset_sup'_le_softMaxMargin`, `softMaxMargin_le_finset_sup'_add`, `tendsto_softMaxMargin_zero`, `directionDistribution`, `directionalEntropy`, `coordinateRate`, `geometryRate`, `separationLoss`, `certificateLoss`, `viewpointRobustness`, `graphicsRegularity`, `fullObjective` |
| `Papers/arxiv_2606_18486/Viewpoints.lean` | Sections 8 & 9 | `IsViewCertified`, `isViewCertified_siteBody_iff_signedMargin_pos`, `viewCoverage`, `isSubmodular_viewCoverageCount`, `greedy_viewCoverage_approx`, `witnessingAngles_eq_periodic_Ioo`, `equispaced_planarDirs_cover_polytope_of_lt`, `equispaced_floor_add_one_planarDirs_cover_polytope`, `exists_phase_equispaced_planarDirs_cover_polytope`, `not_equispaced_ceil_cover_polytope_boundary_witness`, `equispaced_views_cover_arcs`, `equispaced_planarDirs_cover_arcs` |
| `Papers/arxiv_2606_18486/ChannelAndViewpoints.lean` | Sections 4 & 9 | `variational_mutualInfoRV_le`, `variational_mutualInfoRV_le_fintype`, `normalizedInfoScore`, `mutualInfoRV_div_shannonEntropyRVReal_mem_Icc`, `pipeline_data_processing`, `invBinEntropy`, `binary_apartness_bit_fano`, `binary_apartness_bit_fano_infoScore`, `binary_apartness_bit_fano_entropy` (plus re-exports of `Viewpoints`) |
