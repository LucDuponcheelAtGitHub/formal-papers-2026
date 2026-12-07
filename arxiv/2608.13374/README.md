# Nearly Sharp Comparison Results for Sliced and Max-Sliced Wasserstein Distances

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.13374v1` inside `namespace Papers.arxiv_2608_13374`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorems 1.1, 1.3, and 1.5, Lemma 4.1(i)–(iii) in all dimensions `d ≥ 2`, and the planar (`d = 2`) case of Lemma 4.1(iv) and Theorem 1.4 are formalized positively, while in dimensions `d ≥ 3` equation (4.2) and Lemma 4.1(iv) are formally refuted on the unshifted subcube-center lattice `Λ_M` (with the dependent `d ≥ 3` case of Theorem 1.4 explicitly omitted/open; see `## Formalization Notes`).

## Formalization Notes

The following statement discrepancy was identified during formalization of Section 4 (`main_ams.tex:687–757`, `arXiv:2608.13374v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All results in Sections 2 and 3 (Theorems 1.1, 1.3, and 1.5), parts (i)–(iii) of Lemma 4.1 in all dimensions `d ≥ 2`, and the planar case `d = 2` of Lemma 4.1(iv) and Theorem 1.4 hold without modification.

### 1. Unshifted Subcube-Center Grid Discrepancy in Dimensions `d ≥ 3` — Equation (4.2) (`main_ams.tex:698–700`) and Lemma 4.1(iv) (`main_ams.tex:706–714`)

- **Compiled statements (`main_ams.tex:691–714`, `arXiv:2608.13374v1`)**:
  Fixing an integer `M > 1`, Section 4 defines `h := 2 / (2M + 1)`, `N := (2M + 1)^d`, the deterministic centered subcube-center lattice (`centeredGrid d M`)
  $$\Lambda_M := \{h j : j \in \{-M, \dots, M\}^d\} \subseteq Q := [-1, 1]^d,$$
  `μ := Unif(Q)`, and `ν := N⁻¹ ∑_{y ∈ Λ_M} δ_y` (`main_ams.tex:691–696`, equation (4.1)). For `P_{θ, t} := Q ∩ {x ∈ ℝ^d : ⟨x, θ⟩ ≤ t}`, equation (4.2) (`main_ams.tex:698–700`) cites Theorems 1 and 2 of W. W. L. Chen and G. Travaglini (*Acta Arithmetica* 146, 2011, no. 3, 203–214) as asserting that for every `d ≥ 2` there exists `c_d > 0` such that
  $$\sup_{t \ge 0} \int_{\mathbb{S}^{d-1}} \bigl|\operatorname{card}(\Lambda_M \cap P_{\theta, t}) - N 2^{-d} |P_{\theta, t}|\bigr|\,d\sigma_d(\theta) \le c_d (\log N)^d,$$
  and Lemma 4.1(iv) (`main_ams.tex:706–714`) deduces that there exists `C_d > 0` such that
  $$SW_{1, 1}(\mu, \nu) \le C_d \frac{(\log N)^d}{N}.$$

- **Source of the discrepancy**:
  Theorem 1 of Chen and Travaglini (2011) is an *existential* theorem: by averaging over translations of a regular grid, it proves that for every `N` there *exists* an `N`-point distribution `P ⊆ [-1, 1]^d` whose spherical `L^1(𝕊^{d-1})` half-space discrepancy is `O_d((log N)^d)`. It does not assert this bound for the fixed, unshifted deterministic subcube-center grid `Λ_M` when `d ≥ 3`.

- **Exact moment obstruction for `d ≥ 3`**:
  Let `D_{d, M}(θ, t) := card(Λ_M ∩ P_{θ, t}) - N 2^{-d} |P_{θ, t}|` (`NumberTheory.Discrepancy.halfSpaceDiscrepancy`). For every `d ≥ 2`, `M ∈ ℕ`, and unit vector `θ ∈ 𝕊^{d-1}`, the directional second moments of `Λ_M` and `Q` are isotropic:
  $$\sum_{y \in \Lambda_M} \langle \theta, y \rangle^2 = (2M + 1)^{d - 2}\,\frac{4 M (M + 1)}{3}, \qquad \int_Q \langle \theta, x \rangle^2\,dx = \frac{2^d}{3}.$$
  Because `ν` concentrates mass at the center of each subcube of side length `h = 2 / (2M + 1)` rather than spreading mass across the subcube (which has one-dimensional variance `h^2 / 12 = 1 / (3 (2M + 1)^2)`), symmetrizing `θ` and `-θ` yields the direction-independent threshold-moment identity (`NumberTheory.Discrepancy.integral_mul_halfSpaceDiscrepancy`):
  $$\int_0^{\sqrt{d}} t\,D_{d, M}(\theta, t)\,dt = \frac{(2M + 1)^{d - 2}}{12}.$$
  - **Planar regime (`d = 2`)**: When `d = 2`, `(2M + 1)^{2 - 2} / 12 = 1 / 12` is independent of `M`, and both equation (4.2), Lemma 4.1(iv), and Theorem 1.4 hold unconditionally under standard Lean axioms (`Papers.arxiv_2608_13374.sphericalSlicedWassersteinEDist_cube_grid_two_le`, `Papers.arxiv_2608_13374.exists_cube_grid_lattice_props_two`, `Papers.arxiv_2608_13374.exists_discrete_voronoi_lower_bound_two`).
  - **Higher-dimensional regime (`d ≥ 3`)**: Whenever `d ≥ 3`, `(2M + 1)^{d - 2} / 12` grows polynomially in `M` (at rate `N^{1 - 2/d}`). Integrating over `θ ∈ 𝕊^{d-1}` gives
    $$\sup_{t \ge 0} \int_{\mathbb{S}^{d-1}} |D_{d, M}(\theta, t)|\,d\sigma_d(\theta) \ge \frac{(2M + 1)^{d - 2}}{6 d},$$
    refuting equation (4.2) for every `d ≥ 3`, while bounding `t D_{d, M}(θ, t) ≤ √d |D_{d, M}(θ, t)|` on `[0, √d]` gives, in every direction `θ` and hence after averaging over `𝕊^{d-1}`,
    $$SW_{1, 1}(\mu, \nu) \ge \frac{1}{12\sqrt{d}\,(2M + 1)^2} = \frac{(2M + 1)^{d - 2}}{12\sqrt{d}\,N},$$
    which exceeds `C_d (log N)^d / N` for all sufficiently large `M` whenever `d ≥ 3`, giving a counterexample to Lemma 4.1(iv). Moreover, because `W_1(μ, ν) ≤ (√d / 2) h = √d / (2M + 1)`, the unshifted grid pair `(μ, ν)` has ratio `W_1(μ, ν) / SW_{1, 1}(μ, ν) = O_d(M) = O_d(K_{μ, ν}^{1/(d - 1)})`, which for `d ≥ 3` does not attain the almost-linear `K / (log(K + 1))^d` growth claimed in the proof of Theorem 1.4 (`main_ams.tex:751–757`).

- **Formalized declarations (`Papers/arxiv_2608_13374/DiscreteLowerBound.lean`)**:
  - Quantitative `SW_{1, 1}` lower bounds (`2 ≤ d`): `Papers.arxiv_2608_13374.ofReal_div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_cube_grid`, `Papers.arxiv_2608_13374.div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_toReal_cube_grid`.
  - Standing-hypothesis non-vacuity witness: `Papers.arxiv_2608_13374.cube_grid_standing_hypotheses_nonvacuous`.
  - Disproofs of equation (4.2): `Papers.arxiv_2608_13374.not_exists_centeredGrid_halfSpaceDiscrepancy_bound_of_three_le`, `Papers.arxiv_2608_13374.not_forall_exists_centeredGrid_halfSpaceDiscrepancy_bound`.
  - Disproofs of Lemma 4.1(iv): `Papers.arxiv_2608_13374.not_exists_sphericalSlicedWassersteinEDist_cube_grid_le_of_three_le`, `Papers.arxiv_2608_13374.not_exists_sphericalSlicedWassersteinEDist_toReal_cube_grid_le_of_three_le`, `Papers.arxiv_2608_13374.not_forall_exists_sphericalSlicedWassersteinEDist_cube_grid_le`, `Papers.arxiv_2608_13374.not_forall_exists_cube_grid_lattice_props`.
  - Downstream result omitted/open for `d ≥ 3`: Theorem 1.4 (`main_ams.tex:183–188`, proof at `main_ams.tex:751–757`) in dimensions `d ≥ 3` is kept explicitly omitted/open downstream of the refuted Lemma 4.1(iv) (while planar Theorem 1.4 at `d = 2` is formalized unconditionally in `Papers.arxiv_2608_13374.exists_discrete_voronoi_lower_bound_two` and `Papers.arxiv_2608_13374.exists_discrete_voronoi_lower_bound_two_toReal`). Repairing Theorem 1.4 for `d ≥ 3` using an existential translated grid from Chen–Travaglini Theorem 1 (rather than the fixed unshifted lattice `Λ_M`) is a non-trivial modification not present in the source proof, as it would require both formalizing Chen–Travaglini Theorem 1 in dimensions `d ≥ 3` and proving that the resulting translated point set still satisfies Condition 1 (`VoronoiCondition`), `W_1(μ, ν) ≳_d h`, and `K_{μ, ν} asymp_d M^{d - 1}`.

## Source & Attribution

- **Title**: *Nearly Sharp Comparison Results for sliced and max-sliced Wasserstein distances*
- **Author(s)**: Jonathan Niles-Weed, Jacob Shkrob
- **Copyright**: Copyright © 2026 Jonathan Niles-Weed, Jacob Shkrob (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13374 (`arXiv:2608.13374v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, intermediate lemmas, positive theorems, and higher-dimensional counterexample theorems for `arXiv:2608.13374v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Euclidean, Stiefel, real projective, and Wasserstein carriers (`EuclideanSpace ℝ (Fin d)`, `TauCeti.wassersteinEDist`, `MeasureTheory.sphericalSlicedWassersteinEDist`, `MeasureTheory.slicedWassersteinEDist`, `MeasureTheory.maxSlicedWassersteinEDist`, `TauCeti.stiefel`, and `TauCeti.RealProjectiveSpace`; Heuristic Section 2.1 is purely motivational prose in the source and is not part of any theorem or proof):

- **Theorem 1.1 (`MaxSlicedSharpness.lean`)**: Sharpness of the Hölder exponent `2 / (d + 2)` comparing full `1`-Wasserstein distance `W_1` and max-sliced `1`-Wasserstein distance `W̃_{1, 1}` on the unit ball `Metric.closedBall 0 1` in all dimensions `2 ≤ d`, via smooth moment-vanishing disk perturbations, chordal projective packings on `ℝP^{d - 1}`, probabilistic shift averaging, and dyadic directional shell counting.
- **Theorems 1.3 and 1.5 (`StiefelAntiConcentration.lean`, `VoronoiComparison.lean`)**: Inverse comparison inequalities bounding `W_p(μ, ν)` by `C_0 √d K_{μ, ν} SW_{p, 1}(μ, ν)`, `C_0 √d K_{μ, ν} W̃_{p, 1}(μ, ν)`, and `C_0 √(d / k) K^{(k)}_{μ, ν} SW_{p, k}(μ, ν)` for `1 ≤ p < ∞` and `1 ≤ k < d` whenever `(μ, ν)` satisfies the Voronoi nearest-neighbor coupling condition (`VoronoiCondition μ ν`), together with the `W_∞` separation sufficient condition for `VoronoiCondition`.
- **Lemma 4.1(i)–(iii), the one-dimensional CDF-to-discrepancy bridge, and planar (`d = 2`) Lemma 4.1 & Theorem 1.4 (`DiscreteLattice.lean`, `DiscreteLowerBound.lean`)**: Lemma 4.1(i)–(iii) holds for all `2 ≤ d`, and the planar discrete Voronoi lower bound (`Papers.arxiv_2608_13374.exists_discrete_voronoi_lower_bound_two`, `Papers.arxiv_2608_13374.exists_discrete_voronoi_lower_bound_two_toReal`, `Papers.arxiv_2608_13374.exists_discrete_voronoi_lower_bound_two_ratio`) is proved unconditionally under standard Lean axioms via an explicit Fourier/sawtooth `L^1(𝕊^1)` half-space discrepancy bound (`PaperLib.NumberTheory.Discrepancy.PlanarDiscrepancy`).

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2608.13374/Defs.lean` | Euclidean `1`-dimensional and `k`-dimensional Stiefel slicing maps, `MeasureTheory.sphericalSlicedWassersteinEDist` CDF/comparison/Stiefel-recovery bridges, `slicedWassersteinKEDist`, `VoronoiCondition`, Voronoi complexities `voronoiComplexityK` / `voronoiComplexity`, and the Kantorovich–Rubinstein norm `krNorm` on signed measures. |
| `Papers/arxiv-2608.13374/DiskPerturbation.lean` | Smooth compactly supported weight functions `IsMomentWeight` with `d + 1` vanishing moments, `(d - 1)`-dimensional weighted disk measures `diskMeasure`, and exact in-plane marginal densities `(1 - t^2)_+^{3d / 2}`. |
| `Papers/arxiv-2608.13374/PerturbedDiskMeasure.lean` | Normal-direction shift-mixture signed measures `diskPerturbedSignedMeasure`, cylindrical slab supports `diskSlab`, total variation bounds, and non-parallel disk nullity. |
| `Papers/arxiv-2608.13374/ProjectedPerturbation.lean` | Projected `1`-dimensional Kantorovich–Rubinstein decay bound `min(ε, ε^{d + 2} / β^{d + 1})` via Taylor remainder and iterated integration by parts (`Lemma 2.2`). |
| `Papers/arxiv-2608.13374/RealProjectivePacking.lean` | Chordal metric `projDist` and invariant probability measure `realProjectiveMeasure` on `TauCeti.RealProjectiveSpace`, Beta ball-volume formulas, and global/local projective packings (`Lemma 2.3`). |
| `Papers/arxiv-2608.13374/ShiftEstimate.lean` | Distance-to-disk-union test function `diskUnionDist` and probabilistic existence of shifts `z_1, ..., z_m ∈ B_{1/4}(0)` bounding `shiftDiscrepancy` (`Lemma 2.4`). |
| `Papers/arxiv-2608.13374/MaxSlicedSharpness.lean` | Jordan normalizing mass bounds (`Lemma 2.5`), scale-separated adversarial pairs on `closedBall 0 1`, and sharpness of the Hölder exponent `2 / (d + 2)` (`Theorem 1.1`). |
| `Papers/arxiv-2608.13374/StiefelAntiConcentration.lean` | Digamma/Gamma ratio bound, Beta small-ball tail inequality, and orthogonal/sphere block anti-concentration (`Lemma 3.3`). |
| `Papers/arxiv-2608.13374/VoronoiComparison.lean` | `W_∞` separation criterion for `VoronoiCondition`, Voronoi transport reduction (`Lemma 3.1`), projected infimum-distance lower bound (`Lemma 3.2`), Cramér–Wold separation, and Voronoi comparison bounds (`Theorems 1.3 and 1.5`). |
| `Papers/arxiv-2608.13374/DiscreteLattice.lean` | Uniform cube measure `cubeUniformMeasure`, `(2M + 1)^d`-point centered grid measure `gridUniformMeasure`, `Lemma 4.1(i)–(iii)` for all `2 ≤ d`, and the `1`-dimensional CDF-to-half-space-discrepancy bridge for `Lemma 4.1(iv)`. |
| `Papers/arxiv-2608.13374/DiscreteLowerBound.lean` | Unconditional planar (`d = 2`) proofs of `Lemma 4.1` and `Theorem 1.4`, quantitative `SW_{1, 1}` lower bound `(12 √d (2M + 1)^2)⁻¹` for `2 ≤ d`, standing-hypothesis non-vacuity, and formal refutations of equation (4.2) and `Lemma 4.1(iv)` for `3 ≤ d`. |
