# Locality Sensitive Hashing in Hyperbolic Space (`arXiv:2603.19724v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Locality Sensitive Hashing in Hyperbolic Space* by Chengyuan
Deng, Jie Gao, Kevin Lu, Feng Luo, and Cheng Xin (`arXiv:2603.19724v1`).

All theorems, definitions, counterexamples, and non-vacuity witnesses are proved unconditionally
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and
zero extra axioms — including a self-contained proof from scratch of O'Donnell–Wu–Zhou (2014)
Theorem 5.2 for the Hamming cube via Fourier noise stability.

## Source & Attribution

- **Title**: *Locality Sensitive Hashing in Hyperbolic Space*
- **Author(s)**: Chengyuan Deng, Jie Gao, Kevin Lu, Feng Luo, Cheng Xin
- **Copyright**: Copyright © 2026 Chengyuan Deng, Jie Gao, Kevin Lu, Feng Luo, Cheng Xin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19724v1 (`arXiv:2603.19724v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2603_19724` across the leaf modules under
[`Papers/arxiv_2603_19724/`](Papers/arxiv_2603_19724/):

- [`Defs.lean`](Papers/arxiv_2603_19724/Defs.lean): Hyperbolic space models (`PoincareDisk2`, `Hyperboloid2`,
  `HyperbolicHalfSpace`), explicit isometries (`poincareToHyperboloid`,
  `halfSpaceOneIsoPoincareDisk2`), `IsMetricLSH`, `IsApproxNearestNeighbor`, `HasStretchBounds`,
  and Proposition 1.1 (`anns_of_lsh`).
- [`DimReduction.lean`](Papers/arxiv_2603_19724/DimReduction.lean): Section 3 hyperbolic dimension reduction (Lemma
  `lem:F`, Theorem 5 / `thm:JLproof`, Theorem 2 / `thm:hyperbolic-dr`, sharpness witnesses
  `not_hasStretchBounds_liftHorizMap_two_smul` and `not_hasStretchBounds_liftHorizMap_half_smul`, and
  Corollary 3.2).
- [`HalfSpaceGeom.lean`](Papers/arxiv_2603_19724/HalfSpaceGeom.lean): Compactness of closed hyperbolic balls and existence
  of hyperbolic midpoints in `HyperbolicHalfSpace`.
- [`Hyperbolic2D.lean`](Papers/arxiv_2603_19724/Hyperbolic2D.lean): Section 2 and Appendix B `ℍ²` random geodesic LSH via
  the `SO⁺(1,2)`-invariant kinematic measure on de Sitter space `dS₂` (`diskCircle_eq_minkowski`,
  `kinematic_ball_integral`, `claim_integral`, `collisionProb_geodesicHash`,
  `log_one_sub_div_log_one_sub_mul_le`, `lsh_ub_2d`).
- [`HyperbolicHighDim.lean`](Papers/arxiv_2603_19724/HyperbolicHighDim.lean): Section 4 high-dimensional `ℍ^d` LSH via
  Gaussian 2-stable projection into `ℍ²` (`alphaExact_gt`, `projectedCollisionIntegral_le`,
  `le_projectedCollisionIntegral`, `lsh_ub_general_d_gaussian`,
  `section4_gaussian_small_c_counterexample`, `lsh_ub_general_d`, `lsh_ub_general_d_finset`).
- [`LowerBound.lean`](Papers/arxiv_2603_19724/LowerBound.lean): Section 5 `arcosh (1 + x)` bounds, Hamming-cube embedding
  `embedHamming`, self-contained proof of O'Donnell–Wu–Zhou (2014) Theorem 5.2
  (`hamming_lsh_lower_bound`), and repaired Theorem `thm:lsh-lb` (`lsh_lower_bound_hyperbolic`,
  `lsh_lower_bound_hyperbolic_tendsto`).
- [`LowerBoundCounterexample.lean`](Papers/arxiv_2603_19724/LowerBoundCounterexample.lean): Global finite-seed LSH
  construction (`exists_global_lsh_with_p2`), tiny-`p₂` counterexample
  `lsh_lower_bound_counterexample_tiny_p2` showing that Theorem `thm:lsh-lb` fails without a
  non-tiny-`p₂` condition, finite-set and global versions of Theorems 1 & 3 (`lsh_ub_2d_finset`,
  `not_isMetricLSH_geodesicHash_global`, `lsh_ub_2d_global`, `lsh_ub_general_d_global`), and
  concrete ground non-vacuity witnesses for the headline theorems.

## Mapping to Compiled Paper Statements (`main.tex`)

| Paper item (`main.tex` lines) | Lean declaration (`Papers.arxiv_2603_19724.*`) | Notes |
| :--- | :--- | :--- |
| Definition 1: LSH (`L327–334`) | `IsMetricLSH`, `lshRho` | Corrected order `0 < p₂ < p₁ < 1` (see notes) |
| Definition 2: `(c, r)`-ANNS (`L337–339`) | `IsApproxNearestNeighbor` | Exact metric definition |
| Proposition 1.1: ANNS from LSH (`L341–345`) | `anns_of_lsh` | Via `Cslib.DataStructure.NearNeighbor.query` |
| Theorem 1 / `thm:lsh-ub-2d` (`L363–366`) | `lsh_ub_2d`, `lsh_ub_2d_finset`, `lsh_ub_2d_global` | Geodesic scheme on bounded disks / finite sets (`not_isMetricLSH_geodesicHash_global`); global existence on `ℍ²` via `lsh_ub_2d_global` |
| Theorem 2 / `thm:hyperbolic-dr` (`L371–374`) | `hasStretchBounds_liftHorizMap` | Includes necessary `α ≤ 1 ≤ β` (witnessed) |
| Theorem 3 / `thm:lsh-ub-general-d` (`L380–383`) | `lsh_ub_general_d`, `lsh_ub_general_d_gaussian`, `lsh_ub_general_d_finset`, `lsh_ub_general_d_global` | Gaussian scheme on bounded balls for `c ≥ 1.59`; midpoint net for `1 < c < 1.59`; global existence on `ℍ^d` via `lsh_ub_general_d_global` |
| Theorem 4 / `thm:lsh-lb` (`L395–398`, `L695`) | `lsh_lower_bound_hyperbolic`, `lsh_lower_bound_hyperbolic_tendsto` | Repaired with non-tiny-`p₂` bound (disproof witnessed) |
| Disk–Minkowski equivalence (`L467–474`) | `diskCircle_eq_minkowski` | Exact Poincaré-disk / hyperboloid equivalence |
| Kinematic ball measure Eq. (1) / `ball` (`L459–461`) | `kinematic_ball_integral`, `kinematicMeasure_ballGeodesics` | `2π sinh R` |
| Lemma 2.1 / `lem:collision-prob-hr` (`L503–509`) | `kinematicMeasure_separating`, `collisionProb_geodesicHash`, `one_sub_dist_div_le_collisionProb_geodesicHash` | Exact separation measure `2 d` and collision prob `1 - d / (π sinh R)` |
| Claim 2.2 / `clm:integral` (`L532–536`, App. B `L839–869`) | `claim_integral` | Exact FTC evaluation `2 r` |
| Lemma 2.3 / `lem:log-ratio` (`L565–567`) | `log_one_sub_div_log_one_sub_mul_le` | Via `Cslib.DataStructure.NearNeighbor.rho_one_sub_le` |
| Definition 3: Stretch & distortion (`L580–583`) | `HasStretchBounds`, `distortion` | Exact metric definition |
| Theorem 5 / `thm:JLproof` (`L585–588`) | `hyperbolic_dim_reduction` | Exact point-set hyperbolic lifting |
| Lemma 3.1 / `lem:F` (`L597–603`, App. A `L799–829`) | `halfSpaceDistF_mul_le`, `mul_halfSpaceDistF_le` | Uses `tanh_le_self` |
| Corollary 3.2: Hyperbolic JL (`L615–618`) | `johnson_lindenstrauss_hyperbolic` | Via `Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc` |
| Lemma 4.1 / `lem:UB` (`L638–655`) | `alphaExact_gt`, `projectedCollisionIntegral_le`, `collisionProb_gaussianGeodesicHash_le` | Proves `0.631 < α` and `p(r) ≤ 1 - 0.63 r / w` |
| Lemma 4.2 / `lem:LB` (`L658–675`) | `integral_halfSpaceDistF_le`, `le_projectedCollisionIntegral`, `one_sub_dist_div_le_collisionProb_gaussianGeodesicHash` | Concavity of `arcosh` and `E[Z²] = 1` |
| Section 5 `arcosh (1 + x)` & embedding (`L697–705`) | `arcosh_one_add_bounds`, `embedHamming`, `embedHamming_dist_eq`, `embedHamming_dist_bounds` | Direct elementary proof |
| Cited O'Donnell–Wu–Zhou (2014) Thm 5.2 (`L691`) | `hamming_lsh_lower_bound` | Proved unconditionally from scratch via Fourier noise stability |

## Upstream Libraries Reused

- **Cslib / CslibFrontier**:
  - `Cslib.Probability.IsLocalitySensitive`, `Cslib.Probability.measureCollisionProb`,
    `Cslib.Probability.andHash`, `Cslib.Probability.IsLocalitySensitive.measureAnd`
  - `Cslib.DataStructure.NearNeighbor.rho`, `rho_one_sub_le`, `rho_lt_one`, `numHashes`,
    `numTables`, `query`, `measureReal_query_numTables_eq_none_le`, `length_candidates_le`
  - `Cslib.Probability.johnson_lindenstrauss_subgaussian`
  - `Cslib.BitString.bernoulliAverage`, `bernoulliAverage_prod`, `noiseStability`,
    `noiseStability_eq_sum`, `fourierCoeff`
  - `CslibFrontier.Foundations.Probability.Gaussian.Multivariate` (`stdGaussian_map_inner`,
    `stdGaussian_le_abs_inner_le`)
- **TauCeti**:
  - `TauCeti.Analysis.SpecialFunctions.Hyperbolic` (`Real.arcosh`, `Real.sinh_le_mul_exp_sq_div_six`)
- **Mathlib**:
  - `UpperHalfPlane` metric geometry (`UpperHalfPlane.cosh_dist`), `EuclideanSpace`,
    `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.stdGaussian`, `MeasureTheory` change of
    variables (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`), `InformationTheory.Hamming`,
    `PMF`, and `zorn_subset`.

## Formalization Notes

1. **Definition 1 probability order (`main.tex:329`, `arXiv:2603.19724v1`)**: Line 329 prints
   $0 < p_1 < p_2 < 1$, which is a typographical reversal of the intended $0 < p_2 < p_1 < 1$ used
   in lines 331–332 and Theorems 1, 3, and 4 (`main.tex:365, 382, 397`). `IsMetricLSH` formalizes
   the intended inequality `0 < p₂ < p₁ < 1`.
2. **Bounded hyperbolic disk domain vs. global existence for Theorems 1 and 3
   (`main.tex:363-366, 380-383, 458-487, 625`, `arXiv:2603.19724v1`)**: The `SO⁺(1,2)`-invariant
   kinematic measure on all geodesics of $\mathbb{H}^2$ has infinite total mass, so the paper's
   random geodesic family normalizes the measure on geodesics intersecting a hyperbolic disk
   $B(0, R)$ of radius $R$ (whose total measure is $2\pi\sinh R$, `kinematic_ball_integral`).
   Accordingly, `lsh_ub_2d` and `lsh_ub_general_d` formalize the paper's Section 2/4 schemes on any
   bounded hyperbolic ball `closedBall origin R` (resp. `closedBall (basepoint (d - 1)) R₀`),
   `lsh_ub_2d_finset` and `lsh_ub_general_d_finset` formalize them on any finite point set
   `P ⊂ ℍ²` (resp. `ℍ^d`), and `not_isMetricLSH_geodesicHash_global` proves that the Section 2
   geodesic scheme itself cannot be a valid LSH family on all of $\mathbb{H}^2$ for any fixed $R$.
   At the same time, `lsh_ub_2d_global` and `lsh_ub_general_d_global` establish the literal
   unbounded existential statements of Theorems 1 and 3 on all of $\mathbb{H}^2$ and $\mathbb{H}^d$
   via the global net-coloring construction (`exists_global_lsh_with_p2`).
3. **Necessity of $\alpha \le 1 \le \beta$ in Theorem 2 / `thm:hyperbolic-dr` (`main.tex:371-374`,
   `arXiv:2603.19724v1`)**: The formal Theorem 5 (`thm:JLproof`, `main.tex:585-588`) explicitly
   requires $0 < \gamma_1 \le 1 \le \gamma_2$, whereas the informal restatement `thm:hyperbolic-dr`
   omits this condition. The public theorems `not_hasStretchBounds_liftHorizMap_two_smul` and
   `not_hasStretchBounds_liftHorizMap_half_smul` in `DimReduction.lean` show that horizontal
   dilations $x \mapsto 2x$ (stretch $(2, 2)$) and $x \mapsto \frac{1}{2}x$ (stretch $(1/2, 1/2)$)
   fail the lower and upper hyperbolic stretch bounds on vertical pairs, confirming that both
   $\alpha \le 1$ and $1 \le \beta$ are necessary.
4. **Section 4 normalization constant and small-$c$ regime (`main.tex:631, 680-684`,
   `arXiv:2603.19724v1`)**: Line 631 writes $w = 2\sinh R$, whereas Lemma 2.1 (`lem:collision-prob-hr`,
   `main.tex:509, 561`) gives $w = \pi\sinh R$ (`collisionProb_geodesicHash`); the formalization
   uses the exact constant $\pi\sinh R$ throughout. Furthermore, as noted in `main.tex:681`, the
   Gaussian-projection + $\mathbb{H}^2$-geodesic scheme requires $c \ge 1/\alpha$
   ($\alpha > 0.631$, $1/\alpha < 1.59$, `lsh_ub_general_d_gaussian`). The public theorem
   `section4_gaussian_small_c_counterexample` in `HyperbolicHighDim.lean` confirms that at
   $c = 1.1$ the Section 4 integral assigns a strictly higher collision probability to a horizontal
   pair at distance $c r$ than to a vertical pair at distance $r$. For $1 < c < 1.59$ (where
   $1.59 / c > 1$), `lsh_ub_general_d` establishes the full stated conclusion
   $\rho \le 1.59 / c$ via a compact midpoint-net LSH family achieving $\rho < 1$.
5. **Necessary non-tiny-$p_2$ condition in Theorem 4 / `thm:lsh-lb` (`main.tex:395-398, 691`,
   `arXiv:2603.19724v1`)**: The statement of Theorem `thm:lsh-lb` omits the lower bound on $p_2$
   needed by O'Donnell–Wu–Zhou (2014) Theorem 5.2 (which excludes exponentially tiny collision
   probabilities). Without such a bound, `lsh_lower_bound_counterexample_tiny_p2` in
   `LowerBoundCounterexample.lean` proves under standard Lean axioms that for every dimension
   $d \ge 1$, every $c > 1$, every $r > 0$, and every $\varepsilon > 0$, there exists a global
   $(r, cr, p_1, p_2)$-sensitive LSH family on all of $\mathbb{H}^d$ with finite seed space,
   countable codomain, and $\rho(p_1, p_2) < \varepsilon$. Restoring an exponential
   ($\exp(-K d) \le p_2$) or sub-exponential ($\exp(-d^{1/3}) \le p_2$) lower bound on $p_2$ yields
   the repaired statements `lsh_lower_bound_hyperbolic` and `lsh_lower_bound_hyperbolic_tendsto` in
   `LowerBound.lean`, jointly witnessed non-vacuous by `witness_lsh_lower_bound_nonvacuous`.
