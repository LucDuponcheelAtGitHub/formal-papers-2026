# Formalization of arXiv:2608.13972

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hiroshi Hirai, *Horospherically convex optimization for fractional subspace packing and its applications* (`arXiv:2608.13972`).

All compiled definitions, lemmas, propositions, theorems, and algebraic RAM algorithms from Sections 1–5 of `main.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom or literature axioms.

## Source & Attribution

- **Title**: *Horospherically convex optimization for fractional subspace packing and its applications*
- **Author(s)**: Hiroshi Hirai
- **Copyright**: Copyright © 2026 Hiroshi Hirai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13972 (`arXiv:2608.13972v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

The umbrella module `Papers/arxiv_2608_13972.lean` re-exports all 22 submodules under `namespace Papers.arxiv_2608_13972`:

| Module | Contents |
| :--- | :--- |
| `AlgRAM.lean` | Algebraic RAM cost model (`Cslib.FreeM`), comparison merge sort, bit-length bounds, continued-fraction recovery |
| `LinearAlgebra.lean` | Subspace supermodularity (Lemma 2.1), complete flags, common apartment basis (Lemma 2.2) |
| `GaussJordan.lean` | Exact `O(n³)` Gauss–Jordan solver `solveMatrixProg` over an arbitrary field `K` |
| `AdaptedBasis.lean` | `O(n³)` adapted-basis construction `adaptedBasisProg` (Lemma 2.3) |
| `Hadamard.lean` | Hadamard (`CAT(0)`) spaces, geodesic rays, Busemann functions, incremental Busemann subgradient method (Theorem 2.4) |
| `Building.lean` | Euclidean building `B(GL(K^n))`, apartments, distance metric, and subspace pairing |
| `BuildingBusemann.lean` | Busemann functions `b_S` and `b_{-K^n}` (Lemma 2.5), Busemann subgradients (Lemma 2.6), box `[0, c K^n]` & projection (Lemma 2.7) |
| `Formulation.lean` | Primal/dual LPs `(1.1)`–`(1.2)` & `(3.1)`–`(3.2)`, flag-support duality (Lemma 3.1), box clamping (Lemma 3.2), Busemann LP (Theorem 3.3) |
| `Recover.lean` | Zero-penalty feasible solution recovery `recoverZeroPenaltyProg` (Lemma 3.4) |
| `Algorithm.lean` | Incremental Busemann subgradient algorithm `incrementalBusemannProg`, step sizes, denominator & operation counts |
| `MainFPTAS.lean` | Weighted FPTAS `theorem_incremental_busemann` (Theorem 3.5) and unweighted FPTAS `theorem_main_fptas` (Theorem 1.1) |
| `ExactFPT.lean` | Hadamard denominator bound `lemma_tauStar_denom_le` (Lemma 3.6) and exact FPT algorithm `theorem_fpt_exact` (Theorem 3.7) |
| `MatroidParity.lean` | Lemma 4.2 edge-case witnesses, sharp repaired `exists_twoCover_decomposition`, and 2-cover duality `theorem_twoCover_duality` (Theorem 4.1) |
| `MatroidParityAlgo.lean` | `O(n⁵ m³)` optimal 2-cover algorithm `optTwoCoverProg` (`theorem_optTwoCover_algo`) |
| `MatroidParityPrimal.lean` | Half-integrality of extreme points (`extreme_point_half_integral`) and face coordinate minimization |
| `MatroidParityMatching.lean` | `O(n⁵ m⁴)` optimal half-integral matching algorithm `optHalfIntegralMatchingProg` (`theorem_optHalfIntegralMatching_algo`) |
| `BrascampLiebDefs.lean` | Brascamp–Lieb constant `brascampLiebConst`, heat-kernel convolutions, coisometries, and Gaussian decay helpers |
| `BrascampLiebHeat.lean` | Unconditional heat-flow monotonicity proof of the geometric Brascamp–Lieb bound (`geometric_brascampLieb_bound`) |
| `BrascampLiebSimple.lean` | Simple Brascamp–Lieb scaling (`simple_bl_exists_geometric_scaling`) and finiteness (`simple_brascampLieb_finite`) |
| `BrascampLiebBCCT.lean` | Unconditional proof of the Bennett–Carbery–Christ–Tao characterization `theorem_bcct` (Theorem 4.3) |
| `BrascampLiebPolytope.lean` | `BLPolytope`, `BLPolytopeEps`, Lemma 4.4 (`lemma_blp_epsilon`), Theorem 4.5 (`theorem_blp_approx_mem`), Theorem 4.6 (`theorem_blp_nonempty`) |
| `SetPacking.lean` | Coordinate subspaces, Lemma 5.1 (`lemma_coordinate_subspace`), set packing/covering equivalences, Proposition 5.2 (`proposition_coord_blp`), and non-degenerate witnesses |

## Statement-by-Statement Correspondence

Every declaration below lies in `namespace Papers.arxiv_2608_13972`:

| Paper reference (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 1.1 (`thm:main`, L200–206) | `approxHittingSubspaceProg`, `theorem_main_fptas` |
| Lemma 2.1 (`lem:supermodular`, L319–326) | `finrank_inf_add_finrank_inf_le`, `finrank_sq_add_finrank_sq_lt` |
| Lemma 2.2 (`lem:apartment`, L345–350) | `lemma_apartment`, `exists_common_apartment_basis_perm` |
| Lemma 2.3 (`lem:n^3`, L353–360) | `adaptedBasisProg`, `adaptedBasisProg_spec`, `fieldOps_adaptedBasisProg_le`, `ratOps_adaptedBasisProg` |
| Theorem 2.4 (`thm:incremental_subgradient`, L493–503) | `theorem_incremental_subgradient`, `theorem_incremental_subgradient_indexed` |
| Lemma 2.5 (`lem:b_S`, L577–586) | `busemannSubspace_eq`, `busemannNegTop_eq` |
| Lemma 2.6 (L609–619) | `isBusemannSubgradient_busemannSubspace`, `isBusemannSubgradient_busemannNegTop` |
| Lemma 2.7 (`lem:[0,cK^n]`, L639–646) | `isClosed_buildingBox`, `isGeodesicallyConvex_buildingBox`, `diam_buildingBox`, `projConvex_buildingBox_eq` |
| Lemma 3.1 (L702–705) | `exists_flag_support_opt_dual` |
| Lemma 3.2 (L776–779) | `clampBox_dual_feasible` |
| Theorem 3.3 (`eqn:Busemann_LP`, L790–797) | `theorem_busemann_lp` |
| Lemma 3.4 (`lem:recover`, L804–813) | `recoverZeroPenaltyProg`, `recoverZeroPenaltyProg_spec`, `fieldOps_recoverZeroPenaltyProg_le`, `ratOps_recoverZeroPenaltyProg_le` |
| Theorem 3.5 (`thm:main_cu`, L906–916) | `incrementalBusemannProg`, `theorem_incremental_busemann` |
| Lemma 3.6 (L932–935) | `lemma_tauStar_denom_le` |
| Theorem 3.7 (`thm:fpt_c`, L953–956) | `exactTauStarProg`, `theorem_fpt_exact` |
| Theorem 4.1 (L1016–1020) | `theorem_twoCover_duality`, `two_mul_tauStarUnweighted_eq_nat` |
| Lemma 4.2 (`eqn:representation`, L1022–1035) | `exists_twoCover_decomposition`, `lemma_4_2_strict_lt_false`, `lemma_4_2_zero_weight_false` |
| §4.1 Optimal 2-cover & half-integral matching algorithms (L1069–1094) | `optTwoCoverProg`, `theorem_optTwoCover_algo`, `extreme_point_half_integral`, `optHalfIntegralMatchingProg`, `theorem_optHalfIntegralMatching_algo` |
| Theorem 4.3 (`thm:BCCT`, L1114–1121) | `theorem_bcct`, `bcct_necessity`, `bcct_sufficiency` |
| Lemma 4.4 (`lem:BLP_epsilon`, L1164–1166) | `lemma_blp_epsilon` |
| Theorem 4.5 (L1180–1185) | `blpApproxMemProg`, `theorem_blp_approx_mem` |
| Theorem 4.6 (L1193–1203) | `blpApproxNonemptyProg`, `blpExactNonemptyProg`, `theorem_blp_nonempty` |
| Lemma 5.1 (`lem:coordinate_subspace`, L1321–1329) | `lemma_coordinate_subspace`, `exists_coord_dominating_subspace` |
| §5 Set packing `(5.2)` & set covering `(5.3)` equivalences (L1356–1371) | `theorem_coord_subspace_packing_equiv`, `theorem_coord_subspace_covering_equiv` |
| Proposition 5.2 (`eqn:perfect_set-packing`, L1373–1382) | `proposition_coord_blp` |
| Non-degenerate joint-hypothesis witnesses (`n = 2`, `n = 4`) | `witness_blp_coord_dim2`, `witness_fptas_and_fpt_dim2`, `witness_matroid_parity_dim4` |

## Upstream Declarations Reused

Beyond `Mathlib`, this formalization directly imports and builds upon upstream declarations from `Cslib`, `CslibFrontier`, and `TauCeti`:

- **`Cslib`**: `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`) and comparison merge sort (`Cslib.Algorithms.Lean.Sort.Merge`, `Cslib.Algorithms.Lean.Query.Sort.LEQuery`, `Cslib.Algorithms.Lean.Query.Sort.Merge.{Defs,Lemmas}`) for structural algebraic RAM cost accounting and `O(n log n)` sorting.
- **`CslibFrontier`**: `Cslib.RAM.bitLength` (`CslibFrontier.Computability.RAM.Cost`), Hadamard / `CAT(0)` toolkit (`CslibFrontier.Foundations.Geometry.CAT0.Toolkit`), and finite-dimensional linear programming duality (`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`).
- **`TauCeti`**: Hadamard determinant inequality (`TauCeti.Analysis.InnerProductSpace.Gram.Hadamard`), matrix calculus and square roots (`TauCeti.Analysis.Calculus.Deriv.Matrix`, `TauCeti.Analysis.Matrix.Sqrt`), Laplacian and heat-kernel machinery (`TauCeti.Analysis.InnerProductSpace.Laplacian.Basic`, `TauCeti.Analysis.PDE.HeatKernel.{Basic,Derivatives,HeatEquation,ApproximateIdentity}`), Plücker embedding (`TauCeti.LinearAlgebra.ExteriorPower.Plucker`), and Lebesgue subsequence extraction (`TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence`).

## Formalization Notes

1. **Lemma 4.2 (`main.tex:1022-1035`, `arXiv:2608.13972`)**: Two minor boundary conditions in the literal statement of Lemma 4.2 require tightening for the decomposition to hold in full generality:
   - *Non-strict inner inequality `α₁ ≤ β₁`*: `main.tex:1028-1029` writes the strict inequality `α₁ < β₁`, which excludes feasible points whose coordinates satisfy `p₁ + pₙ > 1` (or `< 1`) with an empty middle band. `Papers.arxiv_2608_13972.lemma_4_2_strict_lt_false` exhibits a compiling counterexample for `n = 2`, `m = 1`, `S₀ = K²`, `p = (4/5, 2/5)` over any field `K` under standard Lean axioms. Relaxing to `αᵢ ≤ βᵢ` resolves this cleanly.
   - *Strictly positive weights `ρᵢ > 0`*: `main.tex:1029` permits `ρᵢ ≥ 0`, which allows inserting an arbitrary zero-weight pair `(X_{αᵢ}, X_{βᵢ})` that is not a 2-cover. `Papers.arxiv_2608_13972.lemma_4_2_zero_weight_false` exhibits a compiling counterexample for `n = 3`, `m = 1`, `S₀ = span{e₁, e₂}`, `p = (1/2, 1/2, 1/2)` with `ρ = (0, 1)` over any field `K` under standard Lean axioms. Requiring `0 < ρᵢ` (dropping zero-weight terms from the decomposition) ensures every pair `(X_{αᵢ}, X_{βᵢ})` is a 2-cover.
   - The sharp repaired statement is proved in `Papers.arxiv_2608_13972.exists_twoCover_decomposition`, which directly yields Theorem 4.1 (`theorem_twoCover_duality`) and both Section 4.1 algorithms (`theorem_optTwoCover_algo`, `theorem_optHalfIntegralMatching_algo`).

2. **Rounding accuracy in half-integral matching (`MatroidParityMatching.lean`)**: During the capacity-reduction loop of Section 4.1 (`main.tex:1085-1094`), capacities lie in `{0, 1/2, 1}`, so the intermediate optimal values `τ*_{1, u}` are quarter-integral (`four_mul_tauStar_eq_nat_of_half_int_cap`). Running the FPTAS with accuracy `ε = 1/5 < 1/4` uniquely determines `τ*_{1, u}` while preserving the `O(n⁵ m⁴)` operation bound.

3. **Zero-rank maps in Theorem 4.5 (`BrascampLiebPolytope.lean`)**: When a datum includes a map with `r_k = 0`, the condition `u_k ≤ 1` is not implied by `u ∈ BLP(B)` (since `dim(B_k V) = 0` for every subspace `V`). Accordingly, `blpApproxMemProg` verifies `u_k ≤ 1` only for `r_k ≠ 0` and clamps `r_k = 0 ↦ 0` before invoking `incrementalBusemannProg`, matching `BLP(B)` and `BLP_ε(B)` unconditionally without adding an `r_k ≥ 1` hypothesis.
