# Formalization of *A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A proof of the Karpelevič theorem via invariant polygons*
- **Author(s)**: Brecht Verbeken, Vincent Ginis
- **Copyright**: Copyright © 2026 Brecht Verbeken, Vincent Ginis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26058 (`arXiv:2609.26058v3`, dated 2026-10-21); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled definition, lemma, proposition, theorem, corollary, and worked example in `karpelevic-invariant-polygons.tex` (`arXiv:2609.26058v3`). All declarations live in `namespace Papers.arxiv_2609_26058`, exported through `Papers/arxiv_2609_26058.lean`, and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems and zero open-conjecture axioms.

The formalization builds directly on canonical upstream mathematical objects:
- `Matrix.rowStochastic ℝ (Fin n)` for real row-stochastic matrices and Perron–Frobenius theory (`Matrix.IsIrreducible`, `Matrix.IsPrimitive`, `Matrix.perronRoot`).
- `Rat.fareyFinset`, `Rat.IsConsecutiveFarey`, and `Rat.mediant` for Farey sequences.
- `Convex.IsPolytope`, `Polygon`, `Polygon.IsStrictlyPosConvex`, and `gauge` for invariant convex polygons and Minkowski gauges in `ℂ`.
- `TauCeti.BadlyApproximable` for Diophantine approximation rates in Section 8.

## Formalization Notes

None.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core definitions: Karpelevič region $\Theta_n$ (`karpelevicSet`), radial maximum $R_n(\theta)$ (`radialMax`), positive Farey fractions $F_n^+$ (`fareyPos`), consecutive pairs (`IsConsecutiveFareyPos`), oriented Farey parameters, candidate root (`candidateRoot`), candidate modulus $K_n(\theta)$ (`candidateModulus`), and extremal polygon specification (`ExtremalPolygonSpec`). |
| `PolygonCriterion.lean` | Compactness, conjugation symmetry, order monotonicity, star-convexity of $\Theta_n$, the invariant-polygon criterion `mem_karpelevicSet_iff_exists_polytope`, unit-circle characterization, and polytope-to-`Polygon` conversion (`exists_isStrictlyPosConvex_polygon_of_isPolytope`). |
| `ModulusBound.lean` | Candidate modulus continuity and positivity, angle budget on Farey intervals, strict convexity of the log-sine factor, and Theorem 5.2 (`modulus_bound_of_product_phase`). |
| `BranchMonotonicity.lean` | Equal-parameter factor resolution, differentiability and strict monotonicity of the Farey branch parameter $\beta(\vartheta)$, and bijection onto $(0,1)$ (`bijOn_beta_branch`). |
| `ReturnArithmetic.lean` | Section 3.1 arithmetic suspension: record times/deficits/multipliers, record basis (`record_basis`), tower suspension bijection (`suspensionMap_bijective`), and Farey-neighbor determinant criterion. |
| `PerronDeflation.lean` | Section 2.1 Perron deflation (`perron_deflation`) showing strict interior contraction cannot occur on minimal-vertex extremal polygons. |
| `Saturation.lean` | Saturation (`saturation_of_extremalPolygonSpec`), general-dimension branching bound (`branching_theorem`), and existence/minimality of normalized minimal-branch/area polygons (`exists_isMinBranchAreaPolygon`). |
| `PolygonTowers.lean` | Lifted-argument return inequalities and tower identity relations along contact orbits (`polygon_tower_identities`). |
| `SideAssignment.lean` | Lifted vertex arguments, conjugation reversal, and the half-open side assignment (`exists_halfOpen_side_assignment`). |
| `ContactMatrices.lean` | Cyclic shift, contact, collapse, and interchange stochastic matrices and their invertibility/commutation identities. |
| `ContactInterchange.lean` | Local contact-interchange operation (`interchange_lemma`) moving positive branch weights into consecutive blocks. |
| `CyclicNormalForm.lean` | Cyclic contact normal form (`exists_cyclic_normal_contact_polygon`) and interval-of-branches normal form (`branch_interval_normal_form`). |
| `ProjectiveHolonomy.lean` | Boundary persistence (`boundary_persistence`) and homogeneous $\mathbb{R}P^2$ projective line transfer maps along supporting lines. |
| `ChainGeometry.lean` | Geometry of consecutive-vertex projection chains, exposing lines, non-incidence, and projective transfer setup. |
| `ChainHolonomy.lean` | Projection-chain holonomy formula and trajectory recurrence (`chain_holonomy`). |
| `ChainStrictHolonomy.lean` | Strict holonomy inequality along projection chains (`chain_strict_holonomy`, Lemma 3.4). |
| `NoSkipping.lean` | Network disjointness and the no-skipping theorem (`no_skipping`, Theorem 3.5). |
| `ProductReduction.lean` | Section 4 product reduction and winding relation (`product_reduction`, Theorem 4.1) and the worked 8-state stochastic example (`eight_state_example`). |
| `RealizingMatrix.lean` | Construction of the sparse realizing matrix $A(\boldsymbol\beta)$ (`realizingMatrix`), row-stochasticity, continuity, and allowed-permutation structure. |
| `RealizingPermutations.lean` | Classification of allowed permutations into the $s$-cycle (`sCycle`) and block-cycle subsets (`blocksPerm`). |
| `RealizingDetTerms.lean` | Exact determinant contributions of `sCycle` and `blocksPerm` terms. |
| `StochasticRealization.lean` | Characteristic polynomial formula (`charpoly_realizingMatrix`), independent and sparse stochastic realization (`independent_realization`, `sparse_realization`), and the lower bound $K_n(\theta) \le R_n(\theta)$ (`candidateModulus_le_radialMax`). |
| `MatrixFamily.lean` | Appendix B matrix family properties: irreducibility, primitivity, support count (`isIrreducible_realizingMatrix`, `card_pos_entries_realizingMatrix`, `isPrimitive_realizingMatrix`), padded extensions, endpoint limits, and equal-parameter realization (`family_equality`). |
| `FareyRefinement.lean` | Section 6 Farey refinement: `add_factor_strict_lt`, holomorphic sector-difference lemma (`sector_difference_pos`), positive mediant comparison (`candidateModulus_positive_mediant`), order monotonicity $K_{n-1} \le K_n$ (`candidateModulus_mono_order`), and low-order sets $\Theta_1, \Theta_2, \Theta_3$ (`karpelevicSet_one`, `karpelevicSet_two`, `karpelevicSet_three`). |
| `ProductComparisons.lean` | Appendix A quantitative rigidity (`quantitative_rigidity`, `quantitative_rigidity_uniform_rate`) and water-filling product bound for unequal exponents (`unequal_product_bound`). |
| `KarpelevicTheorem.lean` | Main theorem assembly: $R_n(\theta) = K_n(\theta)$ (`radialMax_eq_candidateModulus`), polar and frontier descriptions of $\Theta_n$, Ito-form boundary theorem (`karpelevic_boundary_theorem`, Theorem 1.1), and explicit non-vacuity witness (`karpelevic_nonvacuity_witness`). |
| `GaugeSetup.lean` | Planar rotation-scaling operator `planarRotMul`, allowed $N$-gons `IsAllowedPolygon`, optimal contraction factor `optimalContractionFactor`, regular $N$-gon lower bound, and triangle non-invariance for negative eigenvalues. |
| `ContractionGauges.lean` | Section 7 optimal contraction gauges (`contractionGauges_theorem`, Theorem 7.1), uniform bound $1/\cos(\pi/N)$ (`max_optimalContractionFactor_div_eq_inv_cos_pi_div`), first-arc formula (`radialMax_first_arc`), polyhedral linear-form gauge representation (`exists_linearForms_gauge_eq_sup`), strict contraction criteria (`exists_strict_contraction_iff`, `forall_angle_strict_contraction_iff`), and non-vacuity witness. |
| `UniformAsymptotics.lean` | Section 8 uniform Farey asymptotic estimate (`uniform_farey_asymptotic`, Theorem 8.1) and irrational-angle convergence (`tendsto_farey_asymptotic_irrational`). |
| `FareyAsymptotics.lean` | Section 8 contraction loss and vertex complexity (Corollary 8.2): rational vs. irrational exactness (`candidateModulus_eq_one_iff_den_le`), badly approximable $\Theta(N^{-3})$ loss (`badlyApproximable_contraction_loss_asymptotic`), uniform loss $\pi^2/(2N^2)$ (`uniform_relative_loss_tendsto`), vertex budgets (`vertexBudgetAngle`, `vertexBudgetUnif`), $\Theta(\varepsilon^{-1/3})$ and $\pi/\sqrt{2\varepsilon}$ asymptotics (`badlyApproximable_vertexBudget_asymptotic`, `vertexBudgetUnif_eq`, `vertexBudgetUnif_tendsto`), and non-vacuity witness at $\sqrt{2}-1$. |

## Theorem Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2609_26058`.

| Paper Label / Location | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Theorem 1.1 | Karpelevič theorem in Ito form | `karpelevic_boundary_theorem`, `radialMax_eq_candidateModulus`, `karpelevicSet_eq_polar`, `frontier_karpelevicSet_eq_boundary_curve` |
| Lemma 2.1 | Perron deflation forces boundary contact | `perron_deflation`, `exists_pos_vec_perron_deflation` |
| Theorem 2.2 | Saturation of extremal polygons | `saturation_of_extremalPolygonSpec` |
| Theorem 2.3 | Counting vertex images (branching bound) | `branching_theorem` |
| Lemma 2.4 | Local contact interchange | `interchange_lemma` |
| Proposition 2.5 | Cyclic normal form and branch interval | `exists_cyclic_normal_contact_polygon`, `branch_interval_normal_form` |
| Lemma 3.1 | Consecutive record basis | `record_basis` |
| Lemma 3.2 | Arithmetic suspension bijection | `suspensionMap_bijective`, `tower_data_of_consecutive_record` |
| Lemma 3.3 | Face/boundary persistence under affine invariance | `boundary_persistence` |
| Lemma 3.4 | Projection-chain holonomy and strict holonomy | `chain_holonomy`, `chain_strict_holonomy` |
| Theorem 3.5 | No skipping between towers | `no_skipping` |
| Theorem 4.1 | Product reduction and winding equation | `product_reduction` |
| Section 4 (worked example) | Eight-state realizing stochastic matrix | `eight_state_example` |
| Definition 5.1 | Candidate modulus $K_n(\theta)$ and radial equation | `candidateRoot`, `candidateModulus`, `existsUnique_radialEqLHS_eq_sin` |
| Theorem 5.2 | Sharp modulus bound via log-sine convexity | `modulus_bound_of_product_phase` |
| Theorem 5.3 | Independent & sparse stochastic realization | `independent_realization`, `sparse_realization`, `candidateModulus_mul_exp_mem_karpelevicSet` |
| Lemma 6.1 | Adding an extra factor strictly lowers the root | `add_factor_strict_lt` |
| Lemma 6.2 | Holomorphic sector-difference criterion | `sector_difference_eq`, `sector_difference_pos` |
| Corollary 6.3 | Mediant comparison on Farey refinement | `candidateModulus_positive_mediant` |
| Theorem 6.4 | Monotonicity $K_{n-1}(\theta) \le K_n(\theta)$ | `candidateModulus_mono_order`, `candidateModulus_le_of_le` |
| Proposition 6.5 | Low-order sets $\Theta_1, \Theta_2, \Theta_3$ | `karpelevicSet_one`, `karpelevicSet_two`, `karpelevicSet_three`, `radialMax_three_eq` |
| Theorem 7.1 | Optimal contraction factor & polygon gauges | `contractionGauges_theorem`, `optimalContractionFactor_eq_div_candidateModulus`, `max_optimalContractionFactor_div_eq_inv_cos_pi_div`, `radialMax_first_arc`, `exists_linearForms_gauge_eq_sup`, `exists_strict_contraction_iff`, `forall_angle_strict_contraction_iff` |
| Theorem 8.1 | Uniform asymptotic estimate for $1 - K_N(\theta)$ | `uniform_farey_asymptotic`, `tendsto_farey_asymptotic_irrational` |
| Corollary 8.2 | Contraction loss rates and vertex budgets | `candidateModulus_eq_one_iff_den_le`, `badlyApproximable_contraction_loss_asymptotic`, `uniform_relative_loss_eq`, `uniform_relative_loss_tendsto`, `exists_polygon_accuracy_iff`, `vertexBudget_rho_independent`, `vertexBudgetAngle_tendsto_atTop_of_irrational`, `badlyApproximable_vertexBudget_asymptotic`, `vertexBudgetUnif_eq`, `vertexBudgetUnif_tendsto` |
| Proposition A.1 | Quantitative rigidity for near-equality | `quantitative_rigidity`, `quantitative_rigidity_uniform_rate` |
| Theorem A.2 | Product bound with unequal exponents | `unequal_product_bound`, `unequal_product_bound_equal_exponents` |
| Proposition B.1 | Irreducibility, support size, primitivity of $A(\boldsymbol\beta)$ | `isIrreducible_realizingMatrix`, `card_pos_entries_realizingMatrix`, `isPrimitive_realizingMatrix` |
| Corollary B.2 | Equal-parameter realization on Farey arcs | `family_equality`, `tendsto_realizingMatrix_beta_endpoints` |
