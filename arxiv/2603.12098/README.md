# Maximum-Entropy Random Walks on Hypergraphs (`arXiv:2603.12098v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2603_12098`, modules under
`Papers/arxiv_2603_12098/`) of Anqi Dong, Anzhi Sheng, Xin Mao, and Can Chen, *Maximum-Entropy
Random Walks on Hypergraphs* (`arXiv:2603.12098v2`).

## Source & Attribution

- **Title**: *Maximum-Entropy Random Walks on Hypergraphs*
- **Author(s)**: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen
- **Copyright**: Copyright © 2026 Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12098 (`arXiv:2603.12098v2`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, proofs, repaired formulations, non-degenerate intended-domain witnesses, and
counterexamples compile with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using shared canonical carriers (`Hypermatrix`,
`DirectedHyperedge`, `DirectedHypergraph`, `Hypergraph`, `TauCeti.UniformHypergraph`,
`Convexity.StdSimplex`, `Matrix.IsPrimitive`, `Matrix.HasMarginals`, `Matrix.IsDiagonalScaling`,
`Matrix.exists_sinkhorn_scaling_iff`, `Matrix.sinkhornPlan`, `TauCeti.hilbertProjectiveDist`,
`Matrix.projectiveDiameter`).

- **Sections II, III.A–D, IV.A–D, and VI**: Every compiled mathematical definition, problem,
  lemma, proposition, and algorithm in `main.tex` is formalized,
  together with genuine-carrier counterexamples and repaired formulations for Section III statements
  whose literal `arXiv:2603.12098v2` wording admits edge-case or formulation discrepancies, as
  well as sharpness witnesses for Section IV (`## Formalization Notes` below).
- **Broadcasting vs. Merging Sinkhorn scope**:
  - For **broadcasting Sinkhorn** (Algorithm 1 / Convergence Proposition,
    `BroadcastSinkhorn.lean` and `BroadcastSinkhornConvergence.lean`), the literal un-damped update
    `sinkhornBroadcastStep` still fails one-step dual exactness `η(u⁺, v⁺) = p` at `k = 3`
    (`sinkhornBroadcast_one_step_eta_ne_p`) and diverges at `k = 4`
    (`sinkhornBroadcast_k4_diverges`), while `v2` (`main.tex:439-441`) states existence of a fixed
    point `(u^\star, v^\star)` (gauge non-unique, `sinkhornBroadcast_gauge_nonunique`) rather than
    uniqueness of `(u^\star, v^\star)`. On the repaired `dampedSinkhornBroadcastStep`
    (`v^{1/(k-1)}` per-arity scaling), positivity, row normalization, fixed-point equivalence with
    `NonuniformBroadcastFeasible` and optimality for `nonuniformPivotBroadcastKL`, Slater existence,
    projective gauge uniqueness under bipartite or receiver-swap support connectedness, and global
    linear convergence to the unique KL-optimal tensor family `BStar` and its projected broadcast
    kernel are proved for **all `K ≥ 2`** and all sparse Slater-feasible `A` via finite-dimensional
    dual coordinate ascent (`broadcastSinkhorn_linear_convergence`,
    `broadcastSinkhorn_projectedKernel_tendsto`, witnessed on `K = 3, n = 3` mixed-arity by
    `witnessBroadcastSinkhorn_mixed_arity`), alongside the exact `TauCeti` matrix Sinkhorn
    reduction and Birkhoff-contraction bound at `K = 2` (`broadcastSinkhorn_two_exists_fixedPoint`,
    `broadcastSinkhorn_two_linear_convergence`, `broadcastSinkhorn_positive_witness_fin2`).
  - For **merging Sinkhorn** (Algorithm 2 / Lemma 4 / Proposition 6,
    `MergePhi.lean`, `MergeSinkhorn.lean`), `arXiv:2603.12098v2`
    uses power-weighted scaling `mergePowScale`, layerwise output-marginal normalization `ζ^{(k)}`,
    and scalar receiver inversion `v_j ← Φ_j⁻¹(p_j)`. Well-posedness of `Φ_j : ℝ_{++} → ℝ_{++}`
    (`mergePhi_bijOn_Ioi`, `existsUnique_mergePhi_eq`), one-step invariants, power-weighted
    projective gauge symmetry and cross-layer gauge uniqueness (`sinkhornMergeStep_fixedPoint_gauge`),
    Slater fixed-point existence (`exists_sinkhornMergeStep_fixedPoint`), and global dual
    block-coordinate-ascent linear convergence (`mergeSinkhorn_linear_convergence`, witnessed by
    `witnessMergeSinkhorn_mixed_arity` and `witnessMergeSinkhorn_pos_contraction_k3`) are proved
    directly for **all `K ≥ 2`**.
- **Section V (Numerical Experiments)**: Synthetic MATLAB mixing simulations (§V.A–B) and the
  MovieLens next-item prediction evaluation (§V.C, Tables I–II) are empirical experiments containing
  no mathematical theorems and are not formalized.

## Module Map

| Module | Contents & Correspondence |
| :--- | :--- |
| `Papers/arxiv_2603_12098/TensorHypergraph.lean` | §II: `Tensor`, `CubicalTensor`, `modeContract`, `fullContract`, `homogPoly`, `DirectedHyperedge`, `DirectedHypergraph` (bridged to `Hypergraph` and `TauCeti.UniformHypergraph`), `broadcastAdjTensor`, `mergeAdjTensor`, `ProbSimplex`, `PosProbSimplex`, `IsErgodicMarkovMatrix`, `klDivEntry`, `tensorKL`, `pivotWeightedBroadcastKL`. |
| `Papers/arxiv_2603_12098/Defs.lean` | §III, §IV, §VI: Broadcasting, merging, and `(r, s)` many-to-many dynamics, admissible/feasible sets, KL objectives, `projectedBroadcastKernel`, Dobrushin `mergeRowVar`, `mergePivotWeight`, `mergePowScale`, `mergePhi`, `mergePhiInv`, and Sinkhorn maps (`sinkhornBroadcastStep`, `dampedSinkhornBroadcastStep`, `sinkhornMergeStep`). |
| `Papers/arxiv_2603_12098/Preliminaries.lean` | §II, §III.C, §VI: Degree-normalized adjacency properties, Def. 1 (`isErgodicMarkovMatrix_iff_isPrimitive`), Lemma 1 (`projectedBroadcastKernel_rowStochastic_and_stationary`, `tendsto_nonuniformBroadcastStep_of_isPrimitive`), and `(r, s)` simplex preservation & reductions `r = 1` / `s = 1`. |
| `Papers/arxiv_2603_12098/KLProjection.lean` | §III.A–B, §VI: Finite-dimensional constrained KL-projection & KKT multiplier engine; Propositions 1 & 2 (existence, uniqueness, `broadcastScale`/`broadcastArityScale`/`broadcastPowScale` factorizations, converses), `existsUnique_manyToMany_merw_min`, and `proposition1_hypotheses_jointly_satisfiable_fin4`. |
| `Papers/arxiv_2603_12098/MergingErgodicity.lean` | §IV.A–C: Propositions 4 & 5 (existence, uniqueness, `mergePowScale` factorizations and converses), Lemma 2 (`l1Norm_mergeStep_sub_le`), Lemma 3 (`l1Norm_nonuniformMergeStep_sub_le`, `existsUnique_nonuniformMergeStep_fixedPoint`, `isStronglyErgodicMerge_nonuniformMergeStep`, `isStronglyErgodicMerge_mergeStep`), and `witnessNonuniformMerge_stronglyErgodic`. |
| `Papers/arxiv_2603_12098/MergePhi.lean` | §IV.D (Lemma 4, Algorithm 2): `mergeXi_eq_mergePhi`, `mergeZeta_eq_mul_sum`, `isOutputStochasticMerge_powScale`, smoothness & bijectivity of `mergePhi` (`mergePhi_bijOn_Ioi`, `existsUnique_mergePhi_eq`), one-step invariants (`sinkhornMergeStep_pos_symm_zeta_xi`), power-weighted gauge (`mergePowScale_gauge`, `sinkhornMergeStep_gauge`), and `sinkhornMergeStep_fixedPoint_iff`. |
| `Papers/arxiv_2603_12098/BroadcastSinkhorn.lean` | §III.D (Alg. 1 / Prop. 3): `dampedSinkhornBroadcastStep` gauge symmetry, one-step `φ = 1`, fixed-point optimality, Slater existence, bipartite & receiver-swap gauge uniqueness (`K ≥ 2`), `K = 2` `TauCeti` Sinkhorn reduction & Birkhoff-contraction linear convergence (`broadcastSinkhorn_positive_witness_fin2`). |
| `Papers/arxiv_2603_12098/BroadcastSinkhornConvergence.lean` | §III.D (Alg. 1 / Prop. 3): Global `ℓ₁` geometric convergence of `dampedSinkhornBroadcastStep` for all `K ≥ 2` and sparse Slater-feasible `A` via dual coordinate ascent (`broadcastSinkhorn_linear_convergence`), induced kernel convergence (`broadcastSinkhorn_projectedKernel_tendsto`), and mixed-arity `K = 3, n = 3` witness (`witnessBroadcastSinkhorn_mixed_arity`). |
| `Papers/arxiv_2603_12098/MergeSinkhorn.lean` | §IV.D (Proposition 6): `sinkhornMergeStep_fixedPoint_min`, `sinkhornMergeStep_fixedPoint_unique_tensor`, `exists_sinkhornMergeStep_fixedPoint`, cross-layer power-weighted gauge uniqueness (`sinkhornMergeStep_fixedPoint_gauge`), `sinkhornMergeStep_iterate_pos_and_xi`, global linear convergence (`mergeSinkhorn_linear_convergence`), and mixed-arity witnesses (`witnessMergeSinkhorn_mixed_arity`, `witnessMergeSinkhorn_pos_contraction_k3`). |
| `Papers/arxiv_2603_12098/UniformBroadcastCounterexamples.lean` | Genuine-carrier counterexamples `broadcast_boundary_no_pos_scaling` and `broadcast_nonuniform_p_no_outer_scaling`. |
| `Papers/arxiv_2603_12098/NonuniformBroadcastCounterexamples.lean` | Genuine-carrier counterexamples `nonuniform_broadcast_zero_weight_nonunique`, `nonuniform_broadcast_no_shared_v`, `sinkhornBroadcast_gauge_nonunique`, and `sinkhornBroadcast_one_step_eta_ne_p`. |
| `Papers/arxiv_2603_12098/BroadcastOscillationCounterexample.lean` | `sinkhornBroadcast_k4_diverges` (step-2 residual growth and divergence of `(u_t, v_t)` and `B_t` on `oscillatingHypergraph4x8` from `(1, 1)` under Slater feasibility at `k = 4`). |
| `Papers/arxiv_2603_12098/MergingCounterexamples.lean` | `v2` Section IV sharpness & structural witnesses: `merge_boundary_no_pos_pow_scaling`, `mergeStep_not_lipschitz_on_pos_orthant`, `nonuniformMerge_noncontractive_nonunique`, and `sinkhornMerge_gauge_nonunique`. |

## Formalization Notes

During formalization of `arXiv:2603.12098v2` (`main.tex`),
Section III's broadcasting statements still require minor edge-case hypotheses or exponent
adjustments to hold literally, whereas the `v2` revision resolved the earlier discrepancies in
Section IV (merging) and Section VI. For each Section III item below, we formalize both a concrete
genuine-carrier counterexample to the literal `v2` wording (proved under standard Lean axioms) and
the repaired formulation together with all downstream results.

### Summary of `arXiv:2603.12098v2` Section III Discrepancies and Repairs

| Item | Compiled Source Location (`arXiv:2603.12098v2`) | Summary of Discrepancy | Formal Counterexample (`Papers.arxiv_2603_12098`) | Repaired Result(s) |
| :--- | :--- | :--- | :--- | :--- |
| **1a** | Prop. 1 (Eq. (4)), `main.tex:259-300` | Nonemptiness of `ℬ(p)` alone does not guarantee strictly positive `(u, v)` without a Slater relative-interior hypothesis. | `broadcast_boundary_no_pos_scaling` | `exists_broadcastScale_of_pivotWeightedBroadcast_min`, `exists_broadcastScale_of_broadcast_min_uniform`, `exists_broadcastPowScale_of_broadcast_min` |
| **1b** | Prob. 1 (Eq. (3)) & Prop. 1, `main.tex:233-300` | Unweighted `tensorKL` minimization disagrees with unexponentiated `broadcastScale` when `p` is non-uniform. | `broadcast_nonuniform_p_no_outer_scaling` | `exists_broadcastScale_of_pivotWeightedBroadcast_min`, `exists_broadcastScale_of_broadcast_min_uniform`, `exists_broadcastPowScale_of_broadcast_min` |
| **2a** | Non-uniform weights & Prob. 2 / Prop. 2, `main.tex:307, 341-368` | Allowing `λ_k ≥ 0` (`∑ λ_k = 1`) instead of `λ_k > 0` breaks uniqueness of the optimal tensor family whenever any `λ_k = 0`. | `nonuniform_broadcast_zero_weight_nonunique` | `existsUnique_nonuniformBroadcast_merw_min`, `existsUnique_nonuniformPivotBroadcast_merw_min`, `exists_broadcastArityScale_of_nonuniformPivotBroadcast_min` |
| **2b** | Prop. 2 (Eq. (8)), `main.tex:351-368` | An unexponentiated layer-independent vector `v` cannot simultaneously scale mixed-arity layers `k = 2, 3, ...`; the KKT factorization gives `v^{1/(k-1)}`. | `nonuniform_broadcast_no_shared_v` | `broadcastArityScale`, `exists_broadcastArityScale_of_nonuniformPivotBroadcast_min`, `nonuniformPivotBroadcastKL_min_of_broadcastArityScale` |
| **3a** | Proof of Alg. 1 / Prop. 3, `main.tex:433, 456-463` | Un-damped `v⁺ = v ⊙ (p ⊘ η(u, v))` fails `η(u⁺, v⁺) = p` (and is not an exact dual block maximization) for `k ≥ 3` because receiver scaling enters with degree `k - 1 ≥ 2`. | `sinkhornBroadcast_one_step_eta_ne_p` | `dampedSinkhornBroadcastStep_two_eta` (exact at `K = 2`) |
| **3b** | Alg. 1 & Prop. 3, `main.tex:423-473` | Literal un-damped `sinkhornBroadcastStep` can oscillate/diverge at `k = 4` on the simple `4`-uniform hypergraph `oscillatingHypergraph4x8` from `(1, 1)` under Slater feasibility. | `sinkhornBroadcast_k4_diverges` | `dampedSinkhornBroadcastStep`, `broadcastSinkhorn_two_exists_fixedPoint`, `broadcastSinkhorn_two_linear_convergence`, `broadcastSinkhorn_linear_convergence`, `broadcastSinkhorn_projectedKernel_tendsto` |

### Detailed Notes, `v2` Revisions, and Sharpness Witnesses

1. **Uniform Broadcasting (Section III.A, `main.tex:233-300`)**:
   - **1a (Boundary support).** Proposition 1 (`main.tex:259-266`) assumes only
     that `ℬ(p)` is nonempty, yet asserts strictly positive factors `u, v ∈ ℝ^n_{++}` in
     Eq. (4). On the `4`-vertex `2`-uniform one-tail directed hypergraph `bridgeHypergraph`
     (cycles `0 ↔ 1`, `2 ↔ 3`, and bridge `0 → 2`, all `outDegree ≥ 1`) with uniform target
     `p = (1/4, 1/4, 1/4, 1/4)`, stationarity forces `ℬ![0, 2] = 0` on the bridge hyperedge even
     though `𝒦![0, 2] = (1/4)(1/2) > 0` (`Papers.arxiv_2603_12098.broadcast_boundary_no_pos_scaling`).
     Adding a Slater relative-interior condition (`∃ B₀ ∈ BroadcastFeasible k n p A, HasSameSupport B₀ A`)
     restores strict positivity of the multipliers.
   - **1b (Unweighted KL vs. outer-product scaling).** Minimizing the unweighted `tensorKL`
     objective Eq. (3) (`main.tex:235-239`) is equivalent to minimizing relative entropy with
     respect to `𝒦` only if the `p_{j_1}` pivot weight is included outside the logarithm, as in
     `pivotWeightedBroadcastKL`; the shift identity at `main.tex:251-255` holds for the unweighted
     objective Eq. (3) without the outer `p_{j_1}` weight needed for `broadcastScale`
     (`tensorKL_eq_broadcastPrior_add_sum_log`), while the first-order condition (`main.tex:290`)
     retains `p_{j_1} β_{j_2}` and line `299` sets `v_j = exp(-p_j β_j)`. On `completeDigraph3`
     with `p = (5/22, 8/22, 9/22)`,
     the unique outer-product-scaled feasible kernel `scaledKernelK3` lies in the Slater interior but
     is strictly suboptimal for `tensorKL` (`Papers.arxiv_2603_12098.broadcast_nonuniform_p_no_outer_scaling`).
     We formalize the pivot-weighted repair (`existsUnique_pivotWeightedBroadcast_merw_min`,
     `exists_broadcastScale_of_pivotWeightedBroadcast_min`, `pivotWeightedBroadcastKL_min_of_broadcastScale`),
     the uniform-`p` specialization (`exists_broadcastScale_of_broadcast_min_uniform`), and the exact
     unweighted characterization (`exists_broadcastPowScale_of_broadcast_min`).

2. **Non-Uniform Broadcasting (Section III.B, `main.tex:305-368`)**:
   - **2a (Zero layer weights).** Section III.B introduces nonnegative weights `λ_k ≥ 0` with
     `∑_{k=2}^K λ_k = 1` (`main.tex:307`), without omitting zero-weight layers from Proposition 2
     (unlike Section IV.B at `main.tex:665`). When `λ_3 = 0` on `K = 3, n = 4`
     (`(bridgeHypergraph, completeOneTailHypergraph3x4)`), any feasible choice on layer `3` has
     identical constraints and objective value, refuting uniqueness
     (`Papers.arxiv_2603_12098.nonuniform_broadcast_zero_weight_nonunique`). Requiring `0 < lam k`
     for all `k ∈ Finset.Icc 2 K` restores unique existence (`existsUnique_nonuniformBroadcast_merw_min`,
     `existsUnique_nonuniformPivotBroadcast_merw_min`).
   - **2b (Shared unexponentiated `v` across mixed arities).** In `main.tex:360-367`, the
     single receiver multiplier `β_{j_2}` appears once in the first-order condition (`364`) for an
     arity-`k` tensor with `k - 1` symmetric receiver modes, so exponentiation yields factors
     `v_{j_m}^{1/(k-1)}` (`broadcastArityScale`) rather than `v_{j_m}`. Even with `λ_2 = λ_3 = 1/2`,
     Slater interior feasibility, and `nonuniformPivotBroadcastKL`, on `(completeDigraph3,
     completeOneTail3x3)` with `mixedProb3 = (3/10, 3/10, 2/5)` the unique minimizer
     `mixedOptimalKernel` admits no unexponentiated `(u, v)` representation across `k = 2, 3`
     (`Papers.arxiv_2603_12098.nonuniform_broadcast_no_shared_v`). Replacing `broadcastScale` with
     `broadcastArityScale` yields `exists_broadcastArityScale_of_nonuniformPivotBroadcast_min` and
     `nonuniformPivotBroadcastKL_min_of_broadcastArityScale`.

3. **Broadcasting Sinkhorn-Schrödinger Scaling (Section III.D, `main.tex:395-477`)**:
   - **Typographical slips in `main.tex:407, 419`.** Line `407` omits `∑_{k=2}^K λ_k` in the
     definition of `φ(u, v)` (Eq. (9), unlike Eq. (6)), and line `419` reverses the
     arguments as `ℬ^{(k)}(v⋆, u⋆)` (the stray `λ_k` in `K^{(k)}` was corrected in `v2` at line `404`).
   - **3a–3b (Existence phrasing in `v2`, one-step dual exactness, and `k = 4` oscillation).**
     `arXiv:2603.12098v2` revised Proposition 3 (`main.tex:439-441`) to assert
     existence of a fixed point `(u^\star, v^\star)` corresponding to the unique optimal transition
     tensors (reflecting projective gauge non-uniqueness,
     `Papers.arxiv_2603_12098.sinkhornBroadcast_gauge_nonunique`) rather than uniqueness of
     `(u^\star, v^\star)`. However, Algorithm 1's un-damped `v`-update still fails
     `η(u⁺, v⁺) = p` (and exact dual block maximization, `main.tex:456-463`) after one step at
     `k = 3` (`Papers.arxiv_2603_12098.sinkhornBroadcast_one_step_eta_ne_p`) and
     oscillates/diverges at `k = 4` (`Papers.arxiv_2603_12098.sinkhornBroadcast_k4_diverges`).
     Using `dampedSinkhornBroadcastStep` (`broadcastArityScale` with `1/(k-1)` exponent),
     `BroadcastSinkhorn.lean` and `BroadcastSinkhornConvergence.lean` establish positivity, row
     normalization, fixed-point optimality, Slater existence, bipartite and receiver-swap projective
     gauge uniqueness (`K ≥ 2`), exact reduction to two-marginal `TauCeti` matrix Sinkhorn scaling
     with Birkhoff linear convergence at `K = 2` (`broadcastSinkhorn_two_exists_fixedPoint`,
     `broadcastSinkhorn_two_linear_convergence`, `broadcastSinkhorn_positive_witness_fin2`), and
     global `ℓ₁` linear convergence of both transition tensors and `projectedBroadcastKernel` for
     **all `K ≥ 2`** and all sparse Slater-feasible `A` via dual coordinate ascent
     (`broadcastSinkhorn_linear_convergence`, `broadcastSinkhorn_projectedKernel_tendsto`,
     witnessed on `K = 3, n = 3` by `witnessBroadcastSinkhorn_mixed_arity`).

4. **Section IV (`arXiv:2603.12098v2` Revisions & Sharpness Witnesses, `main.tex:479-1208`)**:
   - In `arXiv:2603.12098v2`, the authors revised Section IV so that the literal formal statements
     hold directly: Proposition 4 (`main.tex:535-659`) and Proposition 5 (`main.tex:705-765`)
     incorporate the Slater relative-interior hypothesis and power-weighted scaling `v_{j_k}^{ω}`,
     Section IV.B (`main.tex:664-702`) sums over `k = 2..K` and omits zero-weight layers, Definition 4
     and Lemmas 2–3 (`main.tex:781-885`) are stated on the probability simplex `Δ_n` with `k = 2..K`,
     and Section IV.D (`main.tex:887-1208`) introduces the shared receiver scaling `v_j ← Φ_j⁻¹(p_j)`
     (Lemma 4, Proposition 6, Algorithm 2). (Minor notation slips in `main.tex:537-538` writing
     `ℳ(p)` for `ℳ_k(p)` do not affect the mathematical content.)
   - `MergingCounterexamples.lean` provides four sharpness and structural witnesses for the `v2`
     hypotheses:
     - `merge_boundary_no_pos_pow_scaling`: necessity of the Slater relative-interior hypothesis in
       `v2` Proposition 4 (`main.tex:535-555`).
     - `mergeStep_not_lipschitz_on_pos_orthant`: sharpness of the `ProbSimplex n` (`Δ_n`) domain in
       `v2` Lemma 2 (`main.tex:803-812`).
     - `nonuniformMerge_noncontractive_nonunique`: explicit witness for the `v2` Lemma 3 remark
       (`main.tex:884`) when `∑_{k=2}^K λ_k (k - 1) δ(ℳ^{(k)}) < 1` fails.
     - `sinkhornMerge_gauge_nonunique`: power-weighted projective gauge symmetry
       `(d^{ω_a} 𝒰^{(k)}_a, d⁻¹ v_j)` of fixed points of `v2` Algorithm 2 (`main.tex:1057-1190`).

5. **Section VI Index Fix in `arXiv:2603.12098v2` (`main.tex:1448`)**:
   - `v2` corrected the final index in the `(r, s)` many-to-many entry notation from `j_s` to
     `j_{r+s}` (`main.tex:1448`), matching `manyToManyOutSum`, `manyToManyStep`, and
     `existsUnique_manyToMany_merw_min`.
