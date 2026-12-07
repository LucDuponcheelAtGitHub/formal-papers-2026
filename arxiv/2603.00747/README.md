# Formalization of `arXiv:2603.00747`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On uniqueness sets and coefficients of multiple Walsh series converging over cubes* by Anna Kazakova (`Kazakova.tex`).

## Source & Attribution

- **Title**: *On uniqueness sets and coefficients of multiple Walsh series converging over cubes*
- **Author(s)**: Anna Kazakova
- **Copyright**: Copyright © 2026 Anna Kazakova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00747 (`arXiv:2603.00747v1`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, auxiliary lemmas, theorems, corollaries, examples, and counterexamples in this formalization are proved inside `namespace Papers.arxiv_2603_00747` solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem postulates. The formalization builds directly over the canonical `CantorDyadicGroup`, `CantorDyadicGroup.walsh`, `CantorDyadicGroup.rademacher`, and `CantorDyadicGroup.dirichletKernel` carriers in `PaperLib.Analysis.CantorDyadicGroup`, `Nat.popcount` in `PaperLib.Data.Nat.Popcount`, and `Mathlib` measure theory and Egorov convergence.

All compiled mathematical lemmas, theorems, corollaries, and examples (Lemmas 2.1–2.4, labeled `lem-1`, `lem-2`, `lem-4`, `lem-5`; Theorems 1–10; Corollaries 1–3; Example 1; and Remarks 4–5) are formalized faithfully, subject to the repaired statement hypotheses and counterexamples documented in [Formalization Notes](#formalization-notes) (generator index shift and alternating signs in Lemma 2.1 (`lem-1`) and proofs, contraction inclusion vs. equality, non-strict inequality in Lemma 2.4 (`lem-5`), unboundedness of `K` in Theorem 3, closedness of components in Theorem 8, property `P` plus positivity in Theorem 9, and coordinate-overlap plus `(m + 1)`-dimension note in Example 1). Non-theorem expository material in the preprint — geometric descriptions on `[0, 1]^d` (Remarks 1–3), illustrative figures (Section 4, Figs. 1–5), and the informal intersecting-planes discussion and open two-dimensional cross question in Remark 6 (`(3.38)`–`(3.39)`) — lies outside formal theorem scope. In Example 1 (`exmpl`), slice positivity holds unconditionally for the fixed plane partition (`dyadicPlane{P,D,Q}_slice_pos_self`) and for arbitrary splits `e'` when at least one non-free plane coordinate lies in `ι₁` (`dyadicPlane{P,D,Q}_slice_pos`), while failing when `e'` swaps blocks (`exmpl_disjoint_split_counterexample`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2603_00747/Defs.lean) | Dyadic group vectors `DyadicVec`, product Haar measure, cubes/boxes, Walsh functions, Dirichlet kernels, quasimeasures, contraction operator, Dirichlet sets, and dyadic planes (`D_m`, `Q_{m,q}`, `P_m`) |
| [`AuxLemmas.lean`](Papers/arxiv_2603_00747/AuxLemmas.lean) | Lemmas 2.1 and 2.2 (`lem_1`, `lem_1_alt_split`, `lem_2`, `lem_2_fintype`) and counterexamples for shifted generator indices, `T_k`, and contraction equality |
| [`QuasimeasureProps.lean`](Papers/arxiv_2603_00747/QuasimeasureProps.lean) | `ℂ`-vector space structure on `Quasimeasure`, Dirichlet kernel block expansions `(2.10)`, dyadic subdivision `(2.13)`, and `dyadicCosetIdx` |
| [`StepIntegral.lean`](Papers/arxiv_2603_00747/StepIntegral.lean) | Cylinder step-function integrals `quasimeasureStepIntegral`, canonical linear isomorphism `(2.14)` (`generatedQuasimeasureEquiv`), and Dirichlet-kernel step integral formulas |
| [`QuasimeasureSupport.lean`](Papers/arxiv_2603_00747/QuasimeasureSupport.lean) | Support vanishing, Plotnikov's closed-support containment (`quasimeasureSupp_subset_of_isClosed`), Lemmas 2.3–2.4 (`lem_4`, `lem_5`) + strict counterexample, and `IsCubeUniquenessSet` invariance |
| [`QuasimeasureContinuity.lean`](Papers/arxiv_2603_00747/QuasimeasureContinuity.lean) | Theorem 1 (`th_2_1_fintype`, `th_2_1`), Remark 4 (`th_2_1_fintype_subseq`, `th_2_1_subseq`), closedness of dyadic planes/cosets, Example 1 slice positivity (`dyadicPlane{P,D,Q}_slice_pos`, `_self`), and incompatible-split counterexample |
| [`QuasimeasureBlockLim.lean`](Papers/arxiv_2603_00747/QuasimeasureBlockLim.lean) | Theorem 2 (`th_2_2_local`, `th_2_2`) along property-`P` sequences of bounded binary Hamming weight |
| [`CantorLebesgue.lean`](Papers/arxiv_2603_00747/CantorLebesgue.lean) | Theorem 9 repaired (`theorem_1_1`), Theorem 9 counterexample (`theorem_1_1_counterexample`), and Theorem 10 (`theorem_1_2`) |
| [`DirichletUniqueness.lean`](Papers/arxiv_2603_00747/DirichletUniqueness.lean) | Partial Dirichlet sets `WD^{d-m}(2^K 1) × G^m`, Theorem 3 (`th_3_1_local`, `th_3_1`) + bounded counterexamples (`th_3_1_bounded_counterexample`, `th_3_1_const_one_counterexample`), Theorem 4 (`th_3_5_local`, `th_3_5`), and Theorem 5 (`th_3_2_local`, `th_3_2`) |
| [`PlanesUniqueness.lean`](Papers/arxiv_2603_00747/PlanesUniqueness.lean) | Theorem 6 (`th_3_4_local`, `th_3_4`), Corollary 1 (`th_3_6`), Theorem 7 (`th_3_3_local`, `th_3_3`), Corollaries 2–3 (`no_important`, `important`), Theorem 8 (`th_3_7`) + non-closed counterexample, and Remark 5 |

## Paper-to-Lean Result Index

| Source Item | Lean Declaration(s) |
| :--- | :--- |
| Section 2.1–2.2 (`Eq:PG-El`..`Eq:WFS-11`, `kvazi-mese`, `Eq:Canon-Iso`, `r_2`, `Eq:U-05`) | `DyadicVec`, `dyadicVecHaar`, `dyadicCube`, `walshVec`, `dirichletKernel`, `Quasimeasure`, `generatedQuasimeasureEquiv`, `quasimeasureSupp`, `contraction`, `dirichletSet` |
| `Subsub:F-Tau-05` (Plotnikov support containment) | `quasimeasureSupp_subset_of_isClosed` |
| Lemma 2.1 (`lem-1`, eq. `(2.16)`) | `lem_1`, `lem_1_alt_split`, `lem_1_shifted_index_counterexample` |
| Lemma 2.2 (`lem-2`, eq. `(2.22)`) | `lem_2`, `lem_2_fintype` |
| Lemma 2.3 (`lem-4`, eq. `(2.23)`) | `lem_4_of_const`, `lem_4`, `lem_4_cube` |
| Lemma 2.4 (`lem-5`) | `lem_5`, `lem_5_strict_counterexample` |
| Section 3.1 (`R_m`, `D_m`, `P_m`, `all`) | `dyadicPlaneQ`, `dyadicPlaneD`, `dyadicPlaneP`, `dyadicSetCoset`, `dyadicPlane{P,D,Q}_isClosed` |
| Theorem 1 (`th-2-1`, `Eq:1:1`–`Eq:1:11`) & Remark 4 | `th_2_1_fintype`, `th_2_1`, `th_2_1_fintype_subseq`, `th_2_1_subseq`, `th_2_1_proof_sum_counterexample` |
| Example 1 (`exmpl`) | `dyadicPlaneP_slice_pos`, `dyadicPlaneD_slice_pos`, `dyadicPlaneQ_slice_pos`, `dyadicPlaneP_slice_pos_self`, `dyadicPlaneD_slice_pos_self`, `dyadicPlaneQ_slice_pos_self`, `exmpl_disjoint_split_counterexample` |
| Theorem 2 (`th-2-2`, `Eq:2:1`–`Eq:2:2`) | `th_2_2_local`, `th_2_2` |
| Theorem 3 (`th-3-1`, `RD_m(K)`) | `partialDirichletTwoPowSet`, `th_3_1_local`, `th_3_1`, `th_3_1_bounded_counterexample`, `th_3_1_const_one_counterexample` |
| Theorem 4 (`th-3-5`) | `th_3_5_local`, `th_3_5` |
| Theorem 5 (`th-3-2`) | `th_3_2_local`, `th_3_2` |
| Theorem 6 (`th-3-4`) | `th_3_4_local`, `th_3_4` |
| Corollary 1 (`important-WD`, `th-3-6`) | `th_3_6`, `th_3_6_dim2` |
| Theorem 7 (`th-3-3`) | `th_3_3_local`, `th_3_3` |
| Corollary 2 (`no-important`, `super-all`) | `IsBasicUniquenessFamily`, `no_important` |
| Corollary 3 (`important`, `all`) | `IsDyadicPlane`, `IsDyadicPlane.isCubeUniquenessSet`, `important` |
| Theorem 8 (`th-3-7`) & Remark 5 | `th_3_7_of_isClosed_union`, `th_3_7`, `pairwise_disjoint_dyadicPlanes_isCubeUniquenessSet`, `th_3_7_nonclosed_separation_counterexample` |
| Theorem 9 (`theorem-1-1`) | `theorem_1_1`, `theorem_1_1_counterexample` |
| Theorem 10 (`theorem-1-2`) | `theorem_1_2` |

## Formalization Notes

This section records mathematical discrepancies found between the literal statements or proof expressions in Anna Kazakova's preprint `arXiv:2603.00747v1` (`Kazakova.tex`) and the formalized results in `Papers/arxiv_2603_00747/`. Every discrepancy below is accompanied by a verified counterexample and a repaired formalization inside `namespace Papers.arxiv_2603_00747`.

### 1. Generator Index Shift and Alternating Signs in Lemma 2.1 (`lem-1`) and Theorem 1 (`th-2-1`)

- **Compiled source location**: `Kazakova.tex`, Section 2.3, Lemma 2.1 (`lem-1`, eq. `(2.16)` / `eq-0-0`, lines 480–497); Section 3.2, proof of Theorem 1 (`th-2-1`, lines 764–777, eq. `Eq:1:4` `(3.9)`); Section 3.4, proof of Theorem 9 (`theorem-1-1`, lines 1221–1236, eqs. `Eq:1:1-1` `(3.42)`, `Eq:1:2-2` `(3.43)`).
- **Discrepancy**: Under the 0-indexed definitions `(2.1)` (`g = \bigoplus_{k=0}^\infty g_k e_k`) and `W_n(g) = \prod_{k=0}^\infty (-1)^{g_k n_k}`, the Rademacher function `R_k = W_{2^k}` flips sign under `e_k`, not `e_{k+1}` (as already written in Lemma 2.2 (`lem-2`)). With `e_{k_j + 1}`, the sum in Lemma 2.1 fails to vanish when indices drop below `2^{k_j}`. Moreover, when summing over all `σ ∈ Σ^d` (rather than the even-parity subgroup `Σ^d_2`) in the proof sum `T_k` of Theorem 1 (`(3.10)`), the alternating sign factor `(-1)^{|σ|}` is required so that the partial sums `S_{2^k + 2^s} - S_{2^k}` cancel on lower-frequency blocks `n^* < 2^k`.
- **Counterexamples**:
  - `lem_1_shifted_index_counterexample` (`AuxLemmas.lean`): for `d = 2`, `l = 1`, `k_1 = 0`, `r = 0`, `c_{(1,0)} = 1` (else `0`), `g = 0`, the shifted-index sum equals `2 ≠ 0` while the right-hand side is `0`.
  - `th_2_1_proof_sum_counterexample` (`AuxLemmas.lean`): for `d = 2`, `k = 1`, `s = 0`, `c_{(0,2)} = 1` (else `0`), `η = 0`, `ξ = 0`, the unweighted sum over `parityZeroVecs 1` evaluates to `1 ≠ 0` even though no multi-index has `2^1 ≤ n^*`.
- **Repair**: `lem_1` uses `dyadicGenVec (k j)` matching Lemma 2.2 (`lem_2`), and `th_2_1_fintype` uses the alternating-sign split identity `lem_1_alt_split` with `sigmaWeight σ = (-1)^{|σ|}`.

### 2. Contraction Operator Set Inclusion vs. Equality (`(2.15)` / `r_2`)

- **Compiled source location**: `Kazakova.tex`, Section 2.2 (`r_2`, line 474) and Section 3.1 (`R_m`, eq. `(3.1)`, line 665).
- **Discrepancy**: For `q ≤ p`, the text writes `C_q(g) = C_p(x)` as meaning `g ∈ C_{p-q}(x)`. Because `C_q(g)` has cardinality `2^q` whereas `C_p(x)` has cardinality `2^p`, literal set equality fails whenever `q < p`; the intended relation is inclusion `C_q(g) ⊆ C_p(x)` (equivalently `(C_q(g) ∩ C_p(x)).Nonempty`, or `(⋂ a, C_{q_a}(g^{j_a})).Nonempty` in `(3.1)`).
- **Counterexample**: `contraction_literal_eq_counterexample` (`AuxLemmas.lean`): `contraction 0 0 ≠ contraction 1 0` (since `dyadicGen 0 ∈ contraction 1 0` but `dyadicGen 0 ∉ contraction 0 0`).
- **Repair**: Proved exact characterizations `contraction_subset_contraction_iff`, `contraction_inter_nonempty_iff` (`Defs.lean`), and `mem_dyadicPlaneQ_iff` (`Defs.lean`) using `contraction`.

### 3. Strict vs. Non-Strict Inequality in Lemma 2.4 (`lem-5`)

- **Compiled source location**: `Kazakova.tex`, Section 2.3, Lemma 2.4 (`lem-5`, lines 638–641).
- **Discrepancy**: Lemma 2.4 (`lem-5`) states the strict inequality `τ(Δ^* × Δ^{(k)}(ξ)) > 2^{-m(k - k_0)} C`. When `τ` is equally distributed across the `2^m` sub-parallelepipeds at each subdivision step, every choice achieves exact equality `2^{-m(k - k_0)} C`.
- **Counterexample**: `lem_5_strict_counterexample` (`QuasimeasureSupport.lean`): for `d = 2`, `m = 1`, `k₀ = 0`, and the Haar probability quasimeasure (`c_0 = 1`, `c_n = 0` for `n ≠ 0`), `(τ.onCube 0 m₀).re = 1 > 0`, yet `(τ.toBox ...).re = 2^{-k}` for every `ξ` and `k ≥ 1`.
- **Repair**: `lem_5` establishes the weak inequality `(τ.onCube k₀ m₀).re / 2^{m(k - k_0)} ≤ (τ.toBox ...).re ≤ ‖τ.toBox ...‖`, which suffices for all downstream uniqueness contradictions in Theorems 3, 6, and 7.

### 4. Unboundedness Hypothesis in Theorem 3 (`th-3-1`)

- **Compiled source location**: `Kazakova.tex`, Section 3.3, Theorem 3 (`th-3-1`, lines 951–960) and Section 2.1 (`ℕ_0 := ℕ ∪ {0}`, lines 131–132).
- **Discrepancy**: Theorem 3 omits the hypothesis that the exponent sequence `K = (k_i ∈ ℕ)` is unbounded (under `Kazakova.tex:131–132`, `ℕ = {1, 2, ...}`). If `K` is constant (e.g., `K_i = 1` for all `i`, or any fixed `k₀ : ℕ`), then `WD^{d-m}(2^K 1) × G^m` is a clopen subgroup of positive Haar measure `1/2`, and a finite Walsh polynomial vanishes identically outside it, so it is an `M`-set rather than a `U`-set.
- **Counterexample**: `th_3_1_bounded_counterexample` (arbitrary `k₀ : ℕ`) and `th_3_1_const_one_counterexample` (`K = fun _ ↦ 1`, satisfying `k_i ∈ ℕ = {1, 2, ...}`) in `DirichletUniqueness.lean`: for any `m < d` and `c` supported on `0` and `combine e (fun _ ↦ 2 ^ k₀) (fun _ ↦ 0)` with value `1`, the cubic partial sums for `N ≥ 2 ^ k₀ + 1` vanish identically outside `partialDirichletTwoPowSet e (fun _ ↦ k₀)` while `c 0 = 1 ≠ 0`.
- **Repair**: `th_3_1` and `th_3_1_local` include the explicit unboundedness hypothesis `∀ M : ℕ, ∃ i : ℕ, M ≤ K i`.

### 5. Closedness Hypothesis in Theorem 8 (`th-3-7`)

- **Compiled source location**: `Kazakova.tex`, Section 3.3, Theorem 8 (`th-3-7`, lines 1173–1182).
- **Discrepancy**: Theorem 8 assumes only that `A^1, ..., A^q` are pairwise disjoint subsets of the sets `(3.37)` (`super-all`), arguing that around a support point one can choose a sufficiently small dyadic cube meeting only one `A^i`. Pairwise disjointness alone does not prevent `A^j` from accumulating onto a point of `A^i`, so every dyadic cube around that point meets multiple `A^j`.
- **Counterexample**: `th_3_7_nonclosed_separation_counterexample` (`PlanesUniqueness.lean`): in `G^2`, `A₁ = ({0} × G) \ {(0, 0)}` and `A₂ = G × {0}` are disjoint subsets of coordinate planes whose union is the two-dimensional cross `(3.39)` (explicitly noted as open in Remark 6), yet `(0, 0) ∈ closure A₁ ∩ A₂` and every dyadic cube containing `(0, 0)` meets both `A₁` and `A₂`.
- **Repair**: `th_3_7` adds `∀ i, IsClosed (A i)` (and `th_3_7_of_isClosed_union` relaxes this to `IsClosed (⋃ i, A i)` with pairwise disjoint `closure (A i)`), while Remark 5 (`pairwise_disjoint_dyadicPlanes_isCubeUniquenessSet`) holds directly since dyadic planes are closed.

### 6. Property `P` and Positivity in Theorem 9 (`theorem-1-1`)

- **Compiled source location**: `Kazakova.tex`, Section 3.4, Theorem 9 (`theorem-1-1`, lines 1206–1245).
- **Discrepancy**: Theorem 9 assumes only `limsup_{s → ∞} #n_s < ∞`, omitting property `P` from Theorem 2 (the lowest nonzero binary digit index of `n_s` tends to `∞`, i.e., `∀ q, ∀ᶠ s, 2 ^ q ∣ n s`) and positivity `0 < n_s` (corresponding to `n_s ∈ ℕ = {1, 2, ...}`). In the proof (`(3.42)`–`(3.43)`), Lemma 2.2 (`lem-2`) yields a threshold `k₀` (which may satisfy `k₀ ≥ 1`) requiring every binary exponent `k_j` of `n_s` to satisfy `k_j ≥ k₀`. Without property `P`, low-order bits remain active as `s → ∞` and two distinct indices whose bit difference lies outside `A` can cancel identically on `A`.
- **Counterexample**: `theorem_1_1_counterexample` (`CantorLebesgue.lean`): for any `d ≥ 2`, `A = {g ∈ G^d | g^0_0 = 0}` has Haar measure `2⁻¹ > 0`, `n_s = 2^{s+1} + 1` satisfies `(n_s).popcount = 2` for all `s`, and setting `c (fun _ ↦ n_s) = 1`, `c (Function.update (fun _ ↦ n_s) 0 (2^{s+1})) = -1` (else `0`) yields `S_N(g) = 0` for all `N` and `g ∈ A` while `c (fun _ ↦ n_s) = 1 ↛ 0`.
- **Repair**: `theorem_1_1` explicitly assumes `∀ q : ℕ, ∀ᶠ s in atTop, 2 ^ q ∣ n s` and `∀ᶠ s in atTop, 0 < n s`.

### 7. Coordinate-Overlap Hypothesis and Plane Dimension in Example 1 (`exmpl`)

- **Compiled source location**: `Kazakova.tex`, Section 3.2, Example 1 (`exmpl`, lines 813–822) and `(3.7)` (`Eq:1:11`, line 745).
- **Discrepancy**: Example 1 asserts unconditionally that if `G^d \ A` is any dyadic plane `(3.4)` (`all`), then for **every** partition `{i_1, ..., i_m} = J ⊔ \overline{J}` and **every** `ξ ∈ G^m`, the plane `G^d \ A` and the slice plane `G^{d+|J|-m} × ξ^{\overline{J}}` do not coincide or embed into one another, so `(3.7)` holds for all cubes `Δ ∈ G^{d-m}`. It also describes `D_m` and `Q_{m,q}` as `m`-dimensional (line 816), whereas Section 3.1 (`Kazakova.tex:668, 684, 697`) establishes that `D_m` and `Q_{m,q}` are `(m + 1)`-dimensional. Whenever the slice partition `e'` differs from the plane partition `e` so that no constrained plane coordinate `e.symm (.inl a₀)` belongs to the slice's free coordinate block `e'.symm (.inl ·)`, the slice plane can coincide with or embed into `G^d \ A`, causing the slice measure in `(3.7)` to vanish.
- **Counterexample**: `exmpl_disjoint_split_counterexample` (`QuasimeasureContinuity.lean`): for `d = 2`, `m = 1`, `E = dyadicPlaneP e` (a dyadic plane `P_1^0` in `(3.4)`), swapped slice partition `e' = e.trans (Equiv.sumComm (Fin (2 - 1)) (Fin 1))` (for instance `P_1 = G × {0}` with the standard split `e'`), `J = ∅`, `ξ = 0`, and any `Δ = dyadicCube sΔ mΔ`, every point on the slice plane lies in `dyadicPlaneP e`, so the slice measure of `(dyadicSetCoset (dyadicPlaneP e) 0)ᶜ` is `0`.
- **Repair**: When the fixed plane partition `e' = e` is used (`Kazakova.tex:629`), slice positivity holds without extra overlap assumptions (`dyadicPlaneP_slice_pos_self`, `dyadicPlaneD_slice_pos_self`, `dyadicPlaneQ_slice_pos_self` in `QuasimeasureContinuity.lean`, matching `m < d` for `P_m` and `m + 2 ≤ d` for `(m + 1)`-dimensional `D_m, Q_{m,q}`). For general splits `e' ≠ e` (as used in Theorem 6 `th-3-4`), `dyadicPlaneP_slice_pos`, `dyadicPlaneD_slice_pos`, and `dyadicPlaneQ_slice_pos` include the sharp coordinate-overlap hypothesis `(a₀ : Fin (d - m)) (i₀ : ι₁) (hcoord : e.symm (.inl a₀) = e'.symm (.inl i₀))`.
