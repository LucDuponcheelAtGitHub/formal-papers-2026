# Classically Driven Hybrid Quantum Algorithms with Sequential Givens Rotations for Reduced Measurement Cost

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theorems of Benjamin Mokhtar, Noboru Inoue,
and Takashi Tsuchimochi, *Classically Driven Hybrid Quantum Algorithms with Sequential Givens
Rotations for Reduced Measurement Cost* (`arXiv:2603.08025v1`).

## Source & Attribution

- **Title**: *Classically Driven Hybrid Quantum Algorithms with Sequential Givens Rotations for Reduced Measurement Cost*
- **Author(s)**: Benjamin Mokhtar, Noboru Inoue, Takashi Tsuchimochi
- **Copyright**: Copyright © 2026 Benjamin Mokhtar, Noboru Inoue, Takashi Tsuchimochi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08025 (`arXiv:2603.08025v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Libraries

All formal definitions, identities, convergence proofs, commutator rank bounds, cumulant
decomposition identities, sampling distributions, angle-merging bounds, and statistical diagnostic
inequalities in Sections 2 and 3.1.3 of `arXiv:2603.08025v1` are formalized under
`namespace Papers.arxiv_2603_08025` (located under `Papers/arxiv_2603_08025/`). Numerical benchmark
plots in Sections 3.1–3.3 (molecular ground-state energies and CNOT counts for N₂, H₈, and H₆) are
empirical quantum-chemistry simulations rather than mathematical claims; the mathematical
diagnostics introduced in Section 3.1.3 (normalized Shannon entropy, participation ratio, and
Top-`K` probability mass) are formalized in full.

The formalization builds directly on canonical upstream carriers:
- **`Mathlib`**: `Matrix`, `Matrix.unitaryGroup`, `NormedSpace.exp`, `Matrix.toEuclideanCLM`,
  `EuclideanSpace`, `Submodule.span`, `PMF`, `Asymptotics.IsBigO`, `strictConcaveOn_log_Ioi`.
- **`Cslib`**: `Cslib.Probability.PMF.{uniformOfFintype, uniformOfFintype_apply}`.
- **`CslibFrontier`**: `Cslib.Quantum.{ket, measureProb, measure, pauliXPow, pauliZPow, pauliString}`,
  `Cslib.BitString.{signVal, add_self}`, `Cslib.Probability.PMF.{entropy, entropy_eq_sum, entropy_nonneg, entropy_pure, entropy_uniform, entropy_le_log_card}`.

## Module Structure

| Module | Contents |
|---|---|
| `Papers.arxiv_2603_08025` | Umbrella module re-exporting all seven submodules |
| `Papers.arxiv_2603_08025.Defs` | Core definitions: commutators, residuals, `2 × 2` Jacobi blocks, Givens rotations, `IsTransferGenerator`, Hermitian Pauli strings, Jordan–Wigner creation/annihilation and excitation operators |
| `Papers.arxiv_2603_08025.JacobiGivens` | Section 2.1 & 2.4: Heisenberg–Schrödinger eigenvalue equivalence, exact `2 × 2` Jacobi diagonalization, global off-diagonal Frobenius descent and greedy residual convergence, Quantum Jacobi `2`-element measurement formulas, SPQE short-time `O(Δt)` asymptotics |
| `Papers.arxiv_2603_08025.PauliBCH` | Section 2.2: Hermitian Pauli-string algebra, closed-form Pauli BCH expansion, single-`Y` real-rotation generators, particle-number symmetry breaking |
| `Papers.arxiv_2603_08025.FermionicCAR` | Section 2.2–2.3: Jordan–Wigner formula over `Cslib.Quantum`, exact CAR, pure-and-spectator factorization, high-rank annihilation, nilpotency `A^3 = -A`, transfer-generator property |
| `Papers.arxiv_2603_08025.FermionicBCH` | Section 2.3: Rodrigues exponential formula, Evangelista–Magoulas closed-form fermionic BCH dichotomy (Eqs. (27)–(28)), exact particle-number and `S_z` symmetry preservation |
| `Papers.arxiv_2603_08025.FermionicRankTruncation` | Sections 2.3 & 2.5.1: sharp commutator rank bounds, high-rank BCH stability, amplitude and rank-aware truncation action error bounds |
| `Papers.arxiv_2603_08025.CumulantSamplingMerging` | Sections 2.5.2, 2.6, 2.7 & 3.1.3: Yanai–Chan 3-body and HF-tailored 3-case restricted cumulant decomposition, deterministic stagnation, Monte Carlo sampling via `Cslib.Quantum.measure`, exact angle-merging bounds, Shannon entropy / PR / Top-`K` mass inequalities, and `H₂` joint non-vacuity witness |

## Paper-to-Lean Map

| Paper Location | Mathematical Statement | Lean Declaration (`Papers.arxiv_2603_08025.*`) |
|---|---|---|
| Sec. 2.1, Eqs. (6)–(8), (15) | Heisenberg–Schrödinger equivalence & zero-residual characterization | `eigenvalue_heisenberg_iff_schrodinger`, `heisenberg_eigen_iff_projections`, `residualVec_eq_zero_iff_eigen`, `norm_residualVec_eq_zero_iff_offDiag_zero` |
| Sec. 2.1, Eqs. (10)–(12), (16) | Givens unitary, transfer generator, off-diagonal Frobenius descent & greedy convergence | `IsTransferGenerator`, `givensUnitary_mem_unitaryGroup`, `givensUnitary_mulVec_ref`, `embeddedGivens_offDiagFrobSq`, `greedy_jacobi_residual_tendsto_zero` |
| Sec. 2.1, Eqs. (17)–(21) | Exact `2 × 2` Jacobi diagonalization & strict energy decrease | `givensRot_diag_jacobiAngleOpt`, `givensRot_diag_jacobiAngleArctan_of_lt`, `jacobiLowerEig_le_left`, `jacobiLowerEig_lt_left`, `complex_effBlock2x2_diag` |
| Sec. 2.2 | Jordan–Wigner representation `a_p = ½(X_p + i Y_p) Z_{< p}` & CAR | `jwAnnihilate_eq_pauli`, `jwAnnihilate_anticomm`, `jwCreate_anticomm`, `jwAnnihilate_jwCreate_anticomm` |
| Sec. 2.2, Eqs. (22)–(24) | Hermitian Pauli strings, exact Pauli BCH, single-`Y` real generators, particle-number breaking | `hermPauliString_isHermitian`, `hermPauliString_mul_self`, `hermPauliString_bch`, `pauliHamiltonian_bch`, `singleYPauliGen_isTransferGenerator`, `givensUnitary_singleYPauliGen_preserves_real`, `pauli_generator_breaks_particle_number` |
| Sec. 2.3, Eqs. (25)–(28) | `A^3 = -A`, Rodrigues formula, Evangelista–Magoulas closed-form fermionic BCH, `N̂` & `Ŝ_z` conservation | `fermionAntiHerm_cube_eq_neg`, `exp_smul_of_cube_eq_neg`, `bch_of_cube_eq_neg_comm`, `bch_of_cube_eq_neg_case1`, `bch_of_cube_eq_neg_case2`, `fermionExcitation_bch_dichotomy`, `commutator_fermionUnitary_totalNumberOp`, `commutator_fermionUnitary_spinZOp` |
| Sec. 2.3, Eqs. (29)–(31) | Pure-and-spectator factorization & sharp commutator rank bounds | `fermionExcitation_pure_spectator`, `fermionExcitation_spectator_mulVec_ket`, `commutator_mem_normalOrderedSpan`, `doubleCommutator_mem_normalOrderedSpan` |
| Sec. 2.4, Eqs. (34)–(36) | Quantum Jacobi `2`-element measurement formulas & SPQE `O(Δt)` asymptotics | `quantumJacobi_diag_measurement`, `quantumJacobi_offDiag_measurement`, `quantumJacobi_offDiag_measurement_of_real`, `spqe_short_time_conjugation`, `spqe_residual_state_isBigO`, `spqe_offDiag_overlap_isBigO` |
| Sec. 2.5.1 | High-rank BCH stability, amplitude & rank-aware truncation error bounds | `fermionExcitation_annihilates_low_particle`, `bch_preserves_high_rank`, `rankAwareTruncate_keeps_low_rank`, `rankAwareTruncate_preserves_action_above`, `ampTruncate_action_error_bound`, `rankAwareTruncate_action_error_bound` |
| Sec. 2.5.2, Eqs. (38)–(39) | Yanai–Chan 3-body cumulant, recursive `1/l` and `2/(l(l-1))` spectator contraction, 3-case HF-tailored restricted cumulant | `hfRDM1_eq`, `yanaiChan3Body_eq_zero_of_disjoint`, `yanaiChan3Body_diag_mulVec_ket_ref`, `spectatorContract_one`, `spectatorContract_two`, `spectatorContract_step`, `restrictedCumulant_mulVec_ket_ref`, `restrictedCumulant_mem_normalOrderedSpan` |
| Sec. 2.6, Eqs. (41)–(42) | Deterministic stagnation & Monte Carlo virtual-measurement sampling | `deterministic_stagnation`, `mcPseudoState_eq_sum`, `norm_mcPseudoState`, `mcPMF_apply`, `mcPMF_ref_eq_zero`, `mcPMF_prev_eq_zero`, `mcPMF_mono`, `mcPMF_pos_of_ne_zero` |
| Sec. 2.7, Eqs. (44)–(45) | Exact Pauli & fermionic angle-merging error identities and `O(|θ|)` / bilinear `O(|θ||φ|)` bounds | `pauli_merge_commutator_exact`, `pauli_merge_error_exact`, `fermion_merge_commutator_exact`, `pauli_merge_exact_of_commute`, `fermion_merge_exact_of_commute`, `pauli_merge_isBigO_first_order`, `pauli_merge_bilinear_bound` |
| Sec. 3.1.3, Eq. (46) & participation ratio / Top-`K` mass | Normalized Shannon entropy, participation ratio, Top-`K` mass & inequalities | `normShannonEntropy_eq_ln`, `normShannonEntropy_nonneg`, `normShannonEntropy_le_one`, `normShannonEntropy_pure`, `normShannonEntropy_uniform`, `one_le_participationRatio`, `participationRatio_le_card`, `log_participationRatio_le_entropy`, `topKMass_ge_div_card`, `one_le_topKMass_one_mul_participationRatio` |
| Joint non-vacuity witness | Minimal-basis `H₂` (`4` spin-orbitals, `2` electrons) | `h2_minimal_basis_joint_witness` |

## Formalization Notes

During formalization of `arXiv:2603.08025v1`, four precise mathematical refinements were
identified; each is accompanied by a compiling counterexample theorem and a sharp repaired theorem
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **2×2 Givens matrix sign convention and eigenvalue branch selection (Sec. 2.1, Eqs. (18)–(19) and (21))**:
   - The printed matrix `G = [[cos θ, sin θ], [-sin θ, cos θ]]` (`givensPaper`) conjugated as
     `Gᵀ M G` with `θ = ½ arctan(2c / (E₀ - E₁))` (`jacobiAngleArctan`) does not diagonalize `M`
     for nonzero coupling `c` (proved by `Papers.arxiv_2603_08025.givensPaper_arctan_not_diagonal_counterexample`
     at `E₀ = 0, E₁ = 2, c = 1`).
   - Using the active Givens matrix `givensRot θ = [[cos θ, -sin θ], [sin θ, cos θ]]` (which matches
     the two-level action of `exp(i θ μ)` with `i μ |Φ₀⟩ = |Φ_μ⟩` and `exp(θ Â)`), `jacobiAngleArctan`
     diagonalizes `M` and places the lower eigenvalue in entry `(0, 0)` whenever `E₀ < E₁`
     (`givensRot_diag_jacobiAngleArctan_of_lt`). When `E₀ > E₁`, `jacobiAngleArctan` selects the
     upper eigenvalue instead (`Papers.arxiv_2603_08025.givensRot_arctan_selects_upper_when_gt_counterexample`,
     `E₀ = 2, E₁ = 0, c = 1`). The branch-complete angle `jacobiAngleOpt` diagonalizes `M` and
     selects the lower eigenvalue across all regimes `E₀ < E₁`, `E₀ > E₁`, and `E₀ = E₁`
     (`givensRot_diag_jacobiAngleOpt`, `jacobiLowerEig_le_left`, `jacobiLowerEig_lt_left`).

2. **Single-step residual-norm monotonicity (Sec. 2.1, Eq. (16))**:
   - While the text states that each Givens rotation strictly reduces the reference residual norm
     `‖|r^(k+1)⟩‖ < ‖|r^(k)⟩‖`, a single Jacobi rotation mixing `|Φ₀⟩` with a strongly coupled excited
     state `|Φ₁⟩` can temporarily increase the residual norm `‖|r^(k)⟩‖` even while lowering the
     reference energy and the total off-diagonal Frobenius norm. This is demonstrated on a `3 × 3`
     real symmetric Hamiltonian in `Papers.arxiv_2603_08025.residualVec_norm_increase_counterexample`.
   - The exact single-step monotonic invariants are strict reference-energy descent
     (`jacobiLowerEig_lt_left`) and exact off-diagonal Frobenius decrease
     (`embeddedGivens_offDiagFrobSq`), which together imply global asymptotic convergence
     `‖|r^(k)⟩‖ → 0` under greedy Jacobi selection (`greedy_jacobi_residual_tendsto_zero`).

3. **Excitation rank of single and double commutators (Sec. 2.3, Eqs. (29)–(30))**:
   - The printed equalities `rank([Ê_i, Â]) = rank(Ê_i) + rank(Â) - 1` and
     `rank([[Ê_i, Â], Â]) = rank(Ê_i) + 2 rank(Â) - 2` hold as sharp upper bounds rather than
     equalities: multiple contractions or cancellation of leading-rank terms can yield strictly
     lower maximum excitation rank. On `n = 4` spin-orbitals with `Ê_i = Ê^{1,0}_{1,0}` (rank `2`)
     and pure rank-`2` generator `Â = Ê^{1,0}_{3,2} - Ê^{3,2}_{1,0}`, `[Ê_i, Â] ≠ 0` has pure rank
     `2 < 3`, and `[[Ê_i, Â], Â] ≠ 0` has maximum rank `3 < 4` due to exact cancellation of the
     rank-`4` terms (`Papers.arxiv_2603_08025.commutator_rank_strict_equality_counterexample`).
   - The sharp bounds proved in `commutator_mem_normalOrderedSpan` and
     `doubleCommutator_mem_normalOrderedSpan` place `[Ê_i, Â]` in the normal-ordered rank window
     `[max(r₁, r₂), r₁ + r₂ - 1]` and `[[Ê_i, Â], Â]` in `[max(r₁, r₂), r₁ + 2r₂ - 2]`. In
     particular, the lower bound `≥ max(r₁, r₂)` rigorously establishes that operators of rank
     `> N_e` never drop to rank `≤ N_e` under BCH evolution (`bch_preserves_high_rank`, justifying
     Sec. 2.5.1).

4. **Asymptotic error order of angle merging (Sec. 2.7, Eqs. (44)–(45))**:
   - Moving `e^{-i θ^(k) μ̂^(k)}` past a fixed non-commuting intervening unitary `V` produces error
     `(-i sin θ^(k)) [V, μ̂^(k)]` (`pauli_merge_error_exact`), which is `Θ(|θ^(k)|)` rather than
     `O((θ^(k))^2)` as `θ^(k) → 0`. On `1` qubit with `V = X`, `μ̂ = Z`, and `θ^(k') = 0`, the
     operator norm of the merging error is `≥ 2 |sin θ|` and is proved not to be `O(θ^2)` in
     `Papers.arxiv_2603_08025.angle_merge_not_second_order_counterexample`.
   - The sharp asymptotic bounds are: exact zero error when `[V, μ̂] = 0`
     (`pauli_merge_exact_of_commute`, `fermion_merge_exact_of_commute`), first-order `O(|θ^(k)|)`
     for arbitrary fixed `V` (`pauli_merge_isBigO_first_order`, matching the text's "first-order
     approximation" remark in Sec. 2.7), and bilinear `O(|θ^(k)| · |φ|)` when the intervening
     unitary `V(φ) = e^{-i φ Q}` also has a small angle `φ` (`pauli_merge_bilinear_bound`).
