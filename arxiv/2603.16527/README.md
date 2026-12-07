# Logarithmic-Depth Quantum State Preparation of Polynomials (`arXiv:2603.16527`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, propositions, corollaries, and theorems in
*"Logarithmic-depth quantum state preparation of polynomials"* by Baptiste Claudon, Alexis Lucas,
Jean-Philip Piquemal, César Feniou, and Julien Zylberman (`arXiv:2603.16527`). Every result is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom or megatheorem axioms, using concrete `LayeredCircuit`
constructions built over `Cslib.Quantum` gates, states, and measurement probabilities.

## Source & Attribution

- **Title**: *Logarithmic-depth quantum state preparation of polynomials*
- **Author(s)**: Baptiste Claudon, Alexis Lucas, Jean-Philip Piquemal, César Feniou, Julien Zylberman
- **Copyright**: Copyright © 2026 Baptiste Claudon, Alexis Lucas, Jean-Philip Piquemal, César Feniou, Julien Zylberman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16527 (`arXiv:2603.16527`, v1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2603_16527` and are re-exported by
[`Papers/arxiv_2603_16527.lean`](Papers/arxiv_2603_16527/).

| Module | Role |
| :--- | :--- |
| `CircuitDepth.lean` | Concrete layered quantum circuit model (`GateLayer`, `LayeredCircuit`) over `Cslib.Quantum.Gate`, `PlacedGate`, and `Circuit` with primitive 1-, 2-, and 3-qubit gates, depth/size accounting, adjoints, wire remapping, and parallel composition |
| `LinearOperator.lean` | Dyadic grid `B_n`, position operator `X_n`, normalized linear operator `L_n`, Pauli-`Z` decomposition (`prop_pauli_decomposition`), parallel `R_Y` circuit `A_n` (`prop_circuitAn`), one-hot projection (`prop_projection`), and overlap bound `p_n ≥ 1/3 > 1/6` (`prop_overlapProb_ge_one_sixth`) |
| `ClassicalCircuit.lean` | Reversible classical circuit layer (`X`, `CNOT`, `Toffoli`) embedding into `LayeredCircuit` and linear-size borrowed-ancilla MCX (`mcxDirty`) |
| `MCXPipeline.lean` | Logarithmic-depth, linear-size pipelined multi-controlled `X` tree using conditionally clean ancillae (`exists_mcxPipeline`) |
| `MCX.lean` | Logarithmic-depth, linear-size 2-ancilla MCX (`exists_mcxLogDepth`), 0-controlled MCX (`exists_whiteMCXLogDepth_on`), and 0-controlled multi-qubit phase gate (`exists_mcPhaseLogDepth`) |
| `ClampedWeight.lean` | Logarithmic-depth, linear-size clamped Hamming-weight oracle `G_n` (`prop_circuitGn`) |
| `ExactOne.lean` | Logarithmic-depth, linear-size 2-ancilla EXACT-one oracle `E_n` (`prop_circuitEn`, `thm_exactOne`) and state-preparation circuit `Ψ_n` (`cor_circuitPsi`) |
| `SelectSPUE.lean` | General PUE/SPUE definitions (`IsPUE`, `IsSPUE`, `IsIsoSPUE`), fanout tree (`exists_fanoutTree`), log-depth selection operator `S_n` (`prop_selectOp`), and affine SPUE of `1 - 2 p_n L_n` (`prop_spue_1m2pLn`) |
| `LinearSPUE.lean` | Affine SPUE on `|0⟩` (`cor_spue_zero`), controlled-negated selection (`prop_ctrlNegSelectOp`), and formal linear SPUE of `p_n L_n` (`thm_formal_linear_spue`) |
| `AmpAmplification.lean` | Exact single-step phased amplitude amplification (`exists_circuitPsiExact`), `cor_amp_psi`, `cor_amp_spue_aff`, `cor_amp_spue_linear`, exact position block-encoding (`thm_informal_position_be`), doubly-controlled selection (`prop_doublyCtrlNegSelectOp`), and controlled reflection (`exists_ctrlReflectZero`) |
| `FejerRiesz.lean` | Unit-circle Fejér–Riesz spectral factorization (`fejer_riesz_unit_circle`) proved from `Complex.isAlgClosed` |
| `GQSP.lean` | Generalized Quantum Signal Processing (`thm_gqsp`, `unitCircle_bound_iff_unitary_bound`) and concrete clean-subspace `LayeredCircuit` realization (`exists_gqspCircuit_on_subspace`) |
| `GQET.lean` | Chebyshev expansion, signal processing polynomial (`signalProcessingPoly`), scaling factor `β` (`scalingFactor`), qubitized walk operator (`walkOp`), Theorem 5 (`thm_gqet_partialIsometry`, `thm_gqet`), and Appendix A counterexample witnesses |
| `ControlledWalk.lean` | Clean-subspace controlled walk circuit and concrete log-depth, linear-size, `(2n + 10)`-ancilla GQET circuit (`exists_gqet_circuit_linear_spue`) |
| `MainTheorem.lean` | Parallel Hadamard layer (`prop_hadamardCircuit`), Banach MVT perturbation bound (`opNorm_aeval_perturbed_linearOp_sub_le`), Proposition 9 (`prop_appendixC_poly_linearOp`, `cor_poly_positionOp_pue`), `Cslib.Quantum.measureProb` identity (`measureProb_ancZeroEvent`), Riemann-sum `L²` convergence (`tendsto_successProb_polyState`), Theorem 7 (`thm_maintheorem`), Appendix C counterexamples, and non-degenerate witness (`witness_thm_maintheorem_nondegenerate`) |

## Correspondence with `arXiv:2603.16527`

Every compiled definition, proposition, corollary, and theorem in `main.tex` of `arXiv:2603.16527`
is formalized in `namespace Papers.arxiv_2603_16527`:

| Source (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (Informal position block-encoding, L135–141) | `thm_informal_position_be`, `thm_formal_linear_spue` | `AmpAmplification`, `LinearSPUE` |
| Theorem 2 (Informal polynomial state preparation, L148–154) | `thm_maintheorem`, `norm_polyTargetState_sub_le` | `MainTheorem` |
| Theorem 3 (EXACT-one, L159–168) | `thm_exactOne` | `ExactOne` |
| Definition 1 ((Symmetric) PUE, L382–384) | `IsPUE`, `IsSPUE`, `IsIsoSPUE` | `SelectSPUE` |
| Theorem 4 (GQSP, L389–394) | `thm_gqsp`, `unitCircle_bound_iff_unitary_bound` | `GQSP` |
| Definition 2 (Signal processing polynomial, L398–401) | `signalProcessingPoly` | `GQET` |
| Definition 3 (Scaling factor `β`, L405–412) | `scalingFactor`, `one_le_scalingFactor` | `GQET` |
| Theorem 5 (GQET, L416–424) | `thm_gqet_partialIsometry`, `thm_gqet` | `GQET` |
| Definition 4 (Linear diagonal operator `L_n`, L434–439) | `positionOp`, `linearOp` | `LinearOperator` |
| Proposition 1 (Pauli decomposition, L443–448) | `prop_pauli_decomposition` | `LinearOperator` |
| Definition 5 (`\|α_n⟩`, L483–487) | `alphaState` | `LinearOperator` |
| Proposition 2 (`A_n`, L489–490) | `circuitAn`, `prop_circuitAn` | `LinearOperator` |
| Definition 6 (`\|β_n⟩`, L505–509) | `betaState` | `LinearOperator` |
| Proposition 3 (One-hot projection, L513–515) | `prop_projection` | `LinearOperator` |
| Definition 7 (`p_n`, L529–534) | `overlapProb`, `alphaState_decomp` | `LinearOperator` |
| Proposition 4 (`p_n ≥ 1/6`, L538–543) | `prop_overlapProb_ge_one_sixth`, `overlapProb_ge_one_third` | `LinearOperator` |
| Definition 8 (`\|ψ_n⟩`, L575–579) | `psiState` | `LinearOperator` |
| Proposition 5 (`G_n`, L583–592) | `clampedWeight`, `prop_circuitGn` | `ClampedWeight` |
| Proposition 6 (`E_n`, L736–744) | `exactOne`, `prop_circuitEn` | `ExactOne` |
| Corollary 1 (`Ψ_n`, L837–839) | `cor_circuitPsi` | `ExactOne` |
| Definition 9 (Selection operator `S_n`, L851–856) | `selectPhase`, `selectOp` | `SelectSPUE` |
| Proposition 7 (`S_n` log depth, L860–861) | `prop_selectOp` | `SelectSPUE` |
| Proposition 8 (SPUE of `1 - 2 p_n L_n`, L878–884) | `prop_spue_1m2pLn` | `SelectSPUE` |
| Corollary 2 (SPUE on `\|0⟩`, L901–903) | `cor_spue_zero` | `LinearSPUE` |
| Theorem 6 (Formal version of Theorem 1, L915–926) | `thm_formal_linear_spue` | `LinearSPUE` |
| Corollary 3 (`Ψ_n^δ`, L946–951) | `exists_circuitPsiExact`, `cor_amp_psi` | `AmpAmplification` |
| Corollary 4 (Amplified affine SPUE, L953–955) | `cor_amp_spue_aff` | `AmpAmplification` |
| Corollary 5 (SPUE of `(1 - ε) L_n`, L957–962) | `cor_amp_spue_linear` | `AmpAmplification` |
| Proposition 9 (Appendix C polynomial PUE, L970–979) | `prop_appendixC_poly_linearOp`, `cor_poly_positionOp_pue` | `MainTheorem` |
| Theorem 7 (Main state-preparation theorem, L997–1004) | `thm_maintheorem`, `tendsto_successProb_polyState` | `MainTheorem` |

## Upstream Reuse

This formalization builds directly on:

- **`CslibFrontier` / `Cslib.Quantum`**: `Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Gate.hadamard`,
  `Gate.not`, `Gate.pauliZ`, `Gate.phase`, `Gate.cnot`, `Gate.toffoli`, `ket`, and
  `Cslib.Quantum.measureProb` (for the postselected measurement probability in `thm_maintheorem`).
- **`TauCeti`**: `TauCeti.intervalIntegral.tendsto_riemannSum_zero_one` (for the Riemann-sum `L²`
  convergence of the success probability in `tendsto_successProb_polyState`).
- **`Mathlib`**: `Polynomial.Chebyshev`, `Complex.isAlgClosed` (used to prove unit-circle
  Fejér–Riesz factorization), `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`,
  `Polynomial.hasDerivAt`, `ContinuousLinearMap.IsPartialIsometry`, and `intervalIntegral`.

## Formalization Notes

The following minor statement-level clarifications in `arXiv:2603.16527` (`main.tex`) were
identified and addressed during formalization; each point is backed by an explicit compiling
witness proved under standard Lean axioms.

1. **Hypotheses of Theorem 5 (`main.tex` lines 382–384, 416–424).**
   - *Isometry vs. partial isometry:* Definition 1 defines a SPUE `(U, Π)` with `Π` an arbitrary
     partial isometry, and Theorem 5 concludes that GQET yields a PUE of `υ(A)`. For a
     general partial isometry, the Chebyshev recurrence yields `(Π† Π) υ(A)`
     (`Papers.arxiv_2603_16527.thm_gqet_partialIsometry`), which equals `υ(A)` when `Π` is an
     isometry (`Π† Π = I`, as in every state-projected encoding `|φ⟩ ⊗ I`; formalized in
     `Papers.arxiv_2603_16527.thm_gqet`). For `Π = 0` and `υ = 1`, `(Π† Π) υ(0) = 0 ≠ 1 = υ(0)`
     (`Papers.arxiv_2603_16527.gqet_counterexample_non_isometry`).
   - *Hermitian vs. transpose-symmetric unitary:* The paper refers to a "symmetric" unitary in
     Definition 1 (meaning Hermitian unitary, `U† = U`, as used throughout Appendices A–B). If
     read as complex transpose-symmetric (`Uᵀ = U`), `U = i I` on `ℂ` with `Π = I` fails the
     degree-`2` Chebyshev walk recurrence (`Papers.arxiv_2603_16527.gqet_counterexample_transpose_symmetric`).
   - *Unit-circle bound vs. `β ≤ 1`:* Line 420 writes `β ≤ 1` in place of the signal-processing
     unit-circle bound `max_{|z|=1} |Υ(z)| ≤ 1`. Because `β` is a ratio, any constant polynomial
     `υ(x) = 2` has `β = 1` while `|Υ(1)| = 2 > 1`
     (`Papers.arxiv_2603_16527.gqet_counterexample_scaling_factor_le_one`). When
     `max_{x ∈ [-1,1]} |υ(x)| ≤ 1` and `υ ≠ 0`, rescaling by `β⁻¹` satisfies the sharp hypothesis
     `max_{|z|=1} |Υ(z) / β| ≤ 1` (`Papers.arxiv_2603_16527.unitCircle_bound_div_scalingFactor`).

2. **Proposition 9 (Appendix C, `main.tex` lines 970–979, 986–989).**
   - *`p(L_n)` vs. `p(X_n)`:* Line 976 writes `p(L_n) = ∑_{x ∈ B_n} p(x) |x⟩⟨x|`, omitting the
     rescaling factor `(1 - 2^{-n})⁻¹` between `L_n` and `X_n = ∑_{x ∈ B_n} x |x⟩⟨x|`. For `n = 1`
     and `p(x) = x`, `L_1 |1⟩ = |1⟩ ≠ (1/2) |1⟩ = X_1 |1⟩`
     (`Papers.arxiv_2603_16527.linearOp_poly_ne_positionOp_poly`). Because exact single-step
     phased amplitude amplification (`exists_circuitPsiExact`) achieves any `ε ∈ [0, 1 - p_n]`—in
     particular both `ε = 0` and `ε = 2^{-n}` (`two_pow_inv_le_one_sub_overlapProb`)—we prove
     exact log-depth PUEs for both `β⁻¹ p(L_n)` (`Papers.arxiv_2603_16527.prop_appendixC_poly_linearOp`)
     and `β⁻¹ p(X_n) = β⁻¹ ∑_{x ∈ B_n} p(x) |x⟩⟨x|` (`Papers.arxiv_2603_16527.cor_poly_positionOp_pue`).
     (The display on line 972 also prints the single-SPUE operator rather than the degree-`d` GQET
     circuit constructed in the proof; our theorem constructs the concrete degree-`d` GQET
     `LayeredCircuit` directly.)
   - *Complex Rolle's theorem:* Lines 986–989 invoke Rolle's theorem for a complex polynomial `p`.
     We prove the same perturbation inequality `‖p((1 - ε) L_n) - p(L_n)‖ ≤ ε ‖p'‖_∞` for all
     complex polynomials via the Banach-space mean value theorem
     (`Papers.arxiv_2603_16527.norm_eval_sub_le_mul_unitIntervalSup_deriv`,
     `Papers.arxiv_2603_16527.opNorm_aeval_perturbed_linearOp_sub_le`).

3. **Theorem 7 (`main.tex` lines 997–1018).**
   - *Modulus in the limiting integral:* Line 1002 writes `∫₀¹ p(x)² dx` without absolute value
     bars (the proof on line 1016 writes the correct `∫₀¹ |p(x)|² dx`). For `p(x) = i`,
     `∫₀¹ p(x)² dx = -1 ≠ 1 = ∫₀¹ |p(x)|² dx`
     (`Papers.arxiv_2603_16527.success_prob_limit_complex_sq_counterexample`).
   - *Domain of the polynomial bound:* Line 997 writes `max_{x ∈ [0,1]} |p(x)| ≤ 1`, whereas
     Appendix C's standing hypothesis (line 968) and the scaling factor `β` (Definition 3,
     line 409) require `max_{x ∈ [-1,1]} |p(x)| ≤ 1`. For `p(x) = 2 x - 1`, `|p(x)| ≤ 1` on
     `[0, 1]` while `|p(-1)| = 3 > 1`
     (`Papers.arxiv_2603_16527.unit_interval_bound_not_implies_neg_one_one`). We state
     `Papers.arxiv_2603_16527.thm_maintheorem` under the Appendix C standing hypothesis
     `max_{x ∈ [-1,1]} |p(x)| ≤ 1` together with `p ≠ 0` and `‖p‖_{2,N} ≠ 0`, and verify joint
     non-vacuity on the non-degenerate complex degree-`2` polynomial `p(x) = (1/4)(x + i x²)` in
     `Papers.arxiv_2603_16527.witness_thm_maintheorem_nondegenerate`.

4. **Ancilla count for `G_n` at small `n` (Proposition 5, `main.tex` lines 583–592).**
   The ancilla count `2(n - 2) + r` in Proposition 5 for `G_n` applies for `n ≥ 2` (since
   `2(n - 2)` would be negative for `n ≤ 1`). Accordingly,
   `Papers.arxiv_2603_16527.prop_circuitGn` explicitly restricts the domain with `(hn : 2 ≤ n)`
   so that the ancilla count `2 * (n - 2) + n % 2` is non-negative and well-defined.
