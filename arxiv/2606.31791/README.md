# Context-Verified, Error-Budget-Aware Decomposition Selection for Toffoli Networks (`arXiv:2606.31791v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical framework and soundness theorems from Karol
Bartkiewicz and Patrycja Tulewicz, *Context-Verified, Error-Budget-Aware Decomposition Selection
for Toffoli Networks* (`arXiv:2606.31791v1`, June 2026).

All definitions and theorems live in `namespace Papers.arxiv_2606_31791` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the quantum
circuit, gate, computational-basis measurement, overlap, and statistical-distance APIs from
`Cslib` and `CslibFrontier`.

## Source & Attribution

- **Title**: *Context-Verified, Error-Budget-Aware Decomposition Selection for Toffoli Networks*
- **Author(s)**: Karol Bartkiewicz, Patrycja Tulewicz
- **Copyright**: Copyright © 2026 Karol Bartkiewicz, Patrycja Tulewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31791v1 (`arXiv:2606.31791v1`, June 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal definitions, lemmas, corollaries, theorems, and mathematical
claims in the compiled source `main.tex` (`arXiv:2606.31791v1`),
including the observational semantics (`def:obs`), decomposition admissibility (`def:adm`, with
subspace-level clarification noted below), gate soundness (`lem:gate`, exact and
bounded-approximate), budget composition (`cor:approx`), reachable over-approximation soundness
(`lem:over`), compositional soundness of the pass (`thm:sound`), Algorithm 1 (`alg:pass`)
end-to-end soundness and budget comparison, forward set-propagation reachability (Section 4.1),
hardware error-budget and separable greedy optimality results (Sections 3.3 and 4.2), running
compute/uncompute and rejection witnesses (Section 4.5, Figure 1), and exact-on-reachable
control-drop together with the `{0, √2}` deviation quantization (Section 5.2).

Empirical benchmark suites, hardware calibration simulations (Qiskit Aer), and decision-diagram
timing plots in Section 5 (`Q1`–`Q3`) are experimental evaluations outside the scope of formal
proofs.

## Modules & Correspondence

| Source item (`main.tex`) | Lean module | Main Lean declaration(s) |
| :--- | :--- | :--- |
| Definition 1 (`def:obs`, L534–540) | `Defs.lean` | `ObsEquiv`, `outputProb`, `outputProj`, `obsEquiv_of_global_phase` |
| Definition 2 (`def:adm`, L554–579) | `Defs.lean` | `Admissible`, `ApproxAdmissible`, `AdmissibleLiteral` |
| Lemma 1 (`lem:gate`, L588–627) | `Soundness.lean` | `gate_soundness`, `gate_soundness_of_overapprox`, `gate_soundness_approx`, `gate_soundness_approx_dist`, `exists_diagonalUnitary_of_pointwise_phase`, `admissible_of_pointwise_phase` |
| Corollary 1 (`cor:approx`, L629–649) | `Soundness.lean` | `bounded_approx_composition`, `bounded_approx_composition_dist` |
| Lemma 2 (`lem:over`, L658–681) | `Soundness.lean` | `reachable_overapprox_soundness`, `reachable_overapprox_soundness_approx` |
| Theorem 1 (`thm:sound`, L683–718) | `Soundness.lean` | `allExact`, `compositional_soundness`, `compositional_soundness_reflTransGen` |
| Section 4.1 (`\Reach(g)`, L433–453) | `ContextAndPass.lean` | `imgGate`, `forwardReach`, `exactReachableBasis_subset_forwardReach`, `imgGate_basisPerm_eq` |
| Section 3.3 (error model, L319–348) | `ContextAndPass.lean` | `additiveInfidelity`, `exactInfidelity`, `additiveInfidelity_sub_exactInfidelity_le`, `uniform_infidelity_order_preserving`, `heterogeneous_infidelity_not_order_preserving`, `heterogeneous_infidelity_order_preserving_of_gap` |
| Section 4.2 (greedy selection, L455–483) | `ContextAndPass.lean` | `circuitBudget`, `separable_greedy_optimal`, `exists_separable_greedy_optimum` |
| Algorithm 1 (`alg:pass`, L365–395) | `ContextAndPass.lean` | `annihilateAdjacentPairs_matrix_eq`, `verifiedPass`, `verifiedPass_sound`, `verifiedPassBudget_le_exact`, `structuralReduce_and_verifiedPass_sound` |
| Section 4.5 (Figure 1, L731–791) | `ContextAndPass.lean` | `compute_uncompute_exact_cancel`, `fig1a_compute_uncompute_witness`, `fig1b_literal_hadamard_admissible`, `phase_sensitive_hadamard_not_admissible` |
| Section 5.2 (control-drop & `√2`, L1096–1157) | `ContextAndPass.lean` | `control_drop_identity_admissible`, `control_drop_cnot_fst_admissible`, `control_drop_identity_deviation_quantized`, `control_drop_cnot_fst_deviation_quantized`, `control_drop_identity_approx_threshold`, `approx_composition_witness` |

## Formalization Notes

1. **Subspace vs. basis-state quantification in Definition 2 (`def:adm`, `main.tex:554–575`,
   `arXiv:2606.31791v1`)**:
   In `main.tex:557` and `567–573`, Definition 2 describes `\Reach(g)` as the set of computational
   basis states reaching `g`'s input and states condition (P)(ii) as identical output distributions
   for `M W D U_CCX |ψ⟩` and `M W U_CCX |ψ⟩` for every `|ψ⟩ ∈ \Reach(g)`. When read literally as
   quantifying only over individual computational basis states `|x⟩` (`AdmissibleLiteral`), (P)(ii)
   holds automatically for every diagonal unitary `D`, basis-permuting gate `g`, and suffix `W`
   (`Papers.arxiv_2606_31791.diagonal_phase_unobservable_on_basis`), because `U_CCX |x⟩` is a
   single basis state so `D` acts on it as a global phase. Consequently, Lemma 1 (`lem:gate`) fails
   under the literal basis-state reading whenever the prefix `V` prepares a superposition (which
   Section 4.1 at `main.tex:442` and the proof of Lemma 1 at `main.tex:601` explicitly permit).

   - **Compiled counterexample**: `Papers.arxiv_2606_31791.gate_soundness_literal_counterexample`
     exhibits a 3-qubit circuit `[H_a, CCX(q_0, q_1, a), H_a]` with data qubits `(q_0, q_1)` free,
     ancilla `a = 2` pinned to `|0⟩`, measured qubit `M = {2}`, and relative-phase decomposition
     `Ũ_d = diag(1, …, 1, -1) U_CCX`, proving that `AdmissibleLiteral` holds on the exact
     reachable basis set while observational equivalence fails (`Pr_C[0 | 110] = 1 ≠ 0 =
     Pr_{C'}[0 | 110]`).
   - **Clarified statement and full proof**: Quantifying (P)(ii) over all unit states `ψ` in the
     *reachable subspace* `span {|x⟩ : x ∈ S}` (`Papers.arxiv_2606_31791.Admissible`) — matching
     the paper's Section 4.1 definition `\Reach(g) = span {|x⟩ : x ∈ S}` (`main.tex:424, 445`) and
     its application to superposed states `|φ⟩ = V |x⟩` in the proof of Lemma 1 (`main.tex:615–618`)
     — restores Lemma 1 (`gate_soundness`), Corollary 1 (`bounded_approx_composition`), Lemma 2
     (`reachable_overapprox_soundness`), and Theorem 1 (`compositional_soundness`) in full, while
     rejecting the unsafe Hadamard-suffix example (`phase_sensitive_hadamard_not_admissible`).
     `admissible_of_pointwise_phase` verifies that for any basis-permuting gate, pointwise
     up-to-phase agreement on basis states `x ∈ S` together with downstream unobservability on
     `reachableSubspace S` implies `Admissible`.
   - **Classical-prefix characterization**: `gate_soundness_literal_of_classical_prefix` confirms
     that when every reachable prefix output `V |x⟩` is itself a computational basis state,
     `AdmissibleLiteral` is sufficient for observational equivalence.

2. **Local reachable-subspace agreement in Case (P) (`main.tex:564` vs. `main.tex:1096–1102`)**:
   Definition 2 (P) writes `Ũ_d = D U_CCX` globally at `main.tex:564`, whereas the proof of
   Lemma 1 (`main.tex:606–613`) constructs `D` from the reachable basis states `S` and Section 5.2
   (`main.tex:1096–1102`) treats exact-on-reachable control-drops (`I` or `CX`) as instances of
   Case (P) with `ε = 0`. Defining (P)(i) via agreement `d.eval (ket x) = D (g.eval (ket x))` on
   `x ∈ S` strictly generalizes global `d.matrix = D * g.matrix` and unifies both relative-phase
   decompositions and exact-on-reachable control-drops under a single `Admissible` predicate.

3. **Error-model monotonicity (`main.tex:340–342`)**:
   Section 3.3 states in general that the additive surrogate `∑ ε_e` is monotone in the exact
   multiplicative infidelity `1 - ∏ (1 - ε_e)` and therefore order-preserving for selection. For
   heterogeneous gate error rates, however, order-preservation fails even for arbitrarily small
   errors: `Papers.arxiv_2606_31791.heterogeneous_infidelity_not_order_preserving` constructs, for
   every `δ > 0`, two error lists in `(0, δ) ∩ (0, 1)` (`[2r - r²/2]` vs. `[r, r]`) whose
   additive and exact infidelities have strictly opposite order. Exact order-preservation holds under
   uniform calibrated two-qubit error rates `ε_e = p ∈ (0, 1)`
   (`uniform_infidelity_order_preserving`), which matches the uniform `p_{2q}` hardware model used
   throughout the paper's evaluation; for general heterogeneous `ε_e ∈ [0, 1]`, we prove the
   non-asymptotic quadratic bound `0 ≤ ∑ ε_e - (1 - ∏ (1 - ε_e)) ≤ (∑ ε_e)² / 2`
   (`additiveInfidelity_sub_exactInfidelity_le`) and show that ranking is preserved whenever the
   additive gap exceeds `(∑ ε_e)² / 2` (`heterogeneous_infidelity_order_preserving_of_gap`).

4. **Upstream superposition in Figure 1(b) (`main.tex:770–782`)**:
   The diagram in Figure 1(b) (`main.tex:770–774`) depicts `CCX(q_0, q_1, a)` with ancilla `a`
   initialized to `|0⟩` and no upstream gates (`V = []`), followed by `H` on `a` and measurement of
   `a`. Because `a = |0⟩` before `CCX`, for every state `ψ` in the reachable subspace `span {|q_0,
   q_1, 0⟩}`, `CCX |ψ⟩` has at most one nonzero basis component per `(q_0, q_1)` pair, so a
   downstream single-qubit Hadamard `H_a` acts only within separate `(q_0, q_1)` fibers and cannot
   rotate a diagonal phase `D` into a population difference. Accordingly,
   `Papers.arxiv_2606_31791.fig1b_literal_hadamard_admissible` proves that for the literal `V = []`
   circuit, every diagonal unitary `D` remains both `Admissible` and observationally equivalent on
   `R = {x | x 2 = false}`. When an upstream Hadamard prefix `V = [H_a]` prepares `a` in
   superposition before `CCX`, `H_a` rotates the relative phase into a population difference, and
   `Papers.arxiv_2606_31791.phase_sensitive_hadamard_not_admissible` proves that both
   `Admissible` and `ObsEquiv` fail so the verification gate rejects the substitution.
