# The QAOA on the Ring of Disagrees (`arXiv:2606.29562`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Kunal Marwaha, *"The QAOA on the ring of disagrees"* (`arXiv:2606.29562`), proving the Farhi–Goldstone–Gutmann (2014) conjecture for the depth-$p$ Quantum Approximate Optimization Algorithm (QAOA) for MaxCut on the cycle graph $C_n$.

## Source & Attribution

- **Title**: *The QAOA on the ring of disagrees*
- **Author(s)**: Kunal Marwaha
- **Copyright**: Copyright © 2026 Kunal Marwaha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29562 (`arXiv:2606.29562v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2606_29562` and are exported via `Papers/arxiv_2606_29562.lean`:

| Module | Summary |
| :--- | :--- |
| `LaurentDefs.lean` | Laurent degree, parity predicate `HasLaurentParity`, QSP pair class `laurentPairClass` ($\mathcal{S}_r$), unit-circle evaluation `evalLaurentC`, `halfAngleUnit` ($z = e^{i\theta/2}$), and amplitude Laurent polynomial `amplitudeLaurent` / `amplitudeVal`. |
| `Defs.lean` | Multi-qubit Pauli operators on `Cslib.Quantum.Qubits n`, cycle Hamiltonians `costHamiltonian` ($H_C$) and `mixerHamiltonian` ($H_M$), QAOA state/expectation/ratio (`qaoaState`, `qaoaCostExpectation`, `qaoaRatio`), depth monotonicity (`qaoaCostExpectation_mono_depth`), universal cut bounds (`qaoaCostExpectation_le_n`, `qaoaCostExpectation_le_sub_one_of_odd`), and single-qubit QAOA definitions. |
| `JordanWigner.lean` | Jordan–Wigner transformation (`jwA`, `jwADag`), canonical anticommutation relations, and exact action of $H_M$ and $\tilde{H}_C$ on the $P_X = +1$ subspace (`zzHamiltonian_eq_evenFermionZZ_on_subspace`, `zzHamiltonian_eq_oddFermionZZ_on_subspace`). |
| `OneQubitQSP.lean` | Quantum Signal Processing (QSP) decomposition of single-qubit QAOA (`oneQubitQaoaUnitary_eq_qspRotUnitary`), $2 \times 2$ Laurent matrix form (`qspPolyMat_eq_matrix_form`), range characterizations (`qspPolyVec_range_eq_laurentPairClass`, `qspUnitary_range_eq_laurentPairClass`), and the Expressibility Theorem (`expressibility_theorem`). |
| `OptimalPolynomial.lean` | Chebyshev polynomial bounds and Laurent identities (`chebyshevU_ge_of_one_le`, `abs_chebyshevU_le_of_abs_le_one`, `mul_add_inv_chebyshevU`, `chebyshevU_add_prev_laurentCosTwo`), auxiliary polynomial root structure (`auxPoly_simple_zero_and_nonreal_roots`), and Fejér–Riesz-style QSP pair construction (`exists_laurentPair_of_chebyshev_hyp`). |
| `Pseudospin.lean` | Abstract commuting pseudospin-to-$k$-qubit isometry (`qaoaCostExpectation_eq_oneQubit_sum_of_pseudospins`). |
| `FreeFermionAlgebra.lean` | Roots-of-unity orthogonality (`sum_exp_nat_mul_eq_zero`), Fourier-mode fermionic operators (`ftA`, `ftADag`), Hamiltonian Fourier transforms (`mixerHamiltonian_eq_ft`, `fermionHop_eq_ft`), and two-mode fermionic pseudospin algebra (`pairX`, `pairZ`). |
| `FreeFermion.lean` | Free-fermion reductions for even and odd cycles (`qaoa_even_cycle_eq_oneQubit_sum`, `qaoa_odd_cycle_eq_oneQubit_sum`) and Laurent-pair optimization corollaries (`qaoa_even_cycle_range_eq_laurent`, `qaoa_odd_cycle_range_eq_laurent`). |
| `NotWholeGraph.lean` | Unified Parseval simplification for $n \ge 2p + 2$ (`avg_norm_sq_amplitudeVal_eq_sum_sq`, `evenCycleLaurentObj_eq_one_sub_sum_sq`, `oddCycleLaurentObj_eq_one_sub_sum_sq`), §4 upper/lower bounds (`qaoa_not_wholegraph_upper`, `qaoa_not_whole_graph_lower`), and system-size independence (`qaoa_scale_invariance`). |
| `MainTheorems.lean` | Whole-graph optimality for even and odd cycles (`qaoa_wholegraph_chosenangles`, `qaoa_whole_graph`, `qaoa_odd_whole_graph`), headline Theorems 1 and 2 (`qaoa_ring_cannot_see`, `qaoa_ring_sees_whole_graph`), supremum corollaries, and concrete non-degenerate witnesses. |

## Formalization Map (All 21 Source Items)

Every definition, lemma, claim, fact, corollary, and theorem in `main.tex` is formalized 1:1:

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2606_29562.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`\label{thm:ring}`, L105) | `qaoa_ring_cannot_see`, `qaoa_ring_cannot_see_sSup` | `MainTheorems.lean` |
| Theorem 2 (`\label{thm:ring2}`, L112) | `qaoa_ring_sees_whole_graph`, `qaoa_ring_sees_whole_graph_sSup` | `MainTheorems.lean` |
| Claim (`\label{claim:fermion}`, L153) | `qaoa_even_cycle_eq_oneQubit_sum` | `FreeFermion.lean` |
| Definition (Laurent polynomials, L184) | `LaurentPolynomial ℝ`, `LaurentPolynomial.invert`, `laurentDegree`, `HasLaurentParity` | `LaurentDefs.lean` |
| Definition ($\mathcal{S}_r$, L195) | `laurentPairClass`, `mem_laurentPairClass_iff` | `LaurentDefs.lean` |
| Theorem 4 (`\label{thm:express}`, L210) | `expressibility_theorem` | `OneQubitQSP.lean` |
| Claim (1-qubit QAOA QSP product, L224) | `oneQubitQaoaUnitary_eq_qspRotUnitary` | `OneQubitQSP.lean` |
| Claim (`\label{thm:state-theorem}`, L296) | `qspPolyVec_range_eq_laurentPairClass` | `OneQubitQSP.lean` |
| Corollary (`\label{cor:state-theorem}`, L312) | `qspUnitary_range_eq_laurentPairClass` | `OneQubitQSP.lean` |
| Corollary (`\label{cor:qaoa_ring_equals_expression}`, L370) | `qaoa_even_cycle_range_eq_laurent`, `qaoa_even_cycle_sSup_eq_laurent` | `FreeFermion.lean` |
| Claim (`\label{claim:qaoa_not_wholegraph_upper}`, L432) | `qaoa_not_wholegraph_upper` | `NotWholeGraph.lean` |
| Claim (`\label{claim:qaoa_not_whole_graph_lower}`, L465) | `qaoa_not_whole_graph_lower` | `NotWholeGraph.lean` |
| Fact (`\label{fact:scale_invariance}`, L501) | `qaoa_scale_invariance` | `NotWholeGraph.lean` |
| Claim (`\label{claim:qaoa_whole_graph}`, L515) | `qaoa_whole_graph`, `qaoa_whole_graph_sSup` | `MainTheorems.lean` |
| Claim (`\label{claim:wholegraph_chosenangles}`, L564) | `qaoa_wholegraph_chosenangles` | `MainTheorems.lean` |
| Claim (`\label{claim:fermion_odd}`, L642) | `qaoa_odd_cycle_eq_oneQubit_sum` | `FreeFermion.lean` |
| Corollary (`\label{cor:best_value_small_odd_cycle}`, L660) | `qaoa_odd_cycle_range_eq_laurent`, `qaoa_odd_cycle_sSup_eq_laurent` | `FreeFermion.lean` |
| Claim (`\label{claim:qaoa_odd_whole_graph}`, L675) | `qaoa_odd_whole_graph`, `qaoa_odd_whole_graph_sSup` | `MainTheorems.lean` |
| Lemma (QSP matrix form, L943) | `qspPolyMat_eq_matrix_form` | `OneQubitQSP.lean` |
| Lemma (`\label{lem:roots_generic}`, L1001) | `auxPoly_simple_zero_and_nonreal_roots` | `OptimalPolynomial.lean` |
| Claim (`\label{claim:find_poly_pair_from_cheby}`, L1030) | `exists_laurentPair_of_chebyshev_hyp` | `OptimalPolynomial.lean` |

## Upstream Reuse

- **Cslib**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, `Cslib.Quantum.pauliZ` and their Hermiticity/involution/product lemmas.
- **Mathlib**: `LaurentPolynomial`, `LaurentPolynomial.invert`, `LaurentPolynomial.eval₂`, `Polynomial.Chebyshev.U`, `NormedSpace.exp`, `Matrix.unitaryGroup`, `Matrix.IsHermitian`, `EuclideanSpace`, `Complex.isAlgClosed`, and `Polynomial.Splits.eq_prod_roots`.
