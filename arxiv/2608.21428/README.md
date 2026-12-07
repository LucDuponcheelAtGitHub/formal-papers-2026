# On the Reachability Problem in Quantum Petri Nets (`arXiv:2608.21428`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithm correctness proofs,
worked examples, and complexity analysis in Syed Asad Shah and A. Yavuz Oruc, *On the Reachability
Problem in Quantum Petri Nets* (`arXiv:2608.21428`; compiled manuscript title: *On Reachability
Problem in Bounded Quantum Petri Nets*).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2608_21428`. Two statement discrepancies found in the compiled
source (Footnote 4's literal formula for $U_t$ vs. Appendix A's reversible Q# implementation, and
Section V's bound $N \le \binom{n+m-1}{m-1}$ on the Phase-I computational search space) are
documented below in `## Formalization Notes` together with compiling counterexamples and sharp
repaired statements. The empirical 100-shot Q# simulation histograms (Figures 3–4) are not
re-simulated stochastically; instead, exact analytical measurement probabilities and all Table 4
branch multiplicities are proved directly. For Theorem 1, single-shot optimal Grover iteration gives
acceptance probability $\ge \max(a, 1 - a) \ge 1/2$ (`algorithm1_reachable_prob_ge`) with exact zero
false positives (`algorithm1_unreachable_prob_zero`), so $s$ independent shots boost reachable
acceptance to $\ge 1 - 2^{-s}$ (`algorithm1_boosted_correctness`). For Section IV Figure 4(a), both
`(1, 1, 1, 0, 0)` (`main.tex:857`) and `(2, 1, 1, 0, 0)` (prose at `main.tex:844`) are proved
unreachable (`exampleNet_unreachable_targets`).

## Source & Attribution

- **Title**: *On the Reachability Problem in Quantum Petri Nets*
- **Author(s)**: Syed Asad Shah, A. Yavuz Oruc
- **Copyright**: Copyright © 2026 Syed Asad Shah, A. Yavuz Oruc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21428 (`arXiv:2608.21428v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2608_21428/Defs.lean` — Definition 1 (`Arc`, `QPNNet`, `TokenMarking`,
  `QubitAssignment`, `QuantumPetriNet`), Definition 2 (`IsEnabled`, `fire`, `FiresStep`,
  `FiresSeq`, `Reachable`, `ReachableWithin`), token conservation (`sum_eq_of_firesSeq`), and
  Definition 3 (`maxMarkings`, `card_conservativeMarking`,
  `reachable_iff_reachableWithin_maxMarkings_sub_one`).
- `Papers/arxiv_2608_21428/TransitionOperator.lean` — Register bit-widths (`placeWidth`,
  `transWidth`, `totalQubits`), marking and transition encodings, Lemma 1 (`transitionOp`,
  `transitionMatrix_mem_unitaryGroup`, `transitionOp_ket_false`), and the non-unitarity
  counterexample for Footnote 4's literal formula (`literalSingleTransMatrix_not_mem_unitaryGroup`).
- `Papers/arxiv_2608_21428/PhaseI.lean` — Walsh–Hadamard transform built directly from
  `Cslib.Quantum.Gate.hadamardMatrix`, Phase I unitary circuit $A$ (`phaseIOp`, `phaseIState`),
  exact closed-form superposition (`phaseIState_eq_sum_ket`), exact Phase-I support cardinality
  (`card_phaseI_support`), and the Phase-I reachability equivalence
  (`reachableWithin_iff_zero_lt_solutionCount`).
- `Papers/arxiv_2608_21428/Algorithm.lean` — Phase II oracle $O_{\mu_d}$ (`phaseOracleOp`),
  zero-reflection $S_0$ (`reflectZeroOp`), Grover iterate $G = A S_0 A^\dagger O_{\mu_d}$
  (`groverStepOp`), general Brassard–Høyer–Mosca–Tapp amplitude amplification identity
  (`measureProb_groverIter`), exact Algorithm 1 measurement probability
  (`markingMeasureProb_groverState`), and Theorem 1 (`algorithm1_unreachable_prob_zero`,
  `algorithm1_reachable_prob_ge`, `algorithm1_boosted_correctness`,
  `algorithm1_decides_conservative_reachability`).
- `Papers/arxiv_2608_21428/ExampleAndComplexity.lean` — Section II introductory example
  (`fig1TokenMarking`, `fig1QubitAssignment`), Section IV worked QPN (`exampleNet`,
  `exampleQuantumPetriNet`), full Table 4 multiplicity verification (`exampleNet_table4_counts`),
  Figures 3–4 reachability/unreachability verification (`exampleNet_reachable_targets`,
  `exampleNet_unreachable_targets`), joint intended-domain non-vacuity witness
  (`exampleNet_algorithm1_witness`), Section V space and time complexity bounds
  (`totalQubits_le_log_bound`, `algorithm1_totalGateCost_bound`), and concrete/general refutations
  of Section V's search-space bound (`exampleNet_phaseI_support_gt_maxMarkings`,
  `phaseI_support_gt_maxMarkings_at_depth_bound`).
- `Papers/arxiv_2608_21428.lean` — Root module exporting all five submodules.

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2608_21428` |
| :--- | :--- |
| Definition 1 (`main.tex:72-82`): Quantum Petri Net 6-tuple $(D, P, T, E, \mu_t, v_t)$ | `Arc`, `QPNNet`, `TokenMarking`, `QubitAssignment`, `QuantumPetriNet`, `sum_cardMarking_of_isPartition` |
| Definition 2 (`main.tex:126-137`): Reachability $\mu_0 \xrightarrow{\sigma} \mu_d$ | `QPNNet.FiresStep`, `QPNNet.FiresSeq`, `QPNNet.Reachable`, `QPNNet.ReachableWithin` |
| Definition 3 (`main.tex:141-142`): $L = \binom{n+m-1}{m-1}$ marking & iteration upper bound | `maxMarkings`, `card_conservativeMarking`, `QPNNet.reachable_iff_reachableWithin_maxMarkings_sub_one`, `QPNNet.reachable_iff_reachableWithin_maxMarkings` |
| Algorithm 1, Phase I (`main.tex:151-204`): Superposition over reachable markings | `AlgoBasis`, `card_algoBasis`, `encodeInitOp`, `hadamardStepOp`, `transitionStepOp`, `phaseIOp`, `phaseIState_eq_sum_ket`, `card_phaseI_support`, `reachableWithin_iff_zero_lt_solutionCount` |
| Algorithm 1, Phase II (`main.tex:206-249`): Grover amplitude amplification | `phaseOracleOp`, `reflectZeroOp`, `groverStepOp`, `groverState`, `markingMeasureProb`, `measureProb_groverIter`, `markingMeasureProb_groverState` |
| Lemma 1 (`main.tex:269-293`; Appendix A `main.tex:1079-1129`): Unitarity of $U_T$ | `transitionOp`, `transitionMatrix_mem_unitaryGroup`, `transitionOp_ket_false` (and Footnote 4 counterexample `literalSingleTransMatrix_not_mem_unitaryGroup`) |
| Theorem 1 (`main.tex:295-317`): Correctness of Algorithm 1 | `algorithm1_unreachable_prob_zero`, `algorithm1_reachable_prob_ge`, `algorithm1_boosted_correctness`, `algorithm1_decides_conservative_reachability` |
| Section II Example (`main.tex:87-120`) | `fig1TokenMarking`, `fig1TokenMarking_isPartition`, `fig1QubitAssignment` |
| Section IV Example, Tables 1–4, Figures 3–4 (`main.tex:320-900`) | `exampleNet`, `exampleNet_isConservative`, `exampleNet_table4_counts`, `exampleNet_reachable_targets`, `exampleNet_unreachable_targets`, `exampleNet_algorithm1_witness` |
| Section V Space & Time Complexity (`main.tex:903-960`) | `totalQubits_le_log_bound`, `algorithm1_totalGateCost_bound`, `exampleNet_phaseI_support_gt_maxMarkings`, `phaseI_support_gt_maxMarkings_at_depth_bound` |

## Upstream Reuse

The formalization directly reuses upstream declarations from `Mathlib` and `CslibFrontier`:

- `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate.hadamardMatrix`,
  `Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup`, `Cslib.Quantum.Gate.star_hadamardMatrix`,
  `Cslib.Quantum.Gate.hadamard` (`CslibFrontier.Computability.Circuit.Quantum.Basic`).
- `Cslib.Quantum.ket`, `Cslib.Quantum.norm_ket`, `Cslib.Quantum.measureProb`,
  `Cslib.Quantum.measureProb_nonneg`, `Cslib.Quantum.measureProb_univ`,
  `Cslib.Quantum.measureProb_smul` (`CslibFrontier.Foundations.Quantum.Measurement`).
- `Cslib.Quantum.searchAngle`, `Cslib.Quantum.sin_searchAngle`,
  `Cslib.Quantum.searchAngle_zero` (`CslibFrontier.Computability.QueryComplexity.Quantum.Grover`).
- `Sym`, `Sym.card_sym_eq_choose` (`Mathlib.Data.Sym.Card`), `Nat.clog` / `Nat.le_pow_clog` /
  `Nat.pow_pred_clog_lt_self` (`Mathlib.Data.Nat.Log`), `Matrix.unitaryGroup`
  (`Mathlib.LinearAlgebra.UnitaryGroup`), and `LinearIsometryEquiv.toMatrix_mem_unitaryGroup` /
  `EuclideanSpace.basisFun` (`Mathlib.Analysis.InnerProductSpace.PiL2`).

## Formalization Notes

1. **Unitarity of the transition operator $U_T$ (Footnote 4 vs. Appendix A, `main.tex:192-196, 269-293, 1079-1129`, `arXiv:2608.21428`).**
   Footnote 4 (`main.tex:192-196`) writes the single-transition action as
   $U_t \lvert\mu\rangle\lvert b\rangle = \lvert\mu + e_t(\mu, v_t)\Delta_t\rangle
   \lvert b \oplus e_t(\mu, v_t)\rangle$, updating the marking register controlled on the
   pre-update enabling indicator $e_t(\mu, v_t)$. Whenever a transition $t$ is enabled at $\mu$
   and disabled after firing at $\mu' = \mu + \Delta_t$, this literal map sends the two distinct
   computational basis states $\lvert\mu\rangle\lvert 0\rangle$ and
   $\lvert\mu'\rangle\lvert 1\rangle$ to the same image $\lvert\mu'\rangle\lvert 1\rangle$, so it
   is non-injective and not unitary. We prove this generally in
   `Papers.arxiv_2608_21428.literalSingleTransMatrix_not_mem_unitaryGroup` and instantiate it on
   the paper's Section IV QPN ($T_1$ at $(2,1,0,0,0)$) in
   `Papers.arxiv_2608_21428.exampleNet_literalTransition_not_unitary`.

   By contrast, the authors' Q# implementation in Appendix A (Listing 1, `operation UT`,
   `main.tex:1079-1129`) implements $U_T$ in two reversible stages: Stage 1 toggles the firing
   qubit $b' = b \oplus e_\alpha(\mu)$, and Stage 2 shifts the marking register by $\Delta_\alpha$
   modulo $2^{w_M}$ controlled on the *updated* firing qubit $b'$. This two-stage operator
   `Papers.arxiv_2608_21428.transitionOp` is strictly unitary for every QPN
   (`Papers.arxiv_2608_21428.transitionMatrix_mem_unitaryGroup`), and on the Phase-I subspace
   $b = 0$ it agrees identically with Footnote 4's intended firing semantics without modular
   wraparound (`Papers.arxiv_2608_21428.transitionOp_ket_false`). We also note that the proof
   display in `main.tex:279` writes $\lvert 0\rangle_h$ instead of $\lvert 1\rangle_h$ when $T_i$
   fires, whereas Step 2 (`main.tex:168`), Tables 2–4, and Listing 1 all set $h_i = \lvert 1\rangle$.

2. **Phase-I computational search-space size $N$ vs. $L = \binom{n+m-1}{m-1}$ (Section V, `main.tex:926-959`, `arXiv:2608.21428`).**
   Section V (`main.tex:926`) claims that the size $N$ of the computational search space generated
   during Phase I satisfies $N \le \binom{n + m - 1}{m - 1}$, and uses that bound to compare the
   Phase-II gate count against classical $O(L k m)$ BFS/DFS (`main.tex:959`). Because the $p$
   ancillary transition registers $\alpha_1, \dots, \alpha_p$ remain entangled with the marking
   register and are never uncomputed, distinct transition-selection sequences $\vec\alpha \neq
   \vec\alpha'$ always map to orthogonal computational basis states in $\lvert\Psi_p\rangle$.
   Consequently, the exact support cardinality of $\lvert\Psi_p\rangle$ is
   $N_{\mathrm{Phase\,I}} = K^p = (2^{\lceil\log_2(k+1)\rceil})^p$
   (`Papers.arxiv_2608_21428.card_phaseI_support`). We prove both:
   - On the paper's own Section IV QPN ($m = 5, n = 3, k = 3, p = 3$), $N_{\mathrm{Phase\,I}} = 4^3
     = 64 > 35 = \binom{7}{4}$
     (`Papers.arxiv_2608_21428.exampleNet_phaseI_support_gt_maxMarkings`).
   - For every conservative QPN at the Definition 3 depth bound $p = L = \binom{n+m-1}{m-1}$,
     $N_{\mathrm{Phase\,I}} = K^L \ge 2^L > L$
     (`Papers.arxiv_2608_21428.phaseI_support_gt_maxMarkings_at_depth_bound`).

   Theorem 1 (correctness of Algorithm 1) still holds unconditionally using the true support size
   $N_{\mathrm{Phase\,I}} = K^p$, and the resulting sharp worst-case time complexity is
   $O(\sqrt{K^p / M_{\mathrm{sol}}}\, p k m \log n)$
   (`Papers.arxiv_2608_21428.algorithm1_totalGateCost_bound`), giving a quadratic speedup over
   unstructured enumeration of the $K^p$ length-$p$ firing histories rather than over $L$ when
   $K^p > L$.
