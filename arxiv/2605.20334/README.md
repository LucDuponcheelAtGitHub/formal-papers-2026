# Halving the cost of QROM (`arXiv:2605.20334`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"Halving the cost of QROM"* by Danial Motlagh and Matthew
Pocrnic (`arXiv:2605.20334`). All definitions, circuits, Toffoli/ancilla counts, and quantum
correctness theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on top of `Cslib.Quantum` (`CslibFrontier.Computability.Circuit.Quantum.Basic`).

## Source & Attribution

- **Title**: *Halving the cost of QROM*
- **Author(s)**: Danial Motlagh, Matthew Pocrnic
- **Copyright**: Copyright © 2026 Danial Motlagh, Matthew Pocrnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20334 (`arXiv:2605.20334v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Every circuit is constructed explicitly as an adaptive Clifford + Toffoli + mid-circuit
measurement circuit (`AdaptiveCircuit`) over `Cslib.Quantum.Qubits n` (`EuclideanSpace ℂ (Fin n → Bool)`),
with Clifford gates (`X`, `Z`, `H`, `CNOT`, `CZ`) costing `0` Toffolis, Toffoli gates
(`Cslib.Quantum.Gate.toffoli`) costing `1` Toffoli, and Gidney's measurement-based logical-AND
uncomputation (`uncomputeAnd`) proved to execute deterministically across all measurement
trajectories using `0` Toffolis.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_20334/CircuitModel.lean` | Adaptive Clifford + Toffoli + mid-circuit measurement circuits on `Cslib.Quantum.Qubits`, trace preservation (`sum_norm_sq_circuitBranches`), superposition lifting (`RealizesOn.eval_superposition`), and Gidney temp-AND compute/uncompute (`computeAnd`, `uncomputeAnd`). |
| `Papers/arxiv_2605_20334/UnaryIteration.lean` | Big-endian binary addressing (`natOfMSB`, quotient-remainder split `natOfMSB_append`), controlled unary iteration (`L - 1` Toffolis, `⌈log₂ L⌉` clean ancillas), uncontrolled unary iteration (`L - 2` Toffolis, `⌈log₂ L⌉ - 1` clean ancillas), and positive-index unary iteration over `{1, ..., 2^k - 1}`. |
| `Papers/arxiv_2605_20334/QromLayout.lean` | Flat qubit register layout (`QromLayout`), multi-target gadgets (`cnotList`, `toffoliList`, `tempAndFanout`), sequential bit-packet QROM circuit (`bitPacketQromCircuit`), address/ancilla logarithm identities, and exact Equation (A1) (`eq:non_2_cost`) Toffoli counts. |
| `Papers/arxiv_2605_20334/BitPacketQrom.lean` | Periodic dirty-qubit masking before `\textsc{Restore}` (`realizesOn_loadPhases`), `\textsc{Restore}` correctness, **Theorem 1** (`thm_mu_bit_qrom`, `thm_mu_bit_qrom_superposition`, `thm_mu_bit_qrom_controlled`), and Appendix B's 5-bit example (`appendixB_five_bit_periodic_mask`). |
| `Papers/arxiv_2605_20334/SelectCopyPhase.lean` | Section II.B full-range `\textsc{Copy}` (`realizesOn_fullRangeCopyStep`, `toffoliCount_fullRangeCopyStep`), unoptimized SelectCopy (`unoptimized_selectCopy_toffoliCount`), optimized SelectCopy QROM (`selectCopy_qrom`, `selectCopy_qrom_controlled`), and measurement-based uncomputation (`phase_lookup_uncomputation`). |
| `Papers/arxiv_2605_20334/SequentialQrom.lean` | Section II.C fresh-register sequential QROM (`sequential_qrom_fresh`, Eq. (5)) and cached sequential QROM (`cached_sequential_qrom`, `toffoliCount_cachedSequentialQromCircuit`, Eq. (4)). |
| `Papers/arxiv_2605_20334/HalvingQrom.lean` | Section II.D parametric bit-packet QROM (`parametric_bit_packet_qrom`, Eq. (6)), `α = 1` and `α = b` specializations (`bitBatchFormula_one`, `halving_qrom_alpha_eq_b`, Eq. (7)), finite-`N` dominance and asymptotic `(1 + 1/b) / 2` halving ratio (`halving_cost_lt_selectSwap`, `halving_ratio_tendsto`, Eq. (8)), Appendix A rescaling (`rescaled_dirty_ancilla_bound`, `rescaled_formula_eq_bitBatchFormula`, Eq. (A7)), and concrete non-vacuity witnesses. |
| `Papers/arxiv_2605_20334.lean` | Root umbrella re-exporting all modules of the formalization. |

## Formalized Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2605_20334.*`) | Summary |
| :--- | :--- | :--- |
| Section II.A, Eqs. (1)–(2) (`eq:data_load`, `eq:data_load_2`, `L181-187`) | `natOfMSB_append`, `thm_mu_bit_qrom_superposition` | Quotient-remainder address decomposition `x = q · λ + r` and coherent superposition lookup `∑_x ψ_x \|x⟩\|0⟩ → ∑_x ψ_x \|x⟩\|f(x)⟩`. |
| Section II.B, Eq. (3) (`sec:select_copy`, `L233-237`) | `realizesOn_fullRangeCopyStep`, `toffoliCount_fullRangeCopyStep`, `unoptimized_selectCopy_toffoliCount` | Full-range `\textsc{Copy}` (`|q⟩|r⟩|y⟩ ⊗ |φ_j⟩ ↦ |q⟩|r⟩|y ⊕ φ_r⟩ ⊗ |φ_j⟩`, `λ - 2 + b λ` Toffolis) and unoptimized SelectCopy QROM (`b λ` dirty ancillas, `2⌈N/λ⌉ + 2bλ + 2λ - 6` Toffolis). |
| Section II.B (`sec:select_copy`, `L239`, Fig. 2b) | `selectCopy_qrom`, `selectCopy_qrom_controlled` | Optimized SelectCopy QROM with `b(λ - 1)` dirty ancillas and `2⌈N/λ⌉ + 2b(λ - 1) + 2λ - 6` Toffolis. |
| Section II.B (`L241`) | `phase_lookup_uncomputation` | Measurement-based uncomputation (`(-1)^{g(x)}` phase lookup) with `λ' - 1` dirty qubits and `2⌈N/λ'⌉ + 2λ' - 6` Toffolis using `Z`/`CZ`. |
| Section II.C, Eq. (4) (`L250-252`) | `cached_sequential_qrom`, `toffoliCount_cachedSequentialQromCircuit` | `m` sequential `b`-bit QROMs using a `b`-bit cache register and at most `(m + 1)⌈N/λ⌉ + (m + 2)(b(λ - 1) + λ - 3)` Toffolis. |
| Section II.C, Eq. (5) (`eq:sequential`, `L254-256`) | `sequential_qrom_fresh` | `m` sequential `b`-bit QROMs into `m` fresh clean registers using `(m + 1)(⌈N/λ⌉ + b(λ - 1) + λ - 3)` Toffolis. |
| Section II.D, Eqs. (6)–(7) (`eq:bit_batch_load`, `L260-266`) | `parametric_bit_packet_qrom`, `bitBatchFormula_one`, `halving_qrom_alpha_eq_b` | Parametric `α`-packet QROM using `bλ - b/α` dirty ancillas and `(1 + 1/α)(N/λ) + (b + b/α)(αλ - 1) + (α + 1)(αλ - 3)` Toffolis, plus `α = 1` and `α = b` specializations. |
| Section II.D, Eq. (8) (`L267-270`) | `halving_cost_lt_selectSwap`, `halving_ratio_tendsto` | Finite-`N` dominance over SelectSwap and asymptotic Toffoli ratio `(1 + 1/b) / 2` as `N → ∞`. |
| Appendix A, Theorem 1 (`thm:mu_bit_qrom`, Eq. (A1) `eq:non_2_cost`, `L288-294`) | `thm_mu_bit_qrom`, `thm_mu_bit_qrom_superposition`, `thm_mu_bit_qrom_controlled`, `cleanAncillaCount_eq_real` | General non-power-of-two `(N, b, μ)` bit-packet QROM using `(⌈b/μ⌉ + 1)(⌈N/λ⌉ + λ - 3) + (λ - 1)(μ(⌊b/μ⌋ + 1) + b mod μ)` Toffolis, `μ(λ - 1)` dirty ancillas, `max{⌈log₂(N/λ)⌉, log₂ λ}` clean ancillas, and `b` clean output qubits. |
| Appendix A, Eq. (A7) (`L308-312`) | `rescaled_dirty_ancilla_bound`, `rescaled_formula_eq_bitBatchFormula` | Dirty-qubit bound `(λ⌊b/μ⌋ - 1)μ ≤ λb - μ` and reduction of rescaled Equation (A1) to Equation (6) for power-of-two parameters. |
| Appendix B, Eq. (B1) (`sec:restore`, `L314-326`) | `realizesOn_loadPhases`, `appendixB_five_bit_periodic_mask` | Periodic dirty-qubit masking invariant prior to `\textsc{Restore}`, the `b = 5, μ = 2` example, and temp-AND `\textsc{Restore}` cleanup. |

## Scope & Formalization Notes

- Empirical cost-comparison plots (Figure 1, `fig:qrom_comparison`) are numerical illustrations and
  are not formalized; the analytical cost dominance and asymptotic ratio are formalized in
  `halving_cost_lt_selectSwap` and `halving_ratio_tendsto`.
- Theorem 1 (`thm:mu_bit_qrom`) is formalized in both the uncontrolled mode (Equation (1),
  achieving `≤` Equation (A1) — strictly `⌈b/μ⌉ + 1` fewer Toffolis because uncontrolled unary
  iteration over `|q⟩` costs `⌈N/λ⌉ - 2`) and the controlled-`\textsc{Sel}` mode described in
  Appendix A (`main.tex:308`, achieving exact equality `=` Equation (A1) for `1 ≤ μ ≤ b`).
- Concrete non-degenerate witnesses (`nonvacuity_thm_mu_bit_qrom` for `N = 16, b = 5, μ = 2, λ = 4`
  and `nonvacuity_phase_lookup` for `N = 8, λ' = 4`) confirm joint satisfiability of all
  hypotheses on nontrivial tables and nonzero dirty-ancilla states.
