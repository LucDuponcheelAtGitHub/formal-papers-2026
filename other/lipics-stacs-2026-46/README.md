# Smaller Circuits for Bit Addition (`lipics-stacs-2026-46`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.STACS.2026.46`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Smaller Circuits for Bit Addition*, proving upper and lower bounds for general bit-addition functions $\mathrm{BA}_n^s : \{0,1\}^n \to \{0,1\}^m$ over the full binary basis $B_2$ under standard Lean axioms.

## Source & Attribution

- **Title**: *Smaller Circuits for Bit Addition*
- **Author(s)**: Mikhail Goncharov, Alexander S. Kulikov, and Georgie Levtsov
- **Copyright**: Copyright © Mikhail Goncharov, Alexander S. Kulikov, and Georgie Levtsov (retained under CC BY 4.0).
- **Source**: `lipics-stacs-2026-46`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2026.46; LIPIcs STACS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the published LIPIcs STACS 2026 article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Formalized Results

All public definitions and theorems live in `namespace Papers.lipics_stacs_2026_46` and are re-exported by [`Papers/lipics_stacs_2026_46.lean`](Papers/lipics_stacs_2026_46/):

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [`BitAddition.lean`](Papers/lipics_stacs_2026_46/BitAddition.lean) | §§1, 2.1–2.2, 4 | `fullBoolInterpretation`, `fullCircuitSize`, `weightedSum`, `activePositions`, `mem_activePositions_iff_sum_ge`, `outCount`, `outSig`, `bitAdd`, `outSig_unique`, `outCount_le`, `sumBits`, `addBits`, `multBits`, `incBits`, `addBitSig`, `incBits_eq_xor_prefix`, `incBits_insertNth_true` |
| [`Blocks.lean`](Papers/lipics_stacs_2026_46/Blocks.lean) | §§2.3, 3 | `haSum`, `haCarry`, `synthesis_halfAdder` (2 gates), `pairedCarry`, `synthesis_pairedCarry` (1 gate), `faSum`, `faCarry`, `synthesis_fullAdder` (5 gates), `pfaSum`, `pfaCarry`, `synthesis_pairedFullAdder` (4 gates), `dfaSum`, `dfaCarryFst`, `dfaCarrySnd`, `synthesis_dfa` (10 gates), `mdfaSum`, `mdfaCarryFst`, `mdfaCarryXor`, `synthesis_mdfa` (8 gates), `mdfa'Sum`, `mdfa'CarryFst`, `mdfa'CarryXor`, `synthesis_mdfa'` (6 gates), `SimpWire`, `compileSubst`, `shifting_eq` |
| [`Layers.lean`](Papers/lipics_stacs_2026_46/Layers.lean) | §1 | `evalLayerList`, `activeSet`, `dadda_upper_bound` (`size(BA_n^s) ≤ 5n - 3m`) |
| [`UpperBound.lean`](Papers/lipics_stacs_2026_46/UpperBound.lean) | §3 (Theorem 1) | `bitAdd_size_mul_two_le` (`2 * size(BA_n^s) ≤ 9n - 4m`), `bitAdd_size_le` (`size(BA_n^s) ≤ 4.5n - 2m`) |
| [`Corollaries.lean`](Papers/lipics_stacs_2026_46/Corollaries.lean) | §§1, 2.3, 4, 5, 6 | `sumBits_size_le`, `sumBits_five_size_le` (`size(SUM_5) ≤ 11`), `addBits_size_le` (`size(ADD_n) ≤ 5n - 3`), `multBits_size_le` (`size(MULT_n) ≤ 5.5n² - 4n` for `n = 0` or `2 ≤ n`), `addBitSig_size_le`, `starSig`, `starSig_outCount`, `starSig_bound_eq` |
| [`LowerBound.lean`](Papers/lipics_stacs_2026_46/LowerBound.lean) | §4 (Theorem 2) | `SimpOutCircuit`, `incBits_size_ge` (`size(INC_n) ≥ 2n - 2`), `addBitSig_size_ge` (`size(BA_{n+1}^{0,0,1,...,n-1}) ≥ 2n - 2`), `alpha_impossibility` (`α > 3`), `beta_impossibility` (`β > 2.5`) |

## Formalization Notes

1. **Notation `SUM_n = BA_n^{0,...,0}` (Section 2.1 of the published LIPIcs STACS 2026 article)**: The article writes `SUM_n = ADD_n^{0,...,0}`, meaning the uniform-weight bit-addition function `BA_n^{0,...,0}`. Our formalization proves exact circuit-size equality `fullCircuitSize_sumBits_eq` between `sumBits n` and `bitAdd (fun _ : Fin n => 0)`.
2. **Indexing of `BA_{n+1}^{0,0,1,...,n-1}` (Section 4 vs Figure 10 of the published LIPIcs STACS 2026 article)**: The weight vector `(0, 0, 1, ..., n - 1)` has `n + 1` coordinates (whereas Figure 10 writes `(0, 0, 1, ..., n - 2)` and states `2n - 2 = 14` for `n = 8`). Defining `addBitSig n : Fin (n + 1) → ℕ := Fin.cons 0 (fun i => i.val)` gives `m = n + 1` outputs (`outCount_addBitSig`), yielding both `addBitSig_size_le` (`≤ 2n`) and `addBitSig_size_ge` (`≥ 2n - 2`), matching Figure 10 cleanly with zero ambiguity.
3. **Impossibility bound label (Section 6 of the published LIPIcs STACS 2026 article)**: The text writes "Theorem 1 shows that α ≤ 2.5" while discussing the bound `4.5n - βm - O(1)` (Theorem 2). The impossibility results `alpha_impossibility` (`α > 3` for `5n - αm + K`) and `beta_impossibility` (`β > 2.5` for `4.5n - βm + K`) are both proved via `addBitSig_size_ge`.
4. **Small-`n` guard `n = 0 ∨ 2 ≤ n` for `multBits_size_le` (`n = 1`)**: Under `Cslib.Circuits.Circuit (fullSignature 2 Bool) n m`, `multBits 1 : BitString 2 → BitString 2` has output bit `1` identically `false` because the 1-bit product `x₀ · x₁ ≤ 1`, requiring at least one gate inside a normalized non-input circuit (`size ≥ 2` for constant output `1` unless constant wires are free at outputs), whereas `5.5(1)² - 4(1) = 1.5`. The bound `multBits_size_le` therefore explicitly states the guard `n = 0 ∨ 2 ≤ n` (all nontrivial multi-bit widths `n ≥ 2` and the empty width `n = 0`).
