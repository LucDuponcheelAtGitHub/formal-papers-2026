# Noise-Directed Adaptive Remapping for Integer Optimization: from qubits to (encoded) qudits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, noise-channel analysis, gauge-transformation
theory, and encoding comparison in `arXiv:2606.28234`. All declarations live under
`namespace Papers.arxiv_2606_28234` and are verified unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Noise-Directed Adaptive Remapping for Integer Optimization: from qubits to (encoded) qudits*
- **Author(s)**: Stuart Hadfield, Filip B. Maciejewski, Davide Venturelli
- **Copyright**: Copyright © 2026 Stuart Hadfield, Filip B. Maciejewski, Davide Venturelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28234 (`arXiv:2606.28234`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper extends Noise-Directed Adaptive Remapping (NDAR) from unconstrained binary optimization
on qubits to integer-domain optimization over $\mathbb{Z}_d^n$ (with Max-$k$-colorable subgraph as
the prototypical problem) and hard-constrained problems, analyzing both native $d$-level qudits
and four qubit encodings (Binary, Gray, One-Hot, Augmented `01`-Hot, and Domain-Wall). This
package formalizes every mathematical definition, equation, algorithm invariant, remark, and
Table 1 (`tab:summary`) comparison entry from `main.tex` on
canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers.

## Module Structure

| Module | Paper Coverage |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2606_28234/Defs.lean) | Cost/constraint/penalty Hamiltonians (Eqs. (1)–(2)), unitary gauge transforms, permutation matrices, NDAR Algorithm 1 types, Max-$k$-colorable subgraph objective, canonical Pauli basis & intrinsic $r$-locality |
| [BitflipAndNdar.lean](Papers/arxiv_2606_28234/BitflipAndNdar.lean) | Sections 2.1–2.2 & Algorithm 1 (`alg:NDAR_main`): spectral invariance, Eq. (3) bitflip sign law, transverse-field mixer invariance & factorization, simple transitivity, constrained NDAR |
| [AmplitudeDamping.lean](Papers/arxiv_2606_28234/AmplitudeDamping.lean) | Section 3.1 Eqs. (6)–(7): zero-temperature qudit generalized amplitude damping, CPTP, non-unitality, semigroup composition, single- & multi-qudit convergence to $\lvert 0\dots 0\rangle\langle 0\dots 0\rvert$, short-time $j\kappa t + O(t^2)$ loss rate |
| [ThermalLindblad.lean](Papers/arxiv_2606_28234/ThermalLindblad.lean) | Section 3.1 Eq. (8): finite-temperature ladder Lindbladian, trace preservation, thermal Gibbs stationary state, uniqueness under detailed balance, short-time Kraus expansion |
| [QuditOperators.lean](Papers/arxiv_2606_28234/QuditOperators.lean) | Sections 2.3 & 3.2: Weyl–Heisenberg $X_d, Z_d$ (Eq. (5)), QFT diagonalization, $CP_d$/$SUM_d$, gauge multiplicity $(d!)^n > d^n > 2^n$, compatible count $((d-1)!)^n$, Remark 1 shift subgroup vs. swap non-closure |
| [QuditNdar.lean](Papers/arxiv_2606_28234/QuditNdar.lean) | Section 3.3 Eqs. (12)–(14): native qudit Max-$k$-colorable subgraph cost Hamiltonian, mixer, Weyl–Heisenberg Pauli basis, exact 2-local cost / 1-local mixer, shift-gauge NDAR invariance |
| [BinaryEncoding.lean](Papers/arxiv_2606_28234/BinaryEncoding.lean) | Section 4.1 & Remark 2: binary & Gray encodings, Eq. (15) cost Hamiltonian & exact $2\ell$-locality, verbatim $k=4$ expansion, SWAP counterexample, $\mathrm{AGL}(\ell, \mathbb{F}_2)$ generation by $X$ and $\mathrm{CNOT}$, Eq. (16) bitflip gauge, Gray distance 1 |
| [OneHotEncoding.lean](Papers/arxiv_2606_28234/OneHotEncoding.lean) | Section 4.2.1: one-hot encoding ($k$ qubits/vertex), infeasible $\lvert 0\dots 0\rangle$, exact 2-local cost Hamiltonian, XY mixer exponential factorization, exact 2-locality, unitary valid-subspace preservation |
| [ZeroOneHotEncoding.lean](Papers/arxiv_2606_28234/ZeroOneHotEncoding.lean) | Section 4.2.2: augmented `01`-hot encoding ($k-1$ qubits/vertex), feasible $\lvert 0\dots 0\rangle$, zero-color projector ($2^{k-1}$ Pauli terms), exact $2(k-1)$-local cost Hamiltonian, $(k-1)$-local feasibility-preserving mixer |
| [DomainWallAndTable1.lean](Papers/arxiv_2606_28234/DomainWallAndTable1.lean) | Sections 4.2.3 & 4.3 / Table 1 (`tab:summary`): domain-wall encoding ($k-1$ qubits/vertex), 1-local indicators, exact 2-local cost & mixer, prefix-flip gauge properties & non-closure, unified Table 1 comparison theorem |

## Formalized Results

### Sections 2.1–2.2 & Algorithm 1 (NDAR Framework and Hard Constraints)
- **Spectral invariance & exponential conjugation**: `gaugeTransform_unitary_charpoly`,
  `gaugeTransform_unitary_eigenvector`, `gaugeTransform_exp_of_mem_unitaryGroup`.
- **Ising bitflip sign law (Eq. (3)) & Pauli-basis invariance**:
  `pauli_reconstruction`, `pauliCoeff_gaugeTransform_pauliXPow`,
  `gaugeTransform_pauliXPow_ising`, `isLocalQubitOp_gaugeTransform_pauliXPow_iff`,
  `hasExactQubitLocality_gaugeTransform_pauliXPow_iff`,
  `pauliSupportCount_gaugeTransform_pauliXPow`.
- **Transverse-field mixer & bitflip group**: `hasExactQubitLocality_qubitTransverseMixer`,
  `gaugeTransform_pauliXPow_qubitTransverseMixer`,
  `gaugeTransform_pauliXPow_exp_qubitTransverseMixer`,
  `exp_qubitTransverseMixer_eq_noncommProd`, `bitflip_unique_gauge`.
- **Algorithm 1 (`alg:NDAR_main`) & hard constraints (Eq. (2))**:
  `ndarStep_attractor_expectation`, `ndarStep_attractor_feasible`, `ndarStep_greedy_monotone`,
  `ndarRun_charpoly_eq`, `ndarRun_feasible_card_eq`, `ndarRun_max_feasible_cost_eq`,
  `gaugeTransform_penaltyHamiltonian`, and concrete witness `ndar_constrained_witness`.

### Section 3.1 (Qudit Generalized Amplitude Damping and Finite-Temperature Lindbladian)
- **Zero-temperature generalized amplitude damping (Eqs. (6)–(7))**: `ampDampKraus`,
  `ampDampChannel`, `ampDampKraus_two_eq`, `isDensityMatrix_ampDampChannel`,
  `ampDampChannel_nonunital`, `ampDampChannel_pureState_zero`, `ampDampChannel_comp`,
  `tendsto_ampDampChannel_iterate`, `multiAmpDampChannel`,
  `isDensityMatrix_multiAmpDampChannel`, `tendsto_multiAmpDampChannel_iterate`,
  `shortTime_singleLoss_isBigO`.
- **Finite-temperature ladder Lindbladian (Eq. (8))**: `lindbladian`, `trace_lindbladian`,
  `gibbsDensity`, `gibbsDensity_eq_exp_div_trace`, `isDensityMatrix_gibbsDensity`,
  `gibbsDensity_diag_strictAnti`, `lindbladian_gibbsDensity_eq_zero`,
  `lindbladian_eq_zero_iff_eq_gibbsDensity`, `shortTimeKrausChannel_eq`, and qutrit witness
  `amplitudeDamping_qutrit_witness`.

### Sections 2.3, 3.2 & 3.3 (Native Qudit Operators, Gauge Multiplicity, and Qudit NDAR)
- **Weyl–Heisenberg algebra & QFT (Eq. (5))**: `quditX`, `quditZ`, `quditZ_mul_quditX`,
  `quditX_not_isHermitian`, `quditX_add_conjTranspose_isHermitian`, `quditQFT`,
  `quditQFT_conj_quditX`, `exp_quditMixerSingle_eq_conj_QFT`, `quditCP_eq_conj_SUM`.
- **Gauge multiplicity & Remark 1**: `card_localPermGauges`, `qudit_gauge_strict_ineq`
  ($(d!)^n > d^n > 2^n$), `card_compatibleQuditGauges` ($((d-1)!)^n$),
  `compatibleQuditGauges_qubit_vs_qudit`, `quditShift_simply_transitive`,
  `quditSwapGauges_not_closed`.
- **Qudit Max-$k$-colorable subgraph (Eqs. (12)–(14))**: `quditMaxKColorHam`,
  `quditMaxKColorHam_eq_costHamiltonian`,
  `gaugeTransform_quditShiftGauge_quditMaxKColorHam`,
  `ketExpectation_gaugeTransform_quditShiftGauge_quditMaxKColorHam`,
  `quditMixer`, `gaugeTransform_quditShiftGauge_quditMixer`,
  `hasExactQuditLocality_quditMaxKColorHam`, `hasExactQuditLocality_quditMixer`,
  and $K_3$ qutrit witness `qudit_k3_coloring_witness`.

### Sections 4.1–4.3, Remark 2 & Table 1 (Qubit Encodings and Unified Comparison)
- **Binary & Gray encodings (Section 4.1, Eqs. (15)–(16), Remark 2)**:
  `binaryEncode`, `binaryMaxKColorHam`, `binaryMaxKColorHam_eq_costHamiltonian`,
  `binaryEdgeEqProj_eq_pauliZ_sum`, `pauliSupportCount_binaryEdgeEqProj`,
  `binaryMaxKColorHam_k4_formula`, `hasExactQubitLocality_binaryMaxKColorHam`,
  `hasExactQubitLocality_binaryMixer`, `swapBitsPerm_eq_three_cnots`,
  `gaugeTransform_swap01_Z1Z2`, `gaugeTransform_swap01_Z1Z2_ne_smul`,
  `affinePermZMod2_mem_xAndCnotSubgroup`, `ketExpectation_gaugeTransform_binaryBitflipGauge`,
  `grayEncode`, `grayEncode_adjacent_hammingDist`, `gray_ndar_compatibility`, and witness
  `binary_k4_k3_witness`.
- **One-hot encoding (Section 4.2.1)**: `oneHotEncode`, `card_isOneHotCodeword`,
  `card_isOneHotCodeword_lt_pow`, `not_isOneHotCodeword_zero`, `not_isOneHotValid_zero`,
  `oneHotMaxKColorHam`, `ketExpectation_oneHotMaxKColorHam_valid`,
  `hasExactQubitLocality_oneHotMaxKColorHam`, `commute_XX_YY`, `exp_xyPairOp_eq_mul`,
  `xyPairOp_preserves_weight`, `exp_oneHotTopologyMixer_preserves_valid`,
  `hasExactQubitLocality_oneHotCompleteMixer`.
- **Augmented `01`-hot encoding (Section 4.2.2)**: `zeroOneHotEncode`,
  `isZeroOneHotCodeword_zero`, `card_isZeroOneHotCodeword`,
  `card_isZeroOneHotCodeword_lt_pow`, `zeroOneHotZeroProj_eq_noncommProd`,
  `zeroOneHotZeroProj_eq_diagonal`, `pauliSupportCount_zeroOneHotZeroProj`,
  `hasExactQubitLocality_zeroOneHotZeroProj`, `ketExpectation_zeroOneHotMaxKColorHam_valid`,
  `hasExactQubitLocality_zeroOneHotMaxKColorHam`, `exp_zeroOneHotMixer_preserves_valid`,
  `hasExactQubitLocality_zeroOneHotMixer`.
- **Domain-wall encoding (Section 4.2.3)**: `domainWallEncode`, `isDomainWallCodeword_zero`,
  `card_isDomainWallCodeword`, `card_isDomainWallCodeword_lt_pow`,
  `domainWallIndicator_apply_valid`, `isLocalQubitOp_domainWallIndicator`,
  `ketExpectation_domainWallMaxKColorHam_valid`, `hasExactQubitLocality_domainWallMaxKColorHam`,
  `exp_domainWallMixer_preserves_valid`, `hasExactQubitLocality_domainWallMixer`,
  `domainWallPrefixGauge_mulVec_zero`, `ketExpectation_gaugeTransform_domainWallPrefixGauge`,
  `domainWallPrefixGauge_preserves_support_and_locality`,
  `domainWallIndicator_gaugeTransform_not_smul`, `domainWallPrefixGauge_not_closed`.
- **Table 1 (`tab:summary`) unified comparison (Section 4.3)**:
  `table1_encoding_comparison` and $K_3$ ($d=4$) witness `unary_and_table1_witness`.

## Upstream Reuse

This package builds directly on canonical upstream carriers and results:
- **`Cslib`**: `Cslib.Quantum.ket`, `Cslib.Quantum.pureState`, `Cslib.Quantum.IsDensityMatrix`,
  `Cslib.Quantum.applyKraus`, `Cslib.Quantum.IsTracePreserving`, `Cslib.BitString.signVal`,
  `Cslib.BitString.equivFin`.
- **`CslibFrontier`**: `CslibFrontier.Foundations.Quantum.PauliTwirl` (`pauliXPow`, `pauliZPow`,
  `pauliString`, multiplication/commutation/Hermiticity/unitarity API) and
  `CslibFrontier.Foundations.Data.BitString.Weight` (`weight`, `card_filter_weight_eq`,
  `card_filter_weight_le`, `weight_comp_equiv`).
- **`Mathlib`**: `SimpleGraph`, `Sym2`, `ZMod`, `Matrix.PosSemidef`, `Matrix.unitaryGroup`,
  `Matrix.charpoly`, `Matrix.exp_add_of_commute`, `Matrix.exp_sum_of_commute`,
  `Matrix.diagonal_transvection_induction_of_det_ne_zero`, `Complex.exp`, `Asymptotics.IsBigO`.

## Formalization Notes

All mathematical claims, equations, remarks, and Table 1 entries in
`main.tex` (`arXiv:2606.28234`) verified faithfully with no
mathematical discrepancies. Two minor parameterization notes:
- For the augmented `01`-hot and domain-wall encodings ($k$ colors on $m = k - 1$ qubits per
  vertex), valid codewords form a strict subset of the $2^{k-1}$ basis states ($k < 2^{k-1}$)
  precisely for $k \ge 3$ ($m \ge 2$); at $k = 2$ ($m = 1$), $2^1 = 2$ states are all valid and
  the domain-wall mixer reduces to the 1-local single-qubit $X$ mixer. Exact codeword counts
  (`= k`) are proved for all $m \ge 0$, and strict-subset / 2-local mixer bounds are stated under
  their sharp threshold $m \ge 2$ ($k \ge 3$).
- Table 1's unified comparison theorem `table1_encoding_comparison` is stated for all powers of
  two $d = 2^\ell$ with $\ell \ge 2$ ($d \ge 4$), where all five encodings exist simultaneously
  with nontrivial invalid subspaces on the three unary encodings.

## Building & Verification

```bash
lake build
lake exe module-system Papers.arxiv_2606_28234
lake exe axioms --module Papers.arxiv_2606_28234
lake exe runLinter --no-build
```
