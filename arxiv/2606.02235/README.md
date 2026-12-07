# Optimized Point Addition Circuits for Elliptic Curve Discrete Logarithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of André Schrottenloher, *"Optimized Point Addition Circuits for
Elliptic Curve Discrete Logarithms"* (`arXiv:2606.02235`).

## Source & Attribution

- **Title**: *Optimized Point Addition Circuits for Elliptic Curve Discrete Logarithms*
- **Author(s)**: André Schrottenloher
- **Copyright**: Copyright © 2026 André Schrottenloher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02235 (`arXiv:2606.02235v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical foundations, reversible circuit constructions, quantum
unitary semantics, Toffoli gate counts, failure-count upper bounds, and asymptotic space constants
of `arXiv:2606.02235` inside `namespace Papers.arxiv_2606_02235`.

It reuses canonical upstream carriers directly without re-defining them:
- `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.{Point,Formula}` (`WeierstrassCurve.Affine`,
  `Point`, affine group law `add_of_X_ne`, `addX`, `addY`, `slope`) and `Mathlib.Algebra.Field.ZMod`
  (`ZMod`) for elliptic-curve arithmetic over prime fields;
- `CslibFrontier.Computability.Circuit.Quantum.{Basic,Code,Classical}` (`Cslib.Quantum.GateCode`,
  `Cslib.Quantum.IsClassical`, `Cslib.Quantum.classicalRun`, `Cslib.Quantum.Circuit.ofCodes`,
  `Cslib.Quantum.Circuit.eval_ofCodes_ket`, `Cslib.Quantum.Gate.ofPerm`),
  `CslibFrontier.Foundations.Quantum.Measurement` (`ket`), and
  `CslibFrontier.Foundations.Data.BitString.BitVec` (`Cslib.BitString.equivBitVec`) for gate-level
  classical/quantum circuits and unitary semantics.

The empirical Qarton circuit simulation tables (Tables 1–3 of the paper, which report runtime
gate/qubit tallies and 10,000-trial random simulation statistics from the author's Qarton codebase)
are experimental measurements rather than formal mathematical theorems; Equation (1) (`shorToffoliCount`)
and every mathematical identity, circuit algorithm (Algorithms 1–11), Figure 1 compressor, CDKM
primitive, quantitative failure bound, and asymptotic space constant are formalized and proved.

## Modules

- [`Papers/arxiv_2606_02235.lean`](Papers/arxiv_2606_02235/): public root re-export of all six
  modules.
- [`Papers/arxiv_2606_02235/Defs.lean`](Papers/arxiv_2606_02235/Defs.lean): short Weierstrass curve constructor
  `shortWeierstrassCurve`, `secp256k1` parameters (`secp256k1F`, `secp256k1Q`, `secp256k1Curve`,
  `secp256k1Gx`, `secp256k1Gy`, `secp256k1_generator_equation`), Equation (1) (`shorToffoliCount`),
  `GateCode` gate-count helpers (`toffoliCount`, `cnotCount`, `notCount`), bit-vector encodings
  (`bitsToNat`, `natToBits`), and unitary permutation lifting (`permUnitary`, `statePermUnitary`).
- [`Papers/arxiv_2606_02235/PointAddition.lean`](Papers/arxiv_2606_02235/PointAddition.lean): Section 2 (`sec:high-level`)
  windowed scalar multiplication (Equations (3)–(5): `sum_windowDigit_mul_pow`,
  `windowed_point_mul_eq`, `runWindowedAdditions_eq`, `secp256k1_numAdditions_eq`), unified affine
  encoding (`toUnifiedAffine`), and the 17-step reversible point addition circuit (Algorithm 1:
  `pointAdditionCore`, `pointAdditionPerm`, `pointAdditionUnitary`,
  `pointAdditionPerm_correct_of_ne_zero`, `pointAdditionPerm_correct_of_zero`,
  `pointAddition_witness_251`).
- [`Papers/arxiv_2606_02235/EuclideanModMul.lean`](Papers/arxiv_2606_02235/EuclideanModMul.lean): Section 3 (`sec:modmul`)
  binary Euclidean dialog (Algorithm 2: `eaStep`, `eaRun`, `eaUnrun_eaRun`, `eaRun_prod_le`,
  `eaRun_terminates_coprime`, `eaRun_terminates_bitLength`), Figure 1 6-to-5-bit 5-Toffoli garbage
  compressor (`compressorCodes`, `toffoliCount_compressorCodes`, `compressor_clears_last_bit`,
  `compressor_unrun`, `compressor_quantum_eval`, `decompressGarbage_compressGarbage`), Bézout
  reconstruction (Algorithm 3: `bezoutStep`, `bezoutReconstruction`, `bezoutReconstructionPerm`,
  `bezoutReconstruction_eq_mul`, `bezoutReconstructionInv_eq_div`,
  `bezoutReconstruction_sum_eq_q_iff`), in-place modular multiplication (Algorithm 4:
  `inPlaceModMulPerm`, `inPlaceModMulUnitary`, `inPlaceModMul_correct`, `inPlaceModDiv_correct`),
  asymptotic space constants (`ea_expected_product_factor`, `ea_expected_iterations_iff`,
  `ea_space_constants_bounds`), and concrete witness (`euclideanModMul_witness_251`).
- [`Papers/arxiv_2606_02235/QuantumAdders.lean`](Papers/arxiv_2606_02235/QuantumAdders.lean): gate-level
  `Cslib.Quantum.GateCode` CDKM adder (`cdkmAddCodes`, `toffoliCount_cdkmAddCodes`,
  `cdkmAdd_correct`, `cdkmAdd_quantum_eval`), subtractor (`cdkmSubCodes`, `cdkmSub_correct`),
  unsigned comparator (`cdkmLtCodes`, `toffoliCount_cdkmLtCodes`, `cdkmLt_correct`,
  `cdkmLt_quantum_eval`), and zero-Toffoli cyclic shift (`shiftRightCodes`) and controlled constant
  XOR (`cxorConstCodes`).
- [`Papers/arxiv_2606_02235/ModDoubling.lean`](Papers/arxiv_2606_02235/ModDoubling.lean): Section 4 (`sec:arithmetic`)
  reversible modular doubling circuits: Algorithm 5 (`exactModDoublePerm`,
  `exactModDouble_correct`), Algorithm 6 (`efficientModDoublePerm`, `efficientModDouble_correct`,
  `efficientModDouble_exact_of_full_padding`, `efficientModDouble_fail_card_le`), Algorithm 7
  (`pseudoMersenneModDoublePerm`, `pseudoMersenneModDouble_correct`,
  `pseudoMersenneModDouble_fail_card_le`), unitary lifts, and concrete witness
  (`modDoubling_witness_251`).
- [`Papers/arxiv_2606_02235/ModAddition.lean`](Papers/arxiv_2606_02235/ModAddition.lean): Section 4 (`sec:arithmetic`)
  reversible controlled modular addition circuits: Algorithm 8 (`exactCtrlModAddPerm`,
  `exactCtrlModAdd_correct`), Algorithm 9 (`efficientCtrlModAddPerm`,
  `efficientCtrlModAdd_correct_false`, `efficientCtrlModAdd_correct_true`,
  `efficientCtrlModAdd_exact_of_full_msbs`, `efficientCtrlModAdd_fail_card_le`), Algorithm 10
  (`pseudoMersenneCtrlModAddPerm`, `pseudoMersenneCtrlModAdd_correct_false`,
  `pseudoMersenneCtrlModAdd_correct_true`, `pseudoMersenneCtrlModAdd_fails_sum_eq_q`,
  `pseudoMersenneCtrlModAdd_fail_card_le`), Algorithm 11 (`pseudoMersenneCtrlModAddHandleQPerm`,
  `pseudoMersenneCtrlModAddHandleQ_sum_eq_q`, `pseudoMersenneCtrlModAddHandleQ_correct_false`,
  `pseudoMersenneCtrlModAddHandleQ_correct_true_lt`,
  `pseudoMersenneCtrlModAddHandleQ_correct_true_ge`,
  `pseudoMersenneCtrlModAddHandleQ_zero_ancilla_defect`,
  `pseudoMersenneCtrlModAddHandleQ_fail_card_le`), unitary lifts, and concrete witness
  (`modAddition_witness_251`).

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2606_02235.*`) |
|---|---|
| Eq. (1), `secp256k1` (`main.tex:195`) | `shorToffoliCount`, `secp256k1_generator_equation` |
| Eqs. (3)–(5) (`main.tex:294-354`) | `sum_windowDigit_mul_pow`, `windowed_point_mul_eq`, `runWindowedAdditions_eq`, `secp256k1_numAdditions_eq` |
| Algorithm 1 (`algo:point-addition`, `main.tex:305-351`) | `pointAdditionCore`, `pointAdditionPerm`, `pointAdditionUnitary`, `pointAdditionPerm_correct_of_ne_zero`, `pointAdditionPerm_correct_of_zero` |
| Algorithm 2 (`algo:ea`, `main.tex:365-391`) | `eaStep`, `eaRun`, `eaUnrun_eaRun`, `eaRun_prod_le`, `eaRun_terminates_coprime`, `eaRun_terminates_bitLength` |
| Figure 1 (`fig:compressor`, `main.tex:416-423`) | `compressorCodes`, `card_validGarbageTriple`, `toffoliCount_compressorCodes`, `compressor_clears_last_bit`, `compressor_unrun`, `compressor_quantum_eval`, `decompressGarbage_compressGarbage` |
| Algorithm 3 (`algo:dialog-reconstruction`, `main.tex:434-453`) | `bezoutStep`, `bezoutReconstruction`, `bezoutReconstructionPerm`, `bezoutReconstruction_eq_mul`, `bezoutReconstructionInv_eq_div`, `bezoutReconstruction_sum_eq_q_iff` |
| Algorithm 4 (`algo:ipmul`, `main.tex:470-483`) | `inPlaceModMulPerm`, `inPlaceModMulUnitary`, `inPlaceModMul_correct`, `inPlaceModDiv_correct` |
| Asymptotic constants (`main.tex:397-425`) | `ea_expected_product_factor`, `ea_expected_iterations_iff`, `ea_space_constants_bounds` |
| CDKM primitives (`main.tex:508,537,646`) | `cdkmAddCodes`, `cdkmSubCodes`, `cdkmLtCodes`, `shiftRightCodes`, `cxorConstCodes` |
| Algorithm 5 (`algo:doubling`, `main.tex:532-543`) | `exactModDoublePerm`, `exactModDoubleUnitary`, `exactModDouble_correct` |
| Algorithm 6 (`algo:doubling-efficient`, `main.tex:547-558`) | `efficientModDoublePerm`, `efficientModDoubleUnitary`, `efficientModDouble_correct`, `efficientModDouble_fail_card_le` |
| Algorithm 7 (`algo:doubling-special`, `main.tex:562-571`) | `pseudoMersenneModDoublePerm`, `pseudoMersenneModDoubleUnitary`, `pseudoMersenneModDouble_correct`, `pseudoMersenneModDouble_fail_card_le` |
| Algorithm 8 (`algo:add`, `main.tex:579-593`) | `exactCtrlModAddPerm`, `exactCtrlModAddUnitary`, `exactCtrlModAdd_correct` |
| Algorithm 9 (`algo:efficient-add`, `main.tex:597-612`) | `efficientCtrlModAddPerm`, `efficientCtrlModAddUnitary`, `efficientCtrlModAdd_correct_false`, `efficientCtrlModAdd_correct_true`, `efficientCtrlModAdd_fail_card_le` |
| Algorithm 10 (`algo:special-add`, `main.tex:617-629`) | `pseudoMersenneCtrlModAddPerm`, `pseudoMersenneCtrlModAddUnitary`, `pseudoMersenneCtrlModAdd_correct_false`, `pseudoMersenneCtrlModAdd_correct_true`, `pseudoMersenneCtrlModAdd_fails_sum_eq_q`, `pseudoMersenneCtrlModAdd_fail_card_le` |
| Algorithm 11 (`algo:special-add-handleq`, `main.tex:635-654`) | `pseudoMersenneCtrlModAddHandleQPerm`, `pseudoMersenneCtrlModAddHandleQUnitary`, `pseudoMersenneCtrlModAddHandleQ_sum_eq_q`, `pseudoMersenneCtrlModAddHandleQ_correct_false`, `pseudoMersenneCtrlModAddHandleQ_correct_true_lt`, `pseudoMersenneCtrlModAddHandleQ_correct_true_ge`, `pseudoMersenneCtrlModAddHandleQ_fail_card_le` |

## Formalization Notes

Three subtle boundary behaviors of the pseudocode in `arXiv:2606.02235` are made explicit in our
formalization and verified by compiling Lean witnesses:

1. **Algorithm 1 (`algo:point-addition`, `main.tex:305-351`) when $i = 0$ and $x_2 = 0$**:
   In the identity branch $i = 0$ ($P_0 = \mathcal{O}$, represented as $(0, 0)$), Step 6 divides
   $y_2$ by $x_2$, so the branch requires $x_2 \neq 0$. On `secp256k1` ($y^2 = x^3 + 7$ over
   $\mathbb{F}_q$), $7$ is a quadratic non-residue modulo $q$, so no affine point has $x_2 = 0$.
   Over a general prime field where $b$ is a square—for example $y^2 = x^3 + 7$ over
   $\mathbb{F}_{251}$ with the valid point $R = (0, 42)$—Step 6 cannot invert $x_2 = 0$ and
   `pointAdditionCore` leaves $(0, 0)$ instead of $(0, 42)$ (proved in
   `Papers.arxiv_2606_02235.pointAdditionCore_zero_x_sharpness`). When $x_2 \neq 0$, Algorithm 1
   recovers $(x_2, y_2)$ identically (`pointAdditionPerm_correct_of_zero`).

2. **Algorithm 3 (`algo:dialog-reconstruction`, `main.tex:434-453,524`) exact equality $r + 2s = q$**:
   The paper notes (`main.tex:524`) that during Bézout reconstruction on $0 < x, y < q$ (with $q$
   an odd prime), the controlled modular addition hits the exact sum $q$ at one specific step.
   Theorem `Papers.arxiv_2606_02235.bezoutReconstruction_sum_eq_q_iff` proves that this exact
   equality occurs **if and only if** the forward Euclidean index is $k = v_2(x)$ (the 2-adic
   valuation `multiplicity 2 x`), which is the unique iteration where $u_k = q$ and $b_{01} = 1$.

3. **Algorithm 11 (`algo:special-add-handleq`, `main.tex:635-654`) uncontrolled uncomputation of `y_is_q`**:
   When `control = true`, $x + y = q = 2^n - f$, and $0 < f < 2^{n - \text{msbs}} \le x$,
   Algorithm 11 cleanly reduces `y_reg` to `0` and restores all four ancillas to `false`
   (`Papers.arxiv_2606_02235.pseudoMersenneCtrlModAddHandleQ_sum_eq_q`), resolving the failure
   of Algorithm 10 (`pseudoMersenneCtrlModAdd_fails_sum_eq_q`). However, because Step 9
   (`y_is_q = all(not y_reg[-msbs:])`, `main.tex:652`) is not controlled on `control`, whenever
   `control = false`, $1 \le \text{msbs} \le n$, and $y < 2^{n - \text{msbs}}$ (in particular
   $y = 0$), Step 2 sets `y_is_q = false` while Step 9 flips `y_is_q` to `true`, leaving the
   ancilla un-restored (proved in
   `Papers.arxiv_2606_02235.pseudoMersenneCtrlModAddHandleQ_zero_ancilla_defect` and exhibited
   on $q = 251 = 2^8 - 5$ in `modAddition_witness_251`). On random nonzero inputs $y \in [2^{n - \text{msbs}}, 2^n - 2^{n - \text{msbs}})$, Algorithm 11 restores all ancillas cleanly
   (`pseudoMersenneCtrlModAddHandleQ_correct_false`).
