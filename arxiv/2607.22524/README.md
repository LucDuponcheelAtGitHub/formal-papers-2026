# Machine-Checked Arithmetic Bit Complexity of the Kannan–Bachem Smith Normal Form in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Junye Ji, *Machine-Checked Arithmetic Bit Complexity of the Kannan–Bachem Smith Normal Form in Lean 4* (`arXiv:2607.22524`). All declarations live in `namespace Papers.arxiv_2607_22524`, are exported via `Papers/arxiv_2607_22524.lean`, and are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Machine-Checked Arithmetic Bit Complexity of the Kannan-Bachem Smith Normal Form in Lean 4*
- **Author(s)**: Junye Ji
- **Copyright**: Copyright © 2026 Junye Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22524 (`arXiv:2607.22524`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2607_22524.lean`: Umbrella module re-exporting the entire formalization.
- `Papers/arxiv_2607_22524/BinarySize.lean`: Binary bit-length (`integerBitLength`, `matrixBitLength`), Hadamard/Cramer determinant bounds (`detWidthBound`, `integerBitLength_det_le_detWidthBound`, `matrixBitLength_of_mul_eq`), Lemma 5.1 (`binary_size_bridge`), `IsSmithNormalForm`, `SmithData`, `IsTwoSidedCert`, `ReversibleStep`, and uniqueness against `TauCeti`'s canonical Smith normal form (`canonicalSmithMatrix`, `eq_canonicalSmithMatrix_of_isSmithNormalForm`).
- `Papers/arxiv_2607_22524/Codec.lean`: Self-delimiting binary framing and prefix-free codecs for integers, packed square integer matrices (`encodeMatrix`, `decodeMatrixPrefix`), and packed five-matrix outputs (`encodeOutput`, `decodeOutputPrefix`), exact length formulas (`eq:intatom`--`eq:outputlenexpanded`), verified bounds `L_mat` (`matrixEncodingBound`) and `L_out` (`outputEncodingBound`), and payload domination (`polyBase_le_two_mul_matrixBinarySize_succ`).
- `Papers/arxiv_2607_22524/SignMagnitude.lean`: Canonical sign-magnitude binary arithmetic primitives (`magCmpRun`, `signMagnitudeAddRun`, `signMagnitudeMulRun`, `signMagnitudeDivModRun`, `normUnitVal`), value correctness, Table `tab:primitives` structural cost bounds (`addCost`, `mulCost`, `divCost`), and Appendix A.1 scalar bounds (`xgcdBound`, `scalarBound`).
- `Papers/arxiv_2607_22524/Bezout.lean`: Bounded extended Euclidean and Bezout reduction (`boundedXgcdRun`, `boundedBezoutRun`), reversible elementary row steps (`bezoutRowStep`, `rowAddStep`, `rowScaleStep`, `permRowStep`), and the flat arithmetic trace (`ArithCharge`, `traceCost`).
- `Papers/arxiv_2607_22524/MatrixExec.lean`: Instrumented dense square matrix products (`matMulExec`, `matMulBound`), four-product certificate composition (`certComposePure`, `certComposeExec`, `compBound`), Bird division-free determinant (`birdDetExec`, verified against `Cslib.Circuits.Bird.spec_eq_det`, `detExecBound`), and deterministic complementary-minor row preparation (`HasNonzeroLeadingMinors`, `preparePure`, `prepareExec`, `prepBound`).
- `Papers/arxiv_2607_22524/HermiteKernel.lean`: Row Hermite normal form predicate (`IsRowHermiteNormalForm`), Appendix A.2--A.3 Hermite width and work bounds (`principalMatrixWidth`, `principalMulWidth`, `principalInvWidth`, `denseReplayBound`, `phnfBound`, `preparedBound`, `colMatrixWidth`, `colMulWidth`, `colInvWidth`, `columnBound`, `passMulWidth`, `passInvWidth`), shared Hermite execution kernel (`HnfState`, `HnfStateValid`, `HnfScalarStep`, `HnfCoveredExec`), and bounded-column HNF execution (`boundedColumnHnfPure`, `boundedColumnHnfExec`).
- `Papers/arxiv_2607_22524/PrincipalHnf.lean`: Principal row Hermite normal form (`principalHnfPure`, `principalHnfExec`, `principalHnfExec_spec`) and prepared principal HNF (`preparedPrincipalHnfPure`, `preparedPrincipalHnfExec`, `preparedPrincipalHnfExec_spec`).
- `Papers/arxiv_2607_22524/SmithPass.lean`: Section 7.2--7.4 / Appendix A.3 pass, stabilization, and outer Smith recurrences (`passTransformRaw`, `passBound`, `searchBound`, `clearBound`, `injectBound`, `stabFactorWidth`, `stabCompWidth`, `stabTransformWidth`, `stabExecWidth`, `stabCompCost`, `levelBound`, `stabBound`, `smithTransformWidth`, `smithWorkBound`, `workWidth`, `closedExecBound`, `certWidthBound`, `outputEntryWidth`), one two-phase Smith pass (`smithPassPure`, `smithPassExec`), costed divisibility searches (`dividesDecExec`, `searchBelowPivotExec`, `searchLowerRightExec`), exact clearing (`clearFirstColumnExec`), and lower-right witness injection (`injectWitnessExec`).
- `Papers/arxiv_2607_22524/Smith.lean`: Pivot-size stabilization (`PassContract`, `IsStablePivot`, `proper_divisor_size_lt`, `stabilizeFromPure`, `stabilizeFromExec`, `fullStabilizePure`, `fullStabilizeExec`), outer Kannan--Bachem recursion (`kannanBachemPure`, `kannanBachemExec`, `kannanBachemExec_spec`), Proposition 4.1 (`strong_functional_correctness`), and Proposition 6.1 combined with the Section 7.4 closed bounds (`trace_alignment_and_closed_bounds`).
- `Papers/arxiv_2607_22524/PolyEnvelope.lean`: Bivariate `PolyEnvelope` closure calculus (`eq:degrules`), all 44 rows of the Appendix A.4 degree ledger (`tab:degreeledger`), definitional reduction witnesses `d_c = 2,150,687` (`smithCostPolynomialDegree_eq`) and `d_o = 98,990` (`smithOutputPolynomialDegree_eq`), Theorem 2.1 (`machine_checked_endpoint`, `verifiedSmithPolynomialBitCost`), and concrete intended-domain witnesses (`witness_2x2`, `witness_3x3_zero_pivot`).

## Results Summary

All claims live in `namespace Papers.arxiv_2607_22524`:

| Source result (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Theorem 2.1 (`thm:main`, `main.tex:259--282`) | `machine_checked_endpoint`, `verifiedSmithPolynomialBitCost` | Two-sided unimodular certificate `eq:forward`--`eq:vinv`, canonical SNF, fixed-polynomial bit cost (`eq:maincost`) and output encoding length (`eq:mainoutput`) |
| Explicit degree witnesses (`eq:reduceddegrees`, `eq:costdegreecalc`, `eq:outputdegreecalc`) | `smithCostPolynomialDegree_eq`, `smithOutputPolynomialDegree_eq`, `smithCostPolynomialCoefficient_val`, `smithOutputPolynomialCoefficient_val`, `key_ledger_degrees` | Definitional reduction (`rfl`) of `d_c = 2,150,687`, `d_o = 98,990`, `C_c = 2 ^ 2150687`, `C_o = 2 ^ 98990`, and intermediate ledger degrees |
| Codec prefix round-trips and bounds (`main.tex:204--243`, `827--832`) | `decodeIntPrefix_encodeInt_append`, `decodeMatrixPrefix_encodeMatrix_append`, `decodeOutputPrefix_encodeOutput_append`, `encodeMatrix_length_le`, `encodeOutput_length_le`, `polyBase_le_two_mul_matrixBinarySize_succ` | Self-delimiting prefix-free codecs, exact bit-length identities, `L_mat`/`L_out` bounds, and `base(n, b) ≤ 2(|payload| + 1)` |
| Proposition 4.1 (`prop:correctness`, `main.tex:438--440`) | `strong_functional_correctness` | Pure/instrumented value equality, two-sided certificate `eq:forward`--`eq:vinv`, `IsSmithNormalForm`, and uniqueness `S = canonicalSmithMatrix A hA` |
| Lemma 5.1 (`lem:sizebridge`, `main.tex:486--489`) | `binary_size_bridge`, `proper_divisor_size_lt`, `passes_stabilizeFrom_le` | For positive integers `a < b` with `a ∣ b`, `a.size < b.size`, yielding strict pivot-size descent and termination in `≤ w + 1` passes |
| Proposition 6.1 (`prop:alignment`, `main.tex:550--552`) | `trace_alignment_and_closed_bounds`, `traceCost_eq_sum` | Instrumented execution value matches `kannanBachemPure` and reported cost equals `(tr.map ArithCharge.cost).sum ≤ Exec(n, b)` with all output entries `≤ b_out(n, b)` |
| Table `tab:primitives` & Section 6.1--6.3 | `magCmpRun_cost_le`, `signMagnitudeAddRun_cost_le`, `signMagnitudeMulRun_cost_le`, `signMagnitudeDivModRun_cost_le`, `boundedBezoutRun_spec`, `matMulExec_cost_le`, `certComposeExec_cost_le`, `birdDetExec_val`, `birdDetExec_cost_le`, `prepareExec_cost_le` | Primitive sign-magnitude arithmetic, bounded Bezout, dense products, certificate composition, Bird determinant, and row preparation |
| Table `tab:boundspine` & Sections 7.2--7.4 | `boundedColumnHnfExec_spec`, `principalHnfExec_spec`, `preparedPrincipalHnfExec_spec`, `smithPassExec_spec`, `searchBelowPivotExec_spec`, `clearFirstColumnExec_spec`, `searchLowerRightExec_spec`, `injectWitnessExec_spec`, `stabilizeFromExec_spec`, `fullStabilizeExec_spec`, `kannanBachemExec_spec` | Closed width and trace-cost domination across bounded-column HNF, principal HNF, prepared principal HNF, one Smith pass, stabilization, and outer Smith recursion |
| Appendix A.4 (`tab:degreeledger`) | `PolyEnvelope`, `addCostEnvelope` through `outputEnvelope` | All 44 bivariate polynomial envelopes verifying the degree ledger from `AddCost` (`9`) to `d_c` (`2,150,687`) and `d_o` (`98,990`) |
| Concrete intended-domain witnesses | `witness_2x2`, `witness_3x3_zero_pivot` | Joint non-vacuity of Theorem 2.1 on `!![2, 4; 3, 3]` (`det = -6`) and `!![0, 2, 0; 3, 0, 0; 0, 0, 5]` (`det = -30`, `A 0 0 = 0`) |

## Upstream Declarations Reused

- `TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int`: `Matrix.exists_smith_normal_form_of_det_ne_zero`, `Matrix.smith_normal_form_unique` (canonical reference Smith normal form and uniqueness).
- `CslibFrontier.Computability.Circuit.Bird`: `Cslib.Circuits.Bird.spec_eq_det` (equivalence between Bird's division-free determinant recurrence and `Matrix.det`).
- `Mathlib`: `BirdDet.Spec.birdDet`, `BirdDet.Spec.stepEntry`, `Nat.size`, `Nat.bits`, `Matrix.det`, `Matrix.adjugate`, `Matrix.mul_adjugate`, `Matrix.fromBlocks`.

## Related formalizations

- **Original Lean formalization (Junye Ji)** — Original Lean formalization described in arXiv:2607.22524; this Lean 4 package is an independent AI-generated formalization from the paper.
