# Nonexistence of Whirling-Knight Tours at Half Coil Count for $n \equiv 4, 6 \pmod 8$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Shisheng Li's paper (`arXiv:2605.04603v2`, submitted 2026-05-11), proving under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that no $n \times n$ whirling knight's tour with $c = n/2$ coils exists whenever $n \equiv 6 \pmod 8$ (`n ≥ 6`) or $n \equiv 4 \pmod 8$ (`n ≥ 4`).

## Source & Attribution

- **Title**: *Nonexistence of Whirling-Knight Tours at Half Coil Count for $n \equiv 4, 6 \pmod 8$*
- **Author(s)**: Shisheng Li
- **Copyright**: Copyright © 2026 Shisheng Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04603 (`arXiv:2605.04603v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, intermediate lemmas, examples, sharpness remarks, and both main theorems from `arxiv.tex` are formalized and verified under standard Lean axioms:

1. **Setup & Cycle-Cover LP Relaxation** (`sec:setup`):
   - Board coordinates `Fin n × Fin n`, pivot `(n - 1) / 2`, knight steps `(i - i')² + (j - j')² = 5`, counter-clockwise orientation test `IsCCWArc`, and the oriented loopless whirling-knight digraph `whirlingKnightDigraph n` (`Digraph` from `PaperLib.Combinatorics.Digraph.Basic`).
   - North plumb-line crossing `CrossesNorthPlumbLine`, indicator weight `arcPlumbWeight`, Hamiltonian whirling tours `IsWhirlingTour` / `HasWhirlingTourWithCoils` (`ZMod (Fintype.card _) ≃ _`), equivalence with `TauCeti.ArrowWalk` Hamiltonian cycles (`HasArrowWhirlingTourWithCoils`), and standard-form LP equivalence via `LinearProgramming.IsPrimalFeasible`, `LinearProgramming.IsDualFeasible`, and `LinearProgramming.weak_duality` (`PaperLib.Optimization.LinearProgramming.StandardForm`).
   - **Reduction Lemma (`lem:red`) & Farkas Duality**: `lpFeasible_of_hasWhirlingTourWithCoils`, `not_isCycleCoverLPFeasible_of_farkasCertificate`, and `not_hasWhirlingTourWithCoils_of_farkasCertificate`.
   - **Punctured `3 × 3` Example (`fig:n3cycle`, `fig:n3cert`)**: `tour3` on `PuncturedBoard3` is the unique Hamiltonian cycle cover of coil count `3` (`eq_three_of_isCycleCoverLPFeasible_n3`), and the Farkas certificate on `H = {(0,0), (1,0), (2,0)}` rules out `c = 2` (`not_exists_isCycleCoverLPFeasible_n3_two`). Note that on the punctured `3 × 3` board where the cell `(0, 1)` sits directly on the pivot column `j = 1`, `n3CrossesNorth` uses the half-open interval `t ∈ [0, 1)` matching the crossing convention illustrated in Figure `fig:n3cert` (whereas for all even `n`, no integer cell lies on the half-integer pivot column, so `(0, 1)` and `[0, 1)` coincide).

2. **Geometric Lemma & Sharpness** (`sec:lemma`):
   - **CCW Displacement Identity (`eq:CCWdelta`)**: `isCCWArc_iff_delta`, `isCCWArc_iff_delta_u`, `isCCWArc_two_mul_iff_delta_int`, and `isCCWArc_two_mul_iff_delta_u_int`.
   - **Geometric Lemma (`lem:G`)**: `geometric_lemma_a` (exact four incoming CCW arcs into `(i, h - 1)` with `i ≤ h - 2`, all coming from columns `{h, h + 1}` and crossing the north plumb-line at height `≤ h - 1 < p`) and `geometric_lemma_b` (outgoing CCW arcs from `(i, h)` with `i ≤ h - 2` landing in columns `{h - 1, h - 2}` and crossing the north plumb-line).
   - **Sharpness (`rem:sharp`)**: `geometric_lemma_sharpness_a` and `geometric_lemma_sharpness_b` construct the explicit `i = h - 1` counterexamples for every `h ≥ 3`.

3. **Theorem 1: `n ≡ 6 (mod 8)`** (`thm:T1`, `sec:T1`):
   - Support blocks `t1Nin m` and `t1Nout m` of size `2(m + 1)`, structural facts (A)–(C) (`t1_prop_A`, `t1_prop_B`, `t1_prop_C`), Farkas certificate verification (`farkasRHS_t1`, `farkasLHS_t1_nonpos`, `isFarkasCertificate_t1`), both the Farkas proof (`thm_T1_of_param`) and the direct combinatorial counting proof (`thm_T1_combinatorial`), general modular statement `thm_T1` (and `not_hasArrowWhirlingTourWithCoils_of_mod_eight_eq_six`), and the `n = 6` (`m = 0`) specialization `thm_T1_six`.

4. **Theorem 2: `n ≡ 4 (mod 8)`** (`thm:T2`, `sec:T2`):
   - NE-triangle `t2Triangle m`, parity slices `t2TriangleEven m` and `t2TriangleOdd m`, block rows `t2BlockRows m` (`R × {h - 1}`, `R × {h}`), parity-counting identity `card_t2TriangleOdd_sub_even` (`|T_odd| - |T_even| = 2m + 1`), Farkas certificate `isFarkasCertificate_t2` verifying `RHS = 1` and all six covering cases (including both sub-cases `i_u ≤ h - 2` and `i_u = h - 1` of case (ii)), main theorem `thm_T2` (and `not_hasArrowWhirlingTourWithCoils_of_mod_eight_eq_four`), and the `n = 4` (`m = 0`) worked example (`card_t2Triangle_zero`, `thm_T2_four`).

## Module Map

| File | Contents | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2605_04603.lean](Papers/arxiv_2605_04603/) | Umbrella module re-exporting all leaves | Re-exports `Defs`, `CycleCoverLP`, `GeometricLemma`, `ModEightSix`, `ModEightFour` |
| [Defs.lean](Papers/arxiv_2605_04603/Defs.lean) | Board geometry, CCW digraph, plumb-line, tours, LP & Farkas predicates | `whirlingKnightDigraph`, `CrossesNorthPlumbLine`, `HasWhirlingTourWithCoils`, `IsCycleCoverLPFeasible`, `IsFarkasCertificate` |
| [CycleCoverLP.lean](Papers/arxiv_2605_04603/CycleCoverLP.lean) | Standard-form LP bridge, Reduction Lemma, `ArrowWalk` equivalence, `n = 3` example | `isCycleCoverLPFeasible_iff_isPrimalFeasible`, `not_isCycleCoverLPFeasible_of_farkasCertificate`, `not_hasWhirlingTourWithCoils_of_farkasCertificate`, `hasWhirlingTourWithCoils_iff_hasArrowWhirlingTourWithCoils`, `not_exists_isCycleCoverLPFeasible_n3_two` |
| [GeometricLemma.lean](Papers/arxiv_2605_04603/GeometricLemma.lean) | CCW displacement identity, Geometric Lemma (a)–(b), sharpness remark | `isCCWArc_iff_delta`, `geometric_lemma_a`, `geometric_lemma_b`, `geometric_lemma_sharpness_a`, `geometric_lemma_sharpness_b` |
| [ModEightSix.lean](Papers/arxiv_2605_04603/ModEightSix.lean) | Support blocks, properties (A)–(C), Theorem 1 (Farkas + combinatorial), `n = 6` | `t1Nin`, `t1Nout`, `isFarkasCertificate_t1`, `thm_T1_combinatorial`, `thm_T1`, `thm_T1_six` |
| [ModEightFour.lean](Papers/arxiv_2605_04603/ModEightFour.lean) | NE-triangle, parity identity, 6-case Farkas certificate, Theorem 2, `n = 4` | `card_t2TriangleOdd_sub_even`, `farkasLHS_t2_nonpos`, `isFarkasCertificate_t2`, `thm_T2`, `thm_T2_four` |

## Verification

- Built and linted via `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2605_04603'`, and `lake exe axioms --module 'Papers.arxiv_2605_04603'`, confirming zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all declarations.
