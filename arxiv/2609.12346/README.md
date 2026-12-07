# The Low-Individual-Degree Test Without the Diagonal-Lines Test Is Not Quantum-Sound

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Honghao Fu, Nengkun Yu, and Tianrun Zhao, *"The Low-Individual-Degree Test
Without the Diagonal-Lines Test Is Not Quantum-Sound"* (`arXiv:2609.12346`), verified under
standard Lean axioms with zero megatheorem axioms.

## Source & Attribution

- **Title**: *The Low-Individual-Degree Test Without the Diagonal-Lines Test Is Not Quantum-Sound*
- **Author(s)**: Honghao Fu, Nengkun Yu, Tianrun Zhao
- **Copyright**: Copyright © 2026 Honghao Fu, Nengkun Yu, Tianrun Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12346 (`arXiv:2609.12346`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

To establish quantum soundness of the classical low-individual-degree test over $\mathbb{F}_q^m$,
Ji, Natarajan, Vidick, Wright, and Yuen combine three subtests: the axis-parallel lines test, the
same-point self-consistency test, and the diagonal-lines test. This formalization verifies the main
theorem of `arXiv:2609.12346` under standard Lean axioms: for every odd prime $q$, the reduced
low-individual-degree test with parameters $(m, d) = (2, 2)$ over $\mathbb{F}_q^2$ (retaining the
axis-parallel lines test and the self-consistency test while omitting the diagonal-lines test)
admits a two-prover projective strategy on $\mathcal{H} = \mathbb{C}^{\mathbb{F}_q^3}$ ($\dim
\mathcal{H} = q^3$) that is accepted with probability $1$, yet every projective measurement
$G = \{G_g\}_{g : \mathbb{F}_q^2 \to \mathbb{F}_q}$ on Bob's Hilbert space has average
point-consistency at most
$$1 - \frac{1}{16}\left(1 - \frac{1}{q}\right)^3 \le 1 - \frac{1}{54}.$$
In particular, even in the large-field regime $d / q = 2 / q \to 0$, the strategy stays bounded
away by a universal constant from every global function-valued projective measurement and from
every low-individual-degree polynomial projective measurement.

The formalization interfaces directly with the `Cslib.PCP` nonlocal-game / low-individual-degree
infrastructure (`Cslib.PCP.TwoProverGame`, `Cslib.PCP.QuantumStrategy`,
`Cslib.PCP.LowIndividualDegree.branchGame`, `Cslib.PCP.LowIndividualDegree.BoundedPolynomial`,
`Cslib.PCP.LowIndividualDegree.decodedPoint`) and `Cslib.Quantum` (`Cslib.Quantum.POVM`,
`Cslib.Quantum.Measurement.IsProjective`, `Cslib.Quantum.maxEntangled`).

## Module Structure

- `Papers/arxiv_2609_12346/Defs.lean`: Section 2 definitions (`IsAxisParallelLine`,
  `AxisParallelLine`, `LinePoly`, `axisParallelLinesTest`, `selfConsistencyTest`,
  `reducedLowIndividualDegreeTest`, `ProjectiveStrategy`, and the canonical embedding
  `ProjectiveStrategy.toQuantumStrategy`).
- `Papers/arxiv_2609_12346/WeylMeasurements.lean`: Section 4 construction on
  $\mathcal{H} = \mathbb{C}^{\mathbb{F}_q^3}$ (`maxEntangledState`, `pauliZ`, `pauliX`, `weylOp`,
  `symplecticForm`, `pointLabel`, `pointProj`, `lineLabelSubspace`, `inducedLineAnswer`,
  `lineDualProj`, `lineProj`, `constructedStrategy`), together with Lemmas 1–9, Lemma 11, and
  Propositions 1–2.
- `Papers/arxiv_2609_12346/PerfectAcceptance.lean`: Section 5 proofs of perfect self-consistency
  (`quantumWinProb_selfConsistencyTest`), refinement of point measurements by axis-parallel line
  measurements (`pointProj_eq_sum_lineProj`, Lemma 10), perfect acceptance in both orientations of
  the axis-parallel lines test (`quantumWinProb_axisParallelLinesTest`), and winning probability
  $1$ on `reducedLowIndividualDegreeTest` (`quantumWinProb_reducedLowIndividualDegreeTest`).
- `Papers/arxiv_2609_12346/CommutatorObstruction.lean`: Section 6 proofs of the exact pointwise
  commutator (`pointwiseCommutator_eq`, Theorem 2), the exact averaged commutator
  $2(1 - 1/q)^3$ (`expect_pointwiseCommutator`, Corollary 1), the general commutator obstruction to
  global consistency (`global_measurement_obstruction` and
  `boundedPolynomial_measurement_obstruction`, Theorem 3), and the explicit $1 - 1/54$ constant
  separation (`explicit_constant_separation`, Corollary 2).
- `Papers/arxiv_2609_12346/MainTheorem.lean`: Section 3 main theorem
  (`failure_without_diagonal_lines_test`), direct `Cslib.PCP.LowIndividualDegree` contrast
  (`no_projective_polynomial_soundness_without_diagonal`), and concrete unconditional non-vacuity
  witnesses at $q = 3$ ($\dim \mathcal{H} = 27$, `nonvacuity_q3`) and $q = 5$
  ($\dim \mathcal{H} = 125$, `nonvacuity_q5`).
- `Papers/arxiv_2609_12346.lean`: Top-level re-export module for `Papers.arxiv_2609_12346`.

## Source-to-Lean Correspondence

| Source item (`FormalLargeQ.tex`) | Lean declaration(s) in `Papers.arxiv_2609_12346` |
| :--- | :--- |
| Definition 1 (`FormalLargeQ.tex:389-406`, Axis-parallel lines test) | `axisParallelLinesTest` |
| Definition 2 (`FormalLargeQ.tex:408-412`, Self-consistency test) | `selfConsistencyTest` |
| Definition 3 (`FormalLargeQ.tex:414-418`, Reduced low-individual-degree test) | `reducedLowIndividualDegreeQuestions`, `reducedLowIndividualDegreeTest` |
| Definition 4 (`FormalLargeQ.tex:420-444`, Projective strategy) | `ProjectiveStrategy`, `ProjectiveStrategy.toQuantumStrategy` |
| Theorem 1 (`FormalLargeQ.tex:473-488`, Failure without the diagonal-lines test) | `failure_without_diagonal_lines_test`, `no_projective_polynomial_soundness_without_diagonal` |
| Lemma 1 (`FormalLargeQ.tex:557-563`, `lem:phase-shift-commutation`) | `pauliX_mul_pauliZ` |
| Lemma 2 (`FormalLargeQ.tex:583-590`, `lem:weyl-multiplication-law`) | `weylOp_mul` |
| Lemma 3 (`FormalLargeQ.tex:616-622`, `lem:weyl-adjoint`) | `weylOp_conjTranspose` |
| Lemma 4 (`FormalLargeQ.tex:638-644`, `lem:point-label-weyl-multiplication`) | `weylOp_smul_pointLabel_mul` |
| Lemma 5 (`FormalLargeQ.tex:665-676`, `lem:fq-character-orthogonality`) | `sum_stdAddChar_mul` |
| Proposition 1 (`FormalLargeQ.tex:688-698`, `prop:point-measurements`) | `pointProj_conjTranspose`, `pointProj_mul_pointProj`, `sum_pointProj`, `alicePointPOVM`, `alicePointPOVM_isProjective` |
| Lemma 6 (`FormalLargeQ.tex:812-819`, `lem:point-label-symplectic-product`) | `symplecticForm_pointLabel` |
| Degree bound (`FormalLargeQ.tex:776-785`, $\deg h_\lambda^\ell \le 2$) | `inducedLineAnswer_hasDegree` |
| Lemma 7 (`FormalLargeQ.tex:872-886`, `lem:line-label-space-isotropic`) | `lineLabelSubspace_isotropic`, `weylOp_mul_of_mem_lineLabelSubspace` |
| Lemma 8 (`FormalLargeQ.tex:904-924`, `lem:line-character-orthogonality`) | `sum_lineSubspace_stdAddChar`, `sum_lineDual_stdAddChar` |
| Proposition 2 (`FormalLargeQ.tex:1005-1020`, `prop:line-measurements`) | `lineDualProj_conjTranspose`, `lineDualProj_mul_lineDualProj`, `sum_lineDualProj`, `lineProj_conjTranspose`, `lineProj_mul_lineProj`, `sum_lineProj`, `aliceLinePOVM`, `constructedStrategy` |
| Lemma 9 (`FormalLargeQ.tex:1083-1090`, `lem:maximally-entangled-identity`) | `maxEntangledState_kronecker_eq_trace` |
| Section 5.1 (`FormalLargeQ.tex:1103-1113`, Perfect self-consistency) | `selfConsistencyProb_eq`, `selfConsistencyProb_eq_zero_of_ne`, `quantumWinProb_selfConsistencyTest` |
| Lemma 10 (`FormalLargeQ.tex:1120-1127`, `lem:line-refinement`) | `pointProj_eq_sum_lineProj`, `lineProj_le_pointProj`, `pointProj_mul_lineProj_eq_zero_of_ne` |
| Section 5.2 (`FormalLargeQ.tex:1224-1248`, Perfect axis-parallel acceptance) | `axisParallelProb_eq_zero_of_ne`, `axisParallelRevProb_eq_zero_of_ne`, `quantumWinProb_axisParallelLinesTest`, `quantumWinProb_reducedLowIndividualDegreeTest` |
| Lemma 11 (`FormalLargeQ.tex:1290-1298`, `lem:weyl-trace-orthogonality`) | `weylOp_trace_orthogonality` |
| Theorem 2 (`FormalLargeQ.tex:1323-1335`, `thm:exact-pointwise-commutator`) | `pointwiseCommutator_eq` |
| Corollary 1 (`FormalLargeQ.tex:1416-1423`, `cor:exact-average-commutator`) | `expect_pointwiseCommutator` |
| Theorem 3 (`FormalLargeQ.tex:1445-1458`, `thm:global-measurement-obstruction`) | `global_measurement_obstruction`, `boundedPolynomial_measurement_obstruction` |
| Corollary 2 (`FormalLargeQ.tex:1611-1622`, Explicit constant separation) | `explicit_constant_separation`, `one_sub_sixteenth_cube_le` |

## Formalization Notes

- All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in
  Sections 2–6 of `FormalLargeQ.tex` (`arXiv:2609.12346`) hold verbatim as stated without extra
  hypotheses or repairs.
- In the Weyl operator formula $W(p, r) := \omega^{-\frac{1}{2} p \cdot r} Z(p) X(r)$
  (`FormalLargeQ.tex:544`), the factor $\frac{1}{2}$ denotes the multiplicative inverse
  $(2 : \mathbb{F}_q)^{-1}$ in the prime field $\mathbb{F}_q$ ($q$ odd), evaluated under the
  canonical additive character $\omega^c = \exp(2\pi i c / q)$ (`ZMod.stdAddChar`).
- Section 7 (`FormalLargeQ.tex:1641-1648`, Discussion) briefly mentions three qualitative
  directions for extending the counterexample ($q$ a prime power, $m > 2$, $d > 2$), explicitly
  stating *"though we do not give a rigorous treatment in this paper"*; note also that
  `no_projective_polynomial_soundness_without_diagonal` already establishes the global polynomial
  measurement obstruction for arbitrary target polynomial degree $d \in \mathbb{N}$.
