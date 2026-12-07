# Quantum gate lower bounds for loss-tolerant position verification (`arXiv:2608.16495`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Quantum gate lower bounds for loss-tolerant position
verification* by Alex May and Philip Verduyn Lunel (`arXiv:2608.16495`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Quantum gate lower bounds for loss-tolerant position verification*
- **Author(s)**: Alex May, Philip Verduyn Lunel
- **Copyright**: Copyright © 2026 Alex May, Philip Verduyn Lunel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16495 (`arXiv:2608.16495v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2608_16495` and are exported through the root
module `Papers/arxiv_2608_16495.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_16495/BB84.lean` | `LossyOutcome`, BB84 states/projectors `bb84Ket`/`bb84Proj`, Breidbart basis & unitary `breidbartGate`, PSD/trace utilities, and Holevo–Helstrom recall (Section 2.1). |
| `Papers/arxiv_2608_16495/Monogamy.lean` | Lossy MoE games (Definition 2), non-lossy bound `C ≤ cos²(π/8)` (Proposition 3), Theorem 4, optimality, Remark 5 ("Arbitrary overlap"), and `zVal`/`zOpt` (Section 3). |
| `Papers/arxiv_2608_16495/Communication.lean` | `SMP`/`SMP*` (Definition 1), one-way `R1*`, Eq. (11), `innerProduct`, and unconditional proof of `SMP*_{u,ε}(IP_n) ≥ n + 2 log₂(1 - 2ε)` (Section 2.2). |
| `Papers/arxiv_2608_16495/FBB84.lean` | `EtaIdealInputs` (Definition 6), general `FBB84Protocol`, purified-Bell equivalence, and Lemma 7 (Section 4.1). |
| `Papers/arxiv_2608_16495/AdaptiveCircuit.lean` | Randomized adaptive first-round circuits over a size-`4` gate set with mid-circuit measurements, transcript cardinality bounds, and `transcriptPOVM` (Section 4.2). |
| `Papers/arxiv_2608_16495/Reduction.lean` | Remark 9 ("Slow quantum information"), Theorems 8 & 10 (sharp non-strict `≥` form on `ε'`), and Corollary 11 (Section 4.2). |
| `Papers/arxiv_2608_16495/Witnesses.lean` | Case-1 counterexample to strict `<` at `E = L = η = 0` and joint non-vacuity witness for Corollary 11. |
| `Papers/arxiv_2608_16495/BoundaryAttack.lean` | Explicit `O(1)`-gate boundary attack saturating `E/s + 2L = 1` (Section 4.2, "Optimal security region"). |

## Claim Correspondence

| Source item (`main.tex`) | Lean 4 declaration(s) in `Papers.arxiv_2608_16495` |
| :--- | :--- |
| Section 2.1: Holevo–Helstrom state discrimination (`main.tex:460–466`) | `holevo_helstrom_upper_bound`, `holevo_helstrom_optimal` (reusing `Cslib.Quantum.helstrom_success_le` / `helstromPOVM_success`) |
| Section 2.2: Definition 1 (`main.tex:496–507`) | `SMPProtocol`, `smpComplexity`, `SMPStarProtocol`, `smpStarComplexity` |
| Section 2.2: Eq. (11) (`main.tex:539`) | `OneWayABProtocol`, `OneWayBAProtocol`, `oneWayABComplexity_add_oneWayBAComplexity_le_smpStarComplexity` |
| Section 2.2: Inner product & boxed `SMP*` lower bound (`main.tex:511, 516, 546`) | `innerProduct`, `uniformInputDist`, `oneWayAB_innerProduct_cost_lower_bound`, `smpStarComplexity_innerProduct_lower_bound` |
| Section 3: Definition 2 (`main.tex:557–564, 614–621`) | `LossyOutcome`, `bb84CorrectOp`, `bb84LossOp`, `bb84AvgCorrectProb`, `bb84AvgLossProb` |
| Section 3: Proposition 3 (non-lossy BB84 MoE, `main.tex:569–609`) | `nonlossy_bb84_moe_bound` |
| Section 3: Theorem 4 (`main.tex:625–697`) | `optimal_lossy_bb84_bound` |
| Section 3: Optimality of lossy BB84 MoE (`main.tex:699–716`) | `exists_optimal_lossy_bb84_strategy` |
| Section 3: Remark 5 ("Arbitrary overlap", `main.tex:719–732`) | `arbitrary_overlap_lossy_moe_bound`, `arbitrary_overlap_lossy_moe_bound_max` |
| Section 4.1: Definition 6 (`main.tex:750–772`) | `EtaIdealInputs`, `idealBB84Inputs`, `FBB84Protocol` |
| Section 4.1: Lemma 7 (`main.tex:835–879`) | `imperfect_preparation_continuity_at`, `imperfect_preparation_continuity` |
| Section 4.2: Theorem 8 (`main.tex:887–899`) | `GateBoundedFBB84Protocol`, `reduction_to_smpStar` (sharp repaired `≥` on `ε'`; see Formalization Notes) |
| Section 4.2: Remark 9 ("Slow quantum information", `main.tex:1020–1025`) | `SlowQuantumFBB84Protocol`, `slow_quantum_reduction_to_smpStar` |
| Section 4.2: Theorem 10 (`main.tex:1029–1062`) | `reduction_imperfect_to_smpStar_EL`, `reduction_imperfect_to_smpStar` (sharp repaired `≥` on `ε'`; see Formalization Notes) |
| Section 4.2: Corollary 11 (`main.tex:1066–1082`) | `innerProduct_gate_lower_bound` (joint non-vacuity: `innerProduct_gate_lower_bound_nonvacuous`) |
| Section 4.2: Optimal security region `O(1)`-gate attack (`main.tex:1084–1099`) | `exists_constant_gate_boundary_attack` |

## Upstream Carriers Reused

The formalization builds directly on canonical `Mathlib` and `CslibFrontier` types and theorems,
including:

- `Cslib.Quantum.IsDensityMatrix`, `pureState`, `partialTraceLeft`, `partialTraceRight`
  (`CslibFrontier.Foundations.Quantum.DensityMatrix`)
- `Cslib.Quantum.POVM`, `POVM.kronecker`, `POVM.const`, `POVM.basis`, `POVM.observable`,
  `POVM.posSemidef_one_sub_observable_mul_self` (`CslibFrontier.Foundations.Quantum.POVM`)
- `Cslib.Quantum.traceDistance`, `traceDistance_kraus_le`, `traceDistance_sum_smul_le`,
  `traceDistance_le_one`, `helstrom_success_le`, `helstromPOVM_success`
  (`CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing`)
- `Cslib.Quantum.bell`, `norm_bell`, `bell_apply` (`CslibFrontier.Foundations.Quantum.Bell`)
- `Cslib.Quantum.Gate`, `place`, `Gate.hadamard`, `Gate.cnot`
  (`CslibFrontier.Computability.Circuit.Quantum.Basic`)
- `Cslib.BitString`, `signVal`, `sum_signVal_dotProduct_mul_signVal_dotProduct`
  (`CslibFrontier.Foundations.Data.BitString.*`, `CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles`)

## Formalization Notes

- **Non-strict inequality in Theorems 8 (`main.tex:896`) and 10 (`main.tex:1038`) (`arXiv:2608.16495`):**
  Both theorem statements write a strict inequality,
  $\epsilon' < \frac{1}{2s}(E + 2sL)$ and
  $\epsilon' < \frac{1}{2}(\frac{\epsilon(1-L)}{s} + 2L + \frac{\eta}{s})$,
  respectively, whereas the proof (`main.tex:1015–1017`) establishes
  $p_{\text{win}} \ge 1 - \frac{1}{2s}(E + 2sL)$ (i.e., an `SMP*` protocol with error at most
  $\frac{1}{2s}(E + 2sL)$, which therefore satisfies the error guarantee $\epsilon'$ for any
  $\epsilon' \ge \frac{1}{2s}(E + 2sL)$ and, in the imperfect-input case,
  $\epsilon' \ge \frac{1}{2}(\frac{\epsilon(1-L)}{s} + 2L + \frac{\eta}{s})$; Corollary 11 at
  `main.tex:1081` itself sets $\epsilon' = \frac{1}{2}(\frac{\epsilon(1-L)}{s} + 2L + \frac{\eta}{s})$).
  When a protocol achieves $E = L = 0$ on exact ideal BB84 inputs ($\eta = 0$) — for example on the
  constant function $f(x, y) = 0$ — the right-hand side is $0$, and no `SMP*` protocol can achieve
  strict error $\epsilon' < 0$ because every protocol has winning probability at most $1$. We record
  this with a compiling counterexample theorem
  `Papers.arxiv_2608_16495.reduction_strict_ineq_counterexample` under standard Lean axioms, and
  formalize the sharp repaired non-strict inequalities ($\epsilon' \ge \frac{1}{2s}(E + 2sL)$ and
  $\epsilon' \ge \frac{1}{2}(\frac{\epsilon(1-L)}{s} + 2L + \frac{\eta}{s})$) in
  `reduction_to_smpStar` and `reduction_imperfect_to_smpStar`, from which Corollary 11
  (`innerProduct_gate_lower_bound`) follows verbatim.
- **Communication cost and first-round circuit schedules:**
  `SMP*` communication cost is defined as $\log_2 |M_A| + \log_2 |M_B|$, which equals the total
  bit length $k_A + k_B$ on fixed-length bitstring alphabets (`SMPStarProtocol.cost_bitstring`) and
  matches the paper's continuous log-cardinality accounting (`main.tex:909–911`) for all $q \ge 1$.
  First-round circuits follow a fixed schedule of $C_G$ gate slots and $C_M$ single-qubit
  computational-basis measurement slots (`AdaptiveCircuit`), while gate choices, target wires, and
  measured wires adapt arbitrarily to the party's input, private classical randomness, and all prior
  mid-circuit measurement outcomes.
- **Informal discussion remark ("Extension to committed $f$-BB84", `main.tex:1102–1112`):**
  This paragraph is a brief informal outline sketching how the gate lower bound could combine with
  Lemma 4.8 of Allerstorfer et al. (2023), without a stated theorem or proof in `main.tex`; it is
  accordingly not formalized as a numbered result.
