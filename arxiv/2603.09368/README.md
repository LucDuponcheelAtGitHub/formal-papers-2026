# Verified Delegated Quantum Computation Requires Techniques Beyond Cut-and-Choose

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Fabian Wiesner and Anna Pappa, *"Verified delegated quantum computation requires techniques beyond cut-and-choose"* (`arXiv:2603.09368`, 2026).

All definitions, intermediate lemmas, and main impossibility theorems (Protocol 1, Section 2 preparation, Definition 1, Theorems 1–2, Protocol 2, Lemma 1, and Theorems 3–4) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with non-degenerate joint-hypothesis witnesses and four compiling small-`N` counterexamples documenting the exact lower-bound thresholds required on the expected number of test rounds `N` (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Verified delegated quantum computation requires techniques beyond cut-and-choose*
- **Author(s)**: Fabian Wiesner, Anna Pappa
- **Copyright**: Copyright © 2026 Fabian Wiesner, Anna Pappa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09368 (`arXiv:2603.09368v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2603_09368` and build directly on `Mathlib` and upstream finite-dimensional quantum information primitives in `CslibFrontier` (`Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.densityConj`, `Cslib.Quantum.rootFidelity`, `Cslib.Quantum.traceDistance`, `Cslib.Quantum.traceDistance_kraus_le`, `Cslib.Quantum.POVM`, `Cslib.Quantum.POVM.densityProb`, `Cslib.Quantum.POVM.abs_sum_densityProb_sub_le_traceDistance`, `Matrix.traceNorm`, and `Matrix.traceNorm_eq_max_re_trace`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_09368/QuantumFoundations.lean` | Squared Uhlmann fidelity, block-diagonal additivity of `rootFidelity` and `Matrix.traceNorm`, Kronecker multiplicativity, accepted/abort output space `ℂ^{2^k} ⊕ ℂ\|⊥⟩`, phase gate `P(α)` on `\|+⟩^{\otimes k}`, multi-register tensor products, real-exponent Bernoulli inequality, and countable Jensen inequality for `√(1 - c^n)`. |
| `Papers/arxiv_2603_09368/ChannelsAndCombs.lean` | Finite-Kraus CPTP channels (`QuantumChannel`), spectral decomposition of density matrices, purification ancilla reduction (Watrous 2018, Theorem 3.51), diamond distance (`diamondDistance`) and exact phase-attack evaluation, and inductive quantum `n`-combs (`QuantumComb`) with the comb contraction bound. |
| `Papers/arxiv_2603_09368/StandAloneAndComposable.lean` | Server strategies (`ServerAttack`, `HasPhaseAttackAccess`), Protocol 1 (`CutAndChooseProtocol`), Section 2 acceptance-probability bound, Definition 1 (`IsStandAloneCorrect`, `IsStandAloneSecureAgainst`, `IsStandAloneSecure`), Theorem 1, composable trace-distance security (`IsComposableCorrect`, `IsComposableSecureAgainst`, `IsComposableSecure`), and Theorem 2. |
| `Papers/arxiv_2603_09368/GeneralTests.lean` | Protocol 2 (`GeneralVDQCProtocol`) with arbitrary output-round distributions, `n`-comb test strategies, general mixed test states, and client ancillas; Lemma 1; Theorem 3; and Theorem 4 (Appendix A.3). |
| `Papers/arxiv_2603_09368/Witnesses.lean` | Non-degenerate 2-qubit joint-hypothesis witnesses for Protocols 1 and 2, and four explicit counterexample theorems refuting literal unrestricted Theorems 1–4 at small `N > 0`. |
| `Papers/arxiv_2603_09368.lean` | Root umbrella module re-exporting all five submodules. |

## Statement Map

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2603_09368` | Notes |
| :--- | :--- | :--- |
| Protocol 1 (`\label{proto}`, lines 161–184) | `CutAndChooseProtocol`, `CutAndChooseProtocol.expectedRounds`, `CutAndChooseProtocol.overallAcceptProb`, `CutAndChooseProtocol.outputState`, `CutAndChooseProtocol.honestOutputState` | Separable pure-state cut-and-choose VDQC with uniform output round `ℓ ∈ {1, …, n+1}`. |
| Section 2 preparation (`\eqref{eq:prep_end}`, lines 190–254) | `CutAndChooseProtocol.phaseAttack_acceptProb_diff_le`, `CutAndChooseProtocol.phaseAttack_overallAcceptProb_diff_le` | Unrestricted for all `N ≥ 0` and `α ∈ ℝ`. |
| Definition 1 (`\label{def:SASec}`, lines 261–275) | `CutAndChooseProtocol.IsStandAloneCorrect`, `CutAndChooseProtocol.IsStandAloneSecureAgainst`, `CutAndChooseProtocol.IsStandAloneSecure` | Squared Uhlmann fidelity convention (footnote 3). |
| Theorem 1 (`\label{theo:FidBased}`, lines 279–327) | `CutAndChooseProtocol.standAlone_tradeoff_of_angle`, `CutAndChooseProtocol.standAlone_tradeoff_sharp`, `CutAndChooseProtocol.standAlone_tradeoff`, `CutAndChooseProtocol.standAlone_tradeoff_of_allAttacks` | Angle-dependent bound holds for all `N ≥ 0`; closed-form bounds `4 / (27 N)` and `1 / (7 N)` hold for `1 ≤ N` (see Formalization Notes). |
| Composable trace-distance security (`\eqref{eq:TDHon}`, `\eqref{eq:TDDis}`, lines 350–363) | `CutAndChooseProtocol.IsComposableCorrect`, `CutAndChooseProtocol.IsComposableSecureAgainst`, `CutAndChooseProtocol.IsComposableSecure` | Trace-distance correctness and security against dishonest server attacks. |
| Theorem 2 (`\label{thm:compo}`, lines 365–412) | `CutAndChooseProtocol.composable_tradeoff_of_angle`, `CutAndChooseProtocol.composable_tradeoff`, `CutAndChooseProtocol.composable_tradeoff_of_allAttacks` | Angle-dependent bound holds for all `N ≥ 0`; closed-form bound `1 / (4 √N)` holds for `1 ≤ N` (see Formalization Notes). |
| Protocol 2 (`\label{protoEnt}`, lines 460–483) | `GeneralVDQCProtocol`, `QuantumComb`, `GeneralVDQCProtocol.testOutput`, `GeneralVDQCProtocol.overallAcceptProb`, `GeneralVDQCProtocol.outputState` | General `n`-comb test strategy, arbitrary output-round distribution `ω_n`, mixed/entangled test states, and finite-dimensional client ancilla `Y`. |
| Lemma 1 (`\label{lem:prelimVDQCExp}`, lines 487–542) | `QuantumComb.traceDistance_eval_tensorId_le`, `GeneralVDQCProtocol.phaseAttack_acceptProb_diff_le`, `GeneralVDQCProtocol.phaseAttack_overallAcceptProb_diff_le` | Comb contraction and `|p_H - p_D| ≤ N |sin(α/2)|` proved unconditionally for all `N ≥ 0` and `α ∈ ℝ`. |
| Theorem 3 (`\label{theo:FidBased_Ext}`, lines 550–577) | `GeneralVDQCProtocol.standAlone_tradeoff_of_angle`, `GeneralVDQCProtocol.standAlone_tradeoff_sharp`, `GeneralVDQCProtocol.standAlone_tradeoff`, `GeneralVDQCProtocol.standAlone_tradeoff_of_allAttacks` | Angle-dependent bound holds for all `N ≥ 0`; closed-form bounds `4 / (27 N²)` and `1 / (7 N²)` hold for `2 / 3 ≤ N` (see Formalization Notes). |
| Theorem 4 (Appendix A.3, lines 580–613) | `GeneralVDQCProtocol.composable_tradeoff_of_angle`, `GeneralVDQCProtocol.composable_tradeoff`, `GeneralVDQCProtocol.composable_tradeoff_of_allAttacks` | Angle-dependent bound holds for all `N ≥ 0`; closed-form bound `1 / (4 N)` holds for `1 / 2 ≤ N` (see Formalization Notes). |
| Joint non-vacuity witnesses | `protocol1_joint_hypotheses_nonvacuous`, `protocol2_joint_hypotheses_nonvacuous` | 2-qubit (`k = 2`), nontrivial-POVM, perfectly-correct (`ε_H = 0`) protocols inhabiting all hypotheses of Theorems 1–4 and Lemma 1. |
| Small-`N` counterexamples | `standAlone_tradeoff_counterexample_small_N`, `composable_tradeoff_counterexample_small_N`, `general_standAlone_tradeoff_counterexample_small_N`, `general_composable_tradeoff_counterexample_small_N` | Always-abort protocols with strictly positive small `N > 0` refuting the literal unrestricted statements of Theorems 1–4. |

## Formalization Notes

### Lower-bound thresholds on the expected number of test rounds `N` in Theorems 1–4

In `arXiv:2603.09368`, the test-round distribution `Ω : ℕ → [0, 1]` explicitly includes `n = 0` (`∑_{n=0}^∞ Ω(n) = 1`, `main.tex` lines 168, 207, 451, and 495), so the expected number of test rounds `N = ∑_{n=0}^∞ n Ω(n)` can take any nonnegative real value, including strictly positive values `0 < N < 1`. However, the statements of Theorem 1 (`\label{theo:FidBased}`, `main.tex` line 280), Theorem 2 (`\label{thm:compo}`, `main.tex` line 373), Theorem 3 (`\label{theo:FidBased_Ext}`, `main.tex` line 553), and Theorem 4 (Appendix A.3, `main.tex` line 588) omit a lower bound on `N`.

For small strictly positive `N > 0`, the literal closed-form bounds `1 / (7 N)`, `1 / (4 √N)`, `1 / (7 N²)`, and `1 / (4 N)` exceed `1`, whereas any protocol that always aborts (`μ(0) = 0`) trivially achieves `ε_H = 1` and `ε_D = 0` against all CPTP server attacks (so `ε_H + ε_D = 1`). Taking the two-point distribution `Ω(0) = 1 - N`, `Ω(1) = N` with `0 < N < 1` yields concrete counterexamples to all four literal statements:

1. **Theorem 1** (`\label{theo:FidBased}`, `main.tex` line 280; proof step at line 322 sets `sin²(α/2) = 4 / (9 N)` and applies Bernoulli's inequality `(1 - s)^N ≥ 1 - N s`, which requires `1 ≤ N`): refuted at `N = 1 / 8 > 0` (`1 < 8 / 7`) by `Papers.arxiv_2603_09368.standAlone_tradeoff_counterexample_small_N`. Repaired in `CutAndChooseProtocol.standAlone_tradeoff_sharp` and `CutAndChooseProtocol.standAlone_tradeoff` with hypothesis `1 ≤ π.expectedRounds`.
2. **Theorem 2** (`\label{thm:compo}`, `main.tex` line 373; proof step at line 408 sets `sin²(α/2) = 1 / (4 N)` and applies Bernoulli's inequality for exponent `N`, which requires `1 ≤ N`): refuted at `N = 1 / 20 > 0` (`1 < √20 / 4`) by `Papers.arxiv_2603_09368.composable_tradeoff_counterexample_small_N`. Repaired in `CutAndChooseProtocol.composable_tradeoff` with hypothesis `1 ≤ π.expectedRounds`.
3. **Theorem 3** (`\label{theo:FidBased_Ext}`, `main.tex` line 553; proof step at line 572 sets `sin(α/2) = 2 / (3 N)`, which requires `2 / 3 ≤ N`): refuted at `N = 1 / 3 > 0` (`1 < 9 / 7`) by `Papers.arxiv_2603_09368.general_standAlone_tradeoff_counterexample_small_N`. Repaired in `GeneralVDQCProtocol.standAlone_tradeoff_sharp` and `GeneralVDQCProtocol.standAlone_tradeoff` with the exact proof threshold `2 / 3 ≤ π.expectedRounds`.
4. **Theorem 4** (Appendix A.3, `main.tex` line 588; proof step at line 612 sets `sin(α/2) = 1 / (2 N)`, which requires `1 / 2 ≤ N`): refuted at `N = 1 / 5 > 0` (`1 < 5 / 4`) by `Papers.arxiv_2603_09368.general_composable_tradeoff_counterexample_small_N`. Repaired in `GeneralVDQCProtocol.composable_tradeoff` with the exact proof threshold `1 / 2 ≤ π.expectedRounds`.

The underlying Section 2 preparation (`CutAndChooseProtocol.phaseAttack_overallAcceptProb_diff_le`), Lemma 1 (`GeneralVDQCProtocol.phaseAttack_overallAcceptProb_diff_le`), and all four angle-dependent trade-off inequalities (`*_tradeoff_of_angle`) hold unconditionally for all `N ≥ 0` and all `α ∈ ℝ`, and are formalized without any lower bound on `N`.
