# A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem (`arXiv:2604.01018`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalizes the mathematical definitions, bilevel integer programming formulations, logic-based Benders cuts, verification integer program, and enumerative infeasibility-based Benders decomposition (IBBD) algorithm of Kyungduk Moon, Kangbok Lee, and Loïc Paulevé in Lean 4.

## Formalization Notes

All references below are to the compiled preprint `ijoc_main.tex` (`arXiv:2604.01018`).

### 1. Algorithm 1 Exactness at Finite $T_{\max}$ (`useTScut = false`, Section 3.3, line 1445)

#### Source location and statements

- **Section 1.2 (`SACP(Tmax)`, lines 715–719)**: *"Let $T_{\max} \in \mathbb{Z}^+$ be the maximum attractor length considered: attractors longer than $T_{\max}$ will be discarded when evaluating the phenotype. We will refer to the enumeration problem of minimal controls as the synchronous attractor control problem with the maximum length $T_{\max}$, denoted as $\mathrm{SACP}(T_{\max})$."*
- **Section 2.2 (lines 1030–1031)**: *"As in standard bilevel IP, $\mathbf{d}$ can be a part of a feasible solution to $\mathcal{U}(\lambda,\mathcal{D})$ only when $\mathcal{L}^{T_{\max}}(\mathbf{d})$ is feasible. In our case, such infeasibility can happen if a chosen control induces no attractor within the given length bound $T_{\max}$."*
- **Section 3.3 (`\label{alg:benders-algorithm}`, lines 1424–1427 and line 1445)**: When every subproblem $\mathcal{S}^T(\mathbf{d})$ ($T \in \llbracket T_{\max} \rrbracket$) is infeasible, Algorithm 1 adds the binary no-good cut (removing $\hat{\mathbf{d}}$ without inserting it into $\mathcal{D}$). Line 1445 nevertheless writes: *"When $\mathtt{UseTScut} = 0$, the algorithm exactly solves $\mathrm{SACP}(T_{\max})$ via AT cuts and no-good cuts."*

#### Formalized discrepancy

Under the Section 1.2 definition (`IsFeasibleControl`, discarding attractors of period strictly exceeding $T_{\max}$), a control $\mathbf{d}$ under which *all* attractors have minimal period $> T_{\max}$ is vacuously feasible for $\mathrm{SACP}(T_{\max})$ (`IsFeasibleControl bn Tmax d`). However, as already observed in Section 2.2 (lines 1030–1031), $\mathcal{L}^{T_{\max}}(\mathbf{d})$ is infeasible for such $\mathbf{d}$, so Algorithm 1 rejects $\mathbf{d}$ via the no-good cut rather than recording $\mathbf{d}$ in $\mathcal{D}$. Moreover, a strictly larger control $\mathbf{d}' \supset \mathbf{d}$ that creates a new phenotype-satisfying attractor of period $\le T_{\max}$ becomes $\mathcal{U}$-minimal (`IsULPMinimalControl`) and is output by Algorithm 1 even though $\mathbf{d}'$ is not minimal in `sacpMinimalControls`.

Hence, at finite $T_{\max}$:

1. For `useTScut = false`, Algorithm 1 returns `{d | IsULPMinimalControl N Tmax d}`—the inclusion-wise minimal controls that are $\mathrm{SACP}(T_{\max})$-feasible *and* admit at least one attractor of period at most $T_{\max}$—rather than `sacpMinimalControls N.toBooleanNetwork Tmax`.
2. **Concrete compiling counterexample** (`discrepancyCNF`, `discrepancyFixZeroTrue`, and `sacpMinimalControls_discrepancyCNF_two_ne_runIBBD_false` in [`BendersAlgorithm.lean`](Papers/arxiv_2604_01018/BendersAlgorithm.lean)):
   - `discrepancyCNF : CNFBooleanNetwork (Fin 3)` has `ctrl = {0}`, `phenGene = 2`, transition laws $f_0(x) = \neg x_0 \wedge \neg x_1$, $f_1(x) = x_0 \wedge \neg x_1$, $f_2(x) = x_0$, and phenotype $\phi(x) = x_0$.
   - Under `zeroControl` ($\mathbf{d} = \mathbf{0}$), every trajectory reaches the unique period-3 attractor $\{(0,0,0), (1,0,0), (0,1,1)\}$, so there are no attractors of period $\le 2$. At `Tmax = 2`, `zeroControl` therefore belongs to `sacpMinimalControls discrepancyCNF.toBooleanNetwork 2`, yet `zeroControl ∉ runIBBD discrepancyCNF 2 false`.
   - Under `discrepancyFixZeroTrue` (fixing $x_0 = 1$), the system enters the period-2 attractor $\{(1,0,1), (1,1,1)\}$ on which $x_0 = 1$ holds, so `discrepancyFixZeroTrue ∈ runIBBD discrepancyCNF 2 false`, whereas `discrepancyFixZeroTrue ∉ sacpMinimalControls discrepancyCNF.toBooleanNetwork 2` because `zeroControl` is a feasible strict subcontrol.
   - Thus `runIBBD discrepancyCNF 2 false ≠ sacpMinimalControls discrepancyCNF.toBooleanNetwork 2`.

#### Sharp amended statements

In [`BendersAlgorithm.lean`](Papers/arxiv_2604_01018/BendersAlgorithm.lean) (building on `MasterAndCuts.lean`), the exact specification of Algorithm 1 is proved under standard Lean axioms in four sharp forms:

- `runIBBD_false_correct`: for every $0 < T_{\max}$, `runIBBD N Tmax false = {d | IsULPMinimalControl N Tmax d}`.
- `runIBBD_true_eq_isULPMinimalControl_of_isSufficientlyLarge`: when $0 < T_{\max}$ and `IsSufficientlyLargeTmax N.toBooleanNetwork Tmax`, `runIBBD N Tmax true = {d | IsULPMinimalControl N Tmax d}`.
- `runIBBD_true_correct_of_isSufficientlyLarge`: under the same hypotheses plus `∀ d, IsControl d → HasAttractorWithin N Tmax d` (every control induces at least one attractor of length $\le T_{\max}$), `runIBBD N Tmax true` equals both `sacpMinimalControls N.toBooleanNetwork Tmax` and `sacpInfMinimalControls N.toBooleanNetwork`.
- `runIBBD_false_eq_sacpInf_of_two_pow_le` / `runIBBD_true_eq_sacpInf_of_two_pow_le`: unconditionally whenever $2^{|\mathrm{Gene}|} \le T_{\max}$, both `runIBBD N Tmax false` and `runIBBD N Tmax true` coincide with `sacpInfMinimalControls N.toBooleanNetwork`.

## Source & Attribution

- **Title**: *A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem*
- **Author(s)**: Kyungduk Moon, Kangbok Lee, Loïc Paulevé
- **Copyright**: Copyright © 2026 Kyungduk Moon, Kangbok Lee, Loïc Paulevé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01018 (`arXiv:2604.01018v1`), arXiv math.OC (2026); compiled LaTeX source `ijoc_main.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical definitions, theorems, algorithms, proofs, and theoretical counterexamples in the compiled paper (`ijoc_main.tex`: Sections 1–3, Appendices A–C, and Appendix D.2) are formalized inside `namespace Papers.arxiv_2604_01018` (using `.IBBD` for the general bilevel IP / IBBD model) on canonical shared types from `Mathlib` and `PaperLib` (`PaperLib.Optimization.IntegerProgramming.BlockFixing`, `PaperLib.Optimization.Benders.IntegerLShaped`, `PaperLib.Dynamics.PeriodicPts.PreperiodicSet`, and `PaperLib.Combinatorics.BooleanFunction.CNFFormula`).
- **Empirical content boundary**: Section 4 (`Computational Experiments`), Tables 3–4, Appendix D Tables EC.1–EC.2, and the solver runtime figures (`agg_comptime_plot_T*.pdf`) report experimental benchmarks across 11 biological models and contain no mathematical theorems; the theoretical Verification IP used in Appendix D.2 to certify maximum forbidden attractor lengths is formalized in `VerificationIP` and `VerificationIPCompleteness`.
- **Statement discrepancy note**: Section 3.3 (`\label{alg:benders-algorithm}`, line 1445) includes a finite-horizon subtlety between `IsULPMinimalControl` and `SACP(Tmax)` minimal controls; see `## Formalization Notes` for the concrete 3-gene counterexample and sharp conditions under which the two notions coincide.

## Module Overview

| Module | Paper Section | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2604_01018.lean`](Papers/arxiv_2604_01018/) | All | Root module re-exporting all 18 leaf modules |
| [`GeneralIBBD.lean`](Papers/arxiv_2604_01018/GeneralIBBD.lean) | §1.3, App. A | General bilevel IP model, master relaxation, lexicographic IBBD subproblem soundness/completeness |
| [`GeneralIBBDTermination.lean`](Papers/arxiv_2604_01018/GeneralIBBDTermination.lean) | §1.3, App. A | Decomposed IBBD cut validity, finite cutting-plane termination, non-vacuity witnesses |
| [`BooleanNetwork.lean`](Papers/arxiv_2604_01018/BooleanNetwork.lean) | §1.1–1.2, §2.1, §3.2 | Synchronous Boolean networks, controls, minimality cuts, periodic attractors, trap spaces |
| [`SACP.lean`](Papers/arxiv_2604_01018/SACP.lean) | §1.1–1.2 (`fig:example`) | `SACP(Tmax)`, `SACP(∞)`, `2 ^ |Gene|` sufficiency theorem, Figure 1 benchmark witness |
| [`CNFAugmentation.lean`](Papers/arxiv_2604_01018/CNFAugmentation.lean) | §2.1 (`sec:model`) | Disjunctive CNF encoding, auxiliary phenotype gene augmentation, feasibility/minimality equivalence |
| [`LLPModel.lean`](Papers/arxiv_2604_01018/LLPModel.lean) | §2.2, §3 | MILP variables (`LLPVars`) and constraint predicates for `LLP`, decomposed subproblems, and `ULP` |
| [`LLPCycleEquivalence.lean`](Papers/arxiv_2604_01018/LLPCycleEquivalence.lean) | §2.2 (`sec:model`) | Exactness of MILP encodings (`llp_literal_iff`, `llp_w_sum_and_wrap_iff`, `llp_ph_iff`) and cycle reconstruction |
| [`SubproblemExtension.lean`](Papers/arxiv_2604_01018/SubproblemExtension.lean) | §3 (`sec:benders-algorithm`) | Decomposed subproblem restriction (`restrictLLPVars`) and periodic extension (`extendLLPVars`) |
| [`BilevelModel.lean`](Papers/arxiv_2604_01018/BilevelModel.lean) | §2.2 (`sec:model`) | Characterization of `IsULPFeasible` via minimal controls and `toyTwoGeneCNF` / `figOneBooleanNetwork` witnesses |
| [`AttractorIndicators.lean`](Papers/arxiv_2604_01018/AttractorIndicators.lean) | §3.1, App. B.1 | Binary indicators (`α`, `β`, `k`), complementarity, and feasible-control attractor characterization |
| [`AttractorCut.lean`](Papers/arxiv_2604_01018/AttractorCut.lean) | §3, §3.1, App. B.2 | Exact Benders attractor cut (`AT cut`), cross-horizon validity, exclusivity monotonicity, `T = 1` reduction |
| [`TrapSpaceCut.lean`](Papers/arxiv_2604_01018/TrapSpaceCut.lean) | §3.2, App. B.3 | Control-preserving trap spaces, trap space Benders cut (`TS cut`), and subspace separation IP `S*(d)` |
| [`VerificationIP.lean`](Papers/arxiv_2604_01018/VerificationIP.lean) | App. D.2 | Maximum forbidden attractor length verification IP and exact minimal-period soundness |
| [`VerificationIPCompleteness.lean`](Papers/arxiv_2604_01018/VerificationIPCompleteness.lean) | App. D.2, §1.1 | Completeness and exact length-`k` characterization for the verification IP, plus `figOneBooleanNetwork` witnesses |
| [`CutStrength.lean`](Papers/arxiv_2604_01018/CutStrength.lean) | §3.2, App. B.4, App. C | Term-wise dominance `stronger_benders_cut` and 2-gene sharpness counterexample without the `β` condition |
| [`MasterAndCuts.lean`](Papers/arxiv_2604_01018/MasterAndCuts.lean) | §3, §3.3 | Master relaxation, binary no-good cut, `IsULPMinimalControl` vs `sacpMinimalControls` |
| [`IBBDStep.lean`](Papers/arxiv_2604_01018/IBBDStep.lean) | §3.3 (`alg:benders-algorithm`) | Single-step IBBD transition relation, candidate elimination, step invariants, and step-trace termination |
| [`BendersAlgorithm.lean`](Papers/arxiv_2604_01018/BendersAlgorithm.lean) | §3.3 (`alg:benders-algorithm`) | Executable `ibbdWhile`/`runIBBD`, total step bounds, completeness theorems, and finite-`Tmax` counterexample |
