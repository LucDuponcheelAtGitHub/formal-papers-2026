# A-IC3: Learning-Guided Adaptive Inductive Generalization for Hardware Model Checking

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical structures, equations, and soundness,
monotonicity, and linear-algebraic properties from Xiaofeng Zhou, Guangyu Hu, Hongce Zhang,
and Wei Zhang, *"A-IC3: Learning-Guided Adaptive Inductive Generalization for Hardware Model
Checking"* (`arXiv:2604.21688`, `main.tex`).

## Source & Attribution

- **Title**: *A-IC3: Learning-Guided Adaptive Inductive Generalization for Hardware Model Checking*
- **Author(s)**: Xiaofeng Zhou, Guangyu Hu, Hongce Zhang, Wei Zhang
- **Copyright**: Copyright © 2026 Xiaofeng Zhou, Guangyu Hu, Hongce Zhang, Wei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21688 (`arXiv:2604.21688`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source preprint (`arXiv:2604.21688`) is an applied hardware model checking paper without
formal theorem/proof environments: it presents the Boolean transition system and IC3/PDR frame
formulation (§2.1–§2.2), the proof-aware contextual multi-armed bandit and PA-LinUCB update
equations (§3.2–§3.3), the push-aware reward and bonus event design (§3.4), the 7-arm static
and piecewise dynamic CTG/EXCTG strategy configurations (§4.1–§4.2), and an empirical
evaluation on 914 HWMCC benchmark instances in `rIC3` (§4.3).

This formalization faithfully translates every compiled mathematical definition, display
equation, table, and prose mathematical claim in §§2–4 of `main.tex`
into Lean 4 under `namespace Papers.arxiv_2604_21688` and proves their soundness, convergence,
linear-algebraic, reward-bounding, and strategy-dominance properties unconditionally under
standard Lean axioms. Empirical benchmark tables, scatter plots, cactus plots, and solver
runtime measurements in §4.3 are outside the scope of formal proof.

## Architecture & Source Correspondence

All declarations live in `namespace Papers.arxiv_2604_21688` across the four modules below.

| Module | Source reference (`main.tex`) | Main definitions & proved results |
| :--- | :--- | :--- |
| `Papers/arxiv_2604_21688/TransitionSystem.lean` | §2.1–§2.2 (`L204–L308`), Eqs. (1)–(2) (`eq:inv`, `eq:frames`) | `BoolTransitionSystem`, `Cube`, `Frame`, `clause_eval_negate_cube`, `IsInductiveInvariant`, `isInductiveInvariant_sound`, `exists_inductiveInvariant_iff_isSafe`, `IsIC3FrameSeq`, `ic3FrameSeq_overapprox_reachableWithin`, `ic3FrameSeq_inductiveInvariant_of_equiv`, `literalEq2_not_sound`, `IsGeneralization`, `generalization_excludes_cti`, `addClauseUpTo_preserves_ic3FrameSeq`, `pushClauseAt_preserves_ic3FrameSeq`, `ic3FrameSeq_exists_adjacent_equiv` |
| `Papers/arxiv_2604_21688/PALinUCB.lean` | §3.2–§3.3 (`L363–L480`), Eqs. (3)–(7) (`eq:pa_linucb`) | `ProofContext`, `ProofContext.toVec`, `ProofContext.ofRaw`, `ArmState`, `PALinUCBAgent`, `ArmState.init_posDef`, `ArmState.update_posDef`, `ArmState.quadForm_nonneg`, `ArmState.sherman_morrison_update_inv`, `ArmState.update_quadForm_eq`, `ArmState.update_quadForm_le`, `ArmState.update_quadForm_self`, `ArmState.det_update_eq`, `ArmState.ellipticalPotential_eq_log_det_ratio`, `ArmState.ridgeLoss_min`, `ArmState.ucbScore_ge_true_of_ellipsoid`, `PALinUCBAgent.selectArm_spec` |
| `Papers/arxiv_2604_21688/RewardAndArms.lean` | §3.4 (`L482–L533`), Eqs. (8)–(9) (`eq:Rb`, `eq:reward`), Table 1 (`tab:bonus`); §4.1–§4.2 (`L561–L686`), Table 2 (`tab:arms-both`), Eqs. (10)–(12) (`eq:dyn-balanced`, `eq:dyn-aggr`, `eq:dyn-cons`) | `BonusEvent`, `BonusWeights`, `paperBonusWeights`, `bonusReward`, `Table1Event`, `table1Event_ideal_over_disjoint`, `table1Event_front_implies_high`, `bonusReward_bounds`, `bonusReward_bounds_sharp`, `paperBonusWeights_bounds`, `bonusReward_ideal_vs_over_gap`, `sizeReductionQuality_strictAnti`, `pushQuality_mem_Ioc`, `totalReward`, `CTGParams`, `AIC3Arm`, `dynConservative_mono`, `dynBalanced_mono`, `dynAggressive_mono`, `dynConservative_le_dynBalanced`, `dynBalanced_le_dynAggressive` |
| `Papers/arxiv_2604_21688/AIC3Integration.lean` | §3.1–§3.4 (`L341–L533`), integrated blocking / `PushClause` / PA-LinUCB loop | `AIC3State`, `IsAIC3Sound`, `GeneralizationStep`, `ValidGeneralizationStep`, `aic3Step`, `aic3Run`, `aic3Step_preserves_soundness`, `aic3Step_blocks_cti`, `aic3Run_preserves_soundness`, `aic3_certifies_safety_of_equiv`, `aic3_finite_state_safety`, `hardware3BitCircuit`, `hardware3BitSafe_not_inductive`, `hardware3BitCircuit_witness` |

## Upstream Library Reuse

- **`Cslib`**: `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `MTr`, `CanReach`,
  `TrInv`, `mtrInv_of_trInv`) for transition-system reachability and invariance.
- **`CslibFrontier`**: `CslibFrontier.Logics.Propositional.CNF`
  (`Cslib.Logic.PL.{Literal, Clause, CNF}`, `eval`, `Std.Sat.Literal.negate`) for Boolean
  literals, clauses, cubes, and CNF frames.
- **`PaperLib`**: `PaperLib.LinearAlgebra.Matrix.Woodbury` (`Matrix.sherman_morrison_inv`,
  `Matrix.det_add_vecMulVec`) for the PA-LinUCB rank-1 inverse covariance and matrix
  determinant updates.
- **`Mathlib`**: `Mathlib.LinearAlgebra.Matrix.PosDef` (`Matrix.PosDef`, `PosSemidef`,
  `PosDef.inv`, `PosDef.det_pos`, `PosDef.add_posSemidef`), `Mathlib.Algebra.Order.Round`,
  and `Mathlib.Analysis.SpecialFunctions.Pow.Real`.

## Formalization Notes

1. **Equation (2) initial-frame implication (`main.tex:241, 245`, `arXiv:2604.21688`):**
   Line 241 states that $F_0$ is initialized to $I(V)$, whereas the first line of Equation (2)
   (`main.tex:245`) prints the single direction $F_0(V) \to I(V)$. Both directions are
   mathematically significant in IC3: $I(V) \to F_0(V)$ is needed for reachable-state
   over-approximation and adjacent-frame inductive invariant certification, while
   $F_0(V) \to I(V)$ is needed to preserve $F_0 \to F_1$ when blocking adds a clause
   satisfying $I \to c$ to $F_1, \dots, F_k$. Accordingly, `IsIC3FrameSeq` adopts the standing
   initialization $F_0(V) \leftrightarrow I(V)$. Theorem
   `Papers.arxiv_2604_21688.literalEq2_not_sound` verifies on a concrete 2-bit system that
   reading Equation (2) with $F_0(V) \to I(V)$ alone (without $I(V) \to F_0(V)$) does not
   certify safety even when $F_0 \equiv F_1$.
2. **Proof-aware context vector coordinates and normalizations (`main.tex:378-397`):**
   Lines 378–395 define four local features ($\hat{x}_d, \hat{x}_c, \hat{x}_a, \hat{x}_q$) and
   three global features ($\hat{x}_{cf}, \hat{x}_s, \hat{x}_{qr}$), together with the bias term
   $b = 1.0$ (`main.tex:397, 408`). Although the earlier staged `main.tex:397` summary line
   writes $\mathbf{x}_t \in \mathbb{R}^7$ omitting $\hat{x}_a$ from the tuple, the complete
   proof-aware context vector is the 8-dimensional vector
   $\mathbf{x}_t = [\hat{x}_d, \hat{x}_c, \hat{x}_q, \hat{x}_{cf}, \hat{x}_s, \hat{x}_{qr}, \hat{x}_a, b] \in \mathbb{R}^8$
   (incorporating $\hat{x}_a$ from `main.tex:378-379` as reflected in the full 8-feature
   specification). `ProofContext` includes all 8 coordinates (with `normActivity` for
   $\hat{x}_a$), `ProofContext.toVec` maps `ProofContext` to `Fin 8 → ℝ` in that exact
   coordinate order, `AIC3State.agent` uses `PALinUCBAgent Arm (Fin 8)`, and
   `ProofContext.ofRaw` applies the explicit global normalizations
   ($\hat{x}_{cf} = \text{frame}/\text{frontier}$ and $\hat{x}_s = \text{clauses}/100$).
3. **Reward prose formulas (`main.tex:489-490, 563`):**
   Size reduction quality $R_s$ (`main.tex:489`) and push quality $R_p$ (`main.tex:490`) are
   described in prose without display equations; moreover, line 490 describes the unpushed
   fallback $R_p = p_p$ as a constant penalty while line 563 lists $p_p = 0.1 > 0$.
   `sizeReductionQuality` scales negative size changes by $\beta > 1$ (matching `main.tex:489`),
   and `pushQuality` is parameterized by `pFail : ℝ` so both the literal constant
   `paperPushPenalty = 0.1` and negated-penalty conventions are cleanly represented.
4. **PA-LinUCB initialization and omitted pseudocode (`main.tex:206, 257, 456-479`):**
   The staged TeX source (`main.tex`) comments out `\input{algorithm/alg_ic3_simple}` and omits
   the `alg:mab_ic3` pseudocode display block, and §3.3 does not explicitly write the initial
   regularization matrix $\mathbf{A}_a = \lambda I_d$, $\mathbf{b}_a = 0$. `ArmState.init` and
   `PALinUCBAgent.init` parameterize by any ridge regularization $\lambda > 0$, and `aic3Step` /
   `aic3Run` formalize the abstract blocking, intermediate `PushClause`, argmax arm selection,
   and rank-1 bandit update loop described in §§2.1, 3.1, and 3.3.
