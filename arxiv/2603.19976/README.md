# Constrained Nonnegative Gram Feasibility is $\exists\mathbb{R}$-Complete

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Angshul Majumdar, *"Constrained Nonnegative Gram Feasibility is $\exists\mathbb{R}$-Complete"* (`arXiv:2603.19976v1`, 2026), inside `namespace Papers.arxiv_2603_19976` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Incomplete Rank-Lifting Proof Sketch for Theorem `\label{thm:classification-fixed-r}`

- **Source location**: `05_consequences.tex`, Subsection 5.3, proof of Theorem `\label{thm:classification-fixed-r}` (lines 111–123).
- **Description**: The statement of Theorem `\label{thm:classification-fixed-r}` (for every fixed integer $r \ge 2$, constrained rank-$r$ nonnegative Gram feasibility is $\exists\mathbb{R}$-complete) is **true**, and Subsection 5.4 (`\label{lem:anchor-frame-rigidity}`, lines 125–373) supplies a rigorous proof by introducing $r$ anchor rows enforcing $W_{e_a e_b} = \delta_{ab}$. However, the proof given in Subsection 5.3 (lines 115–122) attempts to reduce constrained rank-$2$ nonnegative Gram feasibility to constrained rank-$r$ nonnegative Gram feasibility via the identity map $G \mapsto G$ on instances, invoking only Lemma `\label{lem:rank-lift}` (forward preservation of feasibility from rank $2$ to rank $r$). A many-one reduction requires both directions (`G.IsFeasibleInRank 2 ↔ G.IsFeasibleInRank r`), and the identity map is not a valid reduction when $r \ge 3$ because rank-$r$ feasibility does not imply rank-$2$ feasibility.
- **Counterexample**: Consider the $3 \times 3$ instance `gram3NotGram2Witness` specifying $W = I_3$ ($W_{ii} = 1$ for $i \in \{0, 1, 2\}$ and $W_{ij} = 0$ for $i \ne j$).
  - `gram3NotGram2Witness_feasibleInRank3` (`Papers/arxiv_2603_19976/Consequences.lean`): `gram3NotGram2Witness.IsFeasibleInRank 3` holds, witnessed by $H = I_3 \in \mathbb{R}_{\ge 0}^{3 \times 3}$.
  - `gram3NotGram2Witness_not_feasibleInRank2` (`Papers/arxiv_2603_19976/Consequences.lean`): `¬ gram3NotGram2Witness.IsFeasibleInRank 2` holds, because three mutually orthogonal unit vectors in $\mathbb{R}_{\ge 0}^2$ cannot exist (applying `anchor_rigidity` to rows $0, 1$ forces row $2$ to be orthogonal to both $(1,0)$ and $(0,1)$, contradicting $\|h_2\|^2 = 1$).
  - `not_iff_of_rank2_rank3` (`Papers/arxiv_2603_19976/Consequences.lean`): formalizes `¬ ∀ G : ConstrainedGramInstance, G.IsFeasibleInRank 2 ↔ G.IsFeasibleInRank 3`.
- **Resolution**: Theorem `\label{thm:classification-fixed-r}` is proved rigorously via the $r$-anchor frame construction of Subsection 5.4 (`reduceETRAMIToGramFixedR`, `reduceETRAMIToGramFixedR_isFeasible_iff`, `computableInPolyTime_reduceETRAMIToGramFixedR`, and `constrainedGramFeasFixedR_isERComplete` in `Papers/arxiv_2603_19976/Consequences.lean`, `ETRAMIGramPolyTime.lean`, and `Completeness.lean`).

## Source & Attribution

- **Title**: *Constrained Nonnegative Gram Feasibility is $\exists\mathbb{R}$-Complete*
- **Author(s)**: Angshul Majumdar
- **Copyright**: Copyright © 2026 Angshul Majumdar (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2603.19976> (`arXiv:2603.19976v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a matrix dimension $n \in \mathbb{N}$, a target rank $r \in \mathbb{N}$, a list of specified rational entries $W_{ij} = c$, and a list of rational affine relations $\sum_\ell \alpha_\ell W_{i_\ell j_\ell} = \beta$, the **constrained nonnegative Gram feasibility** problem asks whether there exists an entrywise nonnegative factor $H \in \mathbb{R}_{\ge 0}^{n \times r}$ whose Gram matrix $W = H H^\top$ satisfies every specified entry and every affine relation.

The formalization establishes the complete chain of results from the paper:

1. **$\exists\mathbb{R}$-Membership** (`Proposition \ref{prop:er-membership}`): For both fixed rank $r \in \mathbb{N}$ (`constrainedGramFeasLanguage_inER`) and input rank parameter $r$ (`constrainedGramFeasAnyRankLanguage_inER`), constrained nonnegative Gram feasibility reduces in polynomial time to existential polynomial feasibility (`etrLanguage`), placing the problem in $\exists\mathbb{R}$.
2. **Arithmetic Normal Form ($\textsc{ETR-AMI}$)** (`Definition \ref{def:etrami}`): Every system of integer polynomial equations and weak inequalities reduces in polynomial time (`reduceETRToETRAMI`, `computableInPolyTime_reduceETRToETRAMI`) to an equisatisfiable system (`reduceETRToETRAMI_isSatisfiable_iff`) over nonnegative real variables with constraints of the form $x_i = 1$, $x_i = x_j + x_k$, and $x_i = x_j x_k$, proving $\exists\mathbb{R}$-completeness of $\textsc{ETR-AMI}$ (`etrami_isERComplete`).
3. **Rank-$2$ Nonnegative Gram Geometry** (`Section 3`):
   - **Anchor rigidity** (`Lemma \ref{lem:anchor-rigidity}`, `anchor_rigidity`): Two nonnegative vectors $h_e, h_f \in \mathbb{R}_{\ge 0}^2$ with $\langle h_e, h_e\rangle = \langle h_f, h_f\rangle = 1$ and $\langle h_e, h_f\rangle = 0$ are the standard basis vectors $(1,0)$ and $(0,1)$ up to coordinate swap.
   - **Variable encoding & coordinate extraction** (`Lemma \ref{lem:variable-encoding}`, `Lemma \ref{lem:coordinate-extraction}`): Under normalized anchors $h_e = (1,0)$ and $h_f = (0,1)$, a nonnegative vector $h_i$ satisfies $\langle h_f, h_i\rangle = 1$ if and only if $h_i = (x_i, 1)$ with $x_i \ge 0$, in which case $\langle h_e, h_i\rangle = x_i$.
   - **Multiplication & arithmetic realization** (`Lemma \ref{lem:multiplication-identity}`, `Proposition \ref{prop:arithmetic-realization}`): $\langle h_j, h_k\rangle - \langle h_e, h_i\rangle = 1 \iff x_i = x_j x_k$, and $\langle h_e, h_j\rangle + \langle h_e, h_k\rangle - \langle h_e, h_i\rangle = 0 \iff x_i = x_j + x_k$.
4. **Polynomial-Time Reduction and Rank-$2$ Completeness** (`Section 4`):
   - `reduceETRAMIToGram2` constructs an $(m + 2)$-row rank-$2$ constrained Gram instance in polynomial time (`computableInPolyTime_reduceETRAMIToGram2`) with $m + 3$ specified entries and $k$ affine constraints (`reduceETRAMIToGram2_coeffs_bounded`, `Lemma \ref{lem:size}`), proving soundness (`reduceETRAMIToGram2_sound`, `Lemma \ref{lem:soundness}`), completeness (`reduceETRAMIToGram2_complete`, `Lemma \ref{lem:completeness}`), $\exists\mathbb{R}$-hardness (`constrainedGramFeas2_isERHard`, `Theorem \ref{thm:hardness}`), and $\exists\mathbb{R}$-completeness (`constrainedGramFeas2_isERComplete`, `Theorem \ref{thm:classification-r2}` & `Theorem \ref{thm:intro-main}`).
5. **Higher Fixed Ranks $r \ge 2$** (`Section 5`):
   - **Arithmetic representability** (`Corollary \ref{cor:arithmetic-representability}`, `arithmetic_representability`).
   - **Rank lifting** (`Lemma \ref{lem:rank-lift}`, `rank_lift`) and a counterexample showing that the converse of rank lifting does not hold (`gram3NotGram2Witness`, `not_iff_of_rank2_rank3`; see `## Formalization Notes`).
   - **Anchor frame rigidity** (`Lemma \ref{lem:anchor-frame-rigidity}`, `anchor_frame_rigidity`) and polynomial-time reduction `reduceETRAMIToGramFixedR` for every fixed $r \ge 2$, establishing $\exists\mathbb{R}$-hardness (`constrainedGramFeasFixedR_isERHard`, `Theorem \ref{thm:hardness-fixed-r}`) and $\exists\mathbb{R}$-completeness (`constrainedGramFeasFixedR_isERComplete`, `Theorem \ref{thm:classification-fixed-r}` & `Theorem \ref{thm:classification-fixed}`), as well as $\exists\mathbb{R}$-completeness for variable input rank (`constrainedGramFeasAnyRank_isERComplete`).

## Module Guide

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_19976/Defs.lean` | Sections 2, 3, 6 | `encodeBinaryNatToken`, `encodeSignedInt`, `encodeRatTokens`, `ETRInstance`, `etrLanguage`, `InER`, `IsERHard`, `IsERComplete`, `ETRAMIInstance`, `etramiLanguage`, `ConstrainedGramInstance`, `constrainedGramFeasLanguage`, `constrainedGramFeasAnyRankLanguage`, `UnconstrainedSymNMFInstance`, `ApproxSymNMFInstance` |
| `Papers/arxiv_2603_19976/Rank2Geometry.lean` | Section 3 (`\label{lem:anchor-rigidity}`–`\label{prop:arithmetic-realization}`) | `IsAnchorPair`, `anchor_rigidity`, `exists_normalized_anchors_of_rank2`, `IsVariableRow`, `variable_encoding`, `coordinate_extraction`, `multiplication_identity`, `arithmetic_realization` |
| `Papers/arxiv_2603_19976/Reduction.lean` | Sections 3 & 4 (`\label{prop:er-membership}`, `\label{lem:size}`–`\label{lem:completeness}`) | `reduceGramToETR`, `isFeasibleInRank_iff_reduceGramToETR`, `reduceETRAMIToGram2`, `reduceETRAMIToGram2_coeffs_bounded`, `reduceETRAMIToGram2_sound`, `reduceETRAMIToGram2_complete` |
| `Papers/arxiv_2603_19976/NormalForm.lean` | Section 2 | `RawAMIConstraint`, `RawBuilder`, `reduceETRToETRAMI` |
| `Papers/arxiv_2603_19976/NormalFormBounds.lean` | Section 2 | `RawBuilder.compileETR_bounded`, `numVars_reduceETRToETRAMI_le`, `constraints_length_reduceETRToETRAMI_le` |
| `Papers/arxiv_2603_19976/NormalFormProofs.lean` | Section 2 | `reduceETRToETRAMI_sound`, `reduceETRToETRAMI_complete`, `reduceETRToETRAMI_isSatisfiable_iff` |
| `Papers/arxiv_2603_19976/Consequences.lean` | Section 5 (`\label{cor:arithmetic-representability}`–`\label{thm:classification-fixed}`) | `arithmetic_representability`, `rank_lift`, `gram3NotGram2Witness`, `not_iff_of_rank2_rank3`, `IsAnchorFrame`, `anchor_frame_rigidity`, `reduceETRAMIToGramFixedR`, `reduceETRAMIToGramFixedR_isFeasible_iff` |
| `Papers/arxiv_2603_19976/TokenParsers.lean` | Sections 2, 3, 4, 5 | Prefix-free unary and 2-bit-delimited binary token decoding (`readUnaryToken`, `skipUnaryTokens`, `binaryTokenBitLen`, `stepBinaryToken`, `readBinaryTokenRaw`, `stepRatTokens`, `skipGramPairRats`) and polynomial-time computability combinators |
| `Papers/arxiv_2603_19976/ETRAMIGramPolyTime.lean` | Sections 4 & 5 | `computableInPolyTime_reduceETRAMIToGram2`, `computableInPolyTime_reduceETRAMIToGramFixedR` |
| `Papers/arxiv_2603_19976/GramMembershipPolyTime.lean` | Section 3 | `reduceGramToETRLinear`, `isFeasibleInRank_iff_reduceGramToETRLinear`, `computableInPolyTime_reduceGramToETRLinear` |
| `Papers/arxiv_2603_19976/GramMembershipBridge.lean` | Section 3 | `constrainedGramFeasAnyRankLanguage_inER`, `constrainedGramFeasLanguage_inER` |
| `Papers/arxiv_2603_19976/ETRPolyTime.lean` | Section 2 | Five-slot machine state `packState5`, `natConstBits`, `compileMonomialBits`, `skipPolyMonomialBits` |
| `Papers/arxiv_2603_19976/ETRCompilerPolyTime.lean` | Section 2 | `compilePolyExprBits`, `compilePolyExprBits_spec`, `compilePolyExprBits_computableInPolyTime` |
| `Papers/arxiv_2603_19976/ETRProgramPolyTime.lean` | Section 2 | `compileEqLoopBits`, `compileGeLoopBits`, `compileETRBits`, `computableInPolyTime_reduceETRToETRAMI` |
| `Papers/arxiv_2603_19976/Completeness.lean` | Sections 1, 2, 4, 5 | `etrami_isERHard`, `etrami_isERComplete`, `constrainedGramFeas2_isERHard`, `constrainedGramFeas2_isERComplete`, `constrainedGramFeasFixedR_isERHard`, `constrainedGramFeasFixedR_isERComplete`, `constrainedGramFeasAnyRank_isERComplete` |
