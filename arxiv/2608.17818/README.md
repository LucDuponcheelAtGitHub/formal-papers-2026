# Integer Quadratic Programming is $\mathrm{W}[1]$-Hard Parameterized by the Number of Variables

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Anton Herrmann
- **Source**: `arXiv:2608.17818v1` (https://arxiv.org/abs/2608.17818)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)

## Scope and Formalization Summary

This directory contains a complete, `sorry`-free Lean 4 formalization of Anton Herrmann,
*Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of Variables*
(`arXiv:2608.17818v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no additional axioms.

The formalization covers all definitions, geometric secant/tangent constructions (including
Figure 1), lemmas, and the main theorem of the paper:

1. **Integer Linear Programming, Integer Quadratic Programming, and Parameterized Complexity**:
   - Integer Linear Programming (`Papers.arxiv_2608_17818.ILPInstance`) and Integer Quadratic
     Programming (`Papers.arxiv_2608_17818.IQPInstance`,
     `Papers.arxiv_2608_17818.IQPDecisionInstance`) over integer vectors
     $x \in \mathbb{Z}^n$ (`Fin n → ℤ`) with symmetric quadratic form matrix
     $Q \in \mathbb{Z}^{n \times n}$ (`Matrix.IsSymm`), constraint matrix
     $A \in \mathbb{Z}^{m \times n}$, linear objective vector $c \in \mathbb{Z}^n$, right-hand side
     $b \in \mathbb{Z}^m$, and decision threshold $d \in \mathbb{Z}$.
   - Maximum coefficient magnitude $\alpha = \max(\max_{i,j} |Q_{ij}|, \max_{i,j} |A_{ij}|)$
     (`IQPInstance.maxCoeffAbs`), separable concave objective structure
     (`IQPInstance.IsSeparableConcave`), canonical embedding of ILP into IQP (`ILPInstance.toIQP`),
     and an injective self-delimiting base-2 binary list encoding (`encodeIntToken`,
     `encodeIQPDecision`, `encIQPDecision`, `encodeIQPDecision_injective`).
   - Fixed-parameter tractable time $f(k) \cdot |x|^{O(1)}$ on multi-stack Turing machines
     (`Papers.arxiv_2608_17818.ComputableInFPTTime`, `Papers.arxiv_2608_17818.IsFPT`),
     parameterized many-one reductions (`Papers.arxiv_2608_17818.ParameterizedReduction`),
     and $\mathrm{W}[1]$-hardness (`Papers.arxiv_2608_17818.IsW1Hard`, defined as
     `Cslib.Complexity.WHard 1` via weighted satisfiability `Cslib.Complexity.WCS 1 d` of
     weft-1 bounded-depth circuits and `Cslib.Complexity.IndependentSet_wHard`, with
     `independentSetLanguage_isW1Hard`, `IsW1Hard.of_parameterizedReduction`,
     `IsW1Hard.of_polyTimeReduction`, and `IsW1Hard.not_isFPT`).

2. **Choice Constraints, Claims 1 and 2, Figure 1, and Lemma 1**:
   - Secant lines $h_r(x) = (2r + 1)x - r(r + 1)$ (`Papers.arxiv_2608_17818.secantFun`),
     including the Figure 1 intersection identities of
     $h_1(x) = 3x - 2$ and $h_2(x) = 5x - 6$ with $y = x^2$ at $(1, 1)$, $(2, 4)$, and $(3, 9)$
     (`Papers.arxiv_2608_17818.secantFun_one`, `Papers.arxiv_2608_17818.secantFun_two`,
     `Papers.arxiv_2608_17818.secantFun_fig1_intersections`).
   - **Claim 1** (`Papers.arxiv_2608_17818.sq_le_of_choiceConstraints`), **Claim 2**
     (`Papers.arxiv_2608_17818.choiceConstraints_of_sq`), and
     **Lemma 1** (`Papers.arxiv_2608_17818.indepSetIQPObj_nonneg_of_choiceConstraints`,
     `Papers.arxiv_2608_17818.indepSetIQPObj_eq_zero_iff_sq`,
     `Papers.arxiv_2608_17818.indepSetIQPObj_le_zero_iff_sq`,
     `Papers.arxiv_2608_17818.isLeast_indepSetIQPObj`,
     `Papers.arxiv_2608_17818.isLeast_indepSetIQPObj_iff`,
     `Papers.arxiv_2608_17818.isLeast_indepSetIQPObj_of_pos`): for any integer solution
     satisfying the choice constraints $1 \le x_i \le n$ and $y_i \ge h_r(x_i)$ for all
     $r \in \{1, \ldots, n\}$, one has $y_i \ge x_i^2$ for all $i$, so the objective
     $f(x, y) = \sum_{i=1}^k (y_i - x_i^2)$ has minimum value $0$ whenever $k = 0$ or $n \ge 1$
     and attains value $\le 0$ if and only if $(x_i, y_i) = (t_i, t_i^2)$ with $t_i \in [1, n]$
     for every $i \in \{1, \ldots, k\}$.

3. **Independent Set Constraints (3) and (4) and Theorem 1**:
   - Tangent lines $\phi_v(x, y) = 2vx - y$ (`Papers.arxiv_2608_17818.tangentFun`) satisfying
     $\phi_v(t, t^2) = v^2 - (t - v)^2 \le v^2$ with equality if and only if $t = v$ and strict
     integer gap $\phi_v(t, t^2) \le v^2 - 1$ for $t \ne v$ (`tangentFun_sq_le_sub_one_iff`).
   - **Constraint (3)**
     (`Papers.arxiv_2608_17818.satisfiesIdentityConstraints_sq_iff_injective`):
     when $y_i = x_i^2$, the constraints $\phi_v(x_i, y_i) + \phi_v(x_j, y_j) \le 2v^2 - 1$ hold
     for all $i \ne j$ and $v \in [1, n]$ if and only if $i \mapsto x_i$ is injective.
   - **Constraint (4)**
     (`Papers.arxiv_2608_17818.satisfiesEdgeConstraints_sq_iff_not_adj`):
     when $y_i = x_i^2$, the constraints $\phi_u(x_i, y_i) + \phi_v(x_j, y_j) \le v^2 + u^2 - 1$
     hold for all $i \ne j$ and adjacent $\{u, v\} \in E(G)$ if and only if no two selected
     vertices ($i \ne j$) are adjacent.
   - **Theorem 1** (`Papers.arxiv_2608_17818.iqpDecisionLanguage_isW1Hard`): the
     polynomial-time parameterized reduction `cslibIndepSetToIQPDecision` (factoring through
     `indepSetToIQPDecision`) maps an Independent Set instance $(G, k)$ to an equivalent Integer
     Quadratic Programming decision instance (encoded in base-2 binary via `encIQPDecision`) with
     at most $2k$ variables, $O(k^2 n^2)$ linear inequalities (where $n = |V(G)|$), separable
     concave objective, and coefficient magnitudes of order $O(n^2)$, establishing that Integer
     Quadratic Programming is $\mathrm{W}[1]$-hard (`Cslib.Complexity.WHard 1`) parameterized by
     the number of variables.
   - Conditional non-FPT implications under $\mathrm{W}[1] \ne \mathrm{FPT}$ are formalized in
     `Papers.arxiv_2608_17818.iqpDecisionLanguage_not_fpt_of_w1_ne_fpt`,
     `Papers.arxiv_2608_17818.iqpDecisionLanguage_not_fpt_of_not_fpt_independentSet`, and
     `Papers.arxiv_2608_17818.iqpDecisionLanguage_not_isFPT_of_not_isFPT_independentSet`
     with the complexity assumptions supplied as explicit hypotheses.

## Formalization Notes

- **Base-2 binary IQP encoding**: Matrix, vector, and dimension entries of `IQPDecisionInstance`
  are serialized in self-delimiting sign-magnitude base-2 binary (`encodeIntToken`, defined as
  `Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encIntBin z)` of bit-length
  `2 * z.natAbs.size + 3`), matching standard binary bit-length complexity of ILP/IQP in
  Section 1 of the paper.
- **Weft-1 circuit $\mathrm{W}[1]$-hardness and FPT conventions**: `IsW1Hard` is defined directly
  as `Cslib.Complexity.WHard 1` (every language in $\mathrm{W}[1]$, characterized via weighted
  satisfiability `WCS 1 d` of weft-1 bounded-depth circuits, FPT-reduces to the target problem),
  and Theorem 1 reduces from `Cslib.Complexity.IndependentSet` via
  `Cslib.Complexity.IndependentSet_wHard`. Note that `Cslib.Complexity.FPT` allows arbitrary
  parameter functions $f : \mathbb{N} \to \mathbb{N}$ (Downey–Fellows uniform FPT), whereas
  `IsFPT` (`Computability.InFPT`) enforces computable $f$ and $g$ (matching Section 1 of the
  paper); conditional non-FPT results are provided for both formulations.
- **Lemma 1 empty-graph boundary case ($n = 0$, $k \ge 1$)**: Lemma 1 in Section 2 implicitly
  assumes the vertex set $V(G) = [n]$ is nonempty ($n \ge 1$) or $k = 0$. When $n = 0$ and
  $k \ge 1$, Constraint (1) ($1 \le x_i \le 0$) is unsatisfiable so the feasible set is empty
  and $0$ is not its minimum (`not_isLeast_indepSetIQPObj_zero_of_pos`). We formalize the sharp
  characterization `k = 0 ∨ 1 ≤ n` (`isLeast_indepSetIQPObj`, `isLeast_indepSetIQPObj_iff`) and
  retain `isLeast_indepSetIQPObj_of_pos` (`1 ≤ n`) as a corollary.

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: ILP, IQP, Base-2 Binary Encoding, and Parameterized Complexity | `Papers/arxiv_2608_17818/Defs.lean` | `ILPInstance`, `IQPInstance`, `IQPDecisionInstance`, `iqpDecisionLanguage`, `encodeIntToken`, `encodeIQPDecision`, `encIQPDecision`, `ComputableInFPTTime`, `IsFPT`, `ParameterizedReduction`, `IsW1Hard`, `independentSetLanguage_isW1Hard`, `IsW1Hard.of_parameterizedReduction`, `IsW1Hard.not_isFPT` |
| Section 2 & Figure 1: Choice Constraints, Claims 1 & 2, and Lemma 1 | `Papers/arxiv_2608_17818/ChoiceConstraints.lean` | `indepSetIQPObj`, `secantFun`, `secantFun_fig1_intersections`, `SatisfiesChoiceConstraints`, `sq_le_of_choiceConstraints`, `choiceConstraints_of_sq`, `indepSetIQPObj_nonneg_of_choiceConstraints`, `indepSetIQPObj_eq_zero_iff_sq`, `indepSetIQPObj_le_zero_iff_sq`, `isLeast_indepSetIQPObj`, `isLeast_indepSetIQPObj_iff`, `isLeast_indepSetIQPObj_of_pos`, `not_isLeast_indepSetIQPObj_zero_of_pos` |
| Section 2: Independent Set Constraints (3) & (4) and Assembled IQP Reduction | `Papers/arxiv_2608_17818/Reduction.lean` | `tangentFun`, `SatisfiesIdentityConstraints`, `satisfiesIdentityConstraints_sq_iff_injective`, `SatisfiesEdgeConstraints`, `satisfiesEdgeConstraints_sq_iff_not_adj`, `indepSetToIQP`, `indepSetToIQPDecision`, `indepSetToIQP_isSeparableConcave`, `indepSetToIQP_maxCoeffAbs_le`, `indepSetToIQP_natAbs_b_le`, `exists_isNIndepSet_iff_attainsMinLe_zero`, `indepSetToIQPDecision_mem_iff` |
| Section 2: Polynomial-Time Computability, Theorem 1 ($\mathrm{W}[1]$-Hardness), and Concrete Witnesses | `Papers/arxiv_2608_17818/Hardness.lean` | `computableInPolyTime_indepSetToIQPDecision`, `polyTimeManyOneReducible_independentSet_iqpDecision`, `parameterizedReduction_independentSet_iqpDecision`, `cslibIndepSetToIQPDecision`, `parameterizedReduction_cslibIndependentSet_iqpDecision`, `iqpDecisionLanguage_isW1Hard`, `iqpDecisionLanguage_not_fpt_of_w1_ne_fpt`, `iqpDecisionLanguage_not_fpt_of_not_fpt_independentSet`, `iqpDecisionLanguage_not_isFPT_of_not_isFPT_independentSet`, `indepSetToIQPDecision_yesWitness_mem`, `indepSetToIQPDecision_noWitness_not_mem` |

## Source & Attribution

- **Title**: *Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of Variables*
- **Author**: Anton Herrmann
- **Source**: https://arxiv.org/abs/2608.17818 (`arXiv:2608.17818v1`)
- **Copyright**: Copyright © 2026 Anton Herrmann, retained under the Creative Commons Attribution 4.0 International license (`CC BY 4.0`).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary at https://creativecommons.org/licenses/by/4.0/ and full legal code at https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties**: The original work and this adaptation are provided on an "as-is" and "as-available" basis without representations or warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_17818/` and `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2608.17818v1` by translating its mathematical definitions, constructions, lemmas, and proofs into Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or may be construed as permission to assert or imply that Anton Herrmann or any other party is connected with, sponsors, endorses, or grants official status to this adaptation.
