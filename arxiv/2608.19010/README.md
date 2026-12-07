# Robust Stabilization of Discrete-Time Linear Systems Requires Nonlinear Dynamic Feedback

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amir Shakouri, Marieke Heidema, and Henk J. van Waarde,
*Robust Stabilization of Discrete-Time Linear Systems Requires Nonlinear Dynamic Feedback*
(`arXiv:2608.19010`).

All declarations in `Papers/arxiv_2608_19010/` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and isolated inside
`namespace Papers.arxiv_2608_19010`.

## Formalization Notes

During the Lean 4 formalization of Amir Shakouri, Marieke Heidema, and Henk J. van Waarde,
*Robust Stabilization of Discrete-Time Linear Systems Requires Nonlinear Dynamic Feedback*
(`arXiv:2608.19010`), three minor statement/proof discrepancies were identified in the compiled
source files and resolved with formal witnesses.

### 1. Dimension of the Augmented Closed-Loop Matrix in the Trace Argument (`fundamental_limitations.tex:125–130`)

* **Source location**: `fundamental_limitations.tex`, lines 125–130
  (proof of `\label{thm: dynamic linear}`).
* **Note**: For a stabilizable pair $(\hat{A}, \hat{B}) \in \Sigma_{\mathrm{stab}}$ with
  $\mathrm{tr}(\hat{A}) > 2n$ and $\Sigma_{\mathrm{pk}} = \{(0, \hat{B}), (\hat{A}, \hat{B})\}$,
  the augmented closed-loop matrix
  $$F(A, B) = \begin{bmatrix} A + B N & B M \\ L & K \end{bmatrix}$$
  has size $(n + p) \times (n + p)$ rather than $n \times n$ (line 128 also writes
  $z_0 \in \mathbb{R}^n$ in place of $\mathbb{R}^p$, and line 76 writes
  $g : \mathbb{R}^n \to \mathbb{R}^n$ in place of $\mathbb{R}^m$). Thus all eigenvalues of $F$
  lying in the closed unit disk implies $|\mathrm{tr}(F)| \le n + p$ rather than
  $|\mathrm{tr}(F)| \le n$.
* **Formal witness and resolution (`Papers/arxiv_2608_19010/FundamentalLimitations.lean`)**:
  * `exists_isSchurStable_linearDynamic_twoPoint_trace_gt_two` constructs $n = m = 1$,
    $\hat{A} = [3]$, $\hat{B} = [1]$ ($\mathrm{tr}(\hat{A}) = 3 > 2n$) and a $p = 2$ linear
    dynamic controller $(K, L, M, N)$ for which both $F(0, \hat{B})$ and $F(\hat{A}, \hat{B})$
    are Schur stable (yielding pointwise convergence $x(t, x_0, z_0) \to 0$ and bounded
    controller states on $\{(0, \hat{B}), (\hat{A}, \hat{B})\}$) while
    $|\mathrm{tr}(F(0, \hat{B}))| = |\mathrm{tr}(F(\hat{A}, \hat{B}))| = 3/2 > 1 = n$.
  * Under uniform-in-$z_0$ partial Lyapunov stability (`problem_statement.tex:47–53`), setting $x_0 = 0$ forces $B M = 0$
    (`mul_eq_zero_of_isPartiallyLyapunovStable_linearDynamic`), reducing the plant dynamics to
    static linear feedback (`not_enablesLinearDynamicRobustStabilization_twoPoint_trace_gt_two`).
  * Even without uniform-in-$z_0$ partial Lyapunov stability, `\label{thm: dynamic linear}` holds
    unconditionally for all $n, m \ge 1$ via the three-point compact witness set
    `linearDynamicWitnessSet`
    (`exists_isCompact_subset_not_enablesLinearDynamicRobustStabilization` and
    `not_exists_tendsto_and_bounded_linearDynamicWitnessSet`).

### 2. Rate-Parameter Interval Boundary $\alpha \in [0, 1)$ vs. $\alpha \in (0, 1]$ (`main_results.tex:89`, `design.tex:47`)

* **Source location**: `main_results.tex`, line 89, and `design.tex`, line 47.
* **Note**: Both statements write $\alpha \in [0, 1)$, whereas the surrounding feedback
  construction (`main_results.tex:49`), covering lemma (`main_results.tex:34`), main equivalence
  (`main_results.tex:12, 223`), compact Loewner normalization (`quadratic_stabilization.tex:90`), and Appendix D proof (`appendix.tex:140, 198`) all use
  $\alpha \in (0, 1]$. At $\alpha = 0$, the decay-rate condition $\eta \in [0, \alpha) = [0, 0)$ in
  `\label{(P4)}` (`problem_statement.tex:63`) is uninhabited (`not_hasAlphaExpDecayOn_zero` in
  `Papers/arxiv_2608_19010/DynamicFeedback.lean`), and for $n > 0$, $\Sigma_{\mathrm{stab}}(0) =
  \emptyset$.
* **Formal resolution**: Both theorems are formalized on the matching interval $\alpha \in (0, 1]$
  (`hasBoundedCtrlStateOn_and_hasAlphaExpDecayOn_switching` in
  `Papers/arxiv_2608_19010/DynamicFeedback.lean` and
  `isAlphaQuadraticallyStabilizable_polytopicSystemSet_iff_vertex_lmi` in
  `Papers/arxiv_2608_19010/PolytopicCovering.lean`).

### 3. Deadbeat Decay-Rate Formula at $\alpha = 1$ and $P_i = I$ (`appendix.tex:195–199`)

* **Source location**: `appendix.tex`, lines 195–199
  (proof of `\label{th:dynamic_cont}`).
* **Note**: Setting $\lambda_{\max} \coloneqq \max_i \lambda_{\max}(P_i)$ and
  $\eta = \sqrt{\alpha^2 - 1 / \lambda_{\max}}$ allows $\eta = 0$ when $\alpha = 1$ and
  $P_i = I$ (which satisfies `\label{lem:finite covering quadratic stab sets}` for
  deadbeat-stabilizable systems). Because falsification steps $t = T_j$ contribute factors of
  $\kappa$ without $\eta$, $\|x(1)\|$ can be positive while $c \eta^1 \|x(0)\| = 0$.
* **Formal witness and resolution (`Papers/arxiv_2608_19010/DynamicFeedback.lean`)**:
  * `exists_switching_norm_pos_at_deadbeat_formula` exhibits a two-mode scalar instance ($n = m = 1$,
    $q = 2$, $\alpha = 1$, $P_0 = P_1 = I_1$) with $\|x(1)\| = 2 > 0$ and
    $c \sqrt{1^2 - 1 / \|P_0\|} \|x(0)\| = 0$ for every $c \in \mathbb{R}$.
  * Replacing $\lambda_{\max}$ by $M_P = \max(1 / \alpha^2 + 1, \max_i \|P_i\|) > 1 / \alpha^2$
    guarantees $\eta = \sqrt{\alpha^2 - 1 / M_P} \in (0, \alpha)$ for all $\alpha \in (0, 1]$,
    completing the proof of `hasBoundedCtrlStateOn_and_hasAlphaExpDecayOn_switching`.

## Source & Attribution

- **Title**: *Robust stabilization of discrete-time linear systems requires nonlinear dynamic feedback*
- **Author(s)**: Amir Shakouri, Marieke Heidema, Henk J. van Waarde
- **Copyright**: Copyright © 2026 Amir Shakouri, Marieke Heidema, Henk J. van Waarde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19010 (`arXiv:2608.19010v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled sections of `arXiv:2608.19010` (`root.tex` through
`appendix.tex`), stated on canonical Euclidean state spaces `EuclideanSpace ℝ (Fin n)` and real
matrix-pair spaces `Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ`:

1. **Problem formulation & partial Lyapunov stability (`Papers/arxiv_2608_19010/Defs.lean`)**:
   spectral-norm matrix-pair balls $\mathcal{B}_r(A_0, B_0)$ under the Euclidean ($\ell^2$)
   operator norm, partial and full-state discrete-time Lyapunov stability, closed-loop dynamic
   state-feedback interconnection, robust stabilization, and robust $\alpha$-exponential
   stabilization.
2. **Open-disk $\alpha$-stabilizability & quadratic stabilization (`Papers/arxiv_2608_19010/QuadraticStabilization.lean`)**:
   the $\alpha$-stabilizable set $\Sigma_{\mathrm{stab}}(\alpha)$, equivalence with the complex
   Popov–Belevitch–Hautus pencil rank condition and scaled discrete Stein–Lyapunov inequality,
   $\alpha$-quadratic stabilizability, uniform Loewner normalization $P \ge I$,
   $\alpha^2 P - (A + B K)^\top P (A + B K) \ge I$ on compact sets, smallest singular value bound
   for shifted nilpotent matrices, and properties of the radius of $\alpha$-quadratic
   stabilizability $\rho_\alpha(\hat{A}, \hat{B})$.
3. **Nonlinear switching dynamic state-feedback (`Papers/arxiv_2608_19010/DynamicFeedback.lean`)**:
   finite Loewner-normalized covering of compact sets $\Sigma_{\mathrm{pk}} \subseteq
   \Sigma_{\mathrm{stab}}(\alpha)$, the two-state ($p = 2$) cyclic switching dynamic feedback law,
   uniform controller boundedness and $\alpha$-exponential plant decay, and necessary and
   sufficient conditions for robust stabilization and robust $\alpha$-exponential stabilization.
4. **Fundamental limitations (`Papers/arxiv_2608_19010/FundamentalLimitations.lean`)**:
   explicit compact subsets of $\Sigma_{\mathrm{stab}}$ proving that neither nonlinear static
   state-feedback nor linear dynamic state-feedback suffices in general for robust stabilization,
   together with a two-point trace-bound analysis.
5. **Polytopic set covering (`Papers/arxiv_2608_19010/PolytopicCovering.lean`)**:
   affine polytopic uncertainty sets, $3 \times 3$ block vertex linear matrix inequality
   characterization of $\alpha$-quadratic stabilizability, and correctness and finite termination
   of the adaptive hyper-rectangle bisection covering algorithm.
6. **Numerical example (`Papers/arxiv_2608_19010/Examples.lean`)**:
   six-state, two-input forward-Euler discretized two-wheeled inverted pendulum mobile platform
   with five-parameter $\pm 5\%$ uncertainty, Popov–Belevitch–Hautus verification of
   $0.9$-stabilizability across the uncertainty polytope, and robust $0.9$-exponential
   stabilization.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_19010.lean` | Umbrella export | Re-exports all six formalization modules |
| `Papers/arxiv_2608_19010/Defs.lean` | Sections II–III (`Preliminaries.tex`, `problem_statement.tex`) | `matrixPairBall`, `IsPartiallyLyapunovStable`, `IsPartiallyGloballyAsymptoticallyStable`, `EnablesRobustStabilization`, `EnablesRobustAlphaExpStabilization` |
| `Papers/arxiv_2608_19010/QuadraticStabilization.lean` | Section IV & Appendices A–C (`quadratic_stabilization.tex`, `appendix.tex`) | `alphaStabilizableSet`, `alpha_hautus_tfae`, `IsAlphaQuadraticallyStabilizable`, `isAlphaQuadraticallyStabilizable_iff_exists_ge_one`, `smallestSingularValue_sub_lt_of_isNilpotent`, `quadStabRadius`, `quadStabRadius_mem_Icc`, `quadStabRadius_eq_alpha_iff`, `quadStabRadius_eq_zero_iff` |
| `Papers/arxiv_2608_19010/DynamicFeedback.lean` | Section V & Appendix D (`main_results.tex`, `appendix.tex`) | `exists_finite_loewner_cover`, `switchingIndex`, `switchingMode`, `switchingCtrlUpdate`, `switchingCtrlInput`, `hasBoundedCtrlStateOn_and_hasAlphaExpDecayOn_switching`, `enablesRobustAlphaExpStabilization_iff_subset`, `enablesRobustStabilization_tfae` |
| `Papers/arxiv_2608_19010/FundamentalLimitations.lean` | Section VI (`fundamental_limitations.tex`) | `EnablesStaticRobustStabilization`, `scalarStaticWitnessSet`, `exists_isCompact_subset_not_enablesStaticRobustStabilization`, `EnablesLinearDynamicRobustStabilization`, `linearDynamicWitnessSet`, `exists_isCompact_subset_not_enablesLinearDynamicRobustStabilization`, `exists_isCompact_subset_not_static_and_not_linearDynamic` |
| `Papers/arxiv_2608_19010/PolytopicCovering.lean` | Section VII (`design.tex`) | `polytopicSystemSet`, `vertexLmiBlockMatrix`, `loewner_lyapunov_of_vertex_lmi_polytopicSystemSet`, `isAlphaQuadraticallyStabilizable_polytopicSystemSet_iff_vertex_lmi`, `PolytopeCoverState`, `PolytopeCoverStep`, `PolytopeCoverInvariant.step`, `PolytopeCoverInvariant.loewner_cover_of_active_eq_nil`, `exists_polytopeCover_terminates` |
| `Papers/arxiv_2608_19010/Examples.lean` | Section VIII (`examples.tex`) | `twoWheeledNominalA`, `twoWheeledNominalB`, `twoWheeledPolytope`, `twoWheeledPolytope_subset_alphaStabilizableSet`, `enablesRobustAlphaExpStabilization_twoWheeledPolytope`, `exists_polytopeCover_twoWheeledPolytope` |

See `## Formalization Notes` for minor statement and proof discrepancies identified
and resolved during formalization.
