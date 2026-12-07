# Machine-Verifying Toom-Cook Multiplication with Integer Evaluation Points

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Machine-Verifying Toom-Cook Multiplication with Integer Evaluation Points** (`arXiv:2603.14038`) by Srihari Nanniyur and Siddhartha Jayanti.

All definitions, termination bounds, asymptotic recurrence estimates, Vandermonde interpolation steps, the recursive generalized Toom-Cook algorithm, the main correctness theorem, and concrete examples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Machine-Verifying Toom-Cook Multiplication with Integer Evaluation Points*
- **Author(s)**: Srihari Nanniyur, Siddhartha Jayanti
- **Copyright**: Copyright © 2026 Srihari Nanniyur, Siddhartha Jayanti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14038 (`arXiv:2603.14038v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2603_14038` across the four modules below:

- `Papers/arxiv_2603_14038/Defs.lean`: base-$b$ digit count $\delta_b$ (`digitCount`), problem size $P_{x,y}$ (`problemSize`), splitting exponent $i_{x,y}$ (`splitExponent`) and base $B = b^i$ (`splitBase`), base-$B$ digit splitting (`splitCoeffs`), polynomial evaluation (`evalVecPoly`, `evalVecPolyRat`), maximum point magnitude $v_{\max}$ (`maxEvalAbs`), overheads $C_x, C_y, C$ (`evalOverheadX`, `evalOverheadY`, `evalOverhead`), next-step upper bound (`nextSizeBound`), base-case threshold $\theta(k_x, k_y, \vec v)$ (`baseCaseThreshold`), next-step maximum subproblem size $P'_{x,y}$ (`nextProblemSize`), rational Vandermonde interpolation (`vandermondeInterpolate`), chunk-capacity bounds ($x < B^{k_x}$, $y < B^{k_y}$), and exact base-$B$ polynomial reconstruction ($p(B) = x$, $q(B) = y$).
- `Papers/arxiv_2603_14038/Termination.lean`: Lemma 1 (`piece_digitCount_le_splitExponent`), the general chunk-bound evaluation inequality (`evalVecPoly_digitCount_le_of_coeff_bound`), Lemmas 2–3 (`eval_bound_x`, `eval_bound_y`), Equation (10) (`nextProblemSize_le_nextSizeBound`, `nextProblemSize_le_rat`), the §3.2.3 depth-$n$ recursion tree (`depthSubproblems`, `depthMaxProblemSize`) and asymptotic bound $\limsup_{n \to \infty} P_n \le \theta$ (`depthMaxProblemSize_limsup_le_threshold`), Lemma 4 (`decrease_property_aux`, `decrease_property_aux_rat`), Theorem 1 (`nextProblemSize_lt_of_gt_threshold`), and Lemma 5 (`decrease_property`).
- `Papers/arxiv_2603_14038/Correctness.lean`: polynomial-product Vandermonde interpolation correctness (`vandermondeInterpolate_mul_coeffs`, `evalVecPolyRat_vandermondeInterpolate_mul`), the terminating recursive algorithm `toomCook` (`toomk`), and Theorem 2 (`toomCook_correctness`, `toomCook_correctness_mul`, `toomCook_num_and_den`).
- `Papers/arxiv_2603_14038/Examples.lean`: verification of the §3.1.1 Toom-3 large-evaluation-points example (`toom3_example_problemSize`, `toom3_example_evals`, `toom3_example_nextProblemSize`, `toom3_example_threshold`) and an asymmetric signed Toom-2.5 intended-domain witness (`toom25_recursive_witness`) strictly entering the recursive branch.

## Correspondence with Source (`arXiv:2603.14038`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2603_14038.*`) | Summary |
| :--- | :--- | :--- |
| §2 Base-$B$ bounds & reconstruction (L186–197) | `lt_splitBase_pow_left`, `lt_splitBase_pow_right`, `evalVecPoly_splitCoeffs_left`, `evalVecPoly_splitCoeffs_right` | $x < B^{k_x}$, $y < B^{k_y}$, $p(B) = x$, and $q(B) = y$ |
| §2 Vandermonde interpolation (L201–203) | `vandermonde_isUnit_det`, `vandermondeInterpolate_mul_coeffs`, `evalVecPolyRat_vandermondeInterpolate_mul` | Invertibility of $V$ over $\mathbb{Q}$, recovery of $p \cdot q$ coefficients, and $h(B) = x \cdot y$ |
| §3.1.1 Toom-3 example (L212–221) | `toom3_example_problemSize`, `toom3_example_evals`, `toom3_example_nextProblemSize`, `toom3_example_threshold` | $P = 3$, all 10 exact 21-digit evaluations, $P' = 21 > 3$, and $\theta = 33$ |
| §3.2.1–3.2.2 Equations (3)–(10) (L248–311) | `natAbs_evalVecPoly_le`, `digitCount_mul_le`, `splitExponent_le_problemSize_div_add_one`, `nextProblemSize_le_nextSizeBound`, `nextProblemSize_le_rat` | Digit-count subadditivity, ceiling slack $i_{x,y} \le P/k_{\min} + 1$, and $P' \le P/k_{\min} + C$ |
| §3.2.3 Asymptotic depth-$n$ bound (L313–350) | `depthMaxProblemSize_succ_le`, `recurrence_bound_real`, `recurrence_bound_tendsto_threshold`, `depthMaxProblemSize_limsup_le_threshold` | $P_n \le P_0 / k_{\min}^n + \sum_{j=0}^{n-1} C / k_{\min}^j \to \theta$ and $\limsup_{n \to \infty} P_n \le \theta$ |
| §3.3 Theorem 1 (L354–384) | `nextProblemSize_lt_of_gt_threshold` | $P > \theta \implies P' < P$ |
| §4.1 Specification & algorithm (L401–510) | `digitCount`, `problemSize`, `splitExponent`, `splitBase`, `splitCoeffs`, `maxEvalAbs`, `evalOverheadX`, `evalOverheadY`, `evalOverhead`, `nextSizeBound`, `baseCaseThreshold`, `vandermondeInterpolate`, `toomCook` | Full algorithmic specification and well-founded recursive implementation |
| §4.2 Lemma 1 (`piece_i_bound`, L529–536) | `piece_digitCount_le_splitExponent` | $\forall e \in \vec d_z,\ \delta_b(e) \le i_{x,y}$ |
| §4.2 Lemma 2 (`eval_bound_x`, L540–553) | `eval_bound_x` | $\forall v_i \in \vec v,\ \delta_b(p(v_i)) \le P / k_{\min} + C$ |
| §4.2 Lemma 3 (`eval_bound_y`, L555–568) | `eval_bound_y` | $\forall v_i \in \vec v,\ \delta_b(q(v_i)) \le P / k_{\min} + C$ |
| §4.2 Lemma 4 (`decrease_property_aux`, L572–585) | `decrease_property_aux`, `decrease_property_aux_rat` | $P > \theta \implies P / k_{\min} + C < P$ (holds without requiring $1 < b$) |
| §4.2 Lemma 5 (`decrease_property`, L587–604) | `decrease_property` | $P > \theta \implies P(\lvert p(v_i)\rvert, \lvert q(v_i)\rvert) < P$ for each node $v_i$ |
| §4.3 Theorem 2 (`toomk_correctness`, L613–631) | `toomCook_correctness`, `toomCook_correctness_mul`, `toomCook_num_and_den` | `toomCook` equals $((x \cdot y : \mathbb{Z}) : \mathbb{Q})$ with numerator $x \cdot y$ and denominator $1$ |

## Formalization Notes

- **Zero digit count (`main.tex:401–403`)**: Both `main.tex:401–403` and `digitCount` define $\delta_b(x)$ directly via Mathlib's `Nat.digits` (`(b.digits x.natAbs).length`), so `digitCount base 0 = 0`. This yields the exact characterization `digitCount base x ≤ k ↔ x.natAbs < base ^ k` for all `1 < base` (including `x = 0`, `k = 0`) and agrees with $\lfloor \log_b |x| \rfloor + 1$ for all $1 < b$ and $x \neq 0$, leaving `evalOverheadX`/`Y`/`C`, `baseCaseThreshold`, nonzero `splitBase`, and `toomCook`'s recursion trace unchanged.
- **Generality (`main.tex:188–189, 576–585`)**: `decrease_property_aux` (Lemma 4) omits the unused `1 < base` hypothesis from the §4.2 listing, strictly generalizing the statement. `evalVecPoly_digitCount_le_of_coeff_bound` additionally formalizes the §2 remark that the evaluation-step bound holds for any chunk splitting satisfying the same digit-length bound.

## Implementation Details

- **Upstream reuse**: The formalization builds directly on Mathlib's `Nat.digits`, `Nat.digits_length_le_iff`, `Nat.le_length_digits_le`, `Matrix.vandermonde`, `Matrix.det_vandermonde_ne_zero_iff`, `Matrix.nonsing_inv_mul`, `Polynomial.eval_eq_sum_range'`, `geom_sum_eq`, `tendsto_pow_atTop_nhds_zero_of_lt_one`, and `Filter.limsup_le_limsup`, together with Lean 4's core `Vector` type.
- **Naming**: Definitions follow Lean 4 `lowerCamelCase` conventions (`digitCount`, `problemSize`, `splitExponent`, `splitBase`, `splitCoeffs`, `baseCaseThreshold`, `toomCook`) while documenting the paper's §4.1 listing names (`digits`, `tk_P`, `tk_i`, `tk_B`, `tk_split`, `tk_THETA`, `toomk`) in docstrings and the table above. Sign parity in `toomCook` is expressed with decidable `xor (decide (a < 0)) (decide (b < 0))`, matching the paper's `Xor' (a < 0) (b < 0)` semantics.
