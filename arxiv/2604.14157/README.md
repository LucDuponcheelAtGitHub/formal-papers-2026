# Derivative Type Mapping Theorem for the Interpolative Berinde Weak Contraction in Metric Spaces with Application (`arXiv:2604.14157v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Scope and Refutation Notice:** All sound definitions, structural results, repairs, and formal refutations below are proved in Lean 4 (`v4.36.0`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The central fixed-point theorem of the source paper (**Theorem 2.3**) is **irreparably false** (existence, uniqueness, and universal Picard convergence all fail under all standing and local hypotheses), and the supporting **Example 2.4** fails Definition 2.1 for all parameter pairs `(λ, α) ∈ [0, 1) × (0, 1)`; consequently, the paper's proof of **Theorem 3.1** via Theorem 2.3 also fails because `C([0, 1], ℝ)` is not `d`-bounded (though the literal statement of Theorem 3.1 holds for a degenerate reason documented below). See `## Formalization Notes` below for mathematical details.

## Source & Attribution

- **Title**: *Derivative Type Mapping Theorem for the Interpolative Berinde Weak Contraction in Metric Spaces with Application*
- **Author(s)**: Clement Boateng Ampadu
- **Copyright**: Copyright © 2026 Clement Boateng Ampadu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.14157 (`arXiv:2604.14157v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All counterexamples, sharp repairs, and refutations below refer to the compiled LaTeX source `Interpolative_Berind_Weak_of_the_Derivative_Type.tex` (`arXiv:2604.14157v1`) and are proved without `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Theorem 1.5 (`Interpolative_Berind_Weak_of_the_Derivative_Type.tex:118-120`, `arXiv:2604.14157v1`) — Missing regularity hypothesis on `φ'`, repaired**:
   - Without regularity on `φ'`, the literal statement fails: `(ShiftNat, oscKernel, shiftSucc)` is a complete, nonempty, `d`-bounded metric space with an everywhere-differentiable derivative kernel `oscKernel` (`oscKernel'(0) = 0`, `oscKernel'(ε) > 0` for all `ε > 0`) and a derivative contraction `shiftSucc` (`k = 1/4`) having no fixed point (`Papers.arxiv_2604_14157.not_thm_1_5_literal`).
   - Adding continuity of `derivWithin φ (Ici 0)` on `[0, ∞)` (together with `[Nonempty X]`) yields the sharp repair `Papers.arxiv_2604_14157.thm_1_5_repaired`, proved by compactness on `[ε, diam(X)]` without requiring monotonicity of `φ'`. Joint-hypothesis non-vacuity with a non-constant contraction is verified in `Papers.arxiv_2604_14157.thm_1_5_repaired_hypotheses_nonvacuous`.

2. **Theorem 2.3 (`Interpolative_Berind_Weak_of_the_Derivative_Type.tex:135-136`, `arXiv:2604.14157v1`) — Irreparably false (existence, uniqueness, and universal convergence)**:
   - **Failure of existence** (`Papers.arxiv_2604_14157.not_thm_2_3_existence`, `Papers.arxiv_2604_14157.not_thm_2_3_literal`): On `ShiftNat` (`ℕ` with `d(m, n) = 1/2 + 2^{-(max m n + 1)}` for `m ≠ n`, `0` on the diagonal), `shiftSucc n = n + 1`, and `oscKernel` (`t^2` modified by localized smooth dips around `1/2 + 2^{-(r + 1)}` so `oscKernel'(1/2 + 2^{-(r + 1)}) = 4^{-r}`, `oscKernel'(0) = 0`, `oscKernel'(t) > 0` for `t > 0`), all standing and local hypotheses (`MetricSpace`, `CompleteSpace`, `Nonempty`, `BoundedSpace`, `IsDerivativeKernel`, `IsInterpolativeBerindeDerivative` with `λ = α = 1/2`) hold, yet `shiftSucc` has no fixed point.
   - **Failure of uniqueness and universal Picard convergence** (`Papers.arxiv_2604_14157.not_thm_2_3_uniqueness`, `Papers.arxiv_2604_14157.not_thm_2_3_convergence`): Even on compact `[0, 1]` with the smooth kernel `φ(t) = t^2 / 2` (`φ'(0) = 0`, `φ'` continuous on `[0, ∞)`), `twoFixedMap x = min x (1/2)` satisfies Definition 2.1 (`λ = α = 1/2`) because every non-fixed point `x > 1/2` maps to `1/2` (making the left-hand side `φ'(d(Tx, Ty)) = 0`), yet `Fix(T) = [0, 1/2]` and the constant Picard orbits from `0` and `1/2` have distinct limits. Standing-hypothesis non-vacuity with this non-constant map is verified in `Papers.arxiv_2604_14157.thm_2_3_standing_hypotheses_nonvacuous`.
   - **Proof obstructions (`Interpolative_Berind_Weak_of_the_Derivative_Type.tex:138-167`)**: Lines 146 and 150 assume without hypothesis that `φ'` is monotone and subadditive on `[0, ∞)`, line 155 infers `d(x_n, x_{n+m}) → 0` from `φ'(d(x_n, x_{n+m})) → 0` without continuity of `φ'`, line 159 claims `φ'(0) = 0` from `φ'(ε) > 0` for `ε > 0` (counterexample: `φ(t) = t`), and lines 156–157 and 161–166 substitute fixed points `x = x^*` (and `y = y^*`) into Definition 2.1 despite its domain restriction `x, y ∈ X \ Fix(T)` (`L127`). As shown in `Papers.arxiv_2604_14157.const_of_isInterpolativeBerindeDerivative_all_of_fixedPt`, extending Definition 2.1 to include fixed points when `φ'(0) = 0` forces any map with a fixed point to be constant.

3. **Example 2.4 (`Interpolative_Berind_Weak_of_the_Derivative_Type.tex:170-180`, `PQ.jpg`, `arXiv:2604.14157v1`) — Contractive claim false**:
   - On `[0, 1]` with `T(x) = x^2 / 3` (`ex24Map`) and `φ(t) = t^3` (`ex24Kernel`), `x = 0` is indeed the unique fixed point (`Papers.arxiv_2604_14157.existsUnique_fixedPt_ex24Map`).
   - However, the claim at `L172-173` and the caption of `PQ.jpg` (`L178`) that `(T, φ)` satisfies Definition 2.1 at `λ = α = 1/2` fails at `(x, y) = (1/10, 1)` (`0.3267 > 0.1305`, `Papers.arxiv_2604_14157.not_isInterpolativeBerindeDerivativeWith_ex24Map_half_half`; visually visible in `PQ.jpg` near `x ≈ 0, y ≈ 1`), and fails for all `(λ, α) ∈ [0, 1) × (0, 1)` as `x = 2^{-(n+1)} → 0+`, `y = 1`, where `LHS → 1/3` while `RHS → 0` (`Papers.arxiv_2604_14157.not_isInterpolativeBerindeDerivative_ex24Map`, `Papers.arxiv_2604_14157.not_ex24_contractive_ineq`).

4. **Section 3 and Theorem 3.1 (`Interpolative_Berind_Weak_of_the_Derivative_Type.tex:185-211`, `arXiv:2604.14157v1`) — Invalid proof, literal statement holds directly**:
   - At `L190`, the source writes `K : [0,1] × [0,1] × Y → ℝ`; the third domain factor is `ℝ` because `K` is evaluated at `(t, s, u(s))` in `(3.1)`–`(3.2)`.
   - The source proof invokes Theorem 2.3 on `Y = C([0, 1], ℝ)` with the supremum metric (`L210`), which is not `d`-bounded (`Papers.arxiv_2604_14157.not_boundedSpace_continuousMap_Icc`), and moves `dφ/dq` inside the integral at `L205` without monotonicity or subadditivity/concavity of `φ'`.
   - Nevertheless, the literal statement of Theorem 3.1 holds directly (`Papers.arxiv_2604_14157.thm_3_1_fredholm_unique`): because the pointwise inequality at `L198` is quantified over all `u, v ∈ C([0, 1], ℝ)` without excluding pointwise equalities `u(s) = Fu(s)`, constructing localized continuous tent functions with `u_s(s) = Fu_s(s)` forces `φ'(0) = 0` and then `K(t, s, r) = K(t, s, 0)` for all `t, s ∈ [0, 1]` and `r ∈ ℝ`, so `F` is a constant operator with a unique fixed point. Joint-hypothesis non-vacuity (with non-constant `v₀` and `K`) is proved in `Papers.arxiv_2604_14157.thm_3_1_hypotheses_nonvacuous`.

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv-2604.14157.lean` | Root export module re-exporting all submodules |
| `Papers/arxiv-2604.14157/Defs.lean` | Theorem 1.1 (`thm_1_1_banach_contraction`), Definition 1.2 (`IsInterpolativeBerindeWeak`), existence and Picard convergence for Definition 1.2 (`exists_fixedPt_of_isInterpolativeBerindeWeak`, `exists_fixedPt_tendsto_of_isInterpolativeBerindeWeak`), Definition 1.3 (`boundedSpace_iff_dist_bounded`, `boundedSpace_iff_bddAbove_dist`, `boundedSpace_iff_ediam_lt_top`), Definition 1.4 (`IsDerivativeKernel` requiring `DifferentiableOn ℝ φ (Ici 0)`, `IsDerivativeContraction`), Definition 2.1 (`IsInterpolativeBerindeDerivative`), Remark 2.2 (`isInterpolativeBerindeDerivativeWith_iff_weak_of_deriv_eq_id`, `isInterpolativeBerindeDerivative_halfSqKernel_iff`), and `ShiftNat` counterexample space |
| `Papers/arxiv-2604.14157/OscillatingKernel.lean` | `oscKernel`, `not_thm_1_5_literal` (counterexample to literal Theorem 1.5 without continuity of `φ'`), and `not_thm_2_3_existence` / `not_thm_2_3_literal` (refutations of Theorem 2.3 fixed-point existence) |
| `Papers/arxiv-2604.14157/Counterexamples.lean` | `thm_1_5_repaired` (sharp repair of Theorem 1.5 under continuity of `φ'`), `thm_1_5_repaired_hypotheses_nonvacuous`, `not_thm_2_3_uniqueness`, `not_thm_2_3_convergence`, `thm_2_3_standing_hypotheses_nonvacuous`, `const_of_isInterpolativeBerindeDerivative_all_of_fixedPt`, `existsUnique_fixedPt_ex24Map`, `not_isInterpolativeBerindeDerivativeWith_ex24Map_half_half`, `not_isInterpolativeBerindeDerivative_ex24Map`, `not_ex24_contractive_ineq` |
| `Papers/arxiv-2604.14157/Fredholm.lean` | `fredholmOp`, `intervalIntegrable_fredholmOp`, `dist_continuousMap_Icc_eq_max`, `not_boundedSpace_continuousMap_Icc`, `thm_3_1_hypotheses_nonvacuous`, `thm_3_1_fredholm_unique` |
| `Papers/arxiv-2604.14157/formalization.yaml` | `v0.4` formalization metadata and license manifest |

## Verification

All declarations live in `namespace Papers.arxiv_2604_14157`, use canonical Mathlib carriers (`MetricSpace`, `BoundedSpace`, `DifferentiableOn`, `derivWithin`, `unitInterval`, `ContinuousMap`, `intervalIntegral`), and compile without `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
