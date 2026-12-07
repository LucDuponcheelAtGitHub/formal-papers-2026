# Formalization of `arXiv:2606.11426`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *Sharpness characterizes Hill functions*
**Author:** Marc Stephan (2026)
**Source:** [arXiv:2606.11426v1](https://arxiv.org/abs/2606.11426v1) (`arXiv:2606.11426v1`, 2026-06-09)
**Umbrella module:** `Papers.arxiv_2606_11426` (`Papers/arxiv-2606.11426.lean`)

## Formalization Notes

All formalizable definitions, theorems, corollaries, remarks, and examples in
`arXiv:2606.11426v1` (2026-06-09) hold
under their stated hypotheses and standard mathematical conventions made explicit in Lean:

- **Denominator nonvanishing** (`∃ i, β i ≠ 0` when `β i ≥ 0`): required for the rational
  function `r : ℝ_{>0} → ℝ` and the min/max index set `{i | β i ≠ 0}` to be well-defined and
  nonempty.
- **Constant vs. non-constant two-term characterization** (Theorem 3.1): the function-equality formulation
  `∃ a₀ aₙ b₀ bₙ, ∀ x > 0, r(x) = (a₀ + aₙ x^n) / (b₀ + bₙ x^n)` holds unconditionally for
  all `n ≥ 0`, including constant responses `r(x) = c = (c + c x^n) / (1 + x^n)`; for
  non-constant responses, equality holds if and only if `0 < n`, `β i = 0` for `0 < i < n`, and
  `β 0 ≠ 0`, `β n ≠ 0`.
- **Example 2.2 domain** (`n ∈ ℕ, n ≥ 1` on `[0, ∞)`): matching the paper's Section 1 definition of
  Hill functions with positive integer Hill coefficient `n` and Section 2 definition of `p(r) ≥ 0`,
  for `n = 1` the derivative of `H_1(y) = y / (1 + y)` attains its maximum `1` at the left
  endpoint `p(H_{K,1}) = 0` on `[0, ∞)` (for `n ≥ 2`, the maximum is attained at `p > 0` in
  `(0, ∞)`).
- **Remark 3.4 notation**: the source prose prints `$0 \leq t \leq t$` for `$0 \leq t \leq 1$`.

## Source & Attribution

- **Title**: *Sharpness characterizes Hill functions*
- **Author(s)**: Marc Stephan
- **Source**: [https://arxiv.org/abs/2606.11426v1](https://arxiv.org/abs/2606.11426v1) (`arXiv:2606.11426v1`, 2026-06-09; `arxiv_09-06-2026.tex`)
- **Copyright**: Copyright © 2026 Marc Stephan (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2606.11426.lean` and `Papers/arxiv-2606.11426/**/*.lean`) and accompanying `README.md` files are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs. Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope

- **Coverage**: Complete formalization of all definitions, theorems, corollaries, remarks, and
  mathematical examples in Sections 1–4 of `arxiv_09-06-2026.tex`
  (compiled TeX scope; Section 5 is narrative discussion without formal statements).
- **Canonical carriers**: Built directly on `Mathlib` polynomials (`ℝ[X]`), real differential
  calculus (`HasDerivAt`, `deriv`, `Real.log`, `Real.logb`, `Real.exp`, `Real.rpow`), filter
  limits (`Filter.Tendsto`), and `PaperLib`'s `ProbabilityTheory` Bhatia–Davis and Popoviciu
  variance equality characterizations (`PaperLib.Probability.PopoviciuVariance`, built on
  `PMF.toMeasure` and `ProbabilityTheory.variance`).

## Build

```bash
lake build
```

## Module Architecture

| File | Scope |
|:--- |:--- |
| `PaperLib/Probability/PopoviciuVariance.lean` | Exact Bhatia–Davis and Popoviciu variance defect identities, equality characterizations on general probability spaces, `PMF` and `Finset`-weight discrete bridges, and two-point extremal/boundary witnesses. |
| `Papers/arxiv-2606.11426/SharpnessBasics.lean` | Semi-log sharpness definitions, chain rule, base-10 log steepness (Remark 3.7), scale invariance, `ℝ[X]` rational responses, asymptotic vanishing at `0⁺` and `+∞`, sharpness attainment, Hill and negative Hill functions, and Example 2.2 position/steepness evaluations and asymptotics. |
| `Papers/arxiv-2606.11426/HopfieldBarrier.lean` | Coefficient ratio bounds (`m_{α/β}`, `M_{α/β}`), Remark 3.2 (Bhatia–Davis variance bound), Theorem 3.1 (general inequality and equality characterization), Corollary 3.3 and Abstract/Introduction characterization of Hill and negative Hill functions, Remark 3.4 (Owen–Horowitz comparison), Example 3.5 (necessity of `αᵢ ≤ βᵢ`), Remark 3.6 (vertical normalization), and degree-4 non-vacuity witnesses. |
| `Papers/arxiv-2606.11426/AllostericSystem.lean` | Two-conformation, single-binding-site allosteric model (`allostericEq`, `allostericNe`), `1/4` equilibrium sharpness equality, `1/2` non-equilibrium upper bound, and Example 4.1 explicitly surpassing `1/4` at `x = 1`. |
| `Papers/arxiv-2606.11426.lean` | Umbrella module re-exporting `SharpnessBasics`, `HopfieldBarrier`, and `AllostericSystem`. |
| `## Formalization Notes` | Records `None.` (all compiled mathematical claims hold under standard domain assumptions). |

## Source-to-Lean Correspondence

| Source item (`arxiv_09-06-2026.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Abstract & Section 1 (lines 57–75): Hill function `H_{K,n}`, rational responses (Eq. (1.1)), universal sharpness bound `n/4` and characterization | `SharpnessBasics.lean`, `HopfieldBarrier.lean` | `Papers.arxiv_2606_11426.hillFunction`, `Papers.arxiv_2606_11426.polyOfCoeffs`, `Papers.arxiv_2606_11426.rationalResponse`, `Papers.arxiv_2606_11426.absSharpness_rationalResponse_le`, `Papers.arxiv_2606_11426.posSharpness_rationalResponse_eq_div_four_iff`, `Papers.arxiv_2606_11426.absSharpness_rationalResponse_eq_div_four_iff` |
| Section 2, Definition 2.1 (lines 91–98): absolute, positive, and negative sharpness, semi-log chain rule, scale invariance `r(c x)` | `SharpnessBasics.lean` | `Papers.arxiv_2606_11426.semiLogDeriv`, `Papers.arxiv_2606_11426.absSharpness`, `Papers.arxiv_2606_11426.posSharpness`, `Papers.arxiv_2606_11426.negSharpness`, `Papers.arxiv_2606_11426.deriv_comp_exp`, `Papers.arxiv_2606_11426.deriv_comp_exp_log`, `Papers.arxiv_2606_11426.absSharpness_comp_mul_left`, `Papers.arxiv_2606_11426.posSharpness_comp_mul_left`, `Papers.arxiv_2606_11426.negSharpness_comp_mul_left` |
| Section 2, Example 2.2 (lines 99–111): normalized Hill function `H_n`, Martinez–Corral pair `(p(H_{K,n}), s(H_{K,n}))`, sharpness `n/4` at `x = K` / `y = 1`, `n → ∞` limits | `SharpnessBasics.lean` | `Papers.arxiv_2606_11426.normHillFunction`, `Papers.arxiv_2606_11426.halfLevel_hillFunction`, `Papers.arxiv_2606_11426.halfMaxPos_hillFunction`, `Papers.arxiv_2606_11426.normalizedResponse_hillFunction`, `Papers.arxiv_2606_11426.steepnessOn_Ioi_hillFunction`, `Papers.arxiv_2606_11426.steepnessOn_Ici_hillFunction`, `Papers.arxiv_2606_11426.steepnessPosOn_Ici_hillFunction`, `Papers.arxiv_2606_11426.steepnessPosOn_Ioi_hillFunction`, `Papers.arxiv_2606_11426.absSharpness_hillFunction`, `Papers.arxiv_2606_11426.absSharpness_normHillFunction`, `Papers.arxiv_2606_11426.tendsto_hillSteepnessPos_atTop`, `Papers.arxiv_2606_11426.tendsto_hillSteepnessPos_mul_hillSteepness_sub` |
| Section 3, Theorem 3.1 (lines 127–178): Popoviciu equality characterization and sharp bound `(M_{α/β} - m_{α/β}) n / 4` | `PopoviciuVariance.lean`, `HopfieldBarrier.lean` | `ProbabilityTheory.variance_eq_sq_of_bounded_iff`, `ProbabilityTheory.finset_mem_pair_of_variance_eq_sq`, `Papers.arxiv_2606_11426.coeffRatioMin`, `Papers.arxiv_2606_11426.coeffRatioMax`, `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le`, `Papers.arxiv_2606_11426.absSharpness_rationalResponse_le_coeffRatio`, `Papers.arxiv_2606_11426.exists_abs_semiLogDeriv_rationalResponse_eq_iff`, `Papers.arxiv_2606_11426.exists_abs_semiLogDeriv_rationalResponse_eq_iff_of_not_const` |
| Section 3, Remark 3.2 (lines 180–185): Bhatia–Davis inequality and sharper variance-envelope bound | `PopoviciuVariance.lean`, `HopfieldBarrier.lean` | `ProbabilityTheory.variance_eq_sub_mul_sub_iff`, `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le_sqrt_bhatiaDavis` |
| Section 3, Corollary 3.3 (lines 187–210): `[-n/4, n/4]` bounds and characterization of positive and negative Hill functions | `SharpnessBasics.lean`, `HopfieldBarrier.lean` | `Papers.arxiv_2606_11426.negHillFunction`, `Papers.arxiv_2606_11426.semiLogDeriv_rationalResponse_mem_Icc`, `Papers.arxiv_2606_11426.exists_semiLogDeriv_rationalResponse_eq_div_four_iff`, `Papers.arxiv_2606_11426.exists_semiLogDeriv_rationalResponse_eq_neg_div_four_iff`, `Papers.arxiv_2606_11426.posSharpness_rationalResponse_eq_div_four_iff`, `Papers.arxiv_2606_11426.negSharpness_rationalResponse_eq_neg_div_four_iff`, `Papers.arxiv_2606_11426.absSharpness_rationalResponse_eq_div_four_iff` |
| Section 3, Remark 3.4 (lines 212–220): Bhatia–Davis vs. Owen–Horowitz bound comparison across `t = 1/5` and maximum `1/2` of `√(t(1-t))` at `t = 1/2` | `HopfieldBarrier.lean` | `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le_sqrt_mul_one_sub`, `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le_mul_nat`, `Papers.arxiv_2606_11426.bhatiaDavis_lt_owenHorowitz_of_gt_one_fifth`, `Papers.arxiv_2606_11426.owenHorowitz_lt_bhatiaDavis_of_lt_one_fifth`, `Papers.arxiv_2606_11426.bhatiaDavis_eq_owenHorowitz_at_one_fifth`, `Papers.arxiv_2606_11426.sSup_sqrt_mul_one_sub_Icc` |
| Section 3, Example 3.5 (lines 222–228): necessity of `αᵢ ≤ βᵢ` via `(α₁ x + x²)/(1 + x²)` | `HopfieldBarrier.lean` | `Papers.arxiv_2606_11426.counterexResponse`, `Papers.arxiv_2606_11426.semiLogDeriv_counterexResponse`, `Papers.arxiv_2606_11426.semiLogDeriv_counterexResponse_half`, `Papers.arxiv_2606_11426.posSharpness_counterexResponse_ge_half`, `Papers.arxiv_2606_11426.tendsto_posSharpness_counterexResponse_atTop`, `Papers.arxiv_2606_11426.posSharpness_counterexResponse_two_gt_half`, `Papers.arxiv_2606_11426.tendsto_absSharpness_counterexResponse_atTop`, `Papers.arxiv_2606_11426.absSharpness_counterexResponse_two_gt_half` |
| Section 3, Remark 3.6 (lines 230–233): vertical normalization `u(x) = (r(x) - m)/(M - m)` | `HopfieldBarrier.lean` | `Papers.arxiv_2606_11426.verticalNorm`, `Papers.arxiv_2606_11426.verticalNorm_eq_rationalResponse`, `Papers.arxiv_2606_11426.semiLogDeriv_verticalNorm` |
| Section 3, Remark 3.7 (lines 268–271): base-10 log steepness `log(10) * x * r'(x)` | `SharpnessBasics.lean` | `Papers.arxiv_2606_11426.deriv_comp_ten_rpow_logb` |
| Section 4 (lines 276–287): equilibrium `r_eq(x)` and non-equilibrium `r_ne(x)` responses for two-conformation one-site allostery | `AllostericSystem.lean` | `Papers.arxiv_2606_11426.allostericEq`, `Papers.arxiv_2606_11426.allostericEq_eq_hillFunction`, `Papers.arxiv_2606_11426.absSharpness_allostericEq_eq_quarter`, `Papers.arxiv_2606_11426.allostericNe`, `Papers.arxiv_2606_11426.allostericNe_eq_rationalResponse`, `Papers.arxiv_2606_11426.absSharpness_allostericNe_le_half` |
| Section 4, Example 4.1 (lines 289–300): explicit parameters surpassing `1/4` at `x = 1` with `12 * 122 / 76²` | `AllostericSystem.lean` | `Papers.arxiv_2606_11426.allostericExampleRates`, `Papers.arxiv_2606_11426.allostericNe_example`, `Papers.arxiv_2606_11426.semiLogDeriv_allostericNe_example`, `Papers.arxiv_2606_11426.semiLogDeriv_allostericNe_example_one`, `Papers.arxiv_2606_11426.quarter_lt_absSharpness_allostericNe_example`, `Papers.arxiv_2606_11426.absSharpness_allostericEq_lt_allostericNe_example` |
