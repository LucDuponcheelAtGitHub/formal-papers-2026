# Formalization of `arXiv:2604.09266`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The second and third Hankel determinants for starlike MA--Minda subclass associated to quadratic polynomials* by Vasudevarao Allu and Shobhit Kumar.

## Formalization Notes

The notes below record three mathematical and algebraic discrepancies observed while formalizing `Gen_Bern_Starlike.tex` (`arXiv:2604.09266`, Allu and Kumar). Each item is paired with a compiling counterexample in [`Errata.lean`](Papers/arxiv_2604_09266/Errata.lean) and the sharp amended result in the main formalization modules. The paper's main conclusions (Section 2 properties of $\varphi$, Theorem 3.1, and Theorem 3.2) remain valid.

### 1. Missing Reality Hypothesis $p_1 \in \mathbb{R}$ in Lemma 3.1

- **Location**: `Gen_Bern_Starlike.tex`, Section 3, Lemma 3.1 (lines 585–599, citing Kwon–Lecko–Sim 2018 and Libera–Złotkiewicz 1982).
- **Note**: Lemma 3.1 states the unconjugated coefficient parameterizations for $2p_2$, $4p_3$, and $8p_4$ over the full Carathéodory class $\mathcal{P}$ without assuming $p_1 \in \mathbb{R}$ (`(deriv p 0).im = 0`). The general Libera–Złotkiewicz / Kwon–Lecko–Sim formulas on $\mathcal{P}$ carry $\overline{p_1}$ and $|p_1|^2$ terms, so the unconjugated formula can fail when $p_1 \notin \mathbb{R}$ (note that the paper relies on Lemma 3.3 rather than Lemma 3.1 in Theorems 3.1 and 3.2).
- **Counterexample**: [`erratum_lemma1_unconjugated_counterexample`](Papers/arxiv_2604_09266/Errata.lean) proves the negation of the universally quantified unconjugated statement over `Complex.IsNormalizedCaratheodory`.
- **Formalization**: [`caratheodory_coeff_two_to_four_of_im_zero`](Papers/arxiv_2604_09266/CoeffsAndParam.lean) proves the exact unconjugated $2p_2, 4p_3, 8p_4$ formulas under the additional assumption `(deriv p 0).im = 0`.

### 2. Two Print Typos in Lemma 3.2 (Choi–Kim–Sugawa)

- **Location**: `Gen_Bern_Starlike.tex`, Section 3, Lemma 3.2 (part `(ii)`, lines 619–620 and line 628, citing Choi–Kim–Sugawa 2007).
- **Discrepancies**:
  1. Lines 619–620 print `-4AC(C^2 - 1)` instead of `-4AC(C^{-2} - 1)` in both case conditions for `AC < 0`. At `(A, B, C) = (1, 1/2, -1/2)`, we have `AC = -1/2 < 0`, `-4AC(C^2 - 1) = -3/2 ≤ 1/4 = B^2`, and `|B| = 1/2 < 1 = 2(1 - |C|)`, yet the printed first-branch value `1 - |A| + B^2 / (4(1 - |C|)) = 1/8` is strictly less than the value `2` attained at `z = 0 ∈ closedBall 0 1`.
  2. Line 628 prints `|A| + |B| + |C|` instead of `|A| + |B| - |C|` in the first branch of `R(A, B, C)` (`|C|(|B| + 4|A|) ≤ |AB|`). At `(A, B, C) = (1, 6, -1/2)`, the first two branches of part `(ii)` fail and `|C|(|B| + 4|A|) = 5 ≤ 6 = |AB|`, while every `z ∈ closedBall 0 1` satisfies `‖A + B * z + C * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ 13/2 < 15/2 = |A| + |B| + |C|`.
- **Counterexamples**: [`erratum_lemma2_sq_vs_inv_sq_counterexample`](Papers/arxiv_2604_09266/Errata.lean) and [`erratum_lemma2_R_plus_C_counterexample`](Papers/arxiv_2604_09266/Errata.lean).
- **Formalization**: [`choiKimSugawa_case_mul_neg_first`](Papers/arxiv_2604_09266/CoeffsAndParam.lean), [`choiKimSugawa_case_mul_neg_second`](Papers/arxiv_2604_09266/CoeffsAndParam.lean), [`choiKimSugawa_case_mul_neg_otherwise`](Papers/arxiv_2604_09266/CoeffsAndParam.lean), and [`choiKimSugawaR_case_first`](Papers/arxiv_2604_09266/CoeffsAndParam.lean) supply the amended formulas (via `Complex.choiKimSugawaY` and `Complex.choiKimSugawaR`). Note that Theorem 3.1 invokes only part `(i)` (`AC ≥ 0`), which is printed accurately.

### 3. Intermediate Polynomial Discrepancies in the Proof of Theorem 3.2

- **Location**: `Gen_Bern_Starlike.tex`, Section 3, proof of Theorem 3.2: equations `(3.12)` and `(3.13)` (lines 1079, 1105), displayed definitions of `R₁` and `R₂` (lines 1127–1128, 1639), and the derivative `Q₀₀` coefficient `a₁(p, u)` / quadratic discriminant expression (lines 1418, 1593).
- **Discrepancies**:
  1. Equations `(3.12)` and `(3.13)` omit the factor `(1 - p₁²)` on the `x³` term `3(3 + 2p₁² + p₁⁴) + 2t(-9 + 4p₁² - 4p₁⁴)`. At `(p₁, x, y, t) = (1, 1, 0, 0)`, the printed `(3.12)` expression (`paperH`) evaluates to `19`, whereas the true triangle-inequality bound from `(3.11)` (`h3UpperPoly`) evaluates to `1`.
  2. While `R₁` (lines 1122–1130) and `R₂` (lines 1632–1640) restore `(1 - p₁²)` on the `x³` term, both replace the linear-in-`x` factor `6 - 7t + 3p₁² - 2tp₁²` from `(3.11)`/`B₁` with `6(1 - t) + 2p₁²(1 - t) + t`. At `(p₁, x, t) = (1/2, 1/2, 0)` in `[0, 1]² × [0, 1/2]`, the printed `R₁` and `R₂` both underestimate the true triangle-inequality boundary values `h3BoundR1` and `h3BoundR2` by `9/64` (and line 1418 inherits this difference in `a₁(p, u)`, while line 1593 prints `(-27x)^2 (-15) · 93 x^2` with an omitted subtraction sign before `15`).
- **Counterexamples**: [`paperH_omits_factor_counterexample`](Papers/arxiv_2604_09266/Errata.lean), [`paperR1_underestimates_h3BoundR1`](Papers/arxiv_2604_09266/Errata.lean), and [`paperR2_underestimates_h3BoundR2`](Papers/arxiv_2604_09266/Errata.lean).
- **Formalization**: [`BernsteinBounds.lean`](Papers/arxiv_2604_09266/BernsteinBounds.lean) defines the exact `(3.11)` triangle-inequality polynomials [`h3UpperPoly`](Papers/arxiv_2604_09266/BernsteinBounds.lean), [`h3ReducedPoly`](Papers/arxiv_2604_09266/BernsteinBounds.lean), [`h3BoundR1`](Papers/arxiv_2604_09266/BernsteinBounds.lean), and [`h3BoundR2`](Papers/arxiv_2604_09266/BernsteinBounds.lean), re-verifying `h3UpperPoly p x y t ≤ 16` across all of `[0, 1]³ × [0, 1/2]` via [`h3UpperPoly_le_16`](Papers/arxiv_2604_09266/BernsteinBounds.lean) (four Bernstein subboxes for `h3BoundR2`, eight Bernstein subboxes outside `Q₀₀` plus the completed square `30(p - 9/20 x)² + 53/10 x² ≥ 0` on `Q₀₀` for `h3BoundR1`), establishing Theorem 3.2 in [`norm_taylorHankelDet_three_one_le_ninth`](Papers/arxiv_2604_09266/ThirdHankel.lean).

## Source & Attribution

- **Title**: *The second and third Hankel determinants for starlike MA--Minda subclass associated to quadratic polynomials*
- **Author(s)**: Vasudevarao Allu, Shobhit Kumar
- **Copyright**: Copyright © 2026 Vasudevarao Allu, Shobhit Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09266 (`arXiv:2604.09266v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All sections, propositions, lemmas, sharp bounds, and extremal function constructions of `Gen_Bern_Starlike.tex` (`arXiv:2604.09266v1`) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- Following the convention of the paper (`a = m/n > 0`, `m, n ∈ ℕ`), the rational quadratic symbol theorems target positive integers `0 < m`, `0 < n` with `2 * m ≤ n`, and are also proved at full real-parameter generality `0 ≤ t ≤ 1/2` (`quadPhi t z = 1 + z + t * z ^ 2`).
- Three statement/algebraic discrepancies in the preprint (Lemma 3.1's missing `p₁ ∈ ℝ` hypothesis, two print typos in Lemma 3.2 part (ii), and intermediate polynomial typos in `(3.12)`–`(3.13)` and `R₁`, `R₂`) are amended in the main proofs and paired with compiling counterexamples in `Errata.lean` (see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2604_09266.lean`](Papers/arxiv_2604_09266/): Top-level umbrella module re-exporting all submodules below.
- [`PhiProperties.lean`](Papers/arxiv_2604_09266/PhiProperties.lean): Section 2 Ma–Minda properties of `quadPhi a` and `ratQuadPhi m n` (normalization, real-axis symmetry, univalence iff `2 * m ≤ n`, starlikeness wrt `1` iff `2 * m ≤ n`, and `Re φ(z) > 0` on `Metric.ball 0 1` iff `m / n ≤ (2 + Real.sqrt 2) / 4`, plus starlikeness/univalence of `IsMaMindaStarlike (ratQuadPhi m n)`).
- [`BernsteinBounds.lean`](Papers/arxiv_2604_09266/BernsteinBounds.lean): Corrected upper-bound polynomials `h3UpperPoly`, `h3ReducedPoly`, `h3BoundR1`, `h3BoundR2`, division-free 3D integer Bernstein box verifications (`Polynomial.checkBoxNonneg3Int`), and the quadratic-in-`p` estimate on `Q₀₀ = [0, 1/8] × [0, 1/8] × [0, 1/2]`, establishing `h3UpperPoly p x y t ≤ 16`.
- [`CoeffsAndParam.lean`](Papers/arxiv_2604_09266/CoeffsAndParam.lean): Hankel determinant formulas `(3.1)` and `(3.8)`, amended Lemma 3.1 (Kwon–Lecko–Sim / Libera–Złotkiewicz under `(deriv p 0).im = 0`), Lemma 3.2 (Choi–Kim–Sugawa), Lemma 3.3 (Prokhorov–Szynal Schwarz coefficient parameterization), rotational invariance of `IsMaMindaStarlike`, `‖H₂(2)‖`, and `‖H₃(1)‖`, and coefficient identities `(3.2)`, `(3.3)`, `(3.9)`.
- [`SecondHankel.lean`](Papers/arxiv_2604_09266/SecondHankel.lean): **Theorem 3.1** (`‖taylorHankelDet f 2 2‖ ≤ 1 / 4` via Choi–Kim–Sugawa and Prokhorov–Szynal) and sharpness via `secondHankelExtremal (m / n) z = z * Complex.exp (z ^ 2 / 2 + (m / (4 * n)) * z ^ 4)`.
- [`ThirdHankel.lean`](Papers/arxiv_2604_09266/ThirdHankel.lean): **Theorem 3.2** (`‖taylorHankelDet f 3 1‖ ≤ 1 / 9` via triangle-inequality reduction from `(3.11)` to `h3UpperPoly_le_16`) and sharpness via `thirdHankelExtremal (m / n) z = z * Complex.exp (z ^ 3 / 3 + (m / (6 * n)) * z ^ 6)`.
- [`Errata.lean`](Papers/arxiv_2604_09266/Errata.lean): Compiling counterexamples for the three source discrepancies documented in `## Formalization Notes`.

## Key Formalized Results

| Source item | Lean declaration(s) |
|:--- |:--- |
| Section 2: Univalence of `φ` on `𝔻` iff `2m ≤ n` | `injOn_ratQuadPhi_ball_iff`, `injOn_quadPhi_ball_iff` |
| Section 2: Starlikeness of `φ` wrt `1` iff `2m ≤ n` | `isStarlikeOfOrder_zero_ratQuadPhi_sub_one_iff`, `isStarlikeOfOrder_zero_quadPhi_sub_one_iff` |
| Section 2: `Re φ(z) > 0` iff `m/n ≤ (2 + √2)/4` | `forall_ball_re_ratQuadPhi_pos_iff`, `isNormalizedCaratheodory_ratQuadPhi`, `ratQuadPhi_maMinda_properties` |
| Section 3, Lemma 3.1 (repaired with `p₁ ∈ ℝ`) | `caratheodory_coeff_two_to_four_of_im_zero` |
| Section 3, Lemma 3.2 (repaired Choi–Kim–Sugawa) | `choiKimSugawa_max_le`, `choiKimSugawa_case_mul_nonneg`, `choiKimSugawa_greatest`, `choiKimSugawa_case_mul_*` |
| Section 3, Lemma 3.3 (Prokhorov–Szynal) | `schwarz_coeff_param`, `schwarz_coeff_param_of_im_zero` |
| Section 3, Theorem 3.1 (`\|H₂(2)\| ≤ 1/4`, sharp) | `norm_taylorHankelDet_two_two_le_quarter`, `isGreatest_norm_taylorHankelDet_two_two`, `secondHankelExtremal` |
| Section 3, Theorem 3.2 (`\|H₃(1)\| ≤ 1/9`, sharp) | `norm_taylorHankelDet_three_one_le_ninth`, `isGreatest_norm_taylorHankelDet_three_one`, `thirdHankelExtremal` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2604_09266
lake exe axioms --module Papers.arxiv_2604_09266
```
