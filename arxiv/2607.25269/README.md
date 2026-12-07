# Improved Bohr Inequalities Involving Fréchet Derivatives in Banach Spaces (`arXiv:2607.25269`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Improved Bohr inequalities involving Fréchet derivatives associated with Holomorphic mappings in Banach spaces"* by Nabadwip Sarkar and Pradip Das.

## Formalization Notes

Notes on mathematical discrepancies observed while formalizing `Banach_4_S_file_.tex` (`arXiv:2607.25269`, v2, dated 2026-09-04).

### 1. Optimality claim for $R_{1,m,k}$ in Theorem 3.1

* **Source statement (`Banach_4_S_file_.tex`, `arXiv:2607.25269`, Theorem 3.1)**: Following the main inequality of Theorem 3.1, the statement asserts that *"The number $R_{1,m,k}$ cannot be improved."* In the sharpness argument, when combining terms in $\lim_{b \to 1^-} D_1(b, r)$ over the common denominator $(1 + r^m)^2(1 - r^k)$, the numerator $-(1 - r^m)(1 + r^m)^2(1 - r^k) + 2r^m(1 + r^m)(1 - r^k) + 2r^{2m}(1 - r^k) + 2(1 + r^m)^3 r^{3k}$ expands to $(1 - r^k)(-1 + r^m + 5r^{2m} + r^{3m}) + 2r^{3k}(1 - r^m)(1 + r^m)^2 + 4r^{m+3k}(1 + r^m)^2$, rather than $(1 - r^k)(-1 + 3r^m + r^{2m} - r^{3m}) + 2r^{3k}(1 - r^m)(1 + r^m)^2 + 4r^{m+3k}(1 + r^m)^2$ as written in the proof.
* **Note**: With the actual expansion retained, at $m = k = 1$ and $r = 289 / 1000 > R_{1,1,1}$ ($\approx 0.287459$; listed as $0.287460$ in Table 1), $\lim_{b \to 1^-} D_1(b, r)$ is negative rather than positive. More generally, using a Dieudonné–Schwarz quotient factorization of the slice $z \mapsto F(z z_0)$ together with Ruscheweyh's first- and second-order Schwarz–Pick estimates, the inequality of Theorem 3.1 continues to hold across all complex Banach spaces for $\|z\| \le 289 / 1000$.
* **Lean verification (`Papers/arxiv_2607_25269/RefinedBohr.lean` & `Radii.lean`)**:
  - `Papers.arxiv_2607_25269.bohrRadiusOne_one_one_lt`: proves $R_{1,1,1} < 289 / 1000$.
  - `Papers.arxiv_2607_25269.refinedBohrSumOne_le_one_at_289_div_1000`, `Papers.arxiv_2607_25269.refinedBohrSumOne_id_le_one_complex_at_289_div_1000`, and `Papers.arxiv_2607_25269.not_sharp_bohrRadiusOne_one_one`: prove that `Papers.arxiv_2607_25269.refinedBohrSumOne F μ₁ μ₂ 1 z ≤ 1` holds for all complex Banach spaces `E`, all holomorphic unit-ball maps `F : E → ℂ` into `Metric.closedBall 0 1`, all first-order Banach Schwarz maps `μ₁, μ₂`, and all `‖z‖ ≤ 289 / 1000` (as well as the 1D specialization), disproving optimality of $R_{1,1,1}$.
  - `Papers.arxiv_2607_25269.refinedBohrSumOne_le_one`: proves the inequality of Theorem 3.1 on the stated disk `‖z‖ ≤ bohrRadiusOne m k` for all `1 ≤ m, k`.

### 2. Defining polynomial and optimality heading in Theorem 3.2

* **Source statement (`Banach_4_S_file_.tex`, `arXiv:2607.25269`, Theorem 3.2)**:
  1. The statement of Theorem 3.2 writes $r \le R_{2,m,k}$ and defines $R_{2,m}$ via $r^{3m} - r^{2m} - 2r^m + 1 = 0$, but its displayed defining polynomial for $R_{2,m,k}$ copies the polynomial of $R_{1,m,k}$ ($(1 - r^k)(-1 + 3r^m + r^{2m} - r^{3m}) + 2r^{3k}(1 - r^m)(1 + r^m)^2 = 0$), whereas the proof defines $R_{2,m,k}$ as the smallest positive root of $-(1 - r^{2m})(1 - r^m)(1 - r^k) + r^m(1 - r^k) + r^{3k}(1 + r^m)^2(1 - r^m) = 0$, with $R_{1,m,k} < R_{2,m,k}$.
  2. In the proof section headed *"Sharpness of the Radius $R_{2,m,k}$"*, the argument only establishes $\lim_{b \to 1^-} \mathcal{A}_{F_2}(z, b) = 1$, which holds for every $r \in (0, 1)$ and does not establish optimality of $R_{2,m,k}$.
* **Note**: Theorem 3.2 holds up to the larger radius $R_{2,m,k}$ (`Papers.arxiv_2607_25269.bohrRadiusTwo m k`), and even $R_{2,1,1}$ ($\approx 0.393727$; listed as $0.393730$ in Table 2) can be strictly improved: the Dieudonné–Schwarz quotient argument shows that the inequality of Theorem 3.2 holds across all complex Banach spaces for $\|z\| \le 398 / 1000 > R_{2,1,1}$.
* **Lean verification (`Papers/arxiv_2607_25269/RefinedBohr.lean` & `Radii.lean`)**:
  - `Papers.arxiv_2607_25269.bohrRadiusOne_lt_bohrRadiusTwo` and `Papers.arxiv_2607_25269.bohrRadiusTwo_one_one_lt`: prove $R_{1,m,k} < R_{2,m,k}$ and $R_{2,1,1} < 398 / 1000$.
  - `Papers.arxiv_2607_25269.refinedBohrSumTwo_le_one` and `Papers.arxiv_2607_25269.refinedBohrSumTwo_le_one_of_le_bohrRadiusOne`: prove the inequality of Theorem 3.2 on `‖z‖ ≤ bohrRadiusTwo m k` as well as on the smaller disk `‖z‖ ≤ bohrRadiusOne m k`.
  - `Papers.arxiv_2607_25269.tendsto_refinedBohrSumTwo_extremalMapTwo_one`: proves the radial limit `lim_{b → 1⁻} refinedBohrSumTwo (extremalMapTwo b ℓ) ... = 1`.
  - `Papers.arxiv_2607_25269.refinedBohrSumTwo_le_one_at_398_div_1000`, `Papers.arxiv_2607_25269.refinedBohrSumTwo_id_le_one_complex_at_398_div_1000`, and `Papers.arxiv_2607_25269.not_sharp_bohrRadiusTwo_one_one`: prove that `Papers.arxiv_2607_25269.refinedBohrSumTwo F μ₁ μ₂ 1 z ≤ 1` continues to hold for all `‖z‖ ≤ 398 / 1000`, disproving optimality of $R_{2,1,1}$.

### 3. Domain conventions, necessity of the square in Theorem 3.4, and intermediate proof notes

* **Domain conventions**: The parameters $k, m, N \in \mathbb{N}$ are formalized with explicit lower bounds `1 ≤ k`, `1 ≤ m`, `1 ≤ N` (`ℕ` in `Banach_4_S_file_.tex` denotes positive integers, as used in zero orders and denominator exponents $N - 1$), and `E` is assumed `[CompleteSpace E]` in theorems invoking Banach-space holomorphicity / Cauchy estimates. The unused $\mu_m$ parameter in the statement of Lemma 2.4 is omitted in `Papers.arxiv_2607_25269.refinedBohrTail_le`.
* **Necessity of the square in Theorem 3.4**: Since $R_{3,m,N} < R_{4,m,N}$ (`Papers.arxiv_2607_25269.bohrRadiusThree_lt_bohrRadiusFour`), the un-squared sum `Papers.arxiv_2607_25269.derivBohrSumOne` can strictly exceed $1$ for $\|z\| \le R_{4,m,N}$; `Papers.arxiv_2607_25269.exists_literal_thm4_counterexample` gives an explicit witness on `E = ℂ` with `m = 1`, `N = 2`, `μ = id`, `F = extremalMapTwo (99 / 100) id`, and `z = 38 / 100` (`R_{3,1,2} < 38/100 < R_{4,1,2}`), confirming that the square `|F(μ_m(z))|^2` in Theorem 3.4 is essential.
* **Minor typographical discrepancies in intermediate proof lines**:
  - In Lemma 2.4, the proof writes $\phi$ in place of $\phi_1$ and writes $\sum_{s=2}^\infty |P_s(z)|$ in place of $\sum_{s=2}^\infty |P_s(z)|^2$; the stated inequality of Lemma 2.4 holds verbatim (`Papers.arxiv_2607_25269.refinedBohrTail_le`).
  - In the extremal evaluations for Theorems 3.1 and 3.2, the proof of Theorem 3.1 writes $P_s(z_0) = (-1)^s b^{s-1}(1-b^2) r^s$ instead of $(-1)^{s-1} b^{s-1}(1-b^2)$ (conflicting with $-(-1)^s = (-1)^{s-1}$ on the next line), while the formulas for $D^2 F_1(z)(z^2)$, $DF_2(z)(z)$, $D^2 F_2(z)(z^2)$, and $D^k F_2(z)(z^k)$ omit the leading minus sign (`Defs.lean` proves exact formulas `taylorHomogPoly_extremalMapOne`, `taylorHomogPoly_extremalMapTwo`, `iteratedFDeriv_extremalMapOne_smul`, `iteratedFDeriv_extremalMapTwo_smul`). For the quadratic tail $\sum_{j=2}^\infty |P_j(\mu_k(r z_0))|^2$, both Theorem 3.1 and Theorem 3.2 write the closed form $(1-b^2)^2 r^{2k}/(1-b^2 r^{2k})$ (corresponding to $j \ge 1$) instead of $(1-b^2)^2 b^2 r^{4k}/(1-b^2 r^{2k})$ (`Papers.arxiv_2607_25269.refinedBohrSumOne_extremalMapOne`, `Papers.arxiv_2607_25269.refinedBohrSumTwo_extremalMapTwo`).
  - In Theorems 3.3 and 3.4, several intermediate displays contain minor typos (misprinted formula for $t_3'(x)$ and $n \ge 2$ in place of $k \ge 2$, omitted $\|\mu_m(z)\|^k$ factor, missing parentheses in `|F(\mu_m(z)|^2`, $r^{2mN}$ in place of $r^{mN}$, omitted modulus bars on $(b - r^m)/(1 - br^m)$, $R_{3,m}$ and $R_{4,m}$ for $R_{3,m,N}$ and $R_{4,m,N}$, duplicate `(i)` item label in the remark after Theorem 3.3, and `(1 - br^m)^{N-2}` in $D_4$ requiring $N \ge 2$), and the `b → 1⁻` sharpness limit requires `2 r^m < 1` (for `2 r^m ≥ 1`, `Papers.arxiv_2607_25269.exists_derivBohrSumOne_gt_one_of_gt` and `Papers.arxiv_2607_25269.exists_derivBohrSumTwo_gt_one_of_gt` choose `b` approaching `(2 r^m)⁻¹` from below or cancel `1 - b`).

## Source & Attribution

* **Title**: Improved Bohr inequalities involving Fréchet derivatives associated with Holomorphic mappings in Banach spaces
* **Authors**: Nabadwip Sarkar, Pradip Das
* **Copyright**: Copyright © 2026 Nabadwip Sarkar and Pradip Das (retained by the authors under the Creative Commons Attribution 4.0 International License).
* **Source**: <https://arxiv.org/abs/2607.25269> (`arXiv:2607.25269v2`, v2, staged LaTeX source `Banach_4_S_file_.tex`, dated 2026-09-04).
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: These Lean 4 modules, together with `README.md`, are an AI-generated formalization adapted from the source preprint, translating its definitions, mathematical statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Mathematical scope**: Formalizes all main theorems (`Theorem 3.1`–`Theorem 3.4`), the auxiliary Banach-space Bohr tail lemma (`Lemma 2.4`), the cited unit-disc and Banach-space prerequisites (`Lemma 2.1`, `Lemma 2.2`, `Lemma 2.3`), and the one-dimensional unit-disc remarks in `Banach_4_S_file_.tex`. Numerical root tables and graphical plots (`Table 1`–`Table 4`, `Figure 1`–`Figure 6`) are illustrative in the preprint and are replaced here by proved strict comparisons and rational separation bounds (`Papers.arxiv_2607_25269.bohrRadiusOne_one_one_lt`, `Papers.arxiv_2607_25269.bohrRadiusTwo_one_one_lt`, `Papers.arxiv_2607_25269.bohrRadiusThree_one_two_lt`, `Papers.arxiv_2607_25269.lt_bohrRadiusFour_one_two`).
* **Formalization notes**: Mathematical discrepancies in the compiled preprint—concerning the sharpness claims for Theorems 3.1 and 3.2 and the copied $R_{1,m,k}$ defining polynomial in Theorem 3.2—are documented with Lean refutations and proved statements in `## Formalization Notes`.

## Module Overview

Supporting general complex Banach-space analyticity, unit-disc coefficient bounds, and Schwarz–Pick theory reside in `PaperLib.Analysis.BanachHolomorphic`:

* [`PaperLib/Analysis/BanachHolomorphic/Analyticity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachHolomorphic/Analyticity.lean): Holomorphicity implies analyticity (`C^ω`) on arbitrary complex normed spaces into complete spaces, slice-to-Fréchet iterated derivative formulas, global unit-ball Taylor expansion, `Complex.taylorHomogPoly`, `Complex.HasZeroOrderAt`, and boundary-modulus constancy.
* [`PaperLib/Analysis/BanachHolomorphic/CoefficientBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachHolomorphic/CoefficientBounds.lean): Finite Toeplitz adjoint Parseval bound, Ponnusamy–Vijayakumar–Wirths (`[PVW2021]`) odd/even bounds, Wiener's coefficient bound, and Liu–Liu–Ponnusamy (`[LLP2021]`) weighted tail inequality with Möbius equality witness.
* [`PaperLib/Analysis/BanachHolomorphic/Schwarz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachHolomorphic/Schwarz.lean): `Complex.IsBanachSchwarzMap`, the Banach Schwarz–Pick inequality (`[CHPV]`), the higher-order Banach Schwarz estimate `‖μ z‖ ≤ ‖z‖ ^ k` (`[GK2003]`), and Ruscheweyh's higher-order Schwarz–Pick inequality (`[R1985]`, `[DP2008]`) with diagonal Fréchet slice corollaries.

Paper-specific definitions and theorems live under `Papers/arxiv_2607_25269/`:

* [`Radii.lean`](Papers/arxiv_2607_25269/Radii.lean): Defining polynomials and `sInf` characterizations of $R_{1,m}$, $R_{1,m,k}$, $R_{2,m}$, $R_{2,m,k}$, $R_{3,m,N}$, and $R_{4,m,N}$, strict comparisons (`R_{1,m,k} < R_{2,m,k}`, `R_{3,m,N} < R_{4,m,N}`), and explicit rational bounds.
* [`Defs.lean`](Papers/arxiv_2607_25269/Defs.lean): Norming dual set `T(x)` (`Papers.arxiv_2607_25269.dualNormingSet`), the four Bohr operators (`refinedBohrSumOne`, `refinedBohrSumTwo`, `derivBohrSumOne`, `derivBohrSumTwo`), extremal Möbius and Schwarz maps (`extremalMapOne`, `extremalMapTwo`, `extremalSchwarzMap`), and closed-form radial evaluations.
* [`Auxiliary.lean`](Papers/arxiv_2607_25269/Auxiliary.lean): Homogeneous polynomial Wiener bound, tail summability, the refined Banach-space Bohr tail inequality (`Lemma 2.4`), and combined first/second Fréchet derivative bounds.
* [`RefinedBohr.lean`](Papers/arxiv_2607_25269/RefinedBohr.lean): Theorems 3.1 and 3.2 (including the literal `bohrRadiusOne` corollary and `b → 1⁻` radial limit), Dieudonné–Schwarz quotient extension proofs beyond `bohrRadiusOne 1 1` and `bohrRadiusTwo 1 1` (at `289 / 1000` and `398 / 1000`), and 1D specializations.
* [`DerivativeBohr.lean`](Papers/arxiv_2607_25269/DerivativeBohr.lean): Higher-order Fréchet-derivative tail bound, sharp Bohr theorems 3.3 and 3.4 on `bohrRadiusThree` and `bohrRadiusFour` with sharpness witnesses on every nontrivial complex normed space, explicit counterexample to the un-squared sum at `bohrRadiusFour 1 2`, and 1D specializations.
* [`../arxiv_2607_25269.lean`](Papers/arxiv_2607_25269/): Umbrella module re-exporting all five paper modules.

## Source-to-Lean Mapping

| Source Location (`Banach_4_S_file_.tex`) | Mathematical Result | Lean Declaration(s) |
|:--- |:--- |:--- |
| §1 | Norming dual set $T(x) \ne \emptyset$ | `Papers.arxiv_2607_25269.dualNormingSet`, `Papers.arxiv_2607_25269.nonempty_dualNormingSet` |
| §2, Lemma 2.1 (`[CHPV]`) | Banach Schwarz–Pick estimate | `Complex.norm_le_add_norm_zero_div_one_add_mul`, `Complex.exists_mapsTo_ball_norm_zero_eq_and_norm_eq` |
| §2, Lemma 2.2 (`[DP2008]`, `[R1985]`) | Higher-order Schwarz–Pick estimate | `Complex.norm_iteratedDeriv_le_of_mapsTo_ball` |
| §2, Lemma 2.3 (`[LLP2021]`) | 1D weighted Bohr tail bound | `Complex.tsum_norm_taylorCoeff_mul_pow_add_le`, `Complex.tsum_norm_taylorCoeff_moebius_eq` |
| §2, Lemma 2.4 | Banach-space refined tail bound | `Papers.arxiv_2607_25269.refinedBohrTail_le`, `Papers.arxiv_2607_25269.refinedBohrTail_extremalMapOne_eq` |
| §3, Theorem 3.1 | First refined Banach-space Bohr bound | `Papers.arxiv_2607_25269.refinedBohrSumOne_le_one`, `Papers.arxiv_2607_25269.refinedBohrSumOne_id_le_one_complex` |
| §3, Theorem 3.1 sharpness claim | Persistence beyond $R_{1,1,1}$ (formalization note) | `Papers.arxiv_2607_25269.refinedBohrSumOne_le_one_at_289_div_1000`, `Papers.arxiv_2607_25269.not_sharp_bohrRadiusOne_one_one` |
| §3, Theorem 3.2 | Second refined Banach-space Bohr bound | `Papers.arxiv_2607_25269.refinedBohrSumTwo_le_one`, `Papers.arxiv_2607_25269.refinedBohrSumTwo_le_one_of_le_bohrRadiusOne`, `Papers.arxiv_2607_25269.tendsto_refinedBohrSumTwo_extremalMapTwo_one` |
| §3, Theorem 3.2 sharpness heading | Persistence beyond $R_{2,1,1}$ (formalization note) | `Papers.arxiv_2607_25269.refinedBohrSumTwo_le_one_at_398_div_1000`, `Papers.arxiv_2607_25269.not_sharp_bohrRadiusTwo_one_one` |
| §3, Theorem 3.3 | Higher-order derivative Bohr bound & sharpness | `Papers.arxiv_2607_25269.tsum_inv_factorial_mul_norm_iteratedFDeriv_le`, `Papers.arxiv_2607_25269.derivBohrSumOne_le_one`, `Papers.arxiv_2607_25269.exists_derivBohrSumOne_gt_one_of_gt`, `Papers.arxiv_2607_25269.derivBohrSumOne_id_le_one_complex` |
| §3, Theorem 3.4 | Refined higher-order derivative bound, sharpness & counterexample | `Papers.arxiv_2607_25269.derivBohrSumTwo_le_one`, `Papers.arxiv_2607_25269.exists_derivBohrSumTwo_gt_one_of_gt`, `Papers.arxiv_2607_25269.exists_literal_thm4_counterexample`, `Papers.arxiv_2607_25269.derivBohrSumTwo_id_le_one_complex` |

## Verification

Run from the repository root:

```bash
lake build PaperLib.Analysis.BanachHolomorphic 'Papers.arxiv_2607_25269'
lake exe runLinter --no-build PaperLib.Analysis.BanachHolomorphic 'Papers.arxiv_2607_25269'
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2607_25269'
```
