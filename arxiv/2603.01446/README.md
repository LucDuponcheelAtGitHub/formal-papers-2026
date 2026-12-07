# Non-Archimedean Tarski-Maligranda Inequalities (`arXiv:2603.01446v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of K. Mahesh Krishna, *Non-Archimedean Tarski-Maligranda Inequalities* (`arXiv:2603.01446v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s or imported megatheorems.

## Source & Attribution

- **Title**: Non-Archimedean Tarski-Maligranda Inequalities
- **Author**: K. Mahesh Krishna (School of Mathematics and Natural Sciences, Chanakya University Global Campus, Bengaluru, India)
- **Copyright**: Copyright © 2026 K. Mahesh Krishna (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2603.01446v2 (`arXiv:2603.01446v2`, `math.FA`, staged e-print dated `2026-05-11` in `SOURCE_LICENSE.txt` and `MALIGRANDA.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/ and full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available" basis without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2603_01446/` and `Papers/arxiv_2603_01446.lean`, together with `README.md`, are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2603.01446v1`. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every formalizable definition, auxiliary equation, theorem, specialization, and example in `MALIGRANDA.tex` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Tarski's 1930 Real Equality & Maligranda's 2008 Archimedean Inequalities (Abstract & Section 1)**:
   - Classical reverse-triangle bound (Eq. (1)) $\bigl||r| - |s|\bigr| \le \min\{|r - s|, |r + s|\}$ and Tarski's identity (Eq. (2)) $\bigl||r| - |s|\bigr| = |r - s| + |r + s| - (|r| + |s|)$ for all $r, s \in \mathbb{R}$, contrasted with its failure over $\mathbb{C}$ at $z = 1, w = i$.
   - Maligranda's triangle-inequality refinements (Theorem 1.1, Eqs. (3) and (4)) on real and complex normed linear spaces (`[SeminormedAddCommGroup X] [NormedSpace ℝ X]` and `[RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]`):
     $$\bigl|\|x\| - \|y\|\bigr| \le \|x + y\| + \|x - y\| - (\|x\| + \|y\|) \le \min\{\|x - y\|, \|x + y\|\}$$
     and
     $$\bigl|\|x\| - \|y\|\bigr| \le \|x\| + \|y\| - \bigl|\|x + y\| - \|x - y\|\bigr|,$$
     established for all $x, y \in X$ (generalizing $x, y \in X \setminus \{0\}$), together with higher-dimensional strictness and attainment witnesses on `EuclideanSpace ℝ (Fin 2)` and `Fin 2 → ℝ`.
2. **Non-Archimedean Valued Fields, Non-Archimedean Linear Spaces & Main Inequalities (Section 2, Theorem 2.1)**:
   - Canonical constructors `Papers.arxiv_2603_01446.normedField_ofNonarchimedeanValuation` and `Papers.arxiv_2603_01446.normedAddCommGroup_ofNonarchimedeanNorm` verifying that the paper's valuation and ultrametric norm axioms correspond directly to `Mathlib`'s `[NormedField K] [IsUltrametricDist K]` and `[NormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]`.
   - Theorem 2.1 and all eight numbered proof equations (Eqs. (5)–(12): Eqs. (5)–(8) for the first inequality and Eqs. (9)–(12) for the second inequality) for any ultrametric seminormed vector space $X$ over a normed field $K$ with `ringChar K ≠ 2`:
     $$\bigl|\|x\| - \|y\|\bigr| \le \frac{2}{|2|}\max\{\|x - y\|, \|x + y\|\} - (\|x\| + \|y\|) \le \frac{2}{|2|}\max\{\|x\|, \|y\|\} - (\|x\| + \|y\|)$$
     and
     $$\bigl|\|x\| - \|y\|\bigr| \le \|x\| + \|y\| - \frac{2}{|2|}\bigl|\|x + y\| - \|x - y\|\bigr|,$$
     together with the $|2| = 1$ specialization and its collapsed equality $\bigl|\|x\| - \|y\|\bigr| = 2\max\{\|x - y\|, \|x + y\|\} - (\|x\| + \|y\|)$.
3. **$p$-adic Specializations, Infinite-Dimensional Banach Witnesses & Sharpness (Section 2, Examples 2.2–2.3)**:
   - Example 2.2 over $\mathbb{Q}_2$ (`ℚ_[2]`, where $|2|_2 = 1/2$ and $2/|2|_2 = 4$) and Example 2.3 over $\mathbb{Q}_p$ (`ℚ_[p]` for primes $p > 2$, where $|2|_p = 1$ and $2/|2|_p = 2$).
   - Infinite-dimensionality (`¬ Module.Finite ℚ_[p] C(ℤ_[p], ℚ_[p])`) of the complete ultrametric Banach space $C(\mathbb{Z}_p, \mathbb{Q}_p)$ and explicit linearly independent non-constant witnesses on $C(\mathbb{Z}_2, \mathbb{Q}_2)$ and $C(\mathbb{Z}_3, \mathbb{Q}_3)$.
   - Universal failure of Maligranda's Archimedean inequality in every nontrivial non-Archimedean normed space (`Papers.arxiv_2603_01446.not_forall_archimedean_maligranda`), and sharpness of the characteristic hypothesis `ringChar K ≠ 2` on `ZMod 2`.

## Module Structure & Source Correspondence

All declarations live strictly inside `namespace Papers.arxiv_2603_01446`.

| Module | Source Coverage (`MALIGRANDA.tex`) | Key Declarations (in `Papers.arxiv_2603_01446`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_01446/Archimedean.lean` | Abstract & Section 1 (`lines 80–115`: Eq. (1), Eq. (2), complex failure, Theorem 1.1 and Eqs. (3)–(4)) | `real_abs_abs_sub_abs_le_min`, `real_abs_abs_sub_abs_eq`, `complex_not_forall_abs_norm_sub_norm_eq`, `tarski_maligranda`, `tarski_maligranda_rclike`, `euclideanSpace_exists_strict_tarski_maligranda_fin_two`, `pi_exists_eq_and_strict_tarski_maligranda_fin_two` |
| `Papers/arxiv_2603_01446/NonArchimedean.lean` | Section 2 (`lines 124–209`: non-Archimedean definitions, Theorem 2.1, and Eqs. (5)–(12)) | `normedField_ofNonarchimedeanValuation`, `normedAddCommGroup_ofNonarchimedeanNorm`, `nonarchimedean_tarski_maligranda`, `nonarchimedean_tarski_maligranda_of_norm_two_eq_one`, `abs_norm_sub_norm_eq_of_norm_two_eq_one` |
| `Papers/arxiv_2603_01446/PadicExamples.lean` | Abstract (`line 84`) & Section 2 (`lines 210–234`: Examples 2.2 and 2.3 over $\mathbb{Q}_2$ and $\mathbb{Q}_p$, $p > 2$) | `norm_two_padic_two`, `tarski_maligranda_padic_two`, `norm_two_eq_one_of_two_lt`, `tarski_maligranda_padic_of_two_lt`, `padic_not_finite_continuousMap`, `exists_witness_continuousMap_two`, `exists_witness_continuousMap_three`, `not_forall_archimedean_maligranda`, `ringChar_two_and_norm_two_eq_zero` |
| `Papers/arxiv_2603_01446.lean` | Paper umbrella re-exporting all modules | Exports `Archimedean`, `NonArchimedean`, and `PadicExamples` |

## Formalization Notes

- **Theorem 1.1 (`tarski_maligranda`, `tarski_maligranda_rclike`)**: The source preprint states Theorem 1.1 for nonzero vectors $x, y \in \mathcal{X} \setminus \{0\}$ in a normed linear space. The Lean formalization proves the inequalities unconditionally for all $x, y : X$ in any `[SeminormedAddCommGroup X]` (over `ℝ` and over any `RCLike 𝕜`, covering both `ℝ` and `ℂ`), strictly generalizing the paper statement without altering its content; separate 2-dimensional examples verify strictness and equality attainment on nonzero vectors.
- **Theorem 2.1 (`nonarchimedean_tarski_maligranda`, `nonarchimedean_tarski_maligranda_of_norm_two_eq_one`)**: Formalized for `[SeminormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]`, with `normedField_ofNonarchimedeanValuation` and `normedAddCommGroup_ofNonarchimedeanNorm` establishing direct correspondence with the paper's valuation and norm axioms. In the `‖(2 : K)‖ = 1` specialization, `ringChar K ≠ 2` is deduced automatically from `‖(2 : K)‖ = 1`.
