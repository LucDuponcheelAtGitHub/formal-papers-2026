# Non-Archimedean Cauchy-Schwarz Angle-Length and Chebyshev Arithmetic Mean Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Mahesh Krishna, *Non-Archimedean Cauchy-Schwarz Angle-Length and Chebyshev Arithmetic Mean Inequalities*, `arXiv:2608.05194v1` (`math.GM`, 2026).

## Formalization Notes

All references below are to the compiled LaTeX source `CHEBYSHEV.tex` of K. Mahesh Krishna, *Non-Archimedean Cauchy-Schwarz Angle-Length and Chebyshev Arithmetic Mean Inequalities* (`arXiv:2608.05194v1`).

### 1. Missing Unit Weight Normalization in Infinite Weighted Chebyshev Inequality (Section 2, Theorem 2.8 at lines 399–408)

- **Source statement**: For a non-Archimedean valued field $\mathbb{K}$, a sequence $\{r_j\}_{j=1}^\infty \subseteq \mathbb{K}$ with $\sum_{j=1}^\infty r_j \in \mathbb{K}$, and null sequences $\{a_j\}_{j=1}^\infty, \{b_j\}_{j=1}^\infty \subseteq \mathbb{K}$, the theorem states
  $$\left|\sum_{j=1}^\infty r_j a_j\right|\left|\sum_{k=1}^\infty r_k b_k\right| \le \max\left\{\left|\sum_{j=1}^\infty r_j a_j b_j\right|,\; \max_{1 \le j < k < \infty} |r_j||r_k||a_j - a_k||b_j - b_k|\right\}.$$
- **Note**: Without the unit weight normalization $\sum_{j=1}^\infty r_j = 1$ (present in the finite counterpart Theorem 2.6 at line 360 and in the Archimedean counterpart Theorem 1.6 at line 185), the right-hand side is missing the factor $\left|\sum_{k=1}^\infty r_k\right|$ (which appears in the immediately following Corollary 2.9 at lines 409–418).
- **Counterexample (`Papers.arxiv_2608_05194.counterexample_unnormalized_weighted_infinite`)**: Over $\mathbb{K} = \mathbb{Q}_2$, take $r_1 = 2^{-1}$ ($|r_1|_2 = 2$) with $r_j = 0$ for $j \ge 2$, and $a_1 = b_1 = 1$ with $a_j = b_j = 0$ for $j \ge 2$. Then $\sum_{j=1}^\infty r_j = 2^{-1} \in \mathbb{Q}_2$ and $a_j, b_j \to 0$, while the left-hand side equals $|2^{-1}|_2 \cdot |2^{-1}|_2 = 4$ and the right-hand side equals $\max\{|2^{-1}|_2, 0\} = 2 < 4$.
- **Amended formalization**:
  - `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_weighted_infinite` proves the stated inequality under the normalization `HasSum r 1` ($\sum_{j=1}^\infty r_j = 1$).
  - `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_weighted_infinite_general` proves the unnormalized version with `‖∑' k, r k‖ * ‖∑' j, r j * a j * b j‖` on the right-hand side.

### 2. Missing Unit Weight Normalization in Infinite Reverse Weighted Chebyshev Inequality (Section 2, Theorem 2.10 at lines 419–429)

- **Source statement**: For a non-Archimedean valued field $\mathbb{K}$ and null sequences $\{r_j\}_{j=1}^\infty, \{a_j\}_{j=1}^\infty, \{b_j\}_{j=1}^\infty \subseteq \mathbb{K}$, the theorem states
  $$\left|\sum_{j=1}^\infty r_j a_j b_j\right| \le \max\left\{\left|\sum_{j=1}^\infty r_j a_j\right|\left|\sum_{k=1}^\infty r_k b_k\right|,\; \max_{1 \le j < k < \infty} |r_j r_k (a_j - a_k)(b_j - b_k)|\right\}.$$
- **Note**: The printed proof (line 431) begins *"Without loss of generality, we assume that $\sum_{j=1}^\infty r_j = 1$"*, but scaling $r_j$ by $c \ne 0$ scales the left-hand side by $|c|$ and the right-hand side by $|c|^2$, so the inequality is not homogeneous in $r$ when $\sum_{j=1}^\infty r_j \ne 1$.
- **Counterexample (`Papers.arxiv_2608_05194.counterexample_unnormalized_reverse_weighted_infinite`)**: Over $\mathbb{K} = \mathbb{Q}_2$, take $r_1 = 2$ ($|r_1|_2 = 1/2$) with $r_j = 0$ for $j \ge 2$, and $a_1 = b_1 = 1$ with $a_j = b_j = 0$ for $j \ge 2$. Then $r_j, a_j, b_j \to 0$, while the left-hand side equals $|2|_2 = 1/2$ and the right-hand side equals $\max\{|2|_2^2, 0\} = 1/4 < 1/2$.
- **Amended formalization**:
  - `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_reverse_weighted_infinite` proves the stated inequality under `HasSum r 1` ($\sum_{j=1}^\infty r_j = 1$).
  - `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_reverse_weighted_infinite_general` proves the unnormalized version with `‖∑' k, r k‖ * ‖∑' j, r j * a j * b j‖` on the left-hand side.

### 3. Nonzero Characteristic Guard in Finite Chebyshev and Reverse Chebyshev Corollaries (Section 1, Theorem 1.3 at lines 130–148; Section 2, Theorem 2.5 at lines 321–358 and Corollary 2.11 at lines 450–462)

- **Source statement**: Line 453 writes
  $$\left|\sum_{j=1}^n a_j b_j\right| \le \frac{1}{|n|} \max\left\{\left|\sum_{j=1}^n a_j\right|\left|\sum_{k=1}^n b_k\right|,\; \max_{1 \le j < k \le n} |a_j - a_k||b_j - b_k|\right\}.$$
- **Formalization note**: Dividing by $|n|$ or $n$ requires `(n : K) ≠ 0` (which holds whenever $\operatorname{char}(\mathbb{K}) \nmid n$, and in particular for all $n \ge 1$ in characteristic $0$). The sum-form inequalities (`chebyshev_finite`, `nonarchimedean_chebyshev_finite`, and `nonarchimedean_chebyshev_reverse_finite_unscaled`) are formalized unconditionally for all $n \in \mathbb{N}$. The divided inequality (`nonarchimedean_chebyshev_reverse_finite`) and the two non-Archimedean `arithmeticMean` inequalities (`nonarchimedean_chebyshev_arithmeticMean_finite` and `nonarchimedean_chebyshev_reverse_arithmeticMean_finite`) include the explicit hypothesis `(hn : (n : K) ≠ 0)`, while `chebyshev_arithmeticMean_finite` over `ℝ` includes `(hn : n ≠ 0)`. `witness_positive_char_natCast_zero` exhibits `ZMod 2` with the trivial ultrametric valuation and `n = 2`, witnessing `0 < n` with `(n : K) = 0` so that `1 / |n|` and `arithmeticMean` are undefined in positive characteristic when $\operatorname{char}(\mathbb{K}) \mid n$.

### 4. Completeness Hypothesis in Infinite Non-Archimedean Series Theorems (Section 2, Theorems 2.3, 2.4, 2.8, Corollary 2.9, and Theorem 2.10)

- **Source convention**: The paper's definition of a non-Archimedean valued field at the beginning of Section 2 omits completeness, while Theorems 2.3, 2.4, 2.8, Corollary 2.9, and Theorem 2.10 pass to infinite series $\sum_{j=1}^\infty$ of null-term products.
- **Formalization note**: In an incomplete non-Archimedean valued field, null sequences need not be summable. Accordingly, the six infinite non-Archimedean series theorems assuming only nullness (`nonarchimedean_cauchy_schwarz_infinite`, `nonarchimedean_cauchy_schwarz_reverse_infinite`, `nonarchimedean_chebyshev_weighted_infinite`, `nonarchimedean_chebyshev_weighted_infinite_general`, `nonarchimedean_chebyshev_reverse_weighted_infinite`, and `nonarchimedean_chebyshev_reverse_weighted_infinite_general`) include `[CompleteSpace K]`. `witness_incomplete_non_summable_null_product` constructs explicit null sequences `a, b` over the incomplete `2`-adic rational field `ℚ` for which `a ^ 2` and `b ^ 2` are summable while `a * b` is not summable (`¬ Summable (fun j ↦ a j * b j)`), showing that the infinite series $\sum_{j=1}^\infty a_j b_j$ fails to converge in `ℚ` without `[CompleteSpace K]` or explicit summability hypotheses (whereas in the completion `ℚ_[2]`, all three series converge and the reverse Cauchy-Schwarz inequality holds). Completeness-free variants (`nonarchimedean_cauchy_schwarz_infinite_of_summable`, `nonarchimedean_cauchy_schwarz_reverse_infinite_of_summable`, `nonarchimedean_chebyshev_weighted_infinite_general_of_summable`, `nonarchimedean_chebyshev_weighted_infinite_of_summable`, `nonarchimedean_chebyshev_reverse_weighted_infinite_general_of_summable`, and `nonarchimedean_chebyshev_reverse_weighted_infinite_of_summable`) are also proved without `[CompleteSpace K]` under explicit `Summable` hypotheses.

## Source & Attribution

- **Title**: *Non-Archimedean Cauchy-Schwarz Angle-Length and Chebyshev Arithmetic Mean Inequalities*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2026 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05194 (`arXiv:2608.05194v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, corollary, and algebraic identity in `CHEBYSHEV.tex` (`arXiv:2608.05194v1`, Sections 1–3) is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.
- Section 3 poses an open question (Problem 3.2, asking for a non-Archimedean analogue of Buzano's angle-length inequality) and displays the Cauchy-Binet identity; the classical Buzano inequality (`buzano_inequality`) and the Cauchy-Binet identity (`cauchy_binet_identity`) are both formalized.
- Two infinite weighted Chebyshev inequalities in Section 2 (`CHEBYSHEV.tex`, lines 399–408 and 419–429) require unit weight normalization $\sum_{j=1}^\infty r_j = 1$ (or an explicit factor $|\sum_{k=1}^\infty r_k|$) as stated; both the normalized versions and the unnormalized general versions are proved, and compiling `2`-adic counterexamples over `ℚ_[2]` are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_05194/Defs.lean` | `arithmeticMean`, `strictOrderPairs`, finite pairwise maxima (`maxEntryNorm`, `maxPairNormSq`, `maxDiffPairNorm`, `maxWeightedDiffPairNorm`, `maxWeightedDiffProdNorm`), infinite suprema (`iSupPairNormSq`, `iSupWeightedDiffPairNorm`, `iSupWeightedDiffProdNorm`), and characteristic-free `lagrange_identity`, `korkin_identity`, `weighted_korkin_identity`, and `cauchy_binet_identity`. |
| `Papers/arxiv_2608_05194/Archimedean.lean` | Classical real Cauchy-Schwarz (`cauchy_schwarz_finite`, `cauchy_schwarz_infinite`), Chebyshev (`chebyshev_finite`, `chebyshev_arithmeticMean_finite`, `chebyshev_weighted_finite`, `chebyshev_weighted_finite_general`, `chebyshev_weighted_infinite`, `chebyshev_weighted_infinite_general`, `chebyshev_weighted_infinite_antivary`), and Buzano (`buzano_inequality`) inequalities. |
| `Papers/arxiv_2608_05194/NonArchimedeanCauchySchwarz.lean` | Finite and infinite non-Archimedean Cauchy-Schwarz angle-length inequalities (`nonarchimedean_cauchy_schwarz_finite`, `nonarchimedean_cauchy_schwarz_finite_left`, `nonarchimedean_cauchy_schwarz_finite_right`, `nonarchimedean_cauchy_schwarz_infinite`, `nonarchimedean_cauchy_schwarz_infinite_of_summable`) and reverse forms (`nonarchimedean_cauchy_schwarz_reverse_finite`, `nonarchimedean_cauchy_schwarz_reverse_infinite`, `nonarchimedean_cauchy_schwarz_reverse_infinite_of_summable`) over `[NormedField K] [IsUltrametricDist K]`, plus `witness_incomplete_non_summable_null_product`. |
| `Papers/arxiv_2608_05194/NonArchimedeanChebyshev.lean` | Finite, weighted, infinite series (completeness-free `*_of_summable` and `[CompleteSpace K]`), and reverse non-Archimedean Chebyshev arithmetic mean inequalities (`nonarchimedean_chebyshev_finite`, `nonarchimedean_chebyshev_arithmeticMean_finite`, `nonarchimedean_chebyshev_weighted_finite`, `nonarchimedean_chebyshev_weighted_finite_general`, `nonarchimedean_chebyshev_weighted_infinite`, `nonarchimedean_chebyshev_weighted_infinite_general`, `nonarchimedean_chebyshev_reverse_weighted_infinite`, `nonarchimedean_chebyshev_reverse_weighted_infinite_general`, `nonarchimedean_chebyshev_reverse_finite_unscaled`, `nonarchimedean_chebyshev_reverse_finite`, `nonarchimedean_chebyshev_reverse_arithmeticMean_finite`), together with `2`-adic counterexamples, `witness_positive_char_natCast_zero`, and non-vacuity checks over `ℚ_[2]`. |
