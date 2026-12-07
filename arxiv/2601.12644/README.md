# On Some Properties of Matrices with Entries Defined by Products of $k$-Fibonacci and $k$-Lucas Numbers (`arXiv:2601.12644v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of `main.tex` (`arXiv:2601.12644v2`), isolated inside `namespace Papers.arxiv_2601_12644`.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source `main.tex`
(`arXiv:2601.12644v2`).

### 1. Index Variable in the Proof of Theorem 3.3 (Section 3.2, line 577)

- **Source location**: `main.tex:577` (`arXiv:2601.12644v2`, Section 3.2, proof of Theorem 3.3).
- **Formalization note**: Line 577 writes the summand on the right-hand side with fixed index $4n - 1$ instead of the running index $4i - 1$, namely
  $$\sum_{i=1}^{n} F_{2i-1} L_{2i} = \sum_{i=1}^{n} F_{4n-1} + n \cdot F_1,$$
  whereas line 573 establishes $F_{2i-1} L_{2i} = F_{4i-1} + F_{-1}$ for each $i$ and line 582 sums $F_{4i-1}$.
- **Lean counterexample**: `Papers.arxiv_2601_12644.not_forall_batailleMatrix_trace_literal` and `Papers.arxiv_2601_12644.batailleMatrix_trace_literal_eval` in [`Errata.lean`](Papers/arxiv_2601_12644/Errata.lean). At $n = 2$ over $\mathbb{Q}$, $\mathrm{Tr}(A_2) = 17$, whereas $\sum_{i=1}^2 F_7 + 2 F_1 = 2 \cdot 13 + 2 = 28 \neq 17$.
- **Formalized statement**: `Papers.arxiv_2601_12644.batailleMatrix_trace_eq_sum_fib_four_mul_sub_one` in [`Errata.lean`](Papers/arxiv_2601_12644/Errata.lean) proves $\mathrm{Tr}(A_n) = \sum_{i=1}^n F_{4i-1} + n F_1$ for all $n \ge 0$ over any commutative semiring $R$.

### 2. Omitted Grouping Parentheses in Lemma 3.5 (Section 3.3, line 604)

- **Source location**: `main.tex:604` (`arXiv:2601.12644v2`, Section 3.3, Lemma 3.5; repeated in display equations at lines 630, 634, 710, 718, 793, 796, 798, 816, and 820).
- **Note**: The stated formula omits grouping parentheses around the negated sum, writing
  $$p(\lambda) = -(2 - \lambda)^{n-1}\left(\lambda - \sum_{i=1}^{n-1} F_{2i} L_{2i-1} + F_{2n-1} L_{2n}\right)$$
  instead of $\lambda - \left(\sum_{i=1}^{n-1} F_{2i} L_{2i-1} + F_{2n-1} L_{2n}\right)$. Line 625 of the $n = 2$ base case and line 733 of the inductive step group the two terms together before subtracting from $\lambda$.
- **Lean counterexample**: `Papers.arxiv_2601_12644.not_forall_batailleMatrix_det_sub_smul_literal` and `Papers.arxiv_2601_12644.batailleMatrix_det_sub_smul_literal_eval` in [`Errata.lean`](Papers/arxiv_2601_12644/Errata.lean). At $n = 2$ (satisfying $n \ge 2$) and $\lambda = 0$ over $\mathbb{Q}$, $\det(A_2 - 0 \cdot I_2) = 30$, whereas the unparenthesized literal formula evaluates to $-(2 - 0)^1 (0 - 1 + 14) = -26 \neq 30$.
- **Formalized statement**: `Papers.arxiv_2601_12644.batailleMatrix_det_sub_smul` and `Papers.arxiv_2601_12644.batailleMatrix_charpoly` in [`Generic.lean`](Papers/arxiv_2601_12644/Generic.lean) prove the parenthesized identity for all $n \ge 1$ over any commutative ring $R$.

### 3. Summation Upper Limit in the Proof of Theorem 3.6 (Section 3.3, lines 825 and 837)

- **Source location**: `main.tex:825` and `837` (`arXiv:2601.12644v2`, Section 3.3, proof of Theorem 3.6).
- **Formalization note**: When reading off $\lambda_2$ from the characteristic polynomial, lines 825 and 837 write the upper summation limit as $n$ instead of $n - 1$, namely $\lambda_2 = \sum_{i=1}^n F_{2i} L_{2i-1} + F_{2n-1} L_{2n}$, whereas lines 829 and 838 immediately expand only the $n - 1$ summands $\sum_{i=1}^{n-1} F_{4i-1} - (n - 1) F_1$.
- **Lean counterexample**: `Papers.arxiv_2601_12644.not_forall_batailleEigenvalue₂_literal_sum_top_n` and `Papers.arxiv_2601_12644.batailleEigenvalue₂_literal_sum_top_n_eval` in [`Errata.lean`](Papers/arxiv_2601_12644/Errata.lean). At $n = 2$ over $\mathbb{Q}$, $\sum_{i=1}^2 F_{2i} L_{2i-1} + F_3 L_4 = (1 + 12) + 14 = 27$, whereas $\lambda_2 = 15 \neq 27$.
- **Formalized statement**: `Papers.arxiv_2601_12644.batailleEigenvalue₂_eq_sum_pred_add` in [`Errata.lean`](Papers/arxiv_2601_12644/Errata.lean) proves $\sum_{i=1}^{n-1} F_{2i} L_{2i-1} + F_{2n-1} L_{2n} = \lambda_2$ for all $n \ge 1$.

### 4. Omitted Addition Operator in Theorem 4.9 (Section 4.4, line 1203)

- **Source location**: `main.tex:1203` (`arXiv:2601.12644v2`, Section 4.4, Theorem 4.9).
- **Note**: The displayed equation omits the $+$ operator between $2^m I_n$ and $\frac{\lambda_2^m - 2^m}{\lambda_2 - 2} \cdot \mathbf{1} \cdot v^T$, writing
  $$A_{k,n}^m = 2^m I_n \frac{\lambda_2^m - 2^m}{\lambda_2 - 2} \cdot \mathbf{1} \cdot v^T$$
  rather than $2^m I_n + \frac{\lambda_2^m - 2^m}{\lambda_2 - 2} \cdot \mathbf{1} \cdot v^T$ (which appears with the $+$ operator on line 1232 of the proof).
- **Lean counterexample**: `Papers.arxiv_2601_12644.not_forall_fibLucasMatrix_pow_literal` and `Papers.arxiv_2601_12644.fibLucasMatrix_pow_literal_eval` in [`Errata.lean`](Papers/arxiv_2601_12644/Errata.lean). For $k = 1$, $n = 2$, $m = 1$ over $\mathbb{Q}$ (satisfying $k \ge 1$, $n \ge 2$, $m \ge 1$), $(A_{1,2}^1)_{0,0} = F_1 L_2 = 3$, whereas the literal product $(2^1 I_2)\bigl(\frac{\lambda_2^1 - 2^1}{\lambda_2 - 2} \mathbf{1} v^T\bigr)$ has $(0,0)$-entry $2 \cdot F_2 L_1 = 2 \neq 3$.
- **Formalized statement**: `Papers.arxiv_2601_12644.fibLucasMatrix_pow` in [`General.lean`](Papers/arxiv_2601_12644/General.lean) and `Papers.arxiv_2601_12644.batailleMatrix_pow` in [`Generic.lean`](Papers/arxiv_2601_12644/Generic.lean) prove the additive formula for all $k \ge 1$, $n \ge 1$, and $m \ge 0$ over any characteristic-zero field $K$ (with a division-free commutative-semiring form in `Papers.arxiv_2601_12644.fibLucasMatrix_pow_ring`).

### 5. Dimension Hypothesis $n \ge 2$ in Theorems 3.6 and 4.4 (Sections 3.3 and 4.3)

- **Source location**: `main.tex:807–812` (`arXiv:2601.12644v2`, Section 3.3, Theorem 3.6) and `main.tex:1042–1048` (`arXiv:2601.12644v2`, Section 4.3, Theorem 4.4).
- **Formalization note**: Theorems 3.6 and 4.4 state that $A_n$ and $A_{k,n}$ have "exactly two distinct eigenvalues" ($\lambda_1 = 2$ with multiplicity $n - 1$ and $\lambda_2$ with multiplicity $1$), without explicitly stating $n \ge 2$. When $n = 1$, the multiplicity $n - 1$ of $\lambda_1 = 2$ is $0$, so the $1 \times 1$ matrix has only the single eigenvalue $\lambda_2$ (e.g., $A_1 = (3)$ has spectrum $\{3\}$).
- **Formalized statement**: `Papers.arxiv_2601_12644.batailleMatrix_rootMultiplicity_two`, `Papers.arxiv_2601_12644.batailleMatrix_rootMultiplicity_eigenvalue₂`, `Papers.arxiv_2601_12644.fibLucasMatrix_rootMultiplicity_two`, and `Papers.arxiv_2601_12644.fibLucasMatrix_rootMultiplicity_eigenvalue₂` establish the algebraic multiplicities for all $n \ge 1$ (and $k \ge 1$), while the two-element spectrum characterizations (`Papers.arxiv_2601_12644.mem_spectrum_batailleMatrix_iff`, `Papers.arxiv_2601_12644.spectrum_batailleMatrix_eq`, `Papers.arxiv_2601_12644.mem_spectrum_fibLucasMatrix_iff`, and `Papers.arxiv_2601_12644.spectrum_fibLucasMatrix_eq`) explicitly include the hypothesis $n \ge 2$.

### 6. Notation Typo in Corollary 4.6 (Section 4.3, lines 1141–1150)

- **Source location**: `main.tex:1141–1150` (`arXiv:2601.12644v2`, Section 4.3, Corollary 4.6 and the preceding sentence).
- **Formalization note**: The text introducing Corollary 4.6 and the corollary statement write $A_n$ and $G_{A_n}$ in place of $A_{k,n}$ and $G_{A_{k,n}}$, whereas the displayed energy formula depends on $k$ via $F_{k,4n+3}$, $F_{k,4n-1}$, $F_{k,5}$, and $L_{k,4}$ and is derived from Theorem 4.4.
- **Formalized statement**: `Papers.arxiv_2601_12644.fibLucasGraph_energy` and `Papers.arxiv_2601_12644.fibLucasGraph_energy_eq_trace` in [`General.lean`](Papers/arxiv_2601_12644/General.lean) formalize the intended statement for the directed multigraph $G_{A_{k,n}}$ (`fibLucasGraph k n`) for all $k \ge 1$ and $n \ge 1$.

### 7. Positive-Exponent Hypothesis $m \ge 1$ in Lemma 4.8 (Section 4.4, lines 1165–1167)

- **Source location**: `main.tex:1165–1167` (`arXiv:2601.12644v2`, Section 4.4, Lemma 4.8).
- **Formalization note**: Lemma 4.8 states $P^k = (v^T \mathbf{1})^{k-1} P$ for every $k \in \mathbb{N}$ (written with exponent variable $m$ in Lean to avoid collision with the $k$-Fibonacci parameter). Since $P^0 = I_n$ while $P = \mathbf{1} v^T$ has rank $1$, the identity requires $m \ge 1$ (and in the proof of Theorem 4.9, Lemma 4.8 is applied only for $1 \le k \le m$).
- **Formalized statement**: `Papers.arxiv_2601_12644.vecMulVec_pow_of_pos` in [`RankOneMatrix.lean`](Papers/arxiv_2601_12644/RankOneMatrix.lean) and `Papers.arxiv_2601_12644.fibLucasRankOne_pow` in [`General.lean`](Papers/arxiv_2601_12644/General.lean) prove the identity under the explicit hypothesis $m \ge 1$.

## Source & Attribution

- **Title**: *On Some Properties of Matrices with Entries Defined by Products of $k$-Fibonacci and $k$-Lucas Numbers*
- **Author(s)**: Pedro Fernando Fernández Espinosa, Maritza Liliana Arciniegas Torres, and Camilo Andrés Acevedo Cadena
- **Copyright**: Copyright © 2026 Pedro Fernando Fernández Espinosa, Maritza Liliana Arciniegas Torres, and Camilo Andrés Acevedo Cadena (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2601.12644](https://arxiv.org/abs/2601.12644) (`arXiv:2601.12644v2`, arXiv math.CO, January 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided "as-is" without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2601_12644.lean` and `Papers/arxiv_2601_12644/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2601.12644v2`, translating and formalizing the paper's definitions, lemmas, theorems, corollaries, and numerical examples, including repaired forms of the displayed statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all definitions, preliminaries, theorems, lemmas, corollaries, and numerical sequence/table checks of Sections 2–4 of `main.tex` (`arXiv:2601.12644v2`), built directly on canonical library carriers (`Nat.fib`, `Nat.lucas` in `PaperLib.Data.Nat.Zeckendorf`, `LinearRecurrence.horadam` in `PaperLib.Algebra.LinearRecurrence.Horadam`, `LinearRecurrence.lucasU`/`lucasV` in `PaperLib.Algebra.LinearRecurrence.Lucas`, `PaperLib.LinearAlgebra.Matrix.Woodbury`, `DirectedMultigraph` in `PaperLib.Combinatorics.MatrixTree.Directed`, `Matrix.charpolyEnergy` in `PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy`, and `Matrix.realSpectralRadius` in `PaperLib.Probability.Queueing.HypoexponentialRate`).
- **Formalization notes**: Four statement/proof-display discrepancies in `arXiv:2601.12644v2` are documented with compiling Lean counterexamples on `batailleMatrix` and `fibLucasMatrix` alongside their sharp amended statements in [`Errata.lean`](Papers/arxiv_2601_12644/Errata.lean), together with boundary-condition and notation clarifications for Theorems 3.6 and 4.4, Corollary 4.6, and Lemma 4.8 in `## Formalization Notes`.

## Module Mapping

- Umbrella module: [`Papers/arxiv_2601_12644.lean`](Papers/arxiv_2601_12644/) (`Papers.arxiv_2601_12644`)

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_2601_12644.*`) |
|:--- |:--- |:--- |
| [`RankOneMatrix.lean`](Papers/arxiv_2601_12644/RankOneMatrix.lean) | Preliminaries on spectral radius and graph energy (lines 388–400) and rank-one-plus-scalar matrix algebra | `vecMulVec_pow_of_pos`, `smul_one_add_vecMulVec_pow`, `smul_one_add_vecMulVec_pow_eq_div`, `charpoly_smul_one_add_vecMulVec`, `det_smul_one_add_vecMulVec`, `inv_smul_one_add_vecMulVec`, `mem_spectrum_smul_one_add_vecMulVec_iff`, `realSpectralRadius_eq_max_norm_roots`, `realSpectralRadius_smul_one_add_vecMulVec`, `charpolyEnergy_smul_one_add_vecMulVec`, `dirMultigraphAdjMatrix`, `dirMultigraphOfNatMatrix`, `dirMultigraphEnergy`, `dirMultigraphSpectralRadius` |
| [`Preliminaries.lean`](Papers/arxiv_2601_12644/Preliminaries.lean) | Section 2 (lines 167–387): $k$-Fibonacci and $k$-Lucas numbers, Tables 1–2, OEIS checks, Theorem 2.1, Corollary 2.2, Theorem 2.3, Theorem 2.4 | `kFib`, `kLucas`, `kFib_cast_eq_horadam`, `kLucas_cast_eq_horadam`, `kFib_one_eq_fib`, `kLucas_one_eq_lucas`, `kFib_two`–`kFib_eight`, `kLucas_two`–`kLucas_seven`, `kFib_oeis_examples`, `kLucas_oeis_examples`, `kFib_mul_kLucas_sub_kFib_mul_kLucas`, `fib_mul_lucas_sub_fib_mul_lucas`, `sum_fib_mul_lucas_add_eq`, `mul_sum_kFib_mul_kLucas_add`, `sum_kFib_mul_kLucas_eq` |
| [`General.lean`](Papers/arxiv_2601_12644/General.lean) | Section 4 (lines 889–1282): $k$-Fibonacci–$k$-Lucas matrices $A_{k,n}$ (Definition 4.1), decomposition (Remark 4.7), determinant (Theorem 4.2), trace (Theorem 4.3), spectrum (Theorem 4.4), spectral radius (Corollary 4.5), energy (Corollary 4.6), powers (Lemma 4.8, Theorem 4.9), inverse (Theorem 4.10), and all Section 4 Table 1 checks | `fibLucasMatrix`, `fibLucasGraph`, `fibLucasEigenvalue₂`, `fibLucasMatrix_eq_rankOne_add_two_smul_one`, `fibLucasMatrix_det`, `fibLucasMatrix_trace`, `mem_spectrum_fibLucasMatrix_iff`, `fibLucasMatrix_realSpectralRadius_eq`, `fibLucasGraph_spectralRadius`, `fibLucasGraph_energy`, `fibLucasRankOne_pow`, `fibLucasMatrix_pow`, `isUnit_fibLucasMatrix`, `fibLucasMatrix_inv`, `det_table_examples`, `trace_table_examples`, `eigenvalue₂_table_examples` |
| [`Generic.lean`](Papers/arxiv_2601_12644/Generic.lean) | Section 3 (lines 403–886): Michel Bataille's matrices $A_n$, row-reduced form $\bar{A}_n$, determinant (Theorem 3.1), trace (Theorem 3.3), characteristic polynomial (Lemma 3.5), spectrum (Theorem 3.6), spectral radius (Corollary 3.8), energy (Corollary 3.9), powers, inverse, and sequence checks | `batailleMatrix`, `batailleReducedMatrix`, `batailleReducedMatrix_det_eq`, `batailleReducedMatrix_det`, `five_mul_batailleMatrix_det_eq`, `batailleMatrix_det`, `batailleMatrix_trace`, `batailleMatrix_det_sub_smul`, `batailleMatrix_charpoly`, `mem_spectrum_batailleMatrix_iff`, `batailleMatrix_realSpectralRadius_eq`, `batailleGraph_spectralRadius`, `batailleGraph_energy`, `batailleGraph_energy_eq_trace`, `batailleMatrix_pow`, `batailleMatrix_inv`, `batailleMatrix_det_examples`, `batailleMatrix_trace_examples`, `batailleEigenvalue₂_examples` |
| [`Errata.lean`](Papers/arxiv_2601_12644/Errata.lean) | Counterexamples and sharp amended statements for `arXiv:2601.12644v2` | `not_forall_batailleMatrix_trace_literal`, `batailleMatrix_trace_eq_sum_fib_four_mul_sub_one`, `not_forall_batailleMatrix_det_sub_smul_literal`, `not_forall_batailleEigenvalue₂_literal_sum_top_n`, `batailleEigenvalue₂_eq_sum_pred_add`, `not_forall_fibLucasMatrix_pow_literal` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2601_12644
lake exe axioms --module Papers.arxiv_2601_12644
```
