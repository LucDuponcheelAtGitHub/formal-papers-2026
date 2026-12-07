# Lean 4 Formalization of *"How to grade the accuracy of the BLAS"* (`arXiv:2609.12307v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled LaTeX source `main_v3_long-version.tex` (`arXiv:2609.12307v1`, James Demmel, Greg Henry, Igor Kozachenko, Julien Langou, Xiaoye Sherry Li, Jason Riedy, Jackson Vanover, *"How to grade the accuracy of the BLAS"*). Both discrepancies below are local, repairable statement issues: the formalization proves genuine-carrier counterexamples to the literal printed bounds and proves the amended bounds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 6.2.2 (`main_v3_long-version.tex:2397-2426`): TRSM-to-GEMM Error Factors

### Literal source statements

Reducing $n \times n$ matrix multiplication $C = A \cdot B$ to solving the $3n \times 3n$ upper-triangular system $T X = [0; 0; I]$ with
$$
T = \begin{bmatrix} I & -D_A^{-1} A & 0 \\ 0 & I & -B D_B^{-1} \\ 0 & 0 & I \end{bmatrix}, \qquad
\hat{X} = \begin{bmatrix} \hat{X}_1 \\ B_s \\ I \end{bmatrix}, \qquad
B_s = B D_B^{-1}, \quad A_s = D_A^{-1} A,
$$
Section 6.2.2 (`main_v3_long-version.tex:2397-2426`) asserts:

- **Grade `C`** (`main_v3_long-version.tex:2397-2405`): $\|E_S\| = (1 / (\|A\| \|B\|)) \|E\| \le g_C(n)$ (omitting $\epsilon$ in line 2403) and $\|E\| \le g_C(n) \epsilon \|A\| \|B\|$ (taking $f_C(n) = g_C(n)$), implicitly treating $\|T\|$ and $\|\hat{X}\|$ as $1$.
- **Grade `B`** (`main_v3_long-version.tex:2406-2412`): $|E_S| \le g_B(n) \mathbf{1}_n \mathbf{1}_n^T$ and $|E| \le g_B(n) \epsilon\,\mathrm{rowmax}(|A|) \mathrm{colmax}(|B|)$, omitting $\epsilon$ in line 2409 and treating $\mathrm{colmax}(|\hat{X}|)$ as $\mathbf{1}_n^T$.
- **Grade `A`** (`main_v3_long-version.tex:2413-2426`): bounds $|\hat{X}_1| \le (2n - 1) |A| |B|$ via a running error bound for direct inner-product GEMM and then writes $|E| \le g_A(3n) \epsilon (|\hat{X}_1| + |A| |B|) \le (2n - 1) g_A(3n) \epsilon |A| |B|$.

### Discrepancy analysis

Because $\hat{X}_1 = A_s B_s + E_S$ sits inside $\hat{X}$ on the right-hand side of the TRSM residual inequality:

1. In Grade `C`, $\|A_s\| \le 1$ and $\|B_s\| \le 1$ yield $\|A_s B_s\| \le n$, so $\|\hat{X}\| \le n + \|E_S\|$ rather than $1$. Solving $\|E_S\| \le g \epsilon (n + \|E_S\|)$ for $g \epsilon < 1$ gives $\|E_S\| \le (n g / (1 - g \epsilon)) \epsilon$, hence factor $n g / (1 - g \epsilon)$ rather than $g$.
2. In Grade `B`, $|A_s| \le \mathbf{1}_{n\times n}$ and $|B_s| \le \mathbf{1}_{n\times n}$ yield $\mathrm{colmax}(|\hat{X}_1|)_j \le n + \mathrm{colmax}(|E_S|)_j$, giving the same factor $n g / (1 - g \epsilon)$ rather than $g$.
3. In Grade `A`, a general Grade-`A` TRSM solver only satisfies the TRSM residual inequality $|E| \le g \epsilon (|\hat{X}_1| + |A| |B|)$, not the separate inner-product running error bound $|\hat{X}_1| \le (2n - 1) |A| |B|$; moreover, dropping the $+ |A| |B|$ term in lines 2424–2425 yields $(2n - 1) g$ instead of $2n g$ even under that hypothesis, and for $n = 1$, $g = 1$ the coefficient $(2n - 1) g = 1$ fails due to self-feedback of $|E|$ inside $|\hat{X}_1|$. Using $|\hat{X}_1| \le |A| |B| + |E|$ directly yields $|E| \le (2 g / (1 - g \epsilon)) \epsilon |A| |B|$ for $g \epsilon < 1$.

### Lean counterexamples and amended bounds (`Papers/arxiv-2609.12307/Equivalence.lean`)

- **Refutations of literal bounds** (under standard Lean axioms):
  - `Papers.arxiv_2609_12307.exists_trsmToGemmC_literal_bound_fails` ($n = 2$, $g = 1$, $A = B = \mathbf{1}_{2 \times 2}$, for every $0 < \epsilon < 1$, taking $\hat{X}_1 = (2 / (1 - \epsilon)) \mathbf{1}_{2 \times 2}$)
  - `Papers.arxiv_2609_12307.exists_trsmToGemmB_literal_bound_fails` ($n = 2$, $g = 1$, $A = B = \mathbf{1}_{2 \times 2}$, for every $0 < \epsilon < 1$)
  - `Papers.arxiv_2609_12307.exists_trsmToGemmA_literal_bound_fails` ($n = 1$, $g = 1$, $A = B = 1$, for every $0 < \epsilon < 1$, taking $\hat{X}_1 = 1 + 2 \epsilon / (1 - \epsilon)$)
- **Amended theorems**:
  - `Papers.arxiv_2609_12307.isGemmGradeC_trsmToGemmC` (`IsGemmGradeC (n * g / (1 - g * eps)) eps`)
  - `Papers.arxiv_2609_12307.isGemmGradeB_trsmToGemmB` (`IsGemmGradeB (n * g / (1 - g * eps)) eps`, for `NeZero n`)
  - `Papers.arxiv_2609_12307.isGemmGradeA_trsmToGemmA` (`IsGemmGradeA (2 * g / (1 - g * eps)) eps`)

---

### 2. Section 8, Theorem 1 (Eq. (14), `main_v3_long-version.tex:2626`): Normwise Cholesky Backward Error Scaling

### Literal source statement

In Section 8 (`main_v3_long-version.tex:2615-2635`), Theorem 1 cites Higham (*Accuracy and Stability of Numerical Algorithms*, Sec. 10.1) and states for unblocked Cholesky factorization $\hat{L} \hat{L}^T \approx A$ on a real $n \times n$ symmetric positive definite matrix $A$ in machine precision $\epsilon$, with $E = \hat{L}\hat{L}^T - A$:
$$
\|E\|_2 = O(n \epsilon) \|A\|_2 \qquad (\text{Eq. (14)}, \text{ line } 2626)
$$
together with $\|x - \hat{x}\|_2 / \|x\|_2 = O(n^2 \epsilon) \kappa(A)$ and the entrywise / equilibrated bounds $|E_{ij}| = O(n \epsilon) (A_{ii} A_{jj})^{1/2}$ and $\|D(x - \hat{x})\|_2 / \|Dx\|_2 = O(n^2 \epsilon) \kappa(H)$ in Eq. (15) (lines 2632–2634).

### Discrepancy analysis

Converting the entrywise bound $|E_{ij}| = O(n \epsilon) (A_{ii} A_{jj})^{1/2}$ to the Euclidean spectral norm incurs an additional factor of $n$ (from $\|E\|_2 \le n \max_{i,j} |E_{ij}|$ and $A_{ii} \le \|A\|_2$), yielding $\|E\|_2 = O(n^2 \epsilon) \|A\|_2$ (specifically `4 n (n + 3) u ‖A‖₂`). No dimension-independent constant $C$ gives $\|E\|_2 \le C n \epsilon \|A\|_2$ in general. Indeed, on a family of $n \times n$ SPD matrices $A$ built from orthogonal Sylvester–Hadamard blocks ($n = 4 \cdot 2^{2r}$, $\|A\|_2 \le 9$, $\kappa_2(A) \le 81$) using operations satisfying `IsFloatRound u` (an adversarial zero-summand relative-drift addition `zdAdd u a c := if c = 0 then a + u * |a| else a + c` satisfying `IsFloatRound u` — distinct from IEEE-754 round-to-nearest-even where `fl(a + 0) = a` — together with exact subtraction, multiplication, division, and square root), all hypotheses of Theorem 1 hold while $\| \hat{L} \hat{L}^T - A \|_2 = \Omega(n^{3/2} u) \|A\|_2$.

*Related formalization note on Theorem 2 (`main_v3_long-version.tex:2817`)*: In the Grade `C` branch of Theorem 2 (`main_v3_long-version.tex:2814-2848`), line 2817 invokes `eqn_E11bnd` to bound $\|E_{1,1}\|_2 \le f(n) \epsilon \|A_{1,1}\|_2 \le f(n) \epsilon \|A\|_2$, and subsequent `maxNorm`-to-spectral conversions on $b \times b$ and $(Nb) \times (Nb)$ tiles contribute factors of $b$ and $Nb$. Because Theorem 2 leaves the polynomial factor $f(n)$ unspecified, these factors are absorbed cleanly into $f(n)$ in the formalized Theorem 2 (`β_C = 4 (N b)(b + 3) u + (N b)(2 g_C + f_C) eps` and `‖E‖_2 ≤ 4 N β_C ‖A‖_2`).

### Lean counterexample and amended Theorem 1

- **Counterexample refuting literal `O(n ε)` in Eq. (14)** (`Papers/arxiv-2609.12307/HadamardCounterexample.lean`, under standard Lean axioms):
  - `Papers.arxiv_2609_12307.not_forall_unblockedCholesky_linear_bndC`: proves that for every `C : ℝ`, there exist a dimension `n` (`NeZero n`), an SPD matrix `A`, vectors `x, b` with `A *ᵥ x = b` and `b ≠ 0`, `0 < u`, `IsFloatRound u`-compliant operations, `UnblockedCholeskyCompletes`, and both condition-number hypotheses of `theorem_one_unblockedCholesky` such that `C * n * u * ‖A‖ < ‖Lhat * Lhatᵀ - A‖`.
- **Amended Theorem 1** (`Papers/arxiv-2609.12307/CholeskyBounds.lean`):
  - `Papers.arxiv_2609_12307.theorem_one_unblockedCholesky`: proves the repaired `‖E‖ ≤ 4 * n * (n + 3) * u * ‖A‖` (`O(n² u)`) bound alongside the `O(n² u) κ_2(A)` forward solve bound, the `O(n u)` entrywise backward bound, and the `O(n² u) κ_2(H)` equilibrated solve bound.

## Source & Attribution

- **Title**: *How to grade the accuracy of the BLAS*
- **Author(s)**: James Demmel, Greg Henry, Igor Kozachenko, Julien Langou, Xiaoye Sherry Li, Jason Riedy, Jackson Vanover
- **Copyright**: Copyright © 2026 James Demmel, Greg Henry, Igor Kozachenko, Julien Langou, Xiaoye Sherry Li, Jason Riedy, Jackson Vanover (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12307 (`arXiv:2609.12307v1`, canonical `arXiv:2609.12307`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical definitions, accuracy grading framework, diagnostic test constructions, reductions, equilibration theorems, unblocked and tiled Cholesky error theorems, and explicit counterexamples of Demmel, Henry, Kozachenko, Langou, Li, Riedy, and Vanover (`main_v3_long-version.tex`, `arXiv:2609.12307v1`).

- **Canonical shared carriers**: Floating-point rounding predicates and IEEE-754 binary64 rounding (`FloatingPoint.IsFloatRound`, `FloatingPoint.rnBinade`, `FloatingPoint.flMatMul`), matrix norms and perturbations (`Matrix.maxNorm`, `Matrix.l2CondNumber`), and `EuclideanSpace ℝ (Fin n)` operator-norm results are reused directly from `Mathlib` and `PaperLib` (`PaperLib.NumericalAnalysis.FloatingPoint.{Basic,Binade,MatrixError}`, `PaperLib.Analysis.Matrix.{Cholesky,Perturbation}`, `PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning`).
- **Source refinements (`## Formalization Notes`)**: Two literal statement discrepancies in `arXiv:2609.12307v1` are both refuted on genuine carriers and proved in amended form — the feedback-corrected TRSM-to-GEMM factors in Section 6.2.2 (`exists_trsmToGemm{C,B,A}_literal_bound_fails` and `isGemmGrade{C,B,A}_trsmToGemm{C,B,A}`), and the $O(n^2 \epsilon)$ normwise backward error exponent in Theorem 1 Eq. (14) (`not_forall_unblockedCholesky_linear_bndC` and `theorem_one_unblockedCholesky`). See [Formalization Notes](#formalization-notes).
- **Prose and empirical benchmark sections**: Sections 1–2 (algorithm taxonomy and adversarial gaming motivation), Section 5 (empirical DGEMM benchmark runs, timing tables, and plots on Perlmutter / NVIDIA A100), and Sections 9–12 (prose discussion of `Inf`/`NaN` exception handling, grading fairness, NVIDIA cuBLAS hybrid range checks, and 10 open problems) contain motivating prose, software/benchmark data, or future-work discussion rather than mathematical theorems to prove.

---

## Module Map

- [Papers/arxiv-2609.12307.lean](Papers/arxiv_2609_12307/) — Umbrella root module publicly re-exporting all 11 submodules below.
- [Grading.lean](Papers/arxiv_2609_12307/Grading.lean) — Table 1 and Section 3: `rowmax`, `colmax`, `gemmError`, `IsGemmGradeA`/`B`/`C`, strict hierarchy `A ⇒ B ⇒ C` (`exists_gradeB_not_gradeA`, `exists_gradeC_not_gradeB`), classical `flMatMul` compliance (`isGemmGradeA_flMatMul`), outer/inner diagonal scaling invariance and counterexamples, Dumitrescu's outer-scaling `C → B` upgrade (`dumitrescuMatMul`, `isGemmGradeB_dumitrescuMatMul`), and Ballard et al.'s inner-scaling bound (`ballardInnerScale`, `maxNorm_ballardInnerScale_mul_le`).
- [Tests.lean](Papers/arxiv_2609_12307/Tests.lean) — Sections 4 and 4.1: diagnostic GEMM test families (`Test_1a`–`1c`, `Test_2a`–`2c`, `Test_3`, `Test_4a`–`4b`), binary64 `rnBinade 53` sequential and tree dot-product reductions (`seqRnDot53_linear_fA`, `treeRnDot53_log_fA`), Ozaki slice truncation (`ozaki_slice_truncation_example`), and quadratic $f_B(n)$ growth (`quadratic_fB_seqRnDot53`).
- [MixedTests.lean](Papers/arxiv_2609_12307/MixedTests.lean) — Sections 3, 4, and 4.1: reference-GEMM `±n` and `±log₂ n` uncertainty (`gemmGrade{A,B,C}_shift_of_ref`, `isGemmGradeA_treeFlMatMul_log`), mixed disjoint-block subtest insertion (`assembleMixedLeft`, `assembleMixedRight`, `assembleMixed_subblock_grades`), and Grade `A` (`O(n)`) vs. Grade `B` (`Ω(n²)`) separation (`quadratic_fB_gradeA_vs_gradeB`).
- [Equivalence.lean](Papers/arxiv_2609_12307/Equivalence.lean) — Sections 6 and 7: TRSM error grades `IsTrsmGradeA`/`B`/`C` and strict hierarchy, TRSM embedding of GEMM and `Test_1` structural zeros, recursive GEMM-to-TRSM (`recUpperTrsm`, `isTrsmGrade{A,B,C}_recUpperTrsm`), TRSM-to-GEMM (`trsmToGemm{C,B,A}`), Section 6.2.2 amended bounds and literal-bound refutations, and BLAS-3 reductions (`trmm`, `gemmtr`, `syrk`, `syr2k`).
- [Equilibration.lean](Papers/arxiv_2609_12307/Equilibration.lean) — Sections 8.0 and 8.1: power-of-2 diagonal scaling `pow2Diag`, LU column scaling invariance (`lu_column_scaling_eq`, `lu_column_scaling_isFloatRound`), Cholesky `D H D` equilibration (`cholDiag`, `cholScaled`, `cholDiag_mul_cholScaled_mul_cholDiag`, `cholScaled_posDef`), and Van der Sluis's condition-number theorem (`l2CondNumber_cholScaled_le`).
- [UnblockedCholesky.lean](Papers/arxiv_2609_12307/UnblockedCholesky.lean) — Section 8: floating-point dot product `flDotFin`, forward/back substitution (`forwardSubst`, `backSubst`) with componentwise backward errors, and `unblockedCholesky` with completion predicate `UnblockedCholeskyCompletes` and Higham-style entrywise error (`unblockedCholesky_entrywise_error`).
- [CholeskyBounds.lean](Papers/arxiv_2609_12307/CholeskyBounds.lean) — Section 8: backward-to-forward Cholesky bridges (`chol_solve_bndA`, `chol_solve_bndC`), Theorem 1 (`theorem_one_unblockedCholesky`), Grade `C` to Grade `A` diagonal scaling upgrade (`cholScaled_gradeC_upgrades_to_gradeA`), and a joint `Fin 2` non-diagonal binary64 non-vacuity witness (`exists_fin2_nonDiag_spd_theorem1_witness`).
- [HadamardCounterexample.lean](Papers/arxiv_2609_12307/HadamardCounterexample.lean) — Section 8 (`eqn:CholBndC`): Sylvester–Hadamard SPD matrix family `sylvesterHadamard` and `not_forall_unblockedCholesky_linear_bndC`, refuting literal $O(n \epsilon)$ spectral backward error in Theorem 1 under all hypotheses of `theorem_one_unblockedCholesky`.
- [TiledCholesky.lean](Papers/arxiv_2609_12307/TiledCholesky.lean) — Section 8 (Algorithm 1 and Theorem 2): block-partitioned `tiledCholesky` and `tiledCholeskySolve`, Grade `B`/`A` accuracy (`theorem_two_tiledCholesky_gradeB`, `theorem_two_tiledCholesky_gradeA`), inductive spectral bound (`tiledCholesky_normwise_bound`), and Grade `C` accuracy (`theorem_two_tiledCholesky_gradeC`).
- [TiledCholeskyWitness.lean](Papers/arxiv_2609_12307/TiledCholeskyWitness.lean) — Section 8 (Theorem 2 separation): Grade `C` vs. Grade `A` separation counterexample (`sepMatA`, `sepGradeCTrsm`, `sepGradeCGemm`, `theorem_two_gradeC_fails_gradeA`).
- [TiledCholeskyBinary64Witness.lean](Papers/arxiv_2609_12307/TiledCholeskyBinary64Witness.lean) — Section 8 (Theorem 2 witness): `Fin 4` (`N = 2`, `b = 2`) binary64 joint non-vacuity witness (`bin64Gemm`, `bin64Trsm`, `tiledWitnessA`, `exists_fin4_nonDiag_spd_theorem2_witness`).
- [Formalization Notes](#formalization-notes) — Detailed documentation of the Section 6.2.2 and Theorem 1 Eq. (14) discrepancies, counterexamples, and amended statements.

---

## Verification

Build, lint, module-system, and axiom checks can be run from the repository root via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_12307'
lake exe axioms --module 'Papers.arxiv_2609_12307'
```
