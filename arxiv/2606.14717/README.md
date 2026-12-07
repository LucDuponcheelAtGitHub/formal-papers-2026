# The $M$-Matrix Group Inverse Problem for Recoverable Complete Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Angeles Carmona, Andrés M. Encinas, Sweta Patra, and K. C. Sivakumar, *The $M$-matrix group inverse problem for recoverable complete networks* (`arXiv:2606.14717v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled text of `complete.tex` in `arXiv:2606.14717v1`.

### 1. Missing Range and Normalization Hypotheses in Lemma 4.4

- **Source location**: Section 4, Lemma 4.4 (`complete.tex` lines 438–442, citing Baksalary–Baksalary–Trenkler 2003, Theorem 2.1).
- **Note**: The lemma states that for any symmetric matrix $A \in M_n(\mathbb{R})$ and $b \in \mathbb{R}^n$ with $f := A^\# b \neq 0$ and $\delta := \|f\|^2$, the group inverse of $M := A - b b^\top$ equals
  $$M^\# = A^\# - \frac{1}{\delta} f f^\top A^\# - \frac{1}{\delta} A^\# f f^\top + \frac{f^\top A^\# f}{\delta^2} f f^\top.$$
  This identity requires the two additional conditions $b \in \operatorname{range}(A)$ and $b^\top A^\# b = 1$ (which hold in the paper's subsequent application in Lemma 4.5, where $A = D$ is invertible and $b = c$ satisfies $c^\top D^{-1} c = 1$). Without $b^\top A^\# b = 1$, the right-hand side is not even a reflexive inverse of $M$.
- **Lean counterexample**: [`drazinInverse_sub_vecMulVec_counterexample_invertible`](Papers/arxiv_2606_14717/RecoverableComplete.lean#L908-L947) exhibits $A = I_2$ (symmetric, invertible) and $b = (1/2, 0)^\top$ with $f = A^\# b = b \neq 0$, where $(A - b b^\top)^\# = \operatorname{diag}(4/3, 1)$ has $(0, 0)$-entry $4/3$, whereas the unnormalized formula yields $(0, 0)$-entry $0$.
- **Amended formalization**: [`drazinInverse_sub_vecMulVec`](Papers/arxiv_2606_14717/RecoverableComplete.lean#L734-L904) assumes `hb_range : b ∈ Set.range A.mulVec` and `hb_unit : b ⬝ᵥ (drazinInverse A *ᵥ b) = 1` alongside `hSymm : A.IsSymm` and `hf : drazinInverse A *ᵥ b ≠ 0`, and proves the formula via the orthogonal projector $P = I - \delta^{-1} f f^\top$ (`P * drazinInverse A * P`).

### 2. Omitted Boundary Cases in the Three-Case Disjunction of Corollary 5.5

- **Source location**: Section 5, Corollary 5.5 (`complete.tex` lines 595–614; note that the source preprint assigns the duplicate internal label `weight:c` to both Corollary 5.5 and Corollary 5.6).
- **Note**: For $n \ge 3$, $d, s > 0$, $\emptyset \neq I \subsetneq \{1, \ldots, n\}$, and $d_k = s$ for $k \in I$ while $d_k = d$ for $k \notin I$, the corollary states that $(\alpha D_d - c c^\top)^\#$ is an $M$-matrix if and only if one of three conditions holds:
  1. $|I| = 1$ and $d \le s$;
  2. $|I| = n - 1$ and $s \le d$;
  3. $2 \le |I| \le n - 2$ and $r(k_d / k_s) \le d/s \le (r(k_s / k_d))^{-1}$.

  When $|I| = n - 1$ and $d < s$ (and symmetrically when $|I| = 1$ and $s < d$), none of (i), (ii), or (iii) applies, yet $(\alpha D_d - c c^\top)^\#$ is still an $M$-matrix whenever $r(k_d / k_s) \le d/s$ (respectively, $d/s \le (r(k_s / k_d))^{-1}$), as shown by Case 1 and Case 2 of the proof itself (`complete.tex` lines 622–650).
- **Lean counterexample**: [`corollary_5_5_literal_counterexample`](Papers/arxiv_2606_14717/CompleteFamilies.lean#L709-L736) constructs $n = 3$, $c = (1, 1, 1)^\top$, $I = \{0, 1\}$ ($|I| = 2 = n - 1$), $s = 2$, and $d = 1$ ($d/s = 1/2$), showing that $(\alpha D_d - c c^\top)^\#$ is an $M$-matrix while the literal three-case disjunction `(i) ∨ (ii) ∨ (iii)` evaluates to false.
- **Amended formalization**: [`isMMatrix_drazinInverse_recoverableCDMatrix_two_values_iff`](Papers/arxiv_2606_14717/CompleteFamilies.lean#L453-L660) proves the exact equivalence for all nonempty proper subsets $I \subsetneq V$ ($|V| \ge 3$):
  $$(d \le s \wedge (|I| = 1 \vee r(k_d / k_s) \le d / s)) \;\vee\; (s \le d \wedge (|I| = |V| - 1 \vee d / s \le (r(k_s / k_d))^{-1})).$$

## Source & Attribution

- **Title**: *The $M$-matrix group inverse problem for recoverable complete networks*
- **Author(s)**: Angeles Carmona, Andrés M. Encinas, Sweta Patra, K. C. Sivakumar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.14717 (`arXiv:2606.14717v1`); arXiv math.GM (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2606.14717v1` (all Sections 1–6, every formalizable definition, lemma, proposition, theorem, corollary, worked example, and remark).
- **Formalization notes**: Two minor hypothesis/boundary-case oversights in `arXiv:2606.14717v1` (Lemma 4.4 and Corollary 5.5) are documented in `## Formalization Notes`, accompanied by Lean counterexamples and proofs of the sharp amended statements.

## Module & Section Mapping

| Paper Section (`arXiv:2606.14717v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–3: Preliminaries, Schrödinger operators & Green matrices (`G_ω(x, y) ≤ 0` for `x ~ y`, Proposition 2.1, Definition 3.2 & Theorem 3.3) | [`Papers/arxiv_2606_14717/NetworkSchrodinger.lean`](Papers/arxiv_2606_14717/NetworkSchrodinger.lean) | `Network`, `Network.laplacianOp`, `Network.schrodingerOp`, `Network.doobPotential`, `Network.schrodingerMatrix`, `Network.greenMatrix`, `Network.greenOp`, `Network.greenFn`, `Network.existsUnique_poisson_sol_of_orth`, `Network.hasMProperty_iff_forall_adj`, `Network.hasMProperty_iff_isMMatrix_greenMatrix` |
| Section 4: Recoverable complete networks & group inverse M-property (Lemma 4.5, Theorem 4.7, Corollary 4.10) | [`Papers/arxiv_2606_14717/RecoverableComplete.lean`](Papers/arxiv_2606_14717/RecoverableComplete.lean) | `exists_star_transformation_iff`, `IsRecoverableComplete`, `isRecoverableComplete_iff_cross_ratio_of_four_le_card`, `unique_generator_of_three_le_card`, `recoverableSchrodingerMatrix`, `symmetric_mMatrix_three_eq_diagonal_sub_vecMulVec`, `drazinInverse_sub_vecMulVec`, `drazinInverse_recoverableSchrodingerMatrix_apply`, `isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff`, `isMMatrix_drazinInverse_recoverableLaplacian_iff`, `isMMatrix_drazinInverse_recoverableLaplacian_of_max_le_two_min` |
| Section 5: Families of complete networks satisfying the M-property (Theorem 5.1, Lemma 5.4, Corollaries 5.5–5.6, Proposition 5.8) | [`Papers/arxiv_2606_14717/CompleteFamilies.lean`](Papers/arxiv_2606_14717/CompleteFamilies.lean) | `recoverableCDMatrix`, `dMin`, `dMax`, `dSecondMax`, `isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax`, `cardanoRoot`, `cardanoRoot_spec`, `isMMatrix_drazinInverse_recoverableCDMatrix_two_values_iff`, `isMMatrix_drazinInverse_recoverableCDMatrix_of_dMax_le_cbrt_two_mul_dMin`, `isMMatrix_drazinInverse_recoverableCDMatrix_of_le_two_div_dMax`, `isMMatrix_drazinInverse_recoverableCDMatrix_of_recursive_bound`, `exists_recursive_d_of_c`, `isMMatrix_drazinInverse_recoverableLaplacian_of_recursive_bound`, `isMMatrix_drazinInverse_constantConductance_of_recursive_bound` |
| Section 6: Star networks & electrical equivalence (Theorem 6.1, Proposition 6.4, Corollary 6.6, Remark 6.7) | [`Papers/arxiv_2606_14717/StarEquivalence.lean`](Papers/arxiv_2606_14717/StarEquivalence.lean) | `starSchrodingerMatrix`, `starKernelVec`, `starSchrodingerMatrix_schur_complement`, `starGroupInverse`, `drazinInverse_starSchrodingerMatrix`, `isMMatrix_drazinInverse_starSchrodingerMatrix_iff`, `example_6_2_star_mMatrix_not_complete`, `example_6_3_complete_mMatrix_not_star`, `star_complete_mMatrix_equivalence`, `star_complete_mMatrix_of_vecNorm_bounds`, `isMMatrix_drazinInverse_recoverableLaplacian_of_star_smul`, `remark_6_7_converse_false` |
