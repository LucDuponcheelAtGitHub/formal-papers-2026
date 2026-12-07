# Stabilizers for Compiling Logical Circuits under Hardware Constraints (`arXiv:2604.25042v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jack Weinberg and Narayanan Rengaswamy, *Stabilizers for Compiling Logical Circuits under Hardware Constraints* (`arXiv:2604.25042v1`).

## Formalization Notes

The notes below record three mathematical statement and proof discrepancies encountered while formalizing Jack Weinberg and Narayanan Rengaswamy, *Stabilizers for Compiling Logical Circuits under Hardware Constraints* (`arXiv:2604.25042v1`, `main.tex`). Each item below is accompanied by a compiling counterexample on canonical `SU(2^n)`, `U(2^n)`, and `su(2^n)` carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2604_25042/ErrataCounterexamples.lean) satisfying all standing and local hypotheses of the source text, together with the amended statements proved in [`CodesAndSubalgebras.lean`](Papers/arxiv_2604_25042/CodesAndSubalgebras.lean) and [`CompilationBoundsAndCosts.lean`](Papers/arxiv_2604_25042/CompilationBoundsAndCosts.lean).

---

### 1. Necessity Direction of Theorem 3.13

- **Source location**: Section 3.1, Theorem 3.13 (`main.tex` lines 424–438).
- **Statement in `arXiv:2604.25042v1`**: Let $H_{\mathrm{logical}} \in \mathfrak{su}(2^k)$, let $C \in SU(2^n)$ be the encoding unitary of an $[[n, k, d]]$ code $\mathcal{C}$, and suppose $H \in \mathfrak{su}(2^n)$ is block-diagonal with respect to $\mathbb{C}^{2^n} = \mathcal{C} \oplus \mathcal{C}^\perp$. Theorem 3.13 states that $\exp(C K (H_{\mathrm{logical}} \oplus 0_{2^n - 2^k}) K^\dagger C^\dagger)$ and $\exp(H)$ have the same action on $\mathcal{C}$ *if and only if* there exists $H_{\mathrm{stabilizer}} \in \mathfrak{su}(2^n - 2^k)$ such that
  $$
  H = C K (H_{\mathrm{logical}} \oplus 0_{2^n - 2^k}) K^\dagger C^\dagger + C K (0_{2^k} \oplus H_{\mathrm{stabilizer}}) K^\dagger C^\dagger.
  $$
- **Note**: Sufficiency holds unconditionally (`stabilizer_equivalence_sufficient`). Necessity requires an additional hypothesis ruling out (a) $2\pi i \mathbb{Z}$ branch ambiguity of the matrix exponential on $\mathfrak{u}(2^k)$ and (b) trace transfer between the two diagonal blocks:
  1. Because $\exp : \mathfrak{su}(2^k) \to SU(2^k)$ is not globally injective, a block-diagonal generator $H \in \mathfrak{su}(2^n)$ can have upper-left logical block $A \neq H_{\mathrm{logical}}$ in $\mathfrak{su}(2^k)$ satisfying $\exp(A) = \exp(H_{\mathrm{logical}})$. On $(n, k) = (2, 1)$ with $H_{\mathrm{logical}} = 0$, $H_1 = C K (\mathrm{diag}(2\pi i, -2\pi i) \oplus 0_2) K^\dagger C^\dagger \in \mathfrak{su}(4)$ satisfies $\exp(H_1) = I_4 = \exp(0)$, yet admits no $H_{\mathrm{stabilizer}} \in \mathfrak{su}(2)$ decomposition (`counterexample_stabilizer_equivalence_noninjective`).
  2. Even on the level of block traces, $\mathrm{tr}(A \oplus D) = \mathrm{tr}(A) + \mathrm{tr}(D) = 0$ does not force $\mathrm{tr}(A) = \mathrm{tr}(D) = 0$ separately. On $(n, k) = (2, 1)$ with $H_{\mathrm{logical}} = 0$, $H_2 = C K (\mathrm{diag}(2\pi i, 0) \oplus \mathrm{diag}(-2\pi i, 0)) K^\dagger C^\dagger \in \mathfrak{su}(4)$ satisfies $\exp(H_2) = I_4 = \exp(0)$, while its logical block has trace $2\pi i \neq 0$ and therefore lies outside $\mathfrak{su}(2)$ (`counterexample_stabilizer_equivalence_trace_split`).
- **Formalized repairs (`CodesAndSubalgebras.lean`)**:
  - `stabilizer_equivalence_sufficient`: proves the unconditional $(\Leftarrow)$ direction (and preserves membership in $\mathfrak{su}(2^n)$).
  - `stabilizer_equivalence_of_same_logical_block`: proves that if $H \in \mathfrak{su}(2^n)$ has block form $C K (H_{\mathrm{logical}} \oplus D) K^\dagger C^\dagger$ with $H_{\mathrm{logical}} \in \mathfrak{su}(2^k)$, then $D \in \mathfrak{su}(2^n - 2^k)$ and $H$ decomposes as claimed (used directly in Section 4 for $H_{\mathrm{SWAP}\,2\leftrightarrow 4}$).
  - `stabilizer_equivalence_of_norm_lt_pi`: proves the full $(\Leftrightarrow)$ equivalence whenever $H \in \mathfrak{su}(2^n)$ is block-diagonal across $\mathcal{C} \oplus \mathcal{C}^\perp$ with $\ell^\infty$ operator bounds $\|H_{\mathrm{logical}}\|_\infty < \pi$ and $\|H\|_\infty < \pi$ (within the injectivity radius of $\exp$ on skew-Hermitian matrices).

---

### 2. Norm Hypothesis in Theorem 3.25

- **Source location**: Section 3.5, Theorem 3.25 (`main.tex` lines 605–624).
- **Statement in `arXiv:2604.25042v1`**: For $V = \mathrm{proj}_{\mathcal{H}} H$,
  $$
  \|\exp(H) - \exp(V)\| \le \|H - V\| \exp(\|H\|)
  $$
  "for any sub-multiplicative norm", deduced on line 622 from $\|\exp(A) - \exp(B)\| \le \|A - B\| \exp(\max(\|A\|, \|B\|))$ via $\max(\|H\|, \|V\|) = \|H\|$.
- **Note**: Because $V = \mathrm{proj}_{\mathcal{H}} H$ is the orthogonal projection with respect to the Hilbert–Schmidt inner product (rather than an arbitrary sub-multiplicative matrix norm $\|\cdot\|$), $\|V\|$ can strictly exceed $\|H\|$ when $\|\cdot\|$ is not induced by that inner product, giving a counterexample to both $\max(\|H\|, \|V\|) = \|H\|$ and $\|\exp(H) - \exp(V)\| \le \|H - V\| \exp(\|H\|)$ (in addition, the power-series/Duhamel bound $\|\exp(tA)\| \le \exp(|t|\,\|A\|)$ at $t = 0$ uses $\|I\| \le 1$, i.e. a unital norm). In `ErrataCounterexamples.lean` (`counterexample_unitary_error_bound`), we construct an explicit unital sub-multiplicative similarity-rescaled $\ell^\infty$ operator norm `simNorm` on $M_4(\mathbb{C})$, a 1-dimensional accessible Lie subalgebra $\mathcal{H} \le \mathfrak{su}(4)$, and $H \in \mathfrak{su}(4)$ with $V = \mathrm{proj}_{\mathcal{H}} H$ satisfying
  $$
  \mathrm{simNorm}(H - V)\,\exp(\mathrm{simNorm}(H)) < 102 < 333 < \mathrm{simNorm}(\exp(H) - \exp(V)).
  $$
- **Formalized repairs (`CompilationBoundsAndCosts.lean`)**:
  - `norm_exp_sub_exp_le` and `norm_exp_sub_exp_le_of_norm_le`: prove $\|\exp(H) - \exp(V)\| \le \|H - V\| \exp(\max(\|H\|, \|V\|))$ in any complete normed $\mathbb{R}$-algebra with $\|1\| \le 1$, reducing to $\|H - V\| \exp(\|H\|)$ whenever $\|V\| \le \|H\|$.
  - `unitary_approximation_error_frobenius_diff`, `unitary_approximation_error_frobenius`, and `unitary_approximation_error_su`: prove the sharp Frobenius bound $\|\exp(H) - \exp(V)\|_F \le \|H - V\|_F \le \|H - V\|_F \exp(\|H\|_F)$ unconditionally for skew-Hermitian generators and for $V = \mathrm{proj}_{\mathcal{H}} H$ on $\mathfrak{su}(2^n)$.
  - `unitary_approximation_error_l2Op`: proves $\|\exp(H) - \exp(V)\|_{\mathrm{op}} \le \|H - V\|_{\mathrm{op}} \exp(\|H\|_{\mathrm{op}})$ in the $\ell^2$ spectral operator norm whenever $\|V\|_{\mathrm{op}} \le \|H\|_{\mathrm{op}}$.

---

### 3. Basis-Inspection and Isometry Steps in the Proof of Theorem 3.27

- **Source location**: Section 3.7, Proof of Theorem 3.27 (`main.tex` lines 662–725).
- **Proof steps in `arXiv:2604.25042v1`**:
  1. Lines 673–677 construct a basis $\mathcal{B}_1$ for $A^{-1}(C^\dagger \mathcal{H} C) = \ker(M \circ A)$ from a given basis $\mathcal{B}_2$ of $C^\dagger \mathcal{H} C$ by inspecting each $v \in \mathcal{B}_2$ individually: if $K v K^\dagger$ (intended $K^\dagger v K$) has zero upper-left block, its lower-right block is added to $\mathcal{B}_1$, and if the upper-left block is nonzero, $v$ is discarded.
  2. Lines 679–708 write $M \circ A = \begin{bmatrix} 0 \\ -G_C \end{bmatrix}$ in an orthonormal basis extending $\mathcal{B}_1$, where $G_C(v) = C v C^\dagger$, and conclude $((M \circ A)^\dagger (M \circ A))^{-1} (M \circ A)^\dagger = I \begin{bmatrix} 0 & -G_{C^\dagger} \end{bmatrix}$ on $(\ker(M \circ A))^\perp$.
- **Mathematical discrepancies**:
  1. Inspecting individual basis elements of $C^\dagger \mathcal{H} C$ does not compute $(C^\dagger \mathcal{H} C) \cap \mathrm{im}(A)$: two linearly independent basis elements $v_1, v_2 \in \mathcal{B}_2$ can both have nonzero upper-left blocks while $v_1 - v_2 \in \mathrm{im}(A)$ yields a nonzero element of $\ker(M \circ A)$ (`counterexample_basis_inspection_failure`), and conversely a traceless skew-Hermitian $v \in C^\dagger \mathcal{H} C$ can have vanishing upper-left block yet nonzero off-diagonal blocks so $v \notin \mathrm{im}(A)$ (`counterexample_zero_upper_block_not_in_range`; both $K^\dagger v K$ and $K v K^\dagger$ are checked).
  2. Even when $\ker(M \circ A) = \{0\}$ so $(\ker(M \circ A))^\perp = \mathfrak{su}(2^n - 2^k)$, an element $u \in (\ker(M \circ A))^\perp$ need not satisfy $A(u) \in (C^\dagger \mathcal{H} C)^\perp$: because $M(w) = -\mathrm{proj}_{\mathcal{H}^\perp}(C w C^\dagger)$, the operator $M \circ A = -\mathrm{proj}_{\mathcal{H}^\perp} \circ \mathrm{Ad}_C \circ A$ can strictly contract norms (`counterexample_residual_not_isometry`, where $\|(M \circ A)(w_0)\|_F^2 = \frac{1}{2}\|w_0\|_F^2$ and $(M \circ A)^\dagger (M \circ A)(w_0) \neq w_0$).
- **Formalized structural identities, partial-isometry formula, and algebraic operation-count bound (`CompilationBoundsAndCosts.lean`)**:
  - `ker_incompatibilityMap`, `incompatibilityMap_eq_neg_unitaryConjSu_of_mem_orthogonal`, `ker_incompatibility_comp_inclusion`, `finrank_ker_incompatibility_comp_inclusion`, `incompatibilityMap_eq_neg_orthogonal_proj`, and `finrank_accessible_add_orthogonal`: prove all exact kernel, orthogonal-complement action, and dimension-splitting identities ($\dim \mathcal{H} + \dim \mathcal{H}^\perp = 2^{2n} - 1$).
  - `projectionMinimizer_eq_neg_adjoint_of_ker_orthogonal_le` and `projectionMinimizer_eq_neg_adjoint_of_mem_orthogonal`: prove that whenever $\mathrm{Ad}_C(A((\ker(M \circ A))^\perp)) \subseteq \mathcal{H}^\perp$ (in particular when $\mathrm{Ad}_C(\mathrm{im}\,A) \subseteq \mathcal{H}^\perp$), $M \circ A$ is a partial isometry so `projectionMinimizer` equals $-(M \circ A)^\dagger M(K(H_{\mathrm{logical}} \oplus 0)K^\dagger)$.
  - `improved_complexity_sum_isBigO` and `improved_complexity_total_isBigO`: scoped strictly as algebraic operation-count bounds matching the final asymptotic estimate of Section 3.7 (Equation (47)), proving $(\dim \mathcal{H}_n \cdot 2^{\omega n} + (2^{2n} + \dim \mathcal{H}_n^\perp \cdot 2^{\omega n})) = O(2^{(\omega + 2)n})$ as $n \to \infty$ for $\omega \ge 2$ via `Asymptotics.IsBigO`. Because the source proof's basis-inspection and isometry steps do not hold in general, the formalization does not posit a general-case algorithm or abstract runtime model for computing `projectionMinimizer` beyond the conditional partial-isometry formula above.

## Source & Attribution

- **Title**: *Stabilizers for Compiling Logical Circuits under Hardware Constraints*
- **Author(s)**: Jack Weinberg, Narayanan Rengaswamy
- **Copyright**: Copyright © 2026 Jack Weinberg, Narayanan Rengaswamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25042 (`arXiv:2604.25042v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, algorithmic compilation constructions, algebraic asymptotic complexity bounds, and worked `[[4, 2, 2]]` quantum error-detecting code examples from Sections 1–4 of `arXiv:2604.25042v1` are formalized inside `namespace Papers.arxiv_2604_25042` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or conditional conjecture hypotheses. Three statement and proof discrepancies in Theorem 3.13, Theorem 3.25, and the proof of Theorem 3.27 are documented in `## Formalization Notes` alongside explicit counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2604_25042/ErrataCounterexamples.lean) and sharp amended theorems in [`CodesAndSubalgebras.lean`](Papers/arxiv_2604_25042/CodesAndSubalgebras.lean) and [`CompilationBoundsAndCosts.lean`](Papers/arxiv_2604_25042/CompilationBoundsAndCosts.lean). Qualitative prose remarks in Section 5 (including an empirical timing mention on the `[[5, 1, 3]]` code and future-research directions) do not state additional mathematical theorems beyond Sections 1–4.

## Module Map

| Module | Contents (`main.tex`) |
|:--- |:--- |
| [`LieFoundations.lean`](Papers/arxiv_2604_25042/LieFoundations.lean) | Section 2 Lie theory background (`SU(N)` smooth Lie group structure via `TauCeti.GLSpecialUnitary`, `su(N)` Lie algebra, Killing form $\kappa(X, Y) = 2N\,\mathrm{Re}\,\mathrm{tr}(XY) = -2N\langle X, Y\rangle_{\mathrm{HS}}$, negative-definiteness and Hilbert–Schmidt orthogonality equivalence), Section 3.1 Lemma 3.3, Corollary 3.4, Lemma 3.5 (`vecMatrix`), Remark 3.9, and Section 4.1 Equations (52)–(53) (`exp_tracelessProj`). |
| [`CodeBasis.lean`](Papers/arxiv_2604_25042/CodeBasis.lean) | Direct-sum and tensor-product indexings (`directSumEquiv`, `directSumMatrix`, `tensorEquiv`, `ketDirectSumZero`, `ketAncillaZero`), Section 3.1 Definition 3.1 (`IsCodeBasisIsometry`), and Section 4 Equations (49a)–(49d) (`canonicalK`, `canonicalK_isCodeBasisIsometry`). |
| [`CodesAndSubalgebras.lean`](Papers/arxiv_2604_25042/CodesAndSubalgebras.lean) | Encoded codespace `codeSubspace`, block-diagonal operator characterization across $\mathbb{C}^{2^n} = \mathcal{C} \oplus \mathcal{C}^\perp$, Definition 3.6 (`stabilizerSubalgebra`), Definition 3.8 (`logicalSubalgebra`), Lemma 3.11 (`naive_implementation_correct`), Lemma 3.12 (`logical_commutes_with_stabilizer`), amended Theorem 3.13 (`stabilizer_equivalence_sufficient`, `stabilizer_equivalence_of_same_logical_block`, `stabilizer_equivalence_of_norm_lt_pi`), and Lemma 3.15 (`stabilizerSubalgebra_is_maximal_subspace`, `stabilizerSubalgebra_is_maximal_su_subspace`). |
| [`LeastSquaresCompilation.lean`](Papers/arxiv_2604_25042/LeastSquaresCompilation.lean) | Scoped Hilbert–Schmidt `InnerProductSpace ℝ (LieAlgebra.Unitary.su N)` and `finrank_su`, Remark 3.10 (`IsNaivelyAccessible`), Section 3.2 Equation (19) (`compilationLoss`), Section 3.3 Definition 3.17 (`incompatibilityMap`), Lemma 3.18 (`incompatibilityMap_isLinearMap`), Definition 3.19 (`stabilizerInclusion`), Theorem 3.20 & Remark 3.21 (`projectionMinimizer`, `compiledHamiltonian`, `projectionMinimizer_isLeastSquaresSol`, `existsUnique_minNorm_compilationLoss`, `compiledHamiltonian_codespace_action`), Section 1 Algorithm 1 (`compileFromGenerators`), and Section 3.4 Lemma 3.22 (`correctibility_criterion`), Remark 3.23 (`strict_enlargement_of_not_le`, `compiledHamiltonian_exp_eq_mul`), and Lemma 3.24 (`correctible_logical_subspace`). |
| [`CompilationBoundsAndCosts.lean`](Papers/arxiv_2604_25042/CompilationBoundsAndCosts.lean) | Section 3.5 amended Theorem 3.25 (`norm_exp_sub_exp_le`, `unitary_approximation_error_frobenius`, `unitary_approximation_error_su`, `unitary_approximation_error_l2Op`) and Remark 3.26 (`norm_sub_projAccessible_mono`), Sections 3.6–3.7 Table 1, Theorem 3.27 & Remark 3.28 (`ker_incompatibilityMap`, `ker_incompatibility_comp_inclusion`, `finrank_accessible_add_orthogonal`, `projectionMinimizer_eq_neg_adjoint_of_ker_orthogonal_le`, and algebraic operation-count `Asymptotics.IsBigO` bounds), Section 3.8 Equation (48) (`basisL1Norm`, `l2L1RegularizedObjective`, `convexOn_l2L1RegularizedObjective`, `l2L1RegularizedObjective_admm_splitting`), and Section 3.9 Definition 3.29 (`weightedCostMatrixOperator`, `weightedCostOperator`, `weightedProjectionMinimizer`, `weighted_projection_minimizer_isLeastSquaresSol`). |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2604_25042/ErrataCounterexamples.lean) | Explicit genuine-carrier counterexamples for Theorem 3.13 (`counterexample_stabilizer_equivalence_noninjective`, `counterexample_stabilizer_equivalence_trace_split`), Theorem 3.25 (`counterexample_unitary_error_bound`), and the proof of Theorem 3.27 (`counterexample_basis_inspection_failure`, `counterexample_zero_upper_block_not_in_range`, `counterexample_residual_not_isometry`). |
| [`FourTwoTwoCode.lean`](Papers/arxiv_2604_25042/FourTwoTwoCode.lean) | Section 4 `[[4, 2, 2]]` Pauli algebra (`pauliMat`, `pauli2`, `pauli4`, `pauliPair4`), binary symplectic matrix `FC_422` (`FC_422_mem_symplecticGroup`), symplectic-to-Pauli map `symplecticPauli4`, Clifford encoder `C_422 ∈ SU(16)` with all eight single-qubit $X_i, Z_i$ conjugation identities, canonical permutation `K_422`, and principal-branch traceless logical CNOT generator `H_logical_CNOT` (`exp_H_logical_CNOT`, `H_logical_CNOT_eq_tracelessProj_log_scaled_CNOT`). |
| [`FourTwoTwoCompilation.lean`](Papers/arxiv_2604_25042/FourTwoTwoCompilation.lean) | Section 4 naive 12-Pauli expansion `H_naive_CNOT_eq_twelve_pauli`, physical SWAP generator `H_SWAP_24` and stabilizer block `D_SWAP_24`, connectivity-graph Lie subalgebra `graphAccessibleSubalgebra` on `SimpleGraph (Fin 4)`, Section 4.1 toy connectivity graph (`not_isNaivelyAccessible_toy_CNOT`, `toy_projectionMinimizer_eq_D_SWAP_24`, `toy_compiledHamiltonian_eq_H_SWAP_24`), and Section 4.2 4-cycle connectivity graph (`isNaivelyAccessible_cycle4_CNOT`, `cycle4_compiledHamiltonian_eq_H_naive_CNOT`, `exists_inaccessible_stabilizer_cycle4`, `cycle4_compiledHamiltonian_not_sparsest`, `H_alt_CNOT`). |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2604_25042
```
