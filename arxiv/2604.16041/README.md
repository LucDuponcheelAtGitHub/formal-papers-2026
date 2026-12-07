# Best Approximants Relative to a $C^*$-Subalgebra, Joint Numerical Range and Subdifferentials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

> Tamara Bottazzi and Alejandro Varela, *Best approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials*, `arXiv:2604.16041v1` (2026-04-17).

All definitions, lemmas, propositions, theorems, corollaries, examples, and statement-discrepancy repairs from the compiled LaTeX source (`JNR_general_10_unificado.tex`, `arXiv:2604.16041v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero open-conjecture hypotheses.

## Formalization Notes

The notes below record statement boundary conditions and computational slips encountered when formalizing Tamara Bottazzi and Alejandro Varela, *Best approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials*, `arXiv:2604.16041v1` (2026-04-17, `JNR_general_10_unificado.tex`).

All counterexamples below are constructed on genuine `NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)`, orthonormal Hermitian bases (`IsOrthonormalHermitianBasis`), Hermitian matrices, and subspaces satisfying every standing and local hypothesis of the corresponding source statement in `arXiv:2604.16041v1`.

---

### 1. Section 2, Lemma 1(2) (TeX label `lema properties of ms`, lines 331–338): Existential vs. Universal Non-Annihilation for $0 \notin m_S$

#### Compiled source statement (`arXiv:2604.16041v1`)

Lemma 1(2) states that for a subspace $S \subseteq \mathbb{C}^n$ with $\dim(S) = r > 0$ and a $C^*$-subalgebra $\mathcal{B} \subset M_n(\mathbb{C})$,

> if there is $x \in S$ such that $Bx \neq 0$ for some $B \in \mathcal{B}$, then $(0, \dots, 0) \notin m_S$. In particular, if $I \in \mathcal{B}$ follows that $(0, \dots, 0) \notin m_S$.

#### Note

The existential hypothesis $\exists x \in S,\ \exists B \in \mathcal{B},\ B x \neq 0$ only guarantees that some orthonormal basis of $S$ has a nonzero moment vertex $w_i \neq 0$, whereas $m_S$ is the *union* of convex hulls over all orthonormal bases of $S$. For $n = 2$, $\mathcal{B} = \mathbb{C} E_{00}$ (basis $\{E_{00}\}$), and $S = \mathbb{C}^2$, we have $E_{00} e_0 = e_0 \neq 0$, yet taking $v = e_1 \in S$ gives $\langle E_{00} e_1, e_1 \rangle = 0$, so $0 \in m_S$. The sharp condition for $0 \notin m_S$ is that *every* nonzero vector $x \in S$ fails to lie in $\bigcap_{B \in \mathcal{B}} \ker B$ (which holds automatically when $I \in \mathcal{B}$).

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2604_16041/ErrataCounterexamples.lean`)**: `erratum_lemma1_item2` constructs `e1Subalgebra = ℂ · E₀₀` on `Fin 2` with `e1Basis = ![E₀₀]` and `S = ⊤`, verifies `∃ x ∈ S, ∃ C ∈ e1Subalgebra, C x ≠ 0`, and proves `(0 : Fin 1 → ℝ) ∈ subspaceMoment ⊤ e1Basis`.
- **Amended statements (`Papers/arxiv_2604_16041/MomentAndJNR.lean`)**: `zero_not_mem_subspaceMoment_iff` establishes the exact equivalence `0 ∉ subspaceMoment S B ↔ ∀ x ∈ S, x ≠ 0 → ∃ C ∈ ℬ, C.toEuclideanLin x ≠ 0`, and `zero_not_mem_subspaceMoment_of_one_mem` deduces `0 ∉ subspaceMoment S B` whenever `1 ∈ ℬ` and `S ≠ ⊥`.

---

### 2. Section 2, Proposition 1(5)–(6) and Remark (TeX label `prop 1`, lines 400–408 and 527–529): Proper Subspace $S \neq \mathbb{C}^n$, Trace-Weighted Hyperplane, and Unital Face Condition

#### Compiled source statements (`arXiv:2604.16041v1`)

For a subspace $S \subseteq \mathbb{C}^n$ with $\dim(S) = r > 0$ and orthonormal Hermitian basis $\mathbb{B} = \{B_k\}_{k=1}^{\dim(\mathcal{B})}$ of $\mathcal{B}$:
- **Item 5**: $W(P_S B_1 P_S, \dots, P_S B_{\dim(\mathcal{B})} P_S) = \bigcup_{\varepsilon \in [0, 1]} \varepsilon m_S$.
- **Item 6**: $m_S = W(P_S B_1 P_S, \dots, P_S B_{\dim(\mathcal{B})} P_S) \cap \{x \in \mathbb{R}^{\dim(\mathcal{B})} : \sum_{i=1}^{\dim(\mathcal{B})} x_i = 1\}$.
- **Remark (line 528)**: Items 5 and 6 prove that $m_S$ is a face of $W(P_S B_1 P_S, \dots, P_S B_{\dim(\mathcal{B})} P_S)$.

#### Discrepancies

1. **Item 5 ($S = \mathbb{C}^n$)**: When $S = \mathbb{C}^n$ (`S = ⊤`), $S^\perp = \{0\}$ has dimension $0$, so the proof's density matrix $\rho = \frac{1}{\dim(S^\perp)} P_{S^\perp}$ (lines 496 and 507) is undefined. If $1 \in \mathcal{B}$, then $0 \in \bigcup_{\varepsilon \in [0, 1]} \varepsilon m_{\mathbb{C}^n}$ (at $\varepsilon = 0$), whereas $0 \notin W(B_1, \dots, B_t)$ because $\sum_k \mathrm{Re}(\mathrm{tr}(B_k)) \mathrm{tr}(\rho B_k) = \mathrm{Re}(\mathrm{tr}(\rho \cdot 1)) = 1 \neq 0$ for every $\rho \in \mathcal{D}$.
2. **Item 6 (hyperplane coefficients)**: Even when $1 \in \mathcal{B}$ and $0 < \dim S < n$, writing $I = \sum_{k=1}^t \mathrm{tr}(B_k) B_k$ shows that every $x \in m_S$ satisfies $\sum_{k=1}^t \mathrm{Re}(\mathrm{tr}(B_k)) x_k = 1$, not $\sum_{k=1}^t x_k = 1$. For instance, for scalar matrices $\mathcal{B} = \mathbb{C} I_2$ with orthonormal basis $B_1 = \frac{1}{\sqrt{2}} I_2$, every point of $m_S$ is $(\frac{1}{\sqrt{2}}) \neq (1)$.
3. **Remark (face property without $1 \in \mathcal{B}$)**: When $1 \notin \mathcal{B}$, $m_S$ need not be an extreme subset (face) of $W(P_S B_1 P_S, \dots, P_S B_t P_S)$ even for $0 < \dim S < n$. In $\mathbb{C}^3$ with $\mathcal{B} = \mathbb{C} \cdot \mathrm{Diag}(1/\sqrt{2}, 1/\sqrt{2}, 0)$ and $S = \mathrm{span}\{e_0, \frac{1}{\sqrt{2}}(e_1 + e_2)\}$, we have $m_S = [\frac{1}{2\sqrt{2}}, \frac{1}{\sqrt{2}}]$ while $W(P_S B_1 P_S) = [0, \frac{1}{\sqrt{2}}]$, so the point $\frac{1}{2\sqrt{2}} \in m_S$ (an interior point of $W$) is the midpoint of $0 \notin m_S$ and $\frac{1}{\sqrt{2}} \in m_S$.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2604_16041/ErrataCounterexamples.lean`)**:
  - `erratum_prop1_item5` takes $\mathcal{B} = \mathbb{C} I_2$ (`scalarFin2Algebra`), $B_1 = \frac{1}{\sqrt{2}} I_2$ (`scalarFin2Basis`), and $S = \top$, proving $0 \in \bigcup_{\varepsilon \in [0, 1]} \varepsilon m_\top$ while $0 \notin W(P_\top B_1 P_\top)$.
  - `erratum_prop1_item6` uses the same unital algebra with $S = \mathrm{span}\{e_0\}$ ($0 < \dim S < 2$), proving $m_S \neq W(P_S B_1 P_S) \cap \{x : \sum_k x_k = 1\}$.
  - `erratum_prop1_remark_not_isExtreme` uses $\mathcal{B} = \mathbb{C} \cdot \mathrm{Diag}(1/\sqrt{2}, 1/\sqrt{2}, 0)$ (`diagTwoZeroAlgebra`) and `e4SubspaceS`, proving `¬ IsExtreme ℝ (jointNumericalRangeDensity ...) (subspaceMoment ...)`.
- **Amended statements (`Papers/arxiv_2604_16041/MomentAndJNR.lean`)**:
  - `jointNumericalRangeDensity_proj_eq_unitInterval_smul_subspaceMoment` proves $W(P_S B_1 P_S, \dots, P_S B_t P_S) = \bigcup_{\varepsilon \in [0, 1]} \varepsilon m_S$ under `S ≠ ⊤`.
  - `subspaceMoment_eq_jointNumericalRangeDensity_proj_inter_hyperplane` proves $m_S = W(P_S B_1 P_S, \dots, P_S B_t P_S) \cap \{x : \sum_k \mathrm{Re}(\mathrm{tr}(B_k)) x_k = 1\}$ under `1 ∈ ℬ` and `S ≠ ⊤`.
  - `subspaceMoment_exposed_face` and `subspaceMoment_isExtreme` prove that $m_S$ is an exposed face (and hence extreme) of $W(P_S B_1 P_S, \dots, P_S B_t P_S)$ whenever `1 ∈ ℬ` and `S ≠ ⊤`.

---

### 3. Section 3, Proposition 3(1)–(3) (TeX label `eq subdif norma -eig matrix`, lines 759–781): Spectral-Norm Subdifferential, $\lambda_{\min}$ Superdifferential, and Strict Regime Inequalities

#### Compiled source statements (`arXiv:2604.16041v1`)

For $A(x) = A_0 + \sum_{k=1}^{\dim \mathcal{B}} x_k B_k$:
- **Item 1 (TeX label `watsonhermit`)**: $\partial \|A(x)\| = \mathrm{conv}\{u u^* : A(x) u = \|A(x)\| u \text{ and } \|u\| = 1\}$.
- **Item 2 (TeX label `subdiff min = momento`)**: If $S_{\min}$ is the eigenspace corresponding to $\lambda_{\min}(A(x))$, then $\partial(\lambda_{\min}(A(x))) = -m_{S_{\min}}$.
- **Item 3**:
  $$\partial\|A(x)\| = \begin{cases} \partial\lambda_{\max}(A(x)) & \text{if } \|A(x)\| = \lambda_{\max}(A(x)) \\ \partial\lambda_{\min}(A(x)) & \text{if } \|A(x)\| = -\lambda_{\min}(A(x)) = |\lambda_{\min}(A(x))| \\ \mathrm{conv}(\partial\lambda_{\max}(A(x)) \cup \partial\lambda_{\min}(A(x))) & \text{if } \|A(x)\| = -\lambda_{\min}(A(x)) = \lambda_{\max}(A(x)). \end{cases}$$

#### Discrepancies

1. **Item 1**: On $M_n^h(\mathbb{C})$ (when $A \neq 0$), the subdifferential of the spectral norm includes *both* $+\|A\|$-eigenvectors ($+u u^*$) and $-\|A\|$-eigenvectors ($-u u^*$), and for the parameter function $x \mapsto \|A(x)\|$ on $\mathbb{R}^{\dim \mathcal{B}}$ it is the image of that convex hull under $\Phi^{\mathbb{B}}$ (and at $A = 0$, $\partial\|\cdot\|(0) = \{V \in M_n^h(\mathbb{C}) : \|V\| \le 1\}$). When $A_0 = -E_{00}$ and $x = 0$, the $+\|A(0)\|$-eigenvector set is empty, whereas $-E_{00} \in \partial\|\cdot\|(-E_{00})$ and $(-1) \in \partial\|A(\cdot)\|(0)$.
2. **Item 2**: Because $\lambda_{\min}(A(x)) = -\lambda_{\max}(-A(x))$ is *concave*, Theorem 3 gives $\partial(-\lambda_{\min} \circ A)(x) = -m_{S_{\min}}$, which is the negative of the *superdifferential* of $\lambda_{\min} \circ A$. Whenever $\lambda_{\min} \circ A$ is not globally affine, its *convex* subdifferential $\partial(\lambda_{\min} \circ A)(x)$ is empty even when $m_{S_{\min}}$ is nonempty. For instance, taking $A_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in the $2 \times 2$ diagonal basis $\{E_{00}, E_{11}\}$ at $x = 0$, we have $-m_{S_{\min}} = \{(-\frac{1}{2}, -\frac{1}{2})\} \neq \emptyset$, whereas $A(y) = \begin{pmatrix} y_1 & 1 \\ 1 & y_2 \end{pmatrix}$ satisfies $\lambda_{\min}(A(y)) = \frac{y_1 + y_2}{2} - \sqrt{\frac{(y_1 - y_2)^2}{4} + 1}$ (in particular $\lambda_{\min}(A(t, -t)) = -\sqrt{t^2 + 1}$), which admits no global affine minorant and therefore has $\partial(\lambda_{\min} \circ A)(0) = \emptyset$.
3. **Item 3**: The first two branch conditions $\|A(x)\| = \lambda_{\max}(A(x))$ and $\|A(x)\| = -\lambda_{\min}(A(x))$ overlap with the third branch $\|A(x)\| = -\lambda_{\min}(A(x)) = \lambda_{\max}(A(x))$. When $A_0 = \mathrm{Diag}(1, -1)$ in the $2 \times 2$ diagonal basis at $x = 0$, $\|A(0)\| = \lambda_{\max}(A(0)) = -\lambda_{\min}(A(0)) = 1$, and $(\frac{1}{2}, -\frac{1}{2}) \in \partial\|A(\cdot)\|(0) \setminus \partial(\lambda_{\max} \circ A)(0)$. The first two branches require strict inequalities $-\lambda_{\min}(A(x)) < \lambda_{\max}(A(x))$ and $\lambda_{\max}(A(x)) < -\lambda_{\min}(A(x))$.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2604_16041/ErrataCounterexamples.lean`)**: `erratum_prop3_item1_selfAdjoint`, `erratum_prop3_item1_affine`, `erratum_prop3_item2`, and `erratum_prop3_item3`.
- **Amended statements (`Papers/arxiv_2604_16041/NormSubdifferentials.lean`)**: `subdifferential_l2_opNorm_selfAdjoint_eq`, `subdifferential_l2_opNorm_selfAdjoint_of_ne_zero`, `subdifferential_l2_opNorm_selfAdjoint_zero`, `subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment`, `superdifferential_minEigenvalue_affineMatrix_eq_subspaceMoment`, `subdifferential_l2_opNorm_affineMatrix_eq`, and `subdifferential_l2_opNorm_affineMatrix_piecewise`.

---

### 4. Section 3, Theorem 4 (TeX label `teo equiv subdif, momentos, etc para matrices`, lines 806–815): Unitality $1 \in \mathcal{B}$ and Superdifferential Form of Item (2)

#### Compiled source statement (`arXiv:2604.16041v1`)

Theorem 4 assumes $A(x) = A_0 + \sum_{k=1}^{\dim \mathcal{B}} x_k B_k$ with $\lambda_{\max}(A(x)) = -\lambda_{\min}(A(x))$ and asserts the equivalence of:
- (1) $0 \in \partial\|A(x)\|$;
- (2) $0 \in \partial\lambda_{\max}(A(x)) + \partial\lambda_{\min}(A(x))$;
- (3) $m_{S_{\max}} \cap m_{S_{\min}} \neq \emptyset$;
- (4) $W(\{P_{S_{\max}} B_k P_{S_{\max}}\}_{k=1}^{\dim \mathcal{B}}) \cap W(\{P_{S_{\min}} B_k P_{S_{\min}}\}_{k=1}^{\dim \mathcal{B}}) \neq \{0\}$;
- (5) $A(x)$ is minimal.

#### Discrepancies

1. **Missing $1 \in \mathcal{B}$ hypothesis**: The proof relies on Theorem 2 (`teo equiv JNR y minimal`), which requires $1 \in \mathcal{B}$. Without $1 \in \mathcal{B}$, take $n = 2$, $\mathcal{B} = \mathbb{C} E_{00}$, and $A_0 = \mathrm{Diag}(1, -1)$ at $x = 0$: then $\lambda_{\max}(A(0)) = -\lambda_{\min}(A(0)) = 1$, $0 \in \partial\|A(\cdot)\|(0)$, and $A(0)$ is $\mathcal{B}$-minimal, yet $m_{S_{\max}} = \{1\}$ and $m_{S_{\min}} = \{0\}$ are disjoint ($m_{S_{\max}} \cap m_{S_{\min}} = \emptyset$) and $W(P_{S_{\max}} E_{00} P_{S_{\max}}) \cap W(P_{S_{\min}} E_{00} P_{S_{\min}}) = \{0\}$.
2. **Item (2) convexity/concavity sign**: Following Proposition 3(2), the sum condition equivalent to $m_{S_{\max}} \cap m_{S_{\min}} \neq \emptyset$ is $0 \in \partial(\lambda_{\max} \circ A)(x) + \partial(-\lambda_{\min} \circ A)(x)$ (equivalently $\partial(\lambda_{\max} \circ A)(x) \cap \partial^{\mathrm{sup}}(\lambda_{\min} \circ A)(x) \neq \emptyset$), rather than the Minkowski sum of the convex subdifferentials $\partial(\lambda_{\max} \circ A)(x) + \partial(\lambda_{\min} \circ A)(x)$ (which is empty whenever $\partial(\lambda_{\min} \circ A)(x) = \emptyset$). Note also that the unconditional Fermat equivalence $0 \in \partial\|A(\cdot)\|(x) \iff A(x) \text{ is } \mathcal{B}\text{-minimal}$ holds without $1 \in \mathcal{B}$ or balanced extreme eigenvalues.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2604_16041/ErrataCounterexamples.lean`)**: `erratum_thm4_nonunital` and `erratum_thm4_unital_convex_min`.
- **Amended statements (`Papers/arxiv_2604_16041/MinimalitySubdifferential.lean`)**: `zero_mem_subdifferential_l2_opNorm_affineMatrix_iff_isMinimal`, `isMinimal_subdifferential_tfae`, `isMinimal_subdifferential_superdiff_tfae`, `isMinimal_iff_zero_mem_add_subdifferential_neg_minEigenvalue`, and `isMinimal_iff_subdifferential_max_inter_superdifferential_min_nonempty`.

---

### 5. Section 4 Examples 1–3 (lines 903–1129): Minor Computational and Sign Slips

#### Discrepancies in compiled source (`arXiv:2604.16041v1`)

1. **Example 1, line 918 ($\mathcal{D}_S$ parametrization)**: For $S = \mathrm{span}\{\frac{1}{\sqrt{2}}(1, 1, 0), (0, 0, 1)\} \subseteq \mathbb{C}^3$, the rank-one projectors $P = \frac{1}{\sqrt{2}}(1, 1, 0) \otimes \frac{1}{\sqrt{2}}(1, 1, 0)$ and $Q = (0, 0, 1) \otimes (0, 0, 1)$ span only the *diagonal* (commuting) density matrices in $\mathcal{D}_S$; $\mathcal{D}_S$ also contains coherent rank-one states such as $w w^*$ for $w = (\frac{1}{2}, \frac{1}{2}, \frac{1}{\sqrt{2}}) \in S$ (whose diagonal still projects onto the same segment $m_S^{\mathbb{E}}$).
2. **Example 1, line 947 (orthogonal subspace $V$)**: The text writes $V = \mathrm{span}\{\frac{1}{\sqrt{2}}(1, 1, 0)\}$ and claims $S \perp V$, whereas $\frac{1}{\sqrt{2}}(1, 1, 0) \in S$. The orthogonal complement $S^\perp$ is spanned by $\frac{1}{\sqrt{2}}(1, -1, 0)$, which gives $M_\lambda = \lambda(P + Q) - \lambda(I - P - Q) = \lambda \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ as printed in lines 948–952.
3. **Example 2, line 1001 ($\mathcal{D}_S$ parametrization)**: Similarly, for $S = \mathrm{span}\{e_1, e_2\} \subseteq \mathbb{C}^4$, $\mathcal{D}_S$ includes coherent rank-one density matrices such as $u u^*$ for $u = \frac{1}{\sqrt{2}}(1, 1, 0, 0) \in S$, not only convex combinations $\alpha e_1 e_1^* + (1 - \alpha) e_2 e_2^*$.
4. **Example 3, lines 1099, 1101, and 1123–1128 ($\mathcal{D}_2(\mathbb{C}) \oplus M_2(\mathbb{C}) \subset M_4(\mathbb{C})$)**:
   - For $W^{4,3} = \frac{1}{\sqrt{2}}\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ in the lower-right $2 \times 2$ block and a unit vector $v = (v_1, v_2, v_3, v_4) \in \mathbb{C}^4$, $\mathrm{tr}(v v^* W^{4,3}) = \frac{i}{\sqrt{2}}(v_3 \overline{v_4} - v_4 \overline{v_3}) = +\frac{2}{\sqrt{2}} \mathrm{Im}(\overline{v_3} v_4)$ (plus sign, rather than $-\frac{2}{\sqrt{2}} \mathrm{Im}(\overline{v_3} v_4)$).
   - At $v = \frac{1}{2}(1, 1, 1, 1)$, $\mathrm{Im}(\overline{v_3} v_4) = 0$, so the sixth moment coordinate is $0$ rather than $-\frac{1}{2\sqrt{2}}$.
   - In the displayed formula for $M_{\lambda, \mu} = \lambda(P - Q) + \mu(I - P - Q)$ (lines 1123–1128), since $P + Q = \frac{1}{2}\begin{pmatrix} 1 & 1 & 0 & 0 \\ 1 & 1 & 0 & 0 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & 1 & 1 \end{pmatrix}$, the matrix $I - P - Q$ has off-diagonal entries $-\frac{1}{2}$ rather than $+\frac{1}{2}$ (the printed matrix with $+\frac{1}{2}$ equals $\lambda(P - Q) + \mu(P + Q)$, which is not $\mathcal{B}$-minimal for $0 < \mu < \lambda$).

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2604_16041/ErrataCounterexamples.lean`)**: `erratum_ex1_density`, `erratum_ex1_orth`, `erratum_ex2_density`, `erratum_ex3_coord6_sign`, `erratum_ex3_coord6_eval`, `erratum_ex3_printed_matrix_eq`, and `erratum_ex3_not_minimal`.
- **Amended statements (`Papers/arxiv_2604_16041/Examples.lean`)**: `ex1VecV` (`(1/√2, -1/√2, 0)`), `isMinimal_ex1MinimalMatrix`, `coordProjMap_blockBasis_rankOneDensity`, `subspaceMoment_ex3SubspaceS_block`, and `isMinimal_ex3MinimalMatrix`.

## Source & Attribution

- **Title**: *Best approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials*
- **Author(s)**: Tamara Bottazzi, Alejandro Varela
- **Copyright**: Copyright © 2026 Tamara Bottazzi, Alejandro Varela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16041 (`arXiv:2604.16041v1`); arXiv math.FA, math.OA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

Let $\mathcal{B} \subseteq M_n(\mathbb{C})$ be a $C^*$-subalgebra (`NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)`). A matrix $A \in M_n(\mathbb{C})$ is **$\mathcal{B}$-minimal** (`IsMinimal ℬ A`) if

$$\|A\| \le \|A + B\| \quad \text{for all } B \in \mathcal{B}$$

in the spectral (`L2Operator`) norm, equivalently $\mathrm{dist}(A, \mathcal{B}) = \|A\|$. Fixing an orthonormal Hermitian basis $\mathbb{B} = \{B_1, \dots, B_t\}$ of $\mathcal{B}$ with respect to the Hilbert--Schmidt inner product $\langle X, Y \rangle = \mathrm{tr}(X Y^*)$, the **moment** $m_{S, \mathbb{B}} \subset \mathbb{R}^t$ (`subspaceMoment S B`) of a subspace $S \subseteq \mathbb{C}^n$ is the union over orthonormal bases $\{v_i\}_{i=1}^r$ of $S$ of the convex hulls of the coordinate tuples $(\mathrm{tr}(v_i v_i^* B_1), \dots, \mathrm{tr}(v_i v_i^* B_t))$.

This formalization covers all four sections of `arXiv:2604.16041v1` under standard Lean axioms:

1. **Spectral pairing, extreme eigenvalues, and foundational definitions** (`Eigenvalues.lean`, `Defs.lean`): defines the real trace pairing `hermitianTracePairing`, affine Hermitian matrix pencils `affineMatrix A₀ B x = A₀ + ∑ k, (x k : ℂ) • B k`, extreme Rayleigh eigenvalues `maxEigenvalue` and `minEigenvalue` with their spectral-list characterizations (`maxEigenvalue_eq_sup'_eigenvalues`, `minEigenvalue_eq_inf'_eigenvalues`) and convexity of `maxEigenvalue`, `IsMinimal`, Hermitian part reduction (`isMinimal_iff_forall_isHermitian`), the trace-orthogonal complement `traceOrth` with dimension formula $\dim_{\mathbb{C}}(\mathcal{B}_{\mathrm{tr}}^\perp) = n^2 - \dim_{\mathbb{C}}(\mathcal{B})$ (`finrank_traceOrth`), density matrices `densityMatrices` and subspace density matrices `subspaceDensityMatrices` with convexity and compactness, rank-one states `rankOneDensity`, orthogonal projection matrices `projMatrix`, orthonormal Hermitian bases `IsOrthonormalHermitianBasis` and their existence (`exists_orthonormalHermitianBasis`, `exists_orthonormalHermitianBasis_one`), the algebraic joint numerical range `jointNumericalRangeDensity`, the subspace moment `subspaceMoment`, and the orthogonal basis-change matrix `basisChangeMatrix` (`basisChangeMatrix_mem_orthogonalGroup`).
2. **Distance characterization, properties and equivalent descriptions of $m_S$, and basis change** (`MomentAndJNR.lean`): proves the distance identity `isMinimal_iff_metric_infDist` and Hermitian distance reduction `metric_infDist_eq_isHermitian`, establishes Lemma 1 (`subspaceMoment_subset_jointNumericalRangeDensity`, `zero_not_mem_subspaceMoment_iff`, `zero_not_mem_subspaceMoment_of_one_mem`, `convex_subspaceMoment`, `isCompact_subspaceMoment`), proves all six equivalent descriptions of $m_S$ in Proposition 1 together with its exposed-face characterization (`subspaceMoment_eq_image_subspaceDensityMatrices`, `subspaceMoment_eq_convexHull_rankOneDensity`, `subspaceMoment_eq_convexHull_inner`, `jointNumericalRangeDensity_proj_eq_unitInterval_smul_subspaceMoment`, `subspaceMoment_eq_jointNumericalRangeDensity_proj_inter_hyperplane`, `subspaceMoment_exposed_face`), and proves unitary basis-change covariance for both $m_S$ and $W(P_S B_1 P_S, \dots, P_S B_t P_S)$ in Proposition 2 (`subspaceMoment_basisChange`, `jointNumericalRangeDensity_proj_basisChange`).
3. **Trace-orthogonal modulus characterization, six-way equivalence, and supports** (`TraceOrthMinimality.lean`, `Minimality.lean`): constructs the Hermitian matrix modulus $|X|$ (`hermitianAbs`) via functional calculus, proves Theorem 1 (`isMinimal_iff_exists_hermitian_traceOrth`, `mem_spectrum_pos_and_neg_norm_of_isMinimal`, `exists_densityMatrices_eigenspace_of_isMinimal`), establishes the six-way equivalence of Theorem 2 (`isMinimal_tfae`), and proves Corollary 1 on orthogonal support pairs $(V, W)$ (`support_tfae`) and the normal-form decomposition $A = \|A\|(P_+ - P_-) + R$ (`eq_norm_smul_projMatrix_sub_add_of_isMinimal`).
4. **Subdifferentials of $\lambda_{\max}$, $\lambda_{\min}$, and $\|A(x)\|$, and subdifferential $\mathcal{B}$-minimality** (`Subdifferentials.lean`, `NormSubdifferentials.lean`, `MinimalitySubdifferential.lean`): proves the subdifferential formula for $\lambda_{\max}$ on $M_n^h(\mathbb{C})$ (`subdifferential_maxEigenvalue_selfAdjoint_eq`), derives Theorem 3 equating $\partial(\lambda_{\max} \circ A)(x) = \Phi^{\mathbb{B}}(\partial\lambda_{\max}(A(x))) = \Phi^{\mathbb{B}}(\mathcal{D}_{S_{\max}}) = m_{S_{\max}}$ (`subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment`) and evaluating the directional derivative $\lambda_{\max}'(x, w)$ (`tendsto_maxEigenvalue_affineMatrix_slope`, `tendsto_maxEigenvalue_affineMatrix_slope_eq_sum`), establishes Proposition 3 for the spectral norm and minimum eigenvalue (`subdifferential_l2_opNorm_selfAdjoint_eq`, `subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment`, `superdifferential_minEigenvalue_affineMatrix_eq_subspaceMoment`, `subdifferential_l2_opNorm_affineMatrix_piecewise`), proves Birkhoff--James equivalence (`isMinimal_iff_birkhoffJames`), unconditional Fermat optimality (`zero_mem_subdifferential_l2_opNorm_affineMatrix_iff_isMinimal`), and the five-way balanced equivalence of Theorem 4 (`isMinimal_subdifferential_tfae`, `isMinimal_subdifferential_superdiff_tfae`), and verifies non-vacuity on the non-commutative $C^*$-subalgebra $M_2(\mathbb{C}) \oplus \mathbb{C} \subset M_3(\mathbb{C})$ (`blockM2CMatrix_nonvacuity`).
5. **Best approximants, diagonal basis changes, and concrete examples** (`Examples.lean`): proves finite-dimensional existence of best approximants (`exists_bestApproximant_isMinimal`, `exists_hermitian_bestApproximant_isMinimal`), derives the diagonal subalgebra basis-change formulas (`subspaceMoment_diag_basisChange`, `jointNumericalRangeDensity_diag_proj_basisChange`), and verifies all three Section 4 examples: the $3 \times 3$ diagonal $45^\circ$ rotation and invertible minimal matrix $M_\lambda$ (`isMinimal_ex1MinimalMatrix`), the two-qubit diagonal Pauli-string basis in $\mathbb{C}^4 \cong \mathbb{C}^2 \otimes \mathbb{C}^2$ (`two_smul_ex2PauliBasis_*`, `subspaceMoment_ex2SubspaceS_pauli`), and the block $C^*$-subalgebra $\mathcal{D}_2(\mathbb{C}) \oplus M_2(\mathbb{C}) \subset M_4(\mathbb{C})$ with minimal family $M_{\lambda, \mu}$ (`isMinimal_ex3MinimalMatrix`).

See `## Formalization Notes` for statement discrepancies identified during formalization (in Lemma 1(2), Proposition 1(5)--(6) and its face remark, Proposition 3(1)--(3), Theorem 4, and minor computational typos in Section 4 Examples 1--3) together with their amended theorems and formal counterexamples in `Papers/arxiv_2604_16041/ErrataCounterexamples.lean`.

## Section-to-Module Mapping

| Paper section (`arXiv:2604.16041v1`) | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction and preliminaries) | $\mathcal{B}$-minimality, $\mathrm{dist}(A, \mathcal{B}) = \|A\|$, $\mathrm{dist}(A, \mathcal{B}) = \mathrm{dist}(A, \mathcal{B}^h)$, Birkhoff--James orthogonality | `Defs.lean`, `MomentAndJNR.lean`, `MinimalitySubdifferential.lean` | `IsMinimal`, `isMinimal_iff_forall_isHermitian`, `isMinimal_iff_metric_infDist`, `metric_infDist_eq_isHermitian`, `isMinimal_iff_birkhoffJames` |
| Section 2 ($\mathcal{B}$-minimality framework) | $\mathcal{B}_{\mathrm{tr}}^\perp$, $\dim \mathcal{B}_{\mathrm{tr}}^\perp = n^2 - \dim \mathcal{B}$, Theorem 1 (`teo X mod`) | `Defs.lean`, `TraceOrthMinimality.lean` | `traceOrth`, `finrank_traceOrth`, `hermitianAbs`, `isMinimal_iff_exists_hermitian_traceOrth`, `mem_spectrum_pos_and_neg_norm_of_isMinimal`, `exists_densityMatrices_eigenspace_of_isMinimal` |
| Section 2 ($\mathcal{B}$-minimality framework) | Density matrices $\mathcal{D}$, $\mathcal{D}_S$, orthonormal Hermitian bases $\mathbb{B}$, $W(A_1, \dots, A_t)$, Definition 1 ($m_S$), $\Phi^{\mathbb{B}}$, change of basis matrix $C_{\mathbb{E}, \mathbb{B}}$ | `Defs.lean` | `densityMatrices`, `subspaceDensityMatrices`, `rankOneDensity`, `projMatrix`, `IsOrthonormalHermitianBasis`, `exists_orthonormalHermitianBasis_one`, `jointNumericalRangeDensity`, `subspaceMoment`, `coordProjMap`, `basisChangeMatrix`, `basisChangeMatrix_mem_orthogonalGroup` |
| Section 2 ($\mathcal{B}$-minimality framework) | Lemma 1 (`lema properties of ms`), Proposition 1 (`prop 1`), face remark, Proposition 2 (`propo: change of basis moment`) | `MomentAndJNR.lean` | `subspaceMoment_subset_jointNumericalRangeDensity`, `zero_not_mem_subspaceMoment_iff`, `convex_subspaceMoment`, `isCompact_subspaceMoment`, `subspaceMoment_eq_image_subspaceDensityMatrices`, `subspaceMoment_eq_convexHull_rankOneDensity`, `jointNumericalRangeDensity_proj_eq_unitInterval_smul_subspaceMoment`, `subspaceMoment_eq_jointNumericalRangeDensity_proj_inter_hyperplane`, `subspaceMoment_exposed_face`, `subspaceMoment_basisChange`, `jointNumericalRangeDensity_proj_basisChange` |
| Section 2 ($\mathcal{B}$-minimality framework) | Theorem 2 (`teo equiv JNR y minimal`), Corollary 1 (`coro: equival def soporte`), normal-form remark | `Minimality.lean` | `isMinimal_tfae`, `isMinimal_iff_inter_subspaceMoment_nonempty`, `isMinimal_iff_inter_jointNumericalRangeDensity_ne_singleton_zero`, `isMinimal_iff_exists_densityMatrices_trace_eq`, `support_tfae`, `eq_norm_smul_projMatrix_sub_add_of_isMinimal` |
| Section 3 (Subdifferentials and moment) | Definition 2 (`def subdiferencial`), $\partial \lambda_{\max}(A)$, Theorem 3 (`teo subdif=ms`) | `Eigenvalues.lean`, `Subdifferentials.lean`, `MinimalitySubdifferential.lean` | `maxEigenvalue`, `minEigenvalue`, `affineMatrix`, `subdifferential_maxEigenvalue_selfAdjoint_eq`, `subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment`, `tendsto_maxEigenvalue_affineMatrix_slope`, `tendsto_maxEigenvalue_affineMatrix_slope_eq_sum` |
| Section 3 (Subdifferentials and moment) | Proposition 3 (`eq subdif norma -eig matrix`), Theorem 4 (`teo equiv subdif, momentos, etc para matrices`) | `NormSubdifferentials.lean`, `MinimalitySubdifferential.lean` | `subdifferential_l2_opNorm_selfAdjoint_eq`, `subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment`, `superdifferential_minEigenvalue_affineMatrix_eq_subspaceMoment`, `subdifferential_l2_opNorm_affineMatrix_piecewise`, `zero_mem_subdifferential_l2_opNorm_affineMatrix_iff_isMinimal`, `isMinimal_subdifferential_tfae`, `isMinimal_subdifferential_superdiff_tfae` |
| Section 4 (Cases and Examples) | Diagonal basis-change equations, Example 1 ($3 \times 3$ rotation), Example 2 (`quantum ex`, Pauli strings), Example 3 ($\mathcal{D}_2(\mathbb{C}) \oplus M_2(\mathbb{C})$) | `Examples.lean` | `exists_bestApproximant_isMinimal`, `subspaceMoment_diag_basisChange`, `jointNumericalRangeDensity_diag_proj_basisChange`, `isMinimal_ex1MinimalMatrix`, `two_smul_ex2PauliBasis_*`, `subspaceMoment_ex2SubspaceS_pauli`, `blockSubalgebra`, `blockBasis`, `isMinimal_ex3MinimalMatrix` |
| Sections 2--4 | Counterexamples for statement discrepancies | `ErrataCounterexamples.lean` | `erratum_lemma1_item2`, `erratum_prop1_item5`, `erratum_prop1_item6`, `erratum_prop1_remark_not_isExtreme`, `erratum_prop3_item1_*`, `erratum_prop3_item2`, `erratum_prop3_item3`, `erratum_thm4_*`, `erratum_ex1_*`, `erratum_ex2_density`, `erratum_ex3_*` |

## Verification

From the repository root, build and check the umbrella module and its axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2604_16041
```
