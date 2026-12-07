# Generalized Inverses of Matrix Products: From Fundamental Subspaces to Randomized Decompositions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint by Michał P. Karpowicz and Gilbert Strang (`arXiv:2602.00386v1`, dated 2026-01-30).

## Formalization Notes

The following eight notes document statement discrepancies observed in `mpk_gs_pseudoinverse_laa.tex` (`arXiv:2602.00386v1`, dated 2026-01-30) during formalization (in Sections 4.1, 4.2, 5.1, 6, 6.2, and 7.1), each accompanied by a Lean 4 counterexample and amended formulation in `namespace Papers.arxiv_2602_00386`.

### 1. Consistency condition and homogeneous factor for $A^+ \boldsymbol{b} = \boldsymbol{x}$ (Section 4.1, lines 538–546)

- **Source location**: `mpk_gs_pseudoinverse_laa.tex`, Section 4.1, lines 538–546 (`arXiv:2602.00386v1`).
- **Source statement**: For the equation $A^+ \boldsymbol{b} = \boldsymbol{x}$, the text states: *"For any given $\boldsymbol{x}$ and arbitrary $\boldsymbol{w}$, the general solution $\boldsymbol{b}$ to that equation is equal to $\boldsymbol{b} = A\boldsymbol{x} + (I_m - AA^+)\boldsymbol{w}$"*, and displays $\boldsymbol{x} = A^+\boldsymbol{b} = A^+A\boldsymbol{x} + (A - A^+AA^+)\boldsymbol{w} = A^+A\boldsymbol{x}$.
- **Note**:
  1. The equation $A^+\boldsymbol{b} = \boldsymbol{x}$ admits a solution $\boldsymbol{b}$ if and only if $\boldsymbol{x} \in \mathbf{C}(A^T)$ (equivalently $A^+A\boldsymbol{x} = \boldsymbol{x}$). When $\boldsymbol{x} \notin \mathbf{C}(A^T)$, setting $\boldsymbol{b} = A\boldsymbol{x} + (I_m - AA^+)\boldsymbol{w}$ yields $A^+\boldsymbol{b} = A^+A\boldsymbol{x} \neq \boldsymbol{x}$.
  2. In the displayed calculation, multiplying $(I_m - AA^+)\boldsymbol{w}$ on the left by $A^+$ gives $(A^+ - A^+AA^+)\boldsymbol{w} = \boldsymbol{0}$, whereas $(A - A^+AA^+)\boldsymbol{w}$ need not vanish in general (for example when $A = \mathrm{diag}(2, 0)$).
- **Lean witness & repair** ([Subspaces.lean](Papers/arxiv_2602_00386/Subspaces.lean)):
  - Counterexamples: `Papers.arxiv_2602_00386.pinv_mulVec_general_solution_counterexample` (with $A = \mathrm{diag}(1, 0)$, $\boldsymbol{x} = (0, 1)^T$, $\boldsymbol{w} = \boldsymbol{0}$, giving $A^+\boldsymbol{b} = \boldsymbol{0} \neq \boldsymbol{x}$) and `Papers.arxiv_2602_00386.sub_pinv_mul_self_mul_pinv_mulVec_ne_zero_counterexample` (with $A = \mathrm{diag}(2, 0)$ and $\boldsymbol{w} = (1, 0)^T$, giving $(A - A^+AA^+)\boldsymbol{w} \neq \boldsymbol{0}$).
  - Amended statements: `Papers.arxiv_2602_00386.exists_pinv_mulVec_eq_iff`, `Papers.arxiv_2602_00386.pinv_mulVec_eq_iff_exists` (and `_transpose`), and `Papers.arxiv_2602_00386.pinv_sub_pinv_mul_self_mul_pinv_mulVec`.

### 2. Nullspace–column-space intersection $\mathbf{N}(A) \cap \mathbf{C}(A^g)$ (Section 4.2, line 641)

- **Source location**: `mpk_gs_pseudoinverse_laa.tex`, Section 4.2, line 641 (`arXiv:2602.00386v1`).
- **Source statement**: For $A = \begin{bmatrix} 1 & 0 \\ 0 & 0 \\ 0 & 0 \end{bmatrix}$ and the non-reflexive $\{1\}$-inverse $A^g = \begin{bmatrix} 1 & 3 & 2 \\ 3 & 3 & 2 \end{bmatrix}$, line 641 writes: *"First, there is the case of $\mathbf{N}(A) \cap \mathbf{C}(A^g) = \{\boldsymbol{0}\}$."*
- **Note**: As computed just above in lines 620–632, $\mathbf{C}(A^g) = \mathbb{R}^2$ while $\mathbf{N}(A) = \{(0, b)^T : b \in \mathbb{R}\}$, so $\mathbf{N}(A) \cap \mathbf{C}(A^g) = \mathbf{N}(A) \neq \{\boldsymbol{0}\}$.
- **Lean witness & repair** ([Penrose.lean](Papers/arxiv_2602_00386/Penrose.lean)):
  - Counterexample: `Papers.arxiv_2602_00386.subspace_interaction_ker_inter_range_nonempty` (exhibiting $(0, 1)^T \in \ker A \cap \mathrm{range}\,A^g$ with $(0, 1)^T \neq \boldsymbol{0}$, alongside the exact subspace characterizations in `Papers.arxiv_2602_00386.subspace_interaction_example_subspaces`).

### 3. Range and nullspace of the right oblique projector $H_Q \bar{R}$ (Section 5.1, line 827)

- **Source location**: `mpk_gs_pseudoinverse_laa.tex`, Section 5.1, line 827 (`arXiv:2602.00386v1`).
- **Source statement**: For $H_Q = Q(\bar{R}Q)^+$ with $\bar{R} \in \mathbb{R}^{r \times n}$ and $Q \in \mathbb{R}^{n \times q}$, the text writes: *"Similarly, the oblique projector $H_Q \bar{R}$ projects onto the row space $\mathbf{C}(A^T)$ along the nullspace $\mathbf{N}(Q)$."*
- **Note**: Acting on column vectors in $\mathbb{R}^n$, the idempotent matrix $F = H_Q \bar{R} = Q(\bar{R}Q)^+\bar{R}$ has nullspace $\mathbf{N}(\bar{R}) = \mathbf{N}(A)$ and column space contained in $\mathbf{C}(Q)$ (equal to $\mathbf{C}(Q)$ when $\mathrm{rank}(\bar{R}Q) = q$). It is the transpose $F^T = \bar{R}^T (Q^T \bar{R}^T)^+ Q^T$ (equivalently left row-vector action $\boldsymbol{x}^T \mapsto \boldsymbol{x}^T H_Q \bar{R}$) that projects onto $\mathbf{C}(\bar{R}^T) = \mathbf{C}(A^T)$ along $\mathbf{N}(Q^T)$ (note also $\mathbf{N}(Q) \subseteq \mathbb{R}^q$).
- **Lean witness & repair** ([Randomized.lean](Papers/arxiv_2602_00386/Randomized.lean)):
  - Counterexample: `Papers.arxiv_2602_00386.oblique_proj_right_counterexample` (for $\bar{R} = \begin{bmatrix} 1 & 2 \end{bmatrix}$ and $Q = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $\mathrm{rank}(\bar{R}Q) = \mathrm{rank}(\bar{R}) = \mathrm{rank}(Q) = 1$, yet $\mathrm{range}\,F \neq \mathrm{range}\,\bar{R}^T$, while $\mathrm{range}\,F^T = \mathrm{range}\,\bar{R}^T$ and $\ker F^T = \ker Q^T$).
  - Repaired characterizations: `Papers.arxiv_2602_00386.oblique_proj_right_idempotent_ker` and `Papers.arxiv_2602_00386.oblique_proj_right_range_eq_of_rank_eq_card`.

### 4. Low-rank randomized SVD projector $A(\bar{Q}^T A)^+\bar{Q}^T$ vs. $\bar{Q}\bar{Q}^T$ (Section 6 introduction, line 1293)

- **Source location**: `mpk_gs_pseudoinverse_laa.tex`, Section 6 introduction, lines 1279–1293 (`arXiv:2602.00386v1`).
- **Source statement**: For a column sketch $AQ = \bar{Q}\bar{R}$ with $\bar{Q}^T\bar{Q} = I$ and $P = \bar{Q}$, line 1293 states: *"The oblique projector $A(P^TA)^+P^T$ becomes an orthogonal one $A(\bar{Q}^TA)^+\bar{Q}^T$, projecting onto the column space $\mathbf{C}(\bar{Q})$ along the nullspace $\mathbf{N}(\bar{Q}^T)$."*
- **Note**: In the low-rank sketching regime $q < \mathrm{rank}(A)$ where $\mathbf{C}(A) \not\subseteq \mathbf{C}(\bar{Q})$, the matrix $A(\bar{Q}^T A)^+\bar{Q}^T$ is idempotent with nullspace $\mathbf{N}(\bar{Q}^T)$, but need neither be symmetric (hence not an orthogonal projector) nor have column space $\mathbf{C}(\bar{Q})$. Instead, $(\bar{Q}\bar{Q}^T A)(\bar{Q}^T A)^+\bar{Q}^T = \bar{Q}\bar{Q}^T$ holds unconditionally for the range-finder approximation $\hat{A} = \bar{Q}\bar{Q}^T A$, and $A(\bar{Q}^T A)^+\bar{Q}^T = \bar{Q}\bar{Q}^T$ holds when $\mathbf{C}(A) \subseteq \mathbf{C}(\bar{Q})$ (exact range recovery).
- **Lean witness & repair** ([Applications.lean](Papers/arxiv_2602_00386/Applications.lean)):
  - Counterexample: `Papers.arxiv_2602_00386.randomized_svd_oblique_not_orth_counterexample` (with invertible $A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ and $Q = \bar{Q} = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $\bar{R} = \begin{bmatrix} 1 \end{bmatrix}$, where $A(\bar{Q}^T A)^+\bar{Q}^T = \begin{bmatrix} 1 & 0 \\ 1/2 & 0 \end{bmatrix}$ is non-symmetric and its range differs from $\mathbf{C}(\bar{Q})$).
  - Amended statements: `Papers.arxiv_2602_00386.randomized_svd_approx_orth_proj` (and `_transpose`) and `Papers.arxiv_2602_00386.randomized_svd_orth_proj` (and `_transpose`).

### 5. Missing transpose and reversed product in the CUR pseudoinverse display (Section 6 introduction, line 1325)

- **Source location**: `mpk_gs_pseudoinverse_laa.tex`, Section 6 introduction, line 1325 (`arXiv:2602.00386v1`).
- **Source statement**: For row-selection matrix $P = I_m(:, \mathcal{I})$ and column-selection matrix $Q = I_n(:, \mathcal{J})$, the display prints $A^+_p = (A I_m(:, \mathcal{I}))^+ I_m(:, \mathcal{I}) A I_n(:, \mathcal{J}) (A I_n(:, \mathcal{J}))^+$.
- **Note**: Substituting $P = I_m(:, \mathcal{I})$ into $(P^T A)^+ P^T A Q (A Q)^+$ requires the transposed row sketch $P^T A = I_m(:, \mathcal{I})^T A = A(\mathcal{I}, :)$, matching line 1316 and lines 1340–1344. Writing $A I_m(:, \mathcal{I})$ without transposition and order reversal is non-conformable when $m \neq n$, and yields an inequivalent matrix even when $m = n = k$ and $P = P^T$ is invertible.
- **Lean witness & repair** ([Applications.lean](Papers/arxiv_2602_00386/Applications.lean)):
  - Counterexample: `Papers.arxiv_2602_00386.cur_sketch_left_factor_counterexample` (with $A = \begin{bmatrix} 1 & 2 \\ 0 & 1 \end{bmatrix}$, $\mathcal{I} = [1, 0]$, $\mathcal{J} = [0, 1]$, where $P = P^T$ swaps rows, $(P^T A)^+ (P^T A Q) (A Q)^+ = A^+$, yet $(A P)^+ (P A Q) (A Q)^+ \neq A^+$).
  - Repaired characterization: `Papers.arxiv_2602_00386.pinv_eq_pinv_cur_iff_rank_eq`.

### 6. Vacuity of the strict global threshold $\gamma = 2/\lambda_2(L)$ in the resistance ordering rules (Section 6.2, lines 1609–1616)

- **Source location**: `mpk_gs_pseudoinverse_laa.tex`, Section 6.2, Theorem 8 (ordering inference rules), lines 1609–1616 (`arXiv:2602.00386v1`).
- **Source statement**: With $\gamma = 2/\lambda_2(L)$, the ordering inference rules of Theorem 8 state that if $\tilde{R}_{ij} - \tilde{R}_{ik} < -\gamma$ then $R_{ij} - R_{ik} < 0$, and if $\tilde{R}_{ij} - \tilde{R}_{ik} > \gamma$ then $R_{ij} - R_{ik} > 0$.
- **Note**: While the underestimation bound $\tilde{R}_{ij} \le R_{ij}$ and the additive difference bound $\lvert (\tilde{R}_{ij} - \tilde{R}_{ik}) - (R_{ij} - R_{ik}) \rvert \le 2/\lambda_2(L)$ hold non-vacuously for every connected weighted graph on $\lvert V \rvert \ge 2$ vertices, combining $0 \le \tilde{R}_{pq} \le R_{pq} \le 2/\lambda_2(L)$ gives $-\gamma \le -\tilde{R}_{ik} \le \tilde{R}_{ij} - \tilde{R}_{ik} \le \tilde{R}_{ij} \le \gamma$ for all $i, j, k$. Consequently, the strict antecedents $\tilde{R}_{ij} - \tilde{R}_{ik} < -2/\lambda_2(L)$ and $\tilde{R}_{ij} - \tilde{R}_{ik} > 2/\lambda_2(L)$ are never satisfied on any connected resistor network. Replacing the global resistance-diameter bound $2/\lambda_2(L)$ by any upper bound $R_{ij} - \tilde{R}_{ij} \le \eta$ (or $R_{ik} - \tilde{R}_{ik} \le \eta$) yields non-vacuous one-sided ordering inference rules (since $R_{ik} - \tilde{R}_{ik} \ge 0$).
- **Lean witness & repair** ([Resistance.lean](Papers/arxiv_2602_00386/Resistance.lean)):
  - Vacuity proof: `Papers.arxiv_2602_00386.abs_approxEffectiveResistance_sub_le_two_div_algebraicConnectivity` (proving $\lvert \tilde{R}_{ij} - \tilde{R}_{ik} \rvert \le 2/\lambda_2(L)$ for all $i, j, k$ on every connected nontrivial resistor network).
  - Non-vacuous repaired ordering rules & witness: `Papers.arxiv_2602_00386.effectiveResistance_lt_of_approx_sub_lt_of_error_le`, `Papers.arxiv_2602_00386.effectiveResistance_gt_of_approx_sub_gt_of_error_le`, and `Papers.arxiv_2602_00386.pathFourNetwork_nonvacuous_ordering_witness` (alongside the literal implications `Papers.arxiv_2602_00386.effectiveResistance_lt_of_approx_sub_lt` and `Papers.arxiv_2602_00386.effectiveResistance_gt_of_approx_sub_gt`).

### 7. Unprojected commutation in the reverse-order-law summary (Section 7.1, line 1858)

- **Source location**: `mpk_gs_pseudoinverse_laa.tex`, Section 7.1 (Related Work, Greville's reverse-order conditions display), line 1858 (`arXiv:2602.00386v1`).
- **Source statement**: Summarizing Greville's reverse-order law, the text writes that $(AB)^+ = B^+ A^+$ holds if and only if $\mathbf{C}(BB^*A^*) \subseteq \mathbf{C}(A^*)$ and $\mathbf{C}(A^*AB) \subseteq \mathbf{C}(B)$, *"or equivalently, when $A^*ABB^* = BB^*A^*A$."*
- **Note**: Greville's range inclusions are equivalent to the *projected* commutation relations $A^+ A (B B^*) = (B B^*) A^+ A$ and $(A^* A) B B^+ = B B^+ (A^* A)$, rather than the unprojected identity $A^* A B B^* = B B^* A^* A$. In particular, any invertible $2 \times 2$ matrices satisfy $(A B)^+ = B^+ A^+$, whereas $A^T A$ and $B B^T$ need not commute.
- **Lean witness & repair** ([Greville.lean](Papers/arxiv_2602_00386/Greville.lean)):
  - Counterexample: `Papers.arxiv_2602_00386.greville_normal_commute_counterexample` (with invertible $A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ and $B = \begin{bmatrix} 1 & 0 \\ 0 & 2 \end{bmatrix}$, where $(A B)^+ = B^+ A^+$ holds yet $A^T A B B^T \neq B B^T A^T A$).
  - Repaired characterizations: `Papers.arxiv_2602_00386.pinv_mul_eq_iff_greville_commute`, `Papers.arxiv_2602_00386.pinv_mul_eq_iff_greville_range`, and `Papers.arxiv_2602_00386.pinv_mul_eq_iff_two_sided_proj`.

### 8. Row-space condition for recovering $\boldsymbol{x}$ from $\boldsymbol{b} = A\boldsymbol{x} + (I_m - AG)\boldsymbol{w}$ (Section 4.2, lines 651–656)

- **Source location**: `mpk_gs_pseudoinverse_laa.tex`, Section 4.2, lines 651–656 (`arXiv:2602.00386v1`).
- **Source statement**: Discussing recovery of $\boldsymbol{x}$ via $G\boldsymbol{b} = \boldsymbol{x}$ from $\boldsymbol{b} = A\boldsymbol{x} + (I_m - AG)\boldsymbol{w}$ for a $\{1\}$-inverse $G = A^g$, lines 651–655 state: *"To get $\boldsymbol{x}$ from $\boldsymbol{b} = A\boldsymbol{x} + (I_m - AG)\boldsymbol{w}$, it is necessary to have $GA\boldsymbol{x}$ in the row space $\mathbf{C}(A^T)$ and $(I_m - AG)\boldsymbol{w}$ in the nullspace $\mathbf{N}(A^g)$."*
- **Note**: Expanding $G\boldsymbol{b} = GA\boldsymbol{x} + (G - GAG)\boldsymbol{w}$ shows that $G(A\boldsymbol{x} + (I_m - AG)\boldsymbol{w}) = \boldsymbol{x}$ holds for all $\boldsymbol{w}$ if and only if $GA\boldsymbol{x} = \boldsymbol{x}$ and $GAG = G$ (i.e., $G$ is an outer $\{2\}$-inverse), rather than requiring $GA\boldsymbol{x} \in \mathbf{C}(A^T)$. In the paper's own Section 4.2 example $A = \begin{bmatrix} 1 & 0 \\ 0 & 0 \\ 0 & 0 \end{bmatrix}$ and $G = A^g = \begin{bmatrix} 1 & 3 & 2 \\ 3 & 3 & 2 \end{bmatrix}$, taking $\boldsymbol{x} = (13, 39)^T$ and $\boldsymbol{w} = \boldsymbol{0}$ gives $\boldsymbol{b} = A\boldsymbol{x} = (13, 0, 0)^T$ and $G\boldsymbol{b} = GA\boldsymbol{x} = \boldsymbol{x}$, even though $GA\boldsymbol{x} = (13, 39)^T \notin \mathbf{C}(A^T) = \{(a, 0)^T : a \in \mathbb{R}\}$.
- **Lean witness & repair** ([Penrose.lean](Papers/arxiv_2602_00386/Penrose.lean)):
  - Counterexample: `Papers.arxiv_2602_00386.subspace_interaction_recovery_not_in_rowSpace_counterexample` (showing $A^g (A\boldsymbol{x} + (I_3 - AA^g)\boldsymbol{w}) = \boldsymbol{x}$ and $A^g A \boldsymbol{x} = \boldsymbol{x}$ while $A^g A \boldsymbol{x} \notin \mathrm{range}\,A^T$).
  - Repaired characterizations: `Papers.arxiv_2602_00386.innerInverse_mulVec_affine_eq` and `Papers.arxiv_2602_00386.forall_innerInverse_mulVec_affine_eq_iff`.

## Source & Attribution

- **Title**: *Generalized Inverses of Matrix Products: From Fundamental Subspaces to Randomized Decompositions*
- **Author(s)**: Michał P. Karpowicz and Gilbert Strang
- **Copyright**: Copyright © 2026 Michał P. Karpowicz and Gilbert Strang (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2602.00386](https://arxiv.org/abs/2602.00386) (`arXiv:2602.00386v1`, `arXiv:2602.00386`; `arXiv math.NA`, 2026-01-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2602_00386.lean` and `Papers/arxiv_2602_00386/*.lean`) and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint, translating its statements, proofs, and worked numerical examples into Lean 4 and documenting verified statement discrepancies in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, theorems, subspace characterizations, matrix-equation parametrizations, sketching recipes, graph-Laplacian resistance bounds, and worked numerical examples from Sections 1–7 of `mpk_gs_pseudoinverse_laa.tex` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms, inside `namespace Papers.arxiv_2602_00386`. Non-mathematical MATLAB code listings in Section 6 (introduction and Section 6.1) are represented through the exact matrix identities they implement (including the thin-QR generalized Nyström formula). Eight statement discrepancies in the preprint are documented with Lean 4 counterexamples and amended formulations in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source section / results | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Sec. 1–2 (Theorem 1, Lemma 1, Figures 1–2) | [Basic.lean](Papers/arxiv_2602_00386/Basic.lean) | Four fundamental subspaces & `pinv` bijections, column-space deflation and nullspace inflation rank equivalences, five-step subspace proof of the full-rank reverse-order law, `1 × 2` / `2 × 1` failure witness and `2 × 2` non-full-rank example |
| Sec. 2–3, Sec. 7.1 (Greville's conditions, Theorem 2, Figures 3–4) | [Greville.lean](Papers/arxiv_2602_00386/Greville.lean) | Greville's range, projector, projected-commutator, and two-sided projection characterizations, `Aᵀ A B Bᵀ = B Bᵀ Aᵀ A` counterexample, universally valid product formula `(C * R₀).pinv = (C.pinv * C * R₀).pinv * (C * R₀ * R₀.pinv).pinv` and worked example |
| Sec. 4 intro & Sec. 4.1 (full-rank pseudoinverse & Marsaglia–Styan formulas) | [Subspaces.lean](Papers/arxiv_2602_00386/Subspaces.lean) | `2 × 3` CR elimination example, MacDuffee full-rank factorization formula, `A⁺ b = x` consistency criteria, affine solutions, and counterexamples, Marsaglia–Styan block completion for `{1}`- and `{1,2}`-inverses + Section 4.2 block-completion witness |
| Sec. 4.2 & Sec. 5 intro (Figure 5, Theorem 3) | [Penrose.lean](Papers/arxiv_2602_00386/Penrose.lean) | Worked `3 × 2` / `2 × 3` non-reflexive `{1}`-inverse RREF factorizations, eight fundamental subspaces, inclusions, intersection & affine-recovery counterexamples, and orthogonal projections; `{1}`-inverse linear-system solutions and Penrose's equation `Cbar * X * Rbar = A` |
| Sec. 5.1–5.3 (Figure 6, Theorems 4–7) | [Randomized.lean](Papers/arxiv_2602_00386/Randomized.lean) | Sketched `{1,2}`-inverses and oblique projectors + right-projector counterexample, rank-preservation characterization of the sketched Moore–Penrose formula, QR and random sketching recipes & worked examples, sketched `{1,2}`-inverses + non-symmetry witness, unitary/orthogonal Nyström invariance |
| Sec. 6 intro, Sec. 6.1 & Sec. 7.2 (randomized SVD, CUR, sparse sensor placement, generalized Nyström) | [Applications.lean](Papers/arxiv_2602_00386/Applications.lean) | Randomized SVD sketch identity, low-rank and exact orthogonal projectors + oblique counterexample, CUR & Hamm–Huang exactness equivalences + left-factor counterexample, QR/LU sparse sensor placement, generalized Nyström exactness, thin-QR formula & rank-drop witness |
| Sec. 6.2 (*Effective resistance calculations*, lines 1486–1588) | [Laplacian.lean](Papers/arxiv_2602_00386/Laplacian.lean) | `hermitianPseudoInverse` / `pinv` bridge, effective and sketched resistance matrices, signed edge-incidence factorization `L = Aᵀ W A` bridged to `SusceptancePTDF`, equilibrium potentials `x = L⁺ f + a 1`, `approxEffectiveResistance`, Kron reduction invariance |
| Sec. 6.2 & Sec. 7.2 (Theorem 8, ordering inference rules, lines 1591–1840) | [Resistance.lean](Papers/arxiv_2602_00386/Resistance.lean) | Variational supremum characterizations, canonical `ResistorNetwork.algebraicConnectivity` bridged to `eigenvalues₀` (`λ₂(L) > 0`), principal-submatrix underestimate `R̃_{ij} ≤ R_{ij}`, additive `2 / λ₂(L)` error bounds, vacuity of strict `2 / λ₂(L)` threshold and non-vacuous `η`-bounded ordering inference, four-vertex path-graph verification |
| All modules re-exported | [../arxiv_2602_00386.lean](Papers/arxiv_2602_00386/) | Top-level paper umbrella |
