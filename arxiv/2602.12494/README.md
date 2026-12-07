# On Recurrence Relations Arising from NRS(2) Applied to a Cubic Polynomial (`arXiv:2602.12494v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All mathematical arguments and main results in `arXiv:2602.12494v1` (`NRS_m=2_deg_3_leading_coeff-2.tex`, lines 1–952) hold once four minor index/notation typos in the compiled LaTeX are aligned with the paper's proofs. Each item below records the compiled source location in `arXiv:2602.12494v1`, the discrepancy, the Lean counterexample to the literal formula, and the repaired declaration.

---

### 1. Section 3, Definition 1 — Horizontal edge index lower bound in $\pi(P_1, P_2, k)$

- **Source location**: `NRS_m=2_deg_3_leading_coeff-2.tex`, lines 256–259 (`arXiv:2602.12494v1`).
- **Note**: In the definition of the $k$-th product path $\pi(P_1, P_2, k)$ of centered paths $P_1, P_2$ with radii $r_1, r_2$, the horizontal directed edges
  $$(P_1(-r_1 + 2k + 2j), P_2(r_2 - 2k)) \rightarrow (P_1(-r_1 + 2k + 2j + 2), P_2(r_2 - 2k))$$
  are stated for $1 \le j \le r_1 - k - 1$. Starting at $j = 1$ omits the initial horizontal edge ($j = 0$) leaving the corner vertex $(P_1(-r_1 + 2k), P_2(r_2 - 2k))$ whenever $k < r_1$. For example, when $r_1 = 1$, $r_2 = 0$, and $k = 0$, both $0 \le j \le r_2 - k - 1$ ($0 \le j \le -1$) and $1 \le j \le r_1 - k - 1$ ($1 \le j \le 0$) are empty, leaving $0$ directed edges whereas Lemma 3(i) gives $\mathrm{rad}(\pi(P_1, P_2, 0)) = 1$.
- **Lean counterexample**: `Papers.arxiv_2602_12494.CenteredPath.exists_counterexample_literal_horizontal_edge_bound` in `Papers/arxiv_2602_12494/CenteredPath.lean`.
- **Formalized statement**: `Papers.arxiv_2602_12494.CenteredPath.prod` and `Papers.arxiv_2602_12494.CenteredPath.prod_edgeRel_iff` in `Papers/arxiv_2602_12494/CenteredPath.lean` index the horizontal directed edges over $0 \le j < r_1 - k$ ($0 \le j \le r_1 - k - 1$), yielding a connected centered path of radius $r_1 + r_2 - 2k$.

---

### 2. Section 4, Definition 7 — Fourth argument of $\rho$ in $\mathrm{rad}(T)$

- **Source location**: `NRS_m=2_deg_3_leading_coeff-2.tex`, lines 544–547 vs. Definition 6, line 518 and proof of Theorem 2, lines 850 and 859 (`arXiv:2602.12494v1`).
- **Note**: Definition 6 (line 518) writes a height-$(n+1)$ radius-value tree as a $4$-tuple $(l, T_1, T_2, T_3)$ whose first component is the root label $l = \mathrm{val}(T)$, whereas Definition 7 (lines 544–547) writes $T = (j, T_1, T_2, T_3)$ and sets
  $$\mathrm{rad}(T) = \rho(\mathrm{rad}(T_1, T_3), \tau(\mathrm{val}(T_2)), \mathrm{ind}(T_1) + \mathrm{ind}(T_3), j),$$
  using the offset parametrization of lines 532, 850, and 859 where $\mathrm{val}(T) = \mathrm{val}(T_1) + \mathrm{val}(T_3) + j$, i.e. $j = \mathrm{val}(T) - \mathrm{val}(T_1) - \mathrm{val}(T_3)$. If the fourth argument of $\rho$ is instead read as the unshifted root label $\mathrm{val}(T)$, then at height $n = 1$ the three trees of $\mathrm{RV}_{1;2}^+ = \mathrm{RV}_{1;2}$ receive distinct radii $\{2, 4, 6\}$, making Theorem 2 impossible because any centered path containing the tree of radius $4$ would require $4 + 1 = 5 > 3 = |\mathrm{RV}_{1;2}^+|$ vertices.
- **Lean counterexample**: `Papers.arxiv_2602_12494.PlaneTernaryTree.exists_counterexample_unshifted_rad_partition` (using `Papers.arxiv_2602_12494.PlaneTernaryTree.radUnshifted`) in `Papers/arxiv_2602_12494/RadiusValueTree.lean`.
- **Formalized statement**: `Papers.arxiv_2602_12494.PlaneTernaryTree.rad` in `Papers/arxiv_2602_12494/RadiusValueTree.lean` passes the offset $\mathrm{val}(T) - \mathrm{val}(T_1) - \mathrm{val}(T_3)$ as the fourth argument of `Papers.arxiv_2602_12494.CenteredPath.rho`, under which Theorem 2 (`Papers.arxiv_2602_12494.PlaneTernaryTree.biUnion_rvPosPaths_vertexSet`, `Papers.arxiv_2602_12494.PlaneTernaryTree.rad_eq_of_mem_rvPosPaths` in `Papers/arxiv_2602_12494/RadiusValueTreePartition.lean`) holds for all $n \ge 0$.

---

### 3. Section 5, Definition 8 — Step index on the right-hand side of Equations (13)–(14)

- **Source location**: `NRS_m=2_deg_3_leading_coeff-2.tex`, lines 618–619, Equations (13)–(14) (`arXiv:2602.12494v1`).
- **Note**: Equations (13)–(14) recursively defining $\tilde{\mathrm{err}}(n+1, 0)$ and $\tilde{\mathrm{err}}(n+1, 1)$ in $\tilde{\mathrm{CH}}_2$ print index $n + 1$ rather than $n$ on every $\tilde{\mathrm{err}}$ factor on the right-hand side:
  $$\tilde{\mathrm{err}}(n+1, 0) = (\tilde{\mathrm{err}}(n+1, 0)^2 - \tilde{\mathrm{err}}(n+1, 1)^2)\tilde{\mathrm{err}}(n+1, 0).$$
  At $n = 0$ ($n + 1 = 1$), no elements $x, y \in \tilde{\mathrm{CH}}_2$ satisfying $x = (x^2 - y^2)x$ can simultaneously satisfy Theorem 1's congruence $L(x) = L(E(1)) = h_2 + h_4 + h_6$, since applying the specialization homomorphism $h_k \mapsto k + 1$ ($u_1 = u_2 = 1$) maps $L(E(1)) \mapsto 3 + 5 + 7 = 15$ and forces $15 = (15^2 - m^2) \cdot 15$, i.e. $m^2 = 224$, which has no integer solution $m \in \mathbb{Z}$. As stated on line 608 and used in the proof of Theorem 1 (lines 642 and 718–723), the intended right-hand side evaluates $\tilde{\mathrm{err}}$ at index $n$, matching Lemma 2 (lines 218–220).
- **Lean counterexample**: `Papers.arxiv_2602_12494.TildeCH2.not_exists_literal_tildeErr_rec_one` in `Papers/arxiv_2602_12494/TreeRecurrence.lean`.
- **Formalized statement**: `Papers.arxiv_2602_12494.TildeCH2.tildeErrZero` and `Papers.arxiv_2602_12494.TildeCH2.tildeErrOne` in `Papers/arxiv_2602_12494/TreeRecurrence.lean` use index $n$ on the right-hand side, for which Theorem 1 (`Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrZero_sub_treeSumE_eq_zero`, `Papers.arxiv_2602_12494.TildeCH2.projL_tildeErrOne_sub_shift_treeSumE_eq_zero`) holds for all $n \ge 0$.

---

### 4. Section 5, Proof of Theorem 2 & Corollary 1, Equation (31) — Height index and exponent in $\mathrm{RV}_{n;2}'$

- **Source location**: `NRS_m=2_deg_3_leading_coeff-2.tex`, line 824 and line 893, Equation (31) (`arXiv:2602.12494v1`).
- **Note**: Equation (31) in Corollary 1 (line 893) writes $L(E(n)) = \sum_{T \in \mathrm{RV}_{N;2}'} h_{\mathrm{val}(T)}$ with capital $N$ on the right-hand side instead of $n$, where $\mathrm{RV}_{N;2}'$ was introduced inside the induction step of Theorem 2 (line 824, building height $n = N + 1$ from height $N$) as $\{T_2 \in \mathrm{RV}_{N;2}^+ : \mathrm{val}(T_2) \ge \max(\mathrm{rad}(T_2) - 2^n, 0)\}$ with $2^n = 2^{N+1}$. Because $L(E(m)) \ne L(E(n))$ for $m \ne n$, the subscript in Equation (31) must be $n$, and for trees $T \in \mathrm{RV}_{n;2}^+$ of height $n$ the corresponding cutoff exponent is $2^{n+1}$ (matching Definition 7, line 563 when $T$ serves as the middle subtree of a height-$(n+1)$ tree). Using $2^n$ instead of $2^{n+1}$ fails at $n = 2$: every tree $T \in \mathrm{RV}_{2;2}^+$ with $\mathrm{val}(T) = 0$ has $\mathrm{ind}(T) = -8$ and hence $\mathrm{rad}(T) \ge 8$, so $\max(\mathrm{rad}(T) - 2^2, 0) \ge 4 > 0$ excludes all $\mathrm{val}(T) = 0$ trees and gives coefficient $0$ on $h_0$, whereas $L(E(2))$ has positive coefficient $3$ on $h_0$.
- **Lean counterexamples**: `Papers.arxiv_2602_12494.PlaneTernaryTree.projL_treeSumE_ne_of_ne` and `Papers.arxiv_2602_12494.PlaneTernaryTree.exists_counterexample_unshifted_exponent_rvTwoPrimeSet` in `Papers/arxiv_2602_12494/TreePositivity.lean`.
- **Formalized statement**: `Papers.arxiv_2602_12494.PlaneTernaryTree.rvTwoPrimeSet` ($\mathrm{RV}_{n;2}'$, defined with cutoff $\max(\mathrm{rad}(T) - 2^{n+1}, 0)$) in `Papers/arxiv_2602_12494/RadiusValueTree.lean` and `Papers.arxiv_2602_12494.PlaneTernaryTree.projL_treeSumE_eq_sum_rvTwoPrimeSet` in `Papers/arxiv_2602_12494/TreePositivity.lean`.

## Source & Attribution

- **Title**: *On recurrence relations arising from NRS(2) applied to a cubic polynomial*
- **Author(s)**: Mario DeFranco
- **Source**: https://arxiv.org/abs/2602.12494 (`arXiv:2602.12494v1`, submitted 2026-02-13)
- **Copyright**: Copyright © 2026 Mario DeFranco, retained under CC BY 4.0.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source work is provided "as-is" and "as-available", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2602_12494.lean` and `Papers/arxiv_2602_12494/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the preprint `arXiv:2602.12494v1`. Minor index typos noted during formalization are documented in `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the original author.

## Mathematical Scope

This directory provides a complete, unconditional formalization of `arXiv:2602.12494v1` under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), using no additional axioms or unproven hypotheses. All declarations are encapsulated inside `namespace Papers.arxiv_2602_12494`.

Given a cubic polynomial

$$f(z) = \sum_{i=0}^3 a_i z^i = \prod_{i=1}^3 (1 - u_i z) \in \mathbb{C}[z] \quad (a_0 = 1)$$

with reciprocal zeros $u_1, u_2, u_3$, the paper studies the $2$-dimensional Newton–Raphson–Simpson iteration $\mathrm{NRS}(2)$ applied to the auxiliary rational system $(f_0, f_1)$ from the initial point $(-a_1/a_2, -a_1/a_2)$. Writing the differences between the $n$-th iterate $(c_{n,0}, c_{n,1})$ and $((u_1 + u_2)/(u_1 u_2), (u_1 + u_2 + u_3)/(u_1 u_2))$ as ratios $\mathrm{err}(n, 0)/\mathrm{err}(n, -1)$ and $\mathrm{err}(n, 1)/\mathrm{err}(n, -1)$ and applying explicit monomial rescalings produces modified polynomial sequences $\mathrm{err}'(n, i) \in \mathbb{Z}[u_1, u_2][u_3]$ for $i \in \{-1, 0, 1\}$.

The formalization establishes all results of Sections 2–5 and the abstract:

1. **NRS(2) recurrences, $u_3$-degrees, and leading-coefficient recurrences (Section 2)**:
   Exact rational-function equivalence between the $2 \times 2$ Jacobian Newton step and the original polynomial recurrences $\mathrm{err}(n, i)$ (over arbitrary fields under explicit non-vanishing denominators, and unconditionally over $\mathrm{Frac}(\mathbb{Z}[u_1, u_2, u_3])$), the polynomial change-of-variables identities to $\mathrm{err}'(n, i)$, Lemma 1 ($\deg_{u_3}(\mathrm{err}'(n, -1)) = 2 \cdot 3^n - 1$ and $\deg_{u_3}(\mathrm{err}'(n, 0)) = \deg_{u_3}(\mathrm{err}'(n, 1)) = 2(3^n - 2^n)$), and Lemma 2 reducing the leading coefficients $\mathrm{err}_0(n, i) \in \mathbb{Z}[u_1, u_2]$ via $\mathrm{err}_0(n, -1) = \mathrm{err}_0(n, 1)$ to a coupled two-sequence polynomial recurrence.
2. **Centered paths and the rings $\mathrm{CH}_2$ and $\tilde{\mathrm{CH}}_2$ (Section 3)**:
   Centered paths $P$ of radius $r$, product paths $\pi(P_1, P_2, k)$, the piecewise-linear radius function $\rho(r_1, r_2, x, y)$, and the Cartesian partition Lemma 3; the bivariate Clebsch–Gordan product formula for complete homogeneous symmetric polynomials `MvPolynomial.hsymm (Fin 2)`; the commutative ring $\mathrm{CH}_2$, the non-commutative non-unital ring $\tilde{\mathrm{CH}}_2$, the shift operators $S_k$, the non-unital ring homomorphism $L : \tilde{\mathrm{CH}}_2 \to \mathrm{CH}_2$ and its kernel span characterization, and the commutator/kernel identities of Lemmas 4–7.
3. **Radius-value trees and centered-path partitions (Section 4 and Theorem 2)**:
   Rooted plane ternary trees labeled by even integers ($\mathrm{RV}_n$, $\mathrm{RV}_{n;2}$, $\mathrm{RV}_{n;2}^+$, and $\mathrm{RV}_{n;2}'$), the sign function $\mathrm{sgn}(T)$, the involution $\mathrm{Inv}$ and Lemma 8 ($\mathrm{val}(\mathrm{Inv}(T)) = 2^{n+1} - j$ when $\mathrm{val}(T) = 2^{n+1} + j$), Theorem 2 partitioning $\mathrm{RV}_{n;2}^+$ into pairwise-disjoint centered paths of even radius on which $\mathrm{ind}(T)$ matches the path coordinate and $\mathrm{rad}(T)$ is constant, and the path-reflection involution $\iota$ on $\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$.
4. **Combinatorial tree sums and positivity of leading error terms (Section 5 and Abstract)**:
   Theorem 1 proving $\tilde{\mathrm{err}}(n, 0) \equiv E(n) \pmod{\mathrm{Ker}(L)}$ and $\tilde{\mathrm{err}}(n, 1) \equiv S_{-1}(E(n)) \pmod{\mathrm{Ker}(L)}$ for $E(n) = \sum_{T \in \mathrm{RV}_{n;2}} \mathrm{sgn}(T)\tilde{h}_{\mathrm{val}(T)}$; Corollary 1 cancelling $W_n = \mathrm{RV}_{n;2} \setminus \mathrm{RV}_{n;2}^+$ via a sign-reversing involution to obtain $E(n) = \sum_{T \in \mathrm{RV}_{n;2}^+} \tilde{h}_{\mathrm{val}(T)} = \sum_{k=2^n - r(n)}^{2^n + r(n)} c_{2k} \tilde{h}_{2k}$ ($r(n) = 3^n - 2^n$) with $c_{2k} > 0$, symmetry $c_{2^{n+1}-2i} = c_{2^{n+1}+2i}$, unimodality $c_{2^{n+1}-2i} \ge c_{2^{n+1}-2i-2}$, and $L(E(n)) = \sum_{T \in \mathrm{RV}_{n;2}'} h_{\mathrm{val}(T)}$; and the synthesis theorems proving that $\mathrm{err}_0(n, 0)$, $\mathrm{err}_0(n, 1)$, and $\mathrm{err}_0(n, -1)$ are nonzero symmetric homogeneous polynomials in $\mathbb{Z}[u_1, u_2]$ with nonnegative integer coefficients, hence positive-coefficient rational functions in the zeros $(z_1, z_2)$ of $f(z)$.

## Section-to-Module Mapping

All declarations below reside inside `namespace Papers.arxiv_2602_12494`.

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (definitions & recurrences) | `Papers.arxiv_2602_12494.CubicRecurrenceDefs` | `cubicFromRecipZeros`, `nrs2Aux0`, `nrs2Aux1`, `nrs2Jacobian`, `nrs2Iter`, `nrs2ErrOrigZero`, `nrs2ErrModZero`, `substU`, `substU_nrs2ErrOrigZero`, `nrs2ErrLeadZero` |
| Section 2 (Lemmas 1–2 & error fractions) | `Papers.arxiv_2602_12494.CubicRecurrence` | `nrs2ErrModNegOne_natDegree`, `nrs2ErrModZero_natDegree`, `nrs2ErrModOne_natDegree`, `nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne`, `nrs2ErrLeadZero_succ`, `nrs2ErrLeadOne_succ`, `nrs2Iter_err_zero`, `nrs2Iter_err_zero_fractionRing` |
| Section 3 (paths & `hsymm`) | `Papers.arxiv_2602_12494.CenteredPath` | `CenteredPath`, `CenteredPath.rho`, `CenteredPath.prod`, `CenteredPath.prod_rad`, `CenteredPath.prod_rad_eq_rho`, `CenteredPath.disjiUnion_prod_vertexSet`, `CenteredPath.prod_hasVertexAt_eq_add`, `hsymm_fin_two_mul` |
| Section 3 ($\tau$ & $\mathrm{CH}_2$) | `Papers.arxiv_2602_12494.CH2Ring` | `tau`, `CH2`, `CH2.h`, `CH2.h_mul_h`, `CH2.evalOnes` |
| Section 3 ($\tilde{\mathrm{CH}}_2$ & Lemmas 4–7) | `Papers.arxiv_2602_12494.TildeCH2Ring` | `TildeCH2`, `TildeCH2.shift`, `TildeCH2.projL`, `TildeCH2.kerLSubmodule`, `TildeCH2.mul_eq_zero_of_projL_eq_zero`, `TildeCH2.tildeH_mul_sub_pred_mul_pred`, `TildeCH2.tildeH_mul_sub_sub_two_mul`, `TildeCH2.tildeU`, `TildeCH2.tildeH_add_mul_sub_mul_add`, `TildeCH2.tildeH_add_add_sub_mul_sub_mul`, `TildeCH2.projL_tildeU_add_tildeU_eq_zero`, `TildeCH2.projL_tildeU_self_eq_zero` |
| Section 4 (trees & Lemma 8) | `Papers.arxiv_2602_12494.RadiusValueTree` | `PlaneTernaryTree`, `PlaneTernaryTree.IsRVTree`, `PlaneTernaryTree.rvTwoSet`, `PlaneTernaryTree.inv`, `PlaneTernaryTree.val_inv_of_mem_rvTwoSet`, `PlaneTernaryTree.ind`, `PlaneTernaryTree.rad`, `PlaneTernaryTree.rvTwoPosSet`, `PlaneTernaryTree.rvTwoPrimeSet`, `PlaneTernaryTree.maxRVTree` |
| Section 5 (Theorem 2 & $\iota$) | `Papers.arxiv_2602_12494.RadiusValueTreePartition` | `PlaneTernaryTree.rvPosPaths`, `PlaneTernaryTree.biUnion_rvPosPaths_vertexSet`, `PlaneTernaryTree.pairwiseDisjoint_rvPosPaths_vertexSet`, `PlaneTernaryTree.even_rad_of_mem_rvPosPaths`, `PlaneTernaryTree.ind_eq_of_mem_rvPosPaths_hasVertexAt`, `PlaneTernaryTree.rad_eq_of_mem_rvPosPaths`, `PlaneTernaryTree.iotaPos`, `PlaneTernaryTree.treeSumE` |
| Section 5 (Definition 8 & Theorem 1) | `Papers.arxiv_2602_12494.TreeRecurrence` | `TildeCH2.tildeErrZero`, `TildeCH2.tildeErrOne`, `TildeCH2.projL_tildeErrZero_sub_treeSumE_eq_zero`, `TildeCH2.projL_tildeErrOne_sub_shift_treeSumE_eq_zero`, `CH2.evalHomog`, `nrs2ErrLeadZero_eq_evalHomog_treeSumE`, `nrs2ErrLeadOne_eq_evalHomog_shift_treeSumE` |
| Section 5 (Corollary 1) | `Papers.arxiv_2602_12494.TreePositivity` | `PlaneTernaryTree.badTreeInv`, `PlaneTernaryTree.treeSumE_eq_sum_rvTwoPosSet`, `PlaneTernaryTree.rvPosCoeff`, `PlaneTernaryTree.treeSumE_eq_sum_Icc`, `PlaneTernaryTree.rvPosCoeff_pos`, `PlaneTernaryTree.rvPosCoeff_symm`, `PlaneTernaryTree.rvPosCoeff_ge_succ`, `PlaneTernaryTree.projL_treeSumE_eq_sum_rvTwoPrimeSet` |
| Abstract & Section 5 synthesis | `Papers.arxiv_2602_12494.Positivity` | `nrs2ErrLeadZero_eq_sum_rvTwoPrimeSet`, `nrs2ErrLeadOne_eq_sum_hsymm`, `coeff_nrs2ErrLeadZero_nonneg`, `coeff_nrs2ErrLeadOne_nonneg`, `aeval_inv_nrs2ErrLeadZero`, `aeval_inv_nrs2ErrLeadOne`, `cubicFromRecipZeros_two_three_five_complex_nrs2` |
