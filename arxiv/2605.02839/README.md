# Combinatorics of Hamiltonian Normal Forms (`arXiv:2605.02839v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of D. Treschev, *Combinatorics of Hamiltonian Normal Forms* (`arXiv:2605.02839v2`, compiled source `hamcomb05.tex`).

All definitions, lemmas, propositions, corollaries, examples, and theorems from `hamcomb05.tex` — including the 1-DOF nonlinear invariant $S[H]$ and Lagrange–Bürmann inversion formulas (Theorems 1 and 4, Corollary 3.1, Lemma 2.1, Lemma 3.1), the direct-sum and infinite-horizon time-averaging theory (Proposition 2.1, Corollary 2.1, Lemma 2.2), the homogeneous polynomial structure of normal form coefficients (Theorem 2, Definition 2.1, Lemma 6.1), the marked full binary tree calculus $\mathcal{T}_s^\circ$ (Definition 2.2, Definition 7.1, Lemmas 7.1–7.3, Corollary 7.1), the Bernoulli weights $J_k$ and $L_k$ (Lemma 8.1, Propositions 8.1 and 8.2), the normalization recursion (Lemma 5.1), and the unconditional marked-tree expansion of the Birkhoff normal form (Theorem 3 and eq. (2.7)) — are formalized and proved under standard Lean axioms with zero `sorry`.

## Source & Attribution

- **Title**: *Combinatorics of Hamiltonian Normal Forms*
- **Author(s)**: D. Treschev
- **Copyright**: Copyright © 2026 D. Treschev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.02839 (`arXiv:2605.02839v2`); DOI: https://doi.org/10.1134/s1560354726050035
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live strictly inside `namespace Papers.arxiv_2605_02839` and are re-exported by `Papers/arxiv_2605_02839.lean`.

| Module | Paper Sections | Key Contents |
| --- | --- | --- |
| `Defs.lean` | §§1, 2.2, 2.3 | `PhaseVar`, `FormalSeries n` (`MvPowerSeries (Fin n ⊕ Fin n) ℂ`), `HigherOrderSeries n` ($\mathcal{F}$), `poissonBracket`, `quadHamiltonian` ($H_2$), `opD`, `opA`, `opB`, `linearFlowAction`, `delta` |
| `ThreeOperators.lean` | §§2.3 | $\{H_2, F\} = \mathcal{D}F$, operator algebra, Proposition 2.1 (`prop_D_directSum`), Corollary 2.1 (`cor_opB_ker`, `cor_opD_opB_range`, `cor_opB_opD_range`, `opDRangeEquiv`), Lemma 2.2 (`lem_aver_coeff`, `lem_aver_productTopology`) |
| `OneDegreeOfFreedom.lean` | §§2.1, 3.3 | 1-DOF averaging `aver1dof`, eq. (3.3), functional `opS` ($S[H]$, eq. (2.3)), $S_2$ display (`coeff_two_opS`), Lemma 3.1 (`lem_1dof`), Lie variation identity (`lieVariation_opS_eq_zero`) |
| `OneDofNormalForm.lean` | §§2.1, 3.1, 3.2 | Formal symplectic flows `IsFormalHamFlow`, Theorem 4 (`theo_1dof_sym_inv`, `theo_1dof_lieExp_inv`), 1-DOF Birkhoff normalization (`exists_birkhoffNormalForm_1dof`), Corollary 3.1 (`cor_lin`, `cor_lin_lieExp`), Theorem 1 (`theo_NF_1dof_inv`) |
| `OneDofInversion.lean` | §2.1 | Low-order inversion formulas (`eq_N2`, `eq_N3`, `eq_N4`, `eq_N2_N3_N4_lam_one`), repaired eq. (2.4) (`eq_Nm_general`, `eq_Nm_lam_one`), and exponent witness (`eq_Nm_literal_exponent_discrepancy`) |
| `OneDofTimeAverage.lean` | §2.1 | Lemma 2.1 (eq. (2.2)): finite-period 1-DOF integral (`lem_aver0_opA`, `lem_aver0_coeff`, `lem_aver0`) and period witness (`lem_aver0_literal_period_discrepancy`) |
| `FullBinaryTrees.lean` | §§2.5, 7, 8 | Unmarked full binary trees `FBT`, Catalan enumeration (`card_treesOfLeaves_succ`), `mulFBT`, unmarked right factorizations (`lem_right_unique_unmarked`, `lem_right_length_unmarked`, `lem_right_all_factorizations_unmarked`), `opQ`, Lemma 7.3 (`lem_backslash_iff_unique_tree`, `lem_backslash_iff_unique_tree_ge_two`, `lem_backslash_s_eq_one_discrepancy`) |
| `MarkedBinaryTrees.lean` | §§2.5, 7.1, 8 | Marked full binary trees `MFBT` ($\mathcal{T}_s^\circ$), `mulMFBT`, `cmulMFBT`, enumeration $2^s C_s$ (`card_markedTreesOfLeaves_succ`), Definition 7.1 & Lemma 7.1 (`lem_right_unique`, `lem_right_length`, `lem_right_all_factorizations`), the unnumbered Example in Section 7.1, Definition 2.2 (`leafPairOfVertex_spec`, `leafPairOfVertex_bijective`), `opQMarked`, eqs. (8.1)–(8.2) (`opQMarked_mul`, `opQMarked_cmul`), eq. (2.9) (`opQMarked_example_mfbt`) |
| `MarkedBackslashCodes.lean` | §§2.5, 7.2 | Marked backslash codes (`backslashCodeM`), eq. (2.11) example (`backslashCodeM_exampleCodeTree`), Lemma 7.2 (`lem_exp_code`), Corollary 7.1 (`cor_backslashCodeM_injective`) |
| `TreeWeights.lean` | §§2.5, 8 | Bernoulli weights `coeffJ` ($J_{m+1} = B_m/m!$), `muFBT`, unmarked restrictions (`muFBT_eq_prod_coeffJ`, `muFBT_recursion_unmarked`, `muFBT_unique_of_recursion_unmarked`), Proposition 8.2 (`prop_sum_muFBT_eq_inv`) |
| `MarkedTreeWeights.lean` | §§2.5, 8 | Bernoulli weights `coeffL` ($L_k = -B_k/k!$), `blockWeight`, `muMFBT`, Lemma 8.1 eqs. (8.4)–(8.5) (`muMFBT_recursion`, `muMFBT_cmul_recursion`), Proposition 8.1 (`prop_mu_eq_prod_coeff`, `prop_mu_eq_prod_coeff_list`, `prop_mu_unique_of_recursion`), small marked trees $t_1, \dots, t_{10}$ |
| `Normalization.lean` | §§4, 5 | Lie exponential `lieExp` (eqs. (4.1)–(4.2)), genuine Birkhoff normalization (`PhiTrue`, `FNorm`, `NNorm`, `birkhoff_normalization_eq`, eq. (4.3)), eq. (4.4) (`PhiTrue_eq_eq4_4`), `homEval` (eq. (5.1)), `opLambdaTrue` (eq. (5.3), `opLambdaTrue_one`, `opLambdaTrue_succ_succ_add`), Lemma 5.1 (`lem_Lambda_true`, `lem_Lambda`) |
| `TreeExpansion.lean` | §§2.4, 2.5, 8 | Theorem 3 & Lemma 8.1 eq. (8.3) (`opLambdaTrue_eq_sum_mu_opQ`), explicit $\Lambda_2^{\mathrm{true}}$ and 8-term $\Lambda_3^{\mathrm{true}}$ (`opLambdaTrue_two`, `opLambdaTrue_three`), unconditional eq. (2.7) (`eq_Nm_sumsum_opLambda`, `eq_Nm_sumsum`, `eq_Nm_sumsum_homEval`, `homPart_NNormSeries_eq_sumsum`) |
| `HomogeneousStructure.lean` | §§2.2, 6 | Definition 2.1 (`degH`, `weightH`, `SatisfiesWeightCond`), polynomial lifting on `MvPolynomial`, Lemma 6.1 (`lem_homo_gen`, `lem_homo_true`), Theorem 2 (`theo_N`), finiteness remark (`finite_structured_monomials`) |

## Formalization Notes

This section records minor typographical and boundary discrepancies identified in D. Treschev, *Combinatorics of Hamiltonian Normal Forms* (`arXiv:2605.02839v2`, compiled source `hamcomb05.tex`), together with formal counterexample witnesses and sharp repairs verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Lemma 2.1 (Equation (2.2)): Factor of $i$ and $\lambda \ne 0$
- **Location**: `hamcomb05.tex:240–247` (Section 2.1, Lemma 2.1 and eq. (2.2)) in `arXiv:2605.02839v2`.
- **Discrepancy**: Lemma 2.1 assumes $\lambda \in i\mathbb{R}$ and writes $\langle G \rangle = \frac{\lambda}{2\pi} \int_0^{2\pi/\lambda} G \circ \phi^t\,dt$. First, $\lambda \ne 0$ is needed so $2\pi/\lambda$ is well-defined; second, for $\lambda = i \mathrm{Im}(\lambda) \in i\mathbb{R} \setminus \{0\}$, the real period of $\phi^t(x,y) = (e^{\lambda t} x, e^{-\lambda t} y)$ is $2\pi / \mathrm{Im}(\lambda) = 2\pi i / \lambda$, so the real-time average requires prefactor $\frac{\lambda}{2\pi i}$ over $[0, 2\pi/\mathrm{Im}(\lambda)]$.
- **Witness**: Along the straight-line complex segment $s \mapsto (2\pi/\lambda)s$ ($s \in [0, 1]$) at $\lambda = i$ and $G = x^3 \in \mathcal{F}$, the literal integral evaluates to $\frac{e^{6\pi} - 1}{6\pi} \ne 0 = \mathrm{coeff}_{(3,0)}(\mathcal{A} G)$ (`Papers.arxiv_2605_02839.lem_aver0_literal_period_discrepancy`).
- **Sharp Repair**: Formalized for $\lambda \in i\mathbb{R} \setminus \{0\}$ over $[0, 2\pi/\mathrm{Im}(\lambda)]$ with prefactor $\frac{\lambda}{2\pi i}$ in `Papers.arxiv_2605_02839.lem_aver0_opA`, `lem_aver0_coeff`, and `lem_aver0` (`OneDofTimeAverage.lean`).

### 2. Equation (2.4): Denominator Exponent $\lambda^{|\alpha| - m}$ vs. $\lambda^{|\alpha| - 1}$
- **Location**: `hamcomb05.tex:285–290` (Section 2.1, eq. (2.4)) in `arXiv:2605.02839v2`.
- **Discrepancy**: Equation (2.4) prints $\lambda^{|\alpha| - m}$ in the denominator, whereas the low-order displays immediately above it (`hamcomb05.tex:279–282`: $N_2 = S_2$, $N_3 = S_3 + 2 S_2^2/\lambda$, $N_4 = S_4 + 5 S_2 S_3/\lambda + 5 S_2^3/\lambda^2$) and Lagrange–Bürmann inversion have $\lambda^{|\alpha| - 1}$.
- **Witness**: At $m = 2$, $\lambda = 2$, and $H_0 = x^2 y^2$ ($N_* = z^2$), $N_2 = 1$, whereas eq. (2.4) with $\lambda^{|\alpha| - 2} = 2^{-1}$ yields $2 \ne 1$ (`Papers.arxiv_2605_02839.eq_Nm_literal_exponent_discrepancy`).
- **Sharp Repair**: Proved with denominator $\lambda^{|\alpha| - 1}$ for all $\lambda \ne 0$ and $m \ge 2$ in `Papers.arxiv_2605_02839.eq_Nm_general` (and specialized at $\lambda = 1$ in `eq_Nm_lam_one`, `OneDofInversion.lean`).

### 3. Lemma 7.3: Boundary Condition $e_s \ge 2$ at $s = 1$
- **Location**: `hamcomb05.tex:1117–1126` (Section 7.2, Lemma 7.3) in `arXiv:2605.02839v2`.
- **Discrepancy**: Condition (1) requires $e_s \ge 2$, which holds automatically for all $s \ge 2$ (`two_le_getLast_of_isValidBackslashCode`) but conflicts with condition (2) ($e_1 = 2(1) - 1 = 1$) at $s = 1$ for the single-leaf tree $\tau \in \mathcal{T}_1$.
- **Witness & Sharp Repair**: `Papers.arxiv_2605_02839.lem_backslash_s_eq_one_discrepancy` exhibits the $s = 1$ conflict; `lem_backslash_iff_unique_tree` establishes the uniform equivalence for all $s \ge 1$, and `lem_backslash_iff_unique_tree_ge_two` recovers the paper's exact statement for $s \ge 2$ (`FullBinaryTrees.lean`).

### 4. Minor Notational Items in `hamcomb05.tex`
- **Lemma 6.1 (`hamcomb05.tex:944–955`)**: Lines 944, 947, and 949 print $\Lambda_s^m$ and $\Lambda_{s\alpha\beta}^m$ alongside the intended $\Lambda_s^{m-2+2s}$ and $\Lambda_{s\alpha\beta}^{m-2+2s}$ on lines 946 and 951–952; `lem_homo_true` (`HomogeneousStructure.lean`) formalizes the true homogeneous evaluation at degree $m - 2 + 2s$.
- **Proof of Lemma 5.1 (`hamcomb05.tex:919`)**: Prints $j_2 - 2 + 2s_1$ instead of $j_2 - 2 + 2s_2$ in the last index; `lem_Lambda` / `lem_Lambda_true` (`Normalization.lean`) prove the identity with $j_2 - 2 + 2s_2$.
- **Backslash block sum (`hamcomb05.tex:1113`)**: Informal display writes $e_r = c_{r1} + \cdots + c_{ri_r}$ omitting the final index $c_{r, i_r + 1}$; `backslashCodeM_map_sum` (`MarkedBackslashCodes.lean`) verifies the full tuple sum.
- **Generating series $\mathbf{L}(x)$ (`hamcomb05.tex:1358–1371`)**: Line 1360 starts $\mathbf{L}(x)$ at $L_2 x^2$ while $L_1 = 1/2$ (`coeffL_one`), and `coeffL_succ` proves $L_k = -B_k / k!$ for all $k \ge 1$.
- **Proof of Proposition 8.2 (`hamcomb05.tex:1445–1446`)**: Writes $\mathcal{T}_s(j)$ for $j = 2, \dots, s$ and sums over $j - 1$ subtrees (the $s \ge 2$ inductive step; the $s = 1$ base case $N_1 = 1$ is handled directly in `prop_sum_muFBT_eq_inv`).
