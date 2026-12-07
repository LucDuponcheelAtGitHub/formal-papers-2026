# Complement Submodular Information Measures for Balanced and Robust Data Selection (`arXiv:2605.24779v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical framework, objective instantiations, and greedy optimization guarantees from Rishabh Iyer, *Complement Submodular Information Measures for Balanced and Robust Data Selection* (`arXiv:2605.24779v1`).

## Formalization Notes

The following minor mathematical discrepancies and implicit hypotheses were identified in `arXiv:2605.24779v1` (*Complement Submodular Information Measures for Balanced and Robust Data Selection*, Rishabh Iyer) during Lean 4 formalization:

1. **Section 4.2 (`sections/instantiations.tex`, lines 118--138): Graph Cut Complement Information (GCCI) normalization factor**
   - **Paper statement**: Starting from $f_{\mathrm{GC}}(A) = \sum_{i \in V, j \in A} s_{ij} - \lambda \sum_{i, j \in A} s_{ij}$, the text writes $\mathrm{GCCI}(A) = f_{\mathrm{GC}}(A) + f_{\mathrm{GC}}(V \setminus A) - f_{\mathrm{GC}}(V) = \sum_{i \in A, j \in V \setminus A} s_{ij}$.
   - **Note**: Expanding $f_{\mathrm{GC}}(A) + f_{\mathrm{GC}}(V \setminus A) - f_{\mathrm{GC}}(V)$ cancels the linear term $\sum_{i \in V, j \in A} s_{ij}$ and leaves
     $$I_{f_{\mathrm{GC}}}(A; V \setminus A) = \lambda \left(\sum_{i \in A, j \in V \setminus A} s_{ij} + \sum_{i \in V \setminus A, j \in A} s_{ij}\right).$$
     When $s_{ij} = s_{ji}$ is symmetric, this equals $2\lambda \sum_{i \in A, j \in V \setminus A} s_{ij}$, matching $\sum_{i \in A, j \in V \setminus A} s_{ij}$ specifically when $s$ is symmetric and $\lambda = 1/2$.
   - **Formalization**: `Papers.arxiv_2605_24779.gcci_eq_lam_mul` proves the exact general identity; `gcci_eq_two_mul_lam_of_symm` proves the symmetric $2\lambda$ form; `gcci_eq_cut_of_symm_half` proves the $\lambda = 1/2$ specialization; and `exists_gcci_scale_witness` provides a concrete `Fin 2` witness with symmetric weights, $\lambda = 1/4$, and `IsPolymatroidFn (Optimization.graphCut s (1 / 4))` where the $2\lambda$ factor is nontrivial.

2. **Section 5.2 & Appendix A.4 (`sections/optimization.tex`, lines 66--90; `sections/appendix1.tex`, lines 129--152): Monotonicity horizon in Theorem 2**
   - **Paper statement**: Theorem 2 and the combined curvature bound state the $(1 - 1/e)$ greedy guarantee with $-k\epsilon/e$ (respectively $-\frac{k}{e}\kappa_k(f)\max_e f(e)$) using $\epsilon$-approximate monotonicity at cardinality horizon $k$. In Appendix A.4, the shifted function $h(A) = g(A) + \epsilon |A|$ is shown to be monotone for sets of size at most $k$, and the classical monotone submodular greedy guarantee $h(A_g) \ge (1 - 1/e) h(A^\star)$ is invoked directly.
   - **Note**: Applying the Nemhauser--Wolsey marginal contraction inequality $h(T) - h(S) \le \sum_{x \in T \setminus S} \Delta_h(x \mid S)$ for $|S| < k$ and $|T| \le k$ requires monotonicity of $h$ on sets of cardinality up to $|S \cup T| \le 2k$ (i.e., `IsApproxMonotone g (2 * k) ε`), rather than cardinality $k$ alone. In fact, the literal horizon-$k$ statement of Theorem 2 fails even when $g(A) = I_f(A; V \setminus A)$ comes from a normalized monotone submodular function $f$ (`IsPolymatroidFn f`), as proved by `Papers.arxiv_2605_24779.exists_csi_approxMonotone_card_horizon_counterexample` on `Fin 8` with $k = 2$ and $\epsilon = 0$ ($\mathrm{CSI}(A_g) = 12 < (1 - 1/e) \cdot 20 = (1 - 1/e)\mathrm{CSI}(A^\star)$).
   - **Formalization**: `Papers.arxiv_2605_24779.thm2_greedy_approx_shift_adjusted`, `thm2_greedy_approx_of_card_eq`, and `thm2_greedy_approx_general` prove Theorem 2 under `IsApproxMonotone g (2 * k) ε` (for all `k : ℕ`). Following the paper's Theorem 1 + Theorem 2 derivation, `thm_combined_curvature_greedy_bound` and `thm_combined_curvature_greedy_bound_general` use $\kappa_{2k}(f)$, while `thm_combined_curvature_greedy_bound_of_restrictedCurvature_eq_zero` proves the exact horizon-$k$ $(1 - 1/e)$ guarantee directly whenever $\kappa_k(f) = 0$.

3. **Appendix A.4 (`sections/appendix1.tex`, lines 162--180): Cardinality equality $|A^\star| = k$ in the $-k\epsilon/e$ simplification**
   - **Paper statement**: Expanding $h(A_g) \ge (1 - 1/e) h(A^\star)$ gives $g(A_g) \ge (1 - 1/e) g(A^\star) + (1 - 1/e)\epsilon |A^\star| - \epsilon k$, and the proof states that using $|A^\star| \le k$ yields $g(A_g) \ge (1 - 1/e) g(A^\star) - k\epsilon/e$.
   - **Note**: Since $(1 - 1/e)\epsilon \ge 0$, the upper bound $|A^\star| \le k$ bounds $(1 - 1/e)\epsilon |A^\star|$ from above rather than below; obtaining $(1 - 1/e)\epsilon |A^\star| - \epsilon |A_g| \ge -k\epsilon/e$ uses $|A^\star| = k$ (together with $|A_g| \le k$). `Papers.arxiv_2605_24779.exists_submodular_card_le_neg_k_eps_div_e_counterexample` exhibits a normalized submodular function $g$ on `Fin 2` with $k = 1$, $\epsilon = 1$, and $A^\star = \emptyset$ ($g(A^\star) = 0$) where $g(A_g) = -1 < -k\epsilon/e$. For arbitrary $|A^\star| \le k$, one obtains $g(A_g) \ge (1 - 1/e) g(A^\star) - k\epsilon$.
   - **Formalization**: `Papers.arxiv_2605_24779.thm2_greedy_approx_shift_adjusted` establishes the exact shift-adjusted bound; `thm2_greedy_approx_of_card_eq` proves the $-k\epsilon/e$ bound under $|A^\star| = k$; and `thm2_greedy_approx_general` (and `thm_combined_curvature_greedy_bound_general`) proves the $-k\epsilon$ bound for all $|A^\star| \le k$.

## Source & Attribution

- **Title**: *Complement Submodular Information Measures for Balanced and Robust Data Selection*
- **Author(s)**: Rishabh Iyer
- **Copyright**: Copyright © 2026 Rishabh Iyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24779 (`arXiv:2605.24779v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, theorems, and proofs are verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical evaluations on synthetic and real-world datasets (Section 6, Appendix B, and Appendix C) are experimental and outside the formal theorem scope.

## Formalized Results

| Paper Item | Lean Declaration | Module |
|:--- |:--- |:--- |
| Section 2: $I_f(A; Q)$ and $H_f(A \mid P)$ | `Papers.arxiv_2605_24779.submodularMutualInfo`, `condSubmodularGain` | `Papers/arxiv_2605_24779/Framework.lean` |
| Section 3.1: CSI $g(A) = I_f(A; V \setminus A)$ | `Papers.arxiv_2605_24779.csi` | `Papers/arxiv_2605_24779/Framework.lean` |
| Section 3.2 Proposition 1 & Appendix A.1 | `Papers.arxiv_2605_24779.prop1_csi_symmetric`, `csi_compl` | `Papers/arxiv_2605_24779/Framework.lean` |
| Section 3.2 Proposition 2 | `Papers.arxiv_2605_24779.prop2_csi_submodular`, `csi_isSymmSubmodular` | `Papers/arxiv_2605_24779/Framework.lean` |
| Section 3.2 & 5.1 Marginal gain $g(e \mid A)$ | `Papers.arxiv_2605_24779.csi_marginalReturn` | `Papers/arxiv_2605_24779/Framework.lean` |
| Section 4.1 & Appendix A.5: FLCI | `Papers.arxiv_2605_24779.flci`, `flci_eq_sum_min`, `flci_isSymmSubmodular` | `Papers/arxiv_2605_24779/Instantiations.lean` |
| Section 4.2: GCCI | `Papers.arxiv_2605_24779.gcci`, `gcci_eq_lam_mul`, `gcci_eq_two_mul_lam_of_symm`, `gcci_eq_cut_of_symm_half`, `gcci_isSymmSubmodular`, `exists_gcci_scale_witness` | `Papers/arxiv_2605_24779/Instantiations.lean` |
| Section 4.3: LogDetCI | `Papers.arxiv_2605_24779.logDetCI`, `logDetCI_eq`, `logDetCI_isSymmSubmodular`, `logDetCI_nonneg` | `Papers/arxiv_2605_24779/Instantiations.lean` |
| Section 4.4: PSCCI & binary Set Cover CI | `Papers.arxiv_2605_24779.pscci`, `pscci_eq_sum_prod`, `pscci_isSymmSubmodular`, `setCoverCI_eq_card_both` | `Papers/arxiv_2605_24779/Instantiations.lean` |
| Section 4.5 & Appendix A.6: SCCI | `Papers.arxiv_2605_24779.scci`, `scci_eq_sum_min`, `scci_isSymmSubmodular` | `Papers/arxiv_2605_24779/Instantiations.lean` |
| Section 4.5: FBCI | `Papers.arxiv_2605_24779.fbci`, `fbci_eq`, `fbci_isSymmSubmodular` | `Papers/arxiv_2605_24779/Instantiations.lean` |
| Section 5.2 Definition 1: $\epsilon$-approx. monotonicity | `Papers.arxiv_2605_24779.IsApproxMonotone` | `Papers/arxiv_2605_24779/Optimization.lean` |
| Appendix A.2 Proposition: $\kappa_f$ bound | `Papers.arxiv_2605_24779.appendixA_prop_csi_approxMonotone_totalCurvature` | `Papers/arxiv_2605_24779/Optimization.lean` |
| Section 5.2 Theorem 1 & Appendix A.3 | `Papers.arxiv_2605_24779.thm1_csi_approxMonotone_restrictedCurvature`, `thm1_csi_approxMonotone_of_ge` | `Papers/arxiv_2605_24779/Optimization.lean` |
| Section 5.2 Theorem 2 & Appendix A.4 | `Papers.arxiv_2605_24779.thm2_greedy_approx_shift_adjusted`, `thm2_greedy_approx_of_card_eq`, `thm2_greedy_approx_general`, `exists_csi_approxMonotone_card_horizon_counterexample`, `exists_submodular_card_le_neg_k_eps_div_e_counterexample` | `Papers/arxiv_2605_24779/Optimization.lean` |
| Section 5.2 Combined curvature guarantee | `Papers.arxiv_2605_24779.thm_combined_curvature_greedy_bound`, `thm_combined_curvature_greedy_bound_general`, `thm_combined_curvature_greedy_bound_of_restrictedCurvature_eq_zero` | `Papers/arxiv_2605_24779/Optimization.lean` |
