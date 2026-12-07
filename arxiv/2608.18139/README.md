# Differential Operators on $G(r,n)$-Invariant Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ferdinand Kafando, Jean Kaboré, and Ibrahim Nonkané,
*"Differential Operators on $G(r,n)$-Invariant Functions"* (`arXiv:2608.18139`).

## Formalization Notes

The notes below record mathematical discrepancies between the compiled LaTeX source `manuscript.tex` (`arXiv:2608.18139`) and the verified statements in Lean 4.

### 1. Trace derivative combinatorial factor in Section 8.2 (Fact 8.3)

- **Source location**: `manuscript.tex` (`arXiv:2608.18139`), lines 847–849 (`\begin{fact}[Theorem~34 of \cite{Ze}]\label{fact:M} ... \end{fact}`).
- **Note**: For a trace function $\eta(y) = \sum_{i=1}^n f(y_i)$ with $f$ holomorphic near $b_\alpha$ and $y_i^0 = b_\alpha$ for $i \in H_\alpha$, the source states
  $$\partial_{H_\alpha}^d \eta(y^0) = \frac{(-1)^{d-1} f^{(d)}(b_\alpha)}{(d-1)!}.$$
  Because $\partial_{H_\alpha}^d = d! \sum_{I \subseteq H_\alpha, |I| = d} D_I$ sums over all $\binom{|H_\alpha|}{d}$ subsets $I \subseteq H_\alpha$ of cardinality $d$ and multiplies by $d!$, each term $D_I \eta(y)$ approaches $(-1)^{d-1} f^{(d)}(b_\alpha) / (d-1)!$, and multiplying by $d!$ and summing over $\binom{|H_\alpha|}{d}$ subsets produces $d!\binom{|H_\alpha|}{d} = \frac{|H_\alpha|!}{(|H_\alpha| - d)!}$ times $(-1)^{d-1} f^{(d)}(b_\alpha) / (d-1)!$:
  $$\partial_{H_\alpha}^d \eta(y^0) = \frac{|H_\alpha|!}{(|H_\alpha| - d)!} \cdot \frac{(-1)^{d-1} f^{(d)}(b_\alpha)}{(d-1)!}.$$
  The unscaled formula in the source omits the factor $\frac{|H_\alpha|!}{(|H_\alpha| - d)!}$ whenever $|H_\alpha| \ge 2$ (unless $f^{(d)}(b_\alpha) = 0$).
- **Formal counterexample**: `Papers.arxiv_2608_18139.fact_M_trace_counterexample` in `Papers/arxiv-2608.18139/PartialCoincidenceFacts.lean` takes $n = 2$, $M = 1$, $H_0 = \{0, 1\}$, $y^0 = (0, 0)$, $f(t) = t$, and $d = 1$, obtaining $\partial_{H_0}^1(y_0 + y_1)(0, 0) = 2 \neq 1$.
- **Formalized statement**: `Papers.arxiv_2608_18139.fact_M_trace_deriv` proves the limit formula with the exact factor $\frac{|H_\alpha|!}{(|H_\alpha| - d)!}$.

### 2. Scaling factor in the block Jacobian formula in Section 8.2 (Fact 8.4)

- **Source location**: `manuscript.tex` (`arXiv:2608.18139`), lines 851–853 (`\begin{fact}[Corollary~35 of \cite{Ze}]\label{fact:N} ... \end{fact}`).
- **Note**: With scaled block coordinates $\widetilde{u}_{\alpha, r} = (-1)^{r-1}(r-1)! \, u_r^{(|H_\alpha|)}(y_{H_\alpha})$, the source writes the Jacobian entries as
  $$\frac{\partial \widetilde{\psi}_j}{\partial \widetilde{u}_{\alpha, r}}(\widetilde{u}(y^0)) = (-1)^{r-1}(r-1)! \, \partial_{H_\alpha}^r \varphi_j(y^0)$$
  and, for $\varphi_j(y) = \sum_{i=1}^n f_j(y_i)$, as $f_j^{(r)}(b_\alpha)$. By the chain rule applied to $\widetilde{u}_{\alpha, r} = c_r u_{\alpha, r}$ ($c_r = (-1)^{r-1}(r-1)!$), differentiating with respect to $\widetilde{u}_{\alpha, r}$ divides by $c_r$ rather than multiplying by $c_r$:
  $$\frac{\partial \widetilde{\psi}_j}{\partial \widetilde{u}_{\alpha, r}}(\widetilde{u}(y^0)) = \frac{1}{(-1)^{r-1}(r-1)!} \, \partial_{H_\alpha}^r \varphi_j(y^0).$$
  Combined with the corrected factor $\frac{|H_\alpha|!}{(|H_\alpha| - r)!}$ from Fact 8.3, the trace specialization equals
  $$\frac{\partial \widetilde{\psi}_j}{\partial \widetilde{u}_{\alpha, r}}(\widetilde{u}(y^0)) = \frac{|H_\alpha|!}{(|H_\alpha| - r)! \, ((r-1)!)^2} f_j^{(r)}(b_\alpha).$$
  Notice that the sign $(-1)^{r-1}$ cancels in the trace formula, while the missing factorials differ from $1$ whenever $|H_\alpha| \ge 2$ or $r \ge 3$.
- **Formal counterexamples**:
  - `Papers.arxiv_2608_18139.fact_N_jacobian_counterexample` ($n = 3$, $M = 1$, $y^0 = 0$, $r = 3$, $\varphi_1 = u_3$) gives $\widetilde{\psi}_1(w) = \frac{1}{2} w_3$ with $\partial_{w_3}\widetilde{\psi}_1(\widetilde{u}(0)) = \frac{1}{2} \neq 2 = (-1)^{3-1}(3-1)! \, \partial_{H_0}^3 u_3$.
  - `Papers.arxiv_2608_18139.fact_N_trace_counterexample` ($n = 2$, $M = 1$, $y^0 = 0$, $r = 1$, $f_1(t) = t$) gives $\varphi_1(y) = y_0 + y_1 = 2 \widetilde{u}_{0,1}(y)$ and $\partial_{\widetilde{u}_{0,1}} \widetilde{\psi}_1(\widetilde{u}(0)) = 2 \neq 1 = f_1'(0)$.
- **Amended theorems**: `Papers.arxiv_2608_18139.fact_N_jacobian_entry` and `Papers.arxiv_2608_18139.fact_N_trace_jacobian_entry` in `Papers/arxiv-2608.18139/PartialCoincidenceFacts.lean`.

## Source & Attribution

- **Title**: Differential Operators on $G(r,n)$-Invariant Functions
- **Author(s)**: Ferdinand Kafando, Jean Kaboré, Ibrahim Nonkané
- **Original copyright**: Copyright (c) 2026 Ferdinand Kafando, Jean Kaboré, Ibrahim Nonkané, licensed under CC BY 4.0
- **Source**: [arXiv:2608.18139v2](https://arxiv.org/abs/2608.18139) (`manuscript.tex`; note that the staged source snapshot has no `arxiv_metadata.json` / explicit `vN` version pin)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: Provided as-is without warranties of any kind under CC BY 4.0 Section 5.
- **Adaptation notice**: This directory is an AI-generated Lean 4 formalization translating and adapting the mathematical statements and proofs of `arXiv:2608.18139`. No endorsement by the original authors is implied.

## Scope

Every theorem, proposition, lemma, corollary, remark, and low-dimensional computation in the paper is formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2608_18139`, with zero custom axioms and zero `sorry`s.

- **Regular locus & Weyl algebra** (Sections 1–6): Completely formalized, including the complex-manifold quotient biholomorphism $\Omega'/G(r,n) \simeq_\omega Y'/S_n$ (`distinctPowQuotientBiholomorph`) and holomorphic descent (`lem:descent`), both the transfer-principle proof and the triangular polynomial proof of the main duality theorem (`thm:main`), the Ore-localized Weyl subalgebra $\mathcal{W}_n \cong W_n$ (`cor:weyl`), the double inclusion chain $W_n^{G(r,n)} \subsetneq \mathcal{W}_n \subseteq ((W_n)_{\mathrm{disc}_{G(r,n)}})^{G(r,n)}$ with sharp strictness boundary (Section 6.1), and explicit $n=2, 3$ formulas (Section 6.2).
- **Singular loci** (Sections 7–8): Completely formalized along the total diagonal $\mathcal{T}$ (`prop:structT`, `cor:diag`, `prop:thm16delta`, `thm:16brut`, `cor:mixed-U_k`), at the origin (`thm:origine`, `cor:leibniz-origine`), and on partial-coincidence strata where at most one coordinate vanishes (`lem:Phi-holo`, Fact 8.3, Fact 8.4, `cor:git-partiel`). As noted in the paper itself (Sections 8.2–8.3 and 9), mixed-block $D_I$ formulas and higher-multiplicity vanishing at the origin ($\ge 2$ zero coordinates) remain open.
- **Formalization notes**: Two numerical-factor discrepancies in Section 8.2 (Fact 8.3 and Fact 8.4) are documented in `## Formalization Notes`, accompanied by Lean counterexamples and sharp amended theorems in `PartialCoincidenceFacts.lean`.

## Section-to-Module Mapping

| Paper Section | Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sec. 1, 2, 3.2 | `TransferPrinciple.lean` | `regularDomain`, `deltaOp`, `transfer_lemma` (`lem:transfert`), `deltaOp_sq_direct_verification` (`ex:delta2`), `TransferOp.transfer_principle` (`prop:transfert`), `exists_transferOp_comp_swap_requires_subgroup_closure` (`rem:holomorphy`) |
| Sec. 3.1 (`fact:A`, `B`) | `SymmetricSnBasic.lean` | `esymmSubset`, `esymm_eq_sum_esymmSubset` (`fact:B`), `normEsymmPart`, `esymmPart_basis`, `symmetricSubalgebra_eq_adjoin_esymm` (`fact:A`) |
| Sec. 3.1 (`fact:C`–`H`) | `SymmetricSnOperators.lean` | `diffOpY`, `dividedDiffY`, `symmDiffOpY`, `fact_C_diffOpY_esymmSubset`–`fact_H_symmDiffOpY_normEsymmPart` |
| Sec. 3.1 (`fact:I`), 5.2 | `SymmetricSnDual.lean` | `dualSymmY`, `dualSymmY_triangular`, `sn_dual_cancel_sum` (`lem:cancel`), `fact_I_symmDiffOpY_dualSymmY`, `fact_I_dualSymmY_unique_complex` |
| Sec. 3.1 (`fact:J`–`L`) | `SymmetricSnDualVanishing.lean` | `fact_J_symmDiffOpY_comp_dualSymmY`, `fact_K_iteratedPartialDeriv_dualSymmY_totalDiag`, `fact_L_partialDeriv_pow_dualSymmY` |
| Sec. 2, 4.1 | `GroupInvariants.lean` | `grnGroup`, `grnGroupWreathEquiv`, `isReflectionGroup_grnGroup`, `grnEsymmAlgEquiv` (`prop:invariants`), `grnEsymmPart_basis_int` (`cor:base`), `distinctPowQuotientBiholomorph`, `holomorphic_quotient_descent_iff`, `holomorphic_descent_distinctPowDomain` (`lem:descent`) |
| Sec. 6.1 (`lem:disc`, `cor:weyl`) | `Discriminant.lean` | `grnScaleRefl`, `grnSwapRefl`, `discGrn`, `discGrn_eq_hyperplane_prod`, `eval_discGrn_ne_zero_iff` (`lem:disc`) |
| Sec. 4, 5.1 | `SymmetricOperatorsGrn.lean` | `grnDiffOp`, `grnDividedDiff`, `grnSymmDiffOp`, `lem_lem2_grnEsymm_split`–`cor_cor8_grnSymmDiffOp_grnNormEsymmPart`, `prop_leibniz_grnSymmDiffOp` |
| Sec. 3.2, 5.2 | `MainTheorem.lean` | `grnDualCoord` (`rem:transfertusage`), `thm_main_grnSymmDiffOp_via_transfer`, `lem_cancel_grn_dual_sum` (`lem:cancel`), `thm_main_grnSymmDiffOp_direct`, `grnDualCoord_eq_ordBellPoly` |
| Sec. 6.1 | `WeylDiscriminant.lean` | `cor_cor12_chainRule`, `cor_cor12_exists_local_presentation`, `algebraicIndependent_grnDualCoord`, `GrnDiscWeylLoc`, `weylSubalgebraGrn`, `cor_weyl_algEquiv` (`cor:weyl`) |
| Sec. 6.1 | `WeylAlgebraInvariants.lean` | `grnWeylAlgEquiv`, `grnInvariantWeylSubalgebra`, `grnInvariantLocWeylSubalgebra`, `remark_14_weyl_inclusions`, `remark_14_strict_inclusion_iff` |
| Sec. 6.2 | `LowDimExamples.lean` | `symmDiffOp_two_direct`, `chainRule_two_grnDualCoord`, `lem_divdiff`, `symmDiffOp_three_direct`, `grnSymmDiffOp_three_grnDualCoord` |
| Sec. 7.4, 8.1 | `FaaDiBruno.lean` | `kappa`, `faa_di_bruno_pow_slice` (`lem:faadibruno`), `faa_di_bruno_pow_mixed` (`prop:faadibruno-mixed`), `kappa_eq_factorial_mul_ordBellPoly` (`prop:kappa-closed`) |
| Sec. 7 | `TotalDiagonal.lean` | `totalDiagonal`, `grn_transitive_totalDiagLine` (`prop:structT`), `cor_diag_totalDiagonal_iff` (`cor:diag`), `prop_thm16delta_deltaSeq_grnDualCoord_totalDiagonal` (`prop:thm16delta`), `thm_16brut` (`thm:16brut`), `cor_mixed_U_k` |
| Sec. 8.2 (`thm:origine`) | `OriginResolution.lean` | `deltaOpOriginExt`, `resolution_deltaOp_origin` (`thm:origine`), `deltaOp_origin_leibniz` (`cor:leibniz-origine`) |
| Sec. 8.2 (`fact:M`, `N`) | `PartialCoincidenceFacts.lean` | `analyticOnNhd_of_continuousOn_of_differentiableOn_zeroLocus`, `blockDualMap`, `fact_M_block_coord_rep`, `fact_M_trace_deriv`, `fact_M_trace_counterexample`, `fact_N_jacobian_entry`, `fact_N_trace_jacobian_entry`, `fact_N_jacobian_counterexample`, `fact_N_trace_counterexample` |
| Sec. 8.2–8.3 | `PartialCoincidenceGIT.lean` | `lem_Phi_holo`, `extended_chainRule_isolated_zero`, `nonzero_block_reduction`, `gitBlockDeriv`, `gitTangentBasis`, `cor_git_partiel`, `cor_git_partiel_nonvacuity_example` |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```sh
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_18139'
```
