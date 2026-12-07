# Beyond Bilinear Complexity: What Works and What Breaks with Many Modes?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of *Beyond Bilinear Complexity: What Works and What Breaks with Many Modes?* by Cornelius Brand, Radu Curticapean, Petteri Kaski, Baitian Li, Ian Orzel, Tim Seppelt, and Jiaheng Wang (`arXiv:2602.11975v1`), covering Sections 1–6 and Appendices A–C unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Beyond Bilinear Complexity: What Works and What Breaks with Many Modes?*
- **Author(s)**: Cornelius Brand, Radu Curticapean, Petteri Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang
- **Copyright**: Copyright © 2026 Cornelius Brand, Radu Curticapean, Petteri Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11975v1 (`arXiv:2602.11975v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2602_11975.NonUniformHypercliqueConjecture`: passed explicitly as a `Prop` hypothesis to `Papers.arxiv_2602_11975.thm_hyperclique_submult` (Theorem 1.2 / Theorem 4.1).

## Module Overview

Entrypoint: `Papers/arxiv_2602_11975.lean` (exports all 32 submodules under `namespace Papers.arxiv_2602_11975`).

| Module | Contents |
|---|---|
| `TensorDefs.lean` | Multilinear tensors `Tensor`, `UniformTensor`, set-multilinear polynomials `Tensor.toMvPolynomial`, Kronecker products/powers, equivalence `IsEquiv`, projection `IsProjection`, restriction `IsRestriction`, conciseness `Tensor.IsConcise`, tensor rank, border rank, and asymptotic rank `R̃`. |
| `Defs.lean` | Conciseness preservation under Kronecker powers, uniform rank exponent `ω`, weighted-wire arithmetic circuits `ArithCircuit`, circuit complexity `C`, asymptotic circuit complexity `C̃`, circuit exponent `η`, rectangular matrix multiplication tensors `mmTensor` and exponents `ω(t)`, and `Cslib.Tensor` bridges. |
| `CircuitBasics.lean` | Weighted-wire arithmetic circuits and DAGs, substitution and composition, essential-variable lower bounds, conciseness circuit lower bounds, and Fact B.2 (`fact_prod_res_of_two_le` and `fact_prod_res_counterexample_d1`). |
| `YatesAndMixed.lean` | Bridge to `Cslib.Circuits.Arithmetic.ComputedWithin`, generalized Yates linear DAGs, `limsup` machinery, `card_le_asympCircuit_of_isConcise`, and `asympCircuit_eq_rpow_circuitExponent`. |
| `YatesTheorem.lean` | Two-stage Kronecker-power Yates DAGs and Theorem 2.1 (`thm_yates`: `η(T) ≤ ω(T)` and `C̃(T) ≤ R̃(T)` for concise tensors). |
| `AppendixBFacts.lean` | Fact B.1 (`fact_res_submult_circuit_of_isConcise`, `fact_res_submult_circuit_counterexample`) and Fact B.3 (`fact_submult_monotone`, `fact_submult_monotone_counterexample`). |
| `MixedBounds.lean` | Lemma 6.1 (`lem_rank_and_circuit`) and Theorem 1.5 (`thm_circuit_and_rank_asymp`, `thm_circuit_and_rank`: `C̃(U ⊗ T) ≤ R̃(T) · C̃(U)`). |
| `GraphTensors.lean` | Finite loopless multigraphs `FinMultigraph`, graph tensors `T_{G, n}`, conciseness `graphTensor_isConcise`, Example 3.3 (`ex_matching_rank`, `ex_matching_circuit_bound`, `ex_matching_counterexample`), Lemma 3.4 (`lem_decomp`), and Remark 3.6 (`rem_length_rule`, `rem_sum_rule`). |
| `GraphOperations.lean` | Appendix A: isomorphism (`lem_graph_tensor_iso`), length monotonicity (`lem_graph_tensor_length`), subgraph and topological subgraph projections (`lem_graph_tensor_subgraph`, `lem_graph_tensor_topological_subgraph`), and Lemma 3.8 (`lem_contraction`, `lem_contraction_counterexample`). |
| `GraphExponents.lean` | Graph exponents `ω(G)`, edge exponents `τ(G)` and `τ(d)`, Lemma 3.9 (`lem_power_mult`), monotonicity `τ(d) ≤ τ(e)`, `ω(K_3) = ω`, Lemma 3.12 (`lem_strassen_generalized`), Theorem 3.10 (`thm_strassen`), and Remark 3.13 (`cliqueEdgeExponent_ge_half`). |
| `StrassenRankCircuit.lean` | Strassen's rank-to-circuit bound `R(T) ≤ 6 · C(T)` for 3-mode tensors, matching-tensor circuit bounds, Lemma 4.2 (`lem_submult_general`), `2 ≤ ω`, and Theorem 1.1 (`thm_submult_4mode_omega_two`). |
| `SubmultHyperclique.lean` | Hyperclique incidence tensors and Theorem 1.2 / 4.1 (`thm_hyperclique_submult`) conditional on explicit `NonUniformHypercliqueConjecture`. |
| `SubmultGrid.lean` | Grid-tensor submultiplicativity corollary (`cor_submult_grid`), permanent tensor `permTensor` linked to `CslibFrontier` permanent families, Lemma 4.5 (`lem_per_from_grid`), and grid-based refutation (`thm_not_forall_submult_via_grid`). |
| `SubmultVPVNP.lean` | Row/column one-hot factorization of the permanent tensor and Theorem 1.3 (`thm_submultiplicativity_perm_mem_VP`, `thm_not_submult_two_tensors`, `thm_submultiplicativity_vp_vnp`). |
| `SubmultGridBlock.lean` | Grid-block dynamic programming arithmetic DAG construction for contracting grid tensors into permanent circuits. |
| `SubmultPerExp.lean` | Lemma 4.6 (`lem_contract_grid`) and Theorem 1.4 (`thm_intro_submult_per`, `thm_intro_submult_per_computedWithin`). |
| `LineTreewidth.lean` | Line graphs, integer treewidth `treewidthInt` / `lineTreewidthInt` on `CslibFrontier` rooted tree decompositions, Fact 5.1 (`fact_ltw`), and Theorem 5.2 (`thm_line_clique_tw`, Harvey–Wood 2015 exact formula). |
| `LineTreewidthCircuit.lean` | Lemma 5.3 (`lem_circuit_from_ltw`, `lem_circuit_from_ltw_counterexample`), Equation (14) (`eq_ltw_ac`), Theorem 5.4 (`thm_clique_treewidth`, `thm_clique_treewidth_closed`, `thm_clique_treewidth_d1_counterexample`), and Theorem 1.6 (`thm_intro_cc_ltw`). |
| `BorderRank.lean` | Border rank `HasBorderRankLe`, direct sums, Kronecker power inequalities, and Schönhage's asymptotic sum inequality for graph tensors (`asymp_sum_ineq_graphTensor`, `asymp_sum_ineq_K4_multigraphs`). |
| `LaserEntropy.lean` | Shannon entropy, Gibbs's inequality, method-of-types cardinality bounds, generalized `k`-Behrend Salem–Spencer sets, and `ZMod` kernel bounds. |
| `LaserMethod.lean` | General `d`-mode Laser Method for tight block-diagonal zeroing-out (`exists_zeroOut_tight`, `laser_method_tight`). |
| `LogBounds.lean` | Rational lower and upper bounds on `Real.log` (`log_2`, `log_3`, `log_5`, `log_7`) and binary/ternary entropy inequalities. |
| `FourCliqueEntropy.lean` | Appendix C entropy maximization for the 4-mode Coppersmith–Winograd outer support: `lem_FR1_equals_marginal`, `lem_FR2_ge_marginal`, and `R3_not_maximal_rank_one`. |
| `FourCliqueEntropyR3.lean` | Complete marginal optimality on $R_{(3)}$ (`lem_FR3_full_ge_marginal`, `lem_FR3_ge_marginal`) and Corollary C.1 (`cor_mu_equals_marginal`). |
| `FourCliqueRank.lean` | 4-mode big Coppersmith–Winograd tensor border rank (`lem_brank_bigCW`), block decomposition, Proposition (`prop_tauK4_bound_gamma`), `thm_tauK4_improved` ($\tau(4) \le 0.77233$), and Theorem 1.8 / 5.5 (`thm_asymptotic_submultiplicativity`). |
| `RectMatMulLaser.lean` | Rectangular triangles `rectTriangle`, `graphExponent_rectTriangle`, rectangular Schönhage asymptotic sum inequality (`asymp_sum_ineq_mmTensor`), and fixed-pattern product integer-Gibbs 3-mode Laser Method. |
| `RectMatMulCWBlocks.lean` | Structural decomposition of the 3-mode Coppersmith–Winograd tensor `bigCW3` and its fourth-power tensor `cw4Tensor` into level-1, level-2, and stage-3 matrix multiplication subblocks. |
| `RectMatMulCW4Data.lean` | Exact combinatorial support sets, symmetry lemmas, and Stage-3 entropy evaluations for the fourth-power Coppersmith–Winograd Laser Method. |
| `RectMatMulCW4.lean` | Master three-stage integer-Gibbs fourth-power Coppersmith–Winograd bound `rectMatMulExp_le_of_cw4_intGibbs`. |
| `RectMatMulBounds.lean` | Kernel-verified fixed-point interval arithmetic certificates proving `rectMatMulExp_half_le` ($\omega(1/2) \le 2.046681$), `matMulExp_le_2374` ($\omega \le 2.374$), `matMulExp_le_23755` ($\omega \le 2.3755$), and `rectMatMulExp_two_le` ($\omega(2) \le 3.256689$). |
| `FractionalGraphs.lean` | Section 6.2 fractional graphs `FracGraph`, denominator independence (`rem_omega_frac_def`), scaling (`lem_frac_power_mult`), subadditivity (`eq_frac_subadd`), conic decomposition theorem (`lem_cone`), and `t`-triangle exponent identity (`fracGraphExponent_tTriangle`). |
| `SmallOrderBounds.lean` | Section 6.3 star-sum restriction (`eq_cat_res`), Lemma 6.4 (`lem_compute_helper`), Theorem 6.2 (`thm_4_mode_exponent`), Theorem 6.3 (`thm_5_mode_exponent`), Theorem 1.7 (`thm_intro_45ub`), and joint non-vacuity witness (`witness_mixed_and_small_order`). |

## Main Theorem Mapping

| Paper Reference | Lean Declaration (`Papers.arxiv_2602_11975.*`) |
|---|---|
| Theorem 1.1 (`thm:submult-4mode`) | `thm_submult_4mode_omega_two` |
| Theorem 1.2 / 4.1 (`thm:hyperclique-submult`) | `thm_hyperclique_submult` |
| Theorem 1.3 (`thm:submultiplicativity-vp-vnp`) | `thm_submultiplicativity_vp_vnp`, `thm_submultiplicativity_perm_mem_VP`, `thm_not_submult_two_tensors` |
| Theorem 1.4 (`thm:intro-submult-per`) | `thm_intro_submult_per`, `thm_intro_submult_per_computedWithin` |
| Theorem 1.5 (`thm:circuit-and-rank`) | `thm_circuit_and_rank`, `thm_circuit_and_rank_asymp` |
| Theorem 1.6 (`thm:intro-cc-ltw`) | `thm_intro_cc_ltw` |
| Theorem 1.7 (`thm:intro-45ub`) | `thm_intro_45ub` |
| Theorem 1.8 / 5.5 (`thm:asymptotic-submultiplicativity`) | `thm_asymptotic_submultiplicativity`, `thm_asymptotic_submultiplicativity_asympRank`, `thm_tauK4_improved` |
| Theorem 2.1 (`thm:yates`) | `thm_yates`, `asympCircuit_le_asympRank_of_isConcise` |
| Theorem 3.10 (`thm:strassen`) | `thm_strassen` |
| Lemma 3.12 (`lem:strassen-generalized`) | `lem_strassen_generalized` |
| Theorem 5.2 (`thm:line-clique-tw`) | `thm_line_clique_tw` |
| Lemma 5.3 (`lem:circuit-from-ltw`) | `lem_circuit_from_ltw` |
| Theorem 5.4 (`thm:clique-treewidth`) | `thm_clique_treewidth`, `thm_clique_treewidth_closed` |
| Lemma 6.1 (`lem:rank_and_circuit`) | `lem_rank_and_circuit` |
| Lemma 6.2 (`lem:frac-power-mult`) | `lem_frac_power_mult` |
| Lemma 6.3 (`lem:cone`) | `lem_cone` |
| Lemma 6.4 (`lem:compute_helper`) | `lem_compute_helper` |
| Theorem 6.2 (`thm:4-mode-exponent`) | `thm_4_mode_exponent`, `thm_4_mode_exponent_asymp` |
| Theorem 6.3 (`thm:5-mode-exponent`) | `thm_5_mode_exponent`, `thm_5_mode_exponent_asymp` |
| Corollary C.1 (`cor:mu-equals-marginal`) | `cor_mu_equals_marginal` |

## Formalization Notes

During formalization of `arXiv:2602.11975v1` under exact wire-counting circuit complexity and exact boundary parameters, eight localized statement refinements were identified and verified with both compiling counterexamples to the literal wording and sharp repaired bounds preserving all downstream theorems:

1. **Example 3.3 (`ex:matching`, `main.tex:588`, `arXiv:2602.11975v1`)**: The literal wire-count bound $C(T_{H_k, n}) \le 2kn$ does not account for the $k$ output-multiplication and $n$ summation wires; at $k = 1, n = 2$, $T_{H_1, 2} = x_0 y_0 + x_1 y_1$ has 4 essential variables and total degree 2, giving $C(T_{H_1, 2}) \ge 5 > 4 = 2 \cdot 1 \cdot 2$ (witnessed by `Papers.arxiv_2602_11975.ex_matching_counterexample`). The sharp bound $C(T_{H_k, n}) \le 3kn + k$ holds for all $k, n \in \mathbb{N}$ (`Papers.arxiv_2602_11975.ex_matching_circuit_bound`).
2. **Lemma 3.8 (`lem:contraction`, `main.tex:661`, `arXiv:2602.11975v1`)**: The literal additive term $|U| \cdot n^{a(U)}$ omits the summation wires over internal edge assignments; contracting $U = \{0, 1\}$ in $K_2$ at $n = 2$ gives $C(T_{K_2 / U, 2}) + 2 \cdot 2^1 = 4 < 5 \le C(T_{K_2, 2})$ (`Papers.arxiv_2602_11975.lem_contraction_counterexample`). The sharp bound $C(T_{G, n}) \le C(T_{G / U, n}) + (|U| + 1) \cdot n^{a(U)}$ holds unconditionally (`Papers.arxiv_2602_11975.lem_contraction`).
3. **Fact B.1 (`fact:res-submult-circuit`, `main.tex:2055-2061`, `arXiv:2602.11975v1`)**: Without conciseness of $U$ (and mode-dimension control), a restriction $V \le U$ can increase asymptotic circuit complexity: over $\mathbb{Q}$, $U = x_0 y_0$ and $V = (x_0 + x_1)(y_0 + y_1)$ in $(\mathbb{Q}^2)^{\otimes 2}$ satisfy $V \le U$ yet $\tilde{C}(U) \le 1 < 2 \le \tilde{C}(V)$ (`Papers.arxiv_2602_11975.fact_res_submult_circuit_counterexample`). The sharp general inequality $\tilde{C}(V) \le \max(\tilde{C}(U), \max_i \max(|X_i|, |Y_i|))$ (`asympCircuit_le_of_isRestriction_max`) yields $\tilde{C}(V) \le \tilde{C}(U)$ whenever $d \ge 2$, $U$ is concise, and $|X_i| \le |Y_i|$ (`Papers.arxiv_2602_11975.fact_res_submult_circuit_of_isConcise`).
4. **Fact B.2 (`fact:prod-res`, `main.tex:2069-2072`, `arXiv:2602.11975v1`)**: At $d = 1$ with wire-weighted circuits, scalar cancellation in a single variable allows $U = 2 x_0$ and $V = \frac{1}{2} y_0$ over $\mathbb{Q}$ to satisfy $V \neq 0$ and $C(U \otimes V) = 0 < 1 \le C(U)$ (`Papers.arxiv_2602_11975.fact_prod_res_counterexample_d1`). For all $d \ge 2$ over a field, $V \neq 0$ implies $C(U) \le C(U \otimes V)$ (`Papers.arxiv_2602_11975.fact_prod_res_of_two_le`).
5. **Fact B.3 (`fact:submult-montone`, `main.tex:2092-2111`, `arXiv:2602.11975v1`)**: In the proof of mode-monotonicity of submultiplicativity, padding by a 1-dimensional mode does not preserve literal equality $C(S) = C(\mathrm{pad}(S))$: for $S = x_0 + x_1 \in (\mathbb{Q}^2)^{\otimes 1}$, $C(S) = 2 < 3 \le C(\mathrm{pad}(S))$ (`Papers.arxiv_2602_11975.fact_submult_monotone_counterexample`). The two-sided wire bound $C(S) \le C(\mathrm{pad}(S)) \le C(S) + 2$ (`circuitComplexity_le_padMode`, `circuitComplexity_padMode_le`) still implies the exact asymptotic monotonicity statement for all $d \le e$ (`Papers.arxiv_2602_11975.fact_submult_monotone`).
6. **Lemma 5.3 (`lem:circuit-from-ltw`, `main.tex:1413`, `arXiv:2602.11975v1`)**: The leading constant $|V(H)|$ in $C(T_{H, n}) \le |V(H)| \cdot n^{\mathrm{ltw}(H) + 1}$ is slightly below the exact wire count at $H = K_2, n = 2$, where $|V(K_2)| \cdot 2^{\mathrm{ltw}(K_2) + 1} = 4 < 5 \le C(T_{K_2, 2})$ (`Papers.arxiv_2602_11975.lem_circuit_from_ltw_counterexample`). The sharp bound $C(T_{H, n}) \le (3 |V(H)| + 1) \cdot n^{\mathrm{ltw}(H) + 1}$ (`Papers.arxiv_2602_11975.lem_circuit_from_ltw`) yields the exact asymptotic bound $\tilde{C}(T_{H, n}) \le n^{\mathrm{ltw}(H) + 1}$ (`eq_ltw_ac`) verbatim.
7. **Theorem 5.4 (`thm:clique-treewidth`, `main.tex:1449-1455`, `arXiv:2602.11975v1`)**: The closed-form formula $\frac{d}{2} + 1 - \frac{7 + (-1)^d}{4d}$ requires $d \ge 2$ (at $d = 1$ it evaluates to $0$, whereas $T = (1, 1) \in (\mathbb{Q}^2)^{\otimes 1}$ has $\eta(T) \ge 1 > 0$, witnessed by `Papers.arxiv_2602_11975.thm_clique_treewidth_d1_counterexample`). Both the closed-form bound for all $d \ge 2$ (`Papers.arxiv_2602_11975.thm_clique_treewidth_closed`) and Theorem 1.6 ($\eta(T) < d/2 + 1$ for all $d \in \mathbb{N}$, `Papers.arxiv_2602_11975.thm_intro_cc_ltw`) hold unconditionally.
8. **Appendix C maximality remark for $R_{(3)}$ (`main.tex:2418`, `arXiv:2602.11975v1`)**: The paper's relation $R_{(3)}$ on the 4-mode outer support `cwOuterSupport 4` ($i + j + k + \ell = 2$) is strictly contained in the maximal rank-1 equivalence relation $R_{(3)}^{\mathrm{full}}$ because $(0, 1, 1, 0)$ joins the equivalence class $\{(0, 2, 0, 0), (0, 0, 2, 0)\}$ via the parallel difference vector $(0, 2, 0, 0) - (0, 1, 1, 0) = (0, 1, -1, 0)$ (witnessed by `Papers.arxiv_2602_11975.R3_not_maximal_rank_one`). The repaired bound $H(P_1) \le 3 H(P^*) - 2 H(Q)$ is proved for the full maximal rank-1 equivalence relation $R_{(3)}^{\mathrm{full}}$ (including the size-3 class $\{(0, 2, 0, 0), (0, 1, 1, 0), (0, 0, 2, 0)\}$) on all $\gamma \in [0, 1/4]$ (`Papers.arxiv_2602_11975.lem_FR3_full_ge_marginal`, implying `Papers.arxiv_2602_11975.lem_FR3_ge_marginal`), so Corollary C.1 (`Papers.arxiv_2602_11975.cor_mu_equals_marginal`) and Theorem 1.8 (`Papers.arxiv_2602_11975.thm_asymptotic_submultiplicativity`) hold unconditionally.
