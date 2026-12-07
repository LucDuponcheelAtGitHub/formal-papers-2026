# Path-conditioned training: a principled way to rescale ReLU neural networks (`arXiv:2602.19799v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arthur Lebeurrier, Titouan Vayer, and Rémi Gribonval,
*Path-conditioned training: a principled way to rescale ReLU neural networks*
(`arXiv:2602.19799v2`; ICML 2026, PMLR 306).

## Formalization Notes

Source: Arthur Lebeurrier, Titouan Vayer, and Rémi Gribonval, *Path-conditioned training: a
principled way to rescale ReLU neural networks* (`arXiv:2602.19799v2`,
`camera_ready_arxiv.tex`).

Five local mathematical discrepancies were identified in `arXiv:2602.19799v2`. Each discrepancy is
repairable without affecting the main downstream results of the paper; for every item below, both a
formal counterexample on a genuine carrier and the amended theorem are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2602_19799`.
(An earlier v1 indexing slip in Appendix J.2 for the bias path count $N_{\mathrm{bias},k}$ and
$\mathbb{E}[g_b]$ was already corrected to lower index $j = k + 2$ in `arXiv:2602.19799v2`;
`Papers.arxiv_2602_19799.lfcn_bias_path_count` and
`Papers.arxiv_2602_19799.lfcn_expected_gramDiag_bias` match the v2 formulas directly.)

---

### 1. Missing injectivity hypothesis in Lemma F.4

- **Location**: `camera_ready_arxiv.tex` (`arXiv:2602.19799v2`, Appendix F, Lemma F.4).
- **Source statement**: For $G_{ii} > 0$ for each $i$ and $B \neq 0$ with
  $\mathbf{1} \notin \operatorname{span}(B)$, the function
  $F(u) = p \log(\sum_{i=1}^p e^{(Bu)_i} G_{ii}) - \sum_{i=1}^p (Bu)_i$ is coercive.
- **Issue**: In the proof, $\alpha(u) = 0$ holds if and only if $Bu = c\mathbf{1}$
  for some constant $c \in \mathbb{R}$. While $\mathbf{1} \notin \operatorname{span}(B)$ rules out
  $c \neq 0$, it does not rule out $c = 0$ (i.e., a nonzero $u \in \ker(B)$). Along any nonzero ray
  in $\ker(B)$, $F$ is constant and therefore not coercive.
- **Formal counterexample**: `Papers.arxiv_2602_19799.counterexample_coercive_without_injective`
  in `Papers/arxiv_2602_19799/InitializationRegimes.lean`, using
  $B = \begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix} \neq 0$ and $g = (1, 1)$, where
  $\mathbf{1} \notin \operatorname{span}(B)$ yet $F(t, -t) = 2 \log 2$ for all $t \in \mathbb{R}$.
- **Repair & downstream impact**: Adding the hypothesis $\ker(B) = \{0\}$
  (`Function.Injective B.mulVec`) yields coercivity and strict convexity
  (`Papers.arxiv_2602_19799.pathCondObj_coercive`, `pathCondObj_strictConvexOn`). For every DAG
  incidence matrix $B$, injectivity holds automatically via the bias rows
  (`Papers.arxiv_2602_19799.dagIncidenceMatrix_mulVec_injective`), so Corollary F.6
  (formalized as `existsUnique_minimizer_dag_pathCondObj`) holds unconditionally as stated.

---

### 2. Rescaling output exponent in Section 4.3 and Algorithms 2–3

- **Location**: `camera_ready_arxiv.tex` (`arXiv:2602.19799v2`, Section 4.3, Algorithm 2, and
  Appendix H, Algorithm 3).
- **Source statement**: After minimizing $F(u)$, the text and Algorithms 2–3 form the parameter
  rescaling matrix as $D = \operatorname{diag}(e^{Bu})$ (equivalently
  $\tilde{\theta} = \operatorname{diag}(e^v)\theta$ with $v = Bu$).
- **Issue**: In Proposition F.1 and Lemma F.3, the convex reparameterization is
  $D' := D^{-2} = \operatorname{diag}(e^{Bu})$, so recovering $D$ from the minimizer $u^*$ of
  $F(u)$ gives $D = (D')^{-1/2} = \operatorname{diag}(e^{-\frac{1}{2} Bu^*})$ rather than
  $\operatorname{diag}(e^{Bu^*})$. Applying $D_{\mathrm{alg}} = \operatorname{diag}(e^{Bu^*})$
  corresponds to $D_{\mathrm{alg}}^{-2} = \operatorname{diag}(e^{-2Bu^*})$, which is strictly
  suboptimal whenever $u^* \neq 0$.
- **Formal counterexample**:
  `Papers.arxiv_2602_19799.counterexample_alg_literal_rescale_suboptimal` in
  `Papers/arxiv_2602_19799/InitializationRegimes.lean`, constructed on the 3-node chain DAG
  $0 \to 1 \to 2$ (`chain3Digraph`) with unit parameters $\theta = \mathbf{1}$.
- **Formalization**: The optimal admissible rescaling is defined as
  `Papers.arxiv_2602_19799.pathCondOptimalRescale` ($D = \operatorname{diag}(e^{-\frac{1}{2}Bu})$)
  and proved optimal in `min_pathCondObj_iff_min_reduced` and
  `minimizer_logDetDiv_of_pathCondObj_minimizer`. Both `pathCondOptimalRescale` and the
  literal `algLiteralRescale` are formalized and proved admissible in `CoordinateDescent.lean`.

---

### 3. Constant-diagonal minimum value in the proof of Proposition J.1

- **Location**: `camera_ready_arxiv.tex` (`arXiv:2602.19799v2`, Appendix J, proof of
  Proposition J.1).
- **Source statement**: For $G_{ii} = \alpha > 0$ for all $i$, the proof rewrites
  $F(u) = p \log\bigl(\frac{\alpha}{p} \sum_{i=1}^p e^{(Bu)_i}\bigr) - \sum_{i=1}^p (Bu)_i$ and
  concludes $F(u) \ge p \log(\alpha)$, achieved at $u = 0$.
- **Issue**: Factoring $1/p$ inside the logarithm drops a factor of $p$:
  $\alpha \sum_{i=1}^p e^{(Bu)_i} = p\alpha \cdot \frac{1}{p}\sum_{i=1}^p e^{(Bu)_i}$, so the exact
  lower bound and minimum value at $u = 0$ is $p \log(p\alpha)$, not $p \log\alpha$.
- **Formal counterexample**: `Papers.arxiv_2602_19799.counterexample_constant_diagonal_min_val`
  in `Papers/arxiv_2602_19799/InitializationRegimes.lean` on `chain3Digraph` ($p = 3$, $\alpha = 1$),
  where $F(0) = 3\log 3 \neq 3\log 1 = 0$ and $F(u) > 3\log 1$ for all $u$.
- **Repair & downstream impact**: The statement of Proposition J.1 (that $u = 0$ is the
  unique minimizer of $F$) is unaffected and proved with the exact minimum value $p \log(p\alpha)$ in
  `Papers.arxiv_2602_19799.constant_diagonal_unique_minimizer`.

---

### 4. Missing $m \neq k + 1$ exclusion in the edge branch of the $a_k$-formulated expectation (Appendix J.2)

- **Location**: `camera_ready_arxiv.tex` (`arXiv:2602.19799v2`, Appendix J.2).
- **Source statement**: After setting $a_k := n_k \sigma_k^2$, the edge branch writes
  $$n_L \sigma_{k+1}^2 \prod_{\substack{j=0 \\ j \neq k, k+1}}^{L-1} a_j
    + n_L \sigma_{k+1}^2 \sum_{j=0}^{k-1} \sigma_j^2 \prod_{\substack{m=j+1 \\ m \neq k}}^{L-1} a_m.$$
- **Issue**: Because $\sigma_{k+1}^2$ is factored out in front of the bias sum (corresponding to the
  missing width factor $n_{k+1}$ at the fixed endpoint of the layer-$k$ edge), the inner product over
  $m \in \{j + 1, \ldots, L - 1\}$ must exclude both $m = k$ and $m = k + 1$ (and factoring
  $\sigma_{k+1}^2$ requires $k + 1 < L$). Without excluding $m = k + 1$, the factor $\sigma_{k+1}^2$
  is double-counted and $n_{k+1}$ is inaccurately included. Note that Proposition 5.1 and
  Proposition J.2 do not have this error and hold for all $k \in \{0, \ldots, L - 1\}$.
- **Formal counterexample**: `Papers.arxiv_2602_19799.counterexample_lfcn_expected_ak_edge` in
  `Papers/arxiv_2602_19799/LayeredNetworks.lean` on `lfcnDigraph 3 (fun _ ↦ 2)` at $k = 1$ with
  unit variances ($a_m = 2$), where the true expected diagonal entry equals $6$, whereas the literal
  formula without $m \neq k + 1$ yields $8 \neq 6$.
- **Formalization**: Proved with the exclusion $m \neq k \land m \neq k + 1$ (for $k + 1 < L$) in
  `Papers.arxiv_2602_19799.lfcn_expected_gramDiag_ak_edge`, and Proposition J.2 (Proposition 5.1 in
  the main text) is proved directly for all $k \in \{0, \ldots, L - 1\}$ in
  `lfcn_expected_standard_init_edge`.

---

### 5. Boundary-layer asymptotic prefactors in Section 5.4 and Appendix J.4

- **Location**: `camera_ready_arxiv.tex` (`arXiv:2602.19799v2`, Section 5.4 and Appendix J.4).
- **Source statements**:
  1. Appendix J.4 ($a \to +\infty$, non-constant width): states
     $\mathbb{E}[g_i] \sim \frac{n_L}{n_{k+1}} a^{L-1}$ for an edge in layer $k$.
  2. Appendix J.4 ($a \to 0$, non-constant width): states
     $\mathbb{E}[g_i] \sim \frac{n_L}{n_{k+1}} \frac{a^{L-k}}{n_{k-1}}$ without restricting to
     $k \ge 2$.
  3. Section 5.4 ($a \to 0$, constant width): states
     $\mathbb{E}[G_{ii}] \sim \frac{1}{n} a^{L-k}$ for all layers $k$.
- **Issue**: In Proposition 5.1 / Proposition J.2, the $j = 0$ bias-sum term
  $\frac{n_L}{n_{k+1}} \frac{a^{L-1}}{n_0}$ has the same exponent $a^{L-1}$ as the input-path term
  $\frac{n_L}{n_{k+1}} a^{L-1}$. Therefore:
  - As $a \to +\infty$, the exact leading coefficient is $\frac{n_L}{n_{k+1}}$ for $k = 0$ and
    $\frac{n_L}{n_{k+1}}(1 + \frac{1}{n_0})$ for all $k \ge 1$ (matching the paper's own
    constant-width large-$a$ formula in Appendix J.5).
  - As $a \to 0^+$, the leading term is $\frac{n_L}{n_{k+1}} a^{L-1}$ for $k = 0$,
    $\frac{n_L}{n_{k+1}}(1 + \frac{1}{n_0}) a^{L-1}$ for $k = 1$, and
    $\frac{n_L}{n_{k+1} n_{k-1}} a^{L-k}$ for $k \ge 2$ (matching the paper's own constant-width
    piecewise small-$a$ formula in Appendix J.5).
- **Formal counterexample**: `Papers.arxiv_2602_19799.counterexample_regime_boundary_cases` in
  `Papers/arxiv_2602_19799/InitializationRegimes.lean`, evaluating $L = 2$ with widths
  $n = (2, 3, 6)$ and constant width $w = 2$ at layers $k = 1$ and $k = 0$.
- **Formalization**: All exact case-split asymptotic limits are proved in
  `Papers/arxiv_2602_19799/InitializationRegimes.lean` (`tendsto_stdInitEdgeExpected_large_a_zero`,
  `tendsto_stdInitEdgeExpected_large_a_pos`, `tendsto_stdInitEdgeExpected_small_a_zero`,
  `tendsto_stdInitEdgeExpected_small_a_one`, `tendsto_stdInitEdgeExpected_small_a_ge_two`, and the
  corresponding `tendsto_constWidth_*` theorems).

## Source & Attribution

- **Title**: *Path-conditioned training: a principled way to rescale ReLU neural networks*
- **Author(s)**: Arthur Lebeurrier, Titouan Vayer, Rémi Gribonval
- **Copyright**: Copyright © 2026 Arthur Lebeurrier, Titouan Vayer, Rémi Gribonval (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19799 (`arXiv:2602.19799v2`); Proceedings of the 43rd International Conference on Machine Learning (ICML 2026), Seoul, South Korea, PMLR 306 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All theorems across the paper are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms or `sorry`s.

- **Compiled mathematical content**: All definitions, lemmas, propositions, corollaries, remarks,
  algorithms, and analytical derivations from Sections 2–5 and Appendices A–J of
  `camera_ready_arxiv.tex` (`arXiv:2602.19799v2`) are formalized in
  `namespace Papers.arxiv_2602_19799` and exported through `Papers/arxiv_2602_19799.lean`.
- **Empirical / experimental sections**: Empirical benchmarks, training curves, CNN architecture
  tables, timing measurements, and experimental hyperparameters in Sections 5.1–5.3, the empirical
  subsections of Section 5.4, Section 6 (Conclusion), Table 1 (Appendix I), and Appendices K–N
  contain no mathematical theorem statements to formalize.
- **Formalization notes**: Five local repairable discrepancies identified in `arXiv:2602.19799v2`
  are documented with formal genuine-carrier counterexamples and adjusted formulations in
  `## Formalization Notes`. All downstream results in the paper remain true and are
  proved under the amended formulations.

## Module Structure

| Module | Paper Sections | Key Formalized Results |
| --- | --- | --- |
| `Papers/arxiv_2602_19799/ToyExamples.lean` | §2, App. B | One-neuron ReLU rescaling & lifted loss (`oneNeuronNet_rescale`, `oneNeuronEmpiricalLoss_eq_lifted`), lifted/preconditioned/natural gradient flow ODEs (`lifted_gradient_flow_ode`, `preconditioned_lifted_flow_ode`, `natural_gradient_lifted_flow_ode`), concrete one-neuron gradient flow (`oneNeuronEmpiricalLoss_gradient_flow_ode`), and matrix NTK decoupling (`ntk_decouples_matrix`). |
| `Papers/arxiv_2602_19799/ToyCriteria.lean` | App. C | Exact gradients and Hessians, canonical $\ell_2$ operator-norm and condition-number identifications (`twoWeightHessian_opNorm_eq`, `twoWeightHessian_l2CondNumber_eq_twoWeightCond`, `twoWeightHessian_spectralCondNumber_eq_twoWeightCond`), all four `argmin` equivalences on 2-weight and $L$-weight toy models (`twoWeightHessian_opNorm_and_cond_eq_of_min`, `multiWeight_gradNormSq_and_hessianTrace_rescale`), and boundary sharpness counterexamples. |
| `Papers/arxiv_2602_19799/PathLifting.lean` | §3, App. A (Lemma A.1), App. D (Lemmas D.3, D.7) | DAG architecture, neuron-wise rescaling symmetry group (`rescalingGroup`, `rescalingGroup_eq_prod`, `rescalingGroup_existsUnique`), path-lifting map and admissible rescaling characterization (`pathLift_rescale`, `rescalingGroup_eq_admissibleRescalingSet`, `rescalingMatrixSet_eq_admissibleMatrixSet`), ReLU DAG forward evaluation and output factorization (`evalDagNet_rescale`, `evalDagNet_out_eq_sum_pathLift`), Jacobian transformation (`pathLift_hasFDerivAt`, `pathLiftJacobian_rescale`), and DAG NTK decoupling (`ntk_decouples_dag`). |
| `Papers/arxiv_2602_19799/DagDynamics.lean` | §3, §4, App. B | Matrix-vector output factorization (`dagNetOut_eq_activationCoeffMatrix_mulVec`), local linear dependence on `pathLift` and local empirical-loss factorization on constant-activation neighborhoods (`exists_open_nhds_dagNetOut_eq_mulVec_pathLift`, `exists_open_nhds_dagEmpiricalLoss_factorization`), and concrete DAG lifted/preconditioned/natural gradient-flow ODEs (`dag_lifted_gradient_flow_ode`, `dag_natural_gradient_lifted_flow_ode`, `dag_lifted_gradient_flow_ode_of_local_factorization`). |
| `Papers/arxiv_2602_19799/BregmanDivergence.lean` | App. E (Lemmas E.2, E.3), App. F (Proposition F.1, Remark F.2) | Matrix Bregman divergences on canonical `bregmanDivergence` and `Matrix.logDetDiv` (`bregmanDivergence_frobeniusNormSq`, `logDetDiv_eq_bregmanDivergence`), spectral $\zeta^+$ divergence and generalized determinant `Matrix.pseudoDet` (`spectralPlusDiv`, `logdetPlusDiv`), transpose symmetry (`spectralPlusDiv_mul_transpose_eq_transpose_mul`, `logdetPlusDiv_mul_transpose_eq`), compact SVD (`exists_compactSVD`), and spectral/SVD reduction in full-rank and rank-deficient regimes (`min_logDetDiv_iff_min_reduced`, `min_logdetPlusDiv_iff_min_reduced`). |
| `Papers/arxiv_2602_19799/PathCondOpt.lean` | §4, App. F (Lemmas F.3–F.5, Corollary F.6), App. J (Proposition J.1) | Signed incidence matrix $B$ and exponential parameterization (`dagIncidenceMatrix`, `dagIncidenceMatrix_mulVec_injective`, `rescalingMatrixSet_eq_exp_mulVec`), structural rank deficiency (`rank_pathLiftJacobian_lt_card`), objective equivalence (`min_pathCondObj_iff_min_reduced`, `minimizer_logDetDiv_of_pathCondObj_minimizer`), $\mathbf{1} \notin \mathrm{span}(B)$ (`notMem_range_mulVec_one`), strict convexity, coercivity, unique global minimizer (`pathCondObj_strictConvexOn`, `pathCondObj_coercive`, `existsUnique_minimizer_dag_pathCondObj`), and constant-diagonal triviality (`constant_diagonal_unique_minimizer`). |
| `Papers/arxiv_2602_19799/CoordinateDescent.lean` | §4 (Algorithms 1–2, Lemma 4.1), App. F (Lemma F.7), App. G (Proposition G.1), App. H (Algorithm 3), App. I | Closed-form 1D coordinate minimization via the unique positive root (`existsUnique_pos_root_coordQuadEval`, `pathCondObj_update_log_coordPosRoot_le`, `pathCondObj_update_eq_iff`), incidence sparsity (`nnz_dagIncidenceMatrix_le_two_mul_card`), idealized teleportation algorithm and Gram/reduced equivalence (`idealTeleportSeq`, `IsOptimalIdealRescaling`, `isOptimalIdealRescaling_iff_gram`, `isOptimalIdealRescaling_iff_reduced`, `dagNetOut_teleport_eq`), `PathCond` sweeps and incremental $O(p)$ state invariant (`pathCondObj_pathCondIter_antitone`, `detailedCoordStep_equiv_and_invariant`, `detailedIterTol_invariant_and_antitone`), autodiff diagonal formula (`hasFDerivAt_sum_pathLift_sqParam`, `hasFDerivAt_sum_abs_pathLift_sqParam`), and path counting (`sum_abs_pathLift_one_eq_card`). |
| `Papers/arxiv_2602_19799/LayeredNetworks.lean` | §5.4 (Proposition 5.1), App. J.1–J.3 (Proposition J.2) | General DAG diagonal formula and expectation under independent initialization (`dag_gramDiag_eq`, `dag_expected_gramDiag_eq`), centered Rademacher product probability space witness (`rademacherProdMeasure`, `iIndepFun_rademacherInitParams`), concrete LFCN digraph and path bijection (`lfcnDigraph`, `lfcnOutputPathEquiv`), exact path counts (`lfcn_input_edge_path_count`, `lfcn_bias_edge_path_count`, `lfcn_bias_path_count`), closed-form expectations (`lfcn_expected_gramDiag_bias`, `lfcn_expected_gramDiag_edge`, `lfcn_expected_gramDiag_ak_bias`, `lfcn_expected_gramDiag_ak_edge`), and standard-initialization formulas (`lfcn_expected_standard_init_bias`, `lfcn_expected_standard_init_edge`). |
| `Papers/arxiv_2602_19799/InitializationRegimes.lean` | §5.4 & App. J.4–J.5 | Non-constant-width and constant-width closed forms and asymptotic limits as $a \to +\infty$, $a \to 0^+$, $a = 1$, and $w \to +\infty$ (`stdInitEdgeExpected`, `tendsto_stdInitEdgeExpected_large_a_pos`, `tendsto_constWidth_small_a_ge_two`), intended-domain DAG witness (`witness_chain3_nontrivial_rescaling`), and formalization notes counterexamples. |
| `Papers/arxiv_2602_19799.lean` | Umbrella export | Re-exports all nine modules. |

## Build

```bash
lake build
```
