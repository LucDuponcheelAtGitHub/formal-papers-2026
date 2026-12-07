# The Global Empirical NTK: Self-Referential Bias and Dimensionality of Gradient Descent Learning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.08746v2` under standard Lean axioms.

## Formalization Notes

The notes below record minor statement discrepancies noted during the Lean 4 formalization of
James Hazelden, Laura Driscoll, Eli Shlizerman, and Eric Shea-Brown, *"The Global Empirical NTK:
Self-Referential Bias and Dimensionality of Gradient Descent Learning"*, `arXiv:2605.08746v2`
(`main_cam_ready.tex`). None of these items alters the paper's main
theorems or qualitative conclusions: Proposition 1, Corollary 1, Theorem 1, Corollary 2,
and Proposition 2 all hold as stated.

---

### 1. Leading Term in the Explicit $(1, 3)$ Block Inverse Formula (Appendix A.3.2, Equation (14))

- **Source location**: Appendix A.3.2, Equation (14) in `main_cam_ready.tex` (`arXiv:2605.08746v2`).
- **Note**: In the proof of Theorem 1, the augmented state Jacobian is
  $$D_{h_{\mathrm{aug}}} \mathcal{F}_{\mathrm{aug}} =
  \begin{pmatrix}
  D_h \mathcal{G}_h & D_V \mathcal{G}_h & D_Q \mathcal{G}_h \\
  D_h \mathcal{G}_V & D_V \mathcal{G}_V & D_Q \mathcal{G}_V \\
  0 & -(W \otimes I_k) & I_{kn}
  \end{pmatrix},$$
  whose upper-left Schur complement equals $C = D_h \mathcal{F}$. Applying block Schur inversion
  to extract the $(1, 3)$ block $\mathcal{P}_{\mathrm{aug}, 1, 3}$ gives leading term
  $-D_Q \mathcal{G}_h$:
  $$\mathcal{P}_{\mathrm{aug}, 1, 3} = \mathcal{P}\Bigl(-D_Q \mathcal{G}_h + \bigl[D_V \mathcal{G}_h
  + D_Q \mathcal{G}_h (W \otimes I_k)\bigr]\bigl[D_V \mathcal{G}_V + D_Q \mathcal{G}_V (W \otimes
  I_k)\bigr]^{-1} D_Q \mathcal{G}_V\Bigr).$$
  Equation (14) writes $D_h \mathcal{F}$ in place of $-D_Q \mathcal{G}_h$. As noted in the
  surrounding text of Appendix A.3.2, Theorem 1 itself defines
  $\mathcal{P}_{\mathrm{core}} := \mathcal{P}_{\mathrm{aug}, 1, 3}$ directly from the block inverse
  and holds without change.
- **Lean counterexample & amended statements** (`Papers/arxiv_2605_08746/KroneckerCore.lean`):
  - Counterexample on `Matrix (Fin 2) (Fin 2) ℝ` with $\mathcal{G}_h(h, V, Q, x) = h - 2 Q$,
    $\mathcal{G}_V(h, V, Q, x) = V - I_2$, $W_0 = V_0 = I_2$, and $h_0 = 2 I_2$:
    `Papers.arxiv_2605_08746.counterexample_eqn_newp_fin_two` verifies all lifted and reduced
    hypotheses and shows `corePropagator = 2 • id` and `globalNTK = 4 • id`, whereas the literal
    expression in Equation (14) evaluates to `1 • id ≠ corePropagator` (inducing `1 • id ≠ globalNTK`).
  - Repaired block-inverse and Kronecker-core theorems:
    `Papers.arxiv_2605_08746.corePropagator_eq`,
    `Papers.arxiv_2605_08746.globalNTK_eq_corePropagator_kroneckerCore`, and
    `Papers.arxiv_2605_08746.globalNTK_reducedWeightConstraint_eq`.

---

### 2. Separate-Channel Block-Diagonal Weight Stacking vs. Merged Kronecker Core (Section 4.1, Appendix A.5.2, Appendix A.5.3)

- **Source location**: Section 4.1, Appendix A.5.2, and Appendix A.5.3 in `main_cam_ready.tex`
  (`arXiv:2605.08746v2`).
- **Note**: When multiple trainable weight matrices $\theta = (W_1, \dots, W_R)$ feed
  distinct output channels $Q_r = V_r W_r^\top \in \mathbb{R}^{k \times n_r}$ and are stacked into
  $W = \mathrm{blockdiag}(W_1, \dots, W_R)$, the off-diagonal blocks of $W$ are identically zero
  rather than free trainable parameters (as noted informally by *"up to the obvious block-size
  bookkeeping associated with stacking the trainable weight matrices"* in Appendix A.5).
  Consequently, the exact parameter kernel on $\bigoplus_{r=1}^R \mathbb{R}^{k \times n_r}$ is the
  block-diagonal direct sum $\bigoplus_{r=1}^R ((V_r V_r^\top) \otimes I_{n_r})$, giving
  $$\mathrm{NTK}_S = \sum_{r=1}^R \mathcal{P}_r \bigl((V_r V_r^\top) \otimes I_{n_r}\bigr)
  \mathcal{P}_r^*.$$
  When the weights sum into a single shared pre-activation channel (as in the Vanilla RNN
  $h_{t+1} = \phi(W h_t + W_{\mathrm{in}} x_{t+1})$ of Appendix A.5.1, where $\mathcal{P}_1 =
  \mathcal{P}_2 = \mathcal{P}_{\mathrm{core}}$), the horizontal concatenation $[W, W_{\mathrm{in}}]$
  has no frozen entries and the single merged Kronecker core
  $\mathcal{P}_{\mathrm{core}} ((H_- H_-^\top + X X^\top) \otimes I_{n_h})
  \mathcal{P}_{\mathrm{core}}^*$ holds with exact equality. By contrast, when $\mathcal{P}_r$
  differs across channels — for instance in the GRU derivation of Appendix A.5.2, where the reset
  gate $r_j(t+1)$ multiplies $q_3 = W_{h\ell} h_j(t)$ inside $\tanh(p_3 + r \odot q_3)$ without
  multiplying $p_3 = W_{i\ell} x_j(t+1)$ — the exact two-channel sum is Loewner-dominated by the
  merged concatenated core $\mathcal{P}_{\mathrm{cat}} ((V_{\mathrm{cat}} V_{\mathrm{cat}}^\top)
  \otimes I_{\sum_r n_r}) \mathcal{P}_{\mathrm{cat}}^*$ (preserving every kernel-filter,
  self-referential bias, and rank-bottleneck bound), while differing strictly as an operator.
- **Lean counterexample & amended statements** (`Papers/arxiv_2605_08746/RecurrentCores.lean`,
  `Papers/arxiv_2605_08746/SelfAttentionCore.lean`,
  `Papers/arxiv_2605_08746/TransformerCore.lean`):
  - Exact single-core identity for Vanilla RNN:
    `Papers.arxiv_2605_08746.globalNTK_vanillaRNNConstraint_eq_kroneckerCore` and
    `Papers.arxiv_2605_08746.vanillaRNN_parameter_freezing`.
  - Counterexample on the genuine GRU constraint at $n_x = n_t = n_h = n_{\mathrm{in}} = 1$,
    $h_{\mathrm{init}} = 0$, $x = 1$, $W = 0$, $W_{\mathrm{in}} = 0$:
    `Papers.arxiv_2605_08746.gru_two_channel_vs_merged_core_witness` proves all regularity and
    invertibility hypotheses, computes $\mathcal{P}_q = \frac{1}{4}$ and $\mathcal{P}_p = \frac{1}{2}$
    on the candidate-gate coordinate, and shows `globalNTK = (1 / 4) • id` whereas the merged
    expression evaluates to `(5 / 16) • id ≠ globalNTK`.
  - Repaired multi-channel decompositions, Loewner bounds, and universal rank bounds:
    `Papers.arxiv_2605_08746.globalNTK_gruConstraint_eq_twoChannelNTK`,
    `Papers.arxiv_2605_08746.inner_globalNTK_gruConstraint_le_concatChannel`,
    `Papers.arxiv_2605_08746.finrank_range_globalNTK_gruConstraint_le_joint`,
    `Papers.arxiv_2605_08746.globalNTK_transformerConstraint_eq_sum`,
    `Papers.arxiv_2605_08746.globalNTK_transformerConstraint_le_concatenatedCore`,
    `Papers.arxiv_2605_08746.globalNTK_transformerFullConstraint_eq_sum`, and
    `Papers.arxiv_2605_08746.globalNTK_transformerFullConstraint_le_concatenatedCore`.

## Source & Attribution

- **Title**: *The Global Empirical NTK: Self-Referential Bias and Dimensionality of Gradient Descent Learning*
- **Author(s)**: James Hazelden, Laura Driscoll, Eli Shlizerman, Eric Shea-Brown
- **Copyright**: Copyright © 2026 James Hazelden, Laura Driscoll, Eli Shlizerman, Eric Shea-Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08746 (`arXiv:2605.08746v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, proposition, theorem, corollary, proof argument, and
architectural weight-site derivation in `main_cam_ready.tex`
(`arXiv:2605.08746v2`) is formalized inside `namespace Papers.arxiv_2605_08746` under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional
conjecture hypotheses.

Empirical training curves, random-matrix gain sweeps, and numerical plots in Section 5 and
Appendix A.2, together with Python software engineering details of the `gentk` library in
Appendix A.1.1–A.1.2 (randomized Hutch++ trace estimation and `scipy` eigensolver interfaces), are
computational illustrations rather than mathematical theorems; all underlying operator, partial
trace, matrix-free probing, multi-fixed-point RNN weight, recurrent, GRU, self-attention,
Transformer, and Fourier-feature rank identities referenced in those sections are formalized.

## Module Map

- `Papers/arxiv_2605_08746.lean`: Top-level umbrella exporting all modules of the formalization.
- `Papers/arxiv_2605_08746/Defs.lean`: Section 3.1–3.2 — Global implicit constraints
  $\mathcal{F}(h, x, \theta) = 0$ on complete real inner product spaces, partial Fréchet Jacobians,
  propagation operator $\mathcal{P} = (D_h \mathcal{F})^{-1}$, parameter operator
  $\mathcal{K} = (D_\theta \mathcal{F})(D_\theta \mathcal{F})^*$, global error
  $\mathrm{err}(h) = \nabla_h L$, global adjoint $\mathrm{adj}(h) = \mathcal{P}^*(\mathrm{err}(h))$,
  Global-State Empirical NTK $\mathrm{NTK}_S = \mathcal{P}\mathcal{K}\mathcal{P}^*$, Banach
  Implicit Function Theorem solution `implicitStateMap`, Proposition 1
  (`firstOrderStateStep_eq_neg_globalNTK`), and scoped Frobenius Hilbert space instances on real
  matrices.
- `Papers/arxiv_2605_08746/Recurrent.lean`: Section 3.1.1 & Appendix A.2.1 — Stacked Hilbert space
  `RecurrentSpace`, subdiagonal shift matrix $U$, backward time-shift operator
  $T_\downarrow = I_{n_x} \otimes U \otimes I_d$ (`toMatrix_timeShiftDown_eq_kronecker`), global
  recurrent constraint $\mathcal{F}_{\mathrm{rec}}(h, x, \theta) = h - f(T_\downarrow h, x, \theta)$
  and sequential unrolling (`recurrentConstraint_eq_zero_iff`,
  `existsUnique_recurrentConstraint_eq_zero`), and the multi-fixed-point RNN weight construction
  (`multiFixedPointWeights_mulVec`, `multiFixedPointWeights_coordwiseActivation_single`).
- `Papers/arxiv_2605_08746/CausalPropagator.lean`: Section 3.2.1 — Corollary 1,
  unconditional invertibility of $I - D_h f \circ T_\downarrow$
  (`isInvertible_stateJacobian_recurrentConstraint`), causal Green's operator `causalPropagator`
  with state-transition derivatives $\Phi_j(t, s) = D_{h_j(s)} h_j(t)$
  (`fderiv_flowFrom_eq_stateTransition`), backward adjoint propagation
  (`adjoint_propagator_recurrentConstraint_apply`), and the expanded Backpropagation-Through-Time
  perturbation formula (`firstOrderStateStep_recurrentConstraint_apply`).
- `Papers/arxiv_2605_08746/WeightSite.lean`: Section 4 & Appendix A.3.1 — Weight-site continuous
  linear operators `weightActionCLM`, `rightMulTransposeCLM`, and `kroneckerCoreCLM`, spatial vs.
  temporal Gram rank equality $\mathrm{rank}(V^\top V) = \mathrm{rank}(V V^\top)$ and exact core
  rank $n \cdot \mathrm{rank}(V)$ (`finrank_range_kroneckerCoreCLM`), row- and column-major
  Kronecker product identifications, and the lifted augmented-state constraint
  `augmentedConstraint` with block parameter kernel
  $\mathcal{K}_{\mathrm{aug}} = \mathrm{diag}(0, 0, V V^\top \otimes I_n)$.
- `Papers/arxiv_2605_08746/KroneckerCore.lean`: Section 4, Section 4.2 & Appendix A.3.2 — Schur
  complement identity $D_h \mathcal{F} = C$ (`stateJacobian_eq_liftedSchurComplement`), $(1, 3)$
  block inverse formula (`corePropagator_eq`), Theorem 1
  (`globalNTK_eq_corePropagator_kroneckerCore`, `globalNTK_reducedWeightConstraint_eq`), universal
  rank bottleneck $\mathrm{rank}(\mathrm{NTK}_S) \le n \cdot \mathrm{rank}(V)$
  (`finrank_range_globalNTK_le`), and Corollary 2
  (`inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint`, `inner_ntk_eq_frobenius_norm_sq_kronecker`,
  `inner_globalNTK_globalError_eq_frobenius_norm_sq_weightSite_adjoint`).
- `Papers/arxiv_2605_08746/PartialTraceViews.lean`: Section 4.3 & Appendix A.1.3 — Standard-basis
  operator representation `matrixOpRepr`, normalized temporal, spatial, batch, and time
  partial-trace reductions (`ntkTemp`, `ntkSpace`, `ntkBatch`, `ntkTime`), matrix-free coordinate
  probing (`ntkTemp_mulVec`, `ntkSpace_mulVec`), Kronecker-separable operators `separableMatrixOp`,
  and the rank-one temporal bottleneck illustration (`rank_vecMulVec_self_mul_le_one`,
  `rank_ntkSpace_separableMatrixOp_vecMulVec_one`).
- `Papers/arxiv_2605_08746/SpaceTime.lean`: Section 4.3 & Appendix A.4 — Positive-semidefiniteness
  of partial-trace views, kernel orthogonality and range inclusions `(F1)` and `(F2)`,
  Proposition 2 (`rank_apply_le_min_ntkSpace_ntkTemp`,
  `rank_globalNTK_apply_le_min`, `rank_firstOrderStateStep_le_min`), Kronecker-separable propagator
  bound $\mathrm{rank}(\delta h) \le \mathrm{rank}(V V^\top) = \mathrm{rank}(V)$
  (`rank_separable_propagator_ntk_apply_le_gram`, `rank_separable_propagator_ntk_apply_le`), and a
  sharp $2 \times 2$ witness (`spacetime_bottleneck_sharp_fin_two`).
- `Papers/arxiv_2605_08746/RecurrentCores.lean`: Section 4.1 & Appendix A.3.1, A.5.1–A.5.2 — Lifted
  nested 2-layer MLP (`augmentedConstraint_nestedMLP_eq_zero_iff`), joint hidden-input covariance
  and readout weight sites, parameter freezing (`vanillaRNN_parameter_freezing`), Vanilla RNN exact
  Kronecker core (`globalNTK_vanillaRNNConstraint_eq_kroneckerCore`), and GRU lifted gating
  dynamics, exact two-channel NTK decomposition, Loewner domination, and rank bounds
  (`gruPhiStep_eq_gruStep`, `globalNTK_gruConstraint_eq_twoChannelNTK`,
  `inner_globalNTK_gruConstraint_le_concatChannel`,
  `finrank_range_globalNTK_gruConstraint_le_joint`).
- `Papers/arxiv_2605_08746/SelfAttentionCore.lean`: Section 5.4 & Appendix A.5.3 — Self-attention
  block (`attnQuery`, `attnKey`, `attnValue`, `attnScores`, `attnContext`, `attnOutput`),
  row-stochastic Gibbs–Boltzmann softmax (`rowSoftmaxMatrix`), flattened block-diagonal
  factorization (`flattenBatchTime_attnContext`), width-independent input-rank bottlenecks
  (`rank_flattenBatchTime_attnContext_le_rank`, `rank_attnOnlyWeightSite_le_two_mul`), Transformer
  weight-site Gram expansions (`transformerWeightSite_mul_transpose_self`,
  `rank_transformerWeightSite_gram_le`), and multi-block Loewner domination inequalities.
- `Papers/arxiv_2605_08746/TransformerCore.lean`: Section 5.4, Appendix A.2.3 & Appendix A.5.3 —
  Exact multi-block Global Empirical NTK decompositions and concatenated Kronecker-core Loewner
  bounds for the single-block Transformer both with fixed readout (`transformerConstraint`,
  `globalNTK_transformerConstraint_eq_sum`, `globalNTK_transformerConstraint_le_concatenatedCore`)
  and with jointly trained readout $W_L$ (`transformerFullConstraint`,
  `globalNTK_transformerFullConstraint_eq_sum`,
  `globalNTK_transformerFullConstraint_le_concatenatedCore`), temporal partial-trace rank
  monotonicity (`rank_ntkTemp_mono_of_le`), space-time bottleneck
  (`rank_globalNTK_transformerConstraint_apply_le_min`), and deterministic Fourier-feature rank
  relief (`fourierFeature_relieves_rank_bottleneck_witness`).
