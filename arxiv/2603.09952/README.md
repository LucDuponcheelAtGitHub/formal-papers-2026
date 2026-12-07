# On the Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization and Hyperparameter Transfer

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2603.09952v1` by Ruihan Xu, Jiajin Li, and Yiping Lu.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Ruihan Xu, Jiajin Li, and Yiping Lu, *"On the Width Scaling of Neural Optimizers Under Matrix
Operator Norms I: Row/Column Normalization and Hyperparameter Transfer"* (`arXiv:2603.09952v1`,
compiled source `template.tex`). Every item below has a machine-checked
counterexample on the paper's canonical neural-network and matrix carriers satisfying all standing
positivity and regularity assumptions, paired with the corresponding amended theorem in
`namespace Papers.arxiv_2603_09952`.

---

### 1. Sign Convention and `q = 1` Boundary in Row/Column Steepest-Descent Formulas

- **Source location**: Proposition 1 (`template.tex:884–905`),
  compared with its proof (`template.tex:952`) and Fact 3
  (`template.tex:2654–2667`).
- **Statement note**: Proposition 1 defines `\mathrm{colnorm}_q(\bm{G})`
  and `\mathrm{rownorm}_p(\bm{G})` with positive `\mathrm{sign}(\bm{G})` and writes
  `\mathrm{colnorm}_q(\bm{G}) \in \arg\min_{\|\bm{D}\|_{1\to q}\le 1}\langle \bm{G},\bm{D}\rangle`
  and `\mathrm{rownorm}_p(\bm{G}) \in \arg\min_{\|\bm{D}\|_{p\to\infty}\le 1}\langle \bm{G},\bm{D}\rangle`
  for `p, q \ge 1`. In the proof (`template.tex:952`) and in Fact 3
  (`template.tex:2654`), these positive-sign operators solve the steepest-ascent maximization
  problem `\arg\max_{\|\bm{D}\|\le 1}\langle \bm{G},\bm{D}\rangle`, whereas the steepest-descent
  minimizer carries a leading minus sign (`-\mathrm{colnorm}_q(\bm{G})` and
  `-\mathrm{rownorm}_p(\bm{G})`, subtracted in update steps `\bm{W} - \eta\,\bm{\Phi}(\bm{G})`).
  In addition, at the boundary `q = 1` (`1 \to 1`), the dual-exponent expression `q / (q - 1)` in
  `\mathrm{colnorm}_q` has zero denominator `1 - 1 = 0` and takes its limiting column-wise
  one-hot argmax form instead.
- **Counterexample and formalization**:
  - `errata_colnorm_not_minimizer` and `errata_rownorm_not_minimizer` (`Errata.lean`) verify on the
    `2 × 2` identity gradient `G = 1` at `p = q = 2` that `-colnorm 2 1` and `-rownorm 2 1` lie in
    the unit operator-norm balls and achieve strictly smaller Frobenius inner product with `G` than
    `colnorm 2 1` and `rownorm 2 1`.
  - `colnorm_steepest_ascent` and `neg_colnorm_steepest_descent` (`1 < q`), together with
    `rownorm_steepest_ascent` and `neg_rownorm_steepest_descent` (`1 ≤ p`) in `RowColNorm.lean`,
    establish both steepest-ascent and steepest-descent optimality.
  - `colnormOneDir`, `opNorm_one_one_colnormOneDir_le`, and `colnormOneDir_steepest_descent`
    (`Errata.lean`) construct and verify the exact column-wise maximum-magnitude one-hot
    steepest-descent direction for `q = 1` (`1 → 1`).

---

### 2. Activation Centering `σ(0) = 0` (or Explicit `|σ(0)|` Dependence) in Theorems 1 and 2

- **Source location**: Theorem 1 (`template.tex:1171–1229`, proof line
  `1331`) and Theorem 2 (`template.tex:1864–1881`).
- **Statement note**: Theorems 1 and 2 state that on
  `\Omega_C` the Lipschitz constant `M` and smoothness prefactor `L` depend only on
  `(K, L_\sigma, M_\sigma, L_J, M_J, C)` under Assumption 1
  (`|\sigma'(z)| \le L_\sigma`, `|\sigma''(z)| \le M_\sigma`) and
  Assumption 2. At `template.tex:1331`, the forward-pass induction uses
  `|\sigma(z)| \le L_\sigma |z|` to bound hidden activations `\|\bm{y}_i\|_{(q,\mathrm{mean})}`,
  which holds when `\sigma(0) = 0`; for general uncentered `\sigma`, one has
  `|\sigma(z)| \le |\sigma(0)| + L_\sigma |z|`, so the hidden-layer magnitudes and resulting
  Lipschitz and smoothness constants depend on `|\sigma(0)|` as well.
- **Counterexample and formalization**:
  - Defining the smooth shifted activations `\sigma_k(z) = \sin z + 2\pi k` (`σ_shift k`, satisfying
    `HasBoundedActivationDeriv (σ_shift k) 1 1` for every `k : ℕ` with `L_\sigma = M_\sigma = 1`),
    `errata_uncentered_activation_not_uniformly_lipschitz` and
    `errata_uncentered_activation_not_uniformly_smooth` (`Errata.lean`) show on `h = 0` (`K = 2`),
    `d = 1`, `w = 2`, `p = 1`, `q = 2`, `C = 2 > 1`, and `x = 0` (`‖x‖₂ = 0 ≤ 2`) that for every
    candidate constant `M` (respectively `L`), some `k : ℕ` violates `M`-Lipschitz continuity
    (respectively `L * 2 ^ smoothWidthExp 1 2`-smoothness) of `netLoss` on `weightBall 1 2 0 1 2 2`.
  - `forwardBound`, `lipConstDimFree`, `lipConstHiddenFree`, `smoothConstDimFree`, and
    `smoothConstHiddenFree` (`NeuralNet.lean`, `WidthLipschitz.lean`, `WidthSmoothness.lean`) retain
    explicit `|σ 0|` dependence so `netLoss_lipschitz_dimFree` and `isLSmoothOn_netLoss_dimFree`
    hold for all smooth activations, reducing to `(K, L_\sigma, M_\sigma, L_J, M_J, C)`-only
    constants whenever `\sigma(0) = 0`.

---

### 3. Input-Dimension `√d` Scaling Under `‖x‖₂ ≤ C` and `‖W₁‖_{1 → (q, mean)} ≤ C`

- **Source location**: Theorem 1 (`template.tex:1174, 1182, 1416`) and
  Theorem 2 (`template.tex:1864`).
- **Statement note**: The parameter ball `\Omega_C` (`template.tex:1182`)
  constrains the first-layer matrix `\bm{W}_1 \in \mathbb{R}^{w \times d}` in the `1 \to (q,\mathrm{mean})`
  operator norm `\|\bm{W}_1\|_{1\to(q,\mathrm{mean})} \le C`, while Theorems 1
  and 2 assume Euclidean input norm `\|\bm{x}\|_2 \le C`. At
  `template.tex:1416`, the proof bounds `\|\bm{W}_1\bm{x}\|_{(q,\mathrm{mean})} \le \|\bm{W}_1\|_{1\to(q,\mathrm{mean})}\|\bm{x}\|_1`
  and substitutes `\|\bm{x}\|_1 \le C`; under `\|\bm{x}\|_2 \le C`, Cauchy–Schwarz gives the sharp
  bound `\|\bm{x}\|_1 \le \sqrt{d}\,C`, introducing a `\sqrt{d}` factor into first-derivative bounds
  and a `d` factor into second-derivative bounds as the input dimension `d` varies (while remaining
  completely independent of the hidden width `w` when `d` is treated as fixed).
- **Counterexample and formalization**:
  - Using the centered activation `\sigma = \sin` (`\sigma(0) = 0`, `L_\sigma = M_\sigma = L_J = M_J = 1`),
    `h = 0` (`K = 2`), `w = 1`, `p = 1`, `q = 2`, `C = 2`, and unit Euclidean inputs
    `x = (1/\sqrt{d}, \dots, 1/\sqrt{d})`, `errata_l2_input_not_inputDim_free_lipschitz` and
    `errata_l2_input_not_inputDim_free_smooth` (`Errata.lean`) prove that no dimension-free
    constant bounds either the Lipschitz constant or the smoothness constant uniformly across input
    dimensions `d \ge 1`.
  - `WidthLipschitz.lean` and `WidthSmoothness.lean` formalize both natural versions: completely
    dimension-free bounds under `‖WithLp.toLp 1 x‖ ≤ C` (`netLoss_lipschitz_dimFree`,
    `isLSmoothOn_netLoss_dimFree`) and hidden-width-independent bounds for fixed input dimension `d`
    under `‖WithLp.toLp 2 x‖ ≤ C` (`netLoss_lipschitz_hiddenWidthFree`,
    `isLSmoothOn_netLoss_hiddenWidthFree`).

---

### 4. Rectangular Aspect-Ratio Factor in Mean-Normalized Muon Updates

- **Source location**: Section 2.4 (`template.tex:2833`, Table at `template.tex:2916`, and Remark 4
  at `template.tex:2948`), compared with Fact 3 (`template.tex:2651–2653`).
- **Statement note**: Fact 3 proves the operator-norm identity
  `\|\bm{D}\|_{(2,\mathrm{mean})\to(2,\mathrm{mean})} = \sqrt{d_{\mathrm{in}}/d_{\mathrm{out}}}\,\|\bm{D}\|_{2\to 2}`
  (`meanOpNorm_two_two_eq`). Rescaling a unit `2 \to 2` polar factor `\bm{U}\bm{V}^\top`
  (`G.polarFactor`) to lie in the unit `(2,\mathrm{mean})\to(2,\mathrm{mean})` ball therefore
  multiplies by the reciprocal `\sqrt{d_{\mathrm{out}}/d_{\mathrm{in}}}` (which equals `1` on square
  hidden layers `d_{\mathrm{out}} = d_{\mathrm{in}} = w`), whereas `template.tex` lines `2833`,
  `2916`, and `2948` write `\sqrt{d_{\mathrm{in}}/d_{\mathrm{out}}}\,\bm{U}\bm{V}^\top`.
- **Counterexample and formalization**:
  - `errata_inverted_muon_scaling_not_unit_ball` (`MOGAOptimizer.lean`) constructs a `1 × 2` matrix
    `G : Matrix (Fin 1) (Fin 2) ℝ` for which `√(2 / 1) • G.polarFactor` has
    `meanOpNorm 2 2 = 2 > 1`.
  - `mogaMuonDir` (`MOGAOptimizer.lean`) uses `√(dOut / dIn) • G.polarFactor` and satisfies
    unit-ball membership (`meanOpNorm_two_two_neg_mogaMuonDir_le`), steepest-descent optimality
    (`neg_mogaMuonDir_steepest_descent`), and square-layer coincidence with `G.polarFactor`
    (`mogaMuonDir_square_eq_polarFactor`).

---

### 5. Inequality Direction Comparing `(2, mean) → (2, mean)` and `(1, mean) → ∞`

- **Source location**: Section 2.4 (`template.tex:2841–2843`).
- **Statement note**: When explaining why the `(1,\mathrm{mean})\to\infty` update
  `-(1/d_{\mathrm{in}})\,\mathrm{sign}(\bm{G})` automatically satisfies the spectral condition
  `\|\bm{D}\|_{(2,\mathrm{mean})\to(2,\mathrm{mean})} \le 1`, `template.tex:2841` writes
  `\|\bm{D}\|_{(1,\mathrm{mean})\to\infty} \le \|\bm{D}\|_{(2,\mathrm{mean})\to(2,\mathrm{mean})}`
  with the inequality sign reversed relative to the required domination
  `\|\bm{D}\|_{(2,\mathrm{mean})\to(2,\mathrm{mean})} \le \|\bm{D}\|_{(1,\mathrm{mean})\to\infty}`.
- **Counterexample and formalization**:
  - `errata_meanOpNorm_one_top_not_le_two_two` (`Errata.lean`) shows on the `2 × 2` identity matrix
    `I₂` that `meanOpNorm 2 2 I₂ = 1` while `meanOpNorm 1 ⊤ I₂ = 2`.
  - `meanOpNorm_two_two_le_one_top` (`OperatorNorms.lean`) proves
    `meanOpNorm 2 2 D ≤ meanOpNorm 1 ⊤ D`, from which `mogaSignDir_satisfies_spectral_condition`
    (`MOGAOptimizer.lean`) deduces `meanOpNorm 2 2 (-mogaSignDir G) ≤ 1`.

---

### 6. Equality at `(p, q) = (2, 2)` in the Row vs. Column Weight-Scale Exponent Comparison

- **Source location**: Section 5.2 (`template.tex:3868–3870` and `template.tex:3913`).
- **Statement note**: Comparing square-matrix weight scales `O(w^{-1/p})` (row normalization) and
  `O(w^{-(q-1)/q})` (column normalization) across the width-independent smoothness regime
  `p \ge 2, q \ge 2`, `template.tex:3869` and `3913` write the strict inequality
  `1/p \le 1/2 < (q-1)/q`. At the boundary point `p = q = 2`, both exponents equal `1/2`.
- **Counterexample and formalization**:
  - `errata_row_col_exponent_boundary_eq` (`Errata.lean`) verifies `1 / p = (q - 1) / q = 1 / 2` at
    `p = q = 2`.
  - `row_vs_col_exponent_le`, `row_vs_col_exponent_lt_iff`, `col_scale_le_row_scale`, and
    `col_scale_lt_row_scale` (`TransformerAndTradeoff.lean`) prove non-strict inequality across all
    `p \ge 2, q \ge 2` and characterize strict inequality by `p > 2 \lor q > 2`.

## Source & Attribution

- **Title**: *On the Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization and Hyperparameter Transfer*
- **Author(s)**: Ruihan Xu, Jiajin Li, Yiping Lu
- **Copyright**: Copyright © 2026 Ruihan Xu, Jiajin Li, Yiping Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09952 (`arXiv:2603.09952v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, standing assumptions, lemmas, facts, propositions, theorems,
corollaries, algorithmic steepest-descent steps, Transformer width-scaling bounds (Section 3), and
norm-selection / excess-risk / weight-scale trade-off results (Section 5.2) in `arXiv:2603.09952v1`
are proved inside `namespace Papers.arxiv_2603_09952` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture
hypotheses.

- **Empirical scope boundary**: Section 4 (`Experiments`, Figures 3–5) reports empirical GPT-2 and
  LLaMA language-model training runs and hyperparameter sweeps rather than mathematical claims, and
  is outside formalization scope. The conceptual diagrams in Figure 1
  (chaining layerwise mean-normalized operator bounds) and Figure 2
  (one-hot `1 → (q, mean)` token-embedding geometry alongside empirical comparison curves) have
  their mathematical content formalized in `WidthLipschitz.lean` and `TransformerAndTradeoff.lean`.
- **Statement discrepancies**: Minor statement discrepancies in `arXiv:2603.09952v1` (sign and
  `q = 1` conventions in row/column normalization, explicit `σ(0) = 0` / `|σ(0)|` dependence,
  `‖x‖₁` vs. `‖x‖₂` input-dimension scaling under `‖W₁‖_{1 → (q, mean)}`, non-square Muon aspect
  ratio `√(d_out / d_in)`, and two reversal/boundary inequalities in discussion text) are documented
  with counterexamples and adjusted formulations in `## Formalization Notes` and `Errata.lean`.

## Module Map

### Shared `PaperLib` Foundations

- `PaperLib/Optimization/FirstOrder/BanachSmoothness.lean`: Reusable Banach-space Fréchet
  `L`-smoothness (`Optimization.IsLSmoothOn`), directional first-derivative Lipschitz criterion
  (`Optimization.norm_sub_le_of_directional_fderiv_le`), directional second-derivative smoothness
  criterion (`Optimization.isLSmoothOn_of_directional_hessian_le`), and quadratic steepest-descent
  step bounds (`Optimization.steepestDescent_step_le_of_isLSmoothOn`,
  `Optimization.optimal_steepestDescent_step_le_of_isLSmoothOn`).
- `PaperLib/Analysis/GibbsMeasuresAs/LogSumExp.lean`: Canonical finite-index softmax weights
  (`Finset.softmax`) reused for single-head scaled dot-product attention.
- `PaperLib/Analysis/CalculusOfVariations/RankOneConvex.lean`,
  `PaperLib/Analysis/Matrix/CompactSVD.lean`, and
  `PaperLib/Analysis/MatrixSign/PolarFactor.lean`: Canonical Frobenius inner product
  (`Matrix.frobInner`), compact singular value decomposition (`Matrix.CompactSVD`), and matrix
  polar factor (`Matrix.polarFactor`) reused for `2 → 2` Muon steepest descent.

### Paper Modules (`Papers/arxiv_2603_09952/`, exported by `Papers/arxiv_2603_09952.lean`)

| Module | Main Lean Declarations | Source Correspondence (`template.tex`) |
|:--- |:--- |:--- |
| `MeanNorms.lean` | `MeanLp`, `toMeanLp`, `norm_toMeanLp_mono`, `norm_toMeanLp_le_rpow_mul`, `norm_toMeanLp_mul_le`, `abs_sum_mul_le_meanLp` | `(p, mean)` vector norms; Fact 2 (monotonicity of `(p, mean)` norms); Appendix A Lemmas 3, 4, and 5 |
| `OperatorNorms.lean` | `opNorm`, `meanOpNorm`, `lpToMeanOpNorm`, `opNorm_id_eq_rpow`, `meanOpNorm_id_eq_one`, `meanOpNorm_mono_left_right`, `meanOpNorm_two_two_le_one_top`, `meanOpNorm_diagonal_eq_top` | Definition 1, steepest-descent pairing (Eq. (1), `Matrix.frobInner`), mean-normalized matrix operator norms |
| `SignAndMuon.lean` | `signEntrywise`, `opNorm_one_top_eq_sup`, `signEntrywise_steepest_descent`, `rmspropStep`, `tendsto_rmspropStep`, `svd_mul_transpose_steepest_descent`, `neg_polarFactor_steepest_descent` | Fact 1, Remark 1, `2 → 2` SVD (`U * Vᵀ`) and `Matrix.polarFactor` Muon steepest descent |
| `RowColNorm.lean` | `opNorm_one_q_eq_sup`, `opNorm_p_top_eq_sup`, `colnorm`, `colnorm_steepest_ascent`, `neg_colnorm_steepest_descent`, `rownorm`, `rownorm_steepest_ascent`, `neg_rownorm_steepest_descent` | Proposition 1 (`1 → q` column normalization and `p → ∞` row normalization) |
| `NeuralNet.lean` | `HasBoundedActivationDeriv`, `HasBoundedLossDeriv`, `NetWeights`, `weightBall`, `evalNet`, `netLoss`, `contDiff_netLoss`, `fderiv_netLoss_apply`, `fderiv2_netLoss_apply` | Definition 2, Assumptions 1 & 2, parameter ball `Ω_C`, Fréchet recursions |
| `WidthLipschitz.lean` | `abs_sub_le_of_directional_fderiv_le_on_weightBall`, `norm_toMeanLp_iteratedMulVec_le_pow`, `lipConstDimFree`, `lipConstHiddenFree`, `netLoss_lipschitz_dimFree`, `netLoss_lipschitz_hiddenWidthFree`, `norm_weightDecay_iter_le` | Lemma 1, norm compatibility condition, Theorem 1, weight-decay ball remark |
| `WidthSmoothness.lean` | `isLSmoothOn_weightBall_of_directional_hessian_bound`, `smoothWidthExp`, `isLSmoothOn_netLoss_dimFree`, `isLSmoothOn_netLoss_hiddenWidthFree`, `isLSmoothOn_netLoss_widthIndependent_of_two_mul_le`, `isLSmoothOn_netLoss_muon_sqrt_width`, `netLoss_optimal_steepestDescent_decrease` | Lemma 2, `L`-smoothness definition, Theorem 2, Section 2.3 (`2p ≤ q` and Muon `O(√w)` remarks) |
| `MOGAOptimizer.lean` | `meanOpNorm_eq_rpow_mul_opNorm`, `mogaColDir`, `mogaRowDir`, `mogaSignDir`, `mogaMuonDir`, `mogaEMA`, `mogaLookahead`, `netSteepestRowDir`, `mogaRowTrajectory`, `rankOneRow3`, `meanOpNorm_two_two_rankOneRow3` | Fact 3, MOGA scaled-normalization algorithm, Muon learning-rate remark, rank-one spectral separation |
| `TransformerAndTradeoff.lean` | `embedScaledColDir`, `layerNorm_diagonal_steepest_descent`, `scaledAttentionHead`, `abs_attentionLogit_rowNorm_le`, `abs_attentionLogit_colNorm_le`, `netHypothesisClass`, `excess_risk_le_sInf_displayed`, `IsStrongerNorm`, `isLSmoothOn_comp_of_isStrongerNorm`, `col_scale_lt_row_scale` | Section 3 (Transformer adaptation) and Section 5.2 (excess-risk decomposition, stronger norms, and row/column weight-scale comparison) |
| `Errata.lean` | `errata_colnorm_not_minimizer`, `colnormOneDir_steepest_descent`, `errata_uncentered_activation_not_uniformly_lipschitz`, `errata_uncentered_activation_not_uniformly_smooth`, `errata_l2_input_not_inputDim_free_lipschitz`, `errata_l2_input_not_inputDim_free_smooth`, `errata_meanOpNorm_one_top_not_le_two_two`, `errata_row_col_exponent_boundary_eq` | Counterexamples and boundary repairs documented in `## Formalization Notes` |
