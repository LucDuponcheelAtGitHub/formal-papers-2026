# Completely Positive and Trace Preserving Schemes with Tensor Train Compression for the Lindblad Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Peter DelMastro, Daniel Appelö, and Yingda Cheng**, *Completely Positive and Trace Preserving Schemes with Tensor Train Compression for the Lindblad Equation* (`arXiv:2605.01494v1`, <https://arxiv.org/abs/2605.01494>).

## Scope & Verification

All definitions, algorithms, intermediate lemmas, error bounds, and theorems in this formalization reside in `namespace Papers.arxiv_2605_01494` (exported via `Papers/arxiv_2605_01494.lean`) and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars or unproved conjecture hypotheses.

The formalization covers every mathematical definition, tensor-train/MPO construction, low-rank CPTP Runge–Kutta time-integrator, rank-truncation and randomized/adaptive rounding error bound, operator-splitting/TEBD derivation, and quantum model in the compiled manuscript (`main.tex`, Sections 1–6) and supplement (`supplement.tex`, Appendices A–E). Numerical timing curves, memory-heatmap plots, and empirical B-spline trajectory plots in Section 6 are represented by their underlying mathematical Hamiltonians, Lindblad jump operators, TEBD MPO factorizations, observable identities, storage-complexity bounds, and exact multi-site circuit state transformations. Five statement discrepancies in `arXiv:2605.01494v1` are documented with compiling counterexamples under standing assumptions and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Sections (`arXiv:2605.01494v1`) | Principal Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2605_01494/TensorTrainMPO.lean` | Secs. 1, 2, 4.1, 4.4, 4.6 | Composite state space `MultiIndex`, two-level TT density-matrix factors (`TTFactorMatrix`), storage counts, sequential transfer-matrix inner products (`ttInnerSeq`), MPO algebra built on `TensorTrain.TTOperator` (`ttOperatorOfSiteOps`, `ttOperator_eval_applyTT_mulVec`, `ttOperator_eval_comp_matrix`), single-site jump blocks, mixed-canonical center-core norm equality, shared-core inner-product trace localization, and $2\times$-bond linear combinations. |
| `Papers/arxiv_2605_01494/RankTruncation.lean` | Secs. 3, 4.2, 4.3, 4.6 | Gram eigendecomposition $X^\dagger X = V \Sigma^2 V^\dagger$, exact Frobenius tail formula vs. trace-norm upper bound, sharp outer-product perturbation bounds (Eqs. (4.3)–(4.4)), full-column-rank and right-singular-frame Kraus complete positivity (`svdTruncKrausOp`), and minimal SVD rank selector (`svdTruncRank`). |
| `Papers/arxiv_2605_01494/OperatorSplitting.lean` | Sec. 4.5, Apps. B, E | Iterative and compressed Taylor-series flow propagators (`compressedTaylorIter`), commuting-family matrix-exponential factorization, and explicit $O(\lvert h\rvert^3)$ local error bounds for symmetric $P$-stage (`symmetricSplittingFlow`) and nested Strang (`nestedStrangFlow`) operator splitting. |
| `Papers/arxiv_2605_01494/AdaptiveRounding.lean` | Sec. 5, Alg. 5.1, App. A | Column-norm screening (`screenedCols`, `normScreenRank`), residual error-budget partitioning, shared-sketching contraction linearity (`sum_sketchOverlap_eq_inner_exactSVDFactor`), exact (`quadTolExact`) vs. squared-budget (`quadTolPaperSq`) quadratic perturbation thresholds, sum- and column-level adaptive TT-SVD tolerances, and end-to-end `TT-Compress` guarantees. |
| `Papers/arxiv_2605_01494/QuantumModels.lean` | App. B, Secs. 6.1, 6.2 | Nearest-neighbor two-site TEBD MPOs (`twoSiteGateMPO`), dissipative spin-1/2 XX Heisenberg chain with pure dark stationary state (`gklsGenerator_heisenbergXX_allSpinDownFactor`) and 64-qubit storage bound, and the 25-qubit heavy-hex Jaynes–Cummings + SWAP cancellation circuit (`schrodingerFlow_swapControl_add_jaynesCummingsPair`, `heavyHexCircuit_five_layers`). |
| `Papers/arxiv_2605_01494/QuditResonatorOps.lean` | Sec. 6.3, App. E | Truncated bosonic lowering operators (reusing `QuantumInformation.bosonAnnihilate`, `bosonNumber`, `bosonSelfKerr`), rotating-frame Kerr device and midpoint-sampled control Hamiltonians, single-site jump operators, and three-site embedding/commutativity algebra (`adjTripleMatrix`, `commute_quditResCrossKerrBlock_of_dist`). |
| `Papers/arxiv_2605_01494/QuditResonator.lean` | Sec. 6.3, App. E | Three-sector TEBD drift factorization (`schrodingerFlow_quditResDriftSector1/2`), repaired Eqs. (E.5)–(E.7) drift decomposition (`quditResDriftSector1Repaired_add_sector2Repaired_eq`) and counterexample, nested Strang chain bound (`quditResChain_nestedStrang_error_le`), rank-1 control `TTOperator` sandwiches (`eval_controlFlowMPO_sandwich`), expected energy levels, and simultaneous 11-site `CNOT` action on $4^6 \cdot 10^5$ basis states (`quditResChain_cnot_mulVec`). |
| `Papers/arxiv_2605_01494/KrausIsKingCore.lean` | Secs. 1, 3 | Born probabilities (`bornProb`), pure vs. mixed density states, closed-system Schrödinger equivalence (`closedSystem_pureState_lindblad_equiv`), effective-Hamiltonian GKLS splitting (`gklsGenerator_eq_effective_add_jump`), dissipative trace contraction, $s$-stage Kraus-is-King factor-to-density identities, complete positivity, and `NumericalAnalysis.explicitMidpointTableau` (`explicitMidpointTableau_nonneg`). |
| `Papers/arxiv_2605_01494/KrausIsKingScheme.lean` | Secs. 3, 4.1, 4.4.3 | First- and second-order local consistency (`kikDensityStep_local_order_two`), hierarchical jump compression (`ttJumpCompressAll`, `frobenius_norm_ttJumpCompressAll_le`), 1-stage `ttKikStep`, and general $s$-stage `Algorithm 4.1` factor-matrix constructions (`alg41StageFactor`, `alg41FinalFactor`, `alg41FinalDensityNormalized_isDensityMatrix`, `alg41_exact_eq_kikDensityStep`). |
| `Papers/arxiv_2605_01494/KrausIsKingAnalysis.lean` | Secs. 4.1, 6.1 | Stagewise and end-to-end discrete Grönwall Frobenius error bounds for `Algorithm 4.1` (`alg41_stage_error_le`, `alg41_final_error_le`, `alg41_budget_step_error_le`), literal line 408 stage-jump indexing counterexample (`alg41Literal_ssprk3_ne_kikDensityStep`, `alg41Literal_eq_kikDensityStep_twoStage`), and 2-qubit dissipative XX Heisenberg witnesses (`heisenberg2_alg41_midpoint_witness`, `heisenberg2_kik_euler_witness`, `heisenberg2_kik_midpoint_witness`). |

## Source & Attribution

- **Original title**: *Completely Positive and Trace Preserving Schemes with Tensor Train Compression for the Lindblad Equation*
- **Original authors / creators**: Peter DelMastro, Daniel Appelö, and Yingda Cheng
- **Copyright notice**: Copyright © 2026 Peter DelMastro, Daniel Appelö, and Yingda Cheng.
- **Source**: <https://arxiv.org/abs/2605.01494> (`arXiv:2605.01494v1`, posted May 2, 2026; primary class `math.NA`).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed <https://creativecommons.org/licenses/by/4.0/>, full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of warranties**: The original work is licensed "as-is" without warranties or conditions of any kind; see `CC BY 4.0` Section 5 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / modification notice**: This directory and `Papers/arxiv_2605_01494.lean` constitute an adapted work (AI-generated Lean 4 formalization and accompanying documentation) derived from the `arXiv:2605.01494v1` LaTeX source in `arXiv:2605.01494`. Mathematical definitions, algorithms, derivations, and theorem statements from the preprint have been translated into and formally proved in Lean 4, with mathematical statement repairs documented in [Formalization Notes](#formalization-notes).
- **Non-endorsement**: Nothing in this formalization implies endorsement by, or affiliation with, the original authors.

## Formalization Notes

- **Title**: *Completely Positive and Trace Preserving Schemes with Tensor Train Compression for the Lindblad Equation*
- **Authors**: Peter DelMastro, Daniel Appelö, and Yingda Cheng
- **Source version**: `arXiv:2605.01494v1` (<https://arxiv.org/abs/2605.01494>)

The notes below record five mathematical statement discrepancies encountered while formalizing the compiled LaTeX source (`main.tex` and `supplement.tex`) of `arXiv:2605.01494v1`, together with compiling counterexamples under the paper's standing assumptions and the corresponding repaired theorems in `namespace Papers.arxiv_2605_01494`.

---

### 1. Section 3, Eq. (3.6) (`main.tex`, line 322): Frobenius Norm vs. Sum of Squared Singular Values

### Source statement
Given an SVD $X = (Q U) \Sigma V^\dagger$ of a factor matrix $X \in \mathbb{C}^{N \times r}$ of $\rho = X X^\dagger$ and its rank-$\tilde{r}$ truncation $\tilde{X} = Q U(:, :\tilde{r}) \Sigma(:\tilde{r}, :\tilde{r}) = X V_{\tilde{r}}$, Section 3, Eq. (3.6) writes
$$\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F = \sum_{i = \tilde{r} + 1}^{r} \sigma_i^2 \le \tau.$$

### Discrepancy and resolution
Because the singular values of the Hermitian remainder $X X^\dagger - \tilde{X}\tilde{X}^\dagger$ are $\sigma_{\tilde{r}+1}^2, \dots, \sigma_r^2$, the sum $\sum_{i = \tilde{r}+1}^r \sigma_i^2$ is the trace (nuclear) norm of $X X^\dagger - \tilde{X}\tilde{X}^\dagger$, whereas its Frobenius norm equals $\bigl(\sum_{i = \tilde{r}+1}^r \sigma_i^4\bigr)^{1/2}$. Whenever at least two discarded singular values are strictly positive, $\bigl(\sum_{i > \tilde{r}} \sigma_i^4\bigr)^{1/2} < \sum_{i > \tilde{r}} \sigma_i^2$ (consistent with Section 4.2, Eq. (4.4), which uses $\sum_{i > r} \sigma_i^2$ as an upper bound).

- **Counterexamples** (`Papers/arxiv_2605_01494/RankTruncation.lean`):
  - `Papers.arxiv_2605_01494.frobenius_norm_sub_exactSVDFactor_ne_sum_sq_fin_two`: a $2 \times 2$ factor matrix $X$ of a unit-trace positive-semidefinite density matrix $\rho = X X^\dagger$ ($\mathrm{Tr}(\rho) = 1$) with two positive singular values at $\tilde{r} = 0$, where $\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F \ne \sum_{i > \tilde{r}} \sigma_i^2$.
  - `Papers.arxiv_2605_01494.frobenius_norm_sub_exactSVDFactor_ne_sum_sq_fin_three_rank_one`: a $3 \times 3$ factor matrix $X$ of a unit-trace positive-semidefinite density matrix with positive retained rank $\tilde{r} = 1 < r = 3$ and two positive discarded singular values, exhibiting strict inequality.
- **Repaired theorems** (`Papers/arxiv_2605_01494/RankTruncation.lean`):
  - `Papers.arxiv_2605_01494.frobenius_norm_sub_exactSVDFactor_eq`: proves the exact identity $\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F = \sqrt{\sum_{i \ge \tilde{r}} \sigma_i^4}$.
  - `Papers.arxiv_2605_01494.frobenius_norm_sub_exactSVDFactor_le_sum_sq`: proves the universal upper bound $\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F \le \sum_{i \ge \tilde{r}} \sigma_i^2$, so selecting $\tilde{r}$ via $\sum_{i > \tilde{r}} \sigma_i^2 \le \tau$ (`svdTruncRank`) remains a valid conservative truncation criterion.

---

### 2. Section 4.3, Eqs. (4.5)–(4.6) (`main.tex`, lines 476–505): Pseudoinverse Kraus Operator on Rank-Deficient Factor Matrices

### Source statement
To express low-rank truncation $\rho = X X^\dagger \mapsto \tilde{\rho} = \tilde{X}\tilde{X}^\dagger$ ($\tilde{X} \in \mathbb{C}^{N \times r}$, $X \in \mathbb{C}^{N \times R}$, $r \le R$) in Choi–Kraus form $\mathcal{G}(\rho) = G \rho G^\dagger$, Section 4.3 defines $D = [I_r, 0] \in \mathbb{R}^{r \times R}$ and $G = \tilde{X} D X^+$ (where $X^+$ is the Moore–Penrose pseudoinverse of $X$) and writes
$$G \rho G^\dagger = (\tilde{X} D X^+) X X^\dagger (\tilde{X} D X^+)^\dagger = (\tilde{X} D)(X^\dagger (X^+)^\dagger) = \tilde{X} D D^\dagger \tilde{X}^\dagger = \tilde{X}\tilde{X}^\dagger.$$

### Discrepancy and resolution
The step $(\tilde{X} D X^+) X = \tilde{X} D$ relies on $X^+ X = I_R$, which holds when $X$ has full column rank ($\mathrm{rank}(X) = R$). For intermediate stage matrices $X = [U^i, Y^{i,1}, \dots, Y^{i,i-1}] \in \mathbb{C}^{N \times R}$ formed during Runge–Kutta stepping or jump application, $X$ can have linearly dependent columns or $R > N$. When $\mathrm{rank}(X) < R$, $X^+ X = V \mathrm{diag}(\mathbf{1}_{\sigma_k > 0}) V^\dagger$ is a proper orthogonal projection in the right-singular basis $V$, so $D X^+ X$ need not equal $D$; inserting $V^\dagger$ before $D$, i.e. $G_{\mathrm{SVD}} = \tilde{X} D V^\dagger X^+$, projects onto the $r$ retained singular directions and restores $G_{\mathrm{SVD}} (X X^\dagger) G_{\mathrm{SVD}}^\dagger = \tilde{X}\tilde{X}^\dagger$ whenever the $r$ retained singular values are positive.

- **Counterexample** (`Papers/arxiv_2605_01494/RankTruncation.lean`):
  - `Papers.arxiv_2605_01494.singleKrausMap_rawTruncKrausOp_ne_fin_two`: constructs a $2 \times 2$ rank-1 factor matrix $X$ of a unit-trace pure density matrix $\rho = X X^\dagger$ ($\mathrm{Tr}(\rho) = 1$, $\sigma_1 = 1 > 0$, $\sigma_2 = 0$) and target rank $r = 1$ for which $G = \tilde{X} D X^+$ satisfies $G (X X^\dagger) G^\dagger \ne \tilde{X}\tilde{X}^\dagger$.
- **Repaired theorems** (`Papers/arxiv_2605_01494/RankTruncation.lean`):
  - `Papers.arxiv_2605_01494.singleKrausMap_rawTruncKrausOp`: proves $G (X X^\dagger) G^\dagger = \tilde{X}\tilde{X}^\dagger$ for $G = \tilde{X} D X^+$ when $X$ has injective column map (`Function.Injective X.mulVecLin`).
  - `Papers.arxiv_2605_01494.singleKrausMap_svdTruncKrausOp`: proves that $G_{\mathrm{SVD}} = \tilde{X} D V^\dagger X^+$ is completely positive and satisfies $G_{\mathrm{SVD}} (X X^\dagger) G_{\mathrm{SVD}}^\dagger = \tilde{X}\tilde{X}^\dagger$ for arbitrary $X \in \mathbb{C}^{N \times R}$ (without column-rank restrictions) whenever $\sigma_i > 0$ for all $i < r$ (verified automatically for $r = \mathrm{svdTruncRank}$ in `singleKrausMap_svdTruncKrausOp_at_svdTruncRank`).

---

### 3. Section 5.3, Eq. (5.3), Algorithm 5.1 (procedure line 19), and Appendix A, Eqs. (A.6), (A.7), (A.10): Squared vs. Linear Budget Under the Quadratic Radical

### Source statement
From Eq. (4.4), bounding the TT linear-combination perturbation of column $i$ by $\beta_i$ (e.g. $\beta_i = \tau_{\mathrm{TT}} / r$) requires $\|e_i\|_2^2 + 2 \sigma_i \|e_i\|_2 \le \beta_i$. Section 5.3, Eq. (5.3) (`main.tex`, lines 683–685), Algorithm 5.1, procedure line 19 (`main.tex`, line 737), and Appendix A, Eqs. (A.6), (A.7), and (A.10) (`supplement.tex`, lines 34–37, 39–42, 56–58) write the resulting column / step threshold with a squared budget $(\tau_{\mathrm{TT}}/r)^2$ (or $\beta_i^2$) inside the square root, e.g.
$$\varepsilon_i = -\sigma_i + \sqrt{\sigma_i^2 + (\tau_{\mathrm{TT}}/r)^2},$$
whereas Algorithm A.1, procedure line 5 (`supplement.tex`, line 82) writes the linear term $\tau_{\mathrm{TT}}/r$ inside the square root.

### Discrepancy and resolution
For $\sigma_i \ge 0$, $\beta_i \ge 0$, and $\|e_i\|_2 \ge 0$, completing the square $(\|e_i\|_2 + \sigma_i)^2 \le \sigma_i^2 + \beta_i$ shows that $\|e_i\|_2^2 + 2\sigma_i \|e_i\|_2 \le \beta_i$ is equivalent to $\|e_i\|_2 \le -\sigma_i + \sqrt{\sigma_i^2 + \beta_i}$ (linear in $\beta_i$, matching Algorithm A.1, procedure line 5). When $0 \le \tau_{\mathrm{TT}}/r \le 1$, $(\tau_{\mathrm{TT}}/r)^2 \le \tau_{\mathrm{TT}}/r$, so the squared-budget formula is a conservative sufficient condition (strictly smaller than the exact root for $0 < \tau_{\mathrm{TT}}/r < 1$); however, when $\tau_{\mathrm{TT}}/r > 1$, $(\tau_{\mathrm{TT}}/r)^2 > \tau_{\mathrm{TT}}/r$, so the squared-budget formula exceeds the exact root and permits perturbations violating $\|e_i\|_2^2 + 2\sigma_i \|e_i\|_2 \le \tau_{\mathrm{TT}}/r$ and $\|\rho - \tilde{\rho}\|_F \le \tau$.

- **Counterexamples** (`Papers/arxiv_2605_01494/AdaptiveRounding.lean`):
  - `Papers.arxiv_2605_01494.quadTolPaperSq_large_tol_counterexample_fin_two`: constructs a unit-trace rank-1 pure density matrix $\rho = X X^\dagger$ on $\mathbb{C}^2$ ($r = 1$, $\sigma_1 = 1$) and tolerance $\tau_{\mathrm{TT}} > 1$ together with a perturbed factor $\tilde{X}$ satisfying $\|e_1\|_2 \le -\sigma_1 + \sqrt{\sigma_1^2 + (\tau_{\mathrm{TT}}/r)^2}$ for which $\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F > \tau_{\mathrm{TT}}$.
  - `Papers.arxiv_2605_01494.quadTolPaperSq_small_tol_not_iff`: exhibits $\sigma > 0$ and $0 < \tau_{\mathrm{TT}}/r < 1$ where $\|e\|_2^2 + 2\sigma \|e\|_2 \le \tau_{\mathrm{TT}}/r$ holds while $\|e\|_2 > -\sigma + \sqrt{\sigma^2 + (\tau_{\mathrm{TT}}/r)^2}$.
- **Repaired theorems** (`Papers/arxiv_2605_01494/AdaptiveRounding.lean`):
  - `Papers.arxiv_2605_01494.quad_le_iff_le_quadTolExact`: proves the exact equivalence $\|e\|_2^2 + 2\sigma \|e\|_2 \le \beta \iff \|e\|_2 \le -\sigma + \sqrt{\sigma^2 + \beta}$ (`quadTolExact`) for all $\sigma, \beta, \|e\|_2 \ge 0$, which underpins `quadCoreTol`, `constSumStepTolExact`, `adaptiveSumTol`, `adaptiveColTol`, `ttCompress_end_to_end_guarantee`, and `ttCompress_randomized_sweep_guarantee`.
  - `Papers.arxiv_2605_01494.quad_le_div_of_le_quadTolPaperSq`: proves that the squared-budget expression `quadTolPaperSq` remains a valid sufficient bound in the small-tolerance regime $0 \le \tau_{\mathrm{TT}}/r \le 1$.

---

### 4. Appendix E, Eqs. (E.5)–(E.7) (`supplement.tex`, lines 254–259): Missing Middle-Resonator Self-Kerr Terms in the Two-Sector Drift Partition

### Source statement
For a $d$-site alternating qudit-resonator chain with rotating-frame resonance ($\omega_q^{\mathrm{rot}} = \omega_q$), the drift Hamiltonian of Eq. (E.1) (`supplement.tex`, line 228) is $H_d = -\frac{1}{2}\sum_{q=1}^d \xi_q (a_q^\dagger)^2 a_q^2 - \sum_{\langle p, q\rangle} \xi_{pq} a_p^\dagger a_p a_q^\dagger a_q$. Partitioning the three-site triples $(2r - 1, 2r, 2r + 1)$ into even and odd $r$, Eqs. (E.5)–(E.7) (`supplement.tex`, lines 254–259) write
$$H_d = H_1 + H_2, \qquad H_1 = \sum_{r \equiv 0 \bmod 2} H_{CK}^{(r)}, \qquad H_2 = \sum_{r \equiv 1 \bmod 2} \bigl(H_{SK}^{(r)} + H_{CK}^{(r)}\bigr).$$

### Discrepancy and resolution
For the $d = 11$ qudit-resonator chain ($r \in \{1, 2, 3, 4, 5\}$ in 1-based indexing), the odd-$r$ triples $\{1, 2, 3\}$, $\{5, 6, 7\}$, and $\{9, 10, 11\}$ cover all six qudit sites $\{1, 3, 5, 7, 9, 11\}$ and resonators $\{2, 6, 10\}$, leaving the middle resonators $q = 4$ and $q = 8$ of the even-$r$ triples $r = 2, 4$ uncovered by $H_2$, while $H_1$ includes only cross-Kerr terms $H_{CK}^{(r)}$ and no self-Kerr terms. Hence $H_1 + H_2 \ne H_d$ whenever $\xi_4 \ne 0$ or $\xi_8 \ne 0$ (and similarly if shifted naively to 0-based parity without swapping parities, which omits boundary site $q = 1$). Adding the single middle-resonator self-Kerr operator $-\frac{\xi_{2r}}{2} (a_{2r}^\dagger)^2 a_{2r}^2$ (`quditResMidSelfKerrBlock`, acting on 0-based site $2r + 1$ for odd 0-based triples) to $H_1$ keeps all triples within $H_1$ pairwise disjoint and commuting while restoring $H_1 + H_2 = H_d$ for every chain length $d = 4k + 3$.

- **Counterexample** (`Papers/arxiv_2605_01494/QuditResonator.lean`):
  - `Papers.arxiv_2605_01494.quditResDriftSector1Paper_add_sector2Paper_ne_deviceHamiltonian`: proves on the $d = 11$ chain (`quditResChainDims`) that whenever $\xi_4 \ne 0$ (0-based index `3`) the literal 1-based sum `quditResDriftSector1Paper + quditResDriftSector2Paper` differs strictly from `quditResDeviceHamiltonian` under $\omega^{\mathrm{rot}} = \omega$ (and similarly for 0-based unswapped parity `quditResDriftSector1 + quditResDriftSector2` whenever $\xi_1 \ne 0$).
- **Repaired theorems** (`Papers/arxiv_2605_01494/QuditResonator.lean`):
  - `Papers.arxiv_2605_01494.quditResDriftSector1Repaired_add_sector2Repaired_eq`: proves `quditResDriftSector1Repaired + quditResDriftSector2Repaired = quditResDeviceHamiltonian` for every $d = 4k + 3$ ($k = 2$ gives $d = 11$).
  - `Papers.arxiv_2605_01494.schrodingerFlow_quditResDriftSector1Repaired` and `Papers.arxiv_2605_01494.schrodingerFlow_quditResDriftSector2Repaired`: prove the commuting product-exponential factorizations of both repaired sectors.

---

### 5. Section 4.1, Algorithm 4.1 (`main.tex`, lines 408–420): Stage-Jump Indexing Shift for Multi-Stage Schemes ($s \ge 3$)

### Source statement
In the `for i = 1, ..., s` loop of Algorithm 4.1 (`main.tex`, lines 405–413), line 408 assigns
$$W^i = \texttt{TT-Compress-L}([L_1 V^{i-1}, \dots, L_P V^{i-1}], \tau),$$
line 410 forms $Y^{i,j}$ from $W^j$, and in the final combination (`main.tex`, lines 417–422), line 418 sets $W^s = \texttt{TT-Compress-L}([L_1 V^s, \dots, L_P V^s], \tau)$ while line 420 loops $Y^i$ ($i = 1, \dots, s$) over $W^i$.

### Discrepancy and resolution
Comparing with Algorithm 3.1 (`main.tex`, lines 265–290), stage $i$ (`1 <= i <= s`) needs $W^{i-1} \approx L V^{i-1}$ inside the inner sum over $j = 1, \dots, i - 1$, and the final step needs $W^i \approx L V^i$ for every $i = 1, \dots, s$. Writing $W^i$ instead of $W^{i-1}$ at line 408 shifts $W^1, \dots, W^{s-1}$ back by one stage so they remain approximations of $L V^0, \dots, L V^{s-2}$ (only $W^s$ is overwritten at line 418), while indexing $W^{i-1} \approx L V^{i-1}$ at line 408 (with stage index $0, \dots, s - 1$ for $V^0, \dots, V^{s-1}$) keeps every $W^j$ aligned with $L V^j$. For every 2-stage explicit scheme with $c_0 = 0$ and $b_0 = 0$ (including `explicitMidpointTableau` used throughout Section 6), $V^1 = V^0$ renders $W^1$ unchanged and $b_0 = 0$ drops the shifted final term, so the literal and stage-aligned formulations agree identically; for general $s \ge 3$ tableaux, the literal shift produces a wrong final density matrix even when all TT subroutines are exact.

- **Counterexample** (`Papers/arxiv_2605_01494/KrausIsKingAnalysis.lean`):
  - `Papers.arxiv_2605_01494.alg41Literal_ssprk3_ne_kikDensityStep`: proves on the 3-stage explicit positive-coefficient Shu–Osher `ssprk3Tableau` with $H = 0$, single jump $L_0 = I$, $h = 1$, and pure density state $\rho_0 = |0\rangle\langle 0|$ that even exact TT subroutines in literal Algorithm 4.1 (`alg41LiteralFinalFactor`) yield a strictly different final density matrix ($\rho'_{0,0} - \rho^{\mathrm{exact}}_{0,0} = (1 - 2e^{-1})/3 > 0$), whereas stage-aligned `alg41FinalDensity` equals `kikDensityStep`.
- **Repaired theorems** (`Papers/arxiv_2605_01494/KrausIsKingScheme.lean`, `Papers/arxiv_2605_01494/KrausIsKingAnalysis.lean`):
  - `Papers.arxiv_2605_01494.alg41_exact_eq_kikDensityStep` and `Papers.arxiv_2605_01494.alg41_budget_step_error_le`: prove exact agreement with `kikDensityStep` and the end-to-end discrete Grönwall Frobenius error bound $O((1 + C h)^s \tau)$ for general $s$-stage tableaux under stage-aligned indexing.
  - `Papers.arxiv_2605_01494.alg41Literal_eq_kikDensityStep_twoStage`: confirms that every 2-stage scheme with $c_0 = 0$ and $b_0 = 0$ (such as `explicitMidpointTableau`) is unaffected by the indexing shift.
