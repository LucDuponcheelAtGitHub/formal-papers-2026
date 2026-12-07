# Approximate Matrix Multiplication through Joint Leverage Score Sampling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Approximate Matrix Multiplication through Joint Leverage Score Sampling* by Neophytos Charalambides, Mert Pilanci, and Alfred O. Hero III (`arXiv:2610.29466v1`).

## Formalization Notes

- **Paper**: Neophytos Charalambides, Mert Pilanci, and Alfred O. Hero III, *Approximate Matrix Multiplication through Joint Leverage Score Sampling*, `arXiv:2610.29466v1` (`arXiv:2610.29466`, `latex_version.tex`).

The notes below record five mathematical statement discrepancies encountered while formalizing the compiled source `latex_version.tex`. For each item, the Lean development includes both a concrete counterexample on canonical carriers satisfying the paper's standing assumptions and the amended statement proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Extra Leverage-Score Factor in Lemma 10 (Section 2.4, lines 641–681)

- **Source statement**: For $\boldsymbol{A} \in \mathbb{R}^{N \times L}$ and $\boldsymbol{B} \in \mathbb{R}^{N \times M}$ with reduced left orthonormal bases $\boldsymbol{U}_{\boldsymbol{A}}$ and $\boldsymbol{U}_{\boldsymbol{B}}$, Lemma 10 states
  $$\lambda_1(\boldsymbol{\tilde{\Phi}}) \le \max_{l \in \mathbb{N}_N}\{\alpha_l\}\cdot \max_{i \in \mathbb{N}_N}\{\tilde{\ell}_i\} \quad\text{and}\quad \lambda_1(\boldsymbol{\bar{\Phi}}) \le \max_{l \in \mathbb{N}_N}\{1/\alpha_l\}\cdot \max_{i \in \mathbb{N}_N}\{\bar{\ell}_i\},$$
  where $\boldsymbol{\tilde{\Phi}} = \sum_{j=1}^N \alpha_j \tilde{\boldsymbol{u}}_j^\top \tilde{\boldsymbol{u}}_j$ and $\alpha_j = \sqrt{\bar{\ell}_j / \tilde{\ell}_j}$.
- **Note**: In lines 650–653 of `latex_version.tex`, the proof replaces the sum $\boldsymbol{x}^\top \big(\sum_{j=1}^N \tilde{\boldsymbol{u}}_j^\top \tilde{\boldsymbol{u}}_j\big)\boldsymbol{x} = \sum_{j=1}^N \langle \boldsymbol{x}, \tilde{\boldsymbol{u}}_j\rangle^2$ with $\max_{i \in \mathbb{N}_N} \langle \boldsymbol{x}, \tilde{\boldsymbol{u}}_i\rangle^2 = \max_i \tilde{\ell}_i$. Because $\sum_{j=1}^N \tilde{\boldsymbol{u}}_j^\top \tilde{\boldsymbol{u}}_j = \boldsymbol{U}_{\boldsymbol{B}}^\top \boldsymbol{U}_{\boldsymbol{B}} = \boldsymbol{I}_M$, the quadratic form on unit vectors $\boldsymbol{x} \in \mathbb{S}^{M-1}$ equals $1$ rather than $\max_i \tilde{\ell}_i$.
- **Counterexample**: `Papers.arxiv_2610_29466.lem_3_original_counterexample` (`Papers/arxiv_2610_29466/VarianceBounds.lean`) takes $N = 2$, $L = M = 1$, and $\boldsymbol{U}_{\boldsymbol{A}} = \boldsymbol{U}_{\boldsymbol{B}} = [1/\sqrt{2},\, 1/\sqrt{2}]^\top$, which has orthonormal columns and strictly positive row leverage scores $\bar{\ell}_i = \tilde{\ell}_i = 1/2$. Here $\boldsymbol{\tilde{\Phi}} = \boldsymbol{I}_1$ has $\lambda_{\max}(\boldsymbol{\tilde{\Phi}}) = 1$, whereas $(\max_l \alpha_l)(\max_i \tilde{\ell}_i) = 1 \cdot (1/2) = 1/2 < 1$.
- **Formalization**: `Papers.arxiv_2610_29466.lambdaMax_phiTilde_le_sup` and `Papers.arxiv_2610_29466.lambdaMax_phiBar_le_sup` prove the sharp Loewner bounds $\lambda_{\max}(\boldsymbol{\tilde{\Phi}}) \le \max_l \alpha_l$ and $\lambda_{\max}(\boldsymbol{\bar{\Phi}}) \le \max_l \alpha'_l$, complemented by the unconditional trace bounds $\lambda_{\max}(\boldsymbol{\tilde{\Phi}}) \le \tau \le \mu$ and $\lambda_{\max}(\boldsymbol{\bar{\Phi}}) \le \tau \le \mu$ (`lambdaMax_phiTilde_le_tau`, `lambdaMax_phiBar_le_tau`, `lambdaMax_phiTilde_le_muDimBound`, `lambdaMax_phiBar_le_muDimBound`).

---

### 2. Variance-Envelope Condition (Eq. (2.13), Section 2.4, lines 689–694)

- **Source statement**: Lines 691–694 (Eq. (2.13)) assume
  $$\max\!\left\{\max_{l \in \mathbb{N}_N}\{\alpha_l\}\cdot \max_{i \in \mathbb{N}_N}\{\tilde{\ell}_i\},\; \max_{l \in \mathbb{N}_N}\{1/\alpha_l\}\cdot \max_{i \in \mathbb{N}_N}\{\bar{\ell}_i\}\right\} \le \frac{\mu}{\tau}$$
  and assert that this implies $\sigma^2 = \max\{\|\mathbb{E}[\boldsymbol{X}^\top \boldsymbol{X}]\|_2, \|\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\top]\|_2\} \le \mu/\beta + 1$ in the proof of Theorem 11 (line 711).
- **Note**: Because Eq. (2.13) substitutes the unscaled product from Lemma 10, small individual leverage scores $\max_i \tilde{\ell}_i$ and $\max_i \bar{\ell}_i$ can mask large ratios $\alpha_l$, allowing $\sigma^2$ to exceed $\mu/\beta + 1$ even at $\beta = 1$.
- **Counterexample**: `Papers.arxiv_2610_29466.ass_variance_original_counterexample` (`Papers/arxiv_2610_29466/GuaranteesCounterexamples.lean`) constructs $32 \times 4$ orthonormal-column block-Walsh matrices $(\boldsymbol{U}_{\boldsymbol{A}}, \boldsymbol{U}_{\boldsymbol{B}})$ ($N = 32 > L = M = 4$) with strictly positive leverage scores on every row, satisfying the displayed inequality Eq. (2.13) ($4/5 \le 10/9 = \mu/\tau$), while under exact joint-leverage sampling ($\beta = 1$) the second-moment norm satisfies $\|\mathbb{E}[\boldsymbol{X}^\top \boldsymbol{X}]\|_2 \ge 144/25 = 5.76 > 5 = \mu/\beta + 1$.
- **Formalization**: `Papers.arxiv_2610_29466.assVariance` (`Papers/arxiv_2610_29466/ApproximationGuarantees.lean`) states the repaired ratio envelope $\max\{\max_l \alpha_l, \max_l \alpha'_l\} \le \mu/\tau$, under which `lem_variance_under_assVariance` proves $\sigma^2 \le \mu/\beta + 1$ (and `assVariance_self` discharges the condition automatically whenever $\boldsymbol{U}_{\boldsymbol{A}} = \boldsymbol{U}_{\boldsymbol{B}}$). Downstream results deduced from Theorem 11 (`general_thm`, `prop_main_thm`, `cor_main_thm`, `sp_guar_CR`, and `cor_data_obl`) use `assVariance`.

---

### 3. Bounded-Tolerance Regime in Theorem 11 and Downstream Guarantees (Section 2.4, lines 704–716, 783–804, 841–850)

- **Source statement**: Theorem 11 (lines 704–708) states that for $\delta > 0$ and $r = \Theta(\mu \log(2\mu/\delta) / (\beta \epsilon^2))$, the sketch $\hat{\boldsymbol{\Pi}}$ satisfies $\|\boldsymbol{U}_{\boldsymbol{A}}^\top \boldsymbol{U}_{\boldsymbol{B}} - (\hat{\boldsymbol{\Pi}}\boldsymbol{U}_{\boldsymbol{A}})^\top (\hat{\boldsymbol{\Pi}}\boldsymbol{U}_{\boldsymbol{B}})\|_2 \le \epsilon$ with probability at least $1 - \delta \max\{\sqrt{L/M}, \sqrt{M/L}\}$, without stating an upper bound on $\epsilon > 0$ (and analogously for $\tilde{\varepsilon} > 0$ in Proposition 12, Corollary 13, and $\epsilon > 0$ in Proposition 16).
- **Note**: In lines 713–715, the Matrix Bernstein denominator $(\mu + \beta)(1 + \epsilon/3)$ is absorbed into $\Theta(\mu \log(2\mu/\delta)/(\beta\epsilon^2))$. For unbounded $\epsilon \gg 1$, the linear Bernstein term $\gamma \epsilon / 3$ dominates $\sigma^2$, so the sample complexity scales as $1/\epsilon$ rather than $1/\epsilon^2$.
- **Counterexample**: `Papers.arxiv_2610_29466.general_thm_unbounded_eps_counterexample` (`Papers/arxiv_2610_29466/GuaranteesCounterexamples.lean`) shows that for every universal constant $C > 0$ (at $\delta = 1/2$, $\beta = 1$), there exist $d \ge 4$, $N = 2d > d$, $r = 1 < N$, a $2d \times d$ orthonormal-column matrix $\boldsymbol{U}$ with strictly positive row leverage scores, and $\epsilon = d/2 > 0$ satisfying $C \mu \log(2\mu/\delta)/(\beta \epsilon^2) \le r$, yet $\Pr[\|\boldsymbol{I}_d - (\boldsymbol{\Pi}\boldsymbol{U})^\top(\boldsymbol{\Pi}\boldsymbol{U})\|_2 \le \epsilon] = 0 < 1/2$.
- **Formalization**: Both regimes are formalized in `Papers/arxiv_2610_29466/ApproximationGuarantees.lean` and `Papers/arxiv_2610_29466/ObliviousSampling.lean`: `general_thm_general_eps`, `prop_main_thm_general_eps`, and `sp_guar_CR_general_eps` hold for arbitrary $\epsilon > 0$ (retaining the explicit $1 + \epsilon/3$ factor), while `general_thm`, `general_thm_exact`, `prop_main_thm`, `prop_main_thm_sq`, `cor_main_thm`, `sp_guar_CR`, and `cor_data_obl` establish the $1/\epsilon^2$ complexity for $0 < \epsilon \le 1$ (resp. $0 < \tilde{\varepsilon} \le \|\boldsymbol{A}\|_2 \|\boldsymbol{B}\|_2$).

---

### 4. Subspace-Dimension Factor in Theorem 14 (Section 2.4, lines 810–813)

- **Source statement**: Theorem 14 (citing Drineas–Mahoney–Muthukrishnan–Sarlós 2011 and Woodruff 2014) specializes Theorem 11 to $\boldsymbol{B} = \boldsymbol{A} \in \mathbb{R}^{N \times d}$ and writes the sample complexity as $r = \Theta(\log(2/\delta)/(\beta \epsilon^2))$, omitting the subspace dimension $d$.
- **Note**: Setting $L = M = d$ in Theorem 11 gives $\mu = \sqrt{d \cdot d} = d$, so the specialized sample complexity is $r = \Theta(d \log(2d/\delta)/(\beta \epsilon^2))$ (matching Theorem 2.11 of Woodruff 2014 and Drineas–Mahoney–Muthukrishnan–Sarlós 2011). Without the factor $d$, any dimension-free budget $r < d$ has rank at most $r < d$ and cannot embed a $d$-dimensional column space with distortion $\epsilon < 1$.
- **Counterexample**: `Papers.arxiv_2610_29466.lvg_score_sampling_dim_free_counterexample` (`Papers/arxiv_2610_29466/GuaranteesCounterexamples.lean`) proves that for every constant $C > 0$ (at $\epsilon = 1/2$, $\delta = 1/2$, $\beta = 1$), there exist $0 < r < d < N = 2d$ and a $2d \times d$ orthonormal-column matrix $\boldsymbol{U}$ with strictly positive row leverage scores satisfying $C \log(2/\delta)/(\beta \epsilon^2) \le r$, yet every $r \times N$ sketch $\boldsymbol{S}$ satisfies $\|\boldsymbol{I}_d - (\boldsymbol{S}\boldsymbol{U})^\top(\boldsymbol{S}\boldsymbol{U})\|_2 \ge 1$, giving success probability $0 < 1 - \delta$.
- **Formalization**: `Papers.arxiv_2610_29466.lvg_score_sampling_thm`, `lvg_score_sampling_isSubspaceEmbedding`, and `lvg_score_sampling_exact` (`Papers/arxiv_2610_29466/ApproximationGuarantees.lean`) prove the $\ell_2$-subspace embedding guarantee with $r \ge \frac{16}{3} d \log(2d/\delta)/(\beta \epsilon^2)$, discharging `assVariance` automatically via `assVariance_self`.

---

### 5. External Shortcut Paths in Intersection-Graph Sparsification (Corollary 19, Section 3.3, lines 910–917)

- **Source statement**: For two weighted graphs $G_1, G_2$ on $N$ vertices with intersection graph $H = (V, E_1 \cap E_2, \sqrt{w^1 \cdot w^2})$, Corollary 19 (lines 910–913) states that for $1/\sqrt{N} < \varepsilon < 1$, sampling $r = O(N \log N / \varepsilon^2)$ edges of $E_H$ with probabilities $p_e \propto w_e^H r_e^H = w_e^H \sqrt{r_e^1 r_e^2}$ produces an $\varepsilon$-spectral sparsifier $\tilde{H}$ of $H$ with high probability and satisfies $\mathbb{E}[|E_{\tilde{H}}|] = O(N \log N / \varepsilon^2)$, appealing directly to Spielman–Srivastava (`[SS11]`).
- **Note**: Spielman–Srivastava edge sampling requires the sampling weights to lower-bound the target graph's own leverage scores $w_e^H r_e^{H,\mathrm{eff}}$ up to an oversampling factor. When $G_1 \neq G_2$, disjoint high-conductance paths in $E_1 \setminus E_H$ and $E_2 \setminus E_H$ can connect the endpoints of a bridge edge $e \in E_H$, making both $r_e^1$ and $r_e^2$ (and hence $p_e$) arbitrarily small while leaving $H$ unchanged; missing the bridge disconnects $\tilde{H}$ and violates the spectral-sparsifier inequality for every $\varepsilon \in (0, 1)$.
- **Counterexample**: `Papers.arxiv_2610_29466.main_thm_shortcut_counterexample` (`Papers/arxiv_2610_29466/SparsifierSampling.lean`) exhibits, on $N = 5$ vertices (with $1/\sqrt{5} < 3/4 < 1$) and for every sample budget $r \in \mathbb{N}$, two connected resistor networks $N_1, N_2$ whose intersection $H$ is the connected 5-vertex unit star network, for which sampling $r$ edges from `jointERPMF` fails `IsSpectralSparsifier H · ε` with probability strictly greater than $1/2$.
- **Formalization**: `Papers.arxiv_2610_29466.cor_intersection_sparsifier` (`Papers/arxiv_2610_29466/GraphSparsification.lean`) establishes both the high-probability $\varepsilon$-spectral sparsifier guarantee and the expected sparsity bound $\mathbb{E}[|E_{\tilde{H}}|] \le r$ under active-edge resistance domination $c \cdot r_e^{H,\mathrm{eff}} \le \sqrt{r_e^1 r_e^2}$ ($c > 0$). In addition, `cor_single_network_sparsifier` recovers the unconditional single-network Spielman–Srivastava guarantee ($G_1 = G_2$, $c = 1$), `jointEffectiveResistance_ge_of_conductance_le` derives resistance domination from Rayleigh monotonicity whenever $w^{G_\iota} \le K w^H$, and `cor_intersection_sparsifier_nonvacuous_witness` verifies all hypotheses jointly on distinct connected 5-vertex networks.

## Source & Attribution

- **Title**: *Approximate Matrix Multiplication through Joint Leverage Score Sampling*
- **Author(s)**: Neophytos Charalambides, Mert Pilanci, Alfred O. Hero III
- **Copyright**: Copyright © 2026 Neophytos Charalambides, Mert Pilanci, Alfred O. Hero III (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29466 (`arXiv:2610.29466v1`, `arXiv:2610.29466`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every compiled definition, algorithm, remark, lemma, proposition, theorem, and corollary in `latex_version.tex` (`arXiv:2610.29466v1`) is formalized inside `namespace Papers.arxiv_2610_29466` and verified solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero unproved conjecture hypotheses.

Five mathematical statement discrepancies in the preprint (Lemma 10, Eq. (2.13), the unbounded-tolerance regime of Theorem 11 and its corollaries, the omitted subspace-dimension factor $d$ in Theorem 14, and external shortcut paths in intersection-graph sparsification in Corollary 19) are documented in `## Formalization Notes`, each paired with a concrete counterexample on canonical carriers satisfying the paper's standing assumptions and a sharp amended theorem proved in Lean. Non-vacuity witnesses verify joint hypothesis satisfiability on non-degenerate matrices and distinct connected resistor networks (`sp_bd_thm_nonvacuous_witness`, `general_thm_nonvacuous_witness`, `srht_oblivious_nonvacuous_witness`, and `cor_intersection_sparsifier_nonvacuous_witness`).

## Canonical Upstream Carriers

All statements are formulated on shared upstream carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Compact & canonical thin SVD, pseudoinverse, and minimum singular value**: `Matrix.CompactSVD` and `Matrix.canonicalThinSVD` (`PaperLib.Analysis.Matrix.CompactSVD`), `Matrix.pinv` (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`), `Matrix.hermitianPseudoInverse` (`PaperLib.Analysis.Matrix.SpectralPseudoinverse`), and `Matrix.minSingularValue` (`PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching`).
- **Subspace embeddings and row-subsampling sketches**: `Matrix.IsSubspaceEmbedding` (`PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding`), `Matrix.leverageScore`, `Matrix.leverageScorePMF`, `Matrix.leverageScoreProductMeasure`, and `Matrix.rowSubsampleSketch` (`PaperLib.Probability.Concentration.LeverageScoreSampling`).
- **Random matrix concentration and Walsh–Hadamard transforms**: `Matrix.hermitize` (`PaperLib.Probability.RandomMatrix.Hermitization`), `Matrix.lambdaMax`, `Matrix.intrinsicDim`, and `Matrix.integral_trace_exp_sum_sub_one_le` (`PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic`), and `NormedSpace.JohnsonSzankowski.walsh` (`PaperLib.Analysis.BanachUniversality.Hadamard`).
- **Electrical resistor networks and effective resistances**: `ElectricalNetwork.ResistorNetwork`, `ResistorNetwork.laplacianMatrix`, and `ResistorNetwork.mpEffectiveResistance` (`PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance`).

## Module Map

Exported via [`Papers/arxiv_2610_29466.lean`](Papers/arxiv_2610_29466/):

| Module | Paper Section & References | Summary |
|:--- |:--- |:--- |
| [`RowNormSampling.lean`](Papers/arxiv_2610_29466/RowNormSampling.lean) | §2.1 (Eq. (2.1), Theorem 1, Eqs. (2.2)–(2.3)) | Row-norm product distribution `crPMF`, `crEstimator`, unbiasedness (`thm_CR_unbiased`), variance minimization (`thm_CR_var_min`), and Frobenius-norm concentration (`thm_CR_tail_frobenius`). |
| [`RademacherMoments.lean`](Papers/arxiv_2610_29466/RademacherMoments.lean) | §2.1 (supporting theory for Theorem 2) | Matrix hyperbolic-cosine sub-Gaussian Loewner bound, Rademacher trace-exponential MGF and `2k`-th moment bounds, and Rademacher symmetrization for symmetric `CR-MM`. |
| [`GramSpectralBound.lean`](Papers/arxiv_2610_29466/GramSpectralBound.lean) | §2.1 (Theorem 2, Eqs. (2.4)–(2.5)) | Moment bootstrap and spectral-norm concentration `sp_bd_thm` for `CR-MM` on $\boldsymbol{A}^\top \boldsymbol{A}$, sample-complexity bound `samples_AAt_lower_bound`, and rank-2 witness `sp_bd_thm_nonvacuous_witness`. |
| [`ProjectionLeverage.lean`](Papers/arxiv_2610_29466/ProjectionLeverage.lean) | §2.1 (Eq. (2.6)), §3.1 (Lemma 15) | Moore–Penrose projection leverage scores `projLeverageScore`, trace-rank identity `sum_projLeverageScore_eq_rank`, orthonormal-basis agreement, and `CR-MM` surrogate comparison `lemma_dist`. |
| [`MatrixBernstein.lean`](Papers/arxiv_2610_29466/MatrixBernstein.lean) | §2.1 (Theorem 3) | Rectangular noncommutative Matrix Bernstein tail bound `bern_ineq` for averages of independent centered bounded random matrices via Girko hermitization. |
| [`JointLeverage.lean`](Papers/arxiv_2610_29466/JointLeverage.lean) | §2.2 (Eqs. (2.7)–(2.8), Algorithm 1), §2.3 (Definition 4, Eqs. (2.9)–(2.11), Lemma 5, Remark 6, Proposition 7) | Joint leverage scores, Cauchy–Schwarz bound $\tau \le \mu$, Algorithm 1 sketch `jlsSketch` and `jlsEstimator`, spectral AMM condition `spAmmChar`, `lem_error`, Remark 6 specializations, and `prop_amm_se`. |
| [`VarianceBounds.lean`](Papers/arxiv_2610_29466/VarianceBounds.lean) | §2.4 (Eq. (2.12), Lemmas 8–10) | Single-trial matrix random variable `jlsRandomVar`, unbiasedness and norm bound (`lem_1_mean`, `lem_1_norm`), second-moment bounds (`lem_2_right`, `lem_2_left`), repaired `lambdaMax_phiTilde_le_sup` / `lambdaMax_phiBar_le_sup`, and `lem_3_original_counterexample`. |
| [`ApproximationGuarantees.lean`](Papers/arxiv_2610_29466/ApproximationGuarantees.lean) | §2.4 (Eq. (2.13), Theorem 11, Proposition 12, Corollary 13, Theorem 14) | Repaired variance envelope `assVariance`, general- and bounded-tolerance AMM guarantees (`general_thm_general_eps`, `general_thm`, `prop_main_thm`, `prop_main_thm_sq`, `cor_main_thm`), and repaired subspace-embedding guarantee `lvg_score_sampling_thm`. |
| [`GuaranteesCounterexamples.lean`](Papers/arxiv_2610_29466/GuaranteesCounterexamples.lean) | §2.4 witnesses & sharpness (Eq. (2.13), Theorem 11, Theorem 14) | Distinct-matrix witness `general_thm_nonvacuous_witness`, block-Walsh counterexample `ass_variance_original_counterexample`, `general_thm_unbounded_eps_counterexample`, and `lvg_score_sampling_dim_free_counterexample`. |
| [`ObliviousSampling.lean`](Papers/arxiv_2610_29466/ObliviousSampling.lean) | §3.1 (Proposition 16), §3.2 (Eq. (3.1), Corollary 17) | Surrogate `CR-MM` spectral guarantee `sp_guar_CR`, SRHT preconditioner `srhtPreconditioner` and flattening tail bound `srht_flattens_orthonormal_leverageScores`, data-oblivious AMM corollary `cor_data_obl`, and `srht_oblivious_nonvacuous_witness`. |
| [`IntersectionNetwork.lean`](Papers/arxiv_2610_29466/IntersectionNetwork.lean) | §3.3 (spectral sparsifier inequality, joint effective-resistance sampling) | Spectral sparsifier predicate `IsSpectralSparsifier`, geometric-mean `intersectNetwork`, `boundaryMatrix` factorizations $\boldsymbol{L}_H = \boldsymbol{B}_1^\top \boldsymbol{B}_2$, and `jointEffectiveResistance` / `jointERPMF`. |
| [`SparsifierSampling.lean`](Papers/arxiv_2610_29466/SparsifierSampling.lean) | §3.3 (joint effective-resistance sampling, Corollary 19) | Sampled `sparsifiedNetwork`, sketched Laplacian identity, deterministic and expected active-edge bounds (`expected_card_activeEdges_sparsifiedNetwork_le`), and 5-vertex shortcut counterexample `main_thm_shortcut_counterexample`. |
| [`GraphSparsification.lean`](Papers/arxiv_2610_29466/GraphSparsification.lean) | §3.3 (Corollary 19) | Foster boundary-leverage identities, Rayleigh resistance anti-monotonicity, repaired intersection sparsifier `cor_intersection_sparsifier`, Spielman–Srivastava specialization `cor_single_network_sparsifier`, and `cor_intersection_sparsifier_nonvacuous_witness`. |
