# Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum Methods

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in `arXiv:2606.19179v1`, isolated inside
`namespace Papers.arxiv_2606_19179` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing the compiled source
`main.tex` of Depen Morwani, Alexandru Meterez, Pranav Nair, and
Sham Kakade, *"Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum Methods"*
(`arXiv:2606.19179v1`). Both items concern intermediate formulas whose missing hypotheses or
normalizations are satisfied or bypassed in the paper's downstream lower-bound proofs; every main
theorem and corollary in `arXiv:2606.19179v1` holds as stated under standard Lean axioms.

---

### 1. Symmetry and Positive-Semidefiniteness Hypotheses in the Gaussian Fourth-Moment Formulas

- **Compiled source location (`arXiv:2606.19179v1`)**:
  - Section 3, Proposition 1 (`main.tex` lines 366–376) and its
    proof in Appendix A.1 (`main.tex` lines 655–685).
  - Section 3, Equation (2) (`main.tex` lines 378–385).
- **Source statement**:
  For any deterministic matrix $\Sigma \in \mathbb{R}^{d \times d}$ and $x \sim \mathcal{N}(0, H)$
  (with $H \succ 0$ and minibatch empirical second moment
  $\bar{X} = \frac{1}{B} \sum_{i=1}^B x_i x_i^\top$, $B \ge 1$), Proposition 1 writes
  $$\mathbb{E}[x x^\top \Sigma x x^\top] = 2 H \Sigma H + \mathrm{Tr}(H \Sigma) H \preceq 3 \mathrm{Tr}(H \Sigma) H,$$
  and Equation (2) writes
  $$\mathbb{E}[\bar{X} \Sigma \bar{X}] = \left(1 + \frac{1}{B}\right) H \Sigma H + \frac{1}{B} \mathrm{Tr}(H \Sigma) H \preceq \left(1 + \frac{2}{B}\right) \mathrm{Tr}(H \Sigma) H.$$
- **Note**:
  For an arbitrary deterministic matrix $\Sigma \in \mathbb{R}^{d \times d}$, Isserlis's theorem yields
  $$\mathbb{E}[x x^\top \Sigma x x^\top] = H \Sigma H + H \Sigma^\top H + \mathrm{Tr}(H \Sigma) H$$
  and, for i.i.d. minibatches of size $B \ge 1$,
  $$\mathbb{E}[\bar{X} \Sigma \bar{X}] = H \Sigma H + \frac{1}{B} H \Sigma^\top H + \frac{1}{B} \mathrm{Tr}(H \Sigma) H.$$
  1. Assembling the elementwise expansion
     $\sum_{kl} \Sigma_{kl}(H_{ik} H_{lj} + H_{il} H_{kj} + H_{ij} H_{kl})$ into
     $2 H \Sigma H + \mathrm{Tr}(H \Sigma) H$ (`main.tex` lines 659–661) identifies
     $\sum_{kl} H_{il} \Sigma_{kl} H_{kj} = (H \Sigma^\top H)_{ij}$ with $(H \Sigma H)_{ij}$,
     which requires symmetry $\Sigma = \Sigma^\top$ (`S.IsSymm`); similarly, combining
     $H \Sigma H + \frac{1}{B} H \Sigma^\top H$ into $(1 + 1/B) H \Sigma H$ in Equation (2) requires
     $\Sigma = \Sigma^\top$.
  2. Bounding $H \Sigma H \preceq \mathrm{Tr}(H \Sigma) H$ to obtain the Loewner upper bounds
     $\preceq 3 \mathrm{Tr}(H \Sigma) H$ and $\preceq (1 + 2/B) \mathrm{Tr}(H \Sigma) H$ requires
     positive semidefiniteness $\Sigma \succeq 0$ (`S.PosSemidef`), which the proof in Appendix A.1
     invokes explicitly at `main.tex` line 671 (*"Since $H \succeq 0$ and $\Sigma \succeq 0$"*)
     although Proposition 1 (`main.tex` line 368) quantifies over any deterministic matrix $\Sigma$.
- **Downstream impact**:
  None on Sections 4.1–4.2 or Appendices A.2–B: every application of Proposition 1 and Equation (2)
  in the covariance dynamics applies them to $\Sigma = \Sigma_t^{11}$, the top-left principal block
  of a positive-semidefinite state covariance matrix, which is symmetric and positive semidefinite.
- **Formalized repair and counterexamples (`Papers.arxiv_2606_19179`)**:
  - Unrestricted identities for all $S \in \mathbb{R}^{d \times d}$:
    `prop_gaussian_fourth_general` and `eq_gaussian_fourth_batch_general`
    (`Papers/arxiv-2606.19179/GaussianFourthMoment.lean`).
  - Symmetric identities under `S.IsSymm` and Loewner bounds under `S.PosSemidef`:
    `prop_gaussian_fourth_symm`, `prop_gaussian_fourth_loewner`,
    `eq_gaussian_fourth_batch_symm`, and `eq_gaussian_fourth_batch_loewner`
    (`Papers/arxiv-2606.19179/GaussianFourthMoment.lean`).
  - Verified counterexamples satisfying all standing assumptions ($H \succ 0$, $B = 2 \ge 1$):
    - `erratum_gaussian_fourth_nonsymm_counterexample`
      (`Papers/arxiv-2606.19179/WitnessesAndErrata.lean`): on $d = 2$ with
      $H = \mathrm{diag}(1, 2) \succ 0$, $B = 2$, and $S = \bigl[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr]$,
      both symmetric identities fail at entry $(1, 0)$.
    - `erratum_gaussian_fourth_indefinite_counterexample`
      (`Papers/arxiv-2606.19179/WitnessesAndErrata.lean`): on $d = 2$ with $H = I_2 \succ 0$,
      $B = 2$, and symmetric indefinite $S = \mathrm{diag}(1, -1)$, $\mathrm{Tr}(H S) = 0$, whereas
      the $(0, 0)$ entries of $\mathbb{E}[x x^\top S x x^\top]$ and
      $\mathbb{E}[\bar{X} S \bar{X}]$ equal $2$ and $3/2$, giving a counterexample to both Loewner upper bounds.

---

### 2. Missing $1/B$ Factor in the Heavy Ball Secular Denominator

- **Compiled source location (`arXiv:2606.19179v1`)**:
  - Appendix A.2, Equation (12) (`main.tex` lines 749–756).
  - Appendix A.5, Equation (14) (`main.tex` lines 933–943).
  - Appendix A.6, Proof of Lemma 3 (`main.tex` lines 1174–1182).
- **Source statement**:
  With $c = \eta^2 (1 - \beta)^2$ and
  $\phi_i(s) = \frac{s(s + \beta)}{(s - \beta)(s - r_{i,+}^2)(s - r_{i,-}^2)}$, Equations (12) and
  (14) write the Heavy Ball secular equation as
  $$1 = F(s) := \frac{c}{B} \sum_{i=1}^d \frac{\lambda_i^2 \phi_i(s)}{1 - c \lambda_i^2 \phi_i(s)},$$
  and lines 1174–1182 state that in the stochastically stable regime
  ($\rho(\mathcal{T}_{H,\eta,\beta,B}) \le 1$), each denominator $1 - c \lambda_i^2 \phi_i(1)$ is
  strictly positive and therefore $1 \ge F(1) \ge \frac{c}{B} \sum_{i=1}^d \lambda_i^2 \phi_i(1)$.
- **Note**:
  1. For the trace-noise operator $\mathcal{T}_{H,\eta,\beta,B}$ defined in Equation (6)
     (`main.tex` lines 441–450), the stochastic perturbation
     on the top-left block is the rank-one functional
     $\frac{c}{B} \mathrm{Tr}(\Lambda S^{11}) \Lambda$, so block inversion yields the linear
     secular function
     $$F_{\mathrm{trace}}(s) = \frac{c}{B} \sum_{i=1}^d \lambda_i^2 \phi_i(s)$$
     without a $1 - \cdots$ denominator (`hbSecularFn`).
  2. For the exact Gaussian minibatch fourth-moment operator (`hbStochOpExact`), where the centered
     fourth-moment noise is $\frac{c}{B} (\Lambda S^{11} \Lambda + \mathrm{Tr}(\Lambda S^{11}) \Lambda)$,
     the coordinatewise diagonal term $\frac{c}{B} \lambda_i^2 S_i^{11}$ carries a factor of $c / B$
     rather than $c$, producing the secular function
     $$F_{\mathrm{exact}}(s) = \frac{c}{B} \sum_{i=1}^d \frac{\lambda_i^2 \phi_i(s)}{1 - \frac{c}{B} \lambda_i^2 \phi_i(s)}$$
     (`hbSecularFnExact`), which agrees with the printed formula (`hbSecularFnPaper`) only when
     $B = 1$ (`hbSecularFnPaper_one_eq_exact`).
  3. When $B > 1$, stochastic stability allows step sizes up to
     $\eta \asymp \min(2B / \mathrm{Tr}(H), 2(1+\beta)/((1-\beta)\lambda_{\max}))$. At $s = 1$,
     $c \lambda_i^2 \phi_i(1) = \frac{\eta (1 + \beta) \lambda_i}{2(1 + \beta) - \eta (1 - \beta) \lambda_i}$
     is independent of $B$ and can equal or exceed $1$ inside the stochastically stable regime,
     causing $1 - c \lambda_i^2 \phi_i(1)$ to vanish or become negative and reversing the inequality
     $F_{\mathrm{paper}}(1) \ge F_{\mathrm{trace}}(1)$.
- **Downstream impact**:
  None on Lemma 3, Lemma 4, Theorem 1 / Theorem 3, or Corollary 1:
  immediately at Equation (17) (`main.tex` lines 1185–1190), the proof uses only
  $1 \ge \frac{c}{B} \sum_{i=1}^d \lambda_i^2 \phi_i(1) = F_{\mathrm{trace}}(1)$, which holds
  directly under stability of `hbStochOp` (`hb_secular_le_one_of_stable`) and, via PSD-cone
  monotonicity $\rho(\mathcal{T}_{\mathrm{trace}}) \le \rho(\mathcal{T}_{\mathrm{exact}})$
  (`hb_stochOp_le_exact_radius`), also under stability of `hbStochOpExact`.
- **Formalized repair and counterexamples (`Papers.arxiv_2606_19179`)**:
  - Repaired secular functions and stability inequality: `hbSecularFn`, `hbSecularFnExact`,
    `hbSecularFn_le_exact`, and `hb_secular_le_one_of_stable`
    (`Papers/arxiv-2606.19179/HeavyBallOperators.lean`), from which both `lem_step_cap` and
    `lem_step_cap_exact` follow (`Papers/arxiv-2606.19179/HeavyBallLowerBound.lean`).
  - Verified counterexamples satisfying all standing assumptions ($H \succ 0$, $B = 10 \ge 1$,
    $\beta = 0 \in [0, 1)$, $\eta > 0$):
    - `erratum_secular_paper_denom_counterexample`
      (`Papers/arxiv-2606.19179/WitnessesAndErrata.lean`): on $d = 1$ with $H = I_1 \succ 0$,
      $B = 10$, $\beta = 0$, and $\eta = 3/2$, both `hbStochOp` and `hbStochOpExact` are strictly
      stable ($\rho < 1$), yet $1 - c \lambda_1^2 \phi_1(1) = -2 < 0$ and
      $F_{\mathrm{paper}}(1) = -3/20 < 3/10 = F_{\mathrm{trace}}(1)$.
    - `erratum_secular_paper_pole_at_one`
      (`Papers/arxiv-2606.19179/WitnessesAndErrata.lean`): on $d = 1$ with $H = I_1 \succ 0$,
      $B = 10$, $\beta = 0$, and $\eta = 1$, both operators are strictly stable ($\rho < 1$), while
      $1 - c \lambda_1^2 \phi_1(1) = 0$ (whereas $1 - (c/B) \lambda_1^2 \phi_1(1) = 9/10 > 0$).

## Source & Attribution

- **Title**: *Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum Methods*
- **Author(s)**: Depen Morwani, Alexandru Meterez, Pranav Nair, Sham Kakade
- **Copyright**: Copyright © 2026 Depen Morwani, Alexandru Meterez, Pranav Nair, Sham Kakade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19179 (`arXiv:2606.19179v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized arXiv version**: `arXiv:2606.19179v1` (`main.tex`).
- **Coverage**: Every mathematical proposition, lemma, theorem, and corollary in Sections 3–4 and
  Appendices A–B is formalized:
  - Section 3 & Appendix A.1: noiseless Gaussian linear regression population risk, descending
    eigendecomposition of $H \succ 0$, power-law eigenvalue spectra ($\lambda_i \asymp i^{-a}$,
    $a > 1$), and single-sample / minibatch Gaussian fourth-moment identities and Loewner bounds
    (`Proposition 1`, `Equation (2)`).
  - Section 4.1 & Appendix A.2–A.6: Heavy Ball (HB) two-step state recursion, minibatch covariance
    transition operators, Krein–Rutman eigenmatrix existence (`Corollary 3`), deterministic vs.
    stochastic spectral-radius dominance (`Lemma 2`), deterministic stability band (`Lemma 1`),
    secular function at $s = 1$, stochastic stability step-size cap (`Lemma 3`), per-parameter
    spectral-gap bound (`Lemma 4`), general compute-efficiency lower bound (`Theorem 1` /
    `Theorem 3`), and power-law critical batch-size transition (`Corollary 1`).
  - Section 4.2 & Appendix B (preamble and B.1–B.3): Accelerated SGD (ASGD) state recursion,
    covariance transition operators, Krein–Rutman and spectral dominance properties, deterministic
    stability band (`Lemma 5`), deterministic spectral-gap ceiling, four-term secular lower bound
    at $s = 1$, exhaustive $(\zeta, k)$ branch bounds across batch-size regimes, three-regime
    power-law lower bound (`Theorem 2`), and critical batch-size comparison showing ASGD reaches
    the accelerated rate at $B_{\mathrm{ASGD}}^{\mathrm{crit}} = d^{1/2} \ll d^{a/2} \asymp B_{\mathrm{HB}}^{\mathrm{crit}}$
    (`Corollary 2`).
- **Out-of-scope narrative / empirical / future-work sections**: Section 1–2 are introductory and
  related-work prose, Section 5 reports synthetic linear-regression experiments (`main.tex` lines
  633–636), and Section 4 (`main.tex` line 406) explicitly leaves extending covariance-operator
  spectral-radius lower bounds to population-risk contraction bounds to future work.

## Canonical Carriers & Formalization Notes

1. **Measure-theoretic Gaussian fourth moments and minibatch expectations**: Covariates are modeled
   using `ProbabilityTheory.multivariateGaussian 0 H` on `EuclideanSpace ℝ (Fin d)` and product
   minibatch measures `Measure.pi (fun _ : Fin B ↦ multivariateGaussian 0 H)`. Both Proposition 1
   and Equation (2), as well as the single-step minibatch expectations of the $2d \times 2d$ HB and
   ASGD random transition matrices (`expected_hbStochMat_congr_eq`,
   `expected_asgdStochMat_congr_eq`), are derived by integrating over these Gaussian measures rather
   than defining covariance operators as closed-form algebraic formulas alone.
2. **Positive-cone operator hierarchy**: Symmetric $2d \times 2d$ covariance matrices are modeled on
   the Hilbert space `Matrix.SymmFrobenius (Fin 2 × Fin d)` ordered by the solid, total cone
   `ProperCone.psdCone (Fin 2 × Fin d)`, with spectral radii defined via the complexified Banach
   algebra `gelfandRadius` (`TauCeti.Complexification`). For both HB and ASGD, we formalize the full
   positive-operator hierarchy
   $$\mathcal{T}_{\mathrm{det}} \le_{\mathcal{K}} \mathcal{T}_{\mathrm{trace}} \le_{\mathcal{K}} \mathcal{T}_{\mathrm{exact}} \le_{\mathcal{K}} \mathcal{T}_{2/B},$$
   where $\mathcal{T}_{\mathrm{trace}}$ (`hbStochOp`, `asgdStochOp`) is the `1/B` trace-noise
   operator defined in Equations (6) and (9), $\mathcal{T}_{\mathrm{exact}}$ (`hbStochOpExact`,
   `asgdStochOpExact`) is the exact Gaussian minibatch covariance operator, and
   $\mathcal{T}_{2/B}$ (`hbStochOpTwoB`, `asgdStochOpTwoB`) is the `2/B` Loewner upper-bound
   operator appearing in intermediate displays (`main.tex` lines 437 and 701–721). By Frobenius
   monotonicity on the PSD cone (`gelfandRadius_le_of_psdCone_le`), every lower bound proved for
   $\mathcal{T}_{\mathrm{trace}}$ transfers automatically to $\mathcal{T}_{\mathrm{exact}}$
   (`thm_hb_lower_bound_exact`, `cor_hb_power_law_exact`, `thm_asgd_powerlaw_exact`,
   `cor_asgd_critBatch_ratio`), while strict stability at small step sizes is proved at the top of
   the hierarchy (`hbSpectralRadiusExact_lt_one_of_small_eta`).
3. **Full $4d^2$ vs. symmetric $d(2d+1)$ spectrum**: Appendix A.2 (`main.tex` lines 758–790) notes
   that vectorizing $S_{t+1} = \mathcal{T}(S_t)$ acts on all $2d \times 2d$ matrices, and refers to
   Corollary 3 as "Conjecture 3" (a LaTeX cross-reference typo in `main.tex` line 790) to argue
   that anti-symmetric eigenmodes cannot exceed the symmetric PSD spectral radius. We prove both
   Krein–Rutman (`hb_kreinRutman`, `asgd_kreinRutman`) and the full-space spectral-radius equality
   (`hb_full_eq_symm`, `asgd_full_eq_symm`) unconditionally via symmetric/skew-symmetric invariant
   splitting (`gelfandRadius_full_eq_symm_of_skew_dom`).
4. **Statement discrepancies**: Two localized discrepancies in Proposition 1 / Equation (2) and in
   the printed $1/B$ scaling of the HB secular denominator (`Equations (12)` and `(14)`) are
   documented with verified counterexamples in `## Formalization Notes`. Note that the ASGD secular
   denominator expansion in the Appendix B preamble (`main.tex` line 1556) is algebraically exact
   (`asgdPhi_denom_expand`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2606.19179/SpectralSetup.lean` | Descending eigendecomposition `H = Q Λ Qᵀ` (`sortedEigenvalues`, `sortedEigenUnitary`), `eigMax`, `eigMin`, `condNum`, `IsPowerLawSpectrum`, and integral-comparison power-law sum bounds. |
| `Papers/arxiv-2606.19179/GaussianFourthMoment.lean` | `populationRisk`, single-sample and minibatch Gaussian fourth-moment identities (`prop_gaussian_fourth_*`, `eq_gaussian_fourth_batch_*`), and centered minibatch covariance fourth moments. |
| `Papers/arxiv-2606.19179/CovarianceConeSpectrum.lean` | Solid/total cone properties of `ProperCone.psdCone`, Krein–Rutman theorem on `SymmFrobenius`, PSD-cone monotonicity of `gelfandRadius`, Neumann cone resolvent, and degree-2 Schur–Cohn stability. |
| `Papers/arxiv-2606.19179/BlockSpectrum.lean` | Symmetric congruence operator `congrSymmCLM` ($\rho(S \mapsto A S A^\top) = \rho(A)^2$), orthogonal similarity invariance, block-diagonal Gelfand radius, and full vs. symmetric matrix-space spectrum reduction. |
| `Papers/arxiv-2606.19179/HeavyBallOperators.lean` | Heavy Ball buffer/two-step equivalence (`Optimization.heavyBallStep`, `Optimization.heavyBallCompanion`), minibatch expectation, `hbStochOp` / `hbStochOpExact` / `hbStochOpTwoB`, `hb_kreinRutman`, `hb_det_upper_bound`, `lem_HB_det_band`, and `hbSecularFn`. |
| `Papers/arxiv-2606.19179/HeavyBallLowerBound.lean` | `lem_step_cap`, `lem_gap_etabeta`, `hbCritBatch`, `thm_ce`, `thm_hb_lower_bound`, `cor_hb_power_law` (plus `_exact` counterparts), and small-step strict stability `hbOptimalSpectralRadius_lt_one`. |
| `Papers/arxiv-2606.19179/ASGDStabilitySecular.lean` | ASGD state recursion, minibatch expectation, `asgdStochOp` / `asgdStochOpExact` / `asgdStochOpTwoB`, `asgd_kreinRutman`, `asgd_det_upper_bound`, `lem_ASGD_det_band`, `asgd_det_gap_bound`, `asgd_det_gap_ceiling`, and `asgdSecularFn`. |
| `Papers/arxiv-2606.19179/ASGDLowerBound.lean` | `asgdSmallSet`/`asgdLargeSet` secular lower bound `eq_asgd_F1_lower`, power-law tail bounds, $(\zeta, k)$ branch analysis, `thm_asgd_powerlaw` (plus `_exact` / `_uniform`), `asgdCritBatch`, `cor_asgd_earlier_than_hb`, and `cor_asgd_critBatch_ratio`. |
| `Papers/arxiv-2606.19179/WitnessesAndErrata.lean` | Concrete $2 \times 2$ anisotropic power-law witness `witnessCovMat = diag(1, 1/4)`, `intended_domain_joint_witness`, `operator_hierarchy_strict_separation`, and verified counterexamples for `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2606.19179v1`) | Lean Declaration(s) in `Papers.arxiv_2606_19179` |
|:--- |:--- |
| Proposition 1 (`main.tex:366–376`) | `prop_gaussian_fourth_general`, `prop_gaussian_fourth_symm`, `prop_gaussian_fourth_loewner` |
| Equation (2) (`main.tex:378–385`) | `eq_gaussian_fourth_batch_general`, `eq_gaussian_fourth_batch_symm`, `eq_gaussian_fourth_batch_loewner`, `minibatch_centered_fourth_eq`, `minibatch_centered_fourth_loewner` |
| Theorem 1 & Theorem 3 (`main.tex:484–499`, `909–922`) | `thm_ce`, `thm_hb_lower_bound`, `thm_hb_lower_bound_exact`, `hbCritBatch_crossover` |
| Corollary 1 (`main.tex:502–517`, `1400–1457`) | `cor_hb_power_law`, `cor_hb_power_law_exact`, `hbCritBatch_powerLaw_bounds` |
| Theorem 2 (`main.tex:573–589`, `1999–2272`) | `thm_asgd_powerlaw`, `thm_asgd_powerlaw_uniform`, `thm_asgd_powerlaw_exact`, `thm_asgd_powerlaw_exact_uniform` |
| Corollary 2 (`main.tex:594–614`) | `cor_asgd_earlier_than_hb`, `cor_asgd_critBatch_ratio`, `asgdPowerLawRate_eq_accel_iff` |
| Lemma 1 (`main.tex:802–811`) | `lem_HB_det_band`, `lem_HB_det_band_gelfand` |
| Lemma 2 (`main.tex:973–982`) | `hb_det_upper_bound`, `gelfandRadius_hbDetSymmOp_eq` (and ASGD `asgd_det_upper_bound`, `gelfandRadius_asgdDetSymmOp_eq`) |
| Corollary 3 (`main.tex:994–1023`) | `hbStochOp_mapsTo_psdCone`, `hb_kreinRutman`, `hb_full_eq_symm` (and ASGD `asgdStochOp_mapsTo_psdCone`, `asgd_kreinRutman`, `asgd_full_eq_symm`) |
| Lemma 3 (`main.tex:1136–1144`) | `lem_step_cap`, `lem_step_cap_exact`, `hb_secular_le_one_of_stable` |
| Lemma 4 (`main.tex:1217–1225`) | `lem_gap_etabeta`, `lem_gap_etabeta_exact` |
| Lemma 5 (`main.tex:1664–1677`) | `lem_ASGD_det_band`, `asgd_det_gap_bound`, `asgd_det_gap_ceiling` |
| ASGD Secular Lower Bound & Step-Size Cap (`main.tex:1742–1997`) | `asgdSecularFn_one_eq`, `asgdSecularFn_one_lower`, `eq_asgd_F1_lower`, `asgd_step_cap_stoch` |
