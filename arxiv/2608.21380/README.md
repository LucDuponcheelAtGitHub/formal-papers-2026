# RoboShape: Information-Theoretic Point Cloud Representations for Privacy-Aware Robot Perception

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theoretical analysis of:

> Oguzhan Baser, H. Mirac Sozen, Kaan Kale, Sandeep Chinchali, and Sriram Vishwanath,
> *"RoboShape: Information-Theoretic Point Cloud Representations for Privacy-Aware Robot Perception"*,
> `arXiv:2608.21380v1` (2026).

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing
`arXiv:2608.21380v1` (*"RoboShape: Information-Theoretic Point Cloud Representations for
Privacy-Aware Robot Perception"*, by Oguzhan Baser, H. Mirac Sozen, Kaan Kale, Sandeep Chinchali,
and Sriram Vishwanath).

---

### 1. Direction of Finite-Sample Jensen Bias on the Empirical Log-Mean-Exp Term

- **Source location**: `example.tex`, line 314
  (Appendix A.2, , paragraph **Log-sum-exp bias**), in `arXiv:2608.21380v1`:
  > *"The second term in Eq. 5 involves $\log \mathbb{E}[e^F]$, which is estimated as
  > $\log \frac{1}{n}\sum_{i=1}^{n} e^{F(\mathbf{a}_i, \mathbf{b}_i)}$. By Jensen's inequality,
  > this empirical estimate is biased upward, causing $\hat{I}_{\mathrm{DV}}$ to underestimate the
  > true MI."*

- **Mathematical note**:
  For an i.i.d. marginal mini-batch $\{(\mathbf{a}_i, \mathbf{b}_i)\}_{i=1}^n$ of size $n \ge 1$
  drawn from $Q = P_{\mathbf{A}} \otimes P_{\mathbf{B}}$ and any measurable critic $F$ with finite
  expectations $\mathbb{E}_Q[\lvert F \rvert] < \infty$ and $\mathbb{E}_Q[e^F] < \infty$, the
  empirical partition average $\hat{Z}_n = \frac{1}{n}\sum_{i=1}^n e^{F(\mathbf{a}_i, \mathbf{b}_i)}$
  is an unbiased estimator of $\mathbb{E}_Q[e^F]$ (`integral_empPartFun_eq`). Because the natural
  logarithm is concave (rather than convex) on $(0, \infty)$, Jensen's inequality gives
  $$\mathbb{E}_{Q^{\otimes n}}\!\left[\log \frac{1}{n}\sum_{i=1}^n e^{F(\mathbf{a}_i, \mathbf{b}_i)}\right]
    \;\le\; \log \mathbb{E}_{Q^{\otimes n}}[\hat{Z}_n]
    \;=\; \log \mathbb{E}_Q[e^F],$$
  so the empirical log-mean-exp estimate is biased **downward** (strictly whenever $\hat{Z}_n$ is
  non-constant). Because this term enters the empirical Donsker–Varadhan estimator
  $\hat{I}_{\mathrm{DV}}^{(n)}(F) = \frac{1}{n}\sum_{i=1}^n F(\mathbf{z}_i) - \log \hat{Z}_n$ with
  a minus sign, subtracting a downward-biased quantity biases the fixed-critic empirical
  estimator **upward** relative to the population Donsker–Varadhan objective:
  $$\mathbb{E}_P[F] - \log \mathbb{E}_Q[e^F] \;\le\; \mathbb{E}\!\left[\hat{I}_{\mathrm{DV}}^{(n)}(F)\right].$$
  In particular, the empirical estimator can strictly overestimate the true mutual information
  $I(\mathbf{A}; \mathbf{B})$ on finite mini-batches (consistent with the positive bias of
  mini-batch MINE gradients analyzed in Belghazi et al., ICML 2018, and Song & Ermon, ICLR 2020,
  which motivates the exponential moving average denominator correction discussed in the next
  sentence of Appendix A.2).

- **Formalized counterexamples (`Papers/arxiv_2608_21380/DonskerVaradhan.lean`)**:
  - `Papers.arxiv_2608_21380.exists_bool_empLogMeanExp_strict_downward_bias_batchTwo`: on a
    non-degenerate probability space at mini-batch size $n = 2$, exhibits a bounded measurable
    critic $F$ for which
    $\mathbb{E}_{Q^{\otimes 2}}[\mathrm{empLogMeanExp}_F] < \log \mathbb{E}_Q[e^F]$.
  - `Papers.arxiv_2608_21380.exists_roboShape_dvCriticNet_empDVEst_gt_mutualInfoRV`: constructs
    norm-bounded $512$-dimensional voxel embeddings compressed by an explicit
    `FeedforwardProj sonataDim 256 128 roboShapeDim` ($512 \to 256 \to 128 \to 64$) network, a
    label variable with $I_P(\phi_\Theta(X); Y) = \log 2$, and a $(64, 32)$ ReLU neural critic
    `DVCriticNet (roboShapeDim + 1) 64 32` such that at mini-batch size $n = 2$ the empirical
    log-mean-exp term is strictly biased downward while the expected empirical Donsker–Varadhan
    estimate strictly exceeds both the population objective $\mathcal{J}_{\mathrm{DV}}(F)$ and the
    true mutual information $\log 2$.
  - `Papers.arxiv_2608_21380.exists_indep_roboShape_dvCriticNet_batchTwo_pos`: constructs
    independent compressed RoboShape embeddings and labels ($I_P(\phi_\Theta(X); Y) = 0$) where
    at mini-batch size $n = 2$ both the fixed-critic upward bias over $\mathcal{J}_{\mathrm{DV}}(F)$
    and the expected batch-maximized estimate over `{DVCriticNet.const 0, net}` are strictly
    positive ($> 0 = I_P(\phi_\Theta(X); Y)$).

- **Formalized sharp statements (`Papers/arxiv_2608_21380/DonskerVaradhan.lean`)**:
  - `Papers.arxiv_2608_21380.integral_empPartFun_eq` and
    `Papers.arxiv_2608_21380.integral_emaIter_eq`: exact unbiasedness of the empirical partition
    average and its exponential moving average recursion.
  - `Papers.arxiv_2608_21380.integral_empLogMeanExp_le_log_integral_exp`: sharp downward Jensen
    bound $\mathbb{E}_{Q^{\otimes n}}[\mathrm{empLogMeanExp}_F] \le \log \mathbb{E}_Q[e^F]$ for all
    $n \ge 1$.
  - `Papers.arxiv_2608_21380.dvMIObj_le_integral_empDVEst` and
    `Papers.arxiv_2608_21380.dvMIObj_le_integral_empDVEst_of_bdd`: sharp upward finite-sample
    bound $\mathcal{J}_{\mathrm{DV}}(F) \le \mathbb{E}[\mathrm{empDVEst}_F]$ on independent joint
    and marginal mini-batches of size $n \ge 1$.

## Source & Attribution

- **Title**: *RoboShape: Information-Theoretic Point Cloud Representations for Privacy-Aware Robot Perception*
- **Author(s)**: Oguzhan Baser, Mirac Sozen, Kaan Kale, Sandeep Chinchali, Sriram Vishwanath
- **Copyright**: Copyright © 2026 Oguzhan Baser, Mirac Sozen, Kaan Kale, Sandeep Chinchali, Sriram Vishwanath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21380 (`arXiv:2608.21380v1`); arXiv cs.RO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems in `Papers/arxiv_2608_21380/` are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2608_21380`, with zero external custom axioms.

- **Formalized mathematical content (Sections 3–4 and Appendices A, C, D)**:
  - Spatial 3D point cloud voxelization on `EuclideanSpace ℝ (Fin 3)`, cell partition identities,
    $\sqrt{3}\,\delta$ intra-voxel diameter bounds, and majority-vote voxel semantic label
    aggregation (`Defs.lean`).
  - Exact parameterization and Lipschitz/measurability properties of the three-layer ReLU
    projection head $\phi_\Theta: \mathbb{R}^{512} \to \mathbb{R}^{256} \to \mathbb{R}^{128} \to
    \mathbb{R}^{64}$ ($8\times$ compression, $87.5\%$ dimension reduction, $172{,}480$ trainable
    parameters) and the two-hidden-layer $(64, 32)$ ReLU Donsker–Varadhan critic networks
    $F_{\omega_i}$ (`Defs.lean`).
  - Exact Kullback–Leibler characterization of mutual information (Eq. 4), the Donsker–Varadhan
    variational representation over all integrable functions with finite exponential marginal
    moment (Eqs. 3 and 5) with Gibbs log-density optimality characterization, restricted
    hypothesis-class and neural `DVCriticNet` lower bounds $\hat{I}_{\mathcal{F}} \le I$,
    empirical partition-function and exponential moving average (EMA) unbiasedness, and the sharp
    finite-sample Jensen log-mean-exp bias inequalities (`DonskerVaradhan.lean`).
  - Unconditional finiteness $I(X; L) \le H(L) \le \log |\mathcal{L}| < \infty$ for continuous
    Euclidean features paired with finite discrete semantic labels, data processing inequalities
    for task utility and sensitive room-type leakage (Eqs. 6–8), bilevel minimax zero-leakage
    characterization via statistical independence (including non-positivity of every
    `DVCriticNet (d₁ + d₂) h₁ h₂` on almost-everywhere norm-bounded Euclidean embeddings
    concatenated via `concatEuclidean`), exact product-marginal distribution of in-batch
    derangement label shuffling, cross-scene voxel-level independence tensorization and mini-batch
    averaging (Appendix A.5), extended-real (`EReal`) multi-objective rate-utility-privacy Pareto
    optimality across discrete and continuous sensitive attributes (mapping infinite privacy
    leakage under $\mu > 0$ to $-\infty$; Eq. 2 and Appendix A.6), and explicit $172{,}480$-parameter
    ReLU MLP disentanglement on linearly separable task/private embedding subspaces
    (`PrivacyShaping.lean`).
- **Outside formal scope (Section 5 and Appendices B, E, F)**:
  - Empirical dataset benchmarks (AUROC curves, t-SNE plots, and empirical training trajectories on
    ScanNet, Matterport3D, and ARKitScenes), pre-trained `Sonata` checkpoint weights, and
    closed-loop NVIDIA Isaac Gym PPO navigation simulations are numerical experiments rather than
    mathematical theorems.

## Module Structure & Source Correspondence

| Module | Paper Sections (`arXiv:2608.21380v1`) | Mathematical Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_21380/Defs.lean` | §3 (`eq:voxel_embed`, `eq:objective`), §4 (`eq:dv`), App. C (`fig:voxel_diversity`), App. D | 3D Euclidean voxel grid partition, majority-vote label assignment, `FeedforwardProj` ($512 \to 256 \to 128 \to 64$, $172{,}480$ parameters) & signed-channel affine realizability `FeedforwardProj.ofAffine`, `DVCriticNet`, population & empirical Donsker–Varadhan functionals, and extended-real (`EReal`) `roboShapeObjective` / `utilityPrivacyObjective` (sending infinite privacy leakage under $\mu > 0$ to $-\infty$). |
| `Papers/arxiv_2608_21380/DonskerVaradhan.lean` | §4 (`eq:dv`), App. A.1–A.2 (`eq:mi_kl_app`, `eq:dv_kl_app`), App. D | KL representation of mutual information, full $L^1$ and bounded-measurable Donsker–Varadhan variational identities, Gibbs density equality criterion, neural `DVCriticNet (d₁ + d₂) 64 32` lower bounds on norm-bounded Euclidean embeddings, EMA partition recursion unbiasedness, finite-sample Jensen bias direction, and batch-size $n = 2$ counterexamples for Appendix A.2. |
| `Papers/arxiv_2608_21380/PrivacyShaping.lean` | §3 (`eq:objective`), §4, App. A.3–A.6 (`eq:dpi`, `eq:dpi_utility`, `eq:dpi_privacy`), App. D | Finite-label bound $I(X; L) \le H(L) \le \log \lvert\mathcal{L}\rvert$, utility/privacy data processing inequalities, minimax independence characterization $\hat{I}_{\mathcal{F}}(Z; S) = 0 \iff Z \perp S$ & `concatEuclidean` `DVCriticNet` non-positivity, derangement label-shuffling marginal law, voxel-level independence tensorization, extended-real Pareto optimality across discrete or continuous sensitive attributes, and explicit ReLU MLP subspace disentanglement (`subspaceProjNet_disentangles`, `exists_roboShape_voxel_disentanglement_witness`). |
| `Papers/arxiv_2608_21380.lean` | Umbrella | Re-exports `Defs`, `DonskerVaradhan`, and `PrivacyShaping`. |
