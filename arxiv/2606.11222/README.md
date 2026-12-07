# A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a Trade-Off Triangle for Scalar Summaries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dmitriy Kompaneets**, *A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a Trade-Off Triangle for Scalar Summaries* (`arXiv:2606.11222v1`).

> **Important Notice:** All sound definitions, lemmas, and theorems of `arXiv:2606.11222v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), while **three key claims in `arXiv:2606.11222v1` are formally refuted** by completely verified standard-Lean-axioms counterexample theorems on canonical carriers (with accompanying standing-hypothesis non-vacuity witnesses):
> 1. **Theorem 2** (Section 6, Trade-Off Triangle no-go theorem, lines 188–202);
> 2. **Theorem 3(iv)** (Section 9, bare-Gram $|S|$-monotonicity and multiplicative $O(\varepsilon)$ error claims, lines 348 and 360–363);
> 3. **Corollary 4** (Section 9, parameter-free monotonic recovery of breadth from DPP-MAP log-volume, lines 366–372).
>
> See [Formalization Notes](#formalization-notes) for full mathematical details, exact theorem names, and minor repairable formalization notes.

## Formalization Notes

This file records the mathematical discrepancies and refuted claims identified while formalizing
**Dmitriy Kompaneets**, *A Geometric Profile of Semantic Information in Text: Frame-Conditional
Uniqueness and a Trade-Off Triangle for Scalar Summaries* (`arXiv:2606.11222v1`,
`geometric_profile_semantic_information.tex`), together with their
compiling Lean 4 disproofs, standing-hypothesis non-vacuity witnesses, and adjusted formulations under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Part I: Refuted Key Claims

### 1. Theorem 2: Trade-Off Triangle No-Go Theorem

- **Source location (`arXiv:2606.11222v1`)**: Section 6 ("The No-Go Theorem: Trade-Off Triangle"),
  Theorem 2, `geometric_profile_semantic_information.tex:188-202` (with
  definitions of `{S(·; Φ)}`, `(A)`, `(O)`, `(R)` on lines 170–186).
- **Source statement**: For any $\varepsilon_A < 1/2$ and $\delta_A, \delta_O, \delta_R \in (0, 1/2)$,
  no scalar in the parametric family
  $$S(T; \Phi) = \Phi\bigl(\varphi_N(N(T); \mathcal{R}),\, \varphi_B(B(T); \mathcal{R}),\,
    \varphi_I(I(T); \mathcal{R})\bigr)$$
  satisfies more than one of `(A)` (analytic stability), `(O)` (ordinal robustness with bootstrap
  mean pass rate $> 0.5 + \delta_O$ and $\ge \lceil (1 - \delta_O)|\mathcal{B}| \rceil$ checks
  surviving Benjamini–Hochberg correction at $\alpha = 0.05$), and `(R)` (cross-representation
  comparability via CKA and Spearman rank correlation on a shared reference set $\mathcal{R}$) on
  all non-degenerate benchmarks. The proof (line 195) further claims that among normalizations
  parameterized by a reference set, the only Lipschitz choice is min-max (or an affine
  transformation thereof).
- **Analysis**:
  1. Both `(O)` and `(R)` depend on $S$ solely through its strict ordinal rankings (pairwise
     comparisons $S(T_2) < S(T_1)$ and Spearman rank correlation), so both `(O)` and `(R)` are
     **invariant** under post-composition by any strictly increasing map $\psi: \mathbb{R} \to
     \mathbb{R}$.
  2. For any bounded base aggregator $\Phi_0$ in $\{S(\cdot; \Phi)\}$ mapping into $[0, 1]$ on
     shared reference sets $(\mathcal{R}_N, \mathcal{R}_B, \mathcal{R}_I)$, setting
     $\eta = \min(\varepsilon_A / 2, \delta_A) \in (0, 1)$ and defining
     $$\Phi_\eta(u, v, w) := (1 - \eta) + \eta\,\Phi_0(u, v, w)$$
     remains inside $\{S(\cdot; \Phi)\}$ on the exact same shared reference sets, maps into
     $[1 - \eta, 1] \subset (1/2, 1]$, and therefore automatically satisfies `(A.1)`
     ($|S(T) - S(T')| \le \eta \le \varepsilon_A / 2 \le \varepsilon_A \cdot S(T)$) and `(A.2)`
     (with $f(u, v) = (u + v)/2$, $|S(T_1 \oplus T_2) - f(S(T_1), S(T_2))| \le \eta \le \delta_A$),
     while preserving both `(O)` and `(R)` identically.
  3. On line 195, the non-affine smooth normalization
     $\varphi(\mathcal{R}, x) = \frac{4}{\pi}\arctan(\varphi^{\mathrm{mm}}(x; \mathcal{R}))$ is
     endpoint-calibrated ($\min \mathcal{R} \mapsto 0$, $\max \mathcal{R} \mapsto 1$), strictly
     increasing, uniformly bounded, and globally Lipschitz on every non-degenerate reference set.
- **Lean disproofs and non-vacuity witness (`Papers.arxiv_2606_11222.TradeOffTriangle`)**:
  - `Papers.arxiv_2606_11222.refute_tradeOffTriangle_noGo`: general disproof showing affine
    compression inside $\{S(\cdot; \Phi)\}$ unconditionally achieves `(A)` while preserving `(O)`
    (via `Statistics.bhCount`) and `(R)` (via `linearCKA` and `spearmanCorr`).
  - `Papers.arxiv_2606_11222.tradeOffTriangle_counterexample_nonvacuous`: concrete non-degenerate
    benchmark ($K = 3$ texts, $m = 2$ checks, $B = 5$ resamples, two distinct $3 \times 2$
    embedding matrices with `linearCKA` $= 25/\sqrt{760} \in (1/2, 1)$, distinct raw profiles,
    shared reference sets, non-trivial paraphrase relation and concatenation) where `(A) ∧ (O) ∧ (R)`
    hold simultaneously for every $\varepsilon_A, \delta_A, \delta_O, \delta_R \in (0, 1/2)$.
  - `Papers.arxiv_2606_11222.exists_nonAffine_strictMono_lipschitz_refNorm`: refutation of the
    line-195 Lipschitz-uniqueness assertion.
- **Omitted downstream claims**: No conditional wrapper asserting the refuted no-go incompatibility
  is formalized. The two practical scalars $S_{\mathrm{minmax}}$ and $S_{\mathrm{rank}}$ of
  Section 7 and their sound analytical/ordinal properties are formalized independently.

---

### 2. Theorem 3(iv): Bare-Gram $|S|$-Monotonicity and Multiplicative $O(\varepsilon)$ Error

- **Source location (`arXiv:2606.11222v1`)**: Section 9 ("Variational Characterization of Breadth"),
  Theorem 3, part (iv), `geometric_profile_semantic_information.tex:348`
  and Proof sketch, `geometric_profile_semantic_information.tex:360-363`.
- **Source statement**: Part (iv) asserts the existence of universal functions $h(|S|, c)$ and
  $h'(|S|, c)$ such that $\log \det G_S = h(|S|, c) \cdot (1 + O(\varepsilon))$ and
  $B_S = h'(|S|, c) \cdot (1 + O(\varepsilon))$, with both $h$ and $h'$ strictly increasing in
  $|S|$ and strictly decreasing in $c \in [0, 1)$, identifying
  $$h(|S|, c) = \log\bigl(1 + (|S| - 1)c\bigr) + (|S| - 1)\log(1 - c)$$
  on line 361.
- **Analysis**:
  1. **Direction of $|S|$-monotonicity**: While $h'(m, c) = D_{\mathrm{eff}}(G^{\mathrm{iso}}_m(c))
     \cdot R^{\mathrm{iso}}(m, c)$ is strictly increasing in $m \ge 1$ and strictly decreasing in
     $c \in [0, 1)$, and $h(m, c)$ is strictly decreasing in $c \in [0, 1)$ for $m \ge 2$, the bare
     unit-diagonal Gram log-determinant $h(m, c)$ is **never** increasing in $m$:
     - At $c = 0$, $h(m, 0) = 0$ is constant for all $m \ge 1$.
     - For any $c \in (0, 1)$ and $m \ge 1$,
       $$h(m + 1, c) - h(m, c) = \log\!\left(1 - \frac{m c^2}{1 + (m - 1)c}\right) < 0,$$
       so $h(m, c)$ is strictly **decreasing** in $m$.
     It is instead the quality-weighted objective $2 |S| \log q + h(|S|, c)$ that increases with
     $|S|$ while the marginal quality gain exceeds the correlation penalty.
  2. **Multiplicative $O(\varepsilon)$ error at $c = 0$**: Because $h(m, 0) = 0$ identically, any
     multiplicative approximation $h(m, 0) \cdot (1 + O(\varepsilon))$ collapses to $0$, whereas
     for every $\varepsilon \in (0, 1)$ the $\varepsilon$-perturbed unit cloud
     $x_0 = (1, 0), x_1 = (\varepsilon, \sqrt{1 - \varepsilon^2})$ satisfies
     $|\langle x_0, x_1 \rangle - 0| \le \varepsilon$ yet $\log \det G_S = \log(1 - \varepsilon^2)
     < 0$.
- **Lean disproofs and sound counterparts (`Papers.arxiv_2606_11222.VariationalBreadthRefutation`)**:
  - `Papers.arxiv_2606_11222.refute_dppBreadth_part_iv_mono` and
    `Papers.arxiv_2606_11222.dppIsoLogDet_one_half_two_lt_one`: disproofs of $|S|$-monotonicity
    of $h(|S|, c)$ (with exact strict decrease proved in
    `Papers.arxiv_2606_11222.dppIsoLogDet_strictAnti_size`).
  - `Papers.arxiv_2606_11222.refute_dppBreadth_part_iv_multError` (on
    `Papers.arxiv_2606_11222.perturbedTwoCloud`): disproof of multiplicative $O(\varepsilon)$
    approximation at $c = 0$.
  - Sound parts proved: `Papers.arxiv_2606_11222.dppIsoLogDet_strictAnti_corr`,
    `Papers.arxiv_2606_11222.dppIsoBreadth_strictAnti_corr`,
    `Papers.arxiv_2606_11222.dppIsoBreadth_strictMono_size`, and
    `Papers.arxiv_2606_11222.dppIsoWeightedLogDet_lt_succ_iff`.
- **Omitted downstream claims**: Corollary 4 is formally refuted below rather than derived from the
  bare-Gram monotonicity claim.

---

### 3. Corollary 4: Parameter-Free Monotonic Recovery of Breadth

- **Source location (`arXiv:2606.11222v1`)**: Section 9 ("Variational Characterization of Breadth"),
  Corollary 4, `geometric_profile_semantic_information.tex:366-372`.
- **Source statement**: Under the conditions of Theorem 3, the DPP-MAP log-volume
  $V(T) := \log \det L_{S^*(T)} - 2 \sum_{i \in S^*(T)} \log q_i$ recovers the breadth coordinate
  up to a monotonic transformation and $O(\varepsilon)$ error.
- **Analysis**: Because $V(T) = \log \det G_{S^*(T)}$ decreases with $|S^*|$ for $c > 0$ (and stays
  constant at $0$ for $c = 0$) whereas breadth $B_{S^*}$ increases with $|S^*|$, $V$ and $B_{S^*}$
  are not co-monotone even at exact isotropy ($\varepsilon = 0$). Explicitly, on three unit-vector
  clouds in $\mathbb{R}^3$ with baseline `dppBaselineMu0` $\mu_0 = (-10, 0, 0)$, $P = I$, positive
  standard deviation $\sigma > 0$, line-324 exponential qualities $q_i > 0$, nonnegative cosines (so
  `dppTruncatedKernel = dppQualityKernel`), and global DPP-MAP optimum $S^* = \text{univ}$:
  - $A$: 2 orthonormal vectors ($m = 2, c = 0, \varepsilon = 0$) with $V(A) = 0$ and
    $B_{S^*}(A) = 2 - \sqrt{2} \approx 0.586$;
  - $B$: 3 symmetric unit vectors $(97/99, 14/99, 14/99)$ and cyclic permutations
    ($m = 3, c = 2912/9801, \varepsilon = 0$) with $V(B) < 0 = V(A)$ and
    $B_{S^*}(B) > 0.65 > B_{S^*}(A)$;
  - $C$: 2 unit vectors $(1, 0, 0), (3/5, 4/5, 0)$ ($m = 2, c = 3/5, \varepsilon = 0$) with
    $V(C) = \log(16/25) < 0 = V(A)$ and $B_{S^*}(C) < B_{S^*}(A)$.
  Comparing $A$ vs. $B$ refutes any non-decreasing recovery map, and comparing $A$ vs. $C$ refutes
  any non-increasing recovery map (even allowing an error band of $1/50$).
- **Lean disproof and non-vacuity witness (`Papers.arxiv_2606_11222.VariationalBreadthRefutation`)**:
  - `Papers.arxiv_2606_11222.refute_cor_dpp_monotonic_recovery`: disproof of exact monotone,
    exact antitone, and $1/50$-approximate monotonic recovery across `dppCloudA`, `dppCloudB`,
    `dppCloudC`.
  - `Papers.arxiv_2606_11222.dppVariational_nonvacuity_witness`: standing-hypothesis non-vacuity
    witness verifying unit norms, nonnegative cosines, $\sigma > 0$, $q_i > 0$,
    `dppTruncatedKernel = dppQualityKernel`, and `IsDPPMAPOptimal ... Finset.univ` on all three
    clouds.
  - Sound algebraic and invariance identities proved: `dppLogVolume_eq_log_det_gram`,
    `dppLogVolume_comp_perm`, `det_dppGramMatrix_eq_zero_of_eq`,
    `det_dppQualityKernel_eq_zero_of_eq`.
- **Omitted downstream claims**: None beyond the monotonic-recovery assertion itself.

---

### Part II: Minor Repairable Statement Discrepancies

### 4. Section 3 / Appendix A: Raw-Cloud Continuity (Axiom 6) and Single-Segment Replication (Axiom 2)

- **Source location (`arXiv:2606.11222v1`)**: Section 3.1 (Axioms 2 and 6,
  `geometric_profile_semantic_information.tex:80,84`) and Appendix A
  (`geometric_profile_semantic_information.tex:429-441`).
- **Analysis**:
  1. Axiom 6 states that $I$ is "continuous in the embeddings", whereas the resulting SIL formula
     $I_E(X) = \|\mu_X - \mu_0\| \cdot \mathrm{rank}(C_X)$ is discontinuous whenever a raw
     embedding perturbation changes $\mathrm{rank}(C_X)$ (e.g. $X(t) = ((1, 0), (1, t))$ at
     $t = 0$, where $I_E(X(0)) = 0$ while $I_E(X(t)) \ge 1$ for $t \ne 0$). Appendix A (Steps 4–6)
     actually uses continuity of the reduced functional $s \mapsto F(\mu_0 + s v, C)$ in the shift
     variable $s \ge 0$ for fixed covariance $C$.
  2. Axiom 2 states that "exact replication of a segment does not increase $I$", whereas replicating
     a single segment in $X = (0, 2) \subset \mathbb{R}^1$ ($\mu_0 = 0$) to $X' = (0, 2, 2)$ moves
     the mean from $1$ to $4/3$ while preserving rank $1$, increasing $I_E$ from $1$ to $4/3$.
     Whole-cloud $r$-fold replication leaves $\mu_X$, $C_X$, and $I_E(X)$ invariant.
- **Lean counterexamples and repaired derivation (`Papers.arxiv_2606_11222.SemanticInformationLaw`)**:
  - Counterexamples: `Papers.arxiv_2606_11222.not_continuous_semanticInfoLaw` and
    `Papers.arxiv_2606_11222.semanticInfoLaw_single_replicate_increases`.
  - Repaired end-to-end derivation: `Papers.arxiv_2606_11222.IsSILMeanCovMeasure`,
    `Papers.arxiv_2606_11222.sil_meanCov_uniqueness`,
    `Papers.arxiv_2606_11222.sil_meanCov_uniqueness_pos`, and
    `Papers.arxiv_2606_11222.semanticInfoLaw_replicateCloud`.

---

### 5. Theorem 3(iii): Trailing $|S|^{-1}$ Factor in the Near-Isotropic Radial Spread $R(S)$

- **Source location (`arXiv:2606.11222v1`)**: Section 9, Theorem 3,
  part (iii), `geometric_profile_semantic_information.tex:347` (with definition on line 343).
- **Analysis**: In the exact uniform-correlation model $\langle x_i, x_j \rangle = c$ ($i \ne j$)
  with $\|x_i\| = 1$, $\langle x_i, \mu_S \rangle / \|\mu_S\| = \|\mu_S\| =
  \sqrt{(1 + (|S| - 1)c)/|S|}$, so averaging over $i \in S$ yields
  $R(S) = 1 - \sqrt{(1 + (|S| - 1)c)/|S|}$ without the trailing factor of $|S|^{-1}$ printed on
  line 347.
- **Lean counterexample and amended theorems (`Papers.arxiv_2606_11222.VariationalBreadth`)**:
  - Counterexample: `Papers.arxiv_2606_11222.radialCosineSpread_fin_two_orth_ne_printed` on
    `Papers.arxiv_2606_11222.finTwoOrthonormalPair`.
  - Amended theorems: `Papers.arxiv_2606_11222.radialCosineSpread_of_equicorr`,
    `Papers.arxiv_2606_11222.abs_radialCosineSpread_sub_isoRadialSpread_le`,
    `Papers.arxiv_2606_11222.isoRadialSpread_strictMono_size`, and
    `Papers.arxiv_2606_11222.isoRadialSpread_strictAnti_corr`.

---

### 6. Appendix B.3–B.4: Concatenation Lower Bound (Bridging) and $\tau$-Sweep Monotonicity Direction

- **Source location (`arXiv:2606.11222v1`)**: Appendix B.3
  (`geometric_profile_semantic_information.tex:483-487`) and Appendix B.4
  (`geometric_profile_semantic_information.tex:491-495`, with Definition 1 on line 155).
- **Analysis**:
  1. **Resolution sweep direction (B.4)**: Because clustering merges pairs within cosine distance
     $1 - \tau$ (cosine similarity $\ge \tau$), increasing $\tau \in (0, 1]$ shrinks the merge
     radius $1 - \tau$ and causes $m_\tau$ to increase from $1$ to $k$ (matching the displayed
     limits on line 493). Thus $m_\tau$ is monotone **non-decreasing** in $\tau$ and monotone
     **non-increasing** in $\delta = 1 - \tau$, opposite to the prose "monotone non-increasing
     function of $\tau$" on lines 491 and 495.
  2. **Concatenation lower bound (B.3)**: For complete-linkage clique covers
     `cliqueCoverQuantumCount`, $\max(\kappa_\tau(X_1), \kappa_\tau(X_2)) \le
     \kappa_\tau(X_1 \oplus X_2) \le \kappa_\tau(X_1) + \kappa_\tau(X_2)$ holds unconditionally.
     By contrast, for sequential greedy representative deduplication `tauQuantumCount`, prepending
     a bridge vector $b = (1, 0)$ to $X_2 = ((4/5, 3/5), (4/5, -3/5))$ at $\tau = 7/10$ drops the
     count from $2$ to $1$.
- **Lean counterexamples and amended theorems (`Papers.arxiv_2606_11222.SemanticQuantumSweep`)**:
  - Sweep counterexamples: `Papers.arxiv_2606_11222.tauQuantumCount_not_antitone_on_Ioc` and
    `Papers.arxiv_2606_11222.cliqueCoverQuantumCount_not_antitone_on_Ioc` on
    `Papers.arxiv_2606_11222.sweepCounterexampleCloud`.
  - Sweep repairs: `Papers.arxiv_2606_11222.tauQuantumCount_mono`,
    `Papers.arxiv_2606_11222.tauQuantumCount_antitone_distThreshold`,
    `Papers.arxiv_2606_11222.cliqueCoverQuantumCount_mono`, and
    `Papers.arxiv_2606_11222.cliqueCoverQuantumCount_antitone_distThreshold`.
  - Concatenation repairs & bridging counterexample:
    `Papers.arxiv_2606_11222.max_le_cliqueCoverQuantumCount_concatCloud`,
    `Papers.arxiv_2606_11222.cliqueCoverQuantumCount_concatCloud_le_add`,
    `Papers.arxiv_2606_11222.cliqueCoverQuantumCount_concatCloud_eq_add_of_disjoint`,
    `Papers.arxiv_2606_11222.cliqueCoverQuantumCount_concatCloud_eq_left_of_exactContained`,
    `Papers.arxiv_2606_11222.tauQuantumCount_bridging_lower_bound_fails`, and
    `Papers.arxiv_2606_11222.cliqueCoverQuantumCount_bridging_satisfies_bound`.

## Source & Attribution

- **Title**: *A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a Trade-Off Triangle for Scalar Summaries*
- **Author / Creator**: Dmitriy Kompaneets (Independent Researcher)
- **Copyright**: Copyright © 2026 Dmitriy Kompaneets, retained under the Creative Commons Attribution 4.0 International license
- **Source**: https://arxiv.org/abs/2606.11222 — formalized from version `arXiv:2606.11222v1` (`geometric_profile_semantic_information.tex`, submitted 2026-05-27, updated 2026-06-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — canonical license summary: https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2606_11222/`, the umbrella module `Papers/arxiv_2606_11222.lean`, and the accompanying documentation files `README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:2606.11222v1` that translates the mathematical definitions, theorem statements, proofs, and counterexamples into machine-checked Lean 4 code.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original author Dmitriy Kompaneets is claimed or implied.

## Mathematical Scope

All sound mathematical definitions, lemmas, propositions, theorems, and appendix derivations in `arXiv:2606.11222v1` (Sections 2–7, Section 9, and Appendices A, B, and D) are formalized strictly inside `namespace Papers.arxiv_2606_11222`, together with formal disproofs for the three refuted claims above and formal counterexamples + adjusted formulations for minor formalization notes:

1. **Embedding representation & the Semantic Information Law (Sections 2–3, Appendix A)**:
   Empirical mean $\mu_T$ and covariance $C_T$ on `EuclideanSpace ℝ (Fin n)`, PSD property, $r$-fold cloud replication invariance, orthogonal equivariance, end-to-end uniqueness derivation on $F(\mu, C)$ via `Matrix.IsHermitian.spectral_theorem` (`sil_meanCov_uniqueness`, `sil_meanCov_uniqueness_pos`), non-degenerate benchmark `silBenchmarkCloud`, and raw-cloud counterexamples documenting Axiom 6 rank-drop discontinuity (`not_continuous_semanticInfoLaw`) and single-segment Axiom 2 increase (`semanticInfoLaw_single_replicate_increases`).
2. **Three-coordinate semantic profile & summarization information loss (Section 4, Appendix D)**:
   Cosine similarity/distance, Ledoit–Wolf shrinkage covariance $\Sigma_{\mathrm{LW}}$ and positive definiteness, Mahalanobis displacement $S_M$ and compressed novelty $N(T) = \log(1 + S_M(T))$, Roy–Vetterli effective rank on spectra and real symmetric matrices (`matrixEffectiveRank`) with general trace-square KL bound (`dim_sub_matrixEffectiveRank_le`), radial cosine spread $R(\tilde{T})$, end-to-end `cloudBreadth` wired directly to `embeddingCov`, 1-NN and 2-NN integration, three-coordinate profiles `cloudSemanticProfile1NN`/`cloudSemanticProfile2NN`, and Appendix D summarization loss diagnostics ($\Delta N, \Delta B, \Delta I, \Delta S, \Delta S_{\mathrm{rel}}, \cos_{\mathrm{dir}}, M_{\mathrm{drift}}, \Delta Q$) and regime predicates.
3. **The semantic quantum, density, spectrum, concatenation, and $\tau$-sweep (Section 5, Appendix B)**:
   Cosine-distance deduplication invariant (Section 5.1, Definition 1), `TauQuantumClustering`, three-regime trichotomy and profile reductions, quantum density $\rho_\tau$ and $\tau$-saturation (Definition 2), quantum spectrum $\Sigma_\tau$ and spectral statistics (Definition 3), genuine complete-linkage clique-cover concatenation bounds $\max(\kappa_\tau(X_1), \kappa_\tau(X_2)) \le \kappa_\tau(X_1 \oplus X_2) \le \kappa_\tau(X_1) + \kappa_\tau(X_2)$ with disjoint and exact-containment equalities, sequential greedy `tauQuantumCount` with bridging counterexample, and resolution-sweep $\tau$-curve monotonicity repair.
4. **Trade-Off Triangle refutation & two recommended scalars (Sections 6–7)**:
   Min-max and percentile-rank normalizations, $\varepsilon$-floor percentile-rank normalization, weighted geometric-mean composite scalars $S_{\mathrm{minmax}}$ and $S_{\mathrm{rank}}$ with recommended parameters $(\alpha, \beta, \gamma) = (0.5, 3.0, 1.0)$, $\varepsilon = 0.05$, $\tau = 0.70$, faithful definitions of `(A)`, `(O)` (via `Statistics.bhCount`), and `(R)` (via `linearCKA` and `spearmanCorr`), and the formal refutation of Theorem 2 (`refute_tradeOffTriangle_noGo`, `tradeOffTriangle_counterexample_nonvacuous`, `exists_nonAffine_strictMono_lipschitz_refNorm`).
5. **Variational characterization of breadth via determinantal point processes (Section 9)**:
   Mahalanobis standard deviation and exponential quality $q_i$, cosine Gram and quality-weighted/truncated DPP kernels, exact log-determinant decomposition, genuine Hermitian eigenvalue log-det identity (`log_det_eq_sum_log_eigenvalues`), exact sorted equicorrelation spectrum (`eigenvalues₀_equicorrGram`) and Weyl spectral concentration (`weyl_nearIsotropic_eigenvalues₀`), genuine perturbed matrix effective-rank bound (`card_sub_matrixEffectiveRank_dppGramMatrix_le`), repaired radial cosine spread `isoRadialSpread` with counterexample to the printed trailing $|S|^{-1}$ factor (`radialCosineSpread_fin_two_orth_ne_printed`), sound parts of Theorem 3(iv) and Corollary 4, and formal refutations of Theorem 3(iv)'s bare-Gram $|S|$-monotonicity and multiplicative error and Corollary 4's monotonic recovery claim.

Empirical corpus evaluations and benchmark tables (Section 8 and Appendices C and E: sentence-transformer measurements on the 23 synthetic categories, 5 Project Gutenberg novels, SummEval, and XSum ROUGE tables) are experimental data analyses rather than deductive mathematical theorems.

See [Formalization Notes](#formalization-notes) for the full record of refuted claims and minor repairable statement discrepancies in `arXiv:2606.11222v1`.

## Module Structure

| Paper Section (`arXiv:2606.11222v1`) | Lean Module | Key Declarations (`Papers.arxiv_2606_11222.*`) |
|:--- |:--- |:--- |
| Sections 2–3 & Appendix A (lines 52–100, 427–441): Notation, SIL & Theorem 1 | `Papers.arxiv_2606_11222.SemanticInformationLaw` | `embeddingMean`, `embeddingCov`, `replicateCloud`, `semanticInfoLaw`, `IsSILMeanCovMeasure`, `sil_meanCov_uniqueness`, `sil_meanCov_uniqueness_pos`, `sil_frame_uniqueness`, `silBenchmarkCloud`, `not_continuous_semanticInfoLaw`, `semanticInfoLaw_single_replicate_increases` |
| Section 4 (lines 102–147): Novelty, breadth, integration & semantic profile | `Papers.arxiv_2606_11222.SemanticProfile` | `cosineSim`, `cosineDist`, `ledoitWolfCov`, `ledoitWolfCov_posDef`, `mahalanobisShift`, `semanticNovelty`, `effectiveRank`, `matrixEffectiveRank`, `dim_sub_matrixEffectiveRank_le`, `radialCosineSpread`, `cloudBreadth`, `firstNNIntegration`, `secondNNIntegration`, `SemanticProfileCoord`, `cloudSemanticProfile1NN`, `cloudSemanticProfile2NN` |
| Appendix D (lines 563–598): Summarization information loss | `Papers.arxiv_2606_11222.SummarizationLoss` | `deltaNovelty`, `deltaBreadth`, `deltaIntegration`, `deltaScalar`, `deltaScalarRel`, `directionalCosine`, `mahalanobisDrift`, `deltaQuantumCount`, `IsFaithfulSummaryRegime`, `IsPartialSummaryRegime`, `IsLossySummaryRegime`, `IsOffTopicSummaryRegime` |
| Section 5 & Appendix B.1–B.2 (lines 148–167, 443–479): Quantum, density & spectrum (Defs. 1–3) | `Papers.arxiv_2606_11222.SemanticQuantum` | `IsTauDeduplicated`, `TauQuantumClustering`, `IsSubQuantumRegime`, `IsSingleQuantumRegime`, `IsMultiQuantumRegime`, `quantum_regime_trichotomy`, `cloudBreadth_eq_zero_of_isSubQuantumRegime`, `quantumDensity`, `IsTauSaturated`, `quantumSpectrumFinset`, `one_sub_tau_le_quantumSpectrumMin`, `orthoThreeClustering`, `redundantMergeClustering` |
| Appendix B.3–B.4 (lines 481–502): Concatenation bounds & $\tau$-sweep | `Papers.arxiv_2606_11222.SemanticQuantumSweep` | `concatCloud`, `sharedSemanticUnits`, `IsTauCliqueCover`, `cliqueCoverQuantumCount`, `max_le_cliqueCoverQuantumCount_concatCloud`, `cliqueCoverQuantumCount_concatCloud_le_add`, `cliqueCoverQuantumCount_concatCloud_eq_add_of_disjoint`, `cliqueCoverQuantumCount_mono`, `tauQuantumCount`, `tauQuantumCount_mono`, `tauQuantumCount_not_antitone_on_Ioc`, `tauQuantumCount_bridging_lower_bound_fails` |
| Sections 6–7 (lines 168–257): Theorem 2 refutation & scalars $S_{\mathrm{minmax}}, S_{\mathrm{rank}}$ | `Papers.arxiv_2606_11222.TradeOffTriangle` | `minMaxNorm`, `rankNorm`, `epsRankNorm`, `weightedGeomMean`, `scalarMinMax`, `scalarRank`, `profileScalar`, `SatisfiesPropertyA`, `SatisfiesPropertyO`, `SatisfiesPropertyR`, `linearCKA`, `spearmanCorr`, `refute_tradeOffTriangle_noGo`, `tradeOffTriangle_counterexample_nonvacuous`, `exists_nonAffine_strictMono_lipschitz_refNorm` |
| Section 9 (lines 318–358): DPP setup & Theorem 3(i)–(iii) | `Papers.arxiv_2606_11222.VariationalBreadth` | `dppMahalanobisStd`, `dppQuality`, `dppGramMatrix`, `dppQualityKernel`, `log_det_dppQualityKernel`, `log_det_eq_sum_log_eigenvalues`, `equicorrGram`, `eigenvalues₀_equicorrGram`, `weyl_nearIsotropic_eigenvalues₀`, `card_sub_matrixEffectiveRank_dppGramMatrix_le`, `isoRadialSpread`, `radialCosineSpread_of_equicorr`, `radialCosineSpread_fin_two_orth_ne_printed` |
| Section 9 (lines 348, 359–377): Theorem 3(iv) & Corollary 4 sound results and refutations | `Papers.arxiv_2606_11222.VariationalBreadthRefutation` | `dppIsoLogDet`, `dppIsoBreadth`, `dppGramBreadth`, `dppIsoBreadth_strictMono_size`, `dppIsoLogDet_strictAnti_size`, `dppIsoWeightedLogDet_lt_succ_iff`, `dppLogVolume_eq_log_det_gram`, `IsDPPMAPOptimal`, `refute_dppBreadth_part_iv_mono`, `refute_dppBreadth_part_iv_multError`, `refute_cor_dpp_monotonic_recovery`, `dppVariational_nonvacuity_witness` |
| Umbrella | `Papers.arxiv_2606_11222` | Re-exports all eight paper modules above |
