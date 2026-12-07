# A Spectral-Based ISS Small-Gain Theorem for Boundary Control Systems with Infinite Couplings (`arXiv:2604.11031v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Yassine El Gantouh, Jun Zheng,
Guchuan Zhu, and Dingshi Li, *A Spectral-based ISS small-gain theorem for boundary control systems
with infinite couplings*.

## Formalization Notes

Reference source: `Yassine_ISS.tex` (Yassine El Gantouh,
Jun Zheng, Guchuan Zhu, Dingshi Li, *A Spectral-based ISS small-gain theorem for boundary control
systems with infinite couplings*, `arXiv:2604.11031v1`, CC BY 4.0).

Only active compiled TeX strictly preceding `\end{document}` (`line 1531`, with mathematical body
in `lines 1–1304` and bibliography in `lines 1311–1529`) is covered below.

### 1. Uniform cone resolvent lower bound in Assumption `(A1)` (eq. `(3.4)`, `lines 484–487`)

- **Source location**: Section 3, Theorem 3.1, Assumption `(A1)` (eq. `(3.4)`, `lines 484–487`).
- **Note**: `(A1)` requires a single constant $c > 0$ such that
  $\|R(\lambda, A) x\| \ge c \|x\|$ for *all* $\lambda \ge \lambda_0$ and $x \in X_+$. On any
  nontrivial Banach lattice $X$ and any $C_0$-semigroup $T$, Hille–Yosida bounds give
  $\|R(\lambda, A) x\| \le M (\lambda - \omega)^{-1} \|x\| \to 0$ as $\lambda \to +\infty$, so no
  $\lambda$-independent constant $c > 0$ can exist for all $\lambda \ge \lambda_0$.
- **Lean counterexample**: [`not_exists_uniform_resolvent_lower_bound_of_nontrivial`](Papers/arxiv_2604_11031/PositiveOperatorCalculus.lean)
  and [`not_exists_uniform_resolvent_lower_bound_of_isResolventPositive`](Papers/arxiv_2604_11031/PositiveOperatorCalculus.lean) prove
  $\neg \exists c > 0,\, \forall \lambda \ge \lambda_0,\, \forall x \ge 0,\, c \|x\| \le \|R(\lambda, A) x\|$
  for every nontrivial Banach lattice $X$, every $C_0$-semigroup $T$ (or densely defined resolvent-positive operator $A$), and every $\lambda_0 \in \mathbb{R}$.
- **Amended formalization**: `BoundaryCouplingAssumptions` assumes the single-point Arendt
  condition $c \|x\| \le \|R(\lambda_0, A) x\|$ at $\lambda_0 > s(A)$ (sufficient for Arendt's
  generation theorem [`arendt_positive_semigroup_of_isResolventPositive_lower_bound`](Papers/arxiv_2604_11031/PositiveOperatorCalculus.lean)).
  Via [`exists_resolvent_lower_bound_of_spectralBound_lt`](Papers/arxiv_2604_11031/PositiveOperatorCalculus.lean) and
  [`zeroResolventLowerConst`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean), this propagates to a $\lambda$-dependent
  lower bound at every $\lambda > s(A)$ (retaining the exact constant `c` at $\lambda = 0$ for any
  explicit `(A1)` witness `(lambda0, c)` with $0 \le \lambda_0$ in
  [`main_iss_estimate_of_nonneg_lambda0`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean),
  instantiated on $J = \mathbb{N}$ with `(lambda0, c) = (0, 1)` in
  [`halfLine_main_iss_estimate_of_nonneg_lambda0`](Papers/arxiv_2604_11031/AbstractInfiniteWitness.lean)).

### 2. Range of $B$ relative to $W_{-1, A}$ in Lemma 4.5 (eqs. `(4.15)–(4.16)`, `lines 701–733`)

- **Source location**: Section 4, Lemma 4.5, eqs. `(4.15)–(4.16)`.
- **Note**: $W_1$ is defined as the closure of $D(A) = \ker G$ in $Z := D(\tilde{A})$, and
  $W_{-1, A} := (s I - A_{-1}) W_1$. Because $G : Z \to Y$ is continuous, $\ker G$ is already closed
  in $Z$, so $W_1 = D(A)$ and $W_{-1, A} = \mathrm{ran}(\mathrm{embed}_A)$. Since $\mathrm{ran}\, B \cap X = \{0\}$
  and $B = (s I - A_{-1}) D_s$ with $G D_s = I_Y$, we have $\mathrm{ran}\, B \not\subseteq W_{-1, A}$
  whenever $Y$ is nontrivial.
- **Lean counterexample**: [`not_range_boundaryControlOp_subset_WExtrapolatedUncoupled`](Papers/arxiv_2604_11031/CoupledBoundaryControl.lean)
  proves under `[Nontrivial Y]` that there exists $y \in Y$ with `boundaryControlOp y` not in
  `WExtrapolatedUncoupled`.
- **Amended formalization**: [`jaZEquiv`](Papers/arxiv_2604_11031/CoupledBoundaryControl.lean) establishes the global
  topological isomorphism $J^A : Z_{-1, A} \xrightarrow{\sim} Z_{-1, \mathcal{A}}$ directly on
  the extrapolated Greiner spaces, factoring $B_{\mathcal{A}} := J^A B \in \mathcal{L}(Y, Z_{-1, \mathcal{A}})$
  and identifying $B_{\mathcal{A}}$ with the canonical Greiner boundary control operator of
  $(\tilde{A}, G - P)$ in [`coupledBoundaryControlOp_eq_greiner`](Papers/arxiv_2604_11031/CoupledBoundaryControl.lean).

### 3. Missing interval-length factors in Corollary 5.1 eq. `(5.19)` (`line 1159`)

- **Source location**: Section 5, Corollary 5.1, eq. `(5.19)` (`line 1159`).
- **Note**: Eq. `(5.19)` writes $\|D_0\| \le e^{\bar{l}\bar{\gamma}/v_{\min}}$, omitting the
  edge-length and delay-interval $L^1$ integration factors $\bar{l} = \sup_j l_j$ and
  $\bar{r} = \sup_j r_j$. Since $(e_0 h)_j(\theta, v) = h_j(v)$ integrates to
  $r_j \|h_j\|_V$ on $L^1((-r_j, 0) \times [v_{\min}, v_{\max}])$, choosing $r > 1$ makes
  $\|D_0\| \ge \bar{r} > 1 = e^0$ when $q \equiv 0$.
- **Lean counterexample**: [`exists_dirichletNetworkCLM_zero_norm_gt_exp`](Papers/arxiv_2604_11031/KineticNetworkISS.lean)
  exhibits a countably infinite kinetic network with $J = \mathbb{N}$, $l_j = 1$, $r_j = 2$,
  $v_{\min} = 1$, $v_{\max} = 2$, $q_j = 0$, mass-preserving $\beta_j \equiv 1$, strictly positive
  $M_{ij} = \frac{1}{16}(1/2)^{i+j+2}$ (with `HasColumnL1Bound` and row-sum $\ell^1$ summability),
  and $\eta_j(\theta) = \frac{\theta + 2}{8} I_V$ satisfying all Corollary 5.1 hypotheses including
  $C < 1$, where $e^{\bar{l}\bar{\gamma}/v_{\min}} = 1$ while $\|D_0\| \ge 2$.
- **Amended formalization**: [`norm_dirichletNetworkCLM_zero_le`](Papers/arxiv_2604_11031/KineticNetworkISS.lean) proves
  $\|D_0\| \le \max(\bar{l} e^{\bar{l}\bar{\gamma}/v_{\min}}, \bar{r})$, and
  [`network_iss_of_mass_conservation`](Papers/arxiv_2604_11031/KineticNetworkISS.lean) (together with
  [`networkScalar_iss_of_mass_conservation`](Papers/arxiv_2604_11031/KineticNetworkScalarISS.lean) on `U = V`) proves
  the full explicit $L^p$ and $L^\infty$ ISS estimate unconditionally.

### 4. Uniform cone resolvent lower bound on kinetic state space in Appendix Lemma A.1 (eqs. `(A.1)–(A.2)`, `lines 1210–1266`)

- **Source location**: Appendix A, Lemma A.1, eqs. `(A.1)–(A.2)`.
- **Note**: Lemma A.1 applies the First Mean Value Theorem pointwise
  in $(j, v)$ to select $\alpha_j = \alpha_j(v) \in (0, l_j)$ (and $k_j \in (0, r_j)$) and then
  takes $\bar{\alpha} := \sup_j \alpha_j$ outside the integral, yielding a uniform lower bound
  $\|R(\lambda, A) (f, \varphi)^\top\| \ge c \|(f, \varphi)^\top\|$ on $X_+$. In reality, the
  mean-value point depends on $f_j(\cdot, v)$ and approaches $l_j$ (respectively $-r_j$) as
  mass concentrates near the outflow boundary, so $\inf_{z \in X_+,\, \|z\| = 1} \|R(\lambda, A) z\| = 0$
  for every $\lambda > 0$. Moreover, Corollary 5.1 eq. `(5.17)` uses this constant $c$.
- **Lean counterexample**: [`counterexample_appendix_resolvent_lower_bound`](Papers/arxiv_2604_11031/KineticNetworkAppendix.lean)
  takes $J = \mathbb{N}$ ($l_j = r_j = 1$, $v_{\min} = 1$, $v_{\max} = 2$, $q_j = 0$, $\beta_j = 0$)
  with bundled `KineticCoeffAssumptions` and bounded $l, r$, constructing explicit non-negative states
  $z \in X_+$ supported on edge `0` (and zero on $j \ge 1$) with $\|z\|_X = 1$ and
  $0 \le \zeta = R(\lambda, A) z$ satisfying $\|\zeta\|_X < c$ for every $\lambda > 0$ and every
  $c > 0$.
- **Amended formalization**: Theorem 5.1 ([`network_isExpLpISS_iff`](Papers/arxiv_2604_11031/KineticNetworkWellPosedness.lean)
  and [`networkScalar_isExpLpISS_iff`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean)) and Corollary 5.1
  ([`network_iss_of_mass_conservation`](Papers/arxiv_2604_11031/KineticNetworkISS.lean) and
  [`networkScalar_iss_of_mass_conservation`](Papers/arxiv_2604_11031/KineticNetworkScalarISS.lean)) bypass Appendix
  Lemma A.1 completely: generation of `networkCoupledSemigroup` is proved via the weighted $L^1$
  functional [`phiStateCLM`](Papers/arxiv_2604_11031/KineticNetworkCoupledSemigroup.lean), while Weiss $L^1$-admissibility
  and explicit ISS gain bounds follow directly from the $O(1/\lambda)$ bound on
  `resolventEquiv_comp_networkBoundaryControlB` via [`isLpAdmissible_one_of_resolvent_mul_le`](Papers/arxiv_2604_11031/KineticNetworkSemigroup.lean)
  and [`norm_liftedInputMap_le_of_resolvent_mul_le`](Papers/arxiv_2604_11031/KineticNetworkSemigroup.lean).

### 5. Uniform-in-$j$ Stieltjes Laplace decay in Appendix Lemma A.2 (`lines 1268–1303`)

- **Source location**: Appendix A, Lemma A.2 (`lines 1268–1303`).
- **Note**: Lemma A.2 claims $\lim_{\lambda \to \infty} \sup_{j \in J} \|\int_{-r_j}^0 e^{\lambda \theta}\, d\eta_j(\theta)\|_{\mathcal{L}(V)} = 0$
  under Assumption 5.2 ($\mathrm{BV}$, left-continuity, and positivity for each
  $j \in J$) and $\bar{r}, \overline{\mathrm{Var}} < \infty$. For infinite $J = \mathbb{N}$,
  left-continuity at $0$ need not be uniform in $j$: mass can concentrate arbitrarily close to
  $0$ as $j \to \infty$, keeping the supremum over $j \in \mathbb{N}$ equal to $1$ for every
  $\lambda > 0$.
- **Lean counterexample**: [`counterexample_appendix_uniform_stieltjes_decay`](Papers/arxiv_2604_11031/KineticNetworkAppendix.lean)
  takes $J = \mathbb{N}$, $r_j = 1$, and $\eta_j(\theta) := e^{(j+1)\theta} I_V$, verifies
  `DelayMeasureAssumptions`, `IsPositiveStieltjesFamily`, and `varSup η r ≤ 1`, and proves that
  $\sup_{j \in \mathbb{N}} \|\int_{-1}^0 e^{\lambda\theta}\, d\eta_j(\theta)\|_{\mathcal{L}(V)} = 1$
  for every $\lambda > 0$.
- **Amended formalization**:
  1. [`tendsto_stieltjesExpCLM_zero_of_uniform_left_continuous`](Papers/arxiv_2604_11031/KineticNetworkAppendix.lean) proves
     the uniform limit $\sup_j \|\int_{-r_j}^0 e^{\lambda\theta}\, d\eta_j\| \to 0$ under uniform
     left-continuity at $0$ (in particular, whenever $J$ is finite).
  2. [`tendsto_delayExpCLM_zero_strong`](Papers/arxiv_2604_11031/KineticNetworkAppendix.lean) proves unconditional strong
     convergence `∀ h, ‖L e_λ h‖ → 0` as $\lambda \to +\infty$ under `DelayMeasureAssumptions`
     alone, which combines with $\|(P D_\lambda)^2\| \to 0$ ([`exists_gelfandRadius_boundaryFeedbackCLM_lt_one`](Papers/arxiv_2604_11031/KineticNetworkCoupledEstimates.lean), via [`norm_boundaryFeedbackCLM_sq_le`](Papers/arxiv_2604_11031/KineticNetworkCoupledEstimates.lean))
     to establish Theorem 5.1 (`r(P D_λ) → 0`) unconditionally without Lemma A.2.

### 6. Literal $V$-valued input operator $K : V \to \bm{\ell}(V) \times \bm{\ell}(V)$ and eq. `(5.19)` $\|K\| \le \|M\|$ (`lines 895, 1006, 1011–1024, 1159`)

- **Source location**: Section 5, eq. `(5.2)` (`line 895`), eqs. `(5.7)–(5.9)` (`lines 1006–1024`),
  Theorem 5.1 (`lines 1059–1069`), and eq. `(5.19)` (`line 1159`).
- **Note**:
  1. The manuscript sets $u(t) := u(t, \cdot) \in L^p(\mathbb{R}_+; V)$ (`U = V`) and defines
     $K := (M, 0)^\top : V \to \bm{\ell}(V) \times \bm{\ell}(V)$, i.e., $(K u)_1 = ((\sum_j M_{ij}) u)_i$,
     while assuming only column-$\ell^1$ boundedness (`\|M\| := \sup_j \sum_i |M_{ij}| < \infty`)
     (moreover left implicit in Theorem 5.1). Column-$\ell^1$ boundedness implies
     boundedness of $M$ on $\bm{\ell}(V) = \ell^1(J; V)$, **not** row-$\ell^1$ summability
     `∑_i |∑_j M_{ij}| < ∞` needed for $K : V \to \bm{\ell}(V) \times \bm{\ell}(V)$ to map $V$ into
     $\bm{\ell}(V)$. Even when `M` is strictly positive and `colNormSup M < 1`, $K w_0$ can fail
     to lie in $\bm{\ell}(V) \times \bm{\ell}(V)$ for every $w_0 \neq 0$ in $V$.
  2. Even when `HasRowSumL1Bound M` holds (indeed even when $\sum_{i, j} |M_{ij}| < \infty$),
     eq. `(5.19)` claims $\|K\| \le \|M\|$ (`colNormSup M`). On `U = V`, the exact operator norm is
     $\|K\|_{\mathcal{L}(V, \bm{\ell}(V)\times\bm{\ell}(V))} = \sum_i |\sum_j M_{ij}|$
     (`rowSumL1Norm M`), which can strictly exceed `colNormSup M` (already on `witnessMatrix`,
     where `colNormSup = 1/32 < 1/16 = rowSumL1Norm`, and even with `colNormSup < 1` vs arbitrarily
     large `rowSumL1Norm`).
- **Lean counterexamples**:
  1. [`exists_hasColumnL1Bound_pos_not_rowSummable`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean) and
     [`not_memℓp_scalarInput_of_hasColumnL1Bound`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean) construct
     $M_{ij} := \frac{1}{2}\delta_{ij} + \frac{1}{16} 2^{-(i+j)} > 0$ on $J = \mathbb{N}$ with
     `HasColumnL1Bound M` (`colNormSup M ≤ 5/8`), yet `¬ HasRowSumL1Bound M` and
     `¬ Memℓp (fun i ↦ (∑' j, M i j) • w₀) 1` for every `w₀ ≠ 0` in `VelocitySpace vmin vmax`.
  2. [`exists_networkScalarInputK_norm_gt_colNormSup`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean) constructs
     $M_{0,j} := 2^{-(j+2)}$, $M_{i+1,j} := 2^{-(i+j+11)} > 0$ on $J = \mathbb{N}$ satisfying both
     `HasColumnL1Bound M` (`colNormSup M = 257/1024 < 1`) and `HasRowSumL1Bound M`, yet on
     $V = L^1(1, 2)$, `colNormSup M < ‖networkScalarInputK 1 2 M hrow‖ = 257/512`.
- **Amended formalization**:
  - **Literal `V`-input formalization**: [`KineticNetworkScalarInput.lean`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean)
    and [`KineticNetworkScalarISS.lean`](Papers/arxiv_2604_11031/KineticNetworkScalarISS.lean) formalize the literal
    $U = V$ formulation under explicit `HasRowSumL1Bound M` (`hasRowSumL1Bound_of_memℓp_scalarInput`,
    `networkScalarInputK`, `norm_networkScalarInputK_eq`, `networkScalar_wellPosedness`,
    `networkScalar_isExpLpISS_iff`, repaired `networkScalar_iss_of_mass_conservation` with exact
    gain constant `rowSumL1Norm M`, `example51_scalar_isExpLpISS`, `example52_scalar_isExpLpISS`,
    `example52_scalar_iss_estimate`), inhabited on `J = ℕ` in [`Witnesses.lean`](Papers/arxiv_2604_11031/Witnesses.lean).
  - **Junction-indexed `U = \bm{\ell}(V)` formalization**: [`KineticNetworkWellPosedness.lean`](Papers/arxiv_2604_11031/KineticNetworkWellPosedness.lean)
    and [`KineticNetworkISS.lean`](Papers/arxiv_2604_11031/KineticNetworkISS.lean) simultaneously formalize the clean
    $\bm{\ell}(V)$-input formulation (`networkInputK: JunctionSpace J vmin vmax →L[ℝ]
    NetworkBoundarySpace J vmin vmax`) where `HasColumnL1Bound M` alone makes `(5.19)`
    `‖K‖ ≤ colNormSup M` hold cleanly.

### Editorial Notes

- **Examples 5.1 & 5.2 (`lines 1177, 1195`)**: The displayed componentwise
  formulas for $(\Lambda g)_i(v)$ write $\beta_j(v, v')$, $g(v')$, and (in Example 5.2) outer scalar
  $\vartheta_j^{-1}(1 - e^{-\vartheta_j r_j})$ instead of $\beta_i(v, v')$, $g_j(v')$, and
  $\vartheta_i^{-1}(1 - e^{-\vartheta_i r_i})$. Both exact componentwise formulas are formalized from
  $\Lambda = L e_0 \mathcal{F} \Xi_0$ in [`transmissionOp_diracDelayEta_coeFn`](Papers/arxiv_2604_11031/KineticNetworkExamples.lean)
  and [`transmissionOp_expDelayEta_coeFn`](Papers/arxiv_2604_11031/KineticNetworkExamples.lean).
- **Implicit column-$\ell^1$ hypothesis and nonnegativity `0 ≤ M i j` (`line 1059`)**:
  Section 5 writes `w_{ij} ∈ (0, ∞)` in `(5.2)` (`line 898`) and leaves boundedness of $M$
  implicit in Theorem 5.1. The Lean formalization takes explicit
  `(hM : HasColumnL1Bound M)` and slightly generalizes strict positivity `0 < M i j` to
  entrywise nonnegativity `hM_pos : ∀ i j, 0 ≤ M i j`.
- **Notation index sets (`lines 331, 882, 1271`)**: Section 1 defines $\ell^1$ over $\mathbb{N}$
  and Appendix Lemma A.2 writes $\sup_{i \in \mathcal{M}}$, while Section 5 treats an
  arbitrary countable index set $\mathcal{J}$ (formalized polymorphically for general `{J : Type*}`
  and `[Countable J]`, and witnessed concretely for `J = ℕ` in `Witnesses.lean`).
- **Exponential decay rates `0 < ϑ j` in Example 5.2 (`line 1193`)**:
  Section 5 writes $0 < \underline{\vartheta} := \inf_{j \in \mathcal{J}} \vartheta_j$ to ensure
  every $\vartheta_j$ is strictly positive (`line 1193`). The formalization slightly generalizes this
  in `example52_isExpLpISS`, `example52_iss_estimate`, `example52_scalar_isExpLpISS`, and
  `example52_scalar_iss_estimate` to `(hϑ : ∀ j, 0 < ϑ j)`.
- **Velocity division ordering in eq. `(5.5)` vs. `line 1088` (`delayOp`, `delayExpCLM`)**:
  In eqs. `(5.2)` and `(5.5)`, the factor $v^{-1}$ (`invVelCLM`) sits outside the operator-valued
  Stieltjes integral $\int_{-r_j}^0 {\rm d}\eta_j(\theta)$ applied to the flux scattering integral
  `fluxScatterCLM` ($L_j = M_{v^{-1}} \circ \int {\rm d}\eta_j \circ S_j^{\mathrm{flux}}$). For
  general non-commuting operator-valued $\eta_j(\theta) \in \mathcal{L}(V)$, the bound in the proof
  of Theorem 5.1 (`line 1088`) therefore carries $\frac{v_{\max} - v_{\min}}{v_{\min}}$ rather than
  $\ln(v_{\max}/v_{\min})$ (used in [`norm_delayExpCLM_le_of_nonneg`](Papers/arxiv_2604_11031/KineticNetworkCoupledEstimates.lean)
  and [`norm_boundaryFeedbackCLM_sq_le`](Papers/arxiv_2604_11031/KineticNetworkCoupledEstimates.lean)),
  while scalar multiples of $I_V$ commute with $M_{v^{-1}}$ and retain exact
  $\ln(v_{\max}/v_{\min})$ in Example 5.1 ([`norm_transmissionOp_diracDelayEta_le`](Papers/arxiv_2604_11031/KineticNetworkExamples.lean)),
  and mass conservation retains exact $v_{\max}/v_{\min}$ in Corollary 5.1 ([`norm_delayExpCLM_le_of_mass_conservation`](Papers/arxiv_2604_11031/KineticNetworkISS.lean)).

## Source & Attribution

- **Title**: *A Spectral-based ISS small-gain theorem for boundary control systems with infinite couplings*
- **Author(s)**: Yassine El Gantouh, Jun Zheng, Guchuan Zhu, Dingshi Li
- **Copyright**: Copyright © 2026 Yassine El Gantouh, Jun Zheng, Guchuan Zhu, Dingshi Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11031 (`arXiv:2604.11031v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion notes in [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source file & version**: `Yassine_ISS.tex` (`arXiv:2604.11031v1`).
- **Compiled TeX coverage**: Covers all compiled definitions, assumptions, lemmas, theorems,
  corollaries, remarks, and worked examples in Sections 2–5 and Appendix A (mathematical body
  `lines 1–1304`, bibliography `lines 1311–1529`, preceding `\end{document}` at `line 1531`).
  Six statements in the source manuscript exhibit mathematical discrepancies that prevent literal
  proof as written (`(A1)` uniform resolvent lower bound, Lemma 4.5 `(4.15)–(4.16)` $W_{-1,A}$ inclusion,
  eq. `(5.19)` missing interval-length factor in $\|D_0\|$, Appendix Lemma A.1 uniform cone lower
  bound `(A.2)`, Appendix Lemma A.2 uniform Stieltjes Laplace decay, and the Section 5 literal
  $V$-input assumption/norm bound `(5.9)`/`(5.19)`); every one of those discrepancies is
  documented with a compiling Lean counterexample and proved in sharpened/amended form in
  [Formalization Notes](#formalization-notes).
- **Concrete infinite-dimensional (`J = ℕ`) witnesses**:
  - [`AbstractInfiniteWitness.lean`](Papers/arxiv_2604_11031/AbstractInfiniteWitness.lean) instantiates
    `BoundaryCouplingAssumptions`, Theorem 3.1, Theorem 3.2, `(3.6)` (including `main_iss_estimate_of_nonneg_lambda0`
    at `(lambda0, c) = (0, 1)`), and Remark 3.2 on an infinite `ℕ`-indexed 1D damped half-line
    transport PDE system on $X = \ell^1(\mathbb{N}; L^1(0, \infty))$ and $Y = \ell^1(\mathbb{N})$.
  - [`Witnesses.lean`](Papers/arxiv_2604_11031/Witnesses.lean) instantiates Theorem 5.1, Corollary 5.1, Example 5.1, and
    Example 5.2 on an infinite `ℕ`-indexed kinetic transport network on $V = L^1(1, 2)$ with
    strictly positive all-to-all routing matrix $M_{ij} = \frac{1}{16}(1/2)^{i+j+2}$, for both
    `JunctionSpace` (`networkInputK`) and literal `VelocitySpace` (`networkScalarInputK`) inputs
    (showing `colNormSup M = 1/32 < 1/16 = ‖networkScalarInputK‖`).

## Formalization Map

Module directory: [`Papers/arxiv_2604_11031/`](Papers/arxiv_2604_11031/).

| Source label (`Yassine_ISS.tex`) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 2.1 (`lines 339–360`) | [`classicalGrowthBound_eq_spectralBound_of_isPositive`](Papers/arxiv_2604_11031/PositiveSemigroup.lean), [`hasSpectrumDeterminedGrowth_of_isPositive_hasALNorm`](Papers/arxiv_2604_11031/PositiveSemigroup.lean) | Positive $C_0$-semigroup $T$ on Banach lattice $X$ (and `[HasALNorm X]` for Weis's theorem). | Matches $\omega_1(T) = s(A)$ on Banach lattices and $\omega_0(T) = s(A)$ on AL-spaces ($L^1$). | `TauCeti.Semigroups.StronglyContinuousSemigroup`, `HasALNorm`, `PaperLib.Analysis.Semigroups.Spectral`. | Canonical Banach lattice & semigroup carriers; standard Lean axioms. | `FAITHFUL` |
| Sec. 2.2 (eqs. `(2.3)–(2.4)`) | [`kerOp`](Papers/arxiv_2604_11031/GreinerBoundaryControl.lean), [`dirichletCLM`](Papers/arxiv_2604_11031/GreinerBoundaryControl.lean), [`boundaryControlOp`](Papers/arxiv_2604_11031/GreinerBoundaryControl.lean), [`embed_tildeA_eq_add_boundaryControlOp`](Papers/arxiv_2604_11031/GreinerBoundaryControl.lean) | Unbounded $(\tilde{A}, \Gamma)$ with $A := \tilde{A}\rvert_{\ker\Gamma}$ generating $T$ and $\Gamma$ surjective. | Proves Greiner decomposition, positivity of $D_\lambda$ and $B$, and $\tilde{A} x = A_{-1} x + B \Gamma x$. | `LinearPMap`, `ExtrapolationSpace`, `TauCeti.Semigroups`. | Canonical domain submodules and extrapolated spaces; zero proxy structs. | `FAITHFUL` |
| Sec. 2.2 (Def. 2.1, Remark 2.2, Def. 2.3) | [`IsLpAdmissible`](Papers/arxiv_2604_11031/ExtrapolatedInputMaps.lean), [`IsInfiniteTimeLpAdmissible`](Papers/arxiv_2604_11031/AdmissibilityTheory.lean), [`IsZeroClassLpAdmissible`](Papers/arxiv_2604_11031/AdmissibilityTheory.lean), [`IsExpLpISS`](Papers/arxiv_2604_11031/AdmissibilityISS.lean), [`IsExpISS`](Papers/arxiv_2604_11031/AdmissibilityISS.lean), [`isExpLpISS_iff_of_lt_top`](Papers/arxiv_2604_11031/AdmissibilityISS.lean) | Locally $L^p$ controls ($p \in [1, \infty]$) on $\mathbb{R}_+$ into Banach spaces $Y, U$. | Proves closed-graph admissibility constants, Hölder $p < q$ zero-class upgrade, and JNPS exponential ISS equivalences. | `MeasureTheory.Lp`, `posRayMeasure`, `inputMap`, `liftedInputMap`. | Canonical `MeasureTheory.Lp` & `ExtrapolationSpace` carriers; $U$ generalized to any Banach space. | `GENERALIZES` |
| Sec. 3 (Theorem 3.1, eq. `(3.4)`) | [`BoundaryCouplingAssumptions`](Papers/arxiv_2604_11031/BoundaryPerturbation.lean), [`arendt_positive_semigroup_of_isResolventPositive_lower_bound`](Papers/arxiv_2604_11031/PositiveOperatorCalculus.lean), [`not_exists_uniform_resolvent_lower_bound_of_nontrivial`](Papers/arxiv_2604_11031/PositiveOperatorCalculus.lean), [`not_exists_uniform_resolvent_lower_bound_of_isResolventPositive`](Papers/arxiv_2604_11031/PositiveOperatorCalculus.lean), [`main_wellPosedness`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean), [`main_wellPosedness_uniform`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean) | Quantifier $\forall \lambda \ge \lambda_0, c \|x\| \le \|R(\lambda, A) x\|$ repaired to single $\lambda_0 > s(A)$ (proved impossible uniformly on nontrivial Banach lattices); $U$ generalized to any Banach space. | Unique $C([0,\infty); X)$ mild solution with finite-horizon constant independent of $p$ for $p \in [1,\infty]$. | `BoundaryCouplingAssumptions`, `coupledSemigroup`, `coupledBoundaryControlOp`, `coupledMildSolution`. | Counterexample proved; all binders accounted for; inhabited by `halfLineBoundaryCouplingAssumptions` (`J = ℕ`). | `REPAIRED (with counterexample in ## Formalization Notes)` |
| Sec. 3 (Theorem 3.2, eqs. `(3.5)–(3.6)`, admissibility remark) | [`main_isExpLpISS_iff`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean), [`main_isExpISS_iff`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean), [`main_iss_estimate`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean), [`main_iss_estimate_of_witness`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean), [`main_iss_estimate_of_nonneg_lambda0`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean), [`isInfiniteTimeLpAdmissible_coupledBoundaryControlOp_of_smallGain`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean) | Repaired single-point `(A1)` propagates via resolvent identity to `zeroResolventLowerConst hca` (and explicit `(lambda0, c)` with $0 \le \lambda_0$ retains `c`). | Establishes `IsExpLpISS ↔ s(A) < 0 ∧ r(P D_0) < 1`, explicit ISS bound eq. `(3.6)`, and small-gain infinite-time admissibility robustness. | `checkCp`, `zeroResolventLowerConst`, `gelfandRadius`, `ExtrapolationSpace.resolventEquiv`. | Full spectral equivalence + quantitative estimate + robustness remark on canonical spaces (`halfLine_main_iss_estimate_of_nonneg_lambda0`). | `FAITHFUL` |
| Sec. 4 (Lemmas 4.1–4.6) | [`tendsto_P_mul_resolvent_of_isPositive`](Papers/arxiv_2604_11031/CoupledSemigroup.lean), [`resolvent_coupledOp`](Papers/arxiv_2604_11031/CoupledSemigroup.lean), [`coupledSemigroup`](Papers/arxiv_2604_11031/CoupledSemigroup.lean), [`greinerNorm_equiv`](Papers/arxiv_2604_11031/ExtrapolatedCouplingSpaces.lean), [`jaZEquiv`](Papers/arxiv_2604_11031/CoupledBoundaryControl.lean), [`not_range_boundaryControlOp_subset_WExtrapolatedUncoupled`](Papers/arxiv_2604_11031/CoupledBoundaryControl.lean), [`isLpAdmissible_one_of_resolvent_lower_bound`](Papers/arxiv_2604_11031/PositiveAdmissibility.lean) | Lemma 4.5 `(4.15)–(4.16)` `ran B ⊆ W_{-1,A}` refuted when `Nontrivial Y` because $\ker G$ is closed in $Z$; repaired globally via $J^A \in \mathcal{L}(Z_{-1, A}, Z_{-1, \mathcal{A}})$ and `jaWEquiv`. | Proves standalone Dini regularity, Desch–Schappacher / El Gantouh positive coupled semigroup, spectral equivalence `s(A_c) < μ ↔ s(A) < μ ∧ r(P D_μ) < 1`, $J^A \circ B = B_{\mathcal{A}}$, and $L^1$/$L^p$ admissibility. | `GreinerDomain`, `ZExtrapolated`, `WExtrapolatedUncoupled`, `WExtrapolatedCoupled`, `opJA`, `jaZCLM`. | Counterexample in `## Formalization Notes`; zero `sorry`s; full constructive extrapolation pipeline. | `REPAIRED (with counterexample in ## Formalization Notes)` |
| Sec. 5 (Assumptions 5.1–5.2, eq. `(5.9)`) | [`VelocitySpace`](Papers/arxiv_2604_11031/KineticNetworkDefs.lean), [`JunctionSpace`](Papers/arxiv_2604_11031/KineticNetworkDefs.lean), [`EdgeSpace`](Papers/arxiv_2604_11031/KineticNetworkDefs.lean), [`HistorySpace`](Papers/arxiv_2604_11031/KineticNetworkDefs.lean), [`HasRowSumL1Bound`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`hasRowSumL1Bound_of_memℓp_scalarInput`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`networkScalarInputK`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`networkInputK`](Papers/arxiv_2604_11031/KineticNetworkOperators.lean), [`exists_hasColumnL1Bound_pos_not_rowSummable`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`not_memℓp_scalarInput_of_hasColumnL1Bound`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`transmissionOp`](Papers/arxiv_2604_11031/KineticNetworkOperators.lean) | Literal $U = V$ requires `HasRowSumL1Bound M` (refuted under `HasColumnL1Bound M` alone by `not_memℓp_scalarInput_of_hasColumnL1Bound`); junction-indexed $U = \bm{\ell}(V)$ requires only `HasColumnL1Bound M`. Also `0 ≤ M i j` generalizes `0 < w_{ij}`. | Builds $L^1$/$\ell^1$ spaces, Stieltjes vector integrals, `networkCoupledSemigroup`, `networkBoundaryControlB`, both `networkScalarInputK` and `networkInputK`, and Schur identity `r(P D_0) < 1 ↔ r(Λ) < 1`. | `MeasureTheory.Lp`, `lp`, `BoundedVariationOn.vectorMeasure`, `VectorMeasure.setIntegral`. | Counterexample proved; genuine $L^1$/$\ell^1$ and $W^{1,1}$ carriers; inhabited on `J = ℕ` (`Witnesses.lean`). | `REPAIRED (with counterexample in ## Formalization Notes)` |
| Sec. 5 (Theorem 5.1, eq. `(5.12)`) | [`networkScalar_wellPosedness`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`networkScalar_isExpLpISS_iff`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`networkScalar_isExpISS_iff`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`network_wellPosedness`](Papers/arxiv_2604_11031/KineticNetworkWellPosedness.lean), [`network_isExpLpISS_iff`](Papers/arxiv_2604_11031/KineticNetworkWellPosedness.lean), [`network_isExpISS_iff`](Papers/arxiv_2604_11031/KineticNetworkWellPosedness.lean) | Implicit `HasColumnL1Bound M` made explicit (plus `HasRowSumL1Bound M` on `U = V`); `0 ≤ M i j` generalizes `0 < w_{ij}`. | Proves unique continuous mild states and `IsExpLpISS ↔ r(Λ) < 1` for all $p \in [1, \infty]$ unconditionally via $O(1/\lambda)$ Dirichlet estimates (avoiding Appendix Lemma A.1) for both `u ∈ L^p_{loc}(ℝ_+; V)` and `u ∈ L^p_{loc}(ℝ_+; ℓ(V))`. | `networkCoupledSemigroup`, `networkBoundaryControlB`, `networkScalarInputK`, `networkInputK`, `transmissionOp`. | Proved without unachievable Appendix Lemma A.1 / A.2 assumptions; inhabited on `J = ℕ`. | `REPAIRED (with counterexample in ## Formalization Notes)` |
| Sec. 5 (Corollary 5.1, eqs. `(5.17)`, `(5.19)`) | [`norm_dirichletNetworkCLM_zero_le`](Papers/arxiv_2604_11031/KineticNetworkISS.lean), [`exists_dirichletNetworkCLM_zero_norm_gt_exp`](Papers/arxiv_2604_11031/KineticNetworkISS.lean), [`exists_networkScalarInputK_norm_gt_colNormSup`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`networkScalar_iss_of_mass_conservation`](Papers/arxiv_2604_11031/KineticNetworkScalarISS.lean), [`network_iss_of_mass_conservation`](Papers/arxiv_2604_11031/KineticNetworkISS.lean) | Eq. `(5.19)` omits `lSup`/`rSup` in $\|D_0\|$ (refuted on $J = \mathbb{N}$ under all Corollary 5.1 hypotheses when `r = 2`, giving $\|D_0\| \ge 2 > 1$), `(5.19)` claims `‖K‖ ≤ ‖M‖` on `V` (refuted by `exists_networkScalarInputK_norm_gt_colNormSup`), and `(5.17)` uses refuted Lemma A.1 constant `c`. | Repaired $\|D_0\| \le \max(\bar{l} e^{\bar{\gamma}\bar{l}/v_{\min}}, \bar{r})$ and unconditional $L^p$/$L^\infty$ ISS estimates with `rowSumL1Norm M * max vmax 1 / (1 - C)` on `V` and `colNormSup M * max vmax 1 / (1 - C)` on `ℓ(V)`. | `dirichletNetworkCLM`, `networkScalarInputK`, `rowSumL1Norm`, `HasGrowthBound`, `checkCp`. | Counterexamples in `## Formalization Notes`; both amended bounds verified on `J = ℕ`. | `REPAIRED (with counterexample in ## Formalization Notes)` |
| Sec. 5 (Examples 5.1 & 5.2, `lines 1170–1202`) | [`diracDelayEta`](Papers/arxiv_2604_11031/KineticNetworkExamples.lean), [`example51_scalar_isExpLpISS`](Papers/arxiv_2604_11031/KineticNetworkScalarISS.lean), [`example52_scalar_isExpLpISS`](Papers/arxiv_2604_11031/KineticNetworkScalarISS.lean), [`example52_scalar_iss_estimate`](Papers/arxiv_2604_11031/KineticNetworkScalarISS.lean), [`example51_isExpLpISS`](Papers/arxiv_2604_11031/KineticNetworkExamples.lean), [`example52_isExpLpISS`](Papers/arxiv_2604_11031/KineticNetworkExamples.lean), [`example52_iss_estimate`](Papers/arxiv_2604_11031/KineticNetworkExamples.lean), [`Witnesses.lean`](Papers/arxiv_2604_11031/Witnesses.lean) | Dirac $d\eta_j = \delta_{-r_j}$ and exponential $d\eta_j = e^{\vartheta_j \theta}$ (`∀ j, 0 < ϑ j` generalizes `0 < \underline{ϑ}`); typos in componentwise displays (`β_i`, `g_j`, factor index `i`) corrected; `HasRowSumL1Bound M` added for `U = V`. | Proves exact variations, a.e. series formulas for countable $J$, explicit spectral small-gain bounds, and concrete `J = ℕ` witnesses for both `V` and `ℓ(V)` inputs. | `eVariationOn`, `stieltjesExpCLM`, `transmissionOp`, `witnessMatrix`. | Exact agreement with operator $\Lambda$; non-degenerate `J = ℕ` inhabitation. | `FAITHFUL` |
| Appendix A (Lemma A.1, eqs. `(A.1)–(A.2)`) | [`counterexample_appendix_resolvent_lower_bound`](Papers/arxiv_2604_11031/KineticNetworkAppendix.lean), [`isLpAdmissible_one_of_resolvent_mul_le`](Papers/arxiv_2604_11031/KineticNetworkSemigroup.lean) | Lemma A.1 claims $\exists c > 0, \forall z \in X_+, \|R(\lambda, A) z\| \ge c \|z\|$. | Disproved on $J = \mathbb{N}$ for every $\lambda > 0, c > 0$ by outflow-localized initial data on edge `0`; network admissibility proved instead from `‖R(λ, A_c) B‖ ≤ K_B / λ`. | `networkMaxOp`, `networkTraceG`, `isLpAdmissible_one_of_resolvent_mul_le`. | Compiling `J = ℕ` Lean counterexample on genuine kinetic network state space `X`. | `REPAIRED (with counterexample in ## Formalization Notes)` |
| Appendix A (Lemma A.2, `lines 1268–1303`) | [`counterexample_appendix_uniform_stieltjes_decay`](Papers/arxiv_2604_11031/KineticNetworkAppendix.lean), [`tendsto_stieltjesExpCLM_zero_of_uniform_left_continuous`](Papers/arxiv_2604_11031/KineticNetworkAppendix.lean), [`tendsto_delayExpCLM_zero_strong`](Papers/arxiv_2604_11031/KineticNetworkAppendix.lean) | Lemma A.2 claims $\lim_{\lambda\to\infty} \sup_{j \in J} \|\int e^{\lambda\theta} d\eta_j\| = 0$ without uniform-at-$0$ continuity. | Refuted on $J = \mathbb{N}$ via $\eta_j(\theta) = e^{(j+1)\theta} I_V$ (supremum $= 1$ for all $\lambda$); proved both uniformly under uniform-at-$0$ continuity and unconditionally in the strong operator topology. | `stieltjesExpCLM`, `delayExpCLM`, `Tendsto`. | Compiling `J = ℕ` counterexample + sharp positive repairs. | `REPAIRED (with counterexample in ## Formalization Notes)` |

## Modules

- [`Papers/arxiv_2604_11031/`](Papers/arxiv_2604_11031/): 28 standalone Lean 4 modules implementing the full formalization (`Witnesses.lean` and `AbstractInfiniteWitness.lean` sit at the top of the import DAG).
- [`PositiveSemigroup.lean`](Papers/arxiv_2604_11031/PositiveSemigroup.lean), [`PositiveOperatorCalculus.lean`](Papers/arxiv_2604_11031/PositiveOperatorCalculus.lean): positive semigroups on Banach lattices/AL-spaces, Dini weak-to-norm theorem, positive Neumann-series calculus, Arendt generation, and `(A1)` sharpness counterexample.
- [`ExtrapolatedInputMaps.lean`](Papers/arxiv_2604_11031/ExtrapolatedInputMaps.lean), [`AdmissibilityTheory.lean`](Papers/arxiv_2604_11031/AdmissibilityTheory.lean), [`GreinerBoundaryControl.lean`](Papers/arxiv_2604_11031/GreinerBoundaryControl.lean), [`PositiveAdmissibility.lean`](Papers/arxiv_2604_11031/PositiveAdmissibility.lean), [`AdmissibilityISS.lean`](Papers/arxiv_2604_11031/AdmissibilityISS.lean): extrapolated spaces, Greiner Dirichlet/control operators, Weiss $L^p$-admissibility, and exponential $L^p$-ISS equivalences.
- [`BoundaryPerturbation.lean`](Papers/arxiv_2604_11031/BoundaryPerturbation.lean), [`CoupledSemigroup.lean`](Papers/arxiv_2604_11031/CoupledSemigroup.lean), [`ExtrapolatedCouplingSpaces.lean`](Papers/arxiv_2604_11031/ExtrapolatedCouplingSpaces.lean), [`CoupledBoundaryControl.lean`](Papers/arxiv_2604_11031/CoupledBoundaryControl.lean), [`MainWellPosednessISS.lean`](Papers/arxiv_2604_11031/MainWellPosednessISS.lean), [`AbstractInfiniteWitness.lean`](Papers/arxiv_2604_11031/AbstractInfiniteWitness.lean): coupled boundary perturbation theory, $Z_{-1, A} \cong Z_{-1, \mathcal{A}}$, Theorems 3.1 & 3.2, Remark 3.2, and `J = ℕ` half-line PDE network witness.
- [`KineticNetworkDefs.lean`](Papers/arxiv_2604_11031/KineticNetworkDefs.lean), [`KineticNetworkSobolev.lean`](Papers/arxiv_2604_11031/KineticNetworkSobolev.lean), [`KineticNetworkOperators.lean`](Papers/arxiv_2604_11031/KineticNetworkOperators.lean), [`KineticNetworkAppendix.lean`](Papers/arxiv_2604_11031/KineticNetworkAppendix.lean), [`KineticNetworkSemigroup.lean`](Papers/arxiv_2604_11031/KineticNetworkSemigroup.lean): transport/history $W^{1,1}$ domains, scattering/Stieltjes/routing/transmission operators, Hahn–Banach Stieltjes positivity, Appendix A counterexamples, and uncoupled network semigroup.
- [`KineticNetworkCoupledResolvent.lean`](Papers/arxiv_2604_11031/KineticNetworkCoupledResolvent.lean), [`KineticNetworkCoupledEstimates.lean`](Papers/arxiv_2604_11031/KineticNetworkCoupledEstimates.lean), [`KineticNetworkCoupledSemigroup.lean`](Papers/arxiv_2604_11031/KineticNetworkCoupledSemigroup.lean), [`KineticNetworkCoupled.lean`](Papers/arxiv_2604_11031/KineticNetworkCoupled.lean): coupled kinetic resolvent, $O(1/\lambda)$ Dirichlet decay, weighted AL-norm Hille–Yosida generation, spectral equivalence, and $L^1$/$L^p$ admissibility.
- [`KineticNetworkWellPosedness.lean`](Papers/arxiv_2604_11031/KineticNetworkWellPosedness.lean), [`KineticNetworkISS.lean`](Papers/arxiv_2604_11031/KineticNetworkISS.lean), [`KineticNetworkExamples.lean`](Papers/arxiv_2604_11031/KineticNetworkExamples.lean), [`KineticNetworkScalarInput.lean`](Papers/arxiv_2604_11031/KineticNetworkScalarInput.lean), [`KineticNetworkScalarISS.lean`](Papers/arxiv_2604_11031/KineticNetworkScalarISS.lean), [`Witnesses.lean`](Papers/arxiv_2604_11031/Witnesses.lean): Section 5 well-posedness, Theorem 5.1, amended Corollary 5.1, Examples 5.1 & 5.2 (both `JunctionSpace` and literal `VelocitySpace` inputs, with row-sum/`(5.19)` counterexamples), and concrete `J = ℕ` kinetic network witnesses.
