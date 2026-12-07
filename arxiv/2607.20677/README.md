# First-Order Analysis of Optimization in Uniformly Convex Metric Spaces (`arXiv:2607.20677v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional Subderivatives and Basic Descent* (`arXiv:2607.20677v1`), proved **entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external theorem axioms and zero open-conjecture axioms.

## Formalization Notes

All entries below record verified statement-level discrepancies, missing hypotheses, or typographical slips observed in `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`, *First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional Subderivatives and Basic Descent* by D. Russell Luke, Titus Pinta, and Qinyu Yan). In every case, a repaired formalization with complete proofs is included in `Papers/arxiv_2607_20677/`, and wherever the literal formulation fails under standing hypotheses (Items 1–8 and 11–13; Items 9–10 are endpoint, parameterization, and finite-termination refinements), an explicit compiling counterexample is also provided (all using standard Lean axioms).

### 1. Scalar Homogeneity for Negative Multipliers (Proposition 2.3)

- **Source location**: Proposition 2.3, Eq. (13) (`LukPinYan_arxiv.tex:340-342`, proof lines `355-361`).
- **Observation**: Eq. (13) states $d^-(\lambda f)(x)[\gamma] = \lambda d^- f(x)[\gamma]$ and $d^+(\lambda f)(x)[\gamma] = \lambda d^+ f(x)[\gamma]$ without restricting the sign of $\lambda$, although line 361 in the proof explicitly uses $\lambda \ge 0$. For $\lambda < 0$, $\liminf$ and $\limsup$ interchange, giving $d^-(\lambda f)(x)[\gamma] = \lambda d^+ f(x)[\gamma]$.
- **Verification**:
  - Counterexample: `Papers.arxiv_2607_20677.neg_scalar_dirSubderiv_counterexample` (`DirectionalDerivative.lean`) constructs $f : \mathbb{R} \to \mathbb{R}$ ($f(t) = 0$ if irrational, $t$ if rational) at $x = 0$ with $\lambda = -1$, where $d^-(\lambda f)(0)[\gamma_{[0,1]}] \neq \lambda d^- f(0)[\gamma_{[0,1]}]$ and $S^-(\lambda f)(0)[\gamma_{[0,1]}] \neq \lambda S^- f(0)[\gamma_{[0,1]}]$.
  - Amended statements: proved for $\lambda \ge 0$ (`dirSubderiv_ofRealFn_const_mul_of_nonneg`, `dirSuperderiv_ofRealFn_const_mul_of_nonneg`), $\lambda > 0$ on $G \to \mathbb{R} \cup \{+\infty\}$ (`*_map_const_mul_of_pos`), and negated sign-swapped identities for $\lambda \le 0$ (`*_of_nonpos`).

### 2. Subderivative Limit vs. Normalized Limsup (Lemma 3.2, Theorem 3.6(ii), Theorem 1.1(ii))

- **Source location**: Lemma 3.2 (`LukPinYan_arxiv.tex:474-515`), Theorem 3.6(ii) (lines `611-627`), and Theorem 1.1(ii) (lines `216-220`).
- **Observation**: Under Assumption 3.1, $\sum \lambda_k d(x^k, y^k) = +\infty$ and $\sum \lambda_k D^- f(x^k)[\gamma_{[x^k,y^k]}] d(x^k, y^k) > -\infty$ yield $\limsup_{k\to\infty} D^- f(x^k)[\gamma_{[x^k,y^k]}] = 0$, rather than $\lim_{k\to\infty} d^- f(x^k)[\gamma_{[x^k,y^k]}] = 0$. When step lengths $d(x^k, y^k)$ are unbounded, $d^- f(x^k)[\gamma_{[x^k,y^k]}]$ can remain bounded away from $0$ even when $D^- \to 0$; even when $d(x^k, y^k) = 1$ for all $k$, $\limsup D^- = \limsup d^- = 0$ does not force the full limit to exist.
- **Verification**:
  - Counterexamples (`ConvergenceCounterexamples.lean`, on $\mathbb{R}^2$ with $f(v) = \|v\|^2$): `lemma32_unbounded_step_counterexample` gives $D^- \to 0$ with $d^- \le -4$ for all $k$; `lemma32_bounded_step_limsup_counterexample` keeps $d(x^k, y^k) = 1$ with $\limsup D^- = \limsup d^- = 0$ while both drop below $-2$ along $k = 2^m$ ($m \ge 1$).
  - Amended statements: `lemma32_proto_descent_on`, `lemma32_proto_descent`, `theorem36_part2_convergence`, and `theorem11_main_summary_1` prove $\limsup D^- = 0$, and the bounded-step companions `*_of_bdd` additionally prove $\limsup d^- = 0$ when $\exists R,\ \forall k,\ d(x^k, y^k) \le R$.

### 3. Non-Open Domains and Global Continuity in Smooth Basic Descent (Theorem 3.6 & Theorem 1.1)

- **Source location**: Theorem 3.6 (`LukPinYan_arxiv.tex:607-638`) and Theorem 1.1 (lines `196-223, 789-795`).
- **Observation**: Because Basic Descent steps $y^k \in \mathcal{D}_k$ test $D^- f(x^k)[\gamma_{[x^k, y^k]}] < 0$ (an infimal limit over nearby geodesics in $G_{x^k}$ that can cross outside $U$ when $U \notin \mathcal{N}(x^k)$):
  1. In Theorem 3.6, Section 3.2 works in $C(G)$ (`Continuous f`) alongside $\mathrm{lev}_{\le f(x^0)}(f) \subseteq U$. With global `Continuous f` (`C(G)`) and `lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U` intact, both Theorem 3.6(i) and limsup-amended Theorem 3.6(ii) hold on arbitrary convex $U$ **without** `U ∈ 𝓝 (x k)` or `IsOpen U`. If global continuity `Continuous f` is omitted and only `HasLocalUniformLipschitzGradOn U L f` (`ContinuousOn f U`) is assumed alongside `lowerLevelSet (ofRealFn f) (f x₀) ⊆ U`, Theorem 3.6(i) fails even on a closed convex set in complete $\ell^2$.
  2. Theorem 1.1 omits both $\mathrm{lev}_{\le f(x^0)}(f) \subseteq U$ and $U \in \mathcal{N}(x^k)$, so even for globally continuous $f \in C(G)$, a closed non-open convex segment $U$ with $(x^k), \mathrm{argmin}_G(f) \subset \mathrm{gi}(U)$ admits a non-terminating BD trajectory failing both $d^- \to 0$ and $\limsup D^- = 0$.
- **Verification**:
  - Counterexamples:
    - `Papers/arxiv_2607_20677/SmoothDescentCounterexamples.lean`: `Papers.arxiv_2607_20677.theorem36_lev_counterexample` exhibits a closed convex set $U$ in complete $\mathrm{CAT}(0)$ Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, $x_0 = 0 \in U$, a bounded-below function $f$ with $\mathrm{lev}_{\le f(x_0)}(f) \subseteq U$ and `HasLocalUniformLipschitzGradOn U 1 f` (`¬ Continuous f`), and $y \in \mathcal{D}(x_0)$ such that $f(\gamma_{[x_0, y]}(\lambda)) = f(x_0)$ for every $\lambda \in (0, 1]$ and Assumption 3.1(d) fails for all $M > 0, \sigma \in (0, 1]$.
    - `Papers/arxiv_2607_20677/Theorem11Counterexample.lean`: `Papers.arxiv_2607_20677.theorem11_nonopen_counterexample` exhibits the closed non-open convex segment $U = [0, 1] \times \{0\} \subset \mathbb{R}^2$, globally continuous $f$ with $2$-Lipschitz geodesic gradients on $U$ and unique minimizer $(1/2, 0) \in \mathrm{gi}(U)$, and a non-terminating bounded-step BD trajectory in $\mathrm{gi}(U)$ satisfying Theorem 1.1(a)–(c) with $d^- \le -1/2$ and $D^- \le -2$ for all $k$.
  - Amended statements (`Papers/arxiv_2607_20677/SmoothDescent.lean`):
    - Global `Continuous f` + `lowerLevelSet (ofRealFn f) (f (x 0)) ⊆ U` (no `U ∈ 𝓝`): `theorem36_part1_continuous_lev`, `theorem36_part2_continuous_lev`, `theorem36_part2_limsup_dirSubderiv_eq_zero_of_bdd_continuous_lev`, `theorem36_part2_continuous_lev_small_steps`, `theorem11_main_summary_1_continuous_lev`, and `theorem11_main_summary_1_continuous_lev_limsup_dirSubderiv_of_bdd` (via `HasLocalUniformLipschitzGradOn.zero_le_dirSubderiv_trivial_of_lowerLevelSet` and `.dirSubderiv_eq_dirDeriv_of_neg_of_lowerLevelSet`).
    - Neighborhood / smooth formulations without global `Continuous f`: `theorem36_part1_smooth` (using `smoothDescentSetOn U f x`), `theorem36_part1_nhds`, `theorem36_part2_*`, and for Theorem 1.1 `theorem11_main_summary_1`, `theorem11_main_summary_1_limsup_dirSubderiv_of_bdd`, `theorem11_main_summary_1_of_isOpen`.

### 4. Radial vs. Full Directional Differentiability (Proposition 3.3)

- **Source location**: Proposition 3.3 (`LukPinYan_arxiv.tex:523-529`).
- **Observation**: Assuming only $f \in C(G) \cap C^1(\gamma_{[x,y]})$ yields radial differentiability along $\gamma_{[x,y]}$ (`HasRadialDirDerivAt`), i.e., existence of $\lim_{t \searrow 0} (f(\gamma_{[x,y]}(t)) - f(x))/t$, whereas full directional differentiability (`IsDirDiffAt` in Definition 2.1) also requires $d^- = d^+ = S^- = S^+$ via limits $\eta \to \gamma_{[x,y]}$ in $(G_x, d_x)$.
- **Verification**:
  - Counterexample: `Papers.arxiv_2607_20677.prop33_not_isDirDiffAt_counterexample` (`Smoothness.lean`) shows $f(v_0, v_1) = \sqrt{|v_1|}$ on $\mathbb{R}^2$ is continuous and $C^1$ along $\gamma_{[0, (1,0)]}$, yet $d^+ f(0)[\gamma_{[0,(1,0)]}] = +\infty$, so `IsDirDiffAt` fails.
  - Amended statements: `prop33_c1_implies_radialDirDeriv` proves radial differentiability and Eq. (21), while `HasLocalUniformLipschitzGradOn.isDirDiffAt_of_mem_nhds` proves full `IsDirDiffAt` at interior points $U \in \mathcal{N}(x)$ under local uniform Lipschitz geodesic gradients.

### 5. Boundary Failure of the Directional Derivative Bound Without Interior or Neighborhood Hypotheses (Lemma 3.10)

- **Source location**: Lemma 3.10 (`LukPinYan_arxiv.tex:684-689`).
- **Observation**: Lemma 3.10 states $|df(x)[\gamma_{[x,y]}]| \le |D|f(x)\,d(x,y)$ for all distinct $x, y \in U$ assuming only that $f$ has local uniform Lipschitz gradient on $U$, without requiring $x \in \mathrm{gi}(U)$ or $U \in \mathcal{N}(x)$. At a boundary point $x \in U \setminus \mathrm{gi}(U)$ with $U \notin \mathcal{N}(x)$, neither geodesic reversal nor full directional differentiability (`IsDirDiffAt`) is available, so $|df(x)[\gamma_{[x,y]}]|$ can strictly exceed $|D|f(x)\,d(x,y)$.
- **Verification**:
  - Counterexample (`SteepnessPL.lean`): using `U = [0, 1] × {0}` in $\mathbb{R}^2$ and `cuspFn`, `lemma310_boundary_counterexample` gives $|D|f(0) = 0$ while $|df(0)[\gamma_{[0,(1,0)]}]| = 1$.
  - Amended statements: `lemma310_abs_dirDeriv_le_steepness_mul_dist` and `lemma310_abs_dirDeriv_le_steepnessReal_mul_dist` prove the bound for $x \in \mathrm{gi}(U)$, and `lemma310_abs_dirDeriv_le_steepness_mul_dist_nhds` proves it under $U \in \mathcal{N}(x)$. (In Proposition 3.11, where $U$ is a convex neighborhood $U \in \mathcal{N}(x^*)$, Eq. (31) and the PŁ inequality hold on all of $U$, including boundary points, as proved in `prop311_dist_rpow_le_steepness`, `prop311_isPolyakLojasiewiczOn`, and `prop311_closedBall_boundary_witness`.)

### 6. Closedness of $U$ for Iterate Convergence (Theorem 3.13 & Theorem 1.2)

- **Source location**: Theorem 3.13 (`LukPinYan_arxiv.tex:744-769`) and Theorem 1.2 (lines `238-249, 803-807`).
- **Observation**: Theorem 3.13 and Theorem 1.2 assume $(G, d)$ is complete and assert completeness of $(U, d)$ without assuming $U$ is closed. When $U$ is not closed, a Cauchy sequence $(x^k) \subset U$ may converge to a point in $G \setminus U$.
- **Verification**:
  - Counterexample: `Papers.arxiv_2607_20677.theorem313_nonclosed_counterexample` (`LinearConvergence.lean`) satisfies every hypothesis of Theorem 3.13 and Theorem 1.2 on $U = \{v \in \mathbb{R}^2 \mid v_0 > 0\}$ with $f(v) = v_1^2$, yet $x^k \to 0 \notin U$.
  - Amended statements: `theorem313_iterate_convergence`, `theorem313_iterate_convergence_general`, and `theorem12_main_summary_2` include `IsClosed U`.

### 7. Uniform-Radius Geodesic Extension & Sphere-Only Steepest Descent (Lemma 4.2, Proposition 4.3)

- **Source location**: Lemma 4.2 (`LukPinYan_arxiv.tex:856-866`) and Proposition 4.3 (`LukPinYan_arxiv.tex:872-913`).
- **Observation**:
  1. In Lemma 4.2, extending an arbitrary geodesic $\gamma_{[x,y]}$ inside $\mathrm{gi}(G)$ only gives a $y$-dependent extension length $\rho'$, not a *uniform* radius $\rho > 0$ valid for all $y \in G \setminus \{x\}$.
  2. In Proposition 4.3, assuming only $\mathbb{S}_\rho^{G_x} \subset \mathrm{gi}(U)$ (rather than $B_\rho(x) \subseteq \mathrm{gi}(U)$) allows shorter geodesics of length $< \rho$ that cannot be extended to $\mathbb{S}_\rho^{G_x}$, so extrema over $\mathbb{S}_\rho^{G_x}$ can fail to attain $+|D|f(x)$ in Eq. (39)(a) (or, for $-f$, $-|D|(-f)(x)$ in Eq. (39)(b)), and `[Nontrivial G]` is needed for $\mathbb{S}_\rho^{G_x} \neq \emptyset$.
- **Verification**:
  - Counterexamples (`SteepestDescent.lean`): `lemma42_uniform_rho_counterexample` constructs the compact proper $\mathrm{CAT}(0)$ space `BroomPoint` (infinitely many branches of lengths $1/(n+2)$, $n \in \mathbb{N}$, glued at the center) where `center ∈ gi(univ)` yet no uniform $\rho > 0$ covers all arms; `prop43_sphere_only_counterexample` constructs `DeadEndPoint = [-1, 1/4]` with $x_0 = 0$, $\rho = 1/2$, and $f(t) = t$, where $\mathbb{S}_{1/2}^{G_{x_0}} \subseteq \mathrm{gi}(\mathrm{univ})$ is nonempty yet $B_{1/2}(0) \not\subseteq \mathrm{gi}(\mathrm{univ})$ and $\max_{\mathbb{S}_{1/2}^{G_{x_0}}} Df(0) = -1 < 1 = |D|f(0)$ (failing Eq. (39)(a), while `-1` attains Eq. (39)(b); symmetrically for `-f`, Eq. (39)(b) fails).
  - Amended statements: `lemma42_core_property` (literal `y`-dependent Lemma 4.2), `lemma42_geodesic_extension_to_sphere`, and `prop43_steepest_descent_existence` (the latter two under `closedBall x ρ ⊆ geodesicInterior U` with `[ProperSpace G]`, `[IsPUniformlyConvexMetricSpace G p c]`, and `[Nontrivial G]`).

### 8. Uniform Radius in Steepest Descent (Proposition 4.4)

- **Source location**: Proposition 4.4 (`LukPinYan_arxiv.tex:917-953`).
- **Observation**: Proposition 4.4 writes condition (iii) as a pointwise radius $\rho$ depending on $x \in \mathrm{lev}_{\le f(x^0)}(f)$, whereas the proof at lines 939 and 950 requires a *uniform* $\rho > 0$ independent of $x$ to choose a single $\underline{\delta} > 0$. (By contrast, Theorem 1.3 already states the uniform-radius condition $\bigcup_{x \in \mathrm{lev}_{\le f(x^0)}(f)} B_\rho(x) \subset \mathrm{gi}(U)$ directly in its hypothesis (ii), with Algorithm 1's while-loop guard $\mathcal{D}_k \neq \emptyset$ governing active steps.)
- **Verification**:
  - Counterexample (`SteepestDescentCounterexamples.lean`): `prop44_variable_rho_counterexample` constructs $f(z) = z^2 + z$ on $U = (0, 2) \subset \mathbb{R}$ with $x_k = 1/(k+2)$ and $\rho_k = 1/(2(k+2))$, where $I_{\mathrm{ad}}^k = \emptyset$ for every $\delta > 0$.
  - Amended statement (`AlmostSteepestDescent.lean`): `prop44_steepest_descent_step` proves Proposition 4.4 under a uniform $\rho > 0$. (Separately, Theorem 1.3 is formalized directly without modification in `theorem13_steepest_descent_sufficient_decrease` and `theorem13_exists_steepest_descent_sequence`.)

### 9. Relative Approximation Rate Endpoint $r_k = 1$ and $p \in (1, 2]$ (Theorem 4.6)

- **Source location**: Theorem 4.6 (`LukPinYan_arxiv.tex:1008-1046`).
- **Observation**: Assumption (iv) requires strict inequality $0 < r < r_k \le 1$, and line 1039 in the proof writes $-r_k |D|f(x^k) < -r |D|f(x^k)$, which fails when $|D|f(x^k) = 0$. Allowing $0 < r \le r_k \le 1$ handles exact steepest descent ($r_k = 1$) and vanishing steepness via nonstrict inequalities.
- **Verification**: `theorem46_almost_steepest_relative` and `theorem46_almost_steepest_relative_active` (`AlmostSteepestDescent.lean`) prove Theorem 4.6 for all $r \le r_k \le 1$ (with `0 < r` and `p ≤ 2`), paired with the non-circular single-step theorem `theorem46_rel_approx_steepest_step`, inductive step nonemptiness `theorem46_almost_steepest_relative_next_nonempty`, policy-driven trajectory construction `theorem46_exists_almost_steepest_relative_sequence_of_policy`, and unconditional trajectory existence `theorem46_exists_almost_steepest_relative_sequence`.

### 10. Threshold Parameterization and Finite Termination (Theorem 4.7 and Remark 4.8)

- **Source location**: Theorem 4.7 (`LukPinYan_arxiv.tex:1052-1107`) and Remark 4.8 (lines `1108-1118`).
- **Observation**: Theorem 4.7 introduces the stopping threshold $s^* > \varepsilon$ only inside the proof (lines 1076–1082) rather than in the statement, assumes existence of a horizon $K$ before $|D|f(x^k)$ drops below $s^*$ without invoking lower-boundedness, and leaves Remark 4.8's near-$\varepsilon$ threshold equation and strongly convex iterate rate informal. Lines 1085 and 1089 also print $\varepsilon_k$ and $\underline{\delta}_\varepsilon$ in place of $\varepsilon_0$ and $\delta$ at step $0$.
- **Verification** (`AbsoluteSteepestDescent.lean`): `theorem47_almost_steepest_absolute` makes any threshold $s^* > \varepsilon$ explicit in the statement; `theorem47_finite_termination_to_neighborhood` proves finite termination to $|D|f(x^K) < s^*$ using compactness / lower-boundedness of $f$ on $\mathrm{lev}_{\le f(x^0)}(f)$; `theorem47_abs_error_step`, `theorem47_almost_steepest_absolute_next_nonempty`, `theorem47_exists_almost_steepest_absolute_sequence_of_policy`, and `theorem47_exists_almost_steepest_absolute_sequence` give non-circular single-step interval nonemptiness, inductive next-step nonemptiness, policy-driven, and unconditional trajectory existence; `remark48_exists_threshold_close_to_eps` solves $s^* - \varepsilon = ((2 + L)/(2\sqrt{\delta_\varepsilon})) (s^*)^{1/(p-1)}$ for $s^* \in (\varepsilon, \varepsilon + \eta)$; `remark48_strongly_convex_abs_error` proves the strongly convex iterate rate; and `theorem47_remark48_absolute_neighborhood` along with `theorem47_remark48_exists_absolute_neighborhood_sequence_of_policy` and `theorem47_remark48_exists_absolute_neighborhood_sequence` combine all conclusions cleanly.

### 11. Missing Exponent Typo in Sphere Fréchet Bound (Section 5.1)

- **Source location**: Section 5.1, unnumbered display for the Fréchet-mean sphere directional derivative upper bound (`LukPinYan_arxiv.tex:1184-1188`).
- **Observation**: The displayed upper bound prints $d(\overline{y}, x_j) - d(x, x_j)^p$ and $d(y, x_j) - d(x, x_j)^p$ without the exponent $p$ on $d(\overline{y}, x_j)$ and $d(y, x_j)$ (and writes $Df_j$ without basepoint $x$).
- **Verification** (`Examples.lean`): `frechet_sphere_typo_counterexample` provides a counterexample to the literal unexponentiated inequality on $G = \mathbb{R}$, $x = 0$, $\rho = 1$, $x_1 = 3$ ($-6 \not\le -8$), and `frechetSum_sphere_normDirDeriv_le` proves the bound with $d(\overline{y}, x_j)^p$ and $d(y, x_j)^p$ restored.

### 12. Barycenter Vertex Typos on the Tripod Space (Example 5.2)

- **Source location**: Example 5.2 (`LukPinYan_arxiv.tex:1333-1340, 1407`, display at line `1337`).
- **Observation**: Line 1337 prints $(\alpha, 0)$ instead of $(a, 0)$ in the first term and repeats $(b, 1)$ in the third term in place of $(c, 1)$, whereas the intended barycenter using $(a, 0)$, $(b, 1)$, and $(c, 1)$ has the unique $C^1$ solution $\alpha = \beta = \gamma = 0$ stated at lines 1339–1340. Literally repeating $(b, 1)$ makes $(\alpha, \beta, \gamma) = (0, 1, -1)$ identically zero and hence $C^1$ along geodesics.
- **Verification** (`Examples.lean`): `example52_typo_counterexample` verifies the counterexample for the repeated $(b, 1)$ display, and `isGeodesicallyC1On_tripodBarycenter_iff` proves that with $(a, 0)$, $(b, 1)$, and $(c, 1)$ the combination is geodesically $C^1$ on `TripodSpace` if and only if $\alpha = \beta = \gamma = 0$.

### 13. Geodesic Interior Endpoint Containment (Eq. (6))

- **Source location**: Section 1.1, Eq. (6) (`LukPinYan_arxiv.tex:181-183`; used in the proofs at lines `648` and `904`).
- **Observation**: Eq. (6) literally writes $\eta \in G_y^\circ$ without requiring the extending endpoint $\eta(1)$ to lie in $V$. Without $\eta(1) \in V$, every subset $V \subseteq \mathbb{R}^n$ would coincide with its own geodesic interior (e.g., $\mathrm{gi}([0, 1]) = [0, 1]$), falsifying Proposition 3.7, Proposition 3.11, and Proposition 4.3, whereas the proofs at lines 648 ($\widehat{\gamma} : [0, 1] \to U$) and 904 ($z \in \mathrm{gi}(U)$) extend inside $V$.
- **Verification**:
  - Counterexample (`SteepnessPL.lean`): `Papers.arxiv_2607_20677.geodesicInterior_literal_counterexample` verifies on $V = [0, 1] \subset \mathbb{R}$ and $f(x) = x$ that every point of $V$ satisfies literal Eq. (6), yet $0 \notin \mathrm{gi}(V)$ (`Metric.geodesicInterior V = (0, 1)`) and $df(0)[\gamma_{[0,1]}] = 1 \neq 0$ at the minimizer $0 \in \mathrm{argmin}_V(f)$.
  - Amended definition (`PaperLib/Geometry/Metric/UniformlyConvex.lean`): `Metric.geodesicInterior V` requires `∃ z ∈ V, ∃ t ∈ Ioo 0 1, uniqueGeodesic y z t = x`, matching the paper's proofs and downstream results.

## Source & Attribution

- **Title**: *First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional Subderivatives and Basic Descent*
- **Author(s)**: D. Russell Luke, Titus Pinta, Qinyu Yan
- **Copyright**: Copyright © 2026 D. Russell Luke, Titus Pinta, Qinyu Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20677 (`arXiv:2607.20677v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every definition, construction, lemma, proposition, theorem, corollary, remark, and concrete example from compiled `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`, including the TikZ tripod space construction in Section 5.2) is formalized and proved under **standard Lean axioms** inside `namespace Papers.arxiv_2607_20677`.
- **Statement-level refinements**: Several statements in `arXiv:2607.20677v1` omit technical hypotheses or contain minor slips (such as $\eta(1) \in V$ in Eq. (6), $\lambda \ge 0$ in Eq. (13), $\limsup$ vs. $\lim$ in Lemma 3.2, `IsClosed U` in Theorem 3.13, uniform interior ball radii in Lemma 4.2 / Proposition 4.3 / Proposition 4.4, and typographical exponents/vertices in Section 5). All such cases are verified with explicit compiling counterexamples on genuine carriers and proved in repaired sharp form; see `## Formalization Notes`.
- **Shared library reuse**: Paper-independent metric geometry infrastructure is placed in `PaperLib/Geometry/Metric/UniformlyConvex.lean`, building directly on `PaperLib.Geometry.Horofunction.Visual` (`Metric.IsUniquelyGeodesicSpace`), `TauCeti` (`TauCeti.IsGeodesicSpace`, `TauCeti.IsCATZeroSpace`, `EReal` operations), and `Mathlib`.

## Module Map

### Shared Foundation (`PaperLib`)
- [`PaperLib/Geometry/Metric/UniformlyConvex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Metric/UniformlyConvex.lean): `Metric.uniqueGeodesic` reparametrization algebra, `Metric.IsPUniformlyConvexMetricSpace`, joint continuity of the geodesic bicombing, `CAT(0)` / Euclidean models and separation witnesses, the centered geodesic space `(Metric.CenteredGeodesic X x)`, the geodesic interior `Metric.geodesicInterior`, and extended-real level sets / strong geodesic convexity.

### Paper Modules (`Papers/arxiv_2607_20677`)
- [`Defs.lean`](Papers/arxiv_2607_20677/Defs.lean): Extended-real minimizers, geodesic slopes, directional sub-/superderivatives, `IsGeodesicallyC1On`, `HasLocalUniformLipschitzGradOn`, steepness, Polyak–Łojasiewicz property, Basic Descent sequences, sufficient decrease / iterate stability, and step-scaling intervals.
- [`DirectionalDerivative.lean`](Papers/arxiv_2607_20677/DirectionalDerivative.lean): Section 2 calculus (Propositions 2.2–2.3, negative-scalar counterexample, Remark 2.4, Theorem 2.5, and Section 5 finite sum rule).
- [`Smoothness.lean`](Papers/arxiv_2607_20677/Smoothness.lean): Section 3.2 Proposition 3.3 (plus counterexample), Lemma 3.4 growth bound, geodesic reversal, interior directional differentiability bridge, and Example 3.5.
- [`SteepnessPL.lean`](Papers/arxiv_2607_20677/SteepnessPL.lean): Proposition 3.7 (including interior converse), Lemma 3.10 (plus boundary counterexample), full Proposition 3.11 on convex neighborhoods (PŁ from strong convexity and smoothness on all of `U`, plus closed-ball boundary witness), and Eq. (6) literal geodesic-interior counterexample.
- [`Convergence.lean`](Papers/arxiv_2607_20677/Convergence.lean): Section 3.1 generic Basic Descent convergence (Lemma 3.2).
- [`ConvergenceCounterexamples.lean`](Papers/arxiv_2607_20677/ConvergenceCounterexamples.lean): Unbounded-step and bounded-step counterexamples to `d⁻ → 0` and `limsup = lim` on $\mathbb{R}^2$.
- [`SmoothDescent.lean`](Papers/arxiv_2607_20677/SmoothDescent.lean): Theorem 3.6 and Theorem 1.1 (under both `Continuous f` with `lowerLevelSet ⊆ U` and `U ∈ 𝓝` / `IsOpen U`), and joint satisfiability witness.
- [`SmoothDescentCounterexamples.lean`](Papers/arxiv_2607_20677/SmoothDescentCounterexamples.lean): Hilbert-space ($\ell^2$) level-set counterexample to Theorem 3.6(i) without global `Continuous f`.
- [`Theorem11Counterexample.lean`](Papers/arxiv_2607_20677/Theorem11Counterexample.lean): $\mathbb{R}^2$ non-open domain counterexample to literal Theorem 1.1.
- [`LinearConvergence.lean`](Papers/arxiv_2607_20677/LinearConvergence.lean): Theorems 3.12–3.13, non-closed counterexample, Corollary 3.14, Theorem 1.2, Corollary 3.15 (both convergence without `U ∈ 𝓝` and full-domain PŁ under `U ∈ 𝓝`), and joint satisfiability witness.
- [`SteepestDescent.lean`](Papers/arxiv_2607_20677/SteepestDescent.lean): Section 4.1 Proposition 4.1, Lemma 4.2 (both literal `y`-dependent and uniform `ρ > 0` forms, plus uniform-radius counterexample on `BroomPoint`), and Proposition 4.3 (plus sphere-only counterexample on `DeadEndPoint`).
- [`AlmostSteepestDescent.lean`](Papers/arxiv_2607_20677/AlmostSteepestDescent.lean): Proposition 4.4, Theorem 1.3, Lemma 4.5, and Theorem 4.6 (relative-error almost steepest descent).
- [`AbsoluteSteepestDescent.lean`](Papers/arxiv_2607_20677/AbsoluteSteepestDescent.lean): Theorem 4.7 and Remark 4.8 (absolute-error almost steepest descent, finite termination, near-$\varepsilon$ threshold existence, and strongly convex iterate rate).
- [`SteepestDescentCounterexamples.lean`](Papers/arxiv_2607_20677/SteepestDescentCounterexamples.lean): Variable-radius counterexample for Proposition 4.4 and joint Section 4 witness.
- [`Examples.lean`](Papers/arxiv_2607_20677/Examples.lean): Section 5.1 Fréchet means (and missing-exponent counterexample) and Section 5.2 Tripod space (`TripodSpace`) geometry, Proposition 5.1, and Example 5.2.
- [Formalization Notes](#formalization-notes): Formalization notes and statement-level refinements relative to `arXiv:2607.20677v1`.
