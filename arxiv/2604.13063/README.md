# From Weak Nonlinear Perturbation to the Homotopy Analysis Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in **Hang Xu**, *From Weak Nonlinear Perturbation to the Homotopy Analysis Method: A Rigorous Derivation and Theoretical Unification* (`arXiv:2604.13063v1`).

## Formalization Notes

The following statement discrepancies were noted in the compiled LaTeX source (`mainnoHPM220260304.tex`) of Hang Xu, *From Weak Nonlinear Perturbation to the Homotopy Analysis Method: A Rigorous Derivation and Theoretical Unification* (`arXiv:2604.13063v1`, 2026-04-16). Each discrepancy concerns missing regularity, invertibility, or global nondegeneracy hypotheses in intermediate analytical claims; none affects the algebraic HAM-to-HPM specialization or the main framework when the amended hypotheses hold.

### 1. Omitted Constant Term $\mathcal{F}(u_0)$ in the Quadratic Taylor Remainder

- **Source location**: `arXiv:2604.13063v1`, Section 2.2, Condition 2.3 (`mainnoHPM220260304.tex`, lines 134–140).
- **Note**: With $\mathcal{L}_{\mathrm{opt}} = D\mathcal{F}(u_0)$ and $\mathcal{L}_{\mathrm{opt}}(u_0) = 0$, Condition 2.3 states that $\mathcal{F}(u) - \mathcal{L}_{\mathrm{opt}}(u - u_0) = O(\|u - u_0\|^2)$ as $u \to u_0$. Because $\mathcal{L}_{\mathrm{opt}}(u_0) = 0$ does not imply $\mathcal{F}(u_0) = 0$ (for instance, in the inhomogeneous benchmark $\mathcal{F}(u) = u + u^3 - s$ with $u_0 = 0$ and $s \neq 0$, $\mathcal{F}(0) = -s \neq 0$), the quadratic Taylor remainder holds for $\mathcal{F}(u) - \mathcal{F}(u_0) - D\mathcal{F}(u_0)(u - u_0)$, whereas omitting $-\mathcal{F}(u_0)$ holds if and only if $\mathcal{F}(u_0) = 0$.
- **Lean witnesses and amended statement**: `Papers.arxiv_2604_13063.unsubtracted_residual_isBigO_sq_iff` (`Papers/arxiv_2604_13063/PerturbationFormulation.lean`) and `Papers.arxiv_2604_13063.diskCubic_not_unsubtracted_taylor_isBigO` (`Papers/arxiv_2604_13063/BanachExamples.lean`); repaired quadratic remainder in `Papers.arxiv_2604_13063.taylor_residual_isBigO_sq`.

### 2. Global $\varepsilon \in \mathbb{R}$ Algebraic Invariance vs. Endpoint ($\varepsilon = 1$) Equivalence

- **Source location**: `arXiv:2604.13063v1`, Section 3, Definition 3.1 and Eq. (8) (`mainnoHPM220260304.tex`, lines 153–161).
- **Note**: Immediately following Definition 3.1 (Algebraic Invariance), the text states that Eq. (5) follows from algebraic transformations of Eq. (2) ($h H(\mathbf{r})\mathcal{F}(u) = 0$) and is therefore algebraically invariant for all $\varepsilon \in \mathbb{R}$, leading to Eq. (8). Reversible rearrangements between Eq. (4), Eq. (5), and Eq. (8) indeed hold identically for all $\varepsilon \in \mathbb{R}$ (`IsAlgebraicallyInvariant`), whereas equivalence with the $\varepsilon$-independent equation $h H(\mathbf{r})\mathcal{F}(u) = 0$ (Eq. (2)) holds at $\varepsilon = 1$ and fails at $\varepsilon = 0$ whenever $\mathcal{F}(u) = 0$ and $\mathcal{L}_{\mathrm{opt}}(u - u_0) \neq 0$.
- **Lean witness and amended statements**: `Papers.arxiv_2604_13063.not_forall_homotopyOp_eq_zero_iff_scaled_eq_zero` and `Papers.arxiv_2604_13063.isAlgebraicallyInvariant_weakPerturbOp_eq_neg` (`Papers/arxiv_2604_13063/PerturbationFormulation.lean`).

### 3. $C^1$ vs. $C^\infty$ Regularity and Uniqueness vs. Invertibility in the Local IFT Setup

- **Source location**: `arXiv:2604.13063v1`, Section 3, Definition 3.2 and Implicit Function Theorem items (1)–(4) (`mainnoHPM220260304.tex`, lines 163–195).
- **Note**:
  1. Line 168 defines $\mathcal{F}$ to be $C^\infty$-smooth if $D\mathcal{F}(u)$ is continuous on $\mathbb{X}$, which characterizes $C^1$-smoothness (`ContDiff ℝ 1`) rather than $C^\infty$-smoothness (`ContDiff ℝ ∞`).
  2. Line 194 states that invertibility of $D_u\mathcal{G}(0, u_0) = \mathcal{L}_{\mathrm{opt}}$ follows from uniqueness of the solution $u_0$ to $\mathcal{L}_{\mathrm{opt}}(u) = 0$. On an infinite-dimensional Banach space $\mathbb{X}$, uniqueness of $u_0$ yields injectivity of $\mathcal{L}_{\mathrm{opt}}$, not surjectivity or bounded invertibility.
- **Lean witnesses and amended statements**: `Papers.arxiv_2604_13063.exists_contDiff_one_not_contDiff_two` (`Papers/arxiv_2604_13063/AnalyticContinuation.lean`), `Papers.arxiv_2604_13063.exists_disk2D_contDiff_one_not_contDiff_top`, and `Papers.arxiv_2604_13063.exists_disk2D_injective_clm_not_isInvertible` (`Papers/arxiv_2604_13063/BanachExamples.lean`); repaired local IFT statements in `Papers.arxiv_2604_13063.exists_local_contDiff_homotopy_curve` and `Papers.arxiv_2604_13063.exists_local_analytic_homotopy_curve`.

### 4. Global Real-Analytic Continuation Across $[0, 1]$ (Lemma 4.1)

- **Source location**: `arXiv:2604.13063v1`, Section 4, Lemma 4.1 (`mainnoHPM220260304.tex`, lines 204–215).
- **Note**: Lemma 4.1 states that if $\mathcal{G}(\varepsilon, u)$ is real-analytic in $\varepsilon$ on an open neighborhood $U \supset [0, 1]$ for each fixed $u$ and $C^\infty$-smooth in $u$ for each fixed $\varepsilon \in U$, then the local solution curve $u(\varepsilon)$ near $\varepsilon = 0$ admits a unique real-analytic continuation to $[0, 1]$. Without joint real-analyticity, compactness of the zero locus over $[0, 1]$, and nondegeneracy (invertibility of $D_u\mathcal{G}(\varepsilon, u)$) along the continuation path, three distinct obstructions occur:
  1. A local branch can encounter a fold bifurcation before reaching $\varepsilon = 1$, leaving no continuous solution curve on $[0, 1]$ even when both endpoints $\varepsilon = 0$ and $\varepsilon = 1$ have unique nondegenerate solutions.
  2. Even for an affine operator with invertible endpoint derivatives, $D_u\mathcal{G}(\varepsilon, u)$ can vanish at an interior point $\varepsilon = 1/2$.
  3. Even when $D_u\mathcal{G}(\varepsilon, u)$ is everywhere invertible and a unique smooth curve $u : [0, 1] \to \mathbb{X}$ exists, slicewise real-analyticity in $\varepsilon$ and $C^\infty$-smoothness in $u$ do not imply that $u(\varepsilon)$ is real-analytic in $\varepsilon$.
- **Lean witnesses and amended statements**: `Papers.arxiv_2604_13063.exists_analytic_homotopy_no_continuous_curve`, `Papers.arxiv_2604_13063.exists_affine_homotopy_singular_at_half`, `Papers.arxiv_2604_13063.exists_smooth_implicit_not_analyticAt` (`Papers/arxiv_2604_13063/AnalyticContinuation.lean`), and `Papers.arxiv_2604_13063.diskFoldCubic_no_continuous_homotopy_curve` (`Papers/arxiv_2604_13063/BanachExamples.lean`); repaired continuation criteria in `Papers.arxiv_2604_13063.exists_unique_analytic_continuation_on_Icc` and `Papers.arxiv_2604_13063.exists_analytic_homotopy_curve_of_contraction`.

### 5. Closed Graph vs. Continuity for Nonlinear Solution Curves (Theorem 4.1)

- **Source location**: `arXiv:2604.13063v1`, Section 4, Theorem 4.1 (`mainnoHPM220260304.tex`, lines 223–235).
- **Note**: The proof of Theorem 4.1 shows that the graph $\Gamma = \{(\varepsilon, u(\varepsilon)) \in [0,1] \times \mathbb{X} \mid \mathcal{G}(\varepsilon, u(\varepsilon)) = 0\}$ is closed in $[0,1] \times \mathbb{X}$ and invokes the Closed Graph Theorem for Banach spaces to conclude continuity of $u : [0,1] \to \mathbb{X}$. The Banach Closed Graph Theorem applies to linear operators between Banach spaces rather than arbitrary nonlinear curves; for a general curve $u : [0,1] \to \mathbb{X}$, a closed graph implies continuity once $u([0,1])$ is contained in a compact set (or when $u$ is obtained from the analytic/smooth continuation theorem).
- **Lean witness and amended statements**: `Papers.arxiv_2604_13063.exists_closed_graph_not_continuousOn_Icc` (`Papers/arxiv_2604_13063/AnalyticContinuation.lean`); amended statements in `Papers.arxiv_2604_13063.continuousOn_of_isClosed_graph_of_isCompact`, `Papers.arxiv_2604_13063.continuousOn_extended_curve`, and `Papers.arxiv_2604_13063.extended_curve_eps_delta`.

### 6. Invertibility at $\varepsilon = 1$ and Along Interior Points (Proposition 4.1)

- **Source location**: `arXiv:2604.13063v1`, Section 4, Proposition 4.1(2)–(3) (`mainnoHPM220260304.tex`, lines 237–254).
- **Note**:
  1. Item (2) deduces invertibility of $D\mathcal{F}(u^*)$ from global uniqueness of the solution $u^*$ to $\mathcal{F}(u) = 0$; uniqueness of a root does not preclude a degenerate critical point where $D\mathcal{F}(u^*) = 0$.
  2. Item (3) states that $(1 - \varepsilon)\mathcal{L}_{\mathrm{opt}} + \varepsilon h H(\mathbf{r})D\mathcal{F}(u(\varepsilon))$ is a convex combination of invertible operators and therefore remains invertible on $[0, 1]$ by openness of the invertible group. Openness guarantees invertibility in a neighborhood of the invertible endpoints $\varepsilon = 0$ and $\varepsilon = 1$, whereas convex combinations of two invertible operators can become singular at interior points $\varepsilon \in (0, 1)$ (for instance, at $\varepsilon = 1/2$ when $h = -1$, $H = 1$, $\mathcal{L}_{\mathrm{opt}} = \mathrm{id}$, and $D\mathcal{F}(u(1/2)) = \mathrm{id}$).
- **Lean witnesses and amended statements**: `Papers.arxiv_2604_13063.exists_unique_root_not_isInvertible_fderiv`, `Papers.arxiv_2604_13063.exists_affine_homotopy_singular_at_half` (`Papers/arxiv_2604_13063/AnalyticContinuation.lean`), `Papers.arxiv_2604_13063.diskCubic_hpm_midpoint_singular`, and `Papers.arxiv_2604_13063.diskDegenerateRoot_not_isInvertible_at_one` (`Papers/arxiv_2604_13063/BanachExamples.lean`); repaired boundary invertibility and one-sided neighborhood stability in `Papers.arxiv_2604_13063.isInvertible_spatialFDeriv_homotopyOp_one_iff` and `Papers.arxiv_2604_13063.eventually_isInvertible_spatialFDeriv_near_one`.

## Source & Attribution

- **Title**: *From Weak Nonlinear Perturbation to the Homotopy Analysis Method: A Rigorous Derivation and Theoretical Unification*
- **Author(s)**: Hang Xu (State Key Lab of Ocean Engineering, School of Ocean and Civil Engineering, Shanghai Jiao Tong University)
- **Copyright**: Copyright © 2026 Hang Xu (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2604.13063](https://arxiv.org/abs/2604.13063) (`arXiv:2604.13063v1`, submitted 2026-03-19, updated 2026-04-16); arXiv `math.GM` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2604_13063.lean` and `Papers/arxiv_2604_13063/*.lean`) and companion `README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:2604.13063v1`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems are proved in **Lean under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions.

- **Formalized analytical content**:
  - Decomposed nonlinear operator $\mathcal{F}(u) = L(u) + N(u) - s(\mathbf{r})$ on real normed/Banach spaces over Euclidean domains $\Omega \subset \mathbb{R}^n$, bounded continuous and real-analytic auxiliary multipliers $H$, zero-locus scaling equivalence both via units in $C_b(\Omega, \mathbb{R})$ and via the real-analytic identity theorem on preconnected open domains, derivation of the weak-nonlinear perturbation equation and homotopy deformation equation $(1 - \varepsilon)\mathcal{L}_{\mathrm{opt}}(u - u_0) = -\varepsilon h H(\mathbf{r})\mathcal{F}(u)$, and the three weak-nonlinearity validity estimates (Section 2).
  - Reversible algebraic invariance across all $\varepsilon \in \mathbb{R}$, Fréchet differentiability and $C^\infty$ / real-analytic regularity of the parameterized homotopy operator $\mathcal{G}(\varepsilon, u)$, and local Implicit Function Theorem existence and uniqueness of $C^\infty$ and real-analytic solution paths at $(0, u_0)$ (Section 3).
  - Repaired global real-analytic continuation on $[0, 1]$ under compactness and nondegeneracy (`exists_unique_analytic_continuation_on_Icc`), quantitative Banach-space HAM contraction continuation (`exists_analytic_homotopy_curve_of_contraction`, `exists_contDiff_homotopy_curve_of_contraction`), $\varepsilon$-$\delta$ continuity of the extended path, compact closed-graph continuity (`continuousOn_of_isClosed_graph_of_isCompact`), and boundary compatibility as $\varepsilon \to 1^-$ including local stability of invertibility near $\varepsilon = 1$ (Section 4).
  - Canonical HAM zeroth-order deformation operator $\mathcal{H}(\varphi; p)$, endpoint equivalence at $p = 1$ and linear recovery at $p = 0$, He's Homotopy Perturbation Method (HPM) operator and step-by-step specialization under $\mathcal{L}_{\mathrm{opt}} = L$, $\hbar = -1$, $H(\mathbf{r}) = 1$, exact equivalence of the $k$-th order HAM deformation equations and HPM recursive equations and Taylor series partial sums for all $k \ge 1$ under injectivity of $L$, and strict degrees-of-freedom separation between HAM and HPM (Section 5).
  - Concrete infinite-dimensional Banach function-space realization on $C_b(\mathbb{D}, \mathbb{R})$ over the 2D open unit disk $\mathbb{D} \subset \mathbb{R}^2$ (`diskCubic_joint_verification`), together with infinite-dimensional counterexamples witnessing every statement discrepancy documented in `## Formalization Notes`.
- **Non-mathematical literature bibliometrics outside theorem scope**:
  - Web of Science publication and citation totals reported in Section 1 (6,465 HAM publications / 116,224 non-self-citations; 5,235 HPM publications / 90,456 non-self-citations).

## Section-to-Module Mapping

| Paper Section (`arXiv:2604.13063v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2604_13063.lean` | Re-exports all four modules below |
| §2.1 Homotopy transformation via perturbation analysis (Eqs. (1)–(6)), §2.2 Validity conditions (Conditions 2.1–2.3, Eq. (7)) & §3 Algebraic invariance (Definition 3.1, Eq. (8)) | `Papers/arxiv_2604_13063/PerturbationFormulation.lean` | `auxMulCLM`, `auxMulCLE`, `scaledAuxCLE`, `bcfOfAnalyticOnClosure`, `nonlinearOp`, `scaled_nonlinearOp_eq_zero_iff`, `pointwise_scaled_eq_zero_iff_of_analyticOnNhd`, `weakPerturbOp`, `homotopyOp`, `IsAlgebraicallyInvariant`, `norm_perturbation_lt_norm_linear`, `norm_perturbation_core_le_on_ball`, `taylor_residual_isBigO_sq` |
| §3 Fréchet differentiability & IFT (Definition 3.2), §4 Lemma 4.1 (Real-analytic extension), Theorem 4.1 (Path continuity) & Proposition 4.1 (Boundary compatibility) | `Papers/arxiv_2604_13063/AnalyticContinuation.lean` | `hasFDerivAt_iff_tendsto_norm_div`, `contDiff_homotopyOp`, `spatialFDeriv_homotopyOp`, `exists_local_contDiff_homotopy_curve`, `exists_local_analytic_homotopy_curve`, `exists_unique_analytic_continuation_on_Icc`, `exists_analytic_homotopy_curve_of_contraction`, `continuousOn_extended_curve`, `continuousOn_of_isClosed_graph_of_isCompact`, `boundary_compatibility_tendsto`, `eventually_isInvertible_spatialFDeriv_near_one` |
| Section 5: Proof of HPM as a special case of HAM (Definition 5.1, Eqs. (9)–(10), Theorem 5.1, Eqs. (11)–(16), higher-order series equivalence, Table 1) | `Papers/arxiv_2604_13063/HomotopyUnification.lean` | `hamZerothOrder`, `hamZerothOrder_eq_homotopyOp`, `hamZerothOrder_one_eq_zero_iff`, `hamZerothOrder_one_eq_zero_iff_of_analyticOnNhd`, `hpmHomotopy`, `hamZerothOrder_specializes_to_hpm`, `ham_higher_order_deformation`, `hpm_higher_order_recursion`, `ham_hpm_higher_order_eq_iff`, `taylorCoeff_eq_of_ham_hpm`, `taylorPartialSum_eq_of_ham_hpm`, `exists_ham_zero_not_hpm_zero` |
| Cross-section infinite-dimensional 2D unit-disk Banach realization & counterexamples | `Papers/arxiv_2604_13063/BanachExamples.lean` | `unitDisk2D`, `Disk2DBanach`, `not_finiteDimensional_disk2DBanach`, `diskCubicOp`, `diskCubic_joint_verification`, `diskFoldCubic_no_continuous_homotopy_curve`, `diskCubic_hpm_midpoint_singular`, `diskDegenerateRoot_not_isInvertible_at_one` |

See `## Formalization Notes` for six statement discrepancies noted during formalization of `arXiv:2604.13063v1`.
