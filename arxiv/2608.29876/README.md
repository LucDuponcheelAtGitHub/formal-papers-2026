# Formalization of `arXiv:2608.29876`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Local Density Approximation and Other Limit Regimes for a Homogeneous Bose Gas with Repulsive Three-Body Interactions in Low-Dimensional Space* (`arXiv:2608.29876v1`, source file `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex`).

## Source & Attribution

- **Title**: *Local Density Approximation and Other Limit Regimes for a Homogeneous Bose Gas with Repulsive Three-Body Interactions in Low-Dimensional Space*
- **Author(s)**: Thi Anh Thu Doan, Dinh-Thi Nguyen
- **Copyright**: Copyright © 2026 Thi Anh Thu Doan, Dinh-Thi Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29876v1 (`arXiv:2608.29876v1`); DOI: https://doi.org/10.1007/s10013-026-00811-z; Vietnam Journal of Mathematics (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2608_29876`.
- **Carriers**: Formulated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
  - Sobolev spaces $H^1(\mathbb{R}^d) = W^{1,2}(\mathbb{R}^d)$ via `TauCeti.W1p0 volume ⊤Ω[d] 2`, unit mass sphere `TauCeti.massSphere ⊤Ω[d] 1`, spatial translations `W1p0.translateUniv`, mass-preserving dilations `W1p0.fiberDilateUniv`, and `TauCeti.absW1p0`;
  - Elliptic regularity and moving-plane tools (`TauCeti.PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq`, De Giorgi–Nash–Moser Hölder continuity, Hopf lemma, and strong maximum principle);
  - Reusable upstream `PaperLib` theorems (`PaperLib.Analysis.SemilinearEllipticSplitting.*` for the Euler–Lagrange derivation, Weinstein sharp 2D Gagliardo–Nirenberg ground state, Kwong fixed-frequency uniqueness, and Brezis–Lieb splitting).
- **Generalizations beyond the source statements**:
  - Thomas–Fermi existence, exact energy $E_{a,b}^{\mathrm{TF}} = -\frac{3a^2}{8b}$, two-value characterization, radial-monotone uniqueness, and the two-ball counterexample (`WeinsteinAndTF.lean`) are proved for every $d \ge 1$ (covering Remark 1.3(2) for $d > 2$).
  - Both Theorem 1.2(i) ($L^1 \cap L^3$ density convergence) and Theorem 1.2(iii) at $a_0 = a_*$ establish **whole-sequence** convergence, and Theorem 1.2(i), (ii), and subcritical (iii) omit unused convergence hypotheses on the secondary parameter ($a_n \to a_0$ in 1D; $b_n \to b_0$ in 2D).

## Module Map

| Module | Main Contents & Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv-2608.29876.lean`](Papers/arxiv_2608_29876/Umbrella.lean) | Top-level re-export, combined Theorem 1.1 & Theorem 1.2 entrypoints (`nls_and_threshold_existence`, `tf_existence_energy_and_uniqueness`, `tendsto_tf_rescaledDensity_and_energy`, `tendsto_cubicQuintic_1d`, `tendsto_cubicQuintic_2d`, `tendsto_criticalCubic_2d`), and `joint_domain_nonvacuity`. |
| [`Defs.lean`](Papers/arxiv_2608_29876/Defs.lean) | $H^1(\mathbb{R}^d) \hookrightarrow L^q(\mathbb{R}^d)$ ($1 \le d \le 2$), Eq. (1.2) (`nlsEnergy`), Eq. (1.1) (`nlsInfEnergy`, `IsNLSMinimizer`), Eq. (1.3) (`aStar`, `weinstein_gagliardoNirenberg_2d`, `weinsteinNormalizedGroundState`), coercivity and rescaling laws, and Eq. (1.4)/Eq. (1.5)/Eq. (1.6) (`tfAdmissible`, `tfEnergy`, `tfInfEnergy`, `tfCanonicalMinimizer`). |
| [`WeinsteinAndTF.lean`](Papers/arxiv_2608_29876/WeinsteinAndTF.lean) | 2D Weinstein sharpness & full optimizer classification, sharp 2D existence threshold ($E_{a,b}^{\mathrm{NLS}} = 0$ and non-existence for $a \le a_*$), Theorem 1.1(ii) TF existence and $E_{a,b}^{\mathrm{TF}} = -\frac{3a^2}{8b}$, radial-antitone uniqueness repair, and two-ball counterexample. |
| [`Existence.lean`](Papers/arxiv_2608_29876/Existence.lean) | Strict negativity $E_{a,b}^{\mathrm{NLS}} < 0$, uniform $H^1$ coercivity bounds, Lions non-vanishing + Brezis–Lieb compactness (`nls_compactness_of_tendsto_params`), and Theorem 1.1(i) existence of 1D and 2D NLS minimizers. |
| [`Regularity.lean`](Papers/arxiv_2608_29876/Regularity.lean) | Weak cubic–quintic Euler–Lagrange equation (`IsWeakCubicQuinticSol`) with $\lambda > 0$ and classical $C^2(\mathbb{R}^d)$ regularity and decay at infinity (`exists_classicalC2_of_isWeakCubicQuinticSol`). |
| [`Symmetry.lean`](Papers/arxiv_2608_29876/Symmetry.lean) | Strong maximum principle sign dichotomy, Gidas–Ni–Nirenberg moving-plane radial symmetry and strict decrease (Remark 1.3(1)), unconditional radial monotonicity of $u(\cdot - y)^2$, everywhere-negative $C^2$ minimizer witness (`exists_neg_c2_nlsMinimizer`), and $C^2$ radial profile of $Q_0$. |
| [`ThomasFermiTrial.lean`](Papers/arxiv_2608_29876/ThomasFermiTrial.lean) | Normalized Yukawa-type radial trial kernel `tfTrialKernel`, convolution `tfKernelConv`, Young/Jensen bounds, and $L^2(\mathbb{R}^d)$ approximate-identity convergence. |
| [`ThomasFermiEnergy.lean`](Papers/arxiv_2608_29876/ThomasFermiEnergy.lean) | Smooth regularized trial state $\sqrt{g_\mu * \varrho_{a,b}^{\mathrm{TF}}}$ and Theorem 1.2(i) energy limit Eq. (1.8) (`tendsto_nlsInfEnergy_tf`). |
| [`ThomasFermiProfile.lean`](Papers/arxiv_2608_29876/ThomasFermiProfile.lean) | Quantitative radial Thomas–Fermi $L^1 \cap L^3$ stability bounds and whole-sequence Theorem 1.2(i) density convergence Eq. (1.7). |
| [`CubicQuinticLimits.lean`](Papers/arxiv_2608_29876/CubicQuinticLimits.lean) | Theorem 1.2(ii) 1D cubic(-quintic) energy/minimizer limits, Theorem 1.2(iii) supercritical 2D cubic–quintic limits ($a_* < a_0 < \infty$), and critical 2D scale `cubic2dScale` + trial upper bound. |
| [`CriticalCubic2D.lean`](Papers/arxiv_2608_29876/CriticalCubic2D.lean) | Theorem 1.2(iii) 2D critical cubic energy and whole-sequence strong $H^1(\mathbb{R}^2)$ minimizer limits ($a_n \searrow a_*$), unconditionally up to signs and translations, without sign factors for a.e. nonnegative minimizers, and with an explicit negative-minimizer counterexample. |

## Verification & Errata

- Build, linter, module-system, and axiom checks were run cleanly on a single frozen commit (`lake build`, scoped `runLinter`, `module-system`, and `axioms`).
- Two statement discrepancies between the informal text and the precise mathematical theorems (Thomas–Fermi non-uniqueness without radial monotonicity, and global sign symmetry $u \mapsto -u$ in real-valued NLS minimization) are documented with explicit compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Formalization Notes

Source reference: `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876v1`).

1. **Unqualified uniqueness of the Thomas–Fermi minimizer (Theorem 1.1(ii), line 128; Eq. (1.4) / lines 115, 282)**

   * **Statement discrepancy**: Theorem 1.1(ii) states that the Thomas–Fermi minimization problem $E_{a,b}^{\mathrm{TF}}$ admits a (unique) minimizer (up to translation, as stated on lines 115 and 282) for every $a, b > 0$. Because $\mathcal{E}_{a,b}^{\mathrm{TF}}[\varrho] = \int_{\mathbb{R}^d} \bigl(-\frac{a}{2}\varrho^2 + \frac{b}{6}\varrho^3\bigr)$ contains no gradient or rearrangement-breaking term, every measurable set $E \subseteq \mathbb{R}^d$ of Lebesgue measure $\frac{2b}{3a}$ produces an admissible minimizer $\frac{3a}{2b}\mathbf{1}_E$ (`isTFMinimizer_iff_ae_twoValues` in [`WeinsteinAndTF.lean`](Papers/arxiv_2608_29876/WeinsteinAndTF.lean)). In particular, a disjoint union of two open balls of half-volume yields a minimizer that is not almost everywhere equal to any spatial translate of the canonical single-ball minimizer $\varrho_{a,b}^{\mathrm{TF}}$.
   * **Formal counterexample**: `exists_two_not_translate_ae_tfMinimizer` in [`WeinsteinAndTF.lean`](Papers/arxiv_2608_29876/WeinsteinAndTF.lean) constructs an explicit two-ball Thomas–Fermi minimizer $\varrho$ for every $d \ge 1$ and $a, b > 0$ and proves $\forall y \in \mathbb{R}^d$, $\neg(\varrho =^{\mathrm{a.e.}} \varrho_{a,b}^{\mathrm{TF}}(\cdot - y))$.
   * **Formal repair**: Uniqueness up to almost-everywhere equality holds once radial symmetry and radial nonincreasing monotonicity ($\|x\| \le \|y\| \implies \varrho(y) \le \varrho(x)$) are imposed (`tfMinimizer_unique_of_radiallySymmetric_antitone` in [`WeinsteinAndTF.lean`](Papers/arxiv_2608_29876/WeinsteinAndTF.lean)). Since Theorem 1.2(i) only uses radial monotonicity of $u_n(\cdot - y_n)^2$, whole-sequence convergence to $\varrho_{1,1}^{\mathrm{TF}}$ in $L^1 \cap L^3(\mathbb{R}^d)$ still holds via `tf_radial_stability_bounds` (`ThomasFermiProfile.lean`).

2. **Global sign symmetry of real-valued NLS minimizers (Theorem 1.2(iii) / Eq. (1.13), line 173; Remark 1.3(1), line 185)**

   * **Statement discrepancy**: Remark 1.3(1) states unconditionally that any minimizer of $E_{a,b}^{\mathrm{NLS}}$ is nonnegative, radially symmetric, and decreasing, and Theorem 1.2(iii) (Eq. (1.13)) states that for any sequence $\{u_n\}$ of minimizers of $E_{a_n, b_n}^{\mathrm{NLS}}$ with $a_n \to a_*$, the rescalings $\ell_n^{1/2} u_n(\ell_n^{1/2}\cdot)$ converge (up to translation) to the positive Weinstein ground state $Q_0$. For real-valued functions $u \in H^1(\mathbb{R}^d)$, both the unit-mass constraint $\|u\|_{L^2}^2 = 1$ and the functional $\mathcal{E}_{a,b}^{\mathrm{NLS}}[u]$ are even under $u \mapsto -u$ (`nlsEnergy_neg`, `IsNLSMinimizer.neg`), so replacing a positive minimizer $u$ by $-u$ produces an everywhere strictly negative $C^2$ minimizer.
   * **Formal counterexamples**:
     - `exists_neg_c2_nlsMinimizer` in [`Symmetry.lean`](Papers/arxiv_2608_29876/Symmetry.lean) constructs a $C^2$ NLS minimizer $u$ in every 1D and 2D existence regime whose representative satisfies $g(x) < 0$ everywhere on $\mathbb{R}^d$.
     - `exists_neg_minimizer_seq_not_tendsto_cubic_2d` in [`CriticalCubic2D.lean`](Papers/arxiv_2608_29876/CriticalCubic2D.lean) constructs, for any $a_n > a_*$ and $b_n > 0$, a sequence of minimizers $u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$ for which no sequence of spatial translations $y_n \in \mathbb{R}^2$ makes $T_{y_n}(u_n)_{\sqrt{\ell_n}}$ converge in $H^1(\mathbb{R}^2)$ to $Q_0$.
   * **Formal repairs**:
     - Every NLS minimizer has a strict sign $\sigma \in \{1, -1\}$ and is radially symmetric and strictly radially decreasing up to $(\sigma, y)$ (`exists_radial_profile_of_isNLSMinimizer`), unconditionally has a positive radially decreasing translated squared density $u(\cdot - y)^2$ (`exists_translate_sq_ae_radial_antitone_of_isNLSMinimizer`), and is strictly positive once almost-everywhere nonnegativity is assumed (`exists_pos_radial_profile_of_isNLSMinimizer_ae_nonneg` in [`Symmetry.lean`](Papers/arxiv_2608_29876/Symmetry.lean)).
     - For Theorem 1.2(iii) at $a_0 = a_*$, whole-sequence strong $H^1(\mathbb{R}^2)$ convergence to $Q_0$ holds unconditionally up to signs $\sigma_n \in \{1, -1\}$ and translations $y_n \in \mathbb{R}^2$ (`exists_sign_translate_tendsto_cubic_2d`, `tendsto_criticalCubic_2d`), and up to translations alone once a.e. nonnegativity of $u_n$ and $Q_0$ is assumed (`exists_translate_tendsto_cubic_2d_of_ae_nonneg`, `tendsto_criticalCubic_2d_of_ae_nonneg` in [`CriticalCubic2D.lean`](Papers/arxiv_2608_29876/CriticalCubic2D.lean) and [`Papers/arxiv-2608.29876.lean`](Papers/arxiv_2608_29876/Umbrella.lean)).
