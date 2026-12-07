# Positivity-Preserving Semi-Lagrangian Discontinuous Galerkin Methods for Multi-Species Vlasov–Ampère Models of Plasma (`arXiv:2609.32206v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`; zero custom axioms or external axiomatized theorems) of all compiled mathematical definitions, propositions, lemmas, algorithms, and benchmark PDE/initial-data identities in Gambo and Rossmanith (`arXiv:2609.32206v1`), strictly inside `namespace Papers.arxiv_2609_32206`.

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of Gambo and Rossmanith, *Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species Vlasov–Ampère models of plasma* (`arXiv:2609.32206v1`, submitted 2026-09-26, compiled text in `main.tex`, excluding lines 1097–1370 inside `\begin{comment}`). Each item cites the exact compiled location in `arXiv:2609.32206v1`, supplies a compiling Lean counterexample on genuine DG mesh/polynomial objects satisfying the paper's assumptions, and records the repaired Lean theorem proved under standard Lean axioms.

---

### 1. Sign Reversal in the SLDG Positivity Quadrature Points (Lemmas 3–4 and §3.4.3)

- **Compiled locations** (`main.tex`, `arXiv:2609.32206v1`):
  - Lemma 3 (Section 3.4.1, lines 1080–1081)
  - Lemma 4 (Section 3.4.2, lines 1386–1387)
  - Section 3.4.3 point definitions (lines 1417–1418 and lines 1437–1438; line 1438 also prints $\mu_{(i,s,k)}$ in place of $\nu_{(i,s,k)}$ in the second coordinate)

- **Note**: In Problem $\mathcal{A}$, Eq. (94) (`main.tex:1054–1065`) evaluates the upstream cell polynomial $F^n$ at the Gauss–Legendre points
  $$\bigl(1 + \mu_{(j,s,k)}(\alpha_\ell - 1),\ \eta_k\bigr) \quad \text{and} \quad \bigl(-\mu_{(j,s,k)} + \alpha_\ell(1 - \mu_{(j,s,k)}),\ \eta_k\bigr),$$
  and in Problem $\mathcal{B}$ (Eq. (84), `main.tex:946–965`), the analogous source-cell evaluation points are
  $$\bigl(\xi_k,\ 1 + \nu_{(i,s,k)}(\alpha_\ell - 1)\bigr) \quad \text{and} \quad \bigl(\xi_k,\ -\nu_{(i,s,k)} + \alpha_\ell(1 - \nu_{(i,s,k)})\bigr).$$
  However, the formal statements of Lemma 3 (lines 1080–1081), Lemma 4 (lines 1386–1387), and the point sets in Section 3.4.3 (lines 1417–1418, 1437–1438) instead state the forward substitution formulas $\bigl(-1 + \mu(\alpha_\ell + 1),\ \eta_k\bigr)$ and $\bigl(\mu + \alpha_\ell(1 - \mu),\ \eta_k\bigr)$ (and their $\nu$ counterparts in Problem $\mathcal{B}$). Those printed coordinates do not match the intervals $[1 - 2\mu, 1]$ and $[-1, 1 - 2\mu]$ over which $F^n$ is actually integrated in Eq. (94) (and $[1 - 2\nu, 1]$ / $[-1, 1 - 2\nu]$ in Problem $\mathcal{B}$).

- **Lean counterexamples**:
  - [`sldgUpdateX_paper_sign_counterexample`](Papers/arxiv_2609_32206/Limiter/MeanPositivity.lean): On the cubic (`Mdeg = 3`) two-species mesh `twoSpeciesWitnessMesh` with `dt = 1 / 24`, placing the degree-3 polynomial `counterexampleCellPolyX` ($1 + 200(\xi + 1)^2(3/4 - \xi)$) in cell `(0, 1)` and the constant polynomial `1` in all other cells yields cell averages `≥ 1` everywhere and pointwise values `≥ 1` at all printed Lemma 3 points (`(-1 + μ(α_ℓ + 1), η_k)` and `(μ + α_ℓ(1 - μ), η_k)`), while the updated cell average `sldgUpdateX M 0 Q (1 / 24) 1 1` is strictly negative (`< 0 < 1`).
  - [`sldgUpdateVPeriodic_paper_sign_counterexample`](Papers/arxiv_2609_32206/Limiter/MeanPositivity.lean): Analogously for Problem $\mathcal{B}$ on `twoSpeciesWitnessMesh` (`Mdeg = 3`, `E^\star \equiv 1`, `q/m = 1`, `dt = 1 / 4`), placing `counterexampleCellPolyV` ($1 + 200(\eta + 1)^2(3/4 - \eta)$) in row `j = 0` and `1` in row `j = 1` gives cell averages `≥ 1` and pointwise values `≥ 1` at all printed Lemma 4 points, yet `sldgUpdateVPeriodic M 0 Q Estar 1 (1 / 4) 0 1` is strictly negative (`< 0 < 1`).

- **Amended statements**: [`sldgUpdateX_positivity_mean`](Papers/arxiv_2609_32206/Limiter/MeanPositivity.lean), [`sldgUpdateVPeriodic_positivity_mean`](Papers/arxiv_2609_32206/Limiter/MeanPositivity.lean), and [`sldgUpdateV_positivity_mean_of_interior`](Papers/arxiv_2609_32206/Limiter/MeanPositivity.lean) (together with their Zhang–Shu-coupled counterparts [`sldgUpdateX_zhangShu_positivity_mean`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean), [`sldgUpdateVPeriodic_zhangShu_positivity_mean`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean), and [`sldgUpdateV_zhangShu_positivity_mean_of_interior`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean)) prove positivity-in-the-mean using the corrected points `posPointALeft`/`posPointARight` (`posPointsA`) and `posPointBLeft`/`posPointBRight` (`posPointsB`).

---

### 2. Omitted Threshold Offset $-\varepsilon$ in the Damping Parameter for $\varepsilon > 0$ (§3.4.3)

- **Compiled location**: `main.tex` (`arXiv:2609.32206v1`), Section 3.4.3, damping-parameter formula (line 1430), paired with line 1401.

- **Note**: Line 1401 specifies enforcing the positive lower bound $F^n_{(i,j,s)}(\xi,\eta) \ge \varepsilon > 0$ on $\chi_{M_{\mathrm{pos}}}$ assuming cell averages satisfy $Q^n_{(i,j,s,1)} \ge \varepsilon > 0$. However, the damping-parameter formula in Section 3.4.3 (line 1430) defines $\theta_{(i,j,s)}$ without subtracting $\varepsilon$ in the numerator:
  $$\theta_{(i,j,s)} = \min\left\{ 1, \, \frac{Q^n_{(i,j,s,1)}}{Q^n_{(i,j,s,1)} - F^{\min}_{(i,j,s)}} \right\}.$$
  When $\varepsilon = 0$, this formula is exact. When $\varepsilon > 0$ and $0 \le F^{\min}_{(i,j,s)} < \varepsilon \le Q^n_{(i,j,s,1)}$, the quotient $Q^n_{(i,j,s,1)} / (Q^n_{(i,j,s,1)} - F^{\min}_{(i,j,s)})$ is at least $1$, so the printed formula evaluates to $\theta_{(i,j,s)} = 1$ and leaves $F^{\min}_{(i,j,s)} < \varepsilon$ unchanged. The threshold-preserving Zhang–Shu parameter replaces the numerator by $Q^n_{(i,j,s,1)} - \varepsilon$:
  $$\theta_{(i,j,s)} = \min\left\{ 1, \, \frac{Q^n_{(i,j,s,1)} - \varepsilon}{Q^n_{(i,j,s,1)} - F^{\min}_{(i,j,s)}} \right\} \quad (\text{or } 1 \text{ if } F^{\min}_{(i,j,s)} \ge \varepsilon).$$

- **Lean counterexample**: [`zhangShu_paper_theta_pos_eps_counterexample`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean) exhibits on `twoSpeciesWitnessMesh` (`s = 0`, `Mdeg = 3`, `dt = 1 / 24`, `j = 1`) with $\varepsilon = 1$ the affine cubic cell polynomial $F(\xi,\eta) = 2 + 2\xi$ (cell average $Q_{(0,0)} = 2 \ge 1$). Across `pts = posPointsA`, $0 \le F^{\min} < 1 = \varepsilon$, so the unshifted formula yields $\theta_{\mathrm{paper}} = 1$ and $F^{\theta_{\mathrm{paper}}}(\text{pts}(\text{false}, 0, 0)) < 1$, whereas `zhangShuParam pts 1 Q` lies strictly in `(0, 1)` and satisfies `1 \le F` at every point in `pts`.

- **Amended statements**: [`zhangShuParam`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean), [`le_dgCellEval_zhangShuParam`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean), [`le_zhangShuParam_of_forall_le`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean), and [`zhangShuParam_zero_eq_min`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean) (confirming agreement with the printed Section 3.4.3 formula when $\varepsilon = 0$).

---

### 3. Polynomial Degree Condition $1 \le M_{\mathrm{deg}}$ for Exact Kinetic-Energy Quadrature (§3.4.4)

- **Compiled location**: `main.tex` (`arXiv:2609.32206v1`), Section 3.4.4, lines 1451–1461.

- **Note**: Line 1461 states without restriction on the DG order $M_{\mathrm{o}} = M_{\mathrm{deg}} + 1$ that all integrals in Eqs. (60)–(61) can be computed exactly by the $(M_{\mathrm{o}})^2 = (M_{\mathrm{deg}} + 1)^2$-point tensor-product Gauss–Legendre rule on $\chi_{M_{\mathrm{pos}}}$. While exact for the density ($\rho$) and momentum ($\rho u$) moments for all $M_{\mathrm{deg}} \ge 0$, the kinetic-energy integrand $\frac{1}{2}(v_j^{(s)} + \eta \Delta v^{(s)} / 2)^2 F(\xi,\eta)\phi^{\mathrm{1D}}_\ell(\xi)$ has degree $M_{\mathrm{deg}} + 2$ in $\eta$, so $(M_{\mathrm{deg}} + 1)$-point Gauss–Legendre exactness ($M_{\mathrm{deg}} + 2 \le 2 M_{\mathrm{deg}} + 1$) requires $1 \le M_{\mathrm{deg}}$ ($M_{\mathrm{o}} \ge 2$). In the piecewise-constant case $M_{\mathrm{deg}} = 0$ ($M_{\mathrm{o}} = 1$), the 1-point quadrature rule omits the intra-cell variance contribution $\frac{(\Delta v^{(s)})^3}{24} \sum_j Q_{(i,j,s,1)}$. (Nonnegativity of the exact kinetic energy after limiting nevertheless holds for all $M_{\mathrm{deg}} \ge 0$.)

- **Lean counterexamples**: [`dgMomentEnergy_deg0_sub_quad`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean#L997-L1029) computes the exact discrepancy `(\Delta v^{(s)})^3 / 24 * \sum_j Q_j`, and [`dgMomentEnergy_deg0_ne_quad`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean#L1033-L1047) proves strict inequality between `dgMomentEnergy M s Q 0` and the 1-point quadrature whenever `Mdeg = 0` and `\sum_j Q_j \ne 0`.

- **Amended statements**: [`dgMomentRho_eq_quad`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean) and [`dgMomentRhoU_eq_quad`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean) (valid for all `Mdeg : ℕ`), [`dgMomentEnergy_eq_quad`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean) (assuming `1 ≤ Mdeg`), [`dgMomentEnergy_deg0_eq`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean), and [`dgMomentEnergy_nonneg_of_posPointsEnergy`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean) / [`dgMomentEnergy_zhangShu_nonneg`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean) (proved unconditionally for all `Mdeg : ℕ`).

## Source & Attribution

- **Title**: *Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species Vlasov-Ampère models of plasma*
- **Author(s)**: Dauda Gambo, James A. Rossmanith
- **Copyright**: Copyright © 2026 Dauda Gambo, James A. Rossmanith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32206 (`arXiv:2609.32206v1`, submitted 2026-09-26, LaTeX source in `main.tex`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source boundaries**: Formalizes the compiled text of `main.tex` (lines 1–1096 and 1372–3010), excluding the commented-out `\begin{comment}` draft block at lines 1097–1370.
- **Theoretical and discrete coverage**: Formalizes the continuous dimensional and non-dimensionalized Vlasov–Ampère models (Section 2), operator-splitting subproblems $\mathcal{A}$ and $\mathcal{B}$, exact harmonic-oscillator `(E, J, E^\star)` solver, Lemmas 1–2, Strang Algorithm 1, Blanes–Moan Table 1, 13-stage Algorithm 2 (Sections 3.1 & 3.5), species-dependent DG spaces, orthonormal Legendre bases, cubic moment decompositions (Section 3.2), Gauss–Legendre transverse-sliced SLDG updates and discrete mass conservation (Section 3.3), positivity-in-the-mean Lemmas 3–4, Zhang–Shu positivity limiting, and kinetic-energy positivity (Section 3.4), together with the CFL formula, discrete relative $L^2$ error, forced Problem $\mathcal{A}$ Duhamel update, exact manufactured-solution PDE/Gauss/Ampère checks, and initial-data/moment/Gauss consistency across all Section 4 benchmarks.
- **Numerical simulation outputs outside mathematical scope**: DoGPack mesh-refinement convergence runs (Tables 2–3) and time-integrated phase-space / drift plots (Figures 1–8) are empirical simulation results generated externally in Section 4; those numerical runs are not executed inside Lean, while all mathematical formulas, manufactured PDE source identities, and benchmark initial-data conservation/consistency properties are proved.
- **Source discrepancies repaired**: Three compiled mathematical discrepancies in `main.tex` (the sign reversal in Lemmas 3–4 and Section 3.4.3 point lists, the omitted $-\varepsilon$ numerator offset in the Section 3.4.3 damping-parameter formula for $\varepsilon > 0$, and the missing $1 \le M_{\mathrm{deg}}$ degree condition for exact kinetic-energy quadrature in Section 3.4.4) are formalized with concrete Lean counterexamples and amended theorems; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Topic | Compiled Reference | Lean Module |
|:--- |:--- |:--- |
| Public Umbrella Export | Full paper (`arXiv:2609.32206v1`) | [`Papers/arxiv_2609_32206.lean`](Papers/arxiv_2609_32206/) |
| §2 Vlasov–Ampère & Non-Dimensionalization | `main.tex` lines 256–331 | [`VlasovAmpere/Dimensional.lean`](Papers/arxiv_2609_32206/VlasovAmpere/Dimensional.lean) |
| §2.1 Moments, Maxwell Stress & Multi-D Conservation | `main.tex` lines 333–408 | [`VlasovAmpere/Conservation.lean`](Papers/arxiv_2609_32206/VlasovAmpere/Conservation.lean) |
| §2.2–2.3 1D1V Single- & Two-Species Models | `main.tex` lines 407–466 | [`VlasovAmpere/OneDim.lean`](Papers/arxiv_2609_32206/VlasovAmpere/OneDim.lean) |
| §3.1 Problem $\mathcal{A}$ & Lemma 1 | `main.tex` lines 480–530 | [`Splitting/ProblemA.lean`](Papers/arxiv_2609_32206/Splitting/ProblemA.lean) |
| §3.1 Problem $\mathcal{B}$, HO Solver & Lemma 2 | `main.tex` lines 531–616 | [`Splitting/ProblemB.lean`](Papers/arxiv_2609_32206/Splitting/ProblemB.lean) |
| §3.5 Strang (Alg. 1), Table 1 & 4th-Order RKN (Alg. 2) | `main.tex` lines 1470–1572 | [`Splitting/Algorithms.lean`](Papers/arxiv_2609_32206/Splitting/Algorithms.lean) |
| §3.2 DG Spaces, Legendre Bases & Cubic Moments | `main.tex` lines 621–756 | [`DGSpaces.lean`](Papers/arxiv_2609_32206/DGSpaces.lean) |
| §3.3 SLDG Updates & Exact Mass Conservation | `main.tex` lines 762–984 | [`SLDG.lean`](Papers/arxiv_2609_32206/SLDG.lean) |
| §3.4.1–3.4.2 Minimal Positivity Quadrature & Lemmas 3–4 | `main.tex` lines 989–1096, 1372–1390 | [`Limiter/MeanPositivity.lean`](Papers/arxiv_2609_32206/Limiter/MeanPositivity.lean) |
| §3.4.3–3.4.4 Zhang–Shu Limiter & Positive Kinetic Energy | `main.tex` lines 1392–1461 | [`Limiter/ZhangShu.lean`](Papers/arxiv_2609_32206/Limiter/ZhangShu.lean) |
| §4 Intro & §4.1 Single-Species MMS, Two-Stream, Landau | `main.tex` lines 1578–1861 | [`Benchmarks/SingleSpecies.lean`](Papers/arxiv_2609_32206/Benchmarks/SingleSpecies.lean) |
| §4.2 Two-Species MMS, IAW, IASW & KEEN Benchmarks | `main.tex` lines 1876–2327 | [`Benchmarks/TwoSpecies.lean`](Papers/arxiv_2609_32206/Benchmarks/TwoSpecies.lean) |

## Shared Mathematical Infrastructure

Rather than duplicating standard numerical-analysis structures locally, the formalization builds directly on shared upstream definitions from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Broken DG spaces & Legendre bases**: `FiniteElement.brokenPolySubmodule`, `Polynomial.probLegendreFun`, and tensor-product Legendre orthogonality (`DGSpaces.lean`).
- **Gauss–Legendre quadrature**: `Quadrature.gaussLegendreUnitRule` and `Quadrature.gaussLegendreUnitNodes` mapped affinely to `[-1, 1]` (`SLDG.lean`, `Limiter/MeanPositivity.lean`, `Limiter/ZhangShu.lean`).
- **Zhang–Shu positivity scaling**: `NumericalAnalysis.DiscontinuousGalerkin.pointwisePositivityParam` and `entropyScalingPath` (`Limiter/ZhangShu.lean`).
- **Calculus & Euclidean spaces**: `EuclideanSpace ℝ (Fin d)` for spatial/velocity coordinates and `TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc` for smooth harmonic-oscillator time averages (`VlasovAmpere/*`, `Splitting/ProblemB.lean`).

## Building

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2609_32206
```
