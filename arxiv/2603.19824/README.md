# A Dynamical System Framework Yielding Quantitative Inverse Spectral Results for Sturm–Liouville Operators (`arXiv:2603.19824v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuchao He, Yonghui Xia, and Meirong Zhang, *"A dynamical system framework yielding quantitative inverse spectral results for Sturm–Liouville operators"*, `arXiv:2603.19824v2` (`260716_ISOP_v.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Mathematical coverage**: All mathematical definitions, lemmas, remarks, propositions, and theorems across Sections 1–4 of `260716_ISOP_v.tex` (`arXiv:2603.19824v2`) are formalized in `namespace Papers.arxiv_2603_19824` on canonical `MeasureTheory.Lp`, Sturm–Liouville, planar Hamiltonian, complete elliptic integral, and Jacobi elliptic function carriers. Five formula/domain discrepancies in compiled displays of Sections 3–4 are repaired and accompanied by compiling counterexamples in `## Formalization Notes` and `Papers/arxiv_2603_19824/ErrataAndWitnesses.lean`.
- **Non-theorem prose/plots**: The numerical plot in Subsection 3.3 and the qualitative conclusions and practical applications in Section 5 contain no additional mathematical theorems beyond Sections 1–4.

## Module Map

| Module | Sections | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_19824/CriticalSystem.lean` | Sections 1–2 | Problem `(IOSP)` (`IsIOSPSolution`), global existence in `L^p([0, 1])` for `1 < p ≤ ∞` (`exists_isIOSPSolution`, Theorem 2.1), closed-form `L^∞` solution (`isIOSPSolution_top_constPotential_iff`), and Euler–Lagrange reduction to the nonlinear Schrödinger critical boundary-value problem for `1 < p < ∞` (`exists_critical_slSol_of_isIOSPSolution`, `exists_critical_halfWave_of_isIOSPSolution_const`, Theorem 2.2). |
| `Papers/arxiv_2603_19824/Classification.lean` | Subsection 3.1 | Hamiltonian first integral (`firstIntegral_of_isDirichletHalfWaveOn`, Eq. (3.1)), global periodic extension and anti-periodicity / minimal period `2 / m` (`antiperiodic_and_isLeastPosPeriod_of_isAngularODESol`, Lemma 3.1), determination of the critical sign `ε ∈ {-1, +1}` across all target eigenvalues (`epsilon_eq_of_isDirichletHalfWaveOn_gt`, `epsilon_eq_neg_one_of_isDirichletHalfWaveOn_le`, `eq_criticalSign_of_isDirichletHalfWaveOn`, Theorems 3.2 & 3.3), and optimal-potential reconstruction (`optimalPotential_ae_eq_of_gt`, `optimalPotential_ae_eq_of_lt`, Theorem 3.6). |
| `Papers/arxiv_2603_19824/TimeMapsAndMoments.lean` | Subsection 3.2 | Amplitude integrals `funcV1`, `funcV2`, `funcV3`, moment integrals `funcU1`, `funcU2`, `funcU3`, strict monotonicity, exact ranges, continuous inverses `funcV1Inv`, `funcV2Inv`, `funcV3Inv`, and turning-amplitude formulas (`turningAmplitude_eq_funcV1Inv`, `turningAmplitude_eq_funcV2Inv`, `turningAmplitude_eq_funcV3Inv`, `turningAmplitude_eq_at_priorValue`). |
| `Papers/arxiv_2603_19824/ErrorFormula.lean` | Subsection 3.2 | Exact five-regime `L^p` error function (`errorFormula`), Theorem 3.9 (`norm_sub_eq_errorFormula_of_isIOSPSolution`), global continuity (`continuous_errorFormula`), and two-sided threshold limits at `q₀ + m² π²` and `q₀` (Remark 3.8). |
| `Papers/arxiv_2603_19824/EllipticReconstruction.lean` | Subsection 3.3 | Complete elliptic integral closed forms (`funcV1_two_eq`, `funcV2_two_eq`, `funcV3_two_eq`, `funcU1_two_eq`, `funcU2_two_eq`, `funcU3_two_eq`), Jacobi elliptic (`sn`, `cn`, `sn/dn`) mode-1 half-waves, and five-regime explicit `L^2([0, 1])` optimal potential (`explicitOptimalPotentialL2`, `isIOSPSolution_two_one_iff`, Theorem 3.10). |
| `Papers/arxiv_2603_19824/UniquenessAndDilation.lean` | Subsection 3.4 & Section 4 | Quarter-period maximum identity (`halfWave_quarterPeriod_and_max_eq`), uniqueness up to sign of critical half-waves (`eqOn_or_eqOn_neg_of_isDirichletHalfWaveOn`), global uniqueness of `(IOSP)` for `1 < p ≤ ∞` (`existsUnique_isIOSPSolution_const`, Theorem 3.12), reduced error `errorFunc`, dilation homeomorphism `dilationHomeomorph`, and the dilation relation (`errorFunc_comp_dilationHomeomorph`, `norm_sub_eq_dilation_of_isIOSPSolution`, Theorem 4.1). |
| `Papers/arxiv_2603_19824/ErrataAndWitnesses.lean` | Cross-cutting | Strict positivity characterization (`errorFormula_pos_iff`), joint intended-domain witnesses (`witness_lp_mode_two_all_regimes`, `witness_l2_elliptic_all_regimes`, `witness_linfty_mode_two`), and compiling counterexamples for Items 1–5 of `## Formalization Notes`. |

## Formalization Notes

Source inspected: `260716_ISOP_v.tex` (`arXiv:2603.19824v2`, Yuchao He, Yonghui Xia, and Meirong Zhang, *"A dynamical system framework yielding quantitative inverse spectral results for Sturm–Liouville operators"*).

During formalization in Lean 4, five formula/domain discrepancies were identified in compiled displays of Sections 3–4. Each item below states the compiled location, the mathematical discrepancy under the paper's standing assumptions, the amended formulation proved in `Papers/arxiv_2603_19824/`, and the corresponding compiling counterexample theorem in `Papers/arxiv_2603_19824/ErrataAndWitnesses.lean`.

---

### Item 1: Admissible Domain of $\mathbb{V}_2(\alpha)$ and $\mathbb{U}_2(\alpha)$ (Subsection 3.2)

- **Compiled location**: Subsection 3.2, Case 2 ($\lambda_* - q_0 > m^2 \pi^2$), unnumbered displays for $\mathbb{V}_2$ and $\mathbb{U}_2$ (between Eq. (3.10) and Eq. (3.12)) of `260716_ISOP_v.tex`.
- **Printed statement**: The display for $\mathbb{V}_2(\alpha)$ restricts $\alpha \in (0, 1)$, while the display for $\mathbb{U}_2(\alpha)$ states $\alpha \in (0, +\infty)$, where both integrals share the denominator $\sqrt{(1 - t^2) - \frac{\alpha^{2p^* - 2}}{p^*(\lambda_* - q_0)}(1 - t^{2p^*})}$ on $t \in [0, 1]$.
- **Note**: Because $\lim_{t \to 1^-} \frac{1 - t^{2p^*}}{1 - t^2} = p^*$, the radicand $(1 - t^2) - \frac{\alpha^{2p^* - 2}}{p^*(\lambda_* - q_0)}(1 - t^{2p^*})$ is positive on $[0, 1)$ if and only if $\frac{\alpha^{2p^* - 2}}{\lambda_* - q_0} < 1$, i.e., $\alpha \in \bigl(0, (\lambda_* - q_0)^{(p - 1)/2}\bigr)$ (matching the phase-portrait zero-intercept bound $a_m < (\lambda_* - q_0)^{(p - 1)/2}$ derived earlier in the proof of Theorem 3.2 in Subsection 3.1). When $\lambda_* - q_0$ is large (e.g., $p = 2, m = 1, q_0 = 0, \lambda_* = 100$), the true turning amplitude $a_1 = \mathbb{V}_2^{-1}(\sqrt{\lambda_* - q_0}/2)$ exceeds $1$ and lies outside $(0, 1)$; conversely, when $0 < \lambda_* - q_0 < 1$ (for $\mathbb{V}_2$) or $\alpha > (\lambda_* - q_0)^{(p - 1)/2}$ (for $\mathbb{U}_2$), the radicand becomes strictly negative on $[0, 1)$.
- **Repair & counterexample**: `strictMonoOn_funcV2`, `image_funcV2`, and `funcV2Inv` in `TimeMapsAndMoments.lean` use the exact domain `Set.Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2))`. Disproved on genuine parameters in `Papers.arxiv_2603_19824.erratum1_funcV2_funcU2_domain_counterexample`.

---

### Item 2: Threshold Error Expression at $\lambda_* = q_0$ (Subsection 3.2 & Section 4)

- **Compiled location**: Remark 3.8, Theorem 3.9 Eq. (3.15), and the $x = 0$ branch of $\mathcal{Z}_m(x)$ in Section 4 Eq. (4.2) of `260716_ISOP_v.tex` (see also Remark 3.8, which writes $\big|_{\lambda_* = m^2 \pi^2}$ as shorthand for $\big|_{\lambda_* = q_0 + m^2 \pi^2}$).
- **Printed statement**: At $\lambda_* = q_0$ (equivalently $x = 0$), the paper writes
  $$\|\hat q - q_0\|_{\mathcal{L}^p} = \left(\frac{4m^2}{p^*}\right)^p \left(\int_0^1 \frac{dt}{\sqrt{1 - t^{2p^*}}}\right)^{2p - 1} \int_0^1 \frac{t^{2p^*}}{\sqrt{1 - t^{2p^*}}}\, dt.$$
- **Note**: At $\lambda_* = q_0$ ($\varepsilon = -1$), the turning amplitude from Eq. (3.20) in the proof of Theorem 3.12 is $a_m = \bigl(2m\sqrt{p^*}\, I_0\bigr)^{p - 1}$ where $I_0 = \int_0^1 (1 - t^{2p^*})^{-1/2}\, dt$ and $I_1 = \int_0^1 t^{2p^*}(1 - t^{2p^*})^{-1/2}\, dt$. Substituting $a_m$ into $\|\hat q - q_0\|_{\mathcal{L}^p}^p = 2m \sqrt{p^*}\, a_m^{2p^* - 1} I_1$ yields $\|\hat q - q_0\|_{\mathcal{L}^p}^p = (4 m^2 p^*)^p I_0^{2p - 1} I_1$; taking the $1/p$-th root gives
  $$\|\hat q - q_0\|_{\mathcal{L}^p} = 4 m^2 p^* \, I_0^{(2p - 1)/p} I_1^{1/p}.$$
  The printed formula inverts $p^*$ in the prefactor and omits the outer $(\cdot)^{1/p}$ root (which also causes the printed $\mathcal{Z}_m(0)$ to scale as $m^{2p}$ rather than $m^2$, incompatible with Theorem 4.1's dilation relation $\mathcal{Z}_1(0) = \mathcal{Z}_m(0)/m^2$ for $m \ge 2$).
- **Repair & counterexample**: Formalized with the exact root $4 m^2 p^* I_0^{(2p - 1)/p} I_1^{1/p}$ in `errorFormula` (`ErrorFormula.lean`) and `errorFuncLp` / `errorFunc` (`UniquenessAndDilation.lean`), and verified to match the two-sided continuity limit $\lim_{\lambda_* \to q_0} \|\hat q - q_0\|_{\mathcal{L}^p}$ (`continuous_errorFormula`) as well as Theorem 4.1 (`errorFunc_comp_dilationHomeomorph`). Disproved at $p = 2, m = 1, q_0 = \lambda_* = 0$ in `Papers.arxiv_2603_19824.erratum2_threshold_error_counterexample`.

---

### Item 3: Elliptic Integral Expressions for $\mathbb{U}_1, \mathbb{U}_2, \mathbb{U}_3$ at $p = 2$ (Subsection 3.3)

- **Compiled location**: Subsection 3.3 ($m = 1, p = 2$), unnumbered displays for $\mathbb{U}_1, \mathbb{U}_2, \mathbb{U}_3$ of `260716_ISOP_v.tex`, with $A = \frac{\alpha^2}{2(\lambda_* - q_0)}$, $B = \frac{\alpha^2}{2(q_0 - \lambda_*)}$, $\mathbb{E}_1(s) = \int_0^1 \frac{dt}{\sqrt{(1 - t^2)(1 - s t^2)}}$, and $\mathbb{E}_2(s) = \int_0^1 \frac{\sqrt{1 - s t^2}}{\sqrt{1 - t^2}}\, dt$.
- **Printed statement**:
  $$\mathbb{U}_1(\alpha) = \frac{4A}{\sqrt{1 + A}}\left[\mathbb{E}_2\!\left(\frac{-A}{1 + A}\right) - \mathbb{E}_1\!\left(\frac{-A}{1 + A}\right)\right], \qquad \mathbb{U}_2(\alpha) = \frac{4A}{\sqrt{1 - A}}\left[\mathbb{E}_1\!\left(\frac{A}{1 - A}\right) - \mathbb{E}_2\!\left(\frac{A}{1 - A}\right)\right],$$
  $$\mathbb{U}_3(\alpha) = \frac{4B}{\sqrt{B - 1}}\left[\mathbb{E}_2\!\left(\frac{-B}{B - 1}\right) - \mathbb{E}_1\!\left(\frac{-B}{B - 1}\right)\right].$$
- **Note**: At $p = 2$, $p^* = 2$ and $2p^* = 4$, so $\mathbb{U}_1, \mathbb{U}_2, \mathbb{U}_3$ are quartic ($t^4$) moments rather than quadratic ($t^2$) moments. Evaluating the $t^4$ elliptic integrals yields
  $$\mathbb{U}_1(\alpha) = \frac{4}{3}\sqrt{1 + A}\left[(2 + A)\mathbb{E}_1\!\left(\frac{-A}{1 + A}\right) - 2\mathbb{E}_2\!\left(\frac{-A}{1 + A}\right)\right],$$
  $$\mathbb{U}_2(\alpha) = \frac{4}{3}\sqrt{1 - A}\left[(2 - A)\mathbb{E}_1\!\left(\frac{A}{1 - A}\right) - 2\mathbb{E}_2\!\left(\frac{A}{1 - A}\right)\right],$$
  $$\mathbb{U}_3(\alpha) = \frac{4}{3}\sqrt{B - 1}\left[(B - 2)\mathbb{E}_1\!\left(\frac{-B}{B - 1}\right) + 2\mathbb{E}_2\!\left(\frac{-B}{B - 1}\right)\right].$$
  (For instance, as $A \to 0^+$, $\mathbb{U}_1(\alpha)$ and $\mathbb{U}_2(\alpha)$ behave as $\frac{3\pi}{4} A^2$, whereas the printed formulas behave as $\pi A^2$.)
- **Repair & counterexample**: Proved in `funcU1_two_eq`, `funcU2_two_eq`, and `funcU3_two_eq` (`EllipticReconstruction.lean`). Disproved for all three functions on branch-admissible parameters ($(q_0, \lambda_*, \alpha) = (0, 1/16, 1)$, $(0, 18, 3)$ with $\pi^2 < 18$ and $3 < \sqrt{18}$, and $(1, 0, 4)$) in `Papers.arxiv_2603_19824.erratum3_funcU_elliptic_counterexamples`.

---

### Item 4: Jacobi Elliptic Parameters and Theorem 3.10 Closed Forms at $p = 2, m = 1$ (Subsection 3.3)

- **Compiled location**: Subsection 3.3, displays for $k_2, k_3$, Eq. (3.19), the $\lambda_* = q_0$ display for $u_1$, and Theorem 3.10 of `260716_ISOP_v.tex`.
- **Mathematical discrepancies**:
  1. **Frequency typo in Theorem 3.10 ($\lambda_* > q_0 + \pi^2$)**: prints $\mathrm{sn}(\omega_4 x; k_1)$ in place of $\mathrm{sn}(\omega_1 x; k_1)$ defined in Eq. (3.18) and the following display.
  2. **Missing numerator squares in $k_2, k_3$**: the preceding display derives $k = \sqrt{\frac{a_1^2}{2(\lambda_* - q_0) + 2 a_1^2}}$, whereas the $k_2$ and $k_3$ branches omit the square on $\mathbb{V}_1^{-1}(\cdot)$ and $\mathbb{V}_3^{-1}(\cdot)$ in the numerators.
  3. **Sign under the radical in $\mathbb{V}_3^{-1}$ ($\lambda_* < q_0$, Eq. (3.19) and Theorem 3.10)**: prints $\mathbb{V}_3^{-1}\!\bigl(\frac{\sqrt{\lambda_* - q_0}}{2}\bigr)$ (with $\lambda_* - q_0 < 0$) instead of $\mathbb{V}_3^{-1}\!\bigl(\frac{\sqrt{q_0 - \lambda_*}}{2}\bigr)$ (as in the $k_3$ formula).
  4. **Parameter vs. modulus in the complete elliptic integral (Subsection 3.3, Eq. (3.19) and Theorem 3.10)**: Subsection 3.3 defines $\mathbb{E}_1(s) = \int_0^1 \frac{dt}{\sqrt{(1 - t^2)(1 - s t^2)}}$ in terms of the parameter $s = k^2$, while $\mathrm{cn}(z; k)$ is defined with modulus $k$ ($z = \int_0^\psi (1 - k^2 \sin^2\theta)^{-1/2}\, d\theta$), whose quarter-period is $K(k) = \mathbb{E}_1(k^2)$ rather than $\mathbb{E}_1(k)$. Using $\mathbb{E}_1(k)$ gives $u_1(1) = a_1 \mathrm{cn}(\mathbb{E}_1(k); k) < 0$, violating the Dirichlet boundary condition $u_1(1) = 0$.
  5. **Extra $\sqrt{2}$ inside the lemniscatic argument at $\lambda_* = q_0$ (Subsection 3.3 and Theorem 3.10)**: with $k_4 = 2 \int_0^1 \bigl(\frac{1}{2}(1 - t^4)\bigr)^{-1/2}\, dt = 2 K(1/\sqrt{2})$, the mode-1 half-wave of $u'' = -u^3$ on $[0, 1]$ is $u_1(x) = \frac{k_4}{\sqrt{2}} \frac{\mathrm{sn}(k_4 x;\, 1/\sqrt{2})}{\mathrm{dn}(k_4 x;\, 1/\sqrt{2})}$ (since $\frac{d^2}{dz^2}\frac{\mathrm{sn}(z;\, 1/\sqrt{2})}{\mathrm{dn}(z;\, 1/\sqrt{2})} = -\frac{1}{2}\bigl(\frac{\mathrm{sn}}{\mathrm{dn}}\bigr)^3$ and $\mathrm{sn}(2 K(1/\sqrt{2});\, 1/\sqrt{2}) = 0$). Writing $\sqrt{2}\, k_4 x$ produces an interior zero at $x = 1/\sqrt{2} \in (0, 1)$, so the resulting potential is not an `(IOSP)` minimizer.
- **Repair & counterexample**: Formalized with `ellipticFreqOmega1`, `ellipticModulusK2`, `ellipticModulusK3`, `legendreK` ($= \mathbb{E}_1(k^2)$), and argument `ellipticParamK4 * x` in `explicitOptimalProfileL2` and `explicitOptimalPotentialL2`, and proved to be the unique `L^2([0, 1])` solution of Problem `(IOSP)` across all five regimes in `isIOSPSolution_two_one_iff` (`EllipticReconstruction.lean`). Disproved in `Papers.arxiv_2603_19824.erratum4_jacobi_threshold_and_cn_counterexamples`.

---

### Item 5: Quarter-Period Evaluation Point in Eq. (3.20) (Subsection 3.4)

- **Compiled location**: Proof of Theorem 3.12, display Eq. (3.20) of `260716_ISOP_v.tex`.
- **Printed statement**: Eq. (3.20) writes $u_m\!\left(\frac{T}{4}\right) = u_m\!\left(\frac{m}{2}\right) = \pm \max_{x \in [0, T]} |u_m(x)|$.
- **Note**: By Lemma 3.1 (Subsection 3.1), the minimal period of $u_m$ is $T = \frac{2}{m}$, so the quarter-period is $\frac{T}{4} = \frac{1}{2m}$ rather than $\frac{m}{2}$. The two expressions coincide only for $m = 1$; for $m = 2$, $\frac{m}{2} = 1$ where $u_2(1) = 0 \ne \pm a_2$ by the Dirichlet boundary condition, and for $m \ge 3$, $\frac{m}{2} > 1$ lies outside $[0, 1]$.
- **Repair & counterexample**: Proved at the true quarter-period $\frac{T}{4} = \frac{1}{2m}$ in `halfWave_quarterPeriod_and_max_eq` (`UniquenessAndDilation.lean`), and disproved at $m = 2$ in `Papers.arxiv_2603_19824.erratum5_quarterPeriod_point_counterexample`.

## Source & Attribution

- **Title**: *A dynamical system framework yielding quantitative inverse spectral results for Sturm–Liouville operators*
- **Author(s)**: Yuchao He, Yonghui Xia, Meirong Zhang
- **Copyright**: Copyright © 2026 Yuchao He, Yonghui Xia, Meirong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19824 (`arXiv:2603.19824v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
