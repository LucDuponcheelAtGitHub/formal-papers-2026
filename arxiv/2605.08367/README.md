# Canonical Parameters on Marginally Trapped Surfaces in the Minkowski 4-Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miroslav Maksimović and Velichka Milousheva, *"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"* (`arXiv:2605.08367v1`), proved under standard Lean axioms with no external megatheorems or open-conjecture hypotheses.

## Scope

Every definition, lemma, theorem, remark, and worked example in the compiled source `canpmts.tex` (Sections 2–6) is formalized in `namespace Papers.arxiv_2605_08367` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `TauCeti.Analysis.ODE.{Frobenius,Straightening}`, and `PaperLib.Geometry.PseudoRiemannian.MovingFrame`.

Three compiled-source discrepancies discovered during formalization (in Section 3 Lemma 3.4, Section 5 lines 643–645 / Remark 5.4, and Section 6 lines 794–865) are documented with formal counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source section | Key formalized content |
| :--- | :--- | :--- |
| `Papers.arxiv_2605_08367.Preliminaries` | Section 2 (lines 121–152, 210) | Minkowski 4-space $\mathbb{R}^4_1$, spacelike surfaces, tangent/normal splitting, Gauss–Weingarten formulas, mean curvature vector, marginally trapped surfaces |
| `Papers.arxiv_2605_08367.PrincipalFrame` | Section 2 (lines 153–179), Section 3 (lines 276–281) | Conjugate null normal $n_2$, principal frame $\{x, y, n_1, n_2\}$, Frenet-type equations, invariants $\nu, \lambda, \mu, \gamma_1, \gamma_2, \beta_1, \beta_2$, curvature identities $K = 2\lambda\mu$, $\varkappa = -2\mu\nu$, `IsGeneralTypeOn` |
| `Papers.arxiv_2605_08367.BasicSystem` | Section 2 (lines 180–210), Section 3 (lines 276–281) | Metric derivative identities for $\gamma_1, \gamma_2$, six Gauss–Codazzi–Ricci compatibility PDEs (`SatisfiesBasicSystemOn`), equivalence $4\nu^2 + 4\lambda^2 - 1 \neq 0 \iff K^2 + \varkappa^2 \neq \mu^2$ |
| `Papers.arxiv_2605_08367.PrincipalExistence` | Section 2 & Section 3 (Theorem 3.3) | Diffeomorphism invariance of $H, n_2, K, \varkappa^2, \mu^2$, and `IsGeneralTypeOn`; local existence of principal parameters (`exists_local_principalParam_of_isGeneralTypeOn`) |
| `Papers.arxiv_2605_08367.CanonicalParameters` | Section 3 (lines 216–402) | Functions $\phi_1, \dots, \phi_4$, Lemma 3.1 (`lemma_constantFunctions_E`, `lemma_constantFunctions_G`), scaling functions `canonPhi`/`canonPsi`, Definition 3.2 (`IsCanonicalPrincipalParamOn`), separated reparametrization laws, principal-chart Theorem 3.3 |
| `Papers.arxiv_2605_08367.CanonicalUniqueness` | Section 3 (lines 318–436) | Chart-free Theorem 3.3 (`exists_canonicalPrincipalParam_of_isGeneralTypeOn`), principal-direction dichotomy (`principal_reparam_dichotomy`), Lemma 3.4 (`lemma_canonical_uniqueness`, `lemma_canonical_uniqueness_eq_const`), and $c_1 \neq c_2$ swap counterexample (`exists_canonical_swap_counterexample`) |
| `Papers.arxiv_2605_08367.BonnetTheorem` | Section 2 (line 210), Section 4 (line 595) | Bonnet-type existence (`bonnet_exists_marginallyTrapped_of_basicSystem`) and congruence uniqueness (`bonnet_unique_of_principalParam`) in principal parameters via local Frobenius integrability |
| `Papers.arxiv_2605_08367.FundamentalTheorem` | Section 4 (lines 442–602) | Boundary functions `canonG1`/`canonG2`, Goursat/Cauchy uniqueness (`goursat_unique_of_satisfiesCanonCauchyOn`), compatibility system `SatisfiesCanonCompatOn`, and Theorem 4.1 (`fundamentalTheorem_canonicalParameters`) |
| `Papers.arxiv_2605_08367.ParallelMeanCurvature` | Section 5 (lines 606–695) | Parallel mean curvature $DH = 0 \iff \beta_1 = \beta_2 = 0$, $\nu = \varkappa = 0$ (Remark 5.5), proportionality $\lambda = c\,\mu$, canonical characterization $E = G = 1/\lvert\mu\rvert$ (Remarks 5.1 & 5.3), and flat product counterexample (`not_flat_false_for_parallelMeanCurvature`) to Remark 5.4 |
| `Papers.arxiv_2605_08367.MeridianExamples` | Section 6 (lines 697–828) | Parabolic meridian surfaces, concrete example ($a = -1, b = 0, c = 1$), principal reparametrization `exPrincipalSurface`, corrected signs for $H$ and $N_2$ (`paper_meanCurvature_sign_ne`), and invariants $\nu = 0$, $\lambda$, $\mu$ |
| `Papers.arxiv_2605_08367.MeridianCanonical` | Section 6 (lines 829–867) | Exact $\phi_1, \dots, \phi_4$, `canonPhi`, `canonPsi`, repaired canonical principal parameter theorem (`isCanonicalPrincipalParamOn_exPrincipalSurface`), Section 6 errata refutations (`paper_phi_formulas_false`, `paper_varphi_bar_depends_on_vbar`), and intended-domain joint satisfiability of Theorem 4.1 (`fundamentalTheorem_intended_domain_witness`) |

## Source & Attribution

- **Title**: *Canonical parameters on marginally trapped surfaces in the Minkowski 4-space*
- **Author(s)**: Miroslav Maksimović, Velichka Milousheva
- **Copyright**: Copyright © 2026 Miroslav Maksimović, Velichka Milousheva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08367 (`arXiv:2605.08367v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source `canpmts.tex` of Miroslav Maksimović and Velichka Milousheva, *"Canonical parameters on marginally trapped surfaces in the Minkowski 4-space"* (`arXiv:2605.08367v1`), together with the corresponding counterexamples and repaired statements formalized under standard Lean axioms.

### 1. Section 3, Lemma 3.4 (lines 406–436): Swapped-Parameter Scaling When $c_1 \neq c_2$

- **Compiled claim**: Lemma 3.4 (lines 406–415) states that any two pairs $(u, v)$ and $(\bar u, \bar v)$ of canonical principal parameters in a neighborhood of a point satisfy either $\bar u = \pm u + u_0,\ \bar v = \pm v + v_0$ or $\bar u = \pm v + v_0,\ \bar v = \pm u + u_0$. In the proof (lines 427–429), the transformation law writes $(\bar u_u)^2$ in the denominator instead of $|\bar u_u|$, and asserts that the swapped case $\bar u = \bar u(v),\ \bar v = \bar v(u)$ follows analogously.
- **Discrepancy**: Because Definition 3.2 fixes a pair of integration constants $(c_1, c_2)$ in $\varphi$ and $\psi$, swapping the two principal coordinates interchanges the roles of $\varphi$ and $\psi$ and introduces the scaling factors $e^{c_1 - c_2}$ and $e^{c_2 - c_1}$. For any $c_1 \neq c_2$, the swapped branch yields $|\bar u_v| = e^{c_1 - c_2} \neq 1$ and $|\bar v_u| = e^{c_2 - c_1} \neq 1$.
- **Counterexample**: `Papers.arxiv_2605_08367.exists_canonical_swap_counterexample` (`Papers/arxiv_2605_08367/CanonicalUniqueness.lean`) constructs, for every $c_1 \neq c_2$, a smooth marginally trapped surface of general type in $\mathbb{R}^4_1$ parametrized by canonical principal parameters on all of $\mathbb{R}^2$ with constants $(c_1, c_2)$ at $(0, 0)$, together with a global swapped linear diffeomorphism $\Phi^{-1}(u, v) = (e^{c_1 - c_2} v, e^{c_2 - c_1} u)$ whose pullback is also canonical with the same ordered constants $(c_1, c_2)$ at $(0, 0)$, refuting both literal unit-slope affine branches of Lemma 3.4.
- **Repaired statements**: `Papers.arxiv_2605_08367.lemma_canonical_uniqueness` proves the exact two-branch affine relation with slopes $\pm 1$ on the unswapped branch and $\pm e^{c_1 - c_2}, \pm e^{c_2 - c_1}$ on the swapped branch; `Papers.arxiv_2605_08367.lemma_canonical_uniqueness_eq_const` recovers unit slopes $\pm 1$ in both branches when $c_1 = c_2$ (and `lemma_canonical_uniqueness_symm` handles matching swapped constants).

### 2. Section 5, lines 643–645 and Remark 5.4 (lines 688–690): Flat Marginally Trapped Surfaces with Parallel Mean Curvature

- **Compiled claim**: Lines 643–645 state that if $c = 0$ in $\lambda = c\,\mu$ (so $\lambda = 0$ and $K = \varkappa = 0$), the surface consists only of inflection points and is therefore either developable or lies in a 3-dimensional space. Remark 5.4 (lines 688–690) concludes that $\lambda \neq 0$, asserting that marginally trapped surfaces with parallel mean curvature vector field cannot be flat.
- **Discrepancy**: The flat Chen–Van der Veken product surface
  $$z(u, v) = (\cos(u - v),\ \sin(u - v),\ \sinh(u + v),\ \cosh(u + v)) \in \mathbb{R}^4_1$$
  satisfies all standing assumptions of the paper: it is a smooth spacelike marginally trapped surface on all of $\mathbb{R}^2$ in canonical principal parameters ($E = G = 2$, $F = 0$, $c_1 = c_2 = \ln\sqrt{1/2}$), has general type ($K^2 + \varkappa^2 = 0 \neq 1/4 = \mu^2$, equivalently $4\nu^2 + 4\lambda^2 - 1 = -1 \neq 0$), and has parallel mean curvature vector field ($DH = 0$). Nevertheless, it is flat ($\lambda = K = \varkappa = 0$) and does not lie in any 3-dimensional affine hyperplane of $\mathbb{R}^4_1$.
- **Counterexample**: `Papers.arxiv_2605_08367.not_flat_false_for_parallelMeanCurvature` (`Papers/arxiv_2605_08367/ParallelMeanCurvature.lean`) proves all of these properties for `flatPMCSurface`.
- **Repaired statements**: The remaining results of Section 5—proportionality $\lambda = c\,\mu$ (`exists_const_geomLambda_eq_mul_geomMu`), the canonical scaling formulas $\varphi = \sqrt{E}\sqrt{|\mu|}$ and $\psi = \sqrt{G}\sqrt{|\mu|}$ (`canonPhi_eq_sqrt_mul_sqrt_abs_geomMu`, `canonPsi_eq_sqrt_mul_sqrt_abs_geomMu`), the canonical parameter characterization $E = G = 1/|\mu|$ (`isCanonicalPrincipalParamOn_iff_firstFund_eq_inv_abs_geomMu`), and the flat normal connection $\varkappa = 0$ (Remark 5.5)—hold without assuming $c \neq 0$ (including the flat case $\lambda = 0$).

### 3. Section 6, lines 794–865: Sign Swap in $H, N_2$ and Evaluation of $\phi_1, \dots, \phi_4, \varphi, \psi$ on the Parabolic Meridian Surface

- **Compiled claims**:
  1. On lines 794, 809, and 811, with the explicit vectors $n_1, n_2$ defined on lines 799–802, the paper writes $H = N_1 = -\frac{1}{2u}(n_1 + n_2)$ and $N_2 = u(n_1 - n_2)$.
  2. On lines 830–832, substituting $\nu = 0$, $\lambda = e^{\bar u - \bar v}/(e^{\bar u - \bar v} - 1)$, and $\mu = 1/(2(e^{\bar u - \bar v} - 1)^3)$ into (3.5), the paper writes $\phi_1 = \phi_3 = 0$, $\phi_2 = -1/(2(e^{\bar u - \bar v} + 1))$, and $\phi_4 = (e^{\bar u - \bar v} + 3)/(2(e^{2(\bar u - \bar v)} - 1))$, leading to displayed formulas (6.1) (lines 842, 844) for $\varphi(\bar u)$ and $\psi(\bar v)$ and closed-form integrals for $(\tilde u, \tilde v)$ (lines 860–864).
- **Discrepancies**:
  1. For the vectors $n_1, n_2$ on lines 799–802, direct computation gives $H = N_1 = -\frac{1}{2u}(n_1 - n_2)$ and $N_2 = u(n_1 + n_2)$ (opposite signs on $n_2$). With the corrected signs, all subsequent formulas for the second fundamental form and invariants $\nu, \lambda, \mu$ (lines 818–828) hold identically.
  2. Exact evaluation of (3.5) on $(\nu, \lambda, \mu)$ yields nonzero $\phi_1, \phi_3$ and an extra factor $w = e^{\bar u - \bar v}$ in $\phi_2, \phi_4$:
     $$\phi_1 = -\frac{w(w+3)}{2(w^2-1)},\quad \phi_2 = -\frac{w}{2(w+1)},\quad \phi_3 = \frac{w}{2(w+1)},\quad \phi_4 = \frac{w(w+3)}{2(w^2-1)}.$$
     Consequently, the paper's displayed formula (6.1) for $\varphi(\bar u)$ actually depends on $\bar v$, whereas with the exact $\phi_1, \dots, \phi_4$ the canonical integrands simplify to $\alpha = -w/(w - 1)$ and $\beta = w/(w - 1)$, making $\varphi$ and $\psi$ constant on any open convex rectangle in $\bar u > \bar v$. Thus the principal parameters $(\bar u, \bar v)$ are already canonical principal parameters for $c_1 = c_2 = -\ln(\sqrt{2}(e^{\bar u_0 - \bar v_0} - 1))$.
- **Counterexamples**:
  - `Papers.arxiv_2605_08367.paper_meanCurvature_sign_ne` (`Papers/arxiv_2605_08367/MeridianExamples.lean`) refutes $H = -\frac{1}{2u}(n_1 + n_2)$ at every point of `exDomain`.
  - `Papers.arxiv_2605_08367.paper_phi_formulas_false` (`Papers/arxiv_2605_08367/MeridianCanonical.lean`) refutes all four displayed formulas for $\phi_1, \dots, \phi_4$ at $(1, 0) \in \mathrm{exDomain}$.
  - `Papers.arxiv_2605_08367.paper_varphi_bar_depends_on_vbar` (`Papers/arxiv_2605_08367/MeridianCanonical.lean`) refutes the claimed $\bar v$-independence of (6.1) by showing `paperVarphiBar 0 (2, 0) ≠ paperVarphiBar 0 (2, 1)`.
- **Repaired statements**: `meanCurvatureVec_exPrincipalSurface` and `conjugateNullNormal_exPrincipalSurface` (`MeridianExamples.lean`) establish the exact formulas for $H$ and $N_2$; `phi1_exPrincipalSurface`–`phi4_exPrincipalSurface`, `canonPhi_exPrincipalSurface`, `canonPsi_exPrincipalSurface`, and `isCanonicalPrincipalParamOn_exPrincipalSurface` (`MeridianCanonical.lean`) establish the exact $\phi_1, \dots, \phi_4$, $\varphi, \psi$, and canonical principal parametrization on `exPrincipalSurface`.
