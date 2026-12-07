# Formalization of `arXiv:2606.13786v2` in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Ariadna Ribes Metidieri, Béatrice Bonga,
Badri Krishnan, and José Luis Jaramillo, *Universality in the Transition from Inspiral to Plunge
for Extreme-Mass-Ratio-Inspirals: High-Accuracy Analytic Solutions and Catastrophe Theory*
(`arXiv:2606.13786v2`).

## Formalization Notes

The notes below record verified statement discrepancies identified while formalizing
`main.tex` (`arXiv:2606.13786v2`: Ariadna Ribes Metidieri,
Béatrice Bonga, Badri Krishnan, José Luis Jaramillo, *Universality in the Transition from Inspiral to
Plunge for Extreme-Mass-Ratio-Inspirals: High-Accuracy Analytic Solutions and Catastrophe Theory*).

All items below are repairable discrepancies (the paper's main physical and mathematical conclusions
remain valid under the adjusted formulations). Each item is accompanied by a verified counterexample theorem
and its sharp amended statement inside `namespace Papers.arxiv_2606_13786`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Equatorial Kerr ISCO Energy Denominator — Eq. (11b) (`main.tex:288`)

- **Printed statement (`arXiv:2606.13786v2`, `main.tex:288`)**:
  $$E_{\mathrm{ISCO}}^{I=0} = \frac{1 - 2v^2 \pm \chi v^3}{\sqrt{1 - 3v^2 \pm \chi v^3}},$$
  omitting a factor of $2$ in the spin-orbit term inside the square root (by comparison, Eq. (11c)
  at `main.tex:289` writes $\sqrt{1 - 3v^2 \pm 2\chi v^3}$).
- **Note**: With the missing factor of $2$, $(E_{\mathrm{ISCO}}^{I=0}, L_{z,\mathrm{ISCO}}^{I=0}, Q = 0)$ fails radial equilibrium $R(r_o) = 0$ at generic nonzero Kerr spin.
- **Formalization**: Replace the denominator with $\sqrt{1 - 3v^2 \pm 2\chi v^3}$.
- **Verified Lean theorems (`KerrGeodesics.lean`)**:
  - Counterexample: `Papers.arxiv_2606_13786.erratum_eq11b_counterexample` exhibits $M = 1$,
    prograde $\chi = 81/169$, $r_o = 729/169$ ($v = 13/27$), proving all Kerr ISCO conditions and
    $0 < E_{\mathrm{printed}} < 1$ hold while `kerrRadialPot M (M * χ) E_printed L_true 0 r₀ ≠ 0`
    and `¬ IsCircularOrbit M (M * χ) E_printed L_true 0 r₀`.
  - Adjusted formulations: `Papers.arxiv_2606_13786.kerrEquatorialCircular_repaired` and
    `Papers.arxiv_2606_13786.kerrEquatorialISCO_repaired`.

### 2. Left Endpoint of Extension Region $R_4$ — Eq. (40) (`main.tex:551`)

- **Printed statement (`arXiv:2606.13786v2`, `main.tex:551`)**:
  $$R_4 = \left(-6^{1/5}\frac{7}{10},\, T_0 - \epsilon\right),$$
  for $\epsilon \ll 1$.
- **Note**: Comparing with the right endpoint of $R_2 = \left(-6^{1/5}\frac{11}{2},\, T_0 - 6^{1/5}\frac{7}{10}\right]$ in Eq. (36b) (`main.tex:515`) and Figs. 3 and 5, the printed left endpoint of $R_4$ omits the pole offset $T_0$, causing the printed interval to overlap $R_2$ around $T = 0$ rather than extending the $R_3$ circle beyond its left boundary at $T_0 - 6^{1/5}\frac{7}{10}$.
- **Formalization**: $R_4 = \left(T_0 - 6^{1/5}\frac{7}{10},\, T_0 - \epsilon\right)$ (`regionR4` in `PainleveTritronquee.lean`).
- **Verified Lean theorem (`SubextremalCuspProof.lean`)**:
  - Counterexample: `Papers.arxiv_2606_13786.erratum_regionR4_printed_overlap` proves
    $-6^{1/5}\frac{7}{10} < T_0 - 6^{1/5}\frac{7}{10}$ and exhibits $0 \in R_2$ lying strictly inside
    $\left(-6^{1/5}\frac{7}{10},\, T_0 - 10^{-3}\right)$.

### 3. Equatorial Fold Caustic Radius Sign for Retrograde Orbits — Eq. (84) (`main.tex:1004`)

- **Printed statement (`arXiv:2606.13786v2`, `main.tex:1004`)**:
  $$r = \sqrt{3}(L - aE)$$
  at the equatorial fold caustic $x_1 = 0$.
- **Note**: Eq. (83) (`main.tex:999`) carries a $\pm$ sign (`\pm 2\sqrt{3}M`), so for retrograde orbits with $L - aE < 0$ the unguarded expression $\sqrt{3}(L - aE)$ is negative and cannot equal the positive orbital radius $r > 0$ from the Möbius coordinate transformation in Eq. (80) (`main.tex:985`).
- **Formalization**: $r = \sqrt{3}|L - aE|$ (equivalently $\operatorname{sgn}(L - aE)\sqrt{3}(L - aE)$).
- **Verified Lean theorems (`CatastropheTheory.lean`)**:
  - Counterexample: `Papers.arxiv_2606_13786.erratum_eq61_counterexample` (declaration name
    retained from working equation numbering; corresponds to compiled Eq. (84) at
    `main.tex:1004`) verifies negative $\sqrt{3}(L - aE) < 0 \neq r_0$ at both the retrograde
    Schwarzschild ISCO ($M = 1, r_0 = 6$) and the retrograde Kerr ISCO ($M = 1, \chi = 81/169$).
  - Adjusted formulation: `Papers.arxiv_2606_13786.eqCaustic_radius_repaired`.

### 4. Equatorial Circular Caustic Radius Relation for Retrograde Orbits — Eq. (86) (`main.tex:1014`)

- **Printed statement (`arXiv:2606.13786v2`, `main.tex:1014`)**:
  $$r = \frac{2M(4 \mp 3)}{3(1 - E^2)},$$
  where the upper/lower signs are assigned to prograde/retrograde orbits.
- **Note**: Substituting $(L - aE)^2 = r^2 / 3$ and $L^2 + a^2(1 - E^2) = 2Mr$ (from Eq. (84) repaired and Eq. (83)) into the circularity condition $V_{\mathrm{eff}}^{I=0} = E^2$ gives $1 - \frac{2M}{r} + \frac{2M}{r} - \frac{2M}{3r} = E^2$, i.e., $r = \frac{2M}{3(1 - E^2)}$ uniformly for both signs. The retrograde lower sign gives $4 + 3 = 7$, off by a factor of $7$.
- **Formalization**: $r = \frac{2M}{3(1 - E^2)}$ for both prograde and retrograde equatorial circular caustic orbits.
- **Verified Lean theorems (`CatastropheTheory.lean`)**:
  - Counterexample: `Papers.arxiv_2606_13786.erratum_eq63_counterexample` (corresponds to compiled
    Eq. (86) at `main.tex:1014`) proves $\frac{2M(4 + 3)}{3(1 - E^2)} = 42 \neq 6$ at the retrograde
    Schwarzschild ISCO and $= 7 r_0 \neq r_0$ at the retrograde Kerr $\chi = 81/169$ ISCO.
  - Adjusted formulation: `Papers.arxiv_2606_13786.eqCaustic_circular_radius_repaired` and downstream
    quartic `Papers.arxiv_2606_13786.eqCaustic_circular_quartic`.

### 5. Missing Square in Second-Fold Fourth Root Formula — `main.tex:1088`

- **Printed statement (`arXiv:2606.13786v2`, `main.tex:1088`)**:
  For the second fold configuration $r_1 = r_2 = r_4 \equiv r_{\mathrm{fold}} \neq r_3$, the text writes
  $$r_4 = \frac{a^2 Q}{(1 - E^2) r_3 r_{\mathrm{fold}}}.$$
- **Note**: Comparing the constant term of $R(r) = (1 - E^2)(r_1 - r)(r_2 - r)(r_3 - r)(r - r_4)$
  against $R(0) = a^2 Q$ gives $r_1 r_2 r_3 r_4 = r_{\mathrm{fold}}^3 r_3 = \frac{a^2 Q}{1 - E^2}$, so
  $r_{\mathrm{fold}} = r_4 = \frac{a^2 Q}{(1 - E^2) r_3 r_{\mathrm{fold}}^2}$ (missing the power $2$ on $r_{\mathrm{fold}}$).
- **Formalization**: $r_{\mathrm{fold}} = \frac{a^2 Q}{(1 - E^2) r_3 r_{\mathrm{fold}}^2}$.
- **Verified Lean theorems (`SubextremalCuspProof.lean`)**:
  - Counterexample: `Papers.arxiv_2606_13786.erratum_fold_r4_counterexample` exhibits the
    subextremal Kerr parameter tuple $M = 6$, $a = 4\sqrt{2}$, $E = 1/2$, $L = 15\sqrt{2}/4$,
    $Q = 15/8$, $r_{\mathrm{fold}} = 2$, $r_3 = 10$ matching the exact triple-root factorization
    and the amended formula while differing from $a^2 Q / ((1 - E^2) r_3 r_{\mathrm{fold}})$.
  - Adjusted formulation: `Papers.arxiv_2606_13786.secondFold_fourthRoot_repaired`.

### 6. Opposite Branch Signs in Fold Transversality — Eq. (102) (`main.tex:1124–1126`)

- **Printed statement (`arXiv:2606.13786v2`, `main.tex:1124–1126`)**:
  $$\frac{\mathrm{d}}{\mathrm{d}\lambda}\left(x_1 \mp \frac{2}{3}\sqrt{-\frac{x_2^3}{3}}\right)\Bigg|_{x_1 \pm \frac{2}{3}\sqrt{-\frac{x_2^3}{3}} = 0} \neq 0.$$
- **Note**: The differentiated constraint carries the opposite sign ($\mp$) to the fold branch equation ($\pm$), so differentiating along one branch measures tangency to the reflected branch rather than the branch being crossed.
- **Formalization**: Differentiate the same branch function $x_1 \pm \frac{2}{3}\sqrt{-x_2^3/3}$ along $x_1 \pm \frac{2}{3}\sqrt{-x_2^3/3} = 0$, equivalently $x_1' - \operatorname{sgn}\sqrt{-x_2/3}\,x_2' \neq 0$ for the branch $x_1 + \operatorname{sgn}\frac{2}{3}\sqrt{-x_2^3/3} = 0$ ($\operatorname{sgn} \in \{1, -1\}$).
- **Verified Lean theorems (`SubextremalCuspProof.lean`)**:
  - Counterexample: `Papers.arxiv_2606_13786.erratum_transversality_counterexample` exhibits smooth
    curves $x_2(\lambda) = -3 + 2\lambda$, $x_{1,\mathrm{trans}}(\lambda) = -2 - 2\lambda$, and
    $x_{1,\mathrm{tan}}(\lambda) = -2 + 2\lambda$ meeting the $\operatorname{sgn} = 1$ branch at
    $\lambda = 0$: the opposite-sign derivative vanishes on the transverse curve and is nonzero ($4$)
    on the tangent curve.
  - Sharp equivalence: `Papers.arxiv_2606_13786.fold_transversality_iff`.

### 7. Prefactor Sign and Exponent in Pole Laurent Expansion — Eq. (A2) (`main.tex:1184–1193`)

- **Printed statement (`arXiv:2606.13786v2`, `main.tex:1184–1193`)**:
  $$X(T) = -\frac{6}{(T - T_{\mathrm{pole}})^2} - 6^{2/5}(T - T_{\mathrm{pole}})^2 \sum_{j=0}^\infty (-1)^j \frac{\widehat{a}_j}{6^{j/5}}(T - T_{\mathrm{pole}})^j.$$
- **Note**: With prefactor $-6^{2/5}$ (instead of $+6^{1/5}$, cf. Eq. (37) at `main.tex:528` and Eq. (A3) at `main.tex:1197`), the constant term in $\ddot{X} + X^2 + T$ at $T = T_{\mathrm{pole}}$ equals $-10(-6^{2/5} \widehat{a}_0) + T_{\mathrm{pole}} = (1 + 6^{1/5})T_{\mathrm{pole}} \neq 0$ whenever $T_{\mathrm{pole}} \neq 0$.
- **Formalization**: Replace $-6^{2/5}$ with $+6^{1/5}$.
- **Verified Lean theorems (`PainleveTritronquee.lean`)**:
  - Counterexample: `Papers.arxiv_2606_13786.erratum_eqA2_counterexample` proves for all
    $T_{\mathrm{pole}} \neq 0$, $a_2 \in \mathbb{R}$, and $N \in \mathbb{N}$ that the ODE residual of
    `printedPolePartialSum Tpole a2 N` tends along $\mathcal{N}[\neq] T_{\mathrm{pole}}$ to
    $(1 + 6^{1/5}) T_{\mathrm{pole}} \neq 0$.
  - Adjusted formulation: `Papers.arxiv_2606_13786.repairedPolePartialSum_ode_isBigO` proves the repaired
    partial sum has ODE residual $O((T - T_{\mathrm{pole}})^{N+1})$ at $T_{\mathrm{pole}}$ for all
    $T_{\mathrm{pole}}, a_2 \in \mathbb{R}$ and $N \in \mathbb{N}$.

### 8. Appendix C Simultaneous Negativity, $x = 1$ Endpoint, Upper Boundary, and Monotonicity Interval — `main.tex:1269–1341`

While the conclusion of Appendix C (`main.tex:1269–1341`)—that Eq. (101) / Eq. (C2) admits no real solutions for $0 < \chi < 1$ and admits a unique solution $q = 1/2$ at $\chi = 1$—holds unconditionally (proved in `subextremal_kerr_no_quadrupleRoot`, `subextremal_kerr_no_cusp_crossing`, and `extremal_cusp_unique`), and `arXiv:2606.13786v2` introduces $x = 2^{1/3}\chi^{2/3}q^{1/3}$ (`main.tex:1277`, corresponding to $u = \chi^{2/3}q^{1/3} = 2^{-1/3}x$ in `cuspCondF χ u`) with the corrected positive-radicand domain $\frac{1}{2} \le x \le 2\chi^2$ ($\chi \ge \frac{1}{2}$, `main.tex:1296–1309`), three intermediate claims in the v2 Appendix C proof contain inaccuracies:

1. **Simultaneous negativity and $x = 1$ lower-endpoint claim (`main.tex:1295, 1319, 1332–1338`)**:
   - `main.tex:1295` claims both factors in $\left(2 - \frac{1}{x}\right)\left(2 - \frac{x}{\chi^2}\right) \ge 0$ cannot be simultaneously negative for $0 < \chi \le 1$, whereas at $\chi = 1/4, x = 3/8$ both factors are strictly negative (equivalently in $u = 2^{-1/3}x$ coordinates, $4 - 2^{2/3}/u < 0$ and $2^{2/3} - u/\chi^2 < 0$ at $\chi = 1/4, u = 3/10$).
   - `main.tex:1319` states that at $\chi = 1$ the solution $x = 1$ lies at the lower endpoint of the allowed interval $[1/2, 2\chi^2]$, and `main.tex:1332–1334` evaluates $F(\chi, 1) = -2 + \chi\sqrt{2 - 1/\chi^2} + \chi^2$ as the lower-boundary check for $1/2 < \chi < 1$; however, the true lower endpoint is $x = 1/2$, and for $1/2 \le \chi < 1/\sqrt{2}$ (e.g., $\chi = 3/5$) the allowed interval $[1/2, 2\chi^2]$ is nonempty with $2\chi^2 < 1$ so $x = 1$ lies outside the domain and $2 - 1/\chi^2 < 0$.
   - **Lean (`SubextremalCuspProof.lean`)**: `Papers.arxiv_2606_13786.appC_real_radicands_iff`,
     `Papers.arxiv_2606_13786.appC_chi_ge_half_of_real_radicands`, and counterexample
     `Papers.arxiv_2606_13786.erratum_appC_domain_counterexample`.
2. **Upper boundary evaluation — Eq. (C11) (`main.tex:1339–1340`)**:
   - Printed Eq. (C11) states $F(\chi, 2\chi^2) = \chi^2(-5 + 4\chi^4)$, whereas direct substitution into Eq. (C2) yields $\chi^2(-5 + 4\chi^2)$.
   - **Lean (`SubextremalCuspProof.lean`)**: `Papers.arxiv_2606_13786.cuspCondF_boundary_hi_repaired`
     and counterexample `Papers.arxiv_2606_13786.erratum_appC_upperBoundary_counterexample` at $\chi = 1/2$.
3. **Monotonicity interval (`main.tex:1330, 1341`)**:
   - On the full real-radicand domain $x \in [1/2, 2\chi^2]$ (i.e., $u \in [2^{-4/3}, 2^{2/3}\chi^2]$), $F(\chi, \cdot)$ is not monotonic: `Papers.arxiv_2606_13786.erratum_appC_nonmonotone_true_domain` shows $F(4/5, 1/2) < F(4/5, 5/8)$ and $F(4/5, 2(4/5)^2) < F(4/5, 5/8)$ (in $u$-coordinates: $u_0 = 2^{-4/3}, u_1 = \frac{5}{8}2^{-1/3}, u_2 = 2^{2/3}(4/5)^2$).
   - On the restricted subinterval $x \in [1, 2\chi^2]$ ($1/\sqrt{2} \le \chi < 1$, i.e., $u \in [2^{-1/3}, 2^{2/3}\chi^2]$), $F(\chi, \cdot)$ is indeed strictly decreasing (`Papers.arxiv_2606_13786.cuspCondF_strictAntiOn_Icc`), and $F(\chi, x) < 0$ holds unconditionally across the full true domain $[1/2, 2\chi^2]$ (`Papers.arxiv_2606_13786.cuspCondF_neg_of_subextremal`).

## Source & Attribution

- **Title**: *Universality in the Transition from Inspiral to Plunge for Extreme-Mass-Ratio-Inspirals: High-Accuracy Analytic Solutions and Catastrophe Theory*
- **Author(s)**: Ariadna Ribes Metidieri, Béatrice Bonga, Badri Krishnan, José Luis Jaramillo
- **Copyright**: Copyright © 2026 Ariadna Ribes Metidieri, Béatrice Bonga, Badri Krishnan, José Luis Jaramillo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13786 (`arXiv:2606.13786v2`); arXiv gr-qc (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live strictly inside `namespace Papers.arxiv_2606_13786` across the five modules in
`Papers/arxiv_2606_13786/`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

- **The 23 Adali–Tanveer Chebyshev coefficients**: The coefficients $b_k$ ($0 \le k \le 22$, cited
  from Eq. (7) of Adali–Tanveer 2016 and omitted from `main.tex`) are passed explicitly as
  `b : Fin 23 → ℝ` in `polyP2`, `approxTritronquee`, and `rTrans`.
- **Non-formalized numerical/external material**: The numerical error bounds quoted from
  Adali–Tanveer 2016 ($|E(T)| \le 6.89 \times 10^{-5}$,
  $|\dot{E}(T)| \le 2.38 \times 10^{-4}$, $|T_{\mathrm{pole}} - T_0| \le 5.9 \times 10^{-6}$),
  the *Mathematica* `NDSolve` benchmark comparisons (Sec. III.B, Figs. 3–5), the BHPToolkit /
  *Mathematica* flux values in Table I and Fig. 6 (Sec. IV), and the ISSO plots in Figs. 1–2 are
  external numerical data and empirical comparisons rather than formalized deductive claims.
- **Formula discrepancies**: Eight printed formula discrepancies identified in `arXiv:2606.13786v2`
  are paired with formal counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Inventory

- [`KerrGeodesics.lean`](Papers/arxiv_2606_13786/KerrGeodesics.lean) (Sec. II.A–II.B): Kerr timelike radial/polar/azimuthal/temporal
  geodesic potentials, circularity and ISSO triple-root factorization, Schwarzschild and equatorial
  Kerr ISCO formulas (with counterexample `erratum_eq11b_counterexample` and uniform repair
  `kerrEquatorialISCO_repaired`), and the multiscale reduction of near-ISSO radial dynamics to
  Painlevé I (`painleveI_rescaling`).
- [`PainleveTritronquee.lean`](Papers/arxiv_2606_13786/PainleveTritronquee.lean) (Sec. III.A–III.B, App. A): Painlevé I
  normalizations, 5-fold complex symmetry (`isComplexStandardPIOn_rot`), and holomorphic
  tritronquée witness (`exists_isComplexStandardPIOn_nonempty`), real tritronquée
  existence and early-time asymptotic expansion (`exists_transition_tritronquee`,
  `not_exists_global_transitionPI`), ODE and first-integral residuals (`piFirstIntegralResidual_const_on_open`),
  Adali–Tanveer piecewise approximation (`xAsymp`, `wTilde0`, `polyP2`, `polyP3`, `approxTritronquee`),
  pole-series recurrence, and Eq. (A2) counterexample/repair (`erratum_eqA2_counterexample`,
  `repairedPolePartialSum_ode_isBigO`).
- [`TransitionMatching.lean`](Papers/arxiv_2606_13786/TransitionMatching.lean) (Sec. IV, Sec. V.A): exact geodesic plunge
  solution (`xPlunge_solves_ode`, `rPlunge_solves_kerrRadialPot_at_ISSO`), asymptotic matching
  between `rTrans` and `rPlunge` (`rMatched_sub_rPlunge_tendsto`, `rMatched_sub_rTrans_isBigO_at_ISSO`),
  Kowalevski–Gambier Painlevé test dominant balance and Kovalevskaya matrix eigenvalues (`fuchsIndicial_eq_eval_charpoly_kovalevskayaMatrix`),
  and formal Laurent recursion through the `j = 6` resonance condition `F''(λ₀) = 0`
  (`laurentODEResidualCoeff_six_eq_zero_iff`, `analyticForcing_laurent_bridge`).
- [`CatastropheTheory.lean`](Papers/arxiv_2606_13786/CatastropheTheory.lean) (Sec. V.B.1–2, App. B): fold and cusp normal
  forms bridged to canonical `PaperLib.Analysis.Bifurcation.{ScalarNormalForm,Cusp}` theorems,
  Möbius reductions of the equatorial (`eqMobiusR`) and inclined (`incMobiusR`) Kerr radial effective
  potentials, equatorial circular caustic quartic (`eqCaustic_circular_quartic`), and counterexamples/repairs
  for compiled Eqs. (84) and (86) (`erratum_eq61_counterexample`, `erratum_eq63_counterexample`).
- [`SubextremalCuspProof.lean`](Papers/arxiv_2606_13786/SubextremalCuspProof.lean) (Sec. III.A, Sec. V.B.3, App. C):
  quadruple-root cusp characterization, repaired second-fold fourth root (`erratum_fold_r4_counterexample`,
  `secondFold_fourthRoot_repaired`), unconditional nonexistence of subextremal cusp crossings for
  `0 < a < M` (`subextremal_kerr_no_quadrupleRoot`, `subextremal_kerr_no_cusp_crossing`), unique
  extremal cusp solution `χ = 1, q = 1/2` (`extremal_cusp_unique`, `extremal_cusp_witness`),
  Appendix C domain/boundary/monotonicity repairs (`erratum_appC_domain_counterexample`,
  `erratum_appC_upperBoundary_counterexample`, `erratum_appC_nonmonotone_true_domain`,
  `cuspCondF_strictAntiOn_Icc`), fold-branch transversality (`erratum_transversality_counterexample`,
  `fold_transversality_iff`), and the printed $R_4$ endpoint overlap (`erratum_regionR4_printed_overlap`).
- `## Formalization Notes`: Detailed source-line and equation-number documentation for all eight
  verified statement discrepancies.

## Verification

Verified with:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --root Papers`
