# The Lorentzian Problem on the Group $\mathrm{SU}(2)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **A. Z. Ali and Yu. L. Sachkov**, *"The Lorentzian Problem on the Group $SU(2)$"*, `arXiv:2607.11592v1` (https://arxiv.org/abs/2607.11592, `arXiv math.DG (2026)`).

## Formalization Notes

Source: A. Z. Ali and Yu. L. Sachkov, *"The Lorentzian Problem on the Group $SU(2)$"*, `arXiv:2607.11592v1` (`main.tex`).

Below are the three compiled statement discrepancies in `arXiv:2607.11592v1` encountered during formalization, each paired with a compiling counterexample on canonical carriers and the corresponding amended statement in `namespace Papers.arxiv_2607_11592`.

---

### 1. Section 4.3, Corollary 3 (`main.tex`, lines 1061–1069) — Hemisphere-chart equator factor $g(t)$ vs. intrinsic conjugate points on $\mathrm{SU}(2)$

- **Compiled statement (`arXiv:2607.11592v1`, `main.tex:1061–1069`)**: Letting
  \[
    f(t) = \sqrt{\cosh(2\theta_0)}\sinh^2(\theta_0)\,t\cos\!\left(\frac{t}{2}\sqrt{\cosh(2\theta_0)}\right) + \sin\!\left(\frac{t}{2}\sqrt{\cosh(2\theta_0)}\right)
  \]
  and
  \[
    g(t) = \sqrt{\cosh(2\theta_0)}\cos(t\cosh\theta_0)\cos\!\left(\frac{t}{2}\sqrt{\cosh(2\theta_0)}\right) + \cosh(\theta_0)\sin(t\cosh\theta_0)\sin\!\left(\frac{t}{2}\sqrt{\cosh(2\theta_0)}\right),
  \]
  Corollary 3 states that for $\cosh\theta_0 \ge 3/\sqrt{2}$ the first conjugate point on a normal extremal trajectory is the unique root of $f(t) = 0$ on $(0, 2\pi/\sqrt{\cosh(2\theta_0)}]$, whereas for $1 < \cosh\theta_0 < 3/\sqrt{2}$ it is a root of $f(t)g(t) = 0$ on $(0, 2\pi/\sqrt{\cosh(2\theta_0)}]$.
- **Explanation**: Proposition 2 (`main.tex:914–921`) computes the Jacobian determinant of the normal exponential map in the hemisphere coordinate chart $(y_1, x_2, y_2)$ centered at $1 \in \mathrm{SU}(2)$, where $x_1 = \sqrt{1 - y_1^2 - x_2^2 - y_2^2} > 0$. By comparison with the explicit coordinate formulas of Theorem 2 (`main.tex`, Section 4.1, line 294), the factor $g(t)$ satisfies $g(t) = \sqrt{\cosh(2\theta_0)}\,x_1(t)$ (`conjugateFactorG_eq_mul_x1`), so $g(t) = 0$ records where the extremal crosses the hemisphere boundary $x_1 = 0$ of the coordinate chart rather than where the intrinsic differential of $\mathrm{Exp} : \mathbb{R}^3 \to \mathrm{SU}(2)$ fails to be invertible. Expressed in the global left-invariant Pauli frame on $\mathrm{SU}(2)$, the differential determinant is proportional to $\sin(\frac{t}{2}\sqrt{\cosh(2\theta_0)})\,f(t)$ without the factor $g(t)$ (`det_normalExpPauliLinear`, `isConjugateTime_iff`). When $1 < \cosh\theta_0 < 3/\sqrt{2}$ is close to $1$, the unique root `firstRootG θ₀` of $g(t)$ in $(\pi/\cosh\theta_0, 3\pi/(2\cosh\theta_0))$ strictly precedes `firstConjugateTimeF θ₀`, and at `firstRootG θ₀` the intrinsic exponential map `normalExpSU2` remains a smooth local diffeomorphism.
- **Lean counterexample**: `Papers.arxiv_2607_11592.exists_chart_root_not_isConjugateTime` (`Papers/arxiv_2607_11592/ConjugatePoints.lean`).
- **Amended statements**:
  - Intrinsic first positive conjugate time on $\mathrm{SU}(2)$ for all $\theta_0 \ne 0$: `Papers.arxiv_2607_11592.isLeast_conjugateTime_eq_firstConjugateTimeF` (`Papers/arxiv_2607_11592/ConjugatePoints.lean`).
  - First positive critical time of the $(y_1, x_2, y_2)$-chart map `normalExpChart` in both parameter regimes: `Papers.arxiv_2607_11592.isLeast_chartCritical_of_three_div_sqrt_two_le` and `Papers.arxiv_2607_11592.isLeast_chartCritical_of_lt_three_div_sqrt_two` (`Papers/arxiv_2607_11592/ConjugatePoints.lean`).

---

### 2. Section 4.5, Lemma 4 (`main.tex`, lines 2001–2007) — Omitted square roots in printed $\mathrm{arcosh}$ values for $k = 4$ and $k = 5$

- **Compiled statement (`arXiv:2607.11592v1`, `main.tex:2001–2007`)**: For $u = \cosh\theta_0 + \frac{1}{2}\sqrt{\cosh(2\theta_0)}$ and $v = \cosh\theta_0 - \frac{1}{2}\sqrt{\cosh(2\theta_0)}$, Lemma 4 lists the solutions of $u = k v$ ($k \in \mathbb{Z}$) as $k = 3$ ($\theta_0 = 0$), $k = 4$ ($\theta_0 = \pm\mathrm{arcosh}(5/14)$), and $k = 5$ ($\theta_0 = \pm\mathrm{arcosh}(3/4)$).
- **Explanation**: Both $5/14 < 1$ and $3/4 < 1$ lie outside the real domain $[1, \infty)$ of $\mathrm{arcosh}$ as inverse of $\cosh$. In the proof (`main.tex:2087`), solving $\cosh^2\theta_0 = \frac{(k + 1)^2}{2(-k^2 + 6k - 7)}$ yields $\cosh\theta_0 = 5/\sqrt{14}$ for $k = 4$ and $\cosh\theta_0 = 3/\sqrt{2}$ for $k = 5$; the square roots in the denominators were omitted when transcribing those two constants into the lemma statement.
- **Lean counterexample**: `Papers.arxiv_2607_11592.disproof_lemma4_printed_constants` (`Papers/arxiv_2607_11592/PeriodicTrajectories.lean`).
- **Formalized statement**: `Papers.arxiv_2607_11592.normalFreqU_eq_int_mul_normalFreqV_iff` (together with `Papers.arxiv_2607_11592.not_normalFreqV_eq_int_mul_normalFreqU` in `Papers/arxiv_2607_11592/PeriodicTrajectories.lean`), proving that $u(\theta_0) = k\,v(\theta_0)$ with $k \in \mathbb{Z}$ holds if and only if $(k = 3 \land \theta_0 = 0)$, $(k = 4 \land (\theta_0 = \mathrm{arcosh}(5/\sqrt{14}) \lor \theta_0 = -\mathrm{arcosh}(5/\sqrt{14})))$, or $(k = 5 \land (\theta_0 = \mathrm{arcosh}(3/\sqrt{2}) \lor \theta_0 = -\mathrm{arcosh}(3/\sqrt{2})))$.

---

### 3. Section 5, Theorem 4 and Examples 1–2 (`main.tex`, lines 2284–2313) — Sectional curvature numerator, basis-plane values, and non-degeneracy condition

- **Compiled statement (`arXiv:2607.11592v1`, `main.tex:2284–2324`)**: Theorem 4 (sectional curvature formula in Section 5) gives the sectional curvature on the plane spanned by linearly independent left-invariant fields $v = v^i X_i$ and $w = w^i X_i$ as
  \[
    K = \frac{(w^1)^2\left(\frac{(v^2)^2}{4} - \frac{(v^3)^2}{4}\right) + (w^2)^2\left(-\frac{(v^1)^2}{4} + \frac{3(v^3)^2}{4}\right) + (w^3)^2\left(-\frac{(v^1)^2}{4} + \frac{7(v^2)^2}{4}\right) - w^1 w^3\frac{v^1 v^3}{2} - w^2 w^3\frac{5 v^2 v^3}{2}}{\left(-(v^1)^2 + (v^2)^2 + (v^3)^2\right)\left(-(w^1)^2 + (w^2)^2 + (w^3)^2\right) - \left(-v^1 w^1 + v^2 w^2 + v^3 w^3\right)^2},
  \]
  and Examples 1 and 2 (`main.tex:2293–2313`) evaluate $K(X_1, X_2) = 1/4$ and $K(X_1, X_3) = K(X_3, X_1) = 1/4$ (while Example 3 evaluates $K(X_2, X_3) = 7/4$).
- **Explanation**: From the Koszul formula for $g = -(\omega^1)^2 + (\omega^2)^2 + (\omega^3)^2$ and $[X_i, X_j] = \varepsilon_{ijk} X_k$, the Levi-Civita covariant derivatives satisfy $\nabla_{X_1} X_2 = \frac{3}{2} X_3$, $\nabla_{X_1} X_3 = -\frac{3}{2} X_2$, $\nabla_{X_2} X_1 = \frac{1}{2} X_3$, $\nabla_{X_2} X_3 = \frac{1}{2} X_1$, $\nabla_{X_3} X_1 = -\frac{1}{2} X_2$, and $\nabla_{X_3} X_2 = -\frac{1}{2} X_1$ (`su2LeviCivita_pauliVectorField`). In the coordinate calculation (`main.tex:2342–2398`), intermediate coefficient and sign slips (starting with $D_{v,1}^2 = -v^3/2$ at `main.tex:2342` in place of $-3v^3/2$) lead to an asymmetric numerator in Theorem 4's sectional curvature formula that gives $1/4$ on $(X_1, X_2)$ vs. $-1/4$ on $(X_2, X_1)$, $1/4$ on $(X_1, X_3)$, and $3/4$ on $(X_3, X_2)$ vs. $7/4$ on $(X_2, X_3)$. In addition, in Lorentzian signature $(2, 1)$, linear independence of $v$ and $w$ alone does not exclude null (degenerate) 2-planes such as $\mathrm{span}(X_1 + X_2, X_3)$ where the Gram denominator $Q(v, w)$ vanishes. Because the basis planes satisfy $K(X_1, X_2) = K(X_1, X_3) = -1/4$ and $K(X_2, X_3) = 7/4$, the sectional curvature of $(\mathrm{SU}(2), g)$ is indeed non-constant, so Corollary 4 holds verbatim.
- **Lean counterexamples**: `Papers.arxiv_2607_11592.exists_disproof_paperSectionalFormula` and `Papers.arxiv_2607_11592.exists_linearIndependent_degenerate_plane` (`Papers/arxiv_2607_11592/SectionalCurvature.lean`).
- **Amended statements**:
  - Symmetric sectional curvature formula on $\mathrm{SU}(2)$:
    \[
      K(X_v, X_w) = \frac{\frac{7}{4}(v^2 w^3 - v^3 w^2)^2 + \frac{1}{4}(v^3 w^1 - v^1 w^3)^2 + \frac{1}{4}(v^1 w^2 - v^2 w^1)^2}{(v^2 w^3 - v^3 w^2)^2 - (v^3 w^1 - v^1 w^3)^2 - (v^1 w^2 - v^2 w^1)^2},
    \]
    formalized as `Papers.arxiv_2607_11592.su2LorentzianMetric_sectionalCurvature_pauliVectorField` and `Papers.arxiv_2607_11592.su2LorentzianMetric_sectionalCurvature_mul_planeDisc_of_isNonDegeneratePlane` (`Papers/arxiv_2607_11592/SectionalCurvature.lean`).
  - Basis-plane sectional curvatures: `Papers.arxiv_2607_11592.su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_one` ($-1/4$), `su2LorentzianMetric_sectionalCurvature_pauliFrame_one_zero` ($-1/4$), `su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_two` ($-1/4$), `su2LorentzianMetric_sectionalCurvature_pauliFrame_two_zero` ($-1/4$), `su2LorentzianMetric_sectionalCurvature_pauliFrame_one_two` ($7/4$), and `su2LorentzianMetric_sectionalCurvature_pauliFrame_two_one` ($7/4$).

## Source & Attribution

- **Title**: *The Lorentzian Problem on the Group $SU(2)$*
- **Author(s)**: A. Z. Ali, Yu. L. Sachkov
- **Copyright**: Copyright © 2026 A. Z. Ali, Yu. L. Sachkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11592 (`arXiv:2607.11592`, formalized version `arXiv:2607.11592v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, examples, and corollaries of `arXiv:2607.11592v1` (Sections 1–5) are formalized inside `namespace Papers.arxiv_2607_11592` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture or preprint hypotheses.

Three statement discrepancies identified during formalization of `arXiv:2607.11592v1` — the hemisphere-chart boundary root $g(t) = 0$ vs. intrinsic conjugate points on $\mathrm{SU}(2)$ in Section 4.3 (Corollary 3), omitted square roots in two printed $\mathrm{arcosh}$ values in Section 4.5 (Lemma 4), and sign/coefficient slips plus the non-degenerate plane hypothesis in the sectional curvature formula and basis-plane examples in Section 5 (Theorem 4 and Examples 1–2) — are documented in `## Formalization Notes` together with compiling counterexamples and amended theorems.

## Canonical Carriers

- **Lie group & Lie algebra**: `TauCeti.SU2` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`), Pauli generators `TauCeti.pauli`, left-invariant derivations `LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2`, Lie exponential `TauCeti.Lie.lieExp`, and generated Lie subalgebras `LieSubalgebra.lieSpan`.
- **Lorentzian & pseudo-Riemannian geometry**: `ContMDiffNondegenerateMetric`, `ContMDiffNondegenerateMetric.restrictOpenTangentSpace`, `IsLorentzianMetric`, `TimeOrientation`, `CovariantDerivative`, `ContMDiffNondegenerateMetric.IsLeviCivitaConnection`, `ContMDiffNondegenerateMetric.sectionalCurvature`, `ContMDiffNondegenerateMetric.IsNonDegeneratePlane`, `ContMDiffNondegenerateMetric.IsLocalIsometry`, `ContMDiffNondegenerateMetric.IsPseudoGeodesicCurveFrom`, `IsFutureTimelikeCurve`, `IsLipFutureCausalCurveOn`, and `IsUnitSpeedCurve`.
- **Constant-curvature 3D Lorentzian models**: 3D Minkowski space `minkowskiMetric3`, generalized Robertson–Walker warped products `grwWarpedMetric` over `TauCeti.sphereRoundMetric` ($dS_3 = \mathbb{R} \times_{\cosh t} S^2$) and `TauCeti.UpperHalfSpace.riemannianMetric` (GRW chart `AntiDeSitter3GRW` $= (-\pi/2, \pi/2) \times_{\cos t} \mathbb{H}^2$), and global 3D anti-de Sitter space `AntiDeSitter3` $= \mathrm{SL}(2, \mathbb{R})$ (`Matrix.SpecialLinearGroup (Fin 2) ℝ`) with its bi-invariant Killing metric `antiDeSitter3Metric`.
- **One-parameter subgroups & periodicity**: `IsOneParameterSubgroup`, `oneParameterSubgroup`, `Function.Periodic`, and `Irrational`.

## Module Map

| Module | Source section (`arXiv:2607.11592v1`) | Principal formalized content |
|:--- |:--- |:--- |
| `SU2Manifold.lean` | Section 1 | Complex/real matrix parametrizations `su2MatrixOfPair`, `su2OfRealCoords`, sphere homeomorphism `su2HomeomorphSphere`, connectedness `su2ConnectedSpace`, smooth $\mathbb{R}^3$-modeled `LieGroup` structure `su2LieGroup`, and Lie-algebra isomorphism `pauliDeriv`. |
| `SU2Lorentzian.lean` | Section 1 (optimal control problem) | Left-invariant Pauli frame `pauliFrame` ($X_1, X_2, X_3$), Lorentzian metric `su2LorentzianMetric` of signature $(2, 1)$ (`isLorentzianMetric_su2`), `su2TimeOrientation`, Levi-Civita connection `su2LeviCivita`, admissible causal controls `IsAdmissibleControlVec`, controlled curves, Lorentzian length `su2LorentzianLength`, and hemisphere chart `su2RealChartCoord`. |
| `Controllability.lean` | Section 2 (Theorem 1) | Compactness `compactSpace_su2`, piecewise-constant reachability `ReachableIn`, and complete controllability criterion `completeControllability_iff_lieSpan_eq_top` on compact connected Lie groups. |
| `NoLongestCurve.lean` | Sections 2–3 (Proposition 1, Corollary 1) | Complete controllability `completelyControllable_su2Timelike` and `completelyControllable_su2Causal`, explicit $4\pi$-periodic future-timelike flow `periodicTimelikeCurve` (`coe_periodicTimelikeCurve`), Proposition 1 (`exists_periodic_timelike_trajectory`), $C^1$ multi-step trajectory synthesis, and Corollary 1 (`no_longest_smooth_controlled_curve`, `no_longest_controlled_curve`, `no_longest_lipFutureCausal_curve`). |
| `ExtremalFlow.lean` | Sections 4.1–4.2 (vertical Hamiltonian system) | Pontryagin Maximum Principle Hamiltonian `pmpHamiltonian`, Lie–Poisson bracket `su2PoissonBracket`, vertical Euler–Arnold ODE `IsVerticalExtremal`, geodesic theorem `isPseudoGeodesicCurveFrom_of_isVerticalExtremal`, and factorized Lie-exponential flow `extremalFlow`. |
| `Extremals.lean` | Sections 4.1–4.2 (Theorems 2–3) | Normal extremals `normalExtremalSU2` / `normalExtremalRealCoords` (Theorem 2, unit-speed future-timelike geodesics with ODE uniqueness) and abnormal extremals `abnormalExtremalSU2` / `abnormalExtremalRealCoords` (Theorem 3, future-lightlike geodesics with ODE uniqueness). |
| `ExponentialJacobian.lean` | Section 4.3 (Proposition 2, Corollary 2) | Normal exponential map `normalExpSU2`, chart representation `normalExpChart`, Proposition 2 Jacobian determinant `det_normalExpChartJacobian`, equator relation `conjugateFactorG_eq_mul_x1`, intrinsic differential determinant `det_normalExpPauliLinear`, and Corollary 2 conjugate series `conjugateSeriesTime` (`isConjugateTime_conjugateSeriesTime`). |
| `ConjugatePoints.lean` | Section 4.3 (Corollary 3) | Root analysis of `conjugateFactorF` and `conjugateFactorG`, hemisphere-chart critical times `isLeast_chartCritical_of_three_div_sqrt_two_le` and `isLeast_chartCritical_of_lt_three_div_sqrt_two`, sharp intrinsic first conjugate time `isLeast_conjugateTime_eq_firstConjugateTimeF`, and counterexample `exists_chart_root_not_isConjugateTime`. |
| `OneParameterSubgroups.lean` | Sections 4.4–4.5 (Propositions 3–4, Lemmas 1–3) | Proposition 3 one-parameter subgroup characterization `isOneParameterSubgroup_normalExtremalSU2_iff` ($\theta_0 = 0, q_0 = 1$), Proposition 4 $4\pi$-periodicity `periodic_normalExtremalSU2_of_isOneParameterSubgroup` and minimal period `periodic_normalExtremalSU2_zero_iff`, Lemma 1 (`periodic_trig_of_int_mul`, `periodic_trig_of_rat_mul`), and Lemmas 2–3 (`not_exists_period_add_trig_of_irrational`, `not_exists_period_sub_trig_of_irrational`, `not_exists_period_twoFreqTrig_of_irrational`). |
| `PeriodicTrajectories.lean` | Section 4.5 (Lemmas 4–5, Proposition 5) | Two-frequency decomposition `normalExtremalRealCoords_eq_twoFreqTrig`, Lemma 4 integer frequency classification `normalFreqU_eq_int_mul_normalFreqV_iff` (plus `not_normalFreqV_eq_int_mul_normalFreqU` and `disproof_lemma4_printed_constants`), Lemma 5 rational frequency classification `exists_theta_ratRel_normalFreq_iff` and `infinite_theta_rational_normalFreq`, and Proposition 5 (`exists_pos_period_normalExtremalSU2_iff`, `infinite_theta_periodic_not_oneParameterSubgroup`). |
| `SectionalCurvature.lean` | Section 5 (Theorem 4, Examples 1–3) | Koszul Levi-Civita connection `su2LeviCivita_pauliVectorField`, Riemann curvature `su2LeviCivita_curvatureTensor_pauliVectorField`, sharp sectional curvature `su2LorentzianMetric_sectionalCurvature_pauliVectorField`, basis-plane curvatures ($K(X_1, X_2) = K(X_1, X_3) = -1/4$, $K(X_2, X_3) = 7/4$), counterexamples `exists_disproof_paperSectionalFormula` and `exists_linearIndependent_degenerate_plane`, and local-isometry curvature naturality `isLocalIsometry_sectionalCurvature` with open-neighborhood obstructions (`not_isLocalIsometry_open_su2_of_constantSectionalCurvature`, `not_isLocalIsometry_open_of_constantSectionalCurvature_to_su2`). |
| `ConstantCurvatureModels.lean` | Section 5 (Corollary 4) | Constant sectional curvature $0$, $+1$, and $-1$ for 3D Minkowski (`minkowskiMetric3`), de Sitter (`DeSitter3`), global anti-de Sitter (`AntiDeSitter3` $= \mathrm{SL}(2, \mathbb{R})$), and GRW anti-de Sitter chart (`AntiDeSitter3GRW`), plus absence of local isometries between arbitrary nonempty open neighborhoods of Lorentzian $\mathrm{SU}(2)$ and each model spacetime in both directions (`not_isLocalIsometry_su2_minkowski3`, `not_isLocalIsometry_su2_deSitter3`, `not_isLocalIsometry_su2_antiDeSitter3`, and converses / open-to-open / global specializations). |
